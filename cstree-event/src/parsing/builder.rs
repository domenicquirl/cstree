use alloc::vec::Vec;
use core::{fmt, marker::PhantomData, mem};

use cstree::{
    Syntax,
    build::{GreenNodeBuilder, NodeCache},
    green::GreenNode,
    interning::{Interner, TokenInterner, TokenKey},
    text::{TextRange, TextSize},
};

use crate::events::{EventSource, ResolvedEvent, resolve_events};

use super::{RawToken, TriviaAttachment, TriviaToken};

/// Replays resolved parsing events against the original raw token slice and source text to
/// construct a [`cstree::green::GreenNode`], interspersing trivia according to a
/// [`TriviaAttachment`] policy.
pub struct TreeBuilder<'input, S: Syntax, T, F> {
    input:     &'input str,
    tokens:    &'input [T],
    is_trivia: F,
    _syntax:   PhantomData<S>,
}

impl<S: Syntax, T: fmt::Debug, F> fmt::Debug for TreeBuilder<'_, S, T, F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TreeBuilder")
            .field("input", &self.input)
            .field("tokens", &self.tokens)
            .field("is_trivia", &"<fn>")
            .finish()
    }
}

impl<'input, S, T, F> TreeBuilder<'input, S, T, F>
where
    S: Syntax,
    T: RawToken<S>,
    F: Fn(S) -> bool,
{
    /// Create a new `TreeBuilder` over `input` and its full raw `tokens` slice (including trivia),
    /// using `is_trivia` to identify trivia tokens.
    pub fn new(input: &'input str, tokens: &'input [T], is_trivia: F) -> Self {
        Self {
            input,
            tokens,
            is_trivia,
            _syntax: PhantomData,
        }
    }

    /// Build a [`GreenNode`] from `source` using a fresh [`NodeCache`] and default
    /// [`TokenInterner`], returning both the root node and the cache.
    pub fn build<E, A>(&self, source: &mut E, attacher: &A) -> (GreenNode, NodeCache<'static, TokenInterner>)
    where
        E: EventSource<Syntax = S> + ?Sized,
        A: TriviaAttachment<S> + ?Sized,
    {
        let mut runner = BuilderState::new(self.input, self.tokens, &self.is_trivia, GreenNodeBuilder::new());
        runner.drive(source, attacher);
        let (node, cache) = runner.finish();
        (node, cache.expect("owned GreenNodeBuilder always returns its cache"))
    }

    /// Build a [`GreenNode`] from `source` using a custom `interner`, returning both the root node
    /// and the [`NodeCache`] wrapping that interner.
    pub fn build_with_interner<E, A, I>(
        &self,
        source: &mut E,
        attacher: &A,
        interner: I,
    ) -> (GreenNode, NodeCache<'static, I>)
    where
        E: EventSource<Syntax = S> + ?Sized,
        A: TriviaAttachment<S> + ?Sized,
        I: Interner<TokenKey>,
    {
        let mut runner = BuilderState::new(
            self.input,
            self.tokens,
            &self.is_trivia,
            GreenNodeBuilder::from_interner(interner),
        );
        runner.drive(source, attacher);
        let (node, cache) = runner.finish();
        (node, cache.expect("owned GreenNodeBuilder always returns its cache"))
    }

    /// Build a [`GreenNode`] from `source`, reusing an existing [`NodeCache`] to deduplicate
    /// tokens and small nodes across multiple trees.
    pub fn build_with_cache<E, A, I>(&self, source: &mut E, attacher: &A, cache: &mut NodeCache<'_, I>) -> GreenNode
    where
        E: EventSource<Syntax = S> + ?Sized,
        A: TriviaAttachment<S> + ?Sized,
        I: Interner<TokenKey>,
    {
        let mut runner = BuilderState::new(
            self.input,
            self.tokens,
            &self.is_trivia,
            GreenNodeBuilder::with_cache(cache),
        );
        runner.drive(source, attacher);
        let (node, _) = runner.finish();
        node
    }
}

#[derive(Debug, Copy, Clone)]
enum State {
    Empty,
    Balanced,
    FinishNode,
}

struct BuilderState<'input, 'cache, 'interner, 'f, S: Syntax, T, F, I> {
    input:        &'input str,
    current_byte: TextSize,
    tokens:       &'input [T],
    is_trivia:    &'f F,
    state:        State,
    trivia_buf:   Vec<TriviaToken<'input, S>>,
    inner:        GreenNodeBuilder<'cache, 'interner, S, I>,
}

impl<'input, 'cache, 'interner, 'f, S, T, F, I> BuilderState<'input, 'cache, 'interner, 'f, S, T, F, I>
where
    S: Syntax,
    T: RawToken<S>,
    F: Fn(S) -> bool,
    I: Interner<TokenKey>,
{
    fn new(
        input: &'input str,
        tokens: &'input [T],
        is_trivia: &'f F,
        inner: GreenNodeBuilder<'cache, 'interner, S, I>,
    ) -> Self {
        Self {
            input,
            current_byte: TextSize::new(0),
            tokens,
            is_trivia,
            state: State::Empty,
            trivia_buf: Vec::new(),
            inner,
        }
    }

    fn drive<E, A>(&mut self, source: &mut E, attacher: &A)
    where
        E: EventSource<Syntax = S> + ?Sized,
        A: TriviaAttachment<S> + ?Sized,
    {
        resolve_events(source.events_mut(), |event| match event {
            ResolvedEvent::Enter { kind } => self.start_node(kind, attacher),
            ResolvedEvent::Exit => self.finish_node(),
            ResolvedEvent::Token { kind, n_input_tokens } => self.output_token(kind, n_input_tokens as usize),
        });
    }

    fn output_token(&mut self, kind: S, n_input_tokens: usize) {
        match mem::replace(&mut self.state, State::Balanced) {
            State::Empty => unreachable!("Cannot start tree with token (needs root node)"),
            State::Balanced => {}
            State::FinishNode => self.inner.finish_node(),
        }

        self.consume_trivia();
        self.add_token(kind, n_input_tokens);
    }

    fn start_node<A: TriviaAttachment<S> + ?Sized>(&mut self, kind: S, attacher: &A) {
        let forwards_trivia = attacher.forwards_trivia(kind);
        match mem::replace(&mut self.state, State::Balanced) {
            State::Empty => {
                // Starting the root node: enter immediately without attempting to attach trivia
                // outside the root.
                self.inner.start_node(kind);
                return;
            }
            State::Balanced => {}
            State::FinishNode => self.inner.finish_node(),
        }

        if forwards_trivia {
            // Structural wrappers (e.g. `ContainerContent`, `ItemList`) defer trivia attachment
            // to their first non-forwarding child node.
            self.inner.start_node(kind);
            return;
        }

        self.trivia_buf.clear();
        let mut offset = self.current_byte;
        for token in self.tokens.iter().take_while(|token| (self.is_trivia)(token.kind())) {
            let start = token.start().unwrap_or(offset);
            let len = token.len();
            let range = TextRange::at(start, len);
            self.trivia_buf.push(TriviaToken {
                kind: token.kind(),
                text: &self.input[range],
                range,
            });
            offset = range.end();
        }

        let n_current_trivias = self.trivia_buf.len();
        let attach_n_trivias = if n_current_trivias == 0 {
            0
        } else {
            attacher
                .trivias_to_attach(kind, &self.trivia_buf)
                .min(n_current_trivias)
        };

        self.consume_n_trivias(n_current_trivias - attach_n_trivias);
        self.inner.start_node(kind);
        self.consume_n_trivias(attach_n_trivias);
    }

    fn finish_node(&mut self) {
        match mem::replace(&mut self.state, State::FinishNode) {
            State::Empty => unreachable!("No node to finish"),
            State::Balanced => {}
            State::FinishNode => self.inner.finish_node(),
        }
    }

    fn finish(mut self) -> (GreenNode, Option<NodeCache<'interner, I>>) {
        match mem::replace(&mut self.state, State::FinishNode) {
            State::Empty | State::Balanced => unreachable!("Must finish the root node"),
            State::FinishNode => {
                // Consume remaining trailing trivia before closing the root node.
                self.consume_trivia();
                self.inner.finish_node();
            }
        }
        self.inner.finish()
    }

    fn consume_trivia(&mut self) {
        while let Some(token) = self.tokens.first() {
            let kind = token.kind();
            if !(self.is_trivia)(kind) {
                break;
            }
            self.add_token(kind, 1);
        }
    }

    fn consume_n_trivias(&mut self, n: usize) {
        for _ in 0..n {
            let kind = self.tokens[0].kind();
            debug_assert!((self.is_trivia)(kind));
            self.add_token(kind, 1);
        }
    }

    fn add_token(&mut self, kind: S, n_input_tokens: usize) {
        if n_input_tokens == 0 {
            self.inner.token(kind, "");
            return;
        }
        let start = self.tokens[0].start().unwrap_or(self.current_byte);
        let text_len: TextSize = self.tokens[..n_input_tokens].iter().map(RawToken::len).sum();
        let range = TextRange::at(start, text_len);
        let text = &self.input[range];
        self.tokens = &self.tokens[n_input_tokens..];
        self.current_byte = range.end();
        self.inner.token(kind, text);
    }
}
