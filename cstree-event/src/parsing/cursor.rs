use alloc::vec::Vec;
use core::{marker::PhantomData, ops::Deref};

use cstree::{
    Syntax,
    build::NodeCache,
    green::GreenNode,
    interning::{Interner, TokenInterner, TokenKey},
    text::{TextRange, TextSize},
};

use crate::{
    events::{EnteredNode, EventBuffer, EventCheckpoint},
    parsing::{TreeBuilder, TriviaAttachment},
};

/// Minimal token interface required by [`TokenCursor`] and tree builders.
///
/// Blanket implementations are provided for common tuple representations—`(S, &str)`,
/// `(S, TextRange)`, `(S, TextSize)`, `(S, u32)`, and `(S, usize)`—so lexers that already produce
/// pairs of `(SyntaxKind, ...)` need no wrapper type.
#[allow(clippy::len_without_is_empty)]
pub trait RawToken<S: Syntax> {
    /// The syntax kind of this token.
    fn kind(&self) -> S;

    /// Byte length of this token in the source text.
    fn len(&self) -> TextSize;

    /// Returns `true` if this token spans zero bytes (e.g., an explicit `EOF` sentinel).
    #[inline]
    fn is_empty(&self) -> bool {
        self.len() == TextSize::new(0)
    }

    /// Optional byte start offset of this token in the source text.
    ///
    /// When this returns `None` (the default), [`TokenCursor`] and tree builders compute byte
    /// offsets contiguously from `0` by summing [`len`](Self::len).
    #[inline]
    fn start(&self) -> Option<TextSize> {
        None
    }
}

impl<S: Syntax, T: RawToken<S> + ?Sized> RawToken<S> for &T {
    #[inline]
    fn kind(&self) -> S {
        (**self).kind()
    }

    #[inline]
    fn len(&self) -> TextSize {
        (**self).len()
    }

    #[inline]
    fn start(&self) -> Option<TextSize> {
        (**self).start()
    }
}

impl<S: Syntax> RawToken<S> for (S, &str) {
    #[inline]
    fn kind(&self) -> S {
        self.0
    }

    #[inline]
    fn len(&self) -> TextSize {
        TextSize::of(self.1)
    }
}

impl<S: Syntax> RawToken<S> for (S, TextRange) {
    #[inline]
    fn kind(&self) -> S {
        self.0
    }

    #[inline]
    fn len(&self) -> TextSize {
        self.1.len()
    }

    #[inline]
    fn start(&self) -> Option<TextSize> {
        Some(self.1.start())
    }
}

impl<S: Syntax> RawToken<S> for (S, TextSize) {
    #[inline]
    fn kind(&self) -> S {
        self.0
    }

    #[inline]
    fn len(&self) -> TextSize {
        self.1
    }
}

impl<S: Syntax> RawToken<S> for (S, u32) {
    #[inline]
    fn kind(&self) -> S {
        self.0
    }

    #[inline]
    fn len(&self) -> TextSize {
        TextSize::new(self.1)
    }
}

impl<S: Syntax> RawToken<S> for (S, usize) {
    #[inline]
    fn kind(&self) -> S {
        self.0
    }

    #[inline]
    fn len(&self) -> TextSize {
        TextSize::try_from(self.1).expect("token length exceeded u32::MAX")
    }
}

/// Snapshot of a [`TokenCursor`]'s position that can be restored via [`TokenCursor::rewind`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TokenCheckpoint {
    pos: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct NonTriviaEntry {
    raw_idx: u32,
    start:   TextSize,
}

/// Slice-backed cursor over non-trivia tokens with arbitrary lookahead, O(1) text slicing,
/// token adjacency checks, and O(1) checkpoint/rewind.
///
/// `TokenCursor` borrows the full source text and raw token slice (including trivia), keeping
/// only a compact index table of non-trivia tokens. Lookahead (`peek`, `nth_at`, `text`, `range`)
/// is 0-indexed (`0` is the current unconsumed token).
#[derive(Debug)]
pub struct TokenCursor<'input, S: Syntax, T> {
    input:           &'input str,
    raw_tokens:      &'input [T],
    non_trivia:      Vec<NonTriviaEntry>,
    pos:             usize,
    furthest_offset: TextSize,
    _syntax:         PhantomData<S>,
}

impl<'input, S: Syntax, T: RawToken<S>> TokenCursor<'input, S, T> {
    /// Build a cursor over `tokens` (for `input`), skipping tokens for which `is_trivia` returns
    /// `true`.
    pub fn new(input: &'input str, tokens: &'input [T], is_trivia: impl Fn(S) -> bool) -> Self {
        let mut non_trivia = Vec::with_capacity(tokens.len());
        let mut offset = TextSize::new(0);

        for (idx, token) in tokens.iter().enumerate() {
            let start = token.start().unwrap_or(offset);
            let len = token.len();
            if !is_trivia(token.kind()) {
                non_trivia.push(NonTriviaEntry {
                    raw_idx: u32::try_from(idx).expect("token count exceeded u32::MAX"),
                    start,
                });
            }
            offset = start + len;
        }

        Self {
            input,
            raw_tokens: tokens,
            non_trivia,
            pos: 0,
            furthest_offset: TextSize::new(0),
            _syntax: PhantomData,
        }
    }

    /// Borrow the full input source text.
    #[inline]
    pub fn input(&self) -> &'input str {
        self.input
    }

    /// Borrow the full slice of raw lexer tokens (including trivia).
    #[inline]
    pub fn raw_tokens(&self) -> &'input [T] {
        self.raw_tokens
    }

    /// Peek at the `n`-th upcoming non-trivia token (0-indexed: `0` is the current token).
    #[inline]
    pub fn peek(&self, n: usize) -> Option<&'input T> {
        let entry = self.non_trivia.get(self.pos.checked_add(n)?)?;
        Some(&self.raw_tokens[entry.raw_idx as usize])
    }

    /// Peek at the current unconsumed non-trivia token (equivalent to `self.peek(0)`).
    #[inline]
    pub fn current(&self) -> Option<&'input T> {
        self.peek(0)
    }

    /// Peek at the `Syntax` kind of the `n`-th upcoming non-trivia token (0-indexed).
    #[inline]
    pub fn peek_kind(&self, n: usize) -> Option<S> {
        self.peek(n).map(RawToken::kind)
    }

    /// Peek at the `Syntax` kind of the current unconsumed non-trivia token.
    #[inline]
    pub fn current_kind(&self) -> Option<S> {
        self.peek_kind(0)
    }

    /// Returns `true` if the current token has the given `kind`.
    #[inline]
    pub fn at(&self, kind: S) -> bool {
        self.nth_at(0, kind)
    }

    /// Returns `true` if the `n`-th upcoming non-trivia token has the given `kind` (0-indexed).
    #[inline]
    pub fn nth_at(&self, n: usize, kind: S) -> bool {
        self.peek_kind(n) == Some(kind)
    }

    /// Returns `true` if the `n`-th upcoming non-trivia token is immediately followed by the
    /// `(n + 1)`-th non-trivia token with no trivia tokens or byte gaps in between.
    #[inline]
    pub fn is_joined_to_next(&self, n: usize) -> bool {
        let Some(idx) = self.pos.checked_add(n) else {
            return false;
        };
        let (Some(&a), Some(&b)) = (self.non_trivia.get(idx), self.non_trivia.get(idx + 1)) else {
            return false;
        };
        if a.raw_idx + 1 != b.raw_idx {
            return false;
        }
        let a_end = a.start + self.raw_tokens[a.raw_idx as usize].len();
        a_end == b.start
    }

    /// Returns `true` if the upcoming tokens starting at the current position match `kinds` with
    /// no trivia or byte gaps between adjacent tokens.
    ///
    /// Useful for recognizing glued multi-character operators such as `==`, `<=`, `&&`, or `>>`.
    #[inline]
    pub fn at_joined(&self, kinds: &[S]) -> bool {
        self.nth_at_joined(0, kinds)
    }

    /// Returns `true` if the tokens starting at lookahead offset `n` match `kinds` with no trivia
    /// or byte gaps between adjacent tokens.
    pub fn nth_at_joined(&self, n: usize, kinds: &[S]) -> bool {
        if kinds.is_empty() {
            return false;
        }
        for (i, &kind) in kinds.iter().enumerate() {
            if !self.nth_at(n + i, kind) {
                return false;
            }
            if i + 1 < kinds.len() && !self.is_joined_to_next(n + i) {
                return false;
            }
        }
        true
    }

    /// Byte range of the `n`-th upcoming non-trivia token in `input` (0-indexed).
    #[inline]
    pub fn range(&self, n: usize) -> Option<TextRange> {
        let entry = self.non_trivia.get(self.pos.checked_add(n)?)?;
        let len = self.raw_tokens[entry.raw_idx as usize].len();
        Some(TextRange::at(entry.start, len))
    }

    /// Byte range of the current unconsumed non-trivia token in `input`.
    #[inline]
    pub fn current_range(&self) -> Option<TextRange> {
        self.range(0)
    }

    /// Source text slice of the `n`-th upcoming non-trivia token (0-indexed).
    #[inline]
    pub fn text(&self, n: usize) -> Option<&'input str> {
        let range = self.range(n)?;
        Some(&self.input[range])
    }

    /// Source text slice of the current unconsumed non-trivia token.
    #[inline]
    pub fn current_text(&self) -> Option<&'input str> {
        self.text(0)
    }

    /// Byte offset of the current unconsumed non-trivia token, or the end of `input` at EOF.
    #[inline]
    pub fn offset(&self) -> TextSize {
        self.non_trivia
            .get(self.pos)
            .map(|entry| entry.start)
            .unwrap_or_else(|| TextSize::of(self.input))
    }

    /// Maximal end byte offset of any token consumed by [`advance`](Self::advance) or
    /// [`advance_n`](Self::advance_n) (does not include peeked tokens and is preserved across
    /// [`rewind`](Self::rewind)).
    #[inline]
    pub fn furthest_offset(&self) -> TextSize {
        self.furthest_offset
    }

    /// Returns `true` if all non-trivia tokens have been consumed.
    #[inline]
    pub fn is_eof(&self) -> bool {
        self.pos >= self.non_trivia.len()
    }

    /// Number of unconsumed non-trivia tokens remaining.
    #[inline]
    pub fn remaining(&self) -> usize {
        self.non_trivia.len() - self.pos
    }

    /// Current index into the non-trivia token sequence.
    #[inline]
    pub fn position(&self) -> usize {
        self.pos
    }

    /// Approximate capacity hint for an [`EventBuffer`] parsing this token stream.
    #[inline]
    pub fn event_size_hint(&self) -> usize {
        2 * self.non_trivia.len()
    }

    /// Consume and return the next non-trivia token.
    #[inline]
    pub fn advance(&mut self) -> Option<&'input T> {
        let entry = *self.non_trivia.get(self.pos)?;
        self.pos += 1;
        let token = &self.raw_tokens[entry.raw_idx as usize];
        let end = entry.start + token.len();
        if end > self.furthest_offset {
            self.furthest_offset = end;
        }
        Some(token)
    }

    /// Consume `n` non-trivia tokens.
    ///
    /// # Panics
    /// Panics if fewer than `n` non-trivia tokens remain.
    #[track_caller]
    pub fn advance_n(&mut self, n: usize) {
        if n == 0 {
            return;
        }
        let new_pos = self.pos.checked_add(n).expect("cursor advance overflow");
        assert!(
            new_pos <= self.non_trivia.len(),
            "tried to advance {n} tokens, but only {} remain",
            self.remaining()
        );
        let last = self.non_trivia[new_pos - 1];
        let end = last.start + self.raw_tokens[last.raw_idx as usize].len();
        if end > self.furthest_offset {
            self.furthest_offset = end;
        }
        self.pos = new_pos;
    }

    /// Capture the current cursor position so it can be restored later via
    /// [`rewind`](Self::rewind).
    #[inline]
    pub fn checkpoint(&self) -> TokenCheckpoint {
        TokenCheckpoint { pos: self.pos }
    }

    /// Restore the cursor to a previously captured [`TokenCheckpoint`].
    #[inline]
    #[track_caller]
    pub fn rewind(&mut self, checkpoint: TokenCheckpoint) {
        assert!(
            checkpoint.pos <= self.non_trivia.len(),
            "invalid token checkpoint: {} > {}",
            checkpoint.pos,
            self.non_trivia.len()
        );
        self.pos = checkpoint.pos;
    }
}

/// Combined snapshot of an [`EventCursor`]'s token position and recorded events.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CursorCheckpoint {
    tokens: TokenCheckpoint,
    events: EventCheckpoint,
}

/// Lockstep pairing of a [`TokenCursor`] and an [`EventBuffer`].
///
/// `EventCursor` keeps token consumption and event emission synchronized:
/// - Read-only token inspection (`peek`, `at`, `at_joined`, `text`, `range`, `is_eof`, ...) is
///   available directly via [`Deref<Target = TokenCursor>`].
/// - Consuming tokens (`token`, `composite_token`, `bump`, `eat`, `eat_joined`) advances the
///   cursor and records the corresponding event atomically.
/// - [`checkpoint`](Self::checkpoint) / [`rewind`](Self::rewind) saves and restores **both** the
///   token cursor and the event buffer (including `precede` undo links) together.
/// - Implements [`AsRef<EventBuffer<S>>`] and [`AsMut<EventBuffer<S>>`], so fluent methods like
///   `node.complete(&mut cursor)` and `done.precede(&mut cursor, kind)` work directly.
#[derive(Debug)]
pub struct EventCursor<'input, S: Syntax, T> {
    tokens: TokenCursor<'input, S, T>,
    events: EventBuffer<S>,
}

impl<'input, S: Syntax, T: RawToken<S>> EventCursor<'input, S, T> {
    /// Create a new lockstep cursor over `tokens` (for `input`), skipping tokens for which
    /// `is_trivia` returns `true`.
    pub fn new(input: &'input str, tokens: &'input [T], is_trivia: impl Fn(S) -> bool) -> Self {
        let tokens = TokenCursor::new(input, tokens, is_trivia);
        let events = EventBuffer::with_capacity(tokens.event_size_hint());
        Self { tokens, events }
    }

    /// Construct an `EventCursor` from an existing [`TokenCursor`] and [`EventBuffer`].
    pub fn from_parts(tokens: TokenCursor<'input, S, T>, events: EventBuffer<S>) -> Self {
        Self { tokens, events }
    }

    /// Borrow the underlying [`TokenCursor`].
    #[inline]
    pub fn tokens(&self) -> &TokenCursor<'input, S, T> {
        &self.tokens
    }

    /// Borrow the underlying [`EventBuffer`].
    #[inline]
    pub fn events(&self) -> &EventBuffer<S> {
        &self.events
    }

    /// Mutably borrow the underlying [`EventBuffer`].
    #[inline]
    pub fn events_mut(&mut self) -> &mut EventBuffer<S> {
        &mut self.events
    }

    /// Start a new syntax node of `kind` in the event buffer.
    #[inline]
    pub fn enter_node(&mut self, kind: S) -> EnteredNode<S> {
        self.events.enter_node(kind)
    }

    /// Consume 1 non-trivia token and record it as `kind`.
    #[inline]
    #[track_caller]
    pub fn token(&mut self, kind: S) {
        self.composite_token(kind, 1);
    }

    /// Consume `n_input_tokens` non-trivia tokens and record them as a single token of `kind`.
    #[inline]
    #[track_caller]
    pub fn composite_token(&mut self, kind: S, n_input_tokens: u32) {
        self.tokens.advance_n(n_input_tokens as usize);
        self.events.composite_token(kind, n_input_tokens);
    }

    /// Consume the current non-trivia token (if any), recording it with its own `Syntax` kind.
    #[inline]
    pub fn bump(&mut self) -> Option<S> {
        let kind = self.tokens.advance()?.kind();
        self.events.token(kind);
        Some(kind)
    }

    /// If the current token has `kind`, consume it, record an event for it, and return `true`.
    #[inline]
    pub fn eat(&mut self, kind: S) -> bool {
        if self.tokens.at(kind) {
            self.token(kind);
            true
        } else {
            false
        }
    }

    /// If the upcoming tokens match `kinds` with no intervening trivia or byte gaps, consume them
    /// as a single composite token of `as_kind` and return `true`.
    #[inline]
    pub fn eat_joined(&mut self, kinds: &[S], as_kind: S) -> bool {
        if self.tokens.at_joined(kinds) {
            let n = u32::try_from(kinds.len()).expect("composite token count exceeded u32::MAX");
            self.composite_token(as_kind, n);
            true
        } else {
            false
        }
    }

    /// Capture a synchronized checkpoint of both the token cursor and the event buffer.
    #[inline]
    pub fn checkpoint(&self) -> CursorCheckpoint {
        CursorCheckpoint {
            tokens: self.tokens.checkpoint(),
            events: self.events.checkpoint(),
        }
    }

    /// Restore both the token cursor and the event buffer to `checkpoint`.
    #[inline]
    #[track_caller]
    pub fn rewind(&mut self, checkpoint: CursorCheckpoint) {
        self.tokens.rewind(checkpoint.tokens);
        self.events.rewind(checkpoint.events);
    }

    /// Consume the cursor and return its [`EventBuffer`].
    #[inline]
    pub fn into_events(self) -> EventBuffer<S> {
        self.events
    }

    /// Consume the cursor and return its underlying [`TokenCursor`] and [`EventBuffer`].
    #[inline]
    pub fn into_parts(self) -> (TokenCursor<'input, S, T>, EventBuffer<S>) {
        (self.tokens, self.events)
    }

    /// Consume the cursor and build a [`GreenNode`] (along with its [`NodeCache`]) using the
    /// borrowed input text and raw token slice.
    pub fn build<A: TriviaAttachment<S> + ?Sized>(
        mut self,
        is_trivia: impl Fn(S) -> bool,
        attacher: &A,
    ) -> (GreenNode, NodeCache<'static, TokenInterner>) {
        TreeBuilder::new(self.tokens.input(), self.tokens.raw_tokens(), is_trivia).build(&mut self.events, attacher)
    }

    /// Consume the cursor and build a [`GreenNode`] using an existing [`NodeCache`].
    pub fn build_with_cache<A, I>(
        mut self,
        is_trivia: impl Fn(S) -> bool,
        attacher: &A,
        cache: &mut NodeCache<'_, I>,
    ) -> GreenNode
    where
        A: TriviaAttachment<S> + ?Sized,
        I: Interner<TokenKey>,
    {
        TreeBuilder::new(self.tokens.input(), self.tokens.raw_tokens(), is_trivia)
            .build_with_cache(&mut self.events, attacher, cache)
    }
}

impl<'input, S: Syntax, T> Deref for EventCursor<'input, S, T> {
    type Target = TokenCursor<'input, S, T>;

    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.tokens
    }
}

impl<S: Syntax, T> AsRef<EventBuffer<S>> for EventCursor<'_, S, T> {
    #[inline]
    fn as_ref(&self) -> &EventBuffer<S> {
        &self.events
    }
}

impl<S: Syntax, T> AsMut<EventBuffer<S>> for EventCursor<'_, S, T> {
    #[inline]
    fn as_mut(&mut self) -> &mut EventBuffer<S> {
        &mut self.events
    }
}

#[cfg(test)]
mod tests {
    use alloc::vec;

    use cstree::testing::TestSyntaxKind::{self, *};

    use crate::events::ResolvedEvent;

    use super::*;

    fn is_ws(kind: TestSyntaxKind) -> bool {
        kind == Whitespace
    }

    #[test]
    fn token_cursor_lookahead_text_and_adjacency() {
        let input = "foo ++ 42";
        let tokens = [
            (Identifier, "foo"),
            (Whitespace, " "),
            (Plus, "+"),
            (Plus, "+"),
            (Whitespace, " "),
            (Int, "42"),
        ];

        let mut cursor = TokenCursor::new(input, &tokens, is_ws);
        assert_eq!(cursor.remaining(), 4);
        assert!(!cursor.is_eof());
        assert_eq!(cursor.current_kind(), Some(Identifier));
        assert_eq!(cursor.current_text(), Some("foo"));
        assert_eq!(cursor.current_range(), Some(TextRange::new(0.into(), 3.into())));
        assert!(!cursor.is_joined_to_next(0)); // followed by whitespace

        assert_eq!(cursor.peek_kind(1), Some(Plus));
        assert!(cursor.is_joined_to_next(1)); // "+" immediately followed by "+"
        assert!(cursor.nth_at_joined(1, &[Plus, Plus]));
        assert!(!cursor.nth_at_joined(0, &[Identifier, Plus]));

        cursor.advance();
        assert_eq!(cursor.furthest_offset(), TextSize::new(3));
        assert!(cursor.at_joined(&[Plus, Plus]));

        cursor.advance_n(2);
        assert_eq!(cursor.current_kind(), Some(Int));
        assert_eq!(cursor.current_text(), Some("42"));
        assert_eq!(cursor.offset(), TextSize::new(7));

        cursor.advance();
        assert!(cursor.is_eof());
        assert_eq!(cursor.offset(), TextSize::new(9));
        assert_eq!(cursor.furthest_offset(), TextSize::new(9));
    }

    #[test]
    fn event_cursor_checkpoint_rewinds_tokens_and_events_together() {
        let input = "1 + 2";
        let tokens = [
            (Int, TextRange::new(0.into(), 1.into())),
            (Whitespace, TextRange::new(1.into(), 2.into())),
            (Plus, TextRange::new(2.into(), 3.into())),
            (Whitespace, TextRange::new(3.into(), 4.into())),
            (Int, TextRange::new(4.into(), 5.into())),
        ];

        let mut cursor = EventCursor::new(input, &tokens, is_ws);
        let root = cursor.enter_node(Root);

        let lhs = cursor.enter_node(Int);
        assert!(cursor.eat(Int));
        let lhs = lhs.complete(&mut cursor);
        assert_eq!(lhs.kind(&cursor), Int);

        let cp = cursor.checkpoint();

        // Speculatively wrap `lhs` and consume `+` and `2`, then rewind
        let spec = lhs.precede(&mut cursor, Operation);
        assert!(cursor.eat(Plus));
        assert_eq!(cursor.bump(), Some(Int));
        spec.complete(&mut cursor);
        assert!(cursor.is_eof());

        cursor.rewind(cp);
        assert_eq!(cursor.current_kind(), Some(Plus));
        assert_eq!(cursor.current_text(), Some("+"));

        // Now parse a different branch after rewinding
        assert_eq!(cursor.bump(), Some(Plus));
        assert_eq!(cursor.bump(), Some(Int));
        root.complete(&mut cursor);

        let events = cursor.into_events();
        events.assert_complete();
        assert_eq!(
            events.into_resolved(),
            vec![
                ResolvedEvent::Enter { kind: Root },
                ResolvedEvent::Enter { kind: Int },
                ResolvedEvent::Token {
                    kind:           Int,
                    n_input_tokens: 1,
                },
                ResolvedEvent::Exit,
                ResolvedEvent::Token {
                    kind:           Plus,
                    n_input_tokens: 1,
                },
                ResolvedEvent::Token {
                    kind:           Int,
                    n_input_tokens: 1,
                },
                ResolvedEvent::Exit,
            ]
        );
    }

    #[test]
    fn event_cursor_eat_joined() {
        let input = "++ +";
        let tokens = [
            (Plus, TextSize::new(1)),
            (Plus, TextSize::new(1)),
            (Whitespace, TextSize::new(1)),
            (Plus, TextSize::new(1)),
        ];

        let mut cursor = EventCursor::new(input, &tokens, is_ws);
        let root = cursor.enter_node(Root);
        assert!(cursor.eat_joined(&[Plus, Plus], Operation));
        assert!(!cursor.eat_joined(&[Plus, Plus], Operation));
        assert!(cursor.eat(Plus));
        assert!(cursor.is_eof());
        root.complete(&mut cursor);

        assert_eq!(
            cursor.into_events().into_resolved(),
            vec![
                ResolvedEvent::Enter { kind: Root },
                ResolvedEvent::Token {
                    kind:           Operation,
                    n_input_tokens: 2,
                },
                ResolvedEvent::Token {
                    kind:           Plus,
                    n_input_tokens: 1,
                },
                ResolvedEvent::Exit,
            ]
        );
    }
}
