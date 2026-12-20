//! Token cursors, trivia attachment policies, and green-tree construction from event buffers.

use alloc::boxed::Box;
use core::fmt;

use cstree::{Syntax, text::TextRange};

mod builder;
pub use builder::TreeBuilder;
mod cursor;
pub use cursor::{CursorCheckpoint, EventCursor, RawToken, TokenCheckpoint, TokenCursor};

/// A single trivia token (such as whitespace or a comment) presented to [`TriviaAttachment`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TriviaToken<'input, S: Syntax> {
    /// Syntax kind of the trivia token.
    pub kind:  S,
    /// Source text slice covered by this trivia token.
    pub text:  &'input str,
    /// Byte range of this trivia token in the input text.
    pub range: TextRange,
}

/// Policy controlling how trivia tokens (whitespace, comments) between syntax nodes are
/// distributed between surrounding nodes and newly entered nodes.
pub trait TriviaAttachment<S: Syntax> {
    /// Given the slice of trivia tokens immediately preceding a new node of `kind` (in source
    /// order), return how many trailing trivia tokens (counted from the **end** of `trivias`)
    /// should be placed *inside* the new node.
    ///
    /// Any return value greater than `trivias.len()` is clamped to `trivias.len()`.
    fn trivias_to_attach(&self, kind: S, trivias: &[TriviaToken<'_, S>]) -> usize;

    /// Return `true` for structural wrapper nodes (such as `ItemList`, `Block`, or
    /// `ContainerContent`) that should not consume or attach leading trivia themselves.
    ///
    /// Doing so enters the wrapper node immediately and defers the trivia attachment decision
    /// (via [`trivias_to_attach`](Self::trivias_to_attach)) to the next non-forwarding child node.
    fn forwards_trivia(&self, #[allow(unused)] kind: S) -> bool {
        false
    }
}

/// A [`TriviaAttachment`] policy that never attaches leading trivia to nodes.
#[derive(Debug, Default, Clone, Copy)]
pub struct NoopAttacher;

impl<S: Syntax> TriviaAttachment<S> for NoopAttacher {
    #[inline]
    fn trivias_to_attach(&self, _kind: S, _trivias: &[TriviaToken<'_, S>]) -> usize {
        0
    }
}

/// Adapter turning a closure `Fn(S, &[TriviaToken<'_, S>]) -> usize` into a [`TriviaAttachment`].
#[derive(Clone, Copy)]
pub struct FnAttacher<F>(pub F);

impl<F> fmt::Debug for FnAttacher<F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("FnAttacher").field(&"<fn>").finish()
    }
}

impl<S, F> TriviaAttachment<S> for FnAttacher<F>
where
    S: Syntax,
    F: Fn(S, &[TriviaToken<'_, S>]) -> usize,
{
    #[inline]
    fn trivias_to_attach(&self, kind: S, trivias: &[TriviaToken<'_, S>]) -> usize {
        (self.0)(kind, trivias)
    }
}

impl<S: Syntax, A: TriviaAttachment<S> + ?Sized> TriviaAttachment<S> for &A {
    #[inline]
    fn trivias_to_attach(&self, kind: S, trivias: &[TriviaToken<'_, S>]) -> usize {
        A::trivias_to_attach(self, kind, trivias)
    }

    #[inline]
    fn forwards_trivia(&self, kind: S) -> bool {
        A::forwards_trivia(self, kind)
    }
}

impl<S: Syntax, A: TriviaAttachment<S> + ?Sized> TriviaAttachment<S> for Box<A> {
    #[inline]
    fn trivias_to_attach(&self, kind: S, trivias: &[TriviaToken<'_, S>]) -> usize {
        A::trivias_to_attach(self, kind, trivias)
    }

    #[inline]
    fn forwards_trivia(&self, kind: S) -> bool {
        A::forwards_trivia(self, kind)
    }
}
