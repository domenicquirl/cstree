#![no_std]
#![forbid(missing_debug_implementations, unconditional_recursion)]
#![deny(unsafe_code, future_incompatible)]
#![warn(missing_docs)]
#![doc(html_root_url = "https://docs.rs/cstree_event/0.15.0")]

//! Event-based parsing utilities built around [`cstree`].
//!
//! `cstree_event` provides three small, composable building blocks for writing hand-written
//! recursive-descent or Pratt parsers that construct lossless concrete syntax trees:
//!
//! 1. [`EventBuffer`] + fluent [`EnteredNode`] / [`CompletedNode`] handles for recording flat parsing events with
//!    retroactive wrapping (`precede`) and sound speculative backtracking (`checkpoint` / `rewind_to`).
//! 2. [`TokenCursor`] and [`EventCursor`] for slice-backed, trivia-skipping lookahead, zero-copy source text slicing,
//!    token adjacency checks (`at_joined`), and synchronized token+event checkpoints.
//! 3. [`TreeBuilder`] and [`TriviaAttachment`] for replaying resolved events against the original raw token slice into
//!    a [`cstree::build::GreenNodeBuilder`], attaching comments/trivia to their target nodes (with support for
//!    wrapper-node forwarding via [`TriviaAttachment::forwards_trivia`]).

extern crate alloc;

pub mod events;
pub mod parsing;

pub use crate::{
    events::{CompletedNode, EnteredNode, Event, EventBuffer, EventCheckpoint, EventSource, ResolvedEvent},
    parsing::{
        CursorCheckpoint,
        EventCursor,
        FnAttacher,
        NoopAttacher,
        RawToken,
        TokenCheckpoint,
        TokenCursor,
        TreeBuilder,
        TriviaAttachment,
        TriviaToken,
    },
};
