//! Flat event recording, retroactive node wrapping, and checkpoint/rewind primitives.

use alloc::{collections::VecDeque, vec::Vec};
use core::{marker::PhantomData, mem, num::NonZeroU32};

use cstree::Syntax;

/// A raw parsing event recorded in an [`EventBuffer`].
///
/// Events represent a flat, mutable log of tree construction operations produced during parsing.
/// Because left-recursive constructs may retroactively wrap already-completed nodes via
/// [`CompletedNode::precede`], raw [`Event::Enter`] variants can carry a relative `preceded_by`
/// offset pointing forward to a parent [`Event::Enter`]. Call [`resolve_events`] or
/// [`EventBuffer::resolve`] to obtain a forward-only sequence of [`ResolvedEvent`]s.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum Event<S: Syntax> {
    /// Start of a syntax node, optionally preceded by a parent node recorded later in the buffer.
    Enter {
        /// Syntax kind of the entered node.
        kind:        S,
        /// Relative forward offset in the event slice to a parent `Enter` created by
        /// [`CompletedNode::precede`].
        preceded_by: Option<NonZeroU32>,
    },
    /// End of the most recently entered syntax node.
    Exit,
    /// A syntax token glued from `n_input_tokens` raw lexer tokens.
    Token {
        /// Syntax kind of the emitted token.
        kind: S,
        /// Number of raw lexer tokens consumed to form this syntax token.
        n_input_tokens: u32,
    },
    /// Slot reserved for an in-progress or abandoned node; skipped during resolution.
    #[doc(hidden)]
    Placeholder,
}

/// A resolved, forward-only tree construction event.
///
/// Produced by [`EventBuffer::resolve`] / [`resolve_events`] after reordering any
/// [`CompletedNode::precede`] chains and stripping abandoned [`Event::Placeholder`] slots.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ResolvedEvent<S: Syntax> {
    /// Start a new syntax node of the given `kind`.
    Enter {
        /// Syntax kind of the node to enter.
        kind: S,
    },
    /// Finish the current syntax node.
    Exit,
    /// Emit a token of `kind` spanning `n_input_tokens` raw lexer tokens.
    Token {
        /// Syntax kind of the token to emit.
        kind: S,
        /// Number of raw lexer tokens consumed to form this syntax token.
        n_input_tokens: u32,
    },
}

/// A mutable source of raw [`Event`]s that can be resolved into a tree.
pub trait EventSource {
    /// Syntax kind enum stored in this event source.
    type Syntax: Syntax;
    /// Borrow the underlying raw events mutably for in-place resolution.
    fn events_mut(&mut self) -> &mut [Event<Self::Syntax>];
}

impl<S: Syntax> EventSource for Vec<Event<S>> {
    type Syntax = S;

    fn events_mut(&mut self) -> &mut [Event<S>] {
        self.as_mut_slice()
    }
}

impl<S: Syntax> EventSource for VecDeque<Event<S>> {
    type Syntax = S;

    fn events_mut(&mut self) -> &mut [Event<S>] {
        self.make_contiguous()
    }
}

impl<S: Syntax> EventSource for [Event<S>] {
    type Syntax = S;

    fn events_mut(&mut self) -> &mut [Event<S>] {
        self
    }
}

/// Resolve a slice of raw [`Event`]s in place, invoking `on_event` for each [`ResolvedEvent`]
/// in true pre-order DFS order.
///
/// This replaces consumed events in `events` with [`Event::Placeholder`].
pub fn resolve_events<S: Syntax>(events: &mut [Event<S>], mut on_event: impl FnMut(ResolvedEvent<S>)) {
    let mut preceded_nodes = Vec::new();

    for i in 0..events.len() {
        match mem::replace(&mut events[i], Event::Placeholder) {
            Event::Placeholder => {}
            Event::Enter { kind, preceded_by } => {
                preceded_nodes.push(kind);

                let mut idx = i;
                let mut preceded_by = preceded_by;
                while let Some(rel_diff) = preceded_by {
                    idx += rel_diff.get() as usize;
                    preceded_by = match mem::replace(&mut events[idx], Event::Placeholder) {
                        Event::Enter { kind, preceded_by } => {
                            preceded_nodes.push(kind);
                            preceded_by
                        }
                        // A `precede`d node that was abandoned or dropped without completing
                        // leaves a `Placeholder` at the end of the chain; skip it cleanly.
                        Event::Placeholder => break,
                        _ => unreachable!("`preceded_by` must point to an `Enter` or `Placeholder` event"),
                    };
                }

                for kind in preceded_nodes.drain(..).rev() {
                    on_event(ResolvedEvent::Enter { kind });
                }
            }
            Event::Exit => on_event(ResolvedEvent::Exit),
            Event::Token { kind, n_input_tokens } => {
                on_event(ResolvedEvent::Token { kind, n_input_tokens });
            }
        }
    }
}

/// A snapshot of an [`EventBuffer`]'s state that can be restored via [`EventBuffer::rewind_to`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EventCheckpoint {
    event_len: usize,
    undo_len:  usize,
}

/// Flat buffer of parsing [`Event`]s supporting retroactive wrapping ([`CompletedNode::precede`])
/// and speculative backtracking ([`EventBuffer::checkpoint`] / [`EventBuffer::rewind_to`]).
#[derive(Debug)]
pub struct EventBuffer<S: Syntax> {
    events:       Vec<Event<S>>,
    /// Indices of `Event::Enter` entries whose `preceded_by` field was set by `precede`,
    /// allowing `rewind_to` and `discard` to cleanly undo forward-parent links.
    precede_undo: Vec<u32>,
}

impl<S: Syntax> Default for EventBuffer<S> {
    fn default() -> Self {
        Self::new()
    }
}

impl<S: Syntax> EventBuffer<S> {
    /// Create a new, empty event buffer.
    pub fn new() -> Self {
        Self {
            events:       Vec::new(),
            precede_undo: Vec::new(),
        }
    }

    /// Create a new event buffer with pre-allocated capacity for `capacity` events.
    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            events:       Vec::with_capacity(capacity),
            precede_undo: Vec::new(),
        }
    }

    /// Number of raw event slots currently recorded (including placeholders).
    #[inline]
    pub fn len(&self) -> usize {
        self.events.len()
    }

    /// Returns `true` if no events have been recorded yet.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.events.is_empty()
    }

    /// View the raw events currently stored in the buffer.
    #[inline]
    pub fn events(&self) -> &[Event<S>] {
        &self.events
    }

    /// Reserve a slot for a new syntax node of the given `kind`.
    ///
    /// Call [`EnteredNode::complete`], [`EnteredNode::complete_as`], [`EnteredNode::abandon`],
    /// or [`EnteredNode::discard`] on the returned handle. If the handle is dropped without
    /// completing (for example on an early `?` return), its slot remains a harmless placeholder.
    #[inline]
    pub fn enter_node(&mut self, kind: S) -> EnteredNode<S> {
        let idx = self.events.len();
        let undo_len = self.precede_undo.len();
        self.events.push(Event::Placeholder);
        EnteredNode {
            idx,
            undo_len,
            kind,
            preceded_child: None,
        }
    }

    /// Record a token matching a single raw lexer token.
    ///
    /// If the parser glued multiple raw lexer tokens into one syntax token (such as `<=` or `>>`),
    /// use [`composite_token`](Self::composite_token) instead.
    #[inline]
    pub fn token(&mut self, kind: S) {
        self.composite_token(kind, 1);
    }

    /// Record a token composed of `n_input_tokens` consecutive raw lexer tokens.
    #[inline]
    pub fn composite_token(&mut self, kind: S, n_input_tokens: u32) {
        self.events.push(Event::Token { kind, n_input_tokens });
    }

    /// Capture a checkpoint that can later be passed to [`rewind_to`](Self::rewind_to) to discard
    /// all events (including any [`CompletedNode::precede`] links) recorded since this point.
    #[inline]
    pub fn checkpoint(&self) -> EventCheckpoint {
        EventCheckpoint {
            event_len: self.events.len(),
            undo_len:  self.precede_undo.len(),
        }
    }

    /// Restore the buffer to the state captured by `checkpoint`.
    ///
    /// Truncates all events emitted since `checkpoint` and clears any `preceded_by` links
    /// attached to earlier nodes after `checkpoint` was taken.
    ///
    /// # Panics
    /// Panics if the buffer has already been rewound past `checkpoint`.
    #[track_caller]
    pub fn rewind_to(&mut self, checkpoint: EventCheckpoint) {
        assert!(
            checkpoint.event_len <= self.events.len(),
            "checkpoint is no longer valid (buffer was already rewound past it)"
        );
        assert!(
            checkpoint.undo_len <= self.precede_undo.len(),
            "checkpoint is no longer valid (buffer was already rewound past it)"
        );

        for child_idx in self.precede_undo.drain(checkpoint.undo_len..).rev() {
            let child_idx = child_idx as usize;
            if child_idx < checkpoint.event_len
                && let Event::Enter { preceded_by, .. } = &mut self.events[child_idx]
            {
                *preceded_by = None;
            }
        }
        self.events.truncate(checkpoint.event_len);
    }

    /// Resolve all recorded events in place, passing each [`ResolvedEvent`] to `on_event`.
    #[inline]
    pub fn resolve(&mut self, on_event: impl FnMut(ResolvedEvent<S>)) {
        resolve_events(&mut self.events, on_event);
    }

    /// Consume the buffer and collect its resolved forward-only [`ResolvedEvent`]s.
    pub fn into_resolved(mut self) -> Vec<ResolvedEvent<S>> {
        let mut resolved = Vec::with_capacity(self.events.len());
        self.resolve(|event| resolved.push(event));
        resolved
    }

    /// Verify that the buffered events form a single balanced root tree.
    ///
    /// # Panics
    /// Panics if the buffer contains no `Enter` events or if `Enter` and `Exit` events are not
    /// balanced around a single root node.
    #[track_caller]
    pub fn assert_complete(&self) {
        let mut enters = 0usize;
        let mut exits = 0usize;
        for event in &self.events {
            match event {
                Event::Enter { .. } => enters += 1,
                Event::Exit => exits += 1,
                Event::Token { .. } | Event::Placeholder => {}
            }
        }
        assert!(enters > 0, "event buffer does not contain any completed `Enter` events");
        assert_eq!(
            enters, exits,
            "unbalanced event buffer: {enters} `Enter` events vs {exits} `Exit` events"
        );
    }

    /// Consume the buffer and return the underlying raw event vector.
    #[inline]
    pub fn into_inner(self) -> Vec<Event<S>> {
        self.events
    }
}

impl<S: Syntax> AsRef<EventBuffer<S>> for EventBuffer<S> {
    #[inline]
    fn as_ref(&self) -> &EventBuffer<S> {
        self
    }
}

impl<S: Syntax> AsMut<EventBuffer<S>> for EventBuffer<S> {
    #[inline]
    fn as_mut(&mut self) -> &mut EventBuffer<S> {
        self
    }
}

impl<S: Syntax> EventSource for EventBuffer<S> {
    type Syntax = S;

    fn events_mut(&mut self) -> &mut [Event<S>] {
        self.events.as_mut_slice()
    }
}

impl<S: Syntax> AsRef<[Event<S>]> for EventBuffer<S> {
    fn as_ref(&self) -> &[Event<S>] {
        self.events.as_ref()
    }
}

impl<S: Syntax> AsMut<[Event<S>]> for EventBuffer<S> {
    fn as_mut(&mut self) -> &mut [Event<S>] {
        self.events.as_mut()
    }
}

/// Handle to an in-progress syntax node created by [`EventBuffer::enter_node`] or
/// [`CompletedNode::precede`].
///
/// Methods on `EnteredNode` accept any `&mut impl AsMut<EventBuffer<S>>`, so you can pass either
/// `&mut self.events` or `self` directly (by implementing `AsMut<EventBuffer<MySyntax>>` on your
/// parser).
///
/// Dropping an `EnteredNode` without calling [`complete`](Self::complete) leaves its reserved slot
/// as a harmless placeholder (equivalent to [`abandon`](Self::abandon)), so propagating errors via
/// `?` will never panic or corrupt the event stream.
#[must_use = "an entered node should be completed, abandoned, or discarded"]
#[derive(Debug)]
pub struct EnteredNode<S: Syntax> {
    idx: usize,
    undo_len: usize,
    kind: S,
    preceded_child: Option<usize>,
}

impl<S: Syntax> EnteredNode<S> {
    /// Returns the `Syntax` kind currently assigned to this entered node.
    #[inline]
    pub fn kind(&self) -> S {
        self.kind
    }

    /// Finish this node with the kind originally passed to [`EventBuffer::enter_node`] or
    /// [`CompletedNode::precede`].
    #[inline]
    #[track_caller]
    pub fn complete<B: AsMut<EventBuffer<S>> + ?Sized>(self, buffer: &mut B) -> CompletedNode<S> {
        let kind = self.kind;
        self.complete_as(buffer, kind)
    }

    /// Finish this node, overriding its kind with `with_kind`.
    #[track_caller]
    pub fn complete_as<B: AsMut<EventBuffer<S>> + ?Sized>(self, buffer: &mut B, with_kind: S) -> CompletedNode<S> {
        let buf = buffer.as_mut();
        debug_assert!(
            matches!(buf.events.get(self.idx), Some(Event::Placeholder)),
            "entered node slot must be a `Placeholder`"
        );
        buf.events[self.idx] = Event::Enter {
            kind:        with_kind,
            preceded_by: None,
        };
        buf.events.push(Event::Exit);
        CompletedNode {
            pos:     self.idx,
            _syntax: PhantomData,
        }
    }

    /// Delete this entered node and all events (including `precede` links) recorded since it was
    /// entered.
    #[inline]
    #[track_caller]
    pub fn discard<B: AsMut<EventBuffer<S>> + ?Sized>(self, buffer: &mut B) {
        buffer.as_mut().rewind_to(EventCheckpoint {
            event_len: self.idx,
            undo_len:  self.undo_len,
        });
    }

    /// Skip this node without removing any of its children, which become children of the
    /// surrounding node instead.
    #[track_caller]
    pub fn abandon<B: AsMut<EventBuffer<S>> + ?Sized>(self, buffer: &mut B) {
        let buf = buffer.as_mut();
        if let Some(child_idx) = self.preceded_child {
            if let Some(Event::Enter { preceded_by, .. }) = buf.events.get_mut(child_idx) {
                *preceded_by = None;
            }
            if buf.precede_undo.len() == self.undo_len + 1 && buf.precede_undo[self.undo_len] == child_idx as u32 {
                buf.precede_undo.pop();
            }
        }
        if self.idx + 1 == buf.events.len() {
            // Avoid keeping a trailing placeholder when nothing followed this node.
            buf.events.pop();
        }
    }
}

/// Handle to a finished syntax node returned by [`EnteredNode::complete`] or
/// [`EnteredNode::complete_as`].
///
/// Can be retroactively wrapped in a parent node via [`precede`](Self::precede) or inspected via
/// [`kind`](Self::kind).
#[derive(Debug)]
pub struct CompletedNode<S: Syntax> {
    pos:     usize,
    _syntax: PhantomData<S>,
}

impl<S: Syntax> CompletedNode<S> {
    /// Start a new parent node of `kind` that retroactively wraps `self` (and any subsequent
    /// events emitted until the returned [`EnteredNode`] is completed).
    #[track_caller]
    pub fn precede<B: AsMut<EventBuffer<S>> + ?Sized>(self, buffer: &mut B, kind: S) -> EnteredNode<S> {
        let buf = buffer.as_mut();
        let undo_len = buf.precede_undo.len();
        let new_idx = buf.events.len();
        let rel_diff = u32::try_from(new_idx - self.pos).expect("event buffer length exceeded u32::MAX");
        let offset = NonZeroU32::new(rel_diff).expect("preceding node must follow preceded node");

        match &mut buf.events[self.pos] {
            Event::Enter { preceded_by, .. } => {
                debug_assert!(preceded_by.is_none(), "node was already preceded");
                *preceded_by = Some(offset);
            }
            _ => panic!("tried to precede an event that was not `Enter`"),
        }

        buf.precede_undo
            .push(u32::try_from(self.pos).expect("event index exceeded u32::MAX"));
        buf.events.push(Event::Placeholder);

        EnteredNode {
            idx: new_idx,
            undo_len,
            kind,
            preceded_child: Some(self.pos),
        }
    }

    /// Returns the `Syntax` kind of this completed node.
    #[inline]
    #[track_caller]
    pub fn kind<B: AsRef<EventBuffer<S>> + ?Sized>(&self, buffer: &B) -> S {
        match &buffer.as_ref().events[self.pos] {
            Event::Enter { kind, .. } => *kind,
            _ => panic!("tried to get the kind of an event that was not `Enter`"),
        }
    }
}

#[cfg(test)]
mod tests {
    use alloc::vec;
    use core::{mem::size_of, num::NonZeroU32, ops::Deref};

    use cstree::testing::TestSyntaxKind;

    use super::*;

    #[test]
    fn event_size_canary() {
        // For a `#[repr(u32)]` syntax kind, `Event` is 12 bytes (tag + 4-byte kind + 4-byte payload),
        // down from 24 bytes when using `usize`.
        assert_eq!(size_of::<Event<TestSyntaxKind>>(), 12);
    }

    #[test]
    fn basic() {
        let mut events = EventBuffer::with_capacity(10);
        assert!(events.is_empty());
        let root = events.enter_node(TestSyntaxKind::Root);
        events.token(TestSyntaxKind::Float);
        let done = root.complete(&mut events);
        assert_eq!(done.kind(&events), TestSyntaxKind::Root);
        assert_eq!(events.len(), 3);
        events.assert_complete();
        assert_eq!(
            events.into_resolved(),
            vec![
                ResolvedEvent::Enter {
                    kind: TestSyntaxKind::Root,
                },
                ResolvedEvent::Token {
                    kind: TestSyntaxKind::Float,
                    n_input_tokens: 1,
                },
                ResolvedEvent::Exit,
            ]
        );
    }

    #[test]
    fn discard() {
        let mut events = EventBuffer::with_capacity(10);
        let root = events.enter_node(TestSyntaxKind::Root);
        let inner = events.enter_node(TestSyntaxKind::Operation);
        events.token(TestSyntaxKind::Float);
        inner.discard(&mut events);
        root.complete(&mut events);
        assert_eq!(events.len(), 2);
        assert_eq!(
            events.events()[0],
            Event::Enter {
                kind:        TestSyntaxKind::Root,
                preceded_by: None,
            }
        );
        events.assert_complete();
    }

    #[test]
    fn abandon() {
        let mut events = EventBuffer::with_capacity(10);
        let root = events.enter_node(TestSyntaxKind::Root);
        let inner = events.enter_node(TestSyntaxKind::Operation);
        events.token(TestSyntaxKind::Float);
        inner.abandon(&mut events);
        root.complete(&mut events);
        assert_eq!(events.len(), 4);
        assert_eq!(events.events()[1], Event::Placeholder);
        events.assert_complete();
        assert_eq!(
            events.into_resolved(),
            vec![
                ResolvedEvent::Enter {
                    kind: TestSyntaxKind::Root,
                },
                ResolvedEvent::Token {
                    kind: TestSyntaxKind::Float,
                    n_input_tokens: 1,
                },
                ResolvedEvent::Exit,
            ]
        );
    }

    #[test]
    fn drop_without_complete_does_not_panic_or_unbalance() {
        fn fallible_parse(events: &mut EventBuffer<TestSyntaxKind>) -> Result<(), ()> {
            let _inner = events.enter_node(TestSyntaxKind::Operation);
            events.token(TestSyntaxKind::Float);
            Err(())
        }

        let mut events = EventBuffer::new();
        let root = events.enter_node(TestSyntaxKind::Root);
        assert!(fallible_parse(&mut events).is_err());
        root.complete(&mut events);
        events.assert_complete();
        assert_eq!(
            events.into_resolved(),
            vec![
                ResolvedEvent::Enter {
                    kind: TestSyntaxKind::Root,
                },
                ResolvedEvent::Token {
                    kind: TestSyntaxKind::Float,
                    n_input_tokens: 1,
                },
                ResolvedEvent::Exit,
            ]
        );
    }

    #[test]
    fn complete_as() {
        let mut events = EventBuffer::with_capacity(10);
        let root = events.enter_node(TestSyntaxKind::Root);
        events.token(TestSyntaxKind::Float);
        let done = root.complete_as(&mut events, TestSyntaxKind::Operation);
        assert_eq!(done.kind(&events), TestSyntaxKind::Operation);
        assert_eq!(events.len(), 3);
        assert_eq!(
            events.events()[0],
            Event::Enter {
                kind:        TestSyntaxKind::Operation,
                preceded_by: None,
            }
        );
        events.assert_complete();
    }

    #[test]
    fn precede() {
        let mut events = EventBuffer::with_capacity(10);
        let op = events.enter_node(TestSyntaxKind::Operation);
        events.token(TestSyntaxKind::Float);
        let node = op.complete(&mut events);
        let root = node.precede(&mut events, TestSyntaxKind::Root);
        root.complete(&mut events);
        assert_eq!(events.len(), 5);
        assert_eq!(
            events.events()[0],
            Event::Enter {
                kind:        TestSyntaxKind::Operation,
                preceded_by: Some(NonZeroU32::new(3).unwrap()),
            }
        );
        assert_eq!(
            events.events()[3],
            Event::Enter {
                kind:        TestSyntaxKind::Root,
                preceded_by: None,
            }
        );
        events.assert_complete();
        assert_eq!(
            events.into_resolved(),
            vec![
                ResolvedEvent::Enter {
                    kind: TestSyntaxKind::Root,
                },
                ResolvedEvent::Enter {
                    kind: TestSyntaxKind::Operation,
                },
                ResolvedEvent::Token {
                    kind: TestSyntaxKind::Float,
                    n_input_tokens: 1,
                },
                ResolvedEvent::Exit,
                ResolvedEvent::Exit,
            ]
        );
    }

    #[test]
    fn precede_then_abandon_and_drop() {
        // Explicit abandon
        let mut events = EventBuffer::new();
        let root = events.enter_node(TestSyntaxKind::Root);
        let lhs = events.enter_node(TestSyntaxKind::Int);
        events.token(TestSyntaxKind::Int);
        let lhs = lhs.complete(&mut events);
        let op = lhs.precede(&mut events, TestSyntaxKind::Operation);
        op.abandon(&mut events);
        root.complete(&mut events);
        events.assert_complete();
        assert_eq!(
            events.into_resolved(),
            vec![
                ResolvedEvent::Enter {
                    kind: TestSyntaxKind::Root,
                },
                ResolvedEvent::Enter {
                    kind: TestSyntaxKind::Int,
                },
                ResolvedEvent::Token {
                    kind: TestSyntaxKind::Int,
                    n_input_tokens: 1,
                },
                ResolvedEvent::Exit,
                ResolvedEvent::Exit,
            ]
        );

        // Implicit drop (e.g. `?` early return)
        let mut events = EventBuffer::new();
        let root = events.enter_node(TestSyntaxKind::Root);
        let lhs = events.enter_node(TestSyntaxKind::Int);
        events.token(TestSyntaxKind::Int);
        let lhs = lhs.complete(&mut events);
        let op = lhs.precede(&mut events, TestSyntaxKind::Operation);
        drop(op);
        root.complete(&mut events);
        events.assert_complete();
        assert_eq!(
            events.into_resolved(),
            vec![
                ResolvedEvent::Enter {
                    kind: TestSyntaxKind::Root,
                },
                ResolvedEvent::Enter {
                    kind: TestSyntaxKind::Int,
                },
                ResolvedEvent::Token {
                    kind: TestSyntaxKind::Int,
                    n_input_tokens: 1,
                },
                ResolvedEvent::Exit,
                ResolvedEvent::Exit,
            ]
        );
    }

    #[test]
    fn precede_then_discard_restores_preceded_by() {
        let mut events = EventBuffer::new();
        let root = events.enter_node(TestSyntaxKind::Root);
        let lhs = events.enter_node(TestSyntaxKind::Int);
        events.token(TestSyntaxKind::Int);
        let lhs = lhs.complete(&mut events);

        let op = lhs.precede(&mut events, TestSyntaxKind::Operation);
        events.token(TestSyntaxKind::Plus);
        op.discard(&mut events);

        root.complete(&mut events);
        events.assert_complete();
        assert_eq!(
            events.into_resolved(),
            vec![
                ResolvedEvent::Enter {
                    kind: TestSyntaxKind::Root,
                },
                ResolvedEvent::Enter {
                    kind: TestSyntaxKind::Int,
                },
                ResolvedEvent::Token {
                    kind: TestSyntaxKind::Int,
                    n_input_tokens: 1,
                },
                ResolvedEvent::Exit,
                ResolvedEvent::Exit,
            ]
        );
    }

    #[test]
    fn checkpoint_and_rewind_across_nested_precede() {
        let mut events = EventBuffer::new();
        let root = events.enter_node(TestSyntaxKind::Root);

        let lhs = events.enter_node(TestSyntaxKind::Int);
        events.token(TestSyntaxKind::Int);
        let lhs = lhs.complete(&mut events);

        // First precede BEFORE checkpoint
        let outer = lhs.precede(&mut events, TestSyntaxKind::Operation);
        events.token(TestSyntaxKind::Plus);
        let outer = outer.complete(&mut events);

        let cp = events.checkpoint();

        // Speculative second precede AFTER checkpoint
        let spec = outer.precede(&mut events, TestSyntaxKind::Operation);
        events.token(TestSyntaxKind::Float);
        let _spec = spec.complete(&mut events);

        // Rewind should undo the speculative precede while keeping `outer` intact
        events.rewind_to(cp);
        root.complete(&mut events);
        events.assert_complete();

        assert_eq!(
            events.into_resolved(),
            vec![
                ResolvedEvent::Enter {
                    kind: TestSyntaxKind::Root,
                },
                ResolvedEvent::Enter {
                    kind: TestSyntaxKind::Operation,
                },
                ResolvedEvent::Enter {
                    kind: TestSyntaxKind::Int,
                },
                ResolvedEvent::Token {
                    kind: TestSyntaxKind::Int,
                    n_input_tokens: 1,
                },
                ResolvedEvent::Exit,
                ResolvedEvent::Token {
                    kind: TestSyntaxKind::Plus,
                    n_input_tokens: 1,
                },
                ResolvedEvent::Exit,
                ResolvedEvent::Exit,
            ]
        );
    }

    #[test]
    fn fluent_as_mut_on_custom_parser() {
        struct MiniParser {
            events: EventBuffer<TestSyntaxKind>,
        }

        impl AsRef<EventBuffer<TestSyntaxKind>> for MiniParser {
            fn as_ref(&self) -> &EventBuffer<TestSyntaxKind> {
                &self.events
            }
        }

        impl AsMut<EventBuffer<TestSyntaxKind>> for MiniParser {
            fn as_mut(&mut self) -> &mut EventBuffer<TestSyntaxKind> {
                &mut self.events
            }
        }

        impl Deref for MiniParser {
            type Target = EventBuffer<TestSyntaxKind>;

            fn deref(&self) -> &Self::Target {
                &self.events
            }
        }

        impl core::ops::DerefMut for MiniParser {
            fn deref_mut(&mut self) -> &mut Self::Target {
                &mut self.events
            }
        }

        let mut p = MiniParser {
            events: EventBuffer::new(),
        };
        let node = p.enter_node(TestSyntaxKind::Int);
        p.token(TestSyntaxKind::Int);
        let done = node.complete(&mut p);
        assert_eq!(done.kind(&p), TestSyntaxKind::Int);
        let root = done.precede(&mut p, TestSyntaxKind::Root);
        root.complete(&mut p);
        p.assert_complete();
    }
}
