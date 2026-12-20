use core::num::NonZeroUsize;
use std::collections::VecDeque;

#[derive(Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Event<S: cstree::Syntax> {
    Enter {
        kind:        S,
        preceded_by: Option<NonZeroUsize>,
    },
    Exit,
    Token {
        kind:           S,
        n_input_tokens: usize,
    },
    #[doc(hidden)]
    Placeholder,
}

impl<S: cstree::Syntax> Event<S> {
    fn enter(kind: S) -> Self {
        Event::Enter {
            kind,
            preceded_by: None,
        }
    }
}

pub trait EventSource {
    type Syntax: cstree::Syntax;
    fn events_mut(&mut self) -> &mut [Event<Self::Syntax>];
}

impl<S: cstree::Syntax> EventSource for Vec<Event<S>> {
    type Syntax = S;

    fn events_mut(&mut self) -> &mut [Event<S>] {
        self.as_mut_slice()
    }
}

impl<S: cstree::Syntax> EventSource for VecDeque<Event<S>> {
    type Syntax = S;

    fn events_mut(&mut self) -> &mut [Event<S>] {
        self.make_contiguous()
    }
}

#[derive(Debug, Default)]
#[repr(transparent)]
pub struct EventBuffer<S: cstree::Syntax> {
    inner: Vec<Event<S>>,
}

impl<S: cstree::Syntax> EventBuffer<S> {
    pub fn new() -> Self {
        Self { inner: Vec::new() }
    }

    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            inner: Vec::with_capacity(capacity),
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.inner.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.inner.is_empty()
    }

    pub fn enter_node(&mut self, kind: S) -> EnteredNode {
        let idx = self.inner.len();
        self.inner.push(Event::enter(kind));
        EnteredNode::new(idx)
    }

    /// Assumes that the token matches a lexer token. If the parser consumed more than 1 lexer token for this token
    /// event, use [`composite_token`](Self::composite_token) instead.
    #[inline]
    pub fn token(&mut self, kind: S) {
        self.composite_token(kind, 1);
    }

    /// Add a token composed of `n_input_tokens` lexer tokens.
    #[inline]
    pub fn composite_token(&mut self, kind: S, n_input_tokens: usize) {
        self.inner.push(Event::Token { kind, n_input_tokens });
    }

    #[inline]
    #[track_caller]
    pub fn complete(&mut self, node: EnteredNode) -> CompletedNode {
        node.complete(self)
    }

    #[inline]
    #[track_caller]
    pub fn complete_as(&mut self, node: EnteredNode, with_kind: S) -> CompletedNode {
        node.complete_as(self, with_kind)
    }

    /// Deletes `node` and any children since.
    #[inline]
    #[track_caller]
    pub fn discard(&mut self, node: EnteredNode) {
        node.discard(self)
    }

    /// Mark `node` to be skipped over without effect. A matching exit event is not required and
    /// `node`'s children will become children of the surrounding node instead.
    #[inline]
    #[track_caller]
    pub fn abandon(&mut self, node: EnteredNode) {
        node.abandon(self)
    }

    #[inline]
    #[track_caller]
    pub fn precede(&mut self, node: CompletedNode, kind: S) -> EnteredNode {
        node.precede(self, kind)
    }

    #[track_caller]
    pub fn assert_complete(&self) {
        match self.inner.first() {
            Some(Event::Enter { .. }) => match self.inner.last() {
                Some(Event::Exit) => {}
                _ => panic!("Event sequence starting with `Enter` does not end with `Exit`"),
            },
            _ => panic!("Event sequence does not start with `Enter`"),
        }
    }

    #[inline]
    pub fn into_inner(self) -> Vec<Event<S>> {
        self.inner
    }
}

impl<S: cstree::Syntax> EventSource for EventBuffer<S> {
    type Syntax = S;

    fn events_mut(&mut self) -> &mut [Event<S>] {
        self.inner.as_mut_slice()
    }
}

impl<S: cstree::Syntax> AsRef<[Event<S>]> for EventBuffer<S> {
    fn as_ref(&self) -> &[Event<S>] {
        self.inner.as_ref()
    }
}

impl<S: cstree::Syntax> AsMut<[Event<S>]> for EventBuffer<S> {
    fn as_mut(&mut self) -> &mut [Event<S>] {
        self.inner.as_mut()
    }
}

#[derive(Debug)]
pub struct EnteredNode {
    idx:     usize,
    is_live: bool,
}

impl EnteredNode {
    pub(crate) fn new(idx: usize) -> Self {
        Self { idx, is_live: true }
    }

    #[inline]
    #[track_caller]
    pub fn complete<S: cstree::Syntax>(self, buffer: &mut EventBuffer<S>) -> CompletedNode {
        self.do_complete(buffer, None)
    }

    #[inline]
    #[track_caller]
    pub fn complete_as<S: cstree::Syntax>(self, buffer: &mut EventBuffer<S>, with_kind: S) -> CompletedNode {
        self.do_complete(buffer, Some(with_kind))
    }

    #[track_caller]
    fn do_complete<S: cstree::Syntax>(mut self, buffer: &mut EventBuffer<S>, with_kind: Option<S>) -> CompletedNode {
        self.is_live = false;
        match &mut buffer.inner[self.idx] {
            Event::Enter { kind, .. } => {
                if let Some(with_kind) = with_kind {
                    *kind = with_kind;
                }
                buffer.inner.push(Event::Exit);
            }
            _ => unreachable!("entered node complete as"),
        }
        CompletedNode { pos: self.idx }
    }

    /// Deletes the entered node and any children since.
    #[track_caller]
    pub fn discard<S: cstree::Syntax>(mut self, buffer: &mut EventBuffer<S>) {
        self.is_live = false;
        drop(buffer.inner.drain(self.idx..));
    }

    /// Mark this event to be skipped over without effect. A matching exit event is not required and the children of the
    /// entered node will become children of its parent node instead.
    #[track_caller]
    pub fn abandon<S: cstree::Syntax>(mut self, buffer: &mut EventBuffer<S>) {
        self.is_live = false;
        match &mut buffer.inner[self.idx] {
            e @ Event::Enter { preceded_by: None, .. } => {
                *e = Event::Placeholder;
            }
            _ => unreachable!("abandon entered node"),
        }
        if self.idx == buffer.inner.len() - 1 {
            // if we don't need to reorder the vec for this,
            // actually remove the placeholder event
            buffer.inner.pop();
        }
    }
}

impl Drop for EnteredNode {
    fn drop(&mut self) {
        if self.is_live && !::std::thread::panicking() {
            panic!("Entered Node was dropped without being completed or deleted")
        }
    }
}

#[derive(Debug)]
pub struct CompletedNode {
    pos: usize,
}

impl CompletedNode {
    #[track_caller]
    pub fn precede<S: cstree::Syntax>(self, buffer: &mut EventBuffer<S>, kind: S) -> EnteredNode {
        let n = buffer.enter_node(kind);
        match &mut buffer.inner[self.pos] {
            Event::Enter { preceded_by, .. } => {
                let offset = NonZeroUsize::new(n.idx - self.pos).expect("preceding node must follow preceded node");
                *preceded_by = Some(offset);
            }
            _ => panic!("tried to precede an event that was not `Enter`"),
        }
        n
    }

    pub fn kind<S: cstree::Syntax>(&self, buffer: &EventBuffer<S>) -> S {
        match &buffer.inner[self.pos] {
            Event::Enter { kind, .. } => *kind,
            _ => panic!("tried to get the kind of an event that was not `Enter`"),
        }
    }
}

#[cfg(test)]
mod tests {
    use core::num::NonZeroUsize;

    use cstree::testing::TestSyntaxKind;

    use super::*;

    #[test]
    fn basic() {
        let mut events = EventBuffer::with_capacity(10);
        assert!(events.is_empty());
        let root = events.enter_node(TestSyntaxKind::Root);
        events.token(TestSyntaxKind::Float);
        root.complete(&mut events);
        assert_eq!(events.len(), 3);
        events.assert_complete();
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
            events.as_ref()[0],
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
        assert_eq!(events.as_ref()[1], Event::Placeholder);
        events.assert_complete();
    }

    #[test]
    fn complete_as() {
        let mut events = EventBuffer::with_capacity(10);
        let root = events.enter_node(TestSyntaxKind::Root);
        events.token(TestSyntaxKind::Float);
        root.complete_as(&mut events, TestSyntaxKind::Operation);
        assert_eq!(events.len(), 3);
        assert_eq!(
            events.as_ref()[0],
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
            events.as_ref()[0],
            Event::Enter {
                kind:        TestSyntaxKind::Operation,
                preceded_by: Some(NonZeroUsize::new(3).unwrap()),
            }
        );
        assert_eq!(
            events.as_ref()[3],
            Event::Enter {
                kind:        TestSyntaxKind::Root,
                preceded_by: None,
            }
        );
        events.assert_complete();
    }
}
