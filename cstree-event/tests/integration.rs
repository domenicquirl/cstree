use cstree::{Syntax, build::NodeCache, interning::Resolver, syntax::SyntaxNode, text::TextRange};
use cstree_event::{EventBuffer, EventCursor, FnAttacher, NoopAttacher, TreeBuilder, TriviaAttachment, TriviaToken};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Syntax)]
#[repr(u32)]
enum SyntaxKind {
    // Trivia
    Whitespace,
    Comment,
    // Tokens
    Ident,
    Int,
    #[static_text("<")]
    LAngle,
    #[static_text("=")]
    Eq,
    #[static_text("<=")]
    Leq,
    #[static_text(":")]
    Colon,
    #[static_text(";")]
    Semi,
    #[static_text("{")]
    LBrace,
    #[static_text("}")]
    RBrace,
    // Nodes
    Root,
    ContainerContent,
    Item,
    BinaryExpr,
    TypeAnnotation,
    TypeName,
    Block,
}

use SyntaxKind::*;

fn is_trivia(kind: SyntaxKind) -> bool {
    matches!(kind, Whitespace | Comment)
}

fn lex(input: &str) -> Vec<(SyntaxKind, TextRange)> {
    let mut tokens = Vec::new();
    let bytes = input.as_bytes();
    let mut i = 0;

    while i < bytes.len() {
        let start = i;
        let b = bytes[i];
        let kind = if b == b'%' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            Comment
        } else if b.is_ascii_whitespace() {
            while i < bytes.len() && bytes[i].is_ascii_whitespace() {
                i += 1;
            }
            Whitespace
        } else if b.is_ascii_alphabetic() || b == b'_' {
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            Ident
        } else if b.is_ascii_digit() {
            while i < bytes.len() && bytes[i].is_ascii_digit() {
                i += 1;
            }
            Int
        } else {
            i += 1;
            match b {
                b'<' => LAngle,
                b'=' => Eq,
                b':' => Colon,
                b';' => Semi,
                b'{' => LBrace,
                b'}' => RBrace,
                other => panic!("unexpected byte in test lexer: {:?}", other as char),
            }
        };
        tokens.push((kind, TextRange::new((start as u32).into(), (i as u32).into())));
    }

    tokens
}

/// Comment attacher demonstrating leading-comment attachment and trivia forwarding:
/// - Attaches comments immediately preceding a node (stopping at a double newline).
/// - Forwards leading trivia through structural `ContainerContent` wrappers to their first child.
struct CommentAttacher;

impl TriviaAttachment<SyntaxKind> for CommentAttacher {
    fn trivias_to_attach(&self, kind: SyntaxKind, trivias: &[TriviaToken<'_, SyntaxKind>]) -> usize {
        if kind != Item {
            return 0;
        }
        let mut attached = 0;
        for (i, token) in trivias.iter().rev().enumerate() {
            match token.kind {
                Comment => attached = i + 1,
                Whitespace => {
                    if token.text.chars().filter(|&c| c == '\n').count() >= 2 {
                        break;
                    }
                }
                _ => unreachable!("only trivia tokens are passed to `trivias_to_attach`"),
            }
        }
        attached
    }

    fn forwards_trivia(&self, kind: SyntaxKind) -> bool {
        kind == ContainerContent
    }
}

#[test]
fn comment_attachment_and_forwards_trivia() {
    let input = "\
% file header (detached by blank line)

% comment on alpha
alpha;
% comment on beta
beta;
% trailing comment
";
    let tokens = lex(input);
    let mut cursor = EventCursor::new(input, &tokens, is_trivia);

    let root = cursor.enter_node(Root);
    let content = cursor.enter_node(ContainerContent);
    while !cursor.is_eof() {
        let item = cursor.enter_node(Item);
        assert!(cursor.eat(Ident));
        assert!(cursor.eat(Semi));
        item.complete(&mut cursor);
    }
    content.complete(&mut cursor);
    root.complete(&mut cursor);

    let (tree, cache) = cursor.build(is_trivia, &CommentAttacher);
    let root = SyntaxNode::<SyntaxKind>::new_root_with_resolver(tree, cache.into_interner().unwrap());

    // Tree is completely lossless
    assert_eq!(root.text(), input);

    let content_node = root.children().next().expect("ContainerContent");
    assert_eq!(content_node.kind(), ContainerContent);

    // Header comment was separated by a blank line, so it stays in `ContainerContent` (not attached to `alpha`),
    // while `alpha` and `beta` each own their immediately preceding comment.
    let content_direct_comments: Vec<_> = content_node
        .children_with_tokens()
        .filter_map(|e| e.into_token())
        .filter(|t| t.kind() == Comment)
        .map(|t| t.text())
        .collect();
    assert_eq!(content_direct_comments, vec!["% file header (detached by blank line)"]);

    let items: Vec<_> = content_node.children().collect();
    assert_eq!(items.len(), 2);
    assert_eq!(items[0].text(), "% comment on alpha\nalpha;");
    assert_eq!(items[1].text(), "% comment on beta\nbeta;");

    // Trailing comment at EOF is preserved at the root level
    let root_direct_comments: Vec<_> = root
        .children_with_tokens()
        .filter_map(|e| e.into_token())
        .filter(|t| t.kind() == Comment)
        .map(|t| t.text())
        .collect();
    assert_eq!(root_direct_comments, vec!["% trailing comment"]);
}

#[test]
fn attacher_count_is_clamped() {
    let input = "  % c\n  alpha;";
    let tokens = lex(input);
    let mut cursor = EventCursor::new(input, &tokens, is_trivia);

    let root = cursor.enter_node(Root);
    let item = cursor.enter_node(Item);
    assert!(cursor.eat(Ident));
    assert!(cursor.eat(Semi));
    item.complete(&mut cursor);
    root.complete(&mut cursor);

    // Deliberately return an out-of-bounds count to verify clamping prevents underflow/panic.
    let attacher = FnAttacher(|_kind, _trivias: &[TriviaToken<'_, SyntaxKind>]| usize::MAX);
    let (tree, cache) = cursor.build(is_trivia, &attacher);
    let root = SyntaxNode::<SyntaxKind>::new_root_with_resolver(tree, cache.into_interner().unwrap());
    assert_eq!(root.text(), input);
    assert_eq!(root.children().next().unwrap().text(), input);
}

#[test]
fn glued_composite_tokens_and_completed_kind() {
    let input = "x: Int <= 10";
    let tokens = lex(input);
    let mut cursor = EventCursor::new(input, &tokens, is_trivia);

    let root = cursor.enter_node(Root);

    // Parse LHS identifier
    let ident = cursor.enter_node(Ident);
    assert!(cursor.eat(Ident));
    let mut lhs = ident.complete(&mut cursor);

    // Check `CompletedNode::kind` before wrapping in `TypeAnnotation`
    if cursor.at(Colon) && lhs.kind(&cursor) == Ident {
        let ann = lhs.precede(&mut cursor, TypeAnnotation);
        assert!(cursor.eat(Colon));
        let ty = cursor.enter_node(TypeName);
        assert!(cursor.eat(Ident));
        ty.complete(&mut cursor);
        lhs = ann.complete(&mut cursor);
    }
    assert_eq!(lhs.kind(&cursor), TypeAnnotation);

    // Glue adjacent `<` + `=` into a single `Leq` token
    if cursor.at_joined(&[LAngle, Eq]) {
        let bin = lhs.precede(&mut cursor, BinaryExpr);
        assert!(cursor.eat_joined(&[LAngle, Eq], Leq));
        let rhs = cursor.enter_node(Int);
        assert!(cursor.eat(Int));
        rhs.complete(&mut cursor);
        bin.complete(&mut cursor);
    }

    root.complete(&mut cursor);
    assert!(cursor.is_eof());

    let (tree, cache) = cursor.build(is_trivia, &NoopAttacher);
    let root = SyntaxNode::<SyntaxKind>::new_root_with_resolver(tree, cache.into_interner().unwrap());
    assert_eq!(root.text(), input);

    let bin = root.children().next().unwrap();
    assert_eq!(bin.kind(), BinaryExpr);
    let leq = bin
        .children_with_tokens()
        .filter_map(|e| e.into_token())
        .find(|t| t.kind() == Leq)
        .expect("glued Leq token");
    assert_eq!(leq.text(), "<=");

    // Verify whitespace between `<` and `=` prevents gluing
    let spaced = "a < = b";
    let spaced_tokens = lex(spaced);
    let spaced_cursor = EventCursor::new(spaced, &spaced_tokens, is_trivia);
    assert!(!spaced_cursor.nth_at_joined(1, &[LAngle, Eq]));
}

#[test]
fn speculative_backtracking_with_precede_and_error_rollback() {
    struct Parser<'input> {
        cursor: EventCursor<'input, SyntaxKind, (SyntaxKind, TextRange)>,
        errors: Vec<&'static str>,
    }

    impl AsRef<EventBuffer<SyntaxKind>> for Parser<'_> {
        fn as_ref(&self) -> &EventBuffer<SyntaxKind> {
            self.cursor.events()
        }
    }

    impl AsMut<EventBuffer<SyntaxKind>> for Parser<'_> {
        fn as_mut(&mut self) -> &mut EventBuffer<SyntaxKind> {
            self.cursor.events_mut()
        }
    }

    let input = "foo { 42 }";
    let tokens = lex(input);
    let mut parser = Parser {
        cursor: EventCursor::new(input, &tokens, is_trivia),
        errors: Vec::new(),
    };

    let root = parser.cursor.enter_node(Root);
    let lhs_node = parser.cursor.enter_node(Ident);
    assert!(parser.cursor.eat(Ident));
    let lhs = lhs_node.complete(&mut parser);

    // Save synchronized checkpoint across cursor + parser errors
    let cp = parser.cursor.checkpoint();
    let err_len = parser.errors.len();

    // Speculatively try parsing a `TypeAnnotation` followed by `;` (will fail at `{`)
    let spec_ok = {
        let ann = lhs.precede(&mut parser, TypeAnnotation);
        if parser.cursor.eat(Colon) {
            ann.complete(&mut parser);
            true
        } else {
            parser.errors.push("expected `:`");
            // Drop `ann` without completing, then rewind
            false
        }
    };
    assert!(!spec_ok);
    parser.cursor.rewind_to(cp);
    parser.errors.truncate(err_len);

    // Fallback branch: parse a `{ Int }` block
    let block = parser.cursor.enter_node(Block);
    assert!(parser.cursor.eat(LBrace));
    assert!(parser.cursor.eat(Int));
    assert!(parser.cursor.eat(RBrace));
    block.complete(&mut parser);

    root.complete(&mut parser);
    assert!(parser.errors.is_empty());
    assert!(parser.cursor.is_eof());

    let (tree, cache) = parser.cursor.build(is_trivia, &NoopAttacher);
    let root = SyntaxNode::<SyntaxKind>::new_root_with_resolver(tree, cache.into_interner().unwrap());
    assert_eq!(root.text(), input);
    let child_kinds: Vec<_> = root.children().map(|n| n.kind()).collect();
    assert_eq!(child_kinds, vec![Ident, Block]);
}

#[test]
fn dynamic_keyword_lookahead_and_shared_node_cache() {
    let input1 = "SET alpha;";
    let input2 = "set alpha;";
    let tokens1 = lex(input1);
    let tokens2 = lex(input2);

    let mut cache = NodeCache::new();
    let mut alpha_keys = Vec::new();

    for (input, tokens) in [(input1, &tokens1), (input2, &tokens2)] {
        let mut cursor = EventCursor::new(input, tokens, is_trivia);
        let root = cursor.enter_node(Root);

        // Dynamic case-insensitive keyword lookahead directly via `&input[range]` (no extra interner)
        assert!(cursor.at(Ident));
        assert!(cursor.current_text().unwrap().eq_ignore_ascii_case("set"));
        assert_eq!(cursor.text(1), Some("alpha"));

        let item = cursor.enter_node(Item);
        assert_eq!(cursor.bump(), Some(Ident));
        assert_eq!(cursor.bump(), Some(Ident));
        assert!(cursor.eat(Semi));
        item.complete(&mut cursor);
        root.complete(&mut cursor);

        let mut events = cursor.into_events();
        let tree = TreeBuilder::new(input, tokens, is_trivia).build_with_cache(&mut events, &NoopAttacher, &mut cache);
        let syntax = SyntaxNode::<SyntaxKind>::new_root(tree);
        assert_eq!(syntax.resolve_text(cache.interner()), input);

        let alpha = syntax
            .children()
            .next()
            .unwrap()
            .children_with_tokens()
            .filter_map(|e| e.into_token())
            .filter(|t| t.kind() == Ident)
            .nth(1)
            .expect("second ident `alpha`");
        alpha_keys.push(alpha.text_key().expect("interned token key"));
    }

    // Both trees reused the shared cache's interner and point to the exact same interned `TokenKey`.
    assert_eq!(alpha_keys[0], alpha_keys[1]);
    assert_eq!(cache.interner().resolve(alpha_keys[0]), "alpha");
}
