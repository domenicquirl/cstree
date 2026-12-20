<div align=center>
  <h1><code>cstree_event</code></h1>
  <p>
    <strong>Event-based parsing utilities with first-class support for <code>cstree</code> concrete syntax trees</strong>
  </p>

  <p>
    <a href="https://github.com/domenicquirl/cstree/actions?query=workflow%3ACI"> <img src="https://img.shields.io/github/actions/workflow/status/domenicquirl/cstree/main.yml?branch=master&logo=github&style=for-the-badge" alt="build status" /></a>
    <a href="https://docs.rs/cstree_event/"> <img src="https://img.shields.io/badge/docs.rs-cstree__event-66c2a5?style=for-the-badge&labelColor=555555&logoColor=white&logo=data:image/svg+xml;base64,PHN2ZyByb2xlPSJpbWciIHhtbG5zPSJodHRwOi8vd3d3LnczLm9yZy8yMDAwL3N2ZyIgdmlld0JveD0iMCAwIDUxMiA1MTIiPjxwYXRoIGZpbGw9IiNmNWY1ZjUiIGQ9Ik00ODguNiAyNTAuMkwzOTIgMjE0VjEwNS41YzAtMTUtOS4zLTI4LjQtMjMuNC0zMy43bC0xMDAtMzcuNWMtOC4xLTMuMS0xNy4xLTMuMS0yNS4zIDBsLTEwMCAzNy41Yy0xNC4xIDUuMy0yMy40IDE4LjctMjMuNCAzMy43VjIxNGwtOTYuNiAzNi4yQzkuMyAyNTUuNSAwIDI2OC45IDAgMjgzLjlWMzk0YzAgMTMuNiA3LjcgMjYuMSAxOS45IDMyLjJsMTAwIDUwYzEwLjEgNS4xIDIyLjEgNS4xIDMyLjIgMGwxMDMuOS01MiAxMDMuOSA1MmMxMC4xIDUuMSAyMi4xIDUuMSAzMi4yIDBsMTAwLTUwYzEyLjItNi4xIDE5LjktMTguNiAxOS45LTMyLjJWMjgzLjljMC0xNS05LjMtMjguNC0yMy40LTMzLjd6TTM1OCAyMTQuOGwtODUgMzEuOXYtNjguMmw4NS0zN3Y3My4zek0xNTQgMTA0LjFsMTAyLTM4LjIgMTAyIDM4LjJ2LjZsLTEwMiA0MS40LTEwMi00MS40di0uNnptODQgMjkxLjFsLTg1IDQyLjV2LTc5LjFsODUtMzguOHY3NS40em0wLTExMmwtMTAyIDQxLjQtMTAyLTQxLjR2LS42bDEwMi0zOC4yIDEwMiAzOC4ydi42em0yNDAgMTEybC04NSA0Mi41di03OS4xbDg1LTM4Ljh2NzUuNHptMC0xMTJsLTEwMiA0MS40LTEwMi00MS40di0uNmwxMDItMzguMiAxMDIgMzguMnYuNnoiPjwvcGF0aD48L3N2Zz4K" alt="documentation" /></a>
    <a href="https://crates.io/crates/cstree_event"> <img src="https://img.shields.io/crates/v/cstree_event?logo=rust&style=for-the-badge" alt="crates.io" /></a>
    <img src="https://img.shields.io/crates/l/cstree_event?style=for-the-badge&logoColor=white&logo=data:image/svg+xml;base64,PHN2ZyB4bWxucz0iaHR0cDovL3d3dy53My5vcmcvMjAwMC9zdmciIGFyaWEtaGlkZGVuPSJ0cnVlIiBoZWlnaHQ9IjE2IiB2aWV3Qm94PSIwIDAgMTYgMTYiIHZlcnNpb249IjEuMSIgd2lkdGg9IjE2IiBkYXRhLXZpZXctY29tcG9uZW50PSJ0cnVlIiBjbGFzcz0ib2N0aWNvbiBvY3RpY29uLWxhdyBtci0yIj4KICAgIDxwYXRoIGZpbGw9IndoaXRlIiBkPSJNOC43NS43NVYyaC45ODVjLjMwNCAwIC42MDMuMDguODY3LjIzMWwxLjI5LjczNmMuMDM4LjAyMi4wOC4wMzMuMTI0LjAzM2gyLjIzNGEuNzUuNzUgMCAwIDEgMCAxLjVoLS40MjdsMi4xMTEgNC42OTJhLjc1Ljc1IDAgMCAxLS4xNTQuODM4bC0uNTMtLjUzLjUyOS41MzEtLjAwMS4wMDItLjAwMi4wMDItLjAwNi4wMDYtLjAwNi4wMDUtLjAxLjAxLS4wNDUuMDRjLS4yMS4xNzYtLjQ0MS4zMjctLjY4Ni40NUMxNC41NTYgMTAuNzggMTMuODggMTEgMTMgMTFhNC40OTggNC40OTggMCAwIDEtMi4wMjMtLjQ1NCAzLjU0NCAzLjU0NCAwIDAgMS0uNjg2LS40NWwtLjA0NS0uMDQtLjAxNi0uMDE1LS4wMDYtLjAwNi0uMDA0LS4wMDR2LS4wMDFhLjc1Ljc1IDAgMCAxLS4xNTQtLjgzOEwxMi4xNzggNC41aC0uMTYyYy0uMzA1IDAtLjYwNC0uMDc5LS44NjgtLjIzMWwtMS4yOS0uNzM2YS4yNDUuMjQ1IDAgMCAwLS4xMjQtLjAzM0g4Ljc1VjEzaDIuNWEuNzUuNzUgMCAwIDEgMCAxLjVoLTYuNWEuNzUuNzUgMCAwIDEgMC0xLjVoMi41VjMuNWgtLjk4NGEuMjQ1LjI0NSAwIDAgMC0uMTI0LjAzM2wtMS4yODkuNzM3Yy0uMjY1LjE1LS41NjQuMjMtLjg2OS4yM2gtLjE2MmwyLjExMiA0LjY5MmEuNzUuNzUgMCAwIDEtLjE1NC44MzhsLS41My0uNTMuNTI5LjUzMS0uMDAxLjAwMi0uMDAyLjAwMi0uMDA2LjAwNi0uMDE2LjAxNS0uMDQ1LjA0Yy0uMjEuMTc2LS40NDEuMzI3LS42ODYuNDVDNC41NTYgMTAuNzggMy44OCAxMSAzIDExYTQuNDk4IDQuNDk4IDAgMCAxLTIuMDIzLS40NTQgMy41NDQgMy41NDQgMCAwIDEtLjY4Ni0uNDVsLS4wNDUtLjA0LS4wMTYtLjAxNS0uMDA2LS4wMDYtLjAwNC0uMDA0di0uMDAxYS43NS43NSAwIDAgMS0uMTU0LS44MzhMMi4xNzggNC41SDEuNzVhLjc1Ljc1IDAgMCAxIDAtMS41aDIuMjM0YS4yNDkuMjQ5IDAgMCAwIC4xMjUtLjAzM2wxLjI4OC0uNzM3Yy4yNjUtLjE1LjU2NC0uMjMuODY5LS4yM2guOTg0Vi43NWEuNzUuNzUgMCAwIDEgMS41IDBabTIuOTQ1IDguNDc3Yy4yODUuMTM1LjcxOC4yNzMgMS4zMDUuMjczczEuMDItLjEzOCAxLjMwNS0uMjczTDEzIDYuMzI3Wm0tMTAgMGMuMjg1LjEzNS43MTguMjczIDEuMzA1LjI3M3MxLjAyLS4xMzggMS4zMDUtLjI3M0wzIDYuMzI3WiIvPgo8L3N2Zz4=" alt="licenses" />
  </p>
</div>

`cstree_event` is an event-based parsing library built around [`cstree`](../cstree/README.md).
Instead of calling `GreenNodeBuilder` directly while parsing, a parser records a compact, flat
sequence of parsing events (`Enter`, `Token`, `Leave`) and later replays them into a `cstree`
green tree.

Decoupling parsing from tree construction gives hand-written recursive-descent and Pratt parsers
several ergonomic and structural benefits:

- **Retroactive wrapping without upfront checkpoints**: Completed nodes return a `CompletedNode`
  handle that can be wrapped after the fact with `precede` (e.g., turning an already-parsed
  left-hand operand into a `BinaryExpr` once an operator is seen) without having to remember to
  call `checkpoint` in advance.
- **Ergonomic, fallible node handles**: `EnteredNode` exposes fluent `complete`, `complete_as`,
  `abandon`, and `discard` methods that accept anything implementing `AsMut<EventBuffer<S>>`
  (including your own `Parser` type). Dropping an `EnteredNode` on an early `?` return leaves a
  harmless placeholder instead of panicking or unbalancing the event stream.
- **Sound speculative backtracking**: `EventBuffer::checkpoint` / `rewind_to` (and lockstep
  `EventCursor::checkpoint` / `rewind_to`) undo recorded events — including any `precede`
  forward-parent links created after the checkpoint — in O(1) / amortized O(1).
- **Trivia-skipping lookahead & token gluing**: `TokenCursor` and `EventCursor` operate directly
  over `&str` and a raw token slice (`RawToken`, with blanket impls for `(S, TextRange)`,
  `(S, &str)`, `(S, TextSize)`, `(S, u32)`, and `(S, usize)`), providing 0-indexed non-trivia
  lookahead, zero-copy source text slicing (`&input[range]`), and adjacent multi-token gluing
  (`at_joined` / `eat_joined`, e.g., `<` + `=` into `<=`).
- **Automated trivia & comment attachment**: `TreeBuilder` replays resolved events against the
  original raw token slice, interleaving whitespace and comments back into the lossless tree.
  Implement `TriviaAttachment` to control which leading trivia tokens (such as doc comments)
  attach to a node, and use `forwards_trivia` to pass leading trivia through structural wrapper
  nodes to their first child.
- **`no_std` support**: `cstree_event` depends only on `cstree` (and `alloc`) and works on
  `no_std` targets by disabling the default `std` feature, subject to the same allocator and
  atomic compare-and-swap requirements as `cstree`.

## Cargo Feature Flags

- `std` (enabled by default) - Enables `cstree/std`. Disable with `default-features = false` for
  `no_std` builds (requires `alloc` and a `critical-section` implementation in the final binary).

## Getting Started

Below is the same arithmetic expression parser from `cstree`'s Getting Started guide, adapted to
`cstree_event` (see [`examples/cstree_readme.rs`](examples/cstree_readme.rs) for the complete,
runnable example). Unlike the direct `GreenNodeBuilder` version, the lexer keeps `Whitespace`
tokens in the token stream so the resulting CST remains lossless, while the parser ignores trivia
completely and uses `precede` instead of manual upfront checkpoints.

### 1. Define your syntax and trivia predicate

```rust
use cstree::prelude::*;
use cstree::text::TextRange;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Syntax)]
#[repr(u32)]
pub enum SyntaxKind {
    /* Tokens */
    Int,
    #[static_text("+")]
    Plus,
    #[static_text("-")]
    Minus,
    #[static_text("(")]
    LParen,
    #[static_text(")")]
    RParen,
    Whitespace,
    EoF,
    /* Nodes */
    Expr,
    Root,
}
type Calculator = SyntaxKind;

fn is_trivia(kind: SyntaxKind) -> bool {
    matches!(kind, SyntaxKind::Whitespace)
}
```

Any lexer producing `Vec<(SyntaxKind, TextRange)>` works out of the box thanks to `RawToken`'s
blanket tuple implementations.

### 2. Wrap `EventCursor` in your parser

`EventCursor` pairs a `TokenCursor` with an `EventBuffer` so consuming tokens and recording events
stay in lockstep. Implementing `AsRef`/`AsMut<EventBuffer<Calculator>>` on `Parser` lets you pass
`self` directly to `node.complete(self)` and `lhs.precede(self, ...)`:

```rust
use cstree_event::{CompletedNode, EventBuffer, EventCursor, NoopAttacher};

pub type Token = (SyntaxKind, TextRange);

pub struct Parser<'input> {
    cursor: EventCursor<'input, Calculator, Token>,
}

impl AsRef<EventBuffer<Calculator>> for Parser<'_> {
    fn as_ref(&self) -> &EventBuffer<Calculator> {
        self.cursor.events()
    }
}

impl AsMut<EventBuffer<Calculator>> for Parser<'_> {
    fn as_mut(&mut self) -> &mut EventBuffer<Calculator> {
        self.cursor.events_mut()
    }
}
```

### 3. Parse with `enter_node`, `complete`, and `precede`

```rust
impl<'input> Parser<'input> {
    pub fn new(input: &'input str, tokens: &'input [Token]) -> Self {
        Self {
            cursor: EventCursor::new(input, tokens, is_trivia),
        }
    }

    pub fn consume(&mut self, expected: SyntaxKind) -> Result<(), String> {
        match self.cursor.current_kind() {
            Some(found) if found == expected => {
                self.cursor.token(expected);
                Ok(())
            }
            Some(found) => Err(format!("Expected `{expected:?}`, found `{found:?}`")),
            None => Err(format!("Unexpected end of input: expected `{expected:?}`")),
        }
    }

    pub fn parse(&mut self) -> Result<(), String> {
        let root = self.cursor.enter_node(SyntaxKind::Root);
        self.parse_expr()?;
        root.complete(self);
        Ok(())
    }

    fn parse_lhs(&mut self) -> Result<CompletedNode<Calculator>, String> {
        match self.cursor.current_kind().unwrap_or(SyntaxKind::EoF) {
            SyntaxKind::Int => {
                let node = self.cursor.enter_node(SyntaxKind::Int);
                self.consume(SyntaxKind::Int)?;
                Ok(node.complete(self))
            }
            SyntaxKind::LParen => {
                let expr = self.cursor.enter_node(SyntaxKind::Expr);
                self.consume(SyntaxKind::LParen)?;
                self.parse_expr()?;
                self.consume(SyntaxKind::RParen)?;
                Ok(expr.complete(self))
            }
            SyntaxKind::EoF => Err("Unexpected end of file: expected expression".to_string()),
            t => Err(format!("Unexpected start of expression: '{t:?}'")),
        }
    }

    fn parse_expr(&mut self) -> Result<(), String> {
        let lhs = self.parse_lhs()?;

        let op = match self.cursor.current_kind() {
            Some(op @ (SyntaxKind::Plus | SyntaxKind::Minus)) => op,
            Some(SyntaxKind::RParen | SyntaxKind::EoF) | None => return Ok(()),
            Some(t) => return Err(format!("Expected operator, found '{t:?}'")),
        };

        // Retroactively wrap the already-parsed LHS and the following RHS in an `Expr` node
        let expr = lhs.precede(self, SyntaxKind::Expr);
        self.consume(op)?;
        self.parse_expr()?;
        expr.complete(self);
        Ok(())
    }
}
```

### 4. Build the lossless CST

Call `EventCursor::build` (or `build_with_cache` to reuse a `cstree::build::NodeCache` across
files) to resolve the event stream and weave trivia back into a `GreenNode`:

```rust
use cstree::syntax::ResolvedNode;

impl Parser<'_> {
    pub fn finish(self) -> ResolvedNode<Calculator> {
        self.cursor.events().assert_complete();
        let (tree, cache) = self.cursor.build(is_trivia, &NoopAttacher);
        SyntaxNode::<Calculator>::new_root_with_resolver(tree, cache.into_interner().unwrap())
    }
}
```

### Customizing trivia attachment

Replace `&NoopAttacher` with a `FnAttacher` closure or a `TriviaAttachment` implementation when
you want leading comments to belong to the node they document rather than its parent:

```rust
use cstree_event::{TriviaAttachment, TriviaToken};

struct CommentAttacher;

impl TriviaAttachment<SyntaxKind> for CommentAttacher {
    fn trivias_to_attach(
        &self,
        kind: SyntaxKind,
        trivias: &[TriviaToken<'_, SyntaxKind>],
    ) -> usize {
        // Inspect `trivias` (e.g., in reverse, stopping at a blank line) and return
        // how many trailing trivia tokens immediately before `kind` should attach to it.
        0
    }

    fn forwards_trivia(&self, kind: SyntaxKind) -> bool {
        // Return `true` for structural wrapper nodes that should delegate leading
        // trivia attachment to their first non-forwarding child.
        false
    }
}
```

## License

`cstree_event` is primarily distributed under the terms of both the MIT license and the Apache License (Version 2.0).

See [`LICENSE-APACHE`](LICENSE-APACHE) and [`LICENSE-MIT`](LICENSE-MIT) for details.
