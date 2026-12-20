//! This is the same parser as in `cstree`'s "getting started" guide and `readme` example, adapted
//! to use `cstree_event`.
//!
//! As opposed to the original example, using `cstree_event` allows this version to not just skip
//! whitespace tokens in the lexer but instead treat them as trivia which is automatically attached
//! to the correct node. The parser uses the more ergonomic `precede` API to retroactively wrap
//! expressions, rather than having to manually create checkpoints in advance.

use std::io::Write;

use cstree::{
    prelude::*,
    syntax::{ResolvedElementRef, ResolvedNode},
};
use cstree_event::{CompletedNode, EventBuffer, EventCursor, NoopAttacher};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Syntax)]
#[repr(u32)]
pub enum SyntaxKind {
    /* Tokens */
    Int, // e.g. 42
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

mod lexer {
    use cstree::text::{TextRange, TextSize};

    use super::SyntaxKind;

    pub type Token = (SyntaxKind, TextRange);

    pub fn lex(input: &str) -> Vec<Token> {
        Lexer::new(input).collect()
    }

    pub struct Lexer<'input> {
        input:  &'input str,
        at_eof: bool,
        pos:    u32,
    }

    impl<'input> Lexer<'input> {
        pub fn new(input: &'input str) -> Self {
            Self {
                input,
                at_eof: false,
                pos: 0,
            }
        }

        fn next_token(&mut self) -> Result<Token, String> {
            let start = TextSize::new(self.pos);
            let Some(next_char) = self.input.chars().next() else {
                self.at_eof = true;
                return Ok((SyntaxKind::EoF, TextRange::empty(start)));
            };

            let kind = match next_char {
                '+' => SyntaxKind::Plus,
                '-' => SyntaxKind::Minus,
                '(' => SyntaxKind::LParen,
                ')' => SyntaxKind::RParen,
                c if c.is_ascii_digit() => {
                    let (last_digit_idx, _char) = self
                        .input
                        .char_indices()
                        .take_while(|(_idx, c)| c.is_ascii_digit())
                        .last()
                        .expect("matched at least one");
                    self.pos += last_digit_idx as u32 + 1;
                    self.input = &self.input[(last_digit_idx + 1)..];
                    return Ok((SyntaxKind::Int, TextRange::new(start, TextSize::new(self.pos))));
                }
                c if c.is_whitespace() => {
                    let (last_ws_idx, _char) = self
                        .input
                        .char_indices()
                        .take_while(|(_idx, c)| c.is_whitespace())
                        .last()
                        .expect("matched at least one");
                    self.pos += last_ws_idx as u32 + 1;
                    self.input = &self.input[(last_ws_idx + 1)..];
                    return Ok((SyntaxKind::Whitespace, TextRange::new(start, TextSize::new(self.pos))));
                }
                c => return Err(format!("Unknown start of token: '{c}'")),
            };

            self.pos += 1;
            self.input = &self.input[1..];
            Ok((kind, TextRange::new(start, TextSize::new(self.pos))))
        }
    }

    impl Iterator for Lexer<'_> {
        type Item = Token;

        fn next(&mut self) -> Option<Self::Item> {
            if self.at_eof {
                None
            } else {
                Some(self.next_token().expect("Failed to lex input"))
            }
        }
    }
}

pub struct Parser<'input> {
    cursor: EventCursor<'input, Calculator, lexer::Token>,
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

impl<'input> Parser<'input> {
    pub fn new(input: &'input str, tokens: &'input [lexer::Token]) -> Self {
        Self {
            cursor: EventCursor::new(input, tokens, is_trivia),
        }
    }

    pub fn consume(&mut self, expected: SyntaxKind) -> Result<(), String> {
        if let Some(found) = self.cursor.current_kind() {
            if found == expected {
                self.cursor.token(expected);
                return Ok(());
            }
            return Err(format!(
                "Unexpected token: expected `{expected:?}`, but found `{found:?}`"
            ));
        }
        Err(format!("Unexpected end of input: expected `{expected:?}`"))
    }

    pub fn parse(&mut self) -> Result<(), String> {
        let root = self.cursor.enter_node(SyntaxKind::Root);
        self.parse_expr()?;
        root.complete(self);
        Ok(())
    }

    fn parse_lhs(&mut self) -> Result<CompletedNode<Calculator>, String> {
        let next_kind = self.cursor.current_kind().unwrap_or(SyntaxKind::EoF);
        let expr = match next_kind {
            SyntaxKind::Int => {
                let node = self.cursor.enter_node(SyntaxKind::Int);
                self.consume(SyntaxKind::Int)?;
                node.complete(self)
            }
            SyntaxKind::LParen => {
                // Wrap the grouped expression inside a node containing it and its parentheses.
                // Note: if `consume(RParen)?` returns `Err`, dropping `expr` does not panic!
                let expr = self.cursor.enter_node(SyntaxKind::Expr);
                self.consume(SyntaxKind::LParen)?;
                self.parse_expr()?;
                self.consume(SyntaxKind::RParen)?;
                expr.complete(self)
            }
            SyntaxKind::EoF => return Err("Unexpected end of file: expected expression".to_string()),
            t => return Err(format!("Unexpected start of expression: '{t:?}'")),
        };
        Ok(expr)
    }

    fn parse_expr(&mut self) -> Result<(), String> {
        let lhs = self.parse_lhs()?;

        let Some(next_kind) = self.cursor.current_kind() else {
            return Ok(());
        };
        let op = match next_kind {
            op @ SyntaxKind::Plus | op @ SyntaxKind::Minus => op,
            SyntaxKind::RParen | SyntaxKind::EoF => return Ok(()),
            t => return Err(format!("Expected operator, found '{t:?}'")),
        };

        // Retroactively wrap the already-parsed LHS and the following RHS inside an `Expr` node
        let expr = lhs.precede(self, SyntaxKind::Expr);
        self.consume(op)?;
        self.parse_expr()?;
        expr.complete(self);
        Ok(())
    }

    pub fn finish(self) -> ResolvedNode<Calculator> {
        assert!(matches!(self.cursor.current_kind(), None | Some(SyntaxKind::EoF)));
        self.cursor.events().assert_complete();
        let (tree, cache) = self.cursor.build(is_trivia, &NoopAttacher);
        SyntaxNode::<Calculator>::new_root_with_resolver(tree, cache.into_interner().unwrap())
    }
}

fn main() {
    use std::io;

    let mut buf = String::new();
    loop {
        print!("Enter expression: ");
        io::stdout().flush().unwrap();
        buf.clear();
        if let Err(e) = io::stdin().read_line(&mut buf) {
            eprintln!("Error reading input: {e}");
            continue;
        }
        let tokens = lexer::lex(&buf);
        let mut parser = Parser::new(&buf, &tokens);
        if let Err(e) = parser.parse() {
            eprintln!("Parse error: {e}");
            continue;
        }

        let root = parser.finish();
        if let Some(expr) = root.first_child_or_token() {
            let result = eval_elem(expr, &mut root.children_with_tokens());
            println!("Result: {result}");
        }
    }
}

fn eval(expr: &ResolvedNode<Calculator>) -> i64 {
    let mut children = expr
        .children_with_tokens()
        .filter(|elem| elem.kind() != SyntaxKind::Whitespace);
    let lhs = eval_elem(children.next().expect("empty expr"), &mut children);
    let Some(op) = children.next().map(|elem| elem.kind()) else {
        return lhs;
    };
    let rhs = eval_elem(children.next().expect("missing RHS"), &mut children);

    match op {
        SyntaxKind::Plus => lhs + rhs,
        SyntaxKind::Minus => lhs - rhs,
        _ => unreachable!("invalid op"),
    }
}

fn eval_elem<'e>(
    expr: ResolvedElementRef<'_, Calculator>,
    children: &mut impl Iterator<Item = ResolvedElementRef<'e, Calculator>>,
) -> i64 {
    use cstree::util::NodeOrToken;

    match expr {
        NodeOrToken::Node(n) => match n.kind() {
            SyntaxKind::Int => eval_elem(
                n.children_with_tokens()
                    .next()
                    .expect("number node without number token"),
                children,
            ),
            _ => eval(n),
        },
        NodeOrToken::Token(t) => match t.kind() {
            SyntaxKind::Int => t.text().parse().expect("parsed int could not be evaluated"),
            SyntaxKind::LParen => {
                let inner = children.next().expect("missing content inside parens");
                assert_eq!(
                    children
                        .next()
                        .and_then(|elem| elem.into_token())
                        .map(|token| token.kind()),
                    Some(SyntaxKind::RParen)
                );
                eval_elem(inner, children)
            }
            kind => unreachable!("invalid start of expression: {kind:?}"),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lex() {
        let input = "11 + 2-(5 + 4)";
        let tokens: Vec<_> = lexer::lex(input).into_iter().map(|(kind, _)| kind).collect();
        assert_eq!(
            tokens,
            vec![
                SyntaxKind::Int,
                SyntaxKind::Whitespace,
                SyntaxKind::Plus,
                SyntaxKind::Whitespace,
                SyntaxKind::Int,
                SyntaxKind::Minus,
                SyntaxKind::LParen,
                SyntaxKind::Int,
                SyntaxKind::Whitespace,
                SyntaxKind::Plus,
                SyntaxKind::Whitespace,
                SyntaxKind::Int,
                SyntaxKind::RParen,
                SyntaxKind::EoF,
            ]
        );
    }

    #[test]
    fn parse_and_eval() {
        let input = "11 + 2-(5 + 4)";
        let tokens = lexer::lex(input);
        let mut parser = Parser::new(input, &tokens);
        parser.parse().unwrap();
        let root = parser.finish();
        assert_eq!(eval(&root), 4);
    }

    #[test]
    fn syntax_error_does_not_panic() {
        // Missing closing `)` previously triggered a `Drop`-bomb panic on `?`.
        let input = "(1 + 2";
        let tokens = lexer::lex(input);
        let mut parser = Parser::new(input, &tokens);
        assert!(parser.parse().is_err());
    }
}
