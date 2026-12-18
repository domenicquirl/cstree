//! Newtypes for working with text sizes and ranges in a more type-safe manner.
//!
//! Vendored from [`text-size` 1.1.1](https://github.com/rust-analyzer/text-size),
//! originally written by Aleksey Kladov and Christopher Durham (CAD97).
//! Licensed under MIT OR Apache-2.0.
//!
//! These types help with two things:
//!   * Reducing storage requirements for offsets and ranges, under the assumption that 32 bits is enough.
//!   * Providing standard vocabulary types for applications where text ranges are pervasive.
//!
//! However, you should not use these types simply because you work with
//! strings. In the overwhelming majority of cases, using `usize` and
//! `core::ops::Range<usize>` is better. In particular, if you are publishing a
//! library, using only standard types in the interface would make it more
//! interoperable. Similarly, if you are writing something like a lexer, which
//! produces, but does not *store* text ranges, then sticking to `usize` would
//! be better.

#![forbid(unsafe_code)]

mod range;
mod size;
mod traits;

#[cfg(feature = "serialize")]
mod serde_impls;
#[cfg(feature = "text_size_compat")]
mod text_size_compat;

pub use self::{range::TextRange, size::TextSize, traits::TextLen};

#[cfg(target_pointer_width = "16")]
compile_error!("text-size assumes usize >= u32 and does not work on 16-bit targets");
