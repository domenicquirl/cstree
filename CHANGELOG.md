# Changelog

## Unreleased

## `v0.15.0`

 * Includes the first release of `cstree_event`, an event-based parsing library built around `cstree`. Use `cstree_event` to simplify wrapping and preceding nodes, automate tree building, and integrate automated trivia-handling with the ability to flexibly attach tokens like code comments to the node they refer to.
 * MSRV is raised to Rust 1.95, required by `parking_lot` 0.13.
 * `TextSize`, `TextRange`, and `TextLen` are now provided by `cstree` itself, vendored from `text-size` 1.1.1 and updated to use `core` and `alloc`, as well as Rust edition 2024. They are no longer the types from the `text-size` crate, so values from that crate need to be converted. This can be done with the existing `From` impls for `u32`, or with the `From<text_size::TextSize>` and `From<text_size::TextRange>` impls enabled by the new `text_size_compat` feature. The API of the types is unchanged.
 * With the `serialize` feature, `TextSize` and `TextRange` implement `serde::Serialize` and `serde::Deserialize`.
 * `no_std` builds no longer depend on `parking_lot`, depending on `std` by accident. With the `std` feature disabled, red-node synchronization now uses `critical-section` to synchronize access to syntax nodes. Using `cstree` on `no_std` targets still need a global allocator and the target must support pointer-width compare-and-swap atomics.

## `v0.14.0`

 * `cstree` now supports `no_std` by adding the dependency with `default-features = false`, which disables the newly introduced `std` feature (enabled by default).
 * Added a section documenting the cargo feature flags supported by `cstree` and their effects to the `rustdoc` crate page and README.
 * Starting with this version, a `Cargo.lock` lockfile has been committed to the repository to consistently track a stable configuration of dependencies.

## `v0.13.0`

 * `&I` and `&mut I` will now implement `Resolver` if `I` implements `Resolver`.
 * `&mut I` will now implement `Interner` if `I` implements `Interner`.
 * Added an implementation for `Arc<MultiThreadedTokenInterner>` to implement `Resolver` and `Interner` so an `Arc` may be used alternatively to a reference to share access to the interner.
 * `SyntaxText` and the `SyntaxNodeChildren` iterator now correctly implement `Clone` independently of the generic syntax node data type `D`.
 * The iterators returned by the `ancestors` methods on `SyntaxElementRef` / `ResolvedElementRef` no longer incorrectly capture the lifetime of the original syntax node (`self`).
 * `cstree` was migrated to Rust edition 2024. This increases MSRV to Rust 1.85.

## `v0.12.2`

 * `Checkpoint`s for the `GreenNodeBuilder` can now be used across node boundaries, meaning you can use them to wrap (finished) nodes in addition to just tokens. 
 * A new method `Checkpoint::revert_to` has been added which resets a `GreenNodeBuilder` to the state it was in when the checkpoint was taken, allowing a parser to backtrack to the checkpoint.

## `v0.12.1`

 * Implement `Hash` and `Eq` for `ResolvedNode` and `ResolvedToken`

## `v0.12.0`

 * Documentation has been improved in most areas, together with a switch to a more principled module structure that allows explicitly documenting submodules.
 * The `Language` trait has been deprecated in favour of a new `Syntax` trait. `Syntax` provides the same methods that `Language` did before, but is implemented directly on the syntax kind enum instead of an additional type representing the language.
   * The supertrait requirements on `PartialOrd`, `Ord`, and `Hash` have been dropped.
 * This allows us to optionally provide a derive macro for `Syntax`. To enable the macro, add the `derive` feature flag in your `Cargo.toml` and `#[derive(Syntax)]` away!
 * The `interning` module has been rewritten. It now provides fuctions for obtaining a default interner (`new_interner` and `new_threaded_interner`) and provides a small, dependency-free interner implementation.
   * Compatibility with other interners can be enable via feature flags. 
   * **Note** that compatibilty with `lasso` is not enabled by default. Use the `lasso_compat` feature to match the previous default.
     * If you are using `lasso` interners directly that you are also passing to `cstree`, note that while e.g. the `GreenNodeBuilder` can work with `lasso::Rodeo`s, you will not be able to convert between `lasso`'s `Spur` and `cstree`'s `TokenKey`. The `TokenKey` can, however, be used as the key type for `lasso` interners at no additional cost by working wiht a `Rodeo<TokenKey>` instead of the `lasso`-default `Rodeo<Spur>`.
 * Introduced `Syntax::static_text` to optimize tokens that always appear with the same text (estimated 10-15% faster tree building when used, depending on the ratio of static to dynamic tokens).
   * Since `cstree`s are lossless, `GreenNodeBuilder::token` must still be passed the source text even for static tokens. 
 * Internal performance improvements for up to 10% faster tree building by avoiding unnecessary duplication of elements.
 * Use `NonNull` for the internal representation of `SyntaxNode`, meaning it now benefits from niche optimizations (`Option<SyntaxNode>` is now the same size as `SyntaxNode` itself: the size of a pointer).
 * `SyntaxKind` has been renamed to `RawSyntaxKind` to no longer conflict with user-defined `SyntaxKind` enumerations.
   * `RawSyntaxKind` has been changed to use a 32-bit index internally, which means existing `Language` implementations and syntax kind `enum`s need to be adjusted to `#[repr(u32)]` and the corresponding conversions.
 * The crate's export module structure has been reorganized to give different groups of definitions their own submodules. A `cstree::prelude` module is available, containing the most commonly needed types that were previously accessible via `use cstree::*`. Otherwise, the module structure is now as follows:
   * `cstree`
     * `Syntax`
     * `RawSyntaxKind`
     * `build`
       * `GreenNodeBuilder`
       * `NodeCache`
       * `Checkpoint`
     * `green`
       * `GreenNode`
       * `GreenToken`
       * `GreenNodeChildren`
     * `syntax`
       * `{Syntax,Resolved}Node`
       * `{Syntax,Resolved}Token`
       * `{Syntax,Resolved}Element`
       * `{Syntax,Resolved}ElementRef`
       * `SyntaxNodeChildren`
       * `SyntaxElementChildren`
       * `SyntaxText`
     * `interning`
       * `TokenKey` and the `InternKey` trait
       * `Interner` and `Resolver` traits
       * `new_interner` and `TokenInterner`
       * `new_threaded_interner` and `MultiThreadedTokenInterner` (with the `multi_threaded_interning` feature enabled)
       * compatibility implementations for interning crates depending on selected feature flags
     * `text`
       * `TextSize`
       * `TextRange`
       * `SyntaxText` (re-export)
     * `traversal`
       * `Direction`
       * `WalkEvent`
     * `util`
       * `NodeOrToken`
       * `TokenAtOffset`
     * `sync`
       * `Arc`
     * `prelude`
       * re-exports of the most-used items
