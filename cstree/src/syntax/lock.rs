//! Synchronization for lazily realized red nodes and their custom data.
//!
//! With the `std` feature, each node uses `parking_lot` reader-writer locks.
//! Without `std`, the same accesses run inside a [`critical_section`]. The final
//! binary must link exactly one `critical-section` implementation.

// The `std` build synchronizes with `parking_lot`, but the dependency stays enabled so a
// `no_std` build can use it without a separate feature flag.
#[cfg(feature = "std")]
use critical_section as _;

#[cfg(feature = "std")]
mod imp {
    extern crate alloc;

    use alloc::vec::Vec;
    use parking_lot::RwLock;

    pub(in crate::syntax) struct DataLock<T>(RwLock<T>);

    impl<T> DataLock<T> {
        pub(in crate::syntax) fn new(value: T) -> Self {
            Self(RwLock::new(value))
        }

        pub(in crate::syntax) fn with<R>(&self, f: impl FnOnce(&T) -> R) -> R {
            f(&*self.0.read())
        }

        pub(in crate::syntax) fn with_mut<R>(&self, f: impl FnOnce(&mut T) -> R) -> R {
            f(&mut *self.0.write())
        }
    }

    pub(in crate::syntax) struct ChildLocks(Vec<RwLock<()>>);

    impl ChildLocks {
        pub(in crate::syntax) fn new(n_children: usize) -> Self {
            let mut locks = Vec::with_capacity(n_children);
            locks.extend((0..n_children).map(|_| RwLock::new(())));
            Self(locks)
        }

        /// # Safety
        ///
        /// `index` must be less than the number of children passed to [`ChildLocks::new`].
        pub(in crate::syntax) unsafe fn with_read<R>(&self, index: usize, f: impl FnOnce() -> R) -> R {
            // safety: the caller guarantees that `index` is in bounds
            let _guard = unsafe { self.0.get_unchecked(index).read() };
            f()
        }

        /// # Safety
        ///
        /// `index` must be less than the number of children passed to [`ChildLocks::new`].
        pub(in crate::syntax) unsafe fn with_write<R>(&self, index: usize, f: impl FnOnce() -> R) -> R {
            // safety: the caller guarantees that `index` is in bounds
            let _guard = unsafe { self.0.get_unchecked(index).write() };
            f()
        }
    }
}

#[cfg(not(feature = "std"))]
mod imp {
    use core::cell::UnsafeCell;

    pub(in crate::syntax) struct DataLock<T>(UnsafeCell<T>);

    // safety: `T: Send` lets the locked value move across threads. Shared access is sound
    // because `with` and `with_mut` enter a critical section before borrowing the
    // `UnsafeCell`, so no two threads can hold overlapping references.
    unsafe impl<T: Send> Send for DataLock<T> {}
    unsafe impl<T: Send> Sync for DataLock<T> {}

    impl<T> DataLock<T> {
        pub(in crate::syntax) fn new(value: T) -> Self {
            Self(UnsafeCell::new(value))
        }

        pub(in crate::syntax) fn with<R>(&self, f: impl FnOnce(&T) -> R) -> R {
            critical_section::with(|_| {
                // safety: the critical section excludes concurrent access
                f(unsafe { &*self.0.get() })
            })
        }

        pub(in crate::syntax) fn with_mut<R>(&self, f: impl FnOnce(&mut T) -> R) -> R {
            critical_section::with(|_| {
                // safety: the critical section excludes concurrent access
                f(unsafe { &mut *self.0.get() })
            })
        }
    }

    /// A critical section already excludes every other accessor, so child slots need no lock word.
    pub(in crate::syntax) struct ChildLocks;

    impl ChildLocks {
        pub(in crate::syntax) fn new(_n_children: usize) -> Self {
            Self
        }

        /// # Safety
        ///
        /// `index` must be less than the number of children passed to [`ChildLocks::new`].
        /// This implementation does not index a lock table, but callers use the same index
        /// to access the corresponding child slot.
        pub(in crate::syntax) unsafe fn with_read<R>(&self, _index: usize, f: impl FnOnce() -> R) -> R {
            critical_section::with(|_| f())
        }

        /// # Safety
        ///
        /// `index` must be less than the number of children passed to [`ChildLocks::new`].
        /// This implementation does not index a lock table, but callers use the same index
        /// to access the corresponding child slot.
        pub(in crate::syntax) unsafe fn with_write<R>(&self, _index: usize, f: impl FnOnce() -> R) -> R {
            critical_section::with(|_| f())
        }
    }
}

pub(in crate::syntax) use imp::{ChildLocks, DataLock};
