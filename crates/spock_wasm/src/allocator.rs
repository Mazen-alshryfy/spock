//! The module's allocator, marked while it works, so that no call uses it after one stopped in
//! the middle of it (RFD0011; the audit's P2-AW).
//!
//! wasm-bindgen's glue calls the allocator outside the module's calls, and so outside
//! [`crate::Call`]: it allocates a call's arguments before the call and frees its answer after
//! it. When V8 runs out of its own stack in the middle of an allocation, it unwinds the
//! allocator's frames and leaves its lists half changed. The next allocation would follow them
//! out of the module's memory, or hand out memory in use. So an allocation that finds the last
//! one unfinished asks wasm-bindgen for a new instance and throws an error that refuses its
//! call, and the glue makes the new instance as the error leaves the call.

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicBool, Ordering};

/// The allocator, in wasm only: natively nothing unwinds a frame without its epilogue.
#[cfg_attr(target_family = "wasm", global_allocator)]
#[cfg_attr(not(target_family = "wasm"), expect(dead_code))]
static ALLOCATOR: Marked = Marked;

/// Whether an allocation, a free or a reallocation is under way: set as one starts and cleared
/// as it ends, so one that V8 stopped leaves it set.
static ALLOCATING: AtomicBool = AtomicBool::new(false);

/// The system's allocator, dlmalloc in wasm, with each of its calls marked.
struct Marked;

/// A call into the allocator, from [`Allocating::enter`] until it returns.
struct Allocating;

impl Allocating {
    /// The call, or none if the last one never finished. The mark stays then, until the
    /// instance is replaced.
    fn enter() -> Option<Allocating> {
        if ALLOCATING.swap(true, Ordering::Relaxed) {
            // Not `then_some(Allocating)`, which makes the guard first and drops it here,
            // clearing the mark.
            None
        } else {
            Some(Allocating)
        }
    }

    /// The call, or for one after a call that never finished, [`refuse`]d.
    fn enter_or_refuse() -> Allocating {
        match Allocating::enter() {
            Some(allocating) => allocating,
            None => refuse(),
        }
    }
}

/// Throws an error to JavaScript that refuses the call into the module an allocation is part
/// of, with a new instance asked for first. Nothing on the way allocates: the request sets a
/// flag in the glue, and the error is made in JavaScript from a message in the module's data.
#[cold]
#[inline(never)]
fn refuse() -> ! {
    wasm_bindgen::handler::schedule_reinit();
    wasm_bindgen::throw_str(
        "an allocation in this instance of spock stopped without returning, when JavaScript's \
         stack ran out, so its memory can't be trusted: this call is refused, and the next one \
         gets a new instance (RFD0011)",
    )
}

impl Drop for Allocating {
    fn drop(&mut self) {
        ALLOCATING.store(false, Ordering::Relaxed);
    }
}

// SAFETY: each method is the system allocator's, with its contract, and the mark around it
// changes nothing it is given or returns. Each calls `System` itself rather than another of
// these methods, as `GlobalAlloc`'s defaults would, so no call is marked twice.
unsafe impl GlobalAlloc for Marked {
    #[inline(never)]
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let _allocating = Allocating::enter_or_refuse();
        // SAFETY: the caller keeps `GlobalAlloc::alloc`'s contract, which is System's.
        unsafe { System.alloc(layout) }
    }

    #[inline(never)]
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        let _allocating = Allocating::enter_or_refuse();
        // SAFETY: as for `alloc`. dlmalloc's own zeroed allocation knows new pages are zero.
        unsafe { System.alloc_zeroed(layout) }
    }

    #[inline(never)]
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        let _allocating = Allocating::enter_or_refuse();
        // SAFETY: the caller keeps `GlobalAlloc::dealloc`'s contract: `ptr` came from this
        // allocator, which is System's, with `layout`.
        unsafe { System.dealloc(ptr, layout) }
    }

    #[inline(never)]
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        let _allocating = Allocating::enter_or_refuse();
        // SAFETY: as for `dealloc`, and `new_size` keeps `GlobalAlloc::realloc`'s contract.
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_allocation_that_never_finished_turns_away_every_one_after_it() {
        drop(Allocating::enter().expect("no allocation under way"));
        let allocating = Allocating::enter().expect("the last allocation finished");
        // As V8 running out of stack leaves it: the allocator's frames are gone, and the
        // mark was never cleared.
        std::mem::forget(allocating);
        assert!(Allocating::enter().is_none(), "an allocation after one that never finished");
        assert!(Allocating::enter().is_none(), "an allocation after one turned away");
        ALLOCATING.store(false, Ordering::Relaxed);
    }
}
