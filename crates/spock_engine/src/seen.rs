//! The states seen so far, shared by every worker.
//!
//! An open-addressing table of 64-bit slots, probed linearly. A slot is empty (0) or holds a
//! state's id and 16 bits of its hash, so most probes that don't match are rejected without
//! reading the state. States are stored whole, not fingerprinted: a match compares the
//! words, so two states never collide (RFD0001).
//!
//! Each worker appends the states it finds to its own arena, which only it writes, so
//! inserting a new state contends on nothing but its slot. An arena is a list of chunks that
//! never move, so any worker can read a state another published.
//!
//! Publishing: a worker writes the state into its arena, then compare-and-swaps the empty
//! slot to the state's id (`Release`). A reader that loads the slot (`Acquire`) therefore
//! sees the state's words. A worker that loses the race for a slot reads the winner's state
//! and either finds its own (a duplicate) or probes on; its unpublished copy is overwritten
//! by the next state it appends.

use std::sync::atomic::{AtomicBool, AtomicPtr, AtomicU64, Ordering};

/// States per arena chunk.
const CHUNK: usize = 1 << 16;
/// Chunks per arena: 2^16 chunks of 2^16 states is 2^32 states per worker.
const CHUNKS: usize = 1 << 16;
const INDEX_BITS: u32 = 40;
const WORKER_BITS: u32 = 8;
const TAG_SHIFT: u32 = INDEX_BITS + WORKER_BITS;

/// A stored state: the worker that found it and its position in that worker's arena.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct StateId(u64);

impl StateId {
    fn new(worker: usize, index: usize) -> Self {
        StateId(((worker as u64) << INDEX_BITS) | index as u64)
    }

    pub fn worker(self) -> usize {
        (self.0 >> INDEX_BITS) as usize
    }

    pub fn index(self) -> usize {
        (self.0 & ((1 << INDEX_BITS) - 1)) as usize
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum Inserted {
    /// The state wasn't there, and now is.
    New(StateId),
    /// The state was there already.
    Seen(StateId),
}

/// The right to append to one worker's arena of one set. There is one per arena, and it
/// borrows its set, so only its holder writes there.
pub struct Writer<'s> {
    set: &'s SeenSet,
    worker: usize,
    len: usize,
}

impl Writer<'_> {
    pub fn worker(&self) -> usize {
        self.worker
    }

    /// How many states this worker has stored.
    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Inserts `state`, whose hash is `hash`, unless the set has it already.
    #[inline]
    pub fn insert(&mut self, state: &[u32], hash: u64) -> Inserted {
        let set = self.set;
        debug_assert_eq!(state.len(), set.width);
        let tag = (hash >> TAG_SHIFT) | 1;
        let mut i = hash as usize & set.mask;
        // The copy in the arena, once written for this insert.
        let mut copied = false;
        let mut probes = 0;
        loop {
            let mut slot = set.slots[i].load(Ordering::Acquire);
            if slot == 0 {
                if !copied {
                    self.append(state);
                    copied = true;
                }
                let id = StateId::new(self.worker, self.len);
                match set.slots[i].compare_exchange(
                    0,
                    (tag << TAG_SHIFT) | id.0,
                    Ordering::AcqRel,
                    Ordering::Acquire,
                ) {
                    Ok(_) => {
                        self.len += 1;
                        return Inserted::New(id);
                    }
                    Err(winner) => slot = winner,
                }
            }
            if slot >> TAG_SHIFT == tag {
                let id = StateId(slot & ((1 << TAG_SHIFT) - 1));
                if set.published(id) == state {
                    return Inserted::Seen(id);
                }
            }
            i = (i + 1) & set.mask;
            probes += 1;
            assert!(probes <= set.mask, "the seen set is full");
        }
    }

    /// Writes `state` at the end of this worker's arena, unpublished.
    fn append(&self, state: &[u32]) {
        let set = self.set;
        let (chunk, offset) = (self.len / CHUNK, self.len % CHUNK);
        let cell = &set.arenas[self.worker].chunks[chunk];
        let mut base = cell.load(Ordering::Acquire);
        if base.is_null() {
            let words = vec![0u32; CHUNK * set.width].into_boxed_slice();
            base = Box::into_raw(words).cast::<u32>();
            cell.store(base, Ordering::Release);
        }
        // SAFETY: only this writer writes this arena, and only at `self.len`, which no slot
        // names yet, so nothing reads these words while they are written. The chunk holds
        // CHUNK states of `width` words.
        unsafe {
            std::ptr::copy_nonoverlapping(state.as_ptr(), base.add(offset * set.width), set.width);
        }
    }
}

struct Arena {
    chunks: Box<[AtomicPtr<u32>]>,
    claimed: AtomicBool,
}

pub struct SeenSet {
    width: usize,
    mask: usize,
    slots: Box<[AtomicU64]>,
    arenas: Box<[Arena]>,
}

impl SeenSet {
    /// A set of states of `width` words, with `2^capacity_log2` slots, for `workers` workers.
    /// It holds fewer states than slots: probes stay short while it is at most half full.
    pub fn new(width: usize, capacity_log2: u32, workers: usize) -> Self {
        assert!(width > 0, "a state has at least one word");
        assert!(workers > 0 && workers <= 1 << WORKER_BITS, "1 to 256 workers");
        let slots = (0..1usize << capacity_log2).map(|_| AtomicU64::new(0)).collect();
        let arenas = (0..workers)
            .map(|_| Arena {
                chunks: (0..CHUNKS).map(|_| AtomicPtr::new(std::ptr::null_mut())).collect(),
                claimed: AtomicBool::new(false),
            })
            .collect();
        SeenSet { width, mask: (1 << capacity_log2) - 1, slots, arenas }
    }

    /// The writer for `worker`'s arena. Panics if it was taken already.
    pub fn writer(&self, worker: usize) -> Writer<'_> {
        let claimed = self.arenas[worker].claimed.swap(true, Ordering::AcqRel);
        assert!(!claimed, "worker {worker}'s arena has a writer already");
        Writer { set: self, worker, len: 0 }
    }

    pub fn width(&self) -> usize {
        self.width
    }

    /// Starts loading the slot `hash` probes first, so a later `insert` with it doesn't
    /// wait for memory. Inserting states found together this way overlaps their cache misses.
    #[inline(always)]
    pub fn prefetch(&self, hash: u64) {
        let slot = &self.slots[hash as usize & self.mask];
        #[cfg(target_arch = "aarch64")]
        // SAFETY: a prefetch is a hint; it reads nothing and can't fault.
        unsafe {
            std::arch::asm!("prfm pldl1keep, [{0}]", in(reg) slot as *const AtomicU64, options(nostack, preserves_flags, readonly));
        }
        #[cfg(not(target_arch = "aarch64"))]
        let _ = slot;
    }

    /// The state `id` names.
    ///
    /// # Safety
    ///
    /// `id` came from this set: an insert into it returned it. An id from another set may
    /// name words that don't exist, or that a writer is still writing.
    #[inline]
    pub unsafe fn get(&self, id: StateId) -> &[u32] {
        self.published(id)
    }

    /// The state a published `id` names. Only called with ids read from this set's slots,
    /// which are published.
    #[inline]
    fn published(&self, id: StateId) -> &[u32] {
        let (chunk, offset) = (id.index() / CHUNK, id.index() % CHUNK);
        let base = self.arenas[id.worker()].chunks[chunk].load(Ordering::Acquire);
        // SAFETY: a published id's words were written before its slot was (the CAS is
        // Release, and loading the slot is Acquire), and its chunk never moves or changes
        // again.
        unsafe { std::slice::from_raw_parts(base.add(offset * self.width), self.width) }
    }
}

impl Drop for SeenSet {
    fn drop(&mut self) {
        for arena in &self.arenas {
            for cell in &arena.chunks {
                let base = cell.load(Ordering::Acquire);
                if !base.is_null() {
                    // SAFETY: `append` made `base` from a boxed slice of CHUNK * width words.
                    drop(unsafe {
                        Box::from_raw(std::ptr::slice_from_raw_parts_mut(base, CHUNK * self.width))
                    });
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hash;

    #[test]
    fn a_state_is_new_once() {
        let set = SeenSet::new(3, 4, 1);
        let mut w = set.writer(0);
        let a = [1, 2, 3];
        let Inserted::New(id) = w.insert(&a, hash::words(&a)) else { panic!() };
        assert_eq!(w.insert(&a, hash::words(&a)), Inserted::Seen(id));
        // SAFETY: `id` came from this set.
        assert_eq!(unsafe { set.get(id) }, &a);
    }

    #[test]
    fn colliding_states_are_told_apart() {
        // Every state gets the same hash, so each probe compares the words.
        let set = SeenSet::new(2, 6, 1);
        let mut w = set.writer(0);
        let ids: Vec<_> = (0..20)
            .map(|i| match w.insert(&[i, i + 1], 42) {
                Inserted::New(id) => id,
                seen => panic!("{i}: {seen:?}"),
            })
            .collect();
        for (i, id) in ids.iter().enumerate() {
            let i = i as u32;
            assert_eq!(w.insert(&[i, i + 1], 42), Inserted::Seen(*id));
        }
    }

    #[test]
    fn workers_racing_store_each_state_once() {
        let set = SeenSet::new(2, 16, 8);
        let news: Vec<usize> = std::thread::scope(|s| {
            let handles: Vec<_> = (0..8)
                .map(|t| {
                    let set = &set;
                    s.spawn(move || {
                        let mut w = set.writer(t);
                        let mut news = 0;
                        // Every worker inserts the same states, in a different order.
                        for i in 0..10_000u32 {
                            let k = (i * 7919 + t as u32 * 104_729) % 10_000;
                            let state = [k, !k];
                            if let Inserted::New(_) = w.insert(&state, hash::words(&state)) {
                                news += 1;
                            }
                        }
                        news
                    })
                })
                .collect();
            handles.into_iter().map(|h| h.join().unwrap()).collect()
        });
        assert_eq!(news.iter().sum::<usize>(), 10_000);
    }

    #[test]
    #[should_panic(expected = "the seen set is full")]
    fn a_full_set_says_so() {
        let set = SeenSet::new(1, 2, 1);
        let mut w = set.writer(0);
        for i in 0..5 {
            w.insert(&[i], hash::words(&[i]));
        }
    }

    #[test]
    #[should_panic(expected = "has a writer already")]
    fn an_arena_has_one_writer() {
        let set = SeenSet::new(1, 4, 1);
        let _a = set.writer(0);
        let _b = set.writer(0);
    }
}
