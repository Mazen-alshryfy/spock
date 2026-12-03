//! Threads, where there are any: wasm has none (RFD0011), so there a search has one worker,
//! and a check runs on the thread that asks for it.
//!
//! A search with one worker runs it on the coordinator's thread, which does the worker's part
//! of each task itself, in the order a worker thread would: the same path on every target, so
//! the native tests at one worker run the code wasm runs.

/// Whether this build can start threads.
pub(crate) const THREADS: bool = !cfg!(target_family = "wasm");

/// How many of `workers` workers a search runs: all of them, or one without threads.
pub(crate) fn workers(workers: usize) -> usize {
    if THREADS { workers.clamp(1, 255) } else { 1 }
}

/// Whether a search with `workers` workers runs its one worker on the coordinator's thread.
pub(crate) fn inline(workers: usize) -> bool {
    workers == 1
}

/// How many meet at the workers' barriers: every worker and the coordinator, or only the
/// coordinator, when it runs the one worker itself.
pub(crate) fn parties(workers: usize) -> usize {
    if inline(workers) { 1 } else { workers + 1 }
}

/// Runs `f` on a big stack, for a spec's deep recursion, and catches its panic, a bug in the
/// engine, for the check to report. Without threads it runs on this thread's stack, and a
/// panic aborts.
pub(crate) fn on_big_stack<R: Send>(f: impl FnOnce() -> R + Send) -> std::thread::Result<R> {
    if !THREADS {
        return Ok(f());
    }
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn_scoped(s, f)
            .expect("a thread")
            .join()
    })
}
