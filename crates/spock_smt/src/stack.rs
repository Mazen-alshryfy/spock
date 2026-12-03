//! A big stack for the passes that recurse over a spec.

/// Runs `f` on a 256 MiB stack, as the engine runs a check. Encoding, decoding and the other
/// passes recurse once per level of a spec's expressions, so a spec nested a few thousand
/// levels deep overflowed the caller's stack and aborted the process (P1-AA). A panic in `f`
/// is resumed on this thread. Without threads (wasm) `f` runs here.
pub(crate) fn on_big_stack<R: Send>(f: impl FnOnce() -> R + Send) -> R {
    if cfg!(target_family = "wasm") {
        return f();
    }
    std::thread::scope(|s| {
        let joined = std::thread::Builder::new()
            .name("spock-smt".to_owned())
            .stack_size(STACK_BYTES)
            .spawn_scoped(s, f)
            .expect("a thread")
            .join();
        joined.unwrap_or_else(|panic| std::panic::resume_unwind(panic))
    })
}

/// The stack of `on_big_stack` and of the prover's worker threads.
pub(crate) const STACK_BYTES: usize = 256 << 20;
