# P2-AJ: the Metal compile has no deadline (specs/tcp.spock two_peers hangs)

    gpucheck specs/tcp.spock --model two_peers --backends metal --safety-only

- Engine: ok, 1,182 distinct, depth 14, 6,322 generated, 0.06 s.
- PackedCpu: ok, 1,182 distinct (widens seq 3 -> 7).
- Metal (gpu4): the seq_cap 3 try overflows; the seq_cap 7 kernel (1,314,365 B of MSL; `build_action` is a
  single 90-case switch of 22,009 lines) never finishes compiling: MTLCompilerService runs at ~100% CPU and
  3.4-4.2 GB RSS for more than 270 s; gpucheck is blocked in run_metal -> createComputeProgramVariant
  waiting on the XPC reply.
- Splitting `build_action` into 90 `__attribute__((noinline))` per-action functions compiles the same
  source in 2.08 s (lib 1,036 ms + pipeline 1,047 ms).
- Fix: compile with a deadline and fall back to the CPU engine; bound function size in msl.rs (one noinline
  function per flat action, noinline check_step_props / enabled_mask pieces).
