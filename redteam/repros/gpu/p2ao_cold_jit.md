# P2-AO: the cold Metal JIT, 6 to 36x slower since e8c8096

Cold means both of Metal's caches miss: the front end's (MSL to AIR) and the back end's
compiled pipelines. That is what the first `spock check --gpu` of a model pays, and every run
after an edit that changes the MSL. `redteam/gpu/mslcompile.rs` measures it by default: each
repeat adds `if (gid == NONCE) return;` to every kernel. A comment nonce (`--front-end-only`)
misses only the front end's cache, which made this look like 2.2-2.9x.

Reproduce: `gpucheck FILE --model M --backends packed --safety-only --max-distinct 200000
--dump-msl PREFIX`, then `mslcompile PREFIX.<bits>.metal --repeats 3` (add `--kernels
expand_and_insert` from 3753385 on, which builds only that pipeline up front).

| Model | gpu4 (5b564b6) | e8c8096 | 5644506 | 3753385 up front | 3753385 scatter, past 64 MiB |
|---|---:|---:|---:|---:|---:|
| acp_sb three_participants | 373 ms | 2,316 ms | 1,581 ms | 1,210 ms | 450 ms |
| dijkstra_mutex four | 293 ms | 5,486 ms | 5,057 ms | 4,315 ms | 860 ms |
| bcast_byz four | 1,035 ms | 24,963 ms | 19,914 ms | 16,367 ms | 4,697 ms |
| nbacc_ray97 two | 877 ms | 31,484 ms | 33,020 ms | 27,390 ms | 7,460 ms |
| tcp two_peers (seq 3) | | | 9,650 ms | 5,387 ms | 4,661 ms |

Medians of 3 (load 9 to 16). The gpu4 and e8c8096 columns are from an earlier session at
load ~14.

**Effect on `spock check --gpu`:** nbacc_ray97 two compiles past the 20 s deadline, falls back
and checks on the CPU in 22 ms, so the run takes 20.1 s. The compile is abandoned, so it never
reaches the cache: the 2nd, 3rd and a 4th run 12 minutes later took 20.1 s each (r21,
3753385). Any model near the deadline flips to this under load, for good.

**Cause:** `run_actions<Sink>` is straight-line: per action, its own fault handling, 5
`record_fault` calls and an inlined `sink.emit` (MLP batch, `flush_pending`, CAS loop). On
bcast_byz (257 actions), making `emit` noinline takes the back end from 17.8 s to 5.0 s;
noinline `record_fault` as well brings the whole compile to 3.8 s.

**Measured fix:** `msl_looprun.py IN OUT` rewrites `run_actions` into a loop over the action
index with a `switch` (dead-end actions `return false`), so the sink and the fault code are
compiled once. Cold, e8c8096's MSL: acp_sb 2,290 -> 498 ms, dijkstra 7,453 -> 664 ms,
bcast_byz 22,060 -> 2,125 ms, nbacc 32,141 -> 1,639 ms. Compile time only; the BFS and
parity still need checking.
