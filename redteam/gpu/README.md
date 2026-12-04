# redteam/gpu: spock_gpu's bug-finding and benchmark tools

spock_gpu (RFD0010) checks a model on the GPU with exact bit-packed states: Metal on macOS, CUDA
on Linux with an NVIDIA GPU. These tools check that it is as correct as `spock_engine`, answer for
answer and count for count, and measure how fast it is.

**The oracle rule: compare RAW GPU answers.**
- `spock_gpu::check` replays every GPU violation and error on the CPU. That replay hides any
  wrong violation, so never take its answer as the GPU's.
- The packed CPU backend (`Backend::PackedCpu`) shares the lowering with Metal and CUDA. It agrees
  with them on lowering bugs, so it is not an oracle either.
- The truth is `spock_engine` (the CPU engine), through the same front end. For the largest
  models the truth is TLC's published count (LamportMutex N=4).
- `gpucheck` prints each backend's answer before any replay.

**Requirements:**
- For the GPU rows: macOS with Metal, or Linux with an NVIDIA GPU, its driver and `clang++` (the
  CUDA backend compiles CUDA C++ to PTX with clang at run time). The packed and cpu rows run
  anywhere.
- Python 3.

## Build the driver

`gpucheck` is an example of spock_gpu (`crates/spock_gpu/examples/gpucheck.rs`), so clippy
builds it with the workspace. `mslcompile.rs` and `metalinit.rs` call Metal directly and stay
here: copy them into `crates/spock_gpu/examples/` to build them, and delete the copies after.

```sh
cp redteam/gpu/mslcompile.rs crates/spock_gpu/examples/   # macOS only
cargo gc build --release -p spock_gpu --example gpucheck --example mslcompile
# target/release/examples/gpucheck; copy it to ~/.cache/spock/ before long runs
```

The same command, without mslcompile, builds the CUDA backend on Linux. `metalinit.rs` times what every `--gpu` run pays before its first kernel on Metal:
device creation (28-34 ms on an M4 Pro), the queue, a buffer and a cached library.

`gpucheck FILE [--model M] [--backends cpu,packed,metal,cuda,api,lower] [--workers N] [--dump-msl PREFIX]
[--safety-only] [--drop-step-properties] [--max-distinct N]` prints one JSON line per backend.
`metal` and `cuda` both run the platform's GPU (`spock_gpu::run_native_gpu`); the name only
labels the row, and the tools here ask for `metal` on both.
- Outcomes: `ok`, `invariant:NAME@DEPTH`, `property:NAME@DEPTH`, `deadlock@DEPTH`, `error:…`,
  `eval_error`, `int_overflow`, `seq_overflow`, `max_distinct`, `overflow_32` (an Int past 32 bits),
  or `set_domain` (a runtime set element outside its finite GPU domain). `spock_gpu::check` falls
  back to the CPU engine for the last two.
- Or a row with one of `ineligible` (the CPU engine runs it), `pack_error`, `run_error`, or
  `seed_done` (the engine decided the model at its initial states).
- The packed and metal rows retry int widths and Seq capacities as `check_with_options` does.
- `lower` prints the layout (bits, words, flat actions, kernel) without running anything.
- `api` runs `spock_gpu::check(Backend::Auto)` itself, with the CPU replay, as `spock check --gpu`
  does.
- `--safety-only` drops temporal properties; liveness models are Ineligible otherwise.

spock_gpu's API moves fast. When gpucheck stops building, mirror `check_with_options` again.

## The GPU slot

On a Mac shared by several sessions, every GPU job runs inside one slot, `slot.py`:
- `slot/gpu-run` holds a lockf(1) lock on `/tmp/axo-gpu.lock`.
- `slot/with-timeout` kills the job's process group after a deadline (exit 124) and reports its
  wall clock and load, so time spent waiting for the slot isn't measured.
- `cat /tmp/axo-gpu.holder` shows who holds the slot.
- Keep each hold to a few minutes. `fuzz_chunks.py` splits fuzzing into chunks for this reason.
- Set `SPOCK_GPU_WHO` to label your jobs. Set `SPOCK_GPU_RUN=off` on a machine of your own.
- On Linux, without a shared `/tmp/axo-gpu/gpu-run`, the slot is `flock /tmp/axo-gpu.lock`.

## Hangs on Metal

A Metal dispatch that never ends can't be stopped from the host: killing the process, its
deadline and `with-timeout` don't reach the GPU. macOS's WindowServer watchdog reboots the machine
about 40 s after the GPU stops answering (P0-X did this on an M4 Pro). So, before running a new
shape of large level on Metal:
- validate it on CUDA first, where a hung kernel can be killed, or on Metal with small levels;
- dump the MSL (`--dump-msl`) and check that every probe loop is capped: `max_probe = min(..)`,
  with fault 7 on exhaustion (39cc560 and later);
- keep `with-timeout` at 30 to 40 s, and tell everyone sharing the machine if it hangs.

`regress.py --big` holds the models that hung Metal before 39cc560.

A dispatch that ends can still be too long. One invariant whose loops nest past the per-thread
budget keeps one GPU thread busy for as long as its iterations take (about 60 ns each on the M4
Pro and the RTX 2080 Ti): P1-W's heavy2 runs 268M of them, 13.9 s in one CUDA kernel. Estimate a
new heavy shape from a 64x lighter one first. A spec that holds the marker `GPU-UNSAFE-ON-METAL`
is skipped on macOS by `cli_speed.py` and `capped_diff.py` (unless `--force`) and left out of
`regress.py`'s groups.

## Tools

| Tool | Oracle | Found |
|---|---|---|
| `verify.py FILE..` (`GPUCHECK=BIN`) | Every model of each file through cpu, packed and metal. A violation must match in kind, property and depth (a type invariant by its field); ok must match distinct, generated and depth; an engine error must be a GPU eval_error or int_overflow. Another property at the same kind and depth is `DIFF-NAME`: recheck it alone, since the GPU may reach another violating state first when several properties fail at that depth. An ineligible, `overflow_32` or `set_domain` row is listed but isn't a mismatch. Prints `MISMATCHES N` and `NAME_MISMATCHES N`, and exits 1 if either is non-zero. `BACKENDS=metal` drops the packed row, for models of tens of millions of states. | the repros' status; P2-AN behind a same-depth violation |
| `regress.py [--groups a,b] [--big]` (`GPUCHECK=BIN`) | The strict regression: `verify.py` over every repro, probe and `regress/` directory, one group at a time in the slot. Deviations on its KNOWN list (each with its reason: the open P2-AI residual on Metal, and two same-depth races that aren't bugs) are reported as known; anything else is NEW and fails the run. `regress/` holds the probe sets that found P0-P ... P0-V and P2-AD ... P2-AN, as the audits ran them, and `slab_flat/` (08618aa's flat SLAB: novelty swings, a shared successor, deadlock, candidate chunking). | every fix since gpu4, on both backends |
| `probes/*.spock` (with `verify.py`) | Regression probes for multi-word bitsets (65..=512 elements): set operations at the 32/64-bit word boundaries, composite elements, maps of sets, the `possible` masks (`wide_*`); and every consumer of a temporary set holding an element outside its type (`set_domain_*`), which must agree or fall back. Also: `choose_order` (constant sets of 10 value types against the engine's order), `quant_range` and `quant_range_binder` (the `QuantRange` loop), `set_elems`, `range_set`, `dyn_map` (d6c7b13's coverage), `deep_batch/` (batched narrow levels: faults, `--max-distinct` and table growth inside a batch), `init_pack/` (parallel packing of 16,384+ initial states) and `burst/` (levels far past the GPU's growth estimate on every table, batched bursts, SLAB frontier growth; `burst/big/` has 17M to 35M states). | P0-U's filter path; P0-W, P0-X, P1-U |
| `corpus.py SPECS OUT` (`GPUCHECK`, `TIMEOUT`, `WORKERS`, `EXTRA`) + `corpus_report.py OUT/results.jsonl` | Every model of a specs dir, one at a time in the slot, resumable. The report compares strictly: a violation must name the same property at the same depth (a type invariant by its field). It also lists eligible models with timings, the rest, and the ineligibility reasons. | specs/coffee_can (P2-AG), paxos three_acceptors (P2-AI), tcp two_peers (P2-AJ) |
| `gpu_fuzz.py --seeds A:B` (`--avoid` known triggers) + `fuzz_chunks.py LO HI STEP OUT` | Random models in the GPU-eligible subset: fields of every packed kind, sets, maps, Options, variants, bounded Seqs, `enabled`, `steps_to`, `.flatten()`, runtime ranges, padding to reach all three Metal tables; `--focus wide` puts a multi-word `Set<0..=99\|127\|200>` field in every model. Rules in its header: P0 GPU-OK-BUT-VIOLATED, P1 GPU-CRASH, P2 GPU-OK-BUT-ERROR, GPU-COUNTS, GPU-SPURIOUS, GPU-RUN-ERROR, P3 GPU-DEPTH, GPU-SLOW-JIT (a compile over `--slow-jit-ms`, default 5,000). A violation on which the engine and the GPU disagree is rechecked one property at a time. `--focus d6` adds runtime `Set<Int>` literals (with `choose`, `.min()`, `.len()`, quantifiers), runtime ranges, `(lo..=hi) - {..}` binders, `.flatten()` and dynamic-key updates of struct- and tuple-valued maps. `--max-rss-mb` (default 4096) kills a run past that resident memory: `P1 GPU-RSS` when the engine alone stayed under it. More known triggers: `oob_map_key`, `big_range`. | P0-P, P0-Q, P0-S residual, P2-AE…AG, P2-AH, P2-AI, P2-AK, P2-AN, P0-V (`--focus d6`, seed 32063), P1-S's shape, P2-AV (seed 55028) |
| `write_range_fuzz.py --seeds A:B [--backends packed,metal] [--gen 2]` | Since 2871dff a write whose value `value_range` proves fits its field has no range check. Each seed writes a random expression over two or three inputs (Range fields, sets of up to 130 elements, sequences, structs, maps of values, structs and enums, Options, variants, Ints, big inputs: + - * / %, negation, if, let, len, min/max, head, struct fields, lookups, struct literals with computed fields, enum comparisons) into a Range field, a map value, a sequence slot, an Int (signed, or unsigned-3 in programs with no subtraction), an Enum, a struct field, a tuple component, an Option or a variant payload, through a plain write, a `let`, an if/else of two writes or a `one_of` variable. The target's range is the expression's exact range (brute force) with an end moved in or not: the engine reports the field's type invariant exactly where a check is needed, and the raw packed and Metal/CUDA rows must agree, verdict and depth, or counts when ok. The dumped MSL says whether each write's check was kept or elided (tallied per target), and a narrowed target with no check is a finding by itself. Run it in the slot. | generator 1: none at 2871dff (Metal and CUDA 0:2000). Generator 2 at 2871dff, 0:2000 (1,946 eligible specs): Metal, P1-AD (seed 461: Metal loses an inlined action's division by zero; fixed fbf9ace); CUDA, none; 813 narrowed targets, all checked |
| `scale.py [--flagships]` | Synthetic models in `models/` with answers known in closed form, for every Metal table (QUOT32 ≤ 52 bits, INLINE62 53–62, SLAB above), table growth, rehashes and the paged slab; conv512 and conv540 sit at 16 and 17 words, either side of the register-promoted `get_word`/`set_word` switch. `--flagships` adds LamportMutex N=4 against TLC's 561,679,480 (~25 GB). `models/chain_tiers.spock` is chain20000 on every table, for the cost of a level (P2-AT). | (exact) |
| `bench/gpu_bench.py --cases bench/cases_main.json` | Wall-clock benchmark following the leo-code-bench rules. Every run is in the slot, with one warm-up, then alternating backends. It records provenance (snapshot, WIP diff hash, binary hash, machine), the load per run, and gpucheck's breakdown (seed, JIT, BFS, expand, claim, rehash). The answers must agree in every run. | below |
| `mslcompile.rs FILE.metal [--front-end-only \| --warm]` | The cold Metal JIT time of one dumped MSL file (`gpucheck --dump-msl`), front end (library) and back end (pipeline) apart. Every repeat adds `if (gid == NONCE) return;` to each kernel, so both the front end's cache and the back end's compiled-pipeline cache miss: what a first `spock check --gpu` pays. A comment nonce (`--front-end-only`) defeats only the front end's cache, which hid most of P2-AO. Never clear the shared shader cache. | the JIT numbers below; P2-AO |
| `cli_speed.py SPOCK SPECS OUT [--rounds 3] [--workers 12]` | What `spock check --gpu` costs or saves end to end, per model: warm wall clock against the CPU engine, rounds alternated, the --gpu runs in the slot; the JSON must agree. Sorted so the models where --gpu loses come first. | the gpu/cpu table in the results |
| `capped_diff.py SPOCK SPEC[:M,...]... [--cap-mb 4000] [--secs 60]` | For specs whose lowering or emission may blow up (P1-V): each model through `spock check --json` and `--gpu --json`, the GPU run in the slot under `rsscap.py` (kills its process group past the cap or the deadline). Wall clocks, peak RSS, the `spock:` note, whether the JSON agrees. | exit 1 if a run was killed or disagrees |
| `msl_looprun.py IN.metal OUT.metal` | Rewrites a dumped MSL's straight-line `run_actions<Sink>` (one block per action with its own fault handling and an inlined `sink.emit`) into a loop over the action index with a `switch` dispatch, for comparing JIT times with `mslcompile`. | P2-AO's fix, measured |

## Results at c765f59 and 7b6d966 (2026-12-03): Metal (M4 Pro) and CUDA (RTX 2080 Ti)

**Regression** (`regress.py`, all 19 groups and `big`): at 7b6d966, no new deviation on Metal (the
P2-AI residual's 6 compiler crashes, CPU fallback, and e_any_order_err) or CUDA (0 mismatches;
the `TypeOK (field)` naming is fixed since c765f59, leaving the i_20k_two_viol race). No Metal
hang on the flat SLAB's kernels: every probe loop is capped (`claim_candidates_flat` 511,
`rehash_table_flat` 1,023, fault 7), and `SlabFlatSink::emit` raises fault 6 past its buffer.

**CLI and engine** (`spock check --json` against `--gpu`, timeout 120 s): Metal, all 184 models, 0
differences on the 182 that finish (ewd998 four and mc_reachability graph_7 fall back for liveness
and time out on both sides), 52 on the GPU and 7 decided at the initial states; CUDA, 179 models
(the 5 largest skipped), 0 differences, 50 on the GPU. The engine at cde0a43 against c765f59
(v0.11.0's), 4 and 1 workers: 183 models, 0 differences (graph_7 passes 26 GB on the CPU).
c765f59's inline-gate cap (200 us a level) takes specs/inner_serial mc from 1.72-1.74 s to
1.34-1.38 s at 12 workers and leaves narrow_branchy, wide_branchy and chain20000 as they were
(`perf/engine_ab.py`).

**Fixed in this window, verified at 7b6d966:**
- P2-AR (bbe00c5, and 08618aa's flat SLAB): the SLAB slab was sized from the observed novelty, so
  an all-new level after duplicating ones overflowed it, and the check fell back to the CPU.
  nov_spike_big (17.2M states) took 4.24 s and 2.48 GB with `--gpu` on CUDA at c765f59, more than
  the CPU alone (3.73 s); at 7b6d966 its BFS takes 126 ms.
- P2-AQ (c765f59): the CUDA compile deadline was one instant for the whole cascade, so a long
  QUOT32 BFS made the next tier's compile fail. chain_big2 is exact again on CUDA (116.5 s).
- P2-AS (since e8c8096): Metal's partitioned SLAB gave up when many states shared a successor (a
  reset). comm8r (16.8M states) is exact on Metal at 7b6d966 (BFS 967 ms).
- The PTX cache (bbe00c5) heals a truncated or garbage entry: the next run deletes it,
  recompiles and rewrites it.

**Fixed in 333dfcc, verified at 333dfcc:** P1-V for `all`/`any` (a runtime loop over the words of
a multi-word set, a binder-free body lowered once, a 4M-node unroll budget, emission stopping at
the source cap). `capped_diff.py` over the 17 P1-V models (`repros/gpu/p1v_*` and the fuzz seeds):
the same JSON as the CPU on Metal and CUDA, peak RSS at most 61 MB (Metal) and 127 MB (CUDA); d4
falls back on the trip product in 0.1 s (33.9 s and 2.0 GB at 7b6d966), step3 and nest m3 run on
the GPU (both passed 8 GB before). The flat 205-action shape runs on the GPU, after a 12.35 s cold
Metal JIT at load 20 (warm 30-34 ms). `regress/wide/words_loop` probes the new loop (word
boundaries, offset and negative domains, a partial last word, error and false order across
words, nesting, `next`): 17 models, 0 mismatches on Metal and CUDA. regress.py at 333dfcc: 0 new
on darwin and on linux. gpu_fuzz.py at 333dfcc, 400 seeds each: Metal default (249 eligible: QUOT32 73,
INLINE62 31, SLAB 145) and wide (105 eligible), CUDA wide (91) and d6 (55): no findings but one
expected fallback (seed 44229, 402 flat actions past the 8 MiB source cap). `--gpu --max-distinct`
stops at the same state as the CPU at every limit tried (two_rms: 100,000, 1,000,000, the full
1,321,761), with no replay.

**Fixed in ae92daa:** P1-W (every set loop shares the 65,536-trip budget, a state of more than 4M
evaluations is Ineligible, a loop with runtime bounds faults to the CPU: `loop_budget` in
gpucheck; verify it on Metal with `--backends lower` only, and the end-to-end runs, tA2
included, on CUDA), the P1-V residual (a 2M-visit lowering budget; `choose` and comprehension
leaves charged; `capped_diff.py` gives the CPU's JSON at 138 MB on Metal and 124 MB on CUDA),
P1-Y (a 256 MiB lowering thread that gives up past 2,000 levels), P2-AU (binders run every
fallible part; consumers keep the errors of what they drop) and CUDA's SLAB ids at 2^31.
**Fixed in 90b1f53:** the P2-AU residual (a duplicate map key, `enabled()` with a failing `let`,
action-call arguments the callee ignores); `regress/dropped_errors` (155 models) holds the probes.
**Fixed in 2ba44b0:** P1-AB, `spock_engine::seed` on the caller's stack (`--gpu` aborted at 10,000
nested steps). The P2-AI residual no longer reproduces at ae92daa, so its KNOWN entries are gone.

**Fixed in 2871dff:** P1-AC (lowering environments hold `Rc<Sym>`: 1,900 `let`s of a 32-field
record check on the GPU at 73 MB, 6.0 GB before; a 300-level tuple pattern at 60 MB, past 4 GB
before) and P2-AV (a computed sequence length is bound once, and a write `value_range` proves in
range has no range check and no early return: seed 55028 compiles in 0.6 s, 38-46 s before, and
`check --gpu` takes 0.1-0.4 s, 20 s before). `write_range_fuzz.py` fuzzes those dropped checks.

**Fixed in fbf9ace:** P1-AD (Metal lost an inlined action's evaluation error; every action is
outlined on Metal now). **Fixed in cb0fdc3:** P2-AX (`(lo..=hi).len()` past 2^24 elements is the
engine's error on the GPU too). Neither has a KNOWN entry any more.

**Open:** double work: `--gpu` seeds on the CPU, and a fallback after lowering or a replay runs
`spock_engine::check` again (tA2 20.1 s against 10.2 s, q13 25.1 s against 18.7 s). P2-AT (deep,
narrow models: Metal's INLINE62 and SLAB and every CUDA tier pay a host
round trip a level, 255-274 us on Metal and 44-56 us on CUDA; chain_tiers' 20,001 levels take
5.1-5.5 s on Metal against 0.02-0.08 s for the CPU engine's whole check), and the cascade
restarting from the initial states (chain20k_big2 10 s on Metal). P3s: since 5bbd6e4, Metal's
flat SLAB hands any level of 4M+ successors to the partitioned SLAB, duplicates or not
(`regress/slab_flat/dup_wide`: 278,528 states, BFS 48-53 -> 93-118 ms); the PTX cache key holds
the string "clang++", not clang's size and mtime, when clang is found on PATH; and every CUDA
compile spawns `clang++ --version` (25-33 ms, most of a warm JIT) before the cache lookup.

**End to end** (`cli_speed.py`, `spock check` at 12 workers against `--gpu`, warm, 3 rounds
alternated, the 52 corpus models the GPU takes; M4 Pro, load 6-18): 43 are slower with `--gpu`,
by 30-70 ms (CPU 11-45 ms, GPU 49-107 ms; Metal device creation alone is 28-34 ms). Break-even
is about 70 ms of CPU time. The 9 faster: simple_regular eight 1.0x, lamport_mutex three_procs
3.4x, ewd998 small 6.9x, pcon_proof mc 7.3x, paxos_commit two_rms 9.2x, dijkstra_mutex four 27x,
key_value_store small 31x, elevator safety_large 35x (56.1 -> 1.6 s), safety_medium 62x. On CUDA
(RTX 2080 Ti) the fixed cost is ~0.3 s (dlopen libcuda 94 ms, cuInit 18 ms, cuCtxCreate 160 ms,
plus the `clang++ --version` spawn): tiny models 0.01 -> 0.31 s, lamport three_procs 0.72-0.86 ->
0.36-0.38 s, two_rms 2.6-2.8 -> 0.41 s.

A violation the GPU finds is replayed by running the whole check again on the CPU (lib.rs:438-449),
so `--gpu` never speeds up a failing check: burst/big2_q32 one_viol (20,248,639 states, depth 21)
takes 1.24 s on 12 CPU workers and 1.44 s with `--gpu`, the same JSON.

**Metal flagships at 7b6d966** (raw BFS, a Mac in desktop use, load 4-6.5): EWD998 N=4 1.85-2.84 s
over 8 runs (RFD0010 and the paper give 1.326 s on an idle machine); tcommit RM=14 74-96 ms;
PaxosCommit two_rms 50-69 ms through `spock check --gpu`.

**CUDA flagships at 7b6d966** (RTX 2080 Ti, raw, warm, exact): EWD998 N=4 BFS 0.70-0.72 s
(1.05-1.11 s in all), KeyValueStore k2v2t4 1.93 s (2.29-2.34 s), tcommit RM=14 26.0-26.6 ms,
PaxosCommit two_rms 24.3-24.5 ms (c765f59: 22.9-23.2 ms; `spock check --gpu` 0.39-0.42 s warm,
0.97-1.01 s with the PTX cache off, against 2.65-3.18 s on 12 CPU workers), nbacc_ray97 two's
warm JIT 31-40 ms.

**Warm Metal, c765f59 against cde0a43** (median of 5, load 16-18): the flat SLAB (08618aa) cut
LamportMutex three_procs from 90 to 55 ms of BFS and paxos_commit two_rms from 92 to 65 ms. Its
larger loop+switch module costs 28-50% more cold JIT on those two (581 -> 744 ms, 528 -> 790 ms,
IR nonce, medians of 3). 5bbd6e4's worst-case slab (P2-AR) adds a rehash to two_rms (BFS 59-70
-> 73-75 ms).

## Results at cde0a43 (2026-12-03): Metal (M4 Pro) and CUDA (RTX 2080 Ti)

**Regression** (`regress.py`, every group): no new deviation on either backend. Metal: the P2-AI
residual's 6 compiler crashes (CPU fallback) and e_any_order_err. CUDA: 0 mismatches; 14 name
mismatches, 13 of them the `TypeOK (field)` naming (P3, open) and one same-depth race.

**Bursts** (the P0-W, P0-X and P1-U fixes, 39cc560 and cde0a43), exact on both backends, raw and
through `spock_gpu::check`: burst_q32/i63/slab (528,459 states; a 128x level after 64x ones),
burst_big (17,043,521; a 2^18 frontier at the proactive cap), big2_q32/i63/slab (34,603,007; a
2^19 frontier 32x past its estimate, on each table), slab_front/2/3 (SLAB frontier growth to
2,334,785). LamportMutex N=4 on CUDA now stops with a real cuMemAlloc OOM (it needs ~25 GB).

**CLI** (`spock check --json` against `--gpu`, all 179 models of `specs/` but 5 large ones): 0
differences on Metal and on CUDA; 50 models run on the GPU, 129 fall back or are ineligible.

**Flagships** (raw, exact against the engine; warm BFS):

| Model | States | Metal BFS (load 12-16) | CUDA BFS | CUDA total |
|---|---:|---:|---:|---:|
| EWD998 N=4 | 248,006,200 | 2.19-2.59 s | 0.70-0.76 s | 1.83-1.96 s |
| KeyValueStore k2v2t4 | 343,576,953 | 4.94-5.40 s | 1.92-1.96 s | 3.15-3.20 s |
| tcommit RM=14 | 4,799,352 | 99-111 ms | 27.4-27.6 ms | 2.02-2.05 s |
| PaxosCommit two_rms | 1,321,761 | 94-95 ms | 37.5 ms | 0.89 s |

(CUDA at 64586e4. Its totals are mostly the clang JIT, 0.3-1.1 s.)

**Cold Metal JIT (P2-AO)**, both caches missing, medians of 3: cb22fd1 -> 58c50fc acp_sb 1,483 ->
352 ms, dijkstra four 6,317 -> 418 ms, bcast_byz four 25,576 -> 1,615 ms, nbacc_ray97 two 47,024
-> 1,826 ms, sync_term seven 3,649 -> 389 ms, tcp two_peers 12,033 -> 2,616 ms.

## Results at bc94ff5 and 5644506 (2026-12-03)

**Regression** (`verify.py`, strict, 18 groups): 0 mismatches but the P2-AI residual's 6 compiler
crashes (CPU fallback), `dyn_map`'s d_oob_key (P3) and `set_elems`' e_any_order_err (two problems at
one depth, see the file). P0-V's 7 models and the 34-model `choose_order` differential agree raw
(40 mismatches at bc94ff5, including power-set binders, wrong since gpu4). P1-S's 5 models fall back
or run, in at most 32 MB.

**New paths, agreeing raw:** the `QuantRange` loop (33 models: order and short-circuit against
errors, the 64/65 and 65,536/65,537 boundaries, i32 max, no 32-bit wrap, the binder in every other
lowering path); batched narrow levels (12 models plus 7 `--max-distinct` limits inside a batch,
exact distinct, generated and depth); parallel init packing (9 models, 16,383 to 50,000 initial
states, widening during packing). Nested `QuantRange` loops multiply: 65,536 x 65,536 per state ran
150 s on one GPU thread without finishing (the budget is per quantifier).

**Engine** (bc94ff5's inline coordinator for frontiers of 128 or fewer): `spock check --json`,
d6c7b13 against bc94ff5 at 1, 3 and 4 workers, 180 models, 0 differences in verdict, counts, depth
or trace. chain20000 1,981 ms -> 14 ms at 12 workers; a narrow frontier with heavy branching (100
states x 2,000 successors x 200 levels) 0.60 -> 1.75 s; specs/inner_serial mc 1.30 -> 1.62 s.

**Cold JIT (P2-AO)**, with both caches missing (`mslcompile`): e8c8096's MSL compiles 6 to 36x
slower than gpu4's: acp_sb 373 ms -> 2.3 s, dijkstra four 293 ms -> 5.5 s, bcast_byz four 1.0 ->
25.0 s, nbacc_ray97 two 0.88 -> 31.5 s (past the 20 s deadline, so `--gpu` falls back after 20 s on a
model the CPU checks in 22 ms). The back end compiles `sink.emit` and `record_fault` inlined once per
action; a loop with a `switch` dispatch (`msl_looprun.py`) compiles them in 0.50, 0.66, 2.1 and
1.6 s.

## Results at e8c8096 and d6c7b13 (2026-12-03)

**Regression** (`verify.py`, strict, every repro and probe set, about 600 models): 0 mismatches and 0
name mismatches, except 6 Metal compiler crashes (`repros/gpu/p2ai_residual_inlined_guard_error` and
its three seqerr originals) that `spock_gpu::check` sends to the CPU. P0-U and P2-AN fall back
(`set_domain`); P2-AH, P2-AK and P2-AM agree exactly; P2-AL's CTIs replay (`smt/cti_replay.py`).

**New coverage at d6c7b13**, agreeing raw: runtime `Set<Int>` (`SetElems`: ascending order, dedup,
`choose`, errors), runtime ranges (`BitRange`, empty and negative, spans to 64), dynamic-key nested
map updates (aliased keys read the original map). An update at a key outside a map's key type is
eval_error on the GPU, a type violation on the engine (replayed, so check() is right).

**Scale and flagships**, raw Metal, exact: conv52…conv540 and dbl62…dbl130 as before; LamportMutex
N=4 561,679,480 / 4,003,020,830 / 65; EWD998 N=4 248,006,200 / 2,613,583,722 / 104 in 2.18 s
(BFS 2.11 s, load ~23); KeyValueStore k2v2t4 343,576,953 / 7,532,235,001 / 28 in 4.08 s (BFS
4.01 s, load ~20), the CPU engine's counts on four smaller configs agreeing exactly; paxos_commit
two_rms 1,321,761 / 15,242,979 / 28 (TLC's distinct and depth) in 158 ms against 1,283 ms.

**Cold JIT**: measured with a comment nonce, which defeats only the front end's cache, this read
2.2–2.9× slower than gpu4. With both caches missing it is 6–36× (P2-AO, in the bc94ff5 section).

## Results (2026-12-03; spock_gpu at the engine session's 04:06 tree on 5b564b6, "gpu4")

**Corpus** (`specs/`, 184 models, `--safety-only`):
- 89 eligible; **0 mismatches** in verdict, property, depth, distinct or generated.
- 7 are decided at their initial states; 84 are ineligible.
- 3 timeouts at 240 s: ewd998 four and mc_reachability graph_7 on the CPU side, and tcp two_peers on Metal (P2-AJ).
- 1 Metal compile failure: paxos three_acceptors (P2-AI).
- Ineligibility, by count:

  | Reason | Models |
  |---|---|
  | Int without a finite domain | 30 |
  | symmetry | 14 |
  | nested path update inside a map entry | 7 |
  | a runtime RangeSet outside a quantifier | 7 |
  | Seq domains | 5 |
  | Subsets | 3 |
  | recursion | 4 |

**Scale, raw Metal:**
- conv52/62/70/100: exactly 33,554,432 distinct, generated 33,554,432, depth 256.
- dbl62/70/130: exactly 16,777,216 distinct, 50,331,649 generated, depth 25.
- chain20000: 40,001 distinct, 79,999 generated, depth 20,001.
- LamportMutex N=4 MAX_CLOCK=5: 561,679,480 distinct (TLC's count, from warpspec's post), 4,003,020,830 generated, depth 65, in 16.97 s (JIT 0.41 s, BFS 16.43 s).
- EWD998 N=4 (`--drop-step-properties`): 248,006,200 distinct and 2,613,583,722 generated, the same as the CPU engine, in 2.92 s. The CPU engine at 12 workers takes 409.5 s.

**Fuzzing:**

| Campaign | Binary | Seeds | Eligible (quot32 / inline62 / slab) | Findings |
|---|---|---|---|---|
| gfz0–gfz2 | 02:10 | 0–400 | 263 | P0-P, P0-Q, P2-AF, P2-AG and count mismatches |
| gfz3–gfz5 | 02:10, 02:47 | 1000–1600, 5000–5600, 7000–7400, with `--avoid all` | 1,166 | 0 |
| gfz6, gfz7 | 03:12 | 9000–9500 (partial), 10000–10400 | 256 in gfz7 | P0-S residual (seed 9088) |
| gfz8, gfz9 | 04:06 | 20040–20440, 21000–22000 | 263; 657 (192 / 63 / 401) | P2-AH (seed 20025), P2-AI (seed 21671) |
| gfz10 (with rechecks) | 04:06 | 22030–22630 | 359 (106 / 39 / 213), 10 rechecks | P2-AK (seed 22309) |

**Speed.** Medians of 3, with a warm shader cache; the CPU engine at 12 workers; `bench/results`:

| Model | Distinct | CPU | Metal | Speedup |
|---|---:|---:|---:|---:|
| hour_clock hc | 12 | 9.6 ms | 38.8 ms | 0.2× |
| acp_sb three_participants | 54,944 | 30.6 ms | 59.1 ms | 0.5× |
| vote_proof three_acceptors | 6,962 | 60.1 ms | 193.4 ms | 0.3× |
| bcast_byz four | 14,424 | 93.1 ms | 54.4 ms | 1.7× |
| lamport_mutex three_procs | 724,274 | 367 ms | 102 ms | 3.6× |
| cf1s_folklore four_procs | 2,057,174 | 545 ms | 102 ms | 5.3× |
| ewd998 small | 1,520,618 | 603 ms | 100 ms | 6.0× |
| key_value_store small | 3,409,605 | 3,605 ms | 234 ms | 15.4× |
| coffee_can three_thousand_beans | 4,504,500 | 615 ms | 836 ms | 0.7× (seeding 460 ms) |
| dbl70 | 16,777,216 | 1,384 ms | 169 ms | 8.2× |
| conv52 | 33,554,432 | 2,641 ms | 281 ms | 9.4× |
| dijkstra_mutex four | 33,288,512 | 10,111 ms | 439 ms | 23× (CPU runs at load 12–22) |

- **The cold JIT is the main cost on small models.** Measured cold at load ~8:

  | Model | MSL | JIT | CPU engine, whole check |
  |---|---|---|---|
  | vote_proof | 6.9 MB | 4.3 s | 188 ms |
  | single_lane_bridge | 0.7 MB | 0.48 s | |
  | voting | 0.67 MB | 0.32 s | |
  | dijkstra four | 0.1 MB | 0.11 s | |

  - paxos three_acceptors lowers to 192 MB of MSL, because let-bound comprehensions are inlined into nested quantifiers.
  - In the corpus run, Metal beat the CPU end to end on 7 of 89 eligible models.
  - The JIT summed to 31.9 s, against 30.1 s for every CPU check together.
- **Init-heavy models are bound by host seeding** (coffee_can).
- **Deep, narrow models pay a round trip per BFS level** on both engines. On chain20000, Metal takes 0.154 ms per level; the CPU engine takes 6 µs at 1 worker and about 0.1 ms at 12.

## Gaps

- The CPU engine is the oracle, and the two share the front end and `spock_ir`. Front-end bugs
  need the engine fuzzers and the corpus's TLC parity (`spock_oracle`).
- Counterexample traces come from the CPU replay. The GPU returns only the verdict and depth, so
  only those are compared.
- Liveness isn't checked on the GPU. `--safety-only` drops it, and so leaves it untested here.
- Metal compile failures and hangs depend on Apple's compiler version. Record the macOS version
  with any finding (the bench provenance does).
