---
authors: Leandro Ostera <leandro@ostera.io>
state: draft
---

# RFD 0010 - Bit-Packed and GPU-Accelerated Exact-State Model Checking

## Summary

Compile eligible statically typed `spock_ir` models into a fixed-width bit-packed state
representation (`[u32; W]`) and an action-mask transition kernel, executing level-synchronous
breadth-first search directly on the GPU (starting with Apple Silicon Metal via in-process MSL
JIT, followed by cross-platform `wgpu`/WGSL and NVIDIA CUDA) while preserving **100% exact states**
(zero lossy 64-bit fingerprints) and exact verdict/state-count parity with `spock_engine`.

## Motivation

`spock_engine` already compiles `spock_ir` to native CPU machine code via Cranelift and sustains
up to 17.9M generated states/s on an Apple M4 Pro with exact states. Even so, large distributed
protocol models such as `ewd998` (`N = 4`, 248M distinct states), `lamport_mutex` (`N = 4`, 561M
distinct states), and `paxos_commit` (`RM = 3`, 1.36B distinct states) remain memory-bandwidth and
core-count bound on CPUs because:

1. Dynamic compound values (sets, maps, nested structs) still intern into a hash-consed arena store
   and chase pointers on every transition.
2. Exploring hundreds of millions of states is embarrassingly data-parallel across BFS levels.

Unlike untyped TLA+ tools (which must infer fixed shapes from `TypeOK` and shell out to `rustc` on
every edit), `spock_ir` already carries first-class static types (`Bool`, `lo..=hi`, finite atom
sorts, algebraic sums, structs, and 1D/2D total maps), and Apple Silicon provides unified memory
between CPU and GPU (48 GB on M4 Pro, zero PCIe copy overhead) plus ~40 ms in-process Metal MSL
JIT compilation.

## Core Design

### 1. Fixed-Width Bit-Packed State Layout (`PackedLayout`)

Given a concrete `spock_ir::Program` with evaluated constants, `PackedLayout` assigns every field
of `State` an exact bit offset and bit width inside `[u32; W]`:

| `spock_ir::Type` | Bit representation |
|---|---|
| `Bool` | 1 bit |
| `Range { lo, hi }` | `bits(hi - lo + 1)` bits, zero-shifted by `lo`; writes range-checked |
| `Atoms(k)` / unit `Variant(k)` | `bits(k)` bits (0-based index) |
| `Variant` with payloads | `bits(k)` tag bits + `max_i payload_bits(i)` bits |
| `Struct` / `Tuple` | Concatenated field bitfields |
| `Set<FiniteT>` (`\|U\| <= 1024`) | `\|U\|`-bit bitset (membership `&`, union `\|`, diff `& ~`, `len` = `popcount`) |
| Total `Map<FiniteK, PackedV>` | Flat array of `\|K\|` packed `PackedV` slots |
| Partial `Map<FiniteK, PackedV>` | Flat array of `\|K\|` `(present: 1 bit, val: PackedV)` slots |
| Unbounded `Int` field | Signed biased `B`-bit slot (default `B = 8`, i.e., `[-128, 127]`); runtime overflow sets `overflow_flag` |

**Zero silent integer wraparound:** Every write to an unbounded `Int` slot checks
`val < min_val || val > max_val`. If any transition overflows `B` bits, the GPU sets an atomic
`overflow_flag`, aborts the pass cleanly, and the host automatically widens `B` (`8 -> 16 -> 32`)
and retries (or falls back to Cranelift CPU if full `i64` range is required).

### 2. Wait-Free 100%-Exact-State GPU Hash Table (32-Bit Atomics Only)

Spock never trades soundness for lossy 64-bit fingerprints. Because Metal 3.2/4 and WGSL provide
native 32-bit `atomic_uint` CAS (not 64-bit CAS), `spock_gpu` uses a wait-free, SIMT-deadlock-free
3-kernel level-synchronous BFS protocol that stores **100% exact states** for any width `W >= 1`:

1. **Kernel 1 (`expand_frontier`):**
   - Each GPU thread `tid` reads `s = seen_slab[frontier_in[tid]]`.
   - Computes `enabled_mask(s)` and iterates set action bits (`ctz` + `m &= m - 1`), calling a
     shared `build_and_emit(s, k)` path to prevent GPU I-cache blowup across many action branches.
   - Evaluates `step_properties`, `invariants`, `state_constraints`, `step_constraints`, and
     deadlock (`gen_count == 0 && !terminal(s)`). Violations record `(violating_state, kind, id)`
     atomically and stop further levels.
   - Probes `seen_table` **read-only** (zero atomics, zero cache-line invalidation) and compares
     exact `W` words against `seen_slab`. Roughly 80–90% of generated states are already visited
     and dropped immediately.
   - Surviving unseen successors are appended to `candidates[]` via `atomic_fetch_add`.
2. **Kernel 2 (`claim_candidates`):**
   - Because `candidates[]` is now globally immutable across the kernel barrier, every thread
     `tid < cand_count` probes `seen_table` using 32-bit `atomic_compare_exchange_weak`:
     - `0` = empty
     - `1..=seen_count` = index into `seen_slab` (previous levels, immutable)
     - `0x8000_0000 | cand_idx` = claimed candidate in `candidates[]` (current level, immutable)
   - On CAS loss, the thread reads the winning entry and compares all `W` words directly from
     immutable memory — **zero spin-wait, zero SIMT warp deadlock, zero memory fences**.
   - On CAS win, the thread allocates `slot = atomic_fetch_add(&next_count, 1)`, copies its `W`
     words into `seen_slab[seen_count + slot]`, and records `(table_slot, seen_count + slot)` in
     `winners[slot]`.
3. **Kernel 3 (`commit_winners`):**
   - Over `slot < next_count`, rewrites `seen_table[table_slot] = new_id + 1` (clearing the
     temporary candidate bit) and appends `new_id` to `frontier_out[slot]`.
4. **Host-side dynamic growth between levels:**
   - If `seen_count + next_count > table_cap * 0.65`, the host allocates a 2x `seen_table` and
     dispatches a 10-line `rehash_table` GPU kernel in < 2 ms.
   - `seen_slab` grows on demand if needed.

### 3. Counterexample Replay Without Parent Pointers

Storing parent pointers during billion-state BFS wastes memory and bandwidth. Neither the packed
CPU runner nor the GPU kernels store parent pointers. When the GPU reports an invariant violation,
step-property violation, or deadlock at depth `D`, the host replays a bounded CPU search (or
invokes `spock_engine`) up to depth `D` to reconstruct Spock's exact shortest counterexample diff.

### 4. Eligibility and Graceful Fallback

GPU acceleration targets safety checking (`invariants`, `step_properties`, `deadlock`, `terminal`,
`constraints`, `step_constraints`). Models with temporal `properties`/`fairness`, `symmetry`,
`view`, unbounded `Seq`, variable-domain nested maps, or non-constant recursive functions report
their exact reason for ineligibility (and automatically fall back to Cranelift CPU unless
`--gpu` is explicitly requested).

### 5. Phased Implementation

1. **Phase 1 (`crates/spock_gpu`, packed CPU oracle):** `PackedLayout`, flat action-mask lowering
   from `spock_ir`, and a bit-packed CPU runner verified 1:1 against Cranelift across all eligible
   models in `specs/` (exact same verdict, distinct states, generated states, and depth).
2. **Phase 2 (Apple Silicon Metal backend):** In-process MSL codegen + `metal` crate JIT runner
   implementing the 3-kernel wait-free exact-state BFS in Unified Memory, verified 1:1 against
   Phase 1 and Cranelift across `specs/` + large-scale benchmarks (`ewd998 N=4`, `bakery`,
   `paxos_commit`).
3. **Phase 3 (CLI + cross-platform GPU):** Coordinate `--gpu` / `--backend` CLI flag with
   front-end; add `wgpu` (WGSL) and/or CUDA (`nvrtc`) backends emitting from the same
   `PackedProgram` IR.

## Implemented Architecture & Empirical Results (Apple M4 Pro Metal 3.2)

Empirical memory-hierarchy measurements (`crates/spock_gpu/tests/membench.rs`) on an Apple M4 Pro
(16 GPU cores, 48 GiB Unified Memory, 24 MiB SLC) revealed a 10–13x random-access cliff between
SLC-resident working sets (`<= 16 MiB`: 8.8B reads/s, 5.2B–6.4B CAS/s) and DRAM (`>= 1 GiB`:
838M reads/s, 394M CAS/s), alongside 130–167 GB/s sequential streaming and 2.5B–6.5B items/s
partitioned scatter.

Driven by those measurements, `crates/spock_gpu` implements a **three-tier, 100% exact-state,
radix-partitioned SLC-resident Metal 3.2 engine** (32-bit `atomic_uint` CAS only):

1. **`QUOT32` (`<= 52` state bits):** 4-byte/slot exact bijective quotient table (`biject_b`) with
   adaptive displacement width (`disp_bits` 6..=12), direct 4-way MLP probing when table `<= 32 MiB`,
   and radix-partitioned 2 MiB SLC-resident slices (`expand_scatter` -> `insert_partitions`) at scale.
2. **`INLINE62` (`53..=62` state bits):** 8-byte/slot `uint2` inline exact table with 2 MiB
   SLC-resident radix partitions (`expand_scatter` -> `claim_partitions` -> `commit_winners`).
3. **Paged `SLAB` (`> 62` state bits):** `P = 2048` radix partitions, compact 4-byte/slot
   `seen_table` (`(h2_11 << 20) | (lid + 1)`), and per-partition paged exact-state slabs
   (16K states/page allocated from pool buffers via GPU virtual addresses — zero copy-on-grow).

Compiler & codegen highlights:
- Dual auto-widening over unbounded `Int` widths (`[3/4, 6/8, 16, 32]`) and `BoundedSeq<T, cap>`
  capacities (`3 -> 7 -> 15 -> 31`) with canonical zero-padding.
- Multi-word `WideSet` (`65..=512` elements) with sound per-chunk `possible` bitmasks,
  `{ m for m in S if static_pred(m) } -> S & mask` folding, and bitmask-collapsed quantifiers.
- `PreStep::Let` common subexpression elimination, straight-line per-action `run_actions`
  (eliminating `enabled_mask` + `switch(k)` warp divergence), constant-indexed `get_word`/`set_word`
  switches (`w <= 16`) for Apple GPU LLVM SROA register promotion, automatic per-action `noinline`
  outlining for large models (`tcp.spock`), and a fail-closed 8 MiB / 20 s compile cap that falls
  back cleanly to `spock_engine`.

### Verified Exact-State Benchmarks (Apple M4 Pro, 16 GPU Cores, 48 GiB Unified Memory)

Head-to-head on the same M4 Pro against `warpspec` v0.1.0 Metal (64-bit lossy fingerprints) and
TLC 1.8.0 (24 workers):

| Model | Distinct states | Generated | TLC (24w) | `warpspec` Metal (fp64) | `spock_gpu` Metal (100% exact) |
|---|---:|---:|---:|---:|---:|
| `ewd998` (`N = 4`) | 248,006,200 | 2.61B / 2.70B | 401.5 s | 1.873 s (def) / 2.082 s (`--slots`) | **1.326 s BFS** (187.1M dist/s, 1.97B gen/s) |
| `key_value_store::large` | 343,576,953 | 7,532,235,001 | — | 74.2M dist/s (`MediumNoSym` 34.4M) | **3.35–3.63 s BFS** (94.8–102.4M dist/s, 2.1–2.2B gen/s) |
| `lamport_mutex` (`N = 4, MAX_CLOCK = 5`) | 561,679,480 | 4,003,020,830 | 1,824 s | 19.175 s (def) / 13.506 s (`--slots 2^31`) | **13.172 s BFS** (42.6M dist/s, 12-word exact slab) |
| `paxos_commit::two_rms` (`108`-bit `Phase1b`) | 1,321,761 | 15,242,979 | — | 30.2 ms | **85.4 ms BFS** (27x vs 12-core CPU) |

Corpus coverage (`specs/` safety-only): **92 / 184 (50.0%) eligible**, **0 parity failures** across
all checked corpus models and 657+ fuzzed specs.

