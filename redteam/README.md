# redteam: spock's bug-finding tools

These are the tools from the red-team audits of November–December 2026, packaged for
everyday development:
- the differential oracle;
- eight fuzzers;
- the z3 tap, cross-check and query reducers;
- the spock_gpu (RFD0010) driver, strict regression, fuzzer, corpus runner, scale checks and benchmark, for Metal and CUDA (`gpu/`, see `gpu/README.md`);
- one repro spec per bug found.

**Requirements:**
- Python 3 and its standard library;
- `z3` on `PATH`, for the SMT tools.
- for the GPU rows of the GPU tools: macOS with Metal, or Linux with an NVIDIA GPU, its driver and `clang++`; and the `gpucheck` driver, an example of spock_gpu (`cargo gc build --release -p spock_gpu --example gpucheck`).

**Conventions shared by every tool:**
- **`--spock BIN`** chooses the binary. The default is `$SPOCK`, else `target/release/spock`.
  - Copy the binary to `~/.cache/spock/` first if the other session may rebuild while you run.
- **`--out DIR`** chooses the output directory. The default is `target/redteam/<tool>/`.
  - Only failing cases are kept.
- **Cache:** each run gets its own `SPOCK_CACHE_DIR`, unless you set one.
- **Timeouts:** each spock run gets a process group of its own, killed whole on a timeout (`common.run`). z3 can run past its own `:timeout`, and killing spock alone would leave z3 spinning at full CPU.
- **Output:** one line per finding. The corpus tools exit 1 when they find anything.

```sh
cargo gc build --release -p spock-cli
python3 redteam/differential.py redteam/repros            # the open bugs only, ~5 min
python3 redteam/differential.py specs --jobs 4            # whole corpus, ~1 h
python3 redteam/smt/abstract_fuzz.py 0 400 --jobs 4       # prove/--symbolic on `type T;`
python3 redteam/smt/decode_fuzz.py --seeds 0:200 --jobs 2  # decoded states against check
python3 redteam/smt/solver_diff.py specs --jobs 2         # z3 against cvc5 (needs cvc5)
python3 redteam/smt/triage_fuzz.py --seeds 0:100 --jobs 2 # prove's CTI triage at a known depth
python3 redteam/engine/expr_fuzz.py 0 500 --jobs 4        # evaluator against a reference
node redteam/trace/vitest_serialize_fuzz.mjs --seeds 0:600 # vitest-spock writes values faithfully or throws
GPUCHECK=target/release/examples/gpucheck python3 redteam/gpu/verify.py redteam/repros/gpu/*.spock
GPUCHECK=… python3 redteam/gpu/regress.py [--big]         # the strict GPU regression: every repro and probe, ~10 min
GPUCHECK=… EXTRA=--safety-only python3 redteam/gpu/corpus.py specs target/redteam/gpu_corpus  # then corpus_report.py
python3 redteam/gpu/fuzz_chunks.py 0 1000 50 target/redteam/gpu_fuzz --gpucheck …       # gpu_fuzz.py in slot-sized chunks
python3 redteam/gpu/scale.py --gpucheck …                  # every Metal table against closed-form counts
```

The GPU tools run every GPU job inside a shared slot (`gpu/slot.py`), so sessions on one Mac don't compete for the GPU.

## Tools

| Tool | Oracle | Found |
|---|---|---|
| `differential.py SPEC_OR_DIR..` | `check` is the truth for `prove` and `check --symbolic`, and for prove's CTI triage. Rules below. | every SMT P0/P1 in audits 3–6; P1-R (triage) |
| `engine/expr_fuzz.py FROM TO` | Random typed expressions over a random state, compared with `engine/gen.py`'s reference evaluator (RFD0001), including its errors. | field-less predicates never checked (P0, 84d38e3); `i64::MIN` in text traces; `MIN` ranges and `% -1` |
| `engine/action_fuzz.py FROM TO` | Nested `any` / `require` / `let` in one action: the distinct-state count must equal the reference successor set. | (clean; covers hoisting) |
| `engine/liveness_fuzz.py FROM TO [--baseline BIN]` | Equivalent temporal formulas must agree. The same fairness `F` is given as `fairness = [F]` (`f<j>`), as `F ==> L` (`g<j>`) and as `eventually(F) ==> L` (`h<j>`). Since 4d33b7f, `f` and `g` share the SCC fairness code, and `h` stays in the tableau, an independent implementation. `--baseline` also compares every verdict with another binary. | the tableau blowup (P2) |
| `engine/symmetry_fuzz.py FROM TO` | With and without `symmetry = [..]`: same verdict, same shortest trace length, never more states. | (clean) |
| `engine/backend_diff.py SPEC_OR_DIR..` | `check --json` is identical on machine code and on the VM's loop (`SPOCK_VM=1`, RFD0011), with each run's time. | (clean on 184 models at 1 worker) |
| `engine/live_edges_diff.py SPEC_OR_DIR..` | `check --json` is identical whether a liveness check's product keeps its successors, walks them again, or lets them go partway (`SPOCK_LIVE_KEPT_EDGES`, RFD0006), on the models with temporal properties, with each run's time. | (clean on the 78 that finish) |
| `engine/workers_diff.py SPEC_OR_DIR..` | `check --json` is identical at 1, 3 and 8 workers. | (clean on 184 models) |
| `engine/trace_roundtrip.py SPEC_OR_DIR.. [--open]` | Every counterexample replayed through `spock trace` gives the same outcome. With `--open`, every model also gets a one-line trace that observes nothing, which must match: P1 TRACE-ENGINE-FAILED ("the engine failed" or a panic), P2 TRACE-NO-INITIAL. | P1-Q (specs/bakery.spock two_procs: the value store fills up) |
| `engine/trace_diff.py SPEC_OR_DIR.. --baseline BIN` | `trace --json` is identical (timings aside) on two builds (RFD0008), on traces made from each model's counterexample (as it is, its states alone, its actions alone, and reversed) and on one to three lines that observe nothing. | (clean on 668 traces of 184 models: the trace sessions against aea0fe4) |
| `trace/vitest_serialize_fuzz.mjs [--vitest-spock DIR] [--seeds A:B]` | vitest-spock's serializers (`createTrace().toNdjson()`, the Cloudflare `emitSpock` and `createTraceSink`, with a fake binding) on random state and argument values, faithful and not (NaN, undefined, functions, BigInt, holes, Map, Set, Date, RegExp, Error, typed arrays, class instances with private fields or getters, toJSON, symbol keys): each value must reach the trace as JSON that reads back as the same value, or the serializer must throw. P2 SERIALIZE-WILDCARD (an unfaithful value comes out as `{}` or a missing key, which spock trace reads as unknown), P2 SERIALIZE-DIFFERS, P3 SERIALIZE-LOSSY, P3 SERIALIZE-REJECTS-FAITHFUL. Needs node and a built package (`npm run build`, or the npm tarball's package/) | P0-O (NaN, undefined), P2-AC (Map, Set, private state as `{}`): 0.10.0 gives 336 WILDCARD and 114 LOSSY of 1,800 serializations (seeds 0:600); 0 of 6,000 at 608a0ec |
| `gpu/*` (see `gpu/README.md`) | spock_gpu's RAW answers (cpu vs packed vs Metal or CUDA, before `spock_gpu::check`'s CPU replay) must equal spock_engine's: verdict, property, depth and counts. `verify.py`, `regress.py`, `corpus.py` + `corpus_report.py`, `gpu_fuzz.py` + `fuzz_chunks.py`, `scale.py`, `bench/gpu_bench.py`, `mslcompile.rs`, `capped_diff.py`. | P0-P…P0-X, P1-S, P1-U, P1-V; P2-AD…AU (`repros/gpu/`) |
| `perf/engine_ab.py BIN_A BIN_B [--rounds 4]` | The answers must agree across binaries; reports wall-time medians with the load. | narrow_branchy 0.60 -> 1.75 s at 3753385 (the inline coordinator on heavy branching; fixed 64586e4) |
| `engine/tableau_blowup.py` | Timing of k `weakly_fair` conjuncts inside a property versus in `fairness`. | k=6 38 s, k=7 >10 min (P2) |
| `frontend/parser_mutate.py SEED COUNT` | Token-level mutants of `specs/`: `spock test` must exit 0/1 cleanly, with no panic or hang. | (clean on ~4,850 mutants) |
| `frontend/deep_nesting.py [--gpu] [--prove] [--symbolic] [--wasm PKG] [--max-rss-mb N] [--must-pass N]` | Specs nested N deep, in 16 shapes (expressions, `let` chains, nested and chained steps, tuple patterns, tuple types): `check`, `test`, `check --gpu`, `prove`, `check --symbolic` and spock_wasm's `check()` must give a report or the nesting-limit diagnostic, never a stack overflow, a RangeError or runaway memory (P1-X, P1-Y, P1-AA, P1-AB, P1-Z, P1-AC). | (at 77e3b1f: prove aborts at 2,500, check at 8,000 `let`s in an action, `--gpu` at 10,000 steps; wasm throws RangeError at 5,000 `let`s. At 2ba44b0: a 10,000-deep tuple type aborts check; a 300-deep tuple pattern takes `--gpu` past 4 GB) |
| `wasm/reuse_after_overflow.js [--deep FILE] [--rounds N] PKG SPEC:MODEL..` | spock_wasm (node bindings): after a spec deep enough to overflow the stack, the same instance must still give every other spec its report (P1-Z). | (dead from the third overflow at 3f3ee09, and from the 21st of a 5,000-`let` fn at 77e3b1f) |
| `wasm/little_stack.mjs PKG [--raw] [--rounds N] [--depths 100,300,500] SPEC:MODEL..` | spock_wasm (web bindings with spock.js, as `build.sh` builds them): sweeps of calls with V8's stack nearly gone, then every spec must give the report it gave first, with no trap; `--raw` drives the bindings without spock.js, which must refuse at most one call (P1-Z, P2-AW). | (raw bindings trap once per fresh process at baa8dad, P2-AW) |
| `wasm/parity.py SPEC_OR_DIR.. [--pkg DIR]` | spock_wasm, under node through `js/spock.js`, must give the native build's `check --json` and `trace --json` reports, timings aside, on every model and on `engine/trace_diff.py`'s traces (RFD0011). A spec that uses another file, which wasm can't read, and a call the module throws on are counted apart. Each model's line has both times and the module's memory. Build the module with `crates/spock_wasm/build.sh`. | (at dac623b: 149 models and 559 traces the same, 34 models use another file; bcast_folklore `four` throws at 2,156 MiB, and takes 7.6 GB natively) |
| `smt/abstract_fuzz.py FROM TO [--max-size 4]` | Random `type Node;` specs: `prove every` / `--symbolic` against `check` at sizes 1..4, with `--symbolic` at the shortest violation's depth. Actions bind nodes (`any v: Node`) and pairs (`any v in self.r`), so the cross-check's atom bound is exercised. Predicates compare `.len()` with 0, 1 or 2, either way round. Finds are tagged `Z3-LIE` by crosscheck. | the z3 push/pop unsat (97f2e92); the z3 non-incremental unsat (P0-J) |
| `smt/z3tap`, `smt/bin/z3` | Put `smt/bin` first on `PATH`: every solver session spock opens is logged to `$Z3TAP_DIR/*.smt2` (input) and `*.out` (answers). | |
| `smt/expr_smt_fuzz.py FROM TO` | Random expressions, each an invariant over a fixed state: `check` is the truth for `prove` and `--symbolic --depth 0` (model `t`: all true; `f`: negated; `c<j>`: chunks of 5). FALSE-FAILURE / SPURIOUS (P1), PROVED-FALSE / MISSED (P0, confirmed alone), ENCODE-ERROR. | the z3 wrong sat (P1-H) |
| `smt/expr_smt_fuzz.py FROM TO --errors` | Random expressions whose evaluation fails (division by zero, a missing key, no `choose` witness, overflow, ...), each in a model of its own as `(X) == (X) \|\| true`: check must stop with an error, prove must not prove it, and `--symbolic` must not say ok |
| `smt/cti_replay.py SPEC\|DIR...` | Replays each counterexample to induction that `spock prove --json` reports through `spock trace`, starting from its pre-state (an added init action returns it as a literal, under one `any` binder per atom, since a spec can't name atoms) and checking only the failing target: the step must exist, the pre-state must satisfy the target, the post-state must violate it. An evaluation (well-definedness) failure must replay to an evaluation error: a step of its action from the pre-state, or its one-state predicate at the pre-state (or at the initial state, for "init / X"). P2 CTI-NOT-A-STEP, CTI-PRE-VIOLATES, CTI-NO-VIOLATION, WD-CTI-NO-ERROR; P3 CTI-STEP-UNDEFINED and CTI-PRE-UNDEFINED (check can't evaluate the step, or the target at the pre-state or an initial state); TOOL CTI-REPLAY-ERROR. Skips choose witnesses, refinement, and steps whose post-state prove couldn't decode | P2-W (specs/ elevator and slush), P2-Y |
| `smt/prove_cache_diff.py PATH...` | `spock prove`'s per-VC cache against SPOCK_NO_CACHE=1: each model without a cache, cold and warm, then seeded literal and operator mutants of each spec proved with a copy of the warm cache and without. P0 CACHE-FALSE-PROVED (a cached run proves what fails without the cache), P2 CACHE-DIVERGES (they differ with no unknowns or timeouts) |
| `smt/solver_diff.py PATH...` | `spock prove` under z3 and under cvc5, obligation by obligation (matched by label; an obligation counts as proved by the other solver only if that run asked as many obligations or proved all of its own). A disputed failure's CTI is replayed as in `cti_replay.py`, and `spock check` decides: P0 SOLVERS-DISAGREE (check violates the target, or stops on an evaluation error for an evaluation failure: the proof is false), P1 SOLVERS-DISAGREE-UNCONFIRMED (check doesn't finish), P2 SOLVERS-CTI-WRONG (the CTI doesn't replay), P2 SOLVER-ERROR (a raw solver error or a panic). A replaying CTI that check never reaches is tallied: z3 alone gets the total maps it proves as lemmas (specs/ slush: 14 such wd CTIs from cvc5). Unknowns aren't findings. Validated with a cvc5 that answers unsat to every consecution query. | P2-X (cvc5 solver errors) |
| `smt/decode_fuzz.py --seeds A:B` | Random one-step specs whose step sets fields of many types (Int and atom sets, tuple sets, Int- and atom-keyed maps, sets in maps, sequences and variant payloads) from comprehensions, filters, set algebra and updates over computed integers like `(n + 7) * (n + 9)`. Invariants pin prove's pre-state, so the state after the step is known: check's counterexample. P2 DECODE-WRONG: prove's post-state or `--symbolic`'s last state differs from it. Undecoded states are tallied, not reported. | P2-Y (Int sets and maps decode with elements missing: 18 of 200 seeds at 11cafdb, 0 at 1d28a2a); 22 of 40 seeds at 59c6177 (P2-W, P2-Y and the variant payload path); P3 n-ary `(_ map and)` model terms |
| `smt/triage_fuzz.py --seeds A:B` | Bound specs with K + 1 deterministic steps (K in 0..=3) over decode_fuzz's fields; `pinned` fixes every field at each of the first K + 1 states to check's values, as literals, so prove's CTI to `zero` starts in the state reached after K steps. A quarter add a state constraint, a quarter a step constraint, that only the last step fails (check still reaches and checks that state). The `safety` target (`--targets step,safety`, both by default) pins K + 2 states and makes `pinned` the model's `inductive` lemma, so the failure is "inductive implies State::zero", with no post-state, at the state after `go` (K + 1 steps). P2 TRIAGE-FALSE-UNREACHABLE (unreachable within >= the CTI's depth), TRIAGE-WRONG-DEPTH, TRIAGE-WITNESS-WRONG (not check's behavior), DECODE-WRONG; P3 TRIAGE-NO-VERDICT, TRIAGE-TIMEOUT (tallied) | P2-AA (step constraints on the CTI's own step: 13 of 80 seeds at 4206f65); P2-AB (constraints on a post-less CTI's own state) |
| `smt/crosscheck.py LOG.. [--maxk 3] [--euf]` | Re-asks each logged query in a fresh z3. A query with `declare-sort` answered unsat is re-asked with each sort as a 1..maxk element enumeration; sat there is a LIE. `--euf` also re-asks every query with `sat.euf=true` and reports a DISAGREE, for lies on Int queries. | |
| `smt/minimize.py Q`, `smt/reduce.py Q` | Delta-debug a lying query: first by top-level command, then subterm by subterm. `--oracle abstract` (the default) keeps "unsat, but sat at size k"; `--oracle euf` keeps "the two cores disagree". | `z3-bugs/m9.smt2` (10 lines), `z3-bugs/struct_stores.smt2` |

### `differential.py` rules

For every model of every spec, the check run is the truth. A model with `type T;` and no
atoms is *abstract*. Its truth is the check of its siblings named `one`..`five` or
`size<N>` that check the same `invariants`, `step_properties` and `properties`.

- **P0 PROVED-BUT-VIOLATED:** check violates `N`, and prove says proved without listing `N` as unchecked.
- **P0 SYMBOLIC-MISSES:** check violates `N` in `d` steps, and `--symbolic --depth d` says ok.
- **P1 SYMBOLIC-SPURIOUS:** check explores every state, and `--symbolic` reports a violation within that depth.
- **P1 SYMBOLIC-ASSUMPTION-SPURIOUS:** `--symbolic` says an assumption is false, and check finds it true: on the model, or for an abstract model on some sibling. Abstract models whose siblings are all ok still get a `--depth 0` run for this rule.
- **P1 PANIC:** any run panics.
- **P1 TRIAGE-FALSE-REAL-BUG:** prove's CTI triage (since 04741d3) says a failure's pre-state is reachable ("real bug"), and check explores every state without a violation: on the model, or for a model with abstract types or constants ("needs atoms", "needs a value for"), on every sibling with at least as many atoms as the failure and its witness mention.
- **P2 TRIAGE-FALSE-UNREACHABLE:** prove's CTI triage says a failure's pre-state is unreachable within N steps (strengthen `inductive`), but `spock trace` reaches that very state within N steps (N unknown lines, then the pre-state) and the CTI replays (`cti_replay.py`): a real bug the triage dismissed. Bound models without state or step constraints only, since `spock trace` doesn't evaluate them.
- **P2 PROVED-BUT-ERRONEOUS:** check fails to evaluate the spec (overflow, division by zero, no `choose` witness, a missing map key, a constant outside its type, ...), and prove says proved or `--symbolic` says ok. Integer overflow counts only in a constant's definition: prove and `--symbolic` use unbounded Int (RFD0009, "Integer semantics").
- **P2 SYMBOLIC-TRACE-INVALID:** a `--symbolic` counterexample doesn't replay through `spock trace`.
- **P2 SYMBOLIC-ERROR-TRACE-INVALID:** a `--symbolic` evaluation error's trace doesn't replay to that error on its last state (an invariant), or doesn't replay as a behavior (an action or a constraint, which `spock trace` doesn't evaluate).
  - For a bound model, the counterexample is replayed on the model itself.
  - For an abstract model, it is replayed on each sibling with at least as many atoms as the trace mentions, under every renaming of the decoded atoms `n0, n1, ..`. It is flagged only if a sibling that large exists and none matches.
  - A type-invariant counterexample matches when check names the field (`State.p: ..`) or trace says "outside its type".
- **P1 SYMBOLIC-SPURIOUS-EVAL-ERROR:** check explores every state without an evaluation error, and `--symbolic` reports one on a state (division by zero, overflow, ...).
- **P2 PROVE-FALSE-EVAL-ERROR:** check accepts a bound model, and prove or `--symbolic` refuses it with an evaluation error in a constant (or prove with any).
- **P2 SMT-SOLVER-ERROR:** prove or `--symbolic` stops with `solver error`: the encoder sent the solver something it rejects.
- **P2 TRACE-ERROR:** `X.behavior.txt` next to `X.spock` makes `spock trace` error or panic.

For a spec with an abstract model, `spock test` runs once. It hands abstract models to prove, and its verdict on each one is judged against prove's report and the siblings:

- **P0 TEST-OK-BUT-UNCHECKED:** `spock test` passes `expect = ok` though prove lists properties as unchecked, and a sibling violates a property. It is P2 when no sibling shows a violation, since the pass still hides them.
- **P2 TEST-CTI-AS-VIOLATION:** `spock test` passes `expect = invariant(..)`, and check finds every sibling ok. Prove's failure was a counterexample to induction, not a reachable violation.
- **P2 TEST-PASSES-EVAL-ERROR:** `spock test` passes an abstract model's expectation, but check stops every sibling with an evaluation error, which no expectation matches.

A failing prove on a true invariant is incompleteness. It is tallied, not flagged.

## Triage of an SMT find

```sh
PATH=$PWD/redteam/smt/bin:$PATH Z3TAP_DIR=/tmp/tap \
  target/release/spock check X.spock --model every --symbolic --depth 2
python3 redteam/smt/crosscheck.py /tmp/tap/*.smt2    # "LIE" = z3 bug, else an encoding bug
```

- **For a lie:** save the query, then run `minimize.py q.smt2 > q1.smt2` and `reduce.py q1.smt2`.
- **Otherwise:** `spock prove --dump-smt` skips the EPR fast path and the warm pool. Compare its answer with the default path.

## Layout

- `repros/` has one spec per bug, named `p<severity>[<id>]_<what>`, with status in `repros/README.md`.
  - `differential.py redteam/repros` should flag only the open ones.
  - Move a repro into a `#[test]` once it is fixed, or keep it as a regression check.
- `z3-bugs/` holds the minimal z3 queries. Every file says which answer is wrong, and how to see it. They are filed upstream (2026-12-02, all still wrong on master `b343f18`):
  - Z3Prover/z3#11926: `store_chain_min.smt2`, `struct_stores.smt2` and `store_chain_euf_min.smt2` (store chains equal to a constant array over a finite uninterpreted sort).
  - Z3Prover/z3#11927: `m9.smt2`, `m9_card2.smt2` (datatype equality with an array field; default core only).
  - Z3Prover/z3#11928: `push_unsat_min.smt2` (wrong unsat under `(push 1)`).
  - Z3Prover/z3#11929: `wrong_sat_min.smt2` (wrong sat since 5.3.0; 5.1.0 answers unsat).
  - `push_unsat.smt2` is the push/pop bug.
  - `m9*.smt2` is the non-incremental bug and its sat variants.
  - `wrong_sat.smt2`: sat in the default core, unsat with `sat.euf=true` (P1-H).
  - `struct_stores.smt2`: unsat in both cores, sat when `U` has at most 2 elements (P0-K).
  - `chained_stores.smt2`: the same chain without the record, answered sat.
  - `three_stores.smt2`: the P0-K query, reduced; unsat, sat at sizes 1–3.
  - `flat_stores.smt2`: a lie with no datatypes at all. `flat_stores_euf.smt2` is the variant where only `sat.euf=true` lies.
- `perf/` holds the slow cases, kept out of `differential.py`, and `engine_ab.py BIN_A BIN_B`, the engine's wall-time A/B (rotated rounds, medians, answers compared) on the inline-coordinator cases (`narrow_branchy`, `wide_branchy`, chain20000, inner_serial).
- `gpu/` holds the spock_gpu tools, their synthetic models (`gpu/models/`) and the benchmark cases (`gpu/bench/`). `repros/gpu/` is checked with `gpu/verify.py` and `gpu/regress.py`, not `differential.py`.

## Suggested use

- **Before an SMT or engine commit:** run `differential.py redteam/repros`. It is the same oracle as the regression suite.
- **Before a spock_gpu commit:** run `gpu/regress.py` on Metal and on CUDA; before a release, add `--big` (Metal only at 39cc560 or later, see `gpu/README.md`).
- **Nightly:**
  - `differential.py specs`, `workers_diff.py specs` and `trace_roundtrip.py specs`;
  - 400 seeds each of `expr_fuzz`, `action_fuzz`, `liveness_fuzz`, `symmetry_fuzz` and `abstract_fuzz`;
  - `parser_mutate.py 0 2000`.
- **Gaps:**
  - `differential.py` trusts check. Engine-only bugs need the reference-evaluator fuzzers (`expr_fuzz`, `action_fuzz`).
  - crosscheck tries sizes 1–3 only by default. P0-K needed 3, so use `--maxk 4` or more when a spec has several distinct constants.
  - Both z3 cores lie, on different inputs, so neither `--euf` nor a finite-size re-ask alone catches every lie.
