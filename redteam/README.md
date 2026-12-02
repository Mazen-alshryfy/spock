# redteam: spock's bug-finding tools

These are the tools from the red-team audits of November–December 2026, packaged for
everyday development:
- the differential oracle;
- seven fuzzers;
- the z3 tap, cross-check and query reducers;
- one repro spec per bug found.

**Requirements:**
- Python 3 and its standard library;
- `z3` on `PATH`, for the SMT tools.

**Conventions shared by every tool:**
- **`--spock BIN`** chooses the binary. The default is `$SPOCK`, else `target/release/spock`.
  - Copy the binary to `~/.cache/spock/` first if the other session may rebuild while you run.
- **`--out DIR`** chooses the output directory. The default is `target/redteam/<tool>/`.
  - Only failing cases are kept.
- **Cache:** each run gets its own `SPOCK_CACHE_DIR`, unless you set one.
- **Output:** one line per finding. The corpus tools exit 1 when they find anything.

```sh
cargo gc build --release -p spock-cli
python3 redteam/differential.py redteam/repros            # the open bugs only, ~5 min
python3 redteam/differential.py specs --jobs 4            # whole corpus, ~1 h
python3 redteam/smt/abstract_fuzz.py 0 400 --jobs 4       # prove/--symbolic on `type T;`
python3 redteam/engine/expr_fuzz.py 0 500 --jobs 4        # evaluator against a reference
```

## Tools

| Tool | Oracle | Found |
|---|---|---|
| `differential.py SPEC_OR_DIR..` | `check` is the truth for `prove` and `check --symbolic`. Rules below. | every SMT P0/P1 in audits 3–6 |
| `engine/expr_fuzz.py FROM TO` | Random typed expressions over a random state, compared with `engine/gen.py`'s reference evaluator (RFD0001), including its errors. | field-less predicates never checked (P0, 84d38e3); `i64::MIN` in text traces; `MIN` ranges and `% -1` |
| `engine/action_fuzz.py FROM TO` | Nested `any` / `require` / `let` in one action: the distinct-state count must equal the reference successor set. | (clean; covers hoisting) |
| `engine/liveness_fuzz.py FROM TO` | Equivalent temporal formulas, with fairness as `fairness = [..]` or inside the property, must agree. | the tableau blowup (P2) |
| `engine/symmetry_fuzz.py FROM TO` | With and without `symmetry = [..]`: same verdict, same shortest trace length, never more states. | (clean) |
| `engine/workers_diff.py SPEC_OR_DIR..` | `check --json` is identical at 1, 3 and 8 workers. | (clean on 184 models) |
| `engine/trace_roundtrip.py SPEC_OR_DIR..` | Every counterexample replayed through `spock trace` gives the same outcome. | (clean) |
| `engine/tableau_blowup.py` | Timing of k `weakly_fair` conjuncts inside a property versus in `fairness`. | k=6 38 s, k=7 >10 min (P2) |
| `frontend/parser_mutate.py SEED COUNT` | Token-level mutants of `specs/`: `spock test` must exit 0/1 cleanly, with no panic or hang. | (clean on ~4,850 mutants) |
| `smt/abstract_fuzz.py FROM TO` | Random `type Node;` specs: `prove every` / `--symbolic` against `check` at sizes 1–3. Finds are tagged `Z3-LIE` by crosscheck. | the z3 push/pop unsat (97f2e92); the z3 non-incremental unsat (P0-J) |
| `smt/z3tap`, `smt/bin/z3` | Put `smt/bin` first on `PATH`: every solver session spock opens is logged to `$Z3TAP_DIR/*.smt2` (input) and `*.out` (answers). | |
| `smt/crosscheck.py LOG..` | Re-asks each logged query in a fresh z3. A query with `declare-sort` answered unsat is re-asked with each sort as a 1–3 element enumeration; sat there means z3 lied. | |
| `smt/minimize.py Q`, `smt/reduce.py Q` | Delta-debug a lying query: first by top-level command, then subterm by subterm. | `z3-bugs/m9.smt2` (10 lines) |

### `differential.py` rules

For every model of every spec, the check run is the truth. A model with `type T;` and no
atoms is *abstract*. Its truth is the check of its siblings named `one`..`five` or
`size<N>`.

- **P0 PROVED-BUT-VIOLATED:** check violates `N`, and prove says proved without listing `N` as unchecked.
- **P0 SYMBOLIC-MISSES:** check violates `N` in `d` steps, and `--symbolic --depth d` says ok.
- **P1 SYMBOLIC-SPURIOUS:** check explores every state, and `--symbolic` reports a violation within that depth.
- **P1 PANIC:** any run panics.
- **P2 PROVED-BUT-ERRONEOUS:** check fails to evaluate the spec (overflow, division by zero, no `choose` witness, ...), and prove says proved or `--symbolic` says ok.
- **P2 TRACE-ERROR:** `X.behavior.txt` next to `X.spock` makes `spock trace` error or panic.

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
- `z3-bugs/` holds the minimal z3 5.4.1 queries:
  - `push_unsat.smt2` is the push/pop bug.
  - `m9*.smt2` is the non-incremental bug and its sat variants.
- `perf/` holds the slow cases, kept out of `differential.py`.

## Suggested use

- **Before an SMT or engine commit:** run `differential.py redteam/repros`. It is the same oracle as the regression suite.
- **Nightly:**
  - `differential.py specs`, `workers_diff.py specs` and `trace_roundtrip.py specs`;
  - 400 seeds each of `expr_fuzz`, `action_fuzz`, `liveness_fuzz`, `symmetry_fuzz` and `abstract_fuzz`;
  - `parser_mutate.py 0 2000`.
- **Gaps:**
  - `differential.py` trusts check. Engine-only bugs need the reference-evaluator fuzzers (`expr_fuzz`, `action_fuzz`).
  - crosscheck tries sizes 1–3 only.
