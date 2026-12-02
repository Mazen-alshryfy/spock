# Repros

There is one spec per bug. Status is as of 97f2e92. Codes are check / prove / `check --symbolic` exit codes.

| File (models) | Bug | Status |
|---|---|---|
| `p0_constant_invariant` (inv, con), `p0_constant_property` (a, b) | Field-less predicates were never evaluated (engine) | fixed 84d38e3 |
| `p0_prove_range_enumeration` (5), `p0_prove_subsets_fast_path` | Range enumerated as if it were Int (P0-A) | fixed 8dceaea |
| `p0_prove_drops_properties` | Temporal properties were dropped silently (P0-B) | listed as `unchecked` since f1cf63f; `never_two` is checked since 8dceaea |
| `p0_prove_enabled_choose` | `enabled` over a non-Int `choose` (P0-C) | fixed 8dceaea |
| `p0_prove_refines_choose/` | Refinement through `steps_to` + `choose` (P0-D) | fixed 8dceaea |
| `p0_prove_refines_fairness/` | Refinement fairness isn't checked by prove | listed as `unchecked` |
| `p0_prove_epr_bound/` h1–h4 | EPR Herbrand bound too small | fixed 681adc9 (h1 fails; h2–h4 unknown) |
| `p0_prove_z3_incremental/` | z3 wrong unsat under `(push 1)` | fixed 97f2e92 (no push/pop) |
| `smt/p0h_typeok_state_local` (len, eq, max, helper) | `expr_is_typeok` trusts every State-typed local | **open**, 12/0/0 |
| `smt/p0i_enabled_len`, `smt/p0i_enabled_map_len` (map) | `enabled` existentially quantifies a one-sided `len` skolem | **open**, 12/0/0 |
| `smt/p0j_z3_decide_all` (every), `smt/fuzz_seeds/` | z3 5.4.1 wrong unsat without push/pop (`z3-bugs/m9.smt2`) | **open**, `--symbolic` says ok |
| `p1_successor_limit_panic` | Panic: a state with more than 2^24 successors | **open** (engine) |
| `p1_symbolic_ignores_constraints` (c5, c6, sc5) | `--symbolic` ignored constraints (P1-C) | fixed 8dceaea |
| `p1_symbolic_spurious_type_violation` | Subsets admitted out-of-range ints (P1-D) | fixed 8dceaea |
| `p1_symbolic_choose_any_witness` | `--symbolic` choose took any witness (P1-E) | fixed 8dceaea (prove's CTI is incompleteness) |
| `smt/p1f_choose_*` | `choose` over tuples, sets, maps and options takes an arbitrary witness | **open**, 0/12/12 |
| `smt/p1g_len_spurious` | One-sided `len` makes actions run in BMC | **open**, 0/12/12 |
| `p2_min_int_text_trace` + `.behavior.txt` | `i64::MIN` in a text trace | fixed by 96df269 |
| `p2_prove_cti_decodes_lambda_as_empty` | CTIs decoded lambdas as `{}` | fixed 8dceaea |
| `smt/p2_cti_probe_window` | CTIs drop values outside `-8..=32` | **open** |
| `p2_smt_*` | Unknown constants, skolems under binders, tuple sorts (P2-E) | fixed 8dceaea |
| `smt/p2g_choose_no_witness` | No `choose` witness is an error in check, but SMT takes the last candidate | **open**, 150/0/0 |
| `p3_exclusive_range_min` | `lo..hi` with `hi = i64::MIN` reports overflow (engine) | **open** |
| `smt/p3_is_empty_unsupported` | `.is_empty()` on `Set<Int>` is unsupported in SMT | **open** |
| `smt/p3_type_preservation_timeout` | Trivially false type preservation times out | **open** |
| `smt/ok_*`, `smt/p0j_z3_vote_all_ok` | Shapes that were tested and found correct | keep as regressions |
| `../perf/p2_fairness_in_property_blowup` | Tableau blowup with fairness inside a property | **open** (see `engine/tableau_blowup.py`) |
