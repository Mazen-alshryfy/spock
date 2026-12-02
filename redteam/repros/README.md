# Repros

There is one spec per bug. Status is as of b233210. Codes are check / prove / `check --symbolic` exit codes.

| File (models) | Bug | Status |
|---|---|---|
| `p0_constant_invariant` (inv, con), `p0_constant_property` (a, b) | Field-less predicates were never evaluated (engine) | fixed 84d38e3 |
| `p0_prove_range_enumeration` (5), `p0_prove_subsets_fast_path` | Range enumerated as if it were Int (P0-A) | fixed 8dceaea |
| `p0_prove_drops_properties` | Temporal properties were dropped silently (P0-B) | listed as `unchecked` since f1cf63f; `never_two` is checked since 8dceaea |
| `p0_prove_enabled_choose` | `enabled` over a non-Int `choose` (P0-C) | fixed 8dceaea |
| `p0_prove_refines_choose/` | Refinement through `steps_to` + `choose` (P0-D) | fixed 8dceaea |
| `p0_prove_refines_fairness/` | Refinement fairness isn't checked by prove | listed as `unchecked` |
| `p0_prove_epr_bound/` h1–h4 | EPR Herbrand bound too small | fixed 681adc9 (h1 fails; h2–h4 unknown). h1 `every` also shows P1-I |
| `p0_prove_z3_incremental/` | z3 wrong unsat under `(push 1)` | fixed 97f2e92 (no push/pop). The counterexample shows P2-H |
| `smt/p0h_typeok_state_local` (len, eq, max, helper) | `expr_is_typeok` trusted every State-typed local (P0-H) | fixed 4cbb7a4: eq, max 12/12/12; len, helper 12/150/150 |
| `smt/p0i_enabled_len`, `smt/p0i_enabled_map_len` (map, max, min) | `enabled` quantified a one-sided `len` skolem (P0-I) | fixed 4cbb7a4, 12/12/12 |
| `smt/p0j_z3_decide_all` (every), `smt/fuzz_seeds/` | z3 5.4.1 wrong unsat without push/pop (`z3-bugs/m9.smt2`) (P0-J) | fixed 4cbb7a4 (cross-check at sizes 1 and 2). The counterexamples show P2-H |
| `smt/p0k_symbolic_cross_check_needs_three` (every, three) | z3 lies on a violation that needs 3 atoms, beyond the 1..2 cross-check (`z3-bugs/struct_stores.smt2`, `flat_stores.smt2`) (P0-K) | **open**: three gives 12; `--symbolic --depth 4` on every says ok |
| `p1_successor_limit_panic` | Panic: a state with more than 2^24 successors | fixed 4d33b7f |
| `p1_symbolic_ignores_constraints` (c5, c6, sc5) | `--symbolic` ignored constraints (P1-C) | fixed 8dceaea |
| `p1_symbolic_spurious_type_violation` | Subsets admitted out-of-range ints (P1-D) | fixed 8dceaea |
| `p1_symbolic_choose_any_witness` | `--symbolic` choose took any witness (P1-E) | fixed 8dceaea (prove's CTI is incompleteness) |
| `smt/p1f_choose_*` | `choose` over tuples, sets, maps and options took an arbitrary witness (P1-F) | fixed 4cbb7a4, matches check |
| `smt/p1g_len_spurious` | One-sided `len` made actions run in BMC (P1-G) | fixed 4cbb7a4, 0/0/0 |
| `smt/p1h_z3_wrong_sat` (t) | z3 5.4.1 wrong sat in the default core (`z3-bugs/wrong_sat.smt2`) (P1-H) | avoided b233210 (η-reduction), 0/0/0; the z3 bug remains |
| `smt/p1i_symbolic_assumption_validity` (every, three) | `--symbolic` requires assumptions to be valid rather than assuming them (P1-I) | **open**: three 12; prove every 12; `--symbolic` every 10, "assumption distinct is false" |
| `smt/p1j_symbolic_choose_under_binder` (set, map, filter) | The `choose` witness obligation under a comprehension binder isn't guarded by the binder's domain (P1-J) | **open** since 4cbb7a4: 0 / 15,0,0 / 150 "choose found no element" |
| `p2_min_int_text_trace` + `.behavior.txt` | `i64::MIN` in a text trace | fixed by 96df269 |
| `p2_prove_cti_decodes_lambda_as_empty` | CTIs decoded lambdas as `{}` | fixed 8dceaea |
| `smt/p2_cti_probe_window` | CTIs drop values outside the probe window | **partly fixed** 4cbb7a4: m is right; s is still `{-3..32, 149..153, 199, 200}` for `-3..=200` |
| `smt/p2_prove_drops_unknowns` (both, fermat) | prove drops its unknowns when another obligation fails | **open**: both says 4/6 proved, 1 failed, unknown 0 |
| `smt/p2h_decode_universal_set` (every, one, two) | A set that is every atom of an abstract sort decodes as `{}` (P2-H) | **open**: prove and `--symbolic` print `s = {}` as the counterexample to `s == {}` |
| `p2_smt_*` | Unknown constants, skolems under binders, tuple sorts (P2-E) | fixed 8dceaea. `skolem_under_binder` c shows P1-J |
| `smt/p2g_choose_no_witness` | No `choose` witness is an error in check, but SMT took the last candidate | fixed 4cbb7a4, 150/12/150 |
| `p3_exclusive_range_min` | `lo..hi` with `hi = i64::MIN` reports overflow (`spock_types` lower.rs) | **open**, with the front-end session |
| `smt/p3_inductive_unchecked_by_check` (lemma_only) | check and `--symbolic` ignore `inductive`, with `unchecked: []` | **open**: 0/12/0 |
| `smt/p3_is_empty_unsupported` | `.is_empty()` on `Set<Int>` was unsupported in SMT | fixed 4cbb7a4, 0/0/0 |
| `smt/p3_type_preservation_timeout` | Trivially false type preservation timed out | fixed 4cbb7a4, 12/12/12 |
| `smt/ok_*`, `smt/p0j_z3_vote_all_ok` | Shapes that were tested and found correct | keep as regressions |
| `../perf/p2_fairness_in_property_blowup` | Tableau blowup with fairness inside a property | fixed 4d33b7f (`engine/tableau_blowup.py`: 0.01 s up to k=8) |
