# Repros

There is one spec per bug. Status is as of b849d7c. Codes are check / prove / `check --symbolic` exit codes.

| File (models) | Bug | Status |
|---|---|---|
| `p0_constant_invariant` (inv, con), `p0_constant_property` (a, b) | Field-less predicates were never evaluated (engine) | fixed 84d38e3 |
| `p0_prove_range_enumeration` (5), `p0_prove_subsets_fast_path` | Range enumerated as if it were Int (P0-A) | fixed 8dceaea |
| `p0_prove_drops_properties` | Temporal properties were dropped silently (P0-B) | listed as `unchecked` since f1cf63f; `never_two` is checked since 8dceaea |
| `p0_prove_enabled_choose` | `enabled` over a non-Int `choose` (P0-C) | fixed 8dceaea |
| `p0_prove_refines_choose/` | Refinement through `steps_to` + `choose` (P0-D) | fixed 8dceaea |
| `p0_prove_refines_fairness/` | Refinement fairness isn't checked by prove | listed as `unchecked` |
| `p0n_test_ok_but_unchecked` (every, two) | `spock test` passes `expect = ok` on an abstract model that prove proved with a property left unchecked; the property is false (P0-N) | fixed 6313b4a: every fails with "got unchecked: property 1" |
| `p2k_test_cti_as_violation` (every, two) | `spock test` passes `expect = invariant(X)` on a counterexample to induction, though X holds (P2-K) | fixed 6313b4a: every fails with "counterexample to induction .., not a reachable violation" |
| `p0_prove_epr_bound/` h1–h4 | EPR Herbrand bound too small | fixed 681adc9 (h1 fails; h2–h4 unknown). h1 `every` also shows P1-I |
| `p0_prove_z3_incremental/` | z3 wrong unsat under `(push 1)` | fixed 97f2e92 (no push/pop). The counterexample shows P2-H |
| `smt/p0h_typeok_state_local` (len, eq, max, helper) | `expr_is_typeok` trusted every State-typed local (P0-H) | fixed 4cbb7a4: eq, max 12/12/12; len, helper 12/150/150 |
| `smt/p0i_enabled_len`, `smt/p0i_enabled_map_len` (map, max, min) | `enabled` quantified a one-sided `len` skolem (P0-I) | fixed 4cbb7a4, 12/12/12 |
| `smt/p0j_z3_decide_all` (every), `smt/fuzz_seeds/` | z3 5.4.1 wrong unsat without push/pop (`z3-bugs/m9.smt2`) (P0-J) | fixed 4cbb7a4 (cross-check at sizes 1 and 2). The counterexamples show P2-H |
| `smt/p0k_symbolic_cross_check_needs_three` (every, three) | z3 lies on a violation that needs 3 atoms, beyond the 1..2 cross-check (`z3-bugs/struct_stores.smt2`, `flat_stores.smt2`) (P0-K) | fixed 3690b68 (cross-check up to a term bound, capped at 8) |
| `p1_successor_limit_panic` | Panic: a state with more than 2^24 successors | fixed 4d33b7f |
| `p1_symbolic_ignores_constraints` (c5, c6, sc5) | `--symbolic` ignored constraints (P1-C) | fixed 8dceaea |
| `p1_symbolic_spurious_type_violation` | Subsets admitted out-of-range ints (P1-D) | fixed 8dceaea |
| `p1_symbolic_choose_any_witness` | `--symbolic` choose took any witness (P1-E) | fixed 8dceaea (prove's CTI is incompleteness) |
| `smt/p1f_choose_*` | `choose` over tuples, sets, maps and options took an arbitrary witness (P1-F) | fixed 4cbb7a4, matches check |
| `smt/p1g_len_spurious` | One-sided `len` made actions run in BMC (P1-G) | fixed 4cbb7a4, 0/0/0 |
| `smt/p1h_z3_wrong_sat` (t) | z3 5.4.1 wrong sat in the default core (`z3-bugs/wrong_sat.smt2`) (P1-H) | avoided b233210 (η-reduction), 0/0/0; the z3 bug remains |
| `smt/p1i_symbolic_assumption_validity` (every, three) | `--symbolic` required assumptions to be valid rather than assuming them (P1-I) | fixed 3690b68 |
| `smt/p1j_symbolic_choose_under_binder` (set, map, filter) | The `choose` witness obligation under a comprehension binder wasn't guarded by the binder's domain (P1-J) | fixed 3690b68 |
| `smt/p0l_crosscheck_bound_tuple_witness` (every, four) | The cross-check bound counts only `(declare-const X T_i)` lines, so tuple-valued witnesses aren't counted, and z3's unsat is trusted after sizes 1 and 2 (P0-L) | fixed bd5d011 (bound from the parsed SMT): `--symbolic` on every gives unknown, 15 |
| `smt/p0m_typeok_narrowing` (field, call_len, call_max, call_choose, result, update_guard; set_len, set_max, set_choose) | A value counts as TypeOK under a narrower declared type (struct field, variant payload, helper parameter or result) when its parts are TypeOK for their own wider types, so `.len()`, `.max()`, `.min()`, `choose` and set `==` enumerate a range that lacks the real value (P0-M) | fixed a2c3f5f (`ty_within` at every coercion): 12/12/12, or 150 for the `len` models |
| `p2_min_int_text_trace` + `.behavior.txt` | `i64::MIN` in a text trace | fixed by 96df269 |
| `p2_prove_cti_decodes_lambda_as_empty` | CTIs decoded lambdas as `{}` | fixed 8dceaea |
| `smt/p2_cti_probe_window` | CTIs drop values outside the probe window | fixed 3690b68 (interval lambdas decoded directly) |
| `smt/p2_prove_drops_unknowns` (both, fermat) | prove drops its unknowns when another obligation fails | fixed 3690b68 and 2bf8278 |
| `smt/p2h_decode_universal_set` (every, one, two) | A set that is every atom of an abstract sort decoded as `{}` (P2-H) | fixed 3690b68 for one atom |
| `smt/p2_cti_decode_int_shapes` (hole, evens, big; two_intervals, far, neg_gap) | Int sets that aren't intervals or unions of intervals still decode as a silently incomplete set | fixed bd5d011: hole 600 of 600, evens 301 of 301; big is reported as not fully decoded (2da6ce8) |
| `smt/p2h_decode_universe_two_atoms` (every, two; t, m, r_every) | For an uninstantiated abstract model, co-finite sets and maps decode over the atoms named in the model, or just `n0` (P2-H, rest) | fixed bd5d011 (decoded at the smallest finite size): `s = {n0, n1}` |
| `smt/p2i_smt_constant_outside_type` (outside, inside) | prove and `--symbolic` don't check constants against their declared types, which check does (P2-I) | fixed aa7282c: outside gives 150/150/150 |
| `smt/p2j_smt_constant_evaluation_error` (divzero, nochoose, overflow, keymiss; fine) | prove and `--symbolic` don't evaluate derived constants, so a constant that check can't evaluate (division by zero, no `choose` witness, overflow, missing key) still gets proved (P2-J) | fixed d634d9f (divzero, nochoose, overflow, keymiss) and 74111a1 (dupkey, modmin, slice): 150/150/150 |
| `smt/p2m_const_check_short_circuit` (any_short, all_short; control) | d634d9f's constant checks demand every element of an `any`/`all` be well-defined, but check stops at the first deciding element (P2-M) | fixed 74111a1 for Int, Bool and atoms: 0/0/0 |
| `smt/p1k_wd_short_circuit_order` (tup, tup2, sets, opt, first_match; ints, bools, atoms) | 74111a1's well-definedness checks follow check's short-circuit only where `smt_lt` orders the element type (Int, ranges, Bool, bound atoms); tuples, sets, variants and `choose` get none, so `--symbolic` reports a division by zero check never evaluates (P1-K) | fixed c8722a3 (`smt_value_lt`; unordered element types degrade to unknown): 0/0/0 on seven since 70d54ac, sets 0/15/15 (unknown: evaluation order) |
| `smt/p1l_wd_not_inductive` (div_stay, seq_stay, max_stay, div_action; div_guarded, guarded_action) | prove's well-definedness obligations assume the invariants only as SMT values, so a state where `10 / self.d > 0` "holds" with `d = 0` is a counterexample to induction; in check that state errors (P1-L) | fixed 70d54ac: 0/0/0 on all six |
| `smt/p1m_dependent_domain_guard` (dep_ok, dep_dom_ok, dep_dom_all, dep_miss, dep_miss_all, dep_kind; nest_ok, nest_dom_ok, nest_miss) | With several binders, the short-circuit guard reads a later domain at the current tuple's binders, and the later domains' own checks get no guard (P1-M) | fixed 70d54ac: dep_ok and dep_dom_ok 0/0/0, dep_dom_all 12/12/12, dep_miss, dep_miss_all and dep_kind 150/12/150; the nested controls are right |
| `smt/p2n_unchecked_eval_errors` (key_eq, key_or_true, key_act, key_plain, cons_err, assume_err) | prove and `--symbolic` don't check missing map keys in invariants and actions, or evaluation errors in constraints and assumptions (P2-N) | fixed b849d7c: 150/12/150, assume_err 150/150/150 |
| `smt/p1o_nested_update_free_binder` (direct, via_helper, via_let, via_seq_helper, deep, inv_bumped, missing_in_let) | A nested update `m.update(k, S { ..m[k], f: v })` that isn't the action's own next state gives prove and `--symbolic` a query with a free constant, "unknown constant `__u_N`": the Index step's evaluation check reads the Field step's SMT `let` (P1-O) | **open** since b849d7c: via_helper, via_let, deep and inv_bumped 0/150/150 (f110e7a 0/0/0); via_seq_helper 0/150/150 since f110e7a or earlier; missing_in_let 150/150/150 with the solver error; direct 0/0/0 |
| `smt/p2o_total_map_key_outside_type` (off_expr, off_const, off_quant, off_late, off_tuple, off_option, off_step; in_range) | A map proved total over its key type discharges the key checks on it for keys outside that type too (P2-O) | **open**: 150/0/150 on all seven, with or without EPR; in_range 0/0/0 |
| `smt/p2p_epr_lookup_on_other_state` (let_two, ok_two, let_abs, ok_abs) | The EPR fast path treats a lookup on any State-typed value as total when the field is proved total, not only on the current state (P2-P) | **open**: let_two 150/0/150 (prove 12 without EPR); let_abs prove 0 (15 without EPR), and `spock test` passes it; the controls 0/0/0 |
| `smt/p2l_smt_runtime_errors_ignored` (div_inv, mod_inv, div_guard, dup_action, slice_action, modmin_guard) | prove and `--symbolic` ignore evaluation errors in invariants and actions, which stop check on a reachable state (P2-L) | fixed 74111a1: 150/12/150 (prove fails the well-definedness obligation) |
| `smt/p2_seq_update_solver_error` (small, tiny) | `Seq::update` is encoded with `seq.update`, which z3 5.4.1 doesn't have: a raw solver error on any spec that updates a sequence | fixed 74111a1 (`seq.++`/`seq.extract`) |
| `p2_smt_*` | Unknown constants, skolems under binders, tuple sorts (P2-E) | fixed 8dceaea. `skolem_under_binder` c shows P1-J |
| `smt/p2g_choose_no_witness` | No `choose` witness is an error in check, but SMT took the last candidate | fixed 4cbb7a4, 150/12/150 |
| `p3_exclusive_range_min` | `lo..hi` with `hi = i64::MIN` reported overflow (`spock_types` lower.rs) | fixed 5758f4d (`RangeSetExcl`) |
| `smt/p3_inductive_unchecked_by_check` (lemma_only) | check and `--symbolic` ignore `inductive`, with `unchecked: []` | fixed fc4a1db (`inductive` checked as invariants) |
| `smt/p3_is_empty_unsupported` | `.is_empty()` on `Set<Int>` was unsupported in SMT | fixed 4cbb7a4, 0/0/0 |
| `smt/p3_type_preservation_timeout` | Trivially false type preservation timed out | fixed 4cbb7a4, 12/12/12 |
| `smt/ok_*`, `smt/p0j_z3_vote_all_ok` | Shapes that were tested and found correct | keep as regressions |
| `../perf/p2_fairness_in_property_blowup` | Tableau blowup with fairness inside a property | fixed 4d33b7f (`engine/tableau_blowup.py`: 0.01 s up to k=8) |
