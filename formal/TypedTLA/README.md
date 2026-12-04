# Typed TLA — Lean 4 Mechanization

Zero-`sorry`, zero-Mathlib, zero-custom-axiom Lean 4 mechanization of the core meta-theory
of **Typed Temporal Logic of Actions (Typed TLA)** (`paper/typed-tla.tex`).

## Verify

```sh
lake build
```

Tested with Lean `v4.36.0` (builds and verifies all proofs + `#print axioms` audit in seconds).

## Mechanized Theorems

| Paper Result | Lean 4 File | Theorem Identifier |
|---|---|---|
| Strict total order `≺_τ` & `DecidableEq Val` | `TypedTLA/Order.lean` | `Val.cmp_eq_iff`, `Val.cmp_swap`, `Val.cmp_lt_trans`, `Val.lt_trichotomy` |
| Prop. 3.1 (Well-Ordering of Finite Subsets) | `TypedTLA/Order.lean` | `well_order_fin`, `chooseMin_ext` |
| Prop. 3.2 (Order Independence of Well-Defined Quantifiers) | `TypedTLA/Order.lean` | `forall_order_indep` |
| Thm. 3.3 (Static Type Soundness) | `TypedTLA/Eval.lean` | `type_soundness` |
| Remark 4.1 (Comprehension Filter Counterexample) | `TypedTLA/Eval.lean` | `comprehension_filter_counterexample` |
| Thm. 3.4 (Stuttering Invariance: `□`, `◇`, `⇝`, `WF`, `SF`, and step predicates under `□` and `◇`) | `TypedTLA/Temporal.lean` | `stuttering_invariance` |
| Step predicates: `□([A]_v ∨ ψ)` and `◇(⟨A⟩_v ∧ ψ)` are each other's negation, and are TLA's `□[A]_v` and `◇⟨A⟩_v` | `TypedTLA/Temporal.lean` | `neg_alwaysStep`, `neg_eventuallyStep`, `alwaysStep_false_iff`, `eventuallyStep_true_iff` |
| `WF` and `SF` are formulas of the logic | `TypedTLA/Temporal.lean` | `weakFair_iff_formula`, `strongFair_iff_formula` |
| Lemma 4.1 (Adequacy of `wd`) | `TypedTLA/Inductive.lean` | `wd_adequacy` |
| Thm. 4.2 (Soundness of `wd`-INV) | `TypedTLA/Inductive.lean` | `wd_inv_sound` |
| Thm. 4.3 (Soundness of Two-Stage Premise Strengthening) | `TypedTLA/Inductive.lean` | `two_stage_strengthening_sound` |
| Thm. 4.4 (Soundness of Inductive Total-Map & Interval Discharge) | `TypedTLA/Inductive.lean` | `total_map_interval_discharge_sound` |
| Thm. 4.6 (Refinement of Overflow-Free `M_I64` by `M_Z`) | `TypedTLA/Inductive.lean` | `math_int_refines_i64` |
| Thm. 5.1 (Soundness & Completeness of Frontier Conformance) | `TypedTLA/Trace.lean` | `frontier_sound_and_complete` |
| Monotonicity of Frontier Emptiness | `TypedTLA/Trace.lean` | `frontier_empty_monotone` |
| Unenabled Action Label Discipline | `TypedTLA/Trace.lean` | `unenabled_label_cannot_step` |

## Not mechanized

What spock implements and this development doesn't yet prove anything about. Each is tested
against TLC and against spock's other engines; a change to any of them comes with its
statement and proof here.

- The evaluation of actions (`require`, `any`, `one_of`): the transition relation is abstract.
- Refinement mappings (`refines .. via`, RFD0005).
- Symmetry reduction (RFD0007).
- State and step constraints.
- The search for fair cycles that decides a temporal property on a finite graph (RFD0006).
- The operators beyond the expression core of `Syntax.lean`: subtraction, multiplication and
  comparison, set union and difference, map update, sequences beyond `head` and `tail`,
  structs, variants and `match`.
- EPR decidability (the paper's Prop. 4.5), a classical argument proved on paper.
