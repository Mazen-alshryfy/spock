import TypedTLA.Syntax
import TypedTLA.Order
import TypedTLA.Eval
import TypedTLA.Temporal
import TypedTLA.Inductive
import TypedTLA.Trace

/-!
# Typed Temporal Logic of Actions — Lean 4 Mechanization

Root verification module importing all formal results of Typed TLA and auditing
axiom usage across every main theorem to confirm zero `sorryAx` and zero custom axioms.
-/

-- Axiom audit (checked during `lake build`)
#print axioms TypedTLA.well_order_fin
#print axioms TypedTLA.chooseMin_ext
#print axioms TypedTLA.forall_order_indep
#print axioms TypedTLA.type_soundness
#print axioms TypedTLA.comprehension_filter_counterexample
#print axioms TypedTLA.short_circuit_choose_example
#print axioms TypedTLA.tdiv_neg_example
#print axioms TypedTLA.stuttering_invariance
#print axioms TypedTLA.alwaysStep_false_iff
#print axioms TypedTLA.eventuallyStep_true_iff
#print axioms TypedTLA.neg_alwaysStep
#print axioms TypedTLA.neg_eventuallyStep
#print axioms TypedTLA.weakFair_iff_formula
#print axioms TypedTLA.strongFair_iff_formula
#print axioms TypedTLA.wd_adequacy
#print axioms TypedTLA.wd_inv_sound
#print axioms TypedTLA.two_stage_strengthening_sound
#print axioms TypedTLA.total_map_interval_discharge_sound
#print axioms TypedTLA.math_int_refines_i64
#print axioms TypedTLA.frontier_sound_and_complete
#print axioms TypedTLA.frontier_empty_monotone
#print axioms TypedTLA.unenabled_label_cannot_step
