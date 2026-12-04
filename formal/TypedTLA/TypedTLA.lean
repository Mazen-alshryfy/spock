import TypedTLA.Syntax
import TypedTLA.Order
import TypedTLA.Eval
import TypedTLA.Temporal
import TypedTLA.Inductive
import TypedTLA.Trace
import TypedTLA.Fixpoint
import TypedTLA.Branching
import TypedTLA.Past
import TypedTLA.Bounded
import TypedTLA.Probability
import TypedTLA.BitVec
import TypedTLA.Actions
import TypedTLA.Refinement
import TypedTLA.Symmetry
import TypedTLA.Constraints
import TypedTLA.FairCycle
import TypedTLA.EPR
import TypedTLA.Tableau
import TypedTLA.Structs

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
#print axioms TypedTLA.mapLookup_updateMapEntries_same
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
-- v0.13: Fixed points, Branching-time (CTL), Past-time, and Bounded `within(k)`
#print axioms TypedTLA.iterate_stabilizes
#print axioms TypedTLA.lfp_fixed
#print axioms TypedTLA.lfp_least
#print axioms TypedTLA.unfair_inevitably_degenerate
#print axioms TypedTLA.deadlock_blocks_inevitably
#print axioms TypedTLA.possibly_iff_lfp
#print axioms TypedTLA.alwaysPossibly_iff_reachable_lfp
#print axioms TypedTLA.alwaysImpPossibly_iff_reachable_lfp
#print axioms TypedTLA.inevitably_iff_lfp
#print axioms TypedTLA.potentiallyAlways_iff_not_lfp
#print axioms TypedTLA.possiblyFair_iff_lfp
#print axioms TypedTLA.sameNonStutter_holds_iff
#print axioms TypedTLA.rawEX_not_selfLoop_invariant
#print axioms TypedTLA.stutterBisim_holds_iff
#print axioms TypedTLA.possiblyNext_not_stutterBisim_invariant
#print axioms TypedTLA.pastOnly_prefix_local
#print axioms TypedTLA.stutterEquiv_past_invariance
#print axioms TypedTLA.previously_not_stutter_invariant
#print axioms TypedTLA.pastMonitor_sound
#print axioms TypedTLA.pastMonitor_stutter_idempotent
#print axioms TypedTLA.stutterRefines_changesBetween
#print axioms TypedTLA.rawWithinEventually_not_stutter_invariant
#print axioms TypedTLA.rawWithinEventually_trivializes_on_fair_tla
#print axioms TypedTLA.stutterEquiv_bounded_invariance
#print axioms TypedTLA.possiblyWithin_iff_bfs
#print axioms TypedTLA.possiblyWithin_iff_raw_steps
#print axioms TypedTLA.inevitablyWithin_iff_dp
#print axioms TypedTLA.leadsToWithin_iff_dp
-- v0.13: Qualitative probability (MDPs, attractors, traps, StepFair, cylinder bounds)
#print axioms TypedTLA.gfp_fixed
#print axioms TypedTLA.gfp_greatest
#print axioms TypedTLA.positivelyExists_iff_supportReach
#print axioms TypedTLA.almostSurely_iff_no_trap_before_target
#print axioms TypedTLA.markov_almostSurely_iff
#print axioms TypedTLA.demonic_almostSurely_iff_inevitably
#print axioms TypedTLA.almostSurely_sound_stepFair
#print axioms TypedTLA.almostSurely_cylinder_bound
#print axioms TypedTLA.not_almostSurely_cylinder_lower_bound
-- v0.13: Fixed-width machine integers (`u8..u64`, `i8..i64`)
#print axioms TypedTLA.bvToIntVal_inBounds
#print axioms TypedTLA.bvToIntVal_ofInt_eq
#print axioms TypedTLA.bv_valLt_iff
#print axioms TypedTLA.i8_signed_order_witness
#print axioms TypedTLA.wrapping_arith_total
#print axioms TypedTLA.saturating_arith_total
#print axioms TypedTLA.bitwise_total
#print axioms TypedTLA.checked_wrapping_saturating_agree
#print axioms TypedTLA.checked_overflow_iff_err
#print axioms TypedTLA.shift_guard_iff_nonneg_lt_width
#print axioms TypedTLA.i8_min_div_neg_one_err
#print axioms TypedTLA.u8_checked_shl_vs_wrapping_shl
#print axioms TypedTLA.i8_ashr_vs_u8_lshr
#print axioms TypedTLA.u8_three_modes_witness
#print axioms TypedTLA.math_int_refines_bv
-- Actions, Refinement mappings, Symmetry reduction, Constraints, and Fair-Cycle search
#print axioms TypedTLA.action_type_soundness
#print axioms TypedTLA.wd_action_adequacy
#print axioms TypedTLA.disabled_require_short_circuits
#print axioms TypedTLA.RefinementMapping.comp
#print axioms TypedTLA.refinement_preserves_nextOrStutter
#print axioms TypedTLA.refinement_safety
#print axioms TypedTLA.refinement_temporal
#print axioms TypedTLA.symmetry_quotient_sound_and_complete
#print axioms TypedTLA.choose_breaks_symmetry_counterexample
#print axioms TypedTLA.constrained_sound
#print axioms TypedTLA.constrained_iff_interior_prefix
#print axioms TypedTLA.naive_prefilter_unsound_witness
#print axioms TypedTLA.fairBuchi_iff_fairCycleWitness
-- EPR Decidability (Proposition 8.5)
#print axioms TypedTLA.decideEPR_iff_satisfiable
#print axioms TypedTLA.epr_satisfiable_decidable
#print axioms TypedTLA.epr_validVC_decidable
#print axioms TypedTLA.epr_solver_litmus
-- LTL-to-Büchi Tableau & End-to-End Finite-State Liveness (RFD0006)
#print axioms TypedTLA.satisfiesNNF_toNNF
#print axioms TypedTLA.tableau_sound_and_complete
#print axioms TypedTLA.ltl_violation_iff_product_fairCycle
-- Named `struct` records & multi-arm `enum` variants lowering
#print axioms TypedTLA.projFieldExpr_hasType
#print axioms TypedTLA.eval_projFieldExpr
#print axioms TypedTLA.eval_rebuildSub
#print axioms TypedTLA.injectVariantExpr_hasType
#print axioms TypedTLA.eval_injectVariantExpr
#print axioms TypedTLA.eval_matchArmsExpr
