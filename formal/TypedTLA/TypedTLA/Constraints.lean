import TypedTLA.Inductive

/-!
# Typed TLA: State and Step Constraints (`CONSTRAINT` / `ACTION_CONSTRAINT`, Remark 6.1)

Formalizes the exact operational semantics of state constraints `C_st : S → Prop` and
step constraints `C_step : S → S → Prop` in Typed TLA (RFD0001, Remark 6.1 of the paper):

- Constraints prune **further outgoing exploration** from a state rather than hiding
  safety or step violations on the constrained arrival step itself!
- Specifically:
  1. Every initial state `s₀ ∈ Init` is visited (and checked for invariants),
  2. Outgoing transitions from a visited state `s` are explored **only if `s` arrived
     within constraints and satisfies `C_st s`**, and
  3. When `s` is expandable (`ConstrainedExpandable`), a transition `R s s'` visits `s'`
     (checking invariants/step properties on `(s, s')` and `s'`!) even if `¬ C_step s s'`
     or `¬ C_st s'`; `s'` simply becomes expandable iff `C_step s s' ∧ C_st s'`.

Proves:
1. **`constrained_sound`:** every state visited under constraints is genuinely reachable
   in the unconstrained system `Reachable I R`.
2. **`constrained_iff_interior_prefix`:** `s` is visited under `(C_st, C_step)` iff there
   exists a valid non-empty path `s₀, ..., s_n = s` whose **strictly interior** states
   `s₀, ..., s_{n-1}` satisfy `C_st` and interior steps `(s_i, s_{i+1})` (`i + 1 < n`)
   satisfy `C_step`!
3. **`naive_prefilter_unsound_witness`:** concrete 2-state counterexample (`0 → 1`, with
   `C_st = (· < 1)` and `Inv = (· ≤ 0)`) showing naive pre-filtering hides a 1-step
   reachable invariant violation at `1`, whereas `ConstrainedVisited` catches it!
-/

namespace TypedTLA

/-- States whose outgoing transitions are explored under `(C_st, C_step)`. -/
inductive ConstrainedExpandable {S : Type}
    (I : S → Prop) (R : S → S → Prop) (C_st : S → Prop) (C_step : S → S → Prop) :
    S → Prop where
  | init {s₀} : I s₀ → C_st s₀ → ConstrainedExpandable I R C_st C_step s₀
  | step {s s'} :
      ConstrainedExpandable I R C_st C_step s →
      R s s' → C_step s s' → C_st s' →
      ConstrainedExpandable I R C_st C_step s'

/-- All states visited and checked for invariants under `(C_st, C_step)` (including boundary
states where `C_st` or `C_step` first turns false). -/
inductive ConstrainedVisited {S : Type}
    (I : S → Prop) (R : S → S → Prop) (C_st : S → Prop) (C_step : S → S → Prop) :
    S → Prop where
  | init {s₀} : I s₀ → ConstrainedVisited I R C_st C_step s₀
  | step {s s'} :
      ConstrainedExpandable I R C_st C_step s →
      R s s' →
      ConstrainedVisited I R C_st C_step s'

/-- **Soundness (`constrained_sound`):**
Every state visited under state/step constraints is genuinely reachable in `(I, R)`. -/
theorem constrained_sound {S : Type} {I : S → Prop} {R : S → S → Prop}
    {C_st : S → Prop} {C_step : S → S → Prop} :
    (∀ s, ConstrainedExpandable I R C_st C_step s → Reachable I R s) ∧
    (∀ s, ConstrainedVisited I R C_st C_step s → Reachable I R s) := by
  have hExp : ∀ s, ConstrainedExpandable I R C_st C_step s → Reachable I R s := by
    intro s hs
    induction hs with
    | init hi _ => exact .init hi
    | step _ hr _ _ ih => exact .step ih (Or.inl hr)
  refine ⟨hExp, fun s hs => ?_⟩
  cases hs with
  | init hi => exact .init hi
  | step hexp hr => exact .step (hExp _ hexp) (Or.inl hr)

/-- A non-stuttering path `[s₀, ..., s_n]` whose interior states `0..n-1` satisfy `C_st`
and interior steps `0..n-2` satisfy `C_step`. -/
inductive InteriorConstrainedPath {S : Type}
    (I : S → Prop) (R : S → S → Prop) (C_st : S → Prop) (C_step : S → S → Prop) :
    S → Prop where
  | single {s₀} : I s₀ → InteriorConstrainedPath I R C_st C_step s₀
  | snocInit {s₀ s₁} :
      I s₀ → C_st s₀ → R s₀ s₁ → InteriorConstrainedPath I R C_st C_step s₁
  | snocStep {u v w} :
      ConstrainedExpandable I R C_st C_step u →
      R u v → C_step u v → C_st v → R v w →
      InteriorConstrainedPath I R C_st C_step w

/-- **Exact Boundary Characterization (`constrained_iff_interior_prefix`):** -/
theorem constrained_iff_interior_prefix {S : Type}
    (I : S → Prop) (R : S → S → Prop) (C_st : S → Prop) (C_step : S → S → Prop) (s : S) :
    ConstrainedVisited I R C_st C_step s ↔
      InteriorConstrainedPath I R C_st C_step s := by
  constructor
  · intro hv
    cases hv with
    | init hi => exact .single hi
    | step hexp hr =>
      cases hexp with
      | init hi hc => exact .snocInit hi hc hr
      | step hexp' hr' hcs hct => exact .snocStep hexp' hr' hcs hct hr
  · intro hp
    cases hp with
    | single hi => exact .init hi
    | snocInit hi hc hr => exact .step (.init hi hc) hr
    | snocStep hexp hr1 hcs hct hr2 => exact .step (.step hexp hr1 hcs hct) hr2

/-- Naive pre-filtering (`NaiveVisited`: discarding `s'` before checking invariants when
`¬ C_st s'`) misses a 1-step reachable bug that `ConstrainedVisited` catches! -/
inductive NaivePrefilterVisited {S : Type}
    (I : S → Prop) (R : S → S → Prop) (C_st : S → Prop) : S → Prop where
  | init {s₀} : I s₀ → C_st s₀ → NaivePrefilterVisited I R C_st s₀
  | step {s s'} :
      NaivePrefilterVisited I R C_st s → R s s' → C_st s' →
      NaivePrefilterVisited I R C_st s'

theorem naive_prefilter_unsound_witness :
    let I : Nat → Prop := (· = 0)
    let R : Nat → Nat → Prop := fun a b => a = 0 ∧ b = 1
    let C_st : Nat → Prop := (· < 1)
    let C_step : Nat → Nat → Prop := fun _ _ => True
    let Inv : Nat → Prop := (· = 0)
    -- `1` violates `Inv` and IS caught by `ConstrainedVisited`:
    (ConstrainedVisited I R C_st C_step 1 ∧ ¬ Inv 1) ∧
    -- Yet naive pre-filtering falsely reports `∀ s, NaivePrefilterVisited s → Inv s`!
    (∀ s, NaivePrefilterVisited I R C_st s → Inv s) := by
  refine ⟨⟨.step (.init rfl (by omega)) ⟨rfl, rfl⟩, by omega⟩, ?_⟩
  intro s hs
  induction hs with
  | init hi _ => exact hi
  | step _ hr hc => rcases hr with ⟨_, rfl⟩; omega

end TypedTLA
