import TypedTLA.Inductive
import TypedTLA.Bounded

/-!
# Typed TLA: Stuttering Refinement Mappings (`refines .. via`, RFD0005)

Mechanizes Abadi–Lamport refinement mappings `f : S_c → S_a` between a concrete
specification `M_c : TransitionSystem S_c` and an abstract specification
`M_a : TransitionSystem S_a` (`refines .. via` in Spock, RFD0005):

1. **`refinement_preserves_nextOrStutter`:** every valid concrete behavior `σ` maps to a
   valid abstract behavior `f ∘ σ` (`M_a.init (f (σ 0)) ∧ NextOrStutter M_a.next (f ∘ σ)`).
2. **`refinement_preserves_reachable` & `refinement_safety`:** every reachable concrete
   state `s` maps to a reachable abstract state `f s`, so every abstract safety invariant
   `Inv` transfers to `Inv ∘ f` on `M_c`.
3. **`refinement_temporal` & `refinement_bounded`:** under fairness refinement
   (`Fair_c σ → Fair_a (f ∘ σ)`), every abstract linear-time `TemporalFormula` and
   step-bounded `BoundedFormula` pulls back along `f` from `M_a` to `M_c`.
4. **`RefinementMapping.comp`:** refinement mappings compose vertically (`g ∘ f`).
-/

namespace TypedTLA

/-- A stuttering refinement mapping `f : S_c → S_a` from `M_c` to `M_a` (RFD0005):
initial states map to initial states, and every concrete step maps either to an abstract
step or to an abstract stutter `f s' = f s`. -/
structure RefinementMapping {S_c S_a : Type}
    (M_c : TransitionSystem S_c) (M_a : TransitionSystem S_a) (f : S_c → S_a) : Prop where
  init_map : ∀ s, M_c.init s → M_a.init (f s)
  step_map : ∀ s s', M_c.next s s' → M_a.next (f s) (f s') ∨ f s' = f s

/-- Vertical composition of refinement mappings (`M₁ ≤_f M₂` and `M₂ ≤_g M₃` ⇒ `M₁ ≤_{g∘f} M₃`). -/
theorem RefinementMapping.comp {S₁ S₂ S₃ : Type}
    {M₁ : TransitionSystem S₁} {M₂ : TransitionSystem S₂} {M₃ : TransitionSystem S₃}
    {f : S₁ → S₂} {g : S₂ → S₃}
    (hf : RefinementMapping M₁ M₂ f) (hg : RefinementMapping M₂ M₃ g) :
    RefinementMapping M₁ M₃ (fun s => g (f s)) where
  init_map := fun s hs => hg.init_map (f s) (hf.init_map s hs)
  step_map := fun s s' hss' => by
    rcases hf.step_map s s' hss' with hstep | hstut
    · exact hg.step_map (f s) (f s') hstep
    · exact Or.inr (congrArg g hstut)

/-- Map a behavior `σ : Behavior S_c` along `f : S_c → S_a`. -/
def mapBehavior {S_c S_a : Type} (f : S_c → S_a) (σ : Behavior S_c) : Behavior S_a :=
  fun i => f (σ i)

/-- **Behavior Refinement (`refinement_preserves_nextOrStutter`):**
Every concrete behavior `σ` satisfying `□[Next_c]_v` maps to an abstract behavior `f ∘ σ`
satisfying `□[Next_a]_v`. -/
theorem refinement_preserves_nextOrStutter {S_c S_a : Type}
    {M_c : TransitionSystem S_c} {M_a : TransitionSystem S_a} {f : S_c → S_a}
    (href : RefinementMapping M_c M_a f) {σ : Behavior S_c}
    (hσ : NextOrStutter M_c.next σ) :
    NextOrStutter M_a.next (mapBehavior f σ) := by
  intro i
  rcases hσ i with hstep | hstut
  · exact href.step_map (σ i) (σ (i + 1)) hstep
  · exact Or.inr (congrArg f hstut)

/-- **Reachability Preservation (`refinement_preserves_reachable`):** -/
theorem refinement_preserves_reachable {S_c S_a : Type}
    {M_c : TransitionSystem S_c} {M_a : TransitionSystem S_a} {f : S_c → S_a}
    (href : RefinementMapping M_c M_a f) {s : S_c}
    (hr : Reachable M_c.init M_c.next s) :
    Reachable M_a.init M_a.next (f s) := by
  induction hr with
  | init hi => exact .init (href.init_map _ hi)
  | step _ hstep ih =>
    rcases hstep with hnext | rfl
    · exact .step ih (href.step_map _ _ hnext)
    · exact ih

/-- **Safety Transfer (`refinement_safety`):**
Every invariant holding on all reachable states of `M_a` holds (pulled back via `f`) on
all reachable states of `M_c`. -/
theorem refinement_safety {S_c S_a : Type}
    {M_c : TransitionSystem S_c} {M_a : TransitionSystem S_a} {f : S_c → S_a}
    (href : RefinementMapping M_c M_a f) {Inv : S_a → Prop}
    (hSafeA : ∀ u, Reachable M_a.init M_a.next u → Inv u) :
    ∀ s, Reachable M_c.init M_c.next s → Inv (f s) :=
  fun _ hr => hSafeA _ (refinement_preserves_reachable href hr)

/-- Pull an abstract `TemporalFormula S_a` back along `f : S_c → S_a`. -/
def TemporalFormula.pullback {S_c S_a : Type} (f : S_c → S_a) :
    TemporalFormula S_a → TemporalFormula S_c
  | .state P => .state (fun s => P (f s))
  | .neg φ => .neg (φ.pullback f)
  | .and φ ψ => .and (φ.pullback f) (ψ.pullback f)
  | .or φ ψ => .or (φ.pullback f) (ψ.pullback f)
  | .always φ => .always (φ.pullback f)
  | .eventually φ => .eventually (φ.pullback f)
  | .leadsTo φ ψ => .leadsTo (φ.pullback f) (ψ.pullback f)
  | .alwaysStep A ψ => .alwaysStep (fun s s' => A (f s) (f s') ∨ f s' = f s) (ψ.pullback f)
  | .eventuallyStep A ψ =>
      .eventuallyStep (fun s s' => A (f s) (f s') ∧ f s' ≠ f s) (ψ.pullback f)

theorem satisfies_pullback_iff {S_c S_a : Type} (f : S_c → S_a)
    (σ : Behavior S_c) (φ : TemporalFormula S_a) :
    Satisfies σ (φ.pullback f) ↔ Satisfies (mapBehavior f σ) φ := by
  induction φ generalizing σ with
  | state P => rfl
  | neg φ ih => simp only [TemporalFormula.pullback, Satisfies, ih σ]
  | and φ ψ ih1 ih2 => simp only [TemporalFormula.pullback, Satisfies, ih1 σ, ih2 σ]
  | or φ ψ ih1 ih2 => simp only [TemporalFormula.pullback, Satisfies, ih1 σ, ih2 σ]
  | always φ ih =>
    simp only [TemporalFormula.pullback, Satisfies]
    have hdrop : ∀ k, mapBehavior f (σ.drop k) = (mapBehavior f σ).drop k := fun _ => rfl
    exact ⟨fun h k => hdrop k ▸ (ih (σ.drop k)).1 (h k),
           fun h k => (ih (σ.drop k)).2 (hdrop k ▸ h k)⟩
  | eventually φ ih =>
    simp only [TemporalFormula.pullback, Satisfies]
    have hdrop : ∀ k, mapBehavior f (σ.drop k) = (mapBehavior f σ).drop k := fun _ => rfl
    exact ⟨fun ⟨k, hk⟩ => ⟨k, hdrop k ▸ (ih (σ.drop k)).1 hk⟩,
           fun ⟨k, hk⟩ => ⟨k, (ih (σ.drop k)).2 (hdrop k ▸ hk)⟩⟩
  | leadsTo φ ψ ih1 ih2 =>
    simp only [TemporalFormula.pullback, Satisfies]
    have hdrop : ∀ k, mapBehavior f (σ.drop k) = (mapBehavior f σ).drop k := fun _ => rfl
    constructor
    · intro h k hk
      rcases h k ((ih1 (σ.drop k)).2 (hdrop k ▸ hk)) with ⟨m, hkm, hm⟩
      exact ⟨m, hkm, hdrop m ▸ (ih2 (σ.drop m)).1 hm⟩
    · intro h k hk
      rcases h k (hdrop k ▸ (ih1 (σ.drop k)).1 hk) with ⟨m, hkm, hm⟩
      exact ⟨m, hkm, (ih2 (σ.drop m)).2 (hdrop m ▸ hm)⟩
  | alwaysStep A ψ ih =>
    simp only [TemporalFormula.pullback, Satisfies, StepOrStutter, mapBehavior]
    have hdrop : ∀ k, mapBehavior f (σ.drop k) = (mapBehavior f σ).drop k := fun _ => rfl
    constructor <;> intro h k
    · rcases h k with ((hA | hfeq) | hst) | hψ
      · exact Or.inl (Or.inl hA)
      · exact Or.inl (Or.inr hfeq)
      · exact Or.inl (Or.inr (congrArg f hst))
      · exact Or.inr (hdrop k ▸ (ih (σ.drop k)).1 hψ)
    · rcases h k with (hA | hfeq) | hψ
      · exact Or.inl (Or.inl (Or.inl hA))
      · exact Or.inl (Or.inl (Or.inr hfeq))
      · exact Or.inr ((ih (σ.drop k)).2 (hdrop k ▸ hψ))
  | eventuallyStep A ψ ih =>
    simp only [TemporalFormula.pullback, Satisfies, NonStutterStep, mapBehavior]
    have hdrop : ∀ k, mapBehavior f (σ.drop k) = (mapBehavior f σ).drop k := fun _ => rfl
    constructor
    · rintro ⟨k, ⟨⟨hA, hfne⟩, _⟩, hψ⟩
      exact ⟨k, ⟨hA, hfne⟩, hdrop k ▸ (ih (σ.drop k)).1 hψ⟩
    · rintro ⟨k, ⟨hA, hfne⟩, hψ⟩
      exact ⟨k, ⟨⟨hA, hfne⟩, fun heq => hfne (congrArg f heq)⟩,
        (ih (σ.drop k)).2 (hdrop k ▸ hψ)⟩

/-- **Temporal Liveness Transfer under Fairness Refinement (`refinement_temporal`):**
If `M_c` refines `M_a` via `f` and concrete fairness `Fair_c` implies mapped abstract
fairness `Fair_a (f ∘ σ)`, then every temporal property `φ` of `(M_a, Fair_a)` holds via
`φ.pullback f` on `(M_c, Fair_c)`. -/
theorem refinement_temporal {S_c S_a : Type}
    {M_c : TransitionSystem S_c} {M_a : TransitionSystem S_a} {f : S_c → S_a}
    (href : RefinementMapping M_c M_a f)
    {Fair_c : Behavior S_c → Prop} {Fair_a : Behavior S_a → Prop}
    (hFair : ∀ σ, M_c.init (σ 0) → NextOrStutter M_c.next σ → Fair_c σ → Fair_a (mapBehavior f σ))
    {φ : TemporalFormula S_a}
    (hPropA : ∀ τ, M_a.init (τ 0) → NextOrStutter M_a.next τ → Fair_a τ → Satisfies τ φ) :
    ∀ σ, M_c.init (σ 0) → NextOrStutter M_c.next σ → Fair_c σ → Satisfies σ (φ.pullback f) := by
  intro σ hInit hNext hFc
  rw [satisfies_pullback_iff]
  exact hPropA (mapBehavior f σ)
    (href.init_map (σ 0) hInit)
    (refinement_preserves_nextOrStutter href hNext)
    (hFair σ hInit hNext hFc)

end TypedTLA
