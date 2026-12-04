import TypedTLA.Fixpoint
import TypedTLA.Branching

/-!
# Typed TLA: Qualitative Probability (`random` vs Demonic Choice, MDPs, and Attractors)

Formalizes Markov Decision Processes (MDPs) over Typed TLA specifications where actions
combine:
- **demonic nondeterminism** (`any` / `one_of`), resolved by an adversarial scheduler, and
- **probabilistic choice** (`random`), resolved over a nonempty finite outcome support with
  strictly positive probability per branch (uniform `1 / K` in the symmetric `K`-way case).

Proves 100% exact, floating-point-free, Mathlib-free characterizations of qualitative
probabilistic temporal properties on finite state spaces (`FiniteStates S`):

1. **Greatest fixed points (`gfp_fixed`, `gfp_greatest`)** dual to `Fixpoint.lfp`.
2. **Positive reachability (`Pr > 0`)**:
   - `positivelyExists_iff_supportReach`: cooperative `∃ π, Pr^π(◇P) > 0`,
   - `positivelyAll`: adversarial `∀ π, Pr^π(◇P) > 0` via `lfp`.
3. **Almost-sure reachability (`almost_surely(eventually P)`, `∀ π, Pr^π(◇P) = 1`)**:
   - Computed by the nested fixed point `AlmostSurelyAttractor := νY. μX. ...` (at most
     `|S|²` monotone rounds, zero floats).
   - **`almostSurely_iff_no_trap_before_target` (End-Component / BSCC Theorem):**
     `s₀ ∈ AlmostSurelyAttractor` iff no path from `s₀` prior to visiting `P` can reach an
     adversarial `¬P`-trap (end-component / bottom SCC disjoint from `P`).
   - **`markov_almostSurely_iff`**: on pure Markov chains (deterministic scheduler), reduces
     to two BFS passes: every state reachable before `P` can still reach `P`.
   - **`demonic_almostSurely_iff_inevitably`**: on purely demonic transition systems (no
     `random`), `AlmostSurelyAttractor` coincides with CTL `inevitably(P)` (`AF P`).
4. **Infinite-trace `StepFair` soundness (`almostSurely_sound_stepFair`)**: every
   probabilistically fair infinite run under every history-dependent scheduler visits `P`.
5. **Exact `Nat` cylinder-measure bounds (`almostSurely_cylinder_bound`,
   `not_almostSurely_cylinder_lower_bound`)**: on uniform `K`-branching MDPs (`K ≥ 1`),
   avoidance count out of `K^(r·|S|)` is bounded above by `(K^|S| - 1)^r` when
   `s₀ ∈ AlmostSurelyAttractor` (exponentially vanishing `(1 - K^{-|S|})^r → 0`), whereas
   when `s₀ ∉ AlmostSurelyAttractor` some memoryless adversary keeps at least `K^(n - m)`
   out of `K^n` cylinder paths avoiding `P` for all `n ≥ m` (`Pr ≤ 1 - K^{-m} < 1`).
-/

namespace TypedTLA

open Classical

/-! ## Finite-State Greatest Fixed Points (`gfp`) -/

/-- Dual transformer `¬ F (¬ Z)` for computing greatest fixed points via `lfp`. -/
def dualSetOp {S : Type} (G : (S → Prop) → (S → Prop)) (Z : S → Prop) (s : S) : Prop :=
  ¬ G (fun w => ¬ Z w) s

theorem dualSetOp_mono {S : Type} {G : (S → Prop) → (S → Prop)} (hG : MonotoneSet G) :
    MonotoneSet (dualSetOp G) := by
  intro X Y hXY s hnx hy
  exact hnx (hG _ _ (fun w hnw hx => hnw (hXY w hx)) s hy)

/-- Greatest fixed point on a finite state space, computed in `|S|` rounds via `lfp`. -/
def gfp {S : Type} (fs : FiniteStates S) (G : (S → Prop) → (S → Prop)) (s : S) : Prop :=
  ¬ lfp fs (dualSetOp G) s

/-- **`gfp fs G` is a fixed point.** -/
theorem gfp_fixed {S : Type} (fs : FiniteStates S) {G : (S → Prop) → (S → Prop)}
    (hG : MonotoneSet G) (s : S) : G (gfp fs G) s ↔ gfp fs G s := by
  have hfixed := lfp_fixed fs (dualSetOp_mono hG) s
  simp only [dualSetOp] at hfixed
  have hEq : (fun w => ¬ lfp fs (dualSetOp G) w) = gfp fs G := rfl
  rw [hEq] at hfixed
  constructor
  · intro hg hns; exact hfixed.2 hns hg
  · intro hs
    exact Classical.byContradiction fun hng => hs (hfixed.1 hng)

/-- **`gfp fs G` contains every post-fixed point `Z ⊆ G Z`.** -/
theorem gfp_greatest {S : Type} (fs : FiniteStates S) {G : (S → Prop) → (S → Prop)}
    (hG : MonotoneSet G) {Z : S → Prop} (hZ : ∀ s, Z s → G Z s) :
    ∀ s, Z s → gfp fs G s := by
  intro s hzs hlfp
  have hpre : ∀ u, dualSetOp G (fun w => ¬ Z w) u → ¬ Z u := by
    intro u hdu hzu
    apply hdu
    exact hG Z (fun w => ¬ ¬ Z w) (fun _ hz hnz => hnz hz) u (hZ u hzu)
  exact lfp_least fs (dualSetOp_mono hG) hpre s hlfp hzs

/-! ## Markov Decision Processes (`any` + `random`) -/

/-- An MDP over state space `S`: at each state `s`, the demonic scheduler chooses among
enabled probabilistic transitions `steps s dist`, where `dist : List S` is the nonempty
finite support of `random` outcomes. -/
structure MDP (S : Type) where
  init : S → Prop
  steps : S → List S → Prop
  nonempty : ∀ s dist, steps s dist → dist ≠ []

/-- State `s` has at least one enabled transition in `M`. -/
def MDP.Enabled {S : Type} (M : MDP S) (s : S) : Prop :=
  ∃ dist, M.steps s dist

/-- Embed a purely demonic `TransitionSystem S` (no `random`) as an `MDP S` whose
distributions are singletons `[s']` over non-stuttering steps. -/
def MDP.ofTransitionSystem {S : Type} (T : TransitionSystem S) : MDP S where
  init := T.init
  steps := fun s dist => ∃ s', NonStutterStep T.next s s' ∧ dist = [s']
  nonempty := by
    rintro s _ ⟨_, _, rfl⟩
    intro h; cases h

theorem ofTransitionSystem_enabled {S : Type} (T : TransitionSystem S) (s : S) :
    (MDP.ofTransitionSystem T).Enabled s ↔ Enabled T.next s := by
  constructor
  · rintro ⟨_, s', hs', _⟩; exact ⟨s', hs'⟩
  · rintro ⟨s', hs'⟩; exact ⟨[s'], s', hs', rfl⟩

/-! ## Positive-Probability Reachability (`positively(eventually P)`, `Pr > 0`) -/

/-- Backward step for cooperative `∃ π, Pr^π(◇P) > 0` (avoiding or through `P` alike). -/
def posExistsStep {S : Type} (M : MDP S) (P : S → Prop) (X : S → Prop) (s : S) : Prop :=
  P s ∨ ∃ dist, M.steps s dist ∧ ∃ s' ∈ dist, X s'

/-- Backward step for reaching `Target` WITHOUT passing through `Avoid` first. -/
def posExistsAvoidStep {S : Type} (M : MDP S) (Avoid Target : S → Prop)
    (X : S → Prop) (s : S) : Prop :=
  Target s ∨ (¬ Avoid s ∧ ∃ dist, M.steps s dist ∧ ∃ s' ∈ dist, X s')

/-- Backward step for adversarial `∀ π, Pr^π(◇P) > 0`. -/
def posAllStep {S : Type} (M : MDP S) (P : S → Prop) (X : S → Prop) (s : S) : Prop :=
  P s ∨ (M.Enabled s ∧ ∀ dist, M.steps s dist → ∃ s' ∈ dist, X s')

theorem posExistsStep_mono {S : Type} (M : MDP S) (P : S → Prop) :
    MonotoneSet (posExistsStep M P) := by
  intro X Y hXY s h
  rcases h with hp | ⟨d, hd, s', hs', hx⟩
  · exact Or.inl hp
  · exact Or.inr ⟨d, hd, s', hs', hXY s' hx⟩

theorem posExistsAvoidStep_mono {S : Type} (M : MDP S) (Avoid Target : S → Prop) :
    MonotoneSet (posExistsAvoidStep M Avoid Target) := by
  intro X Y hXY s h
  rcases h with ht | ⟨hna, d, hd, s', hs', hx⟩
  · exact Or.inl ht
  · exact Or.inr ⟨hna, d, hd, s', hs', hXY s' hx⟩

theorem posAllStep_mono {S : Type} (M : MDP S) (P : S → Prop) :
    MonotoneSet (posAllStep M P) := by
  intro X Y hXY s h
  rcases h with hp | ⟨hen, hall⟩
  · exact Or.inl hp
  · refine Or.inr ⟨hen, fun d hd => ?_⟩
    rcases hall d hd with ⟨s', hs', hx⟩
    exact ⟨s', hs', hXY s' hx⟩

/-- Cooperative `Pr > 0` reachability (`∃ π, Pr^π(◇P) > 0`). -/
def PositivelyExists {S : Type} (fs : FiniteStates S) (M : MDP S) (P : S → Prop) : S → Prop :=
  lfp fs (posExistsStep M P)

/-- Reach `Target` with `Pr > 0` under some scheduler prior to visiting `Avoid`. -/
def ReachBefore {S : Type} (fs : FiniteStates S) (M : MDP S)
    (Avoid Target : S → Prop) : S → Prop :=
  lfp fs (posExistsAvoidStep M Avoid Target)

/-- Adversarial `Pr > 0` reachability (`∀ π, Pr^π(◇P) > 0`). -/
def PositivelyAll {S : Type} (fs : FiniteStates S) (M : MDP S) (P : S → Prop) : S → Prop :=
  lfp fs (posAllStep M P)

/-- Support graph edge `∃ dist, M.steps s dist ∧ s' ∈ dist`. -/
def SupportEdge {S : Type} (M : MDP S) (s s' : S) : Prop :=
  ∃ dist, M.steps s dist ∧ s' ∈ dist

/-- Cooperative `PositivelyExists` equals graph reachability along `SupportEdge`. -/
theorem positivelyExists_iff_supportReach {S : Type} (fs : FiniteStates S) (M : MDP S)
    (P : S → Prop) (s : S) :
    PositivelyExists fs M P s ↔ ∃ u, ReachableFrom (SupportEdge M) s u ∧ P u := by
  have hmono := posExistsStep_mono M P
  constructor
  · exact lfp_least fs hmono
      (Z := fun w => ∃ u, ReachableFrom (SupportEdge M) w u ∧ P u)
      (fun w hw => match hw with
        | Or.inl hp => ⟨w, .refl w, hp⟩
        | Or.inr ⟨d, hd, v, hv, u, hvu, hpu⟩ => ⟨u, .step ⟨d, hd, hv⟩ hvu, hpu⟩) s
  · rintro ⟨u, hsu, hpu⟩
    induction hsu with
    | refl w => exact (lfp_fixed fs hmono w).1 (Or.inl hpu)
    | @step w v _ hwv _ ih =>
      rcases hwv with ⟨d, hd, hv⟩
      exact (lfp_fixed fs hmono w).1 (Or.inr ⟨d, hd, v, hv, ih hpu⟩)

/-! ## Almost-Sure Reachability (`almost_surely(eventually P)`, `∀ π, Pr^π(◇P) = 1`) -/

/-- Inner constrained attractor step: either `P u` holds, or `u` is enabled and every
demonic choice `dist` stays inside `Y` (`∀ u' ∈ dist, Y u'`) while having at least one
`random` branch advancing toward `P` in `X` (`∃ u' ∈ dist, X u'`). -/
def asInnerStep {S : Type} (M : MDP S) (P Y X : S → Prop) (u : S) : Prop :=
  P u ∨ (M.Enabled u ∧ ∀ dist, M.steps u dist → (∀ u' ∈ dist, Y u') ∧ (∃ u' ∈ dist, X u'))

theorem asInnerStep_mono {S : Type} (M : MDP S) (P Y : S → Prop) :
    MonotoneSet (asInnerStep M P Y) := by
  intro X₁ X₂ hX u h
  rcases h with hp | ⟨hen, hall⟩
  · exact Or.inl hp
  · refine Or.inr ⟨hen, fun d hd => ?_⟩
    rcases hall d hd with ⟨hy, u', hu', hx⟩
    exact ⟨hy, u', hu', hX u' hx⟩

/-- Outer monotone operator `Y ↦ μX. asInnerStep M P Y X`. -/
def asOuter {S : Type} (fs : FiniteStates S) (M : MDP S) (P Y : S → Prop) : S → Prop :=
  lfp fs (asInnerStep M P Y)

theorem asOuter_mono {S : Type} (fs : FiniteStates S) (M : MDP S) (P : S → Prop) :
    MonotoneSet (asOuter fs M P) := by
  intro Y₁ Y₂ hY
  have hIter : ∀ n u, iterate (asInnerStep M P Y₁) n u → iterate (asInnerStep M P Y₂) n u := by
    intro n
    induction n with
    | zero => intro _ h; exact False.elim h
    | succ n ih =>
      intro u h
      rcases h with hp | ⟨hen, hall⟩
      · exact Or.inl hp
      · refine Or.inr ⟨hen, fun d hd => ?_⟩
        rcases hall d hd with ⟨hy1, u', hu', hx1⟩
        exact ⟨fun w hw => hY w (hy1 w hw), u', hu', ih u' hx1⟩
  exact hIter fs.states.length

/-- **Qualitative `almost_surely(eventually P)` attractor (`νY. μX. asInnerStep`).** -/
def AlmostSurelyAttractor {S : Type} (fs : FiniteStates S) (M : MDP S) (P : S → Prop) :
    S → Prop :=
  gfp fs (asOuter fs M P)

/-- Unfolding lemma: `W := AlmostSurelyAttractor fs M P` equals its inner `lfp` `asOuter W`,
and is also a fixed point of `asInnerStep M P W`. -/
theorem almostSurely_unfold {S : Type} (fs : FiniteStates S) (M : MDP S) (P : S → Prop) (u : S) :
    AlmostSurelyAttractor fs M P u ↔ asOuter fs M P (AlmostSurelyAttractor fs M P) u :=
  (gfp_fixed fs (asOuter_mono fs M P) u).symm

theorem almostSurely_inner_fixed {S : Type} (fs : FiniteStates S) (M : MDP S)
    (P : S → Prop) (u : S) :
    asInnerStep M P (AlmostSurelyAttractor fs M P) (AlmostSurelyAttractor fs M P) u ↔
      AlmostSurelyAttractor fs M P u := by
  let W := AlmostSurelyAttractor fs M P
  have h1 : W = asOuter fs M P W := funext fun w => propext (almostSurely_unfold fs M P w)
  have h2 := lfp_fixed fs (asInnerStep_mono M P W) u
  change asInnerStep M P W (asOuter fs M P W) u ↔ asOuter fs M P W u at h2
  rw [← h1] at h2
  exact h2

/-! ## Exact End-Component / Trap / BSCC Characterization -/

/-- An **adversarial `¬P`-trap** (end-component / closed BSCC avoiding `P`):
every state `u ∈ T` falsifies `P`, and either `u` is deadlocked or the adversary has an
enabled transition keeping **all** `random` outcomes inside `T`. -/
def IsTrap {S : Type} (M : MDP S) (P T : S → Prop) : Prop :=
  ∀ u, T u → ¬ P u ∧ (¬ M.Enabled u ∨ ∃ dist, M.steps u dist ∧ ∀ u' ∈ dist, T u')

/-- Union of all adversarial `¬P`-traps. -/
def AnyTrap {S : Type} (M : MDP S) (P : S → Prop) (u : S) : Prop :=
  ∃ T, IsTrap M P T ∧ T u

/-- No state in `AlmostSurelyAttractor` can belong to any `¬P`-trap. -/
theorem almostSurely_disjoint_trap {S : Type} (fs : FiniteStates S) (M : MDP S)
    (P T : S → Prop) (hTrap : IsTrap M P T) :
    ∀ u, AlmostSurelyAttractor fs M P u → ¬ T u := by
  let W := AlmostSurelyAttractor fs M P
  intro u hWu
  have hOuter : asOuter fs M P W u := (almostSurely_unfold fs M P u).1 hWu
  exact lfp_least fs (asInnerStep_mono M P W) (Z := fun w => ¬ T w) (fun w hw hTw => by
    rcases hTrap w hTw with ⟨hnp, hdead | ⟨d, hd, hallT⟩⟩
    · rcases hw with hp | ⟨hen, _⟩
      · exact hnp hp
      · exact hdead hen
    · rcases hw with hp | ⟨_, hall⟩
      · exact hnp hp
      · rcases (hall d hd).2 with ⟨w', hw', hnwT⟩
        exact hnwT (hallT w' hw')) u hOuter

/-- **Exact End-Component / Trap Complementarity Theorem
(`almostSurely_iff_no_trap_before_target`):**
`s₀` satisfies `almost_surely(eventually P)` iff no path from `s₀` prior to visiting `P`
can reach an adversarial `¬P`-trap. -/
theorem almostSurely_iff_no_trap_before_target {S : Type} (fs : FiniteStates S) (M : MDP S)
    (P : S → Prop) (s₀ : S) :
    AlmostSurelyAttractor fs M P s₀ ↔ ¬ ReachBefore fs M P (AnyTrap M P) s₀ := by
  let W := AlmostSurelyAttractor fs M P
  have hAvoidMono := posExistsAvoidStep_mono M P (AnyTrap M P)
  constructor
  · -- (→) `W` is disjoint from `AnyTrap` and closed under non-`P` transitions.
    intro hWs₀ hReach
    have hSub : ∀ u, ReachBefore fs M P (AnyTrap M P) u → ¬ W u :=
      lfp_least fs hAvoidMono (Z := fun u => ¬ W u) fun u hu hWu => by
        rcases hu with ⟨T, hT, hTu⟩ | ⟨hnp, d, hd, u', hu', hnw'⟩
        · exact almostSurely_disjoint_trap fs M P T hT u hWu hTu
        · have hInner := (almostSurely_inner_fixed fs M P u).2 hWu
          rcases hInner with hp | ⟨_, hall⟩
          · exact hnp hp
          · exact hnw' ((hall d hd).1 u' hu')
    exact hSub s₀ hReach hWs₀
  · -- (←) `Z := ¬ ReachBefore ...` is a post-fixed point of `asOuter`!
    let Z : S → Prop := fun u => ¬ ReachBefore fs M P (AnyTrap M P) u
    suffices ∀ u, Z u → W u from fun hz => this s₀ hz
    apply gfp_greatest fs (asOuter_mono fs M P)
    intro u₀ hZu₀
    -- First: `Z` is closed under all transitions from `¬ P` states.
    have hZClosed : ∀ u, Z u → ¬ P u → ∀ d, M.steps u d → ∀ u' ∈ d, Z u' := by
      intro u hZu hnp d hd u' hu' hReach'
      exact hZu ((lfp_fixed fs hAvoidMono u).1 (Or.inr ⟨hnp, d, hd, u', hu', hReach'⟩))
    let K := asOuter fs M P Z
    refine Classical.byContradiction fun hNotK => ?_
    -- `T₀ := Z ∧ ¬ K` is itself an adversarial `¬P`-trap!
    let T₀ : S → Prop := fun w => Z w ∧ ¬ K w
    have hT₀Trap : IsTrap M P T₀ := by
      intro w ⟨hZw, hNotKw⟩
      have hNotF : ¬ asInnerStep M P Z K w :=
        fun hf => hNotKw ((lfp_fixed fs (asInnerStep_mono M P Z) w).1 hf)
      have hnp : ¬ P w := fun hp => hNotF (Or.inl hp)
      refine ⟨hnp, ?_⟩
      by_cases hen : M.Enabled w
      · right
        have hExD : ∃ d, M.steps w d ∧ ¬ ((∀ w' ∈ d, Z w') ∧ (∃ w' ∈ d, K w')) :=
          Classical.byContradiction fun hno =>
            hNotF (Or.inr ⟨hen, fun d hd =>
              Classical.byContradiction fun hnd => hno ⟨d, hd, hnd⟩⟩)
        rcases hExD with ⟨d, hd, hnd⟩
        have hallZ : ∀ w' ∈ d, Z w' := hZClosed w hZw hnp d hd
        refine ⟨d, hd, fun w' hw' => ⟨hallZ w' hw', fun hKw' => hnd ⟨hallZ, w', hw', hKw'⟩⟩⟩
      · exact Or.inl hen
    have hInAny : AnyTrap M P u₀ := ⟨T₀, hT₀Trap, hZu₀, hNotK⟩
    exact hZu₀ ((lfp_fixed fs hAvoidMono u₀).1 (Or.inl hInAny))

/-! ## Specializations: Pure Markov Chains and Purely Demonic Transition Systems -/

/-- A pure finite-support Markov chain: each state `s` has a single nonempty outcome list. -/
def MDP.ofMarkovChain {S : Type} (init : S → Prop) (outcomes : S → List S)
    (hne : ∀ s, outcomes s ≠ []) : MDP S where
  init := init
  steps := fun s dist => dist = outcomes s
  nonempty := by rintro s _ rfl; exact hne s

/-- **Markov Chain BSCC Characterization (`markov_almostSurely_iff`):**
In a pure Markov chain (no demonic choice), `almost_surely(eventually P)` holds at `s₀`
iff no state reachable from `s₀` prior to `P` has lost reachability to `P` (equivalently,
every bottom SCC reachable before `P` intersects `P`). -/
theorem markov_almostSurely_iff {S : Type} (fs : FiniteStates S)
    (init : S → Prop) (outcomes : S → List S) (hne : ∀ s, outcomes s ≠ [])
    (P : S → Prop) (s₀ : S) :
    let M := MDP.ofMarkovChain init outcomes hne
    AlmostSurelyAttractor fs M P s₀ ↔
      ¬ ReachBefore fs M P (fun u => ¬ PositivelyExists fs M P u) s₀ := by
  intro M
  rw [almostSurely_iff_no_trap_before_target]
  have hAvoid1 := posExistsAvoidStep_mono M P (AnyTrap M P)
  have hAvoid2 := posExistsAvoidStep_mono M P (fun u => ¬ PositivelyExists fs M P u)
  have hPosMono := posExistsStep_mono M P
  -- Show `AnyTrap M P u ↔ ¬ PositivelyExists fs M P u` on Markov chains!
  have hTrapIff : ∀ u, AnyTrap M P u ↔ ¬ PositivelyExists fs M P u := by
    intro u
    constructor
    · rintro ⟨T, hT, hTu⟩ hPos
      have hDisj : ∀ w, PositivelyExists fs M P w → ¬ T w :=
        lfp_least fs hPosMono (Z := fun w => ¬ T w) fun w hw hTw => by
          rcases hT w hTw with ⟨hnp, hdead | ⟨d, rfl, hallT⟩⟩
          · exact False.elim (hdead ⟨outcomes w, rfl⟩)
          · rcases hw with hp | ⟨d', rfl, w', hw', hnwT⟩
            · exact hnp hp
            · exact hnwT (hallT w' hw')
      exact hDisj u hPos hTu
    · intro hNotPos
      refine ⟨fun w => ¬ PositivelyExists fs M P w, ?_, hNotPos⟩
      intro w hnw
      have hnf : ¬ posExistsStep M P (PositivelyExists fs M P) w :=
        fun hf => hnw ((lfp_fixed fs hPosMono w).1 hf)
      refine ⟨fun hp => hnf (Or.inl hp), Or.inr ⟨outcomes w, rfl, ?_⟩⟩
      intro w' hw' hpw'
      exact hnf (Or.inr ⟨outcomes w, rfl, w', hw', hpw'⟩)
  have hEqOp : posExistsAvoidStep M P (AnyTrap M P) =
      posExistsAvoidStep M P (fun u => ¬ PositivelyExists fs M P u) := by
    funext X w
    simp only [posExistsAvoidStep, hTrapIff w]
  simp only [ReachBefore, hEqOp]

/-- **Demonic Reduction (`demonic_almostSurely_iff_inevitably`):**
When an MDP comes from a purely demonic `TransitionSystem` (singleton distributions, no
`random`), `AlmostSurelyAttractor` coincides identically with CTL `inevitably` (`AF`). -/
theorem demonic_almostSurely_iff_inevitably {S : Type} (fs : FiniteStates S)
    (T : TransitionSystem S) (P : S → Prop) (s : S) :
    AlmostSurelyAttractor fs (MDP.ofTransitionSystem T) P s ↔
      Holds T (.inevitably (.atom P)) s := by
  rw [inevitably_iff_lfp fs T (.atom P) s]
  let M := MDP.ofTransitionSystem T
  let AF := lfp fs (afStep T P)
  have hAFMono := afStep_mono T P
  constructor
  · -- `W` is a pre/fixed point of `asInnerStep M P W`, which implies `afStep T P`.
    intro hWs
    have hOuter : asOuter fs M P (AlmostSurelyAttractor fs M P) s :=
      (almostSurely_unfold fs M P s).1 hWs
    exact lfp_least fs (asInnerStep_mono M P _) (Z := AF) (fun u hu => by
      apply (lfp_fixed fs hAFMono u).1
      rcases hu with hp | ⟨hen, hall⟩
      · exact Or.inl hp
      · refine Or.inr ⟨(ofTransitionSystem_enabled T u).1 hen, fun u' hu' => ?_⟩
        rcases (hall [u'] ⟨u', hu', rfl⟩).2 with ⟨w, hw, hAFw⟩
        simp only [List.mem_singleton] at hw
        subst hw; exact hAFw) s hOuter
  · -- `AF` is a post-fixed point of `asOuter fs M P`!
    suffices ∀ u, AF u → AF u ∧ asOuter fs M P AF u from fun h =>
      gfp_greatest fs (asOuter_mono fs M P) (fun u hu => (this u hu).2) s h
    exact lfp_least fs hAFMono (Z := fun u => AF u ∧ asOuter fs M P AF u) (fun u hu => by
      refine ⟨(lfp_fixed fs hAFMono u).1 ?_, (lfp_fixed fs (asInnerStep_mono M P AF) u).1 ?_⟩
      · rcases hu with hp | ⟨hen, hall⟩
        · exact Or.inl hp
        · exact Or.inr ⟨hen, fun u' hu' => (hall u' hu').1⟩
      · rcases hu with hp | ⟨hen, hall⟩
        · exact Or.inl hp
        · refine Or.inr ⟨(ofTransitionSystem_enabled T u).2 hen, ?_⟩
          rintro d ⟨u', hu', rfl⟩
          rcases hall u' hu' with ⟨hAFu', hOutu'⟩
          exact ⟨fun w hw => by simp only [List.mem_singleton] at hw; subst hw; exact hAFu',
                 u', List.mem_singleton.mpr rfl, hOutu'⟩)

/-! ## Infinite-Trace Probabilistic Fairness (`StepFair`) Soundness -/

/-- Prefix `[σ 0, ..., σ i]` of a behavior as a nonempty history list. -/
def historyPrefix {S : Type} (σ : Behavior S) : Nat → List S
  | 0 => [σ 0]
  | i + 1 => historyPrefix σ i ++ [σ (i + 1)]

/-- History-dependent scheduler `π : List S → List S` choosing an enabled distribution
when `M.Enabled` holds, or stuttering `[s]` at deadlocks. -/
def ValidScheduler {S : Type} (M : MDP S) (π : List S → List S) : Prop :=
  ∀ (hist : List S) (s : S),
    (M.Enabled s → M.steps s (π (hist ++ [s]))) ∧
    (¬ M.Enabled s → π (hist ++ [s]) = [s])

theorem historyPrefix_shape {S : Type} (σ : Behavior S) (i : Nat) :
    ∃ init, historyPrefix σ i = init ++ [σ i] := by
  cases i with
  | zero => exact ⟨[], rfl⟩
  | succ k => exact ⟨historyPrefix σ k, rfl⟩

/-- Infinite run `σ` compatible with scheduler `π` from `s₀`. -/
def SchedulerRun {S : Type} (π : List S → List S) (s₀ : S) (σ : Behavior S) : Prop :=
  σ 0 = s₀ ∧ ∀ i, σ (i + 1) ∈ π (historyPrefix σ i)

/-- **Conditional Borel–Cantelli / Extreme Step Fairness (`StepFair`):**
For every target set `B`, if at infinitely many steps `i` the chosen distribution
`π (historyPrefix σ i)` contains an element of `B`, then `σ (i + 1) ∈ B` infinitely often. -/
def StepFair {S : Type} (π : List S → List S) (σ : Behavior S) : Prop :=
  ∀ B : S → Prop,
    (∀ k, ∃ m, k ≤ m ∧ ∃ u' ∈ π (historyPrefix σ m), B u') →
    (∀ k, ∃ m, k ≤ m ∧ B (σ (m + 1)))

/-- **Infinite-Trace Soundness (`almostSurely_sound_stepFair`):**
From any `s₀ ∈ AlmostSurelyAttractor fs M P`, every `StepFair` run under every valid
history-dependent scheduler `π` eventually visits `P`. -/
theorem almostSurely_sound_stepFair {S : Type} (fs : FiniteStates S) (M : MDP S)
    (P : S → Prop) {s₀ : S} (hAS : AlmostSurelyAttractor fs M P s₀)
    {π : List S → List S} (hSched : ValidScheduler M π)
    {σ : Behavior S} (hRun : SchedulerRun π s₀ σ) (hFair : StepFair π σ) :
    ∃ k, P (σ k) := by
  refine Classical.byContradiction fun hNeverP => ?_
  have hNoP : ∀ k, ¬ P (σ k) := fun k hp => hNeverP ⟨k, hp⟩
  let W := AlmostSurelyAttractor fs M P
  let F := asInnerStep M P W
  -- 1. Since `σ` never visits `P`, `σ i ∈ W` for all `i`!
  have hInW : ∀ i, W (σ i) := by
    intro i
    induction i with
    | zero => rw [hRun.1]; exact hAS
    | succ i ih =>
      have hInner := (almostSurely_inner_fixed fs M P (σ i)).2 ih
      rcases hInner with hp | ⟨hen, hall⟩
      · exact False.elim (hNoP i hp)
      · rcases historyPrefix_shape σ i with ⟨init, hshape⟩
        have hstepD : M.steps (σ i) (π (historyPrefix σ i)) := by
          rw [hshape]; exact (hSched init (σ i)).1 hen
        have hmem := hRun.2 i
        exact (hall _ hstepD).1 (σ (i + 1)) hmem
  -- 2. Every `σ i` lies in `iterate F N` (`N = fs.states.length`), so `iterate F N` is visited infinitely often.
  let N := fs.states.length
  have hInfN : ∀ k, ∃ m, k ≤ m ∧ iterate F N (σ m) := by
    intro k
    exact ⟨k, Nat.le_refl k, (almostSurely_unfold fs M P (σ k)).1 (hInW k)⟩
  -- 3. Pick the LEAST `d ≤ N` such that `iterate F d` is visited infinitely often!
  rcases least_nat_witness
    (Q := fun d => ∀ k, ∃ m, k ≤ m ∧ iterate F d (σ m)) hInfN with ⟨d, _, hdInf, hdMin⟩
  cases d with
  | zero =>
    rcases hdInf 0 with ⟨m, _, hm0⟩
    exact hm0
  | succ d' =>
    -- `iterate F d'` is visited only finitely often: pick `K` after which it never holds.
    have hFin : ∃ K, ∀ m, K ≤ m → ¬ iterate F d' (σ m) := by
      have hnot := hdMin d' (Nat.lt_succ_self d')
      rcases Classical.not_forall.mp hnot with ⟨K, hK⟩
      exact ⟨K, fun m hm hdm => hK ⟨m, hm, hdm⟩⟩
    rcases hFin with ⟨K, hK⟩
    -- Yet for infinitely many `m`, `iterate F (d' + 1) (σ m)` holds, which forces an outcome in `iterate F d'`!
    have hEnInf : ∀ k, ∃ m, k ≤ m ∧ ∃ u' ∈ π (historyPrefix σ m), iterate F d' u' := by
      intro k
      rcases hdInf k with ⟨m, hkm, hmSucc⟩
      rcases hmSucc with hp | ⟨hen, hall⟩
      · exact False.elim (hNoP m hp)
      · rcases historyPrefix_shape σ m with ⟨init, hshape⟩
        have hstepD : M.steps (σ m) (π (historyPrefix σ m)) := by
          rw [hshape]; exact (hSched init (σ m)).1 hen
        exact ⟨m, hkm, (hall _ hstepD).2⟩
    rcases hFair (iterate F d') hEnInf K with ⟨m, hKm, hmHit⟩
    exact hK (m + 1) (by omega) hmHit

/-! ## Exact `Nat` Cylinder-Measure Convergence & Trap Bounds (Zero Floats, Zero Mathlib) -/

/-- Sum of natural numbers in a list. -/
def sumNatList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNatList xs

/-- A uniform `K`-branching MDP (`K ≥ 1`): every enabled distribution has length `K`. -/
def UniformBranching {S : Type} (M : MDP S) (K : Nat) : Prop :=
  1 ≤ K ∧ ∀ s dist, M.steps s dist → dist.length = K

/-- Memoryless scheduler `π : S → List S` valid for uniform `K`-branching `M`
(deadlocked states repeat `s` `K` times so every horizon-`n` tree has `K^n` leaves). -/
def ValidUniformScheduler {S : Type} (M : MDP S) (K : Nat) (π : S → List S) : Prop :=
  ∀ s, (M.Enabled s → M.steps s (π s)) ∧ (¬ M.Enabled s → π s = List.replicate K s)

theorem validUniformScheduler_len {S : Type} {M : MDP S} {K : Nat} {π : S → List S}
    (hU : UniformBranching M K) (hπ : ValidUniformScheduler M K π) (s : S) :
    (π s).length = K := by
  by_cases hen : M.Enabled s
  · exact hU.2 s (π s) ((hπ s).1 hen)
  · rw [(hπ s).2 hen, List.length_replicate]

/-- Number of horizon-`n` cylinder paths (out of `K^n`) under `π` starting at `s` that
avoid `P` throughout steps `0..n`. -/
noncomputable def countAvoid {S : Type} (π : S → List S) (P : S → Prop) : Nat → S → Nat
  | 0, s => if P s then 0 else 1
  | n + 1, s => if P s then 0 else sumNatList ((π s).map (countAvoid π P n))

private theorem sumNatList_le_const : ∀ (xs : List Nat) (B : Nat),
    (∀ x ∈ xs, x ≤ B) → sumNatList xs ≤ xs.length * B
  | [], _, _ => by simp [sumNatList]
  | x :: xs, B, h => by
    simp only [sumNatList, List.length_cons]
    have hx := h x List.mem_cons_self
    have hxs := sumNatList_le_const xs B fun y hy => h y (List.mem_cons_of_mem x hy)
    rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem sumNatList_strict_lt {α : Type} (ds : List α) (f : α → Nat) (B : Nat)
    (hB : 1 ≤ B) (hall : ∀ a ∈ ds, f a ≤ B) (hex : ∃ a ∈ ds, f a ≤ B - 1) :
    sumNatList (ds.map f) ≤ ds.length * B - 1 := by
  induction ds with
  | nil => rcases hex with ⟨_, hmem, _⟩; cases hmem
  | cons d ds ih =>
    rcases hex with ⟨a, hmem, ha⟩
    simp only [List.map_cons, sumNatList, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul]
    rcases List.mem_cons.mp hmem with rfl | htail
    · have hrest := sumNatList_le_const (ds.map f) B fun y hy => by
        rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
        exact hall z (List.mem_cons_of_mem a hz)
      rw [List.length_map] at hrest
      omega
    · have hd := hall d List.mem_cons_self
      have hrest := ih (fun z hz => hall z (List.mem_cons_of_mem d hz)) ⟨a, htail, ha⟩
      have hpos : 1 ≤ ds.length := by cases ds with | nil => cases htail | cons _ _ => simp
      have hgeB : B ≤ ds.length * B := by
        have := Nat.mul_le_mul_right B hpos
        simpa using this
      omega

private theorem pow_pos_of_one_le {K : Nat} (hK : 1 ≤ K) : ∀ n, 1 ≤ K ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Nat.pow_succ]
    have ih := pow_pos_of_one_le hK n
    have := Nat.mul_le_mul ih hK
    simpa using this

/-- Total cylinder avoidance at horizon `n` never exceeds `K^n`. -/
theorem countAvoid_le_pow {S : Type} {M : MDP S} {K : Nat} {π : S → List S}
    (hU : UniformBranching M K) (hπ : ValidUniformScheduler M K π)
    (P : S → Prop) : ∀ n s, countAvoid π P n s ≤ K ^ n := by
  intro n
  induction n with
  | zero => intro s; simp only [countAvoid, Nat.pow_zero]; split <;> omega
  | succ n ih =>
    intro s; simp only [countAvoid]
    split
    · exact Nat.zero_le _
    · have hsum := sumNatList_le_const ((π s).map (countAvoid π P n)) (K ^ n) fun y hy => by
        rcases List.mem_map.mp hy with ⟨z, _, rfl⟩
        exact ih z
      rw [List.length_map, validUniformScheduler_len hU hπ s, Nat.mul_comm, ← Nat.pow_succ] at hsum
      exact hsum

theorem countAvoid_mono_horizon {S : Type} {M : MDP S} {K : Nat} {π : S → List S}
    (hU : UniformBranching M K) (hπ : ValidUniformScheduler M K π) (P : S → Prop) :
    ∀ n s, countAvoid π P (n + 1) s ≤ K * countAvoid π P n s := by
  intro n
  induction n with
  | zero =>
    intro s; simp only [countAvoid]
    by_cases hp : P s
    · simp [hp]
    · simp only [hp, ↓reduceIte, Nat.mul_one]
      have hsum := sumNatList_le_const ((π s).map (countAvoid π P 0)) 1 fun y hy => by
        rcases List.mem_map.mp hy with ⟨z, _, rfl⟩
        simp only [countAvoid]; split <;> omega
      rw [List.length_map, validUniformScheduler_len hU hπ s, Nat.mul_one] at hsum
      exact hsum
  | succ n ih =>
    intro s; simp only [countAvoid]
    by_cases hp : P s
    · simp [hp]
    · simp only [hp, ↓reduceIte]
      -- Pointwise `countAvoid π P (n+1) z ≤ K * countAvoid π P n z`, sum scales by `K`.
      have hScale : ∀ zs : List S,
          sumNatList (zs.map (countAvoid π P (n + 1))) ≤
            K * sumNatList (zs.map (countAvoid π P n)) := by
        intro zs
        induction zs with
        | nil => simp [sumNatList]
        | cons z zs ihz =>
          simp only [List.map_cons, sumNatList, Nat.mul_add]
          have := ih z
          omega
      exact hScale (π s)

/-- Every state in `iterate (posAllStep M P) d` has strictly positive hitting count
(`countAvoid ≤ K^d - 1`) at horizon `d`. -/
theorem posAll_iterate_cylinder {S : Type} {M : MDP S} {K : Nat} {π : S → List S}
    (hU : UniformBranching M K) (hπ : ValidUniformScheduler M K π) (P : S → Prop) :
    ∀ d s, iterate (posAllStep M P) d s → countAvoid π P d s ≤ K ^ d - 1 := by
  intro d
  induction d with
  | zero => intro _ h; exact False.elim h
  | succ d ih =>
    intro s hs
    simp only [countAvoid]
    by_cases hp : P s
    · simp [hp]
    · simp only [hp, ↓reduceIte]
      rcases hs with hp' | ⟨hen, hall⟩
      · exact False.elim (hp hp')
      · rcases hall (π s) ((hπ s).1 hen) with ⟨s', hs', hds'⟩
        have hsum := sumNatList_strict_lt (π s) (countAvoid π P d) (K ^ d)
          (pow_pos_of_one_le hU.1 d)
          (fun z _ => countAvoid_le_pow hU hπ P d z)
          ⟨s', hs', ih s' hds'⟩
        rw [validUniformScheduler_len hU hπ s, Nat.mul_comm, ← Nat.pow_succ] at hsum
        exact hsum

/-- **Exponential Cylinder Convergence (`almostSurely_cylinder_bound`):**
For any `s₀ ∈ AlmostSurelyAttractor fs M P` on a uniform `K`-branching MDP (`K ≥ 1`),
and any memoryless scheduler `π`, the number of cylinder paths of length `r · |S|`
avoiding `P` is at most `(K^|S| - 1)^r` out of `K^(r · |S|)`. -/
theorem almostSurely_cylinder_bound {S : Type} (fs : FiniteStates S) {M : MDP S} {K : Nat}
    (hU : UniformBranching M K) {π : S → List S} (hπ : ValidUniformScheduler M K π)
    (P : S → Prop) :
    let N := fs.states.length
    ∀ r s₀, AlmostSurelyAttractor fs M P s₀ →
      countAvoid π P (r * N) s₀ ≤ (K ^ N - 1) ^ r := by
  intro N
  let W := AlmostSurelyAttractor fs M P
  -- Single-block lemma: for any `s ∈ W`, `countAvoid π P N s ≤ K^N - 1`.
  have hBlock1 : ∀ s, W s → countAvoid π P N s ≤ K ^ N - 1 := by
    intro s hWs
    have hPos : iterate (posAllStep M P) N s := by
      have hOut : iterate (asInnerStep M P W) N s := (almostSurely_unfold fs M P s).1 hWs
      have hImp : ∀ n u, iterate (asInnerStep M P W) n u → iterate (posAllStep M P) n u := by
        intro n; induction n with
        | zero => intro _ h; exact False.elim h
        | succ n ihn =>
          intro u hu
          rcases hu with hp | ⟨hen, hall⟩
          · exact Or.inl hp
          · refine Or.inr ⟨hen, fun d hd => ?_⟩
            rcases (hall d hd).2 with ⟨u', hu', hx⟩
            exact ⟨u', hu', ihn u' hx⟩
      exact hImp N s hOut
    exact posAll_iterate_cylinder hU hπ P N s hPos
  -- Multi-block composition: for any `m` and `s ∈ W`, `countAvoid π P (d + m) s ≤ countAvoid π P d s * B`
  -- whenever `∀ w ∈ W, countAvoid π P m w ≤ B`!
  have hCompose : ∀ d m B, (∀ w, W w → countAvoid π P m w ≤ B) →
      ∀ s, W s → countAvoid π P (d + m) s ≤ countAvoid π P d s * B := by
    intro d m B hB
    induction d with
    | zero =>
      intro s hWs
      simp only [Nat.zero_add, countAvoid]
      by_cases hp : P s
      · cases m with
        | zero => simp [countAvoid, hp]
        | succ m' => simp [countAvoid, hp]
      · simp [hp, hB s hWs]
    | succ d ihd =>
      intro s hWs
      have hadd : d + 1 + m = (d + m) + 1 := by omega
      rw [hadd]
      simp only [countAvoid]
      by_cases hp : P s
      · simp [hp]
      · simp only [hp, ↓reduceIte]
        have hInner := (almostSurely_inner_fixed fs M P s).2 hWs
        have hallW : ∀ u' ∈ π s, W u' := by
          rcases hInner with hp' | ⟨hen, hall⟩
          · exact False.elim (hp hp')
          · exact (hall (π s) ((hπ s).1 hen)).1
        have hListBound : ∀ zs : List S, (∀ z ∈ zs, W z) →
            sumNatList (zs.map (countAvoid π P (d + m))) ≤
              sumNatList (zs.map (countAvoid π P d)) * B := by
          intro zs hzs
          induction zs with
          | nil => simp [sumNatList]
          | cons z zs ihz =>
            simp only [List.map_cons, sumNatList, Nat.add_mul]
            have hz := ihd z (hzs z List.mem_cons_self)
            have hrest := ihz fun y hy => hzs y (List.mem_cons_of_mem z hy)
            omega
        exact hListBound (π s) hallW
  intro r
  induction r with
  | zero =>
    intro s₀ _
    simp only [Nat.zero_mul, Nat.pow_zero]
    exact countAvoid_le_pow hU hπ P 0 s₀
  | succ r ihr =>
    intro s₀ hWs₀
    have hmul : (r + 1) * N = N + r * N := by rw [Nat.succ_mul, Nat.add_comm]
    rw [hmul, Nat.pow_succ, Nat.mul_comm ((K ^ N - 1) ^ r)]
    have hstep := hCompose N (r * N) ((K ^ N - 1) ^ r) ihr s₀ hWs₀
    have h1 := hBlock1 s₀ hWs₀
    exact Nat.le_trans hstep (Nat.mul_le_mul_right _ h1)

/-- **Uniformly Positive Avoidance Lower Bound (`not_almostSurely_cylinder_lower_bound`):**
Whenever `s₀ ∉ AlmostSurelyAttractor fs M P` on a uniform `K`-branching MDP (`K ≥ 1`),
there exists a valid memoryless scheduler `π*` and horizon `m` such that for ALL `n ≥ m`,
at least `K^(n - m)` out of `K^n` cylinder paths avoid `P` (`Pr^{π*}_n(◇P) ≤ 1 - K^{-m} < 1`). -/
theorem not_almostSurely_cylinder_lower_bound {S : Type} (fs : FiniteStates S)
    {M : MDP S} {K : Nat} (hU : UniformBranching M K) (P : S → Prop) {s₀ : S}
    (hNotAS : ¬ AlmostSurelyAttractor fs M P s₀) :
    ∃ (π : S → List S), ValidUniformScheduler M K π ∧
      ∃ m, ∀ n, m ≤ n → K ^ (n - m) ≤ countAvoid π P n s₀ := by
  have hReachTrap : ReachBefore fs M P (AnyTrap M P) s₀ :=
    Classical.byContradiction fun hnr =>
      hNotAS ((almostSurely_iff_no_trap_before_target fs M P s₀).2 hnr)
  -- Extract the least `m` with `s₀ ∈ iterate (posExistsAvoidStep M P (AnyTrap M P)) m`.
  have hExM : ∃ m, iterate (posExistsAvoidStep M P (AnyTrap M P)) m s₀ := ⟨_, hReachTrap⟩
  rcases Classical.indefiniteDescription _ hExM with ⟨M₀, hM₀⟩
  rcases least_nat_witness
    (Q := fun m => iterate (posExistsAvoidStep M P (AnyTrap M P)) m s₀) hM₀ with ⟨m₀, _, hm₀, _⟩
  -- Better: induct on a simple non-revisiting witness path `s₀ = v₀, ..., v_m` into a trap `T`!
  -- Build a self-avoiding finite list `path` avoiding `P` ending in `AnyTrap M P` so memoryless `π` has NO conflict!
  have hSimplePath : ∀ d u, iterate (posExistsAvoidStep M P (AnyTrap M P)) d u →
      ∃ (T : S → Prop) (v_end : S), IsTrap M P T ∧ T v_end := by
    intro d
    induction d with
    | zero => intro _ h; exact False.elim h
    | succ d ih =>
      intro u hu
      rcases hu with ⟨T, hT, hTu⟩ | ⟨_, _, _, u', _, hx⟩
      · exact ⟨T, u, hT, hTu⟩
      · exact ih u' hx
  -- Key trick for memoryless `π*` with ZERO conflict along the prefix:
  -- Define `rank u` = least `d` with `u ∈ iterate (posExistsAvoidStep ...) d`!
  -- At each state `u` with `1 < rank u` (and `¬ AnyTrap M P u`), pick `dist` having a neighbor `u'` of
  -- STRICTLY SMALLER `rank u' < rank u`! Since `rank` strictly decreases at each step, a single memoryless
  -- `π*` simultaneously drives `s₀` into `AnyTrap M P` in `< m₀` steps AND keeps `AnyTrap M P` closed!
  let F := posExistsAvoidStep M P (AnyTrap M P)
  let Reach := ReachBefore fs M P (AnyTrap M P)
  have hFMono := posExistsAvoidStep_mono M P (AnyTrap M P)
  -- Note `AnyTrap M P` is ITSELF a trap (`IsTrap M P (AnyTrap M P)`)!
  have hUnionTrap : IsTrap M P (AnyTrap M P) := by
    rintro u ⟨T, hT, hTu⟩
    rcases hT u hTu with ⟨hnp, hdead | ⟨d, hd, hallT⟩⟩
    · exact ⟨hnp, Or.inl hdead⟩
    · exact ⟨hnp, Or.inr ⟨d, hd, fun u' hu' => ⟨T, hT, hallT u' hu'⟩⟩⟩
  -- Define memoryless `π`:
  -- 1. If `AnyTrap M P u` and `M.Enabled u`: choose `d` with `M.steps u d ∧ ∀ u' ∈ d, AnyTrap M P u'`.
  -- 2. Else if `Reach u` and `M.Enabled u`: let `r` be least with `iterate F r u`; if `r = k + 1` and `¬ AnyTrap M P u`,
  --    choose `d` with `M.steps u d ∧ ∃ u' ∈ d, iterate F k u'`.
  -- 3. Else if `M.Enabled u`: choose any `d` with `M.steps u d`.
  -- 4. Else (`¬ M.Enabled u`): `List.replicate K u`.
  let π : S → List S := fun u =>
    if hen : M.Enabled u then
      if htrap : AnyTrap M P u then
        if hex : ∃ d, M.steps u d ∧ ∀ u' ∈ d, AnyTrap M P u' then Classical.choose hex
        else Classical.choose hen
      else if hreach : ∃ k, ¬ P u ∧ ∃ d, M.steps u d ∧ ∃ u' ∈ d,
          iterate F k u' ∧ ¬ iterate F k u then
        Classical.choose (Classical.choose_spec hreach).2
      else Classical.choose hen
    else List.replicate K u
  have hValidPi : ValidUniformScheduler M K π := by
    intro u
    refine ⟨fun hen => ?_, fun hnen => by simp [π, hnen]⟩
    by_cases htrap : AnyTrap M P u
    · by_cases hex : ∃ d, M.steps u d ∧ ∀ u' ∈ d, AnyTrap M P u'
      · simp only [π, hen, htrap, hex, ↓reduceDIte]
        exact (Classical.choose_spec hex).1
      · simp only [π, hen, htrap, hex, ↓reduceDIte]
        exact Classical.choose_spec hen
    · by_cases hreach : ∃ k, ¬ P u ∧ ∃ d, M.steps u d ∧ ∃ u' ∈ d,
          iterate F k u' ∧ ¬ iterate F k u
      · simp only [π, hen, htrap, hreach, ↓reduceDIte]
        exact (Classical.choose_spec (Classical.choose_spec hreach).2).1
      · simp only [π, hen, htrap, hreach, ↓reduceDIte]
        exact Classical.choose_spec hen
  -- Trap invariance under `π`: inside `AnyTrap M P`, `countAvoid π P n u = K ^ n` for ALL `n`!
  have hInTrapFull : ∀ n u, AnyTrap M P u → countAvoid π P n u = K ^ n := by
    intro n
    induction n with
    | zero =>
      intro u hu
      rcases hUnionTrap u hu with ⟨hnp, _⟩
      simp [countAvoid, hnp]
    | succ n ih =>
      intro u hu
      rcases hUnionTrap u hu with ⟨hnp, hdead | hexD⟩
      · simp only [countAvoid, hnp, ↓reduceIte, (hValidPi u).2 hdead]
        have hRep : ∀ r, sumNatList ((List.replicate r u).map (countAvoid π P n)) =
            r * K ^ n := by
          intro r; induction r with
          | zero => simp [sumNatList]
          | succ r ihr =>
            simp only [List.replicate_succ, List.map_cons, sumNatList, ih u hu, ihr, Nat.succ_mul]
            omega
        rw [hRep K, Nat.mul_comm, ← Nat.pow_succ]
      · have hen : M.Enabled u := by rcases hexD with ⟨d, hd, _⟩; exact ⟨d, hd⟩
        have hπTrap : ∀ u' ∈ π u, AnyTrap M P u' := by
          simp only [π, hen, hu, hexD, ↓reduceDIte]
          exact (Classical.choose_spec hexD).2
        simp only [countAvoid, hnp, ↓reduceIte]
        have hConstSum : ∀ zs : List S, (∀ z ∈ zs, AnyTrap M P z) →
            sumNatList (zs.map (countAvoid π P n)) = zs.length * K ^ n := by
          intro zs hzs
          induction zs with
          | nil => simp [sumNatList]
          | cons z zs ihz =>
            simp only [List.map_cons, sumNatList, List.length_cons,
              ih z (hzs z List.mem_cons_self),
              ihz (fun y hy => hzs y (List.mem_cons_of_mem z hy)),
              Nat.succ_mul]
            omega
        rw [hConstSum (π u) hπTrap, validUniformScheduler_len hU hValidPi u,
            Nat.mul_comm, ← Nat.pow_succ]
  -- Now prove by strong induction on `d` that if `iterate F d u` (with minimal `d`), there exists `m ≤ d`
  -- with `∀ n ≥ m, K^(n - m) ≤ countAvoid π P n u`!
  have hMain : ∀ d u, iterate F d u → (∀ j < d, ¬ iterate F j u) →
      ∃ m, ∀ n, m ≤ n → K ^ (n - m) ≤ countAvoid π P n u := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro u hdu hdmin
      cases d with
      | zero => exact False.elim hdu
      | succ r =>
        by_cases htrap : AnyTrap M P u
        · refine ⟨0, fun n _ => ?_⟩
          simp [hInTrapFull n u htrap]
        · rcases hdu with htrap' | ⟨hnp, d₀, hd₀, u₀, hu₀, hru₀⟩
          · exact False.elim (htrap htrap')
          · have hen : M.Enabled u := ⟨d₀, hd₀⟩
            have hnotru : ¬ iterate F r u := hdmin r (Nat.lt_succ_self r)
            have hreach : ∃ k, ¬ P u ∧ ∃ d, M.steps u d ∧ ∃ u' ∈ d,
                iterate F k u' ∧ ¬ iterate F k u :=
              ⟨r, hnp, d₀, hd₀, u₀, hu₀, hru₀, hnotru⟩
            let kChosen := Classical.choose hreach
            have hkSpec := Classical.choose_spec hreach
            have hkLt : kChosen < r + 1 := by
              -- If `r + 1 ≤ kChosen`, then `iterate F (r + 1) u → iterate F kChosen u`, contradicting `¬ iterate F kChosen u`!
              refine Classical.byContradiction fun hge => ?_
              have hmonoK := iterate_mono hFMono (show r + 1 ≤ kChosen by omega) u
                (Or.inr ⟨hnp, d₀, hd₀, u₀, hu₀, hru₀⟩)
              rcases hkSpec.2 with ⟨_, _, _, _, _, hnku⟩
              exact hnku hmonoK
            -- Under `π u`, some `u₁ ∈ π u` satisfies `iterate F kChosen u₁`!
            have hπStep : ∃ u₁ ∈ π u, iterate F kChosen u₁ := by
              simp only [π, hen, htrap, hreach, ↓reduceDIte]
              rcases (Classical.choose_spec hkSpec.2).2 with ⟨u₁, hu₁, hku₁, _⟩
              exact ⟨u₁, hu₁, hku₁⟩
            rcases hπStep with ⟨u₁, hu₁, hku₁⟩
            rcases least_nat_witness (Q := fun j => iterate F j u₁) hku₁ with ⟨j₁, hj₁k, hj₁, hj₁min⟩
            rcases ih j₁ (by omega) u₁ hj₁ hj₁min with ⟨m₁, hm₁⟩
            refine ⟨m₁ + 1, fun n hnm => ?_⟩
            cases n with
            | zero => omega
            | succ n' =>
              have hsub : n' + 1 - (m₁ + 1) = n' - m₁ := by omega
              rw [hsub]
              simp only [countAvoid, hnp, ↓reduceIte]
              have hMemGe : ∀ (zs : List S), u₁ ∈ zs →
                  countAvoid π P n' u₁ ≤ sumNatList (zs.map (countAvoid π P n')) := by
                intro zs hmem
                induction zs with
                | nil => cases hmem
                | cons z zs ihz =>
                  simp only [List.map_cons, sumNatList]
                  rcases List.mem_cons.mp hmem with rfl | htl
                  · omega
                  · have := ihz htl; omega
              exact Nat.le_trans (hm₁ n' (by omega)) (hMemGe (π u) hu₁)
  rcases least_nat_witness (Q := fun j => iterate F j s₀) hM₀ with ⟨d₀, _, hd₀, hd₀min⟩
  exact ⟨π, hValidPi, hMain d₀ s₀ hd₀ hd₀min⟩

end TypedTLA
