import TypedTLA.Temporal
import TypedTLA.Fixpoint

/-!
# Typed TLA: Branching-Time Logic (CTL), Fair Reachability, and Stuttering Bisimulation

Extends Typed TLA with branching-time path quantifiers over a specification's transition
system `M : TransitionSystem S`:

- `possibly φ` (`EF φ`), `alwaysBranch φ` (`AG φ`), `inevitably φ` (`AF φ`),
  `potentiallyAlways φ` (`EG φ`), `possiblyNext φ` (`EX_⟨Next⟩ φ`), and the idioms
  `alwaysPossibly φ` (`AG EF φ`) and `alwaysImpPossibly e q` (`AG (e → EF q)`), plus
  fair existential reachability `PossiblyFair` (`E_fair F P`).

Key subtle points and mechanized theorems:
1. **Why universal branching requires `WeakFair M.next` (`ProgressValid`)**:
   In TLA, unrestricted `ValidFrom` (`□[Next]_v`) allows stuttering forever in any state,
   so naive `∀ σ ∈ ValidFrom, ◇P` degenerates to `P s` (`unfair_inevitably_degenerate`).
   Quantifying over progressing TLA behaviors `ProgressValid M s σ` (`ValidFrom` + `WeakFair M.next`,
   stuttering forever only at deadlocks `¬ Enabled M.next`) preserves `EF` and `AG`
   unchanged (`possibly_validFrom_iff`, `alwaysBranch_validFrom_iff`) while giving `AF` and
   `EG` their exact deadlock-sensitive semantics (`deadlock_blocks_inevitably`).
2. **Exact finite-graph fixed points (`FiniteStates S`)**:
   - `possibly_iff_lfp`: soundness and completeness of backward BFS / `lfp` for `EF φ`,
   - `alwaysPossibly_iff_reachable_lfp` & `alwaysImpPossibly_iff_reachable_lfp`: exact checks
     for `AG EF φ` and `AG (e → EF q)`,
   - `inevitably_iff_lfp`: soundness and completeness of the backward `AF φ` least fixed point,
   - `potentiallyAlways_iff_not_lfp`: greatest-fixed-point duality for `EG φ`,
   - `possiblyFair_iff_lfp`: soundness and completeness of fair backward reachability `E_fair F P`.
3. **Exact stuttering-invariance boundary**:
   - Defining `possiblyNext` over non-stuttering steps `⟨Next⟩_v` makes all of `CTLFormula`
     invariant under adding or removing self-loops `(s, s)` in `Next` (`sameNonStutter_holds_iff`),
     whereas raw `∃ s', Next s s' ∧ P s'` fails (`rawEX_not_selfLoop_invariant`).
   - Across multi-step refinements (`StutterBisim`), the entire `Next`-free fragment `CTL \ X`
     (`EF`, `AG`, `AF`, `EG`, `AG EF`, `AG (e → EF q)`) is stuttering-bisimulation-invariant
     (`stutterBisim_holds_iff`), whereas `possiblyNext` (`EX_⟨Next⟩`) is not
     (`possiblyNext_not_stutterBisim_invariant`).
-/

namespace TypedTLA

open Classical

/-- Every satisfiable predicate on `Nat` has a least witness. -/
theorem least_nat_witness {Q : Nat → Prop} {N : Nat} (hN : Q N) :
    ∃ m ≤ N, Q m ∧ ∀ j < m, ¬ Q j := by
  suffices ∀ n, (∃ k ≤ n, Q k) → ∃ m ≤ n, Q m ∧ ∀ j < m, ¬ Q j from
    this N ⟨N, Nat.le_refl N, hN⟩
  intro n
  induction n with
  | zero =>
    rintro ⟨k, hk0, hk⟩
    have : k = 0 := by omega
    subst this
    exact ⟨0, Nat.le_refl 0, hk, fun _ hj => by omega⟩
  | succ n ih =>
    intro hex
    by_cases hprev : ∃ k ≤ n, Q k
    · rcases ih hprev with ⟨m, hmn, hm, hlt⟩
      exact ⟨m, by omega, hm, hlt⟩
    · rcases hex with ⟨k, hkn1, hk⟩
      have hkn : k = n + 1 := by
        by_cases hle : k ≤ n
        · exact False.elim (hprev ⟨k, hle, hk⟩)
        · omega
      subst hkn
      exact ⟨n + 1, Nat.le_refl _, hk, fun j hj hqj => hprev ⟨j, by omega, hqj⟩⟩

/-! ## Valid, Progressing, and Fair Behaviors from a State -/

/-- A behavior `σ` starts at `s` and takes `M.next` or stuttering steps (`s₀ = s ∧ □[Next]_v`). -/
def ValidFrom {S : Type} (M : TransitionSystem S) (s : S) (σ : Behavior S) : Prop :=
  σ 0 = s ∧ NextOrStutter M.next σ

/-- A progressing (maximal) TLA behavior: `ValidFrom` plus `WeakFair M.next`, so the
behavior may stutter forever only at a genuine deadlock state (`¬ Enabled M.next`). -/
def ProgressValid {S : Type} (M : TransitionSystem S) (s : S) (σ : Behavior S) : Prop :=
  ValidFrom M s σ ∧ WeakFair M.next σ

/-- Constant stuttering behavior `s, s, s, ...`. -/
def constBehavior {S : Type} (s : S) : Behavior S := fun _ => s

/-- Prepend one state `s₀` onto a behavior `σ`. -/
def consBehavior {S : Type} (s₀ : S) (σ : Behavior S) : Behavior S
  | 0 => s₀
  | i + 1 => σ i

theorem constBehavior_validFrom {S : Type} (M : TransitionSystem S) (s : S) :
    ValidFrom M s (constBehavior s) :=
  ⟨rfl, fun _ => Or.inr rfl⟩

theorem constBehavior_progressValid_of_deadlock {S : Type} (M : TransitionSystem S) {s : S}
    (hDead : ¬ Enabled M.next s) : ProgressValid M s (constBehavior s) :=
  ⟨constBehavior_validFrom M s, Or.inl fun k => ⟨k, Nat.le_refl k, hDead⟩⟩

/-- Without `WeakFair M.next`, universal eventuality over `ValidFrom` degenerates to `P s`
because `constBehavior s` is always a valid TLA behavior. -/
theorem unfair_inevitably_degenerate {S : Type} (M : TransitionSystem S) (P : S → Prop) (s : S) :
    (∀ σ, ValidFrom M s σ → ∃ k, P (σ k)) ↔ P s := by
  constructor
  · intro h
    rcases h (constBehavior s) (constBehavior_validFrom M s) with ⟨_, hk⟩
    exact hk
  · intro hs σ hσ
    exact ⟨0, hσ.1 ▸ hs⟩

theorem validFrom_drop {S : Type} {M : TransitionSystem S} {s : S} {σ : Behavior S}
    (h : ValidFrom M s σ) (k : Nat) : ValidFrom M (σ k) (σ.drop k) := by
  refine ⟨by simp [Behavior.drop], fun i => ?_⟩
  simp only [Behavior.drop]
  have heq : k + (i + 1) = k + i + 1 := by omega
  rw [heq]
  exact h.2 (k + i)

theorem weakFair_drop {S : Type} {A : S → S → Prop} {σ : Behavior S}
    (h : WeakFair A σ) (k : Nat) : WeakFair A (σ.drop k) := by
  rcases h with h1 | h2
  · left; intro j
    rcases h1 (k + j) with ⟨m, hkm, hm⟩
    exact ⟨m - k, by omega, by simp only [Behavior.drop]; rw [Nat.add_sub_of_le (by omega)]; exact hm⟩
  · right; intro j
    rcases h2 (k + j) with ⟨m, hkm, hm⟩
    refine ⟨m - k, by omega, ?_⟩
    simp only [Behavior.drop]
    have h1' : k + (m - k) = m := Nat.add_sub_of_le (by omega)
    have h2' : k + (m - k + 1) = m + 1 := by omega
    rw [h1', h2']
    exact hm

theorem strongFair_drop {S : Type} {A : S → S → Prop} {σ : Behavior S}
    (h : StrongFair A σ) (k : Nat) : StrongFair A (σ.drop k) := by
  rcases h with ⟨k₀, hk₀⟩ | h2
  · left; refine ⟨k₀, fun m hm => ?_⟩
    simp only [Behavior.drop]
    exact hk₀ (k + m) (by omega)
  · right; intro j
    rcases h2 (k + j) with ⟨m, hkm, hm⟩
    refine ⟨m - k, by omega, ?_⟩
    simp only [Behavior.drop]
    have h1' : k + (m - k) = m := Nat.add_sub_of_le (by omega)
    have h2' : k + (m - k + 1) = m + 1 := by omega
    rw [h1', h2']
    exact hm

theorem progressValid_drop {S : Type} {M : TransitionSystem S} {s : S} {σ : Behavior S}
    (h : ProgressValid M s σ) (k : Nat) : ProgressValid M (σ k) (σ.drop k) :=
  ⟨validFrom_drop h.1 k, weakFair_drop h.2 k⟩

theorem validFrom_cons {S : Type} {M : TransitionSystem S} {s₀ u : S} {σ : Behavior S}
    (hstep : M.next s₀ u ∨ u = s₀) (hσ : ValidFrom M u σ) :
    ValidFrom M s₀ (consBehavior s₀ σ) := by
  refine ⟨rfl, fun i => ?_⟩
  cases i with
  | zero =>
    simp only [consBehavior, hσ.1]
    exact hstep
  | succ j =>
    exact hσ.2 j

theorem weakFair_cons {S : Type} {A : S → S → Prop} (s₀ : S) {σ : Behavior S}
    (h : WeakFair A σ) : WeakFair A (consBehavior s₀ σ) := by
  rcases h with h1 | h2
  · left; intro k
    rcases h1 k with ⟨m, hkm, hm⟩
    exact ⟨m + 1, by omega, hm⟩
  · right; intro k
    rcases h2 k with ⟨m, hkm, hm⟩
    exact ⟨m + 1, by omega, hm⟩

theorem strongFair_cons {S : Type} {A : S → S → Prop} (s₀ : S) {σ : Behavior S}
    (h : StrongFair A σ) : StrongFair A (consBehavior s₀ σ) := by
  rcases h with ⟨k₀, hk₀⟩ | h2
  · left; refine ⟨k₀ + 1, fun m hm => ?_⟩
    cases m with
    | zero => omega
    | succ j => exact hk₀ j (by omega)
  · right; intro k
    rcases h2 k with ⟨m, hkm, hm⟩
    exact ⟨m + 1, by omega, hm⟩

theorem progressValid_cons {S : Type} {M : TransitionSystem S} {s₀ u : S} {σ : Behavior S}
    (hstep : M.next s₀ u ∨ u = s₀) (hσ : ProgressValid M u σ) :
    ProgressValid M s₀ (consBehavior s₀ σ) :=
  ⟨validFrom_cons hstep hσ.1, weakFair_cons s₀ hσ.2⟩

/-- Greedy step function: take a distinct `M.next` successor if enabled, else stutter. -/
noncomputable def greedyStep {S : Type} (M : TransitionSystem S) (u : S) : S :=
  if h : Enabled M.next u then Classical.choose h else u

/-- Every state `s` admits at least one `ProgressValid` behavior starting at `s`. -/
noncomputable def greedyBehavior {S : Type} (M : TransitionSystem S) (s : S) : Behavior S
  | 0 => s
  | i + 1 => greedyStep M (greedyBehavior M s i)

theorem greedyBehavior_progressValid {S : Type} (M : TransitionSystem S) (s : S) :
    ProgressValid M s (greedyBehavior M s) := by
  refine ⟨⟨rfl, fun i => ?_⟩, ?_⟩
  · simp only [greedyBehavior, greedyStep]
    by_cases h : Enabled M.next (greedyBehavior M s i)
    · simp only [h, ↓reduceDIte]
      exact Or.inl (Classical.choose_spec h).1
    · right
      simp only [h, ↓reduceDIte]
  · by_cases hAll : ∀ k, Enabled M.next (greedyBehavior M s k)
    · right; intro k
      refine ⟨k, Nat.le_refl k, ?_⟩
      simp only [greedyBehavior, greedyStep, hAll k, ↓reduceDIte]
      exact Classical.choose_spec (hAll k)
    · left
      rcases Classical.not_forall.mp hAll with ⟨k₀, hk₀⟩
      have hStuck : ∀ d, greedyBehavior M s (k₀ + d) = greedyBehavior M s k₀ := by
        intro d
        induction d with
        | zero => rfl
        | succ d ih =>
          rw [← Nat.add_assoc]
          simp only [greedyBehavior, greedyStep, ih, hk₀, ↓reduceDIte]
      intro k
      by_cases hkk : k ≤ k₀
      · exact ⟨k₀, hkk, hk₀⟩
      · refine ⟨k, Nat.le_refl k, ?_⟩
        have heq : k = k₀ + (k - k₀) := by omega
        rw [heq, hStuck (k - k₀)]
        exact hk₀

/-! ## Multi-Step Graph Reachability -/

/-- Reflexive-transitive reachability along `R` (`s →* s'`), right-nested for backward induction. -/
inductive ReachableFrom {S : Type} (R : S → S → Prop) : S → S → Prop where
  | refl (s : S) : ReachableFrom R s s
  | step {s u s' : S} : R s u → ReachableFrom R u s' → ReachableFrom R s s'

theorem ReachableFrom.trans {S : Type} {R : S → S → Prop} {a b c : S}
    (h1 : ReachableFrom R a b) (h2 : ReachableFrom R b c) : ReachableFrom R a c := by
  induction h1 with
  | refl _ => exact h2
  | step hsu _ ih => exact .step hsu (ih h2)

theorem validFrom_reachableFrom {S : Type} {M : TransitionSystem S} {s : S} {σ : Behavior S}
    (h : ValidFrom M s σ) : ∀ k, ReachableFrom M.next s (σ k) := by
  intro k
  induction k generalizing s σ with
  | zero => rw [h.1]; exact .refl _
  | succ k ih =>
    have htail := ih (validFrom_drop h 1)
    simp only [Behavior.drop] at htail
    have h1 : 1 + k = k + 1 := Nat.add_comm 1 k
    rw [h1] at htail
    rcases h.2 0 with hstep | hstut
    · rw [← h.1]; exact .step hstep htail
    · rw [← h.1, ← hstut]; exact htail

theorem reachableFrom_nonStutter {S : Type} {R : S → S → Prop} {a b : S} :
    ReachableFrom R a b ↔ ReachableFrom (NonStutterStep R) a b := by
  constructor
  · intro h
    induction h with
    | refl s => exact .refl s
    | @step s u s' hsu _ ih =>
      by_cases heq : u = s
      · subst heq; exact ih
      · exact .step ⟨hsu, heq⟩ ih
  · intro h
    induction h with
    | refl s => exact .refl s
    | step hsu _ ih => exact .step hsu.1 ih

theorem reachableFrom_progressBehavior {S : Type} {M : TransitionSystem S} {s u : S}
    (hr : ReachableFrom M.next s u) {τ : Behavior S} (hτ : ProgressValid M u τ) :
    ∃ σ, ProgressValid M s σ ∧ ∃ k, σ.drop k = τ := by
  induction hr with
  | refl _ => exact ⟨τ, hτ, 0, funext fun i => by simp [Behavior.drop]⟩
  | step hsu _ ih =>
    rcases ih hτ with ⟨σ, hσ, k, hk⟩
    refine ⟨consBehavior _ σ, progressValid_cons (Or.inl hsu) hσ, k + 1, ?_⟩
    funext i
    simp only [Behavior.drop, Nat.add_right_comm k 1 i, consBehavior]
    exact congrFun hk i

/-! ## Branching-Time Formulas (CTL) and Satisfaction -/

/-- Branching-time state formulas over `S`. -/
inductive CTLFormula (S : Type) where
  | atom (P : S → Prop) : CTLFormula S
  | neg (φ : CTLFormula S) : CTLFormula S
  | and (φ ψ : CTLFormula S) : CTLFormula S
  | or (φ ψ : CTLFormula S) : CTLFormula S
  | imp (φ ψ : CTLFormula S) : CTLFormula S
  | possibly (φ : CTLFormula S) : CTLFormula S          -- `EF φ`
  | alwaysBranch (φ : CTLFormula S) : CTLFormula S      -- `AG φ`
  | inevitably (φ : CTLFormula S) : CTLFormula S        -- `AF φ`
  | potentiallyAlways (φ : CTLFormula S) : CTLFormula S -- `EG φ`
  | possiblyNext (φ : CTLFormula S) : CTLFormula S      -- `EX_⟨Next⟩ φ`

/-- `always possibly(φ)` (`AG EF φ`: resettable / home-state reachability). -/
def CTLFormula.alwaysPossibly {S : Type} (φ : CTLFormula S) : CTLFormula S :=
  .alwaysBranch (.possibly φ)

/-- `always (e ==> possibly(q))` (`AG (e → EF q)`). -/
def CTLFormula.alwaysImpPossibly {S : Type} (e q : CTLFormula S) : CTLFormula S :=
  .alwaysBranch (.imp e (.possibly q))

/-- State satisfaction `M, s ⊨ φ`. -/
def Holds {S : Type} (M : TransitionSystem S) : CTLFormula S → S → Prop
  | .atom P, s => P s
  | .neg φ, s => ¬ Holds M φ s
  | .and φ ψ, s => Holds M φ s ∧ Holds M ψ s
  | .or φ ψ, s => Holds M φ s ∨ Holds M ψ s
  | .imp φ ψ, s => Holds M φ s → Holds M ψ s
  | .possibly φ, s => ∃ σ, ProgressValid M s σ ∧ ∃ k, Holds M φ (σ k)
  | .alwaysBranch φ, s => ∀ σ, ProgressValid M s σ → ∀ k, Holds M φ (σ k)
  | .inevitably φ, s => ∀ σ, ProgressValid M s σ → ∃ k, Holds M φ (σ k)
  | .potentiallyAlways φ, s => ∃ σ, ProgressValid M s σ ∧ ∀ k, Holds M φ (σ k)
  | .possiblyNext φ, s => ∃ s', NonStutterStep M.next s s' ∧ Holds M φ s'

/-- Specification-level satisfaction: every initial state satisfies `φ`. -/
def SpecHolds {S : Type} (M : TransitionSystem S) (φ : CTLFormula S) : Prop :=
  ∀ s₀, M.init s₀ → Holds M φ s₀

/-! ## Equivalence of `ValidFrom`, `ProgressValid`, and `ReachableFrom` on `EF` / `AG` -/

theorem possibly_iff_reachable {S : Type} (M : TransitionSystem S) (φ : CTLFormula S) (s : S) :
    Holds M (.possibly φ) s ↔ ∃ u, ReachableFrom M.next s u ∧ Holds M φ u := by
  simp only [Holds]
  constructor
  · rintro ⟨σ, hσ, k, hk⟩
    exact ⟨σ k, validFrom_reachableFrom hσ.1 k, hk⟩
  · rintro ⟨u, hsu, hu⟩
    rcases reachableFrom_progressBehavior hsu (greedyBehavior_progressValid M u) with ⟨σ, hσ, k, hk⟩
    refine ⟨σ, hσ, k, ?_⟩
    have hku : σ k = u := by
      have := congrFun hk 0
      simp only [Behavior.drop, Nat.add_zero, greedyBehavior] at this
      exact this
    rw [hku]; exact hu

theorem possibly_validFrom_iff {S : Type} (M : TransitionSystem S) (φ : CTLFormula S) (s : S) :
    Holds M (.possibly φ) s ↔ ∃ σ, ValidFrom M s σ ∧ ∃ k, Holds M φ (σ k) := by
  rw [possibly_iff_reachable]
  constructor
  · rintro ⟨u, hsu, hu⟩
    rcases reachableFrom_progressBehavior hsu (greedyBehavior_progressValid M u) with ⟨σ, hσ, k, hk⟩
    refine ⟨σ, hσ.1, k, ?_⟩
    have hku : σ k = u := by
      have := congrFun hk 0
      simp only [Behavior.drop, Nat.add_zero, greedyBehavior] at this
      exact this
    rw [hku]; exact hu
  · rintro ⟨σ, hσ, k, hk⟩
    exact ⟨σ k, validFrom_reachableFrom hσ k, hk⟩

theorem alwaysBranch_iff_reachable {S : Type} (M : TransitionSystem S) (φ : CTLFormula S) (s : S) :
    Holds M (.alwaysBranch φ) s ↔ ∀ u, ReachableFrom M.next s u → Holds M φ u := by
  simp only [Holds]
  constructor
  · intro h u hsu
    rcases reachableFrom_progressBehavior hsu (greedyBehavior_progressValid M u) with ⟨σ, hσ, k, hk⟩
    have hku : σ k = u := by
      have := congrFun hk 0
      simp only [Behavior.drop, Nat.add_zero, greedyBehavior] at this
      exact this
    rw [← hku]; exact h σ hσ k
  · intro h σ hσ k
    exact h (σ k) (validFrom_reachableFrom hσ.1 k)

theorem alwaysBranch_validFrom_iff {S : Type} (M : TransitionSystem S) (φ : CTLFormula S) (s : S) :
    Holds M (.alwaysBranch φ) s ↔ ∀ σ, ValidFrom M s σ → ∀ k, Holds M φ (σ k) := by
  rw [alwaysBranch_iff_reachable]
  constructor
  · intro h σ hσ k; exact h (σ k) (validFrom_reachableFrom hσ k)
  · intro h u hsu
    rcases reachableFrom_progressBehavior hsu (greedyBehavior_progressValid M u) with ⟨σ, hσ, k, hk⟩
    have hku : σ k = u := by
      have := congrFun hk 0
      simp only [Behavior.drop, Nat.add_zero, greedyBehavior] at this
      exact this
    rw [← hku]; exact h σ hσ.1 k

/-- A deadlocked state not satisfying `φ` falsifies `inevitably φ` (`AF φ`). -/
theorem deadlock_blocks_inevitably {S : Type} (M : TransitionSystem S) (φ : CTLFormula S) {s : S}
    (hDead : ¬ Enabled M.next s) (hNot : ¬ Holds M φ s) :
    ¬ Holds M (.inevitably φ) s := by
  intro hAF
  rcases hAF (constBehavior s) (constBehavior_progressValid_of_deadlock M hDead) with ⟨_, hk⟩
  exact hNot hk

/-! ## Exact CTL Duality Laws -/

theorem alwaysBranch_iff_neg_possibly_neg {S : Type} (M : TransitionSystem S)
    (φ : CTLFormula S) (s : S) :
    Holds M (.alwaysBranch φ) s ↔ Holds M (.neg (.possibly (.neg φ))) s := by
  simp only [Holds]
  constructor
  · intro h ⟨σ, hσ, k, hk⟩; exact hk (h σ hσ k)
  · intro h σ hσ k
    exact Classical.byContradiction fun hk => h ⟨σ, hσ, k, hk⟩

theorem possibly_iff_neg_alwaysBranch_neg {S : Type} (M : TransitionSystem S)
    (φ : CTLFormula S) (s : S) :
    Holds M (.possibly φ) s ↔ Holds M (.neg (.alwaysBranch (.neg φ))) s := by
  simp only [Holds]
  constructor
  · rintro ⟨σ, hσ, k, hk⟩ h; exact h σ hσ k hk
  · intro h
    refine Classical.byContradiction fun hno => h fun σ hσ k hk => hno ⟨σ, hσ, k, hk⟩

theorem inevitably_iff_neg_potentiallyAlways_neg {S : Type} (M : TransitionSystem S)
    (φ : CTLFormula S) (s : S) :
    Holds M (.inevitably φ) s ↔ Holds M (.neg (.potentiallyAlways (.neg φ))) s := by
  simp only [Holds]
  constructor
  · intro h ⟨σ, hσ, hk⟩
    rcases h σ hσ with ⟨k, hφ⟩
    exact hk k hφ
  · intro h σ hσ
    refine Classical.byContradiction fun hno => h ⟨σ, hσ, fun k hk => hno ⟨k, hk⟩⟩

theorem potentiallyAlways_iff_neg_inevitably_neg {S : Type} (M : TransitionSystem S)
    (φ : CTLFormula S) (s : S) :
    Holds M (.potentiallyAlways φ) s ↔ Holds M (.neg (.inevitably (.neg φ))) s := by
  simp only [Holds]
  constructor
  · rintro ⟨σ, hσ, hk⟩ h
    rcases h σ hσ with ⟨k, hnk⟩
    exact hnk (hk k)
  · intro h
    refine Classical.byContradiction fun hno => h fun σ hσ => ?_
    exact Classical.byContradiction fun hall => hno ⟨σ, hσ, fun k =>
      Classical.byContradiction fun hnk => hall ⟨k, hnk⟩⟩

/-! ## Finite-Graph Fixed-Point Soundness and Completeness -/

/-- Backward step operator for `possibly` (`EF`). -/
def efStep {S : Type} (M : TransitionSystem S) (P : S → Prop) (X : S → Prop) (s : S) : Prop :=
  P s ∨ ∃ s', NonStutterStep M.next s s' ∧ X s'

theorem efStep_mono {S : Type} (M : TransitionSystem S) (P : S → Prop) :
    MonotoneSet (efStep M P) := by
  intro X Y hXY s h
  rcases h with hp | ⟨s', hs', hx⟩
  · exact Or.inl hp
  · exact Or.inr ⟨s', hs', hXY s' hx⟩

/-- **Soundness and completeness of backward reachability (`lfp`) for `possibly` (`EF`).** -/
theorem possibly_iff_lfp {S : Type} (fs : FiniteStates S) (M : TransitionSystem S)
    (φ : CTLFormula S) (s : S) :
    Holds M (.possibly φ) s ↔ lfp fs (efStep M (Holds M φ)) s := by
  rw [possibly_iff_reachable]
  have hmono := efStep_mono M (Holds M φ)
  constructor
  · rintro ⟨u, hsu, hu⟩
    rw [reachableFrom_nonStutter] at hsu
    induction hsu with
    | refl w =>
      exact (lfp_fixed fs hmono w).1 (Or.inl hu)
    | @step w v _ hwv _ ih =>
      exact (lfp_fixed fs hmono w).1 (Or.inr ⟨v, hwv, ih hu⟩)
  · exact lfp_least fs hmono
      (Z := fun w => ∃ u, ReachableFrom M.next w u ∧ Holds M φ u)
      (fun w hw => match hw with
        | Or.inl hφ => ⟨w, .refl w, hφ⟩
        | Or.inr ⟨v, hwv, u, hvu, hu⟩ => ⟨u, .step hwv.1 hvu, hu⟩) s

/-- **Exact decision check for `always possibly(φ)` (`AG EF φ`).** -/
theorem alwaysPossibly_iff_reachable_lfp {S : Type} (fs : FiniteStates S)
    (M : TransitionSystem S) (φ : CTLFormula S) (s₀ : S) :
    Holds M (.alwaysPossibly φ) s₀ ↔
      ∀ s, ReachableFrom M.next s₀ s → lfp fs (efStep M (Holds M φ)) s := by
  rw [CTLFormula.alwaysPossibly, alwaysBranch_iff_reachable]
  exact ⟨fun h s hs => (possibly_iff_lfp fs M φ s).1 (h s hs),
         fun h s hs => (possibly_iff_lfp fs M φ s).2 (h s hs)⟩

/-- **Exact decision check for `always (e ==> possibly(q))` (`AG (e → EF q)`).** -/
theorem alwaysImpPossibly_iff_reachable_lfp {S : Type} (fs : FiniteStates S)
    (M : TransitionSystem S) (e q : CTLFormula S) (s₀ : S) :
    Holds M (.alwaysImpPossibly e q) s₀ ↔
      ∀ s, ReachableFrom M.next s₀ s → Holds M e s → lfp fs (efStep M (Holds M q)) s := by
  rw [CTLFormula.alwaysImpPossibly, alwaysBranch_iff_reachable]
  simp only [Holds]
  exact ⟨fun h s hs he => (possibly_iff_lfp fs M q s).1 (h s hs he),
         fun h s hs he => (possibly_iff_lfp fs M q s).2 (h s hs he)⟩

/-- Backward universal-progress operator for `inevitably` (`AF`). -/
def afStep {S : Type} (M : TransitionSystem S) (P : S → Prop) (X : S → Prop) (s : S) : Prop :=
  P s ∨ (Enabled M.next s ∧ ∀ s', NonStutterStep M.next s s' → X s')

theorem afStep_mono {S : Type} (M : TransitionSystem S) (P : S → Prop) :
    MonotoneSet (afStep M P) := by
  intro X Y hXY s h
  rcases h with hp | ⟨hen, hall⟩
  · exact Or.inl hp
  · exact Or.inr ⟨hen, fun s' hs' => hXY s' (hall s' hs')⟩

/-- Any progressing behavior from an enabled state eventually takes a first non-stuttering step. -/
theorem first_change_of_enabled {S : Type} {M : TransitionSystem S} {s : S}
    {σ : Behavior S} (hσ : ProgressValid M s σ) (hEn : Enabled M.next s) :
    ∃ m, (∀ j ≤ m, σ j = s) ∧ NonStutterStep M.next s (σ (m + 1)) := by
  have hNotConst : ¬ ∀ j, σ j = s := by
    intro hAll
    rcases hσ.2 with h1 | h2
    · rcases h1 0 with ⟨m, _, hm⟩
      rw [hAll m] at hm; exact hm hEn
    · rcases h2 0 with ⟨m, _, hm⟩
      rw [hAll m, hAll (m + 1)] at hm; exact hm.2 rfl
  rcases Classical.not_forall.mp hNotConst with ⟨N, hN⟩
  rcases least_nat_witness (Q := fun k => σ k ≠ s) hN with ⟨r, _, hrNe, hrMin⟩
  cases r with
  | zero => exact False.elim (hrNe hσ.1.1)
  | succ m =>
    have hall : ∀ j ≤ m, σ j = s := fun j hj =>
      Classical.byContradiction (hrMin j (by omega))
    have hmEq : σ m = s := hall m (Nat.le_refl m)
    refine ⟨m, hall, ?_⟩
    rcases hσ.1.2 m with hstep | hstut
    · rw [hmEq] at hstep; exact ⟨hstep, hrNe⟩
    · rw [hstut, hmEq] at hrNe; exact False.elim (hrNe rfl)

private noncomputable def escapeStep {S : Type} (M : TransitionSystem S) (W : S → Prop) (u : S) : S :=
  if h : ∃ u', NonStutterStep M.next u u' ∧ ¬ W u' then Classical.choose h else u

private noncomputable def escapeBehavior {S : Type} (M : TransitionSystem S) (W : S → Prop)
    (s₀ : S) : Behavior S
  | 0 => s₀
  | i + 1 => escapeStep M W (escapeBehavior M W s₀ i)

/-- **Soundness and completeness of the backward least fixed point (`lfp`) for `inevitably` (`AF`).** -/
theorem inevitably_iff_lfp {S : Type} (fs : FiniteStates S) (M : TransitionSystem S)
    (φ : CTLFormula S) (s : S) :
    Holds M (.inevitably φ) s ↔ lfp fs (afStep M (Holds M φ)) s := by
  have hmono := afStep_mono M (Holds M φ)
  constructor
  · -- Completeness: contrapositive builds a `ProgressValid` escape path in `¬ lfp`.
    intro hAF
    refine Classical.byContradiction fun hNotW => ?_
    let W := lfp fs (afStep M (Holds M φ))
    have hStepProp : ∀ u, ¬ W u →
        ¬ Holds M φ u ∧ (¬ Enabled M.next u ∨ ∃ u', NonStutterStep M.next u u' ∧ ¬ W u') := by
      intro u hu
      have hNotF : ¬ afStep M (Holds M φ) W u := fun hf => hu ((lfp_fixed fs hmono u).1 hf)
      refine ⟨fun hφ => hNotF (Or.inl hφ), ?_⟩
      by_cases hen : Enabled M.next u
      · right
        refine Classical.byContradiction fun hno =>
          hNotF (Or.inr ⟨hen, fun u' hu' =>
            Classical.byContradiction fun hnw => hno ⟨u', hu', hnw⟩⟩)
      · exact Or.inl hen
    let σ := escapeBehavior M W s
    have hInNotW : ∀ i, ¬ W (σ i) := by
      intro i
      induction i with
      | zero => exact hNotW
      | succ i ih =>
        simp only [σ, escapeBehavior, escapeStep]
        by_cases hex : ∃ u', NonStutterStep M.next (escapeBehavior M W s i) u' ∧ ¬ W u'
        · simp only [hex, ↓reduceDIte]
          exact (Classical.choose_spec hex).2
        · simp only [hex, ↓reduceDIte]
          exact ih
    have hValid : ValidFrom M s σ := by
      refine ⟨rfl, fun i => ?_⟩
      simp only [σ, escapeBehavior, escapeStep]
      by_cases hex : ∃ u', NonStutterStep M.next (escapeBehavior M W s i) u' ∧ ¬ W u'
      · simp only [hex, ↓reduceDIte]
        exact Or.inl (Classical.choose_spec hex).1.1
      · right
        simp only [hex, ↓reduceDIte]
    have hFair : WeakFair M.next σ := by
      by_cases hAllEx : ∀ i, ∃ u', NonStutterStep M.next (σ i) u' ∧ ¬ W u'
      · right; intro k
        refine ⟨k, Nat.le_refl k, ?_⟩
        have hex := hAllEx k
        simp only [σ, escapeBehavior, escapeStep, hex, ↓reduceDIte]
        exact (Classical.choose_spec hex).1
      · left
        rcases Classical.not_forall.mp hAllEx with ⟨k₀, hk₀⟩
        have hDead₀ : ¬ Enabled M.next (σ k₀) := by
          rcases (hStepProp (σ k₀) (hInNotW k₀)).2 with hd | hex
          · exact hd
          · exact False.elim (hk₀ hex)
        have hStuck : ∀ d, σ (k₀ + d) = σ k₀ := by
          intro d
          induction d with
          | zero => rfl
          | succ d ih =>
            have hstepEq : σ (k₀ + d + 1) = escapeStep M W (σ (k₀ + d)) := rfl
            rw [← Nat.add_assoc, hstepEq, ih]
            simp only [escapeStep, hk₀, ↓reduceDIte]
        intro k
        by_cases hle : k ≤ k₀
        · exact ⟨k₀, hle, hDead₀⟩
        · refine ⟨k, Nat.le_refl k, ?_⟩
          have heq : k = k₀ + (k - k₀) := by omega
          rw [heq, hStuck (k - k₀)]
          exact hDead₀
    rcases hAF σ ⟨hValid, hFair⟩ with ⟨k, hk⟩
    exact (hStepProp (σ k) (hInNotW k)).1 hk
  · -- Soundness: `Holds M (.inevitably φ)` is a pre-fixed point of `afStep`.
    exact lfp_least fs hmono (Z := Holds M (.inevitably φ)) (fun u hu σ hσ => by
      rcases hu with hφ | ⟨hen, hall⟩
      · exact ⟨0, hσ.1.1 ▸ hφ⟩
      · rcases first_change_of_enabled hσ hen with ⟨m, _, hns⟩
        have hdrop := progressValid_drop hσ (m + 1)
        rcases hall (σ (m + 1)) hns (σ.drop (m + 1)) hdrop with ⟨j, hj⟩
        exact ⟨m + 1 + j, hj⟩) s

/-- **Greatest-fixed-point duality for `potentiallyAlways` (`EG φ`).** -/
theorem potentiallyAlways_iff_not_lfp {S : Type} (fs : FiniteStates S) (M : TransitionSystem S)
    (φ : CTLFormula S) (s : S) :
    Holds M (.potentiallyAlways φ) s ↔ ¬ lfp fs (afStep M (Holds M (.neg φ))) s := by
  rw [potentiallyAlways_iff_neg_inevitably_neg]
  exact not_congr (inevitably_iff_lfp fs M (.neg φ) s)

/-! ## Fair Existential Reachability (`possibly_fair`) -/

/-- A fairness condition is shift-invariant if closed under dropping and prepending finite prefixes. -/
def ShiftFair {S : Type} (f : Behavior S → Prop) : Prop :=
  (∀ σ k, f σ → f (σ.drop k)) ∧ (∀ s₀ σ, f σ → f (consBehavior s₀ σ))

theorem weakFair_shiftFair {S : Type} (A : S → S → Prop) : ShiftFair (WeakFair A) :=
  ⟨fun _ k h => weakFair_drop h k, fun s₀ _ h => weakFair_cons s₀ h⟩

theorem strongFair_shiftFair {S : Type} (A : S → S → Prop) : ShiftFair (StrongFair A) :=
  ⟨fun _ k h => strongFair_drop h k, fun s₀ _ h => strongFair_cons s₀ h⟩

/-- Fair behaviors from `s` under a list of fairness conditions. -/
def FairValid {S : Type} (M : TransitionSystem S) (fair : List (Behavior S → Prop))
    (s : S) (σ : Behavior S) : Prop :=
  ValidFrom M s σ ∧ ∀ f ∈ fair, f σ

/-- States admitting at least one fair infinite continuation. -/
def FairState {S : Type} (M : TransitionSystem S) (fair : List (Behavior S → Prop)) (u : S) : Prop :=
  ∃ σ, FairValid M fair u σ

/-- `possibly_fair`: some fair behavior from `s` visits `P`. -/
def PossiblyFair {S : Type} (M : TransitionSystem S) (fair : List (Behavior S → Prop))
    (P : S → Prop) (s : S) : Prop :=
  ∃ σ, FairValid M fair s σ ∧ ∃ k, P (σ k)

/-- **Soundness and completeness of backward reachability for `possibly_fair` (`E_fair F P`).** -/
theorem possiblyFair_iff_lfp {S : Type} (fs : FiniteStates S) (M : TransitionSystem S)
    (fair : List (Behavior S → Prop)) (hShift : ∀ f ∈ fair, ShiftFair f)
    (P : S → Prop) (s : S) :
    PossiblyFair M fair P s ↔
      lfp fs (efStep M (fun u => P u ∧ FairState M fair u)) s := by
  have hmono := efStep_mono M (fun u => P u ∧ FairState M fair u)
  have hReach : PossiblyFair M fair P s ↔
      ∃ u, ReachableFrom M.next s u ∧ P u ∧ FairState M fair u := by
    constructor
    · rintro ⟨σ, ⟨hVal, hF⟩, k, hPk⟩
      exact ⟨σ k, validFrom_reachableFrom hVal k, hPk,
        ⟨σ.drop k, validFrom_drop hVal k, fun f hf => (hShift f hf).1 σ k (hF f hf)⟩⟩
    · rintro ⟨u, hsu, hPu, τ, hτ⟩
      have hExtend : ∀ {w u' : S}, ReachableFrom M.next w u' → FairValid M fair u' τ →
          ∃ σ, FairValid M fair w σ ∧ ∃ k, σ k = u' := by
        intro w u' hwu hτ'
        induction hwu with
        | refl _ => exact ⟨τ, hτ', 0, hτ'.1.1⟩
        | step hstep _ ih =>
          rcases ih hτ' with ⟨σ, ⟨hv, hf⟩, k, hk⟩
          exact ⟨consBehavior _ σ,
            ⟨validFrom_cons (Or.inl hstep) hv, fun f hmem => (hShift f hmem).2 _ σ (hf f hmem)⟩,
            k + 1, hk⟩
      rcases hExtend hsu hτ with ⟨σ, hσ, k, rfl⟩
      exact ⟨σ, hσ, k, hPu⟩
  rw [hReach]; clear hReach
  constructor
  · rintro ⟨u, hsu, hu⟩
    rw [reachableFrom_nonStutter] at hsu
    induction hsu with
    | refl w => exact (lfp_fixed fs hmono w).1 (Or.inl hu)
    | @step w v _ hwv _ ih => exact (lfp_fixed fs hmono w).1 (Or.inr ⟨v, hwv, ih hu⟩)
  · exact lfp_least fs hmono
      (Z := fun w => ∃ u, ReachableFrom M.next w u ∧ P u ∧ FairState M fair u)
      (fun w hw => match hw with
        | Or.inl hp => ⟨w, .refl w, hp⟩
        | Or.inr ⟨v, hwv, u, hvu, hu⟩ => ⟨u, .step hwv.1 hvu, hu⟩) s

/-! ## Stuttering Invariance of CTL (`CTL \ X` vs `EX`) -/

/-- Two transition systems with the same non-stuttering transitions (`⟨Next₁⟩_v = ⟨Next₂⟩_v`). -/
def SameNonStutter {S : Type} (M₁ M₂ : TransitionSystem S) : Prop :=
  ∀ s s', s' ≠ s → (M₁.next s s' ↔ M₂.next s s')

theorem sameNonStutter_progressValid {S : Type} {M₁ M₂ : TransitionSystem S}
    (hSame : SameNonStutter M₁ M₂) (s : S) (σ : Behavior S) :
    ProgressValid M₁ s σ ↔ ProgressValid M₂ s σ := by
  have hNS : ∀ u u', NonStutterStep M₁.next u u' ↔ NonStutterStep M₂.next u u' :=
    fun u u' => ⟨fun ⟨hr, hne⟩ => ⟨(hSame u u' hne).1 hr, hne⟩,
                 fun ⟨hr, hne⟩ => ⟨(hSame u u' hne).2 hr, hne⟩⟩
  have hEn : ∀ u, Enabled M₁.next u ↔ Enabled M₂.next u :=
    fun u => ⟨fun ⟨u', h⟩ => ⟨u', (hNS u u').1 h⟩, fun ⟨u', h⟩ => ⟨u', (hNS u u').2 h⟩⟩
  have hNoS : NextOrStutter M₁.next σ ↔ NextOrStutter M₂.next σ := by
    constructor <;> intro h i
    · by_cases heq : σ (i + 1) = σ i
      · exact Or.inr heq
      · rcases h i with hr | hs
        · exact Or.inl ((hSame _ _ heq).1 hr)
        · exact Or.inr hs
    · by_cases heq : σ (i + 1) = σ i
      · exact Or.inr heq
      · rcases h i with hr | hs
        · exact Or.inl ((hSame _ _ heq).2 hr)
        · exact Or.inr hs
  have hWF : WeakFair M₁.next σ ↔ WeakFair M₂.next σ := by
    simp only [WeakFair, hEn, hNS]
  simp only [ProgressValid, ValidFrom, hNoS, hWF]

/-- **Self-loop invariance (`sameNonStutter_holds_iff`):**
Because `possiblyNext` is defined over `NonStutterStep` (`⟨Next⟩_v`), adding or removing
stuttering pairs `(s, s)` in `M.next` leaves every `CTLFormula` invariant. -/
theorem sameNonStutter_holds_iff {S : Type} {M₁ M₂ : TransitionSystem S}
    (hSame : SameNonStutter M₁ M₂) (φ : CTLFormula S) :
    ∀ s, Holds M₁ φ s ↔ Holds M₂ φ s := by
  induction φ with
  | atom P => intro _; rfl
  | neg φ ih => intro s; simp only [Holds, ih s]
  | and φ ψ ih1 ih2 => intro s; simp only [Holds, ih1 s, ih2 s]
  | or φ ψ ih1 ih2 => intro s; simp only [Holds, ih1 s, ih2 s]
  | imp φ ψ ih1 ih2 => intro s; simp only [Holds, ih1 s, ih2 s]
  | possibly φ ih =>
    intro s; simp only [Holds, sameNonStutter_progressValid hSame s]
    exact ⟨fun ⟨σ, hσ, k, hk⟩ => ⟨σ, hσ, k, (ih (σ k)).1 hk⟩,
           fun ⟨σ, hσ, k, hk⟩ => ⟨σ, hσ, k, (ih (σ k)).2 hk⟩⟩
  | alwaysBranch φ ih =>
    intro s; simp only [Holds, sameNonStutter_progressValid hSame s]
    exact ⟨fun h σ hσ k => (ih (σ k)).1 (h σ hσ k),
           fun h σ hσ k => (ih (σ k)).2 (h σ hσ k)⟩
  | inevitably φ ih =>
    intro s; simp only [Holds, sameNonStutter_progressValid hSame s]
    exact ⟨fun h σ hσ => let ⟨k, hk⟩ := h σ hσ; ⟨k, (ih (σ k)).1 hk⟩,
           fun h σ hσ => let ⟨k, hk⟩ := h σ hσ; ⟨k, (ih (σ k)).2 hk⟩⟩
  | potentiallyAlways φ ih =>
    intro s; simp only [Holds, sameNonStutter_progressValid hSame s]
    exact ⟨fun ⟨σ, hσ, hk⟩ => ⟨σ, hσ, fun k => (ih (σ k)).1 (hk k)⟩,
           fun ⟨σ, hσ, hk⟩ => ⟨σ, hσ, fun k => (ih (σ k)).2 (hk k)⟩⟩
  | possiblyNext φ ih =>
    intro s; simp only [Holds, NonStutterStep]
    exact ⟨fun ⟨s', ⟨hr, hne⟩, hs'⟩ => ⟨s', ⟨(hSame s s' hne).1 hr, hne⟩, (ih s').1 hs'⟩,
           fun ⟨s', ⟨hr, hne⟩, hs'⟩ => ⟨s', ⟨(hSame s s' hne).2 hr, hne⟩, (ih s').2 hs'⟩⟩

/-- Raw next (`∃ s', M.next s s' ∧ P s'`) is NOT invariant under `SameNonStutter`. -/
theorem rawEX_not_selfLoop_invariant :
    ∃ (M₁ M₂ : TransitionSystem Unit),
      SameNonStutter M₁ M₂ ∧
      ((∃ s', M₁.next () s') ∧ ¬ (∃ s', M₂.next () s')) := by
  refine ⟨⟨fun _ => True, fun _ _ => True⟩, ⟨fun _ => True, fun _ _ => False⟩, ?_, ?_⟩
  · intro s s' hne; cases s; cases s'; exact False.elim (hne rfl)
  · exact ⟨⟨(), trivial⟩, fun ⟨_, h⟩ => h⟩

/-- The `Next`-free CTL fragment `CTL \ X`. -/
def CTLFormula.NoNext {O : Type} : CTLFormula O → Prop
  | .atom _ => True
  | .neg φ => φ.NoNext
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.NoNext ∧ ψ.NoNext
  | .possibly φ | .alwaysBranch φ | .inevitably φ | .potentiallyAlways φ => φ.NoNext
  | .possiblyNext _ => False

/-- Pull an observation-level CTL formula along `obs : S → O`. -/
def CTLFormula.mapObs {S O : Type} (obs : S → O) : CTLFormula O → CTLFormula S
  | .atom P => .atom (fun s => P (obs s))
  | .neg φ => .neg (φ.mapObs obs)
  | .and φ ψ => .and (φ.mapObs obs) (ψ.mapObs obs)
  | .or φ ψ => .or (φ.mapObs obs) (ψ.mapObs obs)
  | .imp φ ψ => .imp (φ.mapObs obs) (ψ.mapObs obs)
  | .possibly φ => .possibly (φ.mapObs obs)
  | .alwaysBranch φ => .alwaysBranch (φ.mapObs obs)
  | .inevitably φ => .inevitably (φ.mapObs obs)
  | .potentiallyAlways φ => .potentiallyAlways (φ.mapObs obs)
  | .possiblyNext φ => .possiblyNext (φ.mapObs obs)

/-- Two behaviors `σ₁, σ₂` match up to stuttering along a state relation `B`: a common
refined time-scale `n : Nat` maps onto `σ₁` and `σ₂` via `StutterMap`s `ρ₁, ρ₂` with
`B (σ₁ (ρ₁ n)) (σ₂ (ρ₂ n))` at every tick `n`. -/
def StutterMatch {S₁ S₂ : Type} (B : S₁ → S₂ → Prop)
    (σ₁ : Behavior S₁) (σ₂ : Behavior S₂) : Prop :=
  ∃ ρ₁ ρ₂ : Nat → Nat,
    StutterMap ρ₁ ∧ StutterMap ρ₂ ∧ ∀ n, B (σ₁ (ρ₁ n)) (σ₂ (ρ₂ n))

theorem StutterMatch.forth_idx {S₁ S₂ : Type} {B : S₁ → S₂ → Prop}
    {σ₁ : Behavior S₁} {σ₂ : Behavior S₂} (h : StutterMatch B σ₁ σ₂) (k₁ : Nat) :
    ∃ k₂, B (σ₁ k₁) (σ₂ k₂) := by
  rcases h with ⟨ρ₁, ρ₂, hρ₁, _, hB⟩
  rcases hρ₁.surj k₁ with ⟨n, rfl⟩
  exact ⟨ρ₂ n, hB n⟩

theorem StutterMatch.back_idx {S₁ S₂ : Type} {B : S₁ → S₂ → Prop}
    {σ₁ : Behavior S₁} {σ₂ : Behavior S₂} (h : StutterMatch B σ₁ σ₂) (k₂ : Nat) :
    ∃ k₁, B (σ₁ k₁) (σ₂ k₂) := by
  rcases h with ⟨ρ₁, ρ₂, _, hρ₂, hB⟩
  rcases hρ₂.surj k₂ with ⟨n, rfl⟩
  exact ⟨ρ₁ n, hB n⟩

/-- Divergence-sensitive stuttering bisimulation between `(M₁, obs₁)` and `(M₂, obs₂)`. -/
structure StutterBisim {S₁ S₂ O : Type}
    (M₁ : TransitionSystem S₁) (M₂ : TransitionSystem S₂)
    (obs₁ : S₁ → O) (obs₂ : S₂ → O) (B : S₁ → S₂ → Prop) : Prop where
  obs_eq : ∀ {s₁ s₂}, B s₁ s₂ → obs₁ s₁ = obs₂ s₂
  forth : ∀ {s₁ s₂}, B s₁ s₂ → ∀ σ₁, ProgressValid M₁ s₁ σ₁ →
    ∃ σ₂, ProgressValid M₂ s₂ σ₂ ∧ StutterMatch B σ₁ σ₂
  back : ∀ {s₁ s₂}, B s₁ s₂ → ∀ σ₂, ProgressValid M₂ s₂ σ₂ →
    ∃ σ₁, ProgressValid M₁ s₁ σ₁ ∧ StutterMatch B σ₁ σ₂

/-- **Browne–Clarke–Grümberg Theorem (`stutterBisim_holds_iff`):**
Every `Next`-free CTL formula (`EF`, `AG`, `AF`, `EG`, `AG EF`, `AG (e → EF q)`, arbitrarily
nested) is invariant under stuttering bisimulation. -/
theorem stutterBisim_holds_iff {S₁ S₂ O : Type}
    {M₁ : TransitionSystem S₁} {M₂ : TransitionSystem S₂}
    {obs₁ : S₁ → O} {obs₂ : S₂ → O} {B : S₁ → S₂ → Prop}
    (hBisim : StutterBisim M₁ M₂ obs₁ obs₂ B)
    (φ : CTLFormula O) (hNoNext : φ.NoNext) :
    ∀ {s₁ s₂}, B s₁ s₂ → (Holds M₁ (φ.mapObs obs₁) s₁ ↔ Holds M₂ (φ.mapObs obs₂) s₂) := by
  induction φ with
  | atom P =>
    intro s₁ s₂ hB
    simp only [CTLFormula.mapObs, Holds, hBisim.obs_eq hB]
  | neg φ ih =>
    intro s₁ s₂ hB
    simp only [CTLFormula.mapObs, Holds, ih hNoNext hB]
  | and φ ψ ih1 ih2 =>
    intro s₁ s₂ hB
    simp only [CTLFormula.mapObs, Holds, ih1 hNoNext.1 hB, ih2 hNoNext.2 hB]
  | or φ ψ ih1 ih2 =>
    intro s₁ s₂ hB
    simp only [CTLFormula.mapObs, Holds, ih1 hNoNext.1 hB, ih2 hNoNext.2 hB]
  | imp φ ψ ih1 ih2 =>
    intro s₁ s₂ hB
    simp only [CTLFormula.mapObs, Holds, ih1 hNoNext.1 hB, ih2 hNoNext.2 hB]
  | possibly φ ih =>
    intro s₁ s₂ hB
    simp only [CTLFormula.mapObs, Holds]
    constructor
    · rintro ⟨σ₁, hσ₁, k₁, hk₁⟩
      rcases hBisim.forth hB σ₁ hσ₁ with ⟨σ₂, hσ₂, hm⟩
      rcases hm.forth_idx k₁ with ⟨k₂, hBk⟩
      exact ⟨σ₂, hσ₂, k₂, (ih hNoNext hBk).1 hk₁⟩
    · rintro ⟨σ₂, hσ₂, k₂, hk₂⟩
      rcases hBisim.back hB σ₂ hσ₂ with ⟨σ₁, hσ₁, hm⟩
      rcases hm.back_idx k₂ with ⟨k₁, hBk⟩
      exact ⟨σ₁, hσ₁, k₁, (ih hNoNext hBk).2 hk₂⟩
  | alwaysBranch φ ih =>
    intro s₁ s₂ hB
    simp only [CTLFormula.mapObs, Holds]
    constructor
    · intro h₁ σ₂ hσ₂ k₂
      rcases hBisim.back hB σ₂ hσ₂ with ⟨σ₁, hσ₁, hm⟩
      rcases hm.back_idx k₂ with ⟨k₁, hBk⟩
      exact (ih hNoNext hBk).1 (h₁ σ₁ hσ₁ k₁)
    · intro h₂ σ₁ hσ₁ k₁
      rcases hBisim.forth hB σ₁ hσ₁ with ⟨σ₂, hσ₂, hm⟩
      rcases hm.forth_idx k₁ with ⟨k₂, hBk⟩
      exact (ih hNoNext hBk).2 (h₂ σ₂ hσ₂ k₂)
  | inevitably φ ih =>
    intro s₁ s₂ hB
    simp only [CTLFormula.mapObs, Holds]
    constructor
    · intro h₁ σ₂ hσ₂
      rcases hBisim.back hB σ₂ hσ₂ with ⟨σ₁, hσ₁, hm⟩
      rcases h₁ σ₁ hσ₁ with ⟨k₁, hk₁⟩
      rcases hm.forth_idx k₁ with ⟨k₂, hBk⟩
      exact ⟨k₂, (ih hNoNext hBk).1 hk₁⟩
    · intro h₂ σ₁ hσ₁
      rcases hBisim.forth hB σ₁ hσ₁ with ⟨σ₂, hσ₂, hm⟩
      rcases h₂ σ₂ hσ₂ with ⟨k₂, hk₂⟩
      rcases hm.back_idx k₂ with ⟨k₁, hBk⟩
      exact ⟨k₁, (ih hNoNext hBk).2 hk₂⟩
  | potentiallyAlways φ ih =>
    intro s₁ s₂ hB
    simp only [CTLFormula.mapObs, Holds]
    constructor
    · rintro ⟨σ₁, hσ₁, hk₁⟩
      rcases hBisim.forth hB σ₁ hσ₁ with ⟨σ₂, hσ₂, hm⟩
      refine ⟨σ₂, hσ₂, fun k₂ => ?_⟩
      rcases hm.back_idx k₂ with ⟨k₁, hBk⟩
      exact (ih hNoNext hBk).1 (hk₁ k₁)
    · rintro ⟨σ₂, hσ₂, hk₂⟩
      rcases hBisim.back hB σ₂ hσ₂ with ⟨σ₁, hσ₁, hm⟩
      refine ⟨σ₁, hσ₁, fun k₁ => ?_⟩
      rcases hm.forth_idx k₁ with ⟨k₂, hBk⟩
      exact (ih hNoNext hBk).2 (hk₂ k₂)
  | possiblyNext _ _ =>
    exact False.elim hNoNext

private def phaseMap (a b : Nat) (n : Nat) : Nat :=
  if n ≤ a + b then (if n ≤ a then n else a) else n - b

private theorem phaseMap_stutterMap (a b : Nat) : StutterMap (phaseMap a b) := by
  refine ⟨by simp [phaseMap], fun i => ?_, fun n => ?_⟩
  · simp only [phaseMap]
    by_cases h1 : i + 1 ≤ a + b
    · have h0 : i ≤ a + b := by omega
      simp only [h1, h0, ↓reduceIte]
      by_cases ha1 : i + 1 ≤ a
      · have ha0 : i ≤ a := by omega
        simp [ha1, ha0]
      · by_cases ha0 : i ≤ a
        · simp [ha1, ha0]; omega
        · simp [ha1, ha0]
    · by_cases h0 : i ≤ a + b
      · have heq : i = a + b := by omega
        subst heq
        simp only [Nat.le_refl, h1, ↓reduceIte]
        by_cases hle : a + b ≤ a <;> simp [hle] <;> omega
      · simp only [h1, h0, ↓reduceIte]
        right; omega
  · refine ⟨n + a + b + 1, ?_⟩
    have hgt : ¬ n + a + b + 1 ≤ a + b := by omega
    simp only [phaseMap, hgt, ↓reduceIte]
    omega

private theorem twoPhase_stutterMatch {S₁ S₂ : Type} {B : S₁ → S₂ → Prop}
    {σ₁ : Behavior S₁} {σ₂ : Behavior S₂} (a b : Nat)
    (hB1 : ∀ i j, i ≤ a → j ≤ b → B (σ₁ i) (σ₂ j))
    (hB2 : ∀ i j, a < i → b < j → B (σ₁ i) (σ₂ j)) :
    StutterMatch B σ₁ σ₂ := by
  refine ⟨phaseMap a b, phaseMap b a, phaseMap_stutterMap a b, phaseMap_stutterMap b a, fun n => ?_⟩
  by_cases hn : n ≤ a + b
  · have hn' : n ≤ b + a := by omega
    have h1 : phaseMap a b n ≤ a := by
      simp only [phaseMap, hn, ↓reduceIte]; split <;> omega
    have h2 : phaseMap b a n ≤ b := by
      simp only [phaseMap, hn', ↓reduceIte]; split <;> omega
    exact hB1 _ _ h1 h2
  · have hn' : ¬ n ≤ b + a := by omega
    have h1 : a < phaseMap a b n := by simp only [phaseMap, hn, ↓reduceIte]; omega
    have h2 : b < phaseMap b a n := by simp only [phaseMap, hn', ↓reduceIte]; omega
    exact hB2 _ _ h1 h2

/-- **Sharpness (`possiblyNext_not_stutterBisim_invariant`):**
Even non-stuttering `possiblyNext` (`EX_⟨Next⟩`) is NOT invariant under multi-step
stuttering bisimulation: `false → true` and `0 → 1 → 2` (with `0, 1` observing `false`
and `2` observing `true`) are stuttering-bisimilar, yet `EX (· = true)` holds at `false`
and fails at `0`. -/
theorem possiblyNext_not_stutterBisim_invariant :
    ∃ (M₁ : TransitionSystem Bool) (M₂ : TransitionSystem Nat)
      (obs₂ : Nat → Bool) (B : Bool → Nat → Prop),
      StutterBisim M₁ M₂ id obs₂ B ∧ B false 0 ∧
      Holds M₁ ((CTLFormula.possiblyNext (.atom (· = true))).mapObs id) false ∧
      ¬ Holds M₂ ((CTLFormula.possiblyNext (.atom (· = true))).mapObs obs₂) 0 := by
  let M₁ : TransitionSystem Bool := {
    init := fun b => b = false
    next := fun a b => a = false ∧ b = true
  }
  let M₂ : TransitionSystem Nat := {
    init := fun n => n = 0
    next := fun a b => (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)
  }
  let obs₂ : Nat → Bool := fun n => decide (n = 2)
  let B : Bool → Nat → Prop := fun b n =>
    (b = false ∧ (n = 0 ∨ n = 1)) ∨ (b = true ∧ n = 2)
  have hidMap : StutterMap id := ⟨rfl, fun _ => Or.inr rfl, fun n => ⟨n, Nat.le_refl n⟩⟩
  have hDead1 : ¬ Enabled M₁.next true := by
    rintro ⟨b, ⟨h, _⟩, _⟩; exact Bool.noConfusion h
  have hDead2 : ∀ n, n ≠ 0 → n ≠ 1 → ¬ Enabled M₂.next n := by
    intro n hn0 hn1 ⟨m, hstep, _⟩
    rcases hstep with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hn0 rfl
    · exact hn1 rfl
  have hConstTrue : ∀ σ₁, ValidFrom M₁ true σ₁ → ∀ i, σ₁ i = true := by
    intro σ₁ hσ₁ i
    induction i with
    | zero => exact hσ₁.1
    | succ i ih =>
      rcases hσ₁.2 i with ⟨hf, _⟩ | hs
      · rw [ih] at hf; exact Bool.noConfusion hf
      · rw [hs, ih]
  have hConst2 : ∀ σ₂, ValidFrom M₂ 2 σ₂ → ∀ i, σ₂ i = 2 := by
    intro σ₂ hσ₂ i
    induction i with
    | zero => exact hσ₂.1
    | succ i ih =>
      rcases hσ₂.2 i with (⟨h0, _⟩ | ⟨h1, _⟩) | hs <;> omega
  have hFalsePhase : ∀ σ₁, ProgressValid M₁ false σ₁ →
      ∃ m, (∀ i ≤ m, σ₁ i = false) ∧ (∀ i, m < i → σ₁ i = true) := by
    intro σ₁ hσ₁
    have hEnF : Enabled M₁.next false := ⟨true, ⟨⟨rfl, rfl⟩, by decide⟩⟩
    rcases first_change_of_enabled hσ₁ hEnF with ⟨m, hmF, ⟨⟨_, htrue⟩, _⟩⟩
    have hRest := hConstTrue (σ₁.drop (m + 1)) ⟨htrue, (validFrom_drop hσ₁.1 (m + 1)).2⟩
    refine ⟨m, hmF, fun i hi => ?_⟩
    have heq : i = m + 1 + (i - (m + 1)) := by omega
    rw [heq]; exact hRest _
  have hOnePhase : ∀ σ₂, ProgressValid M₂ 1 σ₂ →
      ∃ q, (∀ j ≤ q, σ₂ j = 1) ∧ (∀ j, q < j → σ₂ j = 2) := by
    intro σ₂ hσ₂
    have hEn1 : Enabled M₂.next 1 := ⟨2, ⟨Or.inr ⟨rfl, rfl⟩, by omega⟩⟩
    rcases first_change_of_enabled hσ₂ hEn1 with ⟨q, hq1, ⟨hstep, _⟩⟩
    have h2 : σ₂ (q + 1) = 2 := by rcases hstep with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
    have hRest := hConst2 (σ₂.drop (q + 1)) ⟨h2, (validFrom_drop hσ₂.1 (q + 1)).2⟩
    refine ⟨q, hq1, fun j hj => ?_⟩
    have heq : j = q + 1 + (j - (q + 1)) := by omega
    rw [heq]; exact hRest _
  have hZeroPhase : ∀ σ₂, ProgressValid M₂ 0 σ₂ →
      ∃ b, (∀ j ≤ b, σ₂ j = 0 ∨ σ₂ j = 1) ∧ (∀ j, b < j → σ₂ j = 2) := by
    intro σ₂ hσ₂
    have hEn0 : Enabled M₂.next 0 := ⟨1, ⟨Or.inl ⟨rfl, rfl⟩, by omega⟩⟩
    rcases first_change_of_enabled hσ₂ hEn0 with ⟨r, hr0, ⟨hstep, _⟩⟩
    have h1 : σ₂ (r + 1) = 1 := by rcases hstep with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
    have hDrop : ProgressValid M₂ 1 (σ₂.drop (r + 1)) :=
      ⟨⟨h1, (validFrom_drop hσ₂.1 (r + 1)).2⟩, weakFair_drop hσ₂.2 (r + 1)⟩
    rcases hOnePhase _ hDrop with ⟨q, hq1, hq2⟩
    refine ⟨r + 1 + q, fun j hj => ?_, fun j hj => ?_⟩
    · by_cases hjr : j ≤ r
      · exact Or.inl (hr0 j hjr)
      · right
        have heq : j = r + 1 + (j - (r + 1)) := by omega
        rw [heq]; exact hq1 (j - (r + 1)) (by omega)
    · have heq : j = r + 1 + (j - (r + 1)) := by omega
      rw [heq]; exact hq2 (j - (r + 1)) (by omega)
  let canonFalse : Behavior Bool := fun i => if i = 0 then false else true
  have hCanonFalse : ProgressValid M₁ false canonFalse := by
    refine ⟨⟨rfl, fun i => ?_⟩, Or.inl fun k => ⟨k + 1, by omega, ?_⟩⟩
    · cases i with
      | zero => exact Or.inl ⟨rfl, rfl⟩
      | succ _ => exact Or.inr rfl
    · have : canonFalse (k + 1) = true := rfl
      rw [this]; exact hDead1
  let canon0 : Behavior Nat := fun i => if i = 0 then 0 else if i = 1 then 1 else 2
  have hCanon0 : ProgressValid M₂ 0 canon0 := by
    refine ⟨⟨rfl, fun i => ?_⟩, Or.inl fun k => ⟨k + 2, by omega, ?_⟩⟩
    · cases i with
      | zero => exact Or.inl (Or.inl ⟨rfl, rfl⟩)
      | succ j =>
        cases j with
        | zero => exact Or.inl (Or.inr ⟨rfl, rfl⟩)
        | succ _ => exact Or.inr rfl
    · have : canon0 (k + 2) = 2 := rfl
      rw [this]; exact hDead2 2 (by omega) (by omega)
  refine ⟨M₁, M₂, obs₂, B, ?_, Or.inl ⟨rfl, Or.inl rfl⟩, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro s₁ s₂ hB
      rcases hB with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · intro s₁ s₂ hB σ₁ hσ₁
      rcases hB with ⟨rfl, h01⟩ | ⟨rfl, rfl⟩
      · rcases hFalsePhase σ₁ hσ₁ with ⟨m, hm1, hm2⟩
        rcases h01 with rfl | rfl
        · refine ⟨canon0, hCanon0, twoPhase_stutterMatch m 1 (fun i j hi hj => ?_) (fun i j hi hj => ?_)⟩
          · refine Or.inl ⟨hm1 i hi, ?_⟩
            cases j with
            | zero => exact Or.inl rfl
            | succ k =>
              have hk0 : k = 0 := by omega
              rw [hk0]; exact Or.inr rfl
          · refine Or.inr ⟨hm2 i hi, ?_⟩
            cases j with
            | zero => omega
            | succ k => cases k with | zero => omega | succ _ => rfl
        · have hc1 : ProgressValid M₂ 1 (canon0.drop 1) :=
            ⟨⟨rfl, (validFrom_drop hCanon0.1 1).2⟩, weakFair_drop hCanon0.2 1⟩
          refine ⟨canon0.drop 1, hc1,
            twoPhase_stutterMatch m 0 (fun i j hi hj => ?_) (fun i j hi hj => ?_)⟩
          · have : j = 0 := by omega
            subst this
            exact Or.inl ⟨hm1 i hi, Or.inr rfl⟩
          · refine Or.inr ⟨hm2 i hi, ?_⟩
            cases j with
            | zero => omega
            | succ k => simp [canon0, Behavior.drop]
      · refine ⟨constBehavior 2, constBehavior_progressValid_of_deadlock M₂ (hDead2 2 (by omega) (by omega)),
          id, id, hidMap, hidMap, fun n => Or.inr ⟨hConstTrue σ₁ hσ₁.1 n, rfl⟩⟩
    · intro s₁ s₂ hB σ₂ hσ₂
      rcases hB with ⟨rfl, h01⟩ | ⟨rfl, rfl⟩
      · rcases h01 with rfl | rfl
        · rcases hZeroPhase σ₂ hσ₂ with ⟨b, hb1, hb2⟩
          refine ⟨canonFalse, hCanonFalse,
            twoPhase_stutterMatch 0 b (fun i j hi hj => ?_) (fun i j hi hj => ?_)⟩
          · have : i = 0 := by omega
            subst this
            exact Or.inl ⟨rfl, hb1 j hj⟩
          · cases i with
            | zero => omega
            | succ _ => exact Or.inr ⟨rfl, hb2 j hj⟩
        · rcases hOnePhase σ₂ hσ₂ with ⟨q, hq1, hq2⟩
          refine ⟨canonFalse, hCanonFalse,
            twoPhase_stutterMatch 0 q (fun i j hi hj => ?_) (fun i j hi hj => ?_)⟩
          · have : i = 0 := by omega
            subst this
            exact Or.inl ⟨rfl, Or.inr (hq1 j hj)⟩
          · cases i with
            | zero => omega
            | succ _ => exact Or.inr ⟨rfl, hq2 j hj⟩
      · refine ⟨constBehavior true, constBehavior_progressValid_of_deadlock M₁ hDead1,
          id, id, hidMap, hidMap, fun n => Or.inr ⟨rfl, hConst2 σ₂ hσ₂.1 n⟩⟩
  · exact ⟨true, ⟨⟨rfl, rfl⟩, by decide⟩, rfl⟩
  · simp only [CTLFormula.mapObs, Holds, M₂, obs₂, NonStutterStep]
    rintro ⟨s', ⟨(⟨_, rfl⟩ | ⟨h01, _⟩), _⟩, hs'⟩
    · exact Bool.noConfusion hs'
    · omega

end TypedTLA
