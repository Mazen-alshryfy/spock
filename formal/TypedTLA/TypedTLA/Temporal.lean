/-!
# Typed TLA: Transition Systems, Temporal Operators, Fairness, and Stuttering Invariance

Formalizes:
- Typed transition systems `TransitionSystem S` (`init`, `next`),
- Infinite behaviors `Behavior S := Nat → S`,
- Complete linear-time temporal operators without `○`: state predicates, boolean
  connectives, `Always` (`□`), `Eventually` (`◇`), `LeadsTo` (`⇝`),
- Step predicates, where the engine takes them (RFD0006): under `□` as `[A]_v`, which a
  stutter satisfies, and under `◇` as `⟨A⟩_v`, which it doesn't, each beside any formula,
- Action enablement (`Enabled`), weak fairness (`WF`), and strong fairness (`SF`),
- Stuttering equivalence via monotone surjective reindexing (`StutterStep` / `StutterEquiv`),
- **Theorem 3.3 (`stuttering_invariance`):** stuttering-equivalent behaviors agree on
  `NextOrStutter`, every `TemporalFormula`, `WeakFair`, and `StrongFair`,
- `weakFair_iff_formula`, `strongFair_iff_formula`: fairness is a formula of the logic.
-/

namespace TypedTLA

/-- An abstract state-transition system over state space `S`. -/
structure TransitionSystem (S : Type) where
  init : S → Prop
  next : S → S → Prop

/-- An infinite behavior `σ = s₀, s₁, s₂, ...`. -/
abbrev Behavior (S : Type) := Nat → S

/-- Suffix shift `σ[k..]` of a behavior. -/
def Behavior.drop {S : Type} (σ : Behavior S) (k : Nat) : Behavior S :=
  fun i => σ (k + i)

/-- Every step is either a transition in `R` or a stuttering step (`s_{i+1} = s_i`). -/
def NextOrStutter {S : Type} (R : S → S → Prop) (σ : Behavior S) : Prop :=
  ∀ i, R (σ i) (σ (i + 1)) ∨ σ (i + 1) = σ i

/-- Non-stuttering action step: `R s s' ∧ s' ≠ s`. -/
def NonStutterStep {S : Type} (A : S → S → Prop) (s s' : S) : Prop :=
  A s s' ∧ s' ≠ s

/-- An action `A` is enabled in state `s` iff some distinct `A`-successor exists. -/
def Enabled {S : Type} (A : S → S → Prop) (s : S) : Prop :=
  ∃ s', NonStutterStep A s s'

/-- Stuttering-invariant temporal formulas (without next-state operator `○`).

A predicate of a step has no constructor of its own: alone, it would tell a behavior from the
same behavior with a stutter before its first step. It comes under the operator that makes
it insensitive to stutters, as in the engine (RFD0006, "Step predicates"), where the nearest
of `always` and `eventually` above a step predicate decides how a stutter counts:

- `alwaysStep A ψ` is `□([A]_v ∨ ψ)`: at every point, the step is an `A` step or a stutter,
  or `ψ` holds from there. TLA's `□[A]_v` is `alwaysStep A ⊥`.
- `eventuallyStep A ψ` is `◇(⟨A⟩_v ∧ ψ)`: at some point, the step is an `A` step that isn't
  a stutter, and `ψ` holds from there. TLA's `◇⟨A⟩_v` is `eventuallyStep A ⊤`.

A state predicate beside a step predicate is part of the action (`[A ∨ P]_v`), and `∧` under
`□` and `∨` under `◇` distribute, so these two say every formula the engine accepts. -/
inductive TemporalFormula (S : Type) where
  | state (P : S → Prop) : TemporalFormula S
  | neg (φ : TemporalFormula S) : TemporalFormula S
  | and (φ ψ : TemporalFormula S) : TemporalFormula S
  | or (φ ψ : TemporalFormula S) : TemporalFormula S
  | always (φ : TemporalFormula S) : TemporalFormula S
  | eventually (φ : TemporalFormula S) : TemporalFormula S
  | leadsTo (φ ψ : TemporalFormula S) : TemporalFormula S
  | alwaysStep (A : S → S → Prop) (ψ : TemporalFormula S) : TemporalFormula S
  | eventuallyStep (A : S → S → Prop) (ψ : TemporalFormula S) : TemporalFormula S

/-- `[A]_v` at a step: an `A` step, or a stutter. -/
def StepOrStutter {S : Type} (A : S → S → Prop) (s s' : S) : Prop :=
  A s s' ∨ s' = s

/-- Temporal satisfaction `σ ⊨ φ`. -/
def Satisfies {S : Type} : Behavior S → TemporalFormula S → Prop
  | σ, .state P => P (σ 0)
  | σ, .neg φ => ¬ Satisfies σ φ
  | σ, .and φ ψ => Satisfies σ φ ∧ Satisfies σ ψ
  | σ, .or φ ψ => Satisfies σ φ ∨ Satisfies σ ψ
  | σ, .always φ => ∀ k, Satisfies (σ.drop k) φ
  | σ, .eventually φ => ∃ k, Satisfies (σ.drop k) φ
  | σ, .leadsTo φ ψ => ∀ k, Satisfies (σ.drop k) φ → ∃ m, m ≥ k ∧ Satisfies (σ.drop m) ψ
  | σ, .alwaysStep A ψ => ∀ k, StepOrStutter A (σ k) (σ (k + 1)) ∨ Satisfies (σ.drop k) ψ
  | σ, .eventuallyStep A ψ => ∃ k, NonStutterStep A (σ k) (σ (k + 1)) ∧ Satisfies (σ.drop k) ψ

/-- Weak fairness `WF(A)`: `□◇(¬Enabled(A)) ∨ □◇⟨A⟩`. -/
def WeakFair {S : Type} (A : S → S → Prop) (σ : Behavior S) : Prop :=
  (∀ k, ∃ m, m ≥ k ∧ ¬ Enabled A (σ m)) ∨
  (∀ k, ∃ m, m ≥ k ∧ NonStutterStep A (σ m) (σ (m + 1)))

/-- Strong fairness `SF(A)`: `◇□(¬Enabled(A)) ∨ □◇⟨A⟩`. -/
def StrongFair {S : Type} (A : S → S → Prop) (σ : Behavior S) : Prop :=
  (∃ k, ∀ m, m ≥ k → ¬ Enabled A (σ m)) ∨
  (∀ k, ∃ m, m ≥ k ∧ NonStutterStep A (σ m) (σ (m + 1)))

/-- A stuttering expansion map `f : Nat → Nat` relates `σ₁` to `σ₂` when `f` is monotone,
surjective onto `Nat` (so `f 0 = 0`, `f (i+1) = f i ∨ f (i+1) = f i + 1`, and `f` is
unbounded), and `σ₁ i = σ₂ (f i)` for all `i`. -/
structure StutterMap (f : Nat → Nat) : Prop where
  zero : f 0 = 0
  step : ∀ i, f (i + 1) = f i ∨ f (i + 1) = f i + 1
  unbounded : ∀ n, ∃ i, n ≤ f i

theorem StutterMap.mono {f : Nat → Nat} (hf : StutterMap f) : ∀ {i j}, i ≤ j → f i ≤ f j := by
  intro i j hij
  induction hij with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    rw [Nat.succ_eq_add_one]
    rcases hf.step m with h | h <;> omega

theorem StutterMap.surj {f : Nat → Nat} (hf : StutterMap f) : ∀ n, ∃ i, f i = n := by
  intro n
  induction n with
  | zero => exact ⟨0, hf.zero⟩
  | succ n ih =>
    -- Find least `j` with `n + 1 ≤ f j`; by `step`, `f j = n + 1`.
    rcases hf.unbounded (n + 1) with ⟨N, hN⟩
    suffices ∀ k, n + 1 ≤ f k → ∃ i, f i = n + 1 from this N hN
    intro k
    induction k with
    | zero => rw [hf.zero]; omega
    | succ m ihm =>
      intro hm
      by_cases hprev : n + 1 ≤ f m
      · exact ihm hprev
      · rcases hf.step m with h | h
        · omega
        · exact ⟨m + 1, by omega⟩

/-- Every `n` has a last index sent to it: the one whose step is `σ₂`'s step from `n`. -/
theorem StutterMap.last {f : Nat → Nat} (hf : StutterMap f) (n : Nat) :
    ∃ i, f i = n ∧ f (i + 1) = n + 1 := by
  rcases hf.surj (n + 1) with ⟨N, hN⟩
  suffices ∀ k, n + 1 ≤ f k → ∃ i, f i = n ∧ f (i + 1) = n + 1 from
    this N (Nat.le_of_eq hN.symm)
  intro k
  induction k with
  | zero => rw [hf.zero]; omega
  | succ m ihm =>
    intro hm
    by_cases hprev : n + 1 ≤ f m
    · exact ihm hprev
    · rcases hf.step m with hs | hs
      · omega
      · exact ⟨m, by omega, by omega⟩

/-- One behavior `σ₁` is a stuttering expansion of `σ₂` via `f`. -/
def StutterRefines {S : Type} (σ₁ σ₂ : Behavior S) : Prop :=
  ∃ f, StutterMap f ∧ ∀ i, σ₁ i = σ₂ (f i)

/-- Symmetric-transitive stuttering equivalence: `σ₁` and `σ₂` share a common stuttering base. -/
def StutterEquiv {S : Type} (σ₁ σ₂ : Behavior S) : Prop :=
  ∃ τ, StutterRefines σ₁ τ ∧ StutterRefines σ₂ τ

private theorem drop_stutterMap {f : Nat → Nat} (hf : StutterMap f) (k : Nat) :
    StutterMap (fun i => f (k + i) - f k) := by
  refine ⟨by simp, ?_, ?_⟩
  · intro i
    have hmono : f k ≤ f (k + i) := hf.mono (Nat.le_add_right k i)
    rcases hf.step (k + i) with h | h
    · left; rw [← Nat.add_assoc, h]
    · right; rw [← Nat.add_assoc, h]; omega
  · intro n
    rcases hf.unbounded (f k + n) with ⟨j, hj⟩
    refine ⟨j, ?_⟩
    have hle : f j ≤ f (k + j) := hf.mono (Nat.le_add_left j k)
    omega

/-- A suffix of a stuttering expansion is a stuttering expansion of the suffix it maps to. -/
private theorem stutterRefines_drop {S : Type} {σ₁ σ₂ : Behavior S} {f : Nat → Nat}
    (hf : StutterMap f) (hEq : ∀ i, σ₁ i = σ₂ (f i)) (k : Nat) :
    StutterRefines (σ₁.drop k) (σ₂.drop (f k)) := by
  refine ⟨fun i => f (k + i) - f k, drop_stutterMap hf k, fun i => ?_⟩
  simp only [Behavior.drop, hEq]
  have hle : f k ≤ f (k + i) := hf.mono (Nat.le_add_right k i)
  congr 1; omega

theorem stutterRefines_nextOrStutter {S : Type} {R : S → S → Prop} {σ₁ σ₂ : Behavior S}
    (h : StutterRefines σ₁ σ₂) :
    NextOrStutter R σ₁ ↔ NextOrStutter R σ₂ := by
  rcases h with ⟨f, hf, hEq⟩
  constructor
  · intro h1 j
    -- Find the largest `i` with `f i = j` (so `f (i+1) = j + 1`).
    rcases hf.surj (j + 1) with ⟨N, hN⟩
    have hstep : ∃ i, f i = j ∧ f (i + 1) = j + 1 := by
      suffices ∀ k, j + 1 ≤ f k → ∃ i, f i = j ∧ f (i + 1) = j + 1 from this N (Nat.le_of_eq hN.symm)
      intro k
      induction k with
      | zero => rw [hf.zero]; omega
      | succ m ihm =>
        intro hm
        by_cases hprev : j + 1 ≤ f m
        · exact ihm hprev
        · rcases hf.step m with hs | hs
          · omega
          · exact ⟨m, by omega, by omega⟩
    rcases hstep with ⟨i, hi, hi1⟩
    have := h1 i
    rw [hEq i, hEq (i + 1), hi, hi1] at this
    exact this
  · intro h2 i
    rw [hEq i, hEq (i + 1)]
    rcases hf.step i with hs | hs
    · right; rw [hs]
    · rw [hs]; exact h2 (f i)

theorem stutterRefines_satisfies {S : Type} {σ₁ σ₂ : Behavior S}
    (h : StutterRefines σ₁ σ₂) (φ : TemporalFormula S) :
    Satisfies σ₁ φ ↔ Satisfies σ₂ φ := by
  induction φ generalizing σ₁ σ₂ with
  | state P =>
    rcases h with ⟨f, hf, hEq⟩
    simp only [Satisfies, hEq 0, hf.zero]
  | neg φ ih =>
    simp only [Satisfies, ih h]
  | and φ ψ ih1 ih2 =>
    simp only [Satisfies, ih1 h, ih2 h]
  | or φ ψ ih1 ih2 =>
    simp only [Satisfies, ih1 h, ih2 h]
  | always φ ih =>
    rcases h with ⟨f, hf, hEq⟩
    simp only [Satisfies]
    constructor
    · intro h1 n
      rcases hf.surj n with ⟨k, hk⟩
      have hdrop : StutterRefines (σ₁.drop k) (σ₂.drop n) := by
        refine ⟨fun i => f (k + i) - f k, drop_stutterMap hf k, fun i => ?_⟩
        simp only [Behavior.drop, hEq]
        have hle : f k ≤ f (k + i) := hf.mono (Nat.le_add_right k i)
        congr 1; omega
      exact (ih hdrop).1 (h1 k)
    · intro h2 k
      have hdrop : StutterRefines (σ₁.drop k) (σ₂.drop (f k)) := by
        refine ⟨fun i => f (k + i) - f k, drop_stutterMap hf k, fun i => ?_⟩
        simp only [Behavior.drop, hEq]
        have hle : f k ≤ f (k + i) := hf.mono (Nat.le_add_right k i)
        congr 1; omega
      exact (ih hdrop).2 (h2 (f k))
  | eventually φ ih =>
    rcases h with ⟨f, hf, hEq⟩
    simp only [Satisfies]
    constructor
    · intro ⟨k, hk⟩
      have hdrop : StutterRefines (σ₁.drop k) (σ₂.drop (f k)) := by
        refine ⟨fun i => f (k + i) - f k, drop_stutterMap hf k, fun i => ?_⟩
        simp only [Behavior.drop, hEq]
        have hle : f k ≤ f (k + i) := hf.mono (Nat.le_add_right k i)
        congr 1; omega
      exact ⟨f k, (ih hdrop).1 hk⟩
    · intro ⟨n, hn⟩
      rcases hf.surj n with ⟨k, hk⟩
      have hdrop : StutterRefines (σ₁.drop k) (σ₂.drop n) := by
        refine ⟨fun i => f (k + i) - f k, drop_stutterMap hf k, fun i => ?_⟩
        simp only [Behavior.drop, hEq]
        have hle : f k ≤ f (k + i) := hf.mono (Nat.le_add_right k i)
        congr 1; omega
      exact ⟨k, (ih hdrop).2 hn⟩
  | leadsTo φ ψ ih1 ih2 =>
    rcases h with ⟨f, hf, hEq⟩
    simp only [Satisfies]
    constructor
    · intro h1 n hn
      rcases hf.surj n with ⟨k, hk⟩
      have hdrop1 : StutterRefines (σ₁.drop k) (σ₂.drop n) := by
        refine ⟨fun i => f (k + i) - f k, drop_stutterMap hf k, fun i => ?_⟩
        simp only [Behavior.drop, hEq]
        have hle : f k ≤ f (k + i) := hf.mono (Nat.le_add_right k i)
        congr 1; omega
      rcases h1 k ((ih1 hdrop1).2 hn) with ⟨m, hkm, hm⟩
      have hdrop2 : StutterRefines (σ₁.drop m) (σ₂.drop (f m)) := by
        refine ⟨fun i => f (m + i) - f m, drop_stutterMap hf m, fun i => ?_⟩
        simp only [Behavior.drop, hEq]
        have hle : f m ≤ f (m + i) := hf.mono (Nat.le_add_right m i)
        congr 1; omega
      refine ⟨f m, ?_, (ih2 hdrop2).1 hm⟩
      rw [← hk]; exact hf.mono hkm
    · intro h2 k hk
      have hdrop1 : StutterRefines (σ₁.drop k) (σ₂.drop (f k)) := by
        refine ⟨fun i => f (k + i) - f k, drop_stutterMap hf k, fun i => ?_⟩
        simp only [Behavior.drop, hEq]
        have hle : f k ≤ f (k + i) := hf.mono (Nat.le_add_right k i)
        congr 1; omega
      rcases h2 (f k) ((ih1 hdrop1).1 hk) with ⟨n, hfn, hn⟩
      -- Find `m ≥ k` with `f m = n`.
      rcases hf.surj n with ⟨m₀, hm₀⟩
      have hm_ex : ∃ m, m ≥ k ∧ f m = n := by
        by_cases hmk : k ≤ m₀
        · exact ⟨m₀, hmk, hm₀⟩
        · have hle : f m₀ ≤ f k := hf.mono (by omega)
          have heq : f k = n := by omega
          exact ⟨k, Nat.le_refl k, heq⟩
      rcases hm_ex with ⟨m, hkm, hfm⟩
      have hdrop2 : StutterRefines (σ₁.drop m) (σ₂.drop n) := by
        refine ⟨fun i => f (m + i) - f m, drop_stutterMap hf m, fun i => ?_⟩
        simp only [Behavior.drop, hEq]
        have hle : f m ≤ f (m + i) := hf.mono (Nat.le_add_right m i)
        congr 1; omega
      exact ⟨m, hkm, (ih2 hdrop2).2 hn⟩
  | alwaysStep A ψ ih =>
    rcases h with ⟨f, hf, hEq⟩
    simp only [Satisfies]
    constructor
    · intro h1 n
      -- The last index sent to `n`: its step in `σ₁` is `σ₂`'s step from `n`.
      rcases hf.last n with ⟨i, hi, hi1⟩
      have hdrop := stutterRefines_drop hf hEq i
      rw [hi] at hdrop
      rcases h1 i with hstep | hψ
      · left
        rw [hEq i, hEq (i + 1), hi, hi1] at hstep
        exact hstep
      · exact Or.inr ((ih hdrop).1 hψ)
    · intro h2 k
      rcases hf.step k with hs | hs
      · -- `σ₁` stutters here.
        left; right
        rw [hEq k, hEq (k + 1), hs]
      · rcases h2 (f k) with hstep | hψ
        · left
          rw [hEq k, hEq (k + 1), hs]
          exact hstep
        · exact Or.inr ((ih (stutterRefines_drop hf hEq k)).2 hψ)
  | eventuallyStep A ψ ih =>
    rcases h with ⟨f, hf, hEq⟩
    simp only [Satisfies]
    constructor
    · intro ⟨k, ⟨hA, hne⟩, hψ⟩
      rw [hEq k, hEq (k + 1)] at hA hne
      rcases hf.step k with hs | hs
      · rw [hs] at hne; exact False.elim (hne rfl)
      · rw [hs] at hA hne
        exact ⟨f k, ⟨hA, hne⟩, (ih (stutterRefines_drop hf hEq k)).1 hψ⟩
    · intro ⟨n, ⟨hA, hne⟩, hψ⟩
      rcases hf.last n with ⟨i, hi, hi1⟩
      have hdrop := stutterRefines_drop hf hEq i
      rw [hi] at hdrop
      refine ⟨i, ⟨?_, ?_⟩, (ih hdrop).2 hψ⟩
      · rw [hEq i, hEq (i + 1), hi, hi1]; exact hA
      · rw [hEq i, hEq (i + 1), hi, hi1]; exact hne

/-! ## Step predicates and fairness, as formulas

`alwaysStep` and `eventuallyStep` are TLA's `□[A]_v` and `◇⟨A⟩_v` when nothing stands beside
the step predicate, each is the other's negation, and with them weak and strong fairness are
formulas of the logic: Theorem 3.3 covers them as it covers any other. -/

/-- `alwaysStep A ⊥` is `□[A]_v`: every step is an `A` step or a stutter. -/
theorem alwaysStep_false_iff {S : Type} (A : S → S → Prop) (σ : Behavior S) :
    Satisfies σ (.alwaysStep A (.state fun _ => False)) ↔ NextOrStutter A σ := by
  simp only [Satisfies, StepOrStutter, NextOrStutter, or_false]

/-- `eventuallyStep A ⊤` is `◇⟨A⟩_v`: some step is an `A` step that isn't a stutter. -/
theorem eventuallyStep_true_iff {S : Type} (A : S → S → Prop) (σ : Behavior S) :
    Satisfies σ (.eventuallyStep A (.state fun _ => True)) ↔
      ∃ k, NonStutterStep A (σ k) (σ (k + 1)) := by
  simp only [Satisfies, and_true]

/-- `¬□([A]_v ∨ ψ)` is `◇(⟨¬A⟩_v ∧ ¬ψ)`: the engine pushes a negation to the predicates this
way, so a step predicate under a negated `always` counts as one under `eventually`. -/
theorem neg_alwaysStep {S : Type} (A : S → S → Prop) (ψ : TemporalFormula S) (σ : Behavior S) :
    Satisfies σ (.neg (.alwaysStep A ψ)) ↔
      Satisfies σ (.eventuallyStep (fun s s' => ¬ A s s') (.neg ψ)) := by
  simp only [Satisfies, StepOrStutter, NonStutterStep]
  constructor
  · intro h
    rcases Classical.not_forall.mp h with ⟨k, hk⟩
    exact ⟨k, ⟨fun hA => hk (Or.inl (Or.inl hA)), fun hs => hk (Or.inl (Or.inr hs))⟩,
      fun hψ => hk (Or.inr hψ)⟩
  · intro ⟨k, ⟨hA, hs⟩, hψ⟩ h
    rcases h k with (hA' | hs') | hψ'
    · exact hA hA'
    · exact hs hs'
    · exact hψ hψ'

/-- `¬◇(⟨A⟩_v ∧ ψ)` is `□([¬A]_v ∨ ¬ψ)`. -/
theorem neg_eventuallyStep {S : Type} (A : S → S → Prop) (ψ : TemporalFormula S)
    (σ : Behavior S) :
    Satisfies σ (.neg (.eventuallyStep A ψ)) ↔
      Satisfies σ (.alwaysStep (fun s s' => ¬ A s s') (.neg ψ)) := by
  simp only [Satisfies, StepOrStutter, NonStutterStep]
  constructor
  · intro h k
    by_cases hψ : Satisfies (σ.drop k) ψ
    · left
      by_cases hs : σ (k + 1) = σ k
      · exact Or.inr hs
      · exact Or.inl fun hA => h ⟨k, ⟨hA, hs⟩, hψ⟩
    · exact Or.inr hψ
  · intro h ⟨k, ⟨hA, hs⟩, hψ⟩
    rcases h k with (hA' | hs') | hψ'
    · exact hA' hA
    · exact hs hs'
    · exact hψ' hψ

/-- `□◇P` of a state predicate, on the behavior itself. -/
private theorem always_eventually_state_iff {S : Type} (P : S → Prop) (σ : Behavior S) :
    Satisfies σ (.always (.eventually (.state P))) ↔ ∀ k, ∃ m, m ≥ k ∧ P (σ m) := by
  simp only [Satisfies, Behavior.drop, Nat.add_zero]
  constructor
  · intro h k
    rcases h k with ⟨j, hj⟩
    exact ⟨k + j, Nat.le_add_right k j, hj⟩
  · intro h k
    rcases h k with ⟨m, hkm, hm⟩
    exact ⟨m - k, by rw [Nat.add_sub_of_le hkm]; exact hm⟩

/-- `□◇⟨A⟩_v`, on the behavior itself. -/
private theorem always_eventuallyStep_iff {S : Type} (A : S → S → Prop) (σ : Behavior S) :
    Satisfies σ (.always (.eventuallyStep A (.state fun _ => True))) ↔
      ∀ k, ∃ m, m ≥ k ∧ NonStutterStep A (σ m) (σ (m + 1)) := by
  simp only [Satisfies, Behavior.drop, and_true]
  constructor
  · intro h k
    rcases h k with ⟨j, hj⟩
    exact ⟨k + j, Nat.le_add_right k j, by rw [Nat.add_assoc]; exact hj⟩
  · intro h k
    rcases h k with ⟨m, hkm, hm⟩
    refine ⟨m - k, ?_⟩
    rw [← Nat.add_assoc, Nat.add_sub_of_le hkm]
    exact hm

/-- Weak fairness is the formula `□◇¬Enabled(A) ∨ □◇⟨A⟩_v`. -/
theorem weakFair_iff_formula {S : Type} (A : S → S → Prop) (σ : Behavior S) :
    WeakFair A σ ↔
      Satisfies σ (.or (.always (.eventually (.state fun s => ¬ Enabled A s)))
        (.always (.eventuallyStep A (.state fun _ => True)))) := by
  have h1 := always_eventually_state_iff (fun s => ¬ Enabled A s) σ
  have h2 := always_eventuallyStep_iff A σ
  simp only [Satisfies] at h1 h2 ⊢
  unfold WeakFair
  rw [h1, h2]

/-- Strong fairness is the formula `◇□¬Enabled(A) ∨ □◇⟨A⟩_v`. -/
theorem strongFair_iff_formula {S : Type} (A : S → S → Prop) (σ : Behavior S) :
    StrongFair A σ ↔
      Satisfies σ (.or (.eventually (.always (.state fun s => ¬ Enabled A s)))
        (.always (.eventuallyStep A (.state fun _ => True)))) := by
  have h2 := always_eventuallyStep_iff A σ
  simp only [Satisfies] at h2 ⊢
  unfold StrongFair
  rw [h2]
  simp only [Behavior.drop, Nat.add_zero]
  constructor
  · rintro (⟨k, hk⟩ | h)
    · exact Or.inl ⟨k, fun d => hk (k + d) (Nat.le_add_right k d)⟩
    · exact Or.inr h
  · rintro (⟨k, hk⟩ | h)
    · refine Or.inl ⟨k, fun m hkm => ?_⟩
      have := hk (m - k)
      rw [Nat.add_sub_of_le hkm] at this
      exact this
    · exact Or.inr h

theorem stutterRefines_weakFair {S : Type} {A : S → S → Prop} {σ₁ σ₂ : Behavior S}
    (h : StutterRefines σ₁ σ₂) :
    WeakFair A σ₁ ↔ WeakFair A σ₂ := by
  rw [weakFair_iff_formula, weakFair_iff_formula]
  exact stutterRefines_satisfies h _

theorem stutterRefines_strongFair {S : Type} {A : S → S → Prop} {σ₁ σ₂ : Behavior S}
    (h : StutterRefines σ₁ σ₂) :
    StrongFair A σ₁ ↔ StrongFair A σ₂ := by
  rw [strongFair_iff_formula, strongFair_iff_formula]
  exact stutterRefines_satisfies h _

/-- **Theorem 3.3 (Stuttering Invariance):**
Stuttering-equivalent behaviors agree on initial states, `NextOrStutter`, every
stuttering-invariant temporal formula (`□`, `◇`, `⇝`), `WeakFair`, and `StrongFair`. -/
theorem stuttering_invariance {S : Type} {R A : S → S → Prop} {σ₁ σ₂ : Behavior S}
    (heq : StutterEquiv σ₁ σ₂) (φ : TemporalFormula S) :
    (σ₁ 0 = σ₂ 0) ∧
    (NextOrStutter R σ₁ ↔ NextOrStutter R σ₂) ∧
    (Satisfies σ₁ φ ↔ Satisfies σ₂ φ) ∧
    (WeakFair A σ₁ ↔ WeakFair A σ₂) ∧
    (StrongFair A σ₁ ↔ StrongFair A σ₂) := by
  rcases heq with ⟨τ, h1, h2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rcases h1 with ⟨f1, hf1, he1⟩
    rcases h2 with ⟨f2, hf2, he2⟩
    rw [he1 0, he2 0, hf1.zero, hf2.zero]
  · exact (stutterRefines_nextOrStutter h1).trans (stutterRefines_nextOrStutter h2).symm
  · exact (stutterRefines_satisfies h1 φ).trans (stutterRefines_satisfies h2 φ).symm
  · exact (stutterRefines_weakFair h1).trans (stutterRefines_weakFair h2).symm
  · exact (stutterRefines_strongFair h1).trans (stutterRefines_strongFair h2).symm

end TypedTLA
