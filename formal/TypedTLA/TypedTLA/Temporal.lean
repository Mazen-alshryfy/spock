/-!
# Typed TLA: Transition Systems, Temporal Operators, Fairness, and Stuttering Invariance

Formalizes:
- Typed transition systems `TransitionSystem S` (`init`, `next`),
- Infinite behaviors `Behavior S := Nat → S`,
- Complete linear-time temporal operators without `○`: state predicates, boolean
  connectives, `Always` (`□`), `Eventually` (`◇`), `LeadsTo` (`⇝`),
- Action enablement (`Enabled`), weak fairness (`WF`), and strong fairness (`SF`),
- Stuttering equivalence via monotone surjective reindexing (`StutterStep` / `StutterEquiv`),
- **Theorem 3.3 (`stuttering_invariance`):** stuttering-equivalent behaviors agree on
  `NextOrStutter`, every `TemporalFormula`, `WeakFair`, and `StrongFair`.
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

/-- Stuttering-invariant temporal formulas (without next-state operator `○`). -/
inductive TemporalFormula (S : Type) where
  | state (P : S → Prop) : TemporalFormula S
  | neg (φ : TemporalFormula S) : TemporalFormula S
  | and (φ ψ : TemporalFormula S) : TemporalFormula S
  | or (φ ψ : TemporalFormula S) : TemporalFormula S
  | always (φ : TemporalFormula S) : TemporalFormula S
  | eventually (φ : TemporalFormula S) : TemporalFormula S
  | leadsTo (φ ψ : TemporalFormula S) : TemporalFormula S

/-- Temporal satisfaction `σ ⊨ φ`. -/
def Satisfies {S : Type} : Behavior S → TemporalFormula S → Prop
  | σ, .state P => P (σ 0)
  | σ, .neg φ => ¬ Satisfies σ φ
  | σ, .and φ ψ => Satisfies σ φ ∧ Satisfies σ ψ
  | σ, .or φ ψ => Satisfies σ φ ∨ Satisfies σ ψ
  | σ, .always φ => ∀ k, Satisfies (σ.drop k) φ
  | σ, .eventually φ => ∃ k, Satisfies (σ.drop k) φ
  | σ, .leadsTo φ ψ => ∀ k, Satisfies (σ.drop k) φ → ∃ m, m ≥ k ∧ Satisfies (σ.drop m) ψ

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

private theorem stutterRefines_infNonStutter {S : Type} {A : S → S → Prop} {σ₁ σ₂ : Behavior S}
    (h : StutterRefines σ₁ σ₂) :
    (∀ k, ∃ m, m ≥ k ∧ NonStutterStep A (σ₁ m) (σ₁ (m + 1))) ↔
    (∀ k, ∃ m, m ≥ k ∧ NonStutterStep A (σ₂ m) (σ₂ (m + 1))) := by
  rcases h with ⟨f, hf, hEq⟩
  constructor
  · intro h1 k
    rcases hf.surj k with ⟨i₀, hi₀⟩
    rcases h1 i₀ with ⟨m, him, hA, hne⟩
    rw [hEq m, hEq (m + 1)] at hA hne
    rcases hf.step m with hs | hs
    · rw [hs] at hne; exact False.elim (hne rfl)
    · rw [hs] at hA hne
      refine ⟨f m, ?_, hA, hne⟩
      rw [← hi₀]; exact hf.mono him
  · intro h2 k
    rcases h2 (f k) with ⟨n, hfn, hA, hne⟩
    rcases hf.surj (n + 1) with ⟨N, hN⟩
    have hstep : ∃ m, f m = n ∧ f (m + 1) = n + 1 := by
      suffices ∀ j, n + 1 ≤ f j → ∃ m, f m = n ∧ f (m + 1) = n + 1 from this N (Nat.le_of_eq hN.symm)
      intro j
      induction j with
      | zero => rw [hf.zero]; omega
      | succ m ihm =>
        intro hm
        by_cases hprev : n + 1 ≤ f m
        · exact ihm hprev
        · rcases hf.step m with hs | hs
          · omega
          · exact ⟨m, by omega, by omega⟩
    rcases hstep with ⟨m, hm, hm1⟩
    have hmk : k ≤ m := by
      by_cases hlt : m < k
      · have hle : f (m + 1) ≤ f k := hf.mono hlt
        omega
      · omega
    refine ⟨m, hmk, ?_, ?_⟩
    · rw [hEq m, hEq (m + 1), hm, hm1]; exact hA
    · rw [hEq m, hEq (m + 1), hm, hm1]; exact hne

theorem stutterRefines_weakFair {S : Type} {A : S → S → Prop} {σ₁ σ₂ : Behavior S}
    (h : StutterRefines σ₁ σ₂) :
    WeakFair A σ₁ ↔ WeakFair A σ₂ := by
  have h1 := stutterRefines_satisfies h (.always (.eventually (.state (fun s => ¬ Enabled A s))))
  have h2 := stutterRefines_infNonStutter (A := A) h
  unfold WeakFair
  constructor
  · intro hw
    rcases hw with hdis | hact
    · left
      intro k
      have : Satisfies σ₁ (.always (.eventually (.state (fun s => ¬ Enabled A s)))) := by
        intro j; rcases hdis j with ⟨m, hjm, hne⟩; exact ⟨m - j, by simp [Satisfies, Behavior.drop]; rw [Nat.add_sub_of_le hjm]; exact hne⟩
      rcases h1.1 this k with ⟨d, hd⟩
      exact ⟨k + d, Nat.le_add_right k d, hd⟩
    · exact Or.inr (h2.1 hact)
  · intro hw
    rcases hw with hdis | hact
    · left
      intro k
      have : Satisfies σ₂ (.always (.eventually (.state (fun s => ¬ Enabled A s)))) := by
        intro j; rcases hdis j with ⟨m, hjm, hne⟩; exact ⟨m - j, by simp [Satisfies, Behavior.drop]; rw [Nat.add_sub_of_le hjm]; exact hne⟩
      rcases h1.2 this k with ⟨d, hd⟩
      exact ⟨k + d, Nat.le_add_right k d, hd⟩
    · exact Or.inr (h2.2 hact)

theorem stutterRefines_strongFair {S : Type} {A : S → S → Prop} {σ₁ σ₂ : Behavior S}
    (h : StutterRefines σ₁ σ₂) :
    StrongFair A σ₁ ↔ StrongFair A σ₂ := by
  have h1 := stutterRefines_satisfies h (.eventually (.always (.state (fun s => ¬ Enabled A s))))
  have h2 := stutterRefines_infNonStutter (A := A) h
  unfold StrongFair
  constructor
  · intro hs
    rcases hs with hdis | hact
    · left
      have : Satisfies σ₁ (.eventually (.always (.state (fun s => ¬ Enabled A s)))) := by
        rcases hdis with ⟨k, hk⟩
        exact ⟨k, fun d => hk (k + d) (Nat.le_add_right k d)⟩
      rcases h1.1 this with ⟨k, hk⟩
      exact ⟨k, fun m hkm => by have := hk (m - k); simp [Satisfies, Behavior.drop, Nat.add_sub_of_le hkm] at this; exact this⟩
    · exact Or.inr (h2.1 hact)
  · intro hs
    rcases hs with hdis | hact
    · left
      have : Satisfies σ₂ (.eventually (.always (.state (fun s => ¬ Enabled A s)))) := by
        rcases hdis with ⟨k, hk⟩
        exact ⟨k, fun d => hk (k + d) (Nat.le_add_right k d)⟩
      rcases h1.2 this with ⟨k, hk⟩
      exact ⟨k, fun m hkm => by have := hk (m - k); simp [Satisfies, Behavior.drop, Nat.add_sub_of_le hkm] at this; exact this⟩
    · exact Or.inr (h2.2 hact)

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
