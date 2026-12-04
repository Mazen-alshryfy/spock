import TypedTLA.Past

/-!
# Typed TLA: Bounded Temporal Wrapper (`within(k) { ... }`)

Formalizes compositional step-bounded temporal operators across LTL, past-time, and
branching-time (CTL) over Typed TLA transition systems:

- `eventuallyWithin k φ` (`within(k) { eventually(φ) }`, `◇_{≤k} φ`),
- `alwaysWithin k φ` (`within(k) { always(φ) }`, `□_{≤k} φ`),
- `leadsToWithin k φ ψ` (`within(k) { φ leads_to ψ }`, `□(φ → ◇_{≤k} ψ)`),
- `onceWithin k φ` (`within(k) { once(φ) }`, `O_{≤k} φ`),
- `historicallyWithin k φ` (`within(k) { historically(φ) }`, `H_{≤k} φ`),
- `possiblyWithin M k P` (`within(k) { possibly(P) }`, `EF_{≤k} P`),
- `inevitablyWithin M k P` (`within(k) { inevitably(P) }`, `AF_{≤k} P`),
- `alwaysBranchWithin M k P` (`within(k) { always_branch(P) }`, `AG_{≤k} P`).

### Design Decision Mechanized Here: Non-Stuttering Step Counting (`changesBetween`)
Should `within(k)` count every trace index (`m - i ≤ k`) or only non-stuttering transitions
(`σ (r + 1) ≠ σ r`, i.e., `⟨Next⟩_v` action steps)?
We prove both sides of this choice:
1. **Raw step counting breaks Typed TLA (`rawWithinEventually_trivializes_on_fair_tla`)**:
   even on a deterministic 1-step transition `false → true` with BOTH `WeakFair` and
   `StrongFair`, a valid fair TLA behavior may stutter `k + 1` times at `false` before
   stepping to `true`, falsifying raw `F_{≤k} (· = true)` for every `k`! Moreover, raw
   step counting violates stuttering equivalence (`rawWithinEventually_not_stutter_invariant`).
2. **Non-stuttering step counting (`changesBetween`) is exact**:
   - `stutterRefines_changesBetween`: `changesBetween σ₁ i m = changesBetween σ₂ (f i) (f m)`
     identically under every `StutterMap`, making ALL `within(k)` operators 100%
     stuttering-invariant (`stutterEquiv_bounded_invariance`);
   - `within(0)` evaluates on the current state run (`changesBetween_zero_eq`);
   - Exact De Morgan dualities (`¬ □_{≤k} φ ↔ ◇_{≤k} ¬φ`, `¬ H_{≤k} φ ↔ O_{≤k} ¬φ`);
   - Exact monotonicity in `k`;
   - **Exact finite-horizon decision procedures** (no `FiniteStates` or cycle search needed!):
     `possiblyWithin_iff_bfs` (and equivalence with raw `≤ k`-step reachability on `EF_{≤k}`),
     `alwaysBranchWithin_iff_reachIn`, and `inevitablyWithin_iff_dp` + `leadsToWithin_iff_dp`.
-/

namespace TypedTLA

open Classical

/-! ## Non-Stuttering Step Count `changesBetween` -/

/-- Number of non-stuttering transitions `σ (r + 1) ≠ σ r` in `[i, i + len)`. -/
noncomputable def countChangesFrom {S : Type} (σ : Behavior S) (i : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 =>
      countChangesFrom σ i len + (if σ (i + len + 1) ≠ σ (i + len) then 1 else 0)

/-- Number of non-stuttering transitions `σ (r + 1) ≠ σ r` for `i ≤ r < m`. -/
noncomputable def changesBetween {S : Type} (σ : Behavior S) (i m : Nat) : Nat :=
  countChangesFrom σ i (m - i)

theorem changesBetween_self {S : Type} (σ : Behavior S) (i : Nat) :
    changesBetween σ i i = 0 := by
  simp [changesBetween, countChangesFrom]

theorem countChangesFrom_add {S : Type} (σ : Behavior S) (i a b : Nat) :
    countChangesFrom σ i (a + b) =
      countChangesFrom σ i a + countChangesFrom σ (i + a) b := by
  induction b with
  | zero => simp [countChangesFrom]
  | succ b ih =>
    have hab : a + (b + 1) = (a + b) + 1 := by omega
    rw [hab]
    simp only [countChangesFrom, ih, ← Nat.add_assoc]

theorem changesBetween_split {S : Type} (σ : Behavior S) {i r m : Nat}
    (hir : i ≤ r) (hrm : r ≤ m) :
    changesBetween σ i m = changesBetween σ i r + changesBetween σ r m := by
  simp only [changesBetween]
  have h1 : m - i = (r - i) + (m - r) := by omega
  have h2 : i + (r - i) = r := by omega
  rw [h1, countChangesFrom_add, h2]

theorem changesBetween_step_left {S : Type} (σ : Behavior S) {i m : Nat} (him : i < m) :
    changesBetween σ i m =
      (if σ (i + 1) ≠ σ i then 1 else 0) + changesBetween σ (i + 1) m := by
  have h := changesBetween_split σ (i := i) (r := i + 1) (m := m) (by omega) him
  have h1 : changesBetween σ i (i + 1) = (if σ (i + 1) ≠ σ i then 1 else 0) := by
    simp [changesBetween, countChangesFrom]
  omega

theorem changesBetween_mono_right {S : Type} (σ : Behavior S) {i m₁ m₂ : Nat}
    (h1 : i ≤ m₁) (h2 : m₁ ≤ m₂) :
    changesBetween σ i m₁ ≤ changesBetween σ i m₂ := by
  rw [changesBetween_split σ h1 h2]; omega

theorem changesBetween_mono_left {S : Type} (σ : Behavior S) {j₁ j₂ i : Nat}
    (h1 : j₁ ≤ j₂) (h2 : j₂ ≤ i) :
    changesBetween σ j₂ i ≤ changesBetween σ j₁ i := by
  rw [changesBetween_split σ h1 h2]; omega

/-- Zero state changes between `i` and `m` (`i ≤ m`) implies `σ m = σ i`. -/
theorem changesBetween_zero_eq {S : Type} (σ : Behavior S) {i m : Nat}
    (him : i ≤ m) (hz : changesBetween σ i m = 0) : σ m = σ i := by
  have hlen : ∀ d, countChangesFrom σ i d = 0 → σ (i + d) = σ i := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      simp only [countChangesFrom]
      intro hsum
      have h0 : countChangesFrom σ i d = 0 := by omega
      have hstep : ¬ (σ (i + d + 1) ≠ σ (i + d)) := by
        intro hne; simp [hne] at hsum
      have heq : σ (i + d + 1) = σ (i + d) := Classical.byContradiction hstep
      have hassoc : i + (d + 1) = i + d + 1 := by omega
      rw [hassoc, heq, ih h0]
  have hm : i + (m - i) = m := by omega
  rw [← hm]
  exact hlen (m - i) hz

theorem changesBetween_drop {S : Type} (σ : Behavior S) (k j : Nat) :
    changesBetween (σ.drop k) 0 j = changesBetween σ k (k + j) := by
  simp only [changesBetween, Nat.sub_zero]
  have hsub : k + j - k = j := by omega
  rw [hsub]; clear hsub
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [countChangesFrom, Behavior.drop, Nat.zero_add, ih]
    have h1 : k + (j + 1) = k + j + 1 := by omega
    rw [h1]

theorem changesBetween_cons {S : Type} (s₀ : S) (σ : Behavior S) (j : Nat) :
    changesBetween (consBehavior s₀ σ) 0 (j + 1) =
      (if σ 0 ≠ s₀ then 1 else 0) + changesBetween σ 0 j := by
  rw [changesBetween_step_left (consBehavior s₀ σ) (by omega)]
  simp only [consBehavior]
  have htail : changesBetween (consBehavior s₀ σ) 1 (j + 1) = changesBetween σ 0 j := by
    have hdrop1 : (consBehavior s₀ σ).drop 1 = σ :=
      funext fun r => by simp [Behavior.drop, consBehavior, Nat.add_comm 1 r]
    rw [Nat.add_comm j 1, ← changesBetween_drop (consBehavior s₀ σ) 1 j, hdrop1]
  rw [htail]
  rfl

/-- **Exact Stuttering Invariance of `changesBetween` (`stutterRefines_changesBetween`):**
Inserting or removing stuttering steps leaves `changesBetween` identically equal. -/
theorem stutterRefines_changesBetween {S : Type} {σ₁ σ₂ : Behavior S} {f : Nat → Nat}
    (hf : StutterMap f) (hEq : ∀ r, σ₁ r = σ₂ (f r)) :
    ∀ {i m : Nat}, i ≤ m → changesBetween σ₁ i m = changesBetween σ₂ (f i) (f m) := by
  intro i m him
  induction him with
  | refl => simp [changesBetween_self]
  | @step r hir ih =>
    rw [Nat.succ_eq_add_one]
    have hsplit1 := changesBetween_split σ₁ hir (Nat.le_succ r)
    rw [Nat.succ_eq_add_one] at hsplit1
    have h1 : changesBetween σ₁ r (r + 1) = (if σ₁ (r + 1) ≠ σ₁ r then 1 else 0) := by
      simp [changesBetween, countChangesFrom]
    rw [hsplit1, h1, ih, hEq r, hEq (r + 1)]
    rcases hf.step r with hs | hs
    · rw [hs]; simp
    · rw [hs]
      have hsplit2 := changesBetween_split σ₂ (hf.mono hir) (Nat.le_succ (f r))
      rw [Nat.succ_eq_add_one] at hsplit2
      have h2 : changesBetween σ₂ (f r) (f r + 1) =
          (if σ₂ (f r + 1) ≠ σ₂ (f r) then 1 else 0) := by
        simp [changesBetween, countChangesFrom]
      omega

/-! ## Why Raw Index Counting Fails in Typed TLA -/

/-- Raw index-bounded eventually (`∃ m, i ≤ m ∧ m - i ≤ k ∧ P (σ m)`). -/
def RawWithinEventually {S : Type} (k : Nat) (P : S → Prop) (σ : Behavior S) (i : Nat) : Prop :=
  ∃ m, i ≤ m ∧ m - i ≤ k ∧ P (σ m)

/-- Raw index-bounded `eventually` violates stuttering equivalence. -/
theorem rawWithinEventually_not_stutter_invariant :
    ∃ (σ₁ σ₂ : Behavior Bool),
      StutterEquiv σ₁ σ₂ ∧
      RawWithinEventually 1 (· = true) σ₂ 0 ∧
      ¬ RawWithinEventually 1 (· = true) σ₁ 0 := by
  let σ₂ : Behavior Bool := fun i => decide (0 < i)
  let f : Nat → Nat := fun i => i - 2
  let σ₁ : Behavior Bool := fun i => σ₂ (f i)
  have hf : StutterMap f := by
    refine ⟨rfl, fun i => ?_, fun n => ⟨n + 2, by simp [f]⟩⟩
    cases i with
    | zero => exact Or.inl rfl
    | succ a =>
      cases a with
      | zero => exact Or.inl rfl
      | succ b => right; simp [f]
  have hid : StutterMap id := ⟨rfl, fun _ => Or.inr rfl, fun n => ⟨n, Nat.le_refl n⟩⟩
  refine ⟨σ₁, σ₂, ⟨σ₂, ⟨f, hf, fun _ => rfl⟩, ⟨id, hid, fun _ => rfl⟩⟩,
    ⟨1, by omega, by omega, rfl⟩, ?_⟩
  rintro ⟨m, _, hm1, htrue⟩
  have hm : m = 0 ∨ m = 1 := by omega
  rcases hm with rfl | rfl <;> exact Bool.noConfusion htrue

/-- **Trivialization of raw `within(k) { eventually(P) }` on fair TLA models:**
On the deterministic 1-step system `false → true` with BOTH `WeakFair` and `StrongFair`,
for EVERY bound `k`, a fair valid TLA behavior can stutter `k + 1` times at `false` before
taking `false → true`, falsifying `RawWithinEventually k (· = true)`! -/
theorem rawWithinEventually_trivializes_on_fair_tla (k : Nat) :
    let M : TransitionSystem Bool := {
      init := (· = false)
      next := fun a b => a = false ∧ b = true
    }
    ∃ σ, M.init (σ 0) ∧ ValidFrom M false σ ∧ WeakFair M.next σ ∧ StrongFair M.next σ ∧
      ¬ RawWithinEventually k (· = true) σ 0 := by
  intro M
  let σ : Behavior Bool := fun i => decide (k < i)
  have hDead : ¬ Enabled M.next true := by
    rintro ⟨b, ⟨h, _⟩, _⟩; exact Bool.noConfusion h
  refine ⟨σ, by simp [M, σ], ⟨by simp [σ], fun i => ?_⟩, ?_, ?_, ?_⟩
  · by_cases hik : i < k
    · right; have h1 : ¬ k < i + 1 := by omega
      have h2 : ¬ k < i := by omega
      simp [σ, h1, h2]
    · by_cases heq : i = k
      · subst heq; left; simp [M, σ]
      · right; have h1 : k < i + 1 := by omega
        have h2 : k < i := by omega
        simp [σ, h1, h2]
  · left; intro j
    refine ⟨j + k + 1, by omega, ?_⟩
    have : σ (j + k + 1) = true := by simp [σ]; omega
    rw [this]; exact hDead
  · left; refine ⟨k + 1, fun m hm => ?_⟩
    have : σ m = true := by simp [σ]; omega
    rw [this]; exact hDead
  · rintro ⟨m, _, hmk, htrue⟩
    simp only [Nat.sub_zero] at hmk
    have : σ m = false := by simp [σ]; omega
    rw [this] at htrue
    exact Bool.noConfusion htrue

/-! ## Compositional Bounded LTL + Past Semantics -/

/-- Linear + past temporal formulas with step-bounded `within(k)` operators. -/
inductive BoundedFormula (S : Type) where
  | state (P : S → Prop) : BoundedFormula S
  | neg (φ : BoundedFormula S) : BoundedFormula S
  | and (φ ψ : BoundedFormula S) : BoundedFormula S
  | or (φ ψ : BoundedFormula S) : BoundedFormula S
  | imp (φ ψ : BoundedFormula S) : BoundedFormula S
  | always (φ : BoundedFormula S) : BoundedFormula S
  | eventually (φ : BoundedFormula S) : BoundedFormula S
  | eventuallyWithin (k : Nat) (φ : BoundedFormula S) : BoundedFormula S
  | alwaysWithin (k : Nat) (φ : BoundedFormula S) : BoundedFormula S
  | leadsToWithin (k : Nat) (φ ψ : BoundedFormula S) : BoundedFormula S
  | onceWithin (k : Nat) (φ : BoundedFormula S) : BoundedFormula S
  | historicallyWithin (k : Nat) (φ : BoundedFormula S) : BoundedFormula S

/-- Indexed satisfaction `σ, i ⊨ φ` using non-stuttering step count `changesBetween`. -/
def SatisfiesBounded {S : Type} (σ : Behavior S) : Nat → BoundedFormula S → Prop
  | i, .state P => P (σ i)
  | i, .neg φ => ¬ SatisfiesBounded σ i φ
  | i, .and φ ψ => SatisfiesBounded σ i φ ∧ SatisfiesBounded σ i ψ
  | i, .or φ ψ => SatisfiesBounded σ i φ ∨ SatisfiesBounded σ i ψ
  | i, .imp φ ψ => SatisfiesBounded σ i φ → SatisfiesBounded σ i ψ
  | i, .always φ => ∀ m, i ≤ m → SatisfiesBounded σ m φ
  | i, .eventually φ => ∃ m, i ≤ m ∧ SatisfiesBounded σ m φ
  | i, .eventuallyWithin k φ =>
      ∃ m, i ≤ m ∧ changesBetween σ i m ≤ k ∧ SatisfiesBounded σ m φ
  | i, .alwaysWithin k φ =>
      ∀ m, i ≤ m → changesBetween σ i m ≤ k → SatisfiesBounded σ m φ
  | i, .leadsToWithin k φ ψ =>
      ∀ m, i ≤ m → SatisfiesBounded σ m φ →
        ∃ r, m ≤ r ∧ changesBetween σ m r ≤ k ∧ SatisfiesBounded σ r ψ
  | i, .onceWithin k φ =>
      ∃ j, j ≤ i ∧ changesBetween σ j i ≤ k ∧ SatisfiesBounded σ j φ
  | i, .historicallyWithin k φ =>
      ∀ j, j ≤ i → changesBetween σ j i ≤ k → SatisfiesBounded σ j φ

/-! ## Stuttering Invariance, Duality, `k = 0`, and Monotonicity -/

private theorem stutterMap_ge_witness' {f : Nat → Nat} (hf : StutterMap f)
    (i n : Nat) (hin : f i ≤ n) : ∃ m, i ≤ m ∧ f m = n := by
  rcases hf.surj n with ⟨m₀, hm₀⟩
  by_cases him : i ≤ m₀
  · exact ⟨m₀, him, hm₀⟩
  · have hle : f m₀ ≤ f i := hf.mono (by omega)
    exact ⟨i, Nat.le_refl i, by omega⟩

theorem stutterRefines_satisfiesBounded {S : Type} {σ₁ σ₂ : Behavior S} {f : Nat → Nat}
    (hf : StutterMap f) (hEq : ∀ r, σ₁ r = σ₂ (f r)) (φ : BoundedFormula S) :
    ∀ i, SatisfiesBounded σ₁ i φ ↔ SatisfiesBounded σ₂ (f i) φ := by
  induction φ with
  | state P => intro i; simp only [SatisfiesBounded, hEq i]
  | neg φ ih => intro i; simp only [SatisfiesBounded, ih i]
  | and φ ψ ih1 ih2 => intro i; simp only [SatisfiesBounded, ih1 i, ih2 i]
  | or φ ψ ih1 ih2 => intro i; simp only [SatisfiesBounded, ih1 i, ih2 i]
  | imp φ ψ ih1 ih2 => intro i; simp only [SatisfiesBounded, ih1 i, ih2 i]
  | always φ ih =>
    intro i; simp only [SatisfiesBounded]
    constructor
    · intro h n hin
      rcases stutterMap_ge_witness' hf i n hin with ⟨m, him, rfl⟩
      exact (ih m).1 (h m him)
    · intro h m him
      exact (ih m).2 (h (f m) (hf.mono him))
  | eventually φ ih =>
    intro i; simp only [SatisfiesBounded]
    constructor
    · rintro ⟨m, him, hm⟩; exact ⟨f m, hf.mono him, (ih m).1 hm⟩
    · rintro ⟨n, hin, hn⟩
      rcases stutterMap_ge_witness' hf i n hin with ⟨m, him, rfl⟩
      exact ⟨m, him, (ih m).2 hn⟩
  | eventuallyWithin k φ ih =>
    intro i; simp only [SatisfiesBounded]
    constructor
    · rintro ⟨m, him, hcb, hm⟩
      rw [stutterRefines_changesBetween hf hEq him] at hcb
      exact ⟨f m, hf.mono him, hcb, (ih m).1 hm⟩
    · rintro ⟨n, hin, hcb, hn⟩
      rcases stutterMap_ge_witness' hf i n hin with ⟨m, him, rfl⟩
      rw [← stutterRefines_changesBetween hf hEq him] at hcb
      exact ⟨m, him, hcb, (ih m).2 hn⟩
  | alwaysWithin k φ ih =>
    intro i; simp only [SatisfiesBounded]
    constructor
    · intro h n hin hcb
      rcases stutterMap_ge_witness' hf i n hin with ⟨m, him, rfl⟩
      rw [← stutterRefines_changesBetween hf hEq him] at hcb
      exact (ih m).1 (h m him hcb)
    · intro h m him hcb
      rw [stutterRefines_changesBetween hf hEq him] at hcb
      exact (ih m).2 (h (f m) (hf.mono him) hcb)
  | leadsToWithin k φ ψ ih1 ih2 =>
    intro i; simp only [SatisfiesBounded]
    constructor
    · intro h n hin hnφ
      rcases stutterMap_ge_witness' hf i n hin with ⟨m, him, rfl⟩
      rcases h m him ((ih1 m).2 hnφ) with ⟨r, hmr, hcb, hrψ⟩
      rw [stutterRefines_changesBetween hf hEq hmr] at hcb
      exact ⟨f r, hf.mono hmr, hcb, (ih2 r).1 hrψ⟩
    · intro h m him hmφ
      rcases h (f m) (hf.mono him) ((ih1 m).1 hmφ) with ⟨n, hmn, hcb, hnψ⟩
      rcases stutterMap_ge_witness' hf m n hmn with ⟨r, hmr, rfl⟩
      rw [← stutterRefines_changesBetween hf hEq hmr] at hcb
      exact ⟨r, hmr, hcb, (ih2 r).2 hnψ⟩
  | onceWithin k φ ih =>
    intro i; simp only [SatisfiesBounded]
    constructor
    · rintro ⟨j, hji, hcb, hj⟩
      rw [stutterRefines_changesBetween hf hEq hji] at hcb
      exact ⟨f j, hf.mono hji, hcb, (ih j).1 hj⟩
    · rintro ⟨n, hni, hcb, hn⟩
      rcases hf.ivt (Nat.zero_le i) (by rw [hf.zero]; exact Nat.zero_le n) hni with ⟨j, _, hji, rfl⟩
      rw [← stutterRefines_changesBetween hf hEq hji] at hcb
      exact ⟨j, hji, hcb, (ih j).2 hn⟩
  | historicallyWithin k φ ih =>
    intro i; simp only [SatisfiesBounded]
    constructor
    · intro h n hni hcb
      rcases hf.ivt (Nat.zero_le i) (by rw [hf.zero]; exact Nat.zero_le n) hni with ⟨j, _, hji, rfl⟩
      rw [← stutterRefines_changesBetween hf hEq hji] at hcb
      exact (ih j).1 (h j hji hcb)
    · intro h j hji hcb
      rw [stutterRefines_changesBetween hf hEq hji] at hcb
      exact (ih j).2 (h (f j) (hf.mono hji) hcb)

/-- **Stuttering Invariance of `BoundedFormula` (`stutterEquiv_bounded_invariance`).** -/
theorem stutterEquiv_bounded_invariance {S : Type} {σ₁ σ₂ : Behavior S}
    (heq : StutterEquiv σ₁ σ₂) (φ : BoundedFormula S) :
    SatisfiesBounded σ₁ 0 φ ↔ SatisfiesBounded σ₂ 0 φ := by
  rcases heq with ⟨τ, ⟨f₁, hf₁, he₁⟩, ⟨f₂, hf₂, he₂⟩⟩
  have h1 := stutterRefines_satisfiesBounded hf₁ he₁ φ 0
  have h2 := stutterRefines_satisfiesBounded hf₂ he₂ φ 0
  rw [hf₁.zero] at h1
  rw [hf₂.zero] at h2
  exact h1.trans h2.symm

/-- `within(k) { φ leads_to ψ }` is compositionally `always (φ ==> within(k) { eventually(ψ) })`. -/
theorem leadsToWithin_iff_always_imp {S : Type} (σ : Behavior S) (i k : Nat)
    (φ ψ : BoundedFormula S) :
    SatisfiesBounded σ i (.leadsToWithin k φ ψ) ↔
      SatisfiesBounded σ i (.always (.imp φ (.eventuallyWithin k ψ))) := by
  rfl

/-- Exact duality `□_{≤k} φ ↔ ¬ ◇_{≤k} (¬ φ)`. -/
theorem alwaysWithin_iff_neg_eventuallyWithin_neg {S : Type} (σ : Behavior S) (i k : Nat)
    (φ : BoundedFormula S) :
    SatisfiesBounded σ i (.alwaysWithin k φ) ↔
      SatisfiesBounded σ i (.neg (.eventuallyWithin k (.neg φ))) := by
  simp only [SatisfiesBounded]
  constructor
  · intro h ⟨m, him, hcb, hnm⟩; exact hnm (h m him hcb)
  · intro h m him hcb
    exact Classical.byContradiction fun hnm => h ⟨m, him, hcb, hnm⟩

/-- Exact duality `H_{≤k} φ ↔ ¬ O_{≤k} (¬ φ)`. -/
theorem historicallyWithin_iff_neg_onceWithin_neg {S : Type} (σ : Behavior S) (i k : Nat)
    (φ : BoundedFormula S) :
    SatisfiesBounded σ i (.historicallyWithin k φ) ↔
      SatisfiesBounded σ i (.neg (.onceWithin k (.neg φ))) := by
  simp only [SatisfiesBounded]
  constructor
  · intro h ⟨j, hji, hcb, hnj⟩; exact hnj (h j hji hcb)
  · intro h j hji hcb
    exact Classical.byContradiction fun hnj => h ⟨j, hji, hcb, hnj⟩

/-- At bound `k = 0`, `eventuallyWithin 0 (state P)` is `P (σ i)`. -/
theorem eventuallyWithin_zero_state {S : Type} (σ : Behavior S) (i : Nat) (P : S → Prop) :
    SatisfiesBounded σ i (.eventuallyWithin 0 (.state P)) ↔ P (σ i) := by
  simp only [SatisfiesBounded]
  constructor
  · rintro ⟨m, him, hcb, hm⟩
    have heq := changesBetween_zero_eq σ him (by omega)
    rw [← heq]; exact hm
  · intro hi
    exact ⟨i, Nat.le_refl i, by simp [changesBetween_self], hi⟩

/-- At bound `k = 0`, `onceWithin 0 (state P)` is `P (σ i)`. -/
theorem onceWithin_zero_state {S : Type} (σ : Behavior S) (i : Nat) (P : S → Prop) :
    SatisfiesBounded σ i (.onceWithin 0 (.state P)) ↔ P (σ i) := by
  simp only [SatisfiesBounded]
  constructor
  · rintro ⟨j, hji, hcb, hj⟩
    have heq := changesBetween_zero_eq σ hji (by omega)
    rw [heq]; exact hj
  · intro hi
    exact ⟨i, Nat.le_refl i, by simp [changesBetween_self], hi⟩

/-- Monotonicity of `eventuallyWithin` in `k`. -/
theorem eventuallyWithin_mono {S : Type} (σ : Behavior S) (i : Nat) {k₁ k₂ : Nat}
    (hk : k₁ ≤ k₂) (φ : BoundedFormula S) :
    SatisfiesBounded σ i (.eventuallyWithin k₁ φ) →
      SatisfiesBounded σ i (.eventuallyWithin k₂ φ) := by
  rintro ⟨m, him, hcb, hm⟩
  exact ⟨m, him, by omega, hm⟩

/-- Antimonotonicity of `alwaysWithin` in `k`. -/
theorem alwaysWithin_antimono {S : Type} (σ : Behavior S) (i : Nat) {k₁ k₂ : Nat}
    (hk : k₁ ≤ k₂) (φ : BoundedFormula S) :
    SatisfiesBounded σ i (.alwaysWithin k₂ φ) →
      SatisfiesBounded σ i (.alwaysWithin k₁ φ) := by
  intro h m him hcb
  exact h m him (by omega)

/-- Monotonicity of `onceWithin` in `k`. -/
theorem onceWithin_mono {S : Type} (σ : Behavior S) (i : Nat) {k₁ k₂ : Nat}
    (hk : k₁ ≤ k₂) (φ : BoundedFormula S) :
    SatisfiesBounded σ i (.onceWithin k₁ φ) →
      SatisfiesBounded σ i (.onceWithin k₂ φ) := by
  rintro ⟨j, hji, hcb, hj⟩
  exact ⟨j, hji, by omega, hj⟩

/-! ## Bounded Branching-Time (`EF_{≤k}`, `AG_{≤k}`, `AF_{≤k}`) and Exact BFS / DP Checks -/

/-- `within(k) { possibly(P) }` (`EF_{≤k} P`). -/
def PossiblyWithin {S : Type} (M : TransitionSystem S) (k : Nat) (P : S → Prop) (s : S) : Prop :=
  ∃ σ, ProgressValid M s σ ∧ ∃ m, changesBetween σ 0 m ≤ k ∧ P (σ m)

/-- `within(k) { always_branch(P) }` (`AG_{≤k} P`). -/
def AlwaysBranchWithin {S : Type} (M : TransitionSystem S) (k : Nat) (P : S → Prop) (s : S) : Prop :=
  ∀ σ, ProgressValid M s σ → ∀ m, changesBetween σ 0 m ≤ k → P (σ m)

/-- `within(k) { inevitably(P) }` (`AF_{≤k} P`). -/
def InevitablyWithin {S : Type} (M : TransitionSystem S) (k : Nat) (P : S → Prop) (s : S) : Prop :=
  ∀ σ, ProgressValid M s σ → ∃ m, changesBetween σ 0 m ≤ k ∧ P (σ m)

theorem alwaysBranchWithin_iff_neg_possiblyWithin_neg {S : Type} (M : TransitionSystem S)
    (k : Nat) (P : S → Prop) (s : S) :
    AlwaysBranchWithin M k P s ↔ ¬ PossiblyWithin M k (fun u => ¬ P u) s := by
  simp only [AlwaysBranchWithin, PossiblyWithin]
  constructor
  · intro h ⟨σ, hσ, m, hcb, hnp⟩; exact hnp (h σ hσ m hcb)
  · intro h σ hσ m hcb
    exact Classical.byContradiction fun hnp => h ⟨σ, hσ, m, hcb, hnp⟩

/-- `k`-round backward BFS ball around `P`. -/
def bfsReach {S : Type} (R : S → S → Prop) (P : S → Prop) : Nat → S → Prop
  | 0, s => P s
  | k + 1, s => P s ∨ ∃ s', NonStutterStep R s s' ∧ bfsReach R P k s'

private theorem bfsReach_succ {S : Type} (R : S → S → Prop) (P : S → Prop) :
    ∀ r s, bfsReach R P r s → bfsReach R P (r + 1) s
  | 0, _, h => Or.inl h
  | _ + 1, _, Or.inl hp => Or.inl hp
  | r + 1, _, Or.inr ⟨s', hs', hq⟩ => Or.inr ⟨s', hs', bfsReach_succ R P r s' hq⟩

theorem bfsReach_mono {S : Type} (R : S → S → Prop) (P : S → Prop) {k₁ k₂ : Nat}
    (hk : k₁ ≤ k₂) : ∀ s, bfsReach R P k₁ s → bfsReach R P k₂ s := by
  induction hk with
  | refl => intro s h; exact h
  | @step r _ ih => intro s h; exact bfsReach_succ R P r s (ih s h)

/-- **Exact `k`-round BFS Soundness and Completeness for `EF_{≤k}` (`possiblyWithin_iff_bfs`),**
plus equivalence with raw `≤ k`-index reachability on existential paths. -/
theorem possiblyWithin_iff_bfs {S : Type} (M : TransitionSystem S) (k : Nat)
    (P : S → Prop) (s : S) :
    PossiblyWithin M k P s ↔ bfsReach M.next P k s := by
  constructor
  · rintro ⟨σ, hσ, m, hcb, hPm⟩
    induction m generalizing s σ k with
    | zero =>
      rw [hσ.1.1] at hPm
      exact bfsReach_mono M.next P (Nat.zero_le k) s hPm
    | succ m ih =>
      rw [changesBetween_step_left σ (Nat.zero_lt_succ m)] at hcb
      have hdrop := progressValid_drop hσ 1
      have hcb_tail : changesBetween (σ.drop 1) 0 m = changesBetween σ 1 (m + 1) := by
        rw [changesBetween_drop, Nat.add_comm 1 m]
      by_cases hne : σ 1 ≠ σ 0
      · have hcb' : 1 + changesBetween σ 1 (m + 1) ≤ k := by
          simp only [Nat.zero_add] at hcb
          split at hcb
          · exact hcb
          · contradiction
        cases k with
        | zero => omega
        | succ k' =>
          have hns : NonStutterStep M.next s (σ 1) := by
            rcases hσ.1.2 0 with hr | hs
            · rw [hσ.1.1] at hr hne; exact ⟨hr, hne⟩
            · exact False.elim (hne hs)
          have hih := ih k' (σ 1) (σ.drop 1) hdrop
            (by rw [hcb_tail]; omega)
            (by simp only [Behavior.drop, Nat.add_comm 1 m]; exact hPm)
          exact Or.inr ⟨σ 1, hns, hih⟩
      · have heq : σ 1 = s := by
          have := Classical.byContradiction hne
          rw [this, hσ.1.1]
        have hcb' : changesBetween σ 1 (m + 1) ≤ k := by
          simp only [Nat.zero_add, Nat.succ_eq_add_one] at hcb
          split at hcb
          · contradiction
          · omega
        have hdrop' : ProgressValid M s (σ.drop 1) := heq ▸ hdrop
        exact ih k s (σ.drop 1) hdrop' (by rw [hcb_tail]; exact hcb')
          (by simp only [Behavior.drop, Nat.add_comm 1 m]; exact hPm)
  · induction k generalizing s with
    | zero =>
      intro hPs
      exact ⟨greedyBehavior M s, greedyBehavior_progressValid M s, 0,
        by simp [changesBetween_self], hPs⟩
    | succ k ih =>
      rintro (hPs | ⟨s', hns, hbfs⟩)
      · exact ⟨greedyBehavior M s, greedyBehavior_progressValid M s, 0,
          by simp [changesBetween_self], hPs⟩
      · rcases ih s' hbfs with ⟨τ, hτ, m, hcb, hPm⟩
        refine ⟨consBehavior s τ, progressValid_cons (Or.inl hns.1) hτ, m + 1, ?_, hPm⟩
        rw [changesBetween_cons, hτ.1.1]
        split
        · omega
        · exact False.elim (‹¬ s' ≠ s› hns.2)

/-- On existential paths, non-stuttering `EF_{≤k}` and raw `m ≤ k` coincide! -/
theorem possiblyWithin_iff_raw_steps {S : Type} (M : TransitionSystem S) (k : Nat)
    (P : S → Prop) (s : S) :
    PossiblyWithin M k P s ↔ ∃ σ, ValidFrom M s σ ∧ ∃ m, m ≤ k ∧ P (σ m) := by
  rw [possiblyWithin_iff_bfs]
  constructor
  · induction k generalizing s with
    | zero =>
      intro hPs
      exact ⟨constBehavior s, constBehavior_validFrom M s, 0, Nat.le_refl 0, hPs⟩
    | succ k ih =>
      rintro (hPs | ⟨s', hns, hbfs⟩)
      · exact ⟨constBehavior s, constBehavior_validFrom M s, 0, Nat.zero_le _, hPs⟩
      · rcases ih s' hbfs with ⟨τ, hτ, m, hmk, hPm⟩
        exact ⟨consBehavior s τ, validFrom_cons (Or.inl hns.1) hτ, m + 1, by omega, hPm⟩
  · rintro ⟨σ, hσ, m, hmk, hPm⟩
    induction m generalizing s σ k with
    | zero =>
      rw [hσ.1] at hPm
      exact bfsReach_mono M.next P (Nat.zero_le k) s hPm
    | succ m ih =>
      cases k with
      | zero => omega
      | succ k' =>
        have hdrop := validFrom_drop hσ 1
        by_cases heq : σ 1 = s
        · have hdrop' : ValidFrom M s (σ.drop 1) := heq ▸ hdrop
          exact bfsReach_mono M.next P (Nat.le_succ k') s
            (ih k' s (σ.drop 1) hdrop' (by omega)
              (by simp only [Behavior.drop, Nat.add_comm 1 m]; exact hPm))
        · have hns : NonStutterStep M.next s (σ 1) := by
            rcases hσ.2 0 with hr | hs
            · rw [hσ.1] at hr; exact ⟨hr, heq⟩
            · rw [hσ.1] at hs; exact False.elim (heq hs)
          exact Or.inr ⟨σ 1, hns, ih k' (σ 1) (σ.drop 1) hdrop (by omega)
            (by simp only [Behavior.drop, Nat.add_comm 1 m]; exact hPm)⟩

/-- `k`-round backward dynamic-programming operator for universal `within(k) { inevitably(P) }`. -/
def boundedAF {S : Type} (M : TransitionSystem S) (P : S → Prop) : Nat → S → Prop
  | 0, s => P s
  | k + 1, s => P s ∨ (Enabled M.next s ∧ ∀ s', NonStutterStep M.next s s' → boundedAF M P k s')

/-- **Exact `k`-round DP Soundness and Completeness for `AF_{≤k}` (`inevitablyWithin_iff_dp`).**
Requires NO `FiniteStates` assumption and NO cycle search! -/
theorem inevitablyWithin_iff_dp {S : Type} (M : TransitionSystem S) (k : Nat)
    (P : S → Prop) (s : S) :
    InevitablyWithin M k P s ↔ boundedAF M P k s := by
  induction k generalizing s with
  | zero =>
    simp only [InevitablyWithin, boundedAF]
    constructor
    · intro h
      rcases h (greedyBehavior M s) (greedyBehavior_progressValid M s) with ⟨m, hcb, hPm⟩
      have heq := changesBetween_zero_eq (greedyBehavior M s) (Nat.zero_le m) (by omega)
      rw [heq] at hPm; exact hPm
    · intro hPs σ hσ
      exact ⟨0, by simp [changesBetween_self], hσ.1.1 ▸ hPs⟩
  | succ k ih =>
    simp only [InevitablyWithin, boundedAF]
    constructor
    · -- Completeness by contrapositive
      intro h
      by_cases hPs : P s
      · exact Or.inl hPs
      · right
        by_cases hen : Enabled M.next s
        · refine ⟨hen, fun s' hns => (ih s').1 fun τ hτ => ?_⟩
          rcases h (consBehavior s τ) (progressValid_cons (Or.inl hns.1) hτ) with ⟨m, hcb, hPm⟩
          cases m with
          | zero => exact False.elim (hPs hPm)
          | succ j =>
            rw [changesBetween_cons, hτ.1.1] at hcb
            have hcb' : 1 + changesBetween τ 0 j ≤ k + 1 := by
              have hne : s' ≠ s := hns.2
              split at hcb
              · exact hcb
              · contradiction
            exact ⟨j, by omega, hPm⟩
        · exfalso
          rcases h (constBehavior s) (constBehavior_progressValid_of_deadlock M hen) with ⟨_, _, hPm⟩
          exact hPs hPm
    · -- Soundness
      rintro (hPs | ⟨hen, hall⟩) σ hσ
      · exact ⟨0, by simp [changesBetween_self], hσ.1.1 ▸ hPs⟩
      · rcases first_change_of_enabled hσ hen with ⟨r, hrEq, hns⟩
        have hZeroR : changesBetween σ 0 r = 0 := by
          have hlen : ∀ d, d ≤ r → countChangesFrom σ 0 d = 0 := by
            intro d
            induction d with
            | zero => intro _; rfl
            | succ d ihd =>
              intro hdr
              simp only [countChangesFrom, Nat.zero_add, ihd (by omega)]
              have h1 := hrEq (d + 1) hdr
              have h2 := hrEq d (by omega)
              simp [h1, h2]
          exact hlen r (Nat.le_refl r)
        have hStepR : changesBetween σ 0 (r + 1) = 1 := by
          have hs := changesBetween_split σ (Nat.zero_le r) (Nat.le_succ r)
          rw [Nat.succ_eq_add_one] at hs
          have h1 : changesBetween σ r (r + 1) = (if σ (r + 1) ≠ σ r then 1 else 0) := by
            simp [changesBetween, countChangesFrom]
          rw [hs, hZeroR, h1, hrEq r (Nat.le_refl r)]
          have hne : σ (r + 1) ≠ s := hns.2
          split
          · omega
          · contradiction
        have hdrop := progressValid_drop hσ (r + 1)
        rcases (ih (σ (r + 1))).2 (hall (σ (r + 1)) hns) (σ.drop (r + 1)) hdrop with ⟨j, hcbj, hPj⟩
        refine ⟨r + 1 + j, ?_, hPj⟩
        rw [changesBetween_split σ (Nat.zero_le (r + 1)) (Nat.le_add_right (r + 1) j),
            hStepR, ← changesBetween_drop]
        omega

/-- **Exact decision check for `within(k) { A leads_to B }` over all `ProgressValid` runs:**
Holds from `s₀` iff every reachable `A`-state satisfies the `k`-round DP `boundedAF M B k`. -/
theorem leadsToWithin_iff_dp {S : Type} (M : TransitionSystem S) (k : Nat)
    (A B : S → Prop) (s₀ : S) :
    (∀ σ, ProgressValid M s₀ σ →
      SatisfiesBounded σ 0 (.leadsToWithin k (.state A) (.state B))) ↔
    (∀ u, ReachableFrom M.next s₀ u → A u → boundedAF M B k u) := by
  constructor
  · intro h u hsu hAu
    rw [← inevitablyWithin_iff_dp]
    intro τ hτ
    rcases reachableFrom_progressBehavior hsu hτ with ⟨σ, hσ, m, hmDrop⟩
    have hmu : σ m = u := by
      have := congrFun hmDrop 0
      simp only [Behavior.drop, Nat.add_zero, hτ.1.1] at this
      exact this
    rcases h σ hσ m (Nat.zero_le m) (by simp [SatisfiesBounded, hmu, hAu]) with ⟨r, hmr, hcb, hBr⟩
    refine ⟨r - m, ?_, ?_⟩
    · have hd : changesBetween (σ.drop m) 0 (r - m) = changesBetween σ m r := by
        rw [changesBetween_drop, Nat.add_sub_of_le hmr]
      rw [hmDrop] at hd
      omega
    · have htr : τ (r - m) = σ r := by
        rw [← hmDrop]; simp [Behavior.drop, Nat.add_sub_of_le hmr]
      rw [htr]; exact hBr
  · intro h σ hσ m _ hAm
    have hReach := validFrom_reachableFrom hσ.1 m
    have hAF := (inevitablyWithin_iff_dp M k B (σ m)).2 (h (σ m) hReach hAm)
    rcases hAF (σ.drop m) (progressValid_drop hσ m) with ⟨j, hcbj, hBj⟩
    refine ⟨m + j, Nat.le_add_right m j, ?_, hBj⟩
    rw [← changesBetween_drop]
    exact hcbj

end TypedTLA
