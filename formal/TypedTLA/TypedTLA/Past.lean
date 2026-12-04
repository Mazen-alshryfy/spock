import TypedTLA.Temporal
import TypedTLA.Branching

/-!
# Typed TLA: Past-Time Temporal Logic and Finite-Bitmask Past-State Monitoring

Extends Typed TLA's linear-time logic with past-time temporal operators evaluated at any
time index `i : Nat` along an infinite behavior `σ : Behavior S`:

- `once φ` (`⧫ φ` / `O φ`): `∃ j ≤ i, σ, j ⊨ φ`,
- `historically φ` (`■ φ` / `H φ`): `∀ j ≤ i, σ, j ⊨ φ`,
- `since φ ψ` (`φ S ψ`): `∃ j ≤ i, (σ, j ⊨ ψ) ∧ ∀ m ∈ (j, i], (σ, m ⊨ φ)`,
- `previously φ` (`Y φ`, strong previous) and `weakPreviously φ` (`Z φ`, weak previous),
- `prevDistinct φ`: stuttering-invariant previous-distinct-state operator.

Proves:
1. **Duality & one-step recurrence equations**: `historically_iff_neg_once_neg`,
   `once_iff_since_true`, `once_recurrence`, `historically_recurrence`, `since_recurrence`.
2. **Finite-prefix locality (`pastOnly_prefix_local`)**: pure-past formulas at index `i`
   depend solely on the finite prefix `σ[0..i]`.
3. **Exact stuttering invariance (`stutterEquiv_past_invariance`)**: arbitrary combinations
   of future (`□`, `◇`, `⇝`) and past (`once`, `historically`, `since`, `prevDistinct`)
   operators are stuttering-invariant, whereas raw `previously` (`Y`) is not
   (`previously_not_stutter_invariant`).
4. **Soundness & stutter-idempotence of finite-bitmask past monitoring
   (`pastMonitor_sound`, `pastMonitor_stutter_idempotent`)**: compiling `k` past operators
   into an auxiliary `k`-bit latch alongside user state `S` (without mutating `S`) exactly
   tracks `SatisfiesAt` along every behavior, and for `once`, `historically`, and `since`
   the auxiliary bitmask is strictly idempotent on stuttering steps `s → s`.
-/

namespace TypedTLA

open Classical

/-! ## Discrete Intermediate-Value Lemma for `StutterMap` -/

/-- A `StutterMap` hits every integer between `f a` and `f b` on `[a, b]`. -/
theorem StutterMap.ivt {f : Nat → Nat} (hf : StutterMap f) {a b n : Nat}
    (hab : a ≤ b) (hlo : f a ≤ n) (hhi : n ≤ f b) :
    ∃ m, a ≤ m ∧ m ≤ b ∧ f m = n := by
  induction hab with
  | refl =>
    have : f a = n := by omega
    exact ⟨a, Nat.le_refl a, Nat.le_refl a, this⟩
  | @step r har ih =>
    have har' : a ≤ r := har
    rw [Nat.succ_eq_add_one] at hhi ⊢
    by_cases hle : n ≤ f r
    · rcases ih hle with ⟨m, ham, hmr, hfm⟩
      exact ⟨m, ham, by omega, hfm⟩
    · rcases hf.step r with hs | hs
      · omega
      · refine ⟨r + 1, by omega, Nat.le_refl _, by omega⟩

/-- If `n < f b`, the last index mapped to `n` lies strictly before `b`. -/
theorem StutterMap.last_lt {f : Nat → Nat} (hf : StutterMap f) {b n : Nat}
    (hlt : n < f b) : ∃ j, j < b ∧ f j = n ∧ f (j + 1) = n + 1 := by
  rcases hf.last n with ⟨j, hfj, hfj1⟩
  have hjb : j < b := by
    refine Classical.byContradiction fun hge => ?_
    have hle : f b ≤ f j := hf.mono (by omega)
    omega
  exact ⟨j, hjb, hfj, hfj1⟩

/-! ## LTL + Past Syntax and Indexed Satisfaction -/

/-- Combined future and past linear-time temporal formulas over state space `S`. -/
inductive PastFormula (S : Type) where
  | state (P : S → Prop) : PastFormula S
  | neg (φ : PastFormula S) : PastFormula S
  | and (φ ψ : PastFormula S) : PastFormula S
  | or (φ ψ : PastFormula S) : PastFormula S
  | imp (φ ψ : PastFormula S) : PastFormula S
  | always (φ : PastFormula S) : PastFormula S
  | eventually (φ : PastFormula S) : PastFormula S
  | leadsTo (φ ψ : PastFormula S) : PastFormula S
  | once (φ : PastFormula S) : PastFormula S
  | historically (φ : PastFormula S) : PastFormula S
  | since (φ ψ : PastFormula S) : PastFormula S
  | previously (φ : PastFormula S) : PastFormula S
  | weakPreviously (φ : PastFormula S) : PastFormula S
  | prevDistinct (φ : PastFormula S) : PastFormula S

/-- Indexed satisfaction `σ, i ⊨ φ` keeping the full past `σ[0..i]` in scope. -/
def SatisfiesAt {S : Type} (σ : Behavior S) : Nat → PastFormula S → Prop
  | i, .state P => P (σ i)
  | i, .neg φ => ¬ SatisfiesAt σ i φ
  | i, .and φ ψ => SatisfiesAt σ i φ ∧ SatisfiesAt σ i ψ
  | i, .or φ ψ => SatisfiesAt σ i φ ∨ SatisfiesAt σ i ψ
  | i, .imp φ ψ => SatisfiesAt σ i φ → SatisfiesAt σ i ψ
  | i, .always φ => ∀ m, i ≤ m → SatisfiesAt σ m φ
  | i, .eventually φ => ∃ m, i ≤ m ∧ SatisfiesAt σ m φ
  | i, .leadsTo φ ψ => ∀ m, i ≤ m → SatisfiesAt σ m φ → ∃ r, m ≤ r ∧ SatisfiesAt σ r ψ
  | i, .once φ => ∃ j, j ≤ i ∧ SatisfiesAt σ j φ
  | i, .historically φ => ∀ j, j ≤ i → SatisfiesAt σ j φ
  | i, .since φ ψ =>
      ∃ j, j ≤ i ∧ SatisfiesAt σ j ψ ∧ ∀ m, j < m → m ≤ i → SatisfiesAt σ m φ
  | i, .previously φ => 0 < i ∧ SatisfiesAt σ (i - 1) φ
  | i, .weakPreviously φ => i = 0 ∨ SatisfiesAt σ (i - 1) φ
  | i, .prevDistinct φ =>
      ∃ j, j < i ∧ σ j ≠ σ i ∧ (∀ m, j < m → m ≤ i → σ m = σ i) ∧ SatisfiesAt σ j φ

/-! ## Duality and One-Step Past Recurrence Laws -/

theorem historically_iff_neg_once_neg {S : Type} (σ : Behavior S) (i : Nat)
    (φ : PastFormula S) :
    SatisfiesAt σ i (.historically φ) ↔ SatisfiesAt σ i (.neg (.once (.neg φ))) := by
  simp only [SatisfiesAt]
  constructor
  · intro h ⟨j, hji, hnj⟩; exact hnj (h j hji)
  · intro h j hji
    exact Classical.byContradiction fun hnj => h ⟨j, hji, hnj⟩

theorem once_iff_neg_historically_neg {S : Type} (σ : Behavior S) (i : Nat)
    (φ : PastFormula S) :
    SatisfiesAt σ i (.once φ) ↔ SatisfiesAt σ i (.neg (.historically (.neg φ))) := by
  simp only [SatisfiesAt]
  constructor
  · rintro ⟨j, hji, hj⟩ h; exact h j hji hj
  · intro h
    exact Classical.byContradiction fun hno => h fun j hji hj => hno ⟨j, hji, hj⟩

theorem once_iff_since_true {S : Type} (σ : Behavior S) (i : Nat) (φ : PastFormula S) :
    SatisfiesAt σ i (.once φ) ↔ SatisfiesAt σ i (.since (.state fun _ => True) φ) := by
  simp only [SatisfiesAt]
  exact ⟨fun ⟨j, hji, hj⟩ => ⟨j, hji, hj, fun _ _ _ => trivial⟩,
         fun ⟨j, hji, hj, _⟩ => ⟨j, hji, hj⟩⟩

theorem weakPreviously_iff_neg_previously_neg {S : Type} (σ : Behavior S) (i : Nat)
    (φ : PastFormula S) :
    SatisfiesAt σ i (.weakPreviously φ) ↔ SatisfiesAt σ i (.neg (.previously (.neg φ))) := by
  simp only [SatisfiesAt]
  constructor
  · rintro (rfl | h) ⟨hpos, hn⟩
    · omega
    · exact hn h
  · intro h
    cases i with
    | zero => exact Or.inl rfl
    | succ k =>
      right
      exact Classical.byContradiction fun hn => h ⟨by omega, hn⟩

theorem once_recurrence {S : Type} (σ : Behavior S) (i : Nat) (φ : PastFormula S) :
    SatisfiesAt σ i (.once φ) ↔
      SatisfiesAt σ i φ ∨ SatisfiesAt σ i (.previously (.once φ)) := by
  simp only [SatisfiesAt]
  cases i with
  | zero =>
    constructor
    · rintro ⟨j, hj0, hj⟩
      have : j = 0 := by omega
      subst this; exact Or.inl hj
    · rintro (h0 | ⟨hpos, _⟩)
      · exact ⟨0, Nat.le_refl 0, h0⟩
      · omega
  | succ k =>
    simp only [Nat.zero_lt_succ, Nat.add_sub_cancel, true_and]
    constructor
    · rintro ⟨j, hjk, hj⟩
      by_cases heq : j = k + 1
      · subst heq; exact Or.inl hj
      · exact Or.inr ⟨j, by omega, hj⟩
    · rintro (hk1 | ⟨j, hjk, hj⟩)
      · exact ⟨k + 1, Nat.le_refl _, hk1⟩
      · exact ⟨j, by omega, hj⟩

theorem historically_recurrence {S : Type} (σ : Behavior S) (i : Nat) (φ : PastFormula S) :
    SatisfiesAt σ i (.historically φ) ↔
      SatisfiesAt σ i φ ∧ SatisfiesAt σ i (.weakPreviously (.historically φ)) := by
  simp only [SatisfiesAt]
  cases i with
  | zero =>
    constructor
    · intro h; exact ⟨h 0 (Nat.le_refl 0), Or.inl rfl⟩
    · rintro ⟨h0, _⟩ j hj0
      have : j = 0 := by omega
      subst this; exact h0
  | succ k =>
    constructor
    · intro h
      refine ⟨h (k + 1) (Nat.le_refl _), Or.inr fun j hjk => h j (by omega)⟩
    · rintro ⟨hk1, hzero | hprev⟩ j hjk
      · omega
      · by_cases heq : j = k + 1
        · subst heq; exact hk1
        · exact hprev j (by omega)

theorem since_recurrence {S : Type} (σ : Behavior S) (i : Nat) (φ ψ : PastFormula S) :
    SatisfiesAt σ i (.since φ ψ) ↔
      SatisfiesAt σ i ψ ∨
        (SatisfiesAt σ i φ ∧ SatisfiesAt σ i (.previously (.since φ ψ))) := by
  simp only [SatisfiesAt]
  cases i with
  | zero =>
    constructor
    · rintro ⟨j, hj0, hj, _⟩
      have : j = 0 := by omega
      subst this; exact Or.inl hj
    · rintro (h0 | ⟨_, hpos, _⟩)
      · exact ⟨0, Nat.le_refl 0, h0, fun _ h1 h2 => by omega⟩
      · omega
  | succ k =>
    simp only [Nat.zero_lt_succ, Nat.add_sub_cancel, true_and]
    constructor
    · rintro ⟨j, hjk, hjψ, hφ⟩
      by_cases heq : j = k + 1
      · subst heq; exact Or.inl hjψ
      · refine Or.inr ⟨hφ (k + 1) (by omega) (Nat.le_refl _), j, by omega, hjψ, ?_⟩
        intro m hjm hmk
        exact hφ m hjm (by omega)
    · rintro (hψ | ⟨hφk1, j, hjk, hjψ, hφ⟩)
      · exact ⟨k + 1, Nat.le_refl _, hψ, fun _ h1 h2 => by omega⟩
      · refine ⟨j, by omega, hjψ, fun m hjm hmk1 => ?_⟩
        by_cases heq : m = k + 1
        · subst heq; exact hφk1
        · exact hφ m hjm (by omega)

/-! ## Finite-Prefix Locality of Pure-Past Formulas -/

/-- Formulas using only state predicates, boolean connectives, and past operators. -/
def PastFormula.PastOnly {S : Type} : PastFormula S → Prop
  | .state _ => True
  | .neg φ | .once φ | .historically φ
  | .previously φ | .weakPreviously φ | .prevDistinct φ => φ.PastOnly
  | .and φ ψ | .or φ ψ | .imp φ ψ | .since φ ψ => φ.PastOnly ∧ ψ.PastOnly
  | .always _ | .eventually _ | .leadsTo _ _ => False

/-- **Finite-prefix locality (`pastOnly_prefix_local`):**
Evaluating any pure-past formula at index `i` depends only on `σ[0..i]`. -/
theorem pastOnly_prefix_local {S : Type} {σ₁ σ₂ : Behavior S}
    (φ : PastFormula S) (hPast : φ.PastOnly) :
    ∀ i, (∀ j ≤ i, σ₁ j = σ₂ j) → (SatisfiesAt σ₁ i φ ↔ SatisfiesAt σ₂ i φ) := by
  induction φ with
  | state P =>
    intro i hEq; simp only [SatisfiesAt, hEq i (Nat.le_refl i)]
  | neg φ ih =>
    intro i hEq; simp only [SatisfiesAt, ih hPast i hEq]
  | and φ ψ ih1 ih2 =>
    intro i hEq; simp only [SatisfiesAt, ih1 hPast.1 i hEq, ih2 hPast.2 i hEq]
  | or φ ψ ih1 ih2 =>
    intro i hEq; simp only [SatisfiesAt, ih1 hPast.1 i hEq, ih2 hPast.2 i hEq]
  | imp φ ψ ih1 ih2 =>
    intro i hEq; simp only [SatisfiesAt, ih1 hPast.1 i hEq, ih2 hPast.2 i hEq]
  | always _ _ | eventually _ _ | leadsTo _ _ _ _ =>
    exact False.elim hPast
  | once φ ih =>
    intro i hEq; simp only [SatisfiesAt]
    exact ⟨fun ⟨j, hji, hj⟩ => ⟨j, hji, (ih hPast j fun r hr => hEq r (by omega)).1 hj⟩,
           fun ⟨j, hji, hj⟩ => ⟨j, hji, (ih hPast j fun r hr => hEq r (by omega)).2 hj⟩⟩
  | historically φ ih =>
    intro i hEq; simp only [SatisfiesAt]
    exact ⟨fun h j hji => (ih hPast j fun r hr => hEq r (by omega)).1 (h j hji),
           fun h j hji => (ih hPast j fun r hr => hEq r (by omega)).2 (h j hji)⟩
  | since φ ψ ih1 ih2 =>
    intro i hEq; simp only [SatisfiesAt]
    constructor
    · rintro ⟨j, hji, hjψ, hφ⟩
      refine ⟨j, hji, (ih2 hPast.2 j fun r hr => hEq r (by omega)).1 hjψ, fun m hjm hmi => ?_⟩
      exact (ih1 hPast.1 m fun r hr => hEq r (by omega)).1 (hφ m hjm hmi)
    · rintro ⟨j, hji, hjψ, hφ⟩
      refine ⟨j, hji, (ih2 hPast.2 j fun r hr => hEq r (by omega)).2 hjψ, fun m hjm hmi => ?_⟩
      exact (ih1 hPast.1 m fun r hr => hEq r (by omega)).2 (hφ m hjm hmi)
  | previously φ ih =>
    intro i hEq; simp only [SatisfiesAt]
    exact ⟨fun ⟨hp, h⟩ => ⟨hp, (ih hPast (i - 1) fun r hr => hEq r (by omega)).1 h⟩,
           fun ⟨hp, h⟩ => ⟨hp, (ih hPast (i - 1) fun r hr => hEq r (by omega)).2 h⟩⟩
  | weakPreviously φ ih =>
    intro i hEq; simp only [SatisfiesAt]
    exact ⟨fun h => h.elim Or.inl fun hr =>
             Or.inr ((ih hPast (i - 1) fun r hle => hEq r (by omega)).1 hr),
           fun h => h.elim Or.inl fun hr =>
             Or.inr ((ih hPast (i - 1) fun r hle => hEq r (by omega)).2 hr)⟩
  | prevDistinct φ ih =>
    intro i hEq; simp only [SatisfiesAt]
    constructor
    · rintro ⟨j, hji, hne, hrun, hjφ⟩
      refine ⟨j, hji, ?_, ?_, (ih hPast j fun r hr => hEq r (by omega)).1 hjφ⟩
      · rw [← hEq j (by omega), ← hEq i (Nat.le_refl i)]; exact hne
      · intro m hjm hmi
        rw [← hEq m hmi, ← hEq i (Nat.le_refl i)]; exact hrun m hjm hmi
    · rintro ⟨j, hji, hne, hrun, hjφ⟩
      refine ⟨j, hji, ?_, ?_, (ih hPast j fun r hr => hEq r (by omega)).2 hjφ⟩
      · rw [hEq j (by omega), hEq i (Nat.le_refl i)]; exact hne
      · intro m hjm hmi
        rw [hEq m hmi, hEq i (Nat.le_refl i)]; exact hrun m hjm hmi

/-! ## Stuttering Invariance of Future + Past Formulas (`once`, `historically`, `since`, `prevDistinct`) -/

/-- Stuttering-safe fragment of `PastFormula`: excludes only step-counting `previously`
and `weakPreviously`, while keeping `once`, `historically`, `since`, and `prevDistinct`
alongside all future operators. -/
def PastFormula.StutterSafe {S : Type} : PastFormula S → Prop
  | .state _ => True
  | .neg φ | .always φ | .eventually φ
  | .once φ | .historically φ | .prevDistinct φ => φ.StutterSafe
  | .and φ ψ | .or φ ψ | .imp φ ψ | .leadsTo φ ψ | .since φ ψ =>
      φ.StutterSafe ∧ ψ.StutterSafe
  | .previously _ | .weakPreviously _ => False

private theorem stutterMap_ge_witness {f : Nat → Nat} (hf : StutterMap f)
    (i n : Nat) (hin : f i ≤ n) : ∃ m, i ≤ m ∧ f m = n := by
  rcases hf.surj n with ⟨m₀, hm₀⟩
  by_cases him : i ≤ m₀
  · exact ⟨m₀, him, hm₀⟩
  · have hle : f m₀ ≤ f i := hf.mono (by omega)
    exact ⟨i, Nat.le_refl i, by omega⟩

/-- Synchronized stuttering invariance at every index `(i, f i)`. -/
theorem stutterRefines_satisfiesAt {S : Type} {σ₁ σ₂ : Behavior S} {f : Nat → Nat}
    (hf : StutterMap f) (hEq : ∀ i, σ₁ i = σ₂ (f i))
    (φ : PastFormula S) (hSafe : φ.StutterSafe) :
    ∀ i, SatisfiesAt σ₁ i φ ↔ SatisfiesAt σ₂ (f i) φ := by
  induction φ with
  | state P =>
    intro i; simp only [SatisfiesAt, hEq i]
  | neg φ ih =>
    intro i; simp only [SatisfiesAt, ih hSafe i]
  | and φ ψ ih1 ih2 =>
    intro i; simp only [SatisfiesAt, ih1 hSafe.1 i, ih2 hSafe.2 i]
  | or φ ψ ih1 ih2 =>
    intro i; simp only [SatisfiesAt, ih1 hSafe.1 i, ih2 hSafe.2 i]
  | imp φ ψ ih1 ih2 =>
    intro i; simp only [SatisfiesAt, ih1 hSafe.1 i, ih2 hSafe.2 i]
  | always φ ih =>
    intro i; simp only [SatisfiesAt]
    constructor
    · intro h n hin
      rcases stutterMap_ge_witness hf i n hin with ⟨m, him, rfl⟩
      exact (ih hSafe m).1 (h m him)
    · intro h m him
      exact (ih hSafe m).2 (h (f m) (hf.mono him))
  | eventually φ ih =>
    intro i; simp only [SatisfiesAt]
    constructor
    · rintro ⟨m, him, hm⟩
      exact ⟨f m, hf.mono him, (ih hSafe m).1 hm⟩
    · rintro ⟨n, hin, hn⟩
      rcases stutterMap_ge_witness hf i n hin with ⟨m, him, rfl⟩
      exact ⟨m, him, (ih hSafe m).2 hn⟩
  | leadsTo φ ψ ih1 ih2 =>
    intro i; simp only [SatisfiesAt]
    constructor
    · intro h n hin hnφ
      rcases stutterMap_ge_witness hf i n hin with ⟨m, him, rfl⟩
      rcases h m him ((ih1 hSafe.1 m).2 hnφ) with ⟨r, hmr, hrψ⟩
      exact ⟨f r, hf.mono hmr, (ih2 hSafe.2 r).1 hrψ⟩
    · intro h m him hmφ
      rcases h (f m) (hf.mono him) ((ih1 hSafe.1 m).1 hmφ) with ⟨n, hmn, hnψ⟩
      rcases stutterMap_ge_witness hf m n hmn with ⟨r, hmr, rfl⟩
      exact ⟨r, hmr, (ih2 hSafe.2 r).2 hnψ⟩
  | once φ ih =>
    intro i; simp only [SatisfiesAt]
    constructor
    · rintro ⟨j, hji, hj⟩
      exact ⟨f j, hf.mono hji, (ih hSafe j).1 hj⟩
    · rintro ⟨n, hni, hn⟩
      rcases hf.ivt (Nat.zero_le i) (by rw [hf.zero]; exact Nat.zero_le n) hni with ⟨j, _, hji, rfl⟩
      exact ⟨j, hji, (ih hSafe j).2 hn⟩
  | historically φ ih =>
    intro i; simp only [SatisfiesAt]
    constructor
    · intro h n hni
      rcases hf.ivt (Nat.zero_le i) (by rw [hf.zero]; exact Nat.zero_le n) hni with ⟨j, _, hji, rfl⟩
      exact (ih hSafe j).1 (h j hji)
    · intro h j hji
      exact (ih hSafe j).2 (h (f j) (hf.mono hji))
  | since φ ψ ih1 ih2 =>
    intro i; simp only [SatisfiesAt]
    constructor
    · rintro ⟨j, hji, hjψ, hφ⟩
      refine ⟨f j, hf.mono hji, (ih2 hSafe.2 j).1 hjψ, fun n hjn hni => ?_⟩
      rcases hf.ivt hji (by omega) hni with ⟨m, _, hmi, rfl⟩
      have hjm : j < m := by
        refine Classical.byContradiction fun hle => ?_
        have := hf.mono (show m ≤ j by omega)
        omega
      exact (ih1 hSafe.1 m).1 (hφ m hjm hmi)
    · rintro ⟨n₀, hn₀i, hn₀ψ, hφ⟩
      by_cases heq : n₀ = f i
      · subst heq
        exact ⟨i, Nat.le_refl i, (ih2 hSafe.2 i).2 hn₀ψ, fun _ h1 h2 => by omega⟩
      · rcases hf.last_lt (show n₀ < f i by omega) with ⟨j, hji, hfj, hfj1⟩
        refine ⟨j, by omega, ?_, fun m hjm hmi => ?_⟩
        · rw [← hfj] at hn₀ψ; exact (ih2 hSafe.2 j).2 hn₀ψ
        · have hlo : n₀ < f m := by
            have := hf.mono (show j + 1 ≤ m by omega)
            omega
          exact (ih1 hSafe.1 m).2 (hφ (f m) hlo (hf.mono hmi))
  | prevDistinct φ ih =>
    intro i; simp only [SatisfiesAt]
    constructor
    · rintro ⟨j, hji, hne, hrun, hjφ⟩
      have hfjlt : f j < f i := by
        have hle := hf.mono (Nat.le_of_lt hji)
        by_cases heqf : f j = f i
        · exfalso; apply hne; rw [hEq j, hEq i, heqf]
        · omega
      refine ⟨f j, hfjlt, ?_, ?_, (ih hSafe j).1 hjφ⟩
      · intro heq2; apply hne; rw [hEq j, hEq i, heq2]
      · intro n hjn hni
        rcases hf.ivt (Nat.le_of_lt hji) (by omega) hni with ⟨m, _, hmi, rfl⟩
        have hjm : j < m := by
          refine Classical.byContradiction fun hle => ?_
          have := hf.mono (show m ≤ j by omega)
          omega
        have hmEq := hrun m hjm hmi
        rw [hEq m, hEq i] at hmEq
        exact hmEq
    · rintro ⟨n₀, hn₀i, hne, hrun, hn₀φ⟩
      rcases hf.last_lt hn₀i with ⟨j, hji, hfj, hfj1⟩
      refine ⟨j, hji, ?_, ?_, ?_⟩
      · rw [hEq j, hEq i, hfj]; exact hne
      · intro m hjm hmi
        have hlo : n₀ < f m := by
          have := hf.mono (show j + 1 ≤ m by omega)
          omega
        rw [hEq m, hEq i]
        exact hrun (f m) hlo (hf.mono hmi)
      · rw [← hfj] at hn₀φ; exact (ih hSafe j).2 hn₀φ
  | previously _ _ | weakPreviously _ _ =>
    exact False.elim hSafe

/-- **Stuttering Invariance of LTL + Past (`stutterEquiv_past_invariance`):**
Any two stuttering-equivalent behaviors agree at `0` on every `StutterSafe` formula
built from `□`, `◇`, `⇝`, `once`, `historically`, `since`, and `prevDistinct`. -/
theorem stutterEquiv_past_invariance {S : Type} {σ₁ σ₂ : Behavior S}
    (heq : StutterEquiv σ₁ σ₂) (φ : PastFormula S) (hSafe : φ.StutterSafe) :
    SatisfiesAt σ₁ 0 φ ↔ SatisfiesAt σ₂ 0 φ := by
  rcases heq with ⟨τ, ⟨f₁, hf₁, he₁⟩, ⟨f₂, hf₂, he₂⟩⟩
  have h1 := stutterRefines_satisfiesAt hf₁ he₁ φ hSafe 0
  have h2 := stutterRefines_satisfiesAt hf₂ he₂ φ hSafe 0
  rw [hf₁.zero] at h1
  rw [hf₂.zero] at h2
  exact h1.trans h2.symm

/-- Raw step-counting `previously` (`Y`) is NOT stuttering-invariant. -/
theorem previously_not_stutter_invariant :
    ∃ (σ₁ σ₂ : Behavior Bool) (φ : PastFormula Bool),
      StutterEquiv σ₁ σ₂ ∧ SatisfiesAt σ₁ 0 φ ∧ ¬ SatisfiesAt σ₂ 0 φ := by
  let σ₂ : Behavior Bool := fun i => decide (0 < i)
  let f : Nat → Nat := fun i => i - 1
  let σ₁ : Behavior Bool := fun i => σ₂ (f i)
  have hf : StutterMap f := by
    refine ⟨rfl, fun i => ?_, fun n => ⟨n + 1, by simp [f]⟩⟩
    cases i with
    | zero => exact Or.inl rfl
    | succ k => right; simp [f]
  have hid : StutterMap id := ⟨rfl, fun _ => Or.inr rfl, fun n => ⟨n, Nat.le_refl n⟩⟩
  let φ : PastFormula Bool :=
    .eventually (.and (.state (· = false)) (.previously (.state (· = false))))
  refine ⟨σ₁, σ₂, φ, ⟨σ₂, ⟨f, hf, fun _ => rfl⟩, ⟨id, hid, fun _ => rfl⟩⟩, ?_, ?_⟩
  · exact ⟨1, Nat.zero_le 1, rfl, by omega, rfl⟩
  · rintro ⟨m, _, hmF, hpos, _⟩
    cases m with
    | zero => omega
    | succ k =>
      simp only [SatisfiesAt] at hmF
      have hk : σ₂ (k + 1) = true := by simp [σ₂]
      rw [hk] at hmF
      exact Bool.noConfusion hmF

/-! ## Finite-Bitmask Past-State Monitor (State-Preserving Product Expansion)

Compiles `k` decidable past operators (`once`, `historically`, `since`) into an
auxiliary bitmask `Mask := Nat → Bool` updated alongside user state `S` without mutating
`S`, and proves both exactness on all behaviors and bitwise stutter-idempotence. -/

/-- Decidable stuttering-safe past formulas compiled to a finite bitmask monitor. -/
inductive BoolPastExpr (S : Type) where
  | pred (p : S → Bool) : BoolPastExpr S
  | not (e : BoolPastExpr S) : BoolPastExpr S
  | and (e₁ e₂ : BoolPastExpr S) : BoolPastExpr S
  | or (e₁ e₂ : BoolPastExpr S) : BoolPastExpr S
  | once (e : BoolPastExpr S) : BoolPastExpr S
  | historically (e : BoolPastExpr S) : BoolPastExpr S
  | since (e₁ e₂ : BoolPastExpr S) : BoolPastExpr S

/-- Embed `BoolPastExpr S` into `PastFormula S`. -/
def BoolPastExpr.toFormula {S : Type} : BoolPastExpr S → PastFormula S
  | .pred p => .state (fun s => p s = true)
  | .not e => .neg e.toFormula
  | .and e₁ e₂ => .and e₁.toFormula e₂.toFormula
  | .or e₁ e₂ => .or e₁.toFormula e₂.toFormula
  | .once e => .once e.toFormula
  | .historically e => .historically e.toFormula
  | .since e₁ e₂ => .since e₁.toFormula e₂.toFormula

/-- Auxiliary bitmask `Nat → Bool` with point update. -/
abbrev BitMask := Nat → Bool

def BitMask.set (m : BitMask) (idx : Nat) (b : Bool) : BitMask :=
  fun k => if k = idx then b else m k

/-- Number of auxiliary bits allocated by `e` (one bit per `once`, `historically`, `since`). -/
def BoolPastExpr.numBits {S : Type} : BoolPastExpr S → Nat
  | .pred _ => 0
  | .not e => e.numBits
  | .and e₁ e₂ | .or e₁ e₂ => e₁.numBits + e₂.numBits
  | .once e | .historically e => e.numBits + 1
  | .since e₁ e₂ => e₁.numBits + e₂.numBits + 1

/-- Initialize the bitmask at step `0` on `s₀` starting at bit `off`, returning `(mask', val₀)`. -/
def initPastAt {S : Type} (off : Nat) (m : BitMask) (s₀ : S) :
    BoolPastExpr S → BitMask × Bool
  | .pred p => (m, p s₀)
  | .not e =>
      let r := initPastAt off m s₀ e
      (r.1, !r.2)
  | .and e₁ e₂ =>
      let r₁ := initPastAt off m s₀ e₁
      let r₂ := initPastAt (off + e₁.numBits) r₁.1 s₀ e₂
      (r₂.1, r₁.2 && r₂.2)
  | .or e₁ e₂ =>
      let r₁ := initPastAt off m s₀ e₁
      let r₂ := initPastAt (off + e₁.numBits) r₁.1 s₀ e₂
      (r₂.1, r₁.2 || r₂.2)
  | .once e =>
      let r := initPastAt off m s₀ e
      let b := off + e.numBits
      (r.1.set b r.2, r.2)
  | .historically e =>
      let r := initPastAt off m s₀ e
      let b := off + e.numBits
      (r.1.set b r.2, r.2)
  | .since e₁ e₂ =>
      let r₁ := initPastAt off m s₀ e₁
      let r₂ := initPastAt (off + e₁.numBits) r₁.1 s₀ e₂
      let b := off + e₁.numBits + e₂.numBits
      (r₂.1.set b r₂.2, r₂.2)

/-- Advance the bitmask on observing `s` given previous latched mask `prev`, returning `(mask', val)`. -/
def stepPastAt {S : Type} (off : Nat) (prev m : BitMask) (s : S) :
    BoolPastExpr S → BitMask × Bool
  | .pred p => (m, p s)
  | .not e =>
      let r := stepPastAt off prev m s e
      (r.1, !r.2)
  | .and e₁ e₂ =>
      let r₁ := stepPastAt off prev m s e₁
      let r₂ := stepPastAt (off + e₁.numBits) prev r₁.1 s e₂
      (r₂.1, r₁.2 && r₂.2)
  | .or e₁ e₂ =>
      let r₁ := stepPastAt off prev m s e₁
      let r₂ := stepPastAt (off + e₁.numBits) prev r₁.1 s e₂
      (r₂.1, r₁.2 || r₂.2)
  | .once e =>
      let r := stepPastAt off prev m s e
      let b := off + e.numBits
      let out := r.2 || prev b
      (r.1.set b out, out)
  | .historically e =>
      let r := stepPastAt off prev m s e
      let b := off + e.numBits
      let out := r.2 && prev b
      (r.1.set b out, out)
  | .since e₁ e₂ =>
      let r₁ := stepPastAt off prev m s e₁
      let r₂ := stepPastAt (off + e₁.numBits) prev r₁.1 s e₂
      let b := off + e₁.numBits + e₂.numBits
      let out := r₂.2 || (r₁.2 && prev b)
      (r₂.1.set b out, out)

/-- Run the finite-bitmask monitor along behavior `σ` up to index `i`. -/
def runPastMonitor {S : Type} (e : BoolPastExpr S) (σ : Behavior S) : Nat → BitMask × Bool
  | 0 => initPastAt 0 (fun _ => false) (σ 0) e
  | i + 1 =>
      let prev := (runPastMonitor e σ i).1
      stepPastAt 0 prev (fun _ => false) (σ (i + 1)) e

private theorem initPastAt_frame {S : Type} (off : Nat) (m : BitMask) (s₀ : S)
    (e : BoolPastExpr S) (k : Nat) (hk : k < off ∨ off + e.numBits ≤ k) :
    (initPastAt off m s₀ e).1 k = m k := by
  induction e generalizing off m with
  | pred _ => rfl
  | not e ih => exact ih off m hk
  | and e₁ e₂ ih1 ih2 =>
    simp only [BoolPastExpr.numBits] at hk
    simp only [initPastAt]
    rw [ih2 (off + e₁.numBits) _ (by omega), ih1 off m (by omega)]
  | or e₁ e₂ ih1 ih2 =>
    simp only [BoolPastExpr.numBits] at hk
    simp only [initPastAt]
    rw [ih2 (off + e₁.numBits) _ (by omega), ih1 off m (by omega)]
  | once e ih | historically e ih =>
    simp only [BoolPastExpr.numBits] at hk
    simp only [initPastAt, BitMask.set]
    have hne : k ≠ off + e.numBits := by omega
    simp only [hne, ↓reduceIte]
    exact ih off m (by omega)
  | since e₁ e₂ ih1 ih2 =>
    simp only [BoolPastExpr.numBits] at hk
    simp only [initPastAt, BitMask.set]
    have hne : k ≠ off + e₁.numBits + e₂.numBits := by omega
    simp only [hne, ↓reduceIte]
    rw [ih2 (off + e₁.numBits) _ (by omega), ih1 off m (by omega)]

private theorem initPastAt_val_indep {S : Type} (off : Nat) (m₁ m₂ : BitMask) (s₀ : S)
    (e : BoolPastExpr S) :
    (initPastAt off m₁ s₀ e).2 = (initPastAt off m₂ s₀ e).2 ∧
    ∀ k, off ≤ k → k < off + e.numBits →
      (initPastAt off m₁ s₀ e).1 k = (initPastAt off m₂ s₀ e).1 k := by
  induction e generalizing off m₁ m₂ with
  | pred _ => exact ⟨rfl, fun _ h1 h2 => by simp [BoolPastExpr.numBits] at h2; omega⟩
  | not e ih =>
    rcases ih off m₁ m₂ with ⟨hv, hm⟩
    exact ⟨by simp [initPastAt, hv], hm⟩
  | and e₁ e₂ ih1 ih2 =>
    rcases ih1 off m₁ m₂ with ⟨hv1, hm1⟩
    rcases ih2 (off + e₁.numBits) (initPastAt off m₁ s₀ e₁).1 (initPastAt off m₂ s₀ e₁).1 with ⟨hv2, hm2⟩
    refine ⟨by simp [initPastAt, hv1, hv2], fun k hlo hhi => ?_⟩
    simp only [BoolPastExpr.numBits] at hhi
    simp only [initPastAt]
    by_cases hmid : k < off + e₁.numBits
    · rw [initPastAt_frame (off + e₁.numBits) _ s₀ e₂ k (Or.inl hmid),
          initPastAt_frame (off + e₁.numBits) _ s₀ e₂ k (Or.inl hmid)]
      exact hm1 k hlo hmid
    · exact hm2 k (by omega) (by omega)
  | or e₁ e₂ ih1 ih2 =>
    rcases ih1 off m₁ m₂ with ⟨hv1, hm1⟩
    rcases ih2 (off + e₁.numBits) (initPastAt off m₁ s₀ e₁).1 (initPastAt off m₂ s₀ e₁).1 with ⟨hv2, hm2⟩
    refine ⟨by simp [initPastAt, hv1, hv2], fun k hlo hhi => ?_⟩
    simp only [BoolPastExpr.numBits] at hhi
    simp only [initPastAt]
    by_cases hmid : k < off + e₁.numBits
    · rw [initPastAt_frame (off + e₁.numBits) _ s₀ e₂ k (Or.inl hmid),
          initPastAt_frame (off + e₁.numBits) _ s₀ e₂ k (Or.inl hmid)]
      exact hm1 k hlo hmid
    · exact hm2 k (by omega) (by omega)
  | once e ih | historically e ih =>
    rcases ih off m₁ m₂ with ⟨hv, hm⟩
    refine ⟨by simp [initPastAt, hv], fun k hlo hhi => ?_⟩
    simp only [BoolPastExpr.numBits] at hhi
    simp only [initPastAt, BitMask.set]
    by_cases heq : k = off + e.numBits
    · simp [heq, hv]
    · simp only [heq, ↓reduceIte]; exact hm k hlo (by omega)
  | since e₁ e₂ ih1 ih2 =>
    rcases ih1 off m₁ m₂ with ⟨_, hm1⟩
    rcases ih2 (off + e₁.numBits) (initPastAt off m₁ s₀ e₁).1 (initPastAt off m₂ s₀ e₁).1 with ⟨hv2, hm2⟩
    refine ⟨by simp [initPastAt, hv2], fun k hlo hhi => ?_⟩
    simp only [BoolPastExpr.numBits] at hhi
    simp only [initPastAt, BitMask.set]
    by_cases heq : k = off + e₁.numBits + e₂.numBits
    · simp [heq, hv2]
    · simp only [heq, ↓reduceIte]
      by_cases hmid : k < off + e₁.numBits
      · rw [initPastAt_frame (off + e₁.numBits) _ s₀ e₂ k (Or.inl hmid),
            initPastAt_frame (off + e₁.numBits) _ s₀ e₂ k (Or.inl hmid)]
        exact hm1 k hlo hmid
      · exact hm2 k (by omega) (by omega)

private theorem stepPastAt_frame {S : Type} (off : Nat) (prev m : BitMask) (s : S)
    (e : BoolPastExpr S) (k : Nat) (hk : k < off ∨ off + e.numBits ≤ k) :
    (stepPastAt off prev m s e).1 k = m k := by
  induction e generalizing off m with
  | pred _ => rfl
  | not e ih => exact ih off m hk
  | and e₁ e₂ ih1 ih2 =>
    simp only [BoolPastExpr.numBits] at hk
    simp only [stepPastAt]
    rw [ih2 (off + e₁.numBits) _ (by omega), ih1 off m (by omega)]
  | or e₁ e₂ ih1 ih2 =>
    simp only [BoolPastExpr.numBits] at hk
    simp only [stepPastAt]
    rw [ih2 (off + e₁.numBits) _ (by omega), ih1 off m (by omega)]
  | once e ih | historically e ih =>
    simp only [BoolPastExpr.numBits] at hk
    simp only [stepPastAt, BitMask.set]
    have hne : k ≠ off + e.numBits := by omega
    simp only [hne, ↓reduceIte]
    exact ih off m (by omega)
  | since e₁ e₂ ih1 ih2 =>
    simp only [BoolPastExpr.numBits] at hk
    simp only [stepPastAt, BitMask.set]
    have hne : k ≠ off + e₁.numBits + e₂.numBits := by omega
    simp only [hne, ↓reduceIte]
    rw [ih2 (off + e₁.numBits) _ (by omega), ih1 off m (by omega)]

private theorem stepPastAt_indep {S : Type} (off : Nat) (prev₁ prev₂ m₁ m₂ : BitMask) (s : S)
    (e : BoolPastExpr S)
    (hPrev : ∀ k, off ≤ k → k < off + e.numBits → prev₁ k = prev₂ k) :
    (stepPastAt off prev₁ m₁ s e).2 = (stepPastAt off prev₂ m₂ s e).2 ∧
    ∀ k, off ≤ k → k < off + e.numBits →
      (stepPastAt off prev₁ m₁ s e).1 k = (stepPastAt off prev₂ m₂ s e).1 k := by
  induction e generalizing off m₁ m₂ with
  | pred _ => exact ⟨rfl, fun _ h1 h2 => by simp [BoolPastExpr.numBits] at h2; omega⟩
  | not e ih =>
    rcases ih off m₁ m₂ hPrev with ⟨hv, hm⟩
    exact ⟨by simp [stepPastAt, hv], hm⟩
  | and e₁ e₂ ih1 ih2 =>
    simp only [BoolPastExpr.numBits] at hPrev
    rcases ih1 off m₁ m₂ (fun k h1 h2 => hPrev k h1 (by omega)) with ⟨hv1, hm1⟩
    rcases ih2 (off + e₁.numBits)
      (stepPastAt off prev₁ m₁ s e₁).1 (stepPastAt off prev₂ m₂ s e₁).1
      (fun k h1 h2 => hPrev k (by omega) (by omega)) with ⟨hv2, hm2⟩
    refine ⟨by simp [stepPastAt, hv1, hv2], fun k hlo hhi => ?_⟩
    simp only [BoolPastExpr.numBits] at hhi
    simp only [stepPastAt]
    by_cases hmid : k < off + e₁.numBits
    · rw [stepPastAt_frame (off + e₁.numBits) _ _ s e₂ k (Or.inl hmid),
          stepPastAt_frame (off + e₁.numBits) _ _ s e₂ k (Or.inl hmid)]
      exact hm1 k hlo hmid
    · exact hm2 k (by omega) (by omega)
  | or e₁ e₂ ih1 ih2 =>
    simp only [BoolPastExpr.numBits] at hPrev
    rcases ih1 off m₁ m₂ (fun k h1 h2 => hPrev k h1 (by omega)) with ⟨hv1, hm1⟩
    rcases ih2 (off + e₁.numBits)
      (stepPastAt off prev₁ m₁ s e₁).1 (stepPastAt off prev₂ m₂ s e₁).1
      (fun k h1 h2 => hPrev k (by omega) (by omega)) with ⟨hv2, hm2⟩
    refine ⟨by simp [stepPastAt, hv1, hv2], fun k hlo hhi => ?_⟩
    simp only [BoolPastExpr.numBits] at hhi
    simp only [stepPastAt]
    by_cases hmid : k < off + e₁.numBits
    · rw [stepPastAt_frame (off + e₁.numBits) _ _ s e₂ k (Or.inl hmid),
          stepPastAt_frame (off + e₁.numBits) _ _ s e₂ k (Or.inl hmid)]
      exact hm1 k hlo hmid
    · exact hm2 k (by omega) (by omega)
  | once e ih =>
    simp only [BoolPastExpr.numBits] at hPrev
    rcases ih off m₁ m₂ (fun k h1 h2 => hPrev k h1 (by omega)) with ⟨hv, hm⟩
    have hb := hPrev (off + e.numBits) (by omega) (by omega)
    refine ⟨by simp [stepPastAt, hv, hb], fun k hlo hhi => ?_⟩
    simp only [BoolPastExpr.numBits] at hhi
    simp only [stepPastAt, BitMask.set]
    by_cases heq : k = off + e.numBits
    · simp [heq, hv, hb]
    · simp only [heq, ↓reduceIte]; exact hm k hlo (by omega)
  | historically e ih =>
    simp only [BoolPastExpr.numBits] at hPrev
    rcases ih off m₁ m₂ (fun k h1 h2 => hPrev k h1 (by omega)) with ⟨hv, hm⟩
    have hb := hPrev (off + e.numBits) (by omega) (by omega)
    refine ⟨by simp [stepPastAt, hv, hb], fun k hlo hhi => ?_⟩
    simp only [BoolPastExpr.numBits] at hhi
    simp only [stepPastAt, BitMask.set]
    by_cases heq : k = off + e.numBits
    · simp [heq, hv, hb]
    · simp only [heq, ↓reduceIte]; exact hm k hlo (by omega)
  | since e₁ e₂ ih1 ih2 =>
    simp only [BoolPastExpr.numBits] at hPrev
    rcases ih1 off m₁ m₂ (fun k h1 h2 => hPrev k h1 (by omega)) with ⟨hv1, hm1⟩
    rcases ih2 (off + e₁.numBits)
      (stepPastAt off prev₁ m₁ s e₁).1 (stepPastAt off prev₂ m₂ s e₁).1
      (fun k h1 h2 => hPrev k (by omega) (by omega)) with ⟨hv2, hm2⟩
    have hb := hPrev (off + e₁.numBits + e₂.numBits) (by omega) (by omega)
    refine ⟨by simp [stepPastAt, hv1, hv2, hb], fun k hlo hhi => ?_⟩
    simp only [BoolPastExpr.numBits] at hhi
    simp only [stepPastAt, BitMask.set]
    by_cases heq : k = off + e₁.numBits + e₂.numBits
    · simp [heq, hv1, hv2, hb]
    · simp only [heq, ↓reduceIte]
      by_cases hmid : k < off + e₁.numBits
      · rw [stepPastAt_frame (off + e₁.numBits) _ _ s e₂ k (Or.inl hmid),
            stepPastAt_frame (off + e₁.numBits) _ _ s e₂ k (Or.inl hmid)]
        exact hm1 k hlo hmid
      · exact hm2 k (by omega) (by omega)

/-- Running `e` at arbitrary offset `off` agrees with running `e` at offset `0` (shifted). -/
private def runPastAt {S : Type} (off : Nat) (e : BoolPastExpr S) (σ : Behavior S) :
    Nat → BitMask × Bool
  | 0 => initPastAt off (fun _ => false) (σ 0) e
  | i + 1 =>
      let prev := (runPastAt off e σ i).1
      stepPastAt off prev (fun _ => false) (σ (i + 1)) e

private theorem runPastAt_congr {S : Type} (e : BoolPastExpr S) (σ : Behavior S) :
    ∀ (i off : Nat) (prev m : BitMask),
      (i = 0 → (initPastAt off m (σ 0) e).2 = (runPastAt off e σ 0).2 ∧
        ∀ k, off ≤ k → k < off + e.numBits →
          (initPastAt off m (σ 0) e).1 k = (runPastAt off e σ 0).1 k) ∧
      (∀ r, i = r + 1 →
        (∀ k, off ≤ k → k < off + e.numBits → prev k = (runPastAt off e σ r).1 k) →
        (stepPastAt off prev m (σ (r + 1)) e).2 = (runPastAt off e σ (r + 1)).2 ∧
        ∀ k, off ≤ k → k < off + e.numBits →
          (stepPastAt off prev m (σ (r + 1)) e).1 k = (runPastAt off e σ (r + 1)).1 k) := by
  intro i off prev m
  exact ⟨fun _ => initPastAt_val_indep off m (fun _ => false) (σ 0) e,
         fun r _ hPrev => stepPastAt_indep off prev (runPastAt off e σ r).1 m (fun _ => false)
           (σ (r + 1)) e hPrev⟩

private theorem runPastAt_correct {S : Type} (e : BoolPastExpr S) (σ : Behavior S) :
    ∀ off i, ((runPastAt off e σ i).2 = true ↔ SatisfiesAt σ i e.toFormula) := by
  induction e with
  | pred p =>
    intro off i; cases i <;> simp [runPastAt, initPastAt, stepPastAt, BoolPastExpr.toFormula, SatisfiesAt]
  | not e ih =>
    intro off i
    have hMask : ∀ j, (runPastAt off (.not e) σ j).1 = (runPastAt off e σ j).1 := by
      intro j
      induction j with
      | zero => rfl
      | succ r ihr => simp [runPastAt, stepPastAt, ihr]
    cases i with
    | zero =>
      have h := ih off 0
      simp only [runPastAt, initPastAt, BoolPastExpr.toFormula, SatisfiesAt] at h ⊢
      rw [Bool.not_eq_true', ← Bool.not_eq_true, h]
    | succ r =>
      have h := ih off (r + 1)
      simp only [runPastAt, stepPastAt, BoolPastExpr.toFormula, SatisfiesAt, hMask r] at h ⊢
      rw [Bool.not_eq_true', ← Bool.not_eq_true, h]
  | and e₁ e₂ ih1 ih2 =>
    intro off i
    -- Establish slice agreement between the combined run and sub-runs at `off` and `off + e₁.numBits`.
    have hSlice : ∀ j,
        (runPastAt off (.and e₁ e₂) σ j).2 =
          ((runPastAt off e₁ σ j).2 && (runPastAt (off + e₁.numBits) e₂ σ j).2) ∧
        (∀ k, off ≤ k → k < off + e₁.numBits →
          (runPastAt off (.and e₁ e₂) σ j).1 k = (runPastAt off e₁ σ j).1 k) ∧
        (∀ k, off + e₁.numBits ≤ k → k < off + e₁.numBits + e₂.numBits →
          (runPastAt off (.and e₁ e₂) σ j).1 k = (runPastAt (off + e₁.numBits) e₂ σ j).1 k) := by
      intro j
      induction j with
      | zero =>
        simp only [runPastAt, initPastAt]
        rcases initPastAt_val_indep (off + e₁.numBits)
          (initPastAt off (fun _ => false) (σ 0) e₁).1 (fun _ => false) (σ 0) e₂ with ⟨hv2, hm2⟩
        refine ⟨by rw [hv2], fun k h1 h2 => ?_, hm2⟩
        rw [initPastAt_frame (off + e₁.numBits) _ (σ 0) e₂ k (Or.inl h2)]
      | succ r ihr =>
        simp only [runPastAt, stepPastAt]
        rcases stepPastAt_indep off (runPastAt off (.and e₁ e₂) σ r).1 (runPastAt off e₁ σ r).1
          (fun _ => false) (fun _ => false) (σ (r + 1)) e₁ ihr.2.1 with ⟨hv1, hm1⟩
        rcases stepPastAt_indep (off + e₁.numBits) (runPastAt off (.and e₁ e₂) σ r).1
          (runPastAt (off + e₁.numBits) e₂ σ r).1
          (stepPastAt off (runPastAt off (.and e₁ e₂) σ r).1 (fun _ => false) (σ (r + 1)) e₁).1
          (fun _ => false) (σ (r + 1)) e₂ ihr.2.2 with ⟨hv2, hm2⟩
        refine ⟨by rw [hv1, hv2], fun k h1 h2 => ?_, hm2⟩
        rw [stepPastAt_frame (off + e₁.numBits) _ _ (σ (r + 1)) e₂ k (Or.inl h2)]
        exact hm1 k h1 h2
    rw [(hSlice i).1, Bool.and_eq_true, ih1 off i, ih2 (off + e₁.numBits) i]
    rfl
  | or e₁ e₂ ih1 ih2 =>
    intro off i
    have hSlice : ∀ j,
        (runPastAt off (.or e₁ e₂) σ j).2 =
          ((runPastAt off e₁ σ j).2 || (runPastAt (off + e₁.numBits) e₂ σ j).2) ∧
        (∀ k, off ≤ k → k < off + e₁.numBits →
          (runPastAt off (.or e₁ e₂) σ j).1 k = (runPastAt off e₁ σ j).1 k) ∧
        (∀ k, off + e₁.numBits ≤ k → k < off + e₁.numBits + e₂.numBits →
          (runPastAt off (.or e₁ e₂) σ j).1 k = (runPastAt (off + e₁.numBits) e₂ σ j).1 k) := by
      intro j
      induction j with
      | zero =>
        simp only [runPastAt, initPastAt]
        rcases initPastAt_val_indep (off + e₁.numBits)
          (initPastAt off (fun _ => false) (σ 0) e₁).1 (fun _ => false) (σ 0) e₂ with ⟨hv2, hm2⟩
        refine ⟨by rw [hv2], fun k h1 h2 => ?_, hm2⟩
        rw [initPastAt_frame (off + e₁.numBits) _ (σ 0) e₂ k (Or.inl h2)]
      | succ r ihr =>
        simp only [runPastAt, stepPastAt]
        rcases stepPastAt_indep off (runPastAt off (.or e₁ e₂) σ r).1 (runPastAt off e₁ σ r).1
          (fun _ => false) (fun _ => false) (σ (r + 1)) e₁ ihr.2.1 with ⟨hv1, hm1⟩
        rcases stepPastAt_indep (off + e₁.numBits) (runPastAt off (.or e₁ e₂) σ r).1
          (runPastAt (off + e₁.numBits) e₂ σ r).1
          (stepPastAt off (runPastAt off (.or e₁ e₂) σ r).1 (fun _ => false) (σ (r + 1)) e₁).1
          (fun _ => false) (σ (r + 1)) e₂ ihr.2.2 with ⟨hv2, hm2⟩
        refine ⟨by rw [hv1, hv2], fun k h1 h2 => ?_, hm2⟩
        rw [stepPastAt_frame (off + e₁.numBits) _ _ (σ (r + 1)) e₂ k (Or.inl h2)]
        exact hm1 k h1 h2
    rw [(hSlice i).1, Bool.or_eq_true, ih1 off i, ih2 (off + e₁.numBits) i]
    rfl
  | once e ih =>
    intro off i
    have hInv : ∀ j,
        (runPastAt off (.once e) σ j).1 (off + e.numBits) = (runPastAt off (.once e) σ j).2 ∧
        (∀ k, off ≤ k → k < off + e.numBits →
          (runPastAt off (.once e) σ j).1 k = (runPastAt off e σ j).1 k) ∧
        ((runPastAt off (.once e) σ j).2 = true ↔ SatisfiesAt σ j (.once e.toFormula)) := by
      intro j
      induction j with
      | zero =>
        have ih0 := ih off 0; simp only [runPastAt] at ih0
        simp only [runPastAt, initPastAt, BitMask.set, ↓reduceIte, true_and]
        refine ⟨fun k _ h2 => ?_, ?_⟩
        · have hne : k ≠ off + e.numBits := by omega
          simp [hne]
        · rw [once_recurrence, ih0]
          simp [SatisfiesAt]
      | succ r ihr =>
        have ihr1 := ih off (r + 1); simp only [runPastAt] at ihr1
        rcases stepPastAt_indep off (runPastAt off (.once e) σ r).1 (runPastAt off e σ r).1
          (fun _ => false) (fun _ => false) (σ (r + 1)) e ihr.2.1 with ⟨hv, hm⟩
        simp only [runPastAt, stepPastAt, BitMask.set, ↓reduceIte, true_and]
        refine ⟨fun k h1 h2 => ?_, ?_⟩
        · have hne : k ≠ off + e.numBits := by omega
          simp only [hne, ↓reduceIte]; exact hm k h1 h2
        · rw [hv, ihr.1, Bool.or_eq_true, ihr1, ihr.2.2, once_recurrence σ (r + 1)]
          simp [SatisfiesAt]
    exact (hInv i).2.2
  | historically e ih =>
    intro off i
    have hInv : ∀ j,
        (runPastAt off (.historically e) σ j).1 (off + e.numBits) =
          (runPastAt off (.historically e) σ j).2 ∧
        (∀ k, off ≤ k → k < off + e.numBits →
          (runPastAt off (.historically e) σ j).1 k = (runPastAt off e σ j).1 k) ∧
        ((runPastAt off (.historically e) σ j).2 = true ↔
          SatisfiesAt σ j (.historically e.toFormula)) := by
      intro j
      induction j with
      | zero =>
        have ih0 := ih off 0; simp only [runPastAt] at ih0
        simp only [runPastAt, initPastAt, BitMask.set, ↓reduceIte, true_and]
        refine ⟨fun k _ h2 => ?_, ?_⟩
        · have hne : k ≠ off + e.numBits := by omega
          simp [hne]
        · rw [historically_recurrence, ih0]
          simp [SatisfiesAt]
      | succ r ihr =>
        have ihr1 := ih off (r + 1); simp only [runPastAt] at ihr1
        rcases stepPastAt_indep off (runPastAt off (.historically e) σ r).1 (runPastAt off e σ r).1
          (fun _ => false) (fun _ => false) (σ (r + 1)) e ihr.2.1 with ⟨hv, hm⟩
        simp only [runPastAt, stepPastAt, BitMask.set, ↓reduceIte, true_and]
        refine ⟨fun k h1 h2 => ?_, ?_⟩
        · have hne : k ≠ off + e.numBits := by omega
          simp only [hne, ↓reduceIte]; exact hm k h1 h2
        · rw [hv, ihr.1, Bool.and_eq_true, ihr1, ihr.2.2, historically_recurrence σ (r + 1)]
          simp [SatisfiesAt]
    exact (hInv i).2.2
  | since e₁ e₂ ih1 ih2 =>
    intro off i
    have hInv : ∀ j,
        (runPastAt off (.since e₁ e₂) σ j).1 (off + e₁.numBits + e₂.numBits) =
          (runPastAt off (.since e₁ e₂) σ j).2 ∧
        (∀ k, off ≤ k → k < off + e₁.numBits →
          (runPastAt off (.since e₁ e₂) σ j).1 k = (runPastAt off e₁ σ j).1 k) ∧
        (∀ k, off + e₁.numBits ≤ k → k < off + e₁.numBits + e₂.numBits →
          (runPastAt off (.since e₁ e₂) σ j).1 k = (runPastAt (off + e₁.numBits) e₂ σ j).1 k) ∧
        ((runPastAt off (.since e₁ e₂) σ j).2 = true ↔
          SatisfiesAt σ j (.since e₁.toFormula e₂.toFormula)) := by
      intro j
      induction j with
      | zero =>
        have ih02 := ih2 (off + e₁.numBits) 0; simp only [runPastAt] at ih02
        simp only [runPastAt, initPastAt, BitMask.set, ↓reduceIte, true_and]
        rcases initPastAt_val_indep (off + e₁.numBits)
          (initPastAt off (fun _ => false) (σ 0) e₁).1 (fun _ => false) (σ 0) e₂ with ⟨hv2, hm2⟩
        refine ⟨fun k _ h2 => ?_, fun k h1 h2 => ?_, ?_⟩
        · have hne : k ≠ off + e₁.numBits + e₂.numBits := by omega
          simp only [hne, ↓reduceIte]
          exact initPastAt_frame (off + e₁.numBits) _ (σ 0) e₂ k (Or.inl h2)
        · have hne : k ≠ off + e₁.numBits + e₂.numBits := by omega
          simp only [hne, ↓reduceIte]
          exact hm2 k h1 h2
        · rw [hv2, since_recurrence, ih02]
          simp [SatisfiesAt]
      | succ r ihr =>
        have ihr11 := ih1 off (r + 1); simp only [runPastAt] at ihr11
        have ihr12 := ih2 (off + e₁.numBits) (r + 1); simp only [runPastAt] at ihr12
        rcases stepPastAt_indep off (runPastAt off (.since e₁ e₂) σ r).1 (runPastAt off e₁ σ r).1
          (fun _ => false) (fun _ => false) (σ (r + 1)) e₁ ihr.2.1 with ⟨hv1, hm1⟩
        rcases stepPastAt_indep (off + e₁.numBits) (runPastAt off (.since e₁ e₂) σ r).1
          (runPastAt (off + e₁.numBits) e₂ σ r).1
          (stepPastAt off (runPastAt off (.since e₁ e₂) σ r).1 (fun _ => false) (σ (r + 1)) e₁).1
          (fun _ => false) (σ (r + 1)) e₂ ihr.2.2.1 with ⟨hv2, hm2⟩
        simp only [runPastAt, stepPastAt, BitMask.set, ↓reduceIte, true_and]
        refine ⟨fun k h1 h2 => ?_, fun k h1 h2 => ?_, ?_⟩
        · have hne : k ≠ off + e₁.numBits + e₂.numBits := by omega
          simp only [hne, ↓reduceIte]
          rw [stepPastAt_frame (off + e₁.numBits) _ _ (σ (r + 1)) e₂ k (Or.inl h2)]
          exact hm1 k h1 h2
        · have hne : k ≠ off + e₁.numBits + e₂.numBits := by omega
          simp only [hne, ↓reduceIte]
          exact hm2 k h1 h2
        · rw [hv1, hv2, ihr.1, Bool.or_eq_true, Bool.and_eq_true,
              ihr11, ihr12, ihr.2.2.2, since_recurrence σ (r + 1)]
          simp [SatisfiesAt]
    exact (hInv i).2.2.2

/-- **Soundness and completeness of the finite-bitmask past monitor (`pastMonitor_sound`):**
Running `e`'s `numBits`-bit monitor along any behavior `σ` without mutating user state `S`
produces `true` at step `i` iff `σ, i ⊨ e`. -/
theorem pastMonitor_sound {S : Type} (e : BoolPastExpr S) (σ : Behavior S) (i : Nat) :
    (runPastMonitor e σ i).2 = true ↔ SatisfiesAt σ i e.toFormula := by
  have heq : ∀ j, runPastMonitor e σ j = runPastAt 0 e σ j := by
    intro j; induction j with
    | zero => rfl
    | succ r ih => simp [runPastMonitor, runPastAt, ih]
  rw [heq i]
  exact runPastAt_correct e σ 0 i

/-- **Bitwise Stutter Idempotence (`pastMonitor_stutter_idempotent`):**
Stepping the bitmask monitor on a stuttering transition `s → s` leaves every allocated bit
and the evaluated output identical, so stuttering in `S` is literally stuttering in the
product space `S × BitMask`. -/
theorem pastMonitor_stutter_idempotent {S : Type} (e : BoolPastExpr S) (s : S) :
    ∀ off (prev base : BitMask),
      ((stepPastAt off (initPastAt off base s e).1 base s e).2 = (initPastAt off base s e).2 ∧
        ∀ k, off ≤ k → k < off + e.numBits →
          (stepPastAt off (initPastAt off base s e).1 base s e).1 k =
            (initPastAt off base s e).1 k) ∧
      ((stepPastAt off (stepPastAt off prev base s e).1 base s e).2 =
          (stepPastAt off prev base s e).2 ∧
        ∀ k, off ≤ k → k < off + e.numBits →
          (stepPastAt off (stepPastAt off prev base s e).1 base s e).1 k =
            (stepPastAt off prev base s e).1 k) := by
  induction e with
  | pred p =>
    intro off prev base
    exact ⟨⟨rfl, fun _ _ h => by simp [BoolPastExpr.numBits] at h; omega⟩,
           ⟨rfl, fun _ _ h => by simp [BoolPastExpr.numBits] at h; omega⟩⟩
  | not e ih =>
    intro off prev base
    rcases ih off prev base with ⟨⟨hv0, hm0⟩, ⟨hv1, hm1⟩⟩
    exact ⟨⟨by simp [initPastAt, stepPastAt, hv0], hm0⟩,
           ⟨by simp [stepPastAt, hv1], hm1⟩⟩
  | and e₁ e₂ ih1 ih2 =>
    intro off prev base
    rcases (ih1 off prev base).1 with ⟨hv01, hm01⟩
    have hInitFrame1 : ∀ k, off ≤ k → k < off + e₁.numBits →
        (initPastAt off base s (.and e₁ e₂)).1 k = (initPastAt off base s e₁).1 k := by
      intro k _ h2
      simp only [initPastAt]
      exact initPastAt_frame (off + e₁.numBits) _ s e₂ k (Or.inl h2)
    rcases stepPastAt_indep off (initPastAt off base s (.and e₁ e₂)).1 (initPastAt off base s e₁).1
      base base s e₁ hInitFrame1 with ⟨hveq1, hmeq1⟩
    rcases (ih2 (off + e₁.numBits) prev (initPastAt off base s e₁).1).1 with ⟨hv02, hm02⟩
    rcases stepPastAt_indep (off + e₁.numBits)
      (initPastAt off base s (.and e₁ e₂)).1
      (initPastAt (off + e₁.numBits) (initPastAt off base s e₁).1 s e₂).1
      (stepPastAt off (initPastAt off base s (.and e₁ e₂)).1 base s e₁).1
      (initPastAt off base s e₁).1 s e₂ (fun _ _ _ => rfl) with ⟨hveq2, hmeq2⟩
    simp only [initPastAt] at hveq1 hmeq1 hveq2 hmeq2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp only [initPastAt, stepPastAt]
      rw [hveq1, hv01, hveq2, hv02]
    · intro k hlo hhi
      simp only [BoolPastExpr.numBits] at hhi
      by_cases hmid : k < off + e₁.numBits
      · simp only [initPastAt, stepPastAt]
        rw [stepPastAt_frame (off + e₁.numBits) _ _ s e₂ k (Or.inl hmid),
            initPastAt_frame (off + e₁.numBits) _ s e₂ k (Or.inl hmid),
            hmeq1 k hlo hmid, hm01 k hlo hmid]
      · simp only [initPastAt, stepPastAt]
        rw [hmeq2 k (by omega) (by omega), hm02 k (by omega) (by omega)]
    · rcases (ih1 off prev base).2 with ⟨hvs1, hms1⟩
      have hStepFrame1 : ∀ k, off ≤ k → k < off + e₁.numBits →
          (stepPastAt off prev base s (.and e₁ e₂)).1 k = (stepPastAt off prev base s e₁).1 k := by
        intro k _ h2
        simp only [stepPastAt]
        exact stepPastAt_frame (off + e₁.numBits) _ _ s e₂ k (Or.inl h2)
      rcases stepPastAt_indep off (stepPastAt off prev base s (.and e₁ e₂)).1
        (stepPastAt off prev base s e₁).1 base base s e₁ hStepFrame1 with ⟨hvse1, _⟩
      rcases (ih2 (off + e₁.numBits) prev (stepPastAt off prev base s e₁).1).2 with ⟨hvs2, _⟩
      rcases stepPastAt_indep (off + e₁.numBits)
        (stepPastAt off prev base s (.and e₁ e₂)).1
        (stepPastAt (off + e₁.numBits) prev (stepPastAt off prev base s e₁).1 s e₂).1
        (stepPastAt off (stepPastAt off prev base s (.and e₁ e₂)).1 base s e₁).1
        (stepPastAt off prev base s e₁).1 s e₂ (fun _ _ _ => rfl) with ⟨hvse2, _⟩
      simp only [stepPastAt] at hvse1 hvse2
      simp only [stepPastAt]
      rw [hvse1, hvs1, hvse2, hvs2]
    · rcases (ih1 off prev base).2 with ⟨_, hms1⟩
      have hStepFrame1 : ∀ k, off ≤ k → k < off + e₁.numBits →
          (stepPastAt off prev base s (.and e₁ e₂)).1 k = (stepPastAt off prev base s e₁).1 k := by
        intro k _ h2
        simp only [stepPastAt]
        exact stepPastAt_frame (off + e₁.numBits) _ _ s e₂ k (Or.inl h2)
      rcases stepPastAt_indep off (stepPastAt off prev base s (.and e₁ e₂)).1
        (stepPastAt off prev base s e₁).1 base base s e₁ hStepFrame1 with ⟨_, hmse1⟩
      rcases (ih2 (off + e₁.numBits) prev (stepPastAt off prev base s e₁).1).2 with ⟨_, hms2⟩
      rcases stepPastAt_indep (off + e₁.numBits)
        (stepPastAt off prev base s (.and e₁ e₂)).1
        (stepPastAt (off + e₁.numBits) prev (stepPastAt off prev base s e₁).1 s e₂).1
        (stepPastAt off (stepPastAt off prev base s (.and e₁ e₂)).1 base s e₁).1
        (stepPastAt off prev base s e₁).1 s e₂ (fun _ _ _ => rfl) with ⟨_, hmse2⟩
      simp only [stepPastAt] at hmse1 hmse2
      intro k hlo hhi
      simp only [BoolPastExpr.numBits] at hhi
      by_cases hmid : k < off + e₁.numBits
      · simp only [stepPastAt]
        rw [stepPastAt_frame (off + e₁.numBits) _ _ s e₂ k (Or.inl hmid),
            stepPastAt_frame (off + e₁.numBits) _ _ s e₂ k (Or.inl hmid),
            hmse1 k hlo hmid, hms1 k hlo hmid]
      · simp only [stepPastAt]
        rw [hmse2 k (by omega) (by omega), hms2 k (by omega) (by omega)]
  | or e₁ e₂ ih1 ih2 =>
    intro off prev base
    rcases (ih1 off prev base).1 with ⟨hv01, hm01⟩
    have hInitFrame1 : ∀ k, off ≤ k → k < off + e₁.numBits →
        (initPastAt off base s (.or e₁ e₂)).1 k = (initPastAt off base s e₁).1 k := by
      intro k _ h2
      simp only [initPastAt]
      exact initPastAt_frame (off + e₁.numBits) _ s e₂ k (Or.inl h2)
    rcases stepPastAt_indep off (initPastAt off base s (.or e₁ e₂)).1 (initPastAt off base s e₁).1
      base base s e₁ hInitFrame1 with ⟨hveq1, hmeq1⟩
    rcases (ih2 (off + e₁.numBits) prev (initPastAt off base s e₁).1).1 with ⟨hv02, hm02⟩
    rcases stepPastAt_indep (off + e₁.numBits)
      (initPastAt off base s (.or e₁ e₂)).1
      (initPastAt (off + e₁.numBits) (initPastAt off base s e₁).1 s e₂).1
      (stepPastAt off (initPastAt off base s (.or e₁ e₂)).1 base s e₁).1
      (initPastAt off base s e₁).1 s e₂ (fun _ _ _ => rfl) with ⟨hveq2, hmeq2⟩
    rcases (ih1 off prev base).2 with ⟨hvs1, hms1⟩
    have hStepFrame1 : ∀ k, off ≤ k → k < off + e₁.numBits →
        (stepPastAt off prev base s (.or e₁ e₂)).1 k = (stepPastAt off prev base s e₁).1 k := by
      intro k _ h2
      simp only [stepPastAt]
      exact stepPastAt_frame (off + e₁.numBits) _ _ s e₂ k (Or.inl h2)
    rcases stepPastAt_indep off (stepPastAt off prev base s (.or e₁ e₂)).1
      (stepPastAt off prev base s e₁).1 base base s e₁ hStepFrame1 with ⟨hvse1, hmse1⟩
    rcases (ih2 (off + e₁.numBits) prev (stepPastAt off prev base s e₁).1).2 with ⟨hvs2, hms2⟩
    rcases stepPastAt_indep (off + e₁.numBits)
      (stepPastAt off prev base s (.or e₁ e₂)).1
      (stepPastAt (off + e₁.numBits) prev (stepPastAt off prev base s e₁).1 s e₂).1
      (stepPastAt off (stepPastAt off prev base s (.or e₁ e₂)).1 base s e₁).1
      (stepPastAt off prev base s e₁).1 s e₂ (fun _ _ _ => rfl) with ⟨hvse2, hmse2⟩
    simp only [initPastAt, stepPastAt] at hveq1 hmeq1 hveq2 hmeq2 hvse1 hmse1 hvse2 hmse2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp only [initPastAt, stepPastAt]; rw [hveq1, hv01, hveq2, hv02]
    · intro k hlo hhi
      simp only [BoolPastExpr.numBits] at hhi
      by_cases hmid : k < off + e₁.numBits
      · simp only [initPastAt, stepPastAt]
        rw [stepPastAt_frame (off + e₁.numBits) _ _ s e₂ k (Or.inl hmid),
            initPastAt_frame (off + e₁.numBits) _ s e₂ k (Or.inl hmid),
            hmeq1 k hlo hmid, hm01 k hlo hmid]
      · simp only [initPastAt, stepPastAt]
        rw [hmeq2 k (by omega) (by omega), hm02 k (by omega) (by omega)]
    · simp only [stepPastAt]; rw [hvse1, hvs1, hvse2, hvs2]
    · intro k hlo hhi
      simp only [BoolPastExpr.numBits] at hhi
      by_cases hmid : k < off + e₁.numBits
      · simp only [stepPastAt]
        rw [stepPastAt_frame (off + e₁.numBits) _ _ s e₂ k (Or.inl hmid),
            stepPastAt_frame (off + e₁.numBits) _ _ s e₂ k (Or.inl hmid),
            hmse1 k hlo hmid, hms1 k hlo hmid]
      · simp only [stepPastAt]
        rw [hmse2 k (by omega) (by omega), hms2 k (by omega) (by omega)]
  | once e ih =>
    intro off prev base
    rcases ih off prev base with ⟨⟨hv0, hm0⟩, ⟨hv1, hm1⟩⟩
    have hInitSub : ∀ k, off ≤ k → k < off + e.numBits →
        (initPastAt off base s (.once e)).1 k = (initPastAt off base s e).1 k := by
      intro k _ h2
      have hne : k ≠ off + e.numBits := by omega
      simp [initPastAt, BitMask.set, hne]
    rcases stepPastAt_indep off (initPastAt off base s (.once e)).1 (initPastAt off base s e).1
      base base s e hInitSub with ⟨hve0, hme0⟩
    have hStepSub : ∀ k, off ≤ k → k < off + e.numBits →
        (stepPastAt off prev base s (.once e)).1 k = (stepPastAt off prev base s e).1 k := by
      intro k _ h2
      have hne : k ≠ off + e.numBits := by omega
      simp [stepPastAt, BitMask.set, hne]
    rcases stepPastAt_indep off (stepPastAt off prev base s (.once e)).1 (stepPastAt off prev base s e).1
      base base s e hStepSub with ⟨hve1, hme1⟩
    simp only [initPastAt, stepPastAt] at hve0 hme0 hve1 hme1
    have hOrSelf : ∀ b : Bool, (b || b) = b := fun b => by cases b <;> rfl
    have hOrAbs : ∀ v old : Bool, (v || (v || old)) = (v || old) := fun v old => by
      cases v <;> cases old <;> rfl
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp only [initPastAt, stepPastAt, BitMask.set, ↓reduceIte]
      rw [hve0, hv0, hOrSelf]
    · intro k hlo hhi
      simp only [BoolPastExpr.numBits] at hhi
      by_cases heq : k = off + e.numBits
      · subst heq; simp only [initPastAt, stepPastAt, BitMask.set, ↓reduceIte]; rw [hve0, hv0, hOrSelf]
      · simp only [initPastAt, stepPastAt, BitMask.set, heq, ↓reduceIte]
        rw [hme0 k hlo (by omega), hm0 k hlo (by omega)]
    · simp only [stepPastAt, BitMask.set, ↓reduceIte]
      rw [hve1, hv1, hOrAbs]
    · intro k hlo hhi
      simp only [BoolPastExpr.numBits] at hhi
      by_cases heq : k = off + e.numBits
      · subst heq; simp only [stepPastAt, BitMask.set, ↓reduceIte]; rw [hve1, hv1, hOrAbs]
      · simp only [stepPastAt, BitMask.set, heq, ↓reduceIte]
        rw [hme1 k hlo (by omega), hm1 k hlo (by omega)]
  | historically e ih =>
    intro off prev base
    rcases ih off prev base with ⟨⟨hv0, hm0⟩, ⟨hv1, hm1⟩⟩
    have hInitSub : ∀ k, off ≤ k → k < off + e.numBits →
        (initPastAt off base s (.historically e)).1 k = (initPastAt off base s e).1 k := by
      intro k _ h2
      have hne : k ≠ off + e.numBits := by omega
      simp [initPastAt, BitMask.set, hne]
    rcases stepPastAt_indep off (initPastAt off base s (.historically e)).1 (initPastAt off base s e).1
      base base s e hInitSub with ⟨hve0, hme0⟩
    have hStepSub : ∀ k, off ≤ k → k < off + e.numBits →
        (stepPastAt off prev base s (.historically e)).1 k = (stepPastAt off prev base s e).1 k := by
      intro k _ h2
      have hne : k ≠ off + e.numBits := by omega
      simp [stepPastAt, BitMask.set, hne]
    rcases stepPastAt_indep off (stepPastAt off prev base s (.historically e)).1
      (stepPastAt off prev base s e).1 base base s e hStepSub with ⟨hve1, hme1⟩
    simp only [initPastAt, stepPastAt] at hve0 hme0 hve1 hme1
    have hAndSelf : ∀ b : Bool, (b && b) = b := fun b => by cases b <;> rfl
    have hAndAbs : ∀ v old : Bool, (v && (v && old)) = (v && old) := fun v old => by
      cases v <;> cases old <;> rfl
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp only [initPastAt, stepPastAt, BitMask.set, ↓reduceIte]
      rw [hve0, hv0, hAndSelf]
    · intro k hlo hhi
      simp only [BoolPastExpr.numBits] at hhi
      by_cases heq : k = off + e.numBits
      · subst heq; simp only [initPastAt, stepPastAt, BitMask.set, ↓reduceIte]; rw [hve0, hv0, hAndSelf]
      · simp only [initPastAt, stepPastAt, BitMask.set, heq, ↓reduceIte]
        rw [hme0 k hlo (by omega), hm0 k hlo (by omega)]
    · simp only [stepPastAt, BitMask.set, ↓reduceIte]
      rw [hve1, hv1, hAndAbs]
    · intro k hlo hhi
      simp only [BoolPastExpr.numBits] at hhi
      by_cases heq : k = off + e.numBits
      · subst heq; simp only [stepPastAt, BitMask.set, ↓reduceIte]; rw [hve1, hv1, hAndAbs]
      · simp only [stepPastAt, BitMask.set, heq, ↓reduceIte]
        rw [hme1 k hlo (by omega), hm1 k hlo (by omega)]
  | since e₁ e₂ ih1 ih2 =>
    intro off prev base
    rcases (ih1 off prev base).1 with ⟨hv01, hm01⟩
    rcases (ih2 (off + e₁.numBits) prev (initPastAt off base s e₁).1).1 with ⟨hv02, hm02⟩
    have hInitSub1 : ∀ k, off ≤ k → k < off + e₁.numBits →
        (initPastAt off base s (.since e₁ e₂)).1 k = (initPastAt off base s e₁).1 k := by
      intro k _ h2
      have hne : k ≠ off + e₁.numBits + e₂.numBits := by omega
      simp only [initPastAt, BitMask.set, hne, ↓reduceIte]
      exact initPastAt_frame (off + e₁.numBits) _ s e₂ k (Or.inl h2)
    have hInitSub2 : ∀ k, off + e₁.numBits ≤ k → k < off + e₁.numBits + e₂.numBits →
        (initPastAt off base s (.since e₁ e₂)).1 k =
          (initPastAt (off + e₁.numBits) (initPastAt off base s e₁).1 s e₂).1 k := by
      intro k _ h2
      have hne : k ≠ off + e₁.numBits + e₂.numBits := by omega
      simp [initPastAt, BitMask.set, hne]
    rcases stepPastAt_indep off (initPastAt off base s (.since e₁ e₂)).1
      (initPastAt off base s e₁).1 base base s e₁ hInitSub1 with ⟨hve01, hme01⟩
    rcases stepPastAt_indep (off + e₁.numBits) (initPastAt off base s (.since e₁ e₂)).1
      (initPastAt (off + e₁.numBits) (initPastAt off base s e₁).1 s e₂).1
      (stepPastAt off (initPastAt off base s (.since e₁ e₂)).1 base s e₁).1
      (initPastAt off base s e₁).1 s e₂ hInitSub2 with ⟨hve02, hme02⟩
    rcases (ih1 off prev base).2 with ⟨hvs1, hms1⟩
    rcases (ih2 (off + e₁.numBits) prev (stepPastAt off prev base s e₁).1).2 with ⟨hvs2, hms2⟩
    have hStepSub1 : ∀ k, off ≤ k → k < off + e₁.numBits →
        (stepPastAt off prev base s (.since e₁ e₂)).1 k = (stepPastAt off prev base s e₁).1 k := by
      intro k _ h2
      have hne : k ≠ off + e₁.numBits + e₂.numBits := by omega
      simp only [stepPastAt, BitMask.set, hne, ↓reduceIte]
      exact stepPastAt_frame (off + e₁.numBits) _ _ s e₂ k (Or.inl h2)
    have hStepSub2 : ∀ k, off + e₁.numBits ≤ k → k < off + e₁.numBits + e₂.numBits →
        (stepPastAt off prev base s (.since e₁ e₂)).1 k =
          (stepPastAt (off + e₁.numBits) prev (stepPastAt off prev base s e₁).1 s e₂).1 k := by
      intro k _ h2
      have hne : k ≠ off + e₁.numBits + e₂.numBits := by omega
      simp [stepPastAt, BitMask.set, hne]
    rcases stepPastAt_indep off (stepPastAt off prev base s (.since e₁ e₂)).1
      (stepPastAt off prev base s e₁).1 base base s e₁ hStepSub1 with ⟨hvse1, hmse1⟩
    rcases stepPastAt_indep (off + e₁.numBits) (stepPastAt off prev base s (.since e₁ e₂)).1
      (stepPastAt (off + e₁.numBits) prev (stepPastAt off prev base s e₁).1 s e₂).1
      (stepPastAt off (stepPastAt off prev base s (.since e₁ e₂)).1 base s e₁).1
      (stepPastAt off prev base s e₁).1 s e₂ hStepSub2 with ⟨hvse2, hmse2⟩
    simp only [initPastAt, stepPastAt] at hve01 hme01 hve02 hme02 hvse1 hmse1 hvse2 hmse2
    have hSinceInit : ∀ v₁ v₂ : Bool, (v₂ || (v₁ && v₂)) = v₂ := fun v₁ v₂ => by
      cases v₁ <;> cases v₂ <;> rfl
    have hSinceAbs : ∀ v₁ v₂ old : Bool,
        (v₂ || (v₁ && (v₂ || (v₁ && old)))) = (v₂ || (v₁ && old)) := fun v₁ v₂ old => by
      cases v₁ <;> cases v₂ <;> cases old <;> rfl
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp only [initPastAt, stepPastAt, BitMask.set, ↓reduceIte]
      rw [hve01, hv01, hve02, hv02, hSinceInit]
    · intro k hlo hhi
      simp only [BoolPastExpr.numBits] at hhi
      by_cases heq : k = off + e₁.numBits + e₂.numBits
      · subst heq; simp only [initPastAt, stepPastAt, BitMask.set, ↓reduceIte]
        rw [hve01, hv01, hve02, hv02, hSinceInit]
      · simp only [initPastAt, stepPastAt, BitMask.set, heq, ↓reduceIte]
        by_cases hmid : k < off + e₁.numBits
        · rw [stepPastAt_frame (off + e₁.numBits) _ _ s e₂ k (Or.inl hmid),
              initPastAt_frame (off + e₁.numBits) _ s e₂ k (Or.inl hmid),
              hme01 k hlo hmid, hm01 k hlo hmid]
        · rw [hme02 k (by omega) (by omega), hm02 k (by omega) (by omega)]
    · simp only [stepPastAt, BitMask.set, ↓reduceIte]
      rw [hvse1, hvs1, hvse2, hvs2, hSinceAbs]
    · intro k hlo hhi
      simp only [BoolPastExpr.numBits] at hhi
      by_cases heq : k = off + e₁.numBits + e₂.numBits
      · subst heq; simp only [stepPastAt, BitMask.set, ↓reduceIte]
        rw [hvse1, hvs1, hvse2, hvs2, hSinceAbs]
      · simp only [stepPastAt, BitMask.set, heq, ↓reduceIte]
        by_cases hmid : k < off + e₁.numBits
        · rw [stepPastAt_frame (off + e₁.numBits) _ _ s e₂ k (Or.inl hmid),
              stepPastAt_frame (off + e₁.numBits) _ _ s e₂ k (Or.inl hmid),
              hmse1 k hlo hmid, hms1 k hlo hmid]
        · rw [hmse2 k (by omega) (by omega), hms2 k (by omega) (by omega)]

end TypedTLA
