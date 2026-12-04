/-!
# Typed TLA: Least Fixed Points of State Sets on Finite State Spaces

The checks of v0.13's branching-time, bounded and qualitative-probability operators all
compute a set of states as the limit of `⊥, F ⊥, F (F ⊥), ...` for a monotone `F`, the way
the engine iterates a backward search until nothing changes. This file proves, once, what
each of those checks relies on:

- `iterate_mono`: the iterates grow,
- `iterate_le_prefix`: every iterate lies below every pre-fixed point of `F`,
- **`iterate_stable` (stabilization):** on a state space that a list of `N` states covers,
  the `N`-th iterate is a fixed point: the search stops after at most `N` rounds,
- `lfp_fixed`, `lfp_least`, `lfp_iff_exists`: so `lfp F`, the `N`-th iterate, is the least
  fixed point, and holds of a state iff some iterate does.

Sets of states are predicates `S → Prop`; counting uses classical decidability, so the
results hold of any decidable implementation, which computes the same sets.
-/

namespace TypedTLA

open Classical

/-- A finite state space: a list that holds every state (duplicates allowed). -/
structure FiniteStates (S : Type) where
  states : List S
  complete : ∀ s, s ∈ states

/-- A monotone transformer of state sets. -/
def MonotoneSet {S : Type} (F : (S → Prop) → (S → Prop)) : Prop :=
  ∀ X Y : S → Prop, (∀ s, X s → Y s) → ∀ s, F X s → F Y s

/-- The iterates `F^n ⊥`. -/
def iterate {S : Type} (F : (S → Prop) → (S → Prop)) : Nat → (S → Prop)
  | 0 => fun _ => False
  | n + 1 => F (iterate F n)

theorem iterate_succ_le {S : Type} {F : (S → Prop) → (S → Prop)} (hF : MonotoneSet F) :
    ∀ n s, iterate F n s → iterate F (n + 1) s := by
  intro n
  induction n with
  | zero => intro s h; exact False.elim h
  | succ n ih => intro s h; exact hF _ _ ih s h

theorem iterate_mono {S : Type} {F : (S → Prop) → (S → Prop)} (hF : MonotoneSet F)
    {n m : Nat} (hnm : n ≤ m) : ∀ s, iterate F n s → iterate F m s := by
  induction hnm with
  | refl => intro s h; exact h
  | step _ ih => intro s h; exact iterate_succ_le hF _ s (ih s h)

/-- Every iterate lies below every pre-fixed point `F Z ⊆ Z`. -/
theorem iterate_le_prefix {S : Type} {F : (S → Prop) → (S → Prop)} (hF : MonotoneSet F)
    {Z : S → Prop} (hZ : ∀ s, F Z s → Z s) : ∀ n s, iterate F n s → Z s := by
  intro n
  induction n with
  | zero => intro s h; exact False.elim h
  | succ n ih => intro s h; exact hZ s (hF _ _ ih s h)

/-- The number of entries of `l` in `X`. -/
noncomputable def countIn {S : Type} : List S → (S → Prop) → Nat
  | [], _ => 0
  | a :: l, X => (if X a then 1 else 0) + countIn l X

theorem countIn_le_length {S : Type} (l : List S) (X : S → Prop) :
    countIn l X ≤ l.length := by
  induction l with
  | nil => simp [countIn]
  | cons a l ih => simp only [countIn, List.length_cons]; split <;> omega

theorem countIn_mono {S : Type} (l : List S) {X Y : S → Prop} (h : ∀ s, X s → Y s) :
    countIn l X ≤ countIn l Y := by
  induction l with
  | nil => simp [countIn]
  | cons a l ih =>
    simp only [countIn]
    by_cases hx : X a
    · simp [hx, h a hx]; omega
    · simp only [hx, ite_false]; split <;> omega

/-- A larger set with an entry of `l` the smaller one lacks counts more. -/
theorem countIn_strict {S : Type} (l : List S) {X Y : S → Prop} (h : ∀ s, X s → Y s)
    {a : S} (ha : a ∈ l) (hy : Y a) (hx : ¬ X a) : countIn l X < countIn l Y := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    simp only [countIn]
    have hmono := countIn_mono l h
    rcases List.mem_cons.mp ha with rfl | hl
    · simp [hx, hy]; omega
    · have := ih hl
      by_cases hxb : X b
      · simp [hxb, h b hxb]; omega
      · simp only [hxb, ite_false]; split <;> omega

/-- **Stabilization.** On a state space covered by `N` states, some round `n ≤ N` adds no
state: the `(n+1)`-th iterate lies within the `n`-th. -/
theorem iterate_stabilizes {S : Type} (fs : FiniteStates S) {F : (S → Prop) → (S → Prop)}
    (hF : MonotoneSet F) :
    ∃ n, n ≤ fs.states.length ∧ ∀ s, iterate F (n + 1) s → iterate F n s := by
  refine Classical.byContradiction fun hno => ?_
  have hgrow : ∀ n, n ≤ fs.states.length + 1 → n ≤ countIn fs.states (iterate F n) := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have hne : ¬ ∀ s, iterate F (n + 1) s → iterate F n s :=
        fun hall => hno ⟨n, by omega, hall⟩
      rcases Classical.not_forall.mp hne with ⟨a, ha⟩
      have ha' : iterate F (n + 1) a ∧ ¬ iterate F n a := by
        by_cases h1 : iterate F (n + 1) a
        · exact ⟨h1, fun h2 => ha fun _ => h2⟩
        · exact False.elim (ha fun h => False.elim (h1 h))
      have := countIn_strict fs.states (iterate_succ_le hF n) (fs.complete a) ha'.1 ha'.2
      have := ih (by omega)
      omega
  have h1 := hgrow (fs.states.length + 1) (Nat.le_refl _)
  have h2 := countIn_le_length fs.states (iterate F (fs.states.length + 1))
  omega

/-- Once a round adds nothing, no later round does. -/
theorem iterate_stable_from {S : Type} {F : (S → Prop) → (S → Prop)} (hF : MonotoneSet F)
    {n : Nat} (hn : ∀ s, iterate F (n + 1) s → iterate F n s) :
    ∀ m, n ≤ m → ∀ s, iterate F m s → iterate F n s := by
  intro m hm
  induction hm with
  | refl => intro s h; exact h
  | @step m hnm ih =>
    intro s h
    -- `F^(m+1) ⊥ = F (F^m ⊥) ⊆ F (F^n ⊥) = F^(n+1) ⊥ ⊆ F^n ⊥`.
    exact hn s (hF _ _ ih s h)

/-- The least fixed point, as the engine computes it: `|S|` rounds from `⊥`. -/
def lfp {S : Type} (fs : FiniteStates S) (F : (S → Prop) → (S → Prop)) : S → Prop :=
  iterate F fs.states.length

/-- Every iterate lies within `lfp F`. -/
theorem iterate_le_lfp {S : Type} (fs : FiniteStates S) {F : (S → Prop) → (S → Prop)}
    (hF : MonotoneSet F) : ∀ n s, iterate F n s → lfp fs F s := by
  intro n s h
  rcases iterate_stabilizes fs hF with ⟨k, hk, hstab⟩
  have hk' := iterate_stable_from hF hstab
  have hin : iterate F k s := by
    by_cases hnk : n ≤ k
    · exact iterate_mono hF hnk s h
    · exact hk' n (by omega) s h
  exact iterate_mono hF hk s hin

theorem lfp_iff_exists {S : Type} (fs : FiniteStates S) {F : (S → Prop) → (S → Prop)}
    (hF : MonotoneSet F) (s : S) : lfp fs F s ↔ ∃ n, iterate F n s :=
  ⟨fun h => ⟨_, h⟩, fun ⟨n, h⟩ => iterate_le_lfp fs hF n s h⟩

/-- **`lfp F` is a fixed point.** -/
theorem lfp_fixed {S : Type} (fs : FiniteStates S) {F : (S → Prop) → (S → Prop)}
    (hF : MonotoneSet F) (s : S) : F (lfp fs F) s ↔ lfp fs F s := by
  constructor
  · intro h
    have : iterate F (fs.states.length + 1) s := h
    exact iterate_le_lfp fs hF _ s this
  · intro h
    exact iterate_succ_le hF _ s h

/-- **`lfp F` is the least pre-fixed point.** -/
theorem lfp_least {S : Type} (fs : FiniteStates S) {F : (S → Prop) → (S → Prop)}
    (hF : MonotoneSet F) {Z : S → Prop} (hZ : ∀ s, F Z s → Z s) : ∀ s, lfp fs F s → Z s :=
  iterate_le_prefix hF hZ _

end TypedTLA
