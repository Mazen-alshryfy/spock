import TypedTLA.Branching

/-!
# Typed TLA: Soundness and Completeness of Fair-Cycle Search on Finite Graphs (RFD0006)

In `spock check` (RFD0006), liveness verification reduces `¬ Φ` to a Büchi acceptance
condition `accept : S → Prop` on the finite product graph and searches (via Tarjan SCCs)
for either:
1. a **reachable fair deadlock** `d` (`ReachableFrom M.next s₀ d`, `accept d`,
   `¬ Enabled M.next d` — or more generally stuttering forever at `d` with no `WF`/`SF`
   action enabled at `d`), or
2. a **reachable fair cycle** (a non-empty closed chain of non-stuttering edges
   `e₀, ..., e_{L-1}` reachable from `s₀`, visiting an `accept` state, satisfying every
   `WeakFair A` via `(∃ u ∈ cycle, ¬ Enabled A u) ∨ (∃ (u, v) ∈ cycle, NonStutterStep A u v)`
   and every `StrongFair A` via `(∀ u ∈ cycle, ¬ Enabled A u) ∨ (∃ (u, v) ∈ cycle, NonStutterStep A u v)`).

This file proves **both soundness and completeness (`fairBuchi_iff_fairCycleWitness`)**
over any finite state space (`FiniteStates S`), with zero `sorry` and zero external libraries.
-/

namespace TypedTLA

open Classical

/-! ## Finite Fair-Deadlock and Fair-Cycle Witnesses -/

/-- Consecutive edges in `es` chain (`e_i.2 = e_{i+1}.1`). -/
def IsEdgeChain {S : Type} : List (S × S) → Prop
  | [] | [_] => True
  | e₁ :: e₂ :: rest => e₁.2 = e₂.1 ∧ IsEdgeChain (e₂ :: rest)

/-- A non-empty closed cycle of non-stuttering `M.next` transitions. -/
structure ClosedCycle {S : Type} (M : TransitionSystem S) (edges : List (S × S)) : Prop where
  nonempty : edges ≠ []
  valid_edges : ∀ e ∈ edges, NonStutterStep M.next e.1 e.2
  chain : IsEdgeChain edges
  closed : (edges.getLast nonempty).2 = (edges.head nonempty).1

/-- A state `d` can stutter forever fairly while satisfying `accept`:
`accept d` holds and no `WF` or `SF` action is enabled at `d`. -/
def FairStutterState {S : Type} (wfList sfList : List (S → S → Prop))
    (accept : S → Prop) (d : S) : Prop :=
  accept d ∧ (∀ A ∈ wfList, ¬ Enabled A d) ∧ (∀ A ∈ sfList, ¬ Enabled A d)

/-- Emerson–Lei / RFD0006 fairness conditions on a finite `ClosedCycle`. -/
def CycleSatisfiesFairness {S : Type} (wfList sfList : List (S → S → Prop))
    (accept : S → Prop) (edges : List (S × S)) : Prop :=
  (∃ e ∈ edges, accept e.1) ∧
  (∀ A ∈ wfList,
    (∃ e ∈ edges, ¬ Enabled A e.1) ∨ (∃ e ∈ edges, NonStutterStep A e.1 e.2)) ∧
  (∀ A ∈ sfList,
    (∀ e ∈ edges, ¬ Enabled A e.1) ∨ (∃ e ∈ edges, NonStutterStep A e.1 e.2))

/-- Finite witness for `ValidFrom M s₀ σ ∧ WF(wfList) ∧ SF(sfList) ∧ □◇accept`:
either a reachable fair stutter state or a reachable fair closed cycle. -/
def FairCycleWitness {S : Type} (M : TransitionSystem S)
    (wfList sfList : List (S → S → Prop)) (accept : S → Prop) (s₀ : S) : Prop :=
  (∃ d, ReachableFrom M.next s₀ d ∧ FairStutterState wfList sfList accept d) ∨
  (∃ edges, ∃ h : ClosedCycle M edges,
    ReachableFrom M.next s₀ (edges.head h.nonempty).1 ∧
    CycleSatisfiesFairness wfList sfList accept edges)

/-- Semantic existence of a fair infinite behavior from `s₀` visiting `accept` infinitely often. -/
def HasFairAcceptingRun {S : Type} (M : TransitionSystem S)
    (wfList sfList : List (S → S → Prop)) (accept : S → Prop) (s₀ : S) : Prop :=
  ∃ σ, ValidFrom M s₀ σ ∧
    (∀ A ∈ wfList, WeakFair A σ) ∧
    (∀ A ∈ sfList, StrongFair A σ) ∧
    (∀ k, ∃ m, k ≤ m ∧ accept (σ m))

/-! ## Soundness: Every `FairCycleWitness` Induces an Infinite Fair Accepting Behavior -/

private theorem isEdgeChain_getElem {S : Type} : ∀ (es : List (S × S)) (i : Nat)
    (hi : i + 1 < es.length), IsEdgeChain es → (es[i]).2 = (es[i + 1]).1
  | [], _, hi, _ => by simp at hi
  | [_], _, hi, _ => by simp at hi
  | e₁ :: e₂ :: rest, 0, _, h => h.1
  | _ :: e₂ :: rest, i + 1, hi, h =>
    isEdgeChain_getElem (e₂ :: rest) i (by simp at hi ⊢; omega) h.2

private theorem head_eq_zero {α : Type} (xs : List α) (hne : xs ≠ [])
    (hpos : 0 < xs.length) : xs.head hne = xs[0] := by
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons _ _ => rfl

private theorem getLast_eq_last {α : Type} : ∀ (xs : List α) (hne : xs ≠ [])
    (hlast : xs.length - 1 < xs.length), xs.getLast hne = xs[xs.length - 1]
  | [], hne, _ => False.elim (hne rfl)
  | [_], _, _ => rfl
  | _ :: b :: rest, _, _ => by
    have h := getLast_eq_last (b :: rest) (List.cons_ne_nil b rest) (by simp)
    simpa using h

private theorem getElem_congr_idx {α : Type} (xs : List α) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (h : i = j) :
    xs[i]'hi = xs[j]'hj := by
  subst h; rfl

private theorem head_congr {α : Type} {xs ys : List α}
    (hx : xs ≠ []) (hy : ys ≠ []) (h : xs = ys) :
    xs.head hx = ys.head hy := by
  subst h; rfl

private theorem getLast_congr {α : Type} {xs ys : List α}
    (hx : xs ≠ []) (hy : ys ≠ []) (h : xs = ys) :
    xs.getLast hx = ys.getLast hy := by
  subst h; rfl

private theorem head_append_left {α : Type} : ∀ (xs ys : List α) (hx : xs ≠ [])
    (hxy : xs ++ ys ≠ []), (xs ++ ys).head hxy = xs.head hx
  | [], _, hx, _ => False.elim (hx rfl)
  | _ :: _, _, _, _ => rfl

private theorem getLast_snoc_eq {α : Type} : ∀ (xs : List α) (e : α)
    (hne : xs ++ [e] ≠ []), (xs ++ [e]).getLast hne = e
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | _ :: b :: rest, e, _ => by
    have h := getLast_snoc_eq (b :: rest) e (by simp)
    simpa using h

/-- Periodic infinite behavior repeating a non-empty `ClosedCycle`. -/
def periodicCycleBehavior {S : Type} (edges : List (S × S)) (hne : edges ≠ []) : Behavior S :=
  fun i => (edges[i % edges.length]'(Nat.mod_lt i (List.length_pos_iff.mpr hne))).1

private theorem periodicCycle_step_eq_edge {S : Type} {M : TransitionSystem S}
    {edges : List (S × S)} (hc : ClosedCycle M edges) (i : Nat) :
    (periodicCycleBehavior edges hc.nonempty i,
     periodicCycleBehavior edges hc.nonempty (i + 1)) =
      edges[i % edges.length]'(Nat.mod_lt i (List.length_pos_iff.mpr hc.nonempty)) := by
  have hpos : 0 < edges.length := List.length_pos_iff.mpr hc.nonempty
  let L := edges.length
  let r := i % L
  have hrLt : r < L := Nat.mod_lt i hpos
  have hDiv := Nat.div_add_mod i L
  by_cases hlt1 : r + 1 < L
  · have hmod1 : (i + 1) % L = r + 1 := by
      have heq : i + 1 = (r + 1) + L * (i / L) := by omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt1]
    have hchain := isEdgeChain_getElem edges r hlt1 hc.chain
    apply Prod.ext
    · rfl
    · simp only [periodicCycleBehavior]
      rw [getElem_congr_idx edges _ hlt1 hmod1]
      exact hchain.symm
  · have hrLast : r = L - 1 := by omega
    have hmod0 : (i + 1) % L = 0 := by
      have heq : i + 1 = 0 + L * (i / L + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.zero_mod]
    have hclosed := hc.closed
    rw [getLast_eq_last edges hc.nonempty (by omega),
        head_eq_zero edges hc.nonempty hpos] at hclosed
    apply Prod.ext
    · rfl
    · simp only [periodicCycleBehavior]
      rw [getElem_congr_idx edges _ hpos hmod0,
          getElem_congr_idx edges hrLt (by omega) hrLast]
      exact hclosed.symm

private theorem extend_reachable_fairRun {S : Type} {M : TransitionSystem S}
    {wfList sfList : List (S → S → Prop)} {accept : S → Prop} {s₀ u : S}
    (hReach : ReachableFrom M.next s₀ u)
    (hRunU : HasFairAcceptingRun M wfList sfList accept u) :
    HasFairAcceptingRun M wfList sfList accept s₀ := by
  induction hReach with
  | refl _ => exact hRunU
  | @step a b _ hab _ ih =>
    rcases ih hRunU with ⟨σ, hVal, hWF, hSF, hAcc⟩
    refine ⟨consBehavior a σ, validFrom_cons (Or.inl hab) hVal,
      fun A hA => weakFair_cons a (hWF A hA),
      fun A hA => strongFair_cons a (hSF A hA),
      fun k => ?_⟩
    rcases hAcc k with ⟨m, hkm, hm⟩
    exact ⟨m + 1, by omega, hm⟩

theorem fairCycleWitness_sound {S : Type} {M : TransitionSystem S}
    {wfList sfList : List (S → S → Prop)} {accept : S → Prop} {s₀ : S}
    (hw : FairCycleWitness M wfList sfList accept s₀) :
    HasFairAcceptingRun M wfList sfList accept s₀ := by
  rcases hw with ⟨d, hReach, hAcc, hWFd, hSFd⟩ | ⟨edges, hc, hReach, hAcc, hWFc, hSFc⟩
  · refine extend_reachable_fairRun hReach ⟨constBehavior d, constBehavior_validFrom M d,
      fun A hA => Or.inl fun k => ⟨k, Nat.le_refl k, hWFd A hA⟩,
      fun A hA => Or.inl ⟨0, fun _ _ => hSFd A hA⟩,
      fun k => ⟨k, Nat.le_refl k, hAcc⟩⟩
  · apply extend_reachable_fairRun hReach
    let L := edges.length
    have hpos : 0 < L := List.length_pos_iff.mpr hc.nonempty
    let τ := periodicCycleBehavior edges hc.nonempty
    -- Helper: every index `j < L` is hit at some `m ≥ k` with `m % L = j`!
    have hHitIdx : ∀ k (j : Nat), j < L → ∃ m, k ≤ m ∧ m % L = j := by
      intro k j hj
      refine ⟨j + L * (k + 1), ?_, ?_⟩
      · have hge : k + 1 ≤ L * (k + 1) := by
          have := Nat.mul_le_mul_right (k + 1) hpos
          simpa using this
        omega
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    have hVal : ValidFrom M (edges.head hc.nonempty).1 τ := by
      refine ⟨?_, fun i => ?_⟩
      · simp only [τ, periodicCycleBehavior]
        rw [getElem_congr_idx edges _ hpos (Nat.zero_mod L),
            head_eq_zero edges hc.nonempty hpos]
      · have hedge := periodicCycle_step_eq_edge hc i
        have hmem : edges[i % L]'(Nat.mod_lt i hpos) ∈ edges := List.getElem_mem _
        have hns := hc.valid_edges _ hmem
        rw [← hedge] at hns
        exact Or.inl hns.1
    refine ⟨τ, hVal, ?_, ?_, ?_⟩
    · intro A hA
      rcases hWFc A hA with ⟨e, heMem, hDis⟩ | ⟨e, heMem, hStep⟩
      · left; intro k
        rcases List.getElem_of_mem heMem with ⟨j, hj, rfl⟩
        rcases hHitIdx k j hj with ⟨m, hkm, hmMod⟩
        refine ⟨m, hkm, ?_⟩
        simp only [τ, periodicCycleBehavior]
        rw [getElem_congr_idx edges _ hj hmMod]; exact hDis
      · right; intro k
        rcases List.getElem_of_mem heMem with ⟨j, hj, rfl⟩
        rcases hHitIdx k j hj with ⟨m, hkm, hmMod⟩
        refine ⟨m, hkm, ?_⟩
        have hedge := periodicCycle_step_eq_edge hc m
        rw [getElem_congr_idx edges _ hj hmMod] at hedge
        rw [← hedge] at hStep; exact hStep
    · intro A hA
      rcases hSFc A hA with hAllDis | ⟨e, heMem, hStep⟩
      · left; refine ⟨0, fun m _ => ?_⟩
        exact hAllDis _ (List.getElem_mem _)
      · right; intro k
        rcases List.getElem_of_mem heMem with ⟨j, hj, rfl⟩
        rcases hHitIdx k j hj with ⟨m, hkm, hmMod⟩
        refine ⟨m, hkm, ?_⟩
        have hedge := periodicCycle_step_eq_edge hc m
        rw [getElem_congr_idx edges _ hj hmMod] at hedge
        rw [← hedge] at hStep; exact hStep
    · intro k
      rcases hAcc with ⟨e, heMem, hAccE⟩
      rcases List.getElem_of_mem heMem with ⟨j, hj, rfl⟩
      rcases hHitIdx k j hj with ⟨m, hkm, hmMod⟩
      refine ⟨m, hkm, ?_⟩
      simp only [τ, periodicCycleBehavior]
      rw [getElem_congr_idx edges _ hj hmMod]; exact hAccE

/-! ## Completeness on `FiniteStates S`: Every Fair Accepting Run Contains a Witness -/

/-- State `u` occurs infinitely often along `σ`. -/
def OccursInf {S : Type} (σ : Behavior S) (u : S) : Prop :=
  ∀ k, ∃ m, k ≤ m ∧ σ m = u

/-- On a finite state space `fs`, there exists a threshold `K` after which **every**
visited state `σ m` (`m ≥ K`) occurs infinitely often along `σ`! -/
private theorem eventually_all_inf {S : Type} (fs : FiniteStates S) (σ : Behavior S) :
    ∃ K, ∀ m, K ≤ m → OccursInf σ (σ m) := by
  -- For any finite list `xs`, find `K` past all last occurrences of non-`OccursInf` elements of `xs`.
  suffices ∀ xs : List S, ∃ K, ∀ u ∈ xs, (∃ m, K ≤ m ∧ σ m = u) → OccursInf σ u by
    rcases this fs.states with ⟨K, hK⟩
    exact ⟨K, fun m hm => hK (σ m) (fs.complete (σ m)) ⟨m, hm, rfl⟩⟩
  intro xs
  induction xs with
  | nil => exact ⟨0, fun _ h => by cases h⟩
  | cons x xs ih =>
    rcases ih with ⟨K₁, hK₁⟩
    by_cases hInf : OccursInf σ x
    · refine ⟨K₁, fun u hu hex => ?_⟩
      rcases List.mem_cons.mp hu with rfl | htl
      · exact hInf
      · exact hK₁ u htl hex
    · -- `¬ OccursInf σ x` means `∃ K₀, ∀ m ≥ K₀, σ m ≠ x`!
      rcases Classical.not_forall.mp hInf with ⟨K₀, hK₀⟩
      have hNone : ∀ m, K₀ ≤ m → σ m ≠ x := fun m hm heq => hK₀ ⟨m, hm, heq⟩
      refine ⟨K₀ + K₁, fun u hu ⟨m, hm, hmu⟩ => ?_⟩
      rcases List.mem_cons.mp hu with rfl | htl
      · exact False.elim (hNone m (by omega) hmu)
      · exact hK₁ u htl ⟨m, by omega, hmu⟩

/-- Extract non-stuttering transitions `(σ (k₀ + r), σ (k₀ + r + 1))` for `r < d`. -/
noncomputable def extractCycleEdges {S : Type} (σ : Behavior S) (k₀ : Nat) :
    Nat → List (S × S)
  | 0 => []
  | d + 1 =>
      extractCycleEdges σ k₀ d ++
        (if σ (k₀ + d + 1) = σ (k₀ + d) then [] else [(σ (k₀ + d), σ (k₀ + d + 1))])

private theorem isEdgeChain_snoc {S : Type} : ∀ (es : List (S × S)) (e : S × S),
    IsEdgeChain es → (∀ hne : es ≠ [], (es.getLast hne).2 = e.1) → IsEdgeChain (es ++ [e])
  | [], _, _, _ => trivial
  | [a], e, _, hlast => ⟨hlast (List.cons_ne_nil a []), trivial⟩
  | a :: b :: rest, e, hc, hlast =>
    ⟨hc.1, isEdgeChain_snoc (b :: rest) e hc.2 fun _ =>
      by have h := hlast (List.cons_ne_nil a (b :: rest)); simpa using h⟩

private theorem extractCycleEdges_props {S : Type} {M : TransitionSystem S}
    {σ : Behavior S} (hNext : NextOrStutter M.next σ) (k₀ : Nat) :
    ∀ d,
      (extractCycleEdges σ k₀ d = [] → ∀ r ≤ d, σ (k₀ + r) = σ k₀) ∧
      (∀ hne : extractCycleEdges σ k₀ d ≠ [],
        ((extractCycleEdges σ k₀ d).head hne).1 = σ k₀ ∧
        ((extractCycleEdges σ k₀ d).getLast hne).2 = σ (k₀ + d) ∧
        IsEdgeChain (extractCycleEdges σ k₀ d) ∧
        (∀ e ∈ extractCycleEdges σ k₀ d, NonStutterStep M.next e.1 e.2)) ∧
      (∀ e, e ∈ extractCycleEdges σ k₀ d ↔
        ∃ r < d, σ (k₀ + r) = e.1 ∧ σ (k₀ + r + 1) = e.2 ∧ e.2 ≠ e.1) := by
  intro d
  induction d with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro _ r hr
      have : r = 0 := by omega
      subst this; simp
    · intro hne; exact False.elim (hne rfl)
    · intro e
      exact ⟨fun h => by simp [extractCycleEdges] at h, fun ⟨_, hr, _⟩ => by omega⟩
  | succ d ih =>
    rcases ih with ⟨hEmpty, hNonEmpty, hMem⟩
    let prev := extractCycleEdges σ k₀ d
    by_cases hstut : σ (k₀ + d + 1) = σ (k₀ + d)
    · have hEq : extractCycleEdges σ k₀ (d + 1) = prev := by
        simp [extractCycleEdges, hstut]; rfl
      refine ⟨?_, ?_, ?_⟩
      · intro hemp r hr
        rw [hEq] at hemp
        by_cases hrd : r ≤ d
        · exact hEmpty hemp r hrd
        · have : r = d + 1 := by omega
          subst this
          have h1 : k₀ + (d + 1) = k₀ + d + 1 := by omega
          rw [h1, hstut]; exact hEmpty hemp d (Nat.le_refl d)
      · intro hne
        have hne' : prev ≠ [] := hEq ▸ hne
        rcases hNonEmpty hne' with ⟨hhd, hlst, hch, hval⟩
        refine ⟨?_, ?_, hEq ▸ hch, hEq ▸ hval⟩
        · rw [head_congr hne hne' hEq]; exact hhd
        · have h1 : k₀ + (d + 1) = k₀ + d + 1 := by omega
          rw [getLast_congr hne hne' hEq, hlst, h1, hstut]
      · intro e
        rw [hEq, hMem]
        constructor
        · rintro ⟨r, hrd, h1, h2, hne⟩; exact ⟨r, by omega, h1, h2, hne⟩
        · rintro ⟨r, hrd1, h1, h2, hne⟩
          by_cases hrd : r < d
          · exact ⟨r, hrd, h1, h2, hne⟩
          · have : r = d := by omega
            subst this; rw [← h1, ← h2] at hne; exact False.elim (hne hstut)
    · have hSnoc : extractCycleEdges σ k₀ (d + 1) = prev ++ [(σ (k₀ + d), σ (k₀ + d + 1))] := by
        simp [extractCycleEdges, hstut]; rfl
      have hStepD : NonStutterStep M.next (σ (k₀ + d)) (σ (k₀ + d + 1)) := by
        rcases hNext (k₀ + d) with hr | hs
        · exact ⟨hr, hstut⟩
        · exact False.elim (hstut hs)
      refine ⟨fun hemp => by rw [hSnoc] at hemp; simp at hemp, ?_, ?_⟩
      · intro hne
        have hneApp : prev ++ [(σ (k₀ + d), σ (k₀ + d + 1))] ≠ [] := hSnoc ▸ hne
        by_cases hp : prev = []
        · have h0d := hEmpty hp d (Nat.le_refl d)
          have hSing : extractCycleEdges σ k₀ (d + 1) = [(σ (k₀ + d), σ (k₀ + d + 1))] := by
            rw [hSnoc, hp]; rfl
          have hSingNe : [(σ (k₀ + d), σ (k₀ + d + 1))] ≠ [] := List.cons_ne_nil _ _
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [head_congr hne hSingNe hSing]; exact h0d
          · have h1 : k₀ + (d + 1) = k₀ + d + 1 := by omega
            rw [getLast_congr hne hSingNe hSing, h1]; rfl
          · rw [hSing]; trivial
          · intro e he; rw [hSing, List.mem_singleton] at he; subst he; exact hStepD
        · rcases hNonEmpty hp with ⟨hhd, hlst, hch, hval⟩
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [head_congr hne hneApp hSnoc, head_append_left prev _ hp hneApp]; exact hhd
          · have h1 : k₀ + (d + 1) = k₀ + d + 1 := by omega
            rw [getLast_congr hne hneApp hSnoc, getLast_snoc_eq prev _ hneApp, h1]
          · rw [hSnoc]; exact isEdgeChain_snoc prev _ hch fun _ => hlst
          · intro e he
            rw [hSnoc, List.mem_append, List.mem_singleton] at he
            exact he.elim (hval e) fun heq => heq ▸ hStepD
      · intro e
        rw [hSnoc, List.mem_append, List.mem_singleton, hMem]
        constructor
        · rintro (⟨r, hrd, h1, h2, hne⟩ | rfl)
          · exact ⟨r, by omega, h1, h2, hne⟩
          · exact ⟨d, Nat.lt_succ_self d, rfl, rfl, hstut⟩
        · rintro ⟨r, hrd1, h1, h2, hne⟩
          by_cases hrd : r < d
          · exact Or.inl ⟨r, hrd, h1, h2, hne⟩
          · have : r = d := by omega
            subst this
            exact Or.inr (Prod.ext h1.symm h2.symm)

/-- On a closed segment `σ (k₀ + d) = σ k₀` with `es := extractCycleEdges σ k₀ d ≠ []`,
the first-component vertices `{ e.1 | e ∈ es }` equal `{ σ (k₀ + r) | r ≤ d }`! -/
private theorem extractCycleEdges_vertices {S : Type} {M : TransitionSystem S}
    {σ : Behavior S} (hNext : NextOrStutter M.next σ) {k₀ d : Nat}
    (hClosed : σ (k₀ + d) = σ k₀)
    (hne : extractCycleEdges σ k₀ d ≠ []) :
    ∀ u, (∃ e ∈ extractCycleEdges σ k₀ d, e.1 = u) ↔ (∃ r ≤ d, σ (k₀ + r) = u) := by
  rcases extractCycleEdges_props hNext k₀ d with ⟨_, hNE, hMem⟩
  rcases hNE hne with ⟨hhd, _, _, _⟩
  intro u
  constructor
  · rintro ⟨e, he, rfl⟩
    rcases (hMem e).1 he with ⟨r, hrd, h1, _, _⟩
    exact ⟨r, by omega, h1⟩
  · rintro ⟨r, hrd, rfl⟩
    -- Either `σ (k₀ + j) = σ (k₀ + r)` for all `r ≤ j ≤ d` (so `σ (k₀ + r) = σ (k₀ + d) = σ k₀ = head.1`),
    -- or there is a least `j` (`r < j ≤ d`) with `σ (k₀ + j) ≠ σ (k₀ + r)`!
    by_cases hAllEq : ∀ j, r ≤ j → j ≤ d → σ (k₀ + j) = σ (k₀ + r)
    · have heq0 : σ (k₀ + r) = σ k₀ := by
        rw [← hAllEq d hrd (Nat.le_refl d), hClosed]
      exact ⟨(extractCycleEdges σ k₀ d).head hne, List.head_mem hne, hhd.trans heq0.symm⟩
    · rcases Classical.not_forall.mp hAllEq with ⟨j₀, hj₀⟩
      have hj₀' : r ≤ j₀ ∧ j₀ ≤ d ∧ σ (k₀ + j₀) ≠ σ (k₀ + r) := by
        by_cases h1 : r ≤ j₀
        · by_cases h2 : j₀ ≤ d
          · exact ⟨h1, h2, fun he => hj₀ fun _ _ => he⟩
          · exact False.elim (hj₀ fun _ h => False.elim (h2 h))
        · exact False.elim (hj₀ fun h _ => False.elim (h1 h))
      rcases least_nat_witness
        (Q := fun t => σ (k₀ + (r + t)) ≠ σ (k₀ + r)) (N := j₀ - r)
        (by rw [Nat.add_sub_of_le hj₀'.1]; exact hj₀'.2.2) with ⟨t, htle, htNe, htMin⟩
      cases t with
      | zero => simp at htNe
      | succ q =>
        have hprevEq : σ (k₀ + (r + q)) = σ (k₀ + r) :=
          Classical.byContradiction (htMin q (Nat.lt_succ_self q))
        let e : S × S := (σ (k₀ + (r + q)), σ (k₀ + (r + q) + 1))
        refine ⟨e, (hMem e).2 ⟨r + q, by omega, rfl, rfl, ?_⟩, hprevEq⟩
        dsimp only [e]
        have hassoc : k₀ + (r + q) + 1 = k₀ + (r + (q + 1)) := by omega
        rw [hassoc, hprevEq]; exact htNe

/-- **Completeness (`fairAcceptingRun_complete`):**
On any finite state space `fs`, every infinite fair accepting behavior yields a finite
`FairCycleWitness`. -/
theorem fairAcceptingRun_complete {S : Type} (fs : FiniteStates S)
    {M : TransitionSystem S} {wfList sfList : List (S → S → Prop)}
    {accept : S → Prop} {s₀ : S}
    (hRun : HasFairAcceptingRun M wfList sfList accept s₀) :
    FairCycleWitness M wfList sfList accept s₀ := by
  rcases hRun with ⟨σ, hVal, hWF, hSF, hAcc⟩
  -- Case 1: Eventually stutters forever (`∃ K, ∀ m ≥ K, σ (m + 1) = σ m`).
  by_cases hEvStut : ∃ K, ∀ m, K ≤ m → σ (m + 1) = σ m
  · rcases hEvStut with ⟨K, hK⟩
    have hConst : ∀ m, K ≤ m → σ m = σ K := by
      intro m hm
      induction hm with
      | refl => rfl
      | @step r hKr ih => rw [Nat.succ_eq_add_one, hK r hKr, ih]
    rcases hAcc K with ⟨mAcc, hmAcc, hAccM⟩
    rw [hConst mAcc hmAcc] at hAccM
    left
    refine ⟨σ K, validFrom_reachableFrom hVal K, hAccM, ?_, ?_⟩
    · intro A hA
      rcases hWF A hA with hDis | hStep
      · rcases hDis K with ⟨m, hKm, hmDis⟩
        rw [hConst m hKm] at hmDis; exact hmDis
      · rcases hStep K with ⟨m, hKm, _, hne⟩
        exact False.elim (hne (hK m hKm))
    · intro A hA
      rcases hSF A hA with ⟨k₁, hk₁⟩ | hStep
      · have hm : K ≤ K + k₁ ∧ k₁ ≤ K + k₁ := ⟨by omega, by omega⟩
        have hd := hk₁ (K + k₁) hm.2
        rw [hConst (K + k₁) hm.1] at hd; exact hd
      · rcases hStep K with ⟨m, hKm, _, hne⟩
        exact False.elim (hne (hK m hKm))
  · -- Case 2: Infinitely many non-stuttering transitions (`∀ K, ∃ m ≥ K, σ (m + 1) ≠ σ m`)!
    have hInfMove : ∀ K, ∃ m, K ≤ m ∧ σ (m + 1) ≠ σ m := by
      intro K
      refine Classical.byContradiction fun hno =>
        hEvStut ⟨K, fun m hm => Classical.byContradiction fun hne => hno ⟨m, hm, hne⟩⟩
    rcases eventually_all_inf fs σ with ⟨K_inf, hInfAfter⟩
    rcases hAcc K_inf with ⟨k₀, hk₀Inf, hAcc₀⟩
    -- Walk forward from `k₀` past at least 1 move, every `wfList` witness, and every `sfList` witness!
    rcases hInfMove k₀ with ⟨m₁, hm₁, hMove₁⟩
    -- Collect `wfList` witnesses sequentially after `m₁ + 1`:
    have hCollectWF : ∀ (wfs : List (S → S → Prop)),
        (∀ A ∈ wfs, WeakFair A σ) →
        ∃ kEnd, m₁ + 1 ≤ kEnd ∧
          ∀ A ∈ wfs,
            (∃ r, k₀ ≤ r ∧ r ≤ kEnd ∧ ¬ Enabled A (σ r)) ∨
            (∃ r, k₀ ≤ r ∧ r < kEnd ∧ NonStutterStep A (σ r) (σ (r + 1))) := by
      intro wfs
      induction wfs with
      | nil => intro _; exact ⟨m₁ + 1, Nat.le_refl _, fun _ h => by cases h⟩
      | cons A rest ih =>
        intro hwfs
        rcases ih (fun B hB => hwfs B (List.mem_cons_of_mem A hB)) with ⟨kPrev, hkPrev, hRest⟩
        rcases hwfs A List.mem_cons_self with hDis | hStep
        · rcases hDis kPrev with ⟨r, hrPrev, hrDis⟩
          refine ⟨r, by omega, fun B hB => ?_⟩
          rcases List.mem_cons.mp hB with rfl | htl
          · exact Or.inl ⟨r, by omega, Nat.le_refl r, hrDis⟩
          · rcases hRest B htl with ⟨q, hq1, hq2, hqd⟩ | ⟨q, hq1, hq2, hqs⟩
            · exact Or.inl ⟨q, hq1, by omega, hqd⟩
            · exact Or.inr ⟨q, hq1, by omega, hqs⟩
        · rcases hStep kPrev with ⟨r, hrPrev, hrStep⟩
          refine ⟨r + 1, by omega, fun B hB => ?_⟩
          rcases List.mem_cons.mp hB with rfl | htl
          · exact Or.inr ⟨r, by omega, Nat.lt_succ_self r, hrStep⟩
          · rcases hRest B htl with ⟨q, hq1, hq2, hqd⟩ | ⟨q, hq1, hq2, hqs⟩
            · exact Or.inl ⟨q, hq1, by omega, hqd⟩
            · exact Or.inr ⟨q, hq1, by omega, hqs⟩
    rcases hCollectWF wfList hWF with ⟨kWF, hkWF, hWFWit⟩
    -- Collect `sfList` witnesses sequentially after `kWF`:
    -- Key fact: if `∃ m ≥ k₀, Enabled A (σ m)`, then since `m ≥ k₀ ≥ K_inf`, `σ m` occurs
    -- infinitely often along `σ`, so `StrongFair A σ` MUST take `A` infinitely often!
    have hCollectSF : ∀ (sfs : List (S → S → Prop)),
        (∀ A ∈ sfs, StrongFair A σ) →
        ∃ kEnd, kWF ≤ kEnd ∧
          ∀ A ∈ sfs,
            (∀ r, k₀ ≤ r → ¬ Enabled A (σ r)) ∨
            (∃ r, k₀ ≤ r ∧ r < kEnd ∧ NonStutterStep A (σ r) (σ (r + 1))) := by
      intro sfs
      induction sfs with
      | nil => intro _; exact ⟨kWF, Nat.le_refl _, fun _ h => by cases h⟩
      | cons A rest ih =>
        intro hsfs
        rcases ih (fun B hB => hsfs B (List.mem_cons_of_mem A hB)) with ⟨kPrev, hkPrev, hRest⟩
        by_cases hEnAfter : ∃ m, k₀ ≤ m ∧ Enabled A (σ m)
        · rcases hEnAfter with ⟨mEn, hmEn, hEnM⟩
          have hInfM : OccursInf σ (σ mEn) := hInfAfter mEn (by omega)
          have hInfStep : ∀ k, ∃ m, k ≤ m ∧ NonStutterStep A (σ m) (σ (m + 1)) := by
            rcases hsfs A List.mem_cons_self with ⟨kOff, hkOff⟩ | hStep
            · rcases hInfM kOff with ⟨mHit, hmHit, hEqHit⟩
              exact False.elim (hkOff mHit hmHit (hEqHit ▸ hEnM))
            · exact hStep
          rcases hInfStep kPrev with ⟨r, hrPrev, hrStep⟩
          refine ⟨r + 1, by omega, fun B hB => ?_⟩
          rcases List.mem_cons.mp hB with rfl | htl
          · exact Or.inr ⟨r, by omega, Nat.lt_succ_self r, hrStep⟩
          · rcases hRest B htl with hall | ⟨q, hq1, hq2, hqs⟩
            · exact Or.inl hall
            · exact Or.inr ⟨q, hq1, by omega, hqs⟩
        · refine ⟨kPrev, hkPrev, fun B hB => ?_⟩
          rcases List.mem_cons.mp hB with rfl | htl
          · exact Or.inl fun r hr hEn => hEnAfter ⟨r, hr, hEn⟩
          · exact hRest B htl
    rcases hCollectSF sfList hSF with ⟨kSF, hkSF, hSFWit⟩
    -- Close the cycle by returning to `σ k₀` at some `kClose ≥ kSF`!
    rcases hInfAfter k₀ hk₀Inf kSF with ⟨kClose, hkClose, hCloseEq⟩
    let d := kClose - k₀
    have hdEq : k₀ + d = kClose := by omega
    let edges := extractCycleEdges σ k₀ d
    rcases extractCycleEdges_props hVal.2 k₀ d with ⟨_, hNE, hMem⟩
    have hne : edges ≠ [] := by
      intro hemp
      have hno := (hMem (σ m₁, σ (m₁ + 1))).2
        ⟨m₁ - k₀, by omega, by congr 1; omega, by congr 1; omega, hMove₁⟩
      change (σ m₁, σ (m₁ + 1)) ∈ edges at hno
      rw [hemp] at hno; cases hno
    rcases hNE hne with ⟨hhd, hlst, hch, hval⟩
    have hClosedD : σ (k₀ + d) = σ k₀ := hdEq ▸ hCloseEq
    have hVerts := extractCycleEdges_vertices hVal.2 hClosedD hne
    have hCycle : ClosedCycle M edges :=
      ⟨hne, hval, hch, hlst.trans (hClosedD.trans hhd.symm)⟩
    right
    refine ⟨edges, hCycle, hhd ▸ validFrom_reachableFrom hVal k₀, ?_, ?_, ?_⟩
    · rcases (hVerts (σ k₀)).2 ⟨0, Nat.zero_le d, by simp⟩ with ⟨e, he, he1⟩
      exact ⟨e, he, he1 ▸ hAcc₀⟩
    · intro A hA
      rcases hWFWit A hA with ⟨r, hr1, hr2, hrDis⟩ | ⟨r, hr1, hr2, hrStep⟩
      · rcases (hVerts (σ r)).2 ⟨r - k₀, by omega, by congr 1; omega⟩ with ⟨e, he, he1⟩
        exact Or.inl ⟨e, he, he1 ▸ hrDis⟩
      · refine Or.inr ⟨(σ r, σ (r + 1)), (hMem _).2 ⟨r - k₀, by omega,
          by congr 1; omega, by congr 1; omega, hrStep.2⟩, hrStep⟩
    · intro A hA
      rcases hSFWit A hA with hallDis | ⟨r, hr1, hr2, hrStep⟩
      · left; intro e he
        rcases (hVerts e.1).1 ⟨e, he, rfl⟩ with ⟨j, _, hjEq⟩
        rw [← hjEq]; exact hallDis (k₀ + j) (Nat.le_add_right k₀ j)
      · refine Or.inr ⟨(σ r, σ (r + 1)), (hMem _).2 ⟨r - k₀, by omega,
          by congr 1; omega, by congr 1; omega, hrStep.2⟩, hrStep⟩

/-- **Soundness and Completeness of Fair-Cycle Search (`fairBuchi_iff_fairCycleWitness`, RFD0006):**
Over any finite state space `fs : FiniteStates S`, an infinite fair behavior from `s₀`
satisfying `wfList`, `sfList`, and `□◇ accept` exists **iff** `s₀` admits a finite
`FairCycleWitness` (a reachable fair stutter state or a reachable fair closed cycle). -/
theorem fairBuchi_iff_fairCycleWitness {S : Type} (fs : FiniteStates S)
    (M : TransitionSystem S) (wfList sfList : List (S → S → Prop))
    (accept : S → Prop) (s₀ : S) :
    HasFairAcceptingRun M wfList sfList accept s₀ ↔
      FairCycleWitness M wfList sfList accept s₀ :=
  ⟨fairAcceptingRun_complete fs, fairCycleWitness_sound⟩

end TypedTLA
