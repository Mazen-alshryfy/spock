import TypedTLA.Temporal
import TypedTLA.Inductive

/-!
# Typed TLA: Symmetry Reduction and Canonical Orbit Quotients (RFD0007)

Mechanizes symmetry reduction over a permutation group `G` acting on state space `S`
(RFD0007):

1. **`symmetry_quotient_sound_and_complete`:** when `M.init`, `M.next`, and safety
   invariant `Inv` are `G`-invariant and `rep : S → S` selects a canonical representative
   of each `G`-orbit (`OrbitQuotient`), exploring the canonical quotient transition
   system `QuotientReachable` finds an `Inv` violation **if and only if** the full
   unreduced transition system `M` has a reachable `Inv` violation!
2. **`choose_breaks_symmetry_counterexample`:** concrete mechanized proof explaining
   RFD0007's `choose` restriction under symmetry: swapping atoms `0 ↔ 1` leaves the set
   `{0, 1}` invariant, yet deterministic `choose x ∈ {0, 1}. true` picks `0`, which does
   NOT commute with the transposition `0 ↔ 1` (`swap (choose S) = 1 ≠ 0 = choose (swap S)`).
-/

namespace TypedTLA

/-- Group action of symmetry permutations `G` on state space `S`. -/
structure SymmetryAction (G S : Type) where
  id : G
  inv : G → G
  comp : G → G → G
  act : G → S → S
  act_id : ∀ s, act id s = s
  act_comp : ∀ g₁ g₂ s, act (comp g₁ g₂) s = act g₁ (act g₂ s)
  act_inv_left : ∀ g s, act (inv g) (act g s) = s
  act_inv_right : ∀ g s, act g (act (inv g) s) = s

/-- Orbit equivalence `s₁ ≈_G s₂` (`∃ g, g • s₁ = s₂`). -/
def OrbitEquiv {G S : Type} (sym : SymmetryAction G S) (s₁ s₂ : S) : Prop :=
  ∃ g, sym.act g s₁ = s₂

theorem OrbitEquiv.refl {G S : Type} (sym : SymmetryAction G S) (s : S) :
    OrbitEquiv sym s s :=
  ⟨sym.id, sym.act_id s⟩

theorem OrbitEquiv.symm {G S : Type} {sym : SymmetryAction G S} {s₁ s₂ : S}
    (h : OrbitEquiv sym s₁ s₂) : OrbitEquiv sym s₂ s₁ := by
  rcases h with ⟨g, rfl⟩
  exact ⟨sym.inv g, sym.act_inv_left g s₁⟩

theorem OrbitEquiv.trans {G S : Type} {sym : SymmetryAction G S} {s₁ s₂ s₃ : S}
    (h1 : OrbitEquiv sym s₁ s₂) (h2 : OrbitEquiv sym s₂ s₃) : OrbitEquiv sym s₁ s₃ := by
  rcases h1 with ⟨g₁, rfl⟩
  rcases h2 with ⟨g₂, rfl⟩
  exact ⟨sym.comp g₂ g₁, sym.act_comp g₂ g₁ s₁⟩

/-- Canonical orbit selector `rep : S → S` (e.g., `Val.lt`-minimum over `G`-orbit, RFD0007). -/
structure OrbitQuotient {G S : Type} (sym : SymmetryAction G S) (rep : S → S) : Prop where
  rep_in_orbit : ∀ s, OrbitEquiv sym s (rep s)
  rep_canonical : ∀ s₁ s₂, OrbitEquiv sym s₁ s₂ → rep s₁ = rep s₂

/-- A transition system `M` and safety invariant `Inv` are `G`-symmetric. -/
structure SymmetricSpec {G S : Type} (sym : SymmetryAction G S)
    (M : TransitionSystem S) (Inv : S → Prop) : Prop where
  init_sym : ∀ g s, M.init s → M.init (sym.act g s)
  next_sym : ∀ g s s', M.next s s' → M.next (sym.act g s) (sym.act g s')
  inv_sym : ∀ g s, Inv s → Inv (sym.act g s)

/-- Quotient BFS reachability exploring only canonical representatives `rep s`. -/
inductive QuotientReachable {S : Type} (M : TransitionSystem S) (rep : S → S) : S → Prop where
  | init {s₀} : M.init s₀ → QuotientReachable M rep (rep s₀)
  | step {q s'} :
      QuotientReachable M rep q →
      (M.next q s' ∨ s' = q) →
      QuotientReachable M rep (rep s')

theorem reachable_orbit_quotient {G S : Type} {sym : SymmetryAction G S} {rep : S → S}
    (hq : OrbitQuotient sym rep) {M : TransitionSystem S} {Inv : S → Prop}
    (hsym : SymmetricSpec sym M Inv) :
    (∀ s, Reachable M.init M.next s → QuotientReachable M rep (rep s)) ∧
    (∀ q, QuotientReachable M rep q → Reachable M.init M.next q) := by
  refine ⟨?_, ?_⟩
  · intro s hr
    induction hr with
    | init hi => exact .init hi
    | @step u v _ hstep ih =>
      rcases hstep with hnext | rfl
      · rcases hq.rep_in_orbit u with ⟨g, hgu⟩
        have hstepRep : M.next (rep u) (sym.act g v) := by
          rw [← hgu]; exact hsym.next_sym g u v hnext
        have hrepEq : rep (sym.act g v) = rep v :=
          hq.rep_canonical (sym.act g v) v ⟨sym.inv g, sym.act_inv_left g v⟩
        rw [← hrepEq]
        exact .step ih (Or.inl hstepRep)
      · exact ih
  · intro q hqr
    induction hqr with
    | @init s₀ hi =>
      rcases hq.rep_in_orbit s₀ with ⟨g, hgs₀⟩
      rw [← hgs₀]
      exact .init (hsym.init_sym g s₀ hi)
    | @step q₀ s' _ hstep ih =>
      rcases hq.rep_in_orbit s' with ⟨g, hgs'⟩
      rw [← hgs']
      -- First show `Reachable` is `G`-equivariant!
      have hReachSym : ∀ w, Reachable M.init M.next w →
          ∀ g', Reachable M.init M.next (sym.act g' w) := by
        intro w hw
        induction hw with
        | init hi' => intro g'; exact .init (hsym.init_sym g' _ hi')
        | step _ hst ihw =>
          intro g'
          rcases hst with hn | rfl
          · exact .step (ihw g') (Or.inl (hsym.next_sym g' _ _ hn))
          · exact ihw g'
      exact hReachSym s' (.step ih hstep) g

/-- **Soundness and Completeness of Symmetry-Reduced Quotient BFS
(`symmetry_quotient_sound_and_complete`, RFD0007):**
A reachable invariant violation exists in `M` iff a reachable invariant violation exists
in the canonical symmetry-reduced quotient graph `QuotientReachable M rep`. -/
theorem symmetry_quotient_sound_and_complete {G S : Type}
    {sym : SymmetryAction G S} {rep : S → S} (hq : OrbitQuotient sym rep)
    {M : TransitionSystem S} {Inv : S → Prop} (hsym : SymmetricSpec sym M Inv) :
    (∃ s, Reachable M.init M.next s ∧ ¬ Inv s) ↔
    (∃ q, QuotientReachable M rep q ∧ ¬ Inv q) := by
  rcases reachable_orbit_quotient hq hsym with ⟨hToQuot, hFromQuot⟩
  constructor
  · rintro ⟨s, hrs, hni⟩
    refine ⟨rep s, hToQuot s hrs, fun hInvRep => hni ?_⟩
    rcases (hq.rep_in_orbit s).symm with ⟨g, hgs⟩
    rw [← hgs]
    exact hsym.inv_sym g (rep s) hInvRep
  · rintro ⟨q, hqq, hni⟩
    exact ⟨q, hFromQuot q hqq, hni⟩

/-- Swap atom IDs `0 ↔ 1`. -/
def swapAtomId : Atom → Atom
  | 0 => 1
  | 1 => 0
  | n => n

/-- Swap atoms `0 ↔ 1` on atoms and flat atom sets. -/
def swapAtom01 : Val → Val
  | .atom a => .atom (swapAtomId a)
  | .set xs => .set (canonSet (xs.map fun v =>
      match v with | .atom a => .atom (swapAtomId a) | x => x))
  | v => v

/-- **Why Unrestricted `choose` Breaks Symmetry Reduction (`choose_breaks_symmetry_counterexample`):**
The set `S = {.atom 0, .atom 1}` is fixed under `swapAtom01` (`swapAtom01 S = S`), yet
`choose x ∈ S. true` deterministically selects `.atom 0`, so
`swapAtom01 (choose S) = .atom 1 ≠ .atom 0 = choose (swapAtom01 S)`! -/
theorem choose_breaks_symmetry_counterexample :
    let S := Val.set [.atom 0, .atom 1]
    let ρ : ValEnv := fun x => if x = "S" then some S else none
    let ρSwap : ValEnv := fun x => if x = "S" then some (swapAtom01 S) else none
    let e := Expr.choose "x" (.var "S") (.boolLit true)
    swapAtom01 S = S ∧
    eval ρ e = .ok (.atom 0) ∧
    eval ρSwap e = .ok (.atom 0) ∧
    swapAtom01 (.atom 0) ≠ .atom 0 := by
  decide

end TypedTLA
