import TypedTLA.FairCycle

/-!
# Typed TLA: LTL-to-Büchi Tableau Construction and End-to-End Finite-State Liveness (RFD0006)

Mechanizes the complete Manna–Pnueli / Gerth tableau reduction from arbitrary state-based
`TemporalFormula`s (`state`, `neg`, `and`, `or`, `always`, `eventually`, `leadsTo`) to
`FairCycle.lean`'s single-acceptance finite-graph fair-cycle search:

1. **Negation Normal Form (`NNFFormula`, `toNNF`, `satisfiesNNF_toNNF`)**:
   Pushes all negations to state predicates and desugars `leadsTo` so only monotone
   operators (`and`, `or`, `always`, `eventually`) remain, with exact satisfaction
   equivalence (`SatisfiesNNF σ (toNNF false φ) ↔ ¬ Satisfies σ φ`).
2. **Bitvector Subformula Tableau (`BitMaskN := Nat → Bool` bounded to `N = ψ.numNodes`)**:
   Assigns each AST node of `ψ : NNFFormula S` a unique bit index `0 .. N - 1`, defines
   `LocalConsistent`, `StepConsistent`, and generalized Büchi acceptance promises
   `evPromises ψ`, and proves **Tableau Soundness and Completeness
   (`tableau_sound_and_complete`)**: `SatisfiesNNF σ ψ` holds iff `σ` admits a consistent
   infinite bit-vector tableau run discharging every `.eventually` promise infinitely often!
3. **Generalized-to-Single Büchi Degeneralization + Product Construction (`ProductSystem`)**:
   Cycles a counter `0 .. K` across the `K` eventuality promises (with an `Option` sink
   preserving `Enabled (LiftAct A) ↔ Enabled A` identically on `M`), constructs
   `FiniteStates` on the product space from `FiniteStates S`, and proves the **End-to-End
   Finite-State LTL Model-Checking Theorem (`ltl_violation_iff_product_fairCycle`)**:
   a fair behavior of `M` violates `φ` iff the finite product graph admits a
   `FairCycleWitness`!
-/

namespace TypedTLA

open Classical

/-! ## Negation Normal Form (`NNFFormula`) -/

/-- State-based fragment of `TemporalFormula` (all boolean/temporal connectives on states). -/
def TemporalFormula.StateBased {S : Type} : TemporalFormula S → Prop
  | .state _ => True
  | .neg φ | .always φ | .eventually φ => φ.StateBased
  | .and φ ψ | .or φ ψ | .leadsTo φ ψ => φ.StateBased ∧ ψ.StateBased
  | .alwaysStep _ _ | .eventuallyStep _ _ => False

/-- Positive negation-normal-form temporal formulas. -/
inductive NNFFormula (S : Type) where
  | state (P : S → Prop) : NNFFormula S
  | and (φ ψ : NNFFormula S) : NNFFormula S
  | or (φ ψ : NNFFormula S) : NNFFormula S
  | always (φ : NNFFormula S) : NNFFormula S
  | eventually (φ : NNFFormula S) : NNFFormula S

/-- Behavior satisfaction `σ ⊨_nnf ψ`. -/
def SatisfiesNNF {S : Type} : Behavior S → NNFFormula S → Prop
  | σ, .state P => P (σ 0)
  | σ, .and φ ψ => SatisfiesNNF σ φ ∧ SatisfiesNNF σ ψ
  | σ, .or φ ψ => SatisfiesNNF σ φ ∨ SatisfiesNNF σ ψ
  | σ, .always φ => ∀ k, SatisfiesNNF (σ.drop k) φ
  | σ, .eventually φ => ∃ k, SatisfiesNNF (σ.drop k) φ

/-- Translate `TemporalFormula S` into `NNFFormula S` (`pos = true` for `φ`, `false` for `¬ φ`). -/
def toNNF {S : Type} : Bool → TemporalFormula S → NNFFormula S
  | true, .state P => .state P
  | false, .state P => .state (fun s => ¬ P s)
  | b, .neg φ => toNNF (!b) φ
  | true, .and φ ψ => .and (toNNF true φ) (toNNF true ψ)
  | false, .and φ ψ => .or (toNNF false φ) (toNNF false ψ)
  | true, .or φ ψ => .or (toNNF true φ) (toNNF true ψ)
  | false, .or φ ψ => .and (toNNF false φ) (toNNF false ψ)
  | true, .always φ => .always (toNNF true φ)
  | false, .always φ => .eventually (toNNF false φ)
  | true, .eventually φ => .eventually (toNNF true φ)
  | false, .eventually φ => .always (toNNF false φ)
  | true, .leadsTo φ ψ => .always (.or (toNNF false φ) (.eventually (toNNF true ψ)))
  | false, .leadsTo φ ψ => .eventually (.and (toNNF true φ) (.always (toNNF false ψ)))
  | _, .alwaysStep _ _ | _, .eventuallyStep _ _ => .state (fun _ => False)

private theorem drop_drop {S : Type} (σ : Behavior S) (a b : Nat) :
    (σ.drop a).drop b = σ.drop (a + b) := by
  funext i; simp [Behavior.drop, Nat.add_assoc]

/-- **NNF Equivalence (`satisfiesNNF_toNNF`):** -/
theorem satisfiesNNF_toNNF {S : Type} (φ : TemporalFormula S) (hSB : φ.StateBased) :
    ∀ σ : Behavior S,
      (SatisfiesNNF σ (toNNF true φ) ↔ Satisfies σ φ) ∧
      (SatisfiesNNF σ (toNNF false φ) ↔ ¬ Satisfies σ φ) := by
  induction φ with
  | state P =>
    intro σ; exact ⟨Iff.rfl, Iff.rfl⟩
  | neg φ ih =>
    intro σ
    rcases ih hSB σ with ⟨ht, hf⟩
    refine ⟨?_, ?_⟩
    · simp only [toNNF, Bool.not_true, Satisfies, hf]
    · simp only [toNNF, Bool.not_false, Satisfies, Classical.not_not, ht]
  | and φ ψ ih1 ih2 =>
    intro σ
    rcases ih1 hSB.1 σ with ⟨ht1, hf1⟩
    rcases ih2 hSB.2 σ with ⟨ht2, hf2⟩
    refine ⟨by simp [toNNF, SatisfiesNNF, Satisfies, ht1, ht2], ?_⟩
    simp only [toNNF, SatisfiesNNF, Satisfies, hf1, hf2]
    exact ⟨fun h ⟨h1, h2⟩ => h.elim (fun n1 => n1 h1) (fun n2 => n2 h2),
           fun h => by by_cases h1 : Satisfies σ φ
                       · exact Or.inr fun h2 => h ⟨h1, h2⟩
                       · exact Or.inl h1⟩
  | or φ ψ ih1 ih2 =>
    intro σ
    rcases ih1 hSB.1 σ with ⟨ht1, hf1⟩
    rcases ih2 hSB.2 σ with ⟨ht2, hf2⟩
    refine ⟨by simp [toNNF, SatisfiesNNF, Satisfies, ht1, ht2], ?_⟩
    simp only [toNNF, SatisfiesNNF, Satisfies, hf1, hf2]
    exact ⟨fun ⟨n1, n2⟩ h => h.elim n1 n2,
           fun h => ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr h2)⟩⟩
  | always φ ih =>
    intro σ
    refine ⟨?_, ?_⟩
    · simp only [toNNF, SatisfiesNNF, Satisfies]
      exact ⟨fun h k => (ih hSB (σ.drop k)).1.1 (h k),
             fun h k => (ih hSB (σ.drop k)).1.2 (h k)⟩
    · simp only [toNNF, SatisfiesNNF, Satisfies]
      constructor
      · rintro ⟨k, hk⟩ hall
        exact (ih hSB (σ.drop k)).2.1 hk (hall k)
      · intro hnot
        rcases Classical.not_forall.mp hnot with ⟨k, hk⟩
        exact ⟨k, (ih hSB (σ.drop k)).2.2 hk⟩
  | eventually φ ih =>
    intro σ
    refine ⟨?_, ?_⟩
    · simp only [toNNF, SatisfiesNNF, Satisfies]
      exact ⟨fun ⟨k, hk⟩ => ⟨k, (ih hSB (σ.drop k)).1.1 hk⟩,
             fun ⟨k, hk⟩ => ⟨k, (ih hSB (σ.drop k)).1.2 hk⟩⟩
    · simp only [toNNF, SatisfiesNNF, Satisfies]
      exact ⟨fun h ⟨k, hk⟩ => (ih hSB (σ.drop k)).2.1 (h k) hk,
             fun h k => (ih hSB (σ.drop k)).2.2 fun hk => h ⟨k, hk⟩⟩
  | leadsTo φ ψ ih1 ih2 =>
    intro σ
    refine ⟨?_, ?_⟩
    · simp only [toNNF, SatisfiesNNF, Satisfies]
      constructor
      · intro h k hkφ
        rcases h k with hnφ | ⟨d, hdψ⟩
        · exact False.elim ((ih1 hSB.1 (σ.drop k)).2.1 hnφ hkφ)
        · rw [drop_drop] at hdψ
          exact ⟨k + d, Nat.le_add_right k d, (ih2 hSB.2 _).1.1 hdψ⟩
      · intro h k
        by_cases hkφ : Satisfies (σ.drop k) φ
        · rcases h k hkφ with ⟨m, hkm, hmψ⟩
          right
          refine ⟨m - k, ?_⟩
          rw [drop_drop, Nat.add_sub_of_le hkm]
          exact (ih2 hSB.2 _).1.2 hmψ
        · exact Or.inl ((ih1 hSB.1 (σ.drop k)).2.2 hkφ)
    · simp only [toNNF, SatisfiesNNF, Satisfies]
      constructor
      · rintro ⟨k, hkφ, hall⟩ hlt
        rcases hlt k ((ih1 hSB.1 (σ.drop k)).1.1 hkφ) with ⟨m, hkm, hmψ⟩
        have hno := hall (m - k)
        rw [drop_drop, Nat.add_sub_of_le hkm] at hno
        exact (ih2 hSB.2 _).2.1 hno hmψ
      · intro hnot
        rcases Classical.not_forall.mp hnot with ⟨k, hk⟩
        have hk' : Satisfies (σ.drop k) φ ∧ ¬ ∃ m, m ≥ k ∧ Satisfies (σ.drop m) ψ := by
          by_cases h1 : Satisfies (σ.drop k) φ
          · exact ⟨h1, fun hex => hk fun _ => hex⟩
          · exact False.elim (hk fun h => False.elim (h1 h))
        refine ⟨k, (ih1 hSB.1 (σ.drop k)).1.2 hk'.1, fun d => ?_⟩
        rw [drop_drop]
        exact (ih2 hSB.2 _).2.2 fun hd => hk'.2 ⟨k + d, Nat.le_add_right k d, hd⟩
  | alwaysStep _ _ _ | eventuallyStep _ _ _ =>
    exact False.elim hSB

/-! ## Indexed Subformula Bit-Vector Tableau for `NNFFormula` -/

/-- Exact `N`-bit boolean tuple for finite tableau states. -/
inductive BoolVec : Nat → Type where
  | nil : BoolVec 0
  | cons : Bool → BoolVec n → BoolVec (n + 1)

/-- Read bit `k` of `BoolVec N` (`false` out of bounds). -/
def BoolVec.get : {n : Nat} → BoolVec n → Nat → Bool
  | 0, .nil, _ => false
  | _ + 1, .cons b _, 0 => b
  | _ + 1, .cons _ bs, k + 1 => bs.get k

/-- Construct `BoolVec N` from a bit function `Nat → Bool`. -/
def BoolVec.ofFn : (n : Nat) → (Nat → Bool) → BoolVec n
  | 0, _ => .nil
  | n + 1, f => .cons (f 0) (BoolVec.ofFn n fun k => f (k + 1))

private theorem get_ofFn : ∀ (n : Nat) (f : Nat → Bool) {k : Nat},
    k < n → (BoolVec.ofFn n f).get k = f k
  | 0, _, _, hk => by omega
  | _ + 1, _, 0, _ => rfl
  | n + 1, f, k + 1, hk => get_ofFn n (fun j => f (j + 1)) (by omega)

/-- Number of subformula AST nodes in `ψ`. -/
def NNFFormula.numNodes {S : Type} : NNFFormula S → Nat
  | .state _ => 1
  | .and φ ψ | .or φ ψ => 1 + φ.numNodes + ψ.numNodes
  | .always φ | .eventually φ => 1 + φ.numNodes

/-- Local consistency of `bits : BoolVec N` at state `s` for subformula `ψ` rooted at `off`. -/
def LocalConsistent {S : Type} {N : Nat} (s : S) (bits : BoolVec N) :
    Nat → NNFFormula S → Prop
  | off, .state P => (bits.get off = true → P s)
  | off, .and φ ψ =>
      (bits.get off = true →
        bits.get (off + 1) = true ∧ bits.get (off + 1 + φ.numNodes) = true) ∧
      LocalConsistent s bits (off + 1) φ ∧
      LocalConsistent s bits (off + 1 + φ.numNodes) ψ
  | off, .or φ ψ =>
      (bits.get off = true →
        bits.get (off + 1) = true ∨ bits.get (off + 1 + φ.numNodes) = true) ∧
      LocalConsistent s bits (off + 1) φ ∧
      LocalConsistent s bits (off + 1 + φ.numNodes) ψ
  | off, .always φ =>
      (bits.get off = true → bits.get (off + 1) = true) ∧
      LocalConsistent s bits (off + 1) φ
  | off, .eventually φ =>
      LocalConsistent s bits (off + 1) φ

/-- Step consistency between `bits` and `bits'` for subformula `ψ` rooted at `off`. -/
def StepConsistent {S : Type} {N : Nat} (bits bits' : BoolVec N) :
    Nat → NNFFormula S → Prop
  | _, .state _ => True
  | off, .and φ ψ | off, .or φ ψ =>
      StepConsistent bits bits' (off + 1) φ ∧
      StepConsistent bits bits' (off + 1 + φ.numNodes) ψ
  | off, .always φ =>
      (bits.get off = true → bits'.get off = true) ∧
      StepConsistent bits bits' (off + 1) φ
  | off, .eventually φ =>
      (bits.get off = true →
        bits.get (off + 1) = true ∨ bits'.get off = true) ∧
      StepConsistent bits bits' (off + 1) φ

/-- Collect `(off_ev, off_ev + 1)` pairs for all `.eventually` nodes in `ψ`. -/
def evPairs {S : Type} : Nat → NNFFormula S → List (Nat × Nat)
  | _, .state _ => []
  | off, .and φ ψ | off, .or φ ψ =>
      evPairs (off + 1) φ ++ evPairs (off + 1 + φ.numNodes) ψ
  | off, .always φ => evPairs (off + 1) φ
  | off, .eventually φ => (off, off + 1) :: evPairs (off + 1) φ

/-- Eventuality promise `(off_ev, off_sub)` is fulfilled at `bits` when
`!bits[off_ev] || bits[off_sub]`. -/
def promiseMet {N : Nat} (bits : BoolVec N) (p : Nat × Nat) : Bool :=
  !bits.get p.1 || bits.get p.2

/-- Soundness of the NNF bitvector tableau on any infinite behavior `σ`. -/
theorem tableau_run_sound {S : Type} {N : Nat} (σ : Behavior S) (μ : Nat → BoolVec N)
    (ψ : NNFFormula S) (off : Nat)
    (hLocal : ∀ i, LocalConsistent (σ i) (μ i) off ψ)
    (hStep : ∀ i, StepConsistent (μ i) (μ (i + 1)) off ψ)
    (hProm : ∀ p ∈ evPairs off ψ, ∀ k, ∃ m, k ≤ m ∧ promiseMet (μ m) p = true) :
    ∀ i, (μ i).get off = true → SatisfiesNNF (σ.drop i) ψ := by
  induction ψ generalizing off with
  | state P =>
    intro i hbit
    exact hLocal i hbit
  | and φ₁ φ₂ ih1 ih2 =>
    intro i hbit
    rcases (hLocal i).1 hbit with ⟨hb1, hb2⟩
    refine ⟨ih1 (off + 1) (fun j => (hLocal j).2.1) (fun j => (hStep j).1)
              (fun p hp => hProm p (List.mem_append_left _ hp)) i hb1,
            ih2 (off + 1 + φ₁.numNodes) (fun j => (hLocal j).2.2) (fun j => (hStep j).2)
              (fun p hp => hProm p (List.mem_append_right _ hp)) i hb2⟩
  | or φ₁ φ₂ ih1 ih2 =>
    intro i hbit
    rcases (hLocal i).1 hbit with hb1 | hb2
    · exact Or.inl (ih1 (off + 1) (fun j => (hLocal j).2.1) (fun j => (hStep j).1)
        (fun p hp => hProm p (List.mem_append_left _ hp)) i hb1)
    · exact Or.inr (ih2 (off + 1 + φ₁.numNodes) (fun j => (hLocal j).2.2) (fun j => (hStep j).2)
        (fun p hp => hProm p (List.mem_append_right _ hp)) i hb2)
  | always φ₁ ih =>
    intro i hbit d
    have hPersist : ∀ r, (μ (i + r)).get off = true := by
      intro r; induction r with
      | zero => simpa using hbit
      | succ r ihr => exact (hStep (i + r)).1 ihr
    have hSubBit : (μ (i + d)).get (off + 1) = true :=
      (hLocal (i + d)).1 (hPersist d)
    have hSat := ih (off + 1) (fun j => (hLocal j).2) (fun j => (hStep j).2) hProm (i + d) hSubBit
    rw [drop_drop]
    exact hSat
  | eventually φ₁ ih =>
    intro i hbit
    have ihSub := ih (off + 1) (fun j => hLocal j) (fun j => (hStep j).2)
      (fun p hp => hProm p (List.mem_cons_of_mem _ hp))
    refine Classical.byContradiction fun hNever => ?_
    have hSubFalse : ∀ d, (μ (i + d)).get (off + 1) = false := by
      intro d
      cases hb : (μ (i + d)).get (off + 1)
      · rfl
      · exfalso; apply hNever
        refine ⟨d, ?_⟩
        rw [drop_drop]
        exact ihSub (i + d) hb
    have hStuckTrue : ∀ d, (μ (i + d)).get off = true := by
      intro d; induction d with
      | zero => simpa using hbit
      | succ d ihd =>
        rcases (hStep (i + d)).1 ihd with hhit | hnext
        · rw [hSubFalse d] at hhit; cases hhit
        · exact hnext
    rcases hProm (off, off + 1) List.mem_cons_self i with ⟨m, him, hmProm⟩
    have hmEq : m = i + (m - i) := by omega
    rw [hmEq] at hmProm
    simp only [promiseMet, hStuckTrue (m - i), hSubFalse (m - i)] at hmProm
    cases hmProm

/-- Build a canonical `BitVec N` whose bits in `[off, off + ψ.numNodes)` encode semantic truth
of every subformula of `ψ` on suffix `τ`. -/
noncomputable def semanticBitsAux {S : Type} (τ : Behavior S) :
    Nat → NNFFormula S → (Nat → Bool) → (Nat → Bool)
  | off, .state P, acc =>
      fun k => if k = off then decide (P (τ 0)) else acc k
  | off, .and φ₁ φ₂, acc =>
      let a₁ := semanticBitsAux τ (off + 1) φ₁ acc
      let a₂ := semanticBitsAux τ (off + 1 + φ₁.numNodes) φ₂ a₁
      fun k => if k = off then decide (SatisfiesNNF τ (.and φ₁ φ₂)) else a₂ k
  | off, .or φ₁ φ₂, acc =>
      let a₁ := semanticBitsAux τ (off + 1) φ₁ acc
      let a₂ := semanticBitsAux τ (off + 1 + φ₁.numNodes) φ₂ a₁
      fun k => if k = off then decide (SatisfiesNNF τ (.or φ₁ φ₂)) else a₂ k
  | off, .always φ₁, acc =>
      let a₁ := semanticBitsAux τ (off + 1) φ₁ acc
      fun k => if k = off then decide (SatisfiesNNF τ (.always φ₁)) else a₁ k
  | off, .eventually φ₁, acc =>
      let a₁ := semanticBitsAux τ (off + 1) φ₁ acc
      fun k => if k = off then decide (SatisfiesNNF τ (.eventually φ₁)) else a₁ k

private theorem semanticBitsAux_frame {S : Type} (τ : Behavior S) :
    ∀ (off : Nat) (ψ : NNFFormula S) (acc : Nat → Bool) (k : Nat),
      (k < off ∨ off + ψ.numNodes ≤ k) →
      semanticBitsAux τ off ψ acc k = acc k
  | off, .state _, acc, k, hk => by
    simp only [NNFFormula.numNodes] at hk
    have hne : k ≠ off := by omega
    simp [semanticBitsAux, hne]
  | off, .and φ₁ φ₂, acc, k, hk => by
    simp only [NNFFormula.numNodes] at hk
    have hne : k ≠ off := by omega
    simp only [semanticBitsAux, hne, ↓reduceIte]
    rw [semanticBitsAux_frame τ (off + 1 + φ₁.numNodes) φ₂ _ k (by omega),
        semanticBitsAux_frame τ (off + 1) φ₁ _ k (by omega)]
  | off, .or φ₁ φ₂, acc, k, hk => by
    simp only [NNFFormula.numNodes] at hk
    have hne : k ≠ off := by omega
    simp only [semanticBitsAux, hne, ↓reduceIte]
    rw [semanticBitsAux_frame τ (off + 1 + φ₁.numNodes) φ₂ _ k (by omega),
        semanticBitsAux_frame τ (off + 1) φ₁ _ k (by omega)]
  | off, .always φ₁, acc, k, hk => by
    simp only [NNFFormula.numNodes] at hk
    have hne : k ≠ off := by omega
    simp only [semanticBitsAux, hne, ↓reduceIte]
    exact semanticBitsAux_frame τ (off + 1) φ₁ _ k (by omega)
  | off, .eventually φ₁, acc, k, hk => by
    simp only [NNFFormula.numNodes] at hk
    have hne : k ≠ off := by omega
    simp only [semanticBitsAux, hne, ↓reduceIte]
    exact semanticBitsAux_frame τ (off + 1) φ₁ _ k (by omega)

private theorem semanticBits_spec {S : Type} (τ : Behavior S) :
    ∀ (off : Nat) (ψ : NNFFormula S) (acc₁ acc₂ : Nat → Bool) (k : Nat),
      off ≤ k → k < off + ψ.numNodes →
      semanticBitsAux τ off ψ acc₁ k = semanticBitsAux τ off ψ acc₂ k := by
  intro off ψ
  induction ψ generalizing off with
  | state P =>
    intro acc₁ acc₂ k h1 h2
    simp only [NNFFormula.numNodes] at h2
    have : k = off := by omega
    subst this; simp [semanticBitsAux]
  | and φ₁ φ₂ ih1 ih2 | or φ₁ φ₂ ih1 ih2 =>
    intro acc₁ acc₂ k h1 h2
    simp only [NNFFormula.numNodes] at h2
    by_cases hk0 : k = off
    · subst hk0; simp [semanticBitsAux]
    · simp only [semanticBitsAux, hk0, ↓reduceIte]
      by_cases hmid : k < off + 1 + φ₁.numNodes
      · rw [semanticBitsAux_frame _ (off + 1 + φ₁.numNodes) φ₂ _ k (Or.inl hmid),
            semanticBitsAux_frame _ (off + 1 + φ₁.numNodes) φ₂ _ k (Or.inl hmid)]
        exact ih1 (off + 1) acc₁ acc₂ k (by omega) hmid
      · exact ih2 (off + 1 + φ₁.numNodes) _ _ k (by omega) (by omega)
  | always φ₁ ih | eventually φ₁ ih =>
    intro acc₁ acc₂ k h1 h2
    simp only [NNFFormula.numNodes] at h2
    by_cases hk0 : k = off
    · subst hk0; simp [semanticBitsAux]
    · simp only [semanticBitsAux, hk0, ↓reduceIte]
      exact ih (off + 1) acc₁ acc₂ k (by omega) (by omega)

private theorem semanticBits_sub {S : Type} {N : Nat} (σ : Behavior S)
    (f : Nat → Nat → Bool) :
    ∀ (ψ : NNFFormula S) (off : Nat),
      off + ψ.numNodes ≤ N →
      (∀ i k, off ≤ k → k < off + ψ.numNodes →
        (BoolVec.ofFn N (f i)).get k =
          semanticBitsAux (σ.drop i) off ψ (fun _ => false) k) →
      (∀ i, ((BoolVec.ofFn N (f i)).get off = true ↔ SatisfiesNNF (σ.drop i) ψ)) ∧
      (∀ i, LocalConsistent (σ i) (BoolVec.ofFn N (f i)) off ψ) ∧
      (∀ i, StepConsistent (BoolVec.ofFn N (f i)) (BoolVec.ofFn N (f (i + 1))) off ψ) ∧
      (∀ p ∈ evPairs off ψ, ∀ k, ∃ m, k ≤ m ∧ promiseMet (BoolVec.ofFn N (f m)) p = true) := by
  intro ψ
  induction ψ with
  | state P =>
    intro off hBound hSlice
    have hRoot : ∀ i, (BoolVec.ofFn N (f i)).get off = true ↔ SatisfiesNNF (σ.drop i) (.state P) := by
      intro i
      rw [hSlice i off (Nat.le_refl off) (by simp [NNFFormula.numNodes])]
      simp [semanticBitsAux, SatisfiesNNF]
    exact ⟨hRoot, fun i hb => by simpa [SatisfiesNNF, Behavior.drop] using (hRoot i).1 hb,
           fun _ => trivial, fun _ hp => by cases hp⟩
  | and φ₁ φ₂ ih1 ih2 =>
    intro off hBound hSlice
    simp only [NNFFormula.numNodes] at hBound
    have hRoot : ∀ i, (BoolVec.ofFn N (f i)).get off = true ↔ SatisfiesNNF (σ.drop i) (.and φ₁ φ₂) := by
      intro i
      rw [hSlice i off (Nat.le_refl off) (by simp [NNFFormula.numNodes]; omega)]
      simp [semanticBitsAux]
    have hSl1 : ∀ i k, off + 1 ≤ k → k < off + 1 + φ₁.numNodes →
        (BoolVec.ofFn N (f i)).get k =
          semanticBitsAux (σ.drop i) (off + 1) φ₁ (fun _ => false) k := by
      intro i k h1 h2
      rw [hSlice i k (by omega) (by simp [NNFFormula.numNodes]; omega)]
      have hne : k ≠ off := by omega
      simp only [semanticBitsAux, hne, ↓reduceIte]
      rw [semanticBitsAux_frame _ (off + 1 + φ₁.numNodes) φ₂ _ k (Or.inl h2)]
    have hSl2 : ∀ i k, off + 1 + φ₁.numNodes ≤ k → k < off + 1 + φ₁.numNodes + φ₂.numNodes →
        (BoolVec.ofFn N (f i)).get k =
          semanticBitsAux (σ.drop i) (off + 1 + φ₁.numNodes) φ₂ (fun _ => false) k := by
      intro i k h1 h2
      rw [hSlice i k (by omega) (by simp [NNFFormula.numNodes]; omega)]
      have hne : k ≠ off := by omega
      simp only [semanticBitsAux, hne, ↓reduceIte]
      exact semanticBits_spec (σ.drop i) (off + 1 + φ₁.numNodes) φ₂ _ _ k h1 h2
    rcases ih1 (off + 1) (by omega) hSl1 with ⟨hr1, hl1, hst1, hpr1⟩
    rcases ih2 (off + 1 + φ₁.numNodes) (by omega) hSl2 with ⟨hr2, hl2, hst2, hpr2⟩
    refine ⟨hRoot, fun i => ⟨fun hb => ?_, hl1 i, hl2 i⟩, fun i => ⟨hst1 i, hst2 i⟩,
            fun p hp => (List.mem_append.1 hp).elim (hpr1 p) (hpr2 p)⟩
    rcases (hRoot i).1 hb with ⟨s1, s2⟩
    exact ⟨(hr1 i).2 s1, (hr2 i).2 s2⟩
  | or φ₁ φ₂ ih1 ih2 =>
    intro off hBound hSlice
    simp only [NNFFormula.numNodes] at hBound
    have hRoot : ∀ i, (BoolVec.ofFn N (f i)).get off = true ↔ SatisfiesNNF (σ.drop i) (.or φ₁ φ₂) := by
      intro i
      rw [hSlice i off (Nat.le_refl off) (by simp [NNFFormula.numNodes]; omega)]
      simp [semanticBitsAux]
    have hSl1 : ∀ i k, off + 1 ≤ k → k < off + 1 + φ₁.numNodes →
        (BoolVec.ofFn N (f i)).get k =
          semanticBitsAux (σ.drop i) (off + 1) φ₁ (fun _ => false) k := by
      intro i k h1 h2
      rw [hSlice i k (by omega) (by simp [NNFFormula.numNodes]; omega)]
      have hne : k ≠ off := by omega
      simp only [semanticBitsAux, hne, ↓reduceIte]
      rw [semanticBitsAux_frame _ (off + 1 + φ₁.numNodes) φ₂ _ k (Or.inl h2)]
    have hSl2 : ∀ i k, off + 1 + φ₁.numNodes ≤ k → k < off + 1 + φ₁.numNodes + φ₂.numNodes →
        (BoolVec.ofFn N (f i)).get k =
          semanticBitsAux (σ.drop i) (off + 1 + φ₁.numNodes) φ₂ (fun _ => false) k := by
      intro i k h1 h2
      rw [hSlice i k (by omega) (by simp [NNFFormula.numNodes]; omega)]
      have hne : k ≠ off := by omega
      simp only [semanticBitsAux, hne, ↓reduceIte]
      exact semanticBits_spec (σ.drop i) (off + 1 + φ₁.numNodes) φ₂ _ _ k h1 h2
    rcases ih1 (off + 1) (by omega) hSl1 with ⟨hr1, hl1, hst1, hpr1⟩
    rcases ih2 (off + 1 + φ₁.numNodes) (by omega) hSl2 with ⟨hr2, hl2, hst2, hpr2⟩
    refine ⟨hRoot, fun i => ⟨fun hb => ?_, hl1 i, hl2 i⟩, fun i => ⟨hst1 i, hst2 i⟩,
            fun p hp => (List.mem_append.1 hp).elim (hpr1 p) (hpr2 p)⟩
    rcases (hRoot i).1 hb with s1 | s2
    · exact Or.inl ((hr1 i).2 s1)
    · exact Or.inr ((hr2 i).2 s2)
  | always φ₁ ih =>
    intro off hBound hSlice
    simp only [NNFFormula.numNodes] at hBound
    have hRoot : ∀ i, (BoolVec.ofFn N (f i)).get off = true ↔ SatisfiesNNF (σ.drop i) (.always φ₁) := by
      intro i
      rw [hSlice i off (Nat.le_refl off) (by simp [NNFFormula.numNodes]; omega)]
      simp [semanticBitsAux]
    have hSl1 : ∀ i k, off + 1 ≤ k → k < off + 1 + φ₁.numNodes →
        (BoolVec.ofFn N (f i)).get k =
          semanticBitsAux (σ.drop i) (off + 1) φ₁ (fun _ => false) k := by
      intro i k h1 h2
      rw [hSlice i k (by omega) (by simp [NNFFormula.numNodes]; omega)]
      have hne : k ≠ off := by omega
      simp [semanticBitsAux, hne]
    rcases ih (off + 1) (by omega) hSl1 with ⟨hr1, hl1, hst1, hpr1⟩
    refine ⟨hRoot, fun i => ⟨fun hb => (hr1 i).2 ?_, hl1 i⟩,
            fun i => ⟨fun hb => (hRoot (i + 1)).2 fun d => ?_, hst1 i⟩, hpr1⟩
    · have hall := (hRoot i).1 hb 0
      rw [drop_drop, Nat.add_zero] at hall; exact hall
    · have hall := (hRoot i).1 hb (1 + d)
      rw [drop_drop] at hall ⊢
      have heq : i + (1 + d) = i + 1 + d := by omega
      rw [← heq]; exact hall
  | eventually φ₁ ih =>
    intro off hBound hSlice
    simp only [NNFFormula.numNodes] at hBound
    have hRoot : ∀ i, (BoolVec.ofFn N (f i)).get off = true ↔ SatisfiesNNF (σ.drop i) (.eventually φ₁) := by
      intro i
      rw [hSlice i off (Nat.le_refl off) (by simp [NNFFormula.numNodes]; omega)]
      simp [semanticBitsAux]
    have hSl1 : ∀ i k, off + 1 ≤ k → k < off + 1 + φ₁.numNodes →
        (BoolVec.ofFn N (f i)).get k =
          semanticBitsAux (σ.drop i) (off + 1) φ₁ (fun _ => false) k := by
      intro i k h1 h2
      rw [hSlice i k (by omega) (by simp [NNFFormula.numNodes]; omega)]
      have hne : k ≠ off := by omega
      simp [semanticBitsAux, hne]
    rcases ih (off + 1) (by omega) hSl1 with ⟨hr1, hl1, hst1, hpr1⟩
    refine ⟨hRoot, hl1, fun i => ⟨fun hb => ?_, hst1 i⟩, ?_⟩
    · rcases (hRoot i).1 hb with ⟨d, hd⟩
      cases d with
      | zero =>
        rw [drop_drop, Nat.add_zero] at hd
        exact Or.inl ((hr1 i).2 hd)
      | succ d' =>
        right
        apply (hRoot (i + 1)).2
        refine ⟨d', ?_⟩
        rw [drop_drop] at hd ⊢
        have heq : i + (d' + 1) = i + 1 + d' := by omega
        rw [← heq]; exact hd
    · intro p hp k
      rcases List.mem_cons.1 hp with rfl | htl
      · by_cases hEv : SatisfiesNNF (σ.drop k) (.eventually φ₁)
        · rcases hEv with ⟨d, hd⟩
          rw [drop_drop] at hd
          refine ⟨k + d, Nat.le_add_right k d, ?_⟩
          simp only [promiseMet, (hr1 (k + d)).2 hd, Bool.or_true]
        · refine ⟨k, Nat.le_refl k, ?_⟩
          have hFalse : (BoolVec.ofFn N (f k)).get off = false := by
            cases hb : (BoolVec.ofFn N (f k)).get off
            · rfl
            · exact False.elim (hEv ((hRoot k).1 hb))
          simp [promiseMet, hFalse]
      · exact hpr1 p htl k

/-- **Tableau Soundness and Completeness (`tableau_sound_and_complete`):**
`SatisfiesNNF σ ψ` holds iff `σ` admits a locally & step-consistent bitvector tableau run
starting with bit `0` set and satisfying every eventuality promise infinitely often. -/
theorem tableau_sound_and_complete {S : Type} (σ : Behavior S) (ψ : NNFFormula S) :
    SatisfiesNNF σ ψ ↔
      ∃ μ : Nat → BoolVec ψ.numNodes,
        (μ 0).get 0 = true ∧
        (∀ i, LocalConsistent (σ i) (μ i) 0 ψ) ∧
        (∀ i, StepConsistent (μ i) (μ (i + 1)) 0 ψ) ∧
        (∀ p ∈ evPairs 0 ψ, ∀ k, ∃ m, k ≤ m ∧ promiseMet (μ m) p = true) := by
  constructor
  · intro hSat
    let f : Nat → Nat → Bool := fun i => semanticBitsAux (σ.drop i) 0 ψ (fun _ => false)
    have hSl : ∀ i k, 0 ≤ k → k < 0 + ψ.numNodes →
        (BoolVec.ofFn ψ.numNodes (f i)).get k =
          semanticBitsAux (σ.drop i) 0 ψ (fun _ => false) k := by
      intro i k _ hk; exact get_ofFn ψ.numNodes (f i) (by omega)
    rcases semanticBits_sub σ f ψ 0 (by omega) hSl with ⟨hr, hl, hs, hp⟩
    have h0 : σ.drop 0 = σ := funext fun r => by simp [Behavior.drop]
    exact ⟨fun i => BoolVec.ofFn ψ.numNodes (f i),
      (hr 0).2 (h0.symm ▸ hSat), hl, hs, hp⟩
  · rintro ⟨μ, h0, hl, hs, hp⟩
    have hSat := tableau_run_sound σ μ ψ 0 hl hs hp 0 h0
    have hd0 : σ.drop 0 = σ := funext fun r => by simp [Behavior.drop]
    rwa [hd0] at hSat

/-! ## Degeneralized Product System & End-to-End Finite-State LTL Model Checking -/

/-- Auxiliary product state: `some (bits, counter)` during active tableau tracking, or
`none` (a non-accepting sink ensuring `Enabled` of lifted model actions matches `M`!). -/
abbrev TableauAux (N K : Nat) := Option (BoolVec N × Fin (K + 1))

/-- Advance the degeneralizer counter `c : Fin (K + 1)` across `promises` (length `K`). -/
def nextCounter {N : Nat} (promises : List (Nat × Nat))
    (bits : BoolVec N) (c : Fin (promises.length + 1)) : Fin (promises.length + 1) :=
  if h : c.1 < promises.length then
    if promiseMet bits (promises[c.1]'h) then ⟨c.1 + 1, by omega⟩ else c
  else
    ⟨0, by omega⟩

private theorem nextCounter_lt {N : Nat} (promises : List (Nat × Nat))
    (bits : BoolVec N) (c : Fin (promises.length + 1)) (h : c.1 < promises.length) :
    (nextCounter promises bits c).1 =
      if promiseMet bits (promises[c.1]'h) = true then c.1 + 1 else c.1 := by
  simp only [nextCounter, h, ↓reduceDIte]
  split <;> rfl

private theorem nextCounter_ge {N : Nat} (promises : List (Nat × Nat))
    (bits : BoolVec N) (c : Fin (promises.length + 1)) (h : ¬ c.1 < promises.length) :
    (nextCounter promises bits c).1 = 0 := by
  simp [nextCounter, h]

/-- Product transition system `M × Tableau(ψ) × Degeneralizer`. -/
def tableauProduct {S : Type} (M : TransitionSystem S) (ψ : NNFFormula S) :
    TransitionSystem (S × TableauAux ψ.numNodes (evPairs 0 ψ).length) where
  init := fun (s₀, aux) =>
    M.init s₀ ∧
    ∃ bits : BoolVec ψ.numNodes,
      aux = some (bits, ⟨0, by omega⟩) ∧
      bits.get 0 = true ∧
      LocalConsistent s₀ bits 0 ψ
  next := fun (s, aux) (s', aux') =>
    match aux, aux' with
    | _, none => M.next s s'
    | some (bits, c), some (bits', c') =>
        (M.next s s' ∨ s' = s) ∧
        StepConsistent bits bits' 0 ψ ∧
        LocalConsistent s' bits' 0 ψ ∧
        c' = nextCounter (evPairs 0 ψ) bits c
    | none, some _ => False

/-- Lift an action `A` of `M` onto the product state space (model-state transition only). -/
def liftProductAction {St : Type} {n k : Nat}
    (A : St → St → Prop) :
    (St × TableauAux n k) → (St × TableauAux n k) → Prop :=
  fun p₁ p₂ => NonStutterStep A p₁.1 p₂.1

/-- Single Büchi acceptance predicate on the degeneralized product: active state at `c = K`! -/
def tableauAccept {S : Type} (ψ : NNFFormula S) :
    (S × TableauAux ψ.numNodes (evPairs 0 ψ).length) → Prop
  | (_, some (_, c)) => c.1 = (evPairs 0 ψ).length
  | (_, none) => False

/-- Built-in degeneralizer progress action: fires on transitions out of accepting `c = K` states
so `K > 0` runs cannot stutter forever at `c = K` without cycling through `0 .. K - 1`. -/
def tableauResetAction {S : Type} (M : TransitionSystem S) (ψ : NNFFormula S) :
    (S × TableauAux ψ.numNodes (evPairs 0 ψ).length) →
    (S × TableauAux ψ.numNodes (evPairs 0 ψ).length) → Prop :=
  fun p₁ p₂ => 0 < (evPairs 0 ψ).length ∧ (tableauProduct M ψ).next p₁ p₂ ∧ tableauAccept ψ p₁

/-- Finiteness of `BoolVec N × Fin M` and `Option` transfers `FiniteStates S` to the product! -/
def finiteBoolVec : (n : Nat) → List (BoolVec n)
  | 0 => [.nil]
  | n + 1 =>
      let prev := finiteBoolVec n
      (prev.map fun b => .cons false b) ++ (prev.map fun b => .cons true b)

private theorem mem_finiteBoolVec : ∀ {n : Nat} (b : BoolVec n), b ∈ finiteBoolVec n
  | 0, .nil => List.mem_singleton.2 rfl
  | n + 1, .cons bit bs => by
    have hbs : bs ∈ finiteBoolVec n := mem_finiteBoolVec bs
    simp only [finiteBoolVec, List.mem_append, List.mem_map]
    cases bit
    · exact Or.inl ⟨bs, hbs, rfl⟩
    · exact Or.inr ⟨bs, hbs, rfl⟩

def finiteTableauProduct {S : Type} (fs : FiniteStates S) (N K : Nat) :
    FiniteStates (S × TableauAux N K) where
  states :=
    let bvs := finiteBoolVec N
    let fins := List.finRange (K + 1)
    let auxs : List (TableauAux N K) :=
      none :: (bvs.foldr (fun b acc => (fins.map fun c => some (b, c)) ++ acc) [])
    fs.states.foldr (fun s acc => (auxs.map fun a => (s, a)) ++ acc) []
  complete := by
    rintro ⟨s, aux⟩
    have hAuxMem : aux ∈ (none :: ((finiteBoolVec N).foldr
        (fun b acc => ((List.finRange (K + 1)).map fun c => some (b, c)) ++ acc) [])) := by
      cases aux with
      | none => exact List.mem_cons_self
      | some bc =>
        rcases bc with ⟨b, c⟩
        apply List.mem_cons_of_mem
        have hb := mem_finiteBoolVec b
        have hc : c ∈ List.finRange (K + 1) := List.mem_finRange c
        have hInBvs : ∀ bvs : List (BoolVec N), b ∈ bvs →
            some (b, c) ∈ bvs.foldr (fun b₀ acc => ((List.finRange (K + 1)).map fun c₀ => some (b₀, c₀)) ++ acc) [] := by
          intro bvs hmem
          induction bvs with
          | nil => cases hmem
          | cons b₀ bs ih =>
            simp only [List.foldr_cons, List.mem_append, List.mem_map]
            rcases List.mem_cons.1 hmem with rfl | htl
            · exact Or.inl ⟨c, hc, rfl⟩
            · exact Or.inr (ih htl)
        exact hInBvs _ hb
    have hs := fs.complete s
    have hInStates : ∀ ss : List S, s ∈ ss →
        (s, aux) ∈ ss.foldr (fun s₀ acc =>
          ((none :: ((finiteBoolVec N).foldr
            (fun b acc => ((List.finRange (K + 1)).map fun c => some (b, c)) ++ acc) [])).map
            fun a => (s₀, a)) ++ acc) [] := by
      intro ss hmem
      induction ss with
      | nil => cases hmem
      | cons s₀ ss ih =>
        simp only [List.foldr_cons, List.mem_append, List.mem_map]
        rcases List.mem_cons.1 hmem with rfl | htl
        · exact Or.inl ⟨aux, hAuxMem, rfl⟩
        · exact Or.inr (ih htl)
    exact hInStates _ hs

/-- Run the degeneralizer counter along a tableau bit-vector sequence `μ`. -/
def runCounter {N : Nat} (promises : List (Nat × Nat)) (μ : Nat → BoolVec N) :
    Nat → Fin (promises.length + 1)
  | 0 => ⟨0, by omega⟩
  | i + 1 => nextCounter promises (μ i) (runCounter promises μ i)

private theorem liftAction_enabled_iff {S : Type} {N K : Nat}
    (A : S → S → Prop) (p : S × TableauAux N K) :
    Enabled (@liftProductAction S N K A) p ↔ Enabled A p.1 := by
  constructor
  · rintro ⟨p', hp', _⟩; exact ⟨p'.1, hp'⟩
  · rintro ⟨s', hs'⟩
    exact ⟨(s', none), hs', fun heq => hs'.2 (congrArg Prod.fst heq)⟩

private theorem self_stepConsistent {S : Type} {N : Nat} (b : BoolVec N) :
    ∀ (off : Nat) (sub : NNFFormula S), StepConsistent b b off sub := by
  intro off sub
  induction sub generalizing off with
  | state _ => trivial
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => exact ⟨ih1 (off + 1), ih2 _⟩
  | always _ ih => exact ⟨id, ih (off + 1)⟩
  | eventually _ ih => exact ⟨Or.inr, ih (off + 1)⟩

/-- **End-to-End Finite-State LTL Model-Checking Theorem
(`ltl_violation_iff_product_fairCycle`, RFD0006):**
Over any `fs : FiniteStates S`, a `StateBased` temporal property `φ` is violated by some
fair behavior of `M` (under `wfList` and `sfList`) **iff** some initial state of the finite
degeneralized tableau product `tableauProduct M (toNNF false φ)` admits a `FairCycleWitness`! -/
theorem ltl_violation_iff_product_fairCycle {S : Type} (fs : FiniteStates S)
    (M : TransitionSystem S) (wfList sfList : List (S → S → Prop))
    (φ : TemporalFormula S) (hSB : φ.StateBased) :
    let ψ := toNNF false φ
    let prodWf := tableauResetAction M ψ :: wfList.map (@liftProductAction S ψ.numNodes (evPairs 0 ψ).length)
    let prodSf := sfList.map (@liftProductAction S ψ.numNodes (evPairs 0 ψ).length)
    (∃ s₀, M.init s₀ ∧ ∃ σ, ValidFrom M s₀ σ ∧
      (∀ A ∈ wfList, WeakFair A σ) ∧
      (∀ A ∈ sfList, StrongFair A σ) ∧
      ¬ Satisfies σ φ) ↔
    (∃ p₀, (tableauProduct M ψ).init p₀ ∧
      FairCycleWitness (tableauProduct M ψ) prodWf prodSf (tableauAccept ψ) p₀) := by
  dsimp only
  let ψ := toNNF false φ
  let N := ψ.numNodes
  let proms := evPairs 0 ψ
  let K := proms.length
  let ProdM := tableauProduct M ψ
  let liftA := @liftProductAction S N K
  let resetA := tableauResetAction M ψ
  let prodWf := resetA :: wfList.map liftA
  let prodSf := sfList.map liftA
  let fsProd := finiteTableauProduct fs N K
  have hFC : ∀ p₀, FairCycleWitness ProdM prodWf prodSf (tableauAccept ψ) p₀ ↔
      HasFairAcceptingRun ProdM prodWf prodSf (tableauAccept ψ) p₀ :=
    fun p₀ => (fairBuchi_iff_fairCycleWitness fsProd ProdM prodWf prodSf (tableauAccept ψ) p₀).symm
  constructor
  · -- (→) Completeness: lift violating `(s₀, σ)` into a fair accepting run of `ProdM`!
    rintro ⟨s₀, hInitS, σ, hValS, hWF, hSF, hNotSat⟩
    have hNNF : SatisfiesNNF σ ψ := (satisfiesNNF_toNNF φ hSB σ).2.2 hNotSat
    rcases (tableau_sound_and_complete σ ψ).1 hNNF with ⟨μ, hμ0, hLoc, hStep, hProm⟩
    let cnt := runCounter proms μ
    let π : Behavior (S × TableauAux N K) := fun i => (σ i, some (μ i, cnt i))
    have hInitP : ProdM.init (π 0) :=
      ⟨hValS.1 ▸ hInitS, μ 0, rfl, hμ0, hLoc 0⟩
    have hValP : ValidFrom ProdM (π 0) π :=
      ⟨rfl, fun i => Or.inl ⟨hValS.2 i, hStep i, hLoc (i + 1), rfl⟩⟩
    -- Prove `cnt` hits `K` infinitely often because each `proms[j]` holds infinitely often!
    have hAccP : ∀ k, ∃ m, k ≤ m ∧ tableauAccept ψ (π m) := by
      have hReachK : ∀ rem start, K - (cnt start).1 = rem → ∃ m, start ≤ m ∧ (cnt m).1 = K := by
        intro rem
        induction rem using Nat.strongRecOn with
        | ind rem ih =>
          intro start hrem
          by_cases hAtK : (cnt start).1 = K
          · exact ⟨start, Nat.le_refl start, hAtK⟩
          · have hltK : (cnt start).1 < K := by have := (cnt start).2; omega
            let j := (cnt start).1
            have hpMem : proms[j]'hltK ∈ proms := List.getElem_mem hltK
            rcases hProm _ hpMem start with ⟨mHit, hmStart, hmMet⟩
            by_cases hChanged : ∃ r, start ≤ r ∧ r < mHit ∧ (cnt (r + 1)).1 ≠ j
            · rcases hChanged with ⟨r, hr1, hr2, hrNe⟩
              rcases least_nat_witness
                (Q := fun d => (cnt (start + d)).1 ≠ j) (N := r + 1 - start)
                (by have heq : start + (r + 1 - start) = r + 1 := by omega
                    rw [heq]; exact hrNe) with ⟨d, _, hdNe, hdMin⟩
              cases d with
              | zero => exact False.elim (hdNe rfl)
              | succ q =>
                have hprevJ : (cnt (start + q)).1 = j :=
                  Classical.byContradiction (hdMin q (Nat.lt_succ_self q))
                have hstepQ : cnt (start + (q + 1)) = nextCounter proms (μ (start + q)) (cnt (start + q)) := by
                  have hassoc : start + (q + 1) = (start + q) + 1 := by omega
                  rw [hassoc]; rfl
                have hnextVal : (cnt (start + (q + 1))).1 = j + 1 := by
                  have hltQ : (cnt (start + q)).1 < proms.length := by
                    change (cnt (start + q)).1 < K; omega
                  rw [hstepQ, nextCounter_lt proms (μ (start + q)) (cnt (start + q)) hltQ]
                  by_cases hpm : promiseMet (μ (start + q)) (proms[(cnt (start + q)).1]'hltQ) = true
                  · rw [ite_eq_left_iff.2 (fun hno => False.elim (hno hpm)), hprevJ]
                  · exfalso; apply hdNe
                    rw [hstepQ, nextCounter_lt proms (μ (start + q)) (cnt (start + q)) hltQ,
                        ite_eq_right_iff.2 (fun hyes => False.elim (hpm hyes)), hprevJ]
                rcases ih (K - (j + 1)) (by omega) (start + (q + 1)) (by omega) with ⟨m, hm1, hm2⟩
                exact ⟨m, by omega, hm2⟩
            · have hStayed : ∀ d, d ≤ mHit - start → (cnt (start + d)).1 = j := by
                intro d; induction d with
                | zero => intro _; simp [j]
                | succ d ihd =>
                  intro hdle
                  have hprev := ihd (by omega)
                  refine Classical.byContradiction fun hne =>
                    hChanged ⟨start + d, by omega, by omega, ?_⟩
                  have hassoc : start + d + 1 = start + (d + 1) := by omega
                  rw [hassoc]; exact hne
              have hmJ : (cnt mHit).1 = j := by
                have heq : start + (mHit - start) = mHit := by omega
                rw [← heq]; exact hStayed (mHit - start) (Nat.le_refl _)
              have hltM : (cnt mHit).1 < proms.length := hmJ ▸ hltK
              have hAdv : (cnt (mHit + 1)).1 = j + 1 := by
                have hstepM : cnt (mHit + 1) = nextCounter proms (μ mHit) (cnt mHit) := rfl
                rw [hstepM, nextCounter_lt proms (μ mHit) (cnt mHit) hltM]
                have hpEq : proms[(cnt mHit).1]'hltM = proms[j]'hltK := by
                  have hIdxEq : (cnt mHit).1 = j := hmJ
                  revert hltM
                  rw [hIdxEq]
                  intro _; rfl
                rw [hpEq, ite_eq_left_iff.2 (fun hno => False.elim (hno hmMet)), hmJ]
              rcases ih (K - (j + 1)) (by omega) (mHit + 1) (by omega) with ⟨m, hm1, hm2⟩
              exact ⟨m, by omega, hm2⟩
      intro k
      rcases hReachK (K - (cnt k).1) k rfl with ⟨m, hkm, hmK⟩
      exact ⟨m, hkm, hmK⟩
    have hLiftWF : ∀ A_p ∈ prodWf, WeakFair A_p π := by
      intro A_p hmem
      rcases List.mem_cons.1 hmem with rfl | htl
      · by_cases hK0 : K = 0
        · left; intro k
          refine ⟨k, Nat.le_refl k, ?_⟩
          rintro ⟨_, ⟨hposK, _⟩, _⟩
          change 0 < K at hposK
          omega
        · have hKPos : 0 < K := by omega
          right; intro k
          rcases hAccP k with ⟨m, hkm, hmAcc⟩
          refine ⟨m, hkm, ⟨⟨hKPos, ⟨hValS.2 m, hStep m, hLoc (m + 1), rfl⟩, hmAcc⟩, ?_⟩⟩
          intro heq
          have hcEq : (cnt (m + 1)).1 = (cnt m).1 := by
            dsimp only [π] at heq
            injection heq with _ hsEq
            injection hsEq with hpEq
            injection hpEq with _ hc'
            exact congrArg Fin.val hc'
          have hmK : (cnt m).1 = K := hmAcc
          have hm1Zero : (cnt (m + 1)).1 = 0 := by
            have hstepM : cnt (m + 1) = nextCounter proms (μ m) (cnt m) := rfl
            have hnotlt : ¬ (cnt m).1 < proms.length := by change ¬ (cnt m).1 < K; omega
            rw [hstepM, nextCounter_ge proms (μ m) (cnt m) hnotlt]
          omega
      · rcases List.mem_map.1 htl with ⟨A, hA, rfl⟩
        rcases hWF A hA with hDis | hAct
        · left; intro k
          rcases hDis k with ⟨m, hkm, hmDis⟩
          exact ⟨m, hkm, fun hen => hmDis ((liftAction_enabled_iff A (π m)).1 hen)⟩
        · right; intro k
          rcases hAct k with ⟨m, hkm, hmAct⟩
          exact ⟨m, hkm, hmAct, fun heq => hmAct.2 (congrArg Prod.fst heq)⟩
    have hLiftSF : ∀ A_p ∈ prodSf, StrongFair A_p π := by
      intro A_p hmem
      rcases List.mem_map.1 hmem with ⟨A, hA, rfl⟩
      rcases hSF A hA with ⟨k₀, hk₀⟩ | hAct
      · left; exact ⟨k₀, fun m hm hen => hk₀ m hm ((liftAction_enabled_iff A (π m)).1 hen)⟩
      · right; intro k
        rcases hAct k with ⟨m, hkm, hmAct⟩
        exact ⟨m, hkm, hmAct, fun heq => hmAct.2 (congrArg Prod.fst heq)⟩
    exact ⟨π 0, hInitP, (hFC (π 0)).2 ⟨π, hValP, hLiftWF, hLiftSF, hAccP⟩⟩
  · -- (←) Soundness: project a fair accepting run `π` of `ProdM` back to `M`!
    rintro ⟨p₀, hInitP, hFCWit⟩
    rcases (hFC p₀).1 hFCWit with ⟨π, hValP, hLiftWF, hLiftSF, hAccP⟩
    have hAllSome : ∀ i, ∃ bits c, (π i).2 = some (bits, c) := by
      intro i
      cases h2 : (π i).2 with
      | some bc => exact ⟨bc.1, bc.2, rfl⟩
      | none =>
        have hTrapNone : ∀ d, (π (i + d)).2 = none := by
          intro d; induction d with
          | zero => simpa using h2
          | succ d ihd =>
            have hst := hValP.2 (i + d)
            have hassoc : i + (d + 1) = i + d + 1 := by omega
            rw [hassoc]
            rcases hst with hnext | hstut
            · generalize hpi : π (i + d) = q₁ at ihd hnext
              generalize hpi1 : π (i + d + 1) = q₂ at hnext
              rcases q₁ with ⟨s₁, a₁⟩; rcases q₂ with ⟨s₂, a₂⟩
              dsimp only at ihd; subst ihd
              cases a₂ with
              | none => rfl
              | some _ => exact False.elim hnext
            · rw [hstut, ihd]
        rcases hAccP i with ⟨m, him, hmAcc⟩
        have hmEq : m = i + (m - i) := by omega
        rw [hmEq] at hmAcc
        rcases hpm : π (i + (m - i)) with ⟨sm, am⟩
        have hnone : am = none := by have := hTrapNone (m - i); rwa [hpm] at this
        rw [hpm, hnone] at hmAcc
        exact False.elim hmAcc
    let σ : Behavior S := fun i => (π i).1
    let μ : Nat → BoolVec N := fun i => (Classical.choose (hAllSome i))
    let cnt : Nat → Fin (K + 1) := fun i => Classical.choose (Classical.choose_spec (hAllSome i))
    have hπForm : ∀ i, π i = (σ i, some (μ i, cnt i)) := by
      intro i
      exact Prod.ext rfl (Classical.choose_spec (Classical.choose_spec (hAllSome i)))
    have hInit0 : M.init (σ 0) ∧ (μ 0).get 0 = true ∧ LocalConsistent (σ 0) (μ 0) 0 ψ := by
      have hp0 := hValP.1
      rw [← hp0, hπForm 0] at hInitP
      rcases hInitP with ⟨hI, bits, hEqSome, hb0, hL0⟩
      injection hEqSome with hPair
      injection hPair with hbEq _
      subst hbEq; exact ⟨hI, hb0, hL0⟩
    have hLocAll : ∀ j, LocalConsistent (σ j) (μ j) 0 ψ := by
      intro j; induction j with
      | zero => exact hInit0.2.2
      | succ j ihj =>
        rcases hValP.2 j with hn | hst
        · rw [hπForm j, hπForm (j + 1)] at hn; exact hn.2.2.1
        · rw [hπForm j, hπForm (j + 1)] at hst
          injection hst with hs' hsm'
          injection hsm' with hp'
          injection hp' with hm' _
          rw [hs', hm']; exact ihj
    have hStepProps : ∀ i,
        (M.next (σ i) (σ (i + 1)) ∨ σ (i + 1) = σ i) ∧
        StepConsistent (μ i) (μ (i + 1)) 0 ψ ∧
        (cnt (i + 1) = nextCounter proms (μ i) (cnt i) ∨
         (σ (i + 1) = σ i ∧ μ (i + 1) = μ i ∧ cnt (i + 1) = cnt i)) := by
      intro i
      rcases hValP.2 i with hnext | hstut
      · rw [hπForm i, hπForm (i + 1)] at hnext
        rcases hnext with ⟨hM, hSt, _, hCnt⟩
        exact ⟨hM, hSt, Or.inl hCnt⟩
      · rw [hπForm i, hπForm (i + 1)] at hstut
        injection hstut with hsEq hSomeEq
        injection hSomeEq with hPairEq
        injection hPairEq with hmEq hcEq
        refine ⟨Or.inr hsEq, ?_, Or.inr ⟨hsEq, hmEq, hcEq⟩⟩
        rw [hmEq]; exact self_stepConsistent (μ i) 0 ψ
    have hPromInf : ∀ p ∈ proms, ∀ k, ∃ m, k ≤ m ∧ promiseMet (μ m) p = true := by
      intro p hp k
      rcases List.getElem_of_mem hp with ⟨j, hjK, rfl⟩
      have hKPos : 0 < K := by omega
      have hWFReset : WeakFair resetA π := hLiftWF resetA List.mem_cons_self
      -- Step 1: hit `m₁ ≥ k` with `(cnt m₁).1 = K`
      rcases hAccP k with ⟨m₁, hkm₁, hm₁Acc⟩
      have hm₁K : (cnt m₁).1 = K := by rw [hπForm m₁] at hm₁Acc; exact hm₁Acc
      -- Step 2: `(cnt r).1` cannot stay `K` for all `r ≥ m₁` because `resetA` is enabled whenever `cnt = K > 0`!
      have hNotForeverK : ¬ ∀ r, m₁ ≤ r → (cnt r).1 = K := by
        intro hAllK
        have hEnR : ∀ r, m₁ ≤ r → Enabled resetA (π r) := by
          intro r hmr
          refine ⟨(σ r, some (μ r, ⟨0, by omega⟩)), ⟨⟨hKPos, ?_, ?_⟩, ?_⟩⟩
          · rw [hπForm r]
            refine ⟨Or.inr rfl, self_stepConsistent (μ r) 0 ψ, hLocAll r, ?_⟩
            apply Fin.ext
            have hrK := hAllK r hmr
            have hnotlt : ¬ (cnt r).1 < (evPairs 0 ψ).length := by
              change ¬ (cnt r).1 < K; omega
            simp [nextCounter, hnotlt]
          · rw [hπForm r]; exact hAllK r hmr
          · rw [hπForm r]; intro heq
            injection heq with _ hsEq
            injection hsEq with hpEq
            injection hpEq with _ hcEq
            have := congrArg Fin.val hcEq
            simp [hAllK r hmr] at this; omega
        rcases hWFReset with hDis | hAct
        · rcases hDis m₁ with ⟨r, hmr, hnr⟩
          exact hnr (hEnR r hmr)
        · rcases hAct m₁ with ⟨r, hmr, ⟨_, hprNext, _⟩, _⟩
          rw [hπForm r, hπForm (r + 1)] at hprNext
          have hcNext := hprNext.2.2.2
          have hrK := hAllK r hmr
          have hr1K := hAllK (r + 1) (by omega)
          have hnotlt : ¬ (cnt r).1 < (evPairs 0 ψ).length := by
            change ¬ (cnt r).1 < K; omega
          have : (cnt (r + 1)).1 = 0 := by rw [hcNext]; simp [nextCounter, hnotlt]
          omega
      rcases Classical.not_forall.mp hNotForeverK with ⟨rEnd, hrEnd⟩
      have hrEnd' : m₁ ≤ rEnd ∧ (cnt rEnd).1 ≠ K := by
        by_cases hle : m₁ ≤ rEnd
        · exact ⟨hle, fun hk' => hrEnd fun _ => hk'⟩
        · exact False.elim (hrEnd fun h => False.elim (hle h))
      -- Find first exit from `K`: `r₁ ≥ m₁` with `(cnt r₁).1 = K` and `(cnt (r₁ + 1)).1 = 0`!
      rcases least_nat_witness
        (Q := fun d => (cnt (m₁ + d)).1 ≠ K) (N := rEnd - m₁)
        (by rw [Nat.add_sub_of_le hrEnd'.1]; exact hrEnd'.2) with ⟨d₁, _, hd₁Ne, hd₁Min⟩
      cases d₁ with
      | zero => exact False.elim (hd₁Ne hm₁K)
      | succ q₁ =>
        have hprevK : (cnt (m₁ + q₁)).1 = K :=
          Classical.byContradiction (hd₁Min q₁ (Nat.lt_succ_self q₁))
        have hZeroStart : (cnt (m₁ + q₁ + 1)).1 = 0 := by
          rcases (hStepProps (m₁ + q₁)).2.2 with hcNext | ⟨_, _, hcEq⟩
          · have hnotlt : ¬ (cnt (m₁ + q₁)).1 < proms.length := by
              change ¬ (cnt (m₁ + q₁)).1 < K; omega
            rw [hcNext]; simp [nextCounter, hnotlt]
          · have hassoc : m₁ + (q₁ + 1) = m₁ + q₁ + 1 := by omega
            exact False.elim (hd₁Ne (by rw [hassoc, hcEq, hprevK]))
        -- Step 3: from `t₀ := m₁ + q₁ + 1` (`cnt = 0`), find the FIRST `d₂` with `(cnt (t₀ + d₂)).1 = K`!
        let t₀ := m₁ + q₁ + 1
        rcases hAccP t₀ with ⟨m₂, htm₂, hm₂Acc⟩
        have hm₂K : (cnt m₂).1 = K := by rw [hπForm m₂] at hm₂Acc; exact hm₂Acc
        rcases least_nat_witness
          (Q := fun d => (cnt (t₀ + d)).1 = K) (N := m₂ - t₀)
          (by rw [Nat.add_sub_of_le htm₂]; exact hm₂K) with ⟨d₂, _, hd₂K, hd₂Min⟩
        rcases least_nat_witness
          (Q := fun d => j + 1 ≤ (cnt (t₀ + d)).1) (N := d₂)
          (by omega) with ⟨dj, hdjLe, hdjGe, hdjMin⟩
        cases dj with
        | zero => simp [t₀, hZeroStart] at hdjGe
        | succ mOff =>
          have hmOffLt : ¬ (j + 1 ≤ (cnt (t₀ + mOff)).1) := hdjMin mOff (Nat.lt_succ_self mOff)
          have hmOffLtK : (cnt (t₀ + mOff)).1 < proms.length := by
            have hneK := hd₂Min mOff (by omega)
            have := (cnt (t₀ + mOff)).2
            change (cnt (t₀ + mOff)).1 < K
            omega
          have hm1Ge : j + 1 ≤ (cnt (t₀ + mOff + 1)).1 := by
            have hassoc : t₀ + (mOff + 1) = t₀ + mOff + 1 := by omega
            rwa [← hassoc]
          rcases (hStepProps (t₀ + mOff)).2.2 with hcNext | ⟨_, _, hcEq⟩
          · rw [hcNext] at hm1Ge
            have hnc : (nextCounter proms (μ (t₀ + mOff)) (cnt (t₀ + mOff))).1 =
                if promiseMet (μ (t₀ + mOff)) (proms[(cnt (t₀ + mOff)).1]'hmOffLtK) = true then
                  (cnt (t₀ + mOff)).1 + 1
                else (cnt (t₀ + mOff)).1 := by
              simp only [nextCounter, hmOffLtK, ↓reduceDIte]
              split <;> rfl
            rw [hnc] at hm1Ge
            by_cases hpm : promiseMet (μ (t₀ + mOff)) (proms[(cnt (t₀ + mOff)).1]'hmOffLtK) = true
            · rw [ite_eq_left_iff.2 (fun hno => False.elim (hno hpm))] at hm1Ge
              have hmEqJ : (cnt (t₀ + mOff)).1 = j := by omega
              refine ⟨t₀ + mOff, by omega, ?_⟩
              have hpEq : proms[j]'hjK = proms[(cnt (t₀ + mOff)).1]'hmOffLtK := by
                clear hnc hpm
                revert hmOffLtK
                rw [hmEqJ]
                intro _; rfl
              rw [hpEq]; exact hpm
            · rw [ite_eq_right_iff.2 (fun hyes => False.elim (hpm hyes))] at hm1Ge
              omega
          · rw [hcEq] at hm1Ge; omega
    -- Apply `tableau_sound_and_complete` to conclude `SatisfiesNNF σ ψ` (`¬ Satisfies σ φ`)!
    have hSatNNF : SatisfiesNNF σ ψ :=
      (tableau_sound_and_complete σ ψ).2
        ⟨μ, hInit0.2.1, hLocAll, fun i => (hStepProps i).2.1, hPromInf⟩
    refine ⟨σ 0, hInit0.1, σ, ⟨rfl, fun i => (hStepProps i).1⟩, ?_, ?_,
      (satisfiesNNF_toNNF φ hSB σ).2.1 hSatNNF⟩
    · intro A hA
      have hWFL := hLiftWF (liftA A) (List.mem_cons_of_mem _ (List.mem_map_of_mem hA))
      rcases hWFL with hDis | hAct
      · left; intro k
        rcases hDis k with ⟨m, hkm, hnm⟩
        exact ⟨m, hkm, fun hen => hnm ((liftAction_enabled_iff A (π m)).2 hen)⟩
      · right; intro k
        rcases hAct k with ⟨m, hkm, hmAct, _⟩
        exact ⟨m, hkm, hmAct⟩
    · intro A hA
      have hSFL := hLiftSF (liftA A) (List.mem_map_of_mem hA)
      rcases hSFL with ⟨k₀, hk₀⟩ | hAct
      · left; exact ⟨k₀, fun m hm hen => hk₀ m hm ((liftAction_enabled_iff A (π m)).2 hen)⟩
      · right; intro k
        rcases hAct k with ⟨m, hkm, hmAct, _⟩
        exact ⟨m, hkm, hmAct⟩

end TypedTLA
