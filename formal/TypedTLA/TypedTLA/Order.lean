import TypedTLA.Syntax

/-!
# Typed TLA: Canonical Strict Total Order and Deterministic Choice

Defines an explicit canonical three-way comparator `Val.cmp : Val → Val → Ordering`
over all finite values (including tagged sums `inl`/`inr`, length-then-lexicographic
sequences, sets, and maps), derives `DecidableEq Val`, proves strict total order
axioms (reflexivity, antisymmetry, transitivity, trichotomy, irreflexivity), and proves:
- `well_order_fin`: every nonempty finite list of values has a unique minimum witness;
- `chooseMin_ext`: deterministic choice depends only on set membership;
- `forall_order_indep`: well-defined universal/existential quantification is invariant
  under any reordering of the finite domain.
-/

namespace TypedTLA

/-- Sub-rank `0..7` across the 8 fixed-width types `(sign, width)`. -/
def Val.bvTag (s : Signedness) (w : IntWidth) : Nat :=
  4 * s.rank + w.rank

def Val.tagRank : Val → Nat
  | .bool _ => 0
  | .int _ => 1
  | .atom _ => 2
  | .pair _ _ => 3
  | .inl _ => 4
  | .inr _ => 5
  | .set _ => 6
  | .map _ => 7
  | .seq _ => 8
  | .bv _ _ _ => 9

private theorem bvTag_inj {s₁ s₂ : Signedness} {w₁ w₂ : IntWidth} :
    Val.bvTag s₁ w₁ = Val.bvTag s₂ w₂ ↔ s₁ = s₂ ∧ w₁ = w₂ := by
  cases s₁ <;> cases s₂ <;> cases w₁ <;> cases w₂ <;> decide

private theorem bvToIntVal_inj {s : Signedness} {w : IntWidth} {a b : BitVec w.bits}
    (h : bvToIntVal s a = bvToIntVal s b) : a = b := by
  cases s with
  | unsigned =>
    simp only [bvToIntVal] at h
    exact BitVec.eq_of_toNat_eq (by omega)
  | signed =>
    simp only [bvToIntVal] at h
    exact BitVec.eq_of_toInt_eq h

mutual
/-- Canonical total three-way comparator on finite Typed TLA values. -/
def Val.cmp : Val → Val → Ordering
  | .bool a, .bool b => compare a b
  | .int a, .int b => compare a b
  | .bv s₁ w₁ a, .bv s₂ w₂ b =>
      if s₁ = s₂ ∧ w₁ = w₂ then
        compare (bvToIntVal s₁ a) (bvToIntVal s₂ b)
      else
        compare (Val.bvTag s₁ w₁) (Val.bvTag s₂ w₂)
  | .atom a, .atom b => compare a b
  | .pair a₁ b₁, .pair a₂ b₂ =>
      match Val.cmp a₁ a₂ with
      | .eq => Val.cmp b₁ b₂
      | o => o
  | .inl a, .inl b => Val.cmp a b
  | .inr a, .inr b => Val.cmp a b
  | .set xs, .set ys =>
      match compare xs.length ys.length with
      | .eq => Val.cmpList xs ys
      | o => o
  | .map xs, .map ys =>
      match compare xs.length ys.length with
      | .eq => Val.cmpPairs xs ys
      | o => o
  | .seq xs, .seq ys =>
      match compare xs.length ys.length with
      | .eq => Val.cmpList xs ys
      | o => o
  | x, y => compare x.tagRank y.tagRank

def Val.cmpList : List Val → List Val → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
      match Val.cmp x y with
      | .eq => Val.cmpList xs ys
      | o => o

def Val.cmpPairs : List (Val × Val) → List (Val × Val) → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | (k₁, v₁) :: xs, (k₂, v₂) :: ys =>
      match Val.cmp k₁ k₂ with
      | .eq =>
          match Val.cmp v₁ v₂ with
          | .eq => Val.cmpPairs xs ys
          | o => o
      | o => o
end

/-- Strict canonical order `x ≺ y`. -/
def Val.lt (x y : Val) : Prop := Val.cmp x y = .lt

/-- Non-strict canonical order `x ≼ y`. -/
def Val.le (x y : Val) : Prop := Val.cmp x y ≠ .gt

instance : DecidableRel Val.lt := fun x y => inferInstanceAs (Decidable (Val.cmp x y = .lt))
instance : DecidableRel Val.le := fun x y => inferInstanceAs (Decidable (Val.cmp x y ≠ .gt))

-- Primitive `compare` lemmas
private theorem cmp_nat_eq_iff (a b : Nat) : compare a b = .eq ↔ a = b := by
  by_cases h1 : a < b <;> by_cases h2 : a = b <;>
    simp [compare, compareOfLessAndEq, h1, h2] <;> omega

private theorem cmp_nat_lt_iff (a b : Nat) : compare a b = .lt ↔ a < b := by
  by_cases h1 : a < b <;> by_cases h2 : a = b <;>
    simp [compare, compareOfLessAndEq, h1, h2]

private theorem cmp_nat_swap (a b : Nat) : (compare a b).swap = compare b a := by
  by_cases h1 : a < b <;> by_cases h2 : a = b <;> by_cases h3 : b < a <;>
    simp [compare, compareOfLessAndEq, h1, h2, h3] <;> omega

private theorem cmp_nat_trans {a b c : Nat} (h1 : compare a b = .lt) (h2 : compare b c = .lt) :
    compare a c = .lt := by
  rw [cmp_nat_lt_iff] at h1 h2 ⊢; omega

private theorem cmp_int_eq_iff (a b : Int) : compare a b = .eq ↔ a = b := by
  by_cases h1 : a < b <;> by_cases h2 : a = b <;>
    simp [compare, compareOfLessAndEq, h1, h2] <;> omega

private theorem cmp_int_lt_iff (a b : Int) : compare a b = .lt ↔ a < b := by
  by_cases h1 : a < b <;> by_cases h2 : a = b <;>
    simp [compare, compareOfLessAndEq, h1, h2]

private theorem cmp_int_swap (a b : Int) : (compare a b).swap = compare b a := by
  by_cases h1 : a < b <;> by_cases h2 : a = b <;> by_cases h3 : b < a <;>
    simp [compare, compareOfLessAndEq, h1, h2, h3] <;> omega

private theorem cmp_int_trans {a b c : Int} (h1 : compare a b = .lt) (h2 : compare b c = .lt) :
    compare a c = .lt := by
  rw [cmp_int_lt_iff] at h1 h2 ⊢; omega

private theorem cmp_bool_swap (a b : Bool) : (compare a b).swap = compare b a := by
  cases a <;> cases b <;> decide

private theorem cmp_bool_trans {a b c : Bool} (h1 : compare a b = .lt) (h2 : compare b c = .lt) :
    compare a c = .lt := by
  cases a <;> cases b <;> cases c <;> simp_all [compare]

-- Mutual proof of `Val.cmp x y = .eq ↔ x = y`
mutual
theorem Val.cmp_eq_iff (x y : Val) : Val.cmp x y = .eq ↔ x = y := by
  cases x <;> cases y <;> simp [Val.cmp, Val.tagRank]
  · case bv.bv s₁ w₁ a s₂ w₂ b =>
    by_cases hsw : s₁ = s₂ ∧ w₁ = w₂
    · rcases hsw with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, cmp_int_eq_iff, heq_eq_eq, true_and]
      exact ⟨bvToIntVal_inj, fun h => by subst h; rfl⟩
    · simp only [hsw, ↓reduceIte, cmp_nat_eq_iff, bvTag_inj]
      exact ⟨fun h => False.elim h, fun ⟨hs, hw, _⟩ => False.elim (hsw ⟨hs, hw⟩)⟩
  · case pair.pair a₁ b₁ a₂ b₂ =>
    cases h : Val.cmp a₁ a₂ with
    | lt =>
      simp only [reduceCtorEq, false_iff]
      intro ⟨ha, _⟩; subst ha; rw [(Val.cmp_eq_iff a₁ a₁).2 rfl] at h; cases h
    | gt =>
      simp only [reduceCtorEq, false_iff]
      intro ⟨ha, _⟩; subst ha; rw [(Val.cmp_eq_iff a₁ a₁).2 rfl] at h; cases h
    | eq =>
      have ha := (Val.cmp_eq_iff a₁ a₂).1 h
      simp [ha, Val.cmp_eq_iff b₁ b₂]
  · case inl.inl a b => exact Val.cmp_eq_iff a b
  · case inr.inr a b => exact Val.cmp_eq_iff a b
  · case set.set xs ys =>
    cases h : compare xs.length ys.length with
    | lt =>
      simp only [reduceCtorEq, false_iff]
      intro heq; subst heq; rw [(cmp_nat_eq_iff _ _).2 rfl] at h; cases h
    | gt =>
      simp only [reduceCtorEq, false_iff]
      intro heq; subst heq; rw [(cmp_nat_eq_iff _ _).2 rfl] at h; cases h
    | eq => exact Val.cmpList_eq_iff xs ys
  · case map.map xs ys =>
    cases h : compare xs.length ys.length with
    | lt =>
      simp only [reduceCtorEq, false_iff]
      intro heq; subst heq; rw [(cmp_nat_eq_iff _ _).2 rfl] at h; cases h
    | gt =>
      simp only [reduceCtorEq, false_iff]
      intro heq; subst heq; rw [(cmp_nat_eq_iff _ _).2 rfl] at h; cases h
    | eq => exact Val.cmpPairs_eq_iff xs ys
  · case seq.seq xs ys =>
    cases h : compare xs.length ys.length with
    | lt =>
      simp only [reduceCtorEq, false_iff]
      intro heq; subst heq; rw [(cmp_nat_eq_iff _ _).2 rfl] at h; cases h
    | gt =>
      simp only [reduceCtorEq, false_iff]
      intro heq; subst heq; rw [(cmp_nat_eq_iff _ _).2 rfl] at h; cases h
    | eq => exact Val.cmpList_eq_iff xs ys

theorem Val.cmpList_eq_iff (xs ys : List Val) : Val.cmpList xs ys = .eq ↔ xs = ys := by
  cases xs <;> cases ys <;> simp [Val.cmpList]
  case cons.cons x xs' y ys' =>
    cases h : Val.cmp x y with
    | lt =>
      simp only [reduceCtorEq, false_iff]
      intro ⟨hx, _⟩; subst hx; rw [(Val.cmp_eq_iff x x).2 rfl] at h; cases h
    | gt =>
      simp only [reduceCtorEq, false_iff]
      intro ⟨hx, _⟩; subst hx; rw [(Val.cmp_eq_iff x x).2 rfl] at h; cases h
    | eq =>
      have hx := (Val.cmp_eq_iff x y).1 h
      simp [hx, Val.cmpList_eq_iff xs' ys']

theorem Val.cmpPairs_eq_iff (xs ys : List (Val × Val)) : Val.cmpPairs xs ys = .eq ↔ xs = ys := by
  cases xs <;> cases ys <;> simp [Val.cmpPairs]
  case cons.cons p xs' q ys' =>
    rcases p with ⟨k₁, v₁⟩
    rcases q with ⟨k₂, v₂⟩
    cases hk : Val.cmp k₁ k₂ with
    | lt =>
      simp only [reduceCtorEq, false_iff]
      intro ⟨hp, _⟩
      injection hp with hk' _
      subst hk'
      rw [(Val.cmp_eq_iff k₁ k₁).2 rfl] at hk; cases hk
    | gt =>
      simp only [reduceCtorEq, false_iff]
      intro ⟨hp, _⟩
      injection hp with hk' _
      subst hk'
      rw [(Val.cmp_eq_iff k₁ k₁).2 rfl] at hk; cases hk
    | eq =>
      have hkeq := (Val.cmp_eq_iff k₁ k₂).1 hk
      cases hv : Val.cmp v₁ v₂ with
      | lt =>
        simp only [reduceCtorEq, false_iff]
        intro ⟨hp, _⟩
        injection hp with _ hv'
        subst hv'
        rw [(Val.cmp_eq_iff v₁ v₁).2 rfl] at hv; cases hv
      | gt =>
        simp only [reduceCtorEq, false_iff]
        intro ⟨hp, _⟩
        injection hp with _ hv'
        subst hv'
        rw [(Val.cmp_eq_iff v₁ v₁).2 rfl] at hv; cases hv
      | eq =>
        have hveq := (Val.cmp_eq_iff v₁ v₂).1 hv
        simp [hkeq, hveq, Val.cmpPairs_eq_iff xs' ys']
end

-- Mutual proof of antisymmetry: `(Val.cmp x y).swap = Val.cmp y x`
mutual
theorem Val.cmp_swap (x y : Val) : (Val.cmp x y).swap = Val.cmp y x := by
  (cases x <;> cases y <;> simp only [Val.cmp, Val.tagRank]) <;>
    try (exact cmp_nat_swap _ _)
  · exact cmp_bool_swap _ _
  · exact cmp_int_swap _ _
  · case bv.bv s₁ w₁ a s₂ w₂ b =>
    by_cases h1 : s₁ = s₂ ∧ w₁ = w₂
    · rcases h1 with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      exact cmp_int_swap _ _
    · have h2 : ¬ (s₂ = s₁ ∧ w₂ = w₁) := fun h => h1 ⟨h.1.symm, h.2.symm⟩
      rw [ite_eq_right_iff.2 (fun h => False.elim (h1 h)),
          ite_eq_right_iff.2 (fun h => False.elim (h2 h))]
      exact cmp_nat_swap _ _
  · case pair.pair a₁ b₁ a₂ b₂ =>
    have h1 := Val.cmp_swap a₁ a₂
    cases ha : Val.cmp a₁ a₂ <;> rw [ha] at h1 <;> simp [← h1, Val.cmp_swap b₁ b₂]
  · case inl.inl a b => exact Val.cmp_swap a b
  · case inr.inr a b => exact Val.cmp_swap a b
  · case set.set xs ys =>
    have hlen := cmp_nat_swap xs.length ys.length
    cases hl : compare xs.length ys.length <;> rw [hl] at hlen <;> simp [← hlen, Val.cmpList_swap xs ys]
  · case map.map xs ys =>
    have hlen := cmp_nat_swap xs.length ys.length
    cases hl : compare xs.length ys.length <;> rw [hl] at hlen <;> simp [← hlen, Val.cmpPairs_swap xs ys]
  · case seq.seq xs ys =>
    have hlen := cmp_nat_swap xs.length ys.length
    cases hl : compare xs.length ys.length <;> rw [hl] at hlen <;> simp [← hlen, Val.cmpList_swap xs ys]

theorem Val.cmpList_swap (xs ys : List Val) : (Val.cmpList xs ys).swap = Val.cmpList ys xs := by
  cases xs <;> cases ys <;> simp [Val.cmpList]
  case cons.cons x xs' y ys' =>
    have h1 := Val.cmp_swap x y
    cases hx : Val.cmp x y <;> rw [hx] at h1 <;> simp [← h1, Val.cmpList_swap xs' ys']

theorem Val.cmpPairs_swap (xs ys : List (Val × Val)) :
    (Val.cmpPairs xs ys).swap = Val.cmpPairs ys xs := by
  cases xs <;> cases ys <;> simp [Val.cmpPairs]
  case cons.cons p xs' q ys' =>
    rcases p with ⟨k₁, v₁⟩
    rcases q with ⟨k₂, v₂⟩
    have hk := Val.cmp_swap k₁ k₂
    cases h1 : Val.cmp k₁ k₂ <;> rw [h1] at hk <;> simp [← hk]
    have hv := Val.cmp_swap v₁ v₂
    cases h2 : Val.cmp v₁ v₂ <;> rw [h2] at hv <;> simp [← hv, Val.cmpPairs_swap xs' ys']
end

/-- Off-diagonal values compare purely by `tagRank`. -/
private theorem Val.cmp_of_rank_ne {x y : Val} (h : x.tagRank ≠ y.tagRank) :
    Val.cmp x y = compare x.tagRank y.tagRank := by
  (cases x <;> cases y <;> simp only [Val.tagRank] at h <;>
    try (exact False.elim (h rfl))) <;> simp [Val.cmp, Val.tagRank]

/-- If `Val.cmp x y = .lt`, then `x.tagRank ≤ y.tagRank`. -/
private theorem Val.rank_le_of_cmp_lt {x y : Val} (h : Val.cmp x y = .lt) :
    x.tagRank ≤ y.tagRank := by
  by_cases hne : x.tagRank = y.tagRank
  · omega
  · rw [Val.cmp_of_rank_ne hne, cmp_nat_lt_iff] at h; omega

-- Mutual proof of strict transitivity of `Val.cmp _ _ = .lt`
mutual
theorem Val.cmp_lt_trans {x y z : Val} (hxy : Val.cmp x y = .lt) (hyz : Val.cmp y z = .lt) :
    Val.cmp x z = .lt := by
  have hr1 : x.tagRank ≤ y.tagRank := Val.rank_le_of_cmp_lt hxy
  have hr2 : y.tagRank ≤ z.tagRank := Val.rank_le_of_cmp_lt hyz
  by_cases hxz : x.tagRank = z.tagRank
  · have hxy_r : x.tagRank = y.tagRank := by omega
    have hyz_r : y.tagRank = z.tagRank := by omega
    cases x with
    | bool a =>
      cases y <;> simp [Val.tagRank] at hxy_r
      cases z <;> simp [Val.tagRank] at hyz_r
      exact cmp_bool_trans hxy hyz
    | int a =>
      cases y <;> simp [Val.tagRank] at hxy_r
      cases z <;> simp [Val.tagRank] at hyz_r
      exact cmp_int_trans hxy hyz
    | bv s₁ w₁ a =>
      cases y <;> simp [Val.tagRank] at hxy_r
      case bv s₂ w₂ b =>
      cases z <;> simp [Val.tagRank] at hyz_r
      case bv s₃ w₃ c =>
      simp only [Val.cmp] at hxy hyz ⊢
      by_cases h12 : s₁ = s₂ ∧ w₁ = w₂
      · rcases h12 with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte] at hxy
        by_cases h23 : s₁ = s₃ ∧ w₁ = w₃
        · rcases h23 with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte] at hyz ⊢
          exact cmp_int_trans hxy hyz
        · simp only [h23, ↓reduceIte] at hyz ⊢
          exact hyz
      · simp only [h12, ↓reduceIte] at hxy
        by_cases h23 : s₂ = s₃ ∧ w₂ = w₃
        · rcases h23 with ⟨rfl, rfl⟩
          simp only [h12, ↓reduceIte]
          exact hxy
        · simp only [h23, ↓reduceIte] at hyz
          have h13 : ¬ (s₁ = s₃ ∧ w₁ = w₃) := by
            rintro ⟨rfl, rfl⟩
            exact Nat.lt_irrefl _ (Nat.lt_trans ((cmp_nat_lt_iff _ _).1 hxy) ((cmp_nat_lt_iff _ _).1 hyz))
          simp only [h13, ↓reduceIte]
          exact cmp_nat_trans hxy hyz
    | atom a =>
      cases y <;> simp [Val.tagRank] at hxy_r
      cases z <;> simp [Val.tagRank] at hyz_r
      exact cmp_nat_trans hxy hyz
    | pair a₁ b₁ =>
      cases y <;> simp [Val.tagRank] at hxy_r
      case pair a₂ b₂ =>
      cases z <;> simp [Val.tagRank] at hyz_r
      case pair a₃ b₃ =>
      simp only [Val.cmp] at hxy hyz ⊢
      cases h1 : Val.cmp a₁ a₂ <;> rw [h1] at hxy
      · cases h2 : Val.cmp a₂ a₃ <;> rw [h2] at hyz
        · rw [Val.cmp_lt_trans h1 h2]
        · have heq := (Val.cmp_eq_iff a₂ a₃).1 h2; subst heq; rw [h1]
        · cases hyz
      · have heq := (Val.cmp_eq_iff a₁ a₂).1 h1; subst heq
        cases h2 : Val.cmp a₁ a₃ <;> simp only [h2] at hyz ⊢
        · exact Val.cmp_lt_trans hxy hyz
        · cases hyz
      · cases hxy
    | inl a =>
      cases y <;> simp [Val.tagRank] at hxy_r
      cases z <;> simp [Val.tagRank] at hyz_r
      simp only [Val.cmp] at hxy hyz ⊢
      exact Val.cmp_lt_trans hxy hyz
    | inr a =>
      cases y <;> simp [Val.tagRank] at hxy_r
      cases z <;> simp [Val.tagRank] at hyz_r
      simp only [Val.cmp] at hxy hyz ⊢
      exact Val.cmp_lt_trans hxy hyz
    | set xs =>
      cases y <;> simp [Val.tagRank] at hxy_r
      case set ys =>
      cases z <;> simp [Val.tagRank] at hyz_r
      case set zs =>
      simp only [Val.cmp] at hxy hyz ⊢
      cases h1 : compare xs.length ys.length <;> rw [h1] at hxy
      · cases h2 : compare ys.length zs.length <;> rw [h2] at hyz
        · rw [cmp_nat_trans h1 h2]
        · have heq := (cmp_nat_eq_iff _ _).1 h2; rw [← heq, h1]
        · cases hyz
      · have heq := (cmp_nat_eq_iff _ _).1 h1
        cases h2 : compare ys.length zs.length <;> rw [h2] at hyz
        · rw [heq, h2]
        · rw [heq, h2]; exact Val.cmpList_lt_trans hxy hyz
        · cases hyz
      · cases hxy
    | map xs =>
      cases y <;> simp [Val.tagRank] at hxy_r
      case map ys =>
      cases z <;> simp [Val.tagRank] at hyz_r
      case map zs =>
      simp only [Val.cmp] at hxy hyz ⊢
      cases h1 : compare xs.length ys.length <;> rw [h1] at hxy
      · cases h2 : compare ys.length zs.length <;> rw [h2] at hyz
        · rw [cmp_nat_trans h1 h2]
        · have heq := (cmp_nat_eq_iff _ _).1 h2; rw [← heq, h1]
        · cases hyz
      · have heq := (cmp_nat_eq_iff _ _).1 h1
        cases h2 : compare ys.length zs.length <;> rw [h2] at hyz
        · rw [heq, h2]
        · rw [heq, h2]; exact Val.cmpPairs_lt_trans hxy hyz
        · cases hyz
      · cases hxy
    | seq xs =>
      cases y <;> simp [Val.tagRank] at hxy_r
      case seq ys =>
      cases z <;> simp [Val.tagRank] at hyz_r
      case seq zs =>
      simp only [Val.cmp] at hxy hyz ⊢
      cases h1 : compare xs.length ys.length <;> rw [h1] at hxy
      · cases h2 : compare ys.length zs.length <;> rw [h2] at hyz
        · rw [cmp_nat_trans h1 h2]
        · have heq := (cmp_nat_eq_iff _ _).1 h2; rw [← heq, h1]
        · cases hyz
      · have heq := (cmp_nat_eq_iff _ _).1 h1
        cases h2 : compare ys.length zs.length <;> rw [h2] at hyz
        · rw [heq, h2]
        · rw [heq, h2]; exact Val.cmpList_lt_trans hxy hyz
        · cases hyz
      · cases hxy
  · rw [Val.cmp_of_rank_ne hxz, cmp_nat_lt_iff]
    omega
termination_by sizeOf x

theorem Val.cmpList_lt_trans {xs ys zs : List Val}
    (hxy : Val.cmpList xs ys = .lt) (hyz : Val.cmpList ys zs = .lt) :
    Val.cmpList xs zs = .lt := by
  cases xs with
  | nil =>
    cases ys with
    | nil => cases hxy
    | cons _ _ =>
      cases zs with
      | nil => cases hyz
      | cons _ _ => rfl
  | cons x xs' =>
    cases ys with
    | nil => cases hxy
    | cons y ys' =>
      cases zs with
      | nil => cases hyz
      | cons z zs' =>
        simp only [Val.cmpList] at hxy hyz ⊢
        cases h1 : Val.cmp x y <;> rw [h1] at hxy
        · cases h2 : Val.cmp y z <;> rw [h2] at hyz
          · rw [Val.cmp_lt_trans h1 h2]
          · have heq := (Val.cmp_eq_iff y z).1 h2; subst heq; rw [h1]
          · cases hyz
        · have heq := (Val.cmp_eq_iff x y).1 h1; subst heq
          cases h2 : Val.cmp x z <;> simp only [h2] at hyz ⊢
          · exact Val.cmpList_lt_trans hxy hyz
          · cases hyz
        · cases hxy
termination_by sizeOf xs

theorem Val.cmpPairs_lt_trans : ∀ {xs ys zs : List (Val × Val)},
    Val.cmpPairs xs ys = .lt → Val.cmpPairs ys zs = .lt → Val.cmpPairs xs zs = .lt
  | [], _ :: _, _ :: _, _, _ => rfl
  | [], [], _, hxy, _ => by cases hxy
  | [], _ :: _, [], _, hyz => by cases hyz
  | _ :: _, [], _, hxy, _ => by cases hxy
  | _ :: _, _ :: _, [], _, hyz => by cases hyz
  | (k₁, v₁) :: xs', (k₂, v₂) :: ys', (k₃, v₃) :: zs', hxy, hyz => by
    simp only [Val.cmpPairs] at hxy hyz ⊢
    cases hk1 : Val.cmp k₁ k₂ <;> rw [hk1] at hxy
    · cases hk2 : Val.cmp k₂ k₃ <;> rw [hk2] at hyz
      · rw [Val.cmp_lt_trans hk1 hk2]
      · have heq := (Val.cmp_eq_iff k₂ k₃).1 hk2; subst heq; rw [hk1]
      · cases hyz
    · have hkeq := (Val.cmp_eq_iff k₁ k₂).1 hk1; subst hkeq
      cases hk2 : Val.cmp k₁ k₃ <;> simp only [hk2] at hyz ⊢
      · cases hv1 : Val.cmp v₁ v₂ <;> rw [hv1] at hxy
        · cases hv2 : Val.cmp v₂ v₃ <;> rw [hv2] at hyz
          · rw [Val.cmp_lt_trans hv1 hv2]
          · have heq := (Val.cmp_eq_iff v₂ v₃).1 hv2; subst heq; rw [hv1]
          · cases hyz
        · have hveq := (Val.cmp_eq_iff v₁ v₂).1 hv1; subst hveq
          cases hv2 : Val.cmp v₁ v₃ <;> simp only [hv2] at hyz ⊢
          · exact Val.cmpPairs_lt_trans hxy hyz
          · cases hyz
        · cases hxy
      · cases hyz
    · cases hxy
termination_by xs => sizeOf xs
end

/-- `DecidableEq Val` derived directly from `Val.cmp_eq_iff`. -/
instance : DecidableEq Val := fun x y =>
  match h : Val.cmp x y with
  | .eq => isTrue ((Val.cmp_eq_iff x y).1 h)
  | .lt => isFalse (fun heq => by rw [(Val.cmp_eq_iff x y).2 heq] at h; cases h)
  | .gt => isFalse (fun heq => by rw [(Val.cmp_eq_iff x y).2 heq] at h; cases h)

/-- Lookup in a finite map representation. -/
def mapLookup : List (Val × Val) → Val → Option Val
  | [], _ => none
  | (k, v) :: rest, key => if k = key then some v else mapLookup rest key

def mapDomain (es : List (Val × Val)) : List Val := es.map Prod.fst

theorem mapLookup_some_mem {es : List (Val × Val)} {k v : Val}
    (h : mapLookup es k = some v) : (k, v) ∈ es := by
  induction es with
  | nil => simp [mapLookup] at h
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    simp only [mapLookup] at h
    split at h
    · next heq => cases heq; cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem mem_mapDomain_iff {es : List (Val × Val)} {k : Val} :
    k ∈ mapDomain es ↔ ∃ v, mapLookup es k = some v := by
  induction es with
  | nil => simp [mapDomain, mapLookup]
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    simp only [mapDomain, List.map_cons, List.mem_cons, mapLookup]
    by_cases h : k' = k
    · subst h; simp
    · have hne : k ≠ k' := fun h' => h h'.symm
      rw [ite_eq_right_iff.2 (fun hc => False.elim (h hc))]
      constructor
      · intro hm
        rcases hm with rfl | hrest
        · exact False.elim (hne rfl)
        · exact ih.1 hrest
      · intro hex
        exact Or.inr (ih.2 hex)

/-- Strict total order axioms for `Val.lt`. -/
theorem Val.lt_irrefl (x : Val) : ¬ Val.lt x x := by
  intro h
  unfold Val.lt at h
  rw [(Val.cmp_eq_iff x x).2 rfl] at h
  cases h

theorem Val.lt_asymm {x y : Val} (h : Val.lt x y) : ¬ Val.lt y x := by
  intro h2
  unfold Val.lt at h h2
  have hs := Val.cmp_swap x y
  rw [h, h2] at hs
  cases hs

theorem Val.lt_trans {x y z : Val} (h1 : Val.lt x y) (h2 : Val.lt y z) : Val.lt x z :=
  Val.cmp_lt_trans h1 h2

theorem Val.lt_trichotomy (x y : Val) : Val.lt x y ∨ x = y ∨ Val.lt y x := by
  cases h : Val.cmp x y with
  | lt => exact Or.inl h
  | eq => exact Or.inr (Or.inl ((Val.cmp_eq_iff x y).1 h))
  | gt =>
    have hs := Val.cmp_swap x y
    rw [h] at hs
    exact Or.inr (Or.inr hs.symm)

theorem Val.le_of_lt {x y : Val} (h : Val.lt x y) : Val.le x y := by
  unfold Val.le; rw [h]; decide

theorem Val.le_refl (x : Val) : Val.le x x := by
  unfold Val.le; rw [(Val.cmp_eq_iff x x).2 rfl]; decide

theorem Val.le_trans {x y z : Val} (h1 : Val.le x y) (h2 : Val.le y z) : Val.le x z := by
  rcases Val.lt_trichotomy x y with hxy | rfl | hyx
  · rcases Val.lt_trichotomy y z with hyz | rfl | hzy
    · exact Val.le_of_lt (Val.lt_trans hxy hyz)
    · exact Val.le_of_lt hxy
    · unfold Val.le at h2
      have hs := Val.cmp_swap z y
      rw [hzy] at hs
      exact False.elim (h2 hs.symm)
  · exact h2
  · unfold Val.le at h1
    have hs := Val.cmp_swap y x
    rw [hyx] at hs
    exact False.elim (h1 hs.symm)

theorem Val.le_antisymm {x y : Val} (h1 : Val.le x y) (h2 : Val.le y x) : x = y := by
  rcases Val.lt_trichotomy x y with hxy | heq | hyx
  · unfold Val.le at h2
    have hs := Val.cmp_swap x y
    rw [hxy] at hs
    exact False.elim (h2 hs.symm)
  · exact heq
  · unfold Val.le at h1
    have hs := Val.cmp_swap y x
    rw [hyx] at hs
    exact False.elim (h1 hs.symm)

/-- Deterministic minimum element of a nonempty finite list under `Val.lt`. -/
def chooseMin : (xs : List Val) → xs ≠ [] → Val
  | [x], _ => x
  | x :: y :: rest, _ =>
      let m := chooseMin (y :: rest) (List.cons_ne_nil y rest)
      if Val.lt x m then x else m

theorem chooseMin_mem (xs : List Val) (hne : xs ≠ []) : chooseMin xs hne ∈ xs := by
  match xs with
  | [] => exact False.elim (hne rfl)
  | [x] => simp [chooseMin]
  | x :: y :: rest =>
    simp only [chooseMin]
    split
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem x (chooseMin_mem (y :: rest) (List.cons_ne_nil y rest))

theorem chooseMin_le (xs : List Val) (hne : xs ≠ []) :
    ∀ v ∈ xs, Val.le (chooseMin xs hne) v := by
  match xs with
  | [] => exact False.elim (hne rfl)
  | [x] =>
    intro v hv
    simp only [List.mem_singleton] at hv
    subst hv
    exact Val.le_refl _
  | x :: y :: rest =>
    intro v hv
    simp only [chooseMin]
    have ih := chooseMin_le (y :: rest) (List.cons_ne_nil y rest)
    by_cases hlt : Val.lt x (chooseMin (y :: rest) (List.cons_ne_nil y rest))
    · simp only [hlt, ↓reduceIte]
      rcases List.mem_cons.1 hv with rfl | hv'
      · exact Val.le_refl _
      · exact Val.le_trans (Val.le_of_lt hlt) (ih v hv')
    · simp only [hlt, ↓reduceIte]
      rcases List.mem_cons.1 hv with rfl | hv'
      · rcases Val.lt_trichotomy _ (chooseMin (y :: rest) (List.cons_ne_nil y rest)) with hxm | heq | hmx
        · exact False.elim (hlt hxm)
        · rw [heq]; exact Val.le_refl _
        · exact Val.le_of_lt hmx
      · exact ih v hv'

/-- **Proposition 3.1 (Well-Ordering of Finite Subsets):**
Every nonempty finite list of Typed TLA values has a unique `Val.le`-minimum element. -/
theorem well_order_fin (xs : List Val) (hne : xs ≠ []) :
    ∃ m, (m ∈ xs ∧ ∀ v ∈ xs, Val.le m v) ∧
      ∀ m', (m' ∈ xs ∧ ∀ v ∈ xs, Val.le m' v) → m' = m := by
  refine ⟨chooseMin xs hne, ⟨chooseMin_mem xs hne, chooseMin_le xs hne⟩, ?_⟩
  intro m' ⟨hm'_mem, hm'_le⟩
  exact Val.le_antisymm (hm'_le _ (chooseMin_mem xs hne)) (chooseMin_le xs hne m' hm'_mem)

/-- Deterministic `choose` is invariant under list representation (depends only on set membership). -/
theorem chooseMin_ext {xs ys : List Val} (hx : xs ≠ []) (hy : ys ≠ [])
    (heq : ∀ v, v ∈ xs ↔ v ∈ ys) :
    chooseMin xs hx = chooseMin ys hy := by
  have h1 : Val.le (chooseMin xs hx) (chooseMin ys hy) :=
    chooseMin_le xs hx _ ((heq _).2 (chooseMin_mem ys hy))
  have h2 : Val.le (chooseMin ys hy) (chooseMin xs hx) :=
    chooseMin_le ys hy _ ((heq _).1 (chooseMin_mem xs hx))
  exact Val.le_antisymm h1 h2

/-- **Order Independence of Well-Defined Quantifiers:**
If a predicate `P` evaluates cleanly to a boolean on every element of a finite domain,
then evaluating `∀ x ∈ xs. P(x)` under any ordering `xs` vs `ys` with identical elements
yields the same boolean result. -/
theorem forall_order_indep {xs ys : List Val} (P : Val → Bool)
    (heq : ∀ v, v ∈ xs ↔ v ∈ ys) :
    xs.all P = ys.all P := by
  cases h : xs.all P
  · cases hy : ys.all P
    · rfl
    · have hxs : xs.all P = true :=
        List.all_eq_true.2 (fun v hv => List.all_eq_true.1 hy v ((heq v).1 hv))
      rw [hxs] at h; cases h
  · symm
    exact List.all_eq_true.2 (fun v hv => List.all_eq_true.1 h v ((heq v).2 hv))

end TypedTLA
