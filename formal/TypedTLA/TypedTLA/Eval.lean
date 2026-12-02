import TypedTLA.Order

/-!
# Typed TLA: Big-Step Partial Operational Semantics and Type Soundness

Defines the total big-step partial evaluator `eval : ValEnv → Expr → EvalRes`
with explicit evaluation error `EvalRes.err` (`⊥_eval`), exact left-to-right
short-circuiting for `&&`, `||`, `=>`, `if`, `forall`, `exists`, strict full-domain
comprehension filter evaluation, and canonical `Val.lt`-minimum deterministic `choose`.

Proves:
- `type_soundness` (Theorem 3.2): well-typed expressions under well-typed environments
  either return `EvalRes.err` or a value inhabiting `τ.widen`.
- `comprehension_filter_counterexample`: concrete witness that checking `wd` only on the
  queried element of a set comprehension is unsound under eager comprehension semantics.
-/

namespace TypedTLA

/-- Evaluation outcome: either a value or an explicit runtime error `⊥_eval`. -/
inductive EvalRes where
  | ok (v : Val) : EvalRes
  | err : EvalRes
  deriving Repr, DecidableEq

/-- Helper: sort a finite list of values canonically (insertion sort under `Val.le`)
so quantifier short-circuiting traverses in the canonical `Val.lt` order. -/
def insertSorted (x : Val) : List Val → List Val
  | [] => [x]
  | y :: ys => if Val.lt x y then x :: y :: ys else y :: insertSorted x ys

def sortVals : List Val → List Val
  | [] => []
  | x :: xs => insertSorted x (sortVals xs)

theorem mem_insertSorted {x y : Val} {xs : List Val} :
    y ∈ insertSorted x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => simp [insertSorted]
  | cons z zs ih =>
    simp only [insertSorted]
    by_cases h : Val.lt x z
    · simp [h, List.mem_cons]
    · simp only [h, ↓reduceIte, List.mem_cons, ih]
      exact ⟨fun h' => by rcases h' with rfl | rfl | hm <;> simp_all,
             fun h' => by rcases h' with rfl | rfl | hm <;> simp_all⟩

theorem mem_sortVals {x : Val} {xs : List Val} :
    x ∈ sortVals xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [sortVals]
  | cons y ys ih => simp [sortVals, mem_insertSorted, ih]

/-- Short-circuit universal evaluation over a list of domain elements (traversed in order). -/
def evalForallList (f : Val → EvalRes) : List Val → EvalRes
  | [] => .ok (.bool true)
  | x :: xs =>
      match f x with
      | .ok (.bool true) => evalForallList f xs
      | .ok (.bool false) => .ok (.bool false)
      | _ => .err

/-- Short-circuit existential evaluation over a list of domain elements (traversed in order). -/
def evalExistsList (f : Val → EvalRes) : List Val → EvalRes
  | [] => .ok (.bool false)
  | x :: xs =>
      match f x with
      | .ok (.bool false) => evalExistsList f xs
      | .ok (.bool true) => .ok (.bool true)
      | _ => .err

/-- Eager comprehension evaluation over all elements of a domain list:
evaluates the filter on every `x ∈ xs`, propagating `err` on any element even if
not selected, and evaluates the body whenever the filter is `true`. -/
def evalCompList (fPred fBody : Val → EvalRes) : List Val → Option (List Val)
  | [] => some []
  | x :: xs =>
      match fPred x with
      | .ok (.bool true) =>
          match fBody x, evalCompList fPred fBody xs with
          | .ok v, some rest => some (v :: rest)
          | _, _ => none
      | .ok (.bool false) => evalCompList fPred fBody xs
      | _ => none

/-- Witness collection for `choose x ∈ xs. P(x)`: evaluates `P` on every element of `xs`
and returns `some witnesses` if no element errs, or `none` if any element errs. -/
def evalChooseCollect (fPred : Val → EvalRes) : List Val → Option (List Val)
  | [] => some []
  | x :: xs =>
      match fPred x, evalChooseCollect fPred xs with
      | .ok (.bool true), some rest => some (x :: rest)
      | .ok (.bool false), some rest => some rest
      | _, _ => none

/-- Big-step partial operational semantics of Typed TLA expressions. -/
def eval (ρ : ValEnv) : Expr → EvalRes
  | .var x =>
      match ρ x with
      | some v => .ok v
      | none => .err
  | .boolLit b => .ok (.bool b)
  | .intLit n => .ok (.int n)
  | .atomLit a => .ok (.atom a)
  | .not e =>
      match eval ρ e with
      | .ok (.bool b) => .ok (.bool (!b))
      | _ => .err
  | .and e₁ e₂ =>
      match eval ρ e₁ with
      | .ok (.bool false) => .ok (.bool false)
      | .ok (.bool true) =>
          match eval ρ e₂ with
          | .ok (.bool b) => .ok (.bool b)
          | _ => .err
      | _ => .err
  | .or e₁ e₂ =>
      match eval ρ e₁ with
      | .ok (.bool true) => .ok (.bool true)
      | .ok (.bool false) =>
          match eval ρ e₂ with
          | .ok (.bool b) => .ok (.bool b)
          | _ => .err
      | _ => .err
  | .imp e₁ e₂ =>
      match eval ρ e₁ with
      | .ok (.bool false) => .ok (.bool true)
      | .ok (.bool true) =>
          match eval ρ e₂ with
          | .ok (.bool b) => .ok (.bool b)
          | _ => .err
      | _ => .err
  | .ite c t e =>
      match eval ρ c with
      | .ok (.bool true) => eval ρ t
      | .ok (.bool false) => eval ρ e
      | _ => .err
  | .eq e₁ e₂ =>
      match eval ρ e₁, eval ρ e₂ with
      | .ok v₁, .ok v₂ => .ok (.bool (decide (v₁ = v₂)))
      | _, _ => .err
  | .add e₁ e₂ =>
      match eval ρ e₁, eval ρ e₂ with
      | .ok (.int a), .ok (.int b) => .ok (.int (a + b))
      | _, _ => .err
  | .div e₁ e₂ =>
      match eval ρ e₁, eval ρ e₂ with
      | .ok (.int a), .ok (.int b) =>
          if b = 0 then .err else .ok (.int (a / b))
      | _, _ => .err
  | .letIn x e₁ e₂ =>
      match eval ρ e₁ with
      | .ok v₁ => eval (ρ.extend x v₁) e₂
      | .err => .err
  | .pair e₁ e₂ =>
      match eval ρ e₁, eval ρ e₂ with
      | .ok v₁, .ok v₂ => .ok (.pair v₁ v₂)
      | _, _ => .err
  | .fst e =>
      match eval ρ e with
      | .ok (.pair v₁ _) => .ok v₁
      | _ => .err
  | .snd e =>
      match eval ρ e with
      | .ok (.pair _ v₂) => .ok v₂
      | _ => .err
  | .mem e₁ e₂ =>
      match eval ρ e₁, eval ρ e₂ with
      | .ok v, .ok (.set xs) => .ok (.bool (decide (v ∈ xs)))
      | _, _ => .err
  | .mapIdx em ek =>
      match eval ρ em, eval ρ ek with
      | .ok (.map es), .ok k =>
          match mapLookup es k with
          | some v => .ok v
          | none => .err
      | _, _ => .err
  | .head e =>
      match eval ρ e with
      | .ok (.seq (x :: _)) => .ok x
      | _ => .err
  | .tail e =>
      match eval ρ e with
      | .ok (.seq (_ :: xs)) => .ok (.seq xs)
      | _ => .err
  | .forallIn x dom body =>
      match eval ρ dom with
      | .ok (.set xs) => evalForallList (fun v => eval (ρ.extend x v) body) (sortVals xs)
      | _ => .err
  | .existsIn x dom body =>
      match eval ρ dom with
      | .ok (.set xs) => evalExistsList (fun v => eval (ρ.extend x v) body) (sortVals xs)
      | _ => .err
  | .comp x dom pred body =>
      match eval ρ dom with
      | .ok (.set xs) =>
          match evalCompList (fun v => eval (ρ.extend x v) pred)
                             (fun v => eval (ρ.extend x v) body) xs with
          | some ys => .ok (.set ys)
          | none => .err
      | _ => .err
  | .choose x dom pred =>
      match eval ρ dom with
      | .ok (.set xs) =>
          match evalChooseCollect (fun v => eval (ρ.extend x v) pred) xs with
          | some ws =>
              if h : ws = [] then .err else .ok (chooseMin ws h)
          | none => .err
      | _ => .err

-- Helper typing lemmas for list-level evaluators
private theorem evalForallList_bool {f : Val → EvalRes} {xs : List Val} {v : Val}
    (h : evalForallList f xs = .ok v) : ∃ b, v = .bool b := by
  induction xs with
  | nil => simp [evalForallList] at h; exact ⟨true, h.symm⟩
  | cons x xs ih =>
    simp only [evalForallList] at h
    cases hf : f x with
    | err => rw [hf] at h; cases h
    | ok r =>
      rw [hf] at h
      cases r with
      | bool b =>
        cases b
        · cases h; exact ⟨false, rfl⟩
        · exact ih h
      | _ => cases h

private theorem evalExistsList_bool {f : Val → EvalRes} {xs : List Val} {v : Val}
    (h : evalExistsList f xs = .ok v) : ∃ b, v = .bool b := by
  induction xs with
  | nil => simp [evalExistsList] at h; exact ⟨false, h.symm⟩
  | cons x xs ih =>
    simp only [evalExistsList] at h
    cases hf : f x with
    | err => rw [hf] at h; cases h
    | ok r =>
      rw [hf] at h
      cases r with
      | bool b =>
        cases b
        · exact ih h
        · cases h; exact ⟨true, rfl⟩
      | _ => cases h

private theorem evalCompList_mem {fPred fBody : Val → EvalRes} {xs ys : List Val}
    (h : evalCompList fPred fBody xs = some ys) :
    ∀ y ∈ ys, ∃ x ∈ xs, fBody x = .ok y := by
  induction xs generalizing ys with
  | nil => simp [evalCompList] at h; subst h; simp
  | cons x xs ih =>
    simp only [evalCompList] at h
    cases hp : fPred x with
    | err => rw [hp] at h; cases h
    | ok pv =>
      rw [hp] at h
      cases pv with
      | bool b =>
        cases b
        · intro y hy
          rcases ih h y hy with ⟨x', hx', hfb⟩
          exact ⟨x', List.mem_cons_of_mem x hx', hfb⟩
        · cases hb : fBody x with
          | err => rw [hb] at h; cases h
          | ok bv =>
            rw [hb] at h
            cases hr : evalCompList fPred fBody xs with
            | none => rw [hr] at h; cases h
            | some rest =>
              rw [hr] at h
              cases h
              intro y hy
              rcases List.mem_cons.1 hy with rfl | hy'
              · exact ⟨x, List.mem_cons_self, hb⟩
              · rcases ih hr y hy' with ⟨x', hx', hfb⟩
                exact ⟨x', List.mem_cons_of_mem x hx', hfb⟩
      | _ => cases h

private theorem evalChooseCollect_subset {fPred : Val → EvalRes} {xs ws : List Val}
    (h : evalChooseCollect fPred xs = some ws) :
    ∀ w ∈ ws, w ∈ xs := by
  induction xs generalizing ws with
  | nil => simp [evalChooseCollect] at h; subst h; simp
  | cons x xs ih =>
    simp only [evalChooseCollect] at h
    cases hp : fPred x with
    | err => rw [hp] at h; cases h
    | ok pv =>
      rw [hp] at h
      cases hr : evalChooseCollect fPred xs with
      | none => rw [hr] at h; cases pv with | bool b => cases b <;> cases h | _ => cases h
      | some rest =>
        rw [hr] at h
        cases pv with
        | bool b =>
          cases b
          · cases h; intro w hw; exact List.mem_cons_of_mem x (ih hr w hw)
          · cases h
            intro w hw
            rcases List.mem_cons.1 hw with rfl | hw'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem x (ih hr w hw')
        | _ => cases h

/-- **Theorem 3.2 (Static Type Soundness):**
If `Γ ⊢ e : τ`, `ρ ⊨ Γ`, and `eval ρ e = .ok v`, then `v ∈ ⟦τ.widen⟧`. -/
theorem type_soundness {Γ : TyEnv} {e : Expr} {τ : Ty} {ρ : ValEnv} {v : Val}
    (ht : HasType Γ e τ) (hEnv : EnvOk Γ ρ) (hev : eval ρ e = .ok v) :
    HasValType v τ.widen := by
  induction ht generalizing ρ v with
  | var hΓ =>
    simp only [eval] at hev
    rcases hEnv _ _ hΓ with ⟨v', hρ, hvt⟩
    rw [hρ] at hev
    cases hev
    exact hvt
  | sub _ hsub ih =>
    rw [← hsub.widen_eq]
    exact ih hEnv hev
  | boolLit => cases hev; trivial
  | intLit => cases hev; trivial
  | atomLit => cases hev; trivial
  | not _ _ =>
    simp only [eval] at hev
    cases h1 : eval ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok r =>
      rw [h1] at hev
      cases r <;> simp at hev
      subst hev; trivial
  | and _ _ _ _ =>
    simp only [eval] at hev
    cases h1 : eval ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok r1 =>
      rw [h1] at hev
      cases r1 with
      | bool b1 =>
        cases b1
        · cases hev; trivial
        · cases h2 : eval ρ _ with
          | err => rw [h2] at hev; cases hev
          | ok r2 =>
            rw [h2] at hev
            cases r2 <;> simp at hev
            subst hev; trivial
      | _ => cases hev
  | or _ _ _ _ =>
    simp only [eval] at hev
    cases h1 : eval ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok r1 =>
      rw [h1] at hev
      cases r1 with
      | bool b1 =>
        cases b1
        · cases h2 : eval ρ _ with
          | err => rw [h2] at hev; cases hev
          | ok r2 =>
            rw [h2] at hev
            cases r2 <;> simp at hev
            subst hev; trivial
        · cases hev; trivial
      | _ => cases hev
  | imp _ _ _ _ =>
    simp only [eval] at hev
    cases h1 : eval ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok r1 =>
      rw [h1] at hev
      cases r1 with
      | bool b1 =>
        cases b1
        · cases hev; trivial
        · cases h2 : eval ρ _ with
          | err => rw [h2] at hev; cases hev
          | ok r2 =>
            rw [h2] at hev
            cases r2 <;> simp at hev
            subst hev; trivial
      | _ => cases hev
  | ite _ _ _ _ iht ihe =>
    simp only [eval] at hev
    cases hc : eval ρ _ with
    | err => rw [hc] at hev; cases hev
    | ok rc =>
      rw [hc] at hev
      cases rc with
      | bool b =>
        cases b
        · exact ihe hEnv hev
        · exact iht hEnv hev
      | _ => cases hev
  | eq _ _ _ _ =>
    simp only [eval] at hev
    cases h1 : eval ρ _ <;> cases h2 : eval ρ _ <;> rw [h1, h2] at hev
    · cases hev; trivial
    · cases hev
    · cases hev
    · cases hev
  | add _ _ _ _ =>
    simp only [eval] at hev
    cases h1 : eval ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok v1 =>
      rw [h1] at hev
      cases h2 : eval ρ _ with
      | err => rw [h2] at hev; cases v1 <;> cases hev
      | ok v2 =>
        rw [h2] at hev
        cases v1 <;> cases v2 <;> simp at hev
        subst hev; trivial
  | div _ _ _ _ =>
    simp only [eval] at hev
    cases h1 : eval ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok v1 =>
      rw [h1] at hev
      cases h2 : eval ρ _ with
      | err => rw [h2] at hev; cases v1 <;> cases hev
      | ok v2 =>
        rw [h2] at hev
        cases v1 <;> cases v2 <;> simp at hev
        split at hev
        · cases hev
        · cases hev; trivial
  | letIn _ _ ih1 ih2 =>
    simp only [eval] at hev
    cases h1 : eval ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok v1 =>
      rw [h1] at hev
      exact ih2 (hEnv.extend (ih1 hEnv h1)) hev
  | pair _ _ ih1 ih2 =>
    simp only [eval] at hev
    cases h1 : eval ρ _ <;> cases h2 : eval ρ _ <;> rw [h1, h2] at hev
    · cases hev
      exact ⟨ih1 hEnv h1, ih2 hEnv h2⟩
    · cases hev
    · cases hev
    · cases hev
  | fst _ ih =>
    simp only [eval] at hev
    cases h1 : eval ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok r =>
      rw [h1] at hev
      cases r with
      | pair v1 v2 =>
        cases hev
        exact (ih hEnv h1).1
      | _ => cases hev
  | snd _ ih =>
    simp only [eval] at hev
    cases h1 : eval ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok r =>
      rw [h1] at hev
      cases r with
      | pair v1 v2 =>
        cases hev
        exact (ih hEnv h1).2
      | _ => cases hev
  | mem _ _ _ _ =>
    simp only [eval] at hev
    cases h1 : eval ρ _ <;> cases h2 : eval ρ _ <;> rw [h1, h2] at hev
    · rename_i v1 v2
      cases v2 <;> simp at hev
      subst hev; trivial
    · cases hev
    · cases hev
    · cases hev
  | mapIdx _ _ ihm _ =>
    simp only [eval] at hev
    cases hm : eval ρ _ with
    | err => rw [hm] at hev; cases hev
    | ok vm =>
      rw [hm] at hev
      cases hk : eval ρ _ with
      | err => rw [hk] at hev; cases vm <;> cases hev
      | ok vk =>
        rw [hk] at hev
        cases vm with
        | map es =>
          simp only at hev
          cases hl : mapLookup es vk with
          | none => rw [hl] at hev; cases hev
          | some rv =>
            rw [hl] at hev
            cases hev
            have hmt := ihm hEnv hm
            exact (hmt (vk, _) (mapLookup_some_mem hl)).2
        | _ => cases hev
  | head _ ih =>
    simp only [eval] at hev
    cases h1 : eval ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok r =>
      rw [h1] at hev
      cases r with
      | seq xs =>
        cases xs with
        | nil => cases hev
        | cons x xs' =>
          cases hev
          exact ih hEnv h1 _ List.mem_cons_self
      | _ => cases hev
  | tail _ ih =>
    simp only [eval] at hev
    cases h1 : eval ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok r =>
      rw [h1] at hev
      cases r with
      | seq xs =>
        cases xs with
        | nil => cases hev
        | cons x xs' =>
          cases hev
          intro y hy
          exact ih hEnv h1 y (List.mem_cons_of_mem _ hy)
      | _ => cases hev
  | forallIn _ _ _ _ =>
    simp only [eval] at hev
    cases hd : eval ρ _ with
    | err => rw [hd] at hev; cases hev
    | ok r =>
      rw [hd] at hev
      cases r with
      | set xs =>
        rcases evalForallList_bool hev with ⟨b, rfl⟩
        trivial
      | _ => cases hev
  | existsIn _ _ _ _ =>
    simp only [eval] at hev
    cases hd : eval ρ _ with
    | err => rw [hd] at hev; cases hev
    | ok r =>
      rw [hd] at hev
      cases r with
      | set xs =>
        rcases evalExistsList_bool hev with ⟨b, rfl⟩
        trivial
      | _ => cases hev
  | comp _ _ _ ihd _ ihb =>
    simp only [eval] at hev
    cases hd : eval ρ _ with
    | err => rw [hd] at hev; cases hev
    | ok r =>
      rw [hd] at hev
      cases r with
      | set xs =>
        simp only at hev
        cases hc : evalCompList _ _ xs with
        | none => rw [hc] at hev; cases hev
        | some ys =>
          rw [hc] at hev
          cases hev
          have hxs := ihd hEnv hd
          intro y hy
          rcases evalCompList_mem hc y hy with ⟨x, hx, hbx⟩
          exact ihb (hEnv.extend (hxs x hx)) hbx
      | _ => cases hev
  | choose _ _ ihd _ =>
    simp only [eval] at hev
    cases hd : eval ρ _ with
    | err => rw [hd] at hev; cases hev
    | ok r =>
      rw [hd] at hev
      cases r with
      | set xs =>
        simp only at hev
        cases hc : evalChooseCollect _ xs with
        | none => rw [hc] at hev; cases hev
        | some ws =>
          rw [hc] at hev
          by_cases hne : ws = []
          · simp [hne] at hev
          · simp only [hne, ↓reduceDIte] at hev
            cases hev
            have hxs := ihd hEnv hd
            have hmem := evalChooseCollect_subset hc _ (chooseMin_mem ws hne)
            exact hxs _ hmem
      | _ => cases hev

/-- **Concrete Counterexample (Remark 4.1 — Comprehension Filter Soundness):**
Evaluating `1 ∈ { x ∈ {0, 1} | 10 / x = 10 }` fails with `EvalRes.err` even though
the filter `10 / x = 10` is completely well-defined at the queried element `x = 1`. -/
theorem comprehension_filter_counterexample :
    let dom := Expr.var "S"
    let ρ : ValEnv := fun s => if s = "S" then some (.set [.int 0, .int 1]) else none
    let filter := Expr.eq (.div (.intLit 10) (.var "x")) (.intLit 10)
    let comp := Expr.comp "x" dom filter (.var "x")
    eval ρ (.mem (.intLit 1) comp) = .err := by
  decide

end TypedTLA
