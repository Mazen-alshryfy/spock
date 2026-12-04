import TypedTLA.Inductive

/-!
# Typed TLA: Nondeterministic Actions (`require`, `any`, `one_of`), Soundness, and `wd` Adequacy

Mechanizes Section 6's set-valued operational semantics of nondeterministic actions
`ρ ⊢ a ⇓_act (V, E)`, static action typing `Γ ⊢ a : τ_S`, classical set denotation
`semAction`, and branch-guarded action well-definedness `wdAction`:

1. **`action_type_soundness`:** if `Γ ⊢ a : τ_S` and `ρ ⊨ Γ`, every candidate successor
   state `v ∈ (evalAction ρ a).1` inhabits `τ_S.widen` (and filtering by `HasValType · τ_S`
   yields the exact state-boundary transition relation on `⟦τ_S⟧`).
2. **`wd_action_adequacy`:** if `Γ ⊢ a : τ_S`, `ρ ⊨ Γ`, and `wdAction ρ a` holds, then
   `evalAction ρ a` encounters **zero runtime errors** (`hasErr = false`) and its candidate
   successor set agrees extensionally with the classical denotation `semAction ρ a`
   (including disabled `require false` branches short-circuiting without evaluating body
   errors!).
3. **`disabled_require_short_circuits`:** concrete witness that `require false; 10 / 0`
   returns `([], false)` (`ok`, empty successor set) and satisfies `wdAction`.
-/

namespace TypedTLA

/-- Nondeterministic action syntax of Typed TLA. -/
inductive Action where
  | ret (e : Expr) : Action
  | letAct (x : Var) (e : Expr) (a : Action) : Action
  | req (cond : Expr) (a : Action) : Action
  | any (branches : List Action) : Action
  | oneOf (x : Var) (dom : Expr) (a : Action) : Action
  deriving Repr

/-- Static typing judgment `Γ ⊢ a : τ` for nondeterministic actions. -/
inductive HasActionType : TyEnv → Action → Ty → Prop where
  | ret {Γ e τ} : HasType Γ e τ → HasActionType Γ (.ret e) τ
  | letAct {Γ x e a t₁ τ} :
      HasType Γ e t₁ → HasActionType (Γ.extend x t₁) a τ →
      HasActionType Γ (.letAct x e a) τ
  | req {Γ cond a τ} :
      HasType Γ cond .bool → HasActionType Γ a τ →
      HasActionType Γ (.req cond a) τ
  | anyNil {Γ τ} : HasActionType Γ (.any []) τ
  | anyCons {Γ a rest τ} :
      HasActionType Γ a τ → HasActionType Γ (.any rest) τ →
      HasActionType Γ (.any (a :: rest)) τ
  | oneOf {Γ x dom a t₁ τ} :
      HasType Γ dom (.set t₁) → HasActionType (Γ.extend x t₁) a τ →
      HasActionType Γ (.oneOf x dom a) τ

/-- Operational action evaluation `evalAction ρ a = (candidates, hasErr)`. -/
def evalAction (ρ : ValEnv) : Action → List Val × Bool
  | .ret e =>
      match eval ρ e with
      | .ok v => ([v], false)
      | .err => ([], true)
  | .letAct x e a =>
      match eval ρ e with
      | .ok v => evalAction (ρ.extend x v) a
      | .err => ([], true)
  | .req cond a =>
      match eval ρ cond with
      | .ok (.bool true) => evalAction ρ a
      | .ok (.bool false) => ([], false)
      | _ => ([], true)
  | .any [] => ([], false)
  | .any (a :: rest) =>
      let r₁ := evalAction ρ a
      let r₂ := evalAction ρ (.any rest)
      (r₁.1 ++ r₂.1, r₁.2 || r₂.2)
  | .oneOf x dom a =>
      match eval ρ dom with
      | .ok (.set xs) => evalOneOfList (fun v => evalAction (ρ.extend x v) a) (sortVals xs)
      | _ => ([], true)
where
  evalOneOfList (f : Val → List Val × Bool) : List Val → List Val × Bool
    | [] => ([], false)
    | v :: vs =>
        let r₁ := f v
        let r₂ := evalOneOfList f vs
        (r₁.1 ++ r₂.1, r₁.2 || r₂.2)

private theorem evalOneOfList_mem {f : Val → List Val × Bool} {xs : List Val} {w : Val} :
    w ∈ (evalAction.evalOneOfList f xs).1 ↔ ∃ v ∈ xs, w ∈ (f v).1 := by
  induction xs with
  | nil => simp [evalAction.evalOneOfList]
  | cons v vs ih =>
    simp only [evalAction.evalOneOfList, List.mem_append, List.mem_cons, ih]
    exact ⟨fun h => h.elim (fun h1 => ⟨v, Or.inl rfl, h1⟩)
                           (fun ⟨u, hu, hw⟩ => ⟨u, Or.inr hu, hw⟩),
           fun ⟨u, hu, hw⟩ => hu.elim (fun h1 => by subst h1; exact Or.inl hw)
                                      (fun h2 => Or.inr ⟨u, h2, hw⟩)⟩

private theorem evalOneOfList_noErr {f : Val → List Val × Bool} {xs : List Val}
    (h : ∀ v ∈ xs, (f v).2 = false) :
    (evalAction.evalOneOfList f xs).2 = false := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    simp only [evalAction.evalOneOfList, h v List.mem_cons_self,
      ih (fun u hu => h u (List.mem_cons_of_mem v hu)), Bool.or_self]

/-- **Action Static Type Soundness (`action_type_soundness`):**
Every candidate successor produced by a well-typed action inhabits `τ.widen`. -/
theorem action_type_soundness {Γ : TyEnv} {a : Action} {τ : Ty} {ρ : ValEnv}
    (ht : HasActionType Γ a τ) (hEnv : EnvOk Γ ρ) :
    ∀ s' ∈ (evalAction ρ a).1, HasValType s' τ.widen := by
  induction ht generalizing ρ with
  | ret he =>
    intro s' hs'
    simp only [evalAction] at hs'
    cases h : eval ρ _ with
    | err => rw [h] at hs'; simp at hs'
    | ok v =>
      rw [h] at hs'; simp only [List.mem_singleton] at hs'
      subst hs'; exact type_soundness he hEnv h
  | letAct he _ ih =>
    intro s' hs'
    simp only [evalAction] at hs'
    cases h : eval ρ _ with
    | err => rw [h] at hs'; simp at hs'
    | ok v =>
      rw [h] at hs'
      exact ih (hEnv.extend (type_soundness he hEnv h)) s' hs'
  | req hc _ ih =>
    intro s' hs'
    simp only [evalAction] at hs'
    cases h : eval ρ _ with
    | err => rw [h] at hs'; simp at hs'
    | ok vc =>
      rw [h] at hs'
      cases vc with
      | bool b =>
        cases b
        · simp at hs'
        · exact ih hEnv s' hs'
      | _ => simp at hs'
  | anyNil => intro _ hs'; simp [evalAction] at hs'
  | anyCons _ _ ih1 ih2 =>
    intro s' hs'
    simp only [evalAction, List.mem_append] at hs'
    exact hs'.elim (ih1 hEnv s') (ih2 hEnv s')
  | oneOf hdom _ ih =>
    intro s' hs'
    simp only [evalAction] at hs'
    cases hd : eval ρ _ with
    | err => rw [hd] at hs'; simp at hs'
    | ok vd =>
      rw [hd] at hs'
      cases vd with
      | set xs =>
        rcases evalOneOfList_mem.1 hs' with ⟨v, hv, hs'v⟩
        have hxs := type_soundness hdom hEnv hd
        exact ih (hEnv.extend (hxs v (mem_sortVals.1 hv))) s' hs'v
      | _ => simp at hs'

/-- Classical set-valued denotation `semAction ρ a : Val → Prop` of an action. -/
def semAction (ρ : ValEnv) : Action → Val → Prop
  | .ret e, s' => s' = sem ρ e
  | .letAct x e a, s' => semAction (ρ.extend x (sem ρ e)) a s'
  | .req cond a, s' => valAsBool (sem ρ cond) = true ∧ semAction ρ a s'
  | .any [], _ => False
  | .any (a :: rest), s' => semAction ρ a s' ∨ semAction ρ (.any rest) s'
  | .oneOf x dom a, s' =>
      match sem ρ dom with
      | .set xs => ∃ v ∈ xs, semAction (ρ.extend x v) a s'
      | _ => False

/-- Guard-threaded well-definedness predicate `wdAction` (Section 8.1 of the paper). -/
def wdAction (ρ : ValEnv) : Action → Prop
  | .ret e => wd ρ e
  | .letAct x e a => wd ρ e ∧ wdAction (ρ.extend x (sem ρ e)) a
  | .req cond a => wd ρ cond ∧ (valAsBool (sem ρ cond) = true → wdAction ρ a)
  | .any [] => True
  | .any (a :: rest) => wdAction ρ a ∧ wdAction ρ (.any rest)
  | .oneOf x dom a =>
      wd ρ dom ∧
      match sem ρ dom with
      | .set xs => ∀ v ∈ xs, wdAction (ρ.extend x v) a
      | _ => False

/-- **Adequacy of `wdAction` (`wd_action_adequacy`):**
Whenever `Γ ⊢ a : τ`, `ρ ⊨ Γ`, and `wdAction ρ a` holds, operational action evaluation
produces **no runtime error** (`(evalAction ρ a).2 = false`) and its candidate list
extensionally equals `semAction ρ a`. -/
theorem wd_action_adequacy {Γ : TyEnv} {a : Action} {τ : Ty} {ρ : ValEnv}
    (ht : HasActionType Γ a τ) (hEnv : EnvOk Γ ρ) (hwd : wdAction ρ a) :
    (evalAction ρ a).2 = false ∧ ∀ s', s' ∈ (evalAction ρ a).1 ↔ semAction ρ a s' := by
  induction ht generalizing ρ with
  | ret he =>
    simp only [wdAction] at hwd
    have hev := wd_adequacy he hEnv hwd
    simp [evalAction, semAction, hev]
  | letAct he _ ih =>
    simp only [wdAction] at hwd
    rcases hwd with ⟨hwde, hwda⟩
    have hev := wd_adequacy he hEnv hwde
    have htv := type_soundness he hEnv hev
    simp only [evalAction, semAction, hev]
    exact ih (hEnv.extend htv) hwda
  | req hc _ ih =>
    simp only [wdAction] at hwd
    rcases hwd with ⟨hwdc, hwda⟩
    have hec := wd_adequacy hc hEnv hwdc
    have htc := type_soundness hc hEnv hec
    cases hsem : sem ρ _ with
    | bool b =>
      rw [hsem] at hec hwda
      cases b
      · simp [evalAction, semAction, hec, hsem, valAsBool]
      · rcases ih hEnv (hwda rfl) with ⟨herr, hmem⟩
        simp [evalAction, semAction, hec, hsem, valAsBool, herr, hmem]
    | _ => rw [hsem] at htc; exact False.elim htc
  | anyNil =>
    simp [evalAction, semAction]
  | anyCons _ _ ih1 ih2 =>
    simp only [wdAction] at hwd
    rcases hwd with ⟨hwd1, hwd2⟩
    rcases ih1 hEnv hwd1 with ⟨he1, hm1⟩
    rcases ih2 hEnv hwd2 with ⟨he2, hm2⟩
    simp [evalAction, semAction, he1, he2, hm1, hm2]
  | oneOf hdom _ ih =>
    simp only [wdAction] at hwd
    rcases hwd with ⟨hwdd, hdomWd⟩
    have hed := wd_adequacy hdom hEnv hwdd
    have htd := type_soundness hdom hEnv hed
    cases hsem : sem ρ _ with
    | set xs =>
      rw [hsem] at hed htd hdomWd
      simp only [evalAction, semAction, hed, hsem]
      refine ⟨evalOneOfList_noErr fun v hv => ?_, fun s' => ?_⟩
      · have hv' := mem_sortVals.1 hv
        exact (ih (hEnv.extend (htd v hv')) (hdomWd v hv')).1
      · rw [evalOneOfList_mem]
        constructor
        · rintro ⟨v, hv, hs'⟩
          have hv' := mem_sortVals.1 hv
          exact ⟨v, hv', (ih (hEnv.extend (htd v hv')) (hdomWd v hv')).2 s' |>.1 hs'⟩
        · rintro ⟨v, hv', hs'⟩
          exact ⟨v, mem_sortVals.2 hv',
            (ih (hEnv.extend (htd v hv')) (hdomWd v hv')).2 s' |>.2 hs'⟩
    | _ => rw [hsem] at htd; exact False.elim htd

/-- Disabled `require false` short-circuits cleanly without evaluating `10 / 0`. -/
theorem disabled_require_short_circuits :
    let act := Action.req (.boolLit false) (.ret (.div (.intLit 10) (.intLit 0)))
    evalAction (fun _ => none) act = ([], false) ∧ wdAction (fun _ => none) act := by
  dsimp only
  refine ⟨by simp [evalAction, eval], ?_⟩
  simp only [wdAction, wd, sem, valAsBool]
  exact ⟨trivial, fun h => Bool.noConfusion h⟩

end TypedTLA
