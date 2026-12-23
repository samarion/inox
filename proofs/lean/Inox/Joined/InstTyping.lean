/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.InstSubst
import Inox.Joined.FreeVarsComplete
import Inox.Joined.LetVals

/-!
# The lambdas of functions with type parameters

An expression type checks, with types for its type parameters, at the type at which the expression
with these types in their place does without any (`tcE_inst`). So a lambda of a function with type
parameters has, in the environments of an instance, function values of the same codes as the lambda
of the instance has (`let_val_inst`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.TypeSubst

section
variable {cs : List Constructor} {ss : List ADTSort} {GT : List (Id × List Ty × List Ty × Ty)}
  {σ : List (Id × Ty)}

theorem esubst_inst (T : Ty) : erase (esubst (fun x => σ.lookup x) T) =
    erase (esubst (fun x => List.lookup x []) (dsubst (instS σ) T)) := by
  rw [esubst_nil, erase_erase]
  exact erase_tsubst_dsubst (fun _ => rfl) T

theorem esubsts_inst : ∀ Ts : List Ty, erase_all (Ts.map (esubst fun x => σ.lookup x)) =
    erase_all ((dsubsts (instS σ) Ts).map (esubst fun x => List.lookup x []))
  | [] => rfl
  | T :: Ts => by simp only [dsubsts, List.map_cons, erase_all, esubst_inst T, esubsts_inst Ts]

theorem param_types_psubst (σ : Id → Option Ty) : ∀ ps : List Param,
    param_types (psubst σ ps) = dsubsts σ (param_types ps)
  | [] => rfl
  | .Param x t :: ps => by simp only [psubst, param_types, dsubsts, param_types_psubst σ ps]

theorem isError_inst (σ : Id → Option Ty) (e : Expr) :
    isError (Inox.TypeSubst.esubst σ e) = isError e := by
  cases e <;> simp only [Inox.TypeSubst.esubst] <;> rfl

/-- An expression with types without refinements for its type parameters has its free variables. -/
theorem fvE_all_inst (hσ : ∀ x u, σ.lookup x = some u → erase u = u) (p : Id → Bool) (e : Expr) :
    (fvE (Inox.TypeSubst.esubst (instS σ) e)).all p = (fvE e).all p := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  have h := fun z => occ_inst (σ := instS σ) hσ z e
  exact ⟨fun H z hz => H z (fvE_sound _ ((h z).trans (fvE_complete e hz))),
    fun H z hz => H z (fvE_sound _ ((h z).symm.trans (fvE_complete _ hz)))⟩

theorem tcL_inst {n : Nat} (ih : ∀ e : Expr, sizeOf e < n → ∀ Γ,
      tcE cs ss GT σ Γ e = tcE cs ss GT [] Γ (Inox.TypeSubst.esubst (instS σ) e)) :
    ∀ (es : List Expr), sizeOf es < n → ∀ Γ,
      tcL cs ss GT σ Γ es = tcL cs ss GT [] Γ (esubsts (instS σ) es)
  | [], _, _ => by simp only [esubsts, tcL]
  | e :: es, hs, Γ => by
    simp only [List.cons.sizeOf_spec] at hs
    simp only [esubsts, tcL, ih e (by omega) Γ, tcL_inst ih es (by omega) Γ]

theorem tcP_inst {n : Nat} (ih : ∀ e : Expr, sizeOf e < n → ∀ Γ,
      tcE cs ss GT σ Γ e = tcE cs ss GT [] Γ (Inox.TypeSubst.esubst (instS σ) e)) :
    ∀ (es : List ExprPair), sizeOf es < n → ∀ Γ K V,
      tcP cs ss GT σ Γ K V es = tcP cs ss GT [] Γ K V (epsubst (instS σ) es)
  | [], _, _, _, _ => by simp only [epsubst, tcP]
  | .ExprPair a b :: es, hs, Γ, K, V => by
    simp only [List.cons.sizeOf_spec, ExprPair.ExprPair.sizeOf_spec] at hs
    simp only [epsubst, tcP, ih a (by omega) Γ, ih b (by omega) Γ, tcP_inst ih es (by omega) Γ]

/-- `tcE_inst`, by induction on a bound on the size of the expression. -/
theorem tcE_inst_s (hσ : ∀ x u, σ.lookup x = some u → erase u = u) : ∀ (n : Nat) (e : Expr),
    sizeOf e < n → ∀ Γ,
      tcE cs ss GT σ Γ e = tcE cs ss GT [] Γ (Inox.TypeSubst.esubst (instS σ) e)
  | 0, _, h, _ => absurd h (by omega)
  | n + 1, e, hs, Γ => by
    have hX : ∀ a : Expr, sizeOf a < sizeOf e → ∀ Γ,
        tcE cs ss GT σ Γ a = tcE cs ss GT [] Γ (Inox.TypeSubst.esubst (instS σ) a) :=
      fun a ha => tcE_inst_s hσ n a (by omega)
    have hL : ∀ es : List Expr, sizeOf es < sizeOf e → ∀ Γ,
        tcL cs ss GT σ Γ es = tcL cs ss GT [] Γ (esubsts (instS σ) es) := fun es he =>
      tcL_inst (n := n) (tcE_inst_s hσ n) es (by omega)
    have hP : ∀ es : List ExprPair, sizeOf es < sizeOf e → ∀ Γ K V,
        tcP cs ss GT σ Γ K V es = tcP cs ss GT [] Γ K V (epsubst (instS σ) es) := fun es he =>
      tcP_inst (n := n) (tcE_inst_s hσ n) es (by omega)
    have hC : ctxVars Γ (Inox.TypeSubst.esubst (instS σ) e) = ctxVars Γ e := fvE_all_inst hσ _ e
    have hV : ∀ a Γ, eqVars cs ss Γ (Inox.TypeSubst.esubst (instS σ) a) = eqVars cs ss Γ a :=
      fun a _ => fvE_all_inst hσ _ a
    have hT := esubst_inst (σ := σ)
    have hTs := esubsts_inst (σ := σ)
    cases e <;> simp only [Inox.TypeSubst.esubst] at hC ⊢ <;> simp only [tcE] <;>
      simp (disch := first | (simp; done) | (simp; omega)) only [hX, hL, hP, hC, hT, hTs,
        param_ids_psubst, param_types_psubst, isError_inst, hV]

/-- An expression type checks, with the types of `σ` for its type parameters, as it does with them
in their place. -/
theorem tcE_inst (hσ : ∀ x u, σ.lookup x = some u → erase u = u) (e : Expr) (Γ : List (Id × Ty)) :
    tcE cs ss GT σ Γ e = tcE cs ss GT [] Γ (Inox.TypeSubst.esubst (instS σ) e) :=
  tcE_inst_s hσ _ e (Nat.lt_succ_self _) Γ

end

section
variable {O : Oracle} {P : Program}

/-- The types that a type environment binds, resolved and without their refinements. -/
def tysE (tys : List TypeBinding) : List (Id × Ty) := (tysOf tys).map fun p => (p.1, erase p.2)

theorem lookup_tysE (tys : List TypeBinding) (x : Id) :
    (tysE tys).lookup x = ((tysOf tys).lookup x).map erase := by
  unfold tysE
  induction tysOf tys with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨y, u⟩ := p
    cases h : x == y <;> simp [List.lookup_cons, h, ih]

theorem tyAgree_tysE (tys : List TypeBinding) : TyAgree (tysE tys) tys := fun x => by
  rw [tyAgree_tysOf tys x, esubst_tp, esubst_tp, lookup_tysE]
  cases (tysOf tys).lookup x <;> simp [erase_erase]

theorem tysE_erased (tys : List TypeBinding) (x : Id) (u : Ty)
    (h : (tysE tys).lookup x = some u) : erase u = u := by
  rw [lookup_tysE] at h
  obtain ⟨w, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact erase_erase w

/-- The types of the parameters of `Θ`, in place of these parameters, are those that the type
environment binds them to. -/
theorem esubst_tysE {Θ : List (Id × Ty)} {tys : List TypeBinding}
    (hr : ∀ a u, Θ.lookup a = some u → Intended.resolveT tys (.TypeParameter a) = u)
    (he : ∀ a u, Θ.lookup a = some u → erase u = u) {e : Expr}
    (hX : Inox.TypeSubst.esubst (outS (domS Θ)) e = e) :
    Inox.TypeSubst.esubst (instS (tysE tys)) e = Inox.TypeSubst.esubst (instS Θ) e := by
  refine (congr_all (X := domS Θ) (fun x hx => ?_) _).1 e (Nat.lt_succ_self _) hX
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hx
  have h := tyAgree_tysE tys x
  rw [hr x u hu, esubst_tp, he x u hu] at h
  simp only [instS, hu, Option.getD_some]
  cases hl : (tysE tys).lookup x with
  | none => rw [hl] at h; simpa [erase] using h.symm
  | some w => rw [hl] at h; simpa [tysE_erased tys x w hl] using h.symm

/-- `let_val`, where the first environment binds the type parameters of `Θ`, which the expression
may name, to the types of `Θ`, and the expression of the second has these types in their place. -/
theorem let_val_inst (hO : O.Sound) (hTW : O.TypingWF P)
    {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {Θ : List (Id × Ty)}
    {tys : List TypeBinding}
    (hr : ∀ a u, Θ.lookup a = some u → Intended.resolveT tys (.TypeParameter a) = u)
    (he : ∀ a u, Θ.lookup a = some u → erase u = u) {Γ : List (Id × Ty)} {e : Expr} {U : Ty}
    (hX : Inox.TypeSubst.esubst (outS (domS Θ)) e = e)
    (hT : tcE (pCs P) (pSs P) GT [] Γ (Inox.TypeSubst.esubst (instS Θ) e) = some U)
    {vs1 vs2 : List Binding}
    (hbd : CtxBound Γ vs1 (.Lambda [] (Inox.TypeSubst.esubst (instS Θ) e)))
    (hbd2 : CtxBound Γ vs2 (.Lambda [] (Inox.TypeSubst.esubst (instS Θ) e)))
    (h : EnvRel (fun T a b => TCV O P T a ∧ chainCodeT O P T a = chainCodeT O P T b) Γ vs1 vs2)
    {n : Int} {v : Value} (hv : eval O P true n (.Env tys vs1) e = .Ok v) :
    TCV O P (erase U) v ∧ ∃ m v',
      eval O P true m (.Env [] vs2) (Inox.TypeSubst.esubst (instS Θ) e) = .Ok v' ∧
        chainCodeT O P (erase U) v = chainCodeT O P (erase U) v' := by
  have hval : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs1 x = .Ok a → TCV O P (erase T) a := by
    intro x T a hx ha
    rcases h x T hx with ⟨a', _, h1, _, h2, _⟩ | ⟨h1, _⟩ <;> rw [h1] at ha <;> cases ha
    exact h2
  have hbd1 : CtxBound Γ vs1 (.Lambda [] e) := fun x hx => hbd x (by
    simpa only [occurs_free, occ_inst (σ := instS Θ) he] using hx)
  have hT1 : tcE (pCs P) (pSs P) GT (tysE tys) Γ e = some U := by
    rw [tcE_inst (tysE_erased tys), esubst_tysE hr he hX]; exact hT
  have hc : TCV O P (.FunctionType [] (erase U)) (.ClosureV [] e (.Env tys vs1)) :=
    .clo GT hGT (tysE tys) Γ (ps := []) (by simpa [param_ids, param_types] using hT1) hbd1 hval
      (tyAgree_tysE tys)
  have hcode := lam_code hGT (ps := []) (Γ := Γ) (U := U)
    (by simpa [param_ids, param_types] using hT) hbd hbd2 h rfl (selfT_of_tcv hc)
    (ev_inst_clo hr he (ps := []) rfl hX vs1)
  have happ : ∃ m, apply O P true m (.ClosureV [] e (.Env tys vs1)) [] = .Ok v := by
    refine ⟨max n 0 + 1, ?_⟩
    rw [apply.eq_def]
    simp only [param_ids, bind_all, append_env]
    rw [dite_eq_right_of_eq_false (eq_false (by omega))]
    rw [← eval_with_answer] at hv ⊢
    exact (Inox.BridgeWith.eval_mono_all hO (by omega) e _).ok hv
  obtain ⟨m, v', hv', hs⟩ := (csame_apply_fun hO hTW (xs := []) (Ts := []) (fun _ _ => .nil)
    (csame_of_code (selfT_of_tcv hc) hcode)).1 _ _ happ.choose_spec
  refine ⟨eval_with_tcv hO O.answer hGT hT1 hval (fun x hx => hbd1 x (by
      simpa [occurs_free, occurs_free_params, mem_id, param_ids] using hx))
    (tyAgree_tysE tys) (by rw [eval_with_answer]; exact hv), m - 1, v', ?_, chainCodeT_eq hs⟩
  rw [apply.eq_def] at hv'
  simp only [param_ids, bind_all, append_env] at hv'
  split at hv'
  · cases hv'
  · exact hv'

end

end Inox.Joined
