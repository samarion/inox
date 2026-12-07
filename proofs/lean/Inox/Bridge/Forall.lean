/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Bridge.Binders

/-!
# The agreement of universal quantifiers

A universal quantifier of Inox is true where its body is true at every value of the type of its
parameter (`Oracle.Sound.forall_result`); its term is the negation of the existential quantifier
of the negation of the body, with the bound variable for the constant of the parameter (`tr`).
The two agree where the values of the type are those of the values of Logos of its sort
(`ev_forall`): integers and Booleans always (`ev_forall_prim`), datatypes whose fields are such
values where the fields are not refined. These come before the agreement (`ev`), whose
quantifiers are those of integers and Booleans (`HasTy.all`).
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Model
open Inox.Semantics

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]
variable {D : List Data}

section Agree
variable {G : Graph} {O : Oracle} {P : Program} {S : List Sig}

theorem instance_one (env : Env) (x : Id) (T : Ty) (u : Value) (b : Expr) (n : Int) :
    finstance G O P n env [.Param x T] [u] b =
      feval G O P n (.Env (env_types env) (.Binding x u :: env_vars env)) b := by
  cases env
  simp [finstance, param_ids, bind_all, append_env, env_types, env_vars]

theorem tr_forall (Γ : List (Id × Ty)) (x : Id) (T : Ty) (b : Expr) :
    tr D S Γ (.Forall [.Param x T] b) =
      .not (.exists (nm x) (trT D T) (.not (substSmt (boundSubst (ptys D [(x, T)]))
        (tr D S ((x, T) :: Γ) b)))) := by
  simp [tr, paramPairs, exs, ptys]

theorem eval_not_def (M : SmtModel) (t : SmtTerm) :
    __smtx_model_eval M (.not t) = __smtx_model_eval_not (__smtx_model_eval M t) := by
  simp only [__smtx_model_eval]

theorem eval_exists_true {M : SmtModel} {s : native_String} {T : SmtType} {body : SmtTerm}
    (w : SmtValue) (hT : __smtx_typeof_value w = T)
    (hc : __smtx_value_canonical M.usortDom w = true)
    (hv : __smtx_model_eval (native_model_push M s T w) body = .Boolean true) :
    __smtx_model_eval M (.exists s T body) = .Boolean true := by
  classical
  show (if _ : (∃ w : SmtValue, __smtx_typeof_value w = T ∧
      __smtx_value_canonical M.usortDom w = true ∧
      __smtx_model_eval (native_model_push M s T w) body = .Boolean true)
    then SmtValue.Boolean true else SmtValue.Boolean false) = _
  rw [dite_eq_left ⟨w, hT, hc, hv⟩]

theorem eval_exists_false {M : SmtModel} {s : native_String} {T : SmtType} {body : SmtTerm}
    (h : ∀ w, __smtx_typeof_value w = T → __smtx_value_canonical M.usortDom w = true →
      __smtx_model_eval (native_model_push M s T w) body ≠ .Boolean true) :
    __smtx_model_eval M (.exists s T body) = .Boolean false := by
  classical
  show (if _ : (∃ w : SmtValue, __smtx_typeof_value w = T ∧
      __smtx_value_canonical M.usortDom w = true ∧
      __smtx_model_eval (native_model_push M s T w) body = .Boolean true)
    then SmtValue.Boolean true else SmtValue.Boolean false) = _
  rw [dite_eq_right (fun ⟨w, hT, hc, hv⟩ => h w hT hc hv)]

/-- The agreement of a universal quantifier, where the values of Inox of the type of its parameter
are those of the values of Logos of its sort. -/
theorem ev_forall_of (hS : SigOk D S) {n : Int}
    {Γ : List (Id × Ty)} {x : Id}
    {T : Ty} {b : Expr} (hB : QBinder D S x T) (hb : HasTy D S ((x, T) :: Γ) b .BooleanType)
    (hv : ∀ env u, O.has_type P env u T = true → HasV D u T)
    (hval : ∀ env w, __smtx_typeof_value w = trT D T →
      ∃ u, trV D u = w ∧ HasV D u T ∧ O.has_type P env u T = true)
    (hO : O.Sound)
    (ih : Ev G O P D S n ((x, T) :: Γ) b .BooleanType) :
    Ev G O P D S n Γ (.Forall [.Param x T] b) .BooleanType := by
  intro env v hE he
  cases env with
  | Env tys vars =>
  rw [feval] at he
  split at he
  · next h1 =>
    simp only [decide_eq_true_eq] at h1
    obtain ⟨vs, hvs⟩ := h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hvs
    obtain ⟨hp, hi⟩ := hvs
    obtain ⟨u, rfl, hu⟩ := (pht_one hO P _ x T vs).1 hp
    cases he
    have huT : HasV D u T := hv _ u hu
    rw [instance_one] at hi
    obtain ⟨_, hM⟩ := ih _ _ (envTy_bound hE huT) hi
    refine ⟨trivial, fun M hw hc hV => ?_⟩
    have hty := typed_trV hS.data M (nm x) huT
    rw [tr_forall, eval_not_def, eval_exists_true (trV D u) hty.1 hty.2]
    · rfl
    rw [eval_not_def, eval_bound hB M _ hb, hM _ (wf_bound hw x T hty.1 hty.2)
      (callsOk_bound hB hc _) (varsOk_bound hV x T u)]
    rfl
  · split at he
    · cases he
    split at he
    · next h3 =>
      cases he
      refine ⟨trivial, fun M hw hc hV => ?_⟩
      rw [tr_forall, eval_not_def, eval_exists_false]
      · rfl
      intro w hwT hwc hwv
      obtain ⟨u, rfl, huT, hu⟩ := hval (.Env tys vars) _ hwT
      simp only [decide_eq_true_eq] at h3
      have hi := h3 [u]
      rw [(pht_one hO P _ x T [u]).2 ⟨u, rfl, hu⟩] at hi
      simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at hi
      rw [instance_one] at hi
      obtain ⟨_, hM⟩ := ih _ _ (envTy_bound hE huT) hi
      rw [eval_not_def, eval_bound hB M _ hb, hM _ (wf_bound hw x T hwT hwc) (callsOk_bound hB hc _)
        (varsOk_bound hV x T u)] at hwv
      simp [trV, __smtx_model_eval_not, native_not] at hwv
    · cases he

/-- The agreement of a universal quantifier. -/
theorem ev_forall (hO : O.Sound) (hS : SigOk D S) (hPD : ProgData D P)
    (hpl : ProgPlain D P) {n : Int}
    {Γ : List (Id × Ty)} {x : Id}
    {T : Ty} {b : Expr} (hB : QBinder D S x T) (hb : HasTy D S ((x, T) :: Γ) b .BooleanType)
    (ih : Ev G O P D S n ((x, T) :: Γ) b .BooleanType) :
    Ev G O P D S n Γ (.Forall [.Param x T] b) .BooleanType :=
  ev_forall_of hS hB hb (fun _ _ hu => hasV_of_has_type hO hS.data hPD hpl hB hu)
    (fun env _ hw => value_of_typeof hO hS.data hPD hpl env hB hw) hO ih

/-- The agreement of a universal quantifier of an integer or a Boolean, whatever the datatypes. -/
theorem ev_forall_prim (hO : O.Sound) (hS : SigOk D S) {n : Int}
    {Γ : List (Id × Ty)} {x : Id}
    {T : Ty} {b : Expr} (hB : QBinder D S x T) (hT : T = .IntegerType ∨ T = .BooleanType)
    (hb : HasTy D S ((x, T) :: Γ) b .BooleanType)
    (ih : Ev G O P D S n ((x, T) :: Γ) b .BooleanType) :
    Ev G O P D S n Γ (.Forall [.Param x T] b) .BooleanType := by
  refine ev_forall_of hS hB hb (fun _ u hu => ?_) (fun _ w hw => ?_) hO ih
  · rcases hT with rfl | rfl <;> rw [hO.has_type] at hu <;> cases u <;> simp_all [HasV]
  · rcases hT with rfl | rfl
    · obtain ⟨i, rfl⟩ := int_of_typeof hw
      exact ⟨.IntV i, rfl, trivial, by rw [hO.has_type]⟩
    · obtain ⟨b, rfl⟩ := bool_of_typeof hw
      exact ⟨.BoolV b, rfl, trivial, by rw [hO.has_type]⟩

end Agree

end Inox.Bridge
