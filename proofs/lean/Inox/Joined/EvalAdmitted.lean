/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.LamsGeneric
import Inox.Joined.TcESubst
import Inox.Joined.ScopedTyping

/-!
# The lambdas of the instances of functions are listed

The bodies of the functions of a program type check generically (`GenericBodies`): with the type
parameters for themselves, and the types of the parameters as written. Evaluating a body at an
instance of its function then comes to the lambdas of `progLams P`, in contexts whose types are
those of the listed ones with the type parameters replaced by the type arguments of the instance
(`lamIn_call`).
-/

namespace Inox.Joined

open Inox.Semantics

/-- The bodies of the functions and interpretations of `P` type check generically: some consistent
instances have one of each function at its own type parameters, with the types of its parameters
and result as written, and type the bodies of the interpretations with the types of their
parameters as written. -/
def GenericBodies (P : Program) : Prop :=
  ∃ GT, GTOk P GT ∧ (∀ g nm tparams ids pts r body,
    lookup_fun (progFuns P) g = .Ok (.FunDef nm tparams ids pts r body) →
      (.DefinedFun g, tparams.map .TypeParameter, erase_all pts, erase r) ∈ GT) ∧
    ∀ f us qs pts r body, Interpretation.Interpretation f us qs pts r body ∈ pIs P →
      ∃ T, tcE (pCs P) (pSs P) GT [] (qs.zip (erase_all pts)) body = some T

theorem lookup_zip_tp : ∀ (xs : List Id) (x : Id),
    (xs.zip (xs.map Ty.TypeParameter)).lookup x = none ∨
      (xs.zip (xs.map Ty.TypeParameter)).lookup x = some (Ty.TypeParameter x)
  | [], _ => .inl rfl
  | y :: xs, x => by
    simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons]
    by_cases h : x = y
    · subst h; exact .inr (by simp)
    · have : (x == y) = false := by simpa using h
      rw [this]; exact lookup_zip_tp xs x

mutual
theorem tsubst_tps {f : Id → Option Ty} (hf : ∀ x, f x = none ∨ f x = some (Ty.TypeParameter x)) :
    ∀ t : Ty, Inox.Local.tsubst f t = t
  | .TypeParameter x => by
    rcases hf x with h | h <;> simp [Inox.Local.tsubst, h]
  | .TupleType ts => by simp [Inox.Local.tsubst, tsubsts_tps hf ts]
  | .SetType u => by simp [Inox.Local.tsubst, tsubst_tps hf u]
  | .BagType u => by simp [Inox.Local.tsubst, tsubst_tps hf u]
  | .MapType u w => by simp [Inox.Local.tsubst, tsubst_tps hf u, tsubst_tps hf w]
  | .FunctionType ts u => by simp [Inox.Local.tsubst, tsubsts_tps hf ts, tsubst_tps hf u]
  | .ADTType s ts => by simp [Inox.Local.tsubst, tsubsts_tps hf ts]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .RefinementType _ _ _ | .PropType
  | .PiType _ _ | .SigmaType _ _ => by simp [Inox.Local.tsubst]
theorem tsubsts_tps {f : Id → Option Ty} (hf : ∀ x, f x = none ∨ f x = some (Ty.TypeParameter x)) :
    ∀ ts : List Ty, Inox.Local.tsubsts f ts = ts
  | [] => rfl
  | t :: ts => by simp [Inox.Local.tsubsts, tsubst_tps hf t, tsubsts_tps hf ts]
end

/-- Substituting the type parameters for themselves only removes refinements. -/
theorem esubst_tps (xs : List Id) (T : Ty) :
    esubst (fun x => (xs.zip (xs.map Ty.TypeParameter)).lookup x) T = erase T :=
  tsubst_tps (lookup_zip_tp xs) _

/-- `tcE_subst` as `TysSubst`. -/
theorem tysSubst_of {P : Program} {GT0 GT : List (Callee × List Ty × List Ty × Ty)}
    {σ : List (Id × Ty)} (h0 : GTOk P GT0) (h : GTOk P GT) (hcl : closedTC P = true)
    (hI : InterpSubst P σ) : TysSubst P GT0 GT σ := fun e Γ0 Γ T0 T hC hT0 hT => by
  rw [tcE_subst h0 h hcl hI e (fun x U0 U hx hy => by
    have := hC x
    rw [hx, hy] at this
    exact Option.some.inj this) hT0 hT, erase_erase]

/-- A body of the program type checks generically, with consistent instances. -/
theorem GenericBodies.typed {P : Program} (hG : GenericBodies P) :
    ∃ GT0, GTOk P GT0 ∧ ∀ g nm tparams ids pts r body,
      lookup_fun (progFuns P) g = .Ok (.FunDef nm tparams ids pts r body) →
        ∃ T0, tcE (pCs P) (pSs P) GT0 [] (ids.zip (erase_all pts)) body = some T0 := by
  obtain ⟨GT0, h0, hm, -⟩ := hG
  refine ⟨GT0, h0, fun g nm tparams ids pts r body hg => ?_⟩
  obtain ⟨nm', tparams', ids', pts', r', body', hg', -, -, hb⟩ :=
    h0.fn (hm _ _ _ _ _ _ _ hg) rfl
  rw [hg] at hg'
  cases hg'
  exact ⟨_, tcE_mono_of (instAgree_refl GT0) (fun T => by rw [esubst_nil, esubst_tps]) body
    (ctxAgree_refl _) _ hb⟩

/-- The parameters of an instance, against those of the generic body. -/
theorem ctxSubst_zip {σ : List (Id × Ty)} : ∀ (ids : List Id) {Ts0 Ts : List Ty},
    erase_all Ts = erase_all (Ts0.map (esubst fun y => σ.lookup y)) →
      CtxSubst σ (ids.zip (erase_all Ts0)) (ids.zip Ts)
  | [], _, _, _ => fun x => by simp [ibVarTy]
  | _ :: _, [], [], _ => fun x => by simp [erase_all, ibVarTy]
  | _ :: _, [], _ :: _, h | _ :: _, _ :: _, [], h => by simp [erase_all] at h
  | y :: ids, T0 :: Ts0, T :: Ts, h => by
    simp only [List.map_cons, erase_all, List.cons.injEq] at h
    simp only [erase_all, List.zip_cons_cons]
    refine (ctxSubst_zip ids h.2).cons ?_
    rw [h.1]
    simp only [esubst, erase_erase]

/-- Evaluating the body of a function at an instance comes to lambdas of `progLams P`, in contexts
whose types are those of the listed ones with the type parameters replaced by the type arguments
of the instance. -/
theorem lamIn_call {P : Program} (hG : GenericBodies P) (hcl : closedTC P = true)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    {q : Callee × List Ty × List Ty × Ty} (hq : q ∈ GT) {g : Id} (hg : q.1 = .DefinedFun g)
    {nm : Id} {tparams ids : List Id} {pts : List Ty} {r : Ty} {body : Expr}
    (hl : lookup_fun (progFuns P) g = .Ok (.FunDef nm tparams ids pts r body))
    (hI : InterpSubst P (tparams.zip q.2.1))
    {Δ : List (Id × Ty)} {ps : List Param} {b : Expr}
    (h : LamIn P GT (tparams.zip q.2.1) (ids.zip q.2.2.1) body Δ ps b) :
    ∃ Δ0, (Δ0, ps, b) ∈ progLams P ∧ CtxSubst (tparams.zip q.2.1) Δ0 Δ := by
  obtain ⟨GT0, h0, hb⟩ := hG.typed
  obtain ⟨T0, hT0⟩ := hb _ _ _ _ _ _ _ hl
  obtain ⟨nm', tparams', ids', pts', r', body', hl', -, ⟨hTs, -⟩, -⟩ := hGT.fn hq hg
  rw [hl] at hl'
  cases hl'
  obtain ⟨Δ0, h0', hr⟩ := lamIn_generic (tysSubst_of h0 hGT hcl hI) h (ctxSubst_zip ids hTs) hT0
  exact ⟨Δ0, progLams_fn h0 hl h0', hr⟩

theorem lookup_interpretation_mem' : ∀ {is : List Interpretation} {f : Id} {tps : List Ty}
    {i : Interpretation}, lookup_interpretation is f tps = .Ok i → i ∈ is
  | [], _, _, _, h => by simp [lookup_interpretation] at h
  | .Interpretation g us ps pts r b :: is, f, tps, i, h => by
    rw [lookup_interpretation] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_interpretation_mem' h)

/-- Evaluating the body of an interpretation at an instance comes to lambdas of `progLams P`, in
contexts whose types are those of the listed ones without refinements. -/
theorem lamIn_interp {P : Program} (hG : GenericBodies P) (hcl : closedTC P = true)
    (hI : InterpSubst P []) {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    {q : Callee × List Ty × List Ty × Ty} (hq : q ∈ GT) {f : Id} (hf : q.1 = .UninterpretedFun f)
    {f' : Id} {us : List Ty} {qs : List Id} {pts : List Ty} {r : Ty} {body : Expr}
    (hl : lookup_interpretation (pIs P) f (erase_all q.2.1) =
      .Ok (.Interpretation f' us qs pts r body))
    {Δ : List (Id × Ty)} {ps : List Param} {b : Expr}
    (h : LamIn P GT [] (qs.zip q.2.2.1) body Δ ps b) :
    ∃ Δ0, (Δ0, ps, b) ∈ progLams P ∧ CtxSubst [] Δ0 Δ := by
  obtain ⟨GT0, h0, -, hb⟩ := hG
  have hm := lookup_interpretation_mem' hl
  obtain ⟨T0, hT0⟩ := hb _ _ _ _ _ _ hm
  obtain ⟨-, f2, us2, qs2, pts2, r2, body2, hl2, -, ⟨hTs, -⟩, -⟩ := hGT.unint hq hf
  rw [hl] at hl2
  cases hl2
  obtain ⟨Δ0, h0', hr⟩ := lamIn_generic (tysSubst_of h0 hGT hcl hI) h
    (ctxSubst_zip qs (by rw [hTs, esubsts_nil])) hT0
  exact ⟨Δ0, progLams_interp h0 hm h0', hr⟩

/-- The types of a context, with the type parameters replaced and refinements removed. -/
theorem ctx_type_subst_ctx (sub : List Param) (x : Id) : ∀ ctx : List Param,
    ctx_type (zip_params (param_ids ctx) (erase_all (subst_params sub ctx))) x =
      (ctx_type ctx x).map fun t => erase (subst_type sub t)
  | [] => by simp [param_ids, subst_params, zip_params, ctx_type]
  | .Param y t :: ctx => by
    simp only [param_ids, subst_params, erase_all, zip_params, ctx_type]
    split
    · rfl
    · exact ctx_type_subst_ctx sub x ctx

theorem subst_type_esubst (s : List Param) (t : Ty) :
    subst_type s t = esubst (fun x => (ctxL s).lookup x) t := by
  have := subst_types_map s [t]
  simpa [subst_types] using this

/-- The listed context of a lambda, with the type parameters replaced as the type bindings of a
closure say, gives its free variables the types of the context of the instance. -/
theorem ctx_subst_free {O : Oracle} (hO : O.SoundRest) {σ : List (Id × Ty)} {tys : List TypeBinding}
    (hag : TyAgree σ tys) {Δ0 Δ : List (Id × Ty)} (hr : CtxSubst σ Δ0 Δ) (ps : List Param)
    (b : Expr) (x : Id) :
    ctx_type (zip_params (param_ids (lamFree Δ0 ps b))
      (erase_all (subst_params (env_subst O tys) (lamFree Δ0 ps b)))) x =
      if occurs_free x (.Lambda ps b) then (ibVarTy Δ x).map erase else none := by
  have hσ : SubstAgree σ (ctxL (env_subst O tys)) := fun T =>
    (tyAgree_erase (tyAgree_env_subst hO tys) T).symm.trans (tyAgree_erase hag T)
  rw [ctx_type_subst_ctx, lamFree, freeCtx_type, ctx_type_eCtx]
  split
  · rw [hr x, Option.map_map]
    congr 1
    funext T0
    simp only [Function.comp, subst_type_esubst, esubst, erase_erase]
    exact hσ T0
  · rfl

/-- The context of the types `Γ`. -/
def pCtx (Γ : List (Id × Ty)) : List Param := Γ.map fun p => .Param p.1 p.2

theorem ctxL_pCtx : ∀ Γ : List (Id × Ty), ctxL (pCtx Γ) = Γ
  | [] => rfl
  | (x, T) :: Γ => by
    have ih := ctxL_pCtx Γ
    simp only [pCtx, ctxL, List.map_cons, List.cons.injEq] at ih ⊢
    exact ⟨trivial, ih⟩

/-- The type check reads the types of the free variables alone. -/
theorem tcE_free_congr {O : Oracle} (hO : O.SoundRest) {P : Program}
    {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ Γ' : List (Id × Ty)} {e : Expr}
    (h : ∀ x, occurs_free x e = true → ibVarTy Γ x = ibVarTy Γ' x) :
    tcE (pCs P) (pSs P) GT σ Γ e = tcE (pCs P) (pSs P) GT σ Γ' e := by
  obtain ⟨fs, cs, ss, is, eqs, fx⟩ := P
  have e1 := type_of_eq fs cs ss is eqs fx (GT.map instOf) _ e (Nat.lt_succ_self _) (pCtx σ) (pCtx Γ)
  have e2 := type_of_eq fs cs ss is eqs fx (GT.map instOf) _ e (Nat.lt_succ_self _) (pCtx σ) (pCtx Γ')
  rw [instL_surj, ctxL_pCtx, ctxL_pCtx] at e1 e2
  show tcE cs ss GT σ Γ e = tcE cs ss GT σ Γ' e
  rw [← e1, ← e2]
  exact Inox.QEquiv.type_of_ctx_congr _ _ hO _ e _ _ fun x hx => by
    rw [ctx_type_eq, ctx_type_eq, ctxL_pCtx, ctxL_pCtx]; exact h x hx

end Inox.Joined
