/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.BagInput.DeclaredChecks
import Inox.TypeOfDeclared
import Inox.Joined.EvalAdmitted
import Inox.Joined.KeptAdmitted
import Inox.Joined.ProgramLams

/-!
# Closures of listed lambdas are admitted

A closure of a lambda that the oracle lists, in an environment of admitted values of the types of
its context, with type bindings of declared types, is admissible (`admissible_of_listed`). For the
oracle `Oracle.listing`, the lambdas that the bodies of a program come to are listed, in contexts
whose types are those of the instance (`admitted_listing`).
-/

namespace Inox.Joined

open Inox.Semantics

variable {O : Oracle} {P : Program}

/-- The type bindings of declared types give a declared substitution. -/
theorem declared_env_subst (hO : O.SoundRest) : ∀ {tys : List TypeBinding},
    (∀ x u uenv, TypeBinding.TypeBinding x u uenv ∈ tys →
      declared_type (pSs P) (erase (Intended.resolveT uenv u)) = true) →
    declared_params (pSs P) (env_subst O tys) = true
  | [], _ => by simp [env_subst, declared_params]
  | .TypeBinding x u uenv :: rest, h => by
    simp only [env_subst, declared_params, Bool.and_eq_true]
    refine ⟨?_, declared_env_subst hO fun y v venv hm => h y v venv (.tail _ hm)⟩
    rw [Intended.soundRest_resolve_eq hO]
    exact Inox.Encoded.declared_of_erase _ (h x u uenv (.head _))


theorem declared_ctx_type {ss : List ADTSort} {x : Id} {u : Ty} : ∀ {s : List Param},
    declared_params ss s = true → ctx_type s x = some u → declared_type ss u = true
  | [], _, h => by simp [ctx_type] at h
  | .Param y t :: rest, hd, h => by
    simp only [declared_params, Bool.and_eq_true] at hd
    simp only [ctx_type] at h
    split at h
    · cases h; exact hd.1
    · exact declared_ctx_type hd.2 h

theorem declared_zip_type {ss : List ADTSort} {x : Id} {u : Ty} : ∀ {ids : List Id} {ts : List Ty},
    declared_types ss ts = true → ctx_type (zip_params ids ts) x = some u → declared_type ss u = true
  | [], _, _, h => by simp [zip_params, ctx_type] at h
  | _ :: _, [], _, h => by simp [zip_params, ctx_type] at h
  | y :: ids, t :: ts, hd, h => by
    simp only [declared_types, Bool.and_eq_true] at hd
    simp only [zip_params, ctx_type] at h
    split at h
    · cases h; exact hd.1
    · exact declared_zip_type hd.2 h

/-- The free variables of a listed lambda have declared types in a context whose types are those
of the listed one with the type parameters replaced by declared types. -/
theorem ctxDecl_listed (hO : O.SoundRest) (hG : GenericBodies P) {σ Δ0 Γ : List (Id × Ty)}
    {ps : List Param} {b : Expr} {tys : List TypeBinding} (hl : (Δ0, ps, b) ∈ progLams P)
    (hC : CtxSubst σ Δ0 Γ) (hag : TyAgree σ tys)
    (hsd : declared_params (pSs P) (env_subst O tys) = true) :
    ∀ x T, ibVarTy Γ x = some T → occurs_free x (.Lambda ps b) = true →
      declared_type (pSs P) (erase T) = true := fun x T hT hx => by
  have h := ctx_subst_free hO hag hC ps b x
  simp only [hx, ↓reduceIte, hT, Option.map_some] at h
  exact declared_zip_type (declared_erase_all _ _ (declared_subst_params
    (fun _ _ h => declared_ctx_type hsd h) _ (progLams_declared hG hl))) h

open Classical in
/-- A closure of a listed lambda, whose listed context gives its free variables the types of `Γ`
up to erasure, in an environment of admitted values of these types, is admissible. -/
theorem admissible_of_listed (hO : O.SoundRest) (hR : DistinctEv O P)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    {σ Γ : List (Id × Ty)} {ps : List Param} {b : Expr} {U : Ty} {tys : List TypeBinding}
    {vs : List Binding} {ctx : List Param}
    (hb : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b = some U)
    (hag : TyAgree σ tys) (hbd : CtxBound Γ vs (.Lambda ps b))
    (hval : CtxVA (.admitted O P) P Γ vs)
    (hmem : mem_lambda ps b ctx (O.lambdas P) = true)
    (hcd : declared_params (pSs P) ctx = true)
    (hsd : declared_params (pSs P) (env_subst O tys) = true)
    (hct : ∀ x, ctx_type (zip_params (param_ids ctx) (erase_all (subst_params (env_subst O tys) ctx))) x =
      if occurs_free x (.Lambda ps b) then (ibVarTy Γ x).map erase else none) :
    admissible O P (O.lambdas P) (.FunctionType
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) (erase U))
      (.ClosureV ps b (.Env tys vs)) = true := by
  obtain ⟨gt0, rfl⟩ : ∃ gt, instL gt = GT := ⟨_, instL_surj GT⟩
  obtain ⟨gt1, hg1, hk⟩ := goodInsts_all (P := P) (Q := fun gt (x : Id) => ∀ T a, ibVarTy Γ x = some T →
      lookup_var vs x = .Ok a → ChecksEv O P gt (erase T) a)
    (fun hA h T a hT ha => (h T a hT ha).mono hA) (Γ.map Prod.fst) fun x _ => by
      by_cases h : ∃ T a, ibVarTy Γ x = some T ∧ lookup_var vs x = .Ok a
      · obtain ⟨T, a, hT, ha⟩ := h
        obtain ⟨gt, hg, hk⟩ := checks_of_tcv hR (hval x T a hT ha) (erase_erase T)
        exact ⟨gt, hg, fun T' a' h h' => by
          rw [hT] at h; rw [ha] at h'; cases h; cases h'; exact hk⟩
      · exact ⟨[], goodInsts_nil, fun T a hT ha => absurd ⟨T, a, hT, ha⟩ h⟩
  obtain ⟨gt, hg, hA0, hA1⟩ := (instances_ok_of_gtOk hGT).merge hg1
  obtain ⟨w, h1, h2⟩ := listed_clo_checks hO hA0 hb hag hbd (fun x T a hT ha => by
    obtain ⟨p, hp, rfl⟩ := ibVarTy_mem hT
    exact (hk _ (List.mem_map_of_mem hp) T a hT ha).mono hA1) hmem hcd hsd hct
  unfold admissible
  refine decide_eq_true ⟨w, gt, ?_⟩
  rw [Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨h1, hg, by simpa only [erase, erase_erase, erase_all_erase_all] using h2⟩

theorem listing_lambdas (P : Program) : Oracle.listing.lambdas P = lamEntries P := rfl

/-- A closure of a lambda of `progLams P`, at a context whose types are those of the listed one with
the type parameters replaced as `σ` says, in an environment of admitted values of these types, with
type bindings of declared types that agree with `σ`, is admitted by `Oracle.listing`. -/
theorem admitted_listing (hG : GenericBodies P)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    {σ Δ0 Γ : List (Id × Ty)} {ps : List Param} {b : Expr} {U : Ty} {tys : List TypeBinding}
    {vs : List Binding} (hl : (Δ0, ps, b) ∈ progLams P) (hC : CtxSubst σ Δ0 Γ)
    (hb : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b = some U)
    (hag : TyAgree σ tys)
    (hd : ∀ x u uenv, TypeBinding.TypeBinding x u uenv ∈ tys →
      declared_type (pSs P) (erase (Intended.resolveT uenv u)) = true)
    (hbd : CtxBound Γ vs (.Lambda ps b)) (hval : CtxVA (.admitted Oracle.listing P) P Γ vs) :
    admitted Oracle.listing P (.FunctionType
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) (erase U))
      (.ClosureV ps b (.Env tys vs)) = true :=
  have hO := Oracle.listing_sound.toSoundRest
  admitted_of_typingWF (Oracle.listing_typingWF P) _ _ _ _
    (admissible_of_listed hO (distinctEv_of_respects Oracle.listing_respects) hGT hb hag hbd hval
      (by rw [listing_lambdas]; exact mem_lamEntries.2 ⟨Δ0, rfl, hl⟩)
      (progLams_declared hG hl) (declared_env_subst hO hd) (ctx_subst_free hO hag hC ps b))

/-- The closures of the lambdas that an expression comes to are admitted by `Oracle.listing`, with
captured variables of declared types, where these lambdas are listed at contexts whose types are
those of the listed ones with the type parameters replaced as `σ` says. -/
theorem lams_admitted (hG : GenericBodies P) {GT : List (Callee × List Ty × List Ty × Ty)}
    (hGT : GTOk P GT) {σ Γ : List (Id × Ty)} {e : Expr}
    (hL : ∀ Δ ps b, LamIn P GT σ Γ e Δ ps b → ∃ Δ0, (Δ0, ps, b) ∈ progLams P ∧ CtxSubst σ Δ0 Δ)
    {Δ : List (Id × Ty)} {ps : List Param} {b : Expr} (hm : LamIn P GT σ Γ e Δ ps b) {U : Ty}
    (hb : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Δ) b = some U)
    {tys : List TypeBinding} {vs : List Binding} (hag : TyAgree σ tys)
    (hd : ∀ x u uenv, TypeBinding.TypeBinding x u uenv ∈ tys →
      declared_type (pSs P) (erase (Intended.resolveT uenv u)) = true)
    (hbd : CtxBound Δ vs (.Lambda ps b)) (hval : CtxVA (.admitted Oracle.listing P) P Δ vs) :
    (∀ x T, ibVarTy Δ x = some T → occurs_free x (.Lambda ps b) = true →
      declared_type (pSs P) (erase T) = true) ∧
    admitted Oracle.listing P (.FunctionType
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) (erase U))
      (.ClosureV ps b (.Env tys vs)) = true :=
  have hO := Oracle.listing_sound.toSoundRest
  let ⟨_, hl, hC⟩ := hL Δ ps b hm
  ⟨ctxDecl_listed hO hG hl hC hag (declared_env_subst hO hd),
    admitted_listing hG hGT hl hC hb hag hd hbd hval⟩

/-- `lams_admitted`, for the body of a function of the program at an instance of `GT`. -/
theorem call_lams_admitted (hG : GenericBodies P) (hcl : closedTC P = true)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    {q : Callee × List Ty × List Ty × Ty} (hq : q ∈ GT) {g : Id} (hg : q.1 = .DefinedFun g)
    {nm : Id} {tparams ids : List Id} {pts : List Ty} {r : Ty} {body : Expr}
    (hl : lookup_fun (progFuns P) g = .Ok (.FunDef nm tparams ids pts r body)) :
    ∀ Δ ps b, LamIn P GT (tparams.zip q.2.1) (ids.zip q.2.2.1) body Δ ps b →
      ∃ Δ0, (Δ0, ps, b) ∈ progLams P ∧ CtxSubst (tparams.zip q.2.1) Δ0 Δ :=
  fun _ _ _ h => lamIn_call hG hcl hGT hq hg hl h

/-- `lams_admitted`, for the body of an interpretation at an instance of `GT`. -/
theorem interp_lams_admitted (hG : GenericBodies P) (hcl : closedTC P = true)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    {q : Callee × List Ty × List Ty × Ty} (hq : q ∈ GT) {f : Id} (hf : q.1 = .UninterpretedFun f)
    {f' : Id} {us : List Ty} {qs : List Id} {pts : List Ty} {r : Ty} {body : Expr}
    (hl : lookup_interpretation (pIs P) f (erase_all q.2.1) =
      .Ok (.Interpretation f' us qs pts r body)) :
    ∀ Δ ps b, LamIn P GT [] (qs.zip q.2.2.1) body Δ ps b →
      ∃ Δ0, (Δ0, ps, b) ∈ progLams P ∧ CtxSubst [] Δ0 Δ :=
  fun _ _ _ h => lamIn_interp hG hcl hGT hq hf hl h

end Inox.Joined
