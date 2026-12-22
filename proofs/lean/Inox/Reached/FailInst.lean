/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.FailTerm
import Inox.InstArgs

/-!
# Where an instance of a quantifier has no value

A universal quantifier that is true skips the instances whose evaluation gets stuck. The template
of a quantifier says so: the instance holds, or the literal of its failure does. `failInst` is the
failure of the body of a quantifier of any number of parameters at the terms of an instance, and
`forall_fail_at` says that the body holds there or its failure term does.
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Model
open Inox.Semantics

variable [FunTyping] [FunCodes]

/-- The body of the quantifier `p` with the terms `us` for its parameters, and the failure term
(`failT`) of the body there, where `B` gives the bodies of the functions that the body calls. -/
def failInst (D : List Data) (S : List Sig) (B : List (Sig × Expr)) (Γ : List (Id × Ty))
    (p : Expr) (us : List SmtTerm) : Option (SmtTerm × SmtTerm) :=
  match p with
  | .Forall qs b =>
    let ps := paramPairs qs
    (failT D S (failK D S B (B.length + 1)) (fun _ _ => none) (ps ++ Γ) b).bind fun ft =>
      if (noBinder ft && paramsB (ptys D ps) us) = true then
        some (substSmt (bindParams (ptys D ps) us) (tr D S (ps ++ Γ) b),
          substSmt (bindParams (ptys D ps) us) ft)
      else none
  | _ => none

/-- The terms of the instance `ψ` of the quantifier `Q`. -/
def instTermsOf (Q ψ : Term) : Option (List SmtTerm) :=
  (Inox.Instantiate.instArgs Q ψ).map fun ts => (Inox.Instantiate.eoList ts).map __eo_to_smt

section Spec
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

omit [FunTyping] [FunCodes] in
theorem bindValues_triples : ∀ (ks : List (native_String × SmtType)) (ws : List SmtValue),
    bindValues ks ws = triples ks ws
  | [], _ => rfl
  | _ :: _, [] => rfl
  | (s, T) :: ks, w :: ws => by
    have ih := bindValues_triples ks ws
    simp only [bindValues, List.zipWith_cons_cons, triples] at ih ⊢
    rw [ih]

omit [FunTyping] [FunCodes] in
theorem typedAll_of_typed {M : SmtModel} : ∀ {ks : List (native_String × SmtType)}
    {ws : List SmtValue}, List.Forall₂ (Typed M) ks ws → TypedAll M ks ws
  | [], [], _ => trivial
  | _ :: _, _ :: _, .cons h hs => ⟨h, typedAll_of_typed hs⟩

/-- The variables of `ps ++ Γ` agree with the model where the constants of the parameters `ps`
have the values of `us`. -/
theorem varsOk_params {Γ ps : List (Id × Ty)} (hn : (ps.map Prod.fst).Nodup)
    {tys : List TypeBinding} {vars bs : List Binding} {M : SmtModel}
    (hV : VarsOk D Γ (.Env tys vars) M) {us : List Value}
    (hus : List.Forall₂ (fun u p => HasV D u p.2) us ps)
    (hb : bind_all (ps.map Prod.fst) us = .Ok bs) :
    VarsOk D (ps ++ Γ) (.Env tys (append_env bs vars))
      (setConsts M (bindValues (ptys D ps) (us.map (trV D)))) := by
  intro y U hy v hv
  simp only [env_vars] at hv
  simp only [__smtx_model_eval]
  rw [bindValues_triples, lookup_setConsts]
  rcases bound_cases hus y with ⟨T, u, h1, _, h3⟩ | ⟨h1, h2⟩
  · rw [lookup_append_some h1] at hy
    cases hy
    rw [lookup_bind_found vars hb h3] at hv
    cases hv
    rw [bindingOf_bounds_found hn h3]
  · rw [lookup_append_none h1] at hy
    rw [lookup_bind_not vars hb h2] at hv
    rw [bindingOf_bounds_none _ (fun h => h2 (by
      obtain ⟨p, hp, he⟩ := List.mem_map.mp h
      exact List.mem_map.mpr ⟨p, hp, nm_inj he⟩))]
    have := hV y U hy v hv
    simpa only [__smtx_model_eval] using this

set_option linter.internalConstructors false in
/-- **The instances of a true quantifier, one by one.** At terms of the sorts of its parameters,
the body of a quantifier that is true holds, or the failure term of the body does. -/
theorem forall_fail_at (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) (hpl : ProgPlain D P) {B : List (Sig × Expr)}
    (hBs : ∀ q ∈ B, q.1 ∈ S ∧ HasBody G P q.1 q.2 ∧ HasTy D S q.1.params q.2 q.1.ret)
    {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) (hBd : EnvBd Γ env)
    {M : SmtModel} (hw : model_wf M) (hc : ∀ m, CallsOk G O P D S m M) (hV : VarsOk D Γ env M)
    {ps : List (Id × Ty)} {b : Expr} (hB : ∀ p ∈ ps, QBinder D S p.1 p.2)
    (hn : (ps.map Prod.fst).Nodup) (hR : ∀ p ∈ ps, smtNoReal (trT D p.2) = true)
    (hb : HasTy D S (ps ++ Γ) b .BooleanType)
    (hp : asmC G O P env (ps.map fun p => .Param p.1 p.2) b = some true)
    {us : List SmtTerm} {φ f : SmtTerm}
    (hf : failInst D S B Γ (.Forall (ps.map fun p => .Param p.1 p.2) b) us = some (φ, f)) :
    __smtx_model_eval M φ = .Boolean true ∨ __smtx_model_eval M f = .Boolean true := by
  have hPD : ProgData D P := hP.data
  simp only [failInst, paramPairs_map, Option.bind_eq_some_iff] at hf
  obtain ⟨ft, hft, hf⟩ := hf
  split at hf
  swap
  · cases hf
  next hc' =>
  cases hf
  simp only [Bool.and_eq_true] at hc'
  obtain ⟨hσ, hts⟩ := params_of_paramsB hty hw hc'.2
  obtain ⟨vs, hvs, hvt⟩ := values_of_typedAll hS.data M hB hR (typedAll_of_typed hts)
  have hvt1 := hvt.imp fun _ _ h => h.1
  obtain ⟨bs, hbs⟩ := bind_all_ok (ids := ps.map Prod.fst) (vs := vs)
    (by simp [forall₂_length hvt])
  cases env with
  | Env tys vars =>
  have hEb := envTy_bounds hE hvt1 hbs
  have hBb := envBd_bounds hBd hvt1 hbs
  have hVb := varsOk_params hn hV hvt1 hbs
  obtain ⟨hwf', hcalls, -⟩ := bound_model' (G := G) (O := O) (P := P) hS
    (s := { name := "", params := ps, ret := .BooleanType })
    (fun p hp s' hs' => (hB p hp).fresh s' hs') hw (List.forall₂_map_right_iff.mpr hvt1)
  have hcM := fun m => hcalls m (hc m)
  have heval : ∀ t, noBinder t = true → __smtx_model_eval M (substSmt (bindParams (ptys D ps) us) t) =
      __smtx_model_eval (setConsts M (bindValues (ptys D ps) (vs.map (trV D)))) t := fun t ht => by
    rw [eval_subst hσ M t ht, bindingValues_bindParams, hvs]
  rw [heval _ (noBinder_tr hb), heval _ hc'.1]
  rcases Inox.FLocal.asmC_inv hO hp with ⟨e, -⟩ | ⟨-, h3⟩
  · cases e
  by_cases hst : ∃ m, feval G O P m (.Env tys (append_env bs vars)) b = .Stuck
  · right
    obtain ⟨m, hst⟩ := hst
    obtain ⟨bb, hbb, hbf⟩ := failT_spec hO hty hS hP (failK_spec hO hty hS hP hBs (B.length + 1))
      hb hEb (fun x T hx => hBb x T hx) hwf' hcM hVb appSpec_none hft
    rw [hbb]
    cases bb
    · obtain ⟨n, v, hn⟩ := hbf.mp rfl
      have h1 := (Inox.FMono.feval_mono_all hO (le_max_left n m) b _).ok hn
      have h2 := (Inox.FMono.feval_mono_all hO (le_max_right n m) b _).stuck hst
      rw [h1] at h2
      cases h2
    · rfl
  · left
    obtain ⟨m, hi⟩ := h3 vs (fun _ => (pht_bounds hO hS.data hPD hpl hB vs _).2 hvt)
      fun _ _ ⟨m', hm'⟩ => by
        simp only [finstanceA, params_map_ids, hbs] at hm'
        exact hst ⟨m', hm'⟩
    have ih := ev hO hty hS hPD (call_ty' hO hty hS hP m) hb
    replace hi := Inox.FMono.ftinstance_bool hi
      (by simp only [finstanceA, params_map_ids, hbs]; exact bool_of_ev ih hEb)
    simp only [finstanceA, params_map_ids, hbs] at hi
    obtain ⟨_, hM⟩ := ih _ _ hEb hi
    rw [hM _ hwf' (hcM m) hVb]
    rfl

end Spec

end Inox.Bridge
