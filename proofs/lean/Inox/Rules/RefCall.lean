/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Rules.FailOk
import Inox.Reached.Fields

/-!
# A predicate of a call and its result, where the call gives a value

The clauses that say something of the result of a call, such as the typing by truth of a call of
a Boolean function whose result type is refined (`(=> b (=> (f xs) p))`), state a predicate `p` of
the parameters of the function and of its result `y`, at the arguments of the call and at the call
itself. `eval_ref_of_called` says that such a clause holds in the models where the calls agree,
wherever the call gives a value (`Called`) and the predicate holds, in the semantics, of the values
of the arguments and of the call. It is stated for every function and every predicate of the
fragment, whatever the types of the parameters and of the result: where the fact that the
predicate holds comes from (an assumption that the body of the function goes through, or a typing
of the program) is up to the rule that uses it.
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Model
open Inox.Semantics

variable [FunCodes]



theorem forall₂_append_one {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {m : List β} {a : α} {b : β}, List.Forall₂ R l m → R a b →
      List.Forall₂ R (l ++ [a]) (m ++ [b])
  | [], [], _, _, .nil, h => .cons h .nil
  | _ :: _, _ :: _, _, _, .cons h hs, hab => .cons h (forall₂_append_one hs hab)

/-- The parameters of `s` followed by its result, named `y`. -/
def withResult (s : Sig) (y : Id) : List (Id × Ty) := s.params ++ [(y, s.ret)]

/-- The term of a predicate of the parameters of `s` and of its result `y` (`withResult`), at the
arguments `us` of a call of `s` and at that call. -/
def refAt (D : List Data) (S : List Sig) (s : Sig) (y : Id) (us : List SmtTerm) (p : Expr) :
    SmtTerm :=
  substSmt (bindParams (ptys D (withResult s y)) (us ++ [spine (.UConst (nm s.name) (s.toDef D).ty) us]))
    (tr D S (withResult s y) p)

/-- A predicate of the parameters of a function and of its result holds of a call where the call
gives a value and the predicate holds, in the semantics, of the values of its arguments and of its
result. -/
theorem eval_ref_of_called {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {s : Sig} (hs : s ∈ S) (happ : s.app = false) {y : Id} (hy : ∀ s' ∈ S, y ≠ s'.name)
    {p : Expr} (hp : HasTy D S (withResult s y) p .BooleanType)
    (href : ∀ n vs v bs, List.Forall₂ (HasV D) vs (s.params.map Prod.snd) →
      fcall G O P n s.name [] [] vs = .Ok v →
      bind_all ((withResult s y).map Prod.fst) (vs ++ [v]) = .Ok bs →
      ∃ m, feval G O P m (Env.Env (bind_types [] [] []) bs) p = .Ok (.BoolV true))
    {M : SmtModel} (hwf : model_wf M) (hC : ∀ m, CallsOk G O P D S m M)
    {us : List SmtTerm}
    (hpar : paramsB (ptys D (withResult s y))
      (us ++ [spine (.UConst (nm s.name) (s.toDef D).ty) us]) = true)
    (hnb : noBinder (tr D S (withResult s y) p) = true)
    (hcalled : Called G O P D S M (spine (.UConst (nm s.name) (s.toDef D).ty) us)) :
    __smtx_model_eval M (refAt D S s y us p) = .Boolean true := by
  obtain ⟨s', hs', us', vs, hc, hus, hvs, n, v, hres⟩ := hcalled
  have hhead := congrArg smtHead hc
  simp only [smtHead_spine] at hhead
  have hn : nm s.name = nm s'.name := by
    simp only [smtHead] at hhead
    injection hhead
  have hss : s = s' := sig_eq_of_name hS.nodup hs hs' (nm_inj hn)
  subst hss
  have hargs : us = us' := by
    have := congrArg smtArgs hc
    rw [smtArgs_spine, smtArgs_spine] at this
    simpa [smtArgs] using this
  subst hargs
  rcases hres with ⟨hprop, hres⟩ | ⟨happ', -⟩
  swap
  · rw [happ'] at happ
    cases happ
  -- the call's value, of the result type, is the value of the call's term
  have hvT : HasV D v s.ret := (call_ty' hO hty hS hP n).1 s hs hprop [] vs v hvs hres
  have hcv : __smtx_model_eval M (spine (.UConst (nm s.name) (s.toDef D).ty) us) = trV D v := by
    rw [eval_spine M _ us rfl, hus]
    exact (hC n).1 s hs hprop [] vs v hvs hres
  -- the parameters and the result, as the parameters of a signature
  let s₁ : Sig := { s with params := withResult s y }
  have hfr : ∀ q ∈ s₁.params, ∀ s'' ∈ S, q.1 ≠ s''.name := by
    intro q hq s'' hs''
    rcases List.mem_append.mp hq with hq | hq
    · exact hS.fresh s hs q hq s'' hs''
    · simp only [List.mem_singleton] at hq
      subst hq
      exact hy s'' hs''
  have hvs₁ : List.Forall₂ (HasV D) (vs ++ [v]) (s₁.params.map Prod.snd) := by
    simp only [s₁, withResult, List.map_append, List.map_cons, List.map_nil]
    exact forall₂_append_one hvs hvT
  obtain ⟨hwf', hcallsT, hVgen⟩ := bound_model' (G := G) (O := O) (P := P) hS hfr hwf hvs₁
  obtain ⟨bs, hbs⟩ := bind_all_ok (ids := s₁.params.map Prod.fst) (vs := vs ++ [v])
    (by simpa using hvs₁.length_eq.symm)
  have hE : EnvTy D s₁.params (Env.Env (bind_types [] [] []) bs) := by
    intro x T hx w hw
    obtain ⟨u, hu, huT⟩ := bind_lookup s₁.params (vs ++ [v]) bs hbs hvs₁ x T hx
    rw [lookup_var_det hw hu]
    exact huT
  obtain ⟨m, hm⟩ := href n vs v bs hvs hres hbs
  have hev := (ev hO hty hS hP.data (call_ty' hO hty hS hP m) hp _ _ hE hm).2 _ hwf'
    (hcallsT m (hC m)) (hVgen bs hbs)
  obtain ⟨hσ, -⟩ := params_of_paramsB hty hwf hpar
  have hvals : (us ++ [spine (.UConst (nm s.name) (s.toDef D).ty) us]).map (__smtx_model_eval M) =
      (vs ++ [v]).map (trV D) := by
    simp only [List.map_append, List.map_cons, List.map_nil, hus, hcv]
  simp only [refAt]
  rw [eval_subst hσ M _ hnb, bindingValues_bindParams, hvals]
  exact hev

end Inox.Bridge
