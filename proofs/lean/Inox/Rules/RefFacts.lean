/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Rules.FactRules
import Inox.Rules.RefCall
import Inox.Rules.ForallImp
import Inox.Rules.Kinds

/-!
# Facts of the checks of the results of calls

A function whose result type is refined checks its result (`Inox.Bridge.wrapRefs`), so a call of
it that gives a value satisfies the checks (`eval_check_of_called`). A check that its result
equals a universal quantifier, such as `r == forall x. mem(x, ys) ==> x > 0` of a Boolean
function, makes the call true wherever the quantifier is. The template generator states it of a
quantifier of a certificate at its counterexample `k` (`Step.skolem`): where the instance at `k`
holds, so does the quantifier of the certificate, and so does the call, when the instance at `k`
of the quantifier of the certificate implies that of the check (`forall_imp_inst`). The clause
`(=> ψ c)` of the instance `ψ` and the call `c` has no quantifier, so that the entailment of the
facts reads it (`refFactClauses`).
-/

namespace Inox.Rules

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Bridge
open Inox.Model
open Inox.Semantics

set_option linter.unusedSectionVars false

/-- The functions with the checks of their results: those of the equations, and others. -/
abbrev ResultChecks := List (Sig × List (Id × Expr))

/-- The checks of the results of the functions of the equations. -/
def eqChecks (r : TermSteps) : ResultChecks :=
  (funEqs r).map fun e => (sigOf e, refsOf e)

/-- The terms of the checks `cs` of the result of the call `c` of a function of `S`: each check
that is a proposition of the fragment (`pinfer`) at the arguments of the call and at the call
(`checkAt`). -/
def callChecks (D : List Data) (S : List Sig) (cs : ResultChecks) (c : SmtTerm) : List SmtTerm :=
  cs.flatMap fun (s, ws) =>
    let us := smtArgs c
    if (!s.app && decide (spine (.UConst (nm s.name) (s.toDef D).ty) us = c) &&
        us.all noVarB) = true then
      ws.filterMap fun (y, p) =>
        if (pinfer D S false (resultFirst s y) p && S.all (fun s' => y != s'.name) &&
            paramsB (ptys D (resultFirst s y)) (c :: us) &&
            quantOnly (tr D S (resultFirst s y) p)) = true then
          some (checkAt D S s y us p)
        else none
    else []

/-- A quantifier of one variable `(not (exists s T (not b)))`, as its variable, sort and body. -/
def forallParts : SmtTerm → Option (native_String × SmtType × SmtTerm)
  | .not (.exists s T (.not b)) => some (s, T, b)
  | _ => none

/-- The quantifier `q1` implies `q2`, by their instances at the constant `k` that neither
mentions (`forall_imp_inst`). -/
def forallImpB (k q1 q2 : SmtTerm) : Bool :=
  match k, forallParts q1, forallParts q2 with
  | .UConst kn K, some (s1, T1, b1), some (s2, T2, b2) =>
    decide (K = T1) && decide (T1 = T2) && decide (Unreserved kn) && noBinder b1 && noBinder b2 &&
      !mentions kn K b1 && !mentions kn K b2 &&
      decide (__smtx_typeof (substVar s1 K k b1) = .Bool) &&
      entailedBy [] (flattenTrue (substVar s1 K k b1)) [] (substVar s2 K k b2)
  | _, _, _ => false

/-- The clauses `(=> ψ c)` of the counterexamples `k` of the quantifiers `q` of the steps, with
their instances `ψ`, and the calls `c` whose checks state that they are a quantifier that `q`
implies (`forallImpB`). -/
def cxCallClauses (r : TermSteps) (checks : List (SmtTerm × SmtTerm)) : List SmtTerm :=
  r.fresh.flatMap fun st => match st with
    | .skolem k q ψ => checks.filterMap fun (c, u) => match u with
      | .eq c' Q =>
        if (decide (c' = c) && forallImpB (__eo_to_smt k) (__eo_to_smt q) Q) = true then
          some (.imp (__eo_to_smt ψ) c)
        else none
      | _ => none
    | _ => []

/-- The clauses of the checks of the results of the calls of `t` that the query reaches, and of
the counterexamples that make those calls true (`cxCallClauses`). -/
def refFactClauses (r : TermSteps) (cs : ResultChecks) (t : SmtTerm) : List SmtTerm :=
  let p := pathsI r
  let calls := (callsInTerms [t]).filter fun c => reachedBy p.eqs p.base p.alls (callsI r) [] c
  let checks := calls.flatMap fun c =>
    (callChecks (dataOf r) (sigsR r) cs c).map fun u => (c, u)
  checks.map (·.2) ++ cxCallClauses r checks

/-- The checks of the refinements of its result that a body makes (`wrapRefs`), innermost
first, and the body under them. -/
def splitRefs : Expr → List (Id × Expr) × Expr
  | .Let y a (.Assume p (.Variable y')) =>
    if y = y' ∧ Inox.FMono.propForm p = false then
      ((splitRefs a).1 ++ [(y, p)], (splitRefs a).2)
    else ([], .Let y a (.Assume p (.Variable y')))
  | .Let y a (.PropAssume p (.Variable y')) =>
    if y = y' ∧ Inox.FMono.propForm p = true then
      ((splitRefs a).1 ++ [(y, p)], (splitRefs a).2)
    else ([], .Let y a (.PropAssume p (.Variable y')))
  | e => ([], e)

theorem wrapRefs_append : ∀ (ws vs : List (Id × Expr)) (b : Expr),
    wrapRefs (ws ++ vs) b = wrapRefs vs (wrapRefs ws b)
  | [], _, _ => rfl
  | _ :: ws, vs, _ => wrapRefs_append ws vs _

/-- The split is exact: the checks wrap the body back to the whole. -/
theorem wrapRefs_splitRefs : ∀ e, wrapRefs (splitRefs e).1 (splitRefs e).2 = e := by
  intro e
  induction e using splitRefs.induct with
  | case1 y a p y' h ih =>
    obtain ⟨rfl, hp⟩ := h
    rw [splitRefs, if_pos ⟨rfl, hp⟩]
    simp only [wrapRefs_append, wrapRefs, ih, refCheck, hp]
    rfl
  | case2 y a p y' h =>
    rw [splitRefs, if_neg h]; rfl
  | case3 y a p y' h ih =>
    obtain ⟨rfl, hp⟩ := h
    rw [splitRefs, if_pos ⟨rfl, hp⟩]
    simp only [wrapRefs_append, wrapRefs, ih, refCheck, hp]
    rfl
  | case4 y a p y' h =>
    rw [splitRefs, if_neg h]; rfl
  | case5 e h1 h2 =>
    rw [splitRefs]
    · rfl
    all_goals assumption

section Sound
variable [FunTyping] {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- The checks of the functions are those of their bodies. -/
def ChecksOk (G : Graph) (P : Program) (S : List Sig) (cs : ResultChecks) : Prop :=
  ∀ s ws, (s, ws) ∈ cs → s ∈ S ∧ ∃ body, HasBodyW G P s ws body

theorem eval_callChecks (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) (hpl : ProgPlain D P) (hDc : dataCheck D = true)
    {cs : ResultChecks} (hcs : ChecksOk G P S cs) {M : SmtModel} (hwf : model_wf M)
    (hC : ∀ m, CallsOk G O P D S m M) {c : SmtTerm} (hcalled : Called G O P D S M c) :
    ∀ u ∈ callChecks D S cs c, __smtx_model_eval M u = .Boolean true := by
  intro u hu
  simp only [callChecks, List.mem_flatMap] at hu
  obtain ⟨⟨s, ws⟩, hsw, hu⟩ := hu
  split at hu
  swap
  · simp at hu
  rename_i hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨happ, hsp⟩, hnv⟩ := hc
  obtain ⟨⟨y, p⟩, hyp, hu⟩ := List.mem_filterMap.mp hu
  split at hu
  swap
  · cases hu
  rename_i hck
  cases hu
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hck
  obtain ⟨⟨⟨hpi, hy⟩, hpar⟩, hq⟩ := hck
  obtain ⟨hs, body, hbody⟩ := hcs s ws hsw
  have hp := pinfer_sound (dataOk_of_check hDc) (foData_of_check hDc) S false _ p hpi
  have hpar' : paramsB (ptys D (resultFirst s y))
      (spine (.UConst (nm s.name) (s.toDef D).ty) (smtArgs c) :: smtArgs c) = true := by
    rw [hsp]; exact hpar
  have hcalled' : Called G O P D S M (spine (.UConst (nm s.name) (s.toDef D).ty) (smtArgs c)) := by
    rw [hsp]; exact hcalled
  exact eval_check_of_called hO hty hS hP hpl hs happ (fun s' hs' h => hy s' hs' h) hbody hyp hp
    hwf hC hpar' hnv hq hcalled'

theorem forallParts_eq {q : SmtTerm} {s : native_String} {T : SmtType} {b : SmtTerm}
    (h : forallParts q = some (s, T, b)) : q = .not (.exists s T (.not b)) := by
  unfold forallParts at h
  split at h <;> simp_all

/-- A quantifier that `forallImpB` says implies another one does. -/
theorem forallImpB_sound (hty : LogosTyping) {k q1 q2 : SmtTerm} (h : forallImpB k q1 q2 = true)
    {M : SmtModel} (hwf : model_wf M) (hq : __smtx_model_eval M q1 = .Boolean true) :
    __smtx_model_eval M q2 = .Boolean true := by
  cases h1 : forallParts q1 with
  | none => cases k <;> simp [forallImpB, h1] at h
  | some a1 =>
  obtain ⟨s1, T1, b1⟩ := a1
  cases h2 : forallParts q2 with
  | none => cases k <;> simp [forallImpB, h1, h2] at h
  | some a2 =>
  obtain ⟨s2, T2, b2⟩ := a2
  cases k <;> try (simp [forallImpB, h1, h2] at h; done)
  rename_i kn K
  simp only [forallImpB, h1, h2] at h
  rw [forallParts_eq h1] at hq
  rw [forallParts_eq h2]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hK, hT⟩, hkn⟩, hb1⟩, hb2⟩, hm1⟩, hm2⟩, hty1⟩, hent⟩ := h
  subst hK hT
  exact forall_imp_inst hty hkn hb1 hb2 hm1 hm2 hty1
    (fun M' hwf' h1 => entailedBy_sound hty (eqs := []) (fun _ h => absurd h List.not_mem_nil) hwf'
      (eval_flattenTrue _ h1) (fun _ h => absurd h List.not_mem_nil) hent) hwf hq

theorem exists_bool_not_exists (M : SmtModel) (x : native_String) (T : SmtType) (b : SmtTerm) :
    ∃ bq, __smtx_model_eval M (.not (.exists x T (.not b))) = .Boolean bq := by
  classical
  show ∃ bq, __smtx_model_eval_not (if _ : (∃ w : SmtValue, __smtx_typeof_value w = T ∧
      __smtx_value_canonical M.usortDom w = true ∧
      __smtx_model_eval (native_model_push M x T w) (.not b) = .Boolean true)
    then SmtValue.Boolean true else SmtValue.Boolean false) = _
  split <;> exact ⟨_, rfl⟩

/-- The clauses of `refFactClauses` hold in the models of the steps where the calls agree: a call
that the query reaches gives a value, so its checks hold, and the counterexample of a quantifier
that implies the quantifier of a check makes the call true where its instance holds. -/
theorem eval_refFactClauses (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    (hty : LogosTyping) {r : TermSteps} (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) P) (hpl : ProgPlain (dataOf r) P)
    (hDc : dataCheck (dataOf r) = true) {cs : ResultChecks} (hcs : ChecksOk G P (sigsR r) cs)
    {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy (dataOf r) Γ env) {M : SmtModel}
    (hM : Ctx G O P (dataOf r) (sigsR r) Γ env (pathsI r) M)
    (hJ : Inv G O P (dataOf r) (sigsR r) M (callsI r))
    (hcl : ∀ st ∈ r.fresh, ∀ cl ∈ st.clauses, __smtx_model_eval M (__eo_to_smt cl) = .Boolean true)
    (t : SmtTerm) : ∀ u ∈ refFactClauses r cs t, __smtx_model_eval M u = .Boolean true := by
  have hK : KSound M [] := fun _ h => absurd h List.not_mem_nil
  -- the checks of the calls that the query reaches hold
  have hchecks : ∀ c u, (c, u) ∈ ((callsInTerms [t]).filter fun c =>
        reachedBy (pathsI r).eqs (pathsI r).base (pathsI r).alls (callsI r) [] c).flatMap
        (fun c => (callChecks (dataOf r) (sigsR r) cs c).map fun u => (c, u)) →
      __smtx_model_eval M u = .Boolean true := by
    intro c u h
    obtain ⟨c', hc', hu⟩ := List.mem_flatMap.mp h
    obtain ⟨u', hu', he⟩ := List.mem_map.mp hu
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hr := (List.mem_filter.mp hc').2
    exact eval_callChecks hO hty hS hP hpl hDc hcs hM.wf hM.calls
      (called_of_reachedBy hO hTW hty hS hP hE hM hJ hK hr) _ hu'
  intro u hu
  simp only [refFactClauses, List.mem_append, List.mem_map] at hu
  rcases hu with ⟨⟨c, u'⟩, hm, rfl⟩ | hu
  · exact hchecks c u' hm
  simp only [cxCallClauses, List.mem_flatMap] at hu
  obtain ⟨st, hst, hu⟩ := hu
  cases st <;> simp only [List.not_mem_nil] at hu
  rename_i k q ψ
  obtain ⟨⟨c, u'⟩, hm, hu⟩ := List.mem_filterMap.mp hu
  have hu'v := hchecks c u' hm
  cases u' <;> simp only [reduceCtorEq] at hu
  rename_i c' Q
  split at hu
  swap
  · cases hu
  rename_i hc
  cases hu
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨rfl, himp⟩ := hc
  have hsk := hcl _ hst (mkImp ψ q) (by simp [Step.clauses])
  rw [eo_to_smt_mkImp] at hsk
  -- the quantifier of the check is a Boolean, and so is the call, its value
  have hQb : ∃ bq, __smtx_model_eval M Q = .Boolean bq := by
    unfold forallImpB at himp
    split at himp
    · rename_i h2
      rw [forallParts_eq h2]
      exact exists_bool_not_exists M _ _ _
    · cases himp
  obtain ⟨bq, hbq⟩ := hQb
  have hcQ : __smtx_model_eval M c' = __smtx_model_eval M Q :=
    eval_eq_true_eq hu'v (by rw [hbq]; intro r h; cases h)
  -- where the instance holds, so does the quantifier of the step, the check's, and the call
  have hψq : __smtx_model_eval M (__eo_to_smt ψ) = .Boolean true →
      __smtx_model_eval M c' = .Boolean true := by
    intro hψ
    have hq : __smtx_model_eval M (__eo_to_smt q) = .Boolean true := by
      simp only [__smtx_model_eval, __smtx_model_eval_imp, hψ] at hsk
      revert hsk
      cases __smtx_model_eval M (__eo_to_smt q) <;>
        simp [__smtx_model_eval_or, __smtx_model_eval_not, native_or, native_not]
    rw [hcQ]
    exact forallImpB_sound hty himp hM.wf hq
  simp only [__smtx_model_eval, __smtx_model_eval_imp] at hsk ⊢
  cases hb : __smtx_model_eval M (__eo_to_smt ψ) with
  | Boolean b =>
    cases b
    · rw [hcQ, hbq]
      simp [__smtx_model_eval_or, __smtx_model_eval_not, native_or, native_not]
    · rw [hψq hb]
      simp [__smtx_model_eval_or, __smtx_model_eval_not, native_or, native_not]
  | _ => rw [hb] at hsk; simp [__smtx_model_eval_or, __smtx_model_eval_not] at hsk

end Sound

end Inox.Rules
