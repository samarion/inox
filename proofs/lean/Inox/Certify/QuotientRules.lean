/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Certify.Rules

/-!
# The rules theorem on a solution of the query

`no_solutionQ_rules`: the query has no solution whose graph defines none of its functions with
equations, where the intended model of the steps exists and each fact is covered in it or follows
from the facts before it (`queryRulesCheck`). Unlike `no_input_solution_rules`, it asks nothing of
how the query comes from an input, so that it applies to any link of inputs that gives such
solutions: that of the inputs with quotients (`Inox.Joined.quot_model`).
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge Inox.Joined
  Logos

/-- The calls that have values where their guards hold, by the steps of `r` alone. -/
def queryVals (r : TermSteps) : List (SmtTerm × SmtTerm) :=
  let J := Inox.Rules.callsI r
  J ++ Inox.Rules.stepCalls r (fun _ => true) J

/-- What the tag checks know of the query without its input. -/
def queryTe (R : InputRead) (r : TermSteps) (L : Link) : TagEnv :=
  { plain := (L.refinements R).isEmpty, vals := queryVals r,
    call := Inox.Rules.failCall r (dataOf r) (sigsR r) }

/-- No lambdas. -/
def noLams : Inox.Rules.LamTab := ⟨[], [], fun _ _ => false⟩

/-- Whether the steps of `r` are those of the certificate (`closedCheck`), about symbols that the
query doesn't have (`apart`), the intended model of these steps exists, its counterexamples are ones
(`cxAllsCheck`), no typing symbols guard its quantifiers, and each fact is covered in that model
(`coveredITExt`) or follows from the facts before it (`coverAll`), where the symbols that the query
doesn't constrain are false (`silentX`) and the clauses `X` hold. -/
def queryRulesCheck (R : InputRead) (r : TermSteps) (L : Link) (X : List SmtTerm) : Bool :=
  Inox.Rules.closedCheck r && Inox.Rules.intendedCheck r &&
    apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r &&
    cxAllsCheck r && r.guards.isEmpty &&
    coverAll r true (X ++ silentX r)
      (coveredITExt r (L.refinements R) L.fnT.isEmpty X noLams · (queryTe R r L))

/-- `queryRulesCheck`, reading the certificate once rather than once for each fact. -/
def queryRulesCheckOnce (R : InputRead) (r : TermSteps) (L : Link) (X : List SmtTerm) : Bool :=
  Inox.Rules.closedCheck r && Inox.Rules.intendedCheck r &&
    apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r &&
    cxAllsCheck r && r.guards.isEmpty &&
    let Rf := L.refinements R
    let typed := L.fnT.isEmpty
    let c := Inox.Rules.coverITX r Rf typed X
    let fo := noFunSigsCheck (dataOf r) (sigsR r)
    let rc := Inox.Rules.ruleCtx r X
    let ids := eqIdsOf r
    let te := queryTe R r L
    let Jl := Inox.Rules.lamCalls r (Inox.Rules.pathsI r) (dataOf r) (sigsR r) noLams.run te.vals
    coverAll r true (X ++ silentX r) fun t => coveredITExtWith c rc fo ids r Rf typed noLams Jl t te

@[csimp] theorem queryRulesCheck_eq_once : @queryRulesCheck = @queryRulesCheckOnce := by
  funext R r L X
  simp only [queryRulesCheck, queryRulesCheckOnce, coveredITExtWith_eq]

/-- The query of `r` has no solution under a graph that answers none of the functions of its
equations, where the values are typed in its program, `queryRulesCheck` accepts its steps, and the
clauses `X` that it reads hold in the intended models. -/
theorem no_solutionQ_rules {O : Oracle} (sound : LogosSound) (hO : O.Sound) (hty : LogosTyping)
    {certificate : Logos.Sexp} {checked : Checked}
    {r : TermSteps} (hAccept : accept certificate = .ok checked)
    (hassums : ∃ cmds, parseProof checked.proof = .ok (r.assums, cmds))
    (htrust : r.TrustedHold) (hsrc : sourceCheck r = true) {R : InputRead} (L : Link)
    (hplain : plainCheck r = true) {X : List SmtTerm}
    (hrules : queryRulesCheck R r L X = true)
    [Inox.Bridge.FunTyping] (hTQ : O.TypingWF (linkProgram R r L)) {G : Graph} {vs' : List Value}
    (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (linkProgram R r L) (dataOf r) (sigsR r) (freeSigs r))
    (hT : List.Forall₂ (fun v T => O.has_type (linkProgram R r L) (Env.Env [] []) v T = true) vs'
      ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd))
    (hX : ∀ {bs : List Binding}, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r)
        r.query).map Prod.fst) vs' = .Ok bs →
      ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M →
        Satisfies M (extend r.base r.fresh) →
        ∀ c ∈ X, __smtx_model_eval M c = SmtValue.Boolean true) :
    ¬ SolutionQ G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (queryOf r.tuples (appIds r) r.query) vs' := by
  intro hS
  simp only [queryRulesCheck, Bool.and_eq_true, List.isEmpty_iff] at hrules
  obtain ⟨⟨⟨⟨⟨hcheck, hin⟩, hapart⟩, hcxA⟩, hgs⟩, hall⟩ := hrules
  have hnd : (Inox.Rules.targetsOf r.fresh).Nodup := by
    have h := hin
    simp only [Inox.Rules.intendedCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  refine with_solutionQ_model hO hty hsrc L hplain hG hU
    (fun env s _ h => by simp [hgs] at h) hS
    fun {bs} hbs hS_sig hP hEnv hbase hE hEB halls hqs M hA hsat => ?_
  have htot := fun x A hx => Inox.Bridge.bind_lookup_val _ _ _ hbs x A hx
  have hAdt : Inox.AdtTypings.AdtOk O (linkProgram R r L)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) :=
    Inox.AdtTypings.adtOk_of_forall₂
      (hT.imp fun _ _ h => hTQ.true_detC _ (by simp [Question.IsExt]) h) hbs
  have hcx := cxOk_of_alls hO hty hTQ hS_sig hP hEnv halls hcxA
  have hC : Inox.Rules.RulesCtx G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r
      (L.refinements R) :=
    { sound, hO, hTW := ⟨_, hTQ⟩, hty, hS := hS_sig, hP, hEnv
      hAccept := ⟨certificate, checked, hAccept, hassums⟩
      hcheck, htrust, hapart, hin, hDr := rfl, hSr := rfl, hbase, hE, hEB, halls, hcx, hΓr := rfl
      hpw := ⟨_, _, _, rfl⟩, hqs }
  have hBt : ∀ M, Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M →
      Satisfies M (extend r.base r.fresh) →
      (queryTe R r L).Holds G O (linkProgram R r L) (dataOf r) (sigsR r) M := by
    intro M hM hsat
    have hctx := Inox.Rules.ctx_intended hty hM hnd (fun _ h => h) hsat hbase hE halls
    exact ⟨fun _ _ h => (by cases h), fun _ _ _ _ _ _ _ _ h => (by cases h),
      Inox.Rules.inv_stepCalls hO hTQ hty hS_sig hP hEnv hctx
        (Inox.Rules.inv_callsI hO hTQ hty hS_sig hP hEnv rfl rfl hEB hM hctx) _⟩
  let K : SmtModel → Prop := Inox.Rules.Silent (Inox.Rules.silents (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r)
  have hfacts : FactsHoldExcept (fun M => Inox.Rules.Intended G O (linkProgram R r L) (dataOf r)
      (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M ∧
        K M)
      (Inox.Rules.coveredITX r (L.refinements R) L.fnT.isEmpty X)
      (extend r.base r.fresh) r.facts := by
    have hfacts' := coverAll_sound (cx := true) hty
      (Good := fun M => Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M ∧ K M)
      (fun _ M hM hsat => hcx M hM.1 hsat.1 fun a ha => hsat.2 a (base_subset_extend _ _ ha))
      (fun M hM hsat c hc => (List.mem_append.mp hc).elim (hX hbs M hM.1 hsat c)
        (Inox.Rules.silentClauses_hold hty hsat.1 hM.2 c)) hall
    have := Inox.Justified.factsHoldExcept_weaken
      (cov1 := Inox.Rules.coveredITX r (L.refinements R) L.fnT.isEmpty X)
      (cov2 := (coveredITExt r (L.refinements R) L.fnT.isEmpty X noLams · (queryTe R r L)))
      (base := extend r.base r.fresh) (L := r.facts)
      (Good := fun M => Inox.Rules.Intended G O (linkProgram R r L) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r M ∧ K M)
      (fun t ht => by
        rcases holds_coveredITExt hO hty hTQ hS_sig hP hEnv hnd hbase hE hEB halls
          (fun _ x A _ hx => htot x A hx) (fun _ => hAdt) hqs htot hin hC
          (T := noLams) (fun _ _ _ => ⟨fun _ h => (by cases h), fun _ h => (by cases h),
            fun _ h => (by cases h)⟩)
          (K := K) (fun M hM _ => hX hbs M hM) (te := queryTe R r L) (fun h => h)
          (fun _ _ h => by cases h) (Inox.Rules.failCall_spec hC) hBt ht with hcov | hhold
        · exact .inl hcov
        · exact .inr fun assums hsub M hM hsat => hhold assums hsub M hM hsat)
      [] r.facts rfl (by rw [List.append_nil]; exact hfacts')
    simpa using this
  obtain ⟨M', hA', hsat', hQ⟩ :=
    Inox.Rules.exists_silent hA hsat fun p hp => (List.mem_filter.mp hp).2
  exact Inox.Rules.no_agreeing_model_of_rulesITK_nf sound hO hTQ hty hS_sig hP hEnv
    hAccept hassums hcheck htrust hapart hin rfl rfl hbase hE hEB halls hcx rfl rfl hqs
    (fun _ => rfl) (fun _ x A _ hx => htot x A hx)
    (fun _ => Inox.AdtTypings.adtOkNF_of_adtOk hAdt) (K := K)
    (fun st hst s T hc M v h => Inox.Rules.silent_keeps st hst s T hc M v h)
    (fun M hM _ => hX hbs M hM) hfacts M' hA' hQ hsat'

end Inox.Certify
