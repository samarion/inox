/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.CallClauses
public import Inox.Joined.QuotClasses
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The graph of a link answers own values

`graphOwn_link`: the graph of the query of a link (`linkGraph`) gives own values (`GraphOwn`), where
`ownAnswersB` holds of the quotients `qs` of the query: each function of the query is a class function
of `qs`, or has results without quotient part, or is one that the graph doesn't answer. So the calls of
the functions of the query that return a value of a quotient have the clauses of `callX`.
-/

namespace Inox.Certify
open Inox.Semantics Inox.Bridge Inox.Lowered Inox.Joined

/-- The graph of the link doesn't answer the function `g` of the query (`linkGraph_none`). -/
def noAnswerB (R : InputRead) (L : Link) (g : Id) : Bool :=
  (match L.quots with
    | some Q => !Q.ans.contains g && !Q.abs.any (·.2.2 == g)
    | none => false) &&
  ((L.sig R).apps g).isNone && ((L.sig R).lams g).isNone && !L.cs.any (·.1 == g)

/-- Each function of the query is a class function of the quotients `qs`, or has results without quotient
part, or isn't answered by the graph of the link. The quotients are of different constructors, and all
their constructions have a class. -/
def ownAnswersB (R : InputRead) (r : TermSteps) (L : Link) (qs : List ClassSig) : Bool :=
  qs.all (·.full) && decide (qs.map (·.c)).Nodup &&
  (sigsR r).all fun s => s.prop || (if qs.any (·.g == s.name) then
      qs.all fun q => q.g != s.name || tyBeq s.ret (.ADTType q.d []) &&
        tyBeq (.TupleType (s.params.map Prod.snd)) (.TupleType [.ADTType q.d []])
    else qFree (dataOf r) qs s.ret || noAnswerB R L s.name)

variable [FunTyping] [ByResults] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {Q : Quots} {es : List Id}
  {F : Value → Prop}

omit [FunTyping] [ByResults] in
theorem eq_of_nodup_map {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup →
    ∀ a ∈ l, ∀ b ∈ l, f b = f a → b = a
  | [], _, _, h, _, _, _ => by cases h
  | x :: l, hn, a, ha, b, hb, e => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
    rcases List.mem_cons.mp ha with h | h <;> rcases List.mem_cons.mp hb with h' | h'
    · rw [h, h']
    · exact absurd (h ▸ e) (hn.1 b h')
    · exact absurd (h' ▸ e.symm) (hn.1 a h)
    · exact eq_of_nodup_map hn.2 a h b h' e

omit [FunTyping] [ByResults] in
/-- The quotients that `ownAnswersB` accepts are of different constructors. -/
theorem ownAnswersB_coh {qs : List ClassSig} (h : ownAnswersB R r L qs = true) :
    ∀ q ∈ qs, ∀ q' ∈ qs, q'.c = q.c → q' = q := by
  simp only [ownAnswersB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact eq_of_nodup_map h.1.2

/-- Where `noAnswerB` holds, the graph of the link doesn't answer the function. -/
theorem linkGraph_none (hQ : L.quots = some Q) {g : Id} (h : noAnswerB R L g = true) :
    linkGraph (cmpSorts R.program) O R r L Q es F g = none := by
  unfold noAnswerB at h
  rw [hQ] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩ := h
  refine (ansGraph_none h2.1).trans ((quotGraph_none fun e he h => ?_).trans
    ((appsBy_none h3).trans ((lamsBy_none h4).trans ((Inox.Lowered.constsBy_none fun c hc h => ?_).trans rfl))))
  · exact absurd (List.any_eq_false.mp h2.2 e he) (by simp [h])
  · exact absurd (List.any_eq_false.mp h5 c hc) (by simp [h])

/-- **The graph of the query answers own values.** -/
theorem graphOwn_link (hO : O.Sound) (hty : Inox.Extend.LogosTyping)
    (H : QuotBase (cmpSorts R.program) O R r L Q es F) (hQ : L.quots = some Q)
    (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy (linkGraph (cmpSorts R.program) O R r L Q es F) O (dataOf r) (sigsR r) (linkProgram R r L))
    {qs : List ClassSig} (hqs : ∀ q ∈ qs, q ∈ quotClasses R r L Q es)
    (hok : ∀ q ∈ qs, ClassOk (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) q)
    (h : ownAnswersB R r L qs = true) :
    GraphOwn (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) qs := by
  simp only [ownAnswersB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hfull, hnd⟩, hsig⟩ := h
  have hcoh := eq_of_nodup_map hnd
  constructor
  · intro s hs hp g hg vs v hvs _ hv
    have hc := (hsig s hs)
    simp only [hp, Bool.false_eq_true, false_or, Bool.or_eq_true] at hc
    have h1 : ¬(1 : Int) ≤ 0 := by decide
    have hcall : ∀ tenv, fcall (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) 1 s.name []
        tenv vs = .Ok v := fun tenv => by rw [fcall_graph hg h1]; exact hv
    split at hc
    · next hcls =>
      obtain ⟨q, hq, hqg⟩ := List.any_eq_true.mp hcls
      have hqg : q.g = s.name := by simpa using hqg
      have hc := List.all_eq_true.mp hc q hq
      simp only [hqg, bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at hc
      have hret := tyBeq_eq _ _ hc.1
      have hps := tyBeq_eq _ _ hc.2
      simp only [Ty.TupleType.injEq] at hps
      have hgT : GraphTy (linkGraph (cmpSorts R.program) O R r L Q es F) (dataOf r) s := by
        rcases hP.np hs hp with ⟨-, ⟨ws, body, hbody, -⟩ | h | hfl⟩ | ha
        · exact absurd (hg.symm.trans hbody.1) (by simp)
        · exact h
        · exact absurd (hcall []) (hfl.no_call _ _ _ _)
        · exact absurd (hcall []) (ha.no_call _ _ _ _)
      rw [hps] at hvs
      obtain ⟨u, rfl, hu⟩ : ∃ u, vs = [u] ∧ HasV (dataOf r) u (.ADTType q.d []) := by
        cases hvs with
        | cons hu h => cases h; exact ⟨_, rfl, hu⟩
      obtain ⟨h2, h3⟩ := classOf_answer (hok q hq) (hfull q hq) hqg.symm hg hgT hps hret hu hv
      exact own_of_classOf hq (hcoh q hq) (hok q hq) h3 h2
    · rcases Bool.or_eq_true_iff.mp hc with hc | hc
      · exact own_of_qFree hc ((call_ty' hO hty hS hP 1).1 s hs hp [] vs v hvs (hcall _))
      · rw [linkGraph_none hQ hc] at hg
        cases hg
  · intro s hs hcls
    obtain ⟨q, hq, hqg⟩ := List.any_eq_true.mp hcls
    have hqg : q.g = s.name := by simpa using hqg
    obtain ⟨W, -, e, he⟩ := quotClasses_mem (hqs q hq)
    obtain ⟨c, θ, s', k, f, kr, -, h1, -, -, -, -, -, h6, -⟩ := classAt_spec he
    rw [← hqg, linkGraph_abs H.base h6 h1]
    simp

/-- The clauses of the calls of `J` whose results are of the quotients `qs`, where the graph of the link and
the bodies of the functions of the query give own values. -/
def callLinkX (R : InputRead) (r : TermSteps) (L : Link) (qs : List ClassSig) :
    List (Smtm.SmtTerm × Smtm.SmtTerm) → List Smtm.SmtTerm :=
  if ownAnswersB R r L qs && ownProgB (dataOf r) (sigsR r) qs 10000 (linkProgram R r L) then
    callX r qs
  else fun _ => []

end Inox.Certify
