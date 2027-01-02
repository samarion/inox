/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorExpand
public import Inox.Rules.ModelCheck
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# The `Enables` steps of the calls of a certificate printed from the generator's templates

The intended model check (`intendedCheck`, in `rulesCheck`) asks of each `Enables` step of a target that
means its calls (`isCyc`) that its blockers reach them (`enablesSemBP`, `LoopCut.enablesMeant_iff`).
`enablesSemBP_of_printed` gives that for a certificate whose instances are printed from the generator's
templates through one view each, with the rows as the check reads them: expanded (`PrintedInstance`,
`PrintedExp`, `PrintedThroughViews`), where the conditions and calls of the bodies are kept (`KeptConds`,
`KeptCalls`).
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh Inox.Bridge

namespace Sites

/-- An instance of the template of the body `e₀` of a function, of the equation `e`, printed through the views
`w`, which names the blockers, and `v`, which expands them: the generator's run from `start`, and the steps `sts`
that print its template. -/
structure PrintedInstance where
  o : Ops
  w : SmtTerm → SmtTerm
  v : SmtTerm → SmtTerm
  start : SmtTerm
  call : SmtTerm
  e₀ : SmtTerm
  failing : Bool
  next : Nat
  sts : List Extend.Step
  e : Equation
  lhs : SmtTerm

/-- The generator's run on the body of the instance. -/
abbrev PrintedInstance.run (I : PrintedInstance) : SmtTerm × St :=
  (Gen.rec I.o (genFuel I.e₀) I.start [] I.e₀ none).run ({ next := I.next } : St)

/-- The sites that the generator lists for the body of the instance. -/
abbrev PrintedInstance.sites (I : PrintedInstance) : List (SmtTerm × SmtTerm) :=
  bodySites I.o I.start I.run.1 I.run.2.clauses

/-- The parameters of the equation of the instance, with the arguments of the call `j`. -/
abbrev PrintedInstance.σ (I : PrintedInstance) (j : SmtTerm × SmtTerm) : List (native_String × SmtType × SmtTerm) :=
  bindParams I.e.params (smtArgs j.2)

/-- **The instance is printed from its template through its views**: the generator's hypotheses, the rows of
the template printed through `w` and `v` (`PrintedExp`), `v` a homomorphism that keeps the start, a constant, and
the equation of the body among those of the certificate. -/
structure PrintedInstance.Ok (r : TermSteps) (I : PrintedInstance) : Prop where
  hyp : Hyp I.o
  tame : (NoCall I.o I.e₀ ∧ LetsOk I.o I.e₀) ∨ Tame I.o I.e₀
  printed : PrintedExp I.w I.v (genBody I.o I.start I.call I.e₀ I.failing I.next).1 I.sts
  homo : Homo I.v
  vstart : I.v I.start = I.w I.start
  start : ∃ s T, I.w I.start = .UConst s T
  eq : I.e ∈ (pathsOf r).eqs
  term : __eo_to_smt I.e.term = .eq I.lhs (plainOf I.e₀)

/-- **The certificate is printed from the generator's templates through one view for each instance**: each
instance is (`PrintedInstance.Ok`), and for each `Enables` step of a target that means its calls, each
blocker `b` and each candidate call `q` of the target, the literals under `b` clash or `b` is the image of
the blocker of a site of an instance printed before the step, whose activation is that of a call `j` that the
steps before activate, with the arguments of `j` for the parameters on the conditions, and `q` the site's
call with them. -/
def PrintedThroughViews (r : TermSteps) (Is : List PrintedInstance) : Prop :=
  (∀ I ∈ Is, I.Ok r) ∧
  ∀ pre c bs post, r.fresh = pre ++ Extend.Step.enables c bs :: post → isCyc (semTargets r) c = true →
    ∀ b ∈ bs, ∀ q ∈ startCands r, q.1 = __eo_to_smt c →
      let p := pathsSemP (pathsOf r) (semTargets r) pre
      clashK (p.withNorm (p.under (__eo_to_smt b))) = true ∨
        ∃ I ∈ Is, ∃ g fi, (g, fi) ∈ I.sites ∧ (∀ st ∈ I.sts, st ∈ pre) ∧ __eo_to_smt b = I.w g ∧
          ∃ j ∈ candsOf (startCands r) (semTargets r) pre, j.1 = I.w I.start ∧
            smtHead I.lhs = smtHead j.2 ∧ paramsB I.e.params (smtArgs j.2) = true ∧
            (∀ x, SubIn I.e₀ x → substSmt (I.σ j) (plainOf x) = I.v (plainOf x)) ∧
            (q.2 = substSmt (I.σ j) fi ∨ q.2 = I.w fi)

/-- **The merged sites of the instances are accepted**: for each `Enables` step of a target that means its calls,
each blocker `b`, each candidate call `q` and each site of the instance that the blocker and the call print
(`PrintedThroughViews`), the merged site (`MSite`, what
`bodySites_msite` gives) is a site of the paths (`Site`), or the check of merged calls accepts `q` under the
literals of `b` (`MergedAt`). What is left on the check's side: that the check of merged calls (`reachedMerged`)
follows the merged sites that the generator makes, and that a site through let values (`SiteA`, up to `Repl`) is
one of the paths (`Site`, `SiteA.site` where no let value is replaced). -/
def MergedSiteOk (r : TermSteps) (I : PrintedInstance) : Prop :=
  ∀ pre c bs post, r.fresh = pre ++ Extend.Step.enables c bs :: post → isCyc (semTargets r) c = true →
    ∀ b ∈ bs, ∀ q ∈ startCands r, q.1 = __eo_to_smt c → ∀ g fi, (g, fi) ∈ I.sites →
      (∀ st ∈ I.sts, st ∈ pre) → __eo_to_smt b = I.w g →
      ∀ j ∈ candsOf (startCands r) (semTargets r) pre, j.1 = I.w I.start →
        smtHead I.lhs = smtHead j.2 → paramsB I.e.params (smtArgs j.2) = true →
        (∀ x, SubIn I.e₀ x → substSmt (I.σ j) (plainOf x) = I.v (plainOf x)) →
        (q.2 = substSmt (I.σ j) fi ∨ q.2 = I.w fi) →
      let p := pathsSemP (pathsOf r) (semTargets r) pre
      MSite I.o I.start I.e₀ I.run.2.clauses g fi →
        (q.2 = substSmt (I.σ j) fi ∧ Site I.o I.start I.e₀ I.run.2.clauses.paths g fi) ∨
        MergedAt (condSrcOf r) p (candsOf (startCands r) (semTargets r) pre) (p.withNorm (p.under (__eo_to_smt b))) q.2

/-- `MergedSiteOk` of each instance that is printed (`PrintedInstance.Ok`). -/
def MergedSitesOk (r : TermSteps) (Is : List PrintedInstance) : Prop := ∀ I ∈ Is, I.Ok r → MergedSiteOk r I

/-- **The `Enables` steps of the calls hold of a certificate printed from the generator's templates**, where
the conditions and calls of the bodies of its instances are kept, and their merged sites accepted. -/
theorem enablesSemBP_of_printed {r : TermSteps} {Is : List PrintedInstance} (hp : PrintedThroughViews r Is)
    (hk : ∀ I ∈ Is, KeptConds I.o I.e₀ ∧ KeptCalls I.o I.e₀) (hm : MergedSitesOk r Is)
    (hR : ∀ I ∈ Is, ArgRunHyp I.o)
    (hRp : ∀ I ∈ Is, LetsTame.ReplHyp I.o) (hfr : ∀ I ∈ Is, FreshBelow I.o I.next I.e₀) :
    ∀ pre c bs post, r.fresh = pre ++ Extend.Step.enables c bs :: post → isCyc (semTargets r) c = true →
      enablesSemBP (condSrcOf r) (pathsOf r) (startCands r) (semTargets r) pre c bs = true := by
  intro pre c bs post he hc
  unfold enablesSemBP
  refine enablesSemBQ_of_body_exp _ _ _ _ _ _ c bs fun b hb q hq hqc => ?_
  rcases hp.2 pre c bs post he hc b hb q hq hqc with h | ⟨I, hI, g, fi, hs, hsts, hbg, j, hj, hj1, hh, hpb, hσ, hq2⟩
  · exact .inl h
  have ok := hp.1 I hI
  have hms : MSite I.o I.start I.e₀ I.run.2.clauses g fi :=
    bodySites_msite ok.hyp (hR I hI).choose_spec.choose_spec.1 (hR I hI).choose_spec.choose_spec.2 (hRp I hI)
      (ok.tame.imp id TameAt.relax) I.next (hfr I hI) _ hs
  rcases hm I hI ok pre c bs post he hc b hb q hq hqc g fi hs hsts hbg j hj hj1 hh hpb hσ hq2 hms with
    ⟨hq2, hsite⟩ | hM
  swap
  · exact .inr (.inl hM)
  exact .inr (.inr ⟨I.o, I.w, I.v, I.start, I.call, I.e₀, g, fi, I.failing, I.next, I.sts, j, I.e, I.lhs, ok.hyp,
    hR I hI, hRp I hI, hfr I hI, ok.tame, ok.printed, hsts, hs, fun _ => .inl hsite, ok.homo, ok.vstart, ok.start, hbg, hj, hj1, ok.eq, ok.term, hh, hpb, hσ, hq2,
    (hk I hI).1, (hk I hI).2⟩)

end Sites

end Inox.Rules.Coverage.Gen
