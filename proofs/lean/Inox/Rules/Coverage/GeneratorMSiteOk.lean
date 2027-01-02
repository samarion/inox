/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorEnables
public import Inox.Rules.Coverage.GeneratorPicks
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
# The check accepts the calls at merged sites: the sites that aren't merged

`MergedSiteOk` asks, of each call of a printed instance at a merged site (`MSite`), that it is the call at a site
of the paths (`Site`) or that the check of merged calls accepts it (`MergedAt`). This file does the sites of the
generator's paths (`MSite.site`), whose candidate is the site's call at the parameters or through the naming view
(`site_w_eq`); the merged ones (`MSite.pick`, `MSite.merge`) are L4 and L5 of the plan.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh Inox.Bridge

namespace Sites

/-- **Placeholder, to replace**: the sites of the paths up to the replacement of lets (`SiteA`) are sites
(`Site`). `SiteA.site_of_kept` gives it from `AsmFree`, `KeptConds` and `KeptCalls`, but `KeptConds` doesn't yet hold
of bodies with a call below a true condition (`not_keptConds`), so this stays a premise until the origins of
conditions are fixed. -/
def SiteAIsSite (I : PrintedInstance) : Prop :=
  ∀ g fi, SiteA I.o I.start I.e₀ I.run.2.clauses.paths g fi → Site I.o I.start I.e₀ I.run.2.clauses.paths g fi

/-- **The conclusion of `MergedSiteOk` at a site of the paths**: where the literals of the blocker clash the check
of merged calls accepts the call (`MergedAt`), and else a candidate through the naming view is the site's call at
the parameters (`site_w_eq`). -/
theorem mergedSite_of_site {r : TermSteps} {I : PrintedInstance} (ok : I.Ok r) {pre : List Extend.Step}
    (hsts : ∀ st ∈ I.sts, st ∈ pre) (hkept : KeptConds I.o I.e₀) (hcalls : KeptCalls I.o I.e₀)
    (hwv : ∀ L s, Within L true I.e₀ s → I.w (plainOf s) = I.v (plainOf s))
    {b : Eo.Term} {q j : SmtTerm × SmtTerm} {g fi : SmtTerm} (hbg : __eo_to_smt b = I.w g)
    (hj : j ∈ candsOf (startCands r) (semTargets r) pre) (hj1 : j.1 = I.w I.start)
    (hh : smtHead I.lhs = smtHead j.2) (hpb : paramsB I.e.params (smtArgs j.2) = true)
    (hσ : ∀ x, SubIn I.e₀ x → substSmt (I.σ j) (plainOf x) = I.v (plainOf x))
    (hq : q.2 = substSmt (I.σ j) fi ∨ q.2 = I.w fi)
    (hs : Site I.o I.start I.e₀ I.run.2.clauses.paths g fi) :
    let p := pathsSemP (pathsOf r) (semTargets r) pre
    (∀ K', (∀ l ∈ p.withNorm (p.under (__eo_to_smt b)), l ∈ K') → clashK K' = false →
      reachedBy p.eqs p.base p.alls ((candsOf (startCands r) (semTargets r) pre) ++
        (candsOf (startCands r) (semTargets r) pre).map fun j => (j.1, p.normCall j.2)) K' q.2 = true) ∨
      MergedAt (condSrcOf r) p (candsOf (startCands r) (semTargets r) pre) (p.withNorm (p.under (__eo_to_smt b)))
        q.2 := by
  intro p
  by_cases hcl : clashK (p.withNorm (p.under (__eo_to_smt b))) = true
  · refine .inr ?_
    unfold MergedAt
    simp only [reachedInCases, hcl, Bool.true_or]
  have hcl : clashK (p.withNorm (p.under (I.w g))) = false := by rw [← hbg]; simpa using hcl
  have hrow := fun b' g' c' t' hr =>
    defs_of_printedExp ok.printed hsts b' g' c' t' (by rw [genBody_paths]; exact hr)
  have hexp := fun b' g' c' t' hr => ok.printed.exp (b', g', c', t') (by rw [genBody_paths]; exact hr)
  have hq2 : q.2 = substSmt (I.σ j) fi := by
    rcases hq with hq | hq
    · exact hq
    rw [hq]
    exact site_w_eq ok.hyp p ok.homo ok.vstart ok.start hcl hrow hexp hkept hcalls hwv hσ hs
  refine .inl fun K' hK hcl' => ?_
  rw [hbg] at hK
  exact reachedBy_of_site_ext ok.hyp p ok.homo ok.vstart ok.start hK hcl' (List.mem_append_left _ hj) hj1 ok.eq
    ok.term hh hpb hσ hq2 hrow hexp hkept hcalls hs

end Sites

end Inox.Rules.Coverage.Gen
