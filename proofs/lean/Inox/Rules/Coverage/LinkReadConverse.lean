/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.LinkComplete
public import Inox.Rules.Coverage.QueryRead
public import Inox.Rules.Coverage.Converse
import all Inox.Certify.Check
import all Inox.Semantics

@[expose] public section

/-!
# Part 5 converse integration: link completeness and query reading into `certify_accepts`

Combines `Inox.Rules.Coverage.LinkComplete` and `Inox.Rules.Coverage.QueryRead` with
`Inox.Certify.linkedAt_accepts` and `Inox.Certify.certify_accepts`:

- `query_read_qArms`: connects `lowerC` and `lamSub` directly to `qArms`.
- `linkedCheck_accepts`: assembles the six conjuncts of `linkedCheck`
  (`sourceCheck`, `predsCheckP`, `linkCheck`, `typedCheck`, `fnTCheck`, `perLinkOk`).
- `linkedCheck_accepts_of_linked`: discharges `typedCheck`, `fnTCheck`, and `perLinkOk` via
  `typedCheck_of_linked`, `fnTCheck_of_linked`, and `perLinkOk_of_linked`.
- `linkedCheck_accepts_off`: specialization when classes do not go by results (`perLinkOk_off`).
- `linkedAt_accepts_of_part5`: feeds Part 5 converse premises (plus `funTysOk` and `rulesCheck`)
  directly into `Inox.Certify.linkedAt_accepts`.
- `certify_accepts_of_part5`: feeds Parts 1–5 converse premises directly into
  `Inox.Certify.certify_accepts`, including `Link.choose` via `link_choose_links`.
-/

namespace Inox.Rules.Coverage

open Eo SmtEval Smtm Inox.Model Inox.Semantics Inox.Fresh Inox.Bridge Inox.Joined Inox.Certify

/-- When a query expression `q'` agrees up to lambda renaming (`lamSub L`) with the lowering
`lowerC` of the input constraints, `qArms` accepts `q'`. -/
theorem query_read_qArms [ByResults] {R : InputRead} {r : TermSteps} {L : Link}
    {M : List (Id × List Ty × Id)} {q' c' : Expr} (hM : M = lowM R r L)
    (hl : Inox.Lowered.lowerC (L.sig R) L.lamCode M (lowerRf R L M q') (lowerRc R L M q')
      (Link.binders (R.final.headD (.BooleanLiteral true)) q') (boolExpr R.funs)
      (fun qs Γ => wctxK (L.witDK R) Γ (L.wits R) L.ω qs) 1000 (L.ctx R) (typings R) (lowerInputs R) =
        some c')
    (hq : lamSub L q' = c') :
    qArms R r L q' = true := by
  subst hM
  exact qArms_of_lowerOk (lowerOk_of_lowered hl hq)

/-- All six Part 5 checks together establish `linkedCheck R r L = true`. -/
theorem linkedCheck_accepts [ByResults] {R : InputRead} {r : TermSteps} {L : Link}
    (hs : sourceCheck r = true)
    (hp : predsCheckP (linkQuants R r L) r = true)
    (hl : linkCheck R r L = true)
    (ht : typedCheck R r L = true)
    (hf : fnTCheck R r L = true)
    (hper : perLinkOk R L = true) :
    linkedCheck R r L = true := by
  simp [linkedCheck, hs, hp, hl, ht, hf, hper]

/-- Part 5 converse assembling `typedCheck_of_linked`, `fnTCheck_of_linked`, and
`perLinkOk_of_linked`. -/
theorem linkedCheck_accepts_of_linked [ByResults] {R : InputRead} {r : TermSteps} {L : Link}
    (hs : sourceCheck r = true)
    (hp : predsCheckP (linkQuants R r L) r = true)
    (hl : linkCheck R r L = true)
    (ht : TypedLinked R r L)
    (hf : FnTLinked R r L)
    (hon : ByResults.on = true → PerLinkTyped R L)
    (hoff : ByResults.on = false → L.qt = false)
    (hfull : FullsLinked R L) :
    linkedCheck R r L = true :=
  linkedCheck_accepts hs hp hl (typedCheck_of_linked ht) (fnTCheck_of_linked hf)
    (perLinkOk_of_linked hon hoff hfull)

/-- Part 5 converse when classes do not go by results and no type has all its integers as codes
(`perLinkOk_off`). -/
theorem linkedCheck_accepts_off {R : InputRead} {r : TermSteps} {L : Link} (Ls : List Ty)
    (hs : sourceCheck r = true)
    (hp : predsCheckP (linkQuants R r L) r = true)
    (hl : @linkCheck ⟨false, [], Ls⟩ R r L = true)
    (ht : TypedLinked R r L)
    (hf : @FnTLinked ⟨false, [], Ls⟩ R r L)
    (hqt : L.qt = false)
    (hjf : ∀ T ∈ L.qf, L.jfTy T = true)
    (hqf : ∀ T ∈ L.jf, L.qfTy T = true) :
    @linkedCheck ⟨false, [], Ls⟩ R r L = true :=
  @linkedCheck_accepts ⟨false, [], Ls⟩ R r L hs hp hl (typedCheck_of_linked ht)
    (@fnTCheck_of_linked ⟨false, [], Ls⟩ R r L hf) (perLinkOk_off Ls hqt hjf hqf)

/-- Part 5 converse structured by the obligations of `QueryRead` (`sourceCheck_of_prints`,
`predsCheckP_of_prints_all`) and `LinkComplete` (`linkCheck_of_base`). -/
theorem linkedCheck_of_read_and_link [FunTyping] [FunCodes] [ByResults]
    {R : InputRead} {r : TermSteps} {L : Link}
    (hs : sourceCheck r = true)
    (hR : ReadsBack r.tuples (appIds r) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
    (heq : ∀ e ∈ r.equations, (sigOf e).prop = true → quantsB (linkQuants R r L) (bodyOf e) = true)
    (hq : ∀ s ∈ r.query,
      (∃ e, PrintsQ r.tuples (appIds r) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) s e) ∨
      ∃ e, PrintsP r.tuples (appIds r) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (linkQuants R r L) s e)
    (hb : ∀ t ∈ r.base, BaseClauseOk r (linkQuants R r L) t)
    (hquots : L.quots = none) (hgi : giOk R r L = true)
    (hlems : lemsCheck R r { L with ur := [] } = true)
    (hlink : linkCheckAt R r { L with ur := [] } = true)
    (ht : TypedLinked R r L)
    (hf : FnTLinked R r L)
    (hon : ByResults.on = true → PerLinkTyped R L)
    (hoff : ByResults.on = false → L.qt = false)
    (hfull : FullsLinked R L) :
    linkedCheck R r L = true :=
  linkedCheck_accepts_of_linked hs
    (predsCheckP_of_prints_all rfl rfl rfl rfl rfl hR heq hq hb)
    (linkCheck_of_base hquots hgi hlems hlink)
    ht hf hon hoff hfull

/-- Feeds Part 5 converse premises directly into `Inox.Certify.linkedAt_accepts`. -/
theorem linkedAt_accepts_of_part5 [ByResults] {n : Nat} {r r' : TermSteps} {R : InputRead} {L0 : Link}
    {tys : InputRead → List (Id × Ty)} {late : List Expr} {lets : List (Id × Expr)}
    (hfun : (linkedStart n r R L0 tys late lets).1.funTysOk = true)
    (hs1 : sourceCheck (markSafe (linkedStart n r R L0 tys late lets).1 r
      (linkedStart n r R L0 tys late lets).2) = true)
    (hp1 : predsCheckP (linkQuants (linkedStart n r R L0 tys late lets).1
      (markSafe (linkedStart n r R L0 tys late lets).1 r (linkedStart n r R L0 tys late lets).2)
      (linkedStart n r R L0 tys late lets).2)
      (markSafe (linkedStart n r R L0 tys late lets).1 r (linkedStart n r R L0 tys late lets).2) = true)
    (hl1 : linkCheck (linkedStart n r R L0 tys late lets).1
      (markSafe (linkedStart n r R L0 tys late lets).1 r (linkedStart n r R L0 tys late lets).2)
      (linkedStart n r R L0 tys late lets).2 = true)
    (ht1 : TypedLinked (linkedStart n r R L0 tys late lets).1
      (markSafe (linkedStart n r R L0 tys late lets).1 r (linkedStart n r R L0 tys late lets).2)
      (linkedStart n r R L0 tys late lets).2)
    (hf1 : FnTLinked (linkedStart n r R L0 tys late lets).1
      (markSafe (linkedStart n r R L0 tys late lets).1 r (linkedStart n r R L0 tys late lets).2)
      (linkedStart n r R L0 tys late lets).2)
    (hon : ByResults.on = true →
      PerLinkTyped (linkedStart n r R L0 tys late lets).1 (linkedStart n r R L0 tys late lets).2)
    (hoff : ByResults.on = false → (linkedStart n r R L0 tys late lets).2.qt = false)
    (hfull : FullsLinked (linkedStart n r R L0 tys late lets).1 (linkedStart n r R L0 tys late lets).2)
    (hr : r' ∈ choicesOf (linkedStart n r R L0 tys late lets).1 r (linkedStart n r R L0 tys late lets).2)
    (hrules : rulesCheck (linkedStart n r R L0 tys late lets).1 r' (linkedStart n r R L0 tys late lets).2 = true)
    (hs2 : sourceCheck r' = true)
    (hp2 : predsCheckP (linkQuants (linkedStart n r R L0 tys late lets).1 r'
      (linkedStart n r R L0 tys late lets).2) r' = true)
    (hl2 : linkCheck (linkedStart n r R L0 tys late lets).1 r'
      (linkedStart n r R L0 tys late lets).2 = true)
    (ht2 : TypedLinked (linkedStart n r R L0 tys late lets).1 r' (linkedStart n r R L0 tys late lets).2)
    (hf2 : FnTLinked (linkedStart n r R L0 tys late lets).1 r' (linkedStart n r R L0 tys late lets).2) :
    (linkedAt n r R L0 tys late lets).isSome = true :=
  linkedAt_accepts hfun
    (linkedCheck_accepts_of_linked hs1 hp1 hl1 ht1 hf1 hon hoff hfull)
    hr hrules
    (linkedCheck_accepts_of_linked hs2 hp2 hl2 ht2 hf2 hon hoff hfull)

/-- Feeds Parts 1–5 converse premises directly into `Inox.Certify.certify_accepts`. -/
theorem certify_accepts_of_part5 {certificate c : Logos.Sexp} (hc : c ∈ certificatesOf certificate)
    {checked : Checked} (ha : accept c = .ok checked)
    {R0 : InputRead} {sigsAt : SigsAt} {plain : List (Expr × List Simplified.Step)}
    (hi : readInputKinds c = .ok (R0, sigsAt, plain))
    {tups : List SmtEval.native_String} {hs : FnHints} (hh : (tups, hs) ∈ hintsOf c checked)
    {r : TermSteps} (hr : termSteps checked tups hs = .ok r) (htr : trustOk r = true) :
    letI : ByResults := ⟨false, fullsOf false c, loosesOf false c⟩
    ∀ R ∈ (withTermLets (opReadings c (inputReadings R0 sigsAt plain))).map atLooses,
      genericB R = true →
      let W := whyStart c checked (usedSteps checked r) R []
        (some (Thunk.mk fun _ => Link.choose c checked R (usedSteps checked r)))
      let S := linkedStart R.vars.length W.1 W.2.1 W.2.2.1 (solverVarTys c checked) W.2.2.2
      ∀ r' ∈ choicesOf S.1 W.1 S.2,
        S.1.funTysOk = true →
        linkedCheck S.1 (markSafe S.1 W.1 S.2) S.2 = true →
        rulesCheck S.1 r' S.2 = true →
        linkedCheck S.1 r' S.2 = true →
        certify certificate = true := by
  intro R hR hg W S r' hr' hfun hl1 hrules hl2
  let : ByResults := ⟨false, fullsOf false c, loosesOf false c⟩
  exact certify_accepts hc ha hi hh hr htr R hR hg
    (linkedAt_accepts hfun hl1 hr' hrules hl2)

end Inox.Rules.Coverage
