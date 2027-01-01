/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Foralls
public import Inox.Lowered.AcceptsConjuncts
import all Inox.Semantics

@[expose] public section

/-!
# The link accepts the conjunct that the constraints are lowered to

The converse of part 5 of [What a certificate passes](../../doc/accepted-checks.md): where the query
of a certificate has the conjunct that the constraints of its input are lowered to, the link accepts
it, and `Link.choose` is the first link that it tries where that one links.

- `Link.choose_of_first`: where the first link of `Link.choose` (`Link.chooseAs … false`) passes
  `linkCheck`, it is the one that `Link.choose` gives.
- `lowerOk_of_lowered`, `qArms_of_lowerOk`: an expression of the query that is what the constraints are
  lowered to (`lowerC`), up to the names of lambdas (`lamSub`), passes `lowerOk` and so `qArms`.
- `qArms_of_typed`: where the first constraint is a typed Boolean, a quantifier of a well-formed
  proposition, or a conjunction of these (`HCP`), and the typings and the other constraints are typed
  Booleans (`WT`), all under the signature of the link, there is a fuel from which on `lowerC` gives a
  conjunct (`lowerC_accepts`). Where that fuel is at most the 1000 of the checks (`gapFuel`) and the
  query has that conjunct (`hq`, what is needed of Inox's encoder), `qArms` accepts it.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered

/-- **`Link.choose` is its first link where that links**: the certificate's lowering witness, read as
`Link.chooseAs … false`, is the link of the checks where it passes `linkCheck`. -/
theorem Link.choose_of_first [ByResults] {certificate : Logos.Sexp} {checked : Checked}
    {R : InputRead} {r : TermSteps} {own : List (Id × Id)}
    (h : linkCheck R r (Link.chooseAs certificate checked R r false own) = true) :
    Link.choose certificate checked R r own = Link.chooseAs certificate checked R r false own := by
  unfold Link.choose
  simp only [h, Bool.or_true, ite_true]
  split <;> simp_all

/-- An expression of the query that is what the constraints of the input are lowered to (`lowerC`),
up to the names of the lambdas that the link names (`lamSub`), passes `lowerOk`. -/
theorem lowerOk_of_lowered {R : InputRead} {L : Link} {M : List (Id × List Ty × Id)} {q' c' : Expr}
    (h : Inox.Lowered.lowerC (L.sig R) L.lamCode M (lowerRf R L M q') (lowerRc R L M q')
      (Link.binders (R.final.headD (.BooleanLiteral true)) q') (boolExpr R.funs)
      (fun qs Γ => wctxK (L.witDK R) Γ (L.wits R) L.ω qs) 1000 (L.ctx R) (typings R) (lowerInputs R) =
        some c')
    (hq : lamSub L q' = c') : lowerOk R L M q' = true := by
  unfold lowerOk
  rw [h, ← hq]
  exact Inox.exprBeq_refl _

/-- `qArms` accepts what `lowerOk` accepts with the pairs of sorts that the link lowers (`lowM`). -/
theorem qArms_of_lowerOk [ByResults] {R : InputRead} {r : TermSteps} {L : Link} {q' : Expr}
    (h : lowerOk R L (lowM R r L) q' = true) : qArms R r L q' = true := by
  unfold qArms
  simp [h]

/-- **The link accepts the conjunct of typed constraints.** Let the first constraint `c` of the input
be of `HCP`, with the names of the parameters of its quantifiers read off the query (`Link.binders`),
and the typings and the other constraints that the query assumes be typed Booleans, under the signature
of the link and the types `Δ` of the variables, which the link lowers at their kinds (`hΓ`). Then there
is a fuel `N` from which on `lowerC` gives a conjunct; where `N` is at most the fuel of the checks
(`gapFuel`) and the expression `q'` of the query is that conjunct up to the names of lambdas (`hq`,
what is needed of Inox), `qArms` accepts `q'`. -/
theorem qArms_of_typed [ByResults] {R : InputRead} {r : TermSteps} {L : Link} {q' c : Expr}
    {cs : List Expr} {Q : Id → Prop} {Δ : Id → Option Ty}
    (hin : lowerInputs R = c :: cs)
    (hc : HCP (L.sig R) L.lamCode (Link.binders (R.final.headD (.BooleanLiteral true)) q')
      (boolExpr R.funs) Q Δ [] c)
    (hg : ∀ p ∈ typings R ++ cs, WT (L.sig R) L.lamCode Δ p .BooleanType)
    (hΓ : CtxAt (L.sig R) Δ (L.ctx R)) (hf : FreshOut Q [] (L.ctx R)) :
    ∃ N, N ≤ 1000 →
      (∀ c', Inox.Lowered.lowerC (L.sig R) L.lamCode (lowM R r L) (lowerRf R L (lowM R r L) q')
        (lowerRc R L (lowM R r L) q') (Link.binders (R.final.headD (.BooleanLiteral true)) q')
        (boolExpr R.funs) (fun qs Γ => wctxK (L.witDK R) Γ (L.wits R) L.ω qs) 1000 (L.ctx R)
        (typings R) (lowerInputs R) = some c' → lamSub L q' = c') →
      qArms R r L q' = true := by
  obtain ⟨N, hN⟩ := lowerC_accepts (M := lowM R r L) (rf := lowerRf R L (lowM R r L) q')
    (rc := lowerRc R L (lowM R r L) q') (wx := fun qs Γ => wctxK (L.witDK R) Γ (L.wits R) L.ω qs) hc hg
  refine ⟨N, fun gapFuel hq => ?_⟩
  obtain ⟨c', hc'⟩ := hN (L.ctx R) hΓ hf 1000 gapFuel
  rw [← hin] at hc'
  exact qArms_of_lowerOk (lowerOk_of_lowered hc' (hq c' hc'))

end Inox.Joined
