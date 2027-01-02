/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorEnables
public import Inox.Rules.Coverage.GeneratorTypes

@[expose] public section

/-!
# The instances of the templates of quantifiers, printed through views

What `PrintedInstance` is for the template of a function's body, `QuantInstance` is for that of a quantifier
(`genQuantTyped`): one of its instances in a certificate, at the values that the instance gives its variables
(the open conjunct's body `e₀` has them in place), printed through the views `w` and `v`. Its instance is placed:
its quantifier is an entry of the `quants` of a printed template, a function's body or another quantifier's
(`QuantInstance.Placed`), which is where the reach of the body's place says the quantifier is reached.

`PrintedThroughViewsQ` is `PrintedThroughViews` with the sites of these instances next to those of the functions:
a blocker of an `Enables` step of a target may be the image of the guard of a site of a quantifier's instance,
whose start is the blocker of its matcher or of its counterexample, so that no call activates it.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh Inox.Bridge

namespace Sites

/-- An instance of the template of a quantifier whose open conjunct is `e₀` at the instance's values, of the values
`vars` in their types, with the domain that the type generator `g` unrolls (`quantDomain`), printed through the
views `w`, which names the blockers, and `v`, which expands them, by the steps `sts`. -/
structure QuantInstance where
  t : TOps
  g : TGen
  w : SmtTerm → SmtTerm
  v : SmtTerm → SmtTerm
  start : SmtTerm
  e₀ : SmtTerm
  vars : List (SmtTerm × Typ)
  inst : Option SmtTerm
  failing : Bool
  next : Nat
  sts : List Extend.Step

/-- The generator's operations of the instance. -/
abbrev QuantInstance.o (Q : QuantInstance) : Ops := Q.t.ops

/-- The clauses of the template of the instance. -/
abbrev QuantInstance.clauses (Q : QuantInstance) : Clauses :=
  (genQuantTyped Q.t Q.g Q.start Q.e₀ Q.vars Q.inst Q.failing Q.next).1

/-- The sites of the template of the instance: those of its guarded clauses and of its paths. The result of the
template is a guarded clause (the `forall` row), so there is no result part (`bodySites` at `true`). -/
abbrev QuantInstance.sites (Q : QuantInstance) : List (SmtTerm × SmtTerm) :=
  bodySites Q.o Q.start (.Boolean true) Q.clauses

/-- The body of the quantifier `fa` at the values `xs` of its variables: that of `asForall`, with the values in
place of the variables, without its domain where it leads with one (`(=> d P)` is `P`). -/
def instBody (fa : SmtTerm) (xs : List SmtTerm) : Option (SmtTerm × SmtTerm) := do
  let (vs, b) ← asForall fa
  if vs.length != xs.length then none
  let b := (vs.zip xs).foldl (fun b ((x, T), k) => substVar x T k b) b
  pure (match b with
    | .imp d p => (d, p)
    | p => (.Boolean true, p))

/-- **The instance is of a quantifier of the template `c`**, printed through `w`: an entry `(g, pol, inst, fa)` of
its `quants` whose literal is the instance's through `w` (where the instance has one, it is that of the entry), and
whose body at the instance's values is `e₀`, with or without its domain. -/
def QuantInstance.Placed (Q : QuantInstance) (w : SmtTerm → SmtTerm) (c : Clauses) : Prop :=
  ∃ gp pol i fa, (gp, pol, i, fa) ∈ c.quants ∧ (Q.inst = none ↔ i = none) ∧ (∀ l, i = some l → Q.inst = some (w l)) ∧
    ∃ xs d p, instBody (w fa) xs = some (d, p) ∧ xs = Q.vars.map (·.1) ∧ (Q.e₀ = p ∨ Q.e₀ = .imp d p)

/-- The meanings of the template are the certificate's only definitions of their symbols (`PrintedInstance.MeansOk`),
for the clauses `c`. -/
structure MeansOkOn (r : TermSteps) (w v : SmtTerm → SmtTerm) (c : Clauses) : Prop where
  only : ∀ x ∈ mergedMeanings c, ∀ d ∈ doneDefs r.fresh, d.1 = w x.1 → d.2 = v x.2
  sort : ∀ x ∈ mergedMeanings c, valueSortB (v x.2) = true
  head : ∀ x ∈ mergedMeanings c, plainHead (v x.2) = true
  name : ∀ x ∈ mergedMeanings c, ∃ s T, w x.1 = .UConst s T ∧ Unreserved s

/-- **The instance is printed from its template through its views**, as `PrintedInstance.Ok`: the generator's
hypotheses, the premise of the sites of a quantifier's template on its body (its calls are at sites: `NoCall`, or
`TameS` at `false` and `Deep`), the rows printed through `w` and `v`, `v` a homomorphism that keeps the start, a
constant, the meanings, and the two views agreeing on the subterms of the body. -/
structure QuantInstance.Ok (r : TermSteps) (Q : QuantInstance) : Prop where
  hyp : Hyp Q.o
  tame : (NoCall Q.o Q.e₀ ∧ LetsOk Q.o Q.e₀) ∨ (TameS Q.o false Q.e₀ ∧ Deep Q.e₀)
  printed : PrintedExp Q.w Q.v Q.clauses Q.sts
  homo : Homo Q.v
  vstart : Q.v Q.start = Q.w Q.start
  start : ∃ s T, Q.w Q.start = .UConst s T
  means : MeansOkOn r Q.w Q.v Q.clauses
  wv : ∀ x, SubIn Q.e₀ x → Q.w (plainOf x) = Q.v (plainOf x)

/-- The instance is placed among the printed instances `Is` of functions and `Qs` of quantifiers: its quantifier is
an entry of the template of one of them, through that one's view. -/
def QuantInstance.PlacedIn (Is : List PrintedInstance) (Qs : List QuantInstance) (Q : QuantInstance) : Prop :=
  (∃ I ∈ Is, Q.Placed I.w (genBody I.o I.start I.call I.e₀ I.failing I.next I.fuel).1) ∨
    ∃ Q' ∈ Qs, Q.Placed Q'.w Q'.clauses

/-- **The certificate is printed from the generator's templates through one view for each instance**, those of
functions (`PrintedThroughViews`) and of quantifiers: each instance is (`Ok`), each quantifier's instance is placed,
and for each `Enables` step of a target that means its calls, each blocker `b` and each candidate call `q` of the
target, the literals under `b` clash, or `b` is the image of the blocker of a site of an instance of a function,
as in `PrintedThroughViews`, or of a quantifier's instance printed before the step, with `q` the site's call. -/
def PrintedThroughViewsQ (r : TermSteps) (Is : List PrintedInstance) (Qs : List QuantInstance) : Prop :=
  (∀ I ∈ Is, I.Ok r) ∧ (∀ Q ∈ Qs, Q.Ok r ∧ Q.PlacedIn Is Qs) ∧
  ∀ pre c bs post, r.fresh = pre ++ Extend.Step.enables c bs :: post → isCyc (semTargets r) c = true →
    ∀ b ∈ bs, ∀ q ∈ startCands r, q.1 = __eo_to_smt c →
      let p := pathsSemP (pathsOf r) (semTargets r) pre
      clashK (p.withNorm (p.under (__eo_to_smt b))) = true ∨
        (∃ I ∈ Is, ∃ g fi, (g, fi) ∈ I.sites ∧ (∀ st ∈ I.sts, st ∈ pre) ∧ __eo_to_smt b = I.w g ∧
          ∃ j ∈ candsOf (startCands r) (semTargets r) pre, j.1 = I.w I.start ∧
            smtHead I.lhs = smtHead j.2 ∧ paramsB I.e.params (smtArgs j.2) = true ∧
            (∀ x, SubIn I.e₀ x → substSmt (I.σ j) (plainOf x) = I.v (plainOf x)) ∧
            (q.2 = substSmt (I.σ j) fi ∨ q.2 = I.w fi)) ∨
        ∃ Q ∈ Qs, ∃ g fi, (g, fi) ∈ Q.sites ∧ (∀ st ∈ Q.sts, st ∈ pre) ∧ __eo_to_smt b = Q.w g ∧ q.2 = Q.w fi

/-- Without quantifiers' instances, it is `PrintedThroughViews`. -/
theorem printedThroughViewsQ_nil {r : TermSteps} {Is : List PrintedInstance} :
    PrintedThroughViewsQ r Is [] ↔ PrintedThroughViews r Is := by
  unfold PrintedThroughViewsQ PrintedThroughViews
  simp

end Sites

end Inox.Rules.Coverage.Gen
