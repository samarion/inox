import Inox.Rules.Coverage.Converse
import Inox.Rules.Coverage.GeneratorAccepts
import Inox.Rules.Coverage.Generated

/-!
# The rules of a certificate put together from the generator's model

`rulesCheck_accepts` has five premises on the steps `r'` that the checker chooses. `rulesCheck_of_model` gives the one on
the intended model (`intendedCheckAny`) from the order in which the generator's model emits the steps (`ModelOrder`,
`intendedCheckAny_of_model`), and the one on the facts of the instances from `GenClause` of their clauses, the form in which
the theorems on the generator's clauses state them (`coveredITX_genClause`). The others, which the generator has no part in
(that the script assumes nothing, that the derived clauses are conjuncts of definitions, that the symbols have names of
their own, and the facts of other kinds), are named in `RulesGiven`.

The inputs are of a class (`InputClass`): a decidable predicate on the query, which here only has to keep the query from
assuming quantifiers, whose instances the checker reads with guards that the choice of the checker changes. The theorem
takes the class as a parameter, so that a larger class needs only a proof of that one property. `noAssumedAllsClass` is
the largest such class.
-/

namespace Inox.Certify

open Inox.Joined Inox.BagInput Inox.Bridge Inox.Extend Inox.Fresh
open Eo

/-! ## The class of the inputs -/

/-- Whether the query assumes no quantifier of one parameter, in the parts of its constraints that hold where they do. -/
def noAssumedAllsB (qs : List Semantics.Expr) : Bool :=
  (qs.flatMap trueParts).all fun q => (assumedAlls q).all fun f => match f with
    | .Forall [.Param _ _] _ => false
    | _ => true

theorem noAssumedAlls_of_B {qs : List Semantics.Expr} (h : noAssumedAllsB qs = true) :
    ∀ q ∈ qs.flatMap trueParts, ∀ f ∈ assumedAlls q, ∀ x T b, f ≠ .Forall [.Param x T] b := by
  intro q hq f hf x T b he
  subst he
  have := List.all_eq_true.mp (List.all_eq_true.mp h q hq) _ hf
  simp at this

/-! ## The features that the class excludes

The checker refuses some certificates that Inox prints, so that the converse can only hold of a class of inputs
without them. Each is a feature of its own, with a decidable test of its absence on the input that the certificate
is read as (`Feature.absent`), so that a class can drop each one once the checker, the semantics or Inox covers it.
The inputs that show each are in the project files (`accepted-links/refused/`).
-/

mutual
/-- Whether `p` holds of `T` or of a type in it, outside of the propositions of its refinements. -/
def tyAny (p : Semantics.Ty → Bool) : Semantics.Ty → Bool
  | .TupleType ts => p (.TupleType ts) || tysAny p ts
  | .SetType A => p (.SetType A) || tyAny p A
  | .BagType A => p (.BagType A) || tyAny p A
  | .MapType A B => p (.MapType A B) || tyAny p A || tyAny p B
  | .FunctionType Ts U => p (.FunctionType Ts U) || tysAny p Ts || tyAny p U
  | .ADTType s ts => p (.ADTType s ts) || tysAny p ts
  | .RefinementType x U q => p (.RefinementType x U q) || tyAny p U
  | .PiType ps U => p (.PiType ps U) || psAny p ps || tyAny p U
  | .SigmaType ps U => p (.SigmaType ps U) || psAny p ps || tyAny p U
  | .IntegerType => p .IntegerType
  | .BooleanType => p .BooleanType
  | .UnitType => p .UnitType
  | .CharType => p .CharType
  | .RealType => p .RealType
  | .StringType => p .StringType
  | .BVType sg w => p (.BVType sg w)
  | .FPType e sg => p (.FPType e sg)
  | .RoundingModeType => p .RoundingModeType
  | .TypeParameter a => p (.TypeParameter a)
  | .PropType => p .PropType
/-- `tyAny` of some type. -/
def tysAny (p : Semantics.Ty → Bool) : List Semantics.Ty → Bool
  | [] => false
  | t :: ts => tyAny p t || tysAny p ts
/-- `tyAny` of the type of some parameter. -/
def psAny (p : Semantics.Ty → Bool) : List Semantics.Param → Bool
  | [] => false
  | .Param _ t :: ps => tyAny p t || psAny p ps
end

/-- The floating-point types. -/
def isFpTy : Semantics.Ty → Bool
  | .FPType _ _ => true
  | _ => false

/-- The types of functions. -/
def isFunTy : Semantics.Ty → Bool
  | .FunctionType _ _ | .PiType _ _ => true
  | _ => false

/-- The features of the inputs whose certificates the checker refuses. -/
inductive Feature where
  /-- variables and parameters of floating-point types: cvc5 proves the facts about them with trusted steps, which
  `trustOk` doesn't check (the input `2-trust-fp`). A check of floating-point facts in `trustOk`, or rules of cvc5
  that Logos checks, would lift it. -/
  | fpVars
  /-- bodies of lambdas with lambdas in them that call functions, apply uninterpreted functions or select fields
  whose types mention uninterpreted sorts: the semantics lets the type bindings of a closure bind the name of an
  uninterpreted sort, so that evaluation leaves the admitted values, and `genericB` refuses them (`opsClosed`, the
  input `4-generic-unint-sort`). Only a change of the semantics would lift it. -/
  | unintCaptures
  /-- sorts with an equality of their own whose constructors have fields of types with functions: the arm of the
  quotients doesn't lower the equalities of their values as the query of Inox states them (the input
  `7-typed-quotient-fn-field`). A change of that lowering would lift it. -/
  | quotFnReps
  deriving DecidableEq, Repr

/-- Whether the input has none of the feature. -/
def Feature.absent (R : InputRead) : Feature → Bool
  | .fpVars => (R.vars.all fun (_, T) => !tyAny isFpTy T) &&
      R.funs.all fun | .FunDef _ _ _ pts r _ => (pts.all fun T => !tyAny isFpTy T) && !tyAny isFpTy r
  | .unintCaptures => R.funs.all fun | .FunDef _ _ _ _ _ body => lamsOkB R.opsClosed (lamFuel body) body
  | .quotFnReps => R.sorts.all fun
      | .Sort s _ _ eq => eq.isNone || R.ctors.all fun
        | .Constructor _ s' fs => s' != s || fs.all fun | .Param _ T => !tyAny isFunTy T

/-- The features that no input of the class has, by default all of them. -/
def allFeatures : List Feature := [.fpVars, .unintCaptures, .quotFnReps]

/-- A class of inputs, given by a decidable predicate on the constraints of the query, of which the theorems need that the
query assumes no quantifier of one parameter, and by the features that its inputs don't have (`excluded`), each of which a
class may drop on its own. -/
structure InputClass where
  ok : List Semantics.Expr → Bool
  noAssumedAlls : ∀ qs, ok qs = true → noAssumedAllsB qs = true
  excluded : List Feature := allFeatures

/-- The input has none of the features that the class excludes. -/
def InputClass.admits (C : InputClass) (R : InputRead) : Bool := C.excluded.all (·.absent R)

theorem InputClass.absent_of_admits {C : InputClass} {R : InputRead} (h : C.admits R = true) {f : Feature}
    (hf : f ∈ C.excluded) : f.absent R = true :=
  List.all_eq_true.mp h f hf

/-- The largest class: the queries that assume no quantifier of one parameter, of inputs without the features that the
checker refuses. The inputs without quantifiers are in it. -/
def noAssumedAllsClass : InputClass := ⟨noAssumedAllsB, fun _ h => h, allFeatures⟩

/-! ## The premises that the generator has no part in -/

/-- What `rulesCheck_accepts` asks of the steps `r'` that isn't about the generator: that the script states no
assumption, that each derived clause is a conjunct of a definition, and that the symbols have names of their own. -/
structure RulesGiven (r' : TermSteps) : Prop where
  assums : r'.assums = []
  derived : ∀ d ∈ r'.derived, derivedB (Std.HashSet.ofList (extend r'.base r'.fresh)) d = true
  names : ∀ st ∈ r'.fresh, ∀ s T, asConst (__eo_to_smt st.const) = some (s, T) →
    (∀ g ∈ sigsR r', nm g.name ≠ s) ∧ ∀ p ∈ varsOf r'.tuples (fnVars r'.tuples r'.fns) (sigsR r') r'.query, nm p.1 ≠ s

/-- **The symbols have names of their own**, where the certificate names each of its symbols with a leading `@` (as Logos
does, `@u.i` and `@c.i`) and no function or variable of the program has such a name. -/
theorem names_of_at {r' : TermSteps}
    (hf : ∀ st ∈ r'.fresh, ∀ s T, asConst (__eo_to_smt st.const) = some (s, T) → s.head? = some '@'.toNat)
    (hsig : ∀ g ∈ sigsR r', g.name.toList.head? ≠ some '@')
    (hvar : ∀ p ∈ varsOf r'.tuples (fnVars r'.tuples r'.fns) (sigsR r') r'.query, p.1.toList.head? ≠ some '@') :
    ∀ st ∈ r'.fresh, ∀ s T, asConst (__eo_to_smt st.const) = some (s, T) →
      (∀ g ∈ sigsR r', nm g.name ≠ s) ∧ ∀ p ∈ varsOf r'.tuples (fnVars r'.tuples r'.fns) (sigsR r') r'.query, nm p.1 ≠ s := by
  have key : ∀ (x : String) (s : SmtEval.native_String), s.head? = some '@'.toNat → x.toList.head? ≠ some '@' →
      nm x ≠ s := by
    intro x s hs hx e
    subst e
    apply hx
    unfold nm at hs
    cases h : x.toList with
    | nil => rw [h] at hs; simp at hs
    | cons c cs =>
      rw [h] at hs
      simp only [List.map_cons, List.head?_cons, Option.some.injEq] at hs
      simp [Char.toNat_inj.mp hs]
  intro st hst s T hc
  exact ⟨fun g hg => key _ _ (hf st hst s T hc) (hsig g hg), fun p hp => key _ _ (hf st hst s T hc) (hvar p hp)⟩

/-- A fact of `r'` is a clause of an instance, which `GenClause` says the generator made, with the meanings in place. -/
def GenFact (r' : TermSteps) (t : Term) : Prop :=
  ∃ defs cs, (defs, cs) ∈ r'.instances ∧ t ∈ cs ∧
    Inox.substB (Inox.Rules.Coverage.instSubst r' defs) (__eo_to_smt t) = true ∧
    Inox.Rules.Coverage.GenClause r'.baseLits
      (Inox.subst2 (Inox.Rules.Coverage.instSubst r' defs) (__eo_to_smt t))

/-- **The rules of the steps that the checker chooses are accepted**, where the steps are put together from the generator's
model in the order in which it emits them (`ModelOrder`), the query is of a class (`InputClass`), each fact is a clause that
the generator made (`GenFact`) or is covered otherwise, and the premises that the generator has no part in hold
(`RulesGiven`). -/
theorem rulesCheck_of_model [ByResults] {R : InputRead} {r r0 : TermSteps} {L : Link} (C : InputClass)
    (hr : keepOk (keepGuards R L (Inox.Rules.arranged r0)) ∈ choicesOf R r L)
    (M : Inox.Rules.Coverage.Gen.ModelOrder r0) (hlo : ∀ g ∈ M.groups, g.1 ≤ g.2.1)
    (hC : C.ok (queryEv (Inox.Rules.arranged r0)) = true)
    (G : RulesGiven (keepOk (keepGuards R L (Inox.Rules.arranged r0))))
    (hf : let r' := keepOk (keepGuards R L (Inox.Rules.arranged r0))
      let X := intendedX R r' L ++ (silentX r' ++ predX r' (predTot R r' L [])) ++ predAsmX r' ++ lamFailX R r' L
      ∀ t ∈ r'.facts, GenFact r' t ∨ (nearOf r' X).follows (__eo_to_smt t) = true ∨
        coveredITExt r' (L.refinements R) L.fnT.isEmpty (intendedX R r' L) (lamTab R r' L) t (teOf R r' L) = true ∨
        ∀ c : Thunk Refute.RCache, follows r' true c t = true) :
    rulesCheck R (keepOk (keepGuards R L (Inox.Rules.arranged r0))) L = true := by
  have hq := noAssumedAlls_of_B (C.noAssumedAlls _ hC)
  refine rulesCheck_accepts hr G.assums G.derived ?_ G.names fun t ht => ?_
  · exact Inox.Rules.Coverage.Gen.intendedCheckAny_of_model M hlo _ _
      (Inox.Rules.Coverage.Gen.pathsOf_guards _ _ hq)
  · rcases hf t ht with ⟨defs, cs, hi, hc, hb, hg⟩ | h
    · refine .inr (.inl ?_)
      unfold coveredITExt
      simp only [Inox.Rules.Coverage.coveredITX_genClause hi hc hb hg, Bool.true_or]
    · exact h

/-! ## From `certify` down -/

/-- **A certificate put together from the generator's model is accepted**, where its rules are as `rulesCheck_of_model`
asks and the checks of the reading, of the simplification, of the lowering and of the types pass: `certify_accepts` with
`linkedAt_accepts`, whose premise on the rules `rulesCheck_of_model` gives. The checks that the generator has no part in are
the premises before the steps `r0`: that the certificate is well formed (`accept`), that its input and its script are read
(`readInputKinds`, `termSteps`), that the trusted steps hold (`trustOk`), that the bodies type check generically
(`genericB`), that the variables have the types of the functions (`funTysOk`), and the link (`linkedCheck`, before and after
the choice of the checker). -/
theorem certify_of_model {certificate c : Logos.Sexp} (C : InputClass) (hc : c ∈ certificatesOf certificate)
    {checked : Checked} (ha : accept c = .ok checked) {R0 : InputRead} {sigsAt : SigsAt}
    {plain : List (Semantics.Expr × List Simplified.Step)} (hi : readInputKinds c = .ok (R0, sigsAt, plain))
    {tups : List SmtEval.native_String} {hs : FnHints} (hh : (tups, hs) ∈ hintsOf c checked)
    {r : TermSteps} (hr : termSteps checked tups hs = .ok r) (ht : trustOk r = true) :
    letI : ByResults := ⟨false, fullsOf false c, loosesOf false c⟩
    ∀ R ∈ (withTermLets (opReadings c (inputReadings R0 sigsAt plain))).map atLooses, genericB R = true →
      let W := whyStart c checked (usedSteps checked r) R []
        (some (Thunk.mk fun _ => Link.choose c checked R (usedSteps checked r)))
      let P := linkedStart R.vars.length W.1 W.2.1 W.2.2.1 (solverVarTys c checked) W.2.2.2
      P.1.funTysOk = true → linkedCheck P.1 (markSafe P.1 W.1 P.2) P.2 = true →
      ∀ r0 : TermSteps, keepOk (keepGuards P.1 P.2 (Inox.Rules.arranged r0)) ∈ choicesOf P.1 W.1 P.2 →
      ∀ M : Inox.Rules.Coverage.Gen.ModelOrder r0, (∀ g ∈ M.groups, g.1 ≤ g.2.1) →
      C.ok (queryEv (Inox.Rules.arranged r0)) = true →
      RulesGiven (keepOk (keepGuards P.1 P.2 (Inox.Rules.arranged r0))) →
      (let r' := keepOk (keepGuards P.1 P.2 (Inox.Rules.arranged r0))
        let X := intendedX P.1 r' P.2 ++ (silentX r' ++ predX r' (predTot P.1 r' P.2 [])) ++ predAsmX r' ++
          lamFailX P.1 r' P.2
        ∀ t ∈ r'.facts, GenFact r' t ∨ (nearOf r' X).follows (__eo_to_smt t) = true ∨
          coveredITExt r' (P.2.refinements P.1) P.2.fnT.isEmpty (intendedX P.1 r' P.2) (lamTab P.1 r' P.2) t
            (teOf P.1 r' P.2) = true ∨
          ∀ c : Thunk Refute.RCache, follows r' true c t = true) →
      linkedCheck P.1 (keepOk (keepGuards P.1 P.2 (Inox.Rules.arranged r0))) P.2 = true →
      certify certificate = true := by
  intro R hR hg W P h1 h2 r0 hr0 M hlo hC G hf h4
  let : ByResults := ⟨false, fullsOf false c, loosesOf false c⟩
  exact certify_accepts hc ha hi hh hr ht R hR hg
    (linkedAt_accepts h1 h2 hr0 (rulesCheck_of_model C hr0 M hlo hC G hf) h4)

end Inox.Certify
