/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.CodeArgs
public import Inox.Rules.LamValues
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The applications of codes have values where the calls of the bodies do

`Inox.Rules.lamValues` finds the applications of lambdas that have values because their bodies do,
which the solver makes where the input makes none: it compares two lambdas at fresh arguments. It
needs that an application has a value where the body does (`LamCode.Answers`), which holds of the
closures of the query, whose applications fail exactly where their bodies do (`LamCode.FailsOn`), and,
as shown here, of the codes that the query applies as integers and of the lambdas that functions create
(`LamCode.FailsIn`).
-/

namespace Inox.Certify

open Eo SmtEval Smtm Logos
open Inox Inox.Bridge Inox.Joined Inox.Lowered Inox.Rules Inox.Model Inox.Semantics
open Inox.Extend

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-- The lambda of `q` has an integer as its code, to which a function of the query applies it. -/
def intCodeB (S : List Sig) (q : LamCode) : Bool :=
  (((sigOf q.eq).params.map Prod.snd).head? matches some .IntegerType) && valueSortB q.code &&
    decide (__smtx_typeof q.code = SmtType.Int) &&
    S.all fun s => decide (s.name ≠ (sigOf q.eq).name) || !s.prop

/-- The lambdas of `lamCodeFailsOf` whose codes are integers that the query applies (`intCodeB`), and
that aren't known to be applied as function values: those whose applications fail exactly where their
bodies do at all arguments, if `all` holds, and at those of `CodeArgs`. -/
def codeValuesOf (all : Bool) (R : InputRead) (r : TermSteps) (L : Link) : List LamCode :=
  (lamCodeFailsOf all R r L).filter fun q => intCodeB (sigsR r) q && !appHeadB (sigsR r) q

theorem codeValuesOf_interps [ByResults] (all : Bool) (R : InputRead) (is : List Interpretation)
    (r : TermSteps) (L : Link) : codeValuesOf all { R with interps := is } r L = codeValuesOf all R r L := by
  simp only [codeValuesOf, lamCodeFailsOf_interps]

/-- The function of the link that applies the lambda of `q`: that of its type, where the query applies
it as a function value, and otherwise that of its equation. -/
def dispOf (S : List Sig) (L : Link) (q : LamCode) : Id :=
  if appHeadB S q then lamDisp L q else (sigOf q.eq).name

/-- An application of the code of a lambda has a value where its body does. -/
theorem failsIn_answers [FunTyping] {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    (hD : dataCheck D = true) (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {q : LamCode}
    {Q : Id → List Value → Prop} (h : q.FailsIn Q G O P D S M) (hi : intCodeB S q = true) :
    LamCode.Answers (Q (sigOf q.eq).name) G O P D S q M := fun hg => by
  obtain ⟨vars, hE, hF⟩ := h hg
  refine ⟨vars, hE, fun c C xs s hh => ?_⟩
  simp only [intCodeB, hh.params, List.map_cons, List.head?_cons, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hi
  obtain ⟨⟨⟨hC, hv⟩, ht⟩, hp⟩ := hi
  obtain rfl : C = .IntegerType := by cases C <;> simp_all
  have hp : s.prop = false := (hp s hh.mem).resolve_left fun h => h hh.name
  simp only [valueSortB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hv
  obtain ⟨h1, h2⟩ := hty.1 M q.code hw hv.1
  obtain ⟨f, hf, hfc⟩ := typed_invB (dataOk_of_check hD)
    (T := .IntegerType) (fragTy_of_kind (foData_of_check hD) rfl) rfl (h1.trans ht) h2
  refine ⟨f, hf, hfc.symm, fun ws hws hQ => ?_⟩
  obtain ⟨ws', bs, hA, hiff⟩ := hF c _ xs s hh hp f ws hf hfc.symm hws (hh.name ▸ hQ)
  exact ⟨ws', bs, hA, hiff.mpr⟩

end Inox.Certify
