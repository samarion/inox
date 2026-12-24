/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AppResults
public import Inox.TypedTerms.Clauses
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# The parts of equal terms

A step of a certificate says that two terms of a datatype are equal, such as the calls of two functions,
and another one what holds of the parts of one of them, that it is a construction of some constructor or
what a field of it is. The propositional entailment that covers the facts of a certificate
(`Inox.Refute`) takes each equality, tester and comparison for an atom, so `partClauses` gives it that
equal terms have equal parts: for each equality of the clauses, and each tester or selector that the
clauses apply to a term that equalities connect to its sides, that the parts are equal where the sides
are. The fields may be of datatypes again, whose own parts are equal then.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Joined

/-- The testers and the selectors that the term applies outside of binders, with what each is applied
to. -/
def partsIn : SmtTerm → List (SmtTerm × SmtTerm)
  | .or a b | .and a b | .imp a b | .eq a b | .lt a b | .leq a b | .gt a b | .geq a b
  | .plus a b | .neg a b | .mult a b => partsIn a ++ partsIn b
  | .not a | .uneg a => partsIn a
  | .ite c a b => partsIn c ++ partsIn a ++ partsIn b
  | .Apply (.DtTester s d i) x => (.DtTester s d i, x) :: partsIn x
  | .Apply (.DtSel s d i j) x => (.DtSel s d i j, x) :: partsIn x
  | .Apply f x => partsIn f ++ partsIn x
  | _ => []

/-- The equalities in the Boolean term of terms of a datatype. -/
def dataEqsIn : SmtTerm → List (SmtTerm × SmtTerm)
  | .or a b | .and a b | .imp a b => dataEqsIn a ++ dataEqsIn b
  | .not a => dataEqsIn a
  | .ite c a b => dataEqsIn c ++ dataEqsIn a ++ dataEqsIn b
  | .eq a b => match __smtx_typeof a with
    | .Datatype _ _ => if a = b then [] else [(a, b)]
    | .Bool => dataEqsIn a ++ dataEqsIn b
    | _ => []
  | _ => []

/-- For the equalities `es`, and the testers and selectors of `ps`, each with what it is applied to: what
it is applied to a side of an equality for, and the two sides, `n` fields deep. -/
def sharedParts : Nat → (es ps : List (SmtTerm × SmtTerm)) → List (SmtTerm × SmtTerm × SmtTerm)
  | 0, _, _ => []
  | n + 1, es, ps =>
    let new := es.flatMap fun (a, b) => (ps.filterMap fun (f, x) =>
      if x = a ∨ x = b then some (f, a, b) else none).eraseDups
    let ps' := (ps ++ new.flatMap fun (f, a, b) => [(f, a), (f, b)]).eraseDups
    let es' := (es ++ new.filterMap fun (f, a, b) => match f, __smtx_typeof (SmtTerm.Apply f a) with
      | .DtSel _ _ _ _, .Datatype _ _ => some (SmtTerm.Apply f a, SmtTerm.Apply f b)
      | _, _ => none).eraseDups
    if ps'.length = ps.length ∧ es'.length = es.length then new else sharedParts n es' ps'

/-- What the equalities in the clauses `C` say of the parts of their sides that the clauses name. -/
def partClauses (C : List SmtTerm) : List SmtTerm :=
  let es := (C.flatMap dataEqsIn).eraseDups
  if es.isEmpty then [] else
  ((sharedParts 8 es (C.flatMap partsIn).eraseDups).filterMap fun (f, a, b) =>
    match f, notSame a b with
    | .DtSel s d i j, some G =>
      some (Inox.TypedTerms.orAll G (.eq (.Apply (.DtSel s d i j) a) (.Apply (.DtSel s d i j) b)))
    | .DtTester s d i, some G =>
      some (Inox.TypedTerms.orAll G (.eq (.Apply (.DtTester s d i) a) (.Apply (.DtTester s d i) b)))
    | _, _ => none).filter fun c => decide (__smtx_typeof c = .Bool)

/-- The clauses of `partClauses` hold in every model. -/
theorem partClauses_hold (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) (C : List SmtTerm) :
    ∀ c ∈ partClauses C, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  unfold partClauses at hc
  simp only at hc
  split at hc
  · cases hc
  obtain ⟨hc, hb⟩ := List.mem_filter.mp hc
  rw [decide_eq_true_eq] at hb
  obtain ⟨⟨f, a, b⟩, -, hc⟩ := List.mem_filterMap.mp hc
  simp only at hc
  split at hc
  · next hG =>
    cases hc
    refine Inox.TypedTerms.orAll_true hty hw hb ((notSame_ok hty hw hG).imp_right fun he => ?_)
    simp only [__smtx_model_eval]
    rw [he]
    exact Inox.Fresh.eval_eq_self _
  · next hG =>
    cases hc
    refine Inox.TypedTerms.orAll_true hty hw hb ((notSame_ok hty hw hG).imp_right fun he => ?_)
    simp only [__smtx_model_eval]
    rw [he]
    exact Inox.Fresh.eval_eq_self _
  · cases hc

end Inox.Certify
