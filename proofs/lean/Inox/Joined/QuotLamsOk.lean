/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.QuotTypes
public import Inox.Quotient.LamCongruent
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
# The congruence of the lambdas that the query names by codes

`InputRead.QuotientsOk.lams` asks that the closures of the lambdas of an input that the query may
name by codes be congruent. `lams_of_checked` derives it from the laws of the functions of the program
and the check of its code (`Quotient.Checked`), where the check accepts these lambdas at the types
that they are admitted at, which are of values that the program compares: the closures then obey the
discipline (`Quotient.congruentAt_of_lam`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Quotient

/-- **The lambdas that the query names by codes are congruent**, where the functions of the program
satisfy their laws and the check accepts these lambdas at the compared types that they are admitted
at. -/
theorem lams_of_checked {O : Oracle} {R : InputRead} {D : Quotient.Rules}
    {Te : List TypeBinding → List TypeBinding → Prop} {A : Id → Option (List Ty)} {F : Value → Prop}
    (hO : O.Sound)
    (hL : Laws O R.program (LinkRep (cmpSorts R.program) O R.program))
    (h : Quotient.Checked D O R.program (LinkRep (cmpSorts R.program) O R.program) Te A F)
    (hn : ¬ D.Opaque) (hF : D.F = fieldShapes R.program)
    (hj : ∀ ps b, R.codes (.Lambda ps b) = true → (∀ y, occurs_free y (.Lambda ps b) = false) →
      ∀ tys T ts u, erase T = .FunctionType ts u →
        admitted O R.program T (.ClosureV ps b (.Env tys [])) = true →
        cmpA (cmpSorts R.program) false ts = true ∧ cmpT (cmpSorts R.program) false u = true ∧
          Quotient.J D O R.program tys [] (.Lambda ps b) (.fn (stA (cmpSorts R.program) ts)
            (stT (cmpSorts R.program) u))) :
    ∀ ps b, R.codes (.Lambda ps b) = true → (∀ y, occurs_free y (.Lambda ps b) = false) → ∀ tys,
      CongruentAt (cmpSorts R.program) O R.program (LinkRep (cmpSorts R.program) O R.program)
        (.ClosureV ps b (.Env tys [])) :=
  fun ps b hc hf tys => congruentAt_of_lam hO hL h hn hF (hj ps b hc hf tys)

end Inox.Joined
