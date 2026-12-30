/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.QuotModel
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics
import all Inox.FEval

@[expose] public section

/-!
# The refinements that the query states of the parts of its variables

The typing that the query assumes of a variable of the type of a datatype at refined type arguments states the
refinements of the fields of its constructors at their selections from the variable (`quotRef`). A value of a
variable of the input has its type, and what it is lowered to is built from the representatives of its parts
along the types of the link (`μ`), which have their types too (`RepsTyped`): so the parts of the lowering are
lowerings of values of the types of the input at the parts (`inTyAt`), and the predicates of the refinements hold
of them (`refsHold_of_reps`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered

section
variable [FunTyping] [ByResults] {E : Bool → Id → Bool} {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}
  {Q : Quots} {es : List Id} {F : Value → Prop}

/-- **The refinements that the query states of the parts of its variables hold** of the lowerings of the values
of a solution of the input, where the representatives of the values of the types of the link have their types. -/
theorem refsHold_of_reps (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hHQ : Inox.Quotient.HasQuotients R.program)
    (hRT : RepsTyped O R.program (L.μ.map fun p => (unRich p.1, p.2))
      (chosenRep O R.program (Inox.Quotient.fieldShapes R.program) (LinkRep E O R.program)))
    {vs : List Value} (hSol : InputSolution O R vs) (H : QuotBase E O R r L Q es F) :
    RefsHold E O R r L es F vs := by
  sorry

end
end Inox.Joined
