/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.InterpLamsEnc
public import Inox.BagInput.InterpLamListedOf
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
# What the arms of inputs with bags ask of the interpretations

`QuantInterpsOk` gathers what the theorem for inputs whose bags the encoders made datatypes asks of the
interpretations `is` of the uninterpreted functions, in place of pure bodies (`InterpsPure`). The bodies may have
quantifiers, where:

- their lambdas declare their types, and the bodies that aren't pure read only their parameters (`InterpsWf`);
- those that aren't pure have no lambdas, the encoder of the coverage takes them (`InterpsQuantOk`), they are built
  of quantifiers and propositions over pure leaves (`InterpsQSkel`), their parameters are of declared types
  (`InterpsClosedQ`), and they are the interpretations that the input looks up for the uninterpreted functions of
  the coverage (`InterpsCovered`);
- no interpretation mentions type parameters (`InterpsNoTPs`);
- the interpretations of the functions whose results the guarded program guards are pure (`guarded`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input Inox.Joined

/-- What the arms of inputs with bags ask of the interpretations `is` of the input `R0`, with the encoded input
`Re` of the coverage `C`. -/
structure QuantInterpsOk (C : Coverage) (R0 Re : InputRead) (is : List Interpretation) : Prop where
  wf : InterpsWf ({ R0 with interps := is } : InputRead).program
  quant : InterpsQuantOk C { R0 with interps := is }
  qskel : InterpsQSkel { R0 with interps := is }
  closedQ : InterpsClosedQ { R0 with interps := is }
  covered : InterpsCovered C { R0 with interps := is }
  ground : InterpsNoTPs is
  guarded : ∀ f, guardCheck C { R0 with interps := is } (withInterps C { R0 with interps := is } Re) f = true →
    pure_expr R0.sorts (inBody { R0 with interps := is } f) = true

end Inox.BagInput
