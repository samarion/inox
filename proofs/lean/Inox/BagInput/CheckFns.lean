/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.BagInput.Refuted

/-!
# The check of an input whose quantifiers range over functions next to bags

`checkFns` collects the computed hypotheses of `no_solution_fns`, for the coverage `C` that the
certificate gives, the names `L` of the encoder, the lambdas `lams` of the input and those `es` of the
encoded input.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input Inox.Joined Inox.BagInput.MergeTyped

/-- The fuel of the checks of the types of elements. -/
def ownFuel : Nat := 1000

/-- The computed hypotheses of `no_solution_fns`, each with its name. -/
def fnsChecks (L : BagLink) (C : Coverage) (lams : List (List Param × Expr)) (es : List LamEntry)
    (R0 Re : InputRead) : List (String × Bool) :=
  [("the encoded input is the encoding of the input", coverCheck L C R0 Re),
    ("the elements of bags are those of the coverage", sigOfCheck C),
    ("the definitions fit the coverage", fitCheck C R0),
    ("the values of the elements of functions are typed", ownCheck C ownFuel),
    ("the values of the elements of quantifiers are typed", elemsCheck C ownFuel),
    ("the input has no uninterpreted functions", C.sig.unint.isEmpty),
    ("functions are total in both or neither", R0.total == Re.total),
    ("the programs differ", R0.ctors.length != Re.ctors.length),
    ("the interpretations of merges are typed", interpsTypedCheck Re (mergeInterps C.plain.sig Re)),
    ("the lambdas of the encoded input are encodings",
      fnsCheck R0.program C (Input.kindOf C.kinds C.sig ⟨C.elems, []⟩) lams es),
    ("the sorts whose fields hold functions are encoded", fnSortsOk C R0 Re)]

/-- Whether the hypotheses of `no_solution_fns` that are computed hold. -/
def checkFns (L : BagLink) (C : Coverage) (lams : List (List Param × Expr)) (es : List LamEntry)
    (R0 Re : InputRead) : Bool := (fnsChecks L C lams es R0 Re).all (·.2)

end Inox.BagInput
