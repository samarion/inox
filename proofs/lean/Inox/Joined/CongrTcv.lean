/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.AdmissibleIff

/-! # PLACEHOLDER: type-checked closures are congruent

To be deleted with the merge of `typed-values-congruent`, where `congruent_of_tcv` proves this for the
types of functions that the link accepts there. -/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

axiom placeholder_congruent_of_tcv (O : Oracle) (P : Program) {Ts : List Ty} {U : Ty} {f : Value}
    (h : TCV O P (.FunctionType Ts U) f) : O.DetC QEquiv.SQ (.congruent P f) true

end Inox.Joined
