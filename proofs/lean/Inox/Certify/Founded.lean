/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.Sound
public import Inox.Joined.AsmDetermined
import all Inox.Semantics

@[expose] public section

/-!
# Inputs whose assumptions about function values are well-founded

The theorems of the certificates take the premise that what the functions of the input assume about function
values holds alike of equal ones (`AssumptionsAlike`). It holds where these assumptions are well-founded
(`FoundedInputs`): each is strictly determined, that is, by a derivation in which no question depends on itself,
and the evaluation of its operands ends (`Joined.FoundedAsms`). A function may call itself in what it assumes.
Inputs whose functions assume nothing about function values meet the premise (`Joined.asmsAlike_of_fixed`).
-/

namespace Inox.Certify

open Inox.Semantics Inox.Joined

/-- What the functions of the input assume about function values is well-founded, whatever the interpretations
of its uninterpreted functions. -/
def FoundedInputs (O : Oracle) (certificate : Logos.Sexp) : Prop :=
  ∀ c ∈ certificatesOf certificate, ∀ P, InputProgram c P → asmsFixed P = false → FoundedAsms O P

/-- **Well-founded assumptions about function values hold alike of equal ones.** -/
theorem assumptionsAlike_of_founded {O : Oracle} (hO : O.Sound) (hR : O.Respects) (hT : O.Answered)
    {certificate : Logos.Sexp} (h : FoundedInputs O certificate) : AssumptionsAlike O certificate := by
  intro c hc P hP
  cases hF : asmsFixed P with
  | true => exact asmsAlike_of_fixed hF
  | false => exact asmsAlike_of_founded hO hR hT (h c hc P hP hF)

end Inox.Certify
