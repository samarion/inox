/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.Sound
public import Inox.Joined.AsmDetermined
public import Inox.Joined.AsmInput
import all Inox.Semantics

@[expose] public section

/-!
# Inputs whose assumptions about function values are well-founded

The theorems of the certificates take the premise that what the functions of the input assume about function
values holds alike of equal ones (`AssumptionsAlike`). Nothing is left of it for an input whose functions assume nothing about
function values (`Joined.asmsAlike_of_fixed`), nor for one where no recursion reaches what they assume, which
`Joined.asmsChecked` decides of the input and the interpretations (`Joined.asmsAlike_of_checked`). For the others, it
holds where these assumptions are well-founded (`FoundedInputs`): each is strictly determined, that is, by a derivation in
which no question depends on itself, and the evaluation of its operands ends (`Joined.FoundedAsms`). There, a function
may call itself in what it assumes.
-/

namespace Inox.Certify

open Inox.Semantics Inox.Joined

/-- It is decided that what the functions of the input assume about function values holds alike of equal ones: they assume
nothing about function values, or no recursion reaches what they assume (`asmsChecked`), where the interpretations fit the
input. -/
def AsmsDecided (R : InputRead) : Prop :=
  asmsFixed R.program = true ∨ asmsChecked R = true ∧ R.SigsFit ∧ InterpsWf R.program

/-- What the functions of the input assume about function values is well-founded, with the interpretations `is` of its
uninterpreted functions, where it isn't decided that it holds alike (`AsmsDecided`). -/
def FoundedInputs (O : Oracle) (certificate : Logos.Sexp) (is : List Interpretation) : Prop :=
  ∀ c ∈ certificatesOf certificate, ∀ R, AssumedInput c is R → ¬AsmsDecided R → FoundedAsms O R.program

/-- **Well-founded assumptions about function values hold alike of equal ones**, and so do those of the inputs that pass the
check. -/
theorem assumptionsAlike_of_founded {O : Oracle} (hO : O.Sound) (hR : O.Respects) (hT : O.Answered)
    (hLL : ∀ P, LamsListed O P (genSig P)) {certificate : Logos.Sexp} {is : List Interpretation}
    (hAL : ∀ c ∈ certificatesOf certificate, ∀ R, AssumedInput c is R → O.AdmitsListed R.program)
    (h : FoundedInputs O certificate is) : AssumptionsAlike O certificate is := by
  intro c hc R hP
  by_cases hD : AsmsDecided R
  · rcases hD with hF | ⟨hC, hS, hI⟩
    · exact asmsAlike_of_fixed hF
    · exact asmsAlike_of_checked hO hR hT
        (AdmitsOrOpaque.pure ((hAL c hc R hP).checked hO.toSoundRest (hLL _) fun _ _ h => h).joined.orOpaque) (hLL _) hS hI hC
  · exact asmsAlike_of_founded hO hR hT (h c hc R hP hD)

/-- **The premise of the theorems of the certificates for the oracle of the semantics.** -/
theorem assumptionsAlike_listing {certificate : Logos.Sexp} {is : List Interpretation}
    (h : FoundedInputs Oracle.listing certificate is) : AssumptionsAlike Oracle.listing certificate is :=
  assumptionsAlike_of_founded Oracle.listing_sound Oracle.listing_respects (admitting_typingDet equivClosed_all)
    lamsListed_listing (fun _ _ _ _ => Oracle.AdmitsAll.listed fun _ _ => rfl) h

end Inox.Certify
