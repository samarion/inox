-- SPDX-License-Identifier: Apache-2.0
import Inox.BagInput.Fit
import Inox.AnnChecks

/-!
# The hook of bags of `Ann` for the configuration of a coverage

`bagHook_of`: the bags whose elements the encoder of a coverage takes (`okTy` of the erased type of
the elements) have the elements that `Ann.bag` asks: the encoder takes them (`elemOk`), and the type
of their elements is that of the elements of the index that `K_of C` gives them.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded

section
variable {C : Inox.Input.Coverage}

theorem bagHook_of (hel : elemsOk C.plain = true) {P : Program} {O : Oracle} {gt : List Instance}
    {L : List LambdaEntry} {u t : Ty} {xs : List BagEntry} (hok : okTy C (erase u) = true)
    (hc : value_checks O P gt L (.BagType u) (.BagV t xs) = true) :
    (K_of C).elemOk u = true ∧ erase t = erase (elemsAt C ((K_of C).bag (erase u))) := by
  simp only [value_checks, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨he, -⟩, -⟩, -⟩ := hc
  refine ⟨hok, ?_⟩
  have h := (elemsAt_bagOf hel (erase u) (erase_erase u) hok).1
  show erase t = erase (elemsAt C (bagOf C (erase u)))
  rw [h, he, erase_erase]

end

end Inox.BagInput
