/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.BagOwned
import Inox.BagInput.Sound

/-!
# The elements of bags whose values check are typed: the check

`ownCheck` decides that the elements `C.own` of a coverage are of types of `Inox.Encoded.Checked`,
whose values in the encoded program that relate to elements and check at the type are of it
(`own_of_check`, which gives `FnsEncoded.own`). `elemsCheck` decides the same of every element that
quantifiers range over (`elems_of_check`, which gives `FnsEncoded.elems`). The bags in these types are of
elements that quantifiers range over, whose encodings are types of elements (`Base.typed`). The
signatures of coverages have no sorts, so the types are without sorts.
-/

namespace Inox.BagInput
open Inox.Semantics Inox.Encoded Inox.Input Inox.Joined

/-- Whether the element `i` is quantified and of a type of `Checked`, with bags of quantified elements. -/
def checkedAt (C : Coverage) (n : Nat) (i : Nat) : Bool :=
  C.sig.sig.quant i && checkedCheck C.sig.noPreds (elemTy C.elems) (fun j => C.sig.sig.quant j) [] n
    (elemTy C.elems i) (elemKindAt C.sig.noPreds i)

/-- Whether the elements `C.own` are quantified and of types of `Checked`. -/
def ownCheck (C : Coverage) (n : Nat) : Bool := C.own.all (checkedAt C n)

/-- Whether the elements that quantifiers range over are of types of `Checked`. -/
def elemsCheck (C : Coverage) (n : Nat) : Bool :=
  (List.range C.sig.elems.length).all fun i => !C.sig.sig.quant i || checkedAt C n i

section
variable {O : Oracle} {C : Coverage} {R0 Re : InputRead} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {Ko : Value → Prop} {inv bi eq b1 b2 : Id}

theorem ownedC_of_checkedAt (hB : Base O R0.program Re.program C.names R E (elemTy C.elems) Ko C.sig.sig
      inv bi eq b1 b2) {n i : Nat} (h : checkedAt C n i = true) :
    OwnedC O Re.program C.names (relOf O C R0 Re) (elemTy C.elems) i := by
  rw [checkedAt, Bool.and_eq_true] at h
  exact elems_ownedC hB.toBaseCore (fun j hj => (hB.typed j hj).tyP) (fun _ _ _ hg => by simp at hg)
    (checkedCheck_sound n h.2) h.1

/-- The elements `C.own` of a coverage whose check holds are typed where they relate and check. -/
theorem own_of_check (hB : Base O R0.program Re.program C.names R E (elemTy C.elems) Ko C.sig.sig
      inv bi eq b1 b2) {n : Nat} (h : ownCheck C n = true) :
    ∀ i ∈ C.own, OwnedC O Re.program C.names (relOf O C R0 Re) (elemTy C.elems) i :=
  fun i hi => ownedC_of_checkedAt hB (List.all_eq_true.1 h i hi)

/-- The values of the encoded input that relate to values of the elements that quantifiers range
over, and check, are typed, where the check holds. -/
theorem elems_of_check (hB : Base O R0.program Re.program C.names R E (elemTy C.elems) Ko C.sig.sig
      inv bi eq b1 b2) {n : Nat} (h : elemsCheck C n = true) :
    ∀ i, C.sig.sig.quant i = true → ∀ gt v v', relOf O C R0 Re i v v' →
      O.has_type R0.program (.Env [] []) v (elemTy C.elems i) = true →
      value_checks O Re.program gt (encTy C.names (elemTy C.elems i)) v' = true →
        O.has_type Re.program (.Env [] []) v' (encTy C.names (elemTy C.elems i)) = true := by
  intro i hq gt v v' hr _ hc
  have hl : i < C.sig.elems.length := by
    by_contra hn
    simp [CSig.sig, List.getElem?_eq_none (Nat.le_of_not_lt hn)] at hq
  have h := List.all_eq_true.1 h i (List.mem_range.2 hl)
  simp only [hq, Bool.not_true, Bool.false_or] at h
  exact (ownedC_of_checkedAt hB h).2 gt v v' hr hc

end

end Inox.BagInput
