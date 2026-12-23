/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.BagInput.AnnBag
import Inox.BagInput.LamEncOf
import Inox.BagInput.GapFreePure

/-!
# The hook of closures of `Ann` for a coverage

`closureHook_of` gives the hook of closures of `annHooks_of`: for a pure closure, `gapFree` from
`pure_expr` (`gapFree_pure`), the signature from `closureFit_nil`, and `bagsOk` as given; for the
closures of the lambdas of the input, `LamEnc` from `lamEnc_of`; and at the captured types, the
types without the datatype of the encoder or propositions, from `declared_params` where the
datatype of the encoder isn't a sort of the program.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

section Declared
variable {ss : List ADTSort} {N : Inox.Bags.Names}

mutual
/-- A declared type doesn't mention the datatype of the encoder, where it isn't a sort. -/
theorem declared_noBag (hW : ∀ a, lookup_sort ss N.wbag ≠ .Ok a) :
    ∀ t : Ty, declared_type ss t = true → noBag N t = true
  | .TupleType ts, h => by simp only [declared_type, noBag] at h ⊢; exact declared_noBags hW ts h
  | .SetType u, h => by simp only [declared_type, noBag] at h ⊢; exact declared_noBag hW u h
  | .BagType u, h => by simp only [declared_type, noBag] at h ⊢; exact declared_noBag hW u h
  | .MapType u w, h => by
    simp only [declared_type, noBag, Bool.and_eq_true] at h ⊢
    exact ⟨declared_noBag hW u h.1, declared_noBag hW w h.2⟩
  | .FunctionType ts u, h => by
    simp only [declared_type, noBag, Bool.and_eq_true] at h ⊢
    exact ⟨declared_noBags hW ts h.1, declared_noBag hW u h.2⟩
  | .ADTType s ts, h => by
    simp only [declared_type, noBag, Bool.and_eq_true] at h ⊢
    refine ⟨?_, declared_noBags hW ts h.2⟩
    have h1 := h.1
    split at h1
    · rename_i a ha
      simp only [bne_iff_ne, ne_eq]
      rintro rfl
      exact hW a ha
    · cases h1
  | .RefinementType _ u _, h => by simp only [declared_type, noBag] at h ⊢; exact declared_noBag hW u h
  | .PiType ps u, h => by
    simp only [declared_type, noBag, Bool.and_eq_true] at h ⊢
    exact ⟨declared_noBagPs hW ps h.1, declared_noBag hW u h.2⟩
  | .SigmaType ps u, h => by
    simp only [declared_type, noBag, Bool.and_eq_true] at h ⊢
    exact ⟨declared_noBagPs hW ps h.1, declared_noBag hW u h.2⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ | .PropType, _ => by simp [noBag]
theorem declared_noBags (hW : ∀ a, lookup_sort ss N.wbag ≠ .Ok a) :
    ∀ ts : List Ty, declared_types ss ts = true → noBags N ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [declared_types, noBags, Bool.and_eq_true] at h ⊢
    exact ⟨declared_noBag hW t h.1, declared_noBags hW ts h.2⟩
theorem declared_noBagPs (hW : ∀ a, lookup_sort ss N.wbag ≠ .Ok a) :
    ∀ ps : List Param, declared_params ss ps = true → noBagPs N ps = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [declared_params, noBagPs, Bool.and_eq_true] at h ⊢
    exact ⟨declared_noBag hW t h.1, declared_noBagPs hW ps h.2⟩
end

mutual
/-- A declared type has no propositions. -/
theorem declared_noProp : ∀ t : Ty, declared_type ss t = true → noProp t = true
  | .TupleType ts, h => by simp only [declared_type, noProp] at h ⊢; exact declared_noProps ts h
  | .SetType u, h => by simp only [declared_type, noProp] at h ⊢; exact declared_noProp u h
  | .BagType u, h => by simp only [declared_type, noProp] at h ⊢; exact declared_noProp u h
  | .MapType u w, h => by
    simp only [declared_type, noProp, Bool.and_eq_true] at h ⊢
    exact ⟨declared_noProp u h.1, declared_noProp w h.2⟩
  | .FunctionType ts u, h => by
    simp only [declared_type, noProp, Bool.and_eq_true] at h ⊢
    exact ⟨declared_noProps ts h.1, declared_noProp u h.2⟩
  | .ADTType s ts, h => by
    simp only [declared_type, noProp, Bool.and_eq_true] at h ⊢; exact declared_noProps ts h.2
  | .RefinementType _ u _, h => by simp only [declared_type, noProp] at h ⊢; exact declared_noProp u h
  | .PiType ps u, h => by
    simp only [declared_type, noProp, Bool.and_eq_true] at h ⊢
    exact ⟨declared_noPropPs ps h.1, declared_noProp u h.2⟩
  | .SigmaType ps u, h => by
    simp only [declared_type, noProp, Bool.and_eq_true] at h ⊢
    exact ⟨declared_noPropPs ps h.1, declared_noProp u h.2⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ => by simp [noProp]
  | .PropType, h => by simp [declared_type] at h
theorem declared_noProps : ∀ ts : List Ty, declared_types ss ts = true → noProps ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [declared_types, noProps, Bool.and_eq_true] at h ⊢
    exact ⟨declared_noProp t h.1, declared_noProps ts h.2⟩
theorem declared_noPropPs : ∀ ps : List Param, declared_params ss ps = true → noPropPs ps = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [declared_params, noPropPs, Bool.and_eq_true] at h ⊢
    exact ⟨declared_noProp t h.1, declared_noPropPs ps h.2⟩
end

/-- The types of a declared context are declared. -/
theorem declared_ctx_type : ∀ {c : List Param} {x : Id} {t : Ty}, declared_params ss c = true →
    ctx_type c x = some t → declared_type ss t = true
  | [], _, _, _, h => by simp [ctx_type] at h
  | .Param y u :: c, x, t, hd, h => by
    simp only [declared_params, Bool.and_eq_true] at hd
    simp only [ctx_type] at h
    split at h
    · cases h; exact hd.1
    · exact declared_ctx_type hd.2 h

/-- A declared type, erased, is of `NoBagProp`. -/
theorem declared_noBagProp (hW : ∀ a, lookup_sort ss N.wbag ≠ .Ok a) {t : Ty}
    (h : declared_type ss t = true) : NoBagProp N (erase t) :=
  ⟨noBag_erase N t (declared_noBag hW t h), noProp_erase t (declared_noProp t h)⟩

end Declared

end Inox.BagInput
