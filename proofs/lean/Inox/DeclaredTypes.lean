/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.EncTypes

/-!
# Declared types

A type is declared (`declared_type`) when the sorts that it names are sorts of the program and it
has no proposition type. Erasing refinements (`declared_erase`) and substituting declared types
for type parameters (`declared_subst`) keep types declared, and so does the encoder of bags, where
the encoded program has the sorts of the input and the sort of the encoded bags (`declared_encTy`).
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags

section Declared
variable {ss : List ADTSort}

theorem declared_append {ts us : List Ty} (ht : declared_types ss ts = true)
    (hu : declared_types ss us = true) : declared_types ss (append_types ts us) = true := by
  induction ts with
  | nil => simpa [append_types] using hu
  | cons t ts ih =>
    simp only [declared_types, Bool.and_eq_true] at ht
    simp only [append_types, declared_types, ht.1, ih ht.2, Bool.and_self]

mutual
theorem declared_erase : ∀ t : Ty, declared_type ss t = true → declared_type ss (erase t) = true
  | .TupleType ts, h => by
    simp only [declared_type, erase] at h ⊢; exact declared_erase_all ts h
  | .SetType t, h | .BagType t, h | .RefinementType _ t _, h => by
    simp only [declared_type, erase] at h ⊢; exact declared_erase t h
  | .MapType k w, h => by
    simp only [declared_type, erase, Bool.and_eq_true] at h ⊢
    exact ⟨declared_erase k h.1, declared_erase w h.2⟩
  | .FunctionType ts u, h => by
    simp only [declared_type, erase, Bool.and_eq_true] at h ⊢
    exact ⟨declared_erase_all ts h.1, declared_erase u h.2⟩
  | .ADTType s ts, h => by
    simp only [declared_type, erase, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, declared_erase_all ts h.2⟩
  | .PiType ps u, h => by
    simp only [declared_type, erase, Bool.and_eq_true] at h ⊢
    exact ⟨declared_erase_params ps h.1, declared_erase u h.2⟩
  | .SigmaType ps u, h => by
    simp only [declared_type, erase, Bool.and_eq_true] at h ⊢
    exact declared_append (declared_erase_params ps h.1)
      (by simp only [declared_types, declared_erase u h.2, Bool.and_self])
  | .PropType, h => by simp [declared_type] at h
  | .TypeParameter _, _ | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _
  | .RealType, _ | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by
    simp [declared_type, erase]
theorem declared_erase_all : ∀ ts : List Ty, declared_types ss ts = true →
    declared_types ss (erase_all ts) = true
  | [], _ => by simp [erase_all, declared_types]
  | t :: ts, h => by
    simp only [declared_types, erase_all, Bool.and_eq_true] at h ⊢
    exact ⟨declared_erase t h.1, declared_erase_all ts h.2⟩
theorem declared_erase_params : ∀ ps : List Param, declared_params ss ps = true →
    declared_types ss (erase_params ps) = true
  | [], _ => by simp [erase_params, declared_types]
  | .Param _ t :: ps, h => by
    simp only [declared_params, erase_params, declared_types, Bool.and_eq_true] at h ⊢
    exact ⟨declared_erase t h.1, declared_erase_params ps h.2⟩
end

variable (s : List Param) (hs : ∀ x u, ctx_type s x = some u → declared_type ss u = true)

include hs in
mutual
theorem declared_subst : ∀ t : Ty, declared_type ss t = true →
    declared_type ss (subst_type s t) = true
  | .TypeParameter x, _ => by
    simp only [subst_type]
    split
    · rename_i u hu; exact hs x u hu
    · simp [declared_type]
  | .TupleType ts, h => by
    simp only [declared_type, subst_type] at h ⊢; exact declared_substs ts h
  | .SetType t, h | .BagType t, h | .RefinementType _ t _, h => by
    simp only [declared_type, subst_type] at h ⊢; exact declared_subst t h
  | .MapType k w, h => by
    simp only [declared_type, subst_type, Bool.and_eq_true] at h ⊢
    exact ⟨declared_subst k h.1, declared_subst w h.2⟩
  | .FunctionType ts u, h => by
    simp only [declared_type, subst_type, Bool.and_eq_true] at h ⊢
    exact ⟨declared_substs ts h.1, declared_subst u h.2⟩
  | .ADTType srt ts, h => by
    simp only [declared_type, subst_type, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, declared_substs ts h.2⟩
  | .PiType ps u, h => by
    simp only [declared_type, subst_type, Bool.and_eq_true] at h ⊢
    exact ⟨declared_substp ps h.1, declared_subst u h.2⟩
  | .SigmaType ps u, h => by
    simp only [declared_type, subst_type, Bool.and_eq_true] at h ⊢
    exact declared_append (declared_substp ps h.1)
      (by simp only [declared_types, declared_subst u h.2, Bool.and_self])
  | .PropType, h => by simp [declared_type] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by
    simp [declared_type, subst_type]
theorem declared_substs : ∀ ts : List Ty, declared_types ss ts = true →
    declared_types ss (subst_types s ts) = true
  | [], _ => by simp [subst_types, declared_types]
  | t :: ts, h => by
    simp only [declared_types, subst_types, Bool.and_eq_true] at h ⊢
    exact ⟨declared_subst t h.1, declared_substs ts h.2⟩
theorem declared_substp : ∀ ps : List Param, declared_params ss ps = true →
    declared_types ss (subst_params s ps) = true
  | [], _ => by simp [subst_params, declared_types]
  | .Param _ t :: ps, h => by
    simp only [declared_params, subst_params, declared_types, Bool.and_eq_true] at h ⊢
    exact ⟨declared_subst t h.1, declared_substp ps h.2⟩
end

end Declared

section Enc
variable {N : Names} {ss ss' : List ADTSort}
  (hS : ∀ s, (∃ d, lookup_sort ss s = .Ok d) → ∃ d, lookup_sort ss' s = .Ok d)
  (hW : ∃ d, lookup_sort ss' N.wbag = .Ok d)

include hS in
theorem declared_sort {s : Id} (h : (match lookup_sort ss s with | .Ok _ => true | _ => false) = true) :
    (match lookup_sort ss' s with | .Ok _ => true | _ => false) = true := by
  split at h
  · rename_i d hd
    obtain ⟨d', hd'⟩ := hS s ⟨d, hd⟩
    rw [hd']
  · cases h

include hS hW in
mutual
/-- The encoding of a declared type is declared in the encoded program. -/
theorem declared_encTy : ∀ t : Ty, declared_type ss t = true →
    declared_type ss' (encTy N t) = true
  | .BagType t, h => by
    simp only [declared_type, encTy, Bool.and_eq_true] at h ⊢
    obtain ⟨d, hd⟩ := hW
    simp only [hd, declared_types, declared_encTy t h, Bool.and_self, and_self]
  | .TupleType ts, h => by
    simp only [declared_type, encTy] at h ⊢; exact declared_encTys ts h
  | .SetType t, h | .RefinementType _ t _, h => by
    simp only [declared_type, encTy] at h ⊢; exact declared_encTy t h
  | .MapType k w, h => by
    simp only [declared_type, encTy, Bool.and_eq_true] at h ⊢
    exact ⟨declared_encTy k h.1, declared_encTy w h.2⟩
  | .FunctionType ts u, h => by
    simp only [declared_type, encTy, Bool.and_eq_true] at h ⊢
    exact ⟨declared_encTys ts h.1, declared_encTy u h.2⟩
  | .ADTType srt ts, h => by
    simp only [declared_type, encTy, Bool.and_eq_true] at h ⊢
    exact ⟨declared_sort hS h.1, declared_encTys ts h.2⟩
  | .PiType ps u, h | .SigmaType ps u, h => by
    simp only [declared_type, encTy, Bool.and_eq_true] at h ⊢
    exact ⟨declared_encParams ps h.1, declared_encTy u h.2⟩
  | .PropType, h => by simp [declared_type] at h
  | .TypeParameter _, _ | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _
  | .RealType, _ | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by
    simp [declared_type, encTy]
theorem declared_encTys : ∀ ts : List Ty, declared_types ss ts = true →
    declared_types ss' (encTys N ts) = true
  | [], _ => by simp [encTys, declared_types]
  | t :: ts, h => by
    simp only [declared_types, encTys, Bool.and_eq_true] at h ⊢
    exact ⟨declared_encTy t h.1, declared_encTys ts h.2⟩
theorem declared_encParams : ∀ ps : List Param, declared_params ss ps = true →
    declared_params ss' (encParams N ps) = true
  | [], _ => by simp [encParams, declared_params]
  | .Param _ t :: ps, h => by
    simp only [declared_params, encParams, Bool.and_eq_true] at h ⊢
    exact ⟨declared_encTy t h.1, declared_encParams ps h.2⟩
end

end Enc

end Inox.Encoded
