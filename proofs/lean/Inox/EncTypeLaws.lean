/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.EncTypes
import Inox.Typing

/-!
# How the encoding of types meets the typing of expressions

The laws of `encTy` that the typing of encoded expressions needs: it commutes with the
substitution of type parameters (`subst_encTy`) and with the contexts of variables, it keeps the
types with an equality (`eq_type_encTy`), where the encoded program gives the sorts the
equalities of the input. Types whose bags hold elements with an equality (`bagsEq`) stay so under
substitution and erasure.
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags

/-! ## Lengths and contexts -/

theorem substTys_length (s : List Param) : ∀ ts : List Ty, (subst_types s ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [subst_types, substTys_length s ts]

theorem eraseAll_length : ∀ ts : List Ty, (erase_all ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [erase_all, eraseAll_length ts]

theorem encTys_len (N : Names) : ∀ ts : List Ty, (encTys N ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [encTys, encTys_len N ts]

theorem ctx_type_encParams (N : Names) (x : Id) : ∀ ps : List Param,
    ctx_type (encParams N ps) x = (ctx_type ps x).map (encTy N)
  | [] => by simp [encParams, ctx_type]
  | .Param y t :: ps => by
    simp only [encParams, ctx_type]
    by_cases h : x = y
    · simp [h]
    · simp [h, ctx_type_encParams N x ps]

theorem param_types_encParams (N : Names) : ∀ ps : List Param,
    param_types (encParams N ps) = encTys N (param_types ps)
  | [] => by simp [encParams, param_types, encTys]
  | .Param _ _ :: ps => by simp [encParams, param_types, encTys, param_types_encParams N ps]

theorem encParams_zip (N : Names) : ∀ (ids : List Id) (ts : List Ty),
    encParams N (zip_params ids ts) = zip_params ids (encTys N ts)
  | [], _ => by simp [zip_params, encParams]
  | _ :: _, [] => by simp [zip_params, encParams, encTys]
  | x :: ids, t :: ts => by simp [zip_params, encParams, encTys, encParams_zip N ids ts]

theorem encParams_append (N : Names) : ∀ ps qs : List Param,
    encParams N (append_params ps qs) = append_params (encParams N ps) (encParams N qs)
  | [], _ => by simp [append_params, encParams]
  | .Param _ _ :: ps, qs => by simp [append_params, encParams, encParams_append N ps qs]

theorem type_at_encTys (N : Names) : ∀ (ts : List Ty) (i : Int),
    type_at (encTys N ts) i = (type_at ts i).map (encTy N)
  | [], _ => by simp [type_at, encTys]
  | t :: ts, i => by
    simp only [encTys, type_at]
    by_cases h : i = 1
    · simp [h]
    · simp [h, type_at_encTys N ts (i - 1)]

/-! ## Substitution -/

mutual
/-- Substituting the encodings of types for the type parameters of the encoding of a type gives
the encoding of the substitution. -/
theorem subst_encTy (N : Names) (s : List Param) : ∀ t : Ty,
    subst_type (encParams N s) (encTy N t) = encTy N (subst_type s t)
  | .TypeParameter x => by
    simp only [encTy, subst_type, ctx_type_encParams]
    cases ctx_type s x <;> simp [encTy]
  | .BagType t => by
    simp only [encTy, subst_type, subst_types, subst_encTy N s t]
  | .TupleType ts => by simp only [encTy, subst_type, subst_encTys N s ts]
  | .SetType t => by simp only [encTy, subst_type, subst_encTy N s t]
  | .MapType k v => by simp only [encTy, subst_type, subst_encTy N s k, subst_encTy N s v]
  | .FunctionType ts t => by
    simp only [encTy, subst_type, subst_encTys N s ts, subst_encTy N s t]
  | .ADTType _ ts => by simp only [encTy, subst_type, subst_encTys N s ts]
  | .RefinementType _ t _ => by simp only [encTy, subst_type, subst_encTy N s t]
  | .PiType ps t => by
    simp only [encTy, subst_type, subst_encParams N s ps, subst_encTy N s t]
  | .SigmaType ps t => by
    simp only [encTy, subst_type, subst_encParams N s ps, subst_encTy N s t, encTys_append, encTys]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .PropType => by simp [encTy, subst_type]
theorem subst_encTys (N : Names) (s : List Param) : ∀ ts : List Ty,
    subst_types (encParams N s) (encTys N ts) = encTys N (subst_types s ts)
  | [] => by simp [encTys, subst_types]
  | t :: ts => by simp only [encTys, subst_types, subst_encTy N s t, subst_encTys N s ts]
theorem subst_encParams (N : Names) (s : List Param) : ∀ ps : List Param,
    subst_params (encParams N s) (encParams N ps) = encTys N (subst_params s ps)
  | [] => by simp [encParams, encTys, subst_params]
  | .Param _ t :: ps => by
    simp only [encParams, encTys, subst_params, subst_encTy N s t, subst_encParams N s ps]
end

/-- The type of the encoding of an annotation, after substitution and erasure. -/
theorem erase_subst_enc (N : Names) (s : List Param) (t : Ty) :
    erase (subst_type (encParams N s) (encTy N t)) = encTy N (erase (subst_type s t)) := by
  rw [subst_encTy, erase_enc]

theorem eraseAll_subst_enc (N : Names) (s : List Param) (ts : List Ty) :
    erase_all (subst_types (encParams N s) (encTys N ts)) = encTys N (erase_all (subst_types s ts)) := by
  rw [subst_encTys, erase_all_enc]

/-! ## Types with an equality -/

theorem ids_fit_congr : ∀ (xs : List Id) {ts us : List Ty}, ts.length = us.length →
    ids_fit xs ts = ids_fit xs us
  | [], _, _, _ => by simp [ids_fit]
  | _ :: _, [], [], _ => rfl
  | _ :: xs, _ :: ts, _ :: us, h => by simp only [ids_fit]; exact ids_fit_congr xs (by simpa using h)
  | _ :: _, [], _ :: _, h | _ :: _, _ :: _, [], h => by simp at h

theorem arity_congr (ss : List ADTSort) (s : Id) {ts us : List Ty} (h : ts.length = us.length) :
    sort_arity_fits ss s ts = sort_arity_fits ss s us := by
  unfold sort_arity_fits; split
  · exact ids_fit_congr _ h
  · rfl

mutual
/-- Whether a type has an equality (`eq_type`) whatever its type parameters stand for: none is read. -/
def groundEq (ss : List ADTSort) (es : List Id) : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType => true
  | .TupleType ts => groundEqs ss es ts
  | .SetType t | .BagType t => groundEq ss es t
  | .MapType k v => groundEq ss es k && groundEq ss es v
  | .ADTType s ts => sort_has_equality ss s || mem_id s es && sort_arity_fits ss s ts && groundEqs ss es ts
  | _ => false
def groundEqs (ss : List ADTSort) (es : List Id) : List Ty → Bool
  | [] => true
  | t :: ts => groundEq ss es t && groundEqs ss es ts
end

mutual
theorem eq_of_groundEq {ss : List ADTSort} {es : List Id} : ∀ t : Ty, groundEq ss es t = true →
    eq_type ss es true t = true
  | .SetType t, h | .BagType t, h => by
    simp only [groundEq, eq_type] at h ⊢; exact eq_of_groundEq t h
  | .TupleType ts, h => by simp only [groundEq, eq_type] at h ⊢; exact eqs_of_groundEqs ts h
  | .MapType k v, h => by
    simp only [groundEq, eq_type, Bool.and_eq_true, Bool.true_and] at h ⊢
    exact ⟨eq_of_groundEq k h.1, eq_of_groundEq v h.2⟩
  | .ADTType s ts, h => by
    simp only [groundEq, eq_type, Bool.or_eq_true, Bool.and_eq_true, Bool.true_and] at h ⊢
    exact h.imp id fun h => ⟨h.1, eqs_of_groundEqs ts h.2⟩
  | .TypeParameter _, h | .FunctionType _ _, h | .RefinementType _ _ _, h
  | .PiType _ _, h | .SigmaType _ _, h | .PropType, h => by simp [groundEq] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by simp [eq_type]
theorem eqs_of_groundEqs {ss : List ADTSort} {es : List Id} : ∀ ts : List Ty,
    groundEqs ss es ts = true → eq_types ss es true ts = true
  | [], _ => by simp [eq_types]
  | t :: ts, h => by
    simp only [groundEqs, eq_types, Bool.and_eq_true] at h ⊢
    exact ⟨eq_of_groundEq t h.1, eqs_of_groundEqs ts h.2⟩
end

section EqType
variable {ss : List ADTSort} {es : List Id}

mutual
/-- A type with an equality has one after substitution: it has no type parameter that the
substitution reads. -/
theorem groundEq_subst (s : List Param) : ∀ t : Ty, groundEq ss es t = true →
    groundEq ss es (subst_type s t) = true
  | .SetType t, h | .BagType t, h => by
    simp only [groundEq, subst_type] at h ⊢; exact groundEq_subst s t h
  | .MapType k v, h => by
    simp only [groundEq, subst_type, Bool.and_eq_true] at h ⊢
    exact ⟨groundEq_subst s k h.1, groundEq_subst s v h.2⟩
  | .TupleType ts, h => by
    simp only [groundEq, subst_type] at h ⊢; exact groundEqs_subst s ts h
  | .ADTType srt ts, h => by
    simp only [groundEq, subst_type, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    rcases h with h | ⟨⟨hm, ha⟩, hts⟩
    · exact .inl h
    · exact .inr ⟨⟨hm, by rw [arity_congr ss srt (substTys_length s ts)]; exact ha⟩, groundEqs_subst s ts hts⟩
  | .TypeParameter _, h | .FunctionType _ _, h | .RefinementType _ _ _, h
  | .PiType _ _, h | .SigmaType _ _, h | .PropType, h => by simp [groundEq] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by
    simp [groundEq, subst_type]
theorem groundEqs_subst (s : List Param) : ∀ ts : List Ty, groundEqs ss es ts = true →
    groundEqs ss es (subst_types s ts) = true
  | [], _ => by simp [groundEqs, subst_types]
  | t :: ts, h => by
    simp only [groundEqs, subst_types, Bool.and_eq_true] at h ⊢
    exact ⟨groundEq_subst s t h.1, groundEqs_subst s ts h.2⟩
end

mutual
theorem groundEq_erase : ∀ t : Ty, groundEq ss es t = true →
    groundEq ss es (erase t) = true
  | .SetType t, h | .BagType t, h => by
    simp only [groundEq, erase] at h ⊢; exact groundEq_erase t h
  | .MapType k v, h => by
    simp only [groundEq, erase, Bool.and_eq_true] at h ⊢
    exact ⟨groundEq_erase k h.1, groundEq_erase v h.2⟩
  | .TupleType ts, h => by
    simp only [groundEq, erase] at h ⊢; exact groundEqs_erase ts h
  | .ADTType srt ts, h => by
    simp only [groundEq, erase, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    rcases h with h | ⟨⟨hm, ha⟩, hts⟩
    · exact .inl h
    · exact .inr ⟨⟨hm, by rw [arity_congr ss srt (eraseAll_length ts)]; exact ha⟩, groundEqs_erase ts hts⟩
  | .TypeParameter _, h | .FunctionType _ _, h | .RefinementType _ _ _, h
  | .PiType _ _, h | .SigmaType _ _, h | .PropType, h => by simp [groundEq] at h
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h
  | .RealType, h | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h => by
    simpa [erase] using h
theorem groundEqs_erase : ∀ ts : List Ty, groundEqs ss es ts = true →
    groundEqs ss es (erase_all ts) = true
  | [], _ => by simp [groundEqs, erase_all]
  | t :: ts, h => by
    simp only [groundEqs, erase_all, Bool.and_eq_true] at h ⊢
    exact ⟨groundEq_erase t h.1, groundEqs_erase ts h.2⟩
end

end EqType

section EqEnc
variable {N : Names} {ss ss' : List ADTSort} {es es' : List Id}

mutual
/-- The encoding of a type with an equality has one in the encoded program, where the sorts with
an equality, or with fields that have one, still do, of the same arities, and the sort of
the encoded bags has an equality. -/
theorem eq_type_encTy (hW : sort_has_equality ss' N.wbag = true)
    (hE : ∀ s, sort_has_equality ss s = true → sort_has_equality ss' s = true)
    (hM : ∀ s, mem_id s es = true → mem_id s es' = true)
    (hA : ∀ s ts, sort_arity_fits ss s ts = true → sort_arity_fits ss' s (encTys N ts) = true) :
    ∀ t : Ty, eq_type ss es true t = true → eq_type ss' es' true (encTy N t) = true
  | .BagType _, _ => by simp [encTy, eq_type, hW]
  | .SetType t, h => by
    simp only [eq_type, encTy] at h ⊢; exact eq_type_encTy hW hE hM hA t h
  | .MapType k v, h => by
    simp only [eq_type, encTy, Bool.and_eq_true, Bool.true_and] at h ⊢
    exact ⟨eq_type_encTy hW hE hM hA k h.1, eq_type_encTy hW hE hM hA v h.2⟩
  | .TupleType ts, h => by
    simp only [eq_type, encTy] at h ⊢; exact eq_types_encTys hW hE hM hA ts h
  | .ADTType srt ts, h => by
    simp only [eq_type, encTy, Bool.or_eq_true, Bool.and_eq_true, Bool.true_and] at h ⊢
    rcases h with h | ⟨⟨hm, ha⟩, hts⟩
    · exact .inl (hE _ h)
    · exact .inr ⟨⟨hM _ hm, hA _ _ ha⟩, eq_types_encTys hW hE hM hA ts hts⟩
  | .FunctionType _ _, h | .RefinementType _ _ _, h
  | .PiType _ _, h | .SigmaType _ _, h | .PropType, h => by simp [eq_type] at h
  | .TypeParameter _, _ | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _
  | .RealType, _ | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by
    simp [encTy, eq_type]
theorem eq_types_encTys (hW : sort_has_equality ss' N.wbag = true)
    (hE : ∀ s, sort_has_equality ss s = true → sort_has_equality ss' s = true)
    (hM : ∀ s, mem_id s es = true → mem_id s es' = true)
    (hA : ∀ s ts, sort_arity_fits ss s ts = true → sort_arity_fits ss' s (encTys N ts) = true) :
    ∀ ts : List Ty, eq_types ss es true ts = true → eq_types ss' es' true (encTys N ts) = true
  | [], _ => by simp [eq_types, encTys]
  | t :: ts, h => by
    simp only [eq_types, encTys, Bool.and_eq_true] at h ⊢
    exact ⟨eq_type_encTy hW hE hM hA t h.1, eq_types_encTys hW hE hM hA ts h.2⟩
end

end EqEnc

/-! ## Bags of elements with an equality -/

section BagsEq
variable (ss : List ADTSort) (es : List Id)

mutual
/-- The elements of the bags in the type have an equality. -/
def bagsEq : Ty → Bool
  | .BagType t => groundEq ss es t && bagsEq t
  | .TupleType ts => bagsEqs ts
  | .SetType t => bagsEq t
  | .MapType k v => bagsEq k && bagsEq v
  | .FunctionType ts t => bagsEqs ts && bagsEq t
  | .ADTType _ ts => bagsEqs ts
  | .RefinementType _ t _ => bagsEq t
  | .PiType ps t => bagsEqPs ps && bagsEq t
  | .SigmaType ps t => bagsEqPs ps && bagsEq t
  | _ => true
def bagsEqs : List Ty → Bool
  | [] => true
  | t :: ts => bagsEq t && bagsEqs ts
def bagsEqPs : List Param → Bool
  | [] => true
  | .Param _ t :: ps => bagsEq t && bagsEqPs ps
end

variable {ss es}

theorem bagsEqs_append : ∀ {ts us : List Ty}, bagsEqs ss es ts = true → bagsEqs ss es us = true →
    bagsEqs ss es (append_types ts us) = true
  | [], _, _, h => by simpa [append_types] using h
  | t :: ts, us, h1, h2 => by
    simp only [bagsEqs, Bool.and_eq_true] at h1
    simp only [append_types, bagsEqs, h1.1, bagsEqs_append h1.2 h2, Bool.and_self]

mutual
theorem bagsEq_subst {s : List Param} (hs : ∀ x u, ctx_type s x = some u → bagsEq ss es u = true) :
    ∀ t : Ty, bagsEq ss es t = true → bagsEq ss es (subst_type s t) = true
  | .TypeParameter x, _ => by
    simp only [subst_type]
    cases h : ctx_type s x with
    | none => simp [bagsEq]
    | some u => exact hs x u h
  | .BagType t, h => by
    simp only [bagsEq, subst_type, Bool.and_eq_true] at h ⊢
    exact ⟨groundEq_subst s t h.1, bagsEq_subst hs t h.2⟩
  | .TupleType ts, h => by simp only [bagsEq, subst_type] at h ⊢; exact bagsEqs_subst hs ts h
  | .SetType t, h => by simp only [bagsEq, subst_type] at h ⊢; exact bagsEq_subst hs t h
  | .MapType k v, h => by
    simp only [bagsEq, subst_type, Bool.and_eq_true] at h ⊢
    exact ⟨bagsEq_subst hs k h.1, bagsEq_subst hs v h.2⟩
  | .FunctionType ts t, h => by
    simp only [bagsEq, subst_type, Bool.and_eq_true] at h ⊢
    exact ⟨bagsEqs_subst hs ts h.1, bagsEq_subst hs t h.2⟩
  | .ADTType _ ts, h => by simp only [bagsEq, subst_type] at h ⊢; exact bagsEqs_subst hs ts h
  | .RefinementType _ t _, h => by simp only [bagsEq, subst_type] at h ⊢; exact bagsEq_subst hs t h
  | .PiType ps t, h => by
    simp only [bagsEq, subst_type, Bool.and_eq_true] at h ⊢
    exact ⟨bagsEqPs_subst hs ps h.1, bagsEq_subst hs t h.2⟩
  | .SigmaType ps t, h => by
    simp only [bagsEq, subst_type, Bool.and_eq_true] at h ⊢
    exact bagsEqs_append (bagsEqPs_subst hs ps h.1) (by simp [bagsEqs, bagsEq_subst hs t h.2])
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by
    simp [bagsEq, subst_type]
theorem bagsEqs_subst {s : List Param} (hs : ∀ x u, ctx_type s x = some u → bagsEq ss es u = true) :
    ∀ ts : List Ty, bagsEqs ss es ts = true → bagsEqs ss es (subst_types s ts) = true
  | [], _ => by simp [bagsEqs, subst_types]
  | t :: ts, h => by
    simp only [bagsEqs, subst_types, Bool.and_eq_true] at h ⊢
    exact ⟨bagsEq_subst hs t h.1, bagsEqs_subst hs ts h.2⟩
theorem bagsEqPs_subst {s : List Param} (hs : ∀ x u, ctx_type s x = some u → bagsEq ss es u = true) :
    ∀ ps : List Param, bagsEqPs ss es ps = true → bagsEqs ss es (subst_params s ps) = true
  | [], _ => by simp [bagsEqs, subst_params]
  | .Param _ t :: ps, h => by
    simp only [bagsEqPs, bagsEqs, subst_params, Bool.and_eq_true] at h ⊢
    exact ⟨bagsEq_subst hs t h.1, bagsEqPs_subst hs ps h.2⟩
end

mutual
theorem bagsEq_erase : ∀ t : Ty, bagsEq ss es t = true → bagsEq ss es (erase t) = true
  | .BagType t, h => by
    simp only [bagsEq, erase, Bool.and_eq_true] at h ⊢
    exact ⟨groundEq_erase t h.1, bagsEq_erase t h.2⟩
  | .TupleType ts, h => by simp only [bagsEq, erase] at h ⊢; exact bagsEqs_erase ts h
  | .SetType t, h => by simp only [bagsEq, erase] at h ⊢; exact bagsEq_erase t h
  | .MapType k v, h => by
    simp only [bagsEq, erase, Bool.and_eq_true] at h ⊢
    exact ⟨bagsEq_erase k h.1, bagsEq_erase v h.2⟩
  | .FunctionType ts t, h => by
    simp only [bagsEq, erase, Bool.and_eq_true] at h ⊢
    exact ⟨bagsEqs_erase ts h.1, bagsEq_erase t h.2⟩
  | .ADTType _ ts, h => by simp only [bagsEq, erase] at h ⊢; exact bagsEqs_erase ts h
  | .RefinementType _ t _, h => by simp only [bagsEq, erase] at h ⊢; exact bagsEq_erase t h
  | .PiType ps t, h => by
    simp only [bagsEq, erase, Bool.and_eq_true] at h ⊢
    exact ⟨bagsEqPs_erase ps h.1, bagsEq_erase t h.2⟩
  | .SigmaType ps t, h => by
    simp only [bagsEq, erase, Bool.and_eq_true] at h ⊢
    exact bagsEqs_append (bagsEqPs_erase ps h.1) (by simp [bagsEqs, bagsEq_erase t h.2])
  | .TypeParameter _, _ | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _
  | .RealType, _ | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .PropType, _ => by simp [bagsEq, erase]
theorem bagsEqs_erase : ∀ ts : List Ty, bagsEqs ss es ts = true → bagsEqs ss es (erase_all ts) = true
  | [], _ => by simp [bagsEqs, erase_all]
  | t :: ts, h => by
    simp only [bagsEqs, erase_all, Bool.and_eq_true] at h ⊢
    exact ⟨bagsEq_erase t h.1, bagsEqs_erase ts h.2⟩
theorem bagsEqPs_erase : ∀ ps : List Param, bagsEqPs ss es ps = true →
    bagsEqs ss es (erase_params ps) = true
  | [], _ => by simp [bagsEqs, erase_params]
  | .Param _ t :: ps, h => by
    simp only [bagsEqPs, bagsEqs, erase_params, Bool.and_eq_true] at h ⊢
    exact ⟨bagsEq_erase t h.1, bagsEqPs_erase ps h.2⟩
end

theorem bagsEqs_of_mem : ∀ {ts : List Ty} {t : Ty}, bagsEqs ss es ts = true → t ∈ ts →
    bagsEq ss es t = true
  | [], _, _, h => by simp at h
  | u :: ts, t, h, hm => by
    simp only [bagsEqs, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hm with rfl | hm
    · exact h.1
    · exact bagsEqs_of_mem h.2 hm

theorem bagsEqs_type_at : ∀ {ts : List Ty} {i : Int} {t : Ty}, bagsEqs ss es ts = true →
    type_at ts i = some t → bagsEq ss es t = true
  | [], _, _, _, h => by simp [type_at] at h
  | u :: ts, i, t, h, ht => by
    simp only [bagsEqs, Bool.and_eq_true] at h
    simp only [type_at] at ht
    split at ht
    · cases ht; exact h.1
    · exact bagsEqs_type_at h.2 ht

end BagsEq

/-! ## The types of the encoder's terms -/

section Blocks
variable {N : Names} {fs' : List FunDef} {cs' : List Constructor} {ss' : List ADTSort}
  {is2 : List Interpretation} {eqv2 : FunctionEquality} {ft2 : FunctionTypes} {gt' : List Instance}
  {sub' c : List Param} {inv bi eq : Id} {A t : Ty}

/-- A leaf of the trees of the elements of the type `t`, of the type argument `A` that is `t` once
substituted. -/
theorem leaf_typed (hS : HasSort N inv bi (.Program fs' cs' ss' is2 eqv2 ft2))
    (hA : erase (subst_type sub' A) = encTy N t)
    (hI : invariant_ok ss' gt' N.bag [encTy N t] = true) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c (.ADT N.leaf [A] []) =
      some (.ADTType N.bag [encTy N t]) := by
  obtain ⟨_, hbag, hleaf⟩ := hS
  simp [type_of, subst_types, erase_all, hA, ctor_sort, hleaf, field_types, hbag, type_of_list, hI,
    sort_has_equality, param_types]

theorem node_typed (hP : HasBags N (.Program fs' cs' ss' is2 eqv2 ft2))
    (hS : HasSort N inv bi (.Program fs' cs' ss' is2 eqv2 ft2))
    (hA : erase (subst_type sub' A) = encTy N t) (he : erase (encTy N t) = encTy N t)
    (hI : invariant_ok ss' gt' N.bag [encTy N t] = true) {a l r : Expr}
    (ha : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c a = some .IntegerType)
    (hl : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c l = some (.ADTType N.bag [encTy N t]))
    (hr : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c r = some (.ADTType N.bag [encTy N t])) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c (.ADT N.node [A] [a, l, r]) =
      some (.ADTType N.bag [encTy N t]) := by
  obtain ⟨_, hnode, _⟩ := hP
  obtain ⟨_, hbag, _⟩ := hS
  rw [type_of]
  simp [subst_types, erase_all, hA, ctor_sort, hnode, field_types, hbag, type_of_list, hI,
    sort_has_equality, param_types, subst_type, zip_params, ctx_type, erase, he, ha, hl, hr]

theorem elem_typed (hP : HasBags N (.Program fs' cs' ss' is2 eqv2 ft2))
    (hS : HasSort N inv bi (.Program fs' cs' ss' is2 eqv2 ft2))
    (hA : erase (subst_type sub' A) = encTy N t) (he : erase (encTy N t) = encTy N t)
    (hI : invariant_ok ss' gt' N.bag [encTy N t] = true) {k m : Expr}
    (hk : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c k = some (encTy N t))
    (hm : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c m = some .IntegerType) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c (.ADT N.elem [A] [k, m]) =
      some (.ADTType N.bag [encTy N t]) := by
  obtain ⟨_, _, helem⟩ := hP
  obtain ⟨_, hbag, _⟩ := hS
  rw [type_of]
  simp [subst_types, erase_all, hA, ctor_sort, helem, field_types, hbag, type_of_list, hI,
    sort_has_equality, param_types, subst_type, zip_params, ctx_type, erase, he, hk, hm]

theorem wrap_typed (hW : HasWrap N eq (.Program fs' cs' ss' is2 eqv2 ft2))
    (hA : erase (subst_type sub' A) = encTy N t) (he : erase (encTy N t) = encTy N t)
    (hE : eq_type ss' (eq_sorts cs' ss' true) true (.ADTType N.bag [encTy N t]) = true) {tr : Expr}
    (htr : type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c tr = some (.ADTType N.bag [encTy N t])) :
    type_of (.Program fs' cs' ss' is2 eqv2 ft2) gt' sub' c (.ADT N.wrap [A] [tr]) =
      some (.ADTType N.wbag [encTy N t]) := by
  obtain ⟨hwrap, hwbag⟩ := hW
  rw [type_of]
  simp [subst_types, erase_all, hA, ctor_sort, hwrap, field_types, hwbag, type_of_list,
    sort_has_equality, param_types, subst_type, zip_params, ctx_type, erase, he, htr, invariant_ok,
    eq_types, hE]

end Blocks

end Inox.Encoded
