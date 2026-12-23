/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Semantics

/-!
# Declared types without their refinements

Erasing the refinements of a declared type keeps it declared (`declared_erase`).
-/

namespace Inox.Semantics

section
variable (ss : List ADTSort)

theorem declared_types_append : ∀ {ts us : List Ty}, declared_types ss ts = true →
    declared_types ss us = true → declared_types ss (append_types ts us) = true
  | [], _, _, hu => hu
  | t :: ts, us, ht, hu => by
    simp only [declared_types, Bool.and_eq_true] at ht
    show (declared_type ss t && declared_types ss (append_types ts us)) = true
    simp [ht.1, declared_types_append ht.2 hu]

theorem declared_types_mem : ∀ {ts : List Ty}, declared_types ss ts = true →
    ∀ t ∈ ts, declared_type ss t = true
  | [], _, _, h => by simp at h
  | u :: ts, h, t, ht => by
    simp only [declared_types, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ht with rfl | ht
    · exact h.1
    · exact declared_types_mem h.2 t ht

theorem declared_types_of_mem : ∀ {ts : List Ty}, (∀ t ∈ ts, declared_type ss t = true) →
    declared_types ss ts = true
  | [], _ => rfl
  | u :: ts, h => by
    simp only [declared_types, Bool.and_eq_true]
    exact ⟨h u List.mem_cons_self, declared_types_of_mem fun t ht => h t (List.mem_cons_of_mem _ ht)⟩

theorem declared_param_types : ∀ {ps : List Param}, declared_params ss ps = true →
    declared_types ss (param_types ps) = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [declared_params, Bool.and_eq_true] at h
    show (declared_type ss t && declared_types ss (param_types ps)) = true
    simp [h.1, declared_param_types h.2]

theorem same_arity_erase : ∀ (xs : List Id) (ts : List Ty), same_arity xs (erase_all ts) = same_arity xs ts
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | _ :: xs, _ :: ts => same_arity_erase xs ts

theorem same_arity_subst (s : List Param) : ∀ (xs : List Id) (ts : List Ty),
    same_arity xs (subst_types s ts) = same_arity xs ts
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | _ :: xs, _ :: ts => same_arity_subst s xs ts

mutual
/-- Erasing the refinements of a declared type keeps it declared. -/
theorem declared_erase : ∀ (t : Ty), declared_type ss t = true → declared_type ss (erase t) = true
  | .TupleType ts, h => declared_erase_all ts h
  | .SetType u, h => declared_erase u h
  | .BagType u, h => declared_erase u h
  | .MapType u w, h => by
    simp only [declared_type, Bool.and_eq_true] at h
    show (declared_type ss (erase u) && declared_type ss (erase w)) = true
    simp [declared_erase u h.1, declared_erase w h.2]
  | .FunctionType ts u, h => by
    simp only [declared_type, Bool.and_eq_true] at h
    show (declared_types ss (erase_all ts) && declared_type ss (erase u)) = true
    simp [declared_erase_all ts h.1, declared_erase u h.2]
  | .ADTType s ts, h => by
    simp only [declared_type, Bool.and_eq_true] at h
    simp only [erase, declared_type, same_arity_erase, Bool.and_eq_true]
    exact ⟨h.1, declared_erase_all ts h.2⟩
  | .RefinementType _ u _, h => declared_erase u h
  | .PiType ps u, h => by
    simp only [declared_type, Bool.and_eq_true] at h
    show (declared_types ss (erase_params ps) && declared_type ss (erase u)) = true
    simp [declared_erase_params ps h.1, declared_erase u h.2]
  | .SigmaType ps u, h => by
    simp only [declared_type, Bool.and_eq_true] at h
    show declared_types ss (append_types (erase_params ps) [erase u]) = true
    exact declared_types_append ss (declared_erase_params ps h.1)
      (by simp [declared_types, declared_erase u h.2])
  | .PropType, h => h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ => rfl

theorem declared_erase_all : ∀ (ts : List Ty), declared_types ss ts = true →
    declared_types ss (erase_all ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [declared_types, Bool.and_eq_true] at h
    show (declared_type ss (erase t) && declared_types ss (erase_all ts)) = true
    simp [declared_erase t h.1, declared_erase_all ts h.2]

theorem declared_erase_params : ∀ (ps : List Param), declared_params ss ps = true →
    declared_types ss (erase_params ps) = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [declared_params, Bool.and_eq_true] at h
    show (declared_type ss (erase t) && declared_types ss (erase_params ps)) = true
    simp [declared_erase t h.1, declared_erase_params ps h.2]
end

end

end Inox.Semantics
