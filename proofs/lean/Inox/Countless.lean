/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.KeysInf
public import Inox.CountBridge
import all Inox.Semantics

@[expose] public section

/-!
# Types that every program counts as infinite

`countless` says it of a type without its program, from its integers, reals, strings and type parameters:
the program counts the keys of maps of such a type as infinite (`keysInf_countless`).
-/

namespace Inox.Semantics


mutual
/-- Types that the program counts as infinite whatever its sorts and constructors: integers,
reals, strings and type parameters, and the tuples, sets and maps of a part of such a type
(`count_upto_countless`). -/
def countless : Ty → Bool
  | .IntegerType | .RealType | .StringType | .TypeParameter _ => true
  | .TupleType Ts => countlessAny Ts
  | .SetType T => countless T
  | .MapType K W => countless K || countless W
  | .RefinementType _ T _ => countless T
  | _ => false

/-- Some type of the list is `countless`. -/
def countlessAny : List Ty → Bool
  | [] => false
  | T :: Ts => countless T || countlessAny Ts
end

mutual
theorem count_upto_countless (ss : List ADTSort) (cs : List Constructor) (k c : Int) :
    ∀ T : Ty, countless T = true → count_upto ss cs k c (erase T) = none
  | .IntegerType, _ | .RealType, _ | .StringType, _ | .TypeParameter _, _ => by
    simp [erase, count_upto]
  | .TupleType Ts, h => by
    simp only [countless] at h
    simp only [erase]; rw [count_upto]
    exact count_product_countless ss cs k c Ts h
  | .SetType T, h => by
    simp only [countless] at h
    simp only [erase]; rw [count_upto]
    rw [count_upto_countless ss cs k c T h]
  | .MapType K W, h => by
    simp only [countless, Bool.or_eq_true] at h
    simp only [erase]; rw [count_upto]
    rcases h with h | h
    · rw [count_upto_countless ss cs k c K h]
    · split
      · rw [count_upto_countless ss cs k c W h]
      · rfl
  | .RefinementType _ T _, h => by
    simp only [countless] at h
    simp only [erase]
    exact count_upto_countless ss cs k c T h
  | .BooleanType, h | .UnitType, h | .CharType, h | .BVType _ _, h | .FPType _ _, h
  | .RoundingModeType, h | .BagType _, h | .FunctionType _ _, h | .ADTType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by simp [countless] at h

theorem count_product_countless (ss : List ADTSort) (cs : List Constructor) (k c : Int) :
    ∀ Ts : List Ty, countlessAny Ts = true → count_product ss cs k c (erase_all Ts) = none
  | [], h => by simp [countlessAny] at h
  | T :: Ts, h => by
    simp only [countlessAny, Bool.or_eq_true] at h
    simp only [erase_all]; rw [count_product]
    rcases h with h | h
    · rw [count_upto_countless ss cs k c T h]
    · split
      · rw [count_product_countless ss cs k c Ts h]
      · rfl
end

/-- The program counts a `countless` type of keys as infinite. -/
theorem keysInf_countless {P : Program} {T : Ty} (h : countless T = true) : keysInf P T = true := by
  cases P; simp [keysInf, bounded_count_none fun k => count_upto_countless _ _ k _ T h]

mutual
/-- `count_upto_countless` of a type that is not erased. -/
theorem count_upto_countless_of (ss : List ADTSort) (cs : List Constructor) (k c : Int) :
    ∀ T : Ty, countless T = true → count_upto ss cs k c T = none
  | .IntegerType, _ | .RealType, _ | .StringType, _ | .TypeParameter _, _
  | .RefinementType _ _ _, _ => by simp [count_upto]
  | .TupleType Ts, h => by
    simp only [countless] at h
    rw [count_upto]
    exact count_product_countless_of ss cs k c Ts h
  | .SetType T, h => by
    simp only [countless] at h
    rw [count_upto]
    rw [count_upto_countless_of ss cs k c T h]
  | .MapType K W, h => by
    simp only [countless, Bool.or_eq_true] at h
    rw [count_upto]
    rcases h with h | h
    · rw [count_upto_countless_of ss cs k c K h]
    · split
      · rw [count_upto_countless_of ss cs k c W h]
      · rfl
  | .BooleanType, h | .UnitType, h | .CharType, h | .BVType _ _, h | .FPType _ _, h
  | .RoundingModeType, h | .BagType _, h | .FunctionType _ _, h | .ADTType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by simp [countless] at h

theorem count_product_countless_of (ss : List ADTSort) (cs : List Constructor) (k c : Int) :
    ∀ Ts : List Ty, countlessAny Ts = true → count_product ss cs k c Ts = none
  | [], h => by simp [countlessAny] at h
  | T :: Ts, h => by
    simp only [countlessAny, Bool.or_eq_true] at h
    rw [count_product]
    rcases h with h | h
    · rw [count_upto_countless_of ss cs k c T h]
    · split
      · rw [count_product_countless_of ss cs k c Ts h]
      · rfl
end

/-- The program counts a type of keys as infinite where its erasure is `countless`. -/
theorem keysInf_of_erase {P : Program} {t T : Ty} (h : erase t = T) (hc : countless T = true) :
    keysInf P t = true := by
  cases P; simp [keysInf, h, bounded_count_none fun k => count_upto_countless_of _ _ k _ T hc]

end Inox.Semantics
