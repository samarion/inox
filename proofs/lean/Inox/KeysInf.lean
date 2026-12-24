/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Semantics
import all Inox.Semantics

@[expose] public section

/-!
# Key types that the semantics counts as infinite

Two maps whose keys are all the values of a finite key type are equal when they agree at every
key, whatever their defaults (`keys_cover`). Where the program counts the key type as infinite
(`keysInf`), the defaults are compared as before (`keys_cover_keysInf`).
-/

namespace Inox.Semantics

/-- The program counts the type `t` of keys as infinite, so that the keys of no two maps cover
it. -/
def keysInf (P : Program) (t : Ty) : Bool :=
  match P with
  | .Program _ cs ss _ _ _ => (count_upto ss cs (sort_count ss + 1) 1 (erase t)).isNone

theorem keysInf_erase {P : Program} {t t' : Ty} (h : erase t = erase t') :
    keysInf P t = keysInf P t' := by
  cases P; simp only [keysInf, h]

/-- The keys of maps never cover a type that the program counts as infinite. -/
theorem keys_cover_keysInf {O : Oracle} {P : Program} {n : Int} {t : Ty}
    (h : keysInf P t = true) (xs ys : List MapEntry) : keys_cover O P n t xs ys = .Ok false := by
  cases P with
  | Program fs cs ss is fe ft =>
  simp only [keysInf, Option.isNone_iff_eq_none] at h
  simp only [keys_cover, h]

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
  cases P; simp [keysInf, count_upto_countless _ _ _ _ T h]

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
  cases P; simp [keysInf, h, count_upto_countless_of _ _ _ _ T hc]

end Inox.Semantics
