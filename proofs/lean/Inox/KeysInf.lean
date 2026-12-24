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

/-- The key type `t` is counted as infinite by every program, whatever its sorts: erased, it is
the type of the integers, of the reals or of the strings. -/
def infKey (t : Ty) : Bool :=
  match erase t with
  | .IntegerType | .RealType | .StringType => true
  | _ => false

theorem infKey_congr {t t' : Ty} (h : erase t = erase t') : infKey t = infKey t' := by
  simp only [infKey, h]

/-- A key type of `infKey` is counted as infinite. -/
theorem keysInf_of_infKey {P : Program} {t : Ty} (h : infKey t = true) : keysInf P t = true := by
  cases P with
  | Program fs cs ss is fe ft =>
  simp only [infKey] at h
  simp only [keysInf]
  revert h
  generalize erase t = u
  intro h
  cases u <;> simp only [reduceCtorEq] at h <;> simp [count_upto]

end Inox.Semantics
