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

/-- The program counts the type `t` of keys as infinite: it has more values than the largest
32-bit integer, or infinitely many, so that the keys of no two maps cover it. -/
def keysInf (P : Program) (t : Ty) : Bool :=
  match P with
  | .Program _ cs ss _ _ _ =>
    match count_upto ss cs (sort_count ss + 1) 2147483648 (erase t) with
    | none => true
    | some c => decide (2147483647 < c)

theorem keysInf_erase {P : Program} {t t' : Ty} (h : erase t = erase t') :
    keysInf P t = keysInf P t' := by
  cases P; simp only [keysInf, h]

/-- The keys of maps never cover a type that the program counts as infinite. -/
theorem keys_cover_keysInf {O : Oracle} {P : Program} {n : Int} {t : Ty}
    (h : keysInf P t = true) (xs ys : List MapEntry) : keys_cover O P n t xs ys = .Ok false := by
  cases P with
  | Program fs cs ss is fe ft =>
  simp only [keysInf] at h
  simp only [keys_cover]
  split
  · rfl
  · next c hc =>
    rw [hc] at h
    simp only [decide_eq_true_eq] at h
    rw [dite_eq_right_of_eq_false (by simp; omega)]

end Inox.Semantics
