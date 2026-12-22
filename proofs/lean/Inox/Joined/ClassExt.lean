/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.ClassClo
import Inox.Joined.ClassLower
import Inox.Joined.LamTCongr
import Inox.Joined.IbValues
import Inox.Joined.PropCodes

/-!
# Classes of functions of integers and Booleans

Closures of parameters of integers and Booleans whose values at such arguments are integers or
Booleans are related at their type (`TR.fo`) where the second has eventually the value of the
first on each argument (`tr_fo_ib`). So two such closures with the same values on these
arguments, either way, are of one step of a class; and closures of one class have the same values
there (`csame_ib_has`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {O : Oracle} {P : Program}

/-- Values related at an integer or the Boolean type, at any level, are one such value. -/
theorem trk_ib {j : Nat} {T : Ty} (hT : intOrBool T = true) {a b : Value}
    (h : TRk O P j T a b) : b = a ∧ IBV T a := by
  rw [trk_def] at h
  cases h with
  | base hb => exact ⟨rfl, ibv_of_baseV hT hb⟩
  | perm _ ha hb hc =>
    have ha' : baseV T a = true := by
      cases T <;> simp only [intOrBool, Bool.false_eq_true] at hT <;> simpa only [valTy] using ha
    have hxy : a = b := by
      cases T <;> simp only [intOrBool, Bool.false_eq_true] at hT <;>
        (cases a <;> simp [valTy, baseV] at ha) <;> (cases b <;> simp [valTy, baseV] at hb) <;>
        simp_all [canonP]
    subst hxy
    exact ⟨rfl, ibv_of_baseV hT ha'⟩
  | _ => first | simp_all [intOrBool]

/-- Members of a class at the integer or the Boolean type are the same. -/
theorem csame_ib_eq {U : Ty} (hU : intOrBool U = true) {a b : Value} (h : CSame O P U a b) :
    a = b :=
  csame_plain h (.inl (by
    have hv := tr_valTy (csame_self h).1
    cases U <;> simp only [intOrBool, Bool.false_eq_true] at hU <;>
      cases a <;> simp [valTy, baseV] at hv <;> simp [Plain]))

/-- Closures of one class at a type of parameters of integers and Booleans and of results of
integers or Booleans have the same values on such arguments. -/
theorem csame_ib_has (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') {As : List Ty} {U : Ty}
    (hU : intOrBool U = true) {f g : Value} (h : CSame O P (.FunctionType As U) f g)
    {xs : List Value} (hxs : List.Forall₂ IBV As xs) (r : Value) :
    (∃ n, apply O P true n f xs = .Ok r) ↔ (∃ m, apply O P true m g xs = .Ok r) := by
  obtain ⟨h1, h2⟩ := csame_apply_fun hO hTW (trl_of_ibv hxs) h
  refine ⟨fun ⟨n, ha⟩ => ?_, fun ⟨n, ha⟩ => ?_⟩
  · obtain ⟨m, b, hb, hab⟩ := h1 n r ha
    exact ⟨m, by rwa [← csame_ib_eq hU hab] at hb⟩
  · obtain ⟨m, b, hb, hab⟩ := h2 n r ha
    exact ⟨m, by rwa [csame_ib_eq hU hab] at hb⟩

end Inox.Joined
