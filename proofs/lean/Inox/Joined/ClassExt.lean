/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.ClassClo
import Inox.Joined.LamTCongr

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
  cases T <;> simp only [intOrBool, Bool.false_eq_true] at hT <;> cases h <;>
    exact ⟨rfl, ibv_of_baseV (by rfl) ‹_›⟩

/-- Closures related at a type of parameters of integers and Booleans and of results of
integers or Booleans: the second has eventually the value of the first on each such argument. -/
theorem tr_ib_has (hO : O.Sound) {As : List Ty} {U : Ty} (hU : intOrBool U = true) {f g : Value}
    (h : TR O P (.FunctionType As U) f g) {xs : List Value} (hxs : List.Forall₂ IBV As xs)
    {n : Int} {r : Value} (ha : apply O P true n f xs = .Ok r) :
    ∃ m, apply O P true m g xs = .Ok r := by
  obtain ⟨N, r', hr, hN⟩ := tr_apply (n := n) (fun _ => tr_congr hO (n - 1)) h (trl_of_ibv hxs) r ha
  obtain ⟨rfl, -⟩ := tr_scalar hr (by cases U <;> simp_all [intOrBool])
  exact ⟨N, hN N le_rfl⟩

/-- Closures of one class at a type of parameters of integers and Booleans and of results of
integers or Booleans have the same values on such arguments. -/
theorem csame_ib_has (hO : O.Sound) {As : List Ty} {U : Ty} (hU : intOrBool U = true)
    {f g : Value} (h : CSame O P (.FunctionType As U) f g) {xs : List Value}
    (hxs : List.Forall₂ IBV As xs) (r : Value) :
    (∃ n, apply O P true n f xs = .Ok r) ↔ (∃ m, apply O P true m g xs = .Ok r) := by
  induction h with
  | step h => exact ⟨fun ⟨n, ha⟩ => tr_ib_has hO hU h.1 hxs ha,
      fun ⟨n, ha⟩ => tr_ib_has hO hU h.2.1 hxs ha⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

end Inox.Joined
