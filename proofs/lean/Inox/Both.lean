/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Semantics

/-!
# Two answers in any order

`both a b` is whether two answers are `true`, `false` as soon as one of them is `false`: which
results it has (`both_eq_ok`), where both answers are Booleans (`both_ok`), and that it doesn't
depend on the order of the answers (`both_comm`).
-/

namespace Inox

open Inox.Semantics

@[simp] theorem both_ok (x y : Bool) : both (.Ok x) (.Ok y) = .Ok (x && y) := by
  cases x <;> cases y <;> rfl

@[simp] theorem both_true (b : Result Bool) : both (.Ok true) b = b := rfl

@[simp] theorem both_false (b : Result Bool) : both (.Ok false) b = .Ok false := rfl

theorem both_comm (a b : Result Bool) : both a b = both b a := by
  rcases a with (_ | _) | _ | _ <;> rcases b with (_ | _) | _ | _ <;> rfl

@[simp] theorem both_false_right (a : Result Bool) : both a (.Ok false) = .Ok false := by
  rw [both_comm]; rfl

/-- Both answers are `true`, or one of them is `false`. -/
theorem both_eq_ok {a b : Result Bool} {r : Bool} :
    both a b = .Ok r ↔ r = true ∧ a = .Ok true ∧ b = .Ok true ∨
      r = false ∧ (a = .Ok false ∨ b = .Ok false) := by
  rcases a with (_ | _) | _ | _ <;> rcases b with (_ | _) | _ | _ <;> cases r <;> simp [both]

theorem both_eq_true {a b : Result Bool} : both a b = .Ok true ↔ a = .Ok true ∧ b = .Ok true := by
  simp [both_eq_ok]

theorem both_eq_false {a b : Result Bool} :
    both a b = .Ok false ↔ a = .Ok false ∨ b = .Ok false := by
  simp [both_eq_ok]

/-- What `both` keeps of its answers where it isn't out of fuel: each of them, or that the other
is `false`. -/
theorem both_ne_fuel {a b : Result Bool} (h : both a b ≠ .OutOfFuel) :
    a = .Ok false ∨ b = .Ok false ∨ a ≠ .OutOfFuel ∧ b ≠ .OutOfFuel := by
  rcases a with (_ | _) | _ | _ <;> rcases b with (_ | _) | _ | _ <;> simp_all [both]

end Inox
