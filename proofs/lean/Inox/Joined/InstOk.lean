/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Semantics

/-!
# Lists of instances that `instances-ok` accepts

Each instance of a list that `instances-ok` accepts is accepted alone (`instances_ok_mem`).
-/

namespace Inox.Joined

open Inox.Semantics

theorem instances_ok_mem {P : Program} {gt : List Instance} : ∀ {insts : List Instance},
    instances_ok P gt insts = true → ∀ i ∈ insts, instances_ok P gt [i] = true
  | [], _, _, hi => by cases hi
  | i :: rest, h, j, hj => by
    simp only [instances_ok, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hj with rfl | hj
    · cases j
      simp only [instances_ok, Bool.and_true]
      exact h.1
    · exact instances_ok_mem h.2 j hj

end Inox.Joined
