/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.LamRen
import Inox.Joined.ClassKinds

/-!
# The codes of lambdas that are the same up to the names of their parameters

Where the program compares functions by their values, the closures of a lambda and of its
renaming (`lamRen`) in the same environment have the same results at the same arguments
(`apply_lamRen`), so one code (`relK_lamRen`).
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false
open Inox.Semantics Inox.Bridge

variable [Inox.Bridge.FunTyping]
variable {O : Oracle} {P : Program}

/-- The closure of a lambda in an environment is related as the closure of its renaming in the
same environment is, where the program compares functions by their values. -/
theorem relK_lamRen (hO : O.Sound) (hE : IsExt P) {ps ps' : List Param} {b b' : Expr}
    (h : lamRen ps b ps' b' = true) {tys : List TypeBinding} {vars : List Binding}
    {Tk : Inox.Lowered.LK → Ty} {k : Inox.Lowered.LK} {v' : Value}
    (hr : RelK O P Tk k (.ClosureV ps' b' (capture (.Env tys vars) (.Lambda ps' b'))) v') :
    RelK O P Tk k (.ClosureV ps b (capture (.Env tys vars) (.Lambda ps b))) v' := by
  obtain ⟨hpt, hfr⟩ := lamRen_spec h
  have hv : ∀ x ∈ capsOf ps b,
      lookup_var (sort_bindings (trim_vars (.Lambda ps b) [] vars)) x =
        lookup_var (sort_bindings (trim_vars (.Lambda ps' b') [] vars)) x := fun x hx => by
    rw [Inox.Canon.lookup_sort_trim (hfr x hx).1, Inox.Canon.lookup_sort_trim (hfr x hx).2]
  have hR : ∀ xs r, Has O P (.ClosureV ps b (capture (.Env tys vars) (.Lambda ps b))) xs r ↔
      Has O P (.ClosureV ps' b' (capture (.Env tys vars) (.Lambda ps' b'))) xs r := by
    intro xs r
    simp only [capture]
    exact ⟨fun ⟨m, hm⟩ => ⟨m, (apply_lamRen hO h hv xs r).1 hm⟩,
      fun ⟨m, hm⟩ => ⟨m, (apply_lamRen hO h hv xs r).2 hm⟩⟩
  obtain ⟨rfl, hc, hT, hb⟩ := hr
  have hp : ptypes O (.ClosureV ps b (capture (.Env tys vars) (.Lambda ps b))) =
      ptypes O (.ClosureV ps' b' (capture (.Env tys vars) (.Lambda ps' b'))) := by
    simp only [ptypes, capture, env_types, hpt]
  obtain ⟨hA, hcs⟩ := extV_of_same hO hE hT hb hc ⟨_, _, _, rfl⟩ hp hR
  exact ⟨by rw [chainCodeT_eq hcs], ⟨_, _, _, rfl⟩, hT, hA⟩

end Inox.Joined
