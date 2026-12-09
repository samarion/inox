/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.LamCodes
import Inox.Joined.Mk
import Inox.Joined.PropLink

/-!
# The integers of extensionally equal function values

Where the program compares functions by their values, the link codes the closures of parameters of
integers and Booleans whose values are integers, Booleans or bit-vectors (`ABase`) by their classes
of closures with the same values (`lamCode`, `linkCode`): two of them, of parameters of the same
types, have the same code exactly when they are extensionally equal (`lamCode_eq_of_ext`,
`ext_of_lamCode_eq`). The query has them as closures `mkClo h ps j` of the code `j`, whose integers
differ where the functions `h` or the codes do (`trV_mkClo_ne`). This gives the hypotheses of
`plow_sound` on the extensional equalities (`extP_mk`, `extN_mk`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes
open Inox.Lowered (mkClo fnParams LK)

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]
variable {O : Oracle} {P : Program}

theorem lamNorm_abase (hO : O.Sound) {As : List Ty} {v : Value} (hv : ABase O P As v) :
    ABase O P As (lamNorm P v) :=
  ⟨hv.1, (ptypes_lamNorm P v).trans hv.2.1, fun vs hvs a ha =>
    hv.2.2 vs hvs a ((apply_lamNorm hO P v vs a).2 ha)⟩

theorem alike_lamNorm (hO : O.Sound) {As : List Ty} {v w : Value}
    (h : Alike O P noEnv As v w) : Alike O P noEnv As (lamNorm P v) (lamNorm P w) := by
  intro vs hvs
  rcases h vs hvs with ⟨h1, h2⟩ | ⟨a, b, ha, hb, he⟩
  · exact .inl ⟨fun a ha => h1 a ((apply_lamNorm hO P v vs a).2 ha),
      fun a ha => h2 a ((apply_lamNorm hO P w vs a).2 ha)⟩
  · exact .inr ⟨a, b, (apply_lamNorm hO P v vs a).1 ha, (apply_lamNorm hO P w vs b).1 hb, he⟩

/-- Extensionally equal closures of `ABase` of the same types have the same code. -/
theorem lamCode_eq_of_ext (hO : O.Sound) (hE : IsExt P) {As : List Ty} {v w : Value}
    (hv : ABase O P As v) (hw : ABase O P As w) (h : O.ext_equal P v w = true) :
    lamCode O P v = lamCode O P w := by
  have hAs := intOrBool_base hv.1
  have a1 := alike_of_ext_equal hO hE hAs hv.2.1 hv.2.2 h
  have a2 := alike_symm hO hv.2.2 a1
  have hs : ASame O P (lamNorm P v) (lamNorm P w) :=
    .step ⟨As, lamNorm_abase hO hv, lamNorm_abase hO hw, alike_lamNorm hO a1,
      alike_lamNorm hO a2⟩
  unfold lamCode linkCode
  rw [if_pos ⟨hE, As, lamNorm_abase hO hv⟩, if_pos ⟨hE, As, lamNorm_abase hO hw⟩, arep_eq hs]

/-- Closures of `ABase` of the same types with the same code are extensionally equal. -/
theorem ext_of_lamCode_eq (hO : O.Sound) (hE : IsExt P) {As : List Ty} {v w : Value}
    (hv : ABase O P As v) (hw : ABase O P As w) (h : lamCode O P v = lamCode O P w) :
    O.ext_equal P v w = true := by
  have hAs := intOrBool_base hv.1
  -- the two have the same values at the arguments of the types `As`
  have hR : ∀ vs, O.have_types P noEnv vs As = true → ∀ r, Has O P v vs r ↔ Has O P w vs r := by
    intro vs hvs r
    rcases codesBeh_lamCode hO P h with rfl | ⟨As', -, hpu, -, hR⟩ | hR
    · exact Iff.rfl
    · have : As' = As := Option.some.inj (hpu.symm.trans hv.2.1)
      subst this
      exact hR vs hvs r
    · exact hR vs r
  have hpv := hv.2.1
  have hpw := hw.2.1
  cases v <;> simp only [ptypes, reduceCtorEq] at hpv
  cases w <;> simp only [ptypes, reduceCtorEq] at hpw
  rename_i ps b env ps' b' env'
  rw [ext_equal_closure hO hE]
  intro vs hvs
  rw [Option.some.inj hpv, have_types_base hO env noEnv hAs] at hvs
  by_cases hx : ∃ a, Has O P (.ClosureV ps b env) vs a
  · obtain ⟨a, ha⟩ := hx
    refine .inr ⟨a, a, ha, (hR vs hvs a).1 ha, ?_⟩
    exact (ext_equal_base hO (hv.2.2 vs hvs a ha) a).2
      ((value_eq_base hO (hv.2.2 vs hvs a ha) a).1.2 rfl)
  · exact .inl ⟨fun a ha => hx ⟨a, ha⟩, fun a ha => hx ⟨a, (hR vs hvs a).2 ha⟩⟩

/-- Closures `mkClo` of distinct functions or codes have distinct integers. -/
theorem trV_mkClo_ne {D : List Data} {h h' : Id} {ps qs : List Param} {j k : Int}
    (hne : ¬(h = h' ∧ j = k)) : trV D (mkClo h ps j) ≠ trV D (mkClo h' qs k) := by
  intro he
  have hc : funCode (mkClo h ps j) = funCode (mkClo h' qs k) := by
    simp only [mkClo, trV] at he
    injection he
  exact hne (mkClo_same (funCode_eq_iff.1 hc))

/-- How the link relates function values of the kinds of function values that it compares to those
of the query: the closure of the function of the kind on the code, where the value is of `ABase`
at the types `As h` of the parameters of the function `h`. -/
def RelMk (O : Oracle) (P : Program) (As : Id → List Ty) (k : LK) (v v' : Value) : Prop :=
  ∃ h n, k = .fn h n ∧ v' = mkClo h (fnParams n) (lamCode O P v) ∧ ABase O P (As h) v

theorem extP_mk (hO : O.Sound) (hE : IsExt P) {As : Id → List Ty} {D : List Data} {k : LK}
    {v w v' w' : Value} (hv : RelMk O P As k v v') (hw : RelMk O P As k w w')
    (h : O.ext_equal P v w = true) : trV D v' = trV D w' := by
  obtain ⟨g, n, rfl, rfl, hv⟩ := hv
  obtain ⟨g', n', he, rfl, hw⟩ := hw
  cases he
  rw [lamCode_eq_of_ext hO hE hv hw h]

theorem extN_mk (hO : O.Sound) (hE : IsExt P) {As : Id → List Ty} {D : List Data} {k k' : LK}
    {v w v' w' : Value} (hv : RelMk O P As k v v') (hw : RelMk O P As k' w w')
    (h : O.ext_equal P v w = false) : trV D v' ≠ trV D w' := by
  obtain ⟨g, n, rfl, rfl, hv⟩ := hv
  obtain ⟨g', n', rfl, rfl, hw⟩ := hw
  refine trV_mkClo_ne fun ⟨hg, hc⟩ => ?_
  subst hg
  rw [ext_of_lamCode_eq hO hE hv hw hc] at h
  cases h

end Inox.Joined
