/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.ClassClo
import Inox.Joined.ClassLower
import Inox.Joined.LamTCongr
import Inox.Joined.LamExtCodes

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

/-- Closures of one class at a type of parameters of integers and Booleans and of results of
integers or Booleans have the same values on such arguments. -/
theorem csame_ib_has (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') {As : List Ty} {U : Ty}
    (hU : intOrBool U = true) {f g : Value} (h : CSame O P (.FunctionType As U) f g)
    {xs : List Value} (hxs : List.Forall₂ IBV As xs) (r : Value) :
    (∃ n, apply O P true n f xs = .Ok r) ↔ (∃ m, apply O P true m g xs = .Ok r) := by
  have hp : ∀ {a b : Value}, CSame O P U a b → a = b := fun {a b} hab => csame_plain hab (.inl (by
    have hv := tr_valTy (csame_self hab).1
    cases U <;> simp only [intOrBool, Bool.false_eq_true] at hU <;>
      cases a <;> simp [valTy, baseV] at hv <;> simp [Plain]))
  obtain ⟨h1, h2⟩ := csame_apply_fun hO hTW (trl_of_ibv hxs) h
  refine ⟨fun ⟨n, ha⟩ => ?_, fun ⟨n, ha⟩ => ?_⟩
  · obtain ⟨m, b, hb, hab⟩ := h1 n r ha
    exact ⟨m, by rwa [← hp hab] at hb⟩
  · obtain ⟨m, b, hb, hab⟩ := h2 n r ha
    exact ⟨m, by rwa [hp hab] at hb⟩

/-- A closure of parameters of the integer and Boolean types `As`, whose values at such arguments
are of the integer or Boolean type `U`. -/
def IbFun (O : Oracle) (P : Program) (As : List Ty) (U : Ty) (v : Value) : Prop :=
  (∃ ps b e, v = .ClosureV ps b e) ∧ ptypes O v = some As ∧
    ∀ xs, List.Forall₂ IBV As xs → ∀ a, Has O P v xs a → IBV U a

theorem baseV_of_ibv {U : Ty} {a : Value} (h : IBV U a) : BaseV a := by
  cases U <;> cases a <;> simp_all [IBV, BaseV]

/-- A closure and a value of its class at a type of functions of integers and Booleans to integers
or Booleans have eventually the same values at such arguments (`IbAgree`). -/
theorem ibAgree_of_csame (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') {Ts : List Ty} {U : Ty} (hU : intOrBool U = true)
    {u d : Value} (hu : ∃ ps b e, u = .ClosureV ps b e)
    (h : d = u ∨ CSame O P (.FunctionType Ts U) d u) : IbAgree O P Ts u d := by
  have ev : ∀ {f : Value} {xs : List Value} {r : Value}, Inox.Bridge.Has O P f xs r →
      ∃ N, ∀ m, N ≤ m → apply O P true m f xs = .Ok r := fun ⟨N, hN⟩ =>
    ⟨N, fun m hm => (apply_mono_all hO hm _ _).ok hN⟩
  rcases h with rfl | h
  · exact ⟨hu, fun n xs r _ hr => ev ⟨n, hr⟩, fun n xs r _ hr => ev ⟨n, hr⟩⟩
  · refine ⟨clo_of_tr_fn (csame_self h).1, fun n xs r hxs hr => ev ?_, fun n xs r hxs hr => ev ?_⟩
    · exact (csame_ib_has hO hTW hU h hxs r).2 ⟨n, hr⟩
    · exact (csame_ib_has hO hTW hU h hxs r).1 ⟨n, hr⟩

section
variable (hO : O.Sound)
include hO

/-- Closures of `IbFun` where the second has each value of the first on arguments of their
types are related at their type. -/
theorem tr_ibfun {As : List Ty} {U : Ty} (hAs : ∀ T ∈ As, intOrBool T = true) {f g : Value}
    (hf : IbFun O P As U f) (hg : IbFun O P As U g)
    (hfg : ∀ xs, List.Forall₂ IBV As xs → ∀ a, Inox.Bridge.Has O P f xs a →
      Inox.Bridge.Has O P g xs a) :
    TR O P (.FunctionType As U) f g :=
  tr_fo_ib hAs (fun n xs r hxs hr => hf.2.2 xs hxs r ⟨n, hr⟩)
    (fun n xs r hxs hr => by
      obtain ⟨m, hm⟩ := hfg xs hxs r ⟨n, hr⟩
      exact ⟨m, fun m' hm' => (apply_mono_all hO hm' _ xs).ok hm⟩) hf.1 hg.1

/-- Closures of `IbFun` with the same values on arguments of their types are of one class at their
type. -/
theorem csame_of_has {As : List Ty} {U : Ty} (hAs : ∀ T ∈ As, intOrBool T = true) {v w : Value}
    (hv : IbFun O P As U v) (hw : IbFun O P As U w)
    (h : ∀ xs, List.Forall₂ IBV As xs → ∀ a,
      Inox.Bridge.Has O P v xs a ↔ Inox.Bridge.Has O P w xs a) :
    CSame O P (.FunctionType As U) v w :=
  .step ⟨tr_ibfun hO hAs hv hv fun _ _ _ => id, tr_ibfun hO hAs hw hw fun _ _ _ => id,
    .inl ⟨tr_ibfun hO hAs hv hw fun xs hxs a => (h xs hxs a).1,
      tr_ibfun hO hAs hw hv fun xs hxs a => (h xs hxs a).2⟩⟩

/-- Closures of `IbFun` are of one class at their type exactly when they have the same values on
arguments of their types. -/
theorem csame_ib_iff {P' : Program} (hTW : O.TypingWF P') {As : List Ty} {U : Ty}
    (hAs : ∀ T ∈ As, intOrBool T = true) (hU : intOrBool U = true) {v w : Value}
    (hv : IbFun O P As U v) (hw : IbFun O P As U w) :
    CSame O P (.FunctionType As U) v w ↔ ∀ xs, List.Forall₂ IBV As xs → ∀ a,
      Inox.Bridge.Has O P v xs a ↔ Inox.Bridge.Has O P w xs a :=
  ⟨fun h _xs hxs a => csame_ib_has hO hTW hU h hxs a, csame_of_has hO hAs hv hw⟩

/-- Where the program compares functions by their values, closures of `IbFun` are equal exactly
when they are of one class at their type. -/
theorem ext_iff_csame {P' : Program} (hTW : O.TypingWF P') (hEC : O.ExtCoherent) (hE : IsExt P) {As : List Ty} {U : Ty}
    (hAs : ∀ T ∈ As, intOrBool T = true) (hU : intOrBool U = true) {v w : Value}
    (hv : IbFun O P As U v) (hw : IbFun O P As U w) :
    O.ext_equal P v w = true ↔ CSame O P (.FunctionType As U) v w := by
  rw [csame_ib_iff hO hTW hAs hU hv hw]
  obtain ⟨ps, b, e, rfl⟩ := hv.1
  obtain ⟨ps', b', e', rfl⟩ := hw.1
  have hpv := hv.2.1
  simp only [ptypes, Option.some.injEq] at hpv
  rw [ext_equal_closure hO hE (hEC P _ _), hpv]
  constructor
  · intro h xs hxs a
    rcases h xs (have_types_of_ibv hO noEnv hxs) with ⟨h1, h2⟩ | ⟨a1, c1, ha1, hc1, he⟩
    · exact ⟨fun ha => (h1 a ha).elim, fun hc => (h2 a hc).elim⟩
    · have hb := baseV_of_ibv (hv.2.2 xs hxs a1 ha1)
      have := (value_eq_base' hO hb c1).1 ((ext_equal_base hO hb c1).1 he)
      subst this
      obtain ⟨n1, h1⟩ := ha1
      obtain ⟨n2, h2⟩ := hc1
      refine ⟨fun ⟨n, ha⟩ => ?_, fun ⟨n, hc⟩ => ?_⟩
      · rw [apply_ok_unique hO ha h1]; exact ⟨n2, h2⟩
      · rw [apply_ok_unique hO hc h2]; exact ⟨n1, h1⟩
  · intro h xs hxs
    have hib := ibv_of_have_types hO noEnv hAs hxs
    by_cases hx : ∃ a, Inox.Bridge.Has O P (.ClosureV ps b e) xs a
    · obtain ⟨a, ha⟩ := hx
      have hb := baseV_of_ibv (hv.2.2 xs hib a ha)
      exact .inr ⟨a, a, ha, (h xs hib a).1 ha, (ext_equal_base hO hb a).2
        ((value_eq_base' hO hb a).2 rfl)⟩
    · exact .inl ⟨fun a ha => hx ⟨a, ha⟩, fun a ha => hx ⟨a, (h xs hib a).2 ha⟩⟩

end

end Inox.Joined
