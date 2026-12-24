/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ExtTy
public import Inox.Joined.ClassLower
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# Classes that compare function values at typed arguments

The classes of `CSame` compare the results of function values at every argument of type-checked
closures. Where functions are total, the semantics gives a type of functions only to closures that
have values at every argument of its parameter types, so that extensional equality compares results
at fewer arguments: two function values whose parameters are functions may be extensionally equal
and differ at a closure that has no value somewhere, and then they are of two classes.

`CSameH H` adds steps at the function types of `H`: values of type-checked closures whose results,
at every argument that the semantics gives the types of their parameters, are of one class, or that
have none there (`CStepH`). With no type of `H` these are the classes of `CSame` (`csameH_none`),
and at a type that isn't of `H` they are those of `CSame` at the types inside it too, as long as
they aren't types of `H` (`cstepH_not`). Function values of one class of `CSameH` applied to
arguments of one class of `CSame`, that the semantics types, have results of one class
(`csameH_apply`): the application graph is a function where it is read at typed arguments only.
At a type of `H` whose results are of a type of `ExtT`, function values of type-checked closures
that are extensionally equal are of one class (`csameH_of_ext`), whatever the types of the
parameters.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {O : Oracle} {P : Program}

/-- One step of a class at the type `T`, given the function types `H` whose values are compared at
typed arguments only: a step of `CStep`, or, at a function type of `H`, values of type-checked
closures that, at every argument of type-checked closures that the semantics gives the types of the
parameters, both have no value or have values of one class. -/
def CStepH (O : Oracle) (P : Program) (H : Ty → Bool) : Ty → Value → Value → Prop
  | .FunctionType Ts U, a, b => CStep O P (.FunctionType Ts U) a b ∨
      (H (.FunctionType Ts U) = true ∧ SelfT O P (.FunctionType Ts U) a ∧
        SelfT O P (.FunctionType Ts U) b ∧
        ∀ xs, SelfTs O P Ts xs → O.have_types P (.Env [] []) xs Ts = true →
          ((∀ r, ¬Has O P a xs r) ∧ ∀ s, ¬Has O P b xs s) ∨
          ∃ r s, Has O P a xs r ∧ Has O P b xs s ∧ Gen (CStepH O P H U) r s)
  | T, a, b => CStep O P T a b

/-- Values of one class at the type `T`, given the function types `H` whose values are compared at
typed arguments. -/
abbrev CSameH (O : Oracle) (P : Program) (H : Ty → Bool) (T : Ty) : Value → Value → Prop :=
  Gen (CStepH O P H T)

/-- The steps that compare at typed arguments, at a function type. -/
def TypedStep (O : Oracle) (P : Program) (H : Ty → Bool) (Ts : List Ty) (U : Ty) (a b : Value) :
    Prop :=
  H (.FunctionType Ts U) = true ∧ SelfT O P (.FunctionType Ts U) a ∧
    SelfT O P (.FunctionType Ts U) b ∧
    ∀ xs, SelfTs O P Ts xs → O.have_types P (.Env [] []) xs Ts = true →
      ((∀ r, ¬Has O P a xs r) ∧ ∀ s, ¬Has O P b xs s) ∨
      ∃ r s, Has O P a xs r ∧ Has O P b xs s ∧ CSameH O P H U r s

theorem cstepH_fn {H : Ty → Bool} {Ts : List Ty} {U : Ty} {a b : Value} :
    CStepH O P H (.FunctionType Ts U) a b ↔
      CStep O P (.FunctionType Ts U) a b ∨ TypedStep O P H Ts U a b := by
  simp only [CStepH, TypedStep, CSameH]

/-- At a type other than one of functions, the steps are those of `CStep`. -/
theorem cstepH_other {H : Ty → Bool} {T : Ty} (hT : ∀ Ts U, T ≠ .FunctionType Ts U)
    {a b : Value} : CStepH O P H T a b ↔ CStep O P T a b := by
  cases T <;> first | exact absurd rfl (hT _ _) | simp only [CStepH]

/-- At a type that isn't of `H`, the steps are those of `CStep`. -/
theorem cstepH_not {H : Ty → Bool} {T : Ty} (hT : H T = false) {a b : Value} :
    CStepH O P H T a b ↔ CStep O P T a b := by
  cases T with
  | FunctionType Ts U =>
    rw [cstepH_fn]
    exact ⟨fun h => h.elim id fun h => absurd h.1 (by simp [hT]), .inl⟩
  | _ => simp only [CStepH]

theorem cstep_cstepH {H : Ty → Bool} {T : Ty} {a b : Value} (h : CStep O P T a b) :
    CStepH O P H T a b := by
  cases T with
  | FunctionType Ts U => exact cstepH_fn.2 (.inl h)
  | _ => simpa only [CStepH] using h

theorem cstepH_self {H : Ty → Bool} {T : Ty} {a b : Value} (h : CStepH O P H T a b) :
    SelfT O P T a ∧ SelfT O P T b := by
  cases T with
  | FunctionType Ts U =>
    rcases cstepH_fn.1 h with h | h
    · exact ⟨h.1, h.2.1⟩
    · exact ⟨h.2.1, h.2.2.1⟩
  | _ => simp only [CStepH] at h; exact ⟨h.1, h.2.1⟩

theorem cstepH_symm {H : Ty → Bool} {T : Ty} {a b : Value} (h : CStepH O P H T a b) :
    CStepH O P H T b a := by
  cases T with
  | FunctionType Ts U =>
    rcases cstepH_fn.1 h with h | ⟨hH, ha, hb, h⟩
    · exact cstepH_fn.2 (.inl (cstep_symm h))
    · refine cstepH_fn.2 (.inr ⟨hH, hb, ha, fun xs hx ht => ?_⟩)
      rcases h xs hx ht with h | ⟨r, s, hr, hs, h⟩
      · exact .inl ⟨h.2, h.1⟩
      · exact .inr ⟨s, r, hs, hr, .symm h⟩
  | _ => simp only [CStepH] at h ⊢; exact cstep_symm h

theorem csame_csameH {H : Ty → Bool} {T : Ty} {a b : Value} (h : CSame O P T a b) :
    CSameH O P H T a b := by
  induction h with
  | step h => exact .step (cstep_cstepH h)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem csameH_self {H : Ty → Bool} {T : Ty} {a b : Value} (h : CSameH O P H T a b) :
    SelfT O P T a ∧ SelfT O P T b := by
  induction h with
  | step h => exact cstepH_self h
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩

/-- At a type that isn't of `H`, the classes are those of `CSame`. -/
theorem csameH_not {H : Ty → Bool} {T : Ty} (hT : H T = false) {a b : Value} :
    CSameH O P H T a b ↔ CSame O P T a b := by
  constructor
  · intro h
    induction h with
    | step h => exact .step ((cstepH_not hT).1 h)
    | symm _ ih => exact .symm ih
    | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  · exact csame_csameH

/-- With no type of `H`, the classes are those of `CSame`. -/
theorem csameH_none {T : Ty} {a b : Value} :
    CSameH O P (fun _ => false) T a b ↔ CSame O P T a b := csameH_not rfl

theorem relTs_self : ∀ {Ts : List Ty} {xs ys : List Value}, RelTs (CSame O P) Ts xs ys →
    SelfTs O P Ts xs ∧ SelfTs O P Ts ys
  | [], [], [], _ => ⟨.nil, .nil⟩
  | _ :: _, _ :: _, _ :: _, ⟨h, t⟩ =>
    have ht := relTs_self t
    ⟨.cons (csame_self h).1 ht.1, .cons (csame_self h).2 ht.2⟩
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => h.elim

/-- Function values of one class of `CSameH`, applied to arguments of one class of `CSame` that the
semantics gives the types of the parameters, have results of one class of `CSameH`. -/
theorem csameH_apply [KeepsAdmitted O P] (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P')
    {H : Ty → Bool} {Ts : List Ty} {U : Ty} {f g : Value}
    (hf : CSameH O P H (.FunctionType Ts U) f g) {xs ys : List Value}
    (hx : RelTs (CSame O P) Ts xs ys) (hty : O.have_types P (.Env [] []) xs Ts = true)
    {n : Int} {a : Value} (ha : apply O P true n f xs = .Ok a) :
    ∃ m b, apply O P true m g ys = .Ok b ∧ CSameH O P H U a b := by
  have hxs := (relTs_self hx).1
  -- along the chain of the function values, at `xs`
  obtain ⟨h1, -⟩ := gen_results (R := CStepH O P H U) (H := fun f a => Has O P f xs a) cstepH_symm
    (fun {f' g'} hs a ha => by
      rcases cstepH_fn.1 hs with hs | ⟨-, -, -, hs⟩
      · obtain ⟨n, ha⟩ := ha
        obtain ⟨m, b, hb, hab⟩ := (csame_apply_fun hO hTW hxs (.step hs)).1 n a ha
        exact ⟨b, ⟨m, hb⟩, csame_csameH hab⟩
      · rcases hs xs hxs hty with h | ⟨r, s, hr, hs, h⟩
        · exact absurd ha (h.1 a)
        · obtain ⟨n, ha⟩ := ha
          obtain ⟨n', hr⟩ := hr
          cases apply_ok_unique hO ha hr
          exact ⟨s, hs, h⟩) hf
  obtain ⟨b, ⟨m, hb⟩, hab⟩ := h1 a ⟨n, ha⟩
  -- the second function value along the chains of the arguments
  obtain ⟨m', c, hc, hbc⟩ := csame_apply hO hTW (.step (cstep_self (csameH_self hf).2)) hx hb
  exact ⟨m', c, hc, .trans hab (csame_csameH hbc)⟩

/-- `csameH_apply`, asking that the semantics types the arguments only at a type of `H`: elsewhere
the classes are those of `CSame`. -/
theorem csameH_apply' [KeepsAdmitted O P] (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P')
    {H : Ty → Bool} {Ts : List Ty} {U : Ty} {f g : Value}
    (hf : CSameH O P H (.FunctionType Ts U) f g) {xs ys : List Value}
    (hx : RelTs (CSame O P) Ts xs ys)
    (hty : H (.FunctionType Ts U) = true → O.have_types P (.Env [] []) xs Ts = true)
    {n : Int} {a : Value} (ha : apply O P true n f xs = .Ok a) :
    ∃ m b, apply O P true m g ys = .Ok b ∧ CSameH O P H U a b := by
  cases hH : H (.FunctionType Ts U)
  · obtain ⟨m, b, hb, hab⟩ := csame_apply hO hTW ((csameH_not hH).1 hf) hx ha
    exact ⟨m, b, hb, csame_csameH hab⟩
  · exact csameH_apply hO hTW hf hx (hty hH) ha

/-! ## Codes by the classes of `CSameH` -/

/-- A representative of the class of `v` at the type `T`, the same for every value of the class. -/
noncomputable def crepH (O : Oracle) (P : Program) (H : Ty → Bool) (T : Ty) (v : Value) : Value :=
  @Classical.epsilon Value ⟨v⟩ (CSameH O P H T v)

theorem crepH_same {H : Ty → Bool} {T : Ty} {v : Value} (hv : SelfT O P T v) :
    CSameH O P H T v (crepH O P H T v) :=
  @Classical.epsilon_spec Value (CSameH O P H T v) ⟨v, .step (cstep_cstepH (cstep_self hv))⟩

theorem crepH_eq {H : Ty → Bool} {T : Ty} {v w : Value} (h : CSameH O P H T v w) :
    crepH O P H T v = crepH O P H T w := by
  have : CSameH O P H T v = CSameH O P H T w :=
    funext fun _ => propext ⟨fun a => .trans (.symm h) a, fun a => .trans h a⟩
  unfold crepH
  rw [this]

/-- At a type that isn't of `H`, the representatives are those of `crep`. -/
theorem crepH_not {H : Ty → Bool} {T : Ty} (hT : H T = false) (v : Value) :
    crepH O P H T v = crep O P T v := by
  have : CSameH O P H T v = CSame O P T v := funext fun _ => propext (csameH_not hT)
  unfold crepH crep
  rw [this]

open Classical in
/-- The code of a value used at the type `T`, which tells `T`, by the classes of `CSameH`: as
`chainCodeT`, with the representatives of `crepH`. -/
noncomputable def chainCodeH (O : Oracle) (P : Program) (H : Ty → Bool) (T : Ty) (v : Value) : Int :=
  if SelfT O P T v then 2 * Inox.Countable.valueCode (.SetV T [crepH O P H T v]) + 1
  else 2 * Inox.Countable.valueCode (.SetV T [v])

/-- At a type that isn't of `H`, the codes are those of `chainCodeT`. -/
theorem chainCodeH_not {H : Ty → Bool} {T : Ty} (hT : H T = false) (v : Value) :
    chainCodeH O P H T v = chainCodeT O P T v := by
  unfold chainCodeH chainCodeT
  rw [crepH_not hT]

/-- With no type of `H`, the codes are those of `chainCodeT`. -/
theorem chainCodeH_none : chainCodeH O P (fun _ => false) = chainCodeT O P :=
  funext fun _ => funext fun v => chainCodeH_not rfl v

/-- Values of one class at `T` have one code at `T`. -/
theorem chainCodeH_eq {H : Ty → Bool} {T : Ty} {v w : Value} (h : CSameH O P H T v w) :
    chainCodeH O P H T v = chainCodeH O P H T w := by
  unfold chainCodeH
  rw [ite_eq_left (csameH_self h).1, ite_eq_left (csameH_self h).2, crepH_eq h]

/-- Values of one code, at any types, are at one type, and are the same value or of one class
at that type. -/
theorem chainCodeH_inv {H : Ty → Bool} {T T' : Ty} {v w : Value}
    (h : chainCodeH O P H T v = chainCodeH O P H T' w) :
    T = T' ∧ (v = w ∨ CSameH O P H T v w) := by
  unfold chainCodeH at h
  by_cases hv : SelfT O P T v <;> by_cases hw : SelfT O P T' w
  · rw [ite_eq_left hv, ite_eq_left hw] at h
    have hr := Inox.Countable.valueCode_inj (show Inox.Countable.valueCode (.SetV T [crepH O P H T v])
      = Inox.Countable.valueCode (.SetV T' [crepH O P H T' w]) by omega)
    simp only [Value.SetV.injEq, List.cons.injEq, and_true] at hr
    obtain ⟨rfl, hr⟩ := hr
    exact ⟨rfl, .inr (.trans (crepH_same hv) (hr ▸ .symm (crepH_same hw)))⟩
  · rw [ite_eq_left hv, ite_eq_right hw] at h; omega
  · rw [ite_eq_right hv, ite_eq_left hw] at h; omega
  · rw [ite_eq_right hv, ite_eq_right hw] at h
    have hr := Inox.Countable.valueCode_inj (show Inox.Countable.valueCode (.SetV T [v])
      = Inox.Countable.valueCode (.SetV T' [w]) by omega)
    simp only [Value.SetV.injEq, List.cons.injEq, and_true] at hr
    exact ⟨hr.1, .inl hr.2⟩

/-- Function values of one code at their type, applied to arguments of one class position by
position that the semantics types, have results of one class at the type of the results, the
function value of the code being type checked. -/
theorem chainCodeH_apply [KeepsAdmitted O P] (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P')
    {H : Ty → Bool} {Ts : List Ty} {U : Ty} {f g : Value}
    (hc : chainCodeH O P H (.FunctionType Ts U) f = chainCodeH O P H (.FunctionType Ts U) g)
    (hg : SelfT O P (.FunctionType Ts U) g) {xs ys : List Value} (hx : RelTs (CSame O P) Ts xs ys)
    (hty : O.have_types P (.Env [] []) xs Ts = true)
    {n m : Int} {a b : Value} (ha : apply O P true n f xs = .Ok a)
    (hb : apply O P true m g ys = .Ok b) : CSameH O P H U a b := by
  have hfg : CSameH O P H (.FunctionType Ts U) f g := by
    rcases (chainCodeH_inv hc).2 with rfl | h
    · exact .step (cstep_cstepH (cstep_self hg))
    · exact h
  obtain ⟨m', b', hb', hab⟩ := csameH_apply hO hTW hfg hx hty ha
  rw [apply_ok_unique hO hb' hb] at hab
  exact hab

/-! ## Codes by classes, given `H` -/

/-- Codes that tell the erased type they were made at, and the class of `CSameH` there of the
values that have them. -/
def ClassCodesH (O : Oracle) (P : Program) (H : Ty → Bool) (cd : Ty → Value → Int) : Prop :=
  ∀ {T T' : Ty} {u w : Value}, cd T u = cd T' w →
    erase T = erase T' ∧ (u = w ∨ CSameH O P H (erase T) u w)

/-- With no type of `H`, these are `ClassCodes`. -/
theorem classCodesH_none {cd : Ty → Value → Int} :
    ClassCodesH O P (fun _ => false) cd ↔ ClassCodes O P cd := by
  unfold ClassCodesH ClassCodes
  simp only [csameH_none]

/-- At a type that isn't of `H`, codes of `ClassCodesH` give classes of `CSame`. -/
theorem ClassCodesH.not {H : Ty → Bool} {cd : Ty → Value → Int} (hC : ClassCodesH O P H cd)
    {T T' : Ty} {u w : Value} (hT : H (erase T) = false) (h : cd T u = cd T' w) :
    erase T = erase T' ∧ (u = w ∨ CSame O P (erase T) u w) :=
  let ⟨he, h⟩ := hC h; ⟨he, h.imp_right (csameH_not hT).1⟩

/-- `ClassCd` with the classes of `CSameH`: the codes are taken at the erasure of their type, and
give the values of one step of `CStep` at an erased function type one code. -/
def ClassCdH (O : Oracle) (P : Program) (H : Ty → Bool) (cd : Ty → Value → Int) : Prop :=
  ClassCodesH O P H cd ∧ ∃ c : Ty → Value → Int, cd = (fun T => c (erase T)) ∧
    ∀ Ts U a b, erase (.FunctionType Ts U) = .FunctionType Ts U →
      CStep O P (.FunctionType Ts U) a b → c (.FunctionType Ts U) a = c (.FunctionType Ts U) b

theorem classCdH_none {cd : Ty → Value → Int} :
    ClassCdH O P (fun _ => false) cd ↔ ClassCd O P cd := by
  unfold ClassCdH ClassCd
  rw [classCodesH_none]

/-- The codes by the classes of `CSameH`, at the erased type. -/
theorem classCdH_chain {H : Ty → Bool} :
    ClassCdH O P H (fun T => chainCodeH O P H (erase T)) :=
  ⟨fun h => ⟨(chainCodeH_inv h).1, (chainCodeH_inv h).2⟩, _, rfl,
    fun _ _ _ _ _ h => chainCodeH_eq (.step (cstep_cstepH h))⟩

/-- A value of one code of `ClassCdH` as a value of type-checked closures is of the class of that
value. -/
theorem ClassCdH.codes {H : Ty → Bool} {cd : Ty → Value → Int} (hC : ClassCdH O P H cd) :
    ClassCodesH O P H cd := hC.1

section
variable (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') (hEC : O.ExtCoherent)
  (hE : IsExt P) [KeepsAdmitted O P]
include hO hTW hEC hE

/-- At a function type of `H` whose results are of a type of `ExtT`, function values of
type-checked closures that are extensionally equal are one step of a class, whatever the types of
their parameters. -/
theorem typedStep_of_ext {H : Ty → Bool} {Ts : List Ty} {U : Ty}
    (hH : H (.FunctionType Ts U) = true) (hU : ExtT O P U) {f g : Value}
    (hf : SelfT O P (.FunctionType Ts U) f) (hg : SelfT O P (.FunctionType Ts U) g)
    (he : O.ext_equal P f g = true) : TypedStep O P H Ts U f g := by
  rw [ext_fn_typed hO hEC hE hf hg] at he
  refine ⟨hH, hf, hg, fun xs hx ht => ?_⟩
  rcases he xs ht with h | ⟨a, c, ha, hc, h⟩
  · exact .inl h
  · refine .inr ⟨a, c, ha, hc, csame_csameH ?_⟩
    exact (ext_iff_csame hO hTW hEC hE hU (has_tcv hO hTW hf hx ha)
      (has_tcv hO hTW hg hx hc)).1 h

/-- `typedStep_of_ext`, as one class. -/
theorem csameH_of_ext {H : Ty → Bool} {Ts : List Ty} {U : Ty}
    (hH : H (.FunctionType Ts U) = true) (hU : ExtT O P U) {f g : Value}
    (hf : SelfT O P (.FunctionType Ts U) f) (hg : SelfT O P (.FunctionType Ts U) g)
    (he : O.ext_equal P f g = true) : CSameH O P H (.FunctionType Ts U) f g :=
  .step (cstepH_fn.2 (.inr (typedStep_of_ext hO hTW hEC hE hH hU hf hg he)))

end

end Inox.Joined
