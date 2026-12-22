/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.LamRen
import Inox.Joined.Mk
import Inox.Joined.PropKinds
import Inox.Joined.FnArgs

/-!
# The function values of the query at their kinds

The query has a function value of the input as a closure `mkClo h ps j` of its code `j`, whose
integers differ where the functions `h` or the codes do (`trV_mkClo_ne`), or as the code itself,
as its kind says (`kindVal`, `fkL_ctx`). The closures of parameters of integers and Booleans whose
values are integers, Booleans or bit-vectors (`ABase`) are those whose inequalities the query
defines by arguments where they differ (`Inox/Joined/WitVals.lean`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes
open Inox.Lowered (mkClo fnParams LK)

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]
variable {O : Oracle} {P : Program}

/-- A closure of parameters of the types `As` of integers and Booleans, whose values at the
arguments of these types are integers, Booleans or bit-vectors. -/
def ABase (O : Oracle) (P : Program) (As : List Ty) (v : Value) : Prop :=
  (∀ T ∈ As, intOrBool T = true) ∧ ptypes O v = some As ∧ BaseFun O P As v

theorem intOrBool_base {As : List Ty} (h : ∀ T ∈ As, intOrBool T = true) :
    ∀ T ∈ As, BaseTy T := fun T hT => by
  have := h T hT
  cases T <;> simp_all [intOrBool, BaseTy]

/-- Where the oracle's answers to extensional equalities are those of their definitions, it
answers the extensional equality of any two values as its definition does. -/
theorem wf_ext_abase (hEC : O.ExtCoherent) (v w : Value) : ExtEqn O P v w := hEC P v w

/-- Closures `mkClo` of distinct functions or codes have distinct integers. -/
theorem trV_mkClo_ne {D : List Data} {h h' : Id} {ps qs : List Param} {j k : Int}
    (hne : ¬(h = h' ∧ j = k)) : trV D (mkClo h ps j) ≠ trV D (mkClo h' qs k) := by
  intro he
  have hc : funCode (mkClo h ps j) = funCode (mkClo h' qs k) := by
    simp only [mkClo, trV] at he
    injection he
  exact hne (mkClo_same (funCode_eq_iff.1 hc))

/-! ## The kinds of the link -/

section Kinds

/-- A closure of a type of function values from integers and Booleans to integers or Booleans,
as `FunPlain` types it, is of `ABase` at the types of its parameters. -/
theorem abase_of_funPlain (hO : O.Sound) {R : Inox.Joined.InputRead} (hTW : O.TypingWF R.program)
    {Ts : List Ty} {U : Ty}
    {v : Value} (hTs : ∀ T ∈ Ts, intOrBool T = true) (hU : intOrBool U = true)
    (h : FunPlain O R (.FunctionType Ts U) v) : ABase O R.program Ts v := by
  have hr := fun vs hvs => funPlain_res hO h (xs := vs) hvs
  obtain ⟨ps, b, e, rfl, hpe⟩ := funPlain_params hO.toSoundRest h
  have hB := intOrBool_base hTs
  refine ⟨hTs, ?_, fun vs hvs a ⟨n, ha⟩ => ?_⟩
  · simp only [ptypes, hpe, erase_all_base hB]
  · have hib : ∀ T ∈ Ts, intOrBool (baseTy T) = true := fun T hT => by
      have := hTs T hT; cases T <;> simp_all [baseTy, intOrBool]
    have hof := ofTys_of_have_types (cs := R.ctors) (ss := R.sorts) hO hTW hib
      (by rw [erase_all_base hB]; exact hvs)
    have := (hr vs (args_of_ib hof hib) _ hTW.consistentC n a
      (by rw [apply_with_answer']; exact ha)).1
    cases U <;> simp only [intOrBool, Bool.false_eq_true] at hU <;> simp only [baseTy] at this <;>
      cases this <;> trivial

/-- The values of a closure of a type of function values from integers and Booleans to integers
or Booleans, as `FunPlain` types it, at arguments of the types of its parameters, are of its
type of results. -/
theorem rt_of_funPlain (hO : O.Sound) {R : Inox.Joined.InputRead} (hTW : O.TypingWF R.program)
    {Ts : List Ty} {U : Ty}
    {v : Value} (hTs : ∀ T ∈ Ts, intOrBool T = true) (hU : intOrBool U = true)
    (h : FunPlain O R (.FunctionType Ts U) v) :
    ∀ vs, O.have_types R.program noEnv vs Ts = true → ∀ a, Has O R.program v vs a → RT U a := by
  intro vs hvs a ⟨n, ha⟩
  have hib : ∀ T ∈ Ts, intOrBool (baseTy T) = true := fun T hT => by
    have := hTs T hT; cases T <;> simp_all [baseTy, intOrBool]
  have hof := ofTys_of_have_types (cs := R.ctors) (ss := R.sorts) hO hTW hib
    (by rw [erase_all_base (intOrBool_base hTs)]; exact hvs)
  have := (funPlain_res hO h (args_of_ib hof hib) _ hTW.consistentC n a
    (by rw [apply_with_answer']; exact ha)).1
  cases U <;> simp only [intOrBool, Bool.false_eq_true] at hU <;> simp only [baseTy] at this <;>
    cases this
  · exact .inl ⟨rfl, _, rfl⟩
  · exact .inr ⟨rfl, _, rfl⟩

/-- The value of the query of a function value of the kind `k` of the code `j`. -/
def kindVal : LK → Int → Value
  | .fn h n, j => mkClo h (fnParams n) j
  | _, j => .IntV j

/-- A variable of the input that `fkL` and `lowersCheck` lower to a variable of the query at
the kind `k`: the context has it at that kind, and the value of the query of its code `j` is
`kindVal k j`. -/
theorem fkL_ctx {R : Inox.Joined.InputRead} {L : Inox.Joined.Link} {D : List Data} {Sq : List Sig}
    {Γt : List (Id × Ty)} {x y : Id} {k : LK}
    (hk : fkL R L D Sq Γt (.Variable x) (.Variable y) k = true)
    (hlc : Inox.Lowered.lowersCheck (L.sig R) 1000 (L.ctx R) (.Variable x) (.Variable y) k = true) :
    L.ctx R x = some (.Variable y, k) ∧ (∀ j, L.fnVal x j = kindVal k j) ∧
      ∃ g, L.ψ.lookup x = some g ∧ kindTy R L k = (L.appTy R g).getD .UnitType := by
  obtain ⟨x', y', Ts, U, hx, hy, -, hxT, -, -, hft, hkk⟩ := fkL_spec hk
  cases hx; cases hy
  rw [show (1000 : Nat) = 999 + 1 from rfl] at hlc
  unfold Inox.Lowered.lowersCheck at hlc
  simp only [Bool.false_or] at hlc
  split at hlc
  · next y0 k0 hΓ =>
    simp only [Bool.and_eq_true] at hlc
    obtain ⟨he, hs⟩ := hlc
    have he := Inox.Lowered.exprEq_eq _ _ _ he
    subst he
    have hk0 : k0 = k := by
      rcases hkk with ⟨h, n, rfl, -⟩ | ⟨g, rfl⟩ <;> cases k0 <;>
        simp [Inox.Lowered.Sub] at hs <;> simp [hs]
    subst hk0
    refine ⟨hΓ, ?_⟩
    unfold Inox.Joined.Link.ctx at hΓ
    rw [hxT] at hΓ
    cases hρ : L.ρ.lookup x with
    | none => simp [hρ] at hΓ
    | some y1 =>
      simp only [hρ] at hΓ
      rw [ite_eq_left hft] at hΓ
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hΓ
      obtain ⟨g, hg, -, hk⟩ := hΓ
      refine ⟨fun j => ?_, g, hg, ?_⟩
      · simp only [Inox.Joined.Link.fnVal, hg]
        cases hn : L.fnT.lookup g <;> simp only [hn] at hk <;> subst hk <;> rfl
      · cases hn : L.fnT.lookup g <;> simp only [hn] at hk <;> subst hk <;> rfl
  · cases hlc

theorem feval_equals_ok {G : Graph} {Q : Program} {m : Int} {env : Env} {a b : Expr} {x y : Value}
    (ha : feval G O Q m env a = .Ok x) (hb : feval G O Q m env b = .Ok y) :
    feval G O Q m env (.Equals a b) = (match O.value_eq Q m x y with
      | .Ok same => .Ok (.BoolV same)
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel) := by
  rw [fevalA]; simp only [ha, hb]; cases O.value_eq Q m x y <;> rfl

theorem feval_equals_int (hO : O.Sound) {G : Graph} {Q : Program} {m : Int} {env : Env}
    {a b : Expr} {i j : Int}
    (ha : feval G O Q m env a = .Ok (.IntV i)) (hb : feval G O Q m env b = .Ok (.IntV j)) :
    feval G O Q m env (.Equals a b) = .Ok (.BoolV (decide (i = j))) := by
  rw [feval_equals_ok ha hb]
  have : O.value_eq Q m (.IntV i) (.IntV j) = .Ok (decide (i = j)) := by rw [hO.value_eq]; simp
  rw [this]

end Kinds

end Inox.Joined
