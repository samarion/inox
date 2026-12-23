/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ExtFo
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
# Arguments where two function values differ

Two function values of a type of `extTy` that aren't extensionally equal differ at some arguments
of the types of their parameters: at these, one of them has no value and the other has one, or
both have values that aren't extensionally equal (`differ_args`). Where both have values at every
such argument (as where the functions are total), and the results are of a first-order type, the
equality of the semantics finds their values distinct (`differ_args_partial`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {O : Oracle} {P : Program}

/-- Type-checked function values that aren't extensionally equal, whose parameters are of types that
the semantics gives exactly the values of type-checked closures, differ at such arguments: one of
them has no value there and the other has one, or both have values that aren't extensionally
equal. -/
theorem differ_args (hO : O.Sound) (hEC : O.ExtCoherent) (hE : IsExt P) {Ts : List Ty} {U : Ty}
    (hTs : ArgsTold (.admitted O P) O P Ts) {f g : Value} (hf : TCV O P (.FunctionType Ts U) f)
    (hg : TCV O P (.FunctionType Ts U) g) (hfg : O.ext_equal P f g = false) :
    ∃ xs, TCVL O P Ts xs ∧
      ¬(((∀ a, ¬Has O P f xs a) ∧ ∀ c, ¬Has O P g xs c) ∨
        ∃ a c, Has O P f xs a ∧ Has O P g xs c ∧ O.ext_equal P a c = true) := by
  have h := mt (ext_fn hO hEC hE hTs hf hg).2 (by simp [hfg])
  simp only [not_forall] at h
  obtain ⟨xs, hxs, hn⟩ := h
  exact ⟨xs, hxs, hn⟩

/-- At first-order types, values that aren't extensionally equal are ones that the equality of the
semantics finds distinct. -/
theorem value_eq_of_ext_false (hO : O.Sound) (hEC : O.ExtCoherent) {U : Ty} (hU : FoTy P U)
    {a c : Value} (ha : TCV O P U a) (hc : TCV O P U c) (h : O.ext_equal P a c = false) (n : Int) :
    O.value_eq P n a c = .Ok false := by
  rw [value_eq_canonD hO.toSoundRest hU (tcv_valTy ha) (tcv_valTy hc)]
  simp only [Result.Ok.injEq, decide_eq_false_iff_not]
  intro hd
  rw [(ext_fo hO hEC hU ha hc).2 hd] at h; cases h

/-- The applications of `f` and `g` to `xs` differ, functions being partial: one of them has a
value and the other has none, or both have values that the equality of the semantics finds
distinct. -/
def PDiff (O : Oracle) (P : Program) (f g : Value) (xs : List Value) : Prop :=
  ((∃ a, Has O P f xs a) ∧ ∀ c, ¬Has O P g xs c) ∨
  ((∀ a, ¬Has O P f xs a) ∧ ∃ c, Has O P g xs c) ∨
  ∃ a c, Has O P f xs a ∧ Has O P g xs c ∧ ∀ n, O.value_eq P n a c = .Ok false

/-- `PDiff`, where, if `tot`, both applications have values. -/
def WDiff (O : Oracle) (P : Program) (tot : Bool) (f g : Value) (xs : List Value) : Prop :=
  PDiff O P f g xs ∧ (tot = true →
    ∃ a c, Has O P f xs a ∧ Has O P g xs c ∧ ∀ n, O.value_eq P n a c = .Ok false)

theorem PDiff.wdiff {O : Oracle} {P : Program} {tot : Bool} {f g : Value} {xs : List Value}
    (h : PDiff O P f g xs) (hv : tot = true → (∃ a, Has O P f xs a) ∧ ∃ c, Has O P g xs c) :
    WDiff O P tot f g xs := by
  refine ⟨h, fun ht => ?_⟩
  obtain ⟨⟨a, ha⟩, c, hc⟩ := hv ht
  rcases h with ⟨-, h⟩ | ⟨h, -⟩ | h
  · exact absurd hc (h c)
  · exact absurd ha (h a)
  · exact h

/-- Type-checked function values that aren't extensionally equal, of results of a first-order type,
differ at some arguments of type-checked closures (`PDiff`), whether or not they have values
everywhere. -/
theorem differ_args_partial
    [KeepsAdmitted O P] (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') (hEC : O.ExtCoherent)
    (hE : IsExt P) {Ts : List Ty} {U : Ty} (hTs : ArgsTold (.admitted O P) O P Ts) (hU : FoTy P U)
    {f g : Value} (hf : TCV O P (.FunctionType Ts U) f) (hg : TCV O P (.FunctionType Ts U) g)
    (hfg : O.ext_equal P f g = false) :
    ∃ xs, TCVL O P Ts xs ∧ PDiff O P f g xs := by
  obtain ⟨xs, hxs, hn⟩ := differ_args hO hEC hE hTs hf hg hfg
  refine ⟨xs, hxs, ?_⟩
  by_cases hA : ∃ a, Has O P f xs a
  · by_cases hC : ∃ c, Has O P g xs c
    · obtain ⟨a, ha⟩ := hA
      obtain ⟨c, hc⟩ := hC
      refine .inr (.inr ⟨a, c, ha, hc, value_eq_of_ext_false hO hEC hU (has_tcv hO hTW hf hxs ha)
        (has_tcv hO hTW hg hxs hc) ?_⟩)
      cases h : O.ext_equal P a c
      · rfl
      · exact absurd (.inr ⟨a, c, ha, hc, h⟩) hn
    · exact .inl ⟨hA, fun c hc => hC ⟨c, hc⟩⟩
  · by_cases hC : ∃ c, Has O P g xs c
    · exact .inr (.inl ⟨fun a ha => hA ⟨a, ha⟩, hC⟩)
    · exact absurd (.inl ⟨fun a ha => hA ⟨a, ha⟩, fun c hc => hC ⟨c, hc⟩⟩) hn

end Inox.Joined
