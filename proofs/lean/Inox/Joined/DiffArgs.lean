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

Two function values of a type of `extIn` that aren't extensionally equal differ at some arguments
of the types of their parameters: at these, one of them has no value and the other has one, or
both have values that aren't extensionally equal (`differ_args`), so that these aren't of one class at
the type of the results, which may be one of functions too (`differ_args_partial`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {O : Oracle} {P : Program}

/-- Type-checked function values that aren't extensionally equal differ at some arguments that the
semantics gives the types of the parameters: one of them has no value there and the other has one, or
both have values that aren't extensionally equal. -/
theorem differ_args (hO : O.Sound) (hEC : O.ExtCoherent) (hE : IsExt P) {Ts : List Ty} {U : Ty}
    {f g : Value} (hf : TCV O P (.FunctionType Ts U) f)
    (hg : TCV O P (.FunctionType Ts U) g) (hfg : O.ext_equal P f g = false) :
    ∃ xs, O.have_types P (.Env [] []) xs Ts = true ∧
      ¬(((∀ a, ¬Has O P f xs a) ∧ ∀ c, ¬Has O P g xs c) ∨
        ∃ a c, Has O P f xs a ∧ Has O P g xs c ∧ O.ext_equal P a c = true) := by
  have h := mt (ext_fn_typed hO hEC hE hf hg).2 (by simp [hfg])
  simp only [not_forall] at h
  obtain ⟨xs, hxs, hn⟩ := h
  exact ⟨xs, hxs, hn⟩

/-- The applications of `f` and `g` to `xs` differ, functions being partial: one of them has a
value and the other has none, or both have values of type-checked closures of the type `U` that
aren't of one class there. -/
def PDiff (O : Oracle) (P : Program) (U : Ty) (f g : Value) (xs : List Value) : Prop :=
  ((∃ a, Has O P f xs a) ∧ ∀ c, ¬Has O P g xs c) ∨
  ((∀ a, ¬Has O P f xs a) ∧ ∃ c, Has O P g xs c) ∨
  ∃ a c, Has O P f xs a ∧ Has O P g xs c ∧ TCV O P U a ∧ TCV O P U c ∧ ¬CSame O P U a c

/-- `PDiff`, where, if `tot`, both applications have values. -/
def WDiff (O : Oracle) (P : Program) (U : Ty) (tot : Bool) (f g : Value) (xs : List Value) : Prop :=
  PDiff O P U f g xs ∧ (tot = true →
    ∃ a c, Has O P f xs a ∧ Has O P g xs c ∧ TCV O P U a ∧ TCV O P U c ∧ ¬CSame O P U a c)

theorem PDiff.wdiff {O : Oracle} {P : Program} {U : Ty} {tot : Bool} {f g : Value} {xs : List Value}
    (h : PDiff O P U f g xs) (hv : tot = true → (∃ a, Has O P f xs a) ∧ ∃ c, Has O P g xs c) :
    WDiff O P U tot f g xs := by
  refine ⟨h, fun ht => ?_⟩
  obtain ⟨⟨a, ha⟩, c, hc⟩ := hv ht
  rcases h with ⟨-, h⟩ | ⟨h, -⟩ | h
  · exact absurd hc (h c)
  · exact absurd ha (h a)
  · exact h

/-- Type-checked function values of a type of `ExtIn` that aren't extensionally equal differ at some
arguments of the types of their parameters (`PDiff`), whether or not they have values everywhere. -/
theorem differ_args_partial
    [KeepsAdmitted O P] (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') (hEC : O.ExtCoherent)
    (hE : IsExt P) {Ts : List Ty} {U : Ty} (hTs : ArgsIn O P Ts) (hU : ExtIn O P U)
    {f g : Value} (hf : TCV O P (.FunctionType Ts U) f) (hg : TCV O P (.FunctionType Ts U) g)
    (hfg : O.ext_equal P f g = false) :
    ∃ xs, O.have_types P (.Env [] []) xs Ts = true ∧ PDiff O P U f g xs := by
  obtain ⟨xs, hxt, hn⟩ := differ_args hO hEC hE hf hg hfg
  have hxs := hTs xs hxt
  refine ⟨xs, hxt, ?_⟩
  by_cases hA : ∃ a, Has O P f xs a
  · by_cases hC : ∃ c, Has O P g xs c
    · obtain ⟨a, ha⟩ := hA
      obtain ⟨c, hc⟩ := hC
      exact .inr (.inr ⟨a, c, ha, hc, has_tcv hO hTW hf hxs ha, has_tcv hO hTW hg hxs hc,
        fun h => hn (.inr ⟨a, c, ha, hc, ext_of_csame hO hTW hEC hE hU h⟩)⟩)
    · exact .inl ⟨hA, fun c hc => hC ⟨c, hc⟩⟩
  · by_cases hC : ∃ c, Has O P g xs c
    · exact .inr (.inl ⟨fun a ha => hA ⟨a, ha⟩, hC⟩)
    · exact absurd (.inl ⟨fun a ha => hA ⟨a, ha⟩, fun c hc => hC ⟨c, hc⟩⟩) hn

end Inox.Joined
