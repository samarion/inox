/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.ExtFo

/-!
# Arguments where two function values differ

Two function values of a type of `extTy` that aren't extensionally equal differ at some arguments
of the types of their parameters: at these, one of them has no value and the other has one, or
both have values that aren't extensionally equal (`differ_args`). Where both have values at every
such argument (as where the functions are total), and the results are of a type of `extTy` other
than a type of functions, the equality of the semantics finds their values distinct
(`differ_args_eq`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {O : Oracle} {P : Program}

/-- Function values of a type of `ExtV` that aren't extensionally equal differ at arguments of the
types of their parameters, related to themselves: one of them has no value there and the other
has one, or both have values that aren't extensionally equal. -/
theorem differ_args (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') (hEC : O.ExtCoherent)
    (hE : IsExt P) {Ts : List Ty} {U : Ty} (hTs : ∀ T ∈ Ts, ArgT0 O P T) {f g : Value}
    (hf : ExtV O P (.FunctionType Ts U) f) (hg : ExtV O P (.FunctionType Ts U) g)
    (hfg : O.ext_equal P f g = false) :
    ∃ xs, TRL O P Ts xs xs ∧
      ¬(((∀ a, ¬Has O P f xs a) ∧ ∀ c, ¬Has O P g xs c) ∨
        ∃ a c, Has O P f xs a ∧ Has O P g xs c ∧ O.ext_equal P a c = true) := by
  unfold ExtV at hf hg
  obtain ⟨-, ⟨ps, b, e, rfl⟩, hp, -⟩ := hf
  obtain ⟨-, ⟨qs, c, e', rfl⟩, -, -⟩ := hg
  simp only [ptypes, Option.some.injEq] at hp
  have hne : ¬ ∀ vs, O.have_types P noEnv vs
      (erase_all (O.resolve_all (env_types e) (param_types ps))) = true →
      ((∀ a, ¬Has O P (.ClosureV ps b e) vs a) ∧ (∀ a, ¬Has O P (.ClosureV qs c e') vs a)) ∨
      ∃ a c', Has O P (.ClosureV ps b e) vs a ∧ Has O P (.ClosureV qs c e') vs c' ∧
        O.ext_equal P a c' = true := fun h => by
    rw [(ext_equal_closure hO hE (hEC P _ _)).2 h] at hfg; cases hfg
  simp only [not_forall] at hne
  obtain ⟨xs, hxs, hn⟩ := hne
  rw [hp] at hxs
  exact ⟨xs, (have_types_argT0 hO hTW hTs).1 hxs, hn⟩

/-- Where two function values of a type of `ExtV` that aren't extensionally equal both have values at
every argument of the types of their parameters, and their results are of a type of `ResT0`, they
have values at some such arguments that the equality of the semantics finds distinct. -/
theorem differ_args_eq (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') (hEC : O.ExtCoherent)
    (hE : IsExt P) {Ts : List Ty} {U : Ty} (hTs : ∀ T ∈ Ts, ArgT0 O P T) (hU : ResT0 O P U)
    {f g : Value} (hf : ExtV O P (.FunctionType Ts U) f) (hg : ExtV O P (.FunctionType Ts U) g)
    (hfg : O.ext_equal P f g = false)
    (hall : ∀ xs, TRL O P Ts xs xs → (∃ a, Has O P f xs a) ∧ ∃ c, Has O P g xs c) :
    ∃ xs, TRL O P Ts xs xs ∧ ∃ a c, Has O P f xs a ∧ Has O P g xs c ∧
      ∀ n, O.value_eq P n a c = .Ok false := by
  obtain ⟨xs, hxs, hn⟩ := differ_args hO hTW hEC hE hTs hf hg hfg
  obtain ⟨⟨a, ha⟩, c, hc⟩ := hall xs hxs
  have hrf := hf; have hrg := hg
  unfold ExtV at hrf hrg
  have hva := tr_valTy (extV_tr (hrf.2.2.2 xs hxs a ha))
  have hvc := tr_valTy (extV_tr (hrg.2.2.2 xs hxs c hc))
  have hac : O.ext_equal P a c = false := by
    cases h : O.ext_equal P a c
    · rfl
    · exact absurd (.inr ⟨a, c, ha, hc, h⟩) hn
  refine ⟨xs, hxs, a, c, ha, hc, fun n => ?_⟩
  rw [value_eq_canonD hO.toSoundRest hU.1 hva hvc]
  simp only [Result.Ok.injEq, decide_eq_false_iff_not]
  intro hd
  have := (ext_canonD hO hEC (max (sizeOf a) (sizeOf c) + 1) U a c (by omega) (by omega) hU.1 hva
    hvc).2 hd
  rw [hac] at this; cases this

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

/-- Function values of a type of `ExtV` that aren't extensionally equal, of results of a type of
`ResT0`, differ at some arguments of the types of their parameters (`PDiff`), whether or not
they have values everywhere. -/
theorem differ_args_partial (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') (hEC : O.ExtCoherent)
    (hE : IsExt P) {Ts : List Ty} {U : Ty} (hTs : ∀ T ∈ Ts, ArgT0 O P T) (hU : ResT0 O P U)
    {f g : Value} (hf : ExtV O P (.FunctionType Ts U) f) (hg : ExtV O P (.FunctionType Ts U) g)
    (hfg : O.ext_equal P f g = false) :
    ∃ xs, TRL O P Ts xs xs ∧ PDiff O P f g xs := by
  obtain ⟨xs, hxs, hn⟩ := differ_args hO hTW hEC hE hTs hf hg hfg
  refine ⟨xs, hxs, ?_⟩
  by_cases hA : ∃ a, Has O P f xs a
  · by_cases hC : ∃ c, Has O P g xs c
    · obtain ⟨a, ha⟩ := hA
      obtain ⟨c, hc⟩ := hC
      have hrf := hf; have hrg := hg
      unfold ExtV at hrf hrg
      have hva := tr_valTy (extV_tr (hrf.2.2.2 xs hxs a ha))
      have hvc := tr_valTy (extV_tr (hrg.2.2.2 xs hxs c hc))
      have hac : O.ext_equal P a c = false := by
        cases h : O.ext_equal P a c
        · rfl
        · exact absurd (.inr ⟨a, c, ha, hc, h⟩) hn
      refine .inr (.inr ⟨a, c, ha, hc, fun n => ?_⟩)
      rw [value_eq_canonD hO.toSoundRest hU.1 hva hvc]
      simp only [Result.Ok.injEq, decide_eq_false_iff_not]
      intro hd
      have := (ext_canonD hO hEC (max (sizeOf a) (sizeOf c) + 1) U a c (by omega) (by omega) hU.1
        hva hvc).2 hd
      rw [hac] at this; cases this
    · exact .inl ⟨hA, fun c hc => hC ⟨c, hc⟩⟩
  · by_cases hC : ∃ c, Has O P g xs c
    · exact .inr (.inl ⟨fun a ha => hA ⟨a, ha⟩, hC⟩)
    · exact absurd (.inl ⟨fun a ha => hA ⟨a, ha⟩, fun c hc => hC ⟨c, hc⟩⟩) hn

end Inox.Joined
