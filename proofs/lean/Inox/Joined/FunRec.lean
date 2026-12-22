/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.FnTyErase

/-!
# Function values from their erased typing

A function value that Inox gives the erasure of a type of function values, applied to arguments
of the types of its parameters (`ArgOf`), has results of the type of its result, function values
included, as `FunRec` types them: Inox types the results at the erasure of the result type.
-/

namespace Inox.Joined

variable [Inox.Bridge.FunTyping]

open Inox.Semantics
open Inox.Simplified (OfTy)

/-- The results of a function value of the erasure of a type of function values, on arguments
of the types of its parameters, are of the erasure of its result type, in every environment
without types where the function value is of its type. -/
theorem res_erase {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {Ts : List Ty} {U : Ty} {v : Value} (hTs : ∀ T ∈ Ts, argFnOk R.ctors R.sorts T = true)
    {E : List Binding} (h : O.has_type R.program (.Env [] E) v (erase (.FunctionType Ts U)) = true)
    {xs : List Value} (hxs : List.Forall₂ (ArgOf O R) xs Ts) :
    ResAll O R.program v xs fun r => O.has_type R.program (.Env [] E) r (erase U) = true := by
  (rw [erase, (hTW.so hO).has_type] at h <;> try twf)
  cases v with
  | ClosureV ps b e =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨-, hf⟩, -, -⟩ := h
    intro qa hqa n r ha
    have hr := (fht_with hO hTW hf hqa ha).2.1 (by
      simp only [env_types, env_vars, Inox.Bridge.resolve_all_empty hO]
      rw [erase_all_erase_all]; exact have_types_argOf hO hTW hxs hTs)
    simp only [env_types, env_vars, Inox.Bridge.resolve_empty hO] at hr
    rwa [erase_erase] at hr
  | _ => simp at h

end Inox.Joined
