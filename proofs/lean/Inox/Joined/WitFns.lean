/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.TypePreservation

/-!
# Witnesses of function values

A counterexample of a quantifier over function values is a value that Inox gives the type of the
parameter of the quantifier. Where the link applies the function values of a type with the same
erasure through a function `g` of the query (`Link.wa`), of parameters of `argShapeOk` and of a
result of `resTyOkS`, the counterexample is a function value of the type of `g` as `FunPlain`
types it: its body type checks at that type without refinements (`ofTy_apply_of_admissible`).
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (OfTy)

/-- A value that Inox gives, without variables of types, a type of function values `T` is a
function value of a type of function values with the same erasure, of parameters of `argShapeOk`
and of a result of `resTyOkS`, as `FunPlain` types it, where `FunInner` holds of the results. -/
theorem funPlain_of_has_type {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) {vars : List Binding} {T : Ty} {Ts : List Ty} {U : Ty}
    {v : Value} (hT : (∃ As W, T = .FunctionType As W) ∨ ∃ qs W, T = .PiType qs W)
    (he : erase (.FunctionType Ts U) = erase T)
    (hTs : ∀ A ∈ Ts, argShapeOk R.ctors R.sorts A = true) (hU : resTyOkS U = true)
    (hI : ∀ r, FunInner O R U r)
    (h : O.has_type R.program (.Env [] vars) v T = true) :
    FunPlain O R (.FunctionType Ts U) v := by
  have hE := he
  rcases hT with ⟨As, W, rfl⟩ | ⟨qs, W, rfl⟩
  · simp only [erase, Ty.FunctionType.injEq] at he
    obtain ⟨hA, hW⟩ := he
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v with
    | ClosureV ps b e =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hps, hf⟩, -, hadm⟩ := h
      rw [show env_types (.Env [] vars) = [] from rfl, Inox.Bridge.resolve_all_empty hO] at hps
      rw [show env_types (.Env [] vars) = [] from rfl, Inox.Bridge.resolve_empty hO, hTW.admitted] at hadm
      refine ⟨(admissible_of_erase hE).trans hadm, ⟨ps, b, e, rfl, by rw [hps, hA]⟩, fun xs hxs qa hqa n r ha => ⟨?_, fun _ => hI r⟩⟩
      exact ofTy_apply_of_admissible hO (by simp only [erase]) hTs hU
        ((admissible_of_erase hE).trans hadm) hxs ha
    | _ => simp at h
  · simp only [erase, Ty.FunctionType.injEq] at he
    obtain ⟨hA, hW⟩ := he
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v with
    | ClosureV ps b e =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hps, hf⟩, -, hadm⟩ := h
      rw [show env_types (.Env [] vars) = [] from rfl, Inox.Bridge.resolve_params_empty hO] at hps
      rw [show env_types (.Env [] vars) = [] from rfl, Inox.Bridge.resolve_empty hO, hTW.admitted] at hadm
      refine ⟨(admissible_of_erase hE).trans hadm, ⟨ps, b, e, rfl, by rw [hps, hA]⟩, fun xs hxs qa hqa n r ha => ⟨?_, fun _ => hI r⟩⟩
      exact ofTy_apply_of_admissible hO (by simp only [erase]) hTs hU
        ((admissible_of_erase hE).trans hadm) hxs ha
    | _ => simp at h

end Inox.Joined
