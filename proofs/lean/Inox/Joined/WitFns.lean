/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Read

/-!
# Witnesses of function values

A counterexample of a quantifier over function values is a value that Inox gives the type of the
parameter of the quantifier. Where the link applies the function values of a type with the same
erasure through a function `g` of the query (`Link.wa`), of parameters that `ArgOf` types as Inox
does and of a result that `OfTy` types as Inox does, the counterexample is a function value of
the type of `g` as `FunPlain` types it: Inox types the closure and its applications without
refinements alike.
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (OfTy)

theorem erase_all_length : ∀ Ts : List Ty, (erase_all Ts).length = Ts.length
  | [] => rfl
  | _ :: Ts => by simp only [erase_all, List.length_cons, erase_all_length Ts]

/-- A type whose base is of integers or Booleans erases to its base. -/
theorem erase_baseTy_ib (U : Ty) (h : intOrBool (baseTy U) = true) : erase U = baseTy U := by
  rw [erase_baseTy U]
  generalize baseTy U = B at h
  cases B <;> simp_all [intOrBool, erase]

theorem erase_all_ib : ∀ {Ts : List Ty}, (∀ T ∈ Ts, intOrBool T = true) → erase_all Ts = Ts
  | [], _ => rfl
  | T :: Ts, h => by
    have h1 := h T List.mem_cons_self
    simp only [erase_all, erase_all_ib fun U hU => h U (List.mem_cons_of_mem _ hU)]
    cases T <;> simp_all [intOrBool, erase]

/-- `FunInner` only reads the types of integers and Booleans of a type of function values, which
are the same at its erasure. -/
theorem funInner_erase {O : Oracle} {R : InputRead} {U : Ty} {r : Value}
    (h : FunInner O R (erase U) r) : FunInner O R U r := by
  cases U with
  | FunctionType Ts U' =>
    intro hTs hU
    have hg := erase_all_ib hTs
    have hU' := erase_baseTy_ib U' hU
    have hb : baseTy (baseTy U') = baseTy U' := by
      generalize hB : baseTy U' = B at hU
      cases B <;> simp_all [intOrBool, baseTy]
    simp only [erase, FunInner, hg, hU', hb] at h
    obtain ⟨h1, h2⟩ := h hTs hU
    exact ⟨(admissible_of_erase (by simp only [erase, hU', hg]; rw [← hU', erase_erase])).trans h1,
      by rw [hg]; exact h2⟩
  | _ => trivial

/-- A value that Inox gives, without variables of types, a type of function values `T` is a
function value of a type of function values with the same erasure, of parameters of `argFnOk`
and of a result of `resTyOk`, as `FunPlain` types it. -/
theorem funPlain_of_has_type {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) {vars : List Binding} {T : Ty} {Ts : List Ty} {U : Ty}
    {v : Value} (hT : (∃ As W, T = .FunctionType As W) ∨ ∃ qs W, T = .PiType qs W)
    (he : erase (.FunctionType Ts U) = erase T)
    (hTs : ∀ A ∈ Ts, argFnOk R.ctors R.sorts A = true) (hU : resTyOk R.ctors R.sorts U = true)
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
      rw [show env_types (.Env [] vars) = [] from rfl, resolve_all_empty hO] at hps
      rw [show env_types (.Env [] vars) = [] from rfl, resolve_empty hO, hTW.admitted] at hadm
      refine ⟨(admissible_of_erase hE).trans hadm, ⟨ps, b, e, rfl, by rw [hps, hA]⟩, fun xs hxs qa hqa n r ha => ?_⟩
      have hvs := have_types_argOf hO hTW (vars := vars) hxs hTs
      rw [hA] at hvs
      have hr := (fht_with hO hTW hf hqa ha).2.1 (by
        simp only [env_types, env_vars, resolve_all_empty hO]; exact hvs)
      simp only [env_types, env_vars, resolve_empty hO] at hr
      rw [← hW] at hr
      exact ⟨ofTy_resE hO hTW hU hr, fun _ => funInner_erase (funInner_of hO hTW hr)⟩
    | _ => simp at h
  · simp only [erase, Ty.FunctionType.injEq] at he
    obtain ⟨hA, hW⟩ := he
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v with
    | ClosureV ps b e =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hps, hf⟩, -, hadm⟩ := h
      rw [show env_types (.Env [] vars) = [] from rfl, resolve_params_empty hO] at hps
      rw [show env_types (.Env [] vars) = [] from rfl, resolve_empty hO, hTW.admitted] at hadm
      refine ⟨(admissible_of_erase hE).trans hadm, ⟨ps, b, e, rfl, by rw [hps, hA]⟩, fun xs hxs qa hqa n r ha => ?_⟩
      have hvs := have_types_argOf hO hTW (vars := vars) hxs hTs
      rw [hA] at hvs
      have hlen : xs.length = (param_ids qs).length := by
        have := congrArg List.length hA
        rw [erase_params_types] at this
        simp only [erase_all_length] at this
        rw [Inox.Simplified.param_ids_length, ← param_types_len, ← this]; exact hxs.length_eq
      obtain ⟨bs, hbs⟩ := Inox.Simplified.bind_of_length (param_ids qs) xs hlen
      have hr := (pht_with hO hTW hf hqa hbs ha).1 (by
        simp only [env_types, env_vars, resolve_params_empty hO]; exact hvs)
      simp only [env_types, env_vars, resolve_empty hO] at hr
      rw [← hW] at hr
      exact ⟨ofTy_resE hO hTW hU hr, fun _ => funInner_erase (funInner_of hO hTW hr)⟩
    | _ => simp at h

end Inox.Joined
