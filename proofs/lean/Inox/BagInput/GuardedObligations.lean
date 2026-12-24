/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.GuardQuery
public import Inox.Joined.CollsAsk
public import Inox.Joined.EqAlikeOf
import all Inox.Semantics

@[expose] public section

/-!
# What the guarded interpretations ask of collections

Where the equality of values of two programs agrees, so do the distinct values of the one and of the other, so that
what `Ask.admitted` asks of the collections of the one, `Ask.colls` asks of those of the other
(`Ask.colls_of_admitted_alike`). The programs of the input with any interpretations and with their stand-ins have the
constructors and the sorts of the input, so where no sort has an equality of its own (`sortsNoEq`, which `guardNoFn`
asks), their equalities of values agree (`eqAlike_inputs`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bridge Inox.Joined

section
variable {O : Oracle} {P Pe : Program}

/-- Where the equality of values of `P` and that of `Pe` agree, so do their distinct values. -/
theorem distinct_values_of_alike (hO : O.SoundRest) (hEq : EqAlike O P Pe) (n : Int) :
    ∀ xs, distinct_values O P n xs = distinct_values O Pe n xs
  | [] => by simp only [distinct_values]
  | x :: xs => by
    have he : O.value_eq P n = O.value_eq Pe n := funext fun a => funext fun b => hEq n a b
    have hs : O.set_contains P n = O.set_contains Pe n := by
      rw [(Intended.soundRest_lists hO P n).2.1, (Intended.soundRest_lists hO Pe n).2.1, he]
    simp only [distinct_values, hs, distinct_values_of_alike hO hEq n xs]

/-- What `Ask.admitted` asks of the collections of `P`, `Ask.colls` asks of those of `Pe`, where their constructors,
their sorts and their equalities of values agree. -/
theorem Ask.colls_of_admitted_alike (hO : O.SoundRest) (hEq : EqAlike O P Pe) (hc : pCs P = pCs Pe)
    (hs : pSs P = pSs Pe) {T : Ty} {v : Value} (h : Ask.admitted O P T v) : Ask.colls O Pe T v := by
  cases T
  case SetType T =>
    show Ask.admitted O Pe (.SetType T) v
    cases v
    case SetV t xs =>
      obtain ⟨n, h⟩ := h
      show ∃ n, distinct_values O Pe n xs = .Ok true
      exact ⟨n, by rwa [← distinct_values_of_alike hO hEq]⟩
    all_goals trivial
  case BagType T =>
    show Ask.admitted O Pe (.BagType T) v
    cases v
    case BagV t xs =>
      obtain ⟨he, hk, n, h⟩ := h
      show eqTy (pSs Pe) (eqSorts (pCs Pe) (pSs Pe) true) true (erase T) = true ∧
        (∀ x k, BagEntry.BagEntry x k ∈ xs → 0 < k) ∧ ∃ n, distinct_values O Pe n (bag_elems xs) = .Ok true
      exact ⟨by rwa [← hc, ← hs], hk, n, by rwa [← distinct_values_of_alike hO hEq]⟩
    all_goals trivial
  case MapType K V =>
    show Ask.admitted O Pe (.MapType K V) v
    cases v
    case MapV kt vt xs d =>
      obtain ⟨n, h⟩ := h
      show ∃ n, distinct_values O Pe n (map_keys xs) = .Ok true
      exact ⟨n, by rwa [← distinct_values_of_alike hO hEq]⟩
    all_goals trivial
  all_goals trivial

end

/-- `sortsNoEq` is `noEqs` of the sorts. -/
theorem noEqs_of_sortsNoEq {R : InputRead} (h : sortsNoEq R = true) : noEqs R.sorts = true := h

/-- The programs of the input with any interpretations, or with their stand-ins, have the constructors and the sorts of
the input. -/
theorem pCs_program (R : InputRead) : pCs R.program = R.ctors := by
  unfold InputRead.program; rfl

theorem pSs_program (R : InputRead) : pSs R.program = R.sorts := by
  unfold InputRead.program; rfl

theorem pCs_standInProgram (R : InputRead) : pCs (standInProgram R) = R.ctors := rfl

theorem pSs_standInProgram (R : InputRead) : pSs (standInProgram R) = R.sorts := rfl

/-- Where no sort of the input has an equality of its own, the equalities of values of any two programs with its
constructors and its sorts agree: those of the input with any interpretations, and with their stand-ins. -/
theorem eqAlike_inputs {O : Oracle} (hO : O.SoundRest) {R : InputRead} (h : sortsNoEq R = true) {P Pe : Program}
    (hc : pCs P = R.ctors) (hs : pSs P = R.sorts) (hc' : pCs Pe = R.ctors) (hs' : pSs Pe = R.sorts) :
    EqAlike O P Pe :=
  eqAlike_of_noEqs hO (hc.trans hc'.symm) (hs.trans hs'.symm) (by rw [hs]; exact noEqs_of_sortsNoEq h)

/-- **What `Ask.admitted` asks of the collections of the program of the input with interpretations, `Ask.colls` asks
of those of the program of any stand-ins**, where no sort has an equality of its own. This is `hAd` of `hq_of_parts`
at `Ask.colls O (standInProgram _)`. -/
theorem colls_standIn_of_admitted {O : Oracle} (hO : O.SoundRest) {R0 : InputRead} (h : sortsNoEq R0 = true)
    (is is' : List Interpretation) (T : Ty) (v : Value)
    (hv : Ask.admitted O ({ R0 with interps := is } : InputRead).program T v) :
    Ask.colls O (standInProgram { R0 with interps := is' }) T v :=
  Ask.colls_of_admitted_alike hO
    (eqAlike_inputs hO (R := { R0 with interps := is }) h (pCs_program _) (pSs_program _)
      (pCs_standInProgram _) (pSs_standInProgram _))
    ((pCs_program _).trans (pCs_standInProgram _).symm) ((pSs_program _).trans (pSs_standInProgram _).symm) hv

end Inox.BagInput
