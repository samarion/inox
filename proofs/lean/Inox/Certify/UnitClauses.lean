/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Reached.Sound
public import Inox.TypedTerms.Literals
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The equations that clauses give outright

`unitsOf` gives the conclusions of the clauses whose hypotheses are conclusions of others, and
`joinUnits` the equalities of the terms that two of these say are equal to the same call. The cache that
decides what follows from clauses (`Inox.Refute.RCache`) compares terms as they are written, and doesn't
find these by itself.
-/

namespace Inox.Certify

open Eo SmtEval Smtm

/-- The term `h` is among `U`, true by its literals, or the equality of a term with itself. -/
def heldBy (U : List SmtTerm) (h : SmtTerm) : Bool :=
  (match Inox.TypedTerms.groundVal h with | some (.Boolean true) => true | _ => false) || U.contains h || match h with
    | .eq a b => decide (a = b)
    | _ => false

/-- The conclusion of the clause `t`, where its hypotheses are among `U` or trivial. -/
def leafOf (U : List SmtTerm) : SmtTerm → Option SmtTerm
  | .imp h c =>
    if heldBy U h then leafOf U c else none
  | t => some t

/-- The conclusions of the clauses `X` whose hypotheses are conclusions of others, in `n` rounds. -/
def unitsOf (X : List SmtTerm) : Nat → List SmtTerm
  | 0 => []
  | n + 1 => (X.filterMap (leafOf (unitsOf X n))).eraseDups

/-- The equalities of the terms that `U` says are equal to the same application. -/
def joinUnits (U : List SmtTerm) : List SmtTerm :=
  U.flatMap fun
    | .eq (.Apply f x) a => U.filterMap fun
      | .eq c b => if decide (c = .Apply f x) && decide (a ≠ b) then some (.eq a b) else none
      | _ => none
    | _ => []

theorem eval_eq_trans {u v w : SmtValue} (h1 : __smtx_model_eval_eq u v = .Boolean true)
    (h2 : __smtx_model_eval_eq u w = .Boolean true) : __smtx_model_eval_eq v w = .Boolean true := by
  cases u <;> cases v <;> cases w <;> simp_all [__smtx_model_eval_eq, native_veq]

theorem heldBy_true {M : SmtModel} {U : List SmtTerm}
    (hU : ∀ u ∈ U, __smtx_model_eval M u = .Boolean true) {h : SmtTerm} (hh : heldBy U h = true) :
    __smtx_model_eval M h = .Boolean true := by
  simp only [heldBy, Bool.or_eq_true, List.contains_iff_mem] at hh
  rcases hh with (hh | hh) | hh
  · split at hh
    · next hv => exact Inox.TypedTerms.groundVal_eval h hv
    · cases hh
  · exact hU _ hh
  · split at hh
    · next a b =>
      obtain rfl := of_decide_eq_true hh
      exact Inox.Fresh.eval_eq_self _
    · cases hh

theorem leafOf_true {M : SmtModel} {U : List SmtTerm}
    (hU : ∀ u ∈ U, __smtx_model_eval M u = .Boolean true) :
    ∀ {t c : SmtTerm}, leafOf U t = some c → __smtx_model_eval M t = .Boolean true →
      __smtx_model_eval M c = .Boolean true := by
  intro t
  fun_induction leafOf U t with
  | case1 h b hh ih =>
    intro c hc ht
    refine ih hc ?_
    have hht := heldBy_true hU hh
    change __smtx_model_eval_imp (__smtx_model_eval M h) (__smtx_model_eval M b) = _ at ht
    rw [hht] at ht
    generalize __smtx_model_eval M b = v at ht ⊢
    cases v <;> simp_all [__smtx_model_eval_imp, __smtx_model_eval_or, __smtx_model_eval_not, native_or, native_not]
  | case2 => intro c hc; cases hc
  | case3 => intro c hc ht; cases hc; exact ht

/-- The conclusions of `unitsOf` hold where the clauses do. -/
theorem unitsOf_true {M : SmtModel} {X : List SmtTerm}
    (hX : ∀ c ∈ X, __smtx_model_eval M c = .Boolean true) :
    ∀ n, ∀ u ∈ unitsOf X n, __smtx_model_eval M u = .Boolean true
  | 0, _, h => by cases h
  | n + 1, u, h => by
    obtain ⟨c, hc, h⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp h)
    exact leafOf_true (unitsOf_true hX n) h (hX c hc)

/-- The equalities of `joinUnits` hold where `U` does. -/
theorem joinUnits_true {M : SmtModel} {U : List SmtTerm}
    (hU : ∀ u ∈ U, __smtx_model_eval M u = .Boolean true) :
    ∀ c ∈ joinUnits U, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  obtain ⟨u, hu, hc⟩ := List.mem_flatMap.mp hc
  split at hc
  swap
  · cases hc
  next f x a =>
  obtain ⟨v, hv, hc⟩ := List.mem_filterMap.mp hc
  split at hc
  swap
  · cases hc
  next c' b =>
  split at hc
  swap
  · cases hc
  next h =>
  cases hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨rfl, -⟩ := h
  exact eval_eq_trans (hU _ hu) (hU _ hv)

end Inox.Certify
