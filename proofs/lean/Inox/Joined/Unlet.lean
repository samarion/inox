/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.FEval

/-!
# The lets of the elements of sets and of the defaults of maps

Under partial functions, Inox names the elements of the sets of the unfolded typings, and the
defaults of their maps, by lets of the source: `let x = e in {x}` where `e` is a variable.
`unletE` replaces such a let by its body at the variable, which has the same value.
-/

namespace Inox.Joined

open Inox.Semantics

/-- `{e}` for `let x = e in {x}`, and the map without entries of the default `d` for that of `x`
under `let x = d`. -/
def unletV : Expr → Expr
  | .Let x (.Variable e) (.SetAdd (.FiniteSet [] U) (.Variable y)) =>
    if y = x then .SetAdd (.FiniteSet [] U) (.Variable e)
    else .Let x (.Variable e) (.SetAdd (.FiniteSet [] U) (.Variable y))
  | .Let x (.Variable d) (.FiniteMap [] (.Variable y) K V) =>
    if y = x then .FiniteMap [] (.Variable d) K V
    else .Let x (.Variable d) (.FiniteMap [] (.Variable y) K V)
  | e => e

/-- The unfolded typing `e` of a set or a map, with `unletV` of the sets and maps that it compares
the value with. -/
def unletE : Expr → Expr
  | .IfExpr (.Equals q s) t (.Assume (.Equals q' (.SetUnion s' r)) b) =>
    .IfExpr (.Equals q (unletV s)) t (.Assume (.Equals q' (.SetUnion (unletV s') r)) b)
  | .IfExpr (.Equals q s) t e => .IfExpr (.Equals q (unletV s)) t e
  | e => e

theorem fevalA_unletV {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    (e : Expr) : fevalA A G O P fuel env (unletV e) = fevalA A G O P fuel env e := by
  obtain ⟨ts, bs⟩ := env
  unfold unletV
  split
  · next x e U y =>
    split
    · next h =>
      subst h
      conv => rhs; rw [fevalA]
      rw [fevalA]
      simp only [feval_setA, fevalA, feval_listA, set_insert_all, env_bind, env_vars, env_types]
      cases lookup_var bs e <;> simp [lookup_var, set_elems, set_with]
    · rfl
  · next x d y K V =>
    split
    · next h =>
      subst h
      conv => rhs; rw [fevalA]
      rw [fevalA]
      simp only [fevalA, feval_map_entriesA, env_bind, env_vars, env_types]
      cases lookup_var bs d <;> simp [lookup_var]
    · rfl
  · rfl

theorem fevalA_unletE {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    (e : Expr) : fevalA A G O P fuel env (unletE e) = fevalA A G O P fuel env e := by
  unfold unletE
  split
  · simp only [fevalA, feval_boolA, feval_setA, fevalA_unletV]
  · simp only [fevalA, feval_boolA, fevalA_unletV]
  · rfl

theorem feval_boolA_unletE {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    (e : Expr) : feval_boolA A G O P fuel env (unletE e) = feval_boolA A G O P fuel env e := by
  simp only [feval_boolA, fevalA_unletE]

end Inox.Joined
