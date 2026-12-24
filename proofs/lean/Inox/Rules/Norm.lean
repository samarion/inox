/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Reached.Check
public import Inox.Rules.Flat
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Terms with the definitions of the certificate in place

The solver names the values of the lets and of the arguments of a query, and the calls of the
certificate have these names where the bodies of the functions have the terms. `Paths.norm` puts
the definitions in the place of the names. `Inox/Rules/NormSound.lean` proves that this doesn't change what
the terms and the calls mean.
-/

namespace Inox.Rules

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Bridge

/-- The sort of `t` is known, and isn't that of regular expressions. -/
def valueSortB (t : SmtTerm) : Bool :=
  !decide (__smtx_typeof t = SmtType.None) && !decide (__smtx_typeof t = SmtType.RegLan)

/-- The constants of the definitions `ds` that aren't Booleans, with their definitions. -/
def bindsOf (ds : List (SmtTerm × SmtTerm)) : List (native_String × SmtType × SmtTerm) :=
  ds.filterMap fun d => match d.1 with
    | .UConst s T => if decide (Unreserved s) && !decide (T = SmtType.Bool) && plainHead d.2 &&
        valueSortB d.2 then some (s, T, d.2) else none
    | _ => none

theorem bindsOf_append (ds es : List (SmtTerm × SmtTerm)) :
    bindsOf (ds ++ es) = bindsOf ds ++ bindsOf es := List.filterMap_append

/-- The constants that aren't Booleans, with their definitions. -/
def _root_.Inox.Bridge.Paths.binds (p : Paths) : List (native_String × SmtType × SmtTerm) :=
  bindsOf p.defs

/-- The term `t` with the definitions `σ` in place, up to `n` times over. -/
def normT (σ : List (native_String × SmtType × SmtTerm)) : Nat → SmtTerm → SmtTerm
  | 0, t => t
  | n + 1, t =>
    if noBinder t then
      let t' := substSmt σ t
      if t' = t then t else normT σ n t'
    else t

/-- The term `t` with the definitions of `p` in place, and its sums, products, conjunctions and
disjunctions grouped to the right. -/
def _root_.Inox.Bridge.Paths.norm (p : Paths) (t : SmtTerm) : SmtTerm := flatT (normT p.binds 8 t)

/-- The terms `t` and `u` are the same with the definitions of `p` in place, or once they are reduced
under `K` too: Inox leaves out of a body the operands that the values of captured variables or of
arguments decide, such as `true` in a conjunction. -/
def _root_.Inox.Bridge.Paths.same (p : Paths) (K : List (SmtTerm × Bool)) (t u : SmtTerm) : Bool :=
  let t' := p.norm t
  let u' := p.norm u
  decide (t' = u') || decide (red K t' = red K u')

/-- The call `c` with the definitions of `p` in place in its arguments. -/
def _root_.Inox.Bridge.Paths.normCall (p : Paths) (c : SmtTerm) : SmtTerm :=
  spine (smtHead c) ((smtArgs c).map p.norm)

/-- The literals `K`, also with the definitions of constants in place, where that changes them. -/
def _root_.Inox.Bridge.Paths.withNorm (p : Paths) (K : List (SmtTerm × Bool)) : List (SmtTerm × Bool) :=
  K ++ (K.map fun k => (p.norm k.1, k.2)).filter fun k => !K.contains k

/-! ## The arguments of calls -/

private theorem spine_append : ∀ (f : SmtTerm) (xs ys : List SmtTerm),
    spine f (xs ++ ys) = spine (spine f xs) ys
  | _, [], _ => rfl
  | f, x :: xs, ys => spine_append (.Apply f x) xs ys

/-- The number of arguments of the application `t`. -/
def applyDepth : SmtTerm → Nat
  | .Apply f _ => applyDepth f + 1
  | _ => 0

theorem spine_smtHead_smtArgs (c : SmtTerm) : spine (smtHead c) (smtArgs c) = c := by
  have haux : ∀ n t, applyDepth t ≤ n → spine (smtHead t) (smtArgs t) = t := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro t hle
      unfold smtHead
      split
      · next f a =>
        have hlt : applyDepth f < n := by change applyDepth f + 1 ≤ n at hle; omega
        change spine (smtHead f) (smtArgs f ++ [a]) = .Apply f a
        rw [spine_append, ih (applyDepth f) hlt f (Nat.le_refl _)]; rfl
      · next t' hne =>
        unfold smtArgs
        split
        · next f a => exact absurd rfl (hne f a)
        · rfl
  exact haux (applyDepth c) c (Nat.le_refl _)

end Inox.Rules
