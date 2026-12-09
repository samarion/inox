/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.Check
import Inox.Bridge.Props
import Inox.PropRead

/-!
# The lowering of the propositions of the input

Where the input compares functions by their values, its constraints are propositions
(`Inox.PropRead`): extensional equalities of function values (`ExtEquals`) under the
propositional connectives, over Boolean expressions. The query compares the function values by
the integers of the model (`QH`, `Inox/Bridge/Props.lean`). `plowP` checks that a proposition is
lowered to an expression of the query that holds in that reading where the proposition holds,
and `plowN` that it is lowered to one that doesn't hold where the proposition doesn't: an
extensional equality of two variables of kinds of function values is lowered to the equality of
the expressions that the variables are lowered to, the connectives to the Boolean connectives,
and the Boolean expressions as `lowersCheck` lowers them. `plow_sound` shows it, given that the
lowering of Boolean expressions is sound (`LowOk`) and that the integers of the lowered function
values are equal exactly where the function values are extensionally equal (`ExtOk`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered Inox.Bridge
open Inox.PropRead (isPropE)

set_option linter.unusedSectionVars false

/-- The kinds of function values. -/
def fnKind : LK → Bool
  | .fn _ _ => true
  | .code _ => true
  | _ => false

/-- The kind of function values that `a` is lowered to as `a'`: that of the variable `a`, or of
the closures of the lambda `a` that the query names by the constant `a'`. -/
def fnKindOf (S : LSig) (Γ : Id → Option (Expr × LK)) : Expr → Expr → Option LK
  | .Variable x, _ => (Γ x).map Prod.snd
  | .Lambda _ _, .FunctionInvocation c _ [] => (S.lams c).map fun (_, _, h, m, _) => .fn h m
  | _, _ => none

/-- Whether the extensional equality of `a` and `b` is lowered to the equality of `a'` and `b'`:
both are lowered at the same kind of function values. -/
def extLow (S : LSig) (Γ : Id → Option (Expr × LK)) (a b a' b' : Expr) : Bool :=
  match fnKindOf S Γ a a', fnKindOf S Γ b b' with
  | some k, some k' =>
    fnKind k && LK.eqB k k' && lowersCheck S 1000 Γ a a' k && lowersCheck S 1000 Γ b b' k
  | _, _ => false

/-- Whether the extensional equality of `a` and `b`, where it doesn't hold, is lowered to the
equality of `a'` and `b'`: each is lowered at a kind of function values of its own. Function values
of distinct kinds call distinct functions, so their integers differ. -/
def extLowN (S : LSig) (Γ : Id → Option (Expr × LK)) (a b a' b' : Expr) : Bool :=
  match fnKindOf S Γ a a', fnKindOf S Γ b b' with
  | some k, some k' =>
    fnKind k && fnKind k' && lowersCheck S 1000 Γ a a' k && lowersCheck S 1000 Γ b b' k'
  | _, _ => false

mutual
/-- Whether the proposition `p` is lowered to `p'`, which holds where `p` holds. -/
def plowP (S : LSig) (Γ : Id → Option (Expr × LK)) (H : Expr → Expr → Bool) : Nat → Expr → Expr → Bool
  | 0, _, _ => false
  | n + 1, .ExtEquals a b, .Equals a' b' => extLow S Γ a b a' b'
  | n + 1, .PropNot p, .Not p' => plowN S Γ H n p p'
  | n + 1, .PropAnd ps, .And ps' => ps.length == ps'.length && plowPs S Γ H n ps ps'
  | n + 1, .PropImplies l r, .Implies l' r' => plowN S Γ H n l l' && plowP S Γ H n r r'
  | _ + 1, e, e' => !isPropE e && (H e e' || lowersCheck S 1000 Γ e e' .any)
/-- `plowP` of each proposition. -/
def plowPs (S : LSig) (Γ : Id → Option (Expr × LK)) (H : Expr → Expr → Bool) : Nat → List Expr → List Expr → Bool
  | n, p :: ps, p' :: ps' => plowP S Γ H n p p' && plowPs S Γ H n ps ps'
  | _, [], [] => true
  | _, _, _ => false
/-- Whether the proposition `p` is lowered to `p'`, which doesn't hold where `p` doesn't. -/
def plowN (S : LSig) (Γ : Id → Option (Expr × LK)) (H : Expr → Expr → Bool) : Nat → Expr → Expr → Bool
  | 0, _, _ => false
  | n + 1, .ExtEquals a b, .Equals a' b' => extLowN S Γ a b a' b'
  | n + 1, .PropNot p, .Not p' => plowP S Γ H n p p'
  | n + 1, .PropAnd ps, .And ps' => ps.length == ps'.length && plowNs S Γ H n ps ps'
  | _, _, _ => false
/-- `plowN` of each proposition. -/
def plowNs (S : LSig) (Γ : Id → Option (Expr × LK)) (H : Expr → Expr → Bool) : Nat → List Expr → List Expr → Bool
  | n, p :: ps, p' :: ps' => plowN S Γ H n p p' && plowNs S Γ H n ps ps'
  | _, [], [] => true
  | _, _, _ => false
end

end Inox.Joined
