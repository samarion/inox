/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Semantics

/-!
# Equalities of functions, read as propositions

Where the solver compares functions by their values (`function-equality extensional`), Inox's
equality of two values of a type that contains functions is extensional: the semantics doesn't
compare closures with `Equals`, which is stuck on them, but with the proposition `ExtEquals`
(`ext_equal`), which compares closures by their values at the arguments of the types of their
parameters, and tuples and values of datatypes by their components. The reader of the input reads
such an equality as `ExtEquals` (`propify`), where the types of its operands, as `tyOfE` infers
them, contain functions (`hasFn`). The connectives and the quantifiers over such a proposition
are then propositional ones (`PropNot`, `PropAnd`, `PropOr`, `PropImplies`, `PropIf`, `Forall`),
which the semantics evaluates to propositions, whose truth is the oracle's `holds`.

A constraint is then a proposition (`isPropE`), which holds where the oracle says it does, or a
Boolean expression, which holds where it evaluates to `true`.
-/

namespace Inox.PropRead

open Inox.Semantics

/-- The constraint `e` is a proposition: an expression that the semantics evaluates to a
proposition, of a propositional connective, a quantifier or an extensional equality, maybe under
bindings, assumptions and conditionals. -/
def isPropE : Expr → Bool
  | .PropAnd _ | .PropOr _ | .PropImplies _ _ | .PropNot _ | .PropEquals _ _ | .PropIf _ _ _
  | .Forall _ _ | .ExtEquals _ _ => true
  | .Let _ _ b | .Assume _ b | .PropAssume _ b => isPropE b
  | .IfExpr _ a b => isPropE a || isPropE b
  | _ => false

/-- The type `T` contains functions: of function values, or of tuples, datatypes, sets, bags or
maps that have components, fields, type arguments or elements that do. A datatype contains
functions where a field of one of its constructors does; `seen` are the sorts already looked at. -/
def hasFn (cs : List Constructor) : Nat → List Id → Ty → Bool
  | 0, _, _ => false
  | n + 1, seen, T => match T with
    | .FunctionType _ _ | .PiType _ _ => true
    | .TupleType Ts => Ts.any (hasFn cs n seen)
    | .SigmaType ps U => (U :: param_types ps).any (hasFn cs n seen)
    | .RefinementType _ B _ => hasFn cs n seen B
    | .SetType A | .BagType A => hasFn cs n seen A
    | .MapType K V => hasFn cs n seen K || hasFn cs n seen V
    | .ADTType s tps => tps.any (hasFn cs n seen) || (!seen.contains s &&
        cs.any fun
          | .Constructor _ s' fs => s' == s && (param_types fs).any (hasFn cs n (s :: seen)))
    | _ => false

/-- The type of the field `sel` of the constructors `cs`. -/
def fieldTy (cs : List Constructor) (sel : Id) : Option Ty :=
  cs.findSome? fun
    | .Constructor _ _ fs => fs.findSome? fun
      | .Param f T => if f == sel then some T else none

/-- The sort of the constructor `c`. -/
def ctorSort (cs : List Constructor) (c : Id) : Option Id :=
  cs.findSome? fun
    | .Constructor c' s _ => if c' == c then some s else none

/-- The type of `e`, where the variables of `Γ` are of their types and the functions of `fns`
have the results of their types, as far as it is needed to tell whether it contains functions: a
type of a datatype of a constructor doesn't have its type arguments where the expression doesn't
give them. -/
def tyOfE (cs : List Constructor) (fns : List (Id × Ty)) : Nat → List (Id × Ty) → Expr → Option Ty
  | 0, _, _ => none
  | n + 1, Γ, e => match e with
    | .Variable x => Γ.lookup x
    | .IntegerLiteral _ => some .IntegerType
    | .BooleanLiteral _ => some .BooleanType
    | .Lambda ps b => some (.FunctionType (param_types ps)
        ((tyOfE cs fns n (ps.map (fun | .Param x T => (x, T)) ++ Γ) b).getD .UnitType))
    | .Application f _ => match tyOfE cs fns n Γ f with
      | some (.FunctionType _ U) | some (.PiType _ U) => some U
      | _ => none
    | .FunctionInvocation f _ _ => fns.lookup f
    | .ADT c tps _ => (ctorSort cs c).map (.ADTType · tps)
    | .ADTSelector _ sel => fieldTy cs sel
    | .Tuple es => (es.mapM (tyOfE cs fns n Γ)).map .TupleType
    | .TupleSelect t i => match tyOfE cs fns n Γ t with
      | some (.TupleType Ts) => Ts[(i - 1).toNat]?
      | _ => none
    | .IfExpr _ a b => tyOfE cs fns n Γ a <|> tyOfE cs fns n Γ b
    | .Let x a b => match tyOfE cs fns n Γ a with
      | some T => tyOfE cs fns n ((x, T) :: Γ) b
      | none => tyOfE cs fns n Γ b
    | .Assume _ b => tyOfE cs fns n Γ b
    | .MapApply m _ => match tyOfE cs fns n Γ m with
      | some (.MapType _ V) => some V
      | _ => none
    | _ => none

/-- `e` with its equalities of values of types that contain functions read as `ExtEquals`, and the
connectives and the quantifiers over the propositions that it then has read as propositional
ones; and whether `e` is then a proposition. -/
def propify (cs : List Constructor) (fns : List (Id × Ty)) : Nat → List (Id × Ty) → Expr → Expr × Bool
  | 0, _, e => (e, false)
  | n + 1, Γ, e =>
    let go := propify cs fns n Γ
    let fnTy : Expr → Bool := fun a => match tyOfE cs fns 100 Γ a with
      | some T => hasFn cs 100 [] T
      | none => false
    match e with
    | .Equals a b =>
      let (a', pa) := go a
      let (b', pb) := go b
      if pa || pb then (.PropEquals a' b', true)
      else if fnTy a || fnTy b then (.ExtEquals a' b', true)
      else (.Equals a' b', false)
    | .Not a =>
      let (a', pa) := go a
      if pa then (.PropNot a', true) else (.Not a', false)
    | .And es =>
      let rs := es.attach.map fun ⟨x, _⟩ => go x
      if rs.any (·.2) then (.PropAnd (rs.map (·.1)), true) else (.And (rs.map (·.1)), false)
    | .Or es =>
      let rs := es.attach.map fun ⟨x, _⟩ => go x
      if rs.any (·.2) then (.PropOr (rs.map (·.1)), true) else (.Or (rs.map (·.1)), false)
    | .Implies a b =>
      let (a', pa) := go a
      let (b', pb) := go b
      if pa || pb then (.PropImplies a' b', true) else (.Implies a' b', false)
    | .IfExpr c a b =>
      let (c', pc) := go c
      let (a', pa) := go a
      let (b', pb) := go b
      if pc then (.PropIf c' a' b', true) else (.IfExpr c' a' b', pa || pb)
    | .Let x a b =>
      let (a', _) := go a
      let Γ' := match tyOfE cs fns 100 Γ a with
        | some T => (x, T) :: Γ
        | none => Γ
      let (b', pb) := propify cs fns n Γ' b
      (.Let x a' b', pb)
    | .Assume p b =>
      let (p', _) := go p
      let (b', pb) := go b
      (.Assume p' b', pb)
    | .BoolForall ps b =>
      let (b', pb) := propify cs fns n (ps.map (fun | .Param x T => (x, T)) ++ Γ) b
      if pb then (.Forall ps b', true) else (.BoolForall ps b', false)
    | .Lambda ps b =>
      (.Lambda ps (propify cs fns n (ps.map (fun | .Param x T => (x, T)) ++ Γ) b).1, false)
    | .Application f args =>
      (.Application (go f).1 (args.attach.map fun ⟨x, _⟩ => (go x).1), false)
    | .FunctionInvocation f tps args =>
      (.FunctionInvocation f tps (args.attach.map fun ⟨x, _⟩ => (go x).1), false)
    | .ADT c tps args => (.ADT c tps (args.attach.map fun ⟨x, _⟩ => (go x).1), false)
    | .Tuple es => (.Tuple (es.attach.map fun ⟨x, _⟩ => (go x).1), false)
    | e => (e, false)

end Inox.PropRead
