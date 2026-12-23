/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.ExprEq
import Inox.Joined.KnownTy
import Inox.Quotient.Match

/-!
# The ranks of types

Inox gives a function value its type if its results have theirs, and if it takes arguments that are
the same to results that are the same (`congruent`). `rankedOk` checks a list of types, each with a
rank and a mark: `false` for the types that values of type-checked closures must have, `true` for
those whose values must be told apart by what evaluation finds of them (`SameTy`), which asks in turn
that the parameters of their functions have their types. Both are proved by one induction on the
ranks (`typed_of_tcad_terminates`). `rankTypes` collects such a list from a type: for enough steps
and a rank that is large enough, at types from which finitely many types are reached, and none of
whose function values has a result that holds a function value of its own type, at any depth.
-/

namespace Inox.Joined

open Inox.Semantics

/-- The equality of types is decided by `tyBeq`. -/
local instance tyDecEq : DecidableEq Ty := fun a b =>
  if h : tyBeq a b = true then .isTrue (tyBeq_eq a b h)
  else .isFalse fun e => h (e ▸ tyBeq_refl a)

/-- The types of the parts of the values of a type, outside of functions. -/
def holdTys (cs : List Constructor) (ss : List ADTSort) : Ty → List Ty
  | .TupleType Ts => Ts
  | .SetType T | .BagType T => [T]
  | .MapType K V => [K, V]
  | .ADTType s tps => cs.flatMap fun
    | .Constructor c _ _ => ((ctorTys cs ss s tps c).map erase_all).getD []
  | _ => []

/-- Types whose values are values of type-checked closures for any answers that agree with
determination: those of `HasTyOk` and those of `knTy`. -/
def opensTy (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  decide (erase T = T) && (HasTyOk ss T || knTy ss (shSorts cs ss) (tcvSorts cs ss) T)

/-- What `rankedOk` asks of a type `T` whose values must have the type, at the rank `n`: the parts
of its values have theirs at the rank `n`, the results of its function values at a smaller one, and
the arguments and the results of its function values are told apart at the rank `n`. -/
def typedOk (cs : List Constructor) (ss : List ADTSort) (L : List (Nat × Bool × Ty))
    (n : Nat) (T : Ty) : Bool :=
  (holdTys cs ss T).all (fun U => decide ((n, false, U) ∈ L)) && match T with
    | .FunctionType Ts U => L.any (fun (m, b, V) => decide (m < n) && !b && decide (V = U)) &&
        decide ((n, true, U) ∈ L) && Ts.all fun V => decide ((n, true, V) ∈ L) && opensTy cs ss V
    | _ => true

/-- What `rankedOk` asks of a type `T` whose values must be told apart by what evaluation finds of
them, at the rank `n`: that it is first-order, or that the parts of its values and the results of its
function values are told apart, and the parameters of the latter have their types at a smaller
rank; the keys of maps must be first-order. -/
def toldOk (cs : List Constructor) (ss : List ADTSort) (L : List (Nat × Bool × Ty))
    (n : Nat) (T : Ty) : Bool :=
  foTy ss (foSorts cs ss) T || match T with
    | .TupleType Ts => Ts.all fun U => decide ((n, true, U) ∈ L)
    | .ADTType s _ => !sortEq ss s &&
        (holdTys cs ss T).all fun U => decide ((n, true, U) ∈ L)
    | .MapType K V => foTy ss (foSorts cs ss) K && decide ((n, true, V) ∈ L)
    | .FunctionType Ts U => decide ((n, true, U) ∈ L) && Ts.all fun V => opensTy cs ss V &&
        L.any fun (m, b, W) => decide (m < n) && !b && decide (W = V)
    | _ => false

/-- The ranked types `L` hold the types that `typedOk` and `toldOk` ask for, the latter for the
types marked with `true`. -/
def rankedOk (cs : List Constructor) (ss : List ADTSort) (L : List (Nat × Bool × Ty)) : Bool :=
  L.all fun
    | (n, false, T) => typedOk cs ss L n T
    | (n, true, T) => toldOk cs ss L n T

/-- The types that `typedOk` and `toldOk` ask for. -/
def rankNext (cs : List Constructor) (ss : List ADTSort) : Nat × Bool × Ty → List (Nat × Bool × Ty)
  | (n, false, .FunctionType Ts U) => (n - 1, false, U) :: (n, true, U) :: Ts.map fun V => (n, true, V)
  | (n, false, T) => (holdTys cs ss T).map fun U => (n, false, U)
  | (n, true, T) => if foTy ss (foSorts cs ss) T = true then [] else match T with
    | .FunctionType Ts U => (n, true, U) :: Ts.map fun V => (n - 1, false, V)
    | .MapType _ V => [(n, true, V)]
    | T => (holdTys cs ss T).map fun U => (n, true, U)

/-- The types that the types `w` reach, with their ranks, added to `L`, in some steps. -/
def rankClose (cs : List Constructor) (ss : List ADTSort) : Nat → List (Nat × Bool × Ty) →
    List (Nat × Bool × Ty) → List (Nat × Bool × Ty)
  | 0, _, L | _ + 1, [], L => L
  | k + 1, r :: w, L =>
    if r ∈ L then rankClose cs ss k w L else rankClose cs ss k (rankNext cs ss r ++ w) (r :: L)

/-- The ranked types that `T` reaches at the rank `n`, in `k` steps, if `rankedOk` accepts them. -/
def rankTypes (cs : List Constructor) (ss : List ADTSort) (k n : Nat) (T : Ty) :
    Option (List (Nat × Bool × Ty)) :=
  let L := rankClose cs ss k [(n, false, T)] []
  if (n, false, T) ∈ L ∧ rankedOk cs ss L = true then some L else none

/-- The sort `s` has no invariant, and the fields of its constructors have no refinement. -/
def bareSort (cs : List Constructor) (ss : List ADTSort) (s : Id) : Bool :=
  (cs.all fun | .Constructor _ s' fs => s' != s || Quotient.simpleA (param_types fs)) &&
    match lookup_sort ss s with
    | .Ok (.Sort _ _ inv _) => inv.isNone
    | _ => false

/-- The datatypes among the ranked types `L` are of sorts of `bareSort`. -/
def bareTypes (cs : List Constructor) (ss : List ADTSort) (L : List (Nat × Bool × Ty)) : Bool :=
  L.all fun
    | (_, false, .ADTType s _) => bareSort cs ss s
    | _ => true

/-- The types that `T` reaches are ranked (`rankTypes`), their data has no invariants and refinements,
and is of fields of `HasTyOk`; none is of functions, unless they are partial (`part`). -/
def rankTy (cs : List Constructor) (ss : List ADTSort) (part : Bool) (T : Ty) : Bool :=
  (cs.all fun | .Constructor _ _ fs => HasPsOk ss fs) && match rankTypes cs ss 1000 8 T with
    | some L => bareTypes cs ss L && (part || L.all fun
        | (_, false, .FunctionType _ _) => false
        | _ => true)
    | none => false

/-- A type without refinements whose values are those of type-checked closures, as Inox types them
where functions are partial (`typed_of_tcv`): of `flatTy`, or of ranked types (`rankTy`). -/
def typedTy (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  flatTy cs ss T || rankTy cs ss true T

/-- A type of `typedTy` whose values keep no function values: they are those of type-checked
closures, as Inox types them, where functions are total too. -/
def totalTy (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  noFun T && flatTy cs ss T || rankTy cs ss false T

end Inox.Joined
