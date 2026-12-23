/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Read
import Inox.Joined.TcvOfTyped

/-!
# The types without refinements whose values are those of type-checked closures

`typedTy` are types whose values, as Inox types them, are values of type-checked closures and the
converse (`typed_of_tcv`), and `noFun` those of them whose values keep no function values.
-/

namespace Inox.Joined

open Inox.Semantics

mutual
/-- A type without refinements whose values are those of type-checked closures, as Inox types them
where functions are partial, or where the type has no function values (`typed_of_tcv`): of
`argTyOk0`, tuples, sets and maps of such types, whose elements and keys equality compares as values
(`elemTy`), and function values of such results. The parameters of the function values are of any
types that keep no sets, bags or maps, whose types don't tell those that they are stored with. -/
def typedTy (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .FunctionType Ts U => tcvTys ss (tcvSorts cs ss) Ts && typedTy cs ss U
  | .TupleType Ts => typedTys cs ss Ts
  | .SetType T => elemTy T && argTyOk0 cs ss T
  | .MapType K V => elemTy K && argTyOk0 cs ss K && typedTy cs ss V
  | T => argTyOk0 cs ss T
/-- `typedTy` of each type. -/
def typedTys (cs : List Constructor) (ss : List ADTSort) : List Ty → Bool
  | [] => true
  | T :: Ts => typedTy cs ss T && typedTys cs ss Ts
end

mutual
/-- The values of the type keep no function values, where it is of `typedTy`. -/
def noFun : Ty → Bool
  | .FunctionType _ _ => false
  | .TupleType Ts => noFuns Ts
  | .MapType _ V => noFun V
  | _ => true
/-- `noFun` of each type. -/
def noFuns : List Ty → Bool
  | [] => true
  | T :: Ts => noFun T && noFuns Ts
end

end Inox.Joined
