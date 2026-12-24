/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.ExprEq
import all Inox.Semantics

@[expose] public section

/-!
# The mode of the classes of functions

Whether the classes of the codes relate functions by their results (`Inox/Joined/PerClass.lean`), as
the link asks for where functions are total and the input compares ones that take functions.
-/

namespace Inox.Joined

open Inox.Semantics

mutual
/-- Whether `T` is an instance of `p`, a type without refinements. -/
def tyMatch : Ty → Ty → Bool
  | .TypeParameter _, _ => true
  | .FunctionType As U, .FunctionType Bs V => tysMatch As Bs && tyMatch U V
  | .TupleType As, .TupleType Bs => tysMatch As Bs
  | .SetType A, .SetType B | .BagType A, .BagType B => tyMatch A B
  | .MapType A B, .MapType A' B' => tyMatch A A' && tyMatch B B'
  | .ADTType s As, .ADTType s' Bs => s == s' && tysMatch As Bs
  | p, T => tyBeq p T
/-- `tyMatch` of each type. -/
def tysMatch : List Ty → List Ty → Bool
  | [], [] => true
  | p :: ps, T :: Ts => tyMatch p T && tysMatch ps Ts
  | _, _ => false
end

/-- Whether the type `T` of functions is an instance of a type of `lo`, those whose function values needn't
terminate at every argument. -/
def looseIn (lo : List Ty) (T : Ty) : Bool := lo.any (tyMatch · T)

/-- Whether the classes of the codes relate functions by their results. -/
class ByResults where
  on : Bool
  /-- the types of functions, of infinitely many classes, whose codes are all the integers, as the
  query needs where it quantifies over their function values and compares them (`FullCodes.lean`) -/
  fulls : List Inox.Semantics.Ty
  /-- the types of functions whose function values needn't terminate at every argument where functions
  are total, as those of a type with refined parameters outside of the refinements, which their codes
  leave out: where the classes go by results, two of these function values are the same if neither has
  a result, or both have the same. A type parameter stands for every type -/
  looses : List Inox.Semantics.Ty := []

/-- Whether all the integers are codes of function values of the type `T` (`ByResults.fulls`). -/
def ByResults.full [ByResults] (T : Inox.Semantics.Ty) : Bool :=
  ByResults.fulls.any (tyBeq · T)

/-- Whether the function values of the type `T` needn't terminate (`ByResults.looses`). -/
def ByResults.looseT [ByResults] (T : Inox.Semantics.Ty) : Bool :=
  looseIn ByResults.looses T

end Inox.Joined
