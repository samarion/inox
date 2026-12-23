/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Read

/-!
# The types of elements of which every value of the query is one of the input

Each value of the type that a type of `upTy` is lowered to is what a value of the type is lowered to
(`ek_up` in `ElemUp`).
-/

namespace Inox.Joined

open Inox.Semantics

mutual
/-- The type `A` of elements holds no rounding modes, whose bit-vectors aren't all codes of one, its
type parameters have a datatype, and its datatypes are of `dk`. -/
def upTy (τs : List (Id × Id)) (dk : Id → List Ty → Bool) : Ty → Bool
  | .RoundingModeType => false
  | .TypeParameter a => (τs.lookup a).isSome
  | .ADTType s Us => dk s Us
  | .RefinementType _ T _ => upTy τs dk T
  | .TupleType Ts => upTys τs dk Ts
  | .SetType A => upTy τs dk A
  | .MapType A B => upTy τs dk A && upTy τs dk B
  | _ => true
/-- `upTy` of each type. -/
def upTys (τs : List (Id × Id)) (dk : Id → List Ty → Bool) : List Ty → Bool
  | [] => true
  | T :: Ts => upTy τs dk T && upTys τs dk Ts
end

end Inox.Joined
