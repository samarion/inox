/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Encoded

@[expose] public section

/-! # The types of the keys of maps that the checks accept (`keyTyOk`)

See `Inox.KeyTypes` for what they give.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Typing

/-- The type of the keys of the kind `k`, where the kind decides it: the integers, the Booleans and
the primitive types but the floating-point numbers. -/
def keyTyOf : Kind → Option Ty
  | .int => some .IntegerType
  | .bool => some .BooleanType
  | .prim .unit => some .UnitType
  | .prim .char => some .CharType
  | .prim .real => some .RealType
  | .prim .string => some .StringType
  | .prim (.bv sg w) => some (.BVType sg w)
  | .prim .rm => some .RoundingModeType
  | _ => none

/-- Whether `t` is the base type `u`. -/
def isBaseTy (u t : Ty) : Bool :=
  match u, t with
  | .IntegerType, .IntegerType | .BooleanType, .BooleanType | .UnitType, .UnitType
  | .CharType, .CharType | .RealType, .RealType | .StringType, .StringType
  | .RoundingModeType, .RoundingModeType => true
  | .BVType sg w, .BVType sg' w' => sg == sg' && w == w'
  | _, _ => false

mutual
/-- Types that every program counts as infinite, without type parameters: those with integers, reals
or strings in a tuple, a set, or a map. -/
def keyInfTy : Ty → Bool
  | .IntegerType | .RealType | .StringType => true
  | .RefinementType _ t _ => keyInfTy t
  | .TupleType ts => keyInfTys ts
  | .SetType t => keyInfTy t
  | .MapType k v => keyInfTy k || keyInfTy v
  | _ => false
def keyInfTys : List Ty → Bool
  | [] => false
  | t :: ts => keyInfTy t || keyInfTys ts
end

/-- The kinds that substitutions of elements keep (`KSub.kind`), up to their elements: all but
those of elements and of other type parameters. -/
def fixedKind : Kind → Bool
  | .elem _ | .other _ => false
  | _ => true

/-- The type that the kind `k` decides (`keyTyOf`), if it decides one, or else a type that every
program counts as infinite (`keyInfTy`). -/
def keyTyIn (k : Kind) (t : Ty) : Bool :=
  match keyTyOf k with
  | some u => isBaseTy u (erase t)
  | none => keyInfTy t

/-- The types of the keys of maps of the kind `k` that the checks accept: those of `keyTyIn`, at the
kinds that substitutions keep (`fixedKind`), so that substitutions keep them. The maps of each kind
then compare with an equivalence (`keyTyOk_maps`, in `Inox.KeyTypes`). -/
def keyTyOk (k : Kind) (t : Ty) : Bool := fixedKind k && keyTyIn k t

end Inox.Encoded
