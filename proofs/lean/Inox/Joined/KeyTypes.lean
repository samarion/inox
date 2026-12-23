/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Read

/-!
# The types of the keys of maps whose values their lowerings tell apart

The SMT value of what a key is lowered to gives the key for the types of `keyTyOk`. The maps of the
types of `mapKeysOk` have such keys, at any depth.
-/

namespace Inox.Joined

open Inox.Semantics

mutual
/-- The type `A` of keys: what its values are lowered to is told apart by the SMT values, for the
datatypes of `dk`. Reals and strings aren't of such types, as those that aren't normalized have the
SMT values of others, and neither are sets and maps, whose SMT values have the types of their
elements. -/
def keyTyOk (τs : List (Id × Id)) (dk : Id → Bool) : Ty → Bool
  | .IntegerType | .BooleanType | .BVType _ _ | .CharType | .UnitType => true
  | .FPType e s => decide (1 ≤ e ∧ 2 ≤ s)
  | .TypeParameter a => (τs.lookup a).isSome
  | .ADTType s [] => dk s
  | .RefinementType _ T _ => keyTyOk τs dk T
  | .TupleType Ts => keyTysOk τs dk Ts
  | _ => false
/-- `keyTyOk` of each type. -/
def keyTysOk (τs : List (Id × Id)) (dk : Id → Bool) : List Ty → Bool
  | [] => true
  | T :: Ts => keyTyOk τs dk T && keyTysOk τs dk Ts
end

mutual
/-- The types of the keys of the maps in `A` are of `keyTyOk`, its type parameters have a datatype,
and its floating-point numbers a format of the semantics. -/
def mapKeysOk (τs : List (Id × Id)) (dk : Id → Bool) : Ty → Bool
  | .TypeParameter a => (τs.lookup a).isSome
  | .FPType e s => decide (1 ≤ e ∧ 2 ≤ s)
  | .RefinementType _ T _ => mapKeysOk τs dk T
  | .TupleType Ts => mapsKeysOk τs dk Ts
  | .SetType A => mapKeysOk τs dk A
  | .MapType A B => keyTyOk τs dk A && mapKeysOk τs dk B
  | _ => true
/-- `mapKeysOk` of each type. -/
def mapsKeysOk (τs : List (Id × Id)) (dk : Id → Bool) : List Ty → Bool
  | [] => true
  | T :: Ts => mapKeysOk τs dk T && mapsKeysOk τs dk Ts
end

end Inox.Joined
