/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Read

/-!
# Datatypes without refined fields

The datatypes of the query whose values reach no refined field (`plainNames`), of which the
program of the query types every value, and the types of the input whose maps are lowered to maps
of such keys and values (`mapsPlain`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

/-- The fields of the constructors `Rf` doesn't refine, of the datatypes of `ns`, are of types
of `ns`. -/
def plainFields (D : List Data) (Rf : List Refinement) (ns : List Id) : Bool :=
  D.all fun d => !ns.contains d.name ||
    d.ctors.all fun c => Rf.all (·.1 != c.1) && c.2.all fun f => foInB ns f.2

/-- The datatypes of `D` whose values reach no refined field: those that `D.length + 1` steps
keep. The check asks that the set is closed (`plainFields`), rather than relying on the number of
steps. -/
def plainNames (D : List Data) (Rf : List Refinement) : List Id :=
  (fun ns => (D.filter fun d => ns.contains d.name &&
    d.ctors.all fun c => Rf.all (·.1 != c.1) && c.2.all fun f => foInB ns f.2).map
      (·.name))^[D.length + 1] (D.map (·.name))

mutual
/-- The maps in the type `A` of the input are lowered to maps whose keys and values are of types of
`ns`: a map of the input says nothing of the values that a map of the query has at keys that no
value of the input is lowered to. So are the datatypes that are lowered along the types of their
fields, which may be such maps. -/
def mapsPlain (τs : List (Id × Id)) (M : List (Ty × Id)) (ns : List Id) : Ty → Bool
  | .RefinementType _ T _ => mapsPlain τs M ns T
  | .SetType A => mapsPlain τs M ns A
  | .TupleType Ts => mapsPlains τs M ns Ts
  | .MapType A B => foInB ns (lowTy τs M A) && foInB ns (lowTy τs M B)
  | .ADTType s Us => !richIn M s Us || foInB ns (lowTy τs M (.ADTType s Us))
  | _ => true
/-- `mapsPlain` of each type. -/
def mapsPlains (τs : List (Id × Id)) (M : List (Ty × Id)) (ns : List Id) : List Ty → Bool
  | [] => true
  | T :: Ts => mapsPlain τs M ns T && mapsPlains τs M ns Ts
end

end Inox.Joined
