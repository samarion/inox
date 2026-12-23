/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.QuotTypes
import Inox.Joined.Foralls

/-!
# The choice of the functions of the quotients of a link

`Link.withQuots` finds the functions of the query that the quotients of the input are lowered to: the
class function of a quotient is the free function of the query from the datatype of the quotient to
itself, and a function that reads representations is lowered to the read of the field of the
datatype. The checks of the link (`quotLinkCheck`) say whether the choice is right, so no proof relies
on it.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Quotient (readB)

/-- The instances of `s` whose constructors have fields of kinds whose equality is kept, by at most `n`
rounds of leaving out those that haven't. -/
def keptInsts (tab : List (Id × List Ty × Id × List LK)) : Nat → List Id → List Id
  | 0, _ => []
  | n + 1, es =>
    let es' := es.filter fun s => tab.all fun (_, _, s', ks) => s' != s || ks.all (eqKind es.contains)
    if es'.length == es.length then es else keptInsts tab n es'

/-- The link `L` with the quotients of the input `R`, and the instances whose equality it keeps, where
each quotient that the link lowers has one class function in the query. -/
def Link.withQuots (R : InputRead) (r : TermSteps) (L : Link) : Option (Link × List Id) :=
  let P := R.program
  let D := dataOf r
  let tab := quotTab R L
  let quot := tab.filter fun (c, _) => (sort_equality P c).isSome
  let abs := quot.map fun (c, θ, _) =>
    match (L.ctorAt R c θ).bind (findCtor D) with
    | some (d, _, _) => match ((freeSigs r).filter fun s =>
        tysEqB (s.params.map Prod.snd) [.ADTType d.name []] && tysEqB [s.ret] [.ADTType d.name []]) with
      | [s] => some (c, θ, s.name)
      | _ => none
    | none => none
  if abs.any (·.isNone) then none else
  let sels := R.ctors.filterMap fun
    | .Constructor c _ [.Param f _] => if (sort_equality P c).isSome then some (c, f) else none
    | _ => none
  let readFns := R.funs.filterMap fun | .FunDef f _ _ _ _ _ => (readB P f).map (f, ·)
  let reads := readFns.flatMap fun (f, sel) => quot.filterMap fun (c, θ, s, ks) =>
    if sels.lookup c != some sel then none else
    match (L.ctorAt R c θ).bind (findCtor D), ks with
    | some (_, _, [(f', _)]), [k] => some (f, s, f', k)
    | _, _ => none
  let es := keptInsts tab (tab.length + 1) (tab.map (·.2.2.1)).eraseDups
  let fields := sels.map (·.2)
  let Q : Quots := Quots.mk (abs.filterMap id) reads fields (readFns.map (·.1))
  some ({ L with quots := some Q }, es)

end Inox.Joined
