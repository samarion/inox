/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.EncodesCheck
import Inox.ArgTyping
import Inox.SortTyping

/-!
# The types of elements that quantifiers may range over: the check

`elemOfCheck` decides that a type is one of those over which quantifiers may range as types of
elements of bags (`Inox.Encoded.ElemOf`), given sorts whose fields may hold bags, which `sortsCheck`
decides.
-/

namespace Inox.Input

open Inox.Semantics Inox.Bags Inox.Encoded

/-- The kind of the values of the elements `i`: that of the signature, or that of the integers, which
the values of type parameters are, where the signature knows them only as these elements. -/
def elemKindAt (S : CSig) (i : Nat) : Kind :=
  match S.sig.elemKind i with
  | .elem _ => .int
  | k => k

/-- Whether `T` is a type of elements that quantifiers may range over, whose values are of the kind `k`
(`Inox.Encoded.ElemOf`): a type parameter, whose values are integers, a type without bags, or a type of
bags, sets, maps or tuples of these, or one of the sorts `F` at type arguments, of a kind. The elements `i` of bags are of the type `T0 i`. -/
def elemOfCheck (N : Inox.Bags.Names) (S : CSig) (T0 : Nat → Ty)
    (F : List (Id × List Ty × Kind)) : Nat → Ty → Kind → Bool
  | 0, _, _ => false
  | n + 1, T, k =>
    (pureCheck S [] T && tyEq (encTy N T) T &&
      Inox.Local.plainTy (fun _ => false) (fun _ => true) T && kindEq k (pureKind S.paramKind T)) ||
    (match T with
      | .ADTType s args => F.any fun e => e.1 == s && tysEq e.2.1 args && kindEq e.2.2 k
      | _ => false) ||
    match k with
    | .elem i => tyEq (T0 i) T && inhKind (elemKindAt S i) && elemOfCheck N S T0 F n T (elemKindAt S i)
    | .int => match T with
      | .TypeParameter _ => true
      | _ => false
    | .bag i => match T with
      | .BagType A => tyEq (T0 i) A && elemOfCheck N S T0 F n A (elemKindAt S i)
      | _ => false
    | .set k => match T with
      | .SetType A => foCheck S k && elemOfCheck N S T0 F n A k
      | _ => false
    | .map k k' => match T with
      | .MapType A B => foCheck S k && elemOfCheck N S T0 F n A k && elemOfCheck N S T0 F n B k'
      | _ => false
    | .tuple [] => match T with
      | .TupleType [] => true
      | _ => false
    | .tuple (k :: ks) => match T with
      | .TupleType (t :: ts) =>
        elemOfCheck N S T0 F n t k && elemOfCheck N S T0 F n (.TupleType ts) (.tuple ks)
      | _ => false
    | _ => false

/-- The kinds of the fields of the constructor `c` of the sort `s` in its values of the kind `k`
(`Inox.Encoded.CtorKind`). -/
def ctorKinds (S : CSig) (c s : Id) (args : List Ty) (k : Kind) : Option (List Kind) :=
  match k with
  | .adt s' => if s' == s && args.isEmpty then
      match S.ctors.lookup c with
      | some (s2, fs) => if s2 == s then some (fs.map Prod.snd) else none
      | none => none
    else none
  | .app s' ks => if s' == s then
      match S.pctors.lookup c with
      | some (s2, fs) => if s2 == s then some ((substFields ks fs).map Prod.snd) else none
      | none => none
    else none
  | _ => none

/-- The fields `ps` of a constructor of a sort are of types that quantifiers may range over, with values
of the kinds `ks`, where the type parameters `tps` are `args`. -/
def fieldsOk (N : Inox.Bags.Names) (S : CSig) (T0 : Nat → Ty) (F : List (Id × List Ty × Kind))
    (tps : List Id) (args : List Ty) : List Param → List Kind → Bool
  | [], [] => true
  | .Param _ T :: ps, k :: ks =>
    let T' := fieldAt tps args T
    tyEq (erase T) T && elemOfCheck N S T0 F 1000 T' k && tyEq (erase T') T' && noBag N T' &&
      fieldsOk N S T0 F tps args ps ks
  | _, _ => false

/-- Whether the values of the sort `s` at `args` are of the kind `k`, where `sorts` defines the sorts
of the input that have no invariants and the fields may be of the sorts `F`. -/
def sortCheck (N : Inox.Bags.Names) (S : CSig) (T0 : Nat → Ty) (F : List (Id × List Ty × Kind))
    (sorts : List (Id × List Id × List (Id × List Param))) : Id × List Ty × Kind → Bool
  | (s, args, k) => tysEq (erase_all args) args && noBags N args && match sorts.lookup s with
    | some (tps, ctors) => args.length == tps.length && ctors.all fun (c, ps) =>
        match ctorKinds S c s args k with
        | some ks => fieldsOk N S T0 F tps args ps ks
        | none => false
    | none => false

end Inox.Input
