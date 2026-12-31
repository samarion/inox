/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedEncoder
public import Inox.ErasedEval
public import Inox.Joined.AsmsFixed
public import Inox.Joined.NoAsm
import all Inox.Semantics

@[expose] public section

/-!
# Programs in which no recursion reaches an assumption

What the functions of a program assume about function values is well-founded where the functions have ranks
(`rankedBy`): a function calls none of a higher rank, and in the propositions that it assumes, and in its
lambdas, only ones of lower ranks. Recursion elsewhere is of the same rank and is free: it consumes the fuel
of the evaluation, while the decision of an assumption, and the application of a lambda, starts with any fuel.
`doc/founded-assumptions.md` gives the statement that this check is for, the examples that ask for each of
its conditions, and the plan of the proof.

The values that an assumed proposition quantifies over hold no functions (`foTy`), as a function value may
call any function of the program. The functions whose evaluation comes to no assumption (`Safe`), and whose
arguments and results hold no functions, may be called anywhere (`silentFn`). A sort whose values hold functions
comes, by the ranks of the sorts, after those that its functions take (`posField`), so that no function
value can be applied to itself through data.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes Inox.Encoded

section
variable (cs : List Constructor) (ss : List ADTSort) (fs : List FunDef)

/-- The type `T` has no type parameters, and its values hold no functions, propositions nor quotients, at any depth. -/
def closedFo (T : Ty) : Bool := Inox.TypeFree.tpFreeT T && foTy ss (foSorts cs ss) T

/-- A function without type parameters whose evaluation comes to no assumption, and whose arguments
and results hold no functions. -/
def silentFn (S : Safe) (g : Id) : Bool :=
  S.fn g && match lookup_fun fs g with
    | .Ok (.FunDef _ tparams _ pts r _) => tparams.isEmpty && pts.all (closedFo cs ss) && closedFo cs ss r
    | _ => false

/-- An interpretation whose evaluation comes to no assumption, and whose arguments and results hold no functions. -/
def silentIt (S : Safe) (is : List Interpretation) (g : Id) (n : Nat) : Bool :=
  S.it (g, n) && is.all fun
    | .Interpretation g' tps _ pts r _ =>
      g' != g || tps.length != n || (pts.all (closedFo cs ss) && closedFo cs ss r)

/-- `e` calls only silent functions, and those and interpretations of ranks that `ok` takes. -/
def callsOnly (S : Safe) (is : List Interpretation) (r : Id → Nat) (ok : Nat → Bool) (e : Expr) : Bool :=
  !anyE (fun
    | .FunctionInvocation g _ _ => !(silentFn cs ss fs S g || ok (r g))
    | .UninterpretedCall g tps _ => !(silentIt cs ss S is g tps.length || ok (r g))
    | _ => false) (fun _ => false) e

/-- `T` has no refinement, nor dependent types: a typing at it asks for no predicate of its own. -/
def plainTy (T : Ty) : Bool := tyBeq T (erase T)

/-- `T` is a type that assumed propositions may quantify over. -/
def quantTy (T : Ty) : Bool := plainTy T && closedFo cs ss T

/-- The body `e` of a function or of an interpretation of the rank `k` calls none of a higher rank, and
those of its rank neither in its lambdas nor in its propositions, which quantify over values without functions. -/
def rankedE (S : Safe) (is : List Interpretation) (r : Id → Nat) (k : Nat) (e : Expr) : Bool :=
  callsOnly cs ss fs S is r (fun j => decide (j ≤ k)) e &&
    !anyE (fun
      | .Lambda _ b => !callsOnly cs ss fs S is r (fun j => decide (j < k)) b
      | .PropAssume p _ => !callsOnly cs ss fs S is r (fun j => decide (j < k)) p
      | .Forall ps b => !(callsOnly cs ss fs S is r (fun j => decide (j < k)) b && (param_types ps).all (quantTy cs ss))
      | _ => false) (fun _ => false) e

mutual
/-- The type `T` in a field of a sort of the rank `k`: the functions in it take values of sorts of lower ranks, and
the type arguments of a sort are of lower ranks. -/
def posField (sr : Id → Nat) (k : Nat) : Ty → Bool
  | .TupleType Ts => posFields sr k Ts
  | .SetType T | .BagType T => posField sr k T
  | .MapType K V => posField sr k K && posField sr k V
  | .FunctionType Ts U => belowTys sr k Ts && posField sr k U
  | .ADTType s Ts => decide (sr s ≤ k) && (belowTys sr k Ts || (Ts.all fun | .TypeParameter _ => true | _ => false))
  | .RefinementType _ _ _ | .PropType | .PiType _ _ | .SigmaType _ _ => false
  | _ => true

/-- `posField` of each type. -/
def posFields (sr : Id → Nat) (k : Nat) : List Ty → Bool
  | [] => true
  | T :: Ts => posField sr k T && posFields sr k Ts

/-- The sorts in `T` are of ranks below `k`, and `T` has no type parameters. -/
def belowTy (sr : Id → Nat) (k : Nat) : Ty → Bool
  | .TypeParameter _ => false
  | .TupleType Ts => belowTys sr k Ts
  | .SetType T | .BagType T => belowTy sr k T
  | .MapType K V => belowTy sr k K && belowTy sr k V
  | .FunctionType Ts U => belowTys sr k Ts && belowTy sr k U
  | .ADTType s Ts => decide (sr s < k) && belowTys sr k Ts
  | .RefinementType _ _ _ | .PropType | .PiType _ _ | .SigmaType _ _ => false
  | _ => true

/-- `belowTy` of each type. -/
def belowTys (sr : Id → Nat) (k : Nat) : List Ty → Bool
  | [] => true
  | T :: Ts => belowTy sr k T && belowTys sr k Ts
end

/-- The fields of the constructor `c` hold no functions, or are in order of the ranks of the sorts. -/
def plainFields (sr : Id → Nat) : Constructor → Bool
  | .Constructor _ s fields => (param_types fields).all plainTy &&
      ((foSorts cs ss).contains s || (param_types fields).all (posField sr (sr s)))
end

/-- The functions and the interpretations of the program are of the ranks `r`, and its sorts of the ranks `sr`,
where evaluation comes to no assumption in the functions of `S`, the invariants of the sorts among them. -/
def rankedBy (S : Safe) (r sr : Id → Nat) : Program → Bool
  | .Program fs cs ss is eqs ft =>
    safeOk S (.Program fs cs ss is eqs ft) &&
      fs.all (fun | .FunDef g _ _ _ _ b => silentFn cs ss fs S g || rankedE cs ss fs S is r (r g) b) &&
      is.all (fun | .Interpretation g tps _ _ _ b => silentIt cs ss S is g tps.length || rankedE cs ss fs S is r (r g) b) &&
      cs.all fun c => (match c with | .Constructor c _ _ => S.ct c) && plainFields cs ss sr c

/-- The ranks where those of the names that `ok` doesn't take are one higher, `n` times, and until all are taken. -/
def raiseRanks (names : List Id) (ok : (Id → Nat) → Id → Bool) : Nat → List (Id × Nat) → List (Id × Nat)
  | 0, r => r
  | n + 1, r =>
    let bad := names.filter fun x => !ok (fun y => (r.lookup y).getD 0) x
    if bad.isEmpty then r
    else raiseRanks names ok n (r.map fun (x, k) => (x, if bad.contains x then k + 1 else k))

/-- The least ranks of the functions and the interpretations of the program, and of its sorts, if it has some:
no name is raised more often than there are names. -/
def ranksOf (S : Safe) : Program → List (Id × Nat) × List (Id × Nat)
  | .Program fs cs ss is _ _ =>
    let names := (fs.map (fun | FunDef.FunDef g _ _ _ _ _ => g) ++ is.map (fun | Interpretation.Interpretation g _ _ _ _ _ => g)).eraseDups
    let sorts := (ss.map (fun | ADTSort.Sort s _ _ _ => s)).eraseDups
    (raiseRanks names (fun r g =>
          fs.all (fun | .FunDef g' _ _ _ _ b => g' != g || silentFn cs ss fs S g || rankedE cs ss fs S is r (r g) b) &&
          is.all (fun
            | .Interpretation g' tps _ _ _ b =>
              g' != g || silentIt cs ss S is g tps.length || rankedE cs ss fs S is r (r g) b))
        (names.length * names.length + 1) (names.map (·, 0)),
      raiseRanks sorts (fun sr s =>
          cs.all (fun | .Constructor c s' ps => s' != s || plainFields cs ss sr (.Constructor c s' ps)))
        (sorts.length * sorts.length + 1) (sorts.map (·, 0)))

/-- **No recursion of the program reaches an assumption**: its functions, interpretations and sorts have ranks. -/
def ranked (P : Program) : Bool :=
  let S := safeFns P
  let (r, sr) := ranksOf S P
  rankedBy S (fun x => (r.lookup x).getD 0) (fun x => (sr.lookup x).getD 0) P

end Inox.Joined
