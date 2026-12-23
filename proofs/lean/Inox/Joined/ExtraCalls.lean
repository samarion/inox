/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Foralls
public import Inox.Quotient.Table
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# Functions of the input that the certificate doesn't have

The solver may never unfold a call, and then the certificate has neither the body of the function nor
the functions that this body calls. The query says nothing of the values of the function, but the
model of the query needs them: they are those of the lowering of the body, which has to call something
for each function that the body calls. Those that aren't recursive are inlined, where their arguments are
variables. `Link.withCalls` adds
the others to the free functions of the query (`FnHints.calls`), under names of their own, each with the
lowering of its body. The theorems hold for any free functions, and the checks of the link say whether
those that are added are right, so no proof relies on the choice.
-/

namespace Inox.Joined
open Eo Smtm Inox.Semantics Inox.Bridge

/-- The sorts of the constants and functions of the query, the equations and the facts, and those of
the arguments and of the results of the functions. -/
def smtSorts (r : TermSteps) : List SmtType :=
  let hs := ((r.base ++ r.query ++ r.facts ++ r.equations.map (·.term)).map __eo_to_smt).flatMap fun t =>
    heads t ++ consts t
  .Int :: .Bool :: (hs.eraseDups.flatMap fun p =>
    let As := argSorts p.2
    resultTy As.length p.2 :: As).eraseDups

/-- The functions `fs` of `funs`, those that their bodies call, and those that the bodies of these call,
`n` deep. -/
def calledFrom (funs : List FunDef) : Nat → List Id → List Id
  | 0, fs => fs
  | n + 1, fs =>
    let gs := fs.flatMap fun f => match lookup_fun funs f with
      | .Ok (.FunDef _ _ _ _ _ b) => (callInsts [] 10000 b).map (·.1)
      | _ => []
    let fs' := (fs ++ gs).eraseDups
    if fs'.length == fs.length then fs else calledFrom funs n fs'

/-- Whether `f` calls itself, through other functions or not. -/
def isRecursive (R : InputRead) (f : Id) : Bool := match lookup_fun R.funs f with
  | .Ok (.FunDef _ _ _ _ _ b) =>
    (calledFrom R.funs R.funs.length ((callInsts [] 10000 b).map (·.1)).eraseDups).contains f
  | _ => false

/-- The recursive functions that `todo`, functions at type arguments, call where the link `L` lowers
them to no function, through functions that aren't recursive, which are inlined, and through these
recursive functions, `n` deep: all the functions that they call so, if `all`. `seen` are the functions whose
bodies are done. -/
def missingCalls (R : InputRead) (L : Link) (all : Bool) : Nat → List (Id × List Ty) → List (Id × List Ty) →
    List (Id × List Ty) → List (Id × List Ty)
  | 0, _, _, acc | _, [], _, acc => acc
  | n + 1, (f, θ) :: todo, seen, acc =>
    let same (a b : Id × List Ty) : Bool := a.1 == b.1 && Inox.Lowered.tysEqB a.2 b.2
    if seen.any (same (f, θ)) then missingCalls R L all n todo seen acc else
    match lookup_fun R.funs f with
    | .Ok (.FunDef _ tps _ _ _ b) =>
      let calls := (callInsts (tps.zip θ) 10000 b).filter fun (g, η) =>
        (((L.nameAt g (if L.plainFn g then none else some η)).bind (L.φ.lookup ·)).isNone &&
          (Inox.Quotient.readB R.program g).isNone)
      missingCalls R L all n (calls ++ todo) ((f, θ) :: seen)
        (calls.foldl (fun acc c => if (all || isRecursive R c.1) && !acc.any (same c) then acc ++ [c] else acc) acc)
    | _ => missingCalls R L all n todo seen acc

/-- The steps `r` and the link `L` with the recursive functions that the bodies of the free functions of
the query call and that the certificate doesn't have, or with all of these functions if `all`, where the query has
the sorts of their parameters and results. -/
def Link.withCalls (R : InputRead) (r : TermSteps) (L : Link) (all : Bool) : Option (TermSteps × Link) :=
  let free := freeSigs r
  let start := (L.φ.filter fun (_, g) => free.any (·.name == g)).map fun (h, _) =>
    (L.fn h, (L.θs.lookup h).getD [])
  let missing := missingCalls R L all 1000 start [] []
  if missing.isEmpty then none else
  let sorts := smtSorts r
  let sortOf (T : Ty) : Option SmtType :=
    sorts.find? fun S => Inox.Lowered.tyEq 1000 (tyOf r.tuples S) (lowTy L.τs L.μ T)
  let added := missing.zipIdx.mapM fun ((f, θ), i) => match lookup_fun R.funs f with
    | .Ok (.FunDef _ tps _ pts ret _) => do
      let at' (T : Ty) : Ty := erase (Inox.Simplified.substTy (tps.zip θ) T)
      let As ← pts.mapM fun T => sortOf (at' T)
      let B ← sortOf (at' ret)
      let h := if θ.isEmpty then f else f ++ "$c" ++ toString i
      pure (h, f, θ, "call$" ++ h, As.foldr SmtType.FunType B)
    | _ => none
  added.map fun added =>
    ({ r with fns := { r.fns with calls := added.map fun (_, _, _, g, T) => (g.toList.map Char.toNat, T) } },
     { L with
        φ := L.φ ++ added.map fun (h, _, _, g, _) => (h, g)
        fi := L.fi ++ added.filterMap fun (h, f, θ, _) => if θ.isEmpty then none else some (h, f)
        θs := L.θs ++ added.filterMap fun (h, _, θ, _) => if θ.isEmpty then none else some (h, θ) })

/-- The functions that are added change neither what Logos reads of the certificate nor what the link says
of the values of the variables and of the quotients. -/
theorem Link.withCalls_same {R : InputRead} {r r' : TermSteps} {L L' : Link}
    {all : Bool} (h : L.withCalls R r all = some (r', L')) :
    (r'.assums = r.assums ∧ r'.trusted = r.trusted) ∧ L'.dw = L.dw ∧
      L'.parts = L.parts ∧ L'.outer = L.outer := by
  unfold Link.withCalls at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.mp h
    cases h
    exact ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩

end Inox.Joined
