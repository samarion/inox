/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Rules.ModelCheck

/-!
# The steps of a certificate, arranged for the intended model

The solver adds the blockers of a target as it finds the paths that reach it. `ruleSteps`
introduces the target with the first of them, and the clauses of the others are facts: these hold
in the intended model where the target means that its calls give values (`semTargets`). A target
without that meaning is the disjunction of its blockers, which takes all of them. `arranged` gives
such a target its blockers in one step, and puts the steps that then depend on each other next to
each other, for `blocksOf` to make them a block.

Nothing relies on how the steps are arranged: `intendedCheck` and `closedCheck` decide that they
are the steps of the certificate, and `Inox/Rules/Model.lean` holds of any steps that they accept.
-/

namespace Inox.Rules

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Bridge

/-- The name of the constant that a step introduces. -/
def stepName (st : Step) : Option native_String :=
  (asConst (__eo_to_smt st.const)).map (·.1)

/-- The nodes that a depth-first search of the graph `next` reaches from `roots`, each after those
that it reaches first, for each root where that isn't empty. -/
def searchFrom (next : Array (List Nat)) (roots : List Nat) : List (List Nat) := Id.run do
  let n := next.size
  let edges := next.foldl (fun k l => k + l.length) 0
  let mut seen : Array Bool := Array.replicate n false
  let mut out : Array (List Nat) := #[]
  for root in roots do
    if !seen.getD root true then
      -- a node is on the stack to be entered, and then to be left
      let mut stack : List (Nat × Bool) := [(root, true)]
      let mut left : List Nat := []
      -- each node is left once, and each edge enters one
      for _ in [0:2 * n + edges + 2] do
        match stack with
        | [] => break
        | (u, true) :: rest =>
          if seen.getD u true then stack := rest
          else
            seen := seen.setIfInBounds u true
            stack := (next.getD u []).map (·, true) ++ (u, false) :: rest
        | (u, false) :: rest =>
          stack := rest
          left := u :: left
      out := out.push left.reverse
  return out.toList

/-- The steps with those that depend on each other next to each other, after those that they
depend on: the strongly connected components of the graph of what their clauses mention, in the
order of their dependencies (Kosaraju's algorithm). -/
def componentOrder (sts : List Step) : List Step := Id.run do
  let arr := sts.toArray
  let mut byName : Std.HashMap native_String Nat := {}
  for h : j in [0:arr.size] do
    if let some s := stepName arr[j] then byName := byName.insert s j
  -- the steps that mention the symbol of each step, and those whose symbols it mentions
  let mut users : Array (List Nat) := Array.replicate arr.size []
  let mut uses : Array (List Nat) := Array.replicate arr.size []
  for h : j in [0:arr.size] do
    for s in addClauseNames {} arr[j].clauses do
      if let some k := byName.get? s then
        if k != j then
          users := users.modify k (j :: ·)
          uses := uses.modify j (k :: ·)
  let leaving := (searchFrom users (List.range arr.size)).flatten.reverse
  return ((searchFrom uses leaving).map fun comp => (comp.mergeSort (· ≤ ·)).filterMap (arr[·]?)).flatten

/-- The steps in the order of `orderSteps`, and those that it doesn't place, which are on a cycle
or after one, in that of `componentOrder`. -/
def orderCycles (sts : List Step) : List Step :=
  let (sts, n) := orderStepsPlaced sts
  if n == sts.length then sts else sts.take n ++ componentOrder (sts.drop n)

/-- `r` with the steps `fresh` and those of its facts that `keep` says, in line. -/
def withSteps (r : TermSteps) (fresh : List Step) (keep : List Bool) : TermSteps :=
  let line {α : Type} (l : List α) : List α := ((l.zip keep).filter (·.2)).map (·.1)
  { r with fresh, facts := line r.facts, kinds := line r.kinds, tags := line r.tags }

/-- The steps of `r` where each target that starts no call, or doesn't mean that its calls give
values, has all its blockers, those of its facts `(=> b c)` included, and where the steps that
depend on each other are next to each other; and which facts are left. -/
def arrangement (r : TermSteps) : List Step × List Bool :=
  let starts := startCands r
  let sem := (semTargets r).filter fun c => starts.any (·.1 == c)
  let whole := Std.HashSet.ofList ((cycTargets r).filter (!sem.contains ·))
  let blockerOf (t : Term) : Option (SmtTerm × Term) := match t with
    | .Apply (.Apply (.UOp .imp) b) c =>
      let c := __eo_to_smt c
      if whole.contains c then some (c, b) else none
    | _ => none
  let more := r.facts.filterMap blockerOf
  let fresh := if more.isEmpty then r.fresh else r.fresh.map fun st => match st with
    | .enables c bs =>
      let c' := __eo_to_smt c
      .enables c (bs ++ (more.filter (·.1 == c')).map (·.2)).eraseDups
    | st => st
  (orderCycles fresh, r.facts.map fun t => (blockerOf t).isNone)

/-- `r` with the steps of its `arrangement`, where its intended model exists (`intendedCheck`), and
`r` as it is where not. -/
def arranged (r : TermSteps) : TermSteps :=
  let a := arrangement r
  let ok := intendedCheck (withSteps r a.1 a.2)
  withSteps r (if ok then a.1 else r.fresh) (if ok then a.2 else r.facts.map fun _ => true)

end Inox.Rules
