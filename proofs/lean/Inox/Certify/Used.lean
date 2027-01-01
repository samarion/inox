/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Accept
public import Inox.Terms
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval

@[expose] public section

/-!
# The facts that a proof uses

cvc5's proof assumes every clause of the script, and uses few of them. The certificate without the assumptions
that no step uses (`usedProof`) is one that Logos accepts too, and the steps of the rules then only need the
facts that are left (`TermSteps.used`), with what these mention: a check of them is faster, and doesn't fail for a
fact that doesn't hold and that the proof doesn't use.

Nothing relies on this choice: Logos checks the proof that is left, and the check of the steps that what it assumes
is among them.
-/


open SmtEval
open Inox.Fresh
open Inox.Extend
open Eo
open Smtm

open Logos (Sexp)

namespace Inox

/-- Adds the names of the steps of a proof that `e` mentions, `@p…`. -/
def addStepNames (acc : Std.HashSet String) : Sexp → Std.HashSet String
  | .atom a => if "@p".isPrefixOf a then acc.insert a else acc
  | .expr es => go acc es
where
  go (acc : Std.HashSet String) : List Sexp → Std.HashSet String
    | [] => acc
    | e :: es => go (addStepNames acc e) es

/-- The commands `cmds` of a proof without the assumptions that no step mentions, if there are such. -/
def usedAssumes (cmds : List Sexp) : Option (List Sexp) :=
  let names := cmds.foldl (fun acc c => match c with
    | .expr (.atom "define" :: _) | .expr (.atom "assume" :: _) => acc
    | .expr (_ :: _ :: es) => addStepNames.go acc es
    | _ => acc) {}
  let (kept, left) := cmds.partition fun c => match c with
    | .expr (.atom "assume" :: .atom p :: _) => names.contains p
    | _ => true
  if left.isEmpty then none else some kept

/-- The certificate with only the assumptions that its proof uses, if there are others. -/
def usedProof : Sexp → Option Sexp
  | .expr sections =>
    (sections.findSome? fun
      | .expr (.atom "cpc" :: cmds) => usedAssumes cmds
      | _ => none).map fun cmds => .expr <| sections.map fun
        | .expr (.atom "cpc" :: _) => .expr (.atom "cpc" :: cmds)
        | s => s
  | _ => none

/-- What Logos accepts of the certificate with only the assumptions that its proof uses, where it does, and then
`checked`, what it accepts of the certificate. -/
def usedFirst (certificate : Sexp) (checked : Checked) : List Checked :=
  (match usedProof certificate with
    | some c => match accept c with
      | .ok u => [u]
      | .error _ => []
    | none => []) ++ [checked]

theorem accept_of_usedFirst {certificate : Sexp} {checked c : Checked} (h : accept certificate = .ok checked)
    (hc : c ∈ usedFirst certificate checked) : ∃ certificate', accept certificate' = .ok c := by
  rcases List.mem_append.mp hc with hc | hc
  · split at hc
    · split at hc
      · next hu => cases List.mem_singleton.mp hc; exact ⟨_, hu⟩
      · cases hc
    · cases hc
  · cases List.mem_singleton.mp hc; exact ⟨_, h⟩

/-- `names` with those of the constants that the steps and the equations of these mention, and so on: `fresh` and
`eqs` have the constant that each defines, with its terms. -/
def reachNames (fresh : List (SmtEval.native_String × List Term)) (eqs : List (SmtEval.native_String × List Term)) :
    Nat → Std.HashSet SmtEval.native_String → Std.HashSet SmtEval.native_String
  | 0, names => names
  | n + 1, names =>
    let names' := fresh.foldl (fun acc (c, ts) => if acc.contains c then addClauseNames acc ts else acc) names
    let names' := eqs.foldl (fun acc (c, t) => if acc.contains c then addClauseNames acc t else acc) names'
    if names'.size == names.size then names else reachNames fresh eqs n names'

/-- The functions whose calls `t` equates with something, `(= (f a) u)`, or that imply something, `(=> (f a) u)`
or `(=> (not (f a)) u)`, or so if something holds. -/
def equatedHeads : SmtTerm → List SmtEval.native_String
  | .imp (.not s) t => (headOf s).toList ++ equatedHeads t
  | .imp s t => (headOf s).toList ++ equatedHeads t
  | .eq l r => (headOf l).toList ++ (headOf r).toList
  | _ => []

/-- The steps with only the facts that the proof assumes, and the steps, the instances and the equations of the
constants that these and the query mention. The equation of a function that no fact unfolds (`equatedHeads`) is left
out where it mentions another function that nothing else does: the function can have any values there. -/
def TermSteps.used (r : TermSteps) : TermSteps :=
  let as := Std.HashSet.ofList r.assums
  let keep := (r.facts.zip (r.kinds.zip r.tags)).filter fun (t, _) => as.contains t
  if r.facts.length != r.kinds.length || r.facts.length != r.tags.length || keep.length == r.facts.length then r else
  let facts := keep.map (·.1)
  let constOf (t : Term) := ((asConst (__eo_to_smt t)).map (·.1)).getD default
  let headName (e : Equation) := (match __eo_to_smt e.term with
    | .eq l _ => headOf l
    | _ => none).getD default
  let F := r.fresh.map fun st => (constOf st.const, st.clauses)
  let unfolded := Std.HashSet.ofList (facts.flatMap fun t => equatedHeads (__eo_to_smt t))
  let heads := Std.HashSet.ofList (r.equations.map headName)
  let E := r.equations.map fun e => (headName e, if unfolded.contains (headName e) then [e.term] else [])
  let names := reachNames F E (F.length + E.length) (addClauseNames {} (r.base ++ r.query ++ facts ++ r.assums))
  let closed (e : Equation) := (addClauseNames {} [e.term]).all fun c => !heads.contains c || names.contains c
  let fs := Std.HashSet.ofList facts
  let fresh := (r.fresh.zip F).filterMap fun (st, c, _) => if names.contains c then some st else none
  let cls := fresh.foldl (fun acc st => acc.insertMany st.clauses) fs
  { r with facts, kinds := keep.map (·.2.1), tags := keep.map (·.2.2), fresh,
           derived := r.derived.filter fun d => as.contains d.clause
           equations := (r.equations.zip E).filterMap fun (e, c, _) => if names.contains c && (unfolded.contains c || closed e) then some e else none
           instances := r.instances.filter fun (_, cs) => cs.any cls.contains }

theorem TermSteps.used_same (r : TermSteps) : r.used.assums = r.assums ∧ r.used.trusted = r.trusted := by
  unfold used
  dsimp only
  split <;> exact ⟨rfl, rfl⟩

end Inox
