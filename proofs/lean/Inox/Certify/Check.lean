/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.Hints
public import Inox.Certify.OpReadings
public import Inox.Certify.Share
public import Inox.Joined
public import Inox.Joined.GenericCheck
public import Inox.LamInput
public import Inox.LamExt
public import Inox.LamSetMem
public import Inox.LamClo
public import Inox.BagInput.Check
public import Inox.BagInput.ContractsCheck
public import Inox.BagInput.MergeTyped
public import Inox.BagInput.Linked
public import Inox.Certify.Rules
public import Inox.Certify.Cover
public import Inox.Rules.Arrange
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
# The verdict on a certificate

`certify certificate` says whether a theorem that trusts nothing applies to the certificate, so
that the input that it reads has no solution (`Inox.Certify.certify_sound`). It makes every
choice that the verdict needs:

- how the script is read (`termSteps`): with or without the hints of the certificate's tables for
  tuples and function values (`hintsOf`), with the conclusions of negated instances as source
  expressions or without (`FnHints.negs`), and with the typings of the counterexamples closed
  through their unrolling or without (`FnHints.fold`);
- how the input is read: with the kinds of each of its readings (`readInputKinds`, `SigsAt`),
  and through the encoding of its bags (`encodedInput`);
- the link of the input with the query: the certificate's lowering witness (`Link.choose`);
- which theorem: one arm for each theorem, whose checks are the hypotheses of the theorem that
  are computed.

Each choice is a hint. The theorems hold of any reading of the script and of any link, and the
readings of the input differ in their kinds only (`readInput_sigs`), so that the conclusion is of
one input, as `readInput` reads it.

`certifyWhy` is `certify` with what to say of the theorem that applies: `inox-solution` prints it.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox Inox.Bridge Inox.Semantics Inox.Joined
open Inox.Input (sectionOf)

/-! ## The readings -/

/-- The symbols of the script that stand for the variables of the input, by the lowering witness of
the certificate (the section `lowering`): a hint that nothing relies on (`FnHints.named`). -/
def loweredVars (certificate : Logos.Sexp) (checked : Checked) : List String :=
  let names := (sectionOf certificate "lowering").flatMap fun
    | .expr (.atom "names" :: ps) => ps.filterMap fun
      | .expr [.atom _, .atom b] => some b
      | _ => none
    | _ => []
  let isVar : Std.HashSet String := Std.HashSet.ofList <|
    (sectionOf certificate "solver-symbols").filterMap fun
      | .expr (.atom x :: .atom "variable" :: _) => some x
      | _ => none
  let declared : Std.HashSet String := Std.HashSet.ofList <|
    (allDeclarations checked).flatMap fun c => (declaredNames c).getD []
  (names.filter fun x => isVar.contains x && declared.contains x).eraseDups

/-- The constants of the script that give the codes of the uninterpreted functions of the program
that the input is read as, by the lowering witness: a hint too (`FnHints.codes`). -/
def loweredCodes (certificate : Logos.Sexp) (checked : Checked) : List String :=
  match Inox.Joined.readLowering certificate checked with
  | some N => (N.unints.map (·.2)).eraseDups
  | none => []

/-- The functions that the hints `fns` name as those of the failures of the applications of the
function values of a type, each with the one that they name as the function that applies these. -/
def failPairs (fns : FnHints) : List (SmtEval.native_String × SmtEval.native_String) :=
  fns.fails.filterMap fun f => (fns.apps.find? fun a => beqFnTy a.2 f.2).map fun a => (f.1, a.1)

/-- The hints of the certificate's tables, with the names that Logos reads the symbols of the
function values with, and with the symbols of the variables of the input (`loweredVars`) and of the
codes of its uninterpreted functions (`loweredCodes`). -/
def namedHints (certificate : Logos.Sexp) (checked : Checked) : FnHints :=
  let fns := fnHints certificate
  let syms := fns.vars ++ fns.apps ++ fns.fails ++ fns.ords
  let names := if syms.isEmpty then {} else
    logosNames checked (syms.map fun p => String.ofList (p.1.map Char.ofNat))
  let named (l : List (SmtEval.native_String × FnTy)) := l.filterMap fun p =>
    (names.lookup (String.ofList (p.1.map Char.ofNat))).map fun y => (y.toList.map Char.toNat, p.2)
  { vars := named fns.vars, apps := named fns.apps, fails := named fns.fails,
    ords := named fns.ords, fields := fns.fields, named := loweredVars certificate checked,
    codes := loweredCodes certificate checked }

/-- The hints `fns` without the tables of the function values, whose codes are then integers: the
symbols of the variables of the input and of the codes of its uninterpreted functions, and which
functions say where the applications of codes fail (`failPairs`). -/
def codeHints (fns : FnHints) : FnHints :=
  { named := fns.named, codeFails := failPairs fns, codes := fns.codes }

/-- The hints of the plain reading of the script, where function values are integers. -/
def plainHints (certificate : Logos.Sexp) (checked : Checked) : FnHints :=
  codeHints (namedHints certificate checked)

/-- The hints of the readings of the script: the plain ones (`plainHints`), and, where the
certificate's tables name datatypes of tuples or function values, these (`namedHints`), and, where
they name both, the tuples alone, whose components of types of function values are then the integers
of their codes. -/
def hintsOf (certificate : Logos.Sexp) (checked : Checked) :
    List (List SmtEval.native_String × FnHints) :=
  let tups := tupleNames certificate
  let fns := fnHints certificate
  let noFns := fns.vars.isEmpty && fns.apps.isEmpty && fns.ords.isEmpty && fns.fields.isEmpty
  let fns' := namedHints certificate checked
  let plain := codeHints fns'
  ([], plain) :: if tups.isEmpty && noFns then [] else
    let tups' := tups.map fun s => s.toList.map Char.toNat
    (tups', fns') :: (if tups.isEmpty || noFns then [] else [(tups', plain)])

/-- The kinds of the readings of the input other than the default one (`readInput`): those of
sets and maps for the parameters and the results of its functions, and also those of the datatypes
of the instances of datatypes with type parameters. -/
def kindReadings : List (Bool × Bool) := [(true, false), (true, true)]

/-- The readings of the input: the default one, `R0`, it with the steps of its simplifications
as they are written, `plain`, and it with the kinds of the others where they are read. -/
def inputReadings (R0 : InputRead) (sigsAt : SigsAt) (plain : List (Expr × List Simplified.Step)) :
    List InputRead :=
  R0 :: { R0 with simps := plain } :: kindReadings.filterMap fun (sk, gd) => match sigsAt sk gd with
    | .ok sigs => some { R0 with sigs, reading := (sk, gd) }
    | .error _ => none

/-! ## The arms -/

/-- `some why` where `b`. -/
def arm (b : Bool) (why : String) : Option String := if b then some why else none

/-- The choices of what the targets of the steps mean in the intended model: that the calls that
they start give values, where these are known, or, for none of them, that one of their blockers
holds. -/
def startChoices (r : TermSteps) : List (List (Term × Term)) :=
  if r.starts.isEmpty then [[]] else [r.starts, []]

/-- Whether the query of `r` reads as expressions of its program, and `L` links these with the input
`R`: what the rules theorem has of the input. -/
def linkedCheck (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  sourceCheck r && plainCheck r && linkCheck R r L && typedCheck R r L && fnTCheck R r L

/-- `r` with the marks that its functions never get stuck of those that don't, given that the calls
of those marked don't (`safeCheck`, `safeFree`): those that don't pass lose their marks until none
does, in at most `n` rounds. The checks of `sourceCheck` and of the link read the marks, so that
nothing is to be shown of them here. -/
def markRound (R : InputRead) (L : Link) : Nat → TermSteps → TermSteps
  | 0, r => { r with equations := r.equations.map fun e => { e with safe := false }, safe := [] }
  | n + 1, r =>
    let D := dataOf r
    let S := sigsR r
    let equations := r.equations.map fun e => { e with safe := e.safe && safeCheck D S e }
    let safe := (((freeSigs r).zip (freeBodies R r L)).filter fun (s, b) =>
      s.safe && safeFree r L s b).map (·.1.name)
    if equations.map (·.safe) == r.equations.map (·.safe) && safe.length == r.safe.length then r
    else markRound R L n { r with equations, safe }

/-- The marks change nothing that the assumptions of the proof depend on. -/
theorem markRound_fields (R : InputRead) (L : Link) : ∀ (n : Nat) (r : TermSteps),
    (markRound R L n r).assums = r.assums ∧ (markRound R L n r).trusted = r.trusted
  | 0, _ => ⟨rfl, rfl⟩
  | n + 1, r => by
    simp only [markRound]
    split
    · exact ⟨rfl, rfl⟩
    · exact markRound_fields R L n _

/-- `r` with all of its functions marked as never getting stuck, as `markSafe` starts. -/
def markAll (r : TermSteps) : TermSteps :=
  { r with equations := r.equations.map fun e => { e with safe := true }
           safe := (freeSigs r).map (·.name) }

/-- `r` with its functions that never get stuck marked: those that its equations define, and those
that the link lowers from the input. -/
def markSafe (R : InputRead) (r : TermSteps) (L : Link) : TermSteps :=
  markRound R L ((markAll r).equations.length + (markAll r).safe.length + 1) (markAll r)

/-- The rounds of `markRound` on the equations alone: those marked whose bodies may get stuck
(`safeCheck`) lose their marks until none does, in at most `n` rounds, and the free functions keep
theirs. -/
def markEqs : Nat → TermSteps → TermSteps
  | 0, r => { r with equations := r.equations.map fun e => { e with safe := false } }
  | n + 1, r =>
    let equations := r.equations.map fun e => { e with safe := e.safe && safeCheck (dataOf r) (sigsR r) e }
    if equations.map (·.safe) == r.equations.map (·.safe) then r
    else markEqs n { r with equations }

/-- Whether the steps `r` may be of the fragment, once the functions that never get stuck are
marked (`markSafe`): with all of the free functions marked, as the link may keep them, and the
equations whose bodies then can't get stuck (`markEqs`). It only sets aside, before the input is
read, the steps that no marks bring into the fragment: the proofs use nothing of it but that the
steps trust nothing, and `linkedCheck` decides the fragment again with the marks that hold. -/
@[irreducible] def sourceGate (r : TermSteps) : Bool :=
  sourceCheck (markEqs (r.equations.length + 1) (markAll r))

/-- The steps of `r` as the rules read them, with the input `R` that `L` links with its query, for
each choice of the meanings of their targets (`startChoices`): with the functions that never get
stuck marked (`markSafe`), the typing symbols of the link as guards of the instances of quantifiers,
and in an order where each target comes with what it means (`arranged`). The counterexamples of the query that aren't shown to be ones are read as any
constants. -/
def choicesOf (R : InputRead) (r : TermSteps) (L : Link) : List TermSteps :=
  let rg : TermSteps := { markSafe R r L with guards := L.guardSyms }
  let rk : TermSteps := { rg with skolems := if cxsOk R rg L then r.skolems else [] }
  (startChoices r).map fun starts => Inox.Rules.arranged { rk with starts }

/-- The arm of the input `R` linked with the query of `r` (`no_input_solution_rules`), extended by
the parts of its sets and maps that the query names (`chooseParts`) and by the arguments where
function values differ if they do (`witDiffs`): each fact
holds in the intended model of the steps, for one of the choices of the meanings of their targets
(`choicesOf`). A fact holds because a rule covers it, or because it follows from the facts before
it, with the counterexamples of the query and the refinements of the members of the sets of the
input (`coverAll`). -/
def linkedWhy (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (R : InputRead) :
    Option String :=
  -- the lambdas of the bodies of its functions are those that the semantics admits (`GenericBodies`)
  if !genericB R then none else
  let L0 := Link.choose certificate checked R r
  -- the input extended by the parts of its sets and maps that the query names
  let ps := chooseParts R r L0
  let R := R.addParts ps
  let L0 := L0.addParts ps
  -- the input extended by the arguments where function values differ if they do, which the
  -- witnesses read
  let ws := witDiffs R r L0
  let R := R.addVarsL ws
  let L := L0.addWits ws
  -- the link of the steps with the functions that never get stuck marked, first, to give up early
  if !(R.funTysOk && linkedCheck R (markSafe R r L) L) then none else
  arm ((choicesOf R r L).any fun r' => rulesCheck R r' L && linkedCheck R r' L)
    "the input has no solution"

/-- The arms of the input with bags: those of the encoded input `Re` (`linkedWhy`), where a solution
of the input `R0` gives one of `Re` (`Inox.BagInput.check`), with typed interpretations of its
uninterpreted functions (`Inox.BagInput.encodedInterps`). `Re` assumes the contracts of its functions
that encode those of `R0` (`Inox.BagInput.keepContract`), which hold where those of `R0` do. -/
def bagsWhy (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (R0 : InputRead) :
    Option String :=
  let encoded := encodedInput certificate
  match readInput encoded false false true with
  | .ok Re =>
    let Re := { Re with contracts := Inox.BagInput.keptContracts certificate R0 Re }
    if Inox.BagInput.check certificate R0 Re && Inox.BagInput.contractsCheck certificate R0 Re &&
        Inox.BagInput.MergeTyped.mergesOnlyCheck (fun _ => true) Re
          (Inox.BagInput.encodedInterps certificate R0 Re) &&
        sigsFitB Re (Inox.BagInput.encodedInterps certificate R0 Re) then
      (linkedWhy encoded checked r Re).map fun _ =>
        "the input has no solution, through the encoding of its bags"
    else none
  | .error _ => none

/-- The arms of the input with bags whose variables or uninterpreted functions may be of any types that hold
functions: those of the encoded input `Re` (`linkedWhy`), where a solution of the input `R0` gives one of `Re`
(`Inox.BagInput.varsOf`) and evaluation keeps closures admissible in both (`Inox.BagInput.admCheck`), with
the encodings of the interpretations of the uninterpreted functions of `R0` (`Inox.BagInput.withInterps`). -/
def varsWhy (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (R0 : InputRead) :
    Option String :=
  let encoded := encodedInput certificate
  match readInput encoded false false true with
  | .ok Re =>
    let Re := { Re with contracts := Inox.BagInput.varsContracts certificate R0 Re }
    match Inox.BagInput.varsOf certificate R0 Re with
    | some (L, C) => if Inox.BagInput.admCheck L C R0 Re then
        (linkedWhy encoded checked r Re).map fun _ =>
          "the input has no solution, through the encoding of its bags and of its functions"
      else none
    | none => none
  | .error _ => none

/-- The arms of the terms `r` that Logos reads from the certificate: those of each reading of the
input linked with the query, and those of its bags. -/
def termsWhy (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) : Option String :=
  if !(r.trusted.isEmpty && sourceGate r) then none else
  match readInputKinds certificate with
  | .ok (R0, sigsAt, plain) =>
    (opReadings certificate (inputReadings R0 sigsAt plain)).findSome? (linkedWhy certificate checked r) <|>
      bagsWhy certificate checked r R0 <|> varsWhy certificate checked r R0
  | .error _ => none

/-- `termsWhy` of the reading of the script with the hints `tups` and `h`, and, where its
counterexamples have typings that their unrolling closes, of the reading that closes them. -/
def foldsWhy (certificate : Logos.Sexp) (checked : Checked) (tups : List SmtEval.native_String)
    (h : FnHints) : Option String :=
  match termSteps checked tups h with
  | .ok r =>
    termsWhy certificate checked r <|>
      if !r.foldable then none else
      match termSteps checked tups { h with fold := true } with
      | .ok r' => termsWhy certificate checked r'
      | .error _ => none
  | .error _ => none

/-- `foldsWhy` of the reading with the conclusions of negated instances as source expressions,
and, where it has some, of the reading without them. -/
def hintedWhy (certificate : Logos.Sexp) (checked : Checked) (tups : List SmtEval.native_String)
    (h : FnHints) : Option String :=
  foldsWhy certificate checked tups h <|>
    match termSteps checked tups h with
    | .ok r => if r.negs == 0 then none else foldsWhy certificate checked tups { h with negs := false }
    | .error _ => none

/-- The arms of the input alone, which need no certificate: a constraint simplifies to `false`
(`no_input_solution_of_false`), or the bodies of its lambdas or the outcomes of its functions
decide its constraint against it (`Inox.LamInput.no_input_solution_lamExt`,
 `Inox.LamInput.no_input_solution_lamSetMem`,
`Inox.LamInput.no_input_solution_lamClo`). -/
def inputWhy (certificate : Logos.Sexp) : Option String :=
  match readInput certificate with
  | .ok R =>
    arm R.isFalse "the input has no solution: a constraint simplifies to false" <|>
    arm (Inox.LamInput.lamExtCheck R)
      "the input has no solution: the bodies of its lambdas decide their extensional equality against it" <|>
    arm (Inox.LamInput.lamSetMemCheck R)
      "the input has no solution: the bodies of its lambdas decide the membership of one in a set of the others against it" <|>
    arm (Inox.LamInput.lamCloCheck R)
      "the input has no solution: the outcomes of its functions decide their comparison against it"
  | .error _ => none

/-- Why the input of the certificate has no solution of the proofs (`InputSolution`), where a
theorem that trusts nothing says so: the first arm that applies, over the readings of the script
and of the input. -/
def inputSolutionWhy (certificate : Logos.Sexp) : Option String :=
  match accept certificate with
  | .ok checked =>
    (hintsOf certificate checked).findSome? (fun (tups, h) => hintedWhy certificate checked tups h) <|>
      inputWhy certificate
  | .error _ => inputWhy certificate

/-- Why the input of the certificate has no solution, where a theorem that trusts nothing says
so (`inputSolutionWhy`), including on inputs that assume a proposition (`PropAssume`). The types of
tuples whose components the script gives the same sorts share a datatype (`shareTuples`). -/
def certifyWhy (certificate : Logos.Sexp) : Option String :=
  inputSolutionWhy (shareTuples certificate)

/-- Whether a theorem that trusts nothing says that the input of the certificate has no solution
(`certify_sound`, `certify_sound_sem`). -/
def certify (certificate : Logos.Sexp) : Bool := (certifyWhy certificate).isSome

end Inox.Certify
