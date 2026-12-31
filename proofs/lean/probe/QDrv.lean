/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Accept
public import Inox.Certify.Check
public import Inox.Census
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section
open Inox Inox.Bridge Inox.Certify Inox.Joined Inox.Input Inox.Semantics Inox.Quotient


def bs (b : Bool) : String := if b then "1" else "0"

def runQ (certificate : Logos.Sexp) : String := Id.run do
  match accept (shareTuples certificate) with
  | .error _ => return "not accepted"
  | .ok checked0 =>
    let certificate := shareTuples certificate
    match readInputKinds certificate with
    | .error _ => return "no R0"
    | .ok (R0, _, _) =>
    let _ : ByResults := ⟨false, [], []⟩
    let encoded := encodedInput certificate
    let checked := quotientRead encoded checked0
    match termSteps checked ((tupleNames encoded).map fun s => s.toList.map Char.toNat) (quotientHints encoded checked) with
    | .error e => return s!"steps error {e}"
    | .ok r =>
    let mut out := s!"trusted {r.trusted.length}\n"
    for Re0 in encodedReadings certificate do
      let Re := { Re0 with contracts := Inox.BagInput.varsContracts certificate R0 Re0 }
      match Inox.BagInput.varsOf certificate R0 Re with
      | none => out := out ++ " no varsOf\n"
      | some (_, C) =>
        let R := Inox.BagInput.refinedIn C R0 Re
        let R := if negCheck R then R.negated else R
        out := out ++ s!" reading: genericB {bs (genericB R)} neg {bs (negCheck (Inox.BagInput.refinedIn C R0 Re))}\n"
        for r in withFactEqvs encoded checked r do
          let d := withCalls (eqvs := true) R r
            (((Link.choose encoded checked R r).withSourceFns encoded checked r).withQueryInsts R)
            fun r L => match L.withQuots R r with
              | some (L, es) => match L.quots with
                | some Q => dbgTrace "ARM" fun _ => let b := quotArm R (r.answering Q.ans) L Q es none
                    dbgTrace s!"ARMDONE {b}" fun _ => if b then some "arm true" else none
                | none => none
              | none => none
          out := out ++ s!"  {d}\n"
    return out

def main (args : List String) : IO UInt32 := do
  for file in args do
    for parsed in certificates (← IO.FS.readFile file) do
      match parsed with
      | .error _ => IO.println s!"{file}: no parse"
      | .ok c => IO.println s!"== {file}\n{runQ c}"
  return 0
