import Inox.Certify.Check
import Inox.Accept
import Inox.Census
open Inox Inox.Bridge Inox.Certify Inox.BagInput Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined


def diagV (certificate : Logos.Sexp) : List String := Id.run do
  let mut out : List String := []
  match Inox.Joined.readInputKinds certificate with
  | .error e => return [s!"readInputKinds: {e}"]
  | .ok (R0, _, _) =>
    for Re0 in encodedReadings certificate do
      let Re := { Re0 with contracts := varsContracts certificate R0 Re0 }
      match varsOf certificate R0 Re with
      | none => out := out ++ ["varsOf none"]
      | some (L, C) =>
        out := out ++ [s!"varsOf some: exact {(exactFns C).length} admCheck {admCheck L C R0 Re} foResults {Inox.Certify.foResultsCheck C Re} selfs {selfsB L.N L.inv L.bi L.eq L.b1 L.b2 Re} guardsUnused {guardsUnused C R0 Re} queryGuardOk {queryGuardOk R0} encodedQuotsOk {encodedQuotsOk L Re} encNoClo {encNoCloCheck C R0 Re} congruentTys {congruentTysB Re.program (Re.vars.map fun p => Re.tyOf p.1 p.2)}"]
  return out

def main (args : List String) : IO UInt32 := do
  for file in args do
    let mut n := 0
    for parsed in certificates (← IO.FS.readFile file) do
      n := n + 1
      match parsed with
      | .error e => IO.println s!"{file} {n}: parse error {e}"
      | .ok certificate =>
        for c in certificatesOf certificate do
          for l in diagV c do IO.println s!"{file} {n}: {l}"
  return 0
