import Inox.Certify.Check
import Inox.Unchanged
open Inox Inox.Input Inox.Joined Inox.Semantics
open Logos (Sexp)
open Inox.BagInput Inox.Lowered Inox.Encoded Inox.Bags
def certificates (content : String) : List (Except String Sexp) :=
  let rec go : List String → List (Except String Sexp)
    | [] => []
    | line :: rest =>
      if line.startsWith "(inox-certificate" then
        (Sexp.Parser.sexp.run ("\n".intercalate (line :: rest))) :: go rest
      else go rest
  go (content.splitOn "\n")
def main (args : List String) : IO Unit := do
  for file in args do
    let mut n := 0
    for parsed in _root_.certificates (← IO.FS.readFile file) do
      n := n + 1
      if let .ok cert := parsed then
        match Inox.Joined.readInput cert, Inox.Joined.readInput (encodedInput cert) false false true with
        | .ok R0, .ok Re =>
          let Re := { Re with contracts := varsContracts cert R0 Re }
          match varsOf cert R0 Re with
          | none => match linkOf (encoderSymbols cert "bags") Re with
            | none => IO.println s!"{file} {n}: no bags"
            | some L => for q in [false, true] do
              let C := varsCover (coversTotal (Inox.Input.readInput (unintsAsVars cert) (some L.N)).withGenerics) R0 Re q
              let Re := withMerges C Re
              let bad := ((varsChecks L C (lamEntries Re) (funInsts R0 Re) (lamsCertOf C R0 Re) R0 Re).filter (!·.2)).map (·.1)
              IO.println s!"{file} {n}: NONE {q} {bad}"
          | some (L, C) =>
            let bad := ((admChecks L C R0 Re).filter (!·.2)).map (·.1)
            IO.println s!"{file} {n}: old={Inox.BagInput.check cert R0 Re} {if bad.isEmpty then "PASS" else "FAIL"} {bad} generic={genericB Re}"
        | .error e, _ => IO.println s!"{file} {n}: read0 {e}"
        | _, .error e => IO.println s!"{file} {n}: readE {e}"
