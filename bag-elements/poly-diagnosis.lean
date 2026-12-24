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
partial def shT : Ty → String
  | .IntegerType => "Int" | .BooleanType => "Bool" | .TypeParameter a => "'" ++ a
  | .TupleType ts => s!"({ts.map shT})" | .SetType t => s!"Set {shT t}" | .BagType t => s!"Bag {shT t}"
  | .MapType a b => s!"Map {shT a} {shT b}" | .FunctionType ts u => s!"{ts.map shT} -> {shT u}"
  | .RefinementType _ t _ => "{" ++ shT t ++ "|}" | .ADTType s ts => s!"{s}{ts.map shT}" | _ => "?"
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
              IO.println s!"  fitBase={fitBase C R0} parts={[C.sig.totalFns && dropElemsCheck C, C.sig.cmpArgs.all (argKindsOk C), R0.ctors.all (ctorFits C), C.sig.ctors.all (fun e => genOf C e.2.1 || entryOk C R0.ctors R0.sorts false e), C.sig.pctors.all (entryOk C R0.ctors R0.sorts true), C.elems.all (elemKindIn C), C.fnKinds.all (fnKindIn C), eqSortsCheck C R0.ctors R0.sorts]} inv={invsPlainCheck C R0} vals={valsPlainCheck C}"
              for d in R0.funs do
                match d with
                | .FunDef g tp _ pts r _ =>
                  let js := (tparamElems C tp).getD []
                  let kinds := match C.sig.sig.funs g js, pkinds C [] pts, pkind C [] r with
                    | some (ks, k), some ks', some k' => s!"{kindsEq ks ks'} {kindEq k k'}" | a, b, c => s!"none {a.isSome} {b.isSome} {c.isSome}"
                  IO.println s!"  {g} {tp}: P={funFitsP C d} nonPlain={polyNonPlain C d} polyOk={polyOk C} polyOf={polyOf C g == some tp} plain={polyPlain C g} total={polyTotal C g} funsAt={C.sig.funsAt.all (fun e => e.1 != g)} bagsInL={bagsInL C tp pts} bagsIn={bagsIn C tp r} js={js} kinds={kinds} pts={pts.map shT}"
              IO.println s!"  polyOk: cmp={C.sig.cmpArgs.all (fun ks => ks.all (fixedAll C))} elemsFit={elemsFit C} totalAt={C.sig.totalAt.all (fun e => (polyOf C e.1).isNone)} flat={C.sig.flat.all (fun e => (entryAt C.sig.funs e.1 e.2).isSome || (entryAt C.sig.unint e.1 e.2).isSome)} total={C.sig.total.all (fun e => (entryAt C.sig.funs e.1 e.2).isSome || (entryAt C.sig.unint e.1 e.2).isSome)} funs={C.sig.funs.all (fun e => (polyOf C e.1).isSome || (e.2.1.isEmpty && fixedAll C e.2.2.2 && e.2.2.1.all (fixedAll C)))} ctors={C.sig.ctors.all (fun e => e.2.2.all fun p => fixedAll C p.2)} pctors={C.sig.pctors.all (fun e => e.2.2.all fun p => fixedAll C p.2)} param={fixedAll C C.sig.paramKind} fnOk={C.defs.map fun d => (d.1, polyFnOk C d)} elemsOk={elemsOk C.plain} funs={C.sig.funs.map fun e => (e.1, e.2.1)}"
              for d in C.defs do
                match tparamElems C d.2.1, C.defs.lookup d.1 with
                | some js, some (xs, _, body, _) => match C.sig.sig.funs d.1 js, entryAt C.scopes d.1 js with
                  | some (ks, k), some c => IO.println s!"   {d.1} js={js} q={!anyE isQ (fun _ => false) body} lam={(C.sig.cmpArgs.isEmpty || !anyE isLam (fun _ => false) body)} types={(show List (Nat × Ty) from c.types).map fun (p : Nat × Ty) => (p.1, shT p.2, decide (p.1 < top C), tyEq p.2 (elemTy C.elems p.1), tyEq (erase p.2) p.2, okTyC C p.2, bagsIn C xs p.2, polyQElem C xs p)} gen={genK C xs k && genKs C xs ks} inst={C.sig.funs.map fun e => (e.1, e.2.1.map (fun i => shT (elemTy C.elems i)), e.1 != d.1 || (e.2.1.length == xs.length && e.2.1.all (· < top C)), match instKindsC C xs (e.2.1.map (elemTy C.elems)) (k :: ks) with | some l => kindsEq l (e.2.2.2 :: e.2.2.1) | none => false)}"
                  | _, _ => pure ()
                | _, _ => pure ()
              IO.println s!"  elems={C.elems.map fun p => (p.1, shT p.2, C.sig.sig.foElem p.1, C.sig.sig.quant p.1)}"
          | some (L, C) =>
            let bad := ((admChecks L C R0 Re).filter (!·.2)).map (·.1)
            IO.println s!"{file} {n}: old={Inox.BagInput.check cert R0 Re} {if bad.isEmpty then "PASS" else "FAIL"} {bad} generic={genericB Re}"
        | .error e, _ => IO.println s!"{file} {n}: read0 {e}"
        | _, .error e => IO.println s!"{file} {n}: readE {e}"
