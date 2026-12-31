import Inox.Certify.Check
import Inox.Accept
import Inox.Census
open Inox Inox.Bridge Inox.Certify Inox.BagInput Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

partial def ppK : Inox.Encoded.Kind → String
  | .elem i => s!"elem{i}" | .int => "int" | .bool => "bool" | .bag i => s!"bag{i}" | .adt s => s!"adt {s}"
  | .tuple ks => s!"({",".intercalate (ks.map ppK)})" | .fn ks k => s!"fn({",".intercalate (ks.map ppK)})->{ppK k}"
  | .set k => s!"set {ppK k}" | .prim _ => "prim" | .app s ks => s!"app {s} ({",".intercalate (ks.map ppK)})"
  | .param i => s!"param{i}" | .map k v => s!"map {ppK k} {ppK v}" | .other a => s!"other {a}" | .prop => "prop"

partial def ppTy : Inox.Semantics.Ty → String
  | .TypeParameter a => s!"'{a}"
  | .FunctionType ts u => s!"(-> {" ".intercalate (ts.map ppTy)} {ppTy u})"
  | .TupleType ts => s!"(tup {" ".intercalate (ts.map ppTy)})"
  | .ADTType s ts => s!"({s} {" ".intercalate (ts.map ppTy)})"
  | .RefinementType x t _ => s!"(ref {x} {ppTy t})"
  | t => ppT 3 t

def diagVars (certificate : Logos.Sexp) : List String := Id.run do
  let mut out : List String := []
  match Inox.Joined.readInputKinds certificate with
  | .error e => return [s!"readInputKinds: {e}"]
  | .ok (R0, _, _) =>
    let Res := encodedReadings certificate
    out := out ++ [s!"encodedReadings: {Res.length}"]
    for Re0 in Res do
      let Re := { Re0 with contracts := varsContracts certificate R0 Re0 }
      match linkOf (encoderSymbols certificate "bags") Re with
      | none => out := out ++ ["linkOf none"]
      | some L =>
        let R := (Inox.Input.readInput (unintsAsVars certificate) (some L.N)).withGenerics
        for f in R.funs do
          out := out ++ [s!"readfun {f.name} tps {f.tparams} sorts {f.sorts.map (ppT 5)} elems {f.elems.map (ppT 5)}"]
        out := out ++ [s!"read elems {R.elems.map (ppT 5)}"]
        for tp in Inox.Input.topsOf R do
          let C0 := Inox.Input.coversAt R true tp
          out := out ++ [s!"top: covered {C0.covered.length} of {C0.constraints}, first {C0.first}"]
          if C0.covered.length == C0.constraints then
            for quants in [false, true] do
             for withCaps in [false, true] do
              let C1 := varsCover C0 R0 Re quants
              let caps := (inputLams R0).flatMap fun
                | .LambdaEntry ps b ctx => (capturedKinds C1 ps b ctx).flatMap fun (x, k) =>
                  match ctx_type ctx x with
                  | some t => fnKindsIn (elemTy C1.elems) C1.elems (erase t) k
                  | none => []
              let C := if withCaps then { C1 with fnKinds := C1.fnKinds ++ caps } else C1
              out := out ++ [s!"  caps {withCaps}: {caps.map fun q => (ppTy q.1, ppK q.2)}"]
              let Re := withMerges C Re
              let cs := varsChecks L C (lamEntries Re) (funInsts R0 Re) (lamsCertOf C R0 Re) R0 Re
              let bad := cs.filter (!·.2)
              out := out ++ [s!"  quants {quants}: fails {bad.map (·.1)}"]
              if bad.any (·.1 == "the definitions fit the coverage") then
                out := out ++ [s!"    fitBase {fitBase C R0} [{(C.sig.totalFns && dropElemsCheck C)} {C.sig.cmpArgs.all (argKindsOk C)} {R0.ctors.all (ctorFits C)} {C.sig.ctors.all (fun e => genOf C e.2.1 || entryOk C R0.ctors R0.sorts false e)} {C.sig.pctors.all (entryOk C R0.ctors R0.sorts true)} invs {C.sig.invs.map (fun (e : Id × Id) => (e, genOf C e.1, invGenIn R0 e, invIn C e))} {C.elems.all (elemKindIn C)} {C.fnKinds.all (fnKindIn C)} {eqSortsCheck C R0.ctors R0.sorts}]"]
                for d in R0.funs do
                  match d with
                  | .FunDef g tparams _ pts r _ =>
                    let sg := match tparamElems C tparams with
                      | some js => match C.sig.sig.funs g js, pkinds C [] pts, pkind C [] r with
                        | some (ks, k), some ks', some k' => s!"{kindsEq ks ks'} {kindEq k k'}"
                        | a, b, c => s!"none {a.isSome} {b.isSome} {c.isSome}"
                      | none => "no tparamElems"
                    out := out ++ [s!"    fn {g}: polyOk {polyOk C} polyOf {polyOf C g == some tparams} plain {polyPlain C g} total {polyTotal C g} atOk {C.sig.funsAt.filter (·.1 == g) |>.map (atOk C)} bagsInL {bagsInL C tparams pts} bagsIn {bagsIn C tparams r} sig {sg}"]
                    out := out ++ [s!"      polyOk: elemsFit {elemsFit C} totalAt {C.sig.totalAt.all (fun e => (polyOf C e.1).isNone || polyTotal C e.1)} flat {C.sig.flat.all (fun e => (entryAt C.sig.funs e.1 e.2).isSome || (entryAt C.sig.unint e.1 e.2).isSome)} tot {C.sig.total.all (fun e => (entryAt C.sig.funs e.1 e.2).isSome || (entryAt C.sig.unint e.1 e.2).isSome)} funs {C.sig.funs.all (fun e => (polyOf C e.1).isSome || (e.2.1.isEmpty && fixedAll C e.2.2.2 && e.2.2.1.all (fixedAll C)))} ctors {C.sig.ctors.all (fun e => e.2.2.all fun p => fixedAll C p.2)} pctors {C.sig.pctors.all (fun e => e.2.2.all fun p => fixedAll C p.2)} pk {fixedAll C C.sig.paramKind} defs {C.defs.map fun d => (d.1, polyFnOk C d)} plain {elemsOk C.plain}"]
                for l in List.range (top C) do
                  let t := elemTy C.elems l
                  out := out ++ [s!"    elem {l}: {ppT 5 t} erased {tyEq (erase t) t} kind {match pkind C [] t with | some k => toString (kindEq k (C.sig.sig.elemKind l)) | none => "none"} fo {C.sig.sig.foElem l} quant {C.sig.sig.quant l} passed {C.defs.map fun d => (d.1, d.2.1.isEmpty || localPassed C d.1)}"]
                out := out ++ [s!"    funs {R0.funs.map fun d => match d with | .FunDef g .. => (g, funFitsP C d, polyNonPlain C d)}"]
                out := out ++ [s!"    invsPlain {C.sig.invs.map fun (e : Id × Id) => (e, genOf C e.1, erasedCall C e.2)} {invsPlainCheck C R0} wbag {match lookup_sort R0.sorts C.names.wbag with | .Ok _ => false | _ => true}"]
              if bad.any (·.1.startsWith "the lambdas of the encoded input are encodings") then
                let LC := lamsCertOf C R0 Re
                let g := Input.kindOf C.kinds C.sig ⟨C.elems, []⟩
                let es := lamEntries Re
                let base := argFnTyCheck C false (argSorts C)
                let Gi := LC.insts C R0
                for gp in exactFns C do
                  match gp with
                  | (.FunctionType ts u, .fn ks k) =>
                    for e in es do
                      let matches_ := tysEq (erase_all (param_types e.1)) (encTys C.names ts) &&
                        (match lamBodyTy Re.program (LC.instsE C R0 Re) e with | some U => tyEq U (encTy C.names u) | none => true)
                      if matches_ then
                        out := out ++ [s!"    G {ppT 5 gp.1} enc lam with {e.2.2.length} captured: any {LC.allCerts.any (encLamCheck R0.program Gi C.names C.sig C.elems g base ts u ks k e)}"]
                        for p in LC.allCerts do
                          match p.1 with
                          | .LambdaEntry ps b ctx =>
                            let c1 := tysEq (erase_all (param_types ps)) ts
                            let c2 := (lamBodyTy R0.program Gi (ps, b, ctx)).any (tyEq · u)
                            let c3 := encodesCheck C.names C.sig C.elems g p.2.cl p.2.ctx (.Lambda ps b) (.Lambda e.1 e.2.1) (.fn ks k) p.2.u
                            let c4 := (fvE (.Lambda ps b)).map fun x => (x, capCheck C.names base p.2.ctx ctx e.2.2 (.Lambda e.1 e.2.1) x)
                            let c5 := (!C.sig.sig.cmpArgs ks || argTyCheck C.names C.sig C.elems (.TupleType (param_types ps)) (.tuple ks))
                            if c1 && c2 then
                              for x in fvE (.Lambda ps b) do
                                match p.2.ctx.lookup x, ctx_type ctx x with
                                | some kx, some T =>
                                  let t := erase T
                                  out := out ++ [s!"        cap {x}: {ppTy t} kind {ppK kx} argTy {argTyCheck C.names C.sig C.elems t kx} fnTy {fnTyCheck C.names C.sig (elemTy C.elems) C.elems C.own C.pairs (exactFns C) (argSorts C) false t kx} argFo {argFo (foOf C.sig) kx} at {ppTy (atTy (elemTy C.elems) C.elems t)} G {(exactFns C).map fun q => (ppTy q.1, ppK q.2)}"]
                                | _, _ => out := out ++ [s!"        cap {x}: no kind or type"]
                              out := out ++ [s!"      cert ctx {ctx.map fun | .Param x t => (x, ppT 5 t)}: enc {c3} caps {c4} cmp {c5} ctxK {p.2.ctx.length}"]
                  | _ => out := out ++ ["    G not a function"]
                out := out ++ [s!"    exact: fns {(exactFns C).map fun p => (ppT 5 p.1)} exactFnsCheck {exactFnsCheck C} encLams {encLamsCheck R0.program Re.program (LC.insts C R0) (LC.instsE C R0 Re) C.names C.sig C.elems g (argFnTyCheck C false (argSorts C)) LC.certs (exactFns C) es} other {otherLamsCheck Re.program (LC.instsE C R0 Re) C.names (exactFns C) es} lams {es.length} certs {LC.certs.length}"]
              if bad.any (·.1 == "the interpretations of uninterpreted functions are typed") then
                let F := dataSorts C R0.program Re.program
                out := out ++ [s!"    unint: contracts {Re.contracts.all (keepContract C R0 Re (some (resultBaseCheck C F)))} below {typesBelow C C.elems} at {unintsAtCheck C R0} gen {genBelowCheck C F R0 Re} sigun {C.sig.unint.all (fun u => Re.unintTys.any fun p => p.1 == u.1 && (p.2.1.isEmpty || (unintTParams C u.1).isSome))} tys {Re.unintTys.map (fun p => (p.1, (!p.2.1.isEmpty || C.sig.unint.any (fun u => u.1 == p.1) && unintCallOk C F R0 Re p.1 p.2.2), ((unintTParams C p.1).isNone || genUnintOk C R0 p)))} merges {(mergeInterps C.plain.sig Re).all (fun | .Interpretation _ tps _ _ _ _ => !tps.isEmpty)} drop {dropUndeclared C Re} mt {MergeTyped.mergesTypedCheck (mergeWideOf C R0) Re (mergeInterps C.plain.sig Re)}"]
              if bad.isEmpty then
                let _ : ByResults := ⟨false, [], []⟩
                out := out ++ [s!"  quots: {encodedQuotsB L Re} {builtsEncB L Re} {Inox.BagInput.uintsCongruentB Re} neg {negCheck Re} ctors {Inox.BagInput.eqCtorsB Re.program} cmpSortsB {Inox.Joined.cmpSortsB Re.program} vars {Re.vars.map fun p => (p.1, ppT 5 (Re.tyOf p.1 p.2), congruentTyB Re.program (Re.tyOf p.1 p.2))}"]
                out := out ++ [s!"  admCheck {admCheck L C R0 Re} encodedQuotsOk {encodedQuotsOk L Re} encNoClo {encNoCloCheck C R0 Re} congruentTys {congruentTysB Re.program (Re.vars.map fun p => Re.tyOf p.1 p.2)}"]
  return out

def main (args : List String) : IO UInt32 := do
  for file in args do
    let mut n := 0
    for parsed in certificates (← IO.FS.readFile file) do
      n := n + 1
      match parsed with
      | .error e => IO.println s!"{file} {n}: parse error {e}"
      | .ok certificate =>
        let mut k := 0
        for c in certificatesOf certificate do
          k := k + 1
          for l in diagVars c do IO.println s!"{file} {n}.{k}: {l}"
  return 0
