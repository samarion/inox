/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.VarFns
public import Inox.BagInput.UnintTypes
public import Inox.Joined.LamInstances
public import Inox.Lams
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
# The certificate of the lambdas of an input with bags

`lamsCertOf` computes what `lamsEncCheck` checks: the lambdas of the input and of the encoded input with the
types of the variables in scope (`inputLams`), for each lambda of the input the lambda of the encoded input
that encodes it, and the instances of functions under which their bodies type check. `funInsts` computes the
instances of the functions of the encoded input that `progFitCheck` takes. Nothing is proved here: the
checks decide whether the result is right.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input Inox.Joined

/-- The type of a bound expression where the variables have the types of `ctx`. -/
def boundTy (R : InputRead) (ctx : List Param) (e : Expr) : Option Ty :=
  tcE R.ctors R.sorts [] [] (ctx.map fun | .Param x t => (x, t)) e

/-- The lambdas of the functions, sorts, variables and constraints of the input, with the variables
in scope. -/
def inputLams (R : InputRead) : List LambdaEntry :=
  let vars := R.vars.map fun p => Param.Param p.1 p.2
  (R.funs.flatMap (Inox.Lams.funLams (boundTy R)) ++ R.ctors.flatMap (Inox.Lams.ctorLams (boundTy R)) ++
    Inox.Lams.tysLams (boundTy R) [] (R.vars.map Prod.snd) ++
    Inox.Lams.exprsLams (boundTy R) vars R.query ++ Inox.Lams.exprsLams (boundTy R) vars R.final).map
      fun (ps, b, ctx) => .LambdaEntry ps b ctx

/-- The instances of the functions `calls` and of those that their bodies call. -/
def instsOf (R : InputRead) (calls : List (Id × List Ty)) : List Inst :=
  (tcInstIter R.funs R.ctors R.sorts (R.funs.length * 4 + 8) [] calls).map fun
    | (.DefinedFun g, tps, ts, u) => .Instance g tps ts u
    | (.UninterpretedFun f, tps, ts, u) => .Interp f tps ts u

/-- The instances that the bodies of the lambdas `Ls` call. -/
def lamInsts (R : InputRead) (Ls : List LambdaEntry) : List Inst :=
  instsOf R (Ls.flatMap fun | .LambdaEntry _ b _ => tcCallsE R.ctors R.sorts [] b)

/-- An instance of each function of `R0` in `Re`, at integers for the type parameters, and those that
the bodies of these call. -/
def funInsts (R0 Re : InputRead) : List Inst :=
  instsOf Re (R0.funs.map fun | .FunDef g tparams _ _ _ _ => (g, tparams.map fun _ => .IntegerType))

/-- The kinds of the variables of `ctx` that the lambda of `ps` and `b` reads. -/
def capturedKinds (C : Coverage) (ps : List Param) (b : Expr) (ctx : List Param) : List (Id × Kind) :=
  ctx.filterMap fun
    | .Param x t =>
      if occurs_free x (.Lambda ps b) then (pkind C [] (erase t)).map (x, ·) else none

/-- The encoding of the lambda `ps`, `b` of the input among the lambdas `Le` of the encoded input. -/
def lamCertOf (C : Coverage) (R0 : InputRead) (Gi : List Inst) (Le : List LambdaEntry) (ps : List Param)
    (b : Expr) (ctx : List Param) : Option LamCert :=
  let ks := capturedKinds C ps b ctx
  Le.findSome? fun
    | .LambdaEntry ps' b' ctx' =>
      if !(paramsEq ps' (encParams C.names ps) && paramsEq ctx' (encParams C.names ctx)) then none else
      [(false, false), (true, false), (false, true), (true, true)].findSome? fun (cl, u) =>
        let c : LamCert := ⟨[], ps', b', ks, cl, u⟩
        if lamCheckC C C.sig (closedElems C) (Input.kindOf C.kinds C.sig ⟨C.elems, []⟩) R0.program Gi Le ps b
          ctx c then some c else none

mutual
/-- The type parameters of a type, outside of the predicates of refinements. -/
def tpsOf : Ty → List Id
  | .TypeParameter a => [a]
  | .TupleType ts | .ADTType _ ts => tpsOfL ts
  | .SetType t | .BagType t | .RefinementType _ t _ => tpsOf t
  | .MapType k v => tpsOf k ++ tpsOf v
  | .FunctionType ts t => tpsOfL ts ++ tpsOf t
  | .PiType ps t | .SigmaType ps t => tpsOfP ps ++ tpsOf t
  | _ => []
def tpsOfL : List Ty → List Id
  | [] => []
  | t :: ts => tpsOf t ++ tpsOfL ts
def tpsOfP : List Param → List Id
  | [] => []
  | .Param _ t :: ps => tpsOf t ++ tpsOfP ps
end

/-- The type parameters of the entry `ps`, `b`, `ctx` of the input: those of the types of its parameters, of
its context and of its body. -/
def entryTps (R0 : InputRead) (Gi : List Inst) (ps : List Param) (b : Expr) (ctx : List Param) : List Id :=
  (tpsOfP ps ++ tpsOfP ctx ++ ((type_of R0.program Gi [] (lamBodyCtx [] ps ctx) b).map tpsOf).getD []).eraseDups

/-- The certificate of the lambdas of the input. A lambda without an encoding gets one that no check
accepts. -/
def lamsCertOf (C : Coverage) (R0 Re : InputRead) : LamsCert :=
  let L0 := inputLams R0
  let Le := inputLams Re
  let Gi := lamInsts R0 L0
  let Gs := Gi ++ sigInsts (inSigs C R0)
  let cert ps b ctx := (lamCertOf C R0 Gs Le ps b ctx).getD ⟨[], ps, b, [], false, false⟩
  { entries := Le
    certs := (L0.filter fun | .LambdaEntry ps b ctx => entryClosed ps b ctx).map fun
      | .LambdaEntry ps b ctx => (.LambdaEntry ps b ctx, cert ps b ctx)
    poly := (L0.filter fun | .LambdaEntry ps b ctx => !entryClosed ps b ctx).map fun
      | .LambdaEntry ps b ctx => (.LambdaEntry ps b ctx, entryTps R0 Gs ps b ctx, cert ps b ctx)
    inst := Gi
    instE := lamInsts Re Le }

end Inox.BagInput
