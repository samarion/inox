/- Copyright 2009-2026 EPFL, Lausanne -/
-- SPDX-License-Identifier: Apache-2.0
import Inox.BagInput.Check

/-!
# The checks of the contracts of the encoded input

The encoded input keeps the contracts of its functions that encode those of the input (`keepContract`):
of functions without type parameters, at the same parameters and result, of pure types with refinements
that encode to themselves. `Inox.BagInput.contractsHold_of_keep` proves that they hold where those of the
input do.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Encoded Inox.Input Inox.Joined

/-- Whether the refinements of a type encode to themselves at the context `Γ`, its value of the kind
`k`, around a base of a pure type of that kind (`RefsOver`). -/
def refsCheck (C : Coverage) (Γ : List (Id × Kind)) (k : Kind) : Ty → Bool
  | .RefinementType y T q => refsCheck C Γ k T &&
      encodesCheck C.names C.sig [] (Inox.Input.kindOf C.kinds C.sig { types := [] }) true ((y, k) :: Γ)
        q q .bool false
  | T => pureCheck C.sig [] T && kindEq k (pureKind C.sig.paramKind T)

/-- `refsCheck` of each parameter at the kinds `ks`, in the context of the ones before it
(`ParamsOver`). -/
def paramsCheck (C : Coverage) : List (Id × Kind) → List Param → List Kind → Bool
  | _, [], [] => true
  | Γ, .Param x t :: ps, k :: ks => refsCheck C Γ k t && paramsCheck C ((x, k) :: Γ) ps ks
  | _, _, _ => false

/-- Whether the function `f` of the program `Q` has no type parameters, the parameters `ps` and the
body `b`. -/
def funBodyIs (Q : Program) (f : Id) (ps : List Id) (b : Expr) : Bool :=
  match Q with
  | .Program fs _ _ _ _ _ =>
    match lookup_fun fs f with
    | .Ok (.FunDef g tps ps' _ _ b') => g == f && tps.isEmpty && ps' == ps && exprEq b' b
    | _ => false

/-- Whether the encoded input `Re` keeps its contract `c'`: the functions of the coverage are total and
have no assumptions, and are total in `R0` where they are in `Re`; `c'` is of a function without type
parameters of the coverage, of a contract of the input `R0` at the same parameters and result, which
`R0` assumes at no type arguments; its parameters have no bags and encode to themselves; and its
parameters and result are of pure types, with refinements that encode to themselves (`paramsCheck`,
`refsCheck`). -/
def keepContract (C : Coverage) (R0 Re : InputRead) (c' : Contract) : Bool :=
  C.sig.totalFns && !C.sig.asms && (!Re.total || R0.total) && c'.tparams.isEmpty && R0.contractArgs [] &&
  R0.contracts.any (fun c => c.f == c'.f && c.tparams.isEmpty && Inox.Input.paramsEq c.ps c'.ps &&
    tyEq c.U c'.U && funBodyIs R0.program c.f (param_ids c.ps) (postBody c.U c.body)) &&
  funBodyIs Re.program c'.f (param_ids c'.ps) (postBody c'.U c'.body) &&
  Inox.Input.paramsEq (encParams C.names c'.ps) c'.ps && noBagPs C.names c'.ps &&
  (match C.sig.sig.funs c'.f [] with
    | some (ks, k) => C.sig.sig.total c'.f [] && !C.sig.sig.cmpArgs ks && paramsCheck C [] c'.ps ks &&
        refsCheck C ((param_ids c'.ps).zip ks) k c'.U
    | none => false)

/-- The contracts of the encoded input `Re` that it keeps at the coverage of the certificate
(`keepContract`). -/
def keptContracts (certificate : Logos.Sexp) (R0 Re : InputRead) : List Contract :=
  match coverageOf certificate R0 Re with
  | some (_, C) => Re.contracts.filter (keepContract C R0 Re)
  | none => []

/-- Whether the encoded input `Re` keeps all its contracts at the coverage of the certificate. -/
def contractsCheck (certificate : Logos.Sexp) (R0 Re : InputRead) : Bool :=
  match coverageOf certificate R0 Re with
  | some (_, C) => Re.contracts.all (keepContract C R0 Re)
  | none => false

end Inox.BagInput
