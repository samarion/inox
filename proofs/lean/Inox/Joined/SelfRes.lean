/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ExtTypes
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

/-!
# Types of function values that needn't terminate and are the same as themselves

A function value of a type of `ByResults.looses` may fail at some arguments. Where the classes go by results, it is
the same as itself as a function if evaluation alone says so: it takes arguments that are the same as functions to
results that are, where these are the same as functions exactly if they have the same results. This is so at the types
of `selfFn` (`perS_selfFn`): of first-order types, functions, tuples, and datatypes that hold such values.
-/

namespace Inox.Joined

open Inox.Semantics

mutual
/-- `selfResTy` where the datatypes that hold functions are those of `D`. -/
def selfRes (lo : List Ty) (cs : List Constructor) (ss : List ADTSort) (D : Bool → Ty → Bool) (up : Bool) : Ty → Bool
  | .FunctionType Ts U => (!up || looseUp lo (.FunctionType Ts U)) &&
      (selfRess lo cs ss D (!up) Ts && selfRes lo cs ss D up U)
  | .TupleType Ts => selfRess lo cs ss D up Ts
  | T => foTy ss (foSorts cs ss) T && foKeys cs ss T || D up T
/-- `selfRes` of each type. -/
def selfRess (lo : List Ty) (cs : List Constructor) (ss : List ADTSort) (D : Bool → Ty → Bool) (up : Bool) : List Ty → Bool
  | [] => true
  | T :: Ts => selfRes lo cs ss D up T && selfRess lo cs ss D up Ts
end

/-- The datatypes of a family of `familyOk` whose other fields are of `selfRes`, with the datatypes that these
hold inside of functions and tuples at a depth below `n`. -/
def selfResData (lo : List Ty) (cs : List Constructor) (ss : List ADTSort) : Nat → Bool → Ty → Bool
  | 0, _, _ => false
  | n + 1, up, T =>
    let Gs := fieldFamily cs ss 100 [T]
    Gs.any (tyBeq T) && familyOk cs ss (selfRes lo cs ss (selfResData lo cs ss n) up) Gs

/-- Whether every function value of the type `T` that type checks is the same as itself as a function (`up`),
or two that are the same as functions have the same results (`perS_sameRes`): function values that needn't
terminate, of `looseUp`, take arguments of types of the second sort to results of the first, and the others
take those of the first to results of the second. The parts of `T` that are no functions, tuples nor datatypes
with fields of such types are first-order. -/
def selfResTy (lo : List Ty) (cs : List Constructor) (ss : List ADTSort) (up : Bool) (T : Ty) : Bool :=
  selfRes lo cs ss (selfResData lo cs ss 4) up T

theorem selfRess_iff {lo : List Ty} {cs : List Constructor} {ss : List ADTSort} {D : Bool → Ty → Bool} {up : Bool} :
    ∀ {Ts : List Ty}, selfRess lo cs ss D up Ts = true ↔ ∀ T ∈ Ts, selfRes lo cs ss D up T = true
  | [] => by simp [selfRess]
  | T :: Ts => by simp [selfRess, selfRess_iff (Ts := Ts)]

/-- Whether `T` is a type of functions whose function values needn't terminate, and are the same as themselves as
functions (`selfResTy`). -/
def selfFn (lo : List Ty) (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .FunctionType Ts U => selfResTy lo cs ss true (.FunctionType Ts U)
  | _ => false

theorem selfFn_loose {lo : List Ty} {cs : List Constructor} {ss : List ADTSort} {T : Ty}
    (h : selfFn lo cs ss T = true) : looseUp lo T = true := by
  cases T <;> simp only [selfFn, selfResTy, selfRes, Bool.false_eq_true, Bool.and_eq_true, Bool.not_true, Bool.false_or] at h
  exact h.1

end Inox.Joined
