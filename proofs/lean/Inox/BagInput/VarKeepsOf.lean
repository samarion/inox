/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.Functions
public import Inox.BagInput.ExactLams
public import Inox.BagInput.VarFns
public import Inox.Joined.KeepsOf
public import Inox.Joined.ProgLamsCheck
public import Inox.Joined.TyClosedCheck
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
# Evaluation keeps closures admissible for the oracle of the encoded input

The hypotheses `InKeeps`, `VarKeeps` and `KeepsAdmitted` of `no_solution_of_checkVars`, for the
oracle `varOracle O C R0 Re Ls`, with `plain` the types that the semantics types by `TCV`
(`HasTyOk`):

* in the input, the oracle answers as `O`, so evaluation keeps closures admissible where `O`
  admits the closures that check and lists the lambdas of the input (`keeps_varOracle_in`);
* in the encoded input, where no type of functions is of `exactFns`, the oracle admits what `O`
  does, so evaluation keeps closures admissible where `Ls` lists the lambdas of the encoded
  input (`keepsAdmitted_varOracle`).

What is left of `InKeeps` and `VarKeeps` is that the types of the coverage are of `HasTyOk`.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

section
variable {O : Oracle} {C : Coverage} {R0 Re : InputRead} {Ls : List LambdaEntry}
variable (hO : O.Sound) (hTA : O.Answered) (hR : O.Respects) (hne : R0.program ≠ Re.program)
include hO hTA hR hne

theorem varOracle_sound : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTA hR hne

omit hO hTA hR in
open Classical in
theorem varOracle_lambdas_in :
    (varOracle O C R0 Re Ls).lambdas R0.program = O.lambdas R0.program := by
  simp [varOracle, encOracle, Oracle.splice, Oracle.withAnswers, hne]

omit hO hTA hR in
/-- In the input, the oracle admits the closures that `O` does. -/
theorem varOracle_admits_in (t : Ty) (v : Value) :
    (varOracle O C R0 Re Ls).admits R0.program t v = O.admits R0.program t v := by
  show encAdmits O R0.program Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program)
    (elemsAt C) (sigOf C) (exactFns C) R0.program t v = _
  rw [encAdmits, ite_eq_right (fun h => hne h.1)]

/-- In the input, the oracle admits the closures that check, where `O` does. -/
theorem varOracle_checked_in {S : USig} (hAL : O.AdmitsListed R0.program)
    (hLL : LamsListed O R0.program S) : (varOracle O C R0 Re Ls).AdmitsChecked R0.program :=
  hAL.checked (varOracle_sound hO hTA hR hne).toSoundRest
    (fun ps b ctx => by rw [varOracle_lambdas_in hne]; exact hLL ps b ctx)
    fun t v h => by rw [varOracle_admits_in hne]; exact h

/-- **Evaluation keeps closures admissible in the input** for the oracle of the encoded input,
where `O` admits the closures that check and lists the lambdas of the input. -/
theorem keeps_varOracle_in {S : USig} (hAL : O.AdmitsListed R0.program) (hLL : LamsListed O R0.program S)
    (hG : GenericWith R0.program S) (hcl : closedTC R0.program = true)
    (hIP : InterpsPure R0.program) (hF : HasTyFields R0.program) :
    Keeps (varOracle O C R0 Re Ls) R0.program (fun t => HasTyOk (pSs R0.program) t = true ∧ EqCov R0.program (erase t)) :=
  keeps_lamsListed (varOracle_sound hO hTA hR hne) (encOracle_answered hO hTA hR hne)
    (varOracle_checked_in hO hTA hR hne hAL hLL)
    (fun ps b ctx => by rw [varOracle_lambdas_in hne]; exact hLL ps b ctx) hG hcl hIP hF

/-- `InKeeps`, where the types of functions of the coverage are of `HasTyOk`. -/
theorem inKeeps_of_plain {S : USig} (hAL : O.AdmitsListed R0.program)
    (hLL : LamsListed O R0.program S) (hG : GenericWith R0.program S) (hcl : closedTC R0.program = true)
    (hIP : InterpsPure R0.program) (hF : HasTyFields R0.program)
    (hP : ∀ t k, FnsTy (sigOf C) C.names (TeOf C.elems) (OwnedBoth (varOracle O C R0 Re Ls) R0.program
      Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) (TeOf C.elems))
      (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C)
      (fun s args k => (s, args, k) ∈ argSorts C) t k → erase t = t →
      HasTyOk (pSs R0.program) t = true ∧ EqCov R0.program (erase t)) :
    InKeeps (varOracle O C R0 Re Ls) C R0 Re (fun t => HasTyOk (pSs R0.program) t = true ∧ EqCov R0.program (erase t)) :=
  ⟨keeps_varOracle_in hO hTA hR hne hAL hLL hG hcl hIP hF, hP⟩

omit hO hTA hR hne in
/-- The oracle of the encoded input lists its lambdas where `lamsListedB` accepts `Ls`. -/
theorem lamsListed_varOracle {S : USig}
    (hS : Re.SigAgree S)
    (hLs : lamsListedB Re Ls = true) : LamsListed (varOracle O C R0 Re Ls) Re.program S := by
  intro ps b ctx
  rw [show (varOracle O C R0 Re Ls).lambdas Re.program = Ls from encOracle_lambdas]
  exact lamsListed_of_check hS hLs ps b ctx

/-- **`KeepsAdmitted` for the oracle of the encoded input**, where no type of functions is of
`exactFns` and `lamsListedB` accepts `Ls`. -/
theorem keepsAdmitted_varOracle {S : USig} (hx : exactFns C = []) (hAL : O.AdmitsListed Re.program)
    (hS : Re.SigAgree S)
    (hLs : lamsListedB Re Ls = true) (hG : GenericWith Re.program S) (hcl : closedTC Re.program = true)
    (hIP : InterpsPure Re.program) :
    KeepsAdmitted (varOracle O C R0 Re Ls) Re.program :=
  keepsAdmitted_lamsListed (varOracle_sound hO hTA hR hne)
    (encOracle_answered hO hTA hR hne)
    (hAL.checked (varOracle_sound hO hTA hR hne).toSoundRest (lamsListed_varOracle hS hLs)
      fun t v h => by rw [varOracle_admits hx]; exact h)
    (lamsListed_varOracle hS hLs) hG hcl hIP

/-- `VarKeeps`, where no type of functions is of `exactFns`, `Ls` has the lambdas of the encoded
input, and the encodings of the types of the coverage are of `HasTyOk`. -/
theorem varKeeps_of_plain {S : USig} (hx : exactFns C = []) (hAL : O.AdmitsListed Re.program)
    (hS : Re.SigAgree S)
    (hLs : lamsListedB Re Ls = true) (hG : GenericWith Re.program S) (hcl : closedTC Re.program = true)
    (hIP : InterpsPure Re.program) (hF : HasTyFields Re.program)
    (hP : ∀ Te tys tys', TysAt (varOracle O C R0 Re Ls) C.names (sigOf C).quant (TeOf Te) (elemsAt C)
      tys tys' → ∀ t k,
      PosTy (sigOf C) C.names (TeOf Te) (fun A => ∀ i, TeOf Te i A →
        OwnedC (varOracle O C R0 Re Ls) Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
          (elemsAt C) i) (fun _ => True)
        (fun t k => (atTy (elemTy C.elems) Te t, k) ∈ exactFns C)
        (fun s args k => (s, args, k) ∈ argSorts C)
        (fun t k => (atTy (elemTy C.elems) Te t, k) ∈ C.fnKinds)
        (fun s args k => (s, args, k) ∈ C.fnSorts) t k → erase t = t →
      HasTyOk (pSs Re.program) (encTy C.names ((varOracle O C R0 Re Ls).resolve tys t)) = true ∧
        EqCov Re.program (erase (encTy C.names ((varOracle O C R0 Re Ls).resolve tys t)))) :
    VarKeeps (varOracle O C R0 Re Ls) C R0 Re (fun t => HasTyOk (pSs Re.program) t = true ∧ EqCov Re.program (erase t)) :=
  have := keepsAdmitted_varOracle hO hTA hR hne hx hAL hS hLs hG hcl hIP
  ⟨keeps_of_admitted (varOracle_sound hO hTA hR hne) (encOracle_answered hO hTA hR hne) hF, hP⟩

end

/-! ## Types closed under the unfolding of the semantics

The same, with `plain` any predicate closed under the unfolding of the semantics (`TyClosed`),
such as `tyOkB`, which allows datatypes with an equality of their own, as the bags of the encoder. -/

section
variable {O : Oracle} {C : Coverage} {R0 Re : InputRead} {Ls : List LambdaEntry}
variable (hO : O.Sound) (hTA : O.Answered) (hR : O.Respects) (hne : R0.program ≠ Re.program)
include hO hTA hR hne

/-- `keeps_varOracle_in` for a predicate closed under the unfolding of the semantics. -/
theorem keeps_varOracle_in_cl {S : USig} {Q : Ty → Prop} (hAL : O.AdmitsListed R0.program)
    (hLL : LamsListed O R0.program S) (hG : GenericWith R0.program S)
    (hcl : closedTC R0.program = true) (hIP : InterpsPure R0.program) (hQ : TyClosed R0.program Q) :
    Keeps (varOracle O C R0 Re Ls) R0.program Q :=
  have hV := varOracle_sound (C := C) (Ls := Ls) hO hTA hR hne
  have hT : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTA hR hne
  have := keepsAdmitted_lamsListed hV hT (varOracle_checked_in hO hTA hR hne hAL hLL)
    (fun ps b ctx => by rw [varOracle_lambdas_in hne]; exact hLL ps b ctx) hG hcl hIP
  keeps_of_admitted_cl hV hT hQ

/-- `keepsAdmitted_varOracle` gives `Keeps` for a predicate closed under the unfolding of the
semantics. -/
theorem keeps_varOracle_cl {S : USig} {Q : Ty → Prop} (hx : exactFns C = [])
    (hAL : O.AdmitsListed Re.program)
    (hS : Re.SigAgree S)
    (hLs : lamsListedB Re Ls = true) (hG : GenericWith Re.program S)
    (hcl : closedTC Re.program = true) (hIP : InterpsPure Re.program) (hQ : TyClosed Re.program Q) :
    Keeps (varOracle O C R0 Re Ls) Re.program Q :=
  have := keepsAdmitted_varOracle hO hTA hR hne hx hAL hS hLs hG hcl hIP
  keeps_of_admitted_cl (varOracle_sound hO hTA hR hne) (encOracle_answered hO hTA hR hne) hQ

end

end Inox.BagInput
