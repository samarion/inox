/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Read
public import Inox.Joined.TcvOfTyped
public import Inox.Joined.EqCov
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
# Types whose values the semantics makes ones of type-checked closures

`InputRead.clTy` are the types whose values the semantics makes ones of type-checked closures, those
in sets, bags and maps included.
-/

namespace Inox.Joined

open Inox.Semantics

/-! ## Types whose values the semantics makes type-checked closures -/

/-- The sort `s` takes as many type parameters as `ts` gives type arguments. -/
def sortArityEq (ss : List ADTSort) (s : Id) (ts : List Ty) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort _ tparams _ _) => tparams.length == ts.length
  | _ => false

mutual
/-- A type of values with an equality, whatever the type parameters stand for: of scalars, of tuples,
sets, bags and maps of such types, and of datatypes with an equality of their own. The semantics asks
it of the elements of bags in what function values capture. -/
def bagTy (ss : List ADTSort) : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType => true
  | .TupleType Ts => bagTys ss Ts
  | .SetType T | .BagType T => bagTy ss T
  | .MapType K V => bagTy ss K && bagTy ss V
  | .ADTType s _ => sortEq ss s
  | .RefinementType _ T _ => bagTy ss T
  | .SigmaType ps U => bagPs ss ps && bagTy ss U
  | _ => false
/-- `bagTy` of each type. -/
def bagTys (ss : List ADTSort) : List Ty → Bool
  | [] => true
  | T :: Ts => bagTy ss T && bagTys ss Ts
/-- `bagTy` of the type of each parameter. -/
def bagPs (ss : List ADTSort) : List Param → Bool
  | [] => true
  | .Param _ T :: ps => bagTy ss T && bagPs ss ps
end

mutual
theorem bagTy_erase (ss : List ADTSort) : ∀ T : Ty, bagTy ss (erase T) = bagTy ss T
  | .TupleType Ts => by simp only [erase, bagTy]; exact bagTys_erase ss Ts
  | .SetType T | .BagType T => by simp only [erase, bagTy]; exact bagTy_erase ss T
  | .MapType K V => by simp only [erase, bagTy, bagTy_erase ss K, bagTy_erase ss V]
  | .RefinementType _ T _ => by simp only [erase, bagTy]; exact bagTy_erase ss T
  | .ADTType s Ts => by simp only [erase, bagTy]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .FunctionType _ _
  | .PiType _ _ | .PropType => by simp only [erase, bagTy]
  | .SigmaType ps U => by
    simp only [erase, bagTy, bagPs_erase, bagTys, bagTy_erase ss U, Bool.and_true]
theorem bagTys_erase (ss : List ADTSort) : ∀ Ts : List Ty, bagTys ss (erase_all Ts) = bagTys ss Ts
  | [] => by simp only [erase_all]
  | T :: Ts => by simp only [erase_all, bagTys, bagTy_erase ss T, bagTys_erase ss Ts]
theorem bagPs_erase (ss : List ADTSort) : ∀ (ps : List Param) (Us : List Ty),
    bagTys ss (append_types (erase_params ps) Us) = (bagPs ss ps && bagTys ss Us)
  | [], Us => by simp only [erase_params, append_types, bagPs, Bool.true_and]
  | .Param _ T :: ps, Us => by
    simp only [erase_params, append_types, bagTys, bagPs, bagTy_erase ss T, bagPs_erase ss ps Us,
      Bool.and_assoc]
end

mutual
/-- A type of `bagTy` has an equality, whatever its type parameters are bound to. -/
theorem eqTy_of_bagTy {ss : List ADTSort} (E : List Id) (tenv : List TypeBinding) : ∀ {T : Ty},
    bagTy ss T = true → eqTy ss E true (erase (Intended.resolveT tenv T)) = true
  | .TupleType Ts, h => by
    simp only [bagTy] at h
    rw [Intended.resolveT]; simp only [erase, eqTy]; exact eqTys_of_bagTys E tenv h
  | .SetType T, h => by
    simp only [bagTy] at h
    rw [Intended.resolveT]; simp only [erase, eqTy, Bool.true_and]; exact eqTy_of_bagTy E tenv h
  | .BagType T, h => by
    simp only [bagTy] at h
    rw [Intended.resolveT]; simp only [erase, eqTy]; exact eqTy_of_bagTy E tenv h
  | .MapType K V, h => by
    simp only [bagTy, Bool.and_eq_true] at h
    rw [Intended.resolveT]
    simp only [erase, eqTy, Bool.true_and, eqTy_of_bagTy E tenv h.1, eqTy_of_bagTy E tenv h.2]
  | .RefinementType _ T _, h => by
    simp only [bagTy] at h
    rw [Intended.resolveT]; simp only [erase]; exact eqTy_of_bagTy E tenv h
  | .ADTType s Ts, h => by
    simp only [bagTy] at h
    rw [Intended.resolveT]; simp only [erase, eqTy, h, Bool.true_and, Bool.true_or]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by
    unfold Intended.resolveT; simp only [erase, eqTy]
  | .SigmaType ps U, h => by
    simp only [bagTy, Bool.and_eq_true] at h
    rw [Intended.resolveT]; simp only [erase, eqTy]
    exact eqTys_of_bagPs E tenv h.1 (by
      simp only [eqTys, eqTy_of_bagTy E tenv h.2, Bool.true_and])
  | .TypeParameter _, h | .FunctionType _ _, h | .PiType _ _, h
  | .PropType, h => by simp only [bagTy, Bool.false_eq_true] at h
theorem eqTys_of_bagTys {ss : List ADTSort} (E : List Id) (tenv : List TypeBinding) :
    ∀ {Ts : List Ty}, bagTys ss Ts = true →
      eqTys ss E true (erase_all (Intended.resolveA tenv Ts)) = true
  | [], _ => by rw [Intended.resolveA]; simp only [erase_all, eqTys]
  | T :: Ts, h => by
    simp only [bagTys, Bool.and_eq_true] at h
    rw [Intended.resolveA]
    simp only [erase_all, eqTys, eqTy_of_bagTy E tenv h.1, eqTys_of_bagTys E tenv h.2, Bool.true_and]
theorem eqTys_of_bagPs {ss : List ADTSort} (E : List Id) (tenv : List TypeBinding) :
    ∀ {ps : List Param} {Us : List Ty}, bagPs ss ps = true → eqTys ss E true Us = true →
      eqTys ss E true (append_types (erase_params (Intended.resolveP tenv ps)) Us) = true
  | [], _, _, h => by rw [Intended.resolveP]; simpa only [erase_params, append_types] using h
  | .Param _ T :: ps, _, h, hU => by
    simp only [bagPs, Bool.and_eq_true] at h
    rw [Intended.resolveP]
    simp only [erase_params, append_types, eqTys, eqTy_of_bagTy E tenv h.1,
      eqTys_of_bagPs E tenv h.2 hU, Bool.true_and]
end

mutual
/-- The type has, outside of function types, no type of propositions, bit-vectors of a positive
width, floating-point numbers of a valid format, datatypes of the arity of their sorts, and bags of
elements with an equality (`bagTy`). The datatypes whose sorts have an equality of their own also
need its typing at their type arguments, which `EqCov` asks of the resolved type. -/
def HasTyOk (ss : List ADTSort) : Ty → Bool
  | .PropType => false
  | .TupleType ts => HasTysOk ss ts
  | .SetType u => HasTyOk ss u
  | .BagType u => HasTyOk ss u && bagTy ss u
  | .MapType u w => HasTyOk ss u && HasTyOk ss w
  | .ADTType s ts => sortArityEq ss s ts && HasTysOk ss ts
  | .RefinementType _ u _ => HasTyOk ss u
  | .SigmaType ps u => HasPsOk ss ps && HasTyOk ss u
  | .BVType _ w => decide (0 < w)
  | .FPType e s => fp_format e s
  | _ => true
/-- `HasTyOk` of each type. -/
def HasTysOk (ss : List ADTSort) : List Ty → Bool
  | [] => true
  | t :: ts => HasTyOk ss t && HasTysOk ss ts
/-- `HasTyOk` of the type of each parameter. -/
def HasPsOk (ss : List ADTSort) : List Param → Bool
  | [] => true
  | .Param _ t :: ps => HasTyOk ss t && HasPsOk ss ps
end

/-- The types of the fields of the constructors of the program are of `HasTyOk`. -/
def hasTyFieldsB (P : Program) : Bool :=
  (pCs P).all fun | .Constructor _ _ fs => HasPsOk (pSs P) fs

/-- The values that Inox gives the type `T` of the input are of type-checked closures, those in sets,
bags and maps included (`tcv_of_has_type`). -/
def InputRead.clTy (R : InputRead) (T : Ty) : Bool :=
  hasTyFieldsB R.program && HasTyOk R.sorts T && eqCovB R.program (erase T)

mutual
/-- `HasTyOk` goes by the type without its refinements. -/
theorem hasTyOk_erase {ss : List ADTSort} : ∀ T : Ty, HasTyOk ss (erase T) = HasTyOk ss T
  | .TupleType Ts => by simp only [erase, HasTyOk]; exact hasTysOk_erase Ts
  | .SetType T | .RefinementType _ T _ => by
    simp only [erase, HasTyOk]; exact hasTyOk_erase T
  | .BagType T => by simp only [erase, HasTyOk, hasTyOk_erase T, bagTy_erase ss T]
  | .MapType K V => by simp only [erase, HasTyOk, hasTyOk_erase K, hasTyOk_erase V]
  | .ADTType s Ts => by
    simp only [erase, HasTyOk, hasTysOk_erase Ts, sortArityEq, Inox.QEquiv.erase_all_length']
  | .SigmaType ps U => by
    simp only [erase, HasTyOk, hasPsOk_erase, HasTysOk, hasTyOk_erase U, Bool.and_true]
  | .FunctionType _ _ | .PiType _ _ | .IntegerType | .BooleanType | .UnitType | .CharType
  | .RealType | .StringType | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _
  | .PropType => by simp only [erase, HasTyOk]
/-- `hasTyOk_erase` of each type. -/
theorem hasTysOk_erase {ss : List ADTSort} : ∀ Ts : List Ty,
    HasTysOk ss (erase_all Ts) = HasTysOk ss Ts
  | [] => rfl
  | T :: Ts => by simp only [erase_all, HasTysOk, hasTyOk_erase T, hasTysOk_erase Ts]
/-- `hasTyOk_erase` of the types of parameters, before other types. -/
theorem hasPsOk_erase {ss : List ADTSort} : ∀ (ps : List Param) (Us : List Ty),
    HasTysOk ss (append_types (erase_params ps) Us) = (HasPsOk ss ps && HasTysOk ss Us)
  | [], Us => by simp only [erase_params, append_types, HasPsOk, Bool.true_and]
  | .Param _ T :: ps, Us => by
    simp only [erase_params, append_types, HasTysOk, HasPsOk, hasTyOk_erase T, hasPsOk_erase ps Us,
      Bool.and_assoc]
end

theorem clTy_erase {R : InputRead} (T : Ty) : R.clTy (erase T) = R.clTy T := by
  simp only [InputRead.clTy, hasTyOk_erase, erase_erase]

end Inox.Joined
