/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Read
import Inox.Joined.TcvOfTyped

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
/-- The type has, outside of function types, no type of propositions, bit-vectors of a positive
width, floating-point numbers of a valid format, and data types of the arity of their sorts. -/
def HasTyOk (ss : List ADTSort) : Ty → Bool
  | .PropType => false
  | .TupleType ts => HasTysOk ss ts
  | .SetType u => HasTyOk ss u
  | .BagType u => HasTyOk ss u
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
  hasTyFieldsB R.program && HasTyOk R.sorts T

mutual
/-- `HasTyOk` goes by the type without its refinements. -/
theorem hasTyOk_erase {ss : List ADTSort} : ∀ T : Ty, HasTyOk ss (erase T) = HasTyOk ss T
  | .TupleType Ts => by simp only [erase, HasTyOk]; exact hasTysOk_erase Ts
  | .SetType T | .BagType T | .RefinementType _ T _ => by
    simp only [erase, HasTyOk]; exact hasTyOk_erase T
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
  simp only [InputRead.clTy, hasTyOk_erase]

end Inox.Joined
