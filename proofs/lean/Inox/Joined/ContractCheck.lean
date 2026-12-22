/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.NestedGuards

/-!
# Checking the contracts inside a type

`ctOk` is a check of the types whose contracts say the same of all values of one class at the
erased type (`ctOk_sound`): the premise `CtOk` of `has_type_csame`.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

set_option linter.unusedSectionVars false

/-- The type has no refinements and no dependent types. -/
def isErased (T : Ty) : Bool := ebeq T (erase T)

theorem isErased_eq {T : Ty} (h : isErased T = true) : erase T = T :=
  ((ebeq_iff_r (erase_erase T)).mp h).symm

theorem isErased_all : ∀ {Ts : List Ty}, Ts.all isErased = true → erase_all Ts = Ts
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [erase_all, isErased_eq h.1, isErased_all h.2]

mutual
/-- The check of `domOk`. -/
def domCheck (total : Bool) : Ty → Bool
  | .RefinementType _ B _ => domCheck total B
  | .TupleType Ts => domChecks total Ts
  | .FunctionType As _ => !total || As.all isErased
  | .PiType _ _ => !total
  | .SigmaType ps U => domCheckP total ps && domCheck total U
  | T => isErased T
/-- `domCheck` of each type. -/
def domChecks (total : Bool) : List Ty → Bool
  | [] => true
  | T :: Ts => domCheck total T && domChecks total Ts
/-- `domCheck` of the type of each parameter. -/
def domCheckP (total : Bool) : List Param → Bool
  | [] => true
  | .Param _ T :: ps => domCheck total T && domCheckP total ps
end

mutual
theorem domCheck_sound {total : Bool} : ∀ {T : Ty}, domCheck total T = true → domOk total T
  | .RefinementType _ B _, h => by
    simp only [domCheck] at h; simp only [domOk]; exact domCheck_sound h
  | .TupleType Ts, h => by
    simp only [domCheck] at h; simp only [domOk]; exact domChecks_sound h
  | .FunctionType As _, h => by
    simp only [domCheck, Bool.or_eq_true, Bool.not_eq_true'] at h
    simp only [domOk]
    exact fun ht => isErased_all (h.resolve_left (by simp [ht]))
  | .PiType _ _, h => by simpa only [domCheck, domOk, Bool.not_eq_true'] using h
  | .SigmaType ps U, h => by
    simp only [domCheck, Bool.and_eq_true] at h
    simp only [domOk]
    exact ⟨domCheckP_sound h.1, domCheck_sound h.2⟩
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h | .StringType, h
  | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h | .SetType _, h
  | .BagType _, h | .MapType _ _, h | .ADTType _ _, h | .PropType, h => by
    simp only [domCheck] at h; simp only [domOk]; exact isErased_eq h
theorem domChecks_sound {total : Bool} : ∀ {Ts : List Ty}, domChecks total Ts = true →
    domOks total Ts
  | [], _ => by simp only [domOks]
  | T :: Ts, h => by
    simp only [domChecks, Bool.and_eq_true] at h
    simp only [domOks]
    exact ⟨domCheck_sound h.1, domChecks_sound h.2⟩
theorem domCheckP_sound {total : Bool} : ∀ {ps : List Param}, domCheckP total ps = true →
    domOkP total ps
  | [], _ => by simp only [domOkP]
  | .Param _ T :: ps, h => by
    simp only [domCheckP, Bool.and_eq_true] at h
    simp only [domOkP]
    exact ⟨domCheck_sound h.1, domCheckP_sound h.2⟩
end

section
variable (cs : List Constructor) (ss : List ADTSort) (GT : List (Id × List Ty × List Ty × Ty))

/-- The predicate type checks at the Booleans in `Γ`. -/
def predCheck (Γ : List (Id × Ty)) (p : Expr) : Bool :=
  match tcE cs ss GT [] Γ p with
  | some .BooleanType => true
  | _ => false

theorem predCheck_sound {cs : List Constructor} {ss : List ADTSort}
    {GT : List (Id × List Ty × List Ty × Ty)} {Γ : List (Id × Ty)} {p : Expr}
    (h : predCheck cs ss GT Γ p = true) : tcE cs ss GT [] Γ p = some .BooleanType := by
  unfold predCheck at h
  split at h
  · assumption
  · cases h

mutual
/-- The check of `EnvOk`. -/
def envCheck (Γ : List (Id × Ty)) : Ty → Bool
  | .RefinementType x B p => envCheck Γ B && predCheck cs ss GT ((x, B) :: Γ) p &&
    tcvTy ss (tcvSorts cs ss) (erase B)
  | .TupleType Ts => envChecks Γ Ts
  | .SigmaType ps U => envCheckP Γ ps && envCheck (sctx Γ ps) U
  | T => isErased T
/-- `envCheck` of each type. -/
def envChecks (Γ : List (Id × Ty)) : List Ty → Bool
  | [] => true
  | T :: Ts => envCheck Γ T && envChecks Γ Ts
/-- `envCheck` of the types of parameters, each in the variables of those before it. -/
def envCheckP (Γ : List (Id × Ty)) : List Param → Bool
  | [] => true
  | .Param x T :: ps => envCheck Γ T && tcvTy ss (tcvSorts cs ss) (erase T) &&
    envCheckP ((x, T) :: Γ) ps
end

mutual
/-- The check of `CtOk`, with functions that are `total` or partial. -/
def ctCheck (total both same : Bool) (Γ : List (Id × Ty)) : Ty → Bool
  | .RefinementType x B p => ctCheck total both same Γ B && predCheck cs ss GT ((x, B) :: Γ) p &&
    (both || foTy ss (foSorts cs ss) (erase B))
  | .TupleType Ts => ctChecks total both same Γ Ts
  | .FunctionType As U => (same || envChecks cs ss GT Γ As) && domChecks total As &&
    tcvTys ss (tcvSorts cs ss) (erase_all As) && ctCheck total total same Γ U
  | .PiType ps U => (same || envCheckP cs ss GT Γ ps) && domCheckP total ps &&
    tcvTys ss (tcvSorts cs ss) (erase_params ps) &&
    ctCheck total total same ((param_ids ps).zip (param_types ps) ++ Γ) U
  | .SigmaType ps U => ctCheckP total both same Γ ps &&
    ctCheck total both (same && ps.isEmpty) (sctx Γ ps) U
  | T => isErased T
/-- `ctCheck` of each type. -/
def ctChecks (total both same : Bool) (Γ : List (Id × Ty)) : List Ty → Bool
  | [] => true
  | T :: Ts => ctCheck total both same Γ T && ctChecks total both same Γ Ts
/-- `ctCheck` of the components of a dependent tuple but the last. -/
def ctCheckP (total both same : Bool) (Γ : List (Id × Ty)) : List Param → Bool
  | [] => true
  | .Param x T :: ps => ctCheck total both same Γ T &&
    (both || foTy ss (foSorts cs ss) (erase T)) && ctCheckP total both false ((x, T) :: Γ) ps
end

/-- **The check of the contracts inside a type**: its predicates type check, and the parameters of
its function types are of types whose values their typings tell. -/
def ctOk (total : Bool) (T : Ty) : Bool := ctCheck cs ss GT total true true [] T
end

section Sound
variable {P : Program} {GT : List (Id × List Ty × List Ty × Ty)}

mutual
theorem envCheck_sound : ∀ {T : Ty} {Γ : List (Id × Ty)},
    envCheck (pCs P) (pSs P) GT Γ T = true → EnvOk P GT Γ T
  | .RefinementType _ B _, Γ, h => by
    simp only [envCheck, Bool.and_eq_true] at h
    simp only [EnvOk]
    exact ⟨envCheck_sound h.1.1, predCheck_sound h.1.2, h.2⟩
  | .TupleType Ts, Γ, h => by
    simp only [envCheck] at h; simp only [EnvOk]; exact envChecks_sound h
  | .SigmaType ps U, Γ, h => by
    simp only [envCheck, Bool.and_eq_true] at h
    simp only [EnvOk]
    exact ⟨envCheckP_sound h.1, envCheck_sound h.2⟩
  | .IntegerType, _, h | .BooleanType, _, h | .UnitType, _, h | .CharType, _, h
  | .RealType, _, h | .StringType, _, h | .BVType _ _, _, h | .FPType _ _, _, h
  | .RoundingModeType, _, h | .TypeParameter _, _, h | .SetType _, _, h | .BagType _, _, h
  | .MapType _ _, _, h | .ADTType _ _, _, h | .PropType, _, h | .FunctionType _ _, _, h
  | .PiType _ _, _, h => by
    simp only [envCheck] at h; simp only [EnvOk]; exact isErased_eq h
theorem envChecks_sound : ∀ {Ts : List Ty} {Γ : List (Id × Ty)},
    envChecks (pCs P) (pSs P) GT Γ Ts = true → EnvOks P GT Γ Ts
  | [], _, _ => by simp only [EnvOks]
  | T :: Ts, _, h => by
    simp only [envChecks, Bool.and_eq_true] at h
    simp only [EnvOks]
    exact ⟨envCheck_sound h.1, envChecks_sound h.2⟩
theorem envCheckP_sound : ∀ {ps : List Param} {Γ : List (Id × Ty)},
    envCheckP (pCs P) (pSs P) GT Γ ps = true → EnvOkP P GT Γ ps
  | [], _, _ => by simp only [EnvOkP]
  | .Param _ T :: ps, _, h => by
    simp only [envCheckP, Bool.and_eq_true] at h
    simp only [EnvOkP]
    exact ⟨envCheck_sound h.1.1, h.1.2, envCheckP_sound h.2⟩
end

mutual
theorem ctCheck_sound : ∀ {T : Ty} {both same : Bool} {Γ : List (Id × Ty)},
    ctCheck (pCs P) (pSs P) GT (totalFns P) both same Γ T = true → CtOk P GT both same Γ T
  | .RefinementType _ B _, _, _, _, h => by
    simp only [ctCheck, Bool.and_eq_true, Bool.or_eq_true] at h
    simp only [CtOk]
    exact ⟨ctCheck_sound h.1.1, predCheck_sound h.1.2, h.2⟩
  | .TupleType Ts, _, _, _, h => by
    simp only [ctCheck] at h; simp only [CtOk]; exact ctChecks_sound h
  | .FunctionType As U, _, _, _, h => by
    simp only [ctCheck, Bool.and_eq_true, Bool.or_eq_true] at h
    simp only [CtOk]
    exact ⟨h.1.1.1.imp_right envChecks_sound, domChecks_sound h.1.1.2, h.1.2, ctCheck_sound h.2⟩
  | .PiType ps U, _, _, _, h => by
    simp only [ctCheck, Bool.and_eq_true, Bool.or_eq_true] at h
    simp only [CtOk]
    exact ⟨h.1.1.1.imp_right envCheckP_sound, domCheckP_sound h.1.1.2, h.1.2, ctCheck_sound h.2⟩
  | .SigmaType ps U, _, _, _, h => by
    simp only [ctCheck, Bool.and_eq_true] at h
    simp only [CtOk]
    exact ⟨ctCheckP_sound h.1, ctCheck_sound h.2⟩
  | .IntegerType, _, _, _, h | .BooleanType, _, _, _, h | .UnitType, _, _, _, h
  | .CharType, _, _, _, h | .RealType, _, _, _, h | .StringType, _, _, _, h
  | .BVType _ _, _, _, _, h | .FPType _ _, _, _, _, h | .RoundingModeType, _, _, _, h
  | .TypeParameter _, _, _, _, h | .SetType _, _, _, _, h | .BagType _, _, _, _, h
  | .MapType _ _, _, _, _, h | .ADTType _ _, _, _, _, h | .PropType, _, _, _, h => by
    simp only [ctCheck] at h; simp only [CtOk]; exact isErased_eq h
theorem ctChecks_sound : ∀ {Ts : List Ty} {both same : Bool} {Γ : List (Id × Ty)},
    ctChecks (pCs P) (pSs P) GT (totalFns P) both same Γ Ts = true → CtOks P GT both same Γ Ts
  | [], _, _, _, _ => by simp only [CtOks]
  | T :: Ts, _, _, _, h => by
    simp only [ctChecks, Bool.and_eq_true] at h
    simp only [CtOks]
    exact ⟨ctCheck_sound h.1, ctChecks_sound h.2⟩
theorem ctCheckP_sound : ∀ {ps : List Param} {both same : Bool} {Γ : List (Id × Ty)},
    ctCheckP (pCs P) (pSs P) GT (totalFns P) both same Γ ps = true → CtOkP P GT both same Γ ps
  | [], _, _, _, _ => by simp only [CtOkP]
  | .Param _ T :: ps, _, _, _, h => by
    simp only [ctCheckP, Bool.and_eq_true, Bool.or_eq_true] at h
    simp only [CtOkP]
    exact ⟨ctCheck_sound h.1.1, h.1.2, ctCheckP_sound h.2⟩
end

theorem ctOk_sound {T : Ty} (h : ctOk (pCs P) (pSs P) GT (totalFns P) T = true) :
    CtOk P GT true true [] T := ctCheck_sound h
end Sound

end Inox.Joined
