/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.KnownTy
public import Inox.Joined.PerSorts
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
# The sorts whose datatypes hold functions, that Inox types by the values of their parts

The datatypes of `knSorts` have no invariant and no equality of their own, and the fields of their
constructors are type parameters, datatypes of `knSorts` at such types, tuples of these, and types
of `knTy` without type parameters. The types of `knR` add these datatypes to those of `knTy`.
`Inox/Joined/PerKnown.lean` shows that Inox gives them exactly to the values that are the same as
themselves as functions.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

mutual
/-- Types of the fields of the sorts of `K` whose type parameters are `X`. -/
def knF (ss : List ADTSort) (S E K X : List Id) : Ty → Bool
  | .TypeParameter x => decide (x ∈ X)
  | .ADTType s tps => decide (s ∈ K) && sortAr ss s tps.length && knFs ss S E K X tps
  | .TupleType Ts => knFs ss S E K X Ts
  | T => Inox.Local.tpFree T && erasedB T && knTy ss S E T
/-- `knF` of each type. -/
def knFs (ss : List ADTSort) (S E K X : List Id) : List Ty → Bool
  | [] => true
  | T :: Ts => knF ss S E K X T && knFs ss S E K X Ts
end

theorem knFs_iff {ss : List ADTSort} {S E K X : List Id} : ∀ {Ts : List Ty},
    knFs ss S E K X Ts = true ↔ ∀ T ∈ Ts, knF ss S E K X T = true
  | [] => by simp [knFs]
  | T :: Ts => by simp [knFs, knFs_iff (Ts := Ts)]

/-- The sort `s` is one of `perSorts` without an invariant, and the fields of its constructors are of
`knF` given the sorts `K`. -/
def knSortOk (cs : List Constructor) (ss : List ADTSort) (K : List Id) (s : Id) : Bool :=
  decide (s ∈ perSorts cs ss) && match lookup_sort ss s with
  | .Ok (.Sort _ tparams inv _) => inv.isNone && cs.all fun
    | .Constructor _ s' fs => s' != s ||
        (param_types fs).all (knF ss (shSorts cs ss) (tcvSorts cs ss) K tparams)
  | _ => false

/-- Removes, `k` times, the sorts of `K` that aren't `knSortOk` given `K`. -/
def knSortsIter (cs : List Constructor) (ss : List ADTSort) : Nat → List Id → List Id
  | 0, K => K
  | k + 1, K => knSortsIter cs ss k (K.filter (knSortOk cs ss K))

/-- The sorts that are `knSortOk` given these sorts: the greatest such set, computed from
`perSorts`, and checked. -/
def knSorts (cs : List Constructor) (ss : List ADTSort) : List Id :=
  let K := knSortsIter cs ss (ss.length + 1) (perSorts cs ss)
  if K.all (knSortOk cs ss K) then K else []

theorem knSorts_ok {cs : List Constructor} {ss : List ADTSort} {s : Id} (h : s ∈ knSorts cs ss) :
    knSortOk cs ss (knSorts cs ss) s = true := by
  unfold knSorts at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i hall
    rw [ite_eq_left hall]
    exact List.all_eq_true.mp hall s h
  · simp at h

theorem knSorts_per {cs : List Constructor} {ss : List ADTSort} {s : Id} (h : s ∈ knSorts cs ss) :
    s ∈ perSorts cs ss := by
  have h := knSorts_ok h
  simp only [knSortOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

mutual
/-- Types whose values the semantics compares with any value of the type (`CmpTy`): function
types, tuples of these, and first-order types. -/
def cmpK (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .FunctionType _ _ => true
  | .TupleType Ts => cmpKs cs ss Ts
  | T => foTy ss (foSorts cs ss) T
/-- `cmpK` of each type. -/
def cmpKs (cs : List Constructor) (ss : List ADTSort) : List Ty → Bool
  | [] => true
  | T :: Ts => cmpK cs ss T && cmpKs cs ss Ts
end

theorem cmpKs_iff {cs : List Constructor} {ss : List ADTSort} : ∀ {Ts : List Ty},
    cmpKs cs ss Ts = true ↔ ∀ T ∈ Ts, cmpK cs ss T = true
  | [] => by simp [cmpKs]
  | T :: Ts => by simp [cmpKs, cmpKs_iff (Ts := Ts)]

mutual
/-- Types of `knTy`, datatypes of `knSorts` at such types, maps of keys of `keyTy` to values of such
types that hold functions, and tuples and functions of these. -/
def knR (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .FunctionType Ts U => knRs cs ss Ts && knR cs ss U
  | .TupleType Ts => knRs cs ss Ts
  | .ADTType s tps => knTy ss (shSorts cs ss) (tcvSorts cs ss) (.ADTType s tps) ||
      (decide (s ∈ knSorts cs ss) && sortAr ss s tps.length && erasedBs tps && knRs cs ss tps)
  | .MapType K V => knTy ss (shSorts cs ss) (tcvSorts cs ss) (.MapType K V) ||
      (keyTy K && !foTy ss (foSorts cs ss) V && cmpK cs ss V && knR cs ss V)
  | T => knTy ss (shSorts cs ss) (tcvSorts cs ss) T
/-- `knR` of each type. -/
def knRs (cs : List Constructor) (ss : List ADTSort) : List Ty → Bool
  | [] => true
  | T :: Ts => knR cs ss T && knRs cs ss Ts
end

theorem knRs_iff {cs : List Constructor} {ss : List ADTSort} : ∀ {Ts : List Ty},
    knRs cs ss Ts = true ↔ ∀ T ∈ Ts, knR cs ss T = true
  | [] => by simp [knRs]
  | T :: Ts => by simp [knRs, knRs_iff (Ts := Ts)]

/-- A type without refinements whose values are those of type-checked closures, as Inox types them
where functions are partial: of `typedTy` or of `knR`, whose functions may also be of datatypes and maps
that hold functions. -/
def typedPart (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool := typedTy cs ss T || knR cs ss T

/-- The types of `knR` in the program. -/
abbrev KnR (P : Program) (T : Ty) : Prop := knR (pCs P) (pSs P) T = true

variable {O : Oracle} {P : Program}

/-- The types of `knTy` are of `knR`. -/
theorem knR_of_kn : ∀ (T : Ty), Kn P T → KnR P T
  | .FunctionType Ts U, h => by
    simp only [Kn, knTy, Bool.and_eq_true, knTys_iff] at h
    simp only [KnR, knR, Bool.and_eq_true, knRs_iff]
    exact ⟨fun T hT => have := List.sizeOf_lt_of_mem hT; knR_of_kn T (h.1 T hT), knR_of_kn U h.2⟩
  | .TupleType Ts, h => by
    simp only [Kn, knTy, knTys_iff] at h
    simp only [KnR, knR, knRs_iff]
    exact fun T hT => have := List.sizeOf_lt_of_mem hT; knR_of_kn T (h T hT)
  | .ADTType _ _, h | .MapType _ _, h => by simp only [KnR, knR, h, Bool.true_or]
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .SetType _, h | .BagType _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h => h
termination_by T => sizeOf T

/-- The types of `knR` have no refinements. -/
theorem knR_erase : ∀ (T : Ty), KnR P T → erase T = T
  | .FunctionType Ts U, h => by
    simp only [KnR, knR, Bool.and_eq_true, knRs_iff] at h
    simp only [erase, Ty.FunctionType.injEq]
    exact ⟨erase_all_id fun T hT => have := List.sizeOf_lt_of_mem hT; knR_erase T (h.1 T hT),
      knR_erase U h.2⟩
  | .TupleType Ts, h => by
    simp only [KnR, knR, knRs_iff] at h
    simp only [erase, Ty.TupleType.injEq]
    exact erase_all_id fun T hT => have := List.sizeOf_lt_of_mem hT; knR_erase T (h T hT)
  | .ADTType s tps, h => by
    simp only [KnR, knR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨⟨-, h⟩, -⟩
    · exact knTy_erase _ h
    · simp only [erase, erase_all_of_erasedBs h]
  | .MapType K V, h => by
    simp only [KnR, knR, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨⟨⟨hk, -⟩, -⟩, h⟩
    · exact knTy_erase _ h
    · have hK : erase K = K := by cases K <;> simp_all [keyTy, erase]
      simp only [erase, hK, knR_erase V h]
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .SetType _, h | .BagType _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h => knTy_erase _ h
termination_by T => sizeOf T

end Inox.Joined
