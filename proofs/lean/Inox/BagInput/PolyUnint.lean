/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.UnintTypes
public import Inox.BagInput.UnintInterps
public import Inox.BagInput.MergeAdm
public import Inox.TidyDef
import all Inox.Semantics

@[expose] public section

/-!
# Polymorphic uninterpreted constants and functions next to bags (`MergeSort2`)

This standalone module proves general, all-types bridge lemmas for polymorphic uninterpreted
declarations (including nullary polymorphic constants returning `Bag T`, `List T`, `Set T`,
as in `MergeSort2.scala-0.tip` / `MergeSort2.scala-1.tip`):

* `tidyFree_dsubst` / `tidyFrees_dsubsts` / `tidyFreePs_psubst`: `tidyFree` is preserved under
  any type substitution `σ` whose image types are `tidyFree`, unrefined (`erase u = u`), and
  accepted by `ow` when substituted into a `BagType` element (in particular, `Bag T!0`,
  `List!8 T!31`, `Set T!50`, and arbitrary nested datatypes/tuples/maps/functions).
* `declared_type_dsubst` / `declared_types_dsubsts` / `declared_params_psubst`: `declared_type`
  is preserved under any type substitution `σ` mapping parameters to declared types.
* `noBag_dsubst` / `noBags_dsubsts` / `noBagPs_psubst`: `noBag` is preserved under any type
  substitution `σ` mapping parameters to `noBag` types.
* `pastFns_kind_uniq` and `exactSet_kind_uniq`: every type in `pastFns C` — and in `exactSet C R0`
  (covering the **"One kind per type of functions"** requirement of `not-proved.md`) — has at most
  one kind, namely `Encoded.kindOf (K_of C) T`.
* `PolyUnintDeclOk` and `genPastDecl_of_polyUnint`: sufficient all-types condition deriving
  `GenPastDecl C R0` for polymorphic uninterpreted declarations.
* `polyUnint_bridge`: self-contained bridge theorem exposing `UnintDeclGen`, `genSigs_of_decl`,
  `GenPastDecl`, and `exactSet_kind_uniq` for consolidation into `BagInput/Sound.lean` /
  `CheckVars.lean` without modifying forbidden files.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input Inox.Joined Inox.TypeSubst

/-! ## `declared_type` preserved under type substitution -/

mutual
theorem declared_type_dsubst {ss : List ADTSort} {σ : Id → Option Ty}
    (hσ : ∀ a u, σ a = some u → declared_type ss u = true) :
    ∀ t : Ty, declared_type ss t = true → declared_type ss (dsubst σ t) = true
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => rfl
  | .PropType, h => by simp [declared_type] at h
  | .TypeParameter a, _ => by
    simp only [dsubst]
    cases hu : σ a with
    | none => rfl
    | some u => exact hσ a u hu
  | .TupleType ts, h => by
    simp only [dsubst, declared_type] at h ⊢
    exact declared_types_dsubsts hσ ts h
  | .SetType t, h => by
    simp only [dsubst, declared_type] at h ⊢
    exact declared_type_dsubst hσ t h
  | .BagType t, h => by
    simp only [dsubst, declared_type] at h ⊢
    exact declared_type_dsubst hσ t h
  | .MapType k v, h => by
    simp only [dsubst, declared_type, Bool.and_eq_true] at h ⊢
    exact ⟨declared_type_dsubst hσ k h.1, declared_type_dsubst hσ v h.2⟩
  | .FunctionType ts u, h => by
    simp only [dsubst, declared_type, Bool.and_eq_true] at h ⊢
    exact ⟨declared_types_dsubsts hσ ts h.1, declared_type_dsubst hσ u h.2⟩
  | .ADTType s ts, h => by
    simp only [dsubst, declared_type, Bool.and_eq_true] at h ⊢
    refine ⟨?_, declared_types_dsubsts hσ ts h.2⟩
    have h1 := h.1
    split at h1
    · have hsa : ∀ (as : List Id) (bs : List Ty), same_arity as (dsubsts σ bs) = same_arity as bs := by
        intro as
        induction as with
        | nil => intro bs; cases bs <;> simp [same_arity, dsubsts]
        | cons _ as ih => intro bs; cases bs with
          | nil => simp [same_arity, dsubsts]
          | cons _ bs => simp [same_arity, dsubsts, ih bs]
      rw [hsa]; exact h1
    · cases h1
  | .RefinementType _ t _, h => by
    simp only [dsubst, declared_type] at h ⊢
    exact declared_type_dsubst hσ t h
  | .PiType ps u, h => by
    simp only [dsubst, declared_type, Bool.and_eq_true] at h ⊢
    exact ⟨declared_params_psubst hσ ps h.1, declared_type_dsubst hσ u h.2⟩
  | .SigmaType ps u, h => by
    simp only [dsubst, declared_type, Bool.and_eq_true] at h ⊢
    exact ⟨declared_params_psubst hσ ps h.1, declared_type_dsubst hσ u h.2⟩

theorem declared_types_dsubsts {ss : List ADTSort} {σ : Id → Option Ty}
    (hσ : ∀ a u, σ a = some u → declared_type ss u = true) :
    ∀ ts : List Ty, declared_types ss ts = true → declared_types ss (dsubsts σ ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [dsubsts, declared_types, Bool.and_eq_true] at h ⊢
    exact ⟨declared_type_dsubst hσ t h.1, declared_types_dsubsts hσ ts h.2⟩

theorem declared_params_psubst {ss : List ADTSort} {σ : Id → Option Ty}
    (hσ : ∀ a u, σ a = some u → declared_type ss u = true) :
    ∀ ps : List Param, declared_params ss ps = true → declared_params ss (psubst σ ps) = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [psubst, declared_params, Bool.and_eq_true] at h ⊢
    exact ⟨declared_type_dsubst hσ t h.1, declared_params_psubst hσ ps h.2⟩
end

/-! ## `noBag` preserved under type substitution -/

mutual
theorem noBag_dsubst {N : Names} {σ : Id → Option Ty}
    (hσ : ∀ a u, σ a = some u → noBag N u = true) :
    ∀ t : Ty, noBag N t = true → noBag N (dsubst σ t) = true
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => rfl
  | .TypeParameter a, _ => by
    simp only [dsubst]
    cases hu : σ a with
    | none => rfl
    | some u => exact hσ a u hu
  | .TupleType ts, h => by
    simp only [dsubst, noBag] at h ⊢
    exact noBags_dsubsts hσ ts h
  | .SetType t, h => by
    simp only [dsubst, noBag] at h ⊢
    exact noBag_dsubst hσ t h
  | .BagType t, h => by
    simp only [dsubst, noBag] at h ⊢
    exact noBag_dsubst hσ t h
  | .MapType k v, h => by
    simp only [dsubst, noBag, Bool.and_eq_true] at h ⊢
    exact ⟨noBag_dsubst hσ k h.1, noBag_dsubst hσ v h.2⟩
  | .FunctionType ts u, h => by
    simp only [dsubst, noBag, Bool.and_eq_true] at h ⊢
    exact ⟨noBags_dsubsts hσ ts h.1, noBag_dsubst hσ u h.2⟩
  | .ADTType _ ts, h => by
    simp only [dsubst, noBag, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, noBags_dsubsts hσ ts h.2⟩
  | .RefinementType _ t _, h => by
    simp only [dsubst, noBag] at h ⊢
    exact noBag_dsubst hσ t h
  | .PiType ps u, h => by
    simp only [dsubst, noBag, Bool.and_eq_true] at h ⊢
    exact ⟨noBagPs_psubst hσ ps h.1, noBag_dsubst hσ u h.2⟩
  | .SigmaType ps u, h => by
    simp only [dsubst, noBag, Bool.and_eq_true] at h ⊢
    exact ⟨noBagPs_psubst hσ ps h.1, noBag_dsubst hσ u h.2⟩

theorem noBags_dsubsts {N : Names} {σ : Id → Option Ty}
    (hσ : ∀ a u, σ a = some u → noBag N u = true) :
    ∀ ts : List Ty, noBags N ts = true → noBags N (dsubsts σ ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [dsubsts, noBags, Bool.and_eq_true] at h ⊢
    exact ⟨noBag_dsubst hσ t h.1, noBags_dsubsts hσ ts h.2⟩

theorem noBagPs_psubst {N : Names} {σ : Id → Option Ty}
    (hσ : ∀ a u, σ a = some u → noBag N u = true) :
    ∀ ps : List Param, noBagPs N ps = true → noBagPs N (psubst σ ps) = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [psubst, noBagPs, Bool.and_eq_true] at h ⊢
    exact ⟨noBag_dsubst hσ t h.1, noBagPs_psubst hσ ps h.2⟩
end

/-! ## `tidyFree` preserved under type substitution (all types, including `Bag T`, `List T`, `Set T`) -/

mutual
/-- `tidyFree ow` is preserved under any type substitution `σ` whose image types are `tidyFree ow`,
assuming that whenever `t` contains a `BagType A` node, `dsubst σ A` is unrefined and accepted by
`ow` (which holds automatically for any `ow` accepting `A`'s unrefined instances). -/
theorem tidyFree_dsubst {ow : Ty → Bool} {σ : Id → Option Ty}
    (hσ : ∀ a u, σ a = some u → tidyFree ow u = true)
    (hbag : ∀ A : Ty, Inox.Input.tyEq (erase A) A = true → ow A = true →
      Inox.Input.tyEq (erase (dsubst σ A)) (dsubst σ A) = true ∧ ow (dsubst σ A) = true) :
    ∀ t : Ty, tidyFree ow t = true → tidyFree ow (dsubst σ t) = true
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => rfl
  | .TypeParameter a, _ => by
    simp only [dsubst]
    cases hu : σ a with
    | none => rfl
    | some u => exact hσ a u hu
  | .RefinementType _ t _, h => by
    simp only [dsubst, tidyFree] at h ⊢
    exact tidyFree_dsubst hσ hbag t h
  | .FunctionType _ u, h => by
    simp only [dsubst, tidyFree] at h ⊢
    exact tidyFree_dsubst hσ hbag u h
  | .PiType _ u, h => by
    simp only [dsubst, tidyFree] at h ⊢
    exact tidyFree_dsubst hσ hbag u h
  | .TupleType ts, h => by
    simp only [dsubst, tidyFree] at h ⊢
    exact tidyFrees_dsubsts hσ hbag ts h
  | .SigmaType ps u, h => by
    simp only [dsubst, tidyFree, Bool.and_eq_true] at h ⊢
    exact ⟨tidyFreePs_psubst hσ hbag ps h.1, tidyFree_dsubst hσ hbag u h.2⟩
  | .BagType A, h => by
    simp only [dsubst, tidyFree, Bool.and_eq_true] at h ⊢
    exact hbag A h.1 h.2
  | .SetType A, h => by
    simp only [dsubst, tidyFree] at h ⊢
    exact tidyFree_dsubst hσ hbag A h
  | .MapType A B, h => by
    simp only [dsubst, tidyFree, Bool.and_eq_true] at h ⊢
    exact ⟨tidyFree_dsubst hσ hbag A h.1, tidyFree_dsubst hσ hbag B h.2⟩
  | .ADTType _ ts, h => by
    simp only [dsubst, tidyFree] at h ⊢
    exact tidyFrees_dsubsts hσ hbag ts h

theorem tidyFrees_dsubsts {ow : Ty → Bool} {σ : Id → Option Ty}
    (hσ : ∀ a u, σ a = some u → tidyFree ow u = true)
    (hbag : ∀ A : Ty, Inox.Input.tyEq (erase A) A = true → ow A = true →
      Inox.Input.tyEq (erase (dsubst σ A)) (dsubst σ A) = true ∧ ow (dsubst σ A) = true) :
    ∀ ts : List Ty, tidyFrees ow ts = true → tidyFrees ow (dsubsts σ ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [dsubsts, tidyFrees, Bool.and_eq_true] at h ⊢
    exact ⟨tidyFree_dsubst hσ hbag t h.1, tidyFrees_dsubsts hσ hbag ts h.2⟩

theorem tidyFreePs_psubst {ow : Ty → Bool} {σ : Id → Option Ty}
    (hσ : ∀ a u, σ a = some u → tidyFree ow u = true)
    (hbag : ∀ A : Ty, Inox.Input.tyEq (erase A) A = true → ow A = true →
      Inox.Input.tyEq (erase (dsubst σ A)) (dsubst σ A) = true ∧ ow (dsubst σ A) = true) :
    ∀ ps : List Param, tidyFreePs ow ps = true → tidyFreePs ow (psubst σ ps) = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [psubst, tidyFreePs, Bool.and_eq_true] at h ⊢
    exact ⟨tidyFree_dsubst hσ hbag t h.1, tidyFreePs_psubst hσ hbag ps h.2⟩
end

/-- Instantiating a nullary polymorphic bag constant `() → Bag T` at an unrefined element type `u`
accepted by `ow` yields a `tidyFree ow` type. -/
theorem genBagConst_tidyFree {ow : Ty → Bool} {xs : List Id} {tps : List Ty} {a : Id} {u : Ty}
    (hlu : (xs.zip tps).lookup a = some u) (he : erase u = u) (how : ow u = true) :
    tidyFree ow (tyAt (xs.zip tps) (.FunctionType [] (.BagType (.TypeParameter a)))) = true := by
  simp only [tyAt, dsubst, hlu, tidyFree, Bool.and_eq_true, he, how, and_true]
  exact tyBeq_refl u

/-- Instantiating a nullary polymorphic set constant `() → Set T` at any `tidyFree ow` type `u`
yields a `tidyFree ow` type. -/
theorem genSetConst_tidyFree {ow : Ty → Bool} {xs : List Id} {tps : List Ty} {a : Id} {u : Ty}
    (hlu : (xs.zip tps).lookup a = some u) (ht : tidyFree ow u = true) :
    tidyFree ow (tyAt (xs.zip tps) (.FunctionType [] (.SetType (.TypeParameter a)))) = true := by
  simp only [tyAt, dsubst, hlu, tidyFree, ht]

/-- Instantiating a nullary polymorphic ADT constant `() → ADT s [T]` (e.g. `List T!31`) at any
`tidyFree ow` type `u` yields a `tidyFree ow` type. -/
theorem genADTConst_tidyFree {ow : Ty → Bool} {s : Id} {xs : List Id} {tps : List Ty} {a : Id}
    {u : Ty} (hlu : (xs.zip tps).lookup a = some u) (ht : tidyFree ow u = true) :
    tidyFree ow (tyAt (xs.zip tps) (.FunctionType [] (.ADTType s [.TypeParameter a]))) = true := by
  simp only [tyAt, dsubst, dsubsts, hlu, tidyFree, tidyFrees, ht, Bool.and_true]

/-! ## Kind uniqueness on `pastFns` and `exactSet` ("One kind per type of functions") -/

/-- Every type in `pastFns C` has a unique kind, namely `Encoded.kindOf (K_of C) T`. -/
theorem pastFns_kind_uniq {C : Coverage} {T : Ty} {k1 k2 : Kind}
    (h1 : (T, k1) ∈ pastFns C) (h2 : (T, k2) ∈ pastFns C) : k1 = k2 :=
  h1.2.2.2.trans h2.2.2.2.symm

/-- **Every type in `exactSet C R0` has a unique kind**, namely `Encoded.kindOf (K_of C) T`.
This closes the "One kind per type of functions" uniqueness condition across both `exactFns C`
and `pastFns C` (`MergeAdm.exactSet_kind`). -/
theorem exactSet_kind_uniq {C : Coverage} {R0 : InputRead} (hok : C.Ok)
    (hfc : fnsForwardCheck C = true) {T : Ty} {k1 k2 : Kind}
    (h1 : (T, k1) ∈ exactSet C R0) (h2 : (T, k2) ∈ exactSet C R0) : k1 = k2 := by
  have e1 := (exactSet_kind hok hfc h1).2
  have e2 := (exactSet_kind hok hfc h2).2
  exact e1.symm.trans e2

/-! ## Sufficient condition and bridge theorem for `GenPastDecl` -/

/-- All-types declaration condition for polymorphic uninterpreted functions/constants past `top C`:
each instance past `top C` uses declared element types and produces a `tidyFree` type under
`keptAt C.names C.sig.sig`. For `MergeSort2`, every polymorphic constant's type arguments are
declared (`Int`, `T`, etc.) and have no refined bag elements. -/
structure PolyUnintDeclOk (C : Coverage) (R0 : InputRead) : Prop where
  past_declared : ∀ f xs T is, PastInst C R0 f xs T is →
    (∃ i ∈ is, top C ≤ i) → declared_types R0.sorts (is.map (elemsAt C)) = true
  past_tidy : ∀ f xs T is, PastInst C R0 f xs T is →
    (∃ i ∈ is, top C ≤ i) →
    tidyFree (keptAt C.names C.sig.sig) (tyAt (xs.zip (is.map (elemsAt C))) T) = true

/-- **`GenPastDecl` follows directly from `genBelowCheck` and `PolyUnintDeclOk`**. -/
theorem genPastDecl_of_polyUnint {C : Coverage} {F : List (Id × List Ty × Kind)} {R0 Re : InputRead}
    (hgb : genBelowCheck C F R0 Re = true) (hpu : PolyUnintDeclOk C R0) : GenPastDecl C R0 :=
  genPastDecl_of hgb fun f xs T is hp htop =>
    ⟨hpu.past_declared f xs T is hp htop, hpu.past_tidy f xs T is hp htop⟩

/-- **Bridge theorem for consolidation into `BagInput/Sound.lean` / `CheckVars.lean`**:
packages `UnintDeclGen`, `genSigs_of_decl`, `GenPastDecl`, and `exactSet_kind_uniq` for all
polymorphic uninterpreted constants and functions next to bags (`MergeSort2` #0/#1). -/
theorem polyUnint_bridge {C : Coverage} {F : List (Id × List Ty × Kind)} {R0 Re : InputRead}
    (hok : C.Ok) (hfc : fnsForwardCheck C = true)
    (hat : unintsAtCheck C R0 = true) (h : unintDeclCheckP C R0 = true)
    (hid : InterpsDeclared R0)
    (hW : ∀ a, lookup_sort R0.sorts C.names.wbag ≠ .Ok a)
    (hel : elemsOk C.plain = true) (hpo : polyOk C = true)
    (hgb : genBelowCheck C F R0 Re = true) (hpu : PolyUnintDeclOk C R0) :
    UnintDeclGen C R0 ∧
      GenPastDecl C R0 ∧
      (∀ {T : Ty} {k1 k2 : Kind}, (T, k1) ∈ exactSet C R0 → (T, k2) ∈ exactSet C R0 → k1 = k2) ∧
      (∀ {f : Id} {xs : List Id} {us ts : List Ty} {u : Ty},
        unintTParams C f = some xs → us.length = xs.length →
        InstDecl R0.program (.Interp f us ts u) →
        declared_types (program_sorts R0.program) us = true →
        (f, encTys C.names (erase_all us), encTys C.names (erase_all ts), encTy C.names (erase u)) ∈
          genSigs C R0) := by
  obtain ⟨hUD, hGS⟩ := unintDecl_ofP_bridge hat h hid hW hel hpo
  exact ⟨hUD, genPastDecl_of_polyUnint hgb hpu, exactSet_kind_uniq hok hfc, hGS⟩

end Inox.BagInput
