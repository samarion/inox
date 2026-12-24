/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LamTR
public import Inox.Joined.KeyCheck
import all Inox.Semantics

@[expose] public section

/-!
# Maps whose normal forms the semantics compares

The semantics compares two maps whose key type is finite key by key, whatever their defaults
(`keys_cover`), so their normal forms (`canonD`), which keep the defaults, don't decide their
equality. `foKeys` checks that the maps of a type, and of the fields of the constructors of the
program, have keys of a type that the program counts as infinite (`countless`, `keysInf`), so that
the normal forms decide their equality (`value_eq_canonD`).

The fields of constructors are instantiated at the type arguments of their datatypes, so a key type
of a field must not depend on the type parameters (`keysFixed`).
-/

namespace Inox.Joined

open Inox.Semantics

/-- `foKeys` of a type of the program `P`. -/
abbrev FoKeys (P : Program) (T : Ty) : Prop := foKeys (pCs P) (pSs P) T = true

section Erase
variable {ss : List ADTSort} {E : List Id}

mutual
/-- The erasure of a first-order type of `keysTop` is of `keysTop`. -/
theorem keysTop_erase : ∀ {T : Ty}, foTy ss E T = true → keysTop T = true →
    keysTop (erase T) = true
  | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _
  | .RealType, _, _ | .StringType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _
  | .RoundingModeType, _, _ | .TypeParameter _, _, _ => by simp [erase, keysTop]
  | .TupleType Ts, hf, h => by
    simp only [foTy] at hf; simp only [keysTop] at h; simp only [erase, keysTop]
    exact keysTops_erase hf h
  | .SetType T, hf, h => by
    simp only [foTy] at hf; simp only [keysTop] at h; simp only [erase, keysTop]
    exact keysTop_erase hf h
  | .MapType K W, hf, h => by
    simp only [foTy, Bool.and_eq_true] at hf
    simp only [keysTop, Bool.and_eq_true] at h
    simp only [erase, keysTop, Bool.and_eq_true]
    exact ⟨⟨countless_erase h.1.1, keysTop_erase hf.1 h.1.2⟩, keysTop_erase hf.2 h.2⟩
  | .ADTType _ tps, hf, h => by
    simp only [foTy, Bool.and_eq_true] at hf; simp only [keysTop] at h; simp only [erase, keysTop]
    exact keysTops_erase hf.2 h
  | .RefinementType _ T _, hf, h => by
    simp only [foTy] at hf; simp only [keysTop] at h; simp only [erase]
    exact keysTop_erase hf h
  | .BagType _, hf, _ | .FunctionType _ _, hf, _ | .PropType, hf, _ | .PiType _ _, hf, _
  | .SigmaType _ _, hf, _ => by simp [foTy] at hf

theorem keysTops_erase : ∀ {Ts : List Ty}, foTys ss E Ts = true → keysTops Ts = true →
    keysTops (erase_all Ts) = true
  | [], _, _ => rfl
  | T :: Ts, hf, h => by
    simp only [foTys, Bool.and_eq_true] at hf
    simp only [keysTops, Bool.and_eq_true] at h
    simp only [erase_all, keysTops, Bool.and_eq_true]
    exact ⟨keysTop_erase hf.1 h.1, keysTops_erase hf.2 h.2⟩
end

end Erase

/-- The fields of a constructor of a first-order data type of `keysTop`, in a program of
`ctorKeysOk`, are of `keysTop` types. -/
theorem ctorTys_keysTops {cs : List Constructor} {ss : List ADTSort} {s : Id} {tps : List Ty}
    {c : Id} {Fs : List Ty} (hF : ctorTys cs ss s tps c = some Fs)
    (hT : foTy ss (foSorts cs ss) (.ADTType s tps) = true) (hk : keysTop (.ADTType s tps) = true)
    (hc : ctorKeysOk cs = true) : keysTops (erase_all Fs) = true := by
  simp only [keysTop] at hk
  simp only [foTy, Bool.and_eq_true, decide_eq_true_eq] at hT
  obtain ⟨⟨-, hs⟩, ht⟩ := hT
  have hf := foSorts_fields cs ss s hs
  match hkc : lookup_ctor cs c, hsr : lookup_sort ss s with
  | .Ok (.Constructor c' s' fl), .Ok (.Sort nm tparams inv eqf) =>
    simp only [ctorTys, hkc, hsr] at hF
    split at hF
    · rename_i hss
      cases hF
      simp only [Bool.and_eq_true, beq_iff_eq] at hss
      replace hss := hss.1
      have hm := lookup_ctor_mem' hkc
      have hfs := List.all_eq_true.mp hf _ hm
      simp only [hss, bne_self_eq_false, Bool.false_or] at hfs
      have hks := List.all_eq_true.mp (List.all_eq_true.mp hc _ hm)
      simp only at hks
      refine keysTops_erase (ss := ss) (E := foSorts cs ss) (foTys_all.mpr fun T hT' => ?_) (keysTops_iff.mpr fun T hT' => ?_)
      · obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hT'
        exact foTy_tsubst (fun x u h => lookup_zip_foTy ht h) _
          (foTy_erase (List.all_eq_true.mp hfs U hU))
      · obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hT'
        exact keysTop_tsubst (fun x u h => lookup_zip_keysTop hk h) _ (hks U hU)
    · cases hF
  | .Ok (.Constructor ..), .Stuck | .Ok (.Constructor ..), .OutOfFuel
  | .Stuck, _ | .OutOfFuel, _ => simp [ctorTys, hkc, hsr] at hF

/-! The check at the parts of a type, for proofs by induction on first-order types. -/
section Parts
variable {P : Program}

theorem FoKeys.top {T : Ty} (h : FoKeys P T) : keysTop T = true := by
  simp only [FoKeys, foKeys, Bool.and_eq_true] at h; exact h.1

theorem FoKeys.cases {T : Ty} (h : FoKeys P T) : adtFree T = true ∨ ctorKeysOk (pCs P) = true := by
  simp only [FoKeys, foKeys, Bool.and_eq_true, Bool.or_eq_true] at h; exact h.2

theorem FoKeys.of' {T : Ty} (hk : keysTop T = true)
    (hc : adtFree T = true ∨ ctorKeysOk (pCs P) = true) : FoKeys P T := by
  simp only [FoKeys, foKeys, hk, Bool.true_and, Bool.or_eq_true]; exact hc

theorem FoKeys.of {T : Ty} (hk : keysTop T = true) (hc : ctorKeysOk (pCs P) = true) :
    FoKeys P T :=
  .of' hk (.inr hc)

/-- A type that reaches no datatype needs no check of the constructors. -/
theorem FoKeys.of_adtFree {T : Ty} (hk : keysTop T = true) (ha : adtFree T = true) :
    FoKeys P T :=
  .of' hk (.inl ha)

/-- A data type of `FoKeys` checks the constructors. -/
theorem FoKeys.ctors {s : Id} {tps : List Ty} (h : FoKeys P (.ADTType s tps)) :
    ctorKeysOk (pCs P) = true :=
  h.cases.resolve_left (by simp [adtFree])

theorem FoKeys.tuple {Ts : List Ty} (h : FoKeys P (.TupleType Ts)) : ∀ T ∈ Ts, FoKeys P T :=
  fun _ hT => .of' (keysTops_iff.mp (by simpa only [keysTop] using h.top) _ hT)
    (h.cases.imp_left fun ha => adtFrees_iff.mp (by simpa only [adtFree] using ha) _ hT)

theorem FoKeys.tuple_cons {T : Ty} {Ts : List Ty} (h : FoKeys P (.TupleType (T :: Ts))) :
    FoKeys P T ∧ FoKeys P (.TupleType Ts) := by
  have hk := h.top
  simp only [keysTop, keysTops, Bool.and_eq_true] at hk
  have hc := h.cases
  simp only [adtFree, adtFrees, Bool.and_eq_true] at hc
  exact ⟨.of' hk.1 (hc.imp_left And.left),
    .of' (by simpa only [keysTop] using hk.2) (hc.imp_left fun h => by simpa only [adtFree] using h.2)⟩

theorem FoKeys.set {T : Ty} (h : FoKeys P (.SetType T)) : FoKeys P T :=
  .of' (by simpa only [keysTop] using h.top) (by simpa only [adtFree] using h.cases)

theorem FoKeys.refine {x : Id} {T : Ty} {p : Expr} (h : FoKeys P (.RefinementType x T p)) :
    FoKeys P T :=
  .of' (by simpa only [keysTop] using h.top) (by simpa only [adtFree] using h.cases)

theorem FoKeys.countless {K V : Ty} (h : FoKeys P (.MapType K V)) : countless K = true := by
  have hk := h.top
  simp only [keysTop, Bool.and_eq_true] at hk
  exact hk.1.1

theorem FoKeys.mapK {K V : Ty} (h : FoKeys P (.MapType K V)) : FoKeys P K := by
  have hk := h.top
  simp only [keysTop, Bool.and_eq_true] at hk
  have hc := h.cases
  simp only [adtFree, Bool.and_eq_true] at hc
  exact .of' hk.1.2 (hc.imp_left And.left)

theorem FoKeys.mapV {K V : Ty} (h : FoKeys P (.MapType K V)) : FoKeys P V := by
  have hk := h.top
  simp only [keysTop, Bool.and_eq_true] at hk
  have hc := h.cases
  simp only [adtFree, Bool.and_eq_true] at hc
  exact .of' hk.2 (hc.imp_left And.right)

/-- The fields of a constructor of a first-order datatype of `FoKeys` are of `FoKeys` types. -/
theorem FoKeys.ctorTys {s : Id} {tps : List Ty} {c : Id} {Fs : List Ty}
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs)
    (hT : foTy (pSs P) (foSorts (pCs P) (pSs P)) (.ADTType s tps) = true)
    (h : FoKeys P (.ADTType s tps)) : ∀ F ∈ erase_all Fs, FoKeys P F :=
  fun _ hF' => .of (keysTops_iff.mp (ctorTys_keysTops hF hT h.top h.ctors) _ hF') h.ctors

end Parts

end Inox.Joined
