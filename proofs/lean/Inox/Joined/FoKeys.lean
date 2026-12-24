/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LamTR
public import Inox.Joined.KeyCheck
import all Inox.Semantics

@[expose] public section

/-!
# Maps whose normal forms the semantics compares

`foKeys` (`Inox/Joined/KeyCheck.lean`) checks that the maps of a type have keys of a type that the
program counts as infinite (`countless`, `keysInf`), so that the normal forms decide their equality
(`value_eq_canonD`). Here: its erasure at first-order types, the fields of constructors, and the
parts of a type, for proofs by induction on first-order types.
-/

namespace Inox.Joined

open Inox.Semantics

/-- `foKeys` of a type of the program `P`. -/
abbrev FoKeys (P : Program) (T : Ty) : Prop := foKeys (pCs P) (pSs P) T = true

section KeyC
variable {L : List (Id × Bool)}

mutual
/-- The erasure of a first-order `keyCTy` type is `keyCTy`. -/
theorem keyCTy_erase {ss : List ADTSort} {E : List Id} {tp : Bool} :
    ∀ {T : Ty}, foTy ss E T = true → keyCTy L tp T = true → keyCTy L tp (erase T) = true
  | .TupleType Ts, hf, h => by
    simp only [foTy] at hf; simp only [keyCTy, erase] at h ⊢; exact keyCTys_erase hf h
  | .SetType T, hf, h => by
    simp only [foTy] at hf; simp only [keyCTy, erase] at h ⊢; exact keyCTy_erase hf h
  | .MapType K W, hf, h => by
    simp only [foTy, Bool.and_eq_true] at hf
    simp only [keyCTy, erase, Bool.and_eq_true] at h ⊢
    refine ⟨⟨?_, keyCTy_erase hf.1 h.1.2⟩, keyCTy_erase hf.2 h.2⟩
    exact keyCnt_erase hf.1 h.1.1
  | .ADTType s tps, hf, h => by
    simp only [foTy, Bool.and_eq_true] at hf
    simp only [keyCTy, erase, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h ⊢
    refine ⟨keyCTys_erase hf.2 h.1, h.2.imp id fun h' => ⟨h'.1, fun T hT => ?_⟩⟩
    obtain ⟨U, hU, rfl⟩ := Inox.QEquiv.mem_erase_all hT
    exact keyCnt_erase (foTys_all.mp hf.2 U hU) (h'.2 U hU)
  | .RefinementType _ T _, hf, h => by
    simp only [foTy] at hf; simp only [keyCTy] at h; simp only [erase]; exact keyCTy_erase hf h
  | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _ | .RealType, _, _
  | .StringType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _ | .RoundingModeType, _, _
  | .TypeParameter _, _, _ => by simp only [erase]; rfl
  | .BagType _, hf, _ | .FunctionType _ _, hf, _ | .PropType, hf, _ | .PiType _ _, hf, _
  | .SigmaType _ _, hf, _ => by simp [foTy] at hf
theorem keyCTys_erase {ss : List ADTSort} {E : List Id} {tp : Bool} :
    ∀ {Ts : List Ty}, foTys ss E Ts = true → keyCTys L tp Ts = true →
      keyCTys L tp (erase_all Ts) = true
  | [], _, _ => rfl
  | T :: Ts, hf, h => by
    simp only [foTys, Bool.and_eq_true] at hf
    simp only [keyCTys, Bool.and_eq_true] at h
    simp only [erase_all, keyCTys, Bool.and_eq_true]
    exact ⟨keyCTy_erase hf.1 h.1, keyCTys_erase hf.2 h.2⟩
/-- The erasure of a first-order `keyCnt` type is `keyCnt`. -/
theorem keyCnt_erase {ss : List ADTSort} {E : List Id} {tp : Bool} :
    ∀ {T : Ty}, foTy ss E T = true → keyCnt tp T = true → keyCnt tp (erase T) = true
  | .TupleType Ts, hf, h => by
    simp only [foTy] at hf; simp only [keyCnt, erase] at h ⊢; exact keyCnts_erase hf h
  | .SetType T, hf, h => by
    simp only [foTy] at hf; simp only [keyCnt, erase] at h ⊢; exact keyCnt_erase hf h
  | .MapType K W, hf, h => by
    simp only [foTy, Bool.and_eq_true] at hf
    simp only [keyCnt, erase, Bool.or_eq_true] at h ⊢
    exact h.imp (keyCnt_erase hf.1) (keyCnt_erase hf.2)
  | .RefinementType _ T _, hf, h => by
    simp only [foTy] at hf; simp only [keyCnt] at h; simp only [erase]; exact keyCnt_erase hf h
  | .IntegerType, _, _ | .RealType, _, _ | .StringType, _, _ => by simp only [erase, keyCnt]
  | .TypeParameter _, _, h => by simp only [keyCnt] at h; simp only [erase, keyCnt, h]
  | .BooleanType, _, h | .UnitType, _, h | .CharType, _, h | .BVType _ _, _, h | .FPType _ _, _, h
  | .RoundingModeType, _, h | .ADTType _ _, _, h => by simp [keyCnt] at h
  | .BagType _, hf, _ | .FunctionType _ _, hf, _ | .PropType, hf, _ | .PiType _ _, hf, _
  | .SigmaType _ _, hf, _ => by simp [foTy] at hf
theorem keyCnts_erase {ss : List ADTSort} {E : List Id} {tp : Bool} :
    ∀ {Ts : List Ty}, foTys ss E Ts = true → keyCnts tp Ts = true → keyCnts tp (erase_all Ts) = true
  | [], _, h => h
  | T :: Ts, hf, h => by
    simp only [foTys, Bool.and_eq_true] at hf
    simp only [keyCnts, Bool.or_eq_true] at h
    simp only [erase_all, keyCnts, Bool.or_eq_true]
    exact h.imp (keyCnt_erase hf.1) (keyCnts_erase hf.2)
end

end KeyC


/-- The fields of a constructor of a first-order data type of a `keyCTy` type are of `keyCTy`
types. -/
theorem ctorTys_keyC {cs : List Constructor} {ss : List ADTSort} {s : Id} {tps : List Ty} {c : Id}
    {Fs : List Ty} (hF : ctorTys cs ss s tps c = some Fs)
    (hT : foTy ss (foSorts cs ss) (.ADTType s tps) = true)
    (hK : keyCTy (keySorts cs ss) true (.ADTType s tps) = true) :
    keyCTys (keySorts cs ss) true (erase_all Fs) = true := by
  have hfo := ctorTys_foTys hF hT
  simp only [foTy, Bool.and_eq_true, decide_eq_true_eq] at hT
  obtain ⟨⟨-, hs⟩, ht⟩ := hT
  have hf := foSorts_fields cs ss s hs
  simp only [keyCTy, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem,
    List.all_eq_true] at hK
  obtain ⟨hKt, hKs⟩ := hK
  -- the sort is one of `keySorts` at all type arguments, or where they are `countless`
  obtain ⟨b, hb, hbc⟩ : ∃ b, (s, b) ∈ keySorts cs ss ∧ (b = true → ∀ T ∈ tps, countless T = true) := by
    rcases hKs with h | h
    · exact ⟨false, h, fun h => by cases h⟩
    · exact ⟨true, h.1, fun _ T hT => by rw [← keyCnt_true]; exact h.2 T hT⟩
  have hk := keySorts_fields cs ss _ hb
  match hc : lookup_ctor cs c, hsr : lookup_sort ss s with
  | .Ok (.Constructor c' s' fl), .Ok (.Sort nm tparams inv eqf) =>
    simp only [ctorTys, hc, hsr] at hF
    split at hF
    · rename_i hss
      cases hF
      simp only [Bool.and_eq_true, beq_iff_eq] at hss
      replace hss := hss.1
      have hm := lookup_ctor_mem' hc
      have h1 := List.all_eq_true.mp hf _ hm
      have h2 := List.all_eq_true.mp hk _ hm
      simp only [hss, bne_self_eq_false, Bool.false_or] at h1 h2
      refine keyCTys_erase (ss := ss) (E := foSorts cs ss) (foTys_all.mpr fun T hT' => ?_) (keyCTys_all.mpr fun T hT' => ?_)
      · obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hT'
        exact foTy_tsubst (fun x u h => lookup_zip_foTy ht h) _
          (foTy_erase (List.all_eq_true.mp h1 U hU))
      · obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hT'
        refine keyCTy_tsubst (tp := b) (fun x u hx => ⟨keyCTys_all.mp hKt u (lookup_zip_ty_mem hx),
          fun hb' => hbc hb' u (lookup_zip_ty_mem hx)⟩) _ ?_
        exact keyCTy_erase (List.all_eq_true.mp h1 U hU) (List.all_eq_true.mp h2 U hU)
    · cases hF
  | .Ok (.Constructor ..), .Stuck | .Ok (.Constructor ..), .OutOfFuel
  | .Stuck, _ | .OutOfFuel, _ => simp [ctorTys, hc, hsr] at hF

/-! The check at the parts of a type, for proofs by induction on first-order types. -/
section Parts
variable {P : Program}

/-- The fields of a constructor of a first-order datatype of `FoKeys` are of `FoKeys` types. -/
theorem FoKeys.ctorTys {s : Id} {tps : List Ty} {c : Id} {Fs : List Ty}
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs)
    (hT : foTy (pSs P) (foSorts (pCs P) (pSs P)) (.ADTType s tps) = true)
    (h : FoKeys P (.ADTType s tps)) : ∀ F ∈ erase_all Fs, FoKeys P F :=
  keyCTys_all.mp (ctorTys_keyC hF hT h)

theorem FoKeys.tuple {Ts : List Ty} (h : FoKeys P (.TupleType Ts)) : ∀ T ∈ Ts, FoKeys P T :=
  keyCTys_all.mp (by simpa only [FoKeys, foKeys, keyCTy] using h)

theorem FoKeys.tuple_cons {T : Ty} {Ts : List Ty} (h : FoKeys P (.TupleType (T :: Ts))) :
    FoKeys P T ∧ FoKeys P (.TupleType Ts) := by
  simp only [FoKeys, foKeys, keyCTy, keyCTys, Bool.and_eq_true] at h ⊢; exact h

theorem FoKeys.set {T : Ty} (h : FoKeys P (.SetType T)) : FoKeys P T := by
  simpa only [FoKeys, foKeys, keyCTy] using h

theorem FoKeys.refine {x : Id} {T : Ty} {p : Expr} (h : FoKeys P (.RefinementType x T p)) :
    FoKeys P T := by
  simpa only [FoKeys, foKeys, keyCTy] using h

theorem FoKeys.countless {K V : Ty} (h : FoKeys P (.MapType K V)) : countless K = true := by
  simp only [FoKeys, foKeys, keyCTy, Bool.and_eq_true] at h
  rw [← keyCnt_true]; exact h.1.1

theorem FoKeys.mapK {K V : Ty} (h : FoKeys P (.MapType K V)) : FoKeys P K := by
  simp only [FoKeys, foKeys, keyCTy, Bool.and_eq_true] at h; exact h.1.2

theorem FoKeys.mapV {K V : Ty} (h : FoKeys P (.MapType K V)) : FoKeys P V := by
  simp only [FoKeys, foKeys, keyCTy, Bool.and_eq_true] at h; exact h.2

end Parts

end Inox.Joined
