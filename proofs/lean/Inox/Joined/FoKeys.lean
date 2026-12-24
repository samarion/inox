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



/-- The fields of a constructor of a data type of a `keyCTy` type are of `keyCTy`
types. -/
theorem ctorTys_keyC {cs : List Constructor} {ss : List ADTSort} {s : Id} {tps : List Ty} {c : Id}
    {Fs : List Ty} (hF : ctorTys cs ss s tps c = some Fs)
    (hK : keyCTy (keySorts cs ss) true (.ADTType s tps) = true) :
    keyCTys (keySorts cs ss) true (erase_all Fs) = true := by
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
      have h2 := List.all_eq_true.mp hk _ hm
      simp only [hss, bne_self_eq_false, Bool.false_or] at h2
      refine keyCTys_erase (keyCTys_all.mpr fun T hT' => ?_)
      obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hT'
      refine keyCTy_tsubst (tp := b) (fun x u hx => ⟨keyCTys_all.mp hKt u (lookup_zip_ty_mem hx),
        fun hb' => hbc hb' u (lookup_zip_ty_mem hx)⟩) _ ?_
      exact keyCTy_erase (List.all_eq_true.mp h2 U hU)
    · cases hF
  | .Ok (.Constructor ..), .Stuck | .Ok (.Constructor ..), .OutOfFuel
  | .Stuck, _ | .OutOfFuel, _ => simp [ctorTys, hc, hsr] at hF

/-! The check at the parts of a type, for proofs by induction on first-order types. -/
section Parts
variable {P : Program}

/-- The fields of a constructor of a datatype of `FoKeys` are of `FoKeys` types. -/
theorem FoKeys.ctorTys {s : Id} {tps : List Ty} {c : Id} {Fs : List Ty}
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs)
    (h : FoKeys P (.ADTType s tps)) : ∀ F ∈ erase_all Fs, FoKeys P F :=
  keyCTys_all.mp (ctorTys_keyC hF h)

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

/-- The type of the keys of a map of `FoKeys` counts as infinite in the program, at its stored
type too. -/
theorem FoKeys.keysInf {K V k : Ty} {ks : List Value} (h : FoKeys P (.MapType K V))
    (hs : storedOk K k ks = true) : keysInf P k = true := by
  have hkK : erase k = erase K := by
    simp only [storedOk, Bool.and_eq_true, decide_eq_true_eq] at hs; exact hs.1
  rw [keysInf_erase hkK]; exact keysInf_countless h.countless

/-- The keys of a map of `FoKeys` are those of a map of `FoKeys` to values without maps, as the
relations of keys of maps whose values need not have normal forms ask (`TRi.mapS`, `clsK`). -/
theorem FoKeys.key {K V : Ty} (h : FoKeys P (.MapType K V)) : FoKeys P (.MapType K .UnitType) := by
  simp only [FoKeys, foKeys, keyCTy, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, trivial⟩

/-- A type that holds no map and no datatype is of `FoKeys`. -/
theorem FoKeys.prim {T : Ty} (h : match T with
    | .TupleType _ | .SetType _ | .MapType _ _ | .ADTType _ _ | .RefinementType _ _ _
    | .SigmaType _ _ => False
    | _ => True) : FoKeys P T := by
  cases T <;> simp_all [FoKeys, foKeys, keyCTy]

end Parts

end Inox.Joined
