/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.ArgLow
import Inox.Joined.TypedOfTy

/-!
# The kinds of the values of a type and of its erasure

The link types function values without the refinements and the dependencies of their parameters
(`plainTy`). The values of a type `T` of `argL` and those of `erase T` are of the same kind
(`argL_erase`), and an argument of the erasure of the type of a parameter is one of the parameter
(`argOf_of_erase`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge
open Inox.Simplified (OfTy)
open Inox.Lowered (LK tysEqB)

set_option linter.unusedSectionVars false
variable [FunTyping] {τ : List (Id × Id)} {ds : Insts}

mutual
/-- The kind of the elements of a set is that of those of the erasure of their type. -/
theorem ekOf_erase : ∀ {T : Ty} {k : LK}, ekOf τ ds T = some k → ekOf τ ds (erase T) = some k
  | .RefinementType _ T _, k, h => by
    simp only [ekOf] at h; simp only [erase]; exact ekOf_erase h
  | .TupleType Ts, k, h => by
    simp only [ekOf, Option.map_eq_some_iff] at h
    obtain ⟨ks, h, rfl⟩ := h
    simp only [erase, ekOf, ekOfs_erase h, Option.map_some]
  | .SetType A, k, h => by
    simp only [ekOf, Option.map_eq_some_iff] at h
    obtain ⟨ka, h, rfl⟩ := h
    simp only [erase, ekOf, ekOf_erase h, Option.map_some, erase_erase]
  | .MapType A B, k, h => by
    simp only [ekOf] at h
    split at h
    · next ka kb ha hb =>
      cases h
      simp only [erase, ekOf, ekOf_erase ha, ekOf_erase hb, erase_erase]
    · cases h
  | .ADTType s [], k, h => by simpa only [erase, erase_all] using h
  | .ADTType s (_ :: _), k, h => by simp [ekOf] at h
  | .IntegerType, _, h | .BooleanType, _, h | .RealType, _, h | .StringType, _, h
  | .CharType, _, h | .UnitType, _, h | .RoundingModeType, _, h | .BVType _ _, _, h
  | .FPType _ _, _, h | .TypeParameter _, _, h => by simpa only [erase] using h
  | .BagType _, _, h | .FunctionType _ _, _, h | .PiType _ _, _, h | .SigmaType _ _, _, h
  | .PropType, _, h => by simp [ekOf] at h
/-- `ekOf_erase` of each type. -/
theorem ekOfs_erase : ∀ {Ts : List Ty} {ks : List LK},
    ekOfs τ ds Ts = some ks → ekOfs τ ds (erase_all Ts) = some ks
  | [], _, h => by simpa only [erase_all] using h
  | T :: Ts, ks, h => by
    simp only [ekOfs] at h
    split at h
    · next k ks' hk hks =>
      cases h
      simp only [erase_all, ekOfs, ekOf_erase hk, ekOfs_erase hks]
    · cases h
end

theorem valKs_append (Ts Us : List Ty) :
    valKs τ ds (append_types Ts Us) = valKs τ ds Ts ++ valKs τ ds Us := by
  induction Ts with
  | nil => rfl
  | cons T Ts ih => simp only [append_types, valKs, ih, List.cons_append]

theorem argLs_append_types {S : List Id} {A : Insts} {fo : Ty → Bool} (Ts Us : List Ty) :
    argLs S A τ ds fo (append_types Ts Us) = (argLs S A τ ds fo Ts && argLs S A τ ds fo Us) := by
  induction Ts with
  | nil => simp [append_types, argLs]
  | cons T Ts ih => simp only [append_types, argLs, ih, Bool.and_assoc]

section
variable {S : List Id} {A : Insts} {fo : Ty → Bool} (hA : ∀ s, erase_all (A.targs s) = A.targs s)
  (hfo : ∀ T, fo (erase T) = fo T)
include hA hfo

mutual
/-- The erasure of a type of `argL` is one, of values of the same kind. -/
theorem argL_erase : ∀ {T : Ty}, argL S A τ ds fo T = true →
    argL S A τ ds fo (erase T) = true ∧ valK τ ds (erase T) = valK τ ds T
  | .RefinementType _ T _, h => by
    simp only [argL] at h; simp only [erase, valK]; exact argL_erase h
  | .TupleType Ts, h => by
    simp only [argL] at h
    obtain ⟨h1, h2⟩ := argLs_erase h
    exact ⟨by simpa only [erase, argL] using h1, by simp only [erase, valK, h2]⟩
  | .SigmaType ps U, h => by
    simp only [argL, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := argLps_erase h.1
    obtain ⟨h3, h4⟩ := argL_erase h.2
    exact ⟨by simp only [erase, argL, argLs_append_types, argLs, h1, h3, Bool.and_true],
      by simp only [erase, valK, valKs_append, valKs, h2, h4]⟩
  | .ADTType s Us, h => by
    simp only [argL, Bool.and_eq_true] at h
    have he : erase_all Us = Us := by rw [Inox.Lowered.tysEqB_eq h.2, hA]
    exact ⟨by simp only [erase, argL, he, h.1, h.2, Bool.and_self], by simp only [erase, he]⟩
  | .SetType E, h => by
    simp only [argL, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h1
    refine ⟨?_, ?_⟩
    · simp only [erase, argL, ekOf_erase hk, Option.isSome_some, Bool.true_and, Bool.and_eq_true]
      exact ⟨by rw [← hfo] at h2; simpa only [erase] using h2, (argL_erase h3).1⟩
    · simp only [erase, valK, ekOf, hk, ekOf_erase hk, erase_erase]
  | .MapType E F, h => by
    simp only [argL, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨h1, h1'⟩, h2⟩, h3⟩, h4⟩ := h
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h1
    obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.mp h1'
    refine ⟨?_, ?_⟩
    · simp only [erase, argL, ekOf_erase hk, ekOf_erase hk', Option.isSome_some, Bool.true_and,
        Bool.and_eq_true]
      exact ⟨⟨by rw [← hfo] at h2; simpa only [erase] using h2, (argL_erase h3).1⟩,
        (argL_erase h4).1⟩
    · simp only [erase, valK, ekOf, hk, hk', ekOf_erase hk, ekOf_erase hk', erase_erase]
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .RoundingModeType, h | .BVType _ _, h | .FPType _ _, h
  | .TypeParameter _, h => ⟨by simpa only [erase] using h, rfl⟩
  | .BagType _, h | .FunctionType _ _, h | .PiType _ _, h | .PropType, h => by
    simp [argL] at h
/-- `argL_erase` of each type. -/
theorem argLs_erase : ∀ {Ts : List Ty}, argLs S A τ ds fo Ts = true →
    argLs S A τ ds fo (erase_all Ts) = true ∧ valKs τ ds (erase_all Ts) = valKs τ ds Ts
  | [], _ => ⟨by simp only [erase_all, argLs], rfl⟩
  | T :: Ts, h => by
    simp only [argLs, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := argL_erase h.1
    obtain ⟨h3, h4⟩ := argLs_erase h.2
    exact ⟨by simp only [erase_all, argLs, h1, h3, Bool.and_self],
      by simp only [erase_all, valKs, h2, h4]⟩
/-- `argL_erase` of the type of each parameter. -/
theorem argLps_erase : ∀ {ps : List Param}, argLps S A τ ds fo ps = true →
    argLs S A τ ds fo (erase_params ps) = true ∧ valKs τ ds (erase_params ps) = valKps τ ds ps
  | [], _ => ⟨by simp only [erase_params, argLs], rfl⟩
  | .Param _ T :: ps, h => by
    simp only [argLps, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := argL_erase h.1
    obtain ⟨h3, h4⟩ := argLps_erase h.2
    exact ⟨by simp only [erase_params, argLs, h1, h3, Bool.and_self],
      by simp only [erase_params, valKs, valKps, h2, h4]⟩
end
end

theorem erase_all_eq_map : ∀ Ts : List Ty, erase_all Ts = Ts.map erase
  | [] => rfl
  | T :: Ts => by simp only [erase_all, List.map_cons, erase_all_eq_map Ts]

/-- The type arguments of the instance of a sort that the link matches have no refinements. -/
theorem erase_instTargs (L : Link) (R : InputRead) (s : Id) :
    erase_all (L.instTargs R s) = L.instTargs R s := by
  unfold Link.instTargs
  split
  · split
    · rfl
    · exact erase_all_erase_all _
  · rfl

/-- `InputRead.fo` doesn't read the refinements of a type. -/
theorem fo_erase (R : InputRead) (T : Ty) : R.fo (erase T) = R.fo T := by
  simp only [InputRead.fo, erase_erase]

/-- An argument of the erasure of the type of a parameter is one of the parameter. -/
theorem argOf_of_erase {O : Oracle} {R : InputRead} {x : Value} {T : Ty}
    (h : ArgOf O R x (erase T)) : ArgOf O R x T := by
  have h2 : TCV O R.program (erase T) x := by simpa only [erase_erase] using h.2
  exact ⟨ofTy_of_tcv h2, h2⟩

/-- `argOf_of_erase` of each argument. -/
theorem argOfs_of_erase {O : Oracle} {R : InputRead} :
    ∀ {xs : List Value} {Ts : List Ty},
      List.Forall₂ (ArgOf O R) xs (erase_all Ts) → List.Forall₂ (ArgOf O R) xs Ts
  | [], [], _ => .nil
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | _ :: _, _ :: _, .cons h hs => .cons (argOf_of_erase h) (argOfs_of_erase hs)

end Inox.Joined
