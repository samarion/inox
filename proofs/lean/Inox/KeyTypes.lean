/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.ValueEq
public import Inox.KeyTy
public import Inox.KeyCount
public import Inox.Countless
import all Inox.Semantics

@[expose] public section

/-!
# The types of the keys of maps that the checks accept

The checks accept the maps whose keys are of the type that their kind decides (`keyTyOf`: the
integers, the Booleans and the primitive types but the floating-point numbers), or, where the kind
decides none, of a type that every program counts as infinite (`keyInfTy`): `keyTyOk`. A signature
whose types of keys are these (`Sig.keyTy`, `KeysOk`) meets what the base asks of them:

* `keyTyOk` holds at the types that environments make of the types (`keyTyOk_at`, so `KeyAt`);
* it holds of the flat types of the keys of pure maps at their kind (`keyTyOk_pure`, so `KeyPure`);
* the key types of a kind are counted alike: those of `keyTyOf` are one type, and the others are counted
  as infinite. The integers, the reals and the strings are infinite, and the others of `keyTyOf` have
  `KeyCount.keyCard` values, which bounds the values of their kind, all of their type
  (`keyTyOk_maps`, so `KeyMaps`).
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Bags Inox.Typing

/-- The types of the keys of the signature are those of `keyTyOk`. -/
def KeysOk (S : Sig) : Prop := ∀ Te k t, S.keyTy Te k t ↔ keyTyOk k t = true

theorem isBaseTy_eq {u t : Ty} (h : isBaseTy u t = true) : t = u := by
  unfold isBaseTy at h
  split at h <;> first | rfl | cases h |
    (simp only [Bool.and_eq_true, beq_iff_eq] at h; obtain ⟨rfl, rfl⟩ := h; rfl)

theorem isBaseTy_self {k : Kind} {u : Ty} (h : keyTyOf k = some u) : isBaseTy u u = true := by
  unfold keyTyOf at h
  split at h <;> cases h <;> simp [isBaseTy]

mutual
theorem keyInfTy_countless : ∀ {t : Ty}, keyInfTy t = true → countless t = true
  | .IntegerType, _ | .RealType, _ | .StringType, _ => rfl
  | .RefinementType _ t _, h => by simp only [keyInfTy, countless] at h ⊢; exact keyInfTy_countless h
  | .TupleType ts, h => by simp only [keyInfTy, countless] at h ⊢; exact keyInfTys_countless h
  | .SetType t, h => by simp only [keyInfTy, countless] at h ⊢; exact keyInfTy_countless h
  | .MapType k v, h => by
    simp only [keyInfTy, countless, Bool.or_eq_true] at h ⊢
    exact h.imp keyInfTy_countless keyInfTy_countless
  | .BooleanType, h | .UnitType, h | .CharType, h | .BVType _ _, h | .FPType _ _, h
  | .RoundingModeType, h | .TypeParameter _, h | .BagType _, h | .ADTType _ _, h
  | .FunctionType _ _, h | .PiType _ _, h | .SigmaType _ _, h | .PropType, h => by
    simp [keyInfTy] at h
theorem keyInfTys_countless : ∀ {ts : List Ty}, keyInfTys ts = true → countlessAny ts = true
  | [], h => by simp [keyInfTys] at h
  | t :: ts, h => by
    simp only [keyInfTys, countlessAny, Bool.or_eq_true] at h ⊢
    exact h.imp keyInfTy_countless keyInfTys_countless
end

mutual
theorem keyInfTy_erase : ∀ {t : Ty}, keyInfTy t = true → keyInfTy (erase t) = true
  | .IntegerType, _ | .RealType, _ | .StringType, _ => rfl
  | .RefinementType _ t _, h => by simp only [keyInfTy, erase] at h ⊢; exact keyInfTy_erase h
  | .TupleType ts, h => by simp only [keyInfTy, erase] at h ⊢; exact keyInfTys_erase h
  | .SetType t, h => by simp only [keyInfTy, erase] at h ⊢; exact keyInfTy_erase h
  | .MapType k v, h => by
    simp only [keyInfTy, erase, Bool.or_eq_true] at h ⊢
    exact h.imp keyInfTy_erase keyInfTy_erase
  | .BooleanType, h | .UnitType, h | .CharType, h | .BVType _ _, h | .FPType _ _, h
  | .RoundingModeType, h | .TypeParameter _, h | .BagType _, h | .ADTType _ _, h
  | .FunctionType _ _, h | .PiType _ _, h | .SigmaType _ _, h | .PropType, h => by
    simp [keyInfTy] at h
theorem keyInfTys_erase : ∀ {ts : List Ty}, keyInfTys ts = true → keyInfTys (erase_all ts) = true
  | [], h => by simp [keyInfTys] at h
  | t :: ts, h => by
    simp only [keyInfTys, erase_all, Bool.or_eq_true] at h ⊢
    exact h.imp keyInfTy_erase keyInfTys_erase
end

section
variable {O : Oracle} (hO : O.Sound) (tys : List TypeBinding)
include hO

mutual
theorem keyInfTy_resolve : ∀ {t : Ty}, keyInfTy t = true → keyInfTy (O.resolve tys t) = true
  | .IntegerType, _ | .RealType, _ | .StringType, _ => by rw [hO.resolve]; rfl
  | .RefinementType _ t _, h => by
    rw [hO.resolve]; simp only [keyInfTy] at h ⊢; exact keyInfTy_resolve h
  | .TupleType ts, h => by
    rw [hO.resolve]; simp only [keyInfTy] at h ⊢; exact keyInfTys_resolve h
  | .SetType t, h => by rw [hO.resolve]; simp only [keyInfTy] at h ⊢; exact keyInfTy_resolve h
  | .MapType k v, h => by
    rw [hO.resolve]; simp only [keyInfTy, Bool.or_eq_true] at h ⊢
    exact h.imp keyInfTy_resolve keyInfTy_resolve
  | .BooleanType, h | .UnitType, h | .CharType, h | .BVType _ _, h | .FPType _ _, h
  | .RoundingModeType, h | .TypeParameter _, h | .BagType _, h | .ADTType _ _, h
  | .FunctionType _ _, h | .PiType _ _, h | .SigmaType _ _, h | .PropType, h => by
    simp [keyInfTy] at h
theorem keyInfTys_resolve : ∀ {ts : List Ty}, keyInfTys ts = true →
    keyInfTys (O.resolve_all tys ts) = true
  | [], h => by simp [keyInfTys] at h
  | t :: ts, h => by
    rw [hO.resolve_all]; simp only [keyInfTys, Bool.or_eq_true] at h ⊢
    exact h.imp keyInfTy_resolve keyInfTys_resolve
end

/-- The base type of a type is kept by `resolve`, once erased. -/
theorem base_resolve {u : Ty} (hu : isBaseTy u u = true) :
    ∀ {t : Ty}, erase t = u → erase (O.resolve tys t) = u
  | .RefinementType x t p, h => by
    rw [hO.resolve]; simp only [erase] at h ⊢; exact base_resolve hu h
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .RoundingModeType, h | .FPType _ _, h => by
    rw [hO.resolve]; exact h
  | .TypeParameter _, h | .TupleType _, h | .SetType _, h | .BagType _, h | .MapType _ _, h
  | .ADTType _ _, h | .FunctionType _ _, h | .PiType _ _, h | .SigmaType _ _, h
  | .PropType, h => by
    subst h; simp [erase, isBaseTy] at hu

/-- The types of keys are kept by what environments make of them. -/
theorem keyTyOk_at {k : Kind} {t : Ty} (h : keyTyOk k t = true) :
    keyTyOk k (erase (O.resolve tys t)) = true := by
  unfold keyTyOk at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  replace h := h.2
  unfold keyTyIn at h ⊢
  split at h
  · rename_i u hu
    rw [erase_erase, base_resolve hO tys (isBaseTy_self hu) (isBaseTy_eq h)]
    exact isBaseTy_self hu
  · exact keyInfTy_erase (keyInfTy_resolve hO tys h)
end

theorem KeysOk.at {S : Sig} (hS : KeysOk S) {O : Oracle} (hO : O.Sound) (N : Names) (T0 : Nat → Ty) :
    KeyAt O N S T0 := fun _ _ _ _ h tys _ _ =>
  (hS _ _ _).2 (keyTyOk_at hO tys ((hS _ _ _).1 h))

/-- The flat types but the floating-point numbers are the types of keys of their kinds. -/
theorem keyTyOk_pure (κ : Kind) : ∀ {k : Ty}, FlatTy k → flatKey k = true →
    keyTyOk (pureKind κ k) (erase k) = true
  | _, .int, _ | _, .bool, _ => rfl
  | _, .prim h, hk => by
    cases h <;> simp_all [flatKey, erase, pureKind, keyTyOk, keyTyIn, fixedKind, keyTyOf, isBaseTy]
  | _, .refine h, hk => by
    simp only [pureKind, erase]
    exact keyTyOk_pure κ h (by simpa only [flatKey, erase] using hk)

theorem KeysOk.pure {S : Sig} (hS : KeysOk S) (T0 : Nat → Ty) : KeyPure S T0 := fun _ hk hf =>
  (hS _ _ _).2 (keyTyOk_pure _ hk hf)

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}

/-- The values of a kind that decides its type of keys are values of the type. -/
theorem rel_keyTyOf {k : Kind} {u : Ty} (hk : keyTyOf k = some u) {v v' : Value}
    (h : Rel O P N R E T0 S k v v') (hf : KeyCount.finKey u = true) : prim_has_type v u = true := by
  unfold keyTyOf at hk
  split at hk <;> cases hk <;> simp only [KeyCount.finKey, Bool.false_eq_true] at hf <;> cases h <;>
    rename_i hv <;> first
    | rfl
    | (cases v <;> simp_all [prim_has_type, Inox.Prim.PrimC.has])

theorem value_eq_self_fin (hO : O.Sound) {u : Ty} (hf : KeyCount.finKey u = true) {a : Value}
    (ha : prim_has_type a u = true) (fuel : Int) : O.value_eq Ps fuel a a = .Ok true := by
  rw [hO.value_eq]
  cases u <;> simp only [KeyCount.finKey, Bool.false_eq_true] at hf <;> cases a <;>
    simp [prim_has_type] at ha <;> simp

/-- The key types of a kind that decides one count as many values as its type has. -/
theorem keyBound_fin (hO : O.Sound) {k : Kind} {u : Ty} (hk : keyTyOf k = some u)
    (hf : KeyCount.finKey u = true) {t : Ty} (et : erase t = u) :
    KeyBound O Ps (Dom (Rel O P N R E T0 S k)) t := by
  cases Ps with
  | Program fs cs ss is fe ft =>
  refine ⟨KeyCount.keyCard u, fun c hc => by rw [et]; exact KeyCount.count_upto_finKey hf hc,
    fun L hL hp => KeyCount.length_le_keyCard hf ?_ fun x hx =>
      let ⟨_, h⟩ := hL x hx; rel_keyTyOf hk h hf⟩
  refine List.Pairwise.imp_of_mem (fun {a b} ha _ h e => h ⟨0, ?_⟩) hp
  subst e
  obtain ⟨_, h⟩ := hL a ha
  exact value_eq_self_fin hO hf (rel_keyTyOf hk h hf) 0

/-- The types that a kind decides and that are not finite are counted as infinite. -/
theorem keyTyOf_countless {k : Kind} {u : Ty} (hk : keyTyOf k = some u)
    (hf : KeyCount.finKey u = false) : countless u = true := by
  unfold keyTyOf at hk
  split at hk <;> cases hk <;> simp_all [KeyCount.finKey, countless]

/-- The key types of each kind that `keyTyOk` accepts are counted alike, and as infinite or as no
fewer values than the kind has, pairwise not equal. -/
theorem keyTyOk_maps (hO : O.Sound) (hS : KeysOk S) : KeyMaps O Ps P N R E T0 S := by
  intro k _ t u ht hu
  replace ht := (hS _ _ _).1 ht
  replace hu := (hS _ _ _).1 hu
  unfold keyTyOk at ht hu
  simp only [Bool.and_eq_true] at ht hu
  replace ht := ht.2
  replace hu := hu.2
  unfold keyTyIn at ht hu
  cases hk : keyTyOf k with
  | none =>
    rw [hk] at ht hu
    refine ⟨?_, .inl (keysInf_countless (keyInfTy_countless ht))⟩
    cases Ps with
    | Program fs cs ss is fe ft =>
    intro c
    rw [count_upto_countless ss cs _ c t (keyInfTy_countless ht),
      count_upto_countless ss cs _ c u (keyInfTy_countless hu)]
  | some w =>
    rw [hk] at ht hu
    have et := isBaseTy_eq ht
    have eu := isBaseTy_eq hu
    refine ⟨?_, ?_⟩
    · cases Ps with
      | Program fs cs ss is fe ft => intro c; rw [et, eu]
    · cases hf : KeyCount.finKey w
      · left
        have hc := keyTyOf_countless hk hf
        rw [← et] at hc
        cases Ps with
        | Program fs cs ss is fe ft =>
        have := count_upto_countless ss cs (unfold_count ss + 1) 1 (erase t) hc
        rw [erase_erase] at this
        simp [keysInf, this]
      · exact .inr (keyBound_fin hO hk hf et)
end

end Inox.Encoded
