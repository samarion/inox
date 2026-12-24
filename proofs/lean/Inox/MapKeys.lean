/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.KeysInf
import all Inox.Semantics

@[expose] public section

/-!
# Key types that every program counts alike

The semantics compares two maps whose keys cover a finite type by their values only, whatever
their defaults (`keys_cover`), and it counts the values of the type of the keys in the program.
The theorem on the encoder of bags covers maps whose key types the input and the encoded program
count alike (`sameCount`): their comparison is then the same in both (`map_eq_count`, in
`Inox.MapKeysEq`). `mapKeyOk` decides it of a type without the program:

* no program counts the integers, the reals, the strings, the types of functions, nor the tuples,
  sets and maps of types without a count (`countless_none`). With `tp`, type parameters have no
  count either, as in the semantics while they aren't resolved: it holds of the types of maps that
  are values, and `mapKeyOk false` of the types in the program, which `resolve` keeps
  (`mapKeyOk_resolve`);
* every program counts the booleans, the unit, the characters, the rounding modes, the bit vectors
  and the floating point numbers, and the tuples, sets and maps of such types, alike
  (`countFree_count`). The encoder keeps these types (`countFree_enc`, in `Inox.MapKeysEq`).

The key types that hold datatypes or bags are refused: their count depends on the sorts of the
program, which the encoder changes.
-/

namespace Inox.Semantics

mutual
/-- No program counts the values of `t` (`countless_none`). Type parameters count as such types
where `tp`. -/
def countless (tp : Bool) : Ty → Bool
  | .IntegerType | .RealType | .StringType | .PropType | .FunctionType _ _ | .PiType _ _ => true
  | .TypeParameter _ => tp
  | .RefinementType _ u _ => countless tp u
  | .TupleType ts => countlessAny tp ts
  | .SetType u => countless tp u
  | .MapType u w => countless tp u || countless tp w
  | _ => false
/-- Some of the types `ts` has no count. -/
def countlessAny (tp : Bool) : List Ty → Bool
  | [] => false
  | t :: ts => countless tp t || countlessAny tp ts
end

mutual
/-- Every program counts the values of `t` alike (`countFree_count`). -/
def countFree : Ty → Bool
  | .BooleanType | .UnitType | .CharType | .RoundingModeType | .BVType _ _ | .FPType _ _ => true
  | .RefinementType _ u _ => countFree u
  | .TupleType ts => countFreeAll ts
  | .SetType u => countFree u
  | .MapType u w => countFree u && countFree w
  | _ => false
/-- Every program counts the values of each of the types `ts` alike. -/
def countFreeAll : List Ty → Bool
  | [] => true
  | t :: ts => countFree t && countFreeAll ts
end

/-- The encoder of bags takes maps whose keys are of the type `t`: every program counts its values
alike, or none does. -/
def mapKeyOk (tp : Bool) (t : Ty) : Bool := countless tp t || countFree t

/-! ## The counts -/

mutual
theorem countless_none {ss : List ADTSort} {cs : List Constructor} {k c : Int} :
    ∀ {t : Ty}, countless true t = true → count_upto ss cs k c t = none
  | .IntegerType, _ | .RealType, _ | .StringType, _ | .PropType, _ | .FunctionType _ _, _
  | .TypeParameter _, _ | .PiType _ _, _ | .RefinementType _ _ _, _ => by rw [count_upto] <;> simp
  | .TupleType ts, h => by
    rw [count_upto]; exact countlessAny_none (by simpa only [countless] using h)
  | .SetType u, h => by
    rw [count_upto]; simp only [countless] at h; simp only [countless_none h]
  | .MapType u w, h => by
    rw [count_upto]
    simp only [countless, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [countless_none h]
    · cases count_upto ss cs k c u <;> simp only [countless_none h]
  | .BooleanType, h | .UnitType, h | .CharType, h | .BVType _ _, h | .FPType _ _, h
  | .RoundingModeType, h | .BagType _, h | .ADTType _ _, h | .SigmaType _ _, h => by
    simp [countless] at h
theorem countlessAny_none {ss : List ADTSort} {cs : List Constructor} {k c : Int} :
    ∀ {ts : List Ty}, countlessAny true ts = true → count_product ss cs k c ts = none
  | [], h => by simp [countlessAny] at h
  | t :: ts, h => by
    rw [count_product]
    simp only [countlessAny, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [countless_none h]
    · cases count_upto ss cs k c t <;> simp only [countlessAny_none h]
end

mutual
theorem countFree_count {ss ss' : List ADTSort} {cs cs' : List Constructor} {k k' c : Int} :
    ∀ {t : Ty}, countFree t = true → count_upto ss cs k c t = count_upto ss' cs' k' c t
  | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RoundingModeType, _ | .BVType _ _, _
  | .FPType _ _, _ | .RefinementType _ _ _, _ => by rw [count_upto, count_upto] <;> simp
  | .TupleType ts, h => by
    rw [count_upto, count_upto]; exact countFreeAll_count (by simpa only [countFree] using h)
  | .SetType u, h => by
    rw [count_upto, count_upto]; simp only [countFree] at h; rw [countFree_count h]
  | .MapType u w, h => by
    rw [count_upto, count_upto]
    simp only [countFree, Bool.and_eq_true] at h
    rw [countFree_count h.1, countFree_count h.2]
  | .IntegerType, h | .RealType, h | .StringType, h | .PropType, h | .FunctionType _ _, h
  | .TypeParameter _, h | .PiType _ _, h | .BagType _, h | .ADTType _ _, h
  | .SigmaType _ _, h => by simp [countFree] at h
theorem countFreeAll_count {ss ss' : List ADTSort} {cs cs' : List Constructor} {k k' c : Int} :
    ∀ {ts : List Ty}, countFreeAll ts = true →
      count_product ss cs k c ts = count_product ss' cs' k' c ts
  | [], _ => by rw [count_product, count_product]
  | t :: ts, h => by
    rw [count_product, count_product]
    simp only [countFreeAll, Bool.and_eq_true] at h
    rw [countFree_count h.1, countFreeAll_count h.2]
end

/-! ## What the types of the program become -/

mutual
theorem countless_mono : ∀ {t : Ty}, countless false t = true → countless true t = true
  | .TupleType ts, h => by simp only [countless] at h ⊢; exact countlessAny_mono h
  | .SetType u, h => by simp only [countless] at h ⊢; exact countless_mono h
  | .RefinementType _ u _, h => by simp only [countless] at h ⊢; exact countless_mono h
  | .MapType u w, h => by
    simp only [countless, Bool.or_eq_true] at h ⊢
    exact h.imp countless_mono countless_mono
  | .TypeParameter _, h => by simp [countless] at h
  | .IntegerType, _ | .RealType, _ | .StringType, _ | .PropType, _ | .FunctionType _ _, _
  | .PiType _ _, _ => rfl
  | .BooleanType, h | .UnitType, h | .CharType, h | .BVType _ _, h | .FPType _ _, h
  | .RoundingModeType, h | .BagType _, h | .ADTType _ _, h | .SigmaType _ _, h => by
    simp [countless] at h
termination_by t => sizeOf t
theorem countlessAny_mono : ∀ {ts : List Ty}, countlessAny false ts = true →
    countlessAny true ts = true
  | [], h => by simp [countlessAny] at h
  | t :: ts, h => by
    simp only [countlessAny, Bool.or_eq_true] at h ⊢
    exact h.imp countless_mono countlessAny_mono
termination_by ts => sizeOf ts
end

theorem mapKeyOk_mono {t : Ty} (h : mapKeyOk false t = true) : mapKeyOk true t = true := by
  simp only [mapKeyOk, Bool.or_eq_true] at h ⊢
  exact h.imp_left countless_mono

mutual
theorem countless_erase {tp : Bool} : ∀ {t : Ty}, countless tp t = true →
    countless tp (erase t) = true
  | .IntegerType, _ | .RealType, _ | .StringType, _ | .PropType, _ | .FunctionType _ _, _
  | .PiType _ _, _ => rfl
  | .TypeParameter _, h => by simpa only [erase] using h
  | .RefinementType _ u _, h => by
    simp only [countless] at h; simp only [erase]; exact countless_erase h
  | .TupleType ts, h => by
    simp only [countless] at h; simp only [erase, countless]; exact countlessAny_erase h
  | .SetType u, h => by
    simp only [countless] at h; simp only [erase, countless]; exact countless_erase h
  | .MapType u w, h => by
    simp only [countless, Bool.or_eq_true] at h
    simp only [erase, countless, Bool.or_eq_true]
    exact h.imp countless_erase countless_erase
  | .BooleanType, h | .UnitType, h | .CharType, h | .BVType _ _, h
  | .FPType _ _, h | .RoundingModeType, h | .BagType _, h | .ADTType _ _, h
  | .SigmaType _ _, h => by simp [countless] at h
theorem countlessAny_erase {tp : Bool} : ∀ {ts : List Ty}, countlessAny tp ts = true →
    countlessAny tp (erase_all ts) = true
  | [], h => by simp [countlessAny] at h
  | t :: ts, h => by
    simp only [countlessAny, Bool.or_eq_true] at h
    simp only [erase_all, countlessAny, Bool.or_eq_true]
    exact h.imp countless_erase countlessAny_erase
end

mutual
theorem countFree_erase : ∀ {t : Ty}, countFree t = true → countFree (erase t) = true
  | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RoundingModeType, _ | .BVType _ _, _
  | .FPType _ _, _ => rfl
  | .RefinementType _ u _, h => by
    simp only [countFree] at h; simp only [erase]; exact countFree_erase h
  | .TupleType ts, h => by
    simp only [countFree] at h; simp only [erase, countFree]; exact countFreeAll_erase h
  | .SetType u, h => by
    simp only [countFree] at h; simp only [erase, countFree]; exact countFree_erase h
  | .MapType u w, h => by
    simp only [countFree, Bool.and_eq_true] at h
    simp only [erase, countFree, Bool.and_eq_true]
    exact ⟨countFree_erase h.1, countFree_erase h.2⟩
  | .IntegerType, h | .RealType, h | .StringType, h | .PropType, h | .FunctionType _ _, h
  | .TypeParameter _, h | .PiType _ _, h | .BagType _, h | .ADTType _ _, h
  | .SigmaType _ _, h => by simp [countFree] at h
theorem countFreeAll_erase : ∀ {ts : List Ty}, countFreeAll ts = true →
    countFreeAll (erase_all ts) = true
  | [], _ => by simp only [erase_all, countFreeAll]
  | t :: ts, h => by
    simp only [countFreeAll, Bool.and_eq_true] at h
    simp only [erase_all, countFreeAll, Bool.and_eq_true]
    exact ⟨countFree_erase h.1, countFreeAll_erase h.2⟩
end

/-- Erasing the refinements keeps the key types of `mapKeyOk`. -/
theorem mapKeyOk_erase {tp : Bool} {t : Ty} (h : mapKeyOk tp t = true) :
    mapKeyOk tp (erase t) = true := by
  simp only [mapKeyOk, Bool.or_eq_true] at h ⊢
  exact h.imp countless_erase countFree_erase

section
variable {O : Oracle} (hO : O.Sound) (tys : List TypeBinding)
include hO

mutual
theorem countless_resolve : ∀ {t : Ty}, countless false t = true →
    countless false (O.resolve tys t) = true
  | .IntegerType, _ | .RealType, _ | .StringType, _ | .PropType, _ => by rw [hO.resolve]; rfl
  | .FunctionType _ _, _ | .PiType _ _, _ => by rw [hO.resolve]; rfl
  | .RefinementType _ u _, h => by
    rw [hO.resolve]; simp only [countless] at h ⊢; exact countless_resolve h
  | .TupleType ts, h => by
    rw [hO.resolve]; simp only [countless] at h ⊢; exact countlessAny_resolve h
  | .SetType u, h => by
    rw [hO.resolve]; simp only [countless] at h ⊢; exact countless_resolve h
  | .MapType u w, h => by
    rw [hO.resolve]; simp only [countless, Bool.or_eq_true] at h ⊢
    exact h.imp countless_resolve countless_resolve
  | .TypeParameter _, h | .BooleanType, h | .UnitType, h | .CharType, h | .BVType _ _, h
  | .FPType _ _, h | .RoundingModeType, h | .BagType _, h | .ADTType _ _, h
  | .SigmaType _ _, h => by simp [countless] at h
theorem countlessAny_resolve : ∀ {ts : List Ty}, countlessAny false ts = true →
    countlessAny false (O.resolve_all tys ts) = true
  | [], h => by simp [countlessAny] at h
  | t :: ts, h => by
    rw [hO.resolve_all]
    simp only [countlessAny, Bool.or_eq_true] at h ⊢
    exact h.imp countless_resolve countlessAny_resolve
end

mutual
theorem countFree_resolve : ∀ {t : Ty}, countFree t = true → countFree (O.resolve tys t) = true
  | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RoundingModeType, _ | .BVType _ _, _
  | .FPType _ _, _ => by rw [hO.resolve]; rfl
  | .RefinementType _ u _, h => by
    rw [hO.resolve]; simp only [countFree] at h ⊢; exact countFree_resolve h
  | .TupleType ts, h => by
    rw [hO.resolve]; simp only [countFree] at h ⊢; exact countFreeAll_resolve h
  | .SetType u, h => by
    rw [hO.resolve]; simp only [countFree] at h ⊢; exact countFree_resolve h
  | .MapType u w, h => by
    rw [hO.resolve]; simp only [countFree, Bool.and_eq_true] at h ⊢
    exact ⟨countFree_resolve h.1, countFree_resolve h.2⟩
  | .IntegerType, h | .RealType, h | .StringType, h | .PropType, h | .FunctionType _ _, h
  | .TypeParameter _, h | .PiType _ _, h | .BagType _, h | .ADTType _ _, h
  | .SigmaType _ _, h => by simp [countFree] at h
theorem countFreeAll_resolve : ∀ {ts : List Ty}, countFreeAll ts = true →
    countFreeAll (O.resolve_all tys ts) = true
  | [], _ => by rw [hO.resolve_all]; rfl
  | t :: ts, h => by
    rw [hO.resolve_all]
    simp only [countFreeAll, Bool.and_eq_true] at h ⊢
    exact ⟨countFree_resolve h.1, countFreeAll_resolve h.2⟩
end

/-- `resolve` keeps the types of the program of `mapKeyOk false`. -/
theorem mapKeyOk_resolve {t : Ty} (h : mapKeyOk false t = true) :
    mapKeyOk false (O.resolve tys t) = true := by
  simp only [mapKeyOk, Bool.or_eq_true] at h ⊢
  exact h.imp (countless_resolve hO tys) (countFree_resolve hO tys)

/-- What `resolve` makes of a type of the program of `mapKeyOk false` is of `mapKeyOk true` once
erased: the types of the values of maps. -/
theorem mapKeyOk_resolved {t : Ty} (h : mapKeyOk false t = true) :
    mapKeyOk true (erase (O.resolve tys t)) = true :=
  mapKeyOk_erase (mapKeyOk_mono (mapKeyOk_resolve hO tys h))

/-- `resolve` keeps the types of the program of `mapKeyOk false`, once erased. -/
theorem mapKeyOk_resolve_erase {t : Ty} (h : mapKeyOk false t = true) :
    mapKeyOk false (erase (O.resolve tys t)) = true :=
  mapKeyOk_erase (mapKeyOk_resolve hO tys h)
end

/-! ## The comparison of maps -/

/-- The programs `Q` and `Q'` count the values of the types `t` and `t'` alike, as `keys_cover`
counts the keys of maps. -/
def sameCount (Q Q' : Program) (t t' : Ty) : Prop :=
  match Q, Q' with
  | .Program _ cs ss _ _ _, .Program _ cs' ss' _ _ _ =>
    ∀ c, count_upto ss cs (unfold_count ss + 1) c (erase t) =
      count_upto ss' cs' (unfold_count ss' + 1) c (erase t')

theorem sameCount.symm {Q Q' : Program} {t t' : Ty} (h : sameCount Q Q' t t') :
    sameCount Q' Q t' t := by
  cases Q; cases Q'; exact fun c => (h c).symm

end Inox.Semantics
