/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Semantics
import all Inox.Semantics

@[expose] public section

/-!
# Key types that the semantics counts as infinite

Two maps whose keys are all the values of a finite key type are equal when they agree at every
key, whatever their defaults (`keys_cover`). Where the program counts the key type as infinite
(`keysInf`), the defaults are compared as before (`keys_cover_keysInf`).
-/

namespace Inox.Semantics

/-- The program counts the type `t` of keys as infinite, so that the keys of no two maps cover
it. -/
def keysInf (P : Program) (t : Ty) : Bool :=
  match P with
  | .Program _ cs ss _ _ _ => (count_upto ss cs (sort_count ss + 1) 1 (erase t)).isNone

theorem keysInf_erase {P : Program} {t t' : Ty} (h : erase t = erase t') :
    keysInf P t = keysInf P t' := by
  cases P; simp only [keysInf, h]

/-- The keys of maps never cover a type that the program counts as infinite. -/
theorem keys_cover_keysInf {O : Oracle} {P : Program} {n : Int} {t : Ty}
    (h : keysInf P t = true) (xs ys : List MapEntry) : keys_cover O P n t xs ys = .Ok false := by
  cases P with
  | Program fs cs ss is fe ft =>
  simp only [keysInf, Option.isNone_iff_eq_none] at h
  simp only [keys_cover, h]

theorem mem_append_entries {e : MapEntry} : ∀ {xs ys : List MapEntry},
    e ∈ append_entries xs ys ↔ e ∈ xs ∨ e ∈ ys
  | [], ys => by simp [append_entries]
  | x :: xs, ys => by
    simp only [append_entries, List.mem_cons, mem_append_entries (xs := xs) (ys := ys)]
    exact or_assoc.symm

/-- A key of the entries of two maps is smaller than a bound of the sizes of the maps. -/
theorem append_key_lt {xs ys : List MapEntry} {N : Nat} (hx : sizeOf xs < N) (hy : sizeOf ys < N)
    {k w : Value} (hm : MapEntry.MapEntry k w ∈ append_entries xs ys) : sizeOf k < N := by
  rcases mem_append_entries.mp hm with h | h <;>
  · have := List.sizeOf_lt_of_mem h
    simp only [MapEntry.MapEntry.sizeOf_spec] at this; omega

/-- A key of the entries of two maps is smaller than one of the maps. -/
theorem append_key_lt' {xs ys : List MapEntry} {k w : Value}
    (hm : MapEntry.MapEntry k w ∈ append_entries xs ys) : sizeOf k < sizeOf xs ∨ sizeOf k < sizeOf ys := by
  rcases mem_append_entries.mp hm with h | h <;>
  · have := List.sizeOf_lt_of_mem h
    simp only [MapEntry.MapEntry.sizeOf_spec] at this; omega

/-- The keys `x` that the count of the keys of `es` past `acc` compares with the key `k`. -/
theorem cmp_keys_step {es : List MapEntry} {acc : List Value} {k w : Value} {x : Value}
    (hx : x ∈ k :: acc ∨ ∃ w', MapEntry.MapEntry x w' ∈ es) :
    x ∈ acc ∨ ∃ w', MapEntry.MapEntry x w' ∈ MapEntry.MapEntry k w :: es := by
  rcases hx with hx | ⟨w', hw⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact .inr ⟨w, List.mem_cons_self⟩
    · exact .inl hx
  · exact .inr ⟨w', List.mem_cons_of_mem _ hw⟩

theorem cmp_keys_tail {es : List MapEntry} {acc : List Value} {k w : Value} {x : Value}
    (hx : x ∈ acc ∨ ∃ w', MapEntry.MapEntry x w' ∈ es) :
    x ∈ acc ∨ ∃ w', MapEntry.MapEntry x w' ∈ MapEntry.MapEntry k w :: es :=
  hx.imp_right fun ⟨w', hw⟩ => ⟨w', List.mem_cons_of_mem _ hw⟩

/-- The key type `t` is counted as infinite by every program, whatever its sorts: erased, it is
the type of the integers, of the reals or of the strings. -/
def infKey (t : Ty) : Bool :=
  match erase t with
  | .IntegerType | .RealType | .StringType => true
  | _ => false

theorem infKey_congr {t t' : Ty} (h : erase t = erase t') : infKey t = infKey t' := by
  simp only [infKey, h]

/-- A key type of `infKey` is counted as infinite. -/
theorem keysInf_of_infKey {P : Program} {t : Ty} (h : infKey t = true) : keysInf P t = true := by
  cases P with
  | Program fs cs ss is fe ft =>
  simp only [infKey] at h
  simp only [keysInf]
  revert h
  generalize erase t = u
  intro h
  cases u <;> simp only [reduceCtorEq] at h <;> simp [count_upto]

mutual
/-- Types that the program counts as infinite whatever its sorts and constructors: integers,
reals, strings and type parameters, and the tuples, sets and maps of a part of such a type
(`count_upto_countless`). -/
def countless : Ty → Bool
  | .IntegerType | .RealType | .StringType | .TypeParameter _ => true
  | .TupleType Ts => countlessAny Ts
  | .SetType T => countless T
  | .MapType K W => countless K || countless W
  | .RefinementType _ T _ => countless T
  | _ => false

/-- Some type of the list is `countless`. -/
def countlessAny : List Ty → Bool
  | [] => false
  | T :: Ts => countless T || countlessAny Ts
end

mutual
theorem count_upto_countless (ss : List ADTSort) (cs : List Constructor) (k c : Int) :
    ∀ T : Ty, countless T = true → count_upto ss cs k c (erase T) = none
  | .IntegerType, _ | .RealType, _ | .StringType, _ | .TypeParameter _, _ => by
    simp [erase, count_upto]
  | .TupleType Ts, h => by
    simp only [countless] at h
    simp only [erase]; rw [count_upto]
    exact count_product_countless ss cs k c Ts h
  | .SetType T, h => by
    simp only [countless] at h
    simp only [erase]; rw [count_upto]
    rw [count_upto_countless ss cs k c T h]
  | .MapType K W, h => by
    simp only [countless, Bool.or_eq_true] at h
    simp only [erase]; rw [count_upto]
    rcases h with h | h
    · rw [count_upto_countless ss cs k c K h]
    · split
      · rw [count_upto_countless ss cs k c W h]
      · rfl
  | .RefinementType _ T _, h => by
    simp only [countless] at h
    simp only [erase]
    exact count_upto_countless ss cs k c T h
  | .BooleanType, h | .UnitType, h | .CharType, h | .BVType _ _, h | .FPType _ _, h
  | .RoundingModeType, h | .BagType _, h | .FunctionType _ _, h | .ADTType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by simp [countless] at h

theorem count_product_countless (ss : List ADTSort) (cs : List Constructor) (k c : Int) :
    ∀ Ts : List Ty, countlessAny Ts = true → count_product ss cs k c (erase_all Ts) = none
  | [], h => by simp [countlessAny] at h
  | T :: Ts, h => by
    simp only [countlessAny, Bool.or_eq_true] at h
    simp only [erase_all]; rw [count_product]
    rcases h with h | h
    · rw [count_upto_countless ss cs k c T h]
    · split
      · rw [count_product_countless ss cs k c Ts h]
      · rfl
end

/-- The program counts a `countless` type of keys as infinite. -/
theorem keysInf_countless {P : Program} {T : Ty} (h : countless T = true) : keysInf P T = true := by
  cases P; simp [keysInf, count_upto_countless _ _ _ _ T h]

mutual
/-- `count_upto_countless` of a type that is not erased. -/
theorem count_upto_countless_of (ss : List ADTSort) (cs : List Constructor) (k c : Int) :
    ∀ T : Ty, countless T = true → count_upto ss cs k c T = none
  | .IntegerType, _ | .RealType, _ | .StringType, _ | .TypeParameter _, _
  | .RefinementType _ _ _, _ => by simp [count_upto]
  | .TupleType Ts, h => by
    simp only [countless] at h
    rw [count_upto]
    exact count_product_countless_of ss cs k c Ts h
  | .SetType T, h => by
    simp only [countless] at h
    rw [count_upto]
    rw [count_upto_countless_of ss cs k c T h]
  | .MapType K W, h => by
    simp only [countless, Bool.or_eq_true] at h
    rw [count_upto]
    rcases h with h | h
    · rw [count_upto_countless_of ss cs k c K h]
    · split
      · rw [count_upto_countless_of ss cs k c W h]
      · rfl
  | .BooleanType, h | .UnitType, h | .CharType, h | .BVType _ _, h | .FPType _ _, h
  | .RoundingModeType, h | .BagType _, h | .FunctionType _ _, h | .ADTType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by simp [countless] at h

theorem count_product_countless_of (ss : List ADTSort) (cs : List Constructor) (k c : Int) :
    ∀ Ts : List Ty, countlessAny Ts = true → count_product ss cs k c Ts = none
  | [], h => by simp [countlessAny] at h
  | T :: Ts, h => by
    simp only [countlessAny, Bool.or_eq_true] at h
    rw [count_product]
    rcases h with h | h
    · rw [count_upto_countless_of ss cs k c T h]
    · split
      · rw [count_product_countless_of ss cs k c Ts h]
      · rfl
end

/-- The program counts a type of keys as infinite where its erasure is `countless`. -/
theorem keysInf_of_erase {P : Program} {t T : Ty} (h : erase t = T) (hc : countless T = true) :
    keysInf P t = true := by
  cases P; simp [keysInf, h, count_upto_countless_of _ _ _ _ T hc]

mutual
/-- The erasure of a `countless` type is `countless`. -/
theorem countless_erase : ∀ {T : Ty}, countless T = true → countless (erase T) = true
  | .IntegerType, _ | .RealType, _ | .StringType, _ | .TypeParameter _, _ => by simp [erase, countless]
  | .TupleType Ts, h => by
    simp only [countless] at h; simp only [erase, countless]; exact countlessAny_erase_all h
  | .SetType T, h => by
    simp only [countless] at h; simp only [erase, countless]; exact countless_erase h
  | .MapType K W, h => by
    simp only [countless, Bool.or_eq_true] at h
    simp only [erase, countless, Bool.or_eq_true]
    exact h.imp countless_erase countless_erase
  | .RefinementType _ T _, h => by
    simp only [countless] at h; simp only [erase]; exact countless_erase h
  | .BooleanType, h | .UnitType, h | .CharType, h | .BVType _ _, h | .FPType _ _, h
  | .RoundingModeType, h | .BagType _, h | .FunctionType _ _, h | .ADTType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by simp [countless] at h

theorem countlessAny_erase_all : ∀ {Ts : List Ty}, countlessAny Ts = true →
    countlessAny (erase_all Ts) = true
  | [], h => by simp [countlessAny] at h
  | T :: Ts, h => by
    simp only [countlessAny, Bool.or_eq_true] at h
    simp only [erase_all, countlessAny, Bool.or_eq_true]
    exact h.imp countless_erase countlessAny_erase_all
end

end Inox.Semantics
