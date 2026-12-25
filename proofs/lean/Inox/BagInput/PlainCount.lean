/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.ValueCount
public import Inox.Joined.FoEq
public import Inox.Joined.TypeOfBridge
public import Inox.BagInput.PlainTy
import all Inox.Semantics

@[expose] public section

/-!
# The values of a type of keys that the program counts

The values of an erased type that `valTy` speaks of, and that the program counts
(`count_upto`), are values that `ValueCount` counts (`Typed`): `typed_of_valTy`. The bound of
`ValueCount.typed_count_of` holds of them where the sorts of the program have constructors, or
the type holds no datatype; the plain types (`PlainTy.Plain`) are of one of these (`plain_count_ok`),
since the plain sorts are those of a program whose sorts have constructors.
-/

namespace Inox.BagInput.PlainCount

open Inox.Semantics Inox.Joined Inox.ValueCount

section Counts
variable {ss : List ADTSort} {cs : List Constructor}

private theorem count_tuple' {j c : Int} {ts : List Ty} :
    count_upto ss cs j c (.TupleType ts) = count_product ss cs j c ts := by
  rw [count_upto.eq_def]

private theorem count_set' {j c m : Int} {u : Ty} (h : count_upto ss cs j c (.SetType u) = some m) :
    ∃ n, count_upto ss cs j c u = some n := by
  rw [count_upto.eq_def] at h
  simp only at h
  split at h
  · exact ⟨_, ‹_›⟩
  · cases h

private theorem count_map' {j c m : Int} {u w : Ty} (h : count_upto ss cs j c (.MapType u w) = some m) :
    (∃ n, count_upto ss cs j c u = some n) ∧ ∃ n, count_upto ss cs j c w = some n := by
  rw [count_upto.eq_def] at h
  simp only at h
  split at h
  · split at h
    · exact ⟨⟨_, ‹count_upto ss cs j c u = some _›⟩, ⟨_, ‹_›⟩⟩
    · cases h
  · cases h

private theorem count_cons' {j c m : Int} {t : Ty} {ts : List Ty}
    (h : count_product ss cs j c (t :: ts) = some m) :
    (∃ n, count_upto ss cs j c t = some n) ∧ ∃ n, count_product ss cs j c ts = some n := by
  rw [count_product.eq_def] at h
  simp only at h
  split at h
  · split at h
    · exact ⟨⟨_, ‹count_upto ss cs j c t = some _›⟩, ⟨_, ‹_›⟩⟩
    · cases h
  · cases h

private theorem count_adt' {j c m : Int} {s : Id} {ts : List Ty}
    (h : count_upto ss cs j c (.ADTType s ts) = some m) :
    ∃ n tparams inv, lookup_sort ss s = .Ok (.Sort n tparams inv none) ∧
      count_ctors ss cs j c s (zip_params tparams ts) cs = some m := by
  rw [count_upto.eq_def] at h
  simp only at h
  split at h
  · exact ⟨_, _, _, ‹_›, h⟩
  · cases h

private theorem count_ctors_mem' {j c : Int} {s : Id} {targs : List Param} :
    ∀ {xs : List Constructor} {m : Int}, count_ctors ss cs j c s targs xs = some m →
    ∀ {c' : Id} {fs : List Param}, Constructor.Constructor c' s fs ∈ xs →
      ∃ n, count_product ss cs (j - 1) c (erase_all (subst_types targs (param_types fs))) = some n
  | [], _, _, _, _, hm => by cases hm
  | .Constructor d s2 gs :: rest, m, h, c', fs, hm => by
    rw [count_ctors.eq_def] at h
    by_cases hj : j ≤ 0
    · simp [hj] at h
    · simp only [hj, ↓reduceDIte] at h
      split at h
      · rename_i m' hr
        rcases List.mem_cons.1 hm with he | hm
        · cases he
          simp only [↓reduceDIte] at h
          split at h
          · exact ⟨_, ‹_›⟩
          · cases h
        · exact count_ctors_mem' hr hm
      · cases h

private theorem lookup_ctor_mem : ∀ {cs : List Constructor} {c : Id} {k : Constructor},
    lookup_ctor cs c = .Ok k → k ∈ cs
  | [], _, _, h => by simp [lookup_ctor] at h
  | .Constructor d _ _ :: rest, c, k, h => by
    rw [lookup_ctor] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_ctor_mem h)

private theorem erase_all_idem : ∀ ts : List Ty, erase_all (erase_all ts) = erase_all ts
  | [] => rfl
  | t :: ts => by simp only [erase_all, erase_erase, erase_all_idem ts]

/-- A primitive value of `baseV` is of `prim_has_type`. -/
theorem prim_of_baseV {T : Ty} {v : Value} (hT : primTy T = true) (h : baseV T v = true) :
    prim_has_type v T = true := by
  cases T <;> simp only [primTy, Bool.false_eq_true] at hT <;> cases v <;>
    simp_all [baseV, prim_has_type, value_in_range, fp_bits_ok]

/-- The types of the fields of a constructor that `ctorTys` gives are, erased, those that the
count of its sort counts. -/
theorem ctorTys_counted {s c : Id} {tps Fs : List Ty} {n : Id} {tparams : List Id} {inv : Option Id}
    (hF : ctorTys cs ss s tps c = some Fs) (hs : lookup_sort ss s = .Ok (.Sort n tparams inv none)) :
    ∃ c' fs, lookup_ctor cs c = .Ok (.Constructor c' s fs) ∧
      erase_all Fs = erase_all (subst_types (zip_params tparams tps) (param_types fs)) := by
  unfold ctorTys at hF
  rw [hs] at hF
  cases hc : lookup_ctor cs c with
  | Ok k =>
    obtain ⟨c', s', fs⟩ := k
    rw [hc] at hF
    simp only at hF
    split at hF
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨rfl, -⟩ := hcond
      cases hF
      exact ⟨c', fs, rfl, by rw [subst_types_map, ctxL_zip]⟩
    · cases hF
  | _ => rw [hc] at hF; simp at hF

mutual
/-- **The values of `valTy` of an erased type that the program counts are those it counts.** -/
theorem typed_of_valTy : ∀ (T : Ty) (v : Value), erase T = T → valTy cs ss T v = true →
    ∀ {j c m : Int}, count_upto ss cs j c T = some m → ValueCount.Typed ss cs T v
  | .TupleType Ts, v, he, hv, j, c, m, hm => by
    match hvv : v with
    | .TupleV xs =>
      simp only [erase, Ty.TupleType.injEq] at he
      rw [valTy] at hv
      rw [count_tuple'] at hm
      exact .tuple (typedL_of_valTys Ts xs he hv hm)
    | .IntV _ | .BoolV _ | .UnitV | .CharV _ | .RealV _ _ | .StringV _ | .BVV _ _ _ | .FPV _ _ _ | .RoundingModeV _ | .GenericV _ _ | .ClosureV _ _ _ | .SetV _ _ | .BagV _ _ | .MapV _ _ _ _ | .ADTV _ _ _ | .PropV _ _ => subst hvv; simp [valTy, baseV] at hv
  | .ADTType s tps, v, he, hv, j, c, m, hm => by
    match hvv : v with
    | .ADTV c0 t xs =>
      rw [valTy] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨rfl, hv⟩ := hv
      split at hv
      · rename_i Fs hF
        obtain ⟨n, tparams, inv, hs, hcs⟩ := count_adt' hm
        obtain ⟨c', fs, hl, hFs⟩ := ctorTys_counted hF hs
        obtain ⟨_, hfm⟩ := count_ctors_mem' hcs (lookup_ctor_mem hl)
        rw [hFs] at hv
        exact .adt hl hs (typedL_of_valTys _ xs (erase_all_idem _) hv hfm)
      · cases hv
    | .IntV _ | .BoolV _ | .UnitV | .CharV _ | .RealV _ _ | .StringV _ | .BVV _ _ _ | .FPV _ _ _ | .RoundingModeV _ | .GenericV _ _ | .TupleV _ | .ClosureV _ _ _ | .SetV _ _ | .BagV _ _ | .MapV _ _ _ _ | .PropV _ _ => subst hvv; simp [valTy, baseV] at hv
  | .SetType u, v, he, hv, j, c, m, hm => by
    match hvv : v with
    | .SetV t xs =>
      simp only [erase, Ty.SetType.injEq] at he
      rw [valTy] at hv
      simp only [Bool.and_eq_true] at hv
      obtain ⟨_, hum⟩ := count_set' hm
      exact .set fun x hx => typed_of_valTy u x he (valAll_iff.1 hv.1 x hx) hum
    | .IntV _ | .BoolV _ | .UnitV | .CharV _ | .RealV _ _ | .StringV _ | .BVV _ _ _ | .FPV _ _ _ | .RoundingModeV _ | .GenericV _ _ | .TupleV _ | .ClosureV _ _ _ | .BagV _ _ | .MapV _ _ _ _ | .ADTV _ _ _ | .PropV _ _ => subst hvv; simp [valTy, baseV] at hv
  | .MapType u w, v, he, hv, j, c, m, hm => by
    match hvv : v with
    | .MapV kt wt es d =>
      simp only [erase, Ty.MapType.injEq] at he
      rw [valTy] at hv
      simp only [Bool.and_eq_true, storedOk, decide_eq_true_eq] at hv
      obtain ⟨⟨⟨hm1, hd⟩, hk, -⟩, -⟩ := hv
      obtain ⟨⟨_, hum⟩, ⟨_, hwm⟩⟩ := count_map' hm
      have hes := valMap_iff.1 hm1
      refine .map (fun c => by rw [hk, he.1]) (fun x y hx => ?_) (fun x y hx => ?_)
        (typed_of_valTy w d he.2 hd hwm)
      · exact typed_of_valTy u x he.1 (hes _ hx).1 hum
      · exact typed_of_valTy w y he.2 (hes _ hx).2 hwm
    | .IntV _ | .BoolV _ | .UnitV | .CharV _ | .RealV _ _ | .StringV _ | .BVV _ _ _ | .FPV _ _ _ | .RoundingModeV _ | .GenericV _ _ | .TupleV _ | .ClosureV _ _ _ | .SetV _ _ | .BagV _ _ | .ADTV _ _ _ | .PropV _ _ => subst hvv; simp [valTy, baseV] at hv
  | .BooleanType, v, _, hv, _, _, _, _ => .prim rfl (prim_of_baseV rfl (by cases v <;> simp_all [valTy]))
  | .UnitType, v, _, hv, _, _, _, _ => .prim rfl (prim_of_baseV rfl (by cases v <;> simp_all [valTy]))
  | .CharType, v, _, hv, _, _, _, _ => .prim rfl (prim_of_baseV rfl (by cases v <;> simp_all [valTy]))
  | .RoundingModeType, v, _, hv, _, _, _, _ =>
    .prim rfl (prim_of_baseV rfl (by cases v <;> simp_all [valTy]))
  | .BVType _ _, v, _, hv, _, _, _, _ => .prim rfl (prim_of_baseV rfl (by cases v <;> simp_all [valTy]))
  | .FPType _ _, v, _, hv, _, _, _, _ => .prim rfl (prim_of_baseV rfl (by cases v <;> simp_all [valTy]))
  | .IntegerType, _, _, _, _, _, _, hm | .RealType, _, _, _, _, _, _, hm
  | .StringType, _, _, _, _, _, _, hm | .TypeParameter _, _, _, _, _, _, _, hm
  | .BagType _, _, _, _, _, _, _, hm | .FunctionType _ _, _, _, _, _, _, _, hm
  | .RefinementType _ _ _, _, _, _, _, _, _, hm | .PropType, _, _, _, _, _, _, hm
  | .PiType _ _, _, _, _, _, _, _, hm | .SigmaType _ _, _, _, _, _, _, _, hm => by
    simp [count_upto] at hm
termination_by T v => (sizeOf v, sizeOf T)
decreasing_by
  all_goals simp_wf
  all_goals apply Prod.Lex.left
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem hx; omega)
    | (have := List.sizeOf_lt_of_mem hx; simp only [MapEntry.MapEntry.sizeOf_spec] at this; omega)

/-- `typed_of_valTy` position by position. -/
theorem typedL_of_valTys : ∀ (Ts : List Ty) (vs : List Value), erase_all Ts = Ts →
    valTys cs ss Ts vs = true → ∀ {j c m : Int}, count_product ss cs j c Ts = some m →
    ValueCount.TypedL ss cs Ts vs
  | [], [], _, _, _, _, _, _ => .nil
  | T :: Ts, v :: vs, he, hv, j, c, m, hm => by
    simp only [erase_all, List.cons.injEq] at he
    rw [valTys] at hv
    simp only [Bool.and_eq_true] at hv
    obtain ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ := count_cons' hm
    exact .cons (typed_of_valTy T v he.1 hv.1 h1) (typedL_of_valTys Ts vs he.2 hv.2 h2)
  | [], _ :: _, _, hv, _, _, _, _ | _ :: _, [], _, hv, _, _, _, _ => by simp [valTys] at hv
termination_by Ts vs => (sizeOf vs, sizeOf Ts)
decreasing_by
  all_goals simp_wf
  all_goals (apply Prod.Lex.left; omega)
end

mutual
/-- The types of `plainTy` without plain sorts hold no datatype. -/
theorem adtFree_of_plain_nil {ss : List ADTSort} {bd : Id → Bool} :
    ∀ {T : Ty}, PlainTy.plainTy ss [] bd T = true → adtFree T = true
  | .TupleType Ts, h => by
    rw [PlainTy.plainTy] at h
    rw [adtFree]
    exact adtFrees_of_plain_nil h
  | .SetType T, h => by
    rw [PlainTy.plainTy] at h
    rw [adtFree]
    exact adtFree_of_plain_nil h
  | .MapType K V, h => by
    rw [PlainTy.plainTy, Bool.and_eq_true] at h
    rw [adtFree, adtFree_of_plain_nil h.1, adtFree_of_plain_nil h.2, Bool.and_self]
  | .ADTType s Ts, h => by simp [PlainTy.plainTy] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .TypeParameter _, _ | .BagType _, _
  | .FunctionType _ _, _ | .RefinementType _ _ _, _ | .PropType, _ | .PiType _ _, _
  | .SigmaType _ _, _ => by simp [adtFree]
/-- `adtFree_of_plain_nil` of each type. -/
theorem adtFrees_of_plain_nil {ss : List ADTSort} {bd : Id → Bool} :
    ∀ {Ts : List Ty}, PlainTy.plainTys ss [] bd Ts = true → adtFrees Ts = true
  | [], _ => rfl
  | T :: Ts, h => by
    rw [PlainTy.plainTys, Bool.and_eq_true] at h
    rw [adtFrees, adtFree_of_plain_nil h.1, adtFrees_of_plain_nil h.2, Bool.and_self]
end

/-- **The program counts the values of a plain type**: its sorts have constructors, or the type
holds no datatype. -/
theorem plain_count_ok {P : Program} {K : Ty} (h : PlainTy.Plain P K) :
    SortsInhabited (pSs P) (pCs P) ∨ adtFree K = true := by
  by_cases hS : PlainTy.plainSorts (pCs P) (pSs P) = []
  · right
    simp only [PlainTy.Plain, hS] at h
    exact adtFree_of_plain_nil h
  · left
    unfold PlainTy.plainSorts at hS
    dsimp only at hS
    split at hS
    · rename_i hc
      exact sortsInhabitedB_sound (Bool.and_eq_true_iff.mp hc).1
    · exact absurd rfl hS

end Counts

end Inox.BagInput.PlainCount
