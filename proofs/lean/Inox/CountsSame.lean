/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.CountBridge
public import Inox.ExprEq
public import Inox.KeysInf
import all Inox.Semantics

@[expose] public section

/-!
# Two programs with alike sorts count the values of every type alike

`keys_cover` counts the values of the type of the keys of two maps (`bounded_count`) with the
sorts and constructors of the program. Where a program is lowered to another one that keeps the
types of the values (the lowering of quotients keeps the key types of maps), the two count the
keys alike when they count each sort alike: `sameCounts` decides that each sort is one that
neither program counts (`noCount`), or one that both unfold with the same type parameters, with
the constructors of the sort of the same types of fields in the same order (`sameSort`). The names
of the constructors don't matter, as `count_upto` doesn't read them.

`count_same` concludes that the two programs count the values of every type alike at every depth,
`boundedCount_same` at the depth that is always deep enough, and `sameCounts_keys` as
`keys_cover` counts them.
-/

namespace Inox.CountsSame

open Inox.Semantics

/-- The lists of lists of types are equal. -/
def tyssBeq : List (List Ty) → List (List Ty) → Bool
  | [], [] => true
  | ts :: tss, us :: uss => tysBeq ts us && tyssBeq tss uss
  | _, _ => false
where
  tysBeq : List Ty → List Ty → Bool
    | [], [] => true
    | t :: ts, u :: us => Inox.tyBeq t u && tysBeq ts us
    | _, _ => false

theorem tyssBeq_eq : ∀ {a b : List (List Ty)}, tyssBeq a b = true → a = b
  | [], [], _ => rfl
  | ts :: tss, us :: uss, h => by
    simp only [tyssBeq, Bool.and_eq_true] at h
    rw [tysBeq_eq h.1, tyssBeq_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [tyssBeq] at h
where
  tysBeq_eq : ∀ {a b : List Ty}, tyssBeq.tysBeq a b = true → a = b
    | [], [], _ => rfl
    | t :: ts, u :: us, h => by
      simp only [tyssBeq.tysBeq, Bool.and_eq_true] at h
      rw [Inox.tyBeq_eq t u h.1, tysBeq_eq h.2]
    | [], _ :: _, h | _ :: _, [], h => by simp [tyssBeq.tysBeq] at h

/-- The programs of sorts `ss`, `ss'` and constructors `cs`, `cs'` count the values of the sort `s`
alike: neither counts them, or both unfold it with the same type parameters, and its constructors
have the same types of fields in the same order. -/
def sameSort (ss : List ADTSort) (cs : List Constructor) (ss' : List ADTSort)
    (cs' : List Constructor) (s : Id) : Bool :=
  (noCount ss cs s && noCount ss' cs' s) ||
    (decide (countView ss' s = countView ss s) &&
      tyssBeq ((sortCtors cs' s).map ctorTypes) ((sortCtors cs s).map ctorTypes))

/-- Every sort of either program is of `sameSort`. -/
def sameCounts (ss : List ADTSort) (cs : List Constructor) (ss' : List ADTSort)
    (cs' : List Constructor) : Bool :=
  (sort_ids ss ++ sort_ids ss').all (sameSort ss cs ss' cs')

/-- `sameCounts` of the sorts and constructors of two programs. -/
def sameCountsP : Program → Program → Bool
  | .Program _ cs ss _ _ _, .Program _ cs' ss' _ _ _ => sameCounts ss cs ss' cs'

theorem sameSort_of_not_mem {ss : List ADTSort} {cs : List Constructor} {ss' : List ADTSort}
    {cs' : List Constructor} {s : Id} (h : s ∉ sort_ids ss) (h' : s ∉ sort_ids ss') :
    sameSort ss cs ss' cs' s = true := by
  simp [sameSort, noCount, countView_none h, countView_none h']

/-- Every sort is of `sameSort` where `sameCounts` holds. -/
theorem sameCounts_sameSort {ss : List ADTSort} {cs : List Constructor} {ss' : List ADTSort}
    {cs' : List Constructor} (h : sameCounts ss cs ss' cs' = true) (s : Id) :
    sameSort ss cs ss' cs' s = true := by
  simp only [sameCounts, List.all_eq_true] at h
  by_cases hs : s ∈ sort_ids ss
  · exact h s (List.mem_append_left _ hs)
  by_cases hs' : s ∈ sort_ids ss'
  · exact h s (List.mem_append_right _ hs')
  exact sameSort_of_not_mem hs hs'

section
variable {ss : List ADTSort} {cs : List Constructor} {ss' : List ADTSort} {cs' : List Constructor}

theorem mem_sortCtors {xs : List Constructor} {s : Id} {x : Constructor} (h : x ∈ sortCtors xs s) :
    ctorSortId x = s := by
  simp only [sortCtors, List.mem_filter, decide_eq_true_eq] at h; exact h.2

mutual
/-- The two programs count the values of every type alike, at every depth. -/
theorem count_same (H : ∀ s, sameSort ss cs ss' cs' s = true) (k c : Int) :
    ∀ t : Ty, count_upto ss' cs' k c t = count_upto ss cs k c t
  | .TupleType ts => by rw [count_upto, count_upto]; exact count_product_same H k c ts
  | .SetType u => by rw [count_upto, count_upto, count_same H k c u]
  | .MapType u w => by rw [count_upto, count_upto, count_same H k c u, count_same H k c w]
  | .ADTType s tps => by
    have hs := H s
    simp only [sameSort, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
    rcases hs with ⟨h0, h1⟩ | ⟨hv, hc⟩
    · rw [count_noCount h1, count_noCount h0]
    · rw [count_upto, count_upto]
      cases hl : lookup_sort ss s with
      | Ok srt =>
        obtain ⟨i, tparams, inv, eq⟩ := srt
        cases eq with
        | some q =>
          have hv' : countView ss' s = none := by rw [hv]; simp [countView, hl]
          simp only [countView] at hv'
          split at hv' <;> simp_all
        | none =>
          have hv' : countView ss' s = some tparams := by rw [hv]; simp [countView, hl]
          simp only [countView] at hv'
          split at hv'
          · next i' tparams' inv' hl' =>
            cases hv'
            rw [hl']
            simp only
            rw [count_ctors_filter, count_ctors_filter (ss := ss)]
            exact count_ctors_same H k c s _ _ _ (tyssBeq_eq hc) (fun _ hx => mem_sortCtors hx)
              (fun _ hx => mem_sortCtors hx)
          · cases hv'
      | Stuck =>
        have hv' : countView ss' s = none := by rw [hv]; simp [countView, hl]
        simp only [countView] at hv'
        split at hv' <;> simp_all
      | OutOfFuel =>
        have hv' : countView ss' s = none := by rw [hv]; simp [countView, hl]
        simp only [countView] at hv'
        split at hv' <;> simp_all
  | .BagType _ | .RefinementType _ _ _ | .FunctionType _ _ | .PiType _ _ | .SigmaType _ _
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .PropType => by
    simp [count_upto]
termination_by t => (k.toNat, 2, sizeOf t)

theorem count_product_same (H : ∀ s, sameSort ss cs ss' cs' s = true) (k c : Int) :
    ∀ ts : List Ty, count_product ss' cs' k c ts = count_product ss cs k c ts
  | [] => by rw [count_product, count_product]
  | t :: ts => by
    rw [count_product, count_product, count_same H k c t, count_product_same H k c ts]
termination_by ts => (k.toNat, 2, sizeOf ts)

theorem count_ctors_same (H : ∀ s, sameSort ss cs ss' cs' s = true) (k c : Int) (s : Id)
    (σ : List Param) : ∀ (xs' xs : List Constructor), xs'.map ctorTypes = xs.map ctorTypes →
      (∀ x ∈ xs', ctorSortId x = s) → (∀ x ∈ xs, ctorSortId x = s) →
      count_ctors ss' cs' k c s σ xs' = count_ctors ss cs k c s σ xs
  | [], [], _, _, _ => by
    rw [count_ctors.eq_def, count_ctors.eq_def]
  | .Constructor i' s' fs' :: xs', .Constructor i s2 fs :: xs, hm, hs', hs => by
    simp only [List.map_cons, List.cons.injEq, ctorTypes] at hm
    have e' : s' = s := hs' _ List.mem_cons_self
    have e : s2 = s := hs _ List.mem_cons_self
    rw [count_ctors.eq_def, count_ctors.eq_def (xs := .Constructor i s2 fs :: xs)]
    by_cases hk : k ≤ 0
    · simp [hk]
    simp only [hk, ↓reduceDIte, e, e']
    rw [count_ctors_same H k c s σ xs' xs hm.2 (fun x hx => hs' x (List.mem_cons_of_mem _ hx))
      (fun x hx => hs x (List.mem_cons_of_mem _ hx))]
    rw [hm.1, count_product_same H (k - 1) c]
  | [], _ :: _, hm, _, _ | _ :: _, [], hm, _, _ => by simp at hm
termination_by xs' => (k.toNat, 1, sizeOf xs')
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; simp; omega)
end

theorem noCount_any (Q : List ADTSort) (D : List Constructor) (s : Id) :
    noCount Q D s = ((countView Q s).isNone ||
      ((sortCtors D s).map ctorTypes).any fun ts => ts.any countlessField) := by
  simp [noCount, List.any_map, Function.comp_def]

/-- The two programs agree on the sorts that `count_upto` may count. -/
theorem noCount_same (H : ∀ s, sameSort ss cs ss' cs' s = true) (s : Id) :
    noCount ss' cs' s = noCount ss cs s := by
  have hs := H s
  simp only [sameSort, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  rcases hs with ⟨h0, h1⟩ | ⟨hv, hc⟩
  · rw [h0, h1]
  · rw [noCount_any, noCount_any, hv, tyssBeq_eq hc]

theorem ctorsDepth_filter {Q : List ADTSort} {C : List Constructor} {D : Id → Option Nat} {s : Id} :
    ∀ xs : List Constructor, ctorsDepth Q C D s xs = ctorsDepth Q C D s (sortCtors xs s)
  | [] => rfl
  | .Constructor i s2 fs :: xs => by
    by_cases hs : s2 = s
    · have hf : sortCtors (.Constructor i s2 fs :: xs) s = .Constructor i s2 fs :: sortCtors xs s := by
        simp [sortCtors, ctorSortId, hs]
      rw [hf]; simp only [ctorsDepth, hs, ↓reduceIte]; rw [ctorsDepth_filter xs]
    · have hf : sortCtors (.Constructor i s2 fs :: xs) s = sortCtors xs s := by
        simp [sortCtors, ctorSortId, hs]
      rw [hf]; simp only [ctorsDepth, hs, ↓reduceIte]; exact ctorsDepth_filter xs

variable {D D' : Id → Option Nat}

mutual
/-- The two programs give a type the same depth, where they agree on the depths of the sorts that
may be counted. -/
theorem keyDepth_same (H : ∀ s, sameSort ss cs ss' cs' s = true)
    (hD : ∀ s, noCount ss cs s = false → D' s = D s) :
    ∀ t : Ty, keyDepth ss' cs' D' t = keyDepth ss cs D t
  | .TupleType ts => by simp only [keyDepth]; exact keysDepth_same H hD ts
  | .SetType u => by simp only [keyDepth]; exact keyDepth_same H hD u
  | .MapType u w => by simp only [keyDepth]; rw [keyDepth_same H hD u, keyDepth_same H hD w]
  | .ADTType s ts => by
    simp only [keyDepth, noCount_same H s]
    by_cases hn : noCount ss cs s = true
    · simp only [hn, ↓reduceIte]
    · simp only [hn, ↓reduceIte, Bool.false_eq_true]
      rw [hD s (by simpa using hn), keysDepth_same H hD ts]
  | .RefinementType _ u _ => by simp only [keyDepth]; exact keyDepth_same H hD u
  | .SigmaType ps u => by
    simp only [keyDepth]; rw [paramsKeyDepth_same H hD ps, keyDepth_same H hD u]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .BagType _
  | .FunctionType _ _ | .PropType | .PiType _ _ => by simp only [keyDepth]
theorem keysDepth_same (H : ∀ s, sameSort ss cs ss' cs' s = true)
    (hD : ∀ s, noCount ss cs s = false → D' s = D s) :
    ∀ ts : List Ty, keysDepth ss' cs' D' ts = keysDepth ss cs D ts
  | [] => by simp only [keysDepth]
  | t :: ts => by simp only [keysDepth]; rw [keyDepth_same H hD t, keysDepth_same H hD ts]
theorem paramsKeyDepth_same (H : ∀ s, sameSort ss cs ss' cs' s = true)
    (hD : ∀ s, noCount ss cs s = false → D' s = D s) :
    ∀ ps : List Param, paramsKeyDepth ss' cs' D' ps = paramsKeyDepth ss cs D ps
  | [] => by simp only [paramsKeyDepth]
  | .Param _ t :: ps => by
    simp only [paramsKeyDepth]; rw [keyDepth_same H hD t, paramsKeyDepth_same H hD ps]
end

theorem ctorsDepth_same (H : ∀ s, sameSort ss cs ss' cs' s = true)
    (hD : ∀ s, noCount ss cs s = false → D' s = D s) (s : Id) :
    ∀ (xs' xs : List Constructor), xs'.map ctorTypes = xs.map ctorTypes →
      (∀ x ∈ xs', ctorSortId x = s) → (∀ x ∈ xs, ctorSortId x = s) →
      ctorsDepth ss' cs' D' s xs' = ctorsDepth ss cs D s xs
  | [], [], _, _, _ => rfl
  | .Constructor i' s' fs' :: xs', .Constructor i s2 fs :: xs, hm, hs', hs => by
    simp only [List.map_cons, List.cons.injEq, ctorTypes] at hm
    have e' : s' = s := hs' _ List.mem_cons_self
    have e : s2 = s := hs _ List.mem_cons_self
    simp only [ctorsDepth, e, e', ↓reduceIte]
    rw [hm.1, keysDepth_same H hD, ctorsDepth_same H hD s xs' xs hm.2
      (fun x hx => hs' x (List.mem_cons_of_mem _ hx)) (fun x hx => hs x (List.mem_cons_of_mem _ hx))]
  | [], _ :: _, hm, _, _ | _ :: _, [], hm, _, _ => by simp at hm

/-- The two programs iterate the depths of the sorts that may be counted alike. -/
theorem iterDepths_same (H : ∀ s, sameSort ss cs ss' cs' s = true) :
    ∀ n s, noCount ss cs s = false → iterDepths ss' cs' n s = iterDepths ss cs n s
  | 0, _, _ => rfl
  | n + 1, s, hn => by
    simp only [iterDepths, stepDepths]
    have hs := H s
    simp only [sameSort, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hn,
      Bool.false_and, Bool.false_eq_true, false_or] at hs
    rw [ctorsDepth_filter, ctorsDepth_filter (Q := ss),
      ctorsDepth_same H (iterDepths_same H n) s _ _ (tyssBeq_eq hs.2)
        (fun _ hx => mem_sortCtors hx) (fun _ hx => mem_sortCtors hx)]

/-- The two programs give the sorts that may be counted the same depths. -/
theorem sortDepths_same (H : ∀ s, sameSort ss cs ss' cs' s = true) (s : Id)
    (hn : noCount ss cs s = false) : sortDepths ss' cs' s = sortDepths ss cs s := by
  have hn' : noCount ss' cs' s = false := by rw [noCount_same H s, hn]
  rw [sortDepths_fixed (ss := ss') (cs := cs') (ss.length + ss'.length + 1) (by omega) s hn',
    iterDepths_same H _ s hn,
    ← sortDepths_fixed (ss := ss) (cs := cs) (ss.length + ss'.length + 1) (by omega) s hn]

/-- The two programs count the values of every type alike at the depth that is always deep
enough. -/
theorem boundedCount_same (H : ∀ s, sameSort ss cs ss' cs' s = true) (c : Int) (t : Ty) :
    boundedCount ss' cs' c t = boundedCount ss cs c t := by
  simp only [boundedCount]
  rw [keyDepth_same H (fun s hn => sortDepths_same H s hn)]
  cases keyDepth ss cs (sortDepths ss cs) t with
  | none => rfl
  | some d => exact count_same H _ c t

end

/-- Where `sameCounts` holds, the two programs count the values of every type alike, as
`keys_cover` counts them. -/
theorem sameCounts_count {ss : List ADTSort} {cs : List Constructor} {ss' : List ADTSort}
    {cs' : List Constructor} (h : sameCounts ss cs ss' cs' = true) (c : Int) (t : Ty) :
    bounded_count ss' cs' c t = bounded_count ss cs c t := by
  rw [bounded_count_eq, bounded_count_eq, boundedCount_same (sameCounts_sameSort h)]

/-- Where `sameCountsP` holds of two programs, `keys_cover` counts the keys of every type alike in
both. -/
theorem sameCounts_keys {Ps P : Program} (h : sameCountsP Ps P = true) (t : Ty) :
    match Ps, P with
    | .Program _ cs ss _ _ _, .Program _ cs' ss' _ _ _ =>
      ∀ c, bounded_count ss' cs' c t = bounded_count ss cs c t := by
  cases Ps; cases P
  exact fun c => sameCounts_count h c t

/-- Where `sameCountsP` holds of two programs, they count a type as infinite alike. -/
theorem sameCounts_keysInf {Ps P : Program} (h : sameCountsP Ps P = true) (t : Ty) :
    keysInf P t = keysInf Ps t := by
  cases Ps; cases P
  simp only [keysInf]
  rw [sameCounts_count h]

end Inox.CountsSame
