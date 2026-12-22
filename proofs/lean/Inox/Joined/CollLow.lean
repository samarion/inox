/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Down
import Inox.Joined.ClassLower
import Inox.Joined.ExtTy
import Inox.Lowered.SameLow

/-!
# Lowering the results of function values

`lowerR` lowers the results of function values in their normal form for the equality of the
semantics (`canonD`), so that equal results are one value of Logos. The results of the types that
`resOk` accepts are related to what they are lowered to by the kind of their type (`resKind`), at
every nesting of tuples, sets and maps: a set by its members, a map by its lookups; and results of
one class are lowered to one value (`resOk_csame`).
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (OfTy OfTys lookup_ctor_mem)
open Inox.Encoded (IsPrim)

variable {cd : Ty → Value → Int}

/-! ## Values without function values and without collections -/

mutual
/-- A plain value holds no function values. -/
theorem noClo_of_plain : ∀ {v : Value}, Plain v → has_closure v = false
  | .TupleV _, h | .ADTV _ _ _, h => by
    simp only [Plain, has_closure] at h ⊢
    exact noClos_of_plains h
  | .ClosureV _ _ _, h | .SetV _ _, h | .MapV _ _ _ _, h | .BagV _ _, h | .PropV _ _, h => by
    simp [Plain] at h
  | .IntV _, _ | .BoolV _, _ | .UnitV, _ | .CharV _, _ | .RealV _ _, _
  | .StringV _, _ | .BVV _ _ _, _ | .FPV _ _ _, _ | .RoundingModeV _, _ | .GenericV _ _, _ => by
    simp [has_closure]
/-- `noClo_of_plain` of each value. -/
theorem noClos_of_plains : ∀ {vs : List Value}, Plains vs → any_has_closure vs = false
  | [], _ => by simp [any_has_closure]
  | _ :: _, ⟨h1, h2⟩ => by
    simp only [any_has_closure, Bool.or_eq_false_iff]
    exact ⟨noClo_of_plain h1, noClos_of_plains h2⟩
end

mutual
/-- A value without collections outside closures and without function values is plain. -/
theorem plain_of_noColl : ∀ {v : Value}, NoColl v → has_closure v = false → Plain v
  | .TupleV _, h, hc | .ADTV _ _ _, h, hc => by
    simp only [NoColl, has_closure, Plain] at h hc ⊢
    exact plains_of_noColls h hc
  | .ClosureV _ _ _, _, hc => by simp [has_closure] at hc
  | .SetV _ _, h, _ | .MapV _ _ _ _, h, _ | .BagV _ _, h, _ | .PropV _ _, h, _ => by
    simp [NoColl] at h
  | .IntV _, _, _ | .BoolV _, _, _ | .UnitV, _, _ | .CharV _, _, _ | .RealV _ _, _, _
  | .StringV _, _, _ | .BVV _ _ _, _, _ | .FPV _ _ _, _, _ | .RoundingModeV _, _, _ | .GenericV _ _, _, _ => by
    simp [Plain]
/-- `plain_of_noColl` of each value. -/
theorem plains_of_noColls : ∀ {vs : List Value}, NoColls vs → any_has_closure vs = false →
    Plains vs
  | [], _, _ => trivial
  | _ :: _, ⟨h1, h2⟩, hc => by
    simp only [any_has_closure, Bool.or_eq_false_iff] at hc
    exact ⟨plain_of_noColl h1 hc.1, plains_of_noColls h2 hc.2⟩
end

theorem forall_of_ofTys {cs : List Constructor} {ss : List ADTSort} :
    ∀ {vs : List Value} {Ts : List Ty}, OfTys cs ss (Ts.map (Param.Param "")) vs →
      List.Forall₂ (fun x T => OfTy cs ss T x) vs Ts
  | [], [], _ => .nil
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | _ :: _, _ :: _, h => by
    cases h with
    | cons h hs => exact .cons h (forall_of_ofTys hs)

theorem any_has_closure_false : ∀ {vs : List Value}, (∀ x ∈ vs, has_closure x = false) →
    any_has_closure vs = false
  | [], _ => by simp [any_has_closure]
  | x :: xs, h => by
    simp only [any_has_closure, Bool.or_eq_false_iff]
    exact ⟨h x (by simp), any_has_closure_false fun y hy => h y (by simp [hy])⟩

mutual
/-- Values of the types that data maps lower hold no collections outside closures. -/
theorem noColl_fieldTy {D : List Data} {M : List (Ty × Id)} {cs : List Constructor}
    {ss : List ADTSort} {K : Id → Option Id} (hM : dataMapOk cs ss K D M = true) :
    ∀ {T : Ty} {v : Value} {T' : Ty}, OfTy cs ss T v → fieldTyOk M T T' = true → NoColl v
  | _, _, _, .int _, _ | _, _, _, .bool _, _ | _, _, _, .real _, _ => by simp [NoColl]
  | _, _, T', .bv _, h | _, _, T', .char _, h | _, _, T', .unit, h | _, _, T', .fp _ _ _, h
  | _, _, T', .rm _, h | _, _, T', .str _, h | _, _, T', .tparam _ _, h | _, _, T', .fn, h | _, _, T', .pi, h | _, _, T', .sigma _, h
  | _, _, T', .set _ _ _, h | _, _, T', .map _ _ _ _ _ _, h => by
    cases T' <;> first | (simp [fieldTyOk] at h; done) | simp [NoColl]
  | _, _, T', .refine hv, h => noColl_fieldTy hM hv (by rw [fieldTyOk] at h; exact h)
  | _, _, T', @OfTy.adt _ _ c s tps fs vs tparams inv eq hc hs _ hvs vtps he, h => by
    obtain ⟨s', rfl, hm⟩ := fieldTyOk_adt h
    have hd := List.all_eq_true.mp hM _ hm
    simp only [hs] at hd
    have hk := List.all_eq_true.mp hd _ (lookup_ctor_mem hc).1
    simp only [bne_self_eq_false, Bool.false_or] at hk
    split at hk
    · split at hk
      · simp only [Bool.and_eq_true] at hk
        simp only [NoColl]
        exact noColls_fieldsMatch hM hvs hk.2
      · cases hk
    · cases hk
/-- `noColl_fieldTy` of each field. -/
theorem noColls_fieldsMatch {D : List Data} {M : List (Ty × Id)} {cs : List Constructor}
    {ss : List ADTSort} {K : Id → Option Id} (hM : dataMapOk cs ss K D M = true) :
    ∀ {fs : List Param} {vs : List Value} {fs' : List (Id × Ty)}, OfTys cs ss fs vs →
      fieldsMatch M fs fs' = true → NoColls vs
  | _, _, _, .nil, _ => by simp [NoColls]
  | _, _, [], .cons _ _, h => by simp [fieldsMatch] at h
  | _, _, (_, _) :: _, @OfTys.cons _ _ _ T _ _ _ hv hr, h => by
    simp only [fieldsMatch, Bool.and_eq_true, Bool.or_eq_true] at h
    refine ⟨?_, noColls_fieldsMatch hM hr h.2⟩
    rcases h.1 with h1 | ⟨h1, -⟩
    · exact noColl_fieldTy hM hv h1
    · cases T <;> simp [isArrow] at h1 <;> (cases hv; simp [NoColl])
end

mutual
/-- Values of the tuple types that data maps lower hold no collections outside closures. -/
theorem noColl_tupTy {D : List Data} {M : List (Ty × Id)} {cs : List Constructor}
    {ss : List ADTSort} {K : Id → Option Id} (hM : dataMapOk cs ss K D M = true) :
    ∀ {T : Ty} {v : Value} {T' : Ty}, OfTy cs ss T v → tupTyOk D M T T' = true → NoColl v
  | _, _, _, @OfTy.tuple _ _ Ts vs h, hT => by
    obtain ⟨Ts0, Ts', he, rfl, hts, -⟩ := tupTyOk_tup hT
    cases he
    rw [← map_paramTy Ts] at hts
    simp only [NoColl]
    exact noColls_tupTys hM h hts
  | _, _, _, .int .., hT | _, _, _, .bool .., hT | _, _, _, .real .., hT
  | _, _, _, .bv .., hT | _, _, _, .tparam .., hT | _, _, _, .refine .., hT
  | _, _, _, .fn .., hT | _, _, _, .pi .., hT | _, _, _, .sigma .., hT | _, _, _, .set .., hT | _, _, _, .map .., hT
  | _, _, _, .adt .., hT | _, _, _, .char .., hT | _, _, _, .unit, hT
  | _, _, _, .str .., hT | _, _, _, .fp .., hT | _, _, _, .rm .., hT => by
    simp [tupTyOk] at hT
/-- `noColl_tupTy` of each component. -/
theorem noColls_tupTys {D : List Data} {M : List (Ty × Id)} {cs : List Constructor}
    {ss : List ADTSort} {K : Id → Option Id} (hM : dataMapOk cs ss K D M = true) :
    ∀ {fs : List Param} {vs : List Value} {Ts' : List Ty}, OfTys cs ss fs vs →
      tupTysOk D M (fs.map paramTy) Ts' = true → NoColls vs
  | _, _, _, .nil, _ => by simp [NoColls]
  | _, _, [], .cons _ _, h => by simp [tupTysOk] at h
  | _, _, _ :: _, .cons hv hr, h => by
    simp only [List.map_cons, paramTy, tupTysOk, Bool.and_eq_true, Bool.or_eq_true] at h
    refine ⟨?_, noColls_tupTys hM hr h.2⟩
    rcases h.1 with (h1 | h1) | ⟨h1, -⟩
    · exact noColl_fieldTy hM hv h1
    · exact noColl_tupTy hM hv h1
    · obtain ⟨_, _, _, rfl⟩ := ofTy_arrow_clo hv h1
      simp [NoColl]
end

mutual
/-- A value without collections outside closures is lowered as its normal form is. -/
theorem lowerV_canonD (c : Value → Int) (K : Id → Option Id) : ∀ {v : Value}, NoColl v →
    lowerV c K (canonD v) = lowerV c K v
  | .TupleV _, h => by simp only [NoColl] at h; simp only [canonD, lowerV, lowerVs_canonDs c K h]
  | .ADTV _ _ _, h => by simp only [NoColl] at h; simp only [canonD, lowerV, lowerVs_canonDs c K h]
  | .SetV _ _, h | .MapV _ _ _ _, h | .PropV _ _, h | .BagV _ _, h => by simp [NoColl] at h
  | .IntV _, _ | .BoolV _, _ | .UnitV, _ | .CharV _, _ | .RealV _ _, _ | .StringV _, _
  | .BVV _ _ _, _ | .FPV _ _ _, _ | .RoundingModeV _, _ | .GenericV _ _, _ | .ClosureV _ _ _, _ => by simp only [canonD]
/-- `lowerV_canonD` of each value. -/
theorem lowerVs_canonDs (c : Value → Int) (K : Id → Option Id) : ∀ {vs : List Value}, NoColls vs →
    lowerVs c K (canonDs vs) = lowerVs c K vs
  | [], _ => rfl
  | _ :: _, h => by simp only [canonDs, lowerVs, lowerV_canonD c K h.1, lowerVs_canonDs c K h.2]
end

section
variable {cs : List Constructor} {ss : List ADTSort} {K : Id → Option Id}

mutual
/-- A value without collections outside closures is lowered along a type as its normal form is. -/
theorem lowerT_canonD (T : Ty) (v : Value) (h : NoColl v) :
    lowerT cs ss cd K T (canonD v) = lowerT cs ss cd K T v := by
  by_cases hs : lowSpec T v = true
  · match T, v with
    | .RefinementType x T p, v => simp only [lowerT]; exact lowerT_canonD T v h
    | .TupleType Ts, .TupleV vs =>
      simp only [NoColl] at h
      simp only [canonD, lowerT]; rw [lowerTs_canonDs Ts vs h]
    | .SigmaType ps U, .TupleV vs =>
      simp only [NoColl] at h
      simp only [canonD, lowerT]; rw [lowerTs_canonDs _ vs h]
    | .ADTType s tps, .ADTV d t vs =>
      simp only [NoColl] at h
      simp only [canonD, lowerT]
      split
      · rw [lowerTs_canonDs _ vs h]
      · simp only [lowerV, lowerVs_canonDs _ K h]
    | .FunctionType _ _, .ClosureV ps b e | .PiType _ _, .ClosureV ps b e => simp only [canonD]
  · simp only [Bool.not_eq_true] at hs
    have hs' : lowSpec T (canonD v) = false := by
      cases T <;> cases v <;> simp_all [lowSpec, canonD]
    rw [lowerT_dflt hs, lowerT_dflt hs', lowerV_canonD _ K h]
termination_by (sizeOf v, sizeOf T)
decreasing_by all_goals simp_wf; omega
/-- `lowerT_canonD` position by position. -/
theorem lowerTs_canonDs (Ts : List Ty) (vs : List Value) (h : NoColls vs) :
    lowerTs cs ss cd K Ts (canonDs vs) = lowerTs cs ss cd K Ts vs := by
  match Ts, vs with
  | T :: Ts, v :: vs =>
    simp only [canonDs, lowerTs]; rw [lowerT_canonD T v h.1, lowerTs_canonDs Ts vs h.2]
  | [], vs => simp only [lowerTs]; exact lowerVs_canonDs _ K h
  | _ :: _, [] => simp only [canonDs]
termination_by (sizeOf vs, 0)
decreasing_by all_goals simp_wf; omega
end

theorem lowerIn_canonD {τ : List (Id × Id)} (T : Ty) {v : Value} (h : NoColl v) :
    lowerIn cs ss cd K τ T (canonD v) = lowerIn cs ss cd K τ T v := by
  cases hw : wrapTy τ T with
  | none => rw [lowerIn_none hw, lowerIn_none hw, lowerT_canonD T v h]
  | some c =>
    simp only [lowerIn, hw]
    have h' := lowerT_canonD (cs := cs) (ss := ss) (cd := cd) (K := K) T v h
    cases v <;> first | exact h' | simp_all [NoColl, canonD]

end

/-! ## Values with the same normal form are lowered alike -/

mutual
/-- What a value without collections outside closures is lowered to, every value with its normal
form is. -/
theorem vr_same {K : Id → Option Id} {C : Codes} : ∀ {v a v' : Value}, VR K C v a → NoColl v →
    canonD v = canonD v' → VR K C v' a
  | .TupleV _, _, v', .tuple hs, hN, h => by
    cases v' <;> simp only [canonD, reduceCtorEq, Value.TupleV.injEq] at h
    exact .tuple (vrs_same hs hN h)
  | .ADTV _ _ _, _, v', .adt hc hs, hN, h => by
    cases v' <;> simp only [canonD, reduceCtorEq, Value.ADTV.injEq, true_and] at h
    obtain ⟨rfl, h⟩ := h
    exact .adt hc (vrs_same hs hN h)
  | .SetV _ _, _, _, _, hN, _ | .MapV _ _ _ _, _, _, _, hN, _ | .PropV _ _, _, _, _, hN, _
  | .BagV _ _, _, _, _, hN, _ => by simp [NoColl] at hN
  | .IntV _, _, v', hr, _, h | .BoolV _, _, v', hr, _, h | .UnitV, _, v', hr, _, h
  | .CharV _, _, v', hr, _, h | .RealV _ _, _, v', hr, _, h | .StringV _, _, v', hr, _, h
  | .BVV _ _ _, _, v', hr, _, h | .FPV _ _ _, _, v', hr, _, h
  | .RoundingModeV _, _, v', hr, _, h | .GenericV _ _, _, v', hr, _, h | .ClosureV _ _ _, _, v', hr, _, h => by
    cases v' <;> simp only [canonD, reduceCtorEq] at h
    first | exact hr | (rw [← h]; exact hr)
/-- `vr_same` position by position. -/
theorem vrs_same {K : Id → Option Id} {C : Codes} : ∀ {vs as vs' : List Value}, VRs K C vs as →
    NoColls vs → canonDs vs = canonDs vs' → VRs K C vs' as
  | _, _, vs', .nil, _, h => by cases vs' <;> simp [canonDs] at h; exact .nil
  | _, _, vs', .cons hr hs, hN, h => by
    cases vs' <;> simp only [canonDs, reduceCtorEq, List.cons.injEq] at h
    exact .cons (vr_same hr hN.1 h.1) (vrs_same hs hN.2 h.2)
end

/-- The values of datatypes that `v`, an element of the kind `e`, holds have no collections. -/
def DataNC : EK → Value → Prop
  | .data _, v => NoColl v
  | .set e, .SetV _ xs => ∀ x ∈ xs, DataNC e x
  | _, _ => True

theorem isPrim_of_ofV {p : PK} {x : Value} (h : p.ofV x) : IsPrim x = true := by
  have := eqPrim_of_ofV h
  cases x <;> simp_all [Inox.Simplified.eqPrim, IsPrim]

/-- What an element is lowered to, every value with its normal form is. -/
theorem ve_same {K : Id → Option Id} {C : Codes} (e : EK) : ∀ {v a v' : Value}, VE K C e v a →
    DataNC e v → canonD v = canonD v' → VE K C e v' a := by
  induction e with
  | prim p =>
    rintro v a v' ⟨hp, rfl⟩ - h
    have hi := isPrim_of_ofV hp
    rw [canonD_prim hi] at h
    have : v' = a := by
      subst h
      cases v' <;> simp_all [IsPrim, canonD]
    subst this
    exact ⟨hp, rfl⟩
  | wrap c =>
    rintro v a v' ⟨i, tps, rfl, rfl⟩ - h
    cases v' <;> simp only [canonD, reduceCtorEq] at h
    cases h
    exact ⟨_, _, rfl, rfl⟩
  | data s => exact fun hr hN h => vr_same hr hN h
  | set e ih =>
    intro v a v' hr hN h
    cases v <;> cases a <;> simp only [VE] at hr
    cases v' <;> try (simp only [canonD, reduceCtorEq] at h; done)
    obtain ⟨h1, h2⟩ := canonD_set_eq.mp h
    simp only [DataNC] at hN
    simp only [VE]
    refine ⟨fun y hy => ?_, fun a ha => ?_⟩
    · obtain ⟨x, hx, he⟩ := h2 y hy
      obtain ⟨a, ha, hr⟩ := hr.1 x hx
      exact ⟨a, ha, ih hr (hN x hx) he⟩
    · obtain ⟨x, hx, hr⟩ := hr.2 a ha
      obtain ⟨y, hy, he⟩ := h1 x hx
      exact ⟨y, hy, ih hr (hN x hx) he.symm⟩

/-! ## Maps in their normal form -/

theorem filter_eq_single {α β : Type} [DecidableEq β] {f : α → β} : ∀ {l : List α}, (l.map f).Nodup →
    ∀ {n}, n ∈ l → l.filter (fun e => decide (f e = f n)) = [n]
  | a :: l, h, n, hn => by
    simp only [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hn with rfl | hn
    · have : l.filter (fun e => decide (f e = f n)) = [] := by
        simp only [List.filter_eq_nil_iff, decide_eq_true_eq]
        exact fun e he hf => h.1 (hf ▸ List.mem_map_of_mem he)
      simp [this]
    · have hne : f a ≠ f n := fun e => h.1 (e ▸ List.mem_map_of_mem hn)
      simp [hne, filter_eq_single h.2 hn]

/-- What `fa` says of a value of the kind `e`: it is lowered to `l` of its normal form, and holds
no function values, and its values of datatypes no collections. -/
def Low (K : Id → Option Id) (C : Codes) (e : EK) (l : Value → Value) (x : Value) : Prop :=
  VE K C e x (l (canonD x)) ∧ has_closure x = false ∧ DataNC e x

open Classical in
/-- A map is related, by its lookups, to the entries of its normal form, lowered by `la` and
`lb`. -/
theorem vk_mmap_canon {K : Id → Option Id} {C : Codes} {CT : DCodes} {k w : EK}
    {la lb : Value → Value} {t u t' u' : Ty} {es : List MapEntry} {d : Value}
    (fe : ∀ a b, MapEntry.MapEntry a b ∈ es → Low K C k la a ∧ Low K C w lb b)
    (fd : Low K C w lb d) :
    VK K C (.mmap k w) (.MapV t u es d) (.MapV t' u'
      ((sortE (mapNF (canonDE es) (canonD d))).map fun e =>
        .MapEntry (la (entryKey e)) (lb (entryVal e))) (lb (canonD d))) CT := by
  generalize hN : sortE (mapNF (canonDE es) (canonD d)) = N
  have hNn : (N.map entryKey).Nodup := by
    rw [← hN]
    exact ((sortE_perm _).map _).nodup_iff.mpr (mapNF_nodup _ _)
  have hNm : ∀ κ x, MapEntry.MapEntry κ x ∈ N ↔ lookupC (canonDE es) κ (canonD d) = x ∧ x ≠ canonD d :=
    fun κ x => by rw [← hN, (sortE_perm _).mem_iff, mem_mapNF]
  -- the first entry of the class of the key of each entry of the normal form
  have hf : ∀ n ∈ N, ∃ f, (keyCls (entryKey n) es).head? = some f ∧ f ∈ es ∧
      canonD (entryKey f) = entryKey n ∧ canonD (entryVal f) = entryVal n := by
    rintro ⟨κ, x⟩ hn
    obtain ⟨hl, hx⟩ := (hNm κ x).mp hn
    rw [lookupC_cls] at hl
    simp only [entryKey, entryVal]
    cases hc : (keyCls κ es).head? with
    | none => simp only [clsVal, hc, Option.elim] at hl; exact absurd hl.symm hx
    | some f =>
      have hm := mem_keyCls.mp (List.mem_of_mem_head? hc)
      exact ⟨f, rfl, hm.1, hm.2, by simpa only [clsVal, hc, Option.elim, entryVal] using hl⟩
  let g : MapEntry → MapEntry := fun n => ((keyCls (entryKey n) es).head?).getD n
  have hg : ∀ n ∈ N, g n ∈ es ∧ canonD (entryKey (g n)) = entryKey n ∧
      canonD (entryVal (g n)) = entryVal n ∧ clsVal d (keyCls (entryKey n) es) = entryVal (g n) := by
    intro n hn
    obtain ⟨f, h1, h2, h3, h4⟩ := hf n hn
    have : g n = f := by simp only [g, h1, Option.getD_some]
    rw [this]
    exact ⟨h2, h3, h4, by simp only [clsVal, h1, Option.elim]⟩
  have hsub : N.map g ⊆ es := fun e he => by
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp he
    exact (hg n hn).1
  have hent : ∀ n ∈ N, Low K C k la (entryKey (g n)) ∧ Low K C w lb (entryVal (g n)) := fun n hn =>
    fe _ _ (mapEntry_eta (g n) ▸ (hg n hn).1)
  simp only [VK]
  refine ⟨fd.1, N.map g, hsub, fun v => ?_, ?_, .inr ⟨?_, .noClo fd.2.1⟩⟩
  · have hcl : keyCls v (N.map g) = (N.filter fun n => decide (entryKey n = v)).map g := by
      simp only [keyCls, List.filter_map]
      congr 1
      refine List.filter_congr fun n hn => ?_
      simp only [Function.comp, (hg n hn).2.1]
    rw [hcl]
    by_cases hv : ∃ n ∈ N, entryKey n = v
    · obtain ⟨n, hn, rfl⟩ := hv
      rw [filter_eq_single hNn hn]
      simp only [List.map_cons, List.map_nil, List.tail_cons, List.nil_subset, and_true]
      rw [(hg n hn).2.2.2]
      exact entUp_refl _
    · have : N.filter (fun n => decide (entryKey n = v)) = [] := by
        simp only [List.filter_eq_nil_iff, decide_eq_true_eq]
        exact fun n hn he => hv ⟨n, hn, he⟩
      rw [this]
      simp only [List.map_nil, List.tail_nil, List.nil_subset, and_true]
      have hd : canonD d = canonD (clsVal d (keyCls v es)) := by
        rw [← lookupC_cls]
        by_contra hne
        exact hv ⟨_, (hNm v _).mpr ⟨rfl, Ne.symm hne⟩, rfl⟩
      have hb : has_closure (clsVal d (keyCls v es)) = false := by
        simp only [clsVal]
        cases hc : (keyCls v es).head? with
        | none => exact fd.2.1
        | some f =>
          exact (fe _ _ (mapEntry_eta f ▸ (mem_keyCls.mp (List.mem_of_mem_head? hc)).1)).2.2.1
      exact ⟨fun r hr => ve_same w hr fd.2.2 hd, .inr fun r _ => .noClo hb⟩
  · clear hN hNn hNm hf hsub
    induction N with
    | nil => trivial
    | cons n N ih =>
      obtain ⟨h1, h2⟩ := hent n (.head _)
      obtain ⟨-, h3, h4, -⟩ := hg n (.head _)
      simp only [List.map_cons]
      rw [mapEntry_eta (g n)]
      refine ⟨?_, ?_, ih (fun n hn => hg n (.tail _ hn)) fun n hn => hent n (.tail _ hn)⟩
      · rw [← h3]; exact h1.1
      · rw [← h4]; exact h2.1
  · clear hN hNn hNm hf hsub
    induction N with
    | nil => trivial
    | cons n N ih =>
      simp only [List.map_cons]
      rw [mapEntry_eta (g n)]
      exact ⟨trivial, .noClo (hent n (.head _)).2.2.1,
        ih (fun n hn => hg n (.tail _ hn)) fun n hn => hent n (.tail _ hn)⟩

/-! ## The elements of sets and maps -/

section Results
variable {D : List Data} {M : List (Ty × Id)} {cs : List Constructor} {ss : List ADTSort}
  {K : Id → Option Id} {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
  {C : Codes} {τ τs : List (Id × Id)} {ds : Id → Bool} {fo : Ty → Bool}

open Classical in
/-- The elements of the kinds of `ekOf` are lowered, in their normal form, to what their kind
relates them to. -/
theorem el_low (hM : dataMapOk cs ss K D M = true) (hC : ∀ T v, ∃ B, C (cd T v) = some B ∧ B v)
    (hDs : ∀ s, ds s = true → fieldTyOk M (.ADTType s []) (.ADTType (lowData M s) []) = true)
    (hNC : ∀ s, ds s = true → ∀ x, OfTy cs ss (.ADTType s []) x → has_closure x = false) :
    ∀ {E : Ty} {e : EK}, ekOf τ ds E = some e → ∀ {x : Value}, OfTy cs ss E x →
      Low K C e (lowC cs ss cd K τ τs M E) x
  | .IntegerType, e, he, x, hx => by
    cases he; cases hx
    exact ⟨⟨⟨_, rfl⟩, by simp [lowC, canonD, lowerIn, wrapTy, lowerT, lowerV]⟩, by simp [has_closure],
      trivial⟩
  | .BooleanType, e, he, x, hx => by
    cases he; cases hx
    exact ⟨⟨⟨_, rfl⟩, by simp [lowC, canonD, lowerIn, wrapTy, lowerT, lowerV]⟩, by simp [has_closure],
      trivial⟩
  | .RealType, e, he, x, hx => by
    cases he; cases hx
    exact ⟨⟨⟨_, _, rfl⟩, by simp [lowC, canonD, lowerIn, wrapTy, lowerT, lowerV]⟩,
      by simp [has_closure], trivial⟩
  | .StringType, e, he, x, hx => by
    cases he; cases hx
    exact ⟨⟨⟨_, rfl⟩, by simp [lowC, canonD, lowerIn, wrapTy, lowerT, lowerV]⟩, by simp [has_closure],
      trivial⟩
  | .BVType sg w, e, he, x, hx => by
    cases sg <;> simp only [ekOf, reduceCtorEq] at he
    split at he <;> cases he
    cases hx
    exact ⟨⟨⟨_, rfl⟩, by simp [lowC, canonD, lowerIn, wrapTy, lowerT, lowerV]⟩, by simp [has_closure],
      trivial⟩
  | .TypeParameter a, e, he, x, hx => by
    simp only [ekOf, Option.map_eq_some_iff] at he
    obtain ⟨c, hc, rfl⟩ := he
    cases hx
    exact ⟨⟨_, [], rfl, by simp [lowC, canonD, lowerIn, wrapTy, hc]⟩, by simp [has_closure], trivial⟩
  | .ADTType s Us, e, he, x, hx => by
    cases Us with
    | cons _ _ => simp [ekOf] at he
    | nil =>
      simp only [ekOf] at he
      split at he <;> cases he
      next hds =>
      have hf := hDs s hds
      have hN := noColl_fieldTy hM hx hf
      refine ⟨?_, hNC s hds x hx, hN⟩
      simp only [lowC, VE]
      rw [lowerIn_canonD _ hN, lowerIn_none (by simp [wrapTy])]
      exact (lower_tyL hM hC hx hf (lowerT_low cs ss cd K (.ADTType s []) x)).1
  | .SetType E, e, he, x, hx => by
    simp only [ekOf, Option.map_eq_some_iff] at he
    obtain ⟨e, he, rfl⟩ := he
    cases hx with
    | set hxs _ _ =>
    have ih := fun x hx => el_low hM hC hDs hNC he (hxs x hx)
    refine ⟨?_, by simp [has_closure], fun x hx => (ih x hx).2.2⟩
    simp only [canonD, lowC, VE, canonDs_eq_map]
    refine ⟨fun x hx => ⟨_, List.mem_map_of_mem (mem_sortV.mpr (List.mem_dedup.mpr
      (List.mem_map_of_mem hx))), (ih x hx).1⟩, fun y hy => ?_⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp (mem_sortV.mp hz))
    exact ⟨x, hx, (ih x hx).1⟩
  | .UnitType, _, he, _, _ | .CharType, _, he, _, _ | .FPType _ _, _, he, _, _
  | .RoundingModeType, _, he, _, _ | .TupleType _, _, he, _, _ | .BagType _, _, he, _, _
  | .MapType _ _, _, he, _, _ | .FunctionType _ _, _, he, _, _ | .PropType, _, he, _, _
  | .RefinementType _ _ _, _, he, _, _ | .PiType _ _, _, he, _, _
  | .SigmaType _ _, _, he, _, _ => by simp [ekOf] at he

/-- The elements of the kinds of `ekOf` are of their kinds, where the values of the datatypes of
`ds` are of theirs. -/
theorem el_has (hDk : ∀ s, ds s = true → ∀ x, OfTy cs ss (.ADTType s []) x → Has T Cd (.data s) x) :
    ∀ {E : Ty} {e : EK}, ekOf τ ds E = some e → ∀ {x : Value}, OfTy cs ss E x → Has T Cd e.lk x
  | .IntegerType, e, he, x, hx => by cases he; cases hx; exact .int _
  | .BooleanType, e, he, x, hx => by cases he; cases hx; exact .bool _
  | .RealType, e, he, x, hx => by
    cases he
    cases hx with
    | real h => obtain ⟨q, rfl, rfl⟩ := h; exact .real (rat_canon q)
  | .StringType, e, he, x, hx => by cases he; cases hx with | str h => exact .str h
  | .BVType sg w, e, he, x, hx => by
    cases sg <;> simp only [ekOf, reduceCtorEq] at he
    split at he <;> cases he
    cases hx with | bv h => exact .bv h
  | .TypeParameter a, e, he, x, hx => by
    simp only [ekOf, Option.map_eq_some_iff] at he
    obtain ⟨c, hc, rfl⟩ := he
    cases hx; exact .wrap _
  | .ADTType s Us, e, he, x, hx => by
    cases Us with
    | cons _ _ => simp [ekOf] at he
    | nil =>
      simp only [ekOf] at he
      split at he <;> cases he
      next hds => exact hDk s hds x hx
  | .SetType E, e, he, x, hx => by
    simp only [ekOf, Option.map_eq_some_iff] at he
    obtain ⟨e, he, rfl⟩ := he
    cases hx with
    | set hxs hA hn =>
    have ih := fun x hx => el_has hDk he (hxs x hx)
    exact .mset ih (EK.storedOk_erase (ekOf_storedOk he) hA) (EK.distinct_of_ofTy ih hn)
  | .UnitType, _, he, _, _ | .CharType, _, he, _, _ | .FPType _ _, _, he, _, _
  | .RoundingModeType, _, he, _, _ | .TupleType _, _, he, _, _ | .BagType _, _, he, _, _
  | .MapType _ _, _, he, _, _ | .FunctionType _ _, _, he, _, _ | .PropType, _, he, _, _
  | .RefinementType _ _ _, _, he, _, _ | .PiType _ _, _, he, _, _
  | .SigmaType _ _, _, he, _, _ => by simp [ekOf] at he

open Classical in
/-- The elements of the types of `ekTyOk` are lowered to values of the lowered type. -/
theorem el_hasV (hM : dataMapOk cs ss K D M = true) (hF : FoData D)
    (hDs : ∀ s, ds s = true → fieldTyOk M (.ADTType s []) (.ADTType (lowData M s) []) = true) :
    ∀ {E : Ty} {e : EK}, ekOf τ ds E = some e → ekTyOk D τ τs M E = true → ∀ {x : Value},
      OfTy cs ss E x → HasV D (lowC cs ss cd K τ τs M E (canonD x)) (lowTy τs M E)
  | .IntegerType, e, he, _, x, hx => by
    cases hx; simp [lowC, canonD, lowerIn, wrapTy, lowerT, lowerV, HasV, lowTy]
  | .BooleanType, e, he, _, x, hx => by
    cases hx; simp [lowC, canonD, lowerIn, wrapTy, lowerT, lowerV, HasV, lowTy]
  | .RealType, e, he, _, x, hx => by
    cases hx with
    | real h => simpa [lowC, canonD, lowerIn, wrapTy, lowerT, lowerV, HasV, lowTy] using h
  | .StringType, e, he, _, x, hx => by
    cases hx with
    | str h => simpa [lowC, canonD, lowerIn, wrapTy, lowerT, lowerV, HasV, lowTy] using h
  | .BVType sg w, e, he, _, x, hx => by
    cases sg <;> simp only [ekOf, reduceCtorEq] at he
    cases hx with
    | bv h => simpa [lowC, canonD, lowerIn, wrapTy, lowerT, lowerV, HasV, lowTy] using h
  | .TypeParameter a, e, he, hel, x, hx => by
    simp only [ekTyOk] at hel
    split at hel
    · next c s hc hs =>
      simp only [Bool.and_eq_true] at hel
      cases hx with
      | tparam _ i =>
      simp only [lowC, canonD, lowerIn, wrapTy, hc, lowTy, hs]
      exact wrapOk_hasV hel.1.1 i
    · cases hel
  | .ADTType s Us, e, he, _, x, hx => by
    cases Us with
    | cons _ _ => simp [ekOf] at he
    | nil =>
      simp only [ekOf] at he
      split at he <;> cases he
      next hds =>
      have hf := hDs s hds
      simp only [lowC, lowTy]
      rw [lowerIn_canonD _ (noColl_fieldTy hM hx hf), lowerIn_none (by simp [wrapTy])]
      exact (lower_tyL (C := fun _ => some fun _ => True) hM (fun _ _ => ⟨_, rfl, trivial⟩) hx hf
        (lowerT_low cs ss cd K (.ADTType s []) x)).2
  | .SetType E, e, he, hel, x, hx => by
    simp only [ekOf, Option.map_eq_some_iff] at he
    obtain ⟨e, he, rfl⟩ := he
    simp only [ekTyOk] at hel
    cases hx with
    | set hxs _ _ =>
    simp only [canonD, lowC, lowTy, canonDs_eq_map]
    refine hasV_set_of' (erase_frag (ek_frag hF hel)) (ek_frag hF hel) (.inl (ek_eqTy hF hel))
      fun y hy => ?_
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp (mem_sortV.mp hz))
    exact el_hasV hM hF hDs he hel (hxs x hx)
  | .UnitType, _, he, _, _, _ | .CharType, _, he, _, _, _ | .FPType _ _, _, he, _, _, _
  | .RoundingModeType, _, he, _, _, _ | .TupleType _, _, he, _, _, _ | .BagType _, _, he, _, _, _
  | .MapType _ _, _, he, _, _, _ | .FunctionType _ _, _, he, _, _, _ | .PropType, _, he, _, _, _
  | .RefinementType _ _ _, _, he, _, _, _ | .PiType _ _, _, he, _, _, _
  | .SigmaType _ _, _, he, _, _, _ => by simp [ekOf] at he

/-! ## Results -/

theorem smTyOk_set {E T' : Ty} (h : smTyOk D τ τs ds M (.SetType E) T' = true) :
    ∃ e, ekOf τ ds E = some e ∧ ekTyOk D τ τs M E = true ∧ T' = .SetType (lowTy τs M E) := by
  simp only [smTyOk, Bool.and_eq_true] at h
  obtain ⟨⟨hk, hty⟩, hel⟩ := h
  cases Inox.Lowered.tyEq_eq _ _ _ hty
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (show (ekOf τ ds E).isSome = true by
    simpa [smKind] using hk)
  exact ⟨e, he, hel, rfl⟩

theorem smTyOk_map {A B T' : Ty} (h : smTyOk D τ τs ds M (.MapType A B) T' = true) :
    ∃ k w, ekOf τ ds A = some k ∧ ekOf τ ds B = some w ∧ ekTyOk D τ τs M A = true ∧
      ekTyOk D τ τs M B = true ∧ infSort (trT D (lowTy τs M A)) = true ∧
      T' = .MapType (lowTy τs M A) (lowTy τs M B) := by
  simp only [smTyOk, Bool.and_eq_true] at h
  obtain ⟨⟨hk, hty⟩, ⟨hA, hB⟩, hinf⟩ := h
  cases Inox.Lowered.tyEq_eq _ _ _ hty
  simp only [smKind] at hk
  split at hk
  · next k w hka hwb => exact ⟨k, w, hka, hwb, hA, hB, hinf, rfl⟩
  · cases hk

/-- A function value is lowered to a code of it. -/
theorem clo_vr (hC : ∀ T v, ∃ B, C (cd T v) = some B ∧ B v) (U : Ty) {ps : List Param} {b : Expr}
    {e : Env} (hU : wrapTy τ U = none) :
    ∃ i, lowerIn cs ss cd K τ U (.ClosureV ps b e) = .IntV i ∧ VR K C (.ClosureV ps b e) (.IntV i) := by
  rw [lowerIn_none hU]
  have h := lowerT_low cs ss cd K U (.ClosureV ps b e)
  generalize lowerT cs ss cd K U (.ClosureV ps b e) = w at h
  cases h with
  | clo T =>
    obtain ⟨B, h1, h2⟩ := hC T (.ClosureV ps b e)
    exact ⟨_, rfl, .code h1 h2⟩
  | other hc => exact absurd rfl (hc _ _ _)

mutual
/-- A result of a type that `resOk` accepts, or a component of one, is related by the kind of its
type to what it is lowered to. -/
theorem resTy_vk {CT : DCodes} (hM : dataMapOk cs ss K D M = true)
    (hC : ∀ T v, ∃ B, C (cd T v) = some B ∧ B v)
    (hDs : ∀ s, ds s = true → fieldTyOk M (.ADTType s []) (.ADTType (lowData M s) []) = true)
    (hNC : ∀ s, ds s = true → ∀ x, OfTy cs ss (.ADTType s []) x → has_closure x = false) :
    ∀ (U T' : Ty) {r : Value}, resTyOk D M τ τs ds fo U T' = true → OfTy cs ss U r →
      VK K C (resKind τ ds U) r (lowC cs ss cd K τ τs M U (canonD r)) CT
  | .SetType E, T', r, h, hr => by
    simp only [resTyOk, Bool.and_eq_true] at h
    obtain ⟨e, he, -, -⟩ := smTyOk_set h.1
    have := (el_low (τ := τ) (τs := τs) hM hC hDs hNC (E := .SetType E) (e := .set e) (by simp [ekOf, he]) hr).1
    simp only [resKind, valK, ekOfB_of_ekOf he]
    cases hr
    simp only [canonD, lowC] at this ⊢
    simpa only [VK, MS, VE] using this
  | .MapType A B, T', r, h, hr => by
    simp only [resTyOk, Bool.and_eq_true] at h
    obtain ⟨k, w, hk, hw, -, -, -, -⟩ := smTyOk_map h.1
    simp only [resKind, valK, ekOfB_of_ekOf hk, ekOfB_of_ekOf hw]
    cases hr with
    | map hk' hw' hd _ _ _ =>
    simp only [canonD, lowC]
    exact vk_mmap_canon (fun a b hm => ⟨el_low hM hC hDs hNC hk (hk' a b hm),
      el_low hM hC hDs hNC hw (hw' a b hm)⟩) (el_low hM hC hDs hNC hw hd)
  | .TupleType Ts, T', r, h, hr => by
    cases T' <;> simp only [resTyOk, Bool.false_eq_true, Bool.and_eq_true] at h
    cases hr with
    | tuple hv =>
    simp only [resKind, canonD, lowC, VK]
    exact resTys_vks hM hC hDs hNC Ts _ h.1 (forall_of_ofTys hv)
  | .RefinementType x T p, T', r, h, hr => by
    simp only [resTyOk] at h
    cases hr with
    | refine hv =>
    simp only [resKind, lowC]
    exact resTy_vk hM hC hDs hNC T T' h hv
  | .ADTType s Us, T', r, h, hr => by
    simp only [resTyOk] at h
    have hv : VR K C r (lowC cs ss cd K τ τs M (.ADTType s Us) (canonD r)) := by
      simp only [lowC]
      rw [lowerIn_canonD _ (noColl_fieldTy hM hr h), lowerIn_none (by simp [wrapTy])]
      exact (lower_tyL hM hC hr h (lowerT_low _ _ _ _ _ _)).1
    simp only [resKind]
    split
    · next hs =>
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hs
      obtain ⟨rfl, hs⟩ := hs
      exact vk_of_vr_df rfl hv (.inr (.noClo (hNC s hs r hr)))
    · simpa only [VK] using hv
  | .TypeParameter a, T', r, h, hr => by
    simp only [resTyOk] at h
    split at h
    · next c hc =>
      cases hr
      simp only [resKind, valK, hc, lowC, canonD, lowerIn, wrapTy, VK]
      exact ⟨_, [], rfl, rfl⟩
    · cases h
  | .FunctionType As B, T', r, h, hr => by
    obtain ⟨ps, b, e, rfl⟩ := ofTy_arrow_clo hr rfl
    obtain ⟨i, h1, h2⟩ := clo_vr (cs := cs) (ss := ss) (K := K) (τ := τ) hC (.FunctionType As B)
      (ps := ps) (b := b) (e := e) rfl
    simp only [resKind, valK, lowC, canonD, h1, VK]
    exact h2
  | .PiType As B, T', r, h, hr => by
    obtain ⟨ps, b, e, rfl⟩ := ofTy_arrow_clo hr rfl
    obtain ⟨i, h1, h2⟩ := clo_vr (cs := cs) (ss := ss) (K := K) (τ := τ) hC (.PiType As B)
      (ps := ps) (b := b) (e := e) rfl
    simp only [resKind, valK, lowC, canonD, h1, VK]
    exact h2
  | .IntegerType, T', r, h, hr | .BooleanType, T', r, h, hr | .RealType, T', r, h, hr
  | .StringType, T', r, h, hr => by
    cases hr
    simp only [resKind, valK, lowC, canonD, lowerIn, wrapTy, lowerT, lowerV, VK]
    exact .prim rfl
  | .BVType sg w, T', r, h, hr => by
    cases sg <;> cases hr <;>
      simp only [resKind, valK, lowC, canonD, lowerIn, wrapTy, lowerT, lowerV, VK, ↓reduceIte,
        Bool.false_eq_true]
    · exact .prim rfl
    · exact ⟨_, rfl, rfl⟩
  | .CharType, T', r, h, hr | .UnitType, T', r, h, hr | .FPType _ _, T', r, h, hr
  | .RoundingModeType, T', r, h, hr => by
    cases hr
    simp [resKind, valK, lowC, canonD, lowerIn, wrapTy, lowerT, lowerV, VK]
  | .BagType _, T', r, h, _ | .PropType, T', r, h, _ | .SigmaType _ _, T', r, h, _ => by
    simp [resTyOk, isConvTy] at h
/-- `resTy_vk` position by position. -/
theorem resTys_vks {CT : DCodes} (hM : dataMapOk cs ss K D M = true)
    (hC : ∀ T v, ∃ B, C (cd T v) = some B ∧ B v)
    (hDs : ∀ s, ds s = true → fieldTyOk M (.ADTType s []) (.ADTType (lowData M s) []) = true)
    (hNC : ∀ s, ds s = true → ∀ x, OfTy cs ss (.ADTType s []) x → has_closure x = false) :
    ∀ (Us Ts' : List Ty) {rs : List Value}, resTysOk D M τ τs ds fo Us Ts' = true →
      List.Forall₂ (fun v T => OfTy cs ss T v) rs Us →
      VKs K C (resKinds τ ds Us) rs (lowCs cs ss cd K τ τs M Us (canonDs rs)) CT
  | [], _, _, _, .nil => by simp [resKinds, canonDs, lowCs, lowerVs, VKs]
  | _ :: _, [], _, h, _ => by simp [resTysOk] at h
  | U :: Us, T' :: Ts', _, h, .cons h1 hr => by
    simp only [resTysOk, Bool.and_eq_true] at h
    simp only [resKinds, canonDs, lowCs, VKs]
    exact ⟨resTy_vk hM hC hDs hNC U T' h.1 h1, resTys_vks hM hC hDs hNC Us Ts' h.2 hr⟩
end

mutual
/-- A result of a type that `resOk` accepts, or a component of one, is of the kind of its type. -/
theorem resTy_has (hDk : ∀ s, ds s = true → ∀ x, OfTy cs ss (.ADTType s []) x → Has T Cd (.data s) x) :
    ∀ (U T' : Ty) {r : Value}, resTyOk D M τ τs ds fo U T' = true → OfTy cs ss U r →
      Has T Cd (resKind τ ds U) r
  | .SetType E, T', r, h, hr => by
    simp only [resTyOk, Bool.and_eq_true] at h
    obtain ⟨e, he, -, -⟩ := smTyOk_set h.1
    have := el_has (T := T) (Cd := Cd) hDk (E := .SetType E) (e := .set e) (τ := τ)
      (by simp [ekOf, he]) hr
    simpa only [resKind, valK, ekOfB_of_ekOf he, EK.lk] using this
  | .MapType A B, T', r, h, hr => by
    simp only [resTyOk, Bool.and_eq_true] at h
    obtain ⟨k, w, hk, hw, -, -, -, -⟩ := smTyOk_map h.1
    simp only [resKind, valK, ekOfB_of_ekOf hk, ekOfB_of_ekOf hw]
    cases hr with
    | map hk' hw' hd hek' hew' hn' =>
    have fa := fun a b hm => el_has (T := T) (Cd := Cd) hDk hk (hk' a b hm)
    exact .mmap fa (fun a b hm => el_has hDk hw (hw' a b hm)) (el_has hDk hw hd)
      (EK.storedOk_erase (ekOf_storedOk hk) hek') (EK.storedOk_erase (ekOf_storedOk hw) hew')
      (EK.distinct_of_ofTy (fun a ha => by
        obtain ⟨b, hm⟩ := entryKeys_mem ha
        exact fa a b hm) hn')
  | .TupleType Ts, T', r, h, hr => by
    cases T' <;> simp only [resTyOk, Bool.false_eq_true, Bool.and_eq_true] at h
    cases hr with
    | tuple hv =>
    simp only [resKind]
    exact resTys_has hDk Ts _ h.1 (forall_of_ofTys hv)
  | .RefinementType x U p, T', r, h, hr => by
    simp only [resTyOk] at h
    cases hr with
    | refine hv => simp only [resKind]; exact resTy_has hDk U T' h hv
  | .ADTType s Us, T', r, h, hr => by
    simp only [resKind]
    split
    · next hs =>
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hs
      obtain ⟨rfl, hs⟩ := hs
      exact hDk s hs r hr
    · exact .any _
  | .TypeParameter a, T', r, h, hr => by
    simp only [resTyOk] at h
    split at h
    · next c hc => cases hr; simp only [resKind, valK, hc]; exact .wrap _
    · cases h
  | .FunctionType As B, T', r, h, hr | .PiType As B, T', r, h, hr => by
    simp only [resKind, valK]; exact .any _
  | .IntegerType, T', r, h, hr => by cases hr; exact .int _
  | .BooleanType, T', r, h, hr => by cases hr; exact .bool _
  | .RealType, T', r, h, hr => by
    cases hr with
    | real h => obtain ⟨q, rfl, rfl⟩ := h; exact .real (rat_canon q)
  | .StringType, T', r, h, hr => by cases hr with | str h => exact .str h
  | .BVType sg w, T', r, h, hr => by
    cases sg <;> cases hr with
    | bv h => first | exact .bv h | exact .sbv h
  | .CharType, T', r, h, hr => by cases hr with | char h => exact .char h
  | .UnitType, T', r, h, hr => by cases hr; exact .unit
  | .FPType _ _, T', r, h, hr => by cases hr with | fp h h' => exact .fp h h'
  | .RoundingModeType, T', r, h, hr => by cases hr; exact .rm _
  | .BagType _, T', r, h, _ | .PropType, T', r, h, _ | .SigmaType _ _, T', r, h, _ => by
    simp [resTyOk, isConvTy] at h
/-- `resTy_has` position by position. -/
theorem resTys_has (hDk : ∀ s, ds s = true → ∀ x, OfTy cs ss (.ADTType s []) x → Has T Cd (.data s) x) :
    ∀ (Us Ts' : List Ty) {rs : List Value}, resTysOk D M τ τs ds fo Us Ts' = true →
      List.Forall₂ (fun v T => OfTy cs ss T v) rs Us → Has T Cd (.tuple (resKinds τ ds Us)) (.TupleV rs)
  | [], _, _, _, .nil => .tupleNil
  | _ :: _, [], _, h, _ => by simp [resTysOk] at h
  | U :: Us, T' :: Ts', _, h, .cons h1 hr => by
    simp only [resTysOk, Bool.and_eq_true] at h
    exact .tupleCons (resTy_has hDk U T' h.1 h1) (resTys_has hDk Us Ts' h.2 hr)
end

mutual
/-- A result of the type `U` that `resOk` takes to `T'`, or a component of one, is lowered to a
value of `T'`. -/
theorem resTy_hasV (hM : dataMapOk cs ss K D M = true) (hF : FoData D)
    (hDs : ∀ s, ds s = true → fieldTyOk M (.ADTType s []) (.ADTType (lowData M s) []) = true) :
    ∀ (U T' : Ty) {r : Value}, resTyOk D M τ τs ds fo U T' = true → OfTy cs ss U r →
      HasV D (lowC cs ss cd K τ τs M U (canonD r)) T'
  | .SetType E, T', r, h, hr => by
    simp only [resTyOk, Bool.and_eq_true] at h
    obtain ⟨e, he, hel, rfl⟩ := smTyOk_set h.1
    exact el_hasV hM hF hDs (E := .SetType E) (e := .set e) (by simp [ekOf, he])
      (by simpa only [ekTyOk] using hel) hr
  | .MapType A B, T', r, h, hr => by
    simp only [resTyOk, Bool.and_eq_true] at h
    obtain ⟨k, w, hk, hw, hA, hB, hinf, rfl⟩ := smTyOk_map h.1
    cases hr with
    | @map _ _ t u es d hk' hw' hd _ _ _ =>
    simp only [canonD, lowC]
    refine hasV_map_of' (erase_frag (ek_frag hF hA)) (erase_frag (ek_frag hF hB))
      (ek_frag hF hA) (ek_frag hF hB) (infSort_finite hinf) (ek_eqTy hF hA) (ek_eqTy hF hB)
      (el_hasV hM hF hDs hw hB hd) fun en hm => ?_
    obtain ⟨⟨κ, x⟩, hn, rfl⟩ := List.mem_map.mp hm; clear hm
    replace hn := (sortE_perm _).mem_iff.mp hn
    obtain ⟨hl, hx⟩ := (mem_mapNF (δ := canonD d)).mp hn
    rw [lookupC_cls] at hl
    cases hc : (keyCls κ es).head? with
    | none => simp only [clsVal, hc, Option.elim] at hl; exact absurd hl.symm hx
    | some f =>
      obtain ⟨a, b⟩ := f
      obtain ⟨hf, ha⟩ := mem_keyCls.mp (List.mem_of_mem_head? hc)
      simp only [clsVal, hc, Option.elim, entryVal] at hl
      simp only [entryKey] at ha
      subst ha hl
      exact ⟨el_hasV hM hF hDs hk hA (hk' a b hf), el_hasV hM hF hDs hw hB (hw' a b hf)⟩
  | .TupleType Ts, T', r, h, hr => by
    cases T' <;> simp only [resTyOk, Bool.false_eq_true, Bool.and_eq_true] at h
    cases hr with
    | tuple hv =>
    have := resTys_hasV hM hF hDs Ts _ h.1 (forall_of_ofTys hv)
    simp only [canonD, lowC, HasV, FragTy]
    exact ⟨⟨hasVs_fragTys this, h.2⟩, this⟩
  | .RefinementType x T p, T', r, h, hr => by
    simp only [resTyOk] at h
    cases hr with
    | refine hv => simp only [lowC]; exact resTy_hasV hM hF hDs T T' h hv
  | .ADTType s Us, T', r, h, hr => by
    simp only [resTyOk] at h
    simp only [lowC]
    rw [lowerIn_canonD _ (noColl_fieldTy hM hr h), lowerIn_none (by simp [wrapTy])]
    exact (lower_tyL (C := fun _ => some fun _ => True) hM (fun _ _ => ⟨_, rfl, trivial⟩) hr h
      (lowerT_low _ _ _ _ _ _)).2
  | .TypeParameter a, T', r, h, hr => by
    simp only [resTyOk] at h
    split at h
    · next c hc =>
      split at h
      · cases hr with
        | tparam _ i =>
        simp only [lowC, canonD, lowerIn, wrapTy, hc]
        exact wrapOk_hasV h i
      · cases h
    · cases h
  | .FunctionType As B, T', r, h, hr => by
    simp only [resTyOk] at h
    cases intTy_of h
    obtain ⟨ps, b, e, rfl⟩ := ofTy_arrow_clo hr rfl
    obtain ⟨i, h1, -⟩ := clo_vr (cs := cs) (ss := ss) (K := K) (τ := τ) (cd := cd)
      (C := fun _ => some fun _ => True) (fun _ _ => ⟨_, rfl, trivial⟩) (.FunctionType As B)
      (ps := ps) (b := b) (e := e) rfl
    simp only [lowC, canonD, h1, HasV]
  | .PiType As B, T', r, h, hr => by
    simp only [resTyOk] at h
    cases intTy_of h
    obtain ⟨ps, b, e, rfl⟩ := ofTy_arrow_clo hr rfl
    obtain ⟨i, h1, -⟩ := clo_vr (cs := cs) (ss := ss) (K := K) (τ := τ) (cd := cd)
      (C := fun _ => some fun _ => True) (fun _ _ => ⟨_, rfl, trivial⟩) (.PiType As B)
      (ps := ps) (b := b) (e := e) rfl
    simp only [lowC, canonD, h1, HasV]
  | .IntegerType, T', r, h, hr | .BooleanType, T', r, h, hr | .RealType, T', r, h, hr
  | .StringType, T', r, h, hr => by
    simp only [resTyOk, isConvTy, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    cases Inox.Lowered.tyEq_eq _ _ _ h.1
    cases hr; simp_all [lowC, canonD, lowerIn, wrapTy, lowerT, lowerV, HasV]
  | .BVType sg w, T', r, h, hr => by
    cases sg <;> simp only [resTyOk, Bool.false_eq_true, ↓reduceIte] at h
    · cases Inox.Lowered.tyEq_eq _ _ _ h
      cases hr with
      | bv h => simpa [lowC, canonD, lowerIn, wrapTy, lowerT, lowerV, HasV] using h
    · cases hr with
      | bv hb =>
      cases T' <;> simp [sbvEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [lowC, canonD, lowerIn, wrapTy, lowerT, lowerV, HasV]; omega
  | .CharType, T', r, h, hr => by
    simp only [resTyOk, isConvTy, ↓reduceIte] at h
    cases hr with
    | char hc =>
    cases T' <;> simp [convEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [lowC, canonD, lowerIn, wrapTy, lowerT, lowerV, HasV]; omega
  | .UnitType, T', r, h, hr => by
    simp only [resTyOk, isConvTy, ↓reduceIte, convEq] at h
    cases hr
    cases T' <;> simp [tupTyOk] at h
    rename_i Ts'
    cases Ts' <;> simp [tupTysOk] at h
    simp [lowC, canonD, lowerIn, wrapTy, lowerT, lowerV, HasV, HasVs, FragTy, FragTys, h]
  | .FPType _ _, T', r, h, hr => by
    simp only [resTyOk, isConvTy, ↓reduceIte] at h
    cases hr with
    | fp hx _ =>
    cases T' <;> simp [convEq] at h
    rcases h with ⟨⟨rfl, rfl⟩, hw⟩
    simp [lowC, canonD, lowerIn, wrapTy, lowerT, lowerV, HasV]; omega
  | .RoundingModeType, T', r, h, hr => by
    simp only [resTyOk, isConvTy, ↓reduceIte] at h
    cases hr with
    | rm m =>
    cases T' <;> simp [convEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [lowC, canonD, lowerIn, wrapTy, lowerT, lowerV, HasV]; cases m <;> decide
  | .BagType _, T', r, h, _ | .PropType, T', r, h, _ | .SigmaType _ _, T', r, h, _ => by
    simp [resTyOk, isConvTy] at h
/-- `resTy_hasV` position by position. -/
theorem resTys_hasV (hM : dataMapOk cs ss K D M = true) (hF : FoData D)
    (hDs : ∀ s, ds s = true → fieldTyOk M (.ADTType s []) (.ADTType (lowData M s) []) = true) :
    ∀ (Us Ts' : List Ty) {rs : List Value}, resTysOk D M τ τs ds fo Us Ts' = true →
      List.Forall₂ (fun v T => OfTy cs ss T v) rs Us →
      HasVs D (lowCs cs ss cd K τ τs M Us (canonDs rs)) Ts'
  | [], [], _, _, .nil => by simp [canonDs, lowCs, lowerVs, HasVs]
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp [resTysOk] at h
  | U :: Us, T' :: Ts', _, h, .cons h1 hr => by
    simp only [resTysOk, Bool.and_eq_true] at h
    simp only [canonDs, lowCs, HasVs]
    exact ⟨resTy_hasV hM hF hDs U T' h.1 h1, resTys_hasV hM hF hDs Us Ts' h.2 hr⟩
end

/-- The result of an application of a function value is lowered to a value of the type that `resOk`
takes the result type to. -/
theorem resOk_lower (hM : dataMapOk cs ss K D M = true) (hF : FoData D)
    (hDs : ∀ s, ds s = true → fieldTyOk M (.ADTType s []) (.ADTType (lowData M s) []) = true)
    {U T' : Ty} (h : resOk D M τ τs ds fo U T' = true) {r : Value} (hr : OfTy cs ss U r) :
    HasV D (lowerR cs ss cd K τ τs M U r) T' := by
  simp only [resOk, Bool.and_eq_true] at h
  exact resTy_hasV hM hF hDs U T' h.2 hr

/-- The result of an application of a function value is of the kind of the result of its type,
and is related by it to its lowering. -/
theorem resOk_vk (hM : dataMapOk cs ss K D M = true)
    (hC : ∀ T v, ∃ B, C (cd T v) = some B ∧ B v)
    (hDs : ∀ s, ds s = true → fieldTyOk M (.ADTType s []) (.ADTType (lowData M s) []) = true)
    (hDk : ∀ s, ds s = true → ∀ x, OfTy cs ss (.ADTType s []) x → Has T Cd (.data s) x)
    (hNC : ∀ s, ds s = true → ∀ x, OfTy cs ss (.ADTType s []) x → has_closure x = false)
    {U T' : Ty} (h : resOk D M τ τs ds fo U T' = true) {CT : DCodes} {r : Value}
    (hr : OfTy cs ss U r) :
    Has T Cd (resKind τ ds U) r ∧
      VK K C (resKind τ ds U) r (lowerR cs ss cd K τ τs M U r) CT := by
  simp only [resOk, Bool.and_eq_true] at h
  exact ⟨resTy_has hDk U T' h.2 hr, resTy_vk hM hC hDs hNC U T' h.2 hr⟩

end Results

/-! ## Results of one class are lowered alike -/

section Class
variable {O : Oracle} {P : Program}

theorem ev_tuple_iff {xs ys : List Value} :
    Inox.Equivalent.EV (.TupleV xs) (.TupleV ys) ↔ Inox.Equivalent.EVs xs ys := by
  rw [Inox.Equivalent.EV, Inox.Equivalent.eqv_iff]
  exact ⟨fun ⟨_, he, h⟩ => by cases he; exact h, fun h => ⟨_, rfl, h⟩⟩

theorem relTs_of_stepLW {Ws : Oracle → Prop} (hm : Ws O) : ∀ {Ts : List Ty} {xs ys : List Value},
    StepLW Ws P Ts xs ys → RelTs (SameW Ws P) Ts xs ys
  | [], _, _, ⟨h1, h2, _⟩ => by
    cases h1 O hm; cases h2 O hm; trivial
  | T :: Ts, xs, ys, ⟨h1, h2, h⟩ => by
    match xs, ys, h1 O hm, h2 O hm with
    | x :: xs, y :: ys, _, _ =>
      have t1 := fun W hW => trl_inv (h1 W hW)
      have t2 := fun W hW => trl_inv (h2 W hW)
      rcases h with h | h
      · have t := fun W hW => trl_inv (h W hW).1
        have t' := fun W hW => trl_inv (h W hW).2
        exact ⟨.step ⟨fun W hW => (t1 W hW).1, fun W hW => (t2 W hW).1,
            .inl fun W hW => ⟨(t W hW).1, (t' W hW).1⟩⟩,
          relTs_of_stepLW hm ⟨fun W hW => (t1 W hW).2, fun W hW => (t2 W hW).2,
            .inl fun W hW => ⟨(t W hW).2, (t' W hW).2⟩⟩⟩
      · simp only [Inox.Equivalent.EVs, equiv_values, Bool.and_eq_true] at h
        exact ⟨.step ⟨fun W hW => (t1 W hW).1, fun W hW => (t2 W hW).1, .inr h.1⟩,
          relTs_of_stepLW hm ⟨fun W hW => (t1 W hW).2, fun W hW => (t2 W hW).2, .inr h.2⟩⟩

theorem relTs_symm {Ws : Oracle → Prop} : ∀ {Ts : List Ty} {xs ys : List Value}, RelTs (SameW Ws P) Ts xs ys →
    RelTs (SameW Ws P) Ts ys xs
  | [], [], [], _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨h, t⟩ => ⟨.symm h, relTs_symm t⟩
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => h.elim

theorem relTs_trans {Ws : Oracle → Prop} : ∀ {Ts : List Ty} {xs ys zs : List Value}, RelTs (SameW Ws P) Ts xs ys →
    RelTs (SameW Ws P) Ts ys zs → RelTs (SameW Ws P) Ts xs zs
  | [], [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, _ :: _, ⟨h, t⟩, ⟨h', t'⟩ => ⟨.trans h h', relTs_trans t t'⟩
  | [], _ :: _, _, _, h, _ | [], [], _ :: _, _, h, _ | _ :: _, [], _, _, h, _
  | _ :: _, _ :: _, [], _, h, _ | [], _, [], _ :: _, _, h | _ :: _, _, _ :: _, [], _, h => h.elim

/-- A map that keeps the steps of a relation keeps its chains. -/
theorem gen_map {α β : Type} {R : α → α → Prop} {S : β → β → Prop} (f : α → β)
    (h : ∀ a b, R a b → S (f a) (f b)) {a b : α} (hg : Inox.Classes.Gen R a b) :
    Inox.Classes.Gen S (f a) (f b) := by
  induction hg with
  | step h1 => exact .step (h _ _ h1)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- Values of a constructor of a sort without an equality of its own, whose fields are of one
class position by position at their types, are of one class. -/
theorem csame_adt {s c : Id} {tps Fs : List Ty} (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs)
    (heq : sortEq (pSs P) s = false) {xs ys : List Value}
    (h : RelTs (CSame O P) (erase_all Fs) xs ys) :
    CSame O P (.ADTType s tps) (.ADTV c tps xs) (.ADTV c tps ys) := by
  have ha : ∀ {W as bs}, TRL W P (erase_all Fs) as bs →
      TR W P (.ADTType s tps) (.ADTV c tps as) (.ADTV c tps bs) := fun h =>
    .adt hF h (by simp [heq]) rfl
  refine gen_map (R := StepLW (World O P) P (erase_all Fs)) (S := CStep O P (.ADTType s tps)) (Value.ADTV c tps) ?_ (gen_of_relTs h)
  rintro as bs ⟨h1, h2, h3⟩
  refine ⟨fun W hW => ha (h1 W hW), fun W hW => ha (h2 W hW),
    h3.imp (fun h W hW => ⟨ha (h W hW).1, ha (h W hW).2⟩) fun h => ?_⟩
  rw [Inox.Equivalent.EV, Inox.Equivalent.eqv_iff]
  exact ⟨bs, rfl, h⟩

/-- Tuples of components of one class position by position are of one class. -/
theorem csame_tuple {Ts : List Ty} {xs ys : List Value} (h : RelTs (CSame O P) Ts xs ys) :
    CSame O P (.TupleType Ts) (.TupleV xs) (.TupleV ys) := by
  refine gen_map (R := StepLW (World O P) P Ts) (S := CStep O P (.TupleType Ts)) Value.TupleV ?_ (gen_of_relTs h)
  rintro as bs ⟨h1, h2, h3⟩
  exact ⟨fun W hW => .tuple (h1 W hW), fun W hW => .tuple (h2 W hW),
    h3.imp (fun h W hW => ⟨.tuple (h W hW).1, .tuple (h W hW).2⟩) ev_tuple_iff.mpr⟩

/-- Tuples of one class are of one class component by component. -/
theorem sameW_tuple_inv {Ws : Oracle → Prop} (hm : Ws O) {Ts : List Ty} {a b : Value} (h : SameW Ws P (.TupleType Ts) a b) :
    ∃ xs ys, a = .TupleV xs ∧ b = .TupleV ys ∧ RelTs (SameW Ws P) Ts xs ys := by
  induction h with
  | step h =>
    obtain ⟨h1, h2, h⟩ := h
    obtain ⟨xs, xs', rfl, he, -⟩ := tr_tuple_cases (h1 O hm)
    cases he
    obtain ⟨ys, ys', rfl, he, -⟩ := tr_tuple_cases (h2 O hm)
    cases he
    refine ⟨xs, ys, rfl, rfl, relTs_of_stepLW hm ⟨fun W hW => tr_tuple_inv (h1 W hW),
      fun W hW => tr_tuple_inv (h2 W hW), ?_⟩⟩
    exact h.imp (fun h W hW => ⟨tr_tuple_inv (h W hW).1, tr_tuple_inv (h W hW).2⟩) ev_tuple_iff.mp
  | symm _ ih =>
    obtain ⟨xs, ys, rfl, rfl, h⟩ := ih
    exact ⟨ys, xs, rfl, rfl, relTs_symm h⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨xs, ys, rfl, rfl, h⟩ := ih1
    obtain ⟨ys', zs, he, rfl, h'⟩ := ih2
    cases he
    exact ⟨xs, zs, rfl, rfl, relTs_trans h h'⟩

theorem csame_tuple_inv {Ts : List Ty} {a b : Value} (h : CSame O P (.TupleType Ts) a b) :
    ∃ xs ys, a = .TupleV xs ∧ b = .TupleV ys ∧ RelTs (CSame O P) Ts xs ys :=
  sameW_tuple_inv world_self h

variable {D : List Data} {M : List (Ty × Id)} {K : Id → Option Id} {τ τs : List (Id × Id)}
  {ds : Id → Bool} {fo : Ty → Bool}

/-- Function values of one class are lowered to one code. -/
theorem lowerR_clo (hC : ClassCd O P cd) {U : Ty} (hU : isArrow U = true) {r : Value} {ps : List Param}
    {b : Expr} {e : Env} (hc : CSame O P (erase U) r (.ClosureV ps b e)) :
    lowerR (pCs P) (pSs P) cd K τ τs M U r = lowerR (pCs P) (pSs P) cd K τ τs M U (.ClosureV ps b e) := by
  have hN : NoColl (.ClosureV ps b e) := by simp [NoColl]
  cases U <;> simp only [isArrow, Bool.false_eq_true] at hU <;>
    simp only [lowerR, lowC] <;>
    rw [lowerIn_canonD _ hN, lowerIn_canonD _ ((noColl_csame hc).mpr hN), lowerIn_csame_cd hC hc hN]

mutual
/-- Results of one class of a type that `resOk` accepts, or components of ones, are lowered to one
value: function values by codes that give those of one class one code, first-order values by their
normal form. -/
theorem resTy_csame (hC : ClassCd O P cd) (hM : dataMapOk (pCs P) (pSs P) K D M = true)
    (hfo : ∀ T, fo T = true → FoTy P (erase T)) :
    ∀ (U T' : Ty) {r r0 : Value}, resTyOk D M τ τs ds fo U T' = true →
      OfTy (pCs P) (pSs P) U r0 → CSame O P (erase U) r r0 →
      lowerR (pCs P) (pSs P) cd K τ τs M U r = lowerR (pCs P) (pSs P) cd K τ τs M U r0
  | .SetType E, T', r, r0, h, _, hc | .MapType A B, T', r, r0, h, _, hc => by
    simp only [resTyOk, Bool.and_eq_true] at h
    simp only [lowerR, csame_fo (hfo _ h.2) hc]
  | .TupleType Ts, T', r, r0, h, hr, hc => by
    cases T' <;> simp only [resTyOk, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [erase] at hc
    obtain ⟨xs, ys, rfl, rfl, hcs⟩ := csame_tuple_inv hc
    cases hr with
    | tuple hr =>
    simp only [lowerR, canonD, lowC, resTys_csame hC hM hfo Ts _ h.1 (forall_of_ofTys hr) hcs]
  | .RefinementType x T p, T', r, r0, h, hr, hc => by
    simp only [resTyOk] at h
    rw [erase_refinement] at hc
    cases hr with
    | refine hr =>
      have := resTy_csame hC hM hfo T T' h hr hc
      simpa only [lowerR, lowC] using this
  | .ADTType s Us, T', r, r0, h, hr, hc => by
    simp only [resTyOk] at h
    have hN := noColl_fieldTy hM hr h
    simp only [lowerR, lowC]
    rw [lowerIn_canonD _ hN, lowerIn_canonD _ ((noColl_csame hc).mpr hN), lowerIn_csame_cd hC hc hN]
  | .FunctionType As B, T', r, r0, h, hr, hc | .PiType As B, T', r, r0, h, hr, hc => by
    obtain ⟨ps, b, e, rfl⟩ := ofTy_arrow_clo hr rfl
    exact lowerR_clo hC rfl hc
  | .IntegerType, _, r, r0, _, _, hc | .BooleanType, _, r, r0, _, _, hc
  | .RealType, _, r, r0, _, _, hc | .StringType, _, r, r0, _, _, hc
  | .CharType, _, r, r0, _, _, hc | .UnitType, _, r, r0, _, _, hc
  | .FPType _ _, _, r, r0, _, _, hc | .RoundingModeType, _, r, r0, _, _, hc
  | .BVType _ _, _, r, r0, _, _, hc | .TypeParameter _, _, r, r0, _, _, hc => by
    simp only [lowerR, csame_fo (by simp [FoTy, erase, foTy]) hc]
  | .BagType _, T', r, r0, h, _, _ | .PropType, T', r, r0, h, _, _
  | .SigmaType _ _, T', r, r0, h, _, _ => by
    simp [resTyOk, isConvTy] at h
/-- `resTy_csame` position by position. -/
theorem resTys_csame (hC : ClassCd O P cd) (hM : dataMapOk (pCs P) (pSs P) K D M = true)
    (hfo : ∀ T, fo T = true → FoTy P (erase T)) :
    ∀ (Us Ts' : List Ty) {rs rs0 : List Value}, resTysOk D M τ τs ds fo Us Ts' = true →
      List.Forall₂ (fun v T => OfTy (pCs P) (pSs P) T v) rs0 Us →
      RelTs (CSame O P) (erase_all Us) rs rs0 →
      lowCs (pCs P) (pSs P) cd K τ τs M Us (canonDs rs) =
        lowCs (pCs P) (pSs P) cd K τ τs M Us (canonDs rs0)
  | [], _, rs, _, _, .nil, h => by
    cases rs with
    | nil => rfl
    | cons _ _ => simp [erase_all, RelTs] at h
  | _ :: _, [], _, _, h, _, _ => by simp [resTysOk] at h
  | U :: Us, T' :: Ts', rs, _, h, .cons h1 hr, hc => by
    simp only [resTysOk, Bool.and_eq_true] at h
    cases rs with
    | nil => simp [erase_all, RelTs] at hc
    | cons r rs =>
      simp only [erase_all, RelTs] at hc
      have := resTy_csame hC hM hfo U T' h.1 h1 hc.1
      simp only [lowerR] at this
      simp only [canonDs, lowCs, this, resTys_csame hC hM hfo Us Ts' h.2 hr hc.2]
end

/-- Results of one class of a type that `resOk` accepts are lowered to one value. -/
theorem resOk_csame (hC : ClassCd O P cd) (hM : dataMapOk (pCs P) (pSs P) K D M = true)
    (hfo : ∀ T, fo T = true → FoTy P (erase T)) {U T' : Ty}
    (h : resOk D M τ τs ds fo U T' = true) {r r0 : Value} (hr : OfTy (pCs P) (pSs P) U r0)
    (hc : CSame O P (erase U) r r0) :
    lowerR (pCs P) (pSs P) cd K τ τs M U r = lowerR (pCs P) (pSs P) cd K τ τs M U r0 := by
  simp only [resOk, Bool.and_eq_true] at h
  exact resTy_csame hC hM hfo U T' h.2 hr hc

end Class

end Inox.Joined
