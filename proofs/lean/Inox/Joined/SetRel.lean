import Inox.Joined.CmpSet

/-!
# Operations on sets matched in any order

`SetRel` matches each element of a set with one of the other: related to it, or without closures
and the same up to the equality. It is what the typed relation says of two sets whose elements are
of a type of `CmpTy` (`tr_setRel`, `setRel_tr`), whatever the order of the elements. Membership,
inclusion and equality give the same results on such sets, and insertion, union, intersection and
difference keep them matched.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes
open Classical

section
variable {O : Oracle} {P : Program}

/-- Values of the type `T` that are related, or the same up to the equality and without closures. -/
def ERel (O : Oracle) (P : Program) (T : Ty) (x y : Value) : Prop :=
  valTy (pCs P) (pSs P) T x = true ∧ valTy (pCs P) (pSs P) T y = true ∧ (TR O P T x y ∨ CE x y)

/-- Each element of a set is matched with one of the other. -/
def SetRel (O : Oracle) (P : Program) (T : Ty) (xs ys : List Value) : Prop :=
  (∀ x ∈ xs, ∃ y ∈ ys, ERel O P T x y) ∧ ∀ y ∈ ys, ∃ x ∈ xs, ERel O P T x y

theorem erel_of_tr {T : Ty} {x y : Value} (h : TR O P T x y) : ERel O P T x y :=
  ⟨tr_valTy h, tr_valTy_r h, .inl h⟩

theorem erel_cf {T : Ty} {x y : Value} (hT : CmpP P T) (h : ERel O P T x y) (hc : cfV x ∨ cfV y) :
    canonD x = canonD y := by
  rcases h.2.2 with h | h
  · exact tr_cf h hT hc
  · exact h.1

theorem erel_has_closure {T : Ty} {x y : Value} (h : ERel O P T x y) :
    has_closure x = has_closure y := by
  rcases h.2.2 with h | h
  · exact tr_has_closure h
  · rw [h.2.1, h.2.2]

theorem setRel_typed {T : Ty} {xs ys : List Value} (h : SetRel O P T xs ys) :
    (∀ x ∈ xs, valTy (pCs P) (pSs P) T x = true) ∧ ∀ y ∈ ys, valTy (pCs P) (pSs P) T y = true :=
  ⟨fun x hx => by obtain ⟨_, _, h⟩ := h.1 x hx; exact h.1,
    fun y hy => by obtain ⟨_, _, h⟩ := h.2 y hy; exact h.2.1⟩

/-- Lists related position by position are matched. -/
theorem tre_setRel : ∀ {T : Ty} {xs ys : List Value}, TRE O P T xs ys → SetRel O P T xs ys
  | _, _, _, .nil => by simp [SetRel]
  | _, _, _, .cons h t => by
    obtain ⟨h1, h2⟩ := tre_setRel t
    constructor
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨_, .head _, erel_of_tr h⟩
      · obtain ⟨y, hy, h⟩ := h1 x hx; exact ⟨y, .tail _ hy, h⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨_, .head _, erel_of_tr h⟩
      · obtain ⟨x, hx, h⟩ := h2 y hy; exact ⟨x, .tail _ hx, h⟩

theorem tre_zip : ∀ {T : Ty} {as bs : List Value}, TRE O P T as bs → ∀ p ∈ as.zip bs, TR O P T p.1 p.2
  | _, _, _, .nil, p, hp => by simp at hp
  | _, _, _, .cons h t, p, hp => by
    rw [List.zip_cons_cons] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h
    · exact tre_zip t p hp

/-- Sets related at a set type are sets of values of the type that are matched. -/
theorem tr_setRel {T : Ty} {u w : Value} (h : TR O P (.SetType T) u w) :
    ∃ t t' xs ys, u = .SetV t xs ∧ w = .SetV t' ys ∧ SetRel O P T xs ys ∧
      storedOk T t xs = true ∧ storedOk T t' ys = true := by
  cases h with
  | base h => simp [baseV] at h
  | set h hok => exact ⟨_, _, _, _, rfl, rfl, tre_setRel h, hok⟩
  | setS _ hx hy h hm hok =>
    refine ⟨_, _, _, _, rfl, rfl, ⟨fun x hxm => ?_, fun y hym => ?_⟩, hok⟩
    · obtain ⟨y, hym, hp⟩ := hm.1 x hxm
      exact ⟨y, hym, valAll_iff.mp hx x hxm, valAll_iff.mp hy y hym, hp.imp (tre_zip h _) id⟩
    · obtain ⟨x, hxm, hp⟩ := hm.2 y hym
      exact ⟨x, hxm, valAll_iff.mp hx x hxm, valAll_iff.mp hy y hym, hp.imp (tre_zip h _) id⟩
  | perm hT ha hb hc =>
    cases u <;> simp only [valTy, baseV, Bool.false_eq_true] at ha
    cases w <;> simp only [valTy, baseV, Bool.false_eq_true] at hb
    simp only [Bool.and_eq_true, valAll_iff] at ha hb
    simp only [foTy] at hT
    obtain ⟨h1, h2⟩ := canonD_set_eq.mp hc
    refine ⟨_, _, _, _, rfl, rfl, ⟨fun x hx => ?_, fun y hy => ?_⟩, ha.2, hb.2⟩
    · obtain ⟨y, hy, h⟩ := h1 x hx
      exact ⟨y, hy, ha.1 x hx, hb.1 y hy, .inr ⟨h.symm, fo_no_closure hT (ha.1 x hx),
        fo_no_closure hT (hb.1 y hy)⟩⟩
    · obtain ⟨x, hx, h⟩ := h2 y hy
      exact ⟨x, hx, ha.1 x hx, hb.1 y hy, .inr ⟨h, fo_no_closure hT (ha.1 x hx),
        fo_no_closure hT (hb.1 y hy)⟩⟩

/-- Sets of matched elements are related, at the types of `CmpTy`. -/
theorem setRel_tr {T t t' : Ty} {xs ys : List Value} (hT : CmpP P T) (h : SetRel O P T xs ys)
    (hok : storedOk T t xs = true ∧ storedOk T t' ys = true) :
    TR O P (.SetType T) (.SetV t xs) (.SetV t' ys) := by
  have hty := setRel_typed h
  have key : ∀ l : List (Value × Value), (∀ p ∈ l, ERel O P T p.1 p.2) →
      ∃ as bs, TRE O P T as bs ∧ ∀ p ∈ l, p ∈ as.zip bs ∨ CE p.1 p.2 := by
    intro l
    induction l with
    | nil => intro _; exact ⟨[], [], .nil, by simp⟩
    | cons p l ih =>
      intro hl
      obtain ⟨as, bs, h1, h2⟩ := ih fun q hq => hl q (.tail _ hq)
      rcases (hl p (.head _)).2.2 with hp | hp
      · refine ⟨p.1 :: as, p.2 :: bs, .cons hp h1, fun q hq => ?_⟩
        rw [List.zip_cons_cons]
        rcases List.mem_cons.mp hq with rfl | hq
        · exact .inl (.head _)
        · exact (h2 q hq).imp (.tail _) id
      · refine ⟨as, bs, h1, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact .inr hp
        · exact h2 q hq
  let f : Value → Value × Value := fun x =>
    if hx : ∃ y ∈ ys, ERel O P T x y then (x, choose hx) else (x, x)
  let g : Value → Value × Value := fun y =>
    if hy : ∃ x ∈ xs, ERel O P T x y then (choose hy, y) else (y, y)
  have hf : ∀ x ∈ xs, (f x).1 = x ∧ (f x).2 ∈ ys ∧ ERel O P T (f x).1 (f x).2 := fun x hx => by
    have hh := h.1 x hx
    simp only [f, dite_eq_left hh, true_and]; exact choose_spec hh
  have hg : ∀ y ∈ ys, (g y).2 = y ∧ (g y).1 ∈ xs ∧ ERel O P T (g y).1 (g y).2 := fun y hy => by
    have hh := h.2 y hy
    simp only [g, dite_eq_left hh, true_and]; exact choose_spec hh
  obtain ⟨as, bs, h1, h2⟩ := key (xs.map f ++ ys.map g) (by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp <;> obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hp
    · exact (hf z hz).2.2
    · exact (hg z hz).2.2)
  refine .setS hT (valAll_iff.mpr hty.1) (valAll_iff.mpr hty.2) h1 ⟨fun x hx => ?_, fun y hy => ?_⟩ hok
  · have := h2 (f x) (List.mem_append_left _ (List.mem_map_of_mem hx))
    have he := (hf x hx).1
    refine ⟨(f x).2, (hf x hx).2.1, this.imp (fun h => ?_) (fun h => by rwa [he] at h)⟩
    rwa [show (x, (f x).2) = f x from Prod.ext he.symm rfl]
  · have := h2 (g y) (List.mem_append_right _ (List.mem_map_of_mem hy))
    have he := (hg y hy).1
    refine ⟨(g y).1, (hg y hy).2.1, this.imp (fun h => ?_) (fun h => by rwa [he] at h)⟩
    rwa [show ((g y).1, y) = g y from Prod.ext rfl he.symm]

/-- What holds of each member of a list from some fuel on holds of all of them from some fuel on. -/
theorem eventually_all {α : Type} {Q : Int → α → Prop} : ∀ {l : List α},
    (∀ x ∈ l, ∃ N, ∀ m, N ≤ m → Q m x) → ∃ N, ∀ m, N ≤ m → ∀ x ∈ l, Q m x
  | [], _ => ⟨0, by simp⟩
  | x :: l, h => by
    obtain ⟨N, hN⟩ := h x (.head _)
    obtain ⟨M, hM⟩ := eventually_all fun y hy => h y (.tail _ hy)
    refine ⟨max N M, fun m hm y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hN m (le_of_max_le_left hm)
    · exact hM m (le_of_max_le_right hm) y hy

variable (hO : O.SoundRest) {n : Int}
include hO

/-! ## Comparisons -/

/-- The equality gives the same results on matched values, if it does on related ones. -/
theorem erel_hv {T : Ty} (hT : CmpP P T) {s : Nat} (HV : HVr O P (TR O P T) n s) :
    HVr O P (ERel O P T) n s := by
  intro a b a' b' hsa hsb ha hb r hr
  by_cases hc : cfV a ∨ cfV b
  · have hc' : cfV a' ∨ cfV b' := hc.imp
      (fun h => (cfV_of_canonD (erel_cf hT ha (.inl h))).mp h)
      (fun h => (cfV_of_canonD (erel_cf hT hb (.inl h))).mp h)
    rw [value_eq_cmp hO hT ha.1 hb.1 hc] at hr; cases hr
    refine ⟨0, _, rfl, fun m _ => ?_⟩
    dsimp only
    rw [value_eq_cmp hO hT ha.2.1 hb.2.1 hc']
    congr 1; rw [decide_eq_decide]
    constructor
    · intro h
      have hb0 : cfV b' := hc'.elim (fun hc => (cfV_of_canonD h).mp hc) id
      rw [erel_cf hT ha (.inr ((cfV_of_canonD h).mpr hb0)), erel_cf hT hb (.inr hb0), h]
    · intro h
      have hb0 : cfV b := hc.elim (fun hc => (cfV_of_canonD h).mp hc) id
      rw [← erel_cf hT ha (.inl ((cfV_of_canonD h).mpr hb0)), ← erel_cf hT hb (.inl hb0), h]
  · have ha' := ha.2.2.resolve_right fun h => hc (.inl (cfV_of_noClo h.2.1))
    have hb' := hb.2.2.resolve_right fun h => hc (.inr (cfV_of_noClo h.2.1))
    exact HV a b a' b' hsa hsb ha' hb' r hr

/-- Membership gives the same results on matched sets and values. -/
theorem contains_setRel {T : Ty} (hT : CmpP P T) {s : Nat} (HV : HVr O P (TR O P T) n s)
    {xs xs' : List Value} {v v' : Value} (hs : ∀ x ∈ xs, sizeOf x < s) (hsv : sizeOf v < s)
    (hx : SetRel O P T xs xs') (hv : ERel O P T v v') :
    ER Eq (O.set_contains P n xs v) (fun m => O.set_contains P m xs' v') := by
  intro r hr
  obtain ⟨h1, h2⟩ := contains_ok hO hr
  cases r with
  | true =>
    obtain ⟨x, hxm, he⟩ := h1 rfl
    obtain ⟨hc, hxv⟩ := value_eq_cf hO hT ((setRel_typed hx).1 x hxm) hv.1 he
    have hcv := (cfV_of_canonD hxv).mp hc
    have hvv := erel_cf hT hv (.inl hcv)
    have hcv' := (cfV_of_canonD hvv).mp hcv
    obtain ⟨x', hxm', hxx⟩ := hx.1 x hxm
    refine ⟨0, _, rfl, fun m _ => ?_⟩
    dsimp only
    rw [set_contains_c hO fun y hy => value_eq_cmp hO hT ((setRel_typed hx).2 y hy) hv.2.1 (.inr hcv')]
    congr 1; rw [decide_eq_true_eq]
    exact ⟨x', hxm', by rw [← erel_cf hT hxx (.inl hc), hxv, hvv]⟩
  | false =>
    obtain ⟨N, hN⟩ := eventually_all (l := xs')
      (Q := fun m x' => O.value_eq P m x' v' = .Ok false) fun x' hxm' => by
        obtain ⟨x, hxm, hxx⟩ := hx.2 x' hxm'
        obtain ⟨N, b, rfl, hN⟩ := erel_hv hO hT HV x v x' v' (hs x hxm) hsv hxx hv _ (h2 rfl x hxm)
        exact ⟨N, hN⟩
    exact ⟨N, _, rfl, fun m hm => contains_false hO (hN m hm)⟩

/-- Inclusion gives the same results on matched sets. -/
theorem subset_setRel {T : Ty} (hT : CmpP P T) {s : Nat} (HV : HVr O P (TR O P T) n s)
    {xs xs' ys ys' : List Value} (hsx : ∀ x ∈ xs, sizeOf x < s) (hsy : ∀ y ∈ ys, sizeOf y < s)
    (hx : SetRel O P T xs xs') (hy : SetRel O P T ys ys') :
    ER Eq (O.subset P n xs ys) (fun m => O.subset P m xs' ys') := by
  intro r hr
  rcases (subset_ok hO).mp hr with ⟨rfl, h⟩ | ⟨rfl, x, hxm, h⟩
  · obtain ⟨N, hN⟩ := eventually_all (l := xs')
      (Q := fun m x' => O.set_contains P m ys' x' = .Ok true) fun x' hxm' => by
        obtain ⟨x, hxm, hxx⟩ := hx.2 x' hxm'
        obtain ⟨N, b, rfl, hN⟩ := contains_setRel hO hT HV hsy (hsx x hxm) hy hxx _ (h x hxm)
        exact ⟨N, hN⟩
    exact ⟨N, _, rfl, fun m hm => (subset_ok hO).mpr (.inl ⟨rfl, hN m hm⟩)⟩
  · obtain ⟨x', hxm', hxx⟩ := hx.1 x hxm
    obtain ⟨N, b, rfl, hN⟩ := contains_setRel hO hT HV hsy (hsx x hxm) hy hxx _ h
    exact ⟨N, _, rfl, fun m hm => (subset_ok hO).mpr (.inr ⟨rfl, x', hxm', hN m hm⟩)⟩

/-- The equality gives the same results on matched sets, if it does on related elements. -/
theorem set_hv {T : Ty} (hT : CmpP P T) {s : Nat} (HV : HVr O P (TR O P T) n s) :
    HVr O P (TR O P (.SetType T)) n (s + 1) := by
  intro a b a' b' hsa hsb ha hb r hr
  obtain ⟨t, t', xs, xs', rfl, rfl, hx, -⟩ := tr_setRel ha
  obtain ⟨u, u', ys, ys', rfl, rfl, hy, -⟩ := tr_setRel hb
  simp only [Value.SetV.sizeOf_spec] at hsa hsb
  have sx : ∀ z ∈ xs, sizeOf z < s := fun z hz => by have := List.sizeOf_lt_of_mem hz; omega
  have sy : ∀ z ∈ ys, sizeOf z < s := fun z hz => by have := List.sizeOf_lt_of_mem hz; omega
  rw [hO.value_eq] at hr; dsimp only at hr
  split at hr
  · rename_i sub heq
    refine absorbV (subset_setRel hO hT HV sx sy hx hy sub heq) ?_
    intro c hc; subst hc
    by_cases hs : sub = true
    · subst hs
      rw [dite_eq_left rfl] at hr
      refine absorbV (subset_setRel hO hT HV sy sx hy hx r hr) ?_
      intro c hc; subst hc
      exact closeV 0 r (fun m _ h2 h1 => by
        dsimp only; rw [hO.value_eq]; simp only [h1, dite_true]; exact h2) rfl
    · rw [dite_eq_right hs] at hr
      exact closeV 0 r (fun m _ h1 => by
        dsimp only; rw [hO.value_eq]; simp only [h1, hs, Bool.false_eq_true, dite_false]
        exact hr) rfl
  · cases hr
  · cases hr

/-! ## Insertion and union -/

omit hO in
/-- `r` holds the elements `xs` and, of the elements `vs`, each one or, for one without closures,
an element without closures that the equality finds the same. -/
def InsOf (xs vs r : List Value) : Prop :=
  (∀ x ∈ xs, x ∈ r) ∧ (∀ x ∈ r, x ∈ xs ∨ x ∈ vs) ∧
    ∀ v ∈ vs, v ∈ r ∨ has_closure v = false ∧ ∃ x ∈ r, has_closure x = false ∧ canonD x = canonD v

theorem set_insert_cmp {T : Ty} (hT : CmpP P T) {xs : List Value} {v : Value}
    (hx : ∀ x ∈ xs, valTy (pCs P) (pSs P) T x = true) (hv : valTy (pCs P) (pSs P) T v = true) :
    ∃ r, (∀ m, set_insert O P m xs v = .Ok r) ∧ InsOf xs [v] r := by
  by_cases hc : has_closure v = true
  · refine ⟨v :: xs, fun m => by rw [set_insert, dite_eq_left hc], ?_⟩
    simp only [InsOf, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    exact ⟨fun x h => .inr h, fun x h => h.symm, .inl (.inl trivial)⟩
  · have hc' : has_closure v = false := by simpa using hc
    have hcon : ∀ m, O.set_contains P m (without_closures xs) v =
        .Ok (decide (∃ x ∈ without_closures xs, canonD x = canonD v)) := fun m =>
      set_contains_c hO fun x hxm => value_eq_cmp hO hT (hx x (mem_without_closures.mp hxm).1) hv
        (.inr (cfV_of_noClo hc'))
    by_cases he : ∃ x ∈ without_closures xs, canonD x = canonD v
    · refine ⟨xs, fun m => by
        rw [set_insert, dite_eq_right hc, hcon]; dsimp only; rw [dite_eq_left (decide_eq_true he)], ?_⟩
      obtain ⟨x, hxm, he⟩ := he
      obtain ⟨h1, h2⟩ := mem_without_closures.mp hxm
      simp only [InsOf, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
      exact ⟨fun x h => h, fun x h => .inl h, .inr ⟨hc', x, h1, h2, he⟩⟩
    · refine ⟨v :: xs, fun m => by
        rw [set_insert, dite_eq_right hc, hcon]; dsimp only
        rw [dite_eq_right (by simpa only [decide_eq_true_eq] using he)], ?_⟩
      simp only [InsOf, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
      exact ⟨fun x h => .inr h, fun x h => h.symm, .inl (.inl trivial)⟩

theorem set_insert_all_cmp {T : Ty} (hT : CmpP P T) : ∀ {vs xs : List Value},
    (∀ x ∈ xs, valTy (pCs P) (pSs P) T x = true) → (∀ x ∈ vs, valTy (pCs P) (pSs P) T x = true) →
    ∃ r, (∀ m, set_insert_all O P m xs vs = .Ok r) ∧ InsOf xs vs r
  | [], xs, _, _ => ⟨xs, fun m => by rw [set_insert_all], by simp [InsOf]⟩
  | v :: vs, xs, hx, hv => by
    obtain ⟨r1, h1, i1⟩ := set_insert_cmp hO hT hx (hv v (.head _))
    have hr1 : ∀ x ∈ r1, valTy (pCs P) (pSs P) T x = true := fun x hm => by
      rcases i1.2.1 x hm with h | h
      · exact hx x h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; exact hv _ (.head _)
    obtain ⟨r2, h2, i2⟩ := set_insert_all_cmp hT hr1 fun x hm => hv x (.tail _ hm)
    refine ⟨r2, fun m => by rw [set_insert_all, h1]; exact h2 m, fun x hm => i2.1 x (i1.1 x hm),
      fun x hm => ?_, fun w hw => ?_⟩
    · rcases i2.2.1 x hm with h | h
      · rcases i1.2.1 x h with h | h
        · exact .inl h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; exact .inr (.head _)
      · exact .inr (.tail _ h)
    · rcases List.mem_cons.mp hw with rfl | hw
      · rcases i1.2.2 _ (.head _) with h | ⟨hc, x, hm, h⟩
        · exact .inl (i2.1 _ h)
        · exact .inr ⟨hc, x, i2.1 x hm, h⟩
      · exact i2.2.2 w hw

omit hO in
theorem insOf_typed {T : Ty} {xs vs r : List Value} (hi : InsOf xs vs r)
    (hx : ∀ x ∈ xs, valTy (pCs P) (pSs P) T x = true) (hv : ∀ x ∈ vs, valTy (pCs P) (pSs P) T x = true) :
    ∀ x ∈ r, valTy (pCs P) (pSs P) T x = true := fun x hm =>
  (hi.2.1 x hm).elim (hx x) (hv x)

omit hO in
/-- Insertions of matched elements into matched sets give matched sets. -/
theorem insOf_setRel {T : Ty} (hT : CmpP P T) {xs xs' vs vs' r r' : List Value}
    (hx : SetRel O P T xs xs') (hv : SetRel O P T vs vs') (h : InsOf xs vs r) (h' : InsOf xs' vs' r') :
    SetRel O P T r r' := by
  have hr := insOf_typed h (setRel_typed hx).1 (setRel_typed hv).1
  have hr' := insOf_typed h' (setRel_typed hx).2 (setRel_typed hv).2
  constructor
  · intro z hz
    rcases h.2.1 z hz with hm | hm
    · obtain ⟨y, hy, hzy⟩ := hx.1 z hm; exact ⟨y, h'.1 y hy, hzy⟩
    · obtain ⟨y, hy, hzy⟩ := hv.1 z hm
      rcases h'.2.2 y hy with hy' | ⟨hc, x, hxm, hxc, hxy⟩
      · exact ⟨y, hy', hzy⟩
      · refine ⟨x, hxm, hr z hz, hr' x hxm, .inr ⟨?_, (erel_has_closure hzy).trans hc, hxc⟩⟩
        rw [hxy]; exact erel_cf hT hzy (.inr (cfV_of_noClo hc))
  · intro z hz
    rcases h'.2.1 z hz with hm | hm
    · obtain ⟨y, hy, hzy⟩ := hx.2 z hm; exact ⟨y, h.1 y hy, hzy⟩
    · obtain ⟨y, hy, hzy⟩ := hv.2 z hm
      rcases h.2.2 y hy with hy' | ⟨hc, x, hxm, hxc, hxy⟩
      · exact ⟨y, hy', hzy⟩
      · refine ⟨x, hxm, hr x hxm, hr' z hz, .inr ⟨?_, hxc, (erel_has_closure hzy).symm.trans hc⟩⟩
        rw [hxy]; exact erel_cf hT hzy (.inl (cfV_of_noClo hc))

/-! ## Intersection and difference -/

omit hO in
theorem set_filter_ok {ys : List Value} {keep : Bool} : ∀ {xs r : List Value},
    set_filter O P n xs ys keep = .Ok r ↔ (∀ x ∈ xs, ∃ b, O.set_contains P n ys x = .Ok b) ∧
      r = xs.filter fun x => decide (O.set_contains P n ys x = .Ok keep)
  | [], r => by rw [set_filter]; simp [eq_comm]
  | x :: xs, r => by
    rw [set_filter]
    cases hc : O.set_contains P n ys x with
    | Ok b =>
      cases hf : set_filter O P n xs ys keep with
      | Ok zs =>
        obtain ⟨h1, h2⟩ := set_filter_ok.mp hf
        by_cases hb : b = keep
        · subst hb h2
          rw [List.filter_cons_of_pos (by simp [hc])]
          dsimp only; rw [dite_eq_left rfl, Result.Ok.injEq]
          exact ⟨fun h => ⟨List.forall_mem_cons.mpr ⟨⟨_, hc⟩, h1⟩, h.symm⟩, fun h => h.2.symm⟩
        · subst h2
          rw [List.filter_cons_of_neg (by simp [hc, hb])]
          dsimp only; rw [dite_eq_right hb, Result.Ok.injEq]
          exact ⟨fun h => ⟨List.forall_mem_cons.mpr ⟨⟨_, hc⟩, h1⟩, h.symm⟩, fun h => h.2.symm⟩
      | Stuck | OutOfFuel =>
        simp only [reduceCtorEq, List.forall_mem_cons, false_iff, not_and]
        intro h _
        rw [set_filter_ok.mpr ⟨h.2, rfl⟩] at hf; cases hf
    | Stuck | OutOfFuel => simp [hc]

/-- Filters of matched sets by matched sets give matched sets. -/
theorem filter_setRel {T : Ty} (hT : CmpP P T) {s : Nat} (HV : HVr O P (TR O P T) n s) (keep : Bool)
    {xs xs' ys ys' : List Value} (hsx : ∀ x ∈ xs, sizeOf x < s) (hsy : ∀ y ∈ ys, sizeOf y < s)
    (hx : SetRel O P T xs xs') (hy : SetRel O P T ys ys') :
    ER (SetRel O P T) (set_filter O P n xs ys keep) (fun m => set_filter O P m xs' ys' keep) := by
  intro r hr
  obtain ⟨hok, rfl⟩ := set_filter_ok.mp hr
  -- the results for the elements of the second set are those for any element matched with them
  obtain ⟨N, hN⟩ := eventually_all (l := xs')
    (Q := fun m x' => ∀ x ∈ xs, ERel O P T x x' → O.set_contains P m ys' x' = O.set_contains P n ys x)
    fun x' hxm' => by
      obtain ⟨x, hxm, hxx⟩ := hx.2 x' hxm'
      obtain ⟨b, hb⟩ := hok x hxm
      obtain ⟨N, _, rfl, hN⟩ := contains_setRel hO hT HV hsy (hsx x hxm) hy hxx _ hb
      refine ⟨N, fun m hm z hz hzx => ?_⟩
      obtain ⟨b', hb'⟩ := hok z hz
      obtain ⟨N', _, rfl, hN'⟩ := contains_setRel hO hT HV hsy (hsx z hz) hy hzx _ hb'
      have h1 := hN (max N N') (le_max_left _ _)
      have h2 := hN' (max N N') (le_max_right _ _)
      dsimp only at h1 h2 hN
      rw [h1] at h2; cases h2
      rw [hN m hm, hb']
  have hch : ∀ x' ∈ xs', ∃ b, ∀ m, N ≤ m → O.set_contains P m ys' x' = .Ok b := fun x' hxm' => by
    obtain ⟨x, hxm, hxx⟩ := hx.2 x' hxm'
    obtain ⟨b, hb⟩ := hok x hxm
    exact ⟨b, fun m hm => by rw [hN m hm x' hxm' x hxm hxx, hb]⟩
  refine ⟨N, xs'.filter fun x => decide (O.set_contains P N ys' x = .Ok keep), ⟨?_, ?_⟩,
    fun m hm => set_filter_ok.mpr ⟨fun x' hxm' => (hch x' hxm').imp fun b hb => hb m hm, ?_⟩⟩
  · intro x hxm
    obtain ⟨hxm, hk⟩ := List.mem_filter.mp hxm
    obtain ⟨x', hxm', hxx⟩ := hx.1 x hxm
    refine ⟨x', List.mem_filter.mpr ⟨hxm', ?_⟩, hxx⟩
    rw [hN N le_rfl x' hxm' x hxm hxx]; exact hk
  · intro x' hxm'
    obtain ⟨hxm', hk⟩ := List.mem_filter.mp hxm'
    obtain ⟨x, hxm, hxx⟩ := hx.2 x' hxm'
    refine ⟨x, List.mem_filter.mpr ⟨hxm, ?_⟩, hxx⟩
    rw [← hN N le_rfl x' hxm' x hxm hxx]; exact hk
  · refine List.filter_congr fun x' hxm' => ?_
    obtain ⟨b, hb⟩ := hch x' hxm'
    rw [hb m hm, hb N le_rfl]

end

end Inox.Joined
