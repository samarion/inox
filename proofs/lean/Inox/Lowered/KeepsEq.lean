/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.Eval

/-!
# The lowering keeps the comparisons of values

The operations on sets and maps compare elements and keys. In the input, the comparison of values of
a quotient evaluates its equivalence, which needs fuel, and in the lowered program it evaluates
nothing. `KeepsEq` is what the lowering of these operations needs of the comparisons: with enough
fuel, values of a kind are equal in the input where their normal forms are, and what they are
lowered to is equal then too. It holds of a program without equalities of its own (`keepsEq_plain`).

An operation of the input that has a result has it with any more fuel, so it has it with enough fuel
for the comparisons of all the values it is given. That is how the lemmas of a fixed fuel of
`Eval.lean` give those here.
-/

namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim)
open Inox.Quotient (Ev ev_of_mono)
open Inox.Bridge (VeLe Le value_eq_mono_all)

variable {O : Oracle}

/-! ## Lists of related values, of which the first are in a list -/

section Restrict
variable {R Rk Rw : Value → Value → Prop} {L : List Value}

theorem pw_in : ∀ {xs xs' : List Value}, (∀ x ∈ xs, x ∈ L) → Pw R xs xs' →
    Pw (fun a a' => R a a' ∧ a ∈ L) xs xs'
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, h, ⟨h1, h2⟩ => ⟨⟨h1, h _ (.head _)⟩, pw_in (fun x hx => h x (.tail _ hx)) h2⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [Pw] at h

theorem pw_out : ∀ {xs xs' : List Value}, Pw (fun a a' => R a a' ∧ a ∈ L) xs xs' → Pw R xs xs'
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨h1.1, pw_out h2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [Pw] at h

theorem pwe_in : ∀ {xs xs' : List MapEntry}, (∀ x ∈ entryKeys xs, x ∈ L) → PwE Rk Rw xs xs' →
    PwE (fun a a' => Rk a a' ∧ a ∈ L) Rw xs xs'
  | [], [], _, _ => trivial
  | .MapEntry _ _ :: _, .MapEntry _ _ :: _, h, ⟨h1, h2, h3⟩ =>
    ⟨⟨h1, h _ (by simp [entryKeys, map_keys])⟩, h2,
      pwe_in (fun x hx => h x (by simp only [entryKeys, map_keys]; exact .tail _ hx)) h3⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [PwE] at h

theorem pwe_out : ∀ {xs xs' : List MapEntry}, PwE (fun a a' => Rk a a' ∧ a ∈ L) Rw xs xs' →
    PwE Rk Rw xs xs'
  | [], [], _ => trivial
  | .MapEntry _ _ :: _, .MapEntry _ _ :: _, ⟨h1, h2, h3⟩ => ⟨h1.1, h2, pwe_out h3⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [PwE] at h

theorem pm_in {xs xs' : List Value} (h : ∀ x ∈ xs, x ∈ L) (hp : Pm R xs xs') :
    Pm (fun a a' => R a a' ∧ a ∈ L) xs xs' :=
  ⟨fun x hx => let ⟨x', hx', r⟩ := hp.1 x hx; ⟨x', hx', r, h x hx⟩,
    fun x' hx' => let ⟨x, hx, r⟩ := hp.2 x' hx'; ⟨x, hx, r, h x hx⟩⟩

theorem pm_out {xs xs' : List Value} (hp : Pm (fun a a' => R a a' ∧ a ∈ L) xs xs') : Pm R xs xs' :=
  pm_mono (fun _ _ h => h.1) hp

end Restrict

/-! ## The operations on sets and maps, whatever the fuel of their comparisons -/

section Ops
variable (hO : O.Sound) {Ps P : Program} {n fuel : Int} {R Rk Rw : Value → Value → Prop}

include hO in
theorem veLe_all {n m : Int} (h : n ≤ m) (a b : Value) : VeLe O Ps n m a b :=
  value_eq_mono_all hO h a b

include hO in
theorem set_contains_pw (hq : EqOn O Ps P R) {v v' : Value} (hv : R v v') {xs xs' : List Value}
    (hx : Pw R xs xs') {b : Bool} (h : O.set_contains Ps n xs v = .Ok b) :
    O.set_contains P fuel xs' v' = .Ok b := by
  obtain ⟨m, hm, hq'⟩ := hq.at (v :: xs) n
  rw [← set_contains_pw_at hO (hq' fuel) ⟨hv, .head _⟩ (pw_in (fun x hx => .tail _ hx) hx)]
  exact (Inox.Bridge.le_set_contains' hO (veLe_all hO hm)).ok h

include hO in
theorem set_insert_pw (hq : EqOn O Ps P R) (hn : NoClo R) {v v' : Value} (hv : R v v')
    {xs xs' ys : List Value} (hx : Pw R xs xs') (h : set_insert O Ps n xs v = .Ok ys) :
    ∃ ys', set_insert O P fuel xs' v' = .Ok ys' ∧ Pw R ys ys' := by
  obtain ⟨m, hm, hq'⟩ := hq.at (v :: xs) n
  obtain ⟨ys', h1, h2⟩ := set_insert_pw_at hO (hq' fuel) (fun h => hn h.1) ⟨hv, .head _⟩
    (pw_in (fun x hx => .tail _ hx) hx) ((Inox.Bridge.le_set_insert hO (veLe_all hO hm)).ok h)
  exact ⟨ys', h1, pw_out h2⟩

include hO in
theorem set_insert_all_pw (hq : EqOn O Ps P R) (hn : NoClo R) {vs vs' xs xs' zs : List Value}
    (hv : Pw R vs vs') (hx : Pw R xs xs') (h : set_insert_all O Ps n xs vs = .Ok zs) :
    ∃ zs', set_insert_all O P fuel xs' vs' = .Ok zs' ∧ Pw R zs zs' := by
  obtain ⟨m, hm, hq'⟩ := hq.at (vs ++ xs) n
  obtain ⟨ys', h1, h2⟩ := set_insert_all_pw_at hO (hq' fuel) (fun h => hn h.1)
    (pw_in (fun x hx => List.mem_append.mpr (.inl hx)) hv)
    (pw_in (fun x hx => List.mem_append.mpr (.inr hx)) hx)
    ((Inox.Bridge.le_set_insert_all hO (veLe_all hO hm)).ok h)
  exact ⟨ys', h1, pw_out h2⟩

include hO in
theorem set_filter_pw (hq : EqOn O Ps P R) {keep : Bool} {xs xs' ys ys' zs : List Value}
    (hx : Pw R xs xs') (hy : Pw R ys ys') (h : set_filter O Ps n xs ys keep = .Ok zs) :
    ∃ zs', set_filter O P fuel xs' ys' keep = .Ok zs' ∧ Pw R zs zs' := by
  obtain ⟨m, hm, hq'⟩ := hq.at (xs ++ ys) n
  obtain ⟨ys', h1, h2⟩ := set_filter_pw_at hO (hq' fuel)
    (pw_in (fun x hx => List.mem_append.mpr (.inl hx)) hx)
    (pw_in (fun x hx => List.mem_append.mpr (.inr hx)) hy)
    ((Inox.Bridge.le_set_filter hO (veLe_all hO hm)).ok h)
  exact ⟨ys', h1, pw_out h2⟩

include hO in
theorem map_get_pw (hq : EqOn O Ps P Rk) {a a' d d' : Value} (ha : Rk a a') (hd : Rw d d')
    {xs xs' : List MapEntry} {r : Value} (hx : PwE Rk Rw xs xs')
    (h : O.map_get Ps n xs a d = .Ok r) :
    ∃ r', O.map_get P fuel xs' a' d' = .Ok r' ∧ Rw r r' := by
  obtain ⟨m, hm, hq'⟩ := hq.at (a :: entryKeys xs) n
  exact map_get_pw_at hO (hq' fuel) ⟨ha, .head _⟩ hd (pwe_in (fun x hx => .tail _ hx) hx)
    ((Inox.Bridge.le_map_get' hO (veLe_all hO hm)).ok h)

include hO in
theorem map_put_pw (hq : EqOn O Ps P Rk) {a a' v v' : Value} (ha : Rk a a') (hv : Rw v v')
    {xs xs' ys : List MapEntry} (hx : PwE Rk Rw xs xs') (h : map_put O Ps n xs a v = .Ok ys) :
    ∃ ys', map_put O P fuel xs' a' v' = .Ok ys' ∧ PwE Rk Rw ys ys' := by
  obtain ⟨m, hm, hq'⟩ := hq.at (a :: entryKeys xs) n
  obtain ⟨ys', h1, h2⟩ := map_put_pw_at hO (hq' fuel) ⟨ha, .head _⟩ hv
    (pwe_in (fun x hx => .tail _ hx) hx) ((Inox.Bridge.le_map_put (veLe_all hO hm)).ok h)
  exact ⟨ys', h1, pwe_out h2⟩

include hO in
theorem map_without_pw (hq : EqOn O Ps P Rk) {ks ks' : List Value} (hks : Pw Rk ks ks')
    {xs xs' ys : List MapEntry} (hx : PwE Rk Rw xs xs') (h : map_without O Ps n xs ks = .Ok ys) :
    ∃ ys', map_without O P fuel xs' ks' = .Ok ys' ∧ PwE Rk Rw ys ys' := by
  obtain ⟨m, hm, hq'⟩ := hq.at (ks ++ entryKeys xs) n
  obtain ⟨ys', h1, h2⟩ := map_without_pw_at hO (hq' fuel)
    (pw_in (fun x hx => List.mem_append.mpr (.inl hx)) hks)
    (pwe_in (fun x hx => List.mem_append.mpr (.inr hx)) hx)
    ((Inox.Bridge.le_map_without hO (veLe_all hO hm)).ok h)
  exact ⟨ys', h1, pwe_out h2⟩

include hO in
theorem map_take_pw (hq : EqOn O Ps P Rk) {xs xs' : List MapEntry} {d d' : Value}
    (hx : PwE Rk Rw xs xs') (hd : Rw d d') {ks ks' : List Value} {acc acc' zs : List MapEntry}
    (hks : Pw Rk ks ks') (ha : PwE Rk Rw acc acc') (h : map_take O Ps n acc ks xs d = .Ok zs) :
    ∃ zs', map_take O P fuel acc' ks' xs' d' = .Ok zs' ∧ PwE Rk Rw zs zs' := by
  obtain ⟨m, hm, hq'⟩ := hq.at (ks ++ (entryKeys xs ++ entryKeys acc)) n
  obtain ⟨ys', h1, h2⟩ := map_take_pw_at hO (hq' fuel)
    (pwe_in (fun x hx => List.mem_append.mpr (.inr (List.mem_append.mpr (.inl hx)))) hx) hd
    (pw_in (fun x hx => List.mem_append.mpr (.inl hx)) hks)
    (pwe_in (fun x hx => List.mem_append.mpr (.inr (List.mem_append.mpr (.inr hx)))) ha)
    ((Inox.Bridge.le_map_take hO (veLe_all hO hm)).ok h)
  exact ⟨ys', h1, pwe_out h2⟩

include hO in
theorem set_contains_pm (hq : EqOn O Ps P R) {v v' : Value} (hv : R v v') {xs xs' : List Value}
    (hx : Pm R xs xs') {b : Bool} (h : O.set_contains Ps n xs v = .Ok b) :
    O.set_contains P fuel xs' v' = .Ok b := by
  obtain ⟨m, hm, hq'⟩ := hq.at (v :: xs) n
  rw [← set_contains_pm_at hO (hq' fuel) ⟨hv, .head _⟩ (pm_in (fun x hx => .tail _ hx) hx)]
  exact (Inox.Bridge.le_set_contains' hO (veLe_all hO hm)).ok h

include hO in
theorem set_insert_pm (hq : EqOn O Ps P R) (hn : NoClo R) {v v' : Value} (hv : R v v')
    {xs xs' ys : List Value} (hx : Pm R xs xs') (h : set_insert O Ps n xs v = .Ok ys) :
    ∃ ys', set_insert O P fuel xs' v' = .Ok ys' ∧ Pm R ys ys' := by
  obtain ⟨m, hm, hq'⟩ := hq.at (v :: xs) n
  obtain ⟨ys', h1, h2⟩ := set_insert_pm_at hO (hq' fuel) (fun h => hn h.1) ⟨hv, .head _⟩
    (pm_in (fun x hx => .tail _ hx) hx) ((Inox.Bridge.le_set_insert hO (veLe_all hO hm)).ok h)
  exact ⟨ys', h1, pm_out h2⟩

include hO in
theorem set_insert_all_pm {H : Value → Prop} (hq : EqOn O Ps P R)
    (hcl : ∀ {n : Int} {x y y' : Value}, H x →
      (O.value_eq Ps n x y = .Ok true ∨ O.value_eq Ps n y x = .Ok true) → R y y' → R x y')
    {xs xs' vs vs' zs : List Value} (hH : ∀ x ∈ xs ++ vs, H x) (hx : Pm R xs xs')
    (hv : Pm R vs vs') (h : set_insert_all O Ps n xs vs = .Ok zs) :
    ∃ zs', set_insert_all O P fuel xs' vs' = .Ok zs' ∧ Pm R zs zs' := by
  obtain ⟨m, hm, hq'⟩ := hq.at (xs ++ vs) n
  obtain ⟨ys', h1, h2⟩ := set_insert_all_pm_at (H := fun x => H x ∧ x ∈ xs ++ vs) hO (hq' fuel)
    (fun hx he hy => ⟨hcl hx.1 he hy.1, hx.2⟩) (fun x hx => ⟨hH x hx, hx⟩)
    (pm_in (fun x hx => List.mem_append.mpr (.inl hx)) hx)
    (pm_in (fun x hx => List.mem_append.mpr (.inr hx)) hv)
    ((Inox.Bridge.le_set_insert_all hO (veLe_all hO hm)).ok h)
  exact ⟨ys', h1, pm_out h2⟩

include hO in
theorem set_filter_pm (hq : EqOn O Ps P R) {keep : Bool} {xs xs' ys ys' zs : List Value}
    (hx : Pm R xs xs') (hy : Pm R ys ys') (h : set_filter O Ps n xs ys keep = .Ok zs) :
    ∃ zs', set_filter O P fuel xs' ys' keep = .Ok zs' ∧ Pm R zs zs' := by
  obtain ⟨m, hm, hq'⟩ := hq.at (xs ++ ys) n
  obtain ⟨ys', h1, h2⟩ := set_filter_pm_at hO (hq' fuel)
    (pm_in (fun x hx => List.mem_append.mpr (.inl hx)) hx)
    (pm_in (fun x hx => List.mem_append.mpr (.inr hx)) hy)
    ((Inox.Bridge.le_set_filter hO (veLe_all hO hm)).ok h)
  exact ⟨ys', h1, pm_out h2⟩

include hO in
theorem subset_pm (hq : EqOn O Ps P R) {xs xs' ys ys' : List Value} (hx : Pm R xs xs')
    (hy : Pm R ys ys') {b : Bool} (h : O.subset Ps n xs ys = .Ok b) :
    O.subset P fuel xs' ys' = .Ok b := by
  obtain ⟨m, hm, hq'⟩ := hq.at (xs ++ ys) n
  rw [← subset_pm_at hO (hq' fuel) (pm_in (fun x hx => List.mem_append.mpr (.inl hx)) hx)
    (pm_in (fun x hx => List.mem_append.mpr (.inr hx)) hy)]
  exact (Inox.Bridge.le_subset' hO (veLe_all hO hm)).ok h

include hO in
theorem seteq_pm (hq : EqOn O Ps P R) {A B A' B' : Ty} {xs xs' ys ys' : List Value}
    (hx : Pm R xs xs') (hy : Pm R ys ys') {b : Bool}
    (h : O.value_eq Ps n (.SetV A xs) (.SetV B ys) = .Ok b) :
    O.value_eq P fuel (.SetV A' xs') (.SetV B' ys') = .Ok b := by
  obtain ⟨m, hm, hq'⟩ := hq.at (xs ++ ys) n
  rw [← seteq_pm_at (A := A) (B := B) hO (hq' fuel)
    (pm_in (fun x hx => List.mem_append.mpr (.inl hx)) hx)
    (pm_in (fun x hx => List.mem_append.mpr (.inr hx)) hy)]
  exact (veLe_all hO hm _ _).ok h

/-- The equality of the lowered program compares any values that values of the input are
related to. -/
theorem eq_of_pm (hq : EqOn O Ps P R) {L L' : List Value} (hL : ∀ x' ∈ L', ∃ x ∈ L, R x x') :
    ∀ a ∈ L', ∀ b ∈ L', ∃ r, O.value_eq P fuel a b = .Ok r := fun a ha b hb =>
  let ⟨_, _, ra⟩ := hL a ha
  let ⟨_, _, rb⟩ := hL b hb
  let ⟨r, _, e⟩ := hq ra rb
  ⟨r, e fuel⟩

include hO in
/-- Sets of values related member by member, where the equality of the input keeps to the
relation. -/
theorem pm_setOf {H : Value → Prop} (hq : EqOn O Ps P R)
    (hcl : ∀ {n : Int} {x y y' : Value}, H x →
      (O.value_eq Ps n x y = .Ok true ∨ O.value_eq Ps n y x = .Ok true) → R y y' → R x y')
    {L L' zs zs' : List Value} (hH : ∀ x ∈ L, H x) (hL : Pm R L L') (h1 : SetOf O Ps n zs L)
    (h2 : SetOf O P fuel zs' L') : Pm R zs zs' := by
  obtain ⟨m, hm, hq'⟩ := hq.at L n
  refine pm_out (pm_setOf_at (H := fun x => H x ∧ x ∈ L) (hq' fuel)
    (fun hx he hy => ⟨hcl hx.1 he hy.1, hx.2⟩) (fun x hx => ⟨hH x hx, hx⟩)
    (pm_in (fun x hx => hx) hL) ⟨h1.1, fun v hv => (h1.2 v hv).imp_right fun ⟨z, hz, he⟩ =>
      ⟨z, hz, (veLe_all hO hm _ _).ok he⟩⟩ h2)

end Ops

/-! ## The comparisons of the values of the kinds of elements -/

open Classical in
/-- The lowering keeps the comparisons of values of the kinds whose equality it keeps, those of `E`:
with enough fuel, two values of the input are equal where their normal forms are (`cmp`), what they
are lowered to is equal in the lowered program then too (`low`), and values with the same normal
form are lowered to the same values (`close`). -/
structure KeepsEq (O : Oracle) (Ps P : Program) (T : Id → List Ty → Option (Id × List LK))
    (Cd : Vals) (K : Id → List Ty → Option Id) (C : Codes) (E : Id → Bool) :
    Prop where
  cmp : ∀ {e : EK} {a b : Value}, e.ok E = true → Has T Cd e.lk a → Has T Cd e.lk b →
    Ev (fun n => O.value_eq Ps n a b) (decide (C.nf a = C.nf b))
  low : ∀ {e : EK} {a a' b b' : Value}, e.ok E = true → VH T Cd K C e a a' → VH T Cd K C e b b' →
    ∀ m, O.value_eq P m a' b' = .Ok (decide (C.nf a = C.nf b))
  close : ∀ {e : EK} {x y y' : Value}, e.ok E = true → Has T Cd e.lk x → C.nf x = C.nf y →
    VH T Cd K C e y y' → VH T Cd K C e x y'

section Keeps
variable {Ps P : Program} {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
  {K : Id → List Ty → Option Id} {C : Codes} {E : Id → Bool}

theorem KeepsEq.eqOn (h : KeepsEq O Ps P T Cd K C E) {e : EK} (hok : e.ok E = true) :
    EqOn O Ps P (VH T Cd K C e) := fun ha hb =>
  ⟨_, h.cmp hok ha.1 hb.1, h.low hok ha hb⟩

/-- A value of a kind of elements whose equality is kept, that the equality of the input finds
equal to a value that is lowered, is lowered to the same value. -/
theorem KeepsEq.vh_close (h : KeepsEq O Ps P T Cd K C E) (hO : O.Sound) {n : Int} {e : EK}
    (hok : e.ok E = true) {x y y' : Value} (hx : Has T Cd e.lk x)
    (he : O.value_eq Ps n x y = .Ok true ∨ O.value_eq Ps n y x = .Ok true)
    (hy : VH T Cd K C e y y') : VH T Cd K C e x y' := by
  refine h.close hok hx ?_ hy
  rcases he with he | he
  · simpa using (ev_veq hO (h.cmp hok hx hy.1) he).symm
  · exact (by simpa using (ev_veq hO (h.cmp hok hy.1 hx) he).symm : C.nf y = C.nf x).symm

open Classical in
/-- With enough fuel, the values of a list are compared by their normal forms. -/
theorem KeepsEq.at (h : KeepsEq O Ps P T Cd K C E) {e : EK} (hok : e.ok E = true)
    (L : List Value) (n0 : Int) : ∃ n, n0 ≤ n ∧ ∀ a ∈ L, ∀ b ∈ L, Has T Cd e.lk a →
      Has T Cd e.lk b → O.value_eq Ps n a b = .Ok (decide (C.nf a = C.nf b)) := by
  obtain ⟨N, hN⟩ := from_all (L := L) (p := fun a n => ∀ b ∈ L, Has T Cd e.lk a →
      Has T Cd e.lk b → O.value_eq Ps n a b = .Ok (decide (C.nf a = C.nf b))) fun a _ =>
    from_all (p := fun b n => Has T Cd e.lk a → Has T Cd e.lk b →
      O.value_eq Ps n a b = .Ok (decide (C.nf a = C.nf b))) fun b _ => by
      by_cases hab : Has T Cd e.lk a ∧ Has T Cd e.lk b
      · obtain ⟨N, hN⟩ := h.cmp hok hab.1 hab.2
        exact ⟨N, fun n hn _ _ => hN n hn⟩
      · exact ⟨0, fun _ _ ha hb => absurd ⟨ha, hb⟩ hab⟩
  exact ⟨max n0 N, Int.le_max_left _ _, hN _ (Int.le_max_right _ _)⟩

open Classical in
/-- The keys of merges of maps, which aren't data, are compared by their normal forms with any
fuel. -/
theorem KeepsEq.key (h : KeepsEq O Ps P T Cd K C E) (hO : O.Sound) {e : EK} (hk : e.key = true)
    {n : Int} {a b : Value} (ha : Has T Cd e.lk a) (hb : Has T Cd e.lk b) :
    O.value_eq Ps n a b = .Ok (decide (C.nf a = C.nf b)) := by
  have hq : ∃ q, O.value_eq Ps n a b = .Ok q := by
    cases e with
    | prim p => exact ⟨_, ofV_veq hO (has_pk ha (ek_pk p)) (has_pk hb (ek_pk p))⟩
    | wrap c =>
      cases ha with
      | wrap i =>
      cases hb with
      | wrap j => rw [hO.value_eq]; simp
    | _ => simp [EK.key] at hk
  obtain ⟨q, hq⟩ := hq
  rw [hq, ev_veq hO (h.cmp (EK.ok_of_key hk) ha hb) hq]

/-- The comparisons of the values of a program without equalities of its own are kept, where the
lowering reads values as they are. -/
theorem keepsEq_plain (hO : O.Sound)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    {D : Id → List Ty} (hE : EqOk T E D)
    (hs : ∀ s, E s = true → ∀ c, sort_equality Ps c = none)
    (hne : ∀ c, sort_equality P c = none) (hr : ∀ c tps vs, C.rep c tps vs = vs)
    (hn : C.nf = canonD) : KeepsEq O Ps P T Cd K C E where
  cmp hok ha hb := by
    rw [hn]
    exact Inox.Quotient.ev_const fun m => ek_veq_canonD hO hE hs hok ha hb
  low hok ha hb m := by
    obtain ⟨r, h1, h2⟩ := vh_eq_at (fuel := m) hO hK hE hs hne hr hok ha hb
    rw [ek_veq_canonD hO hE hs hok ha.1 hb.1] at h1
    cases h1
    rw [h2, hn]
  close {e x y y'} hok hx he hy := by
    rw [hn] at he
    refine vh_close_at (fuel := 0) hO hE hs hr hok hx (.inl ?_) hy
    rw [ek_veq_canonD hO hE hs hok hx hy.1, he]
    simp

end Keeps

end Inox.Lowered
