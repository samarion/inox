/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Unused.Defs

/-!
# The operations on values that only reach shared definitions

The operations that evaluation applies to values keep `RV`, and those that compare values give the
same result in two programs that agree (`Reach.Agree`), where they do on pairs of the values
(`VE`). `Same` says both: the results are the same, and a value only reaches shared definitions.
-/

namespace Inox.Unused
open Inox.Semantics

variable {C : Reach} {δ : Id → Prop}

/-! ## `RE` and `RD` of lists -/

theorem REs_iff : ∀ {es : List Expr}, REs C δ es ↔ ∀ e ∈ es, RE C δ e
  | [] => by simp [REs]
  | e :: es => by simp [REs, REs_iff (es := es)]

theorem REp_iff : ∀ {es : List ExprPair},
    REp C δ es ↔ ∀ a b, ExprPair.ExprPair a b ∈ es → RE C δ a ∧ RE C δ b
  | [] => by simp [REp]
  | .ExprPair a b :: es => by
    simp only [REp, REp_iff (es := es), List.mem_cons, ExprPair.ExprPair.injEq]
    constructor
    · rintro ⟨h1, h2, h3⟩ c d (⟨rfl, rfl⟩ | h)
      · exact ⟨h1, h2⟩
      · exact h3 c d h
    · intro h
      exact ⟨(h a b (.inl ⟨rfl, rfl⟩)).1, (h a b (.inl ⟨rfl, rfl⟩)).2, fun c d hm => h c d (.inr hm)⟩

theorem RDs_iff : ∀ {ts : List Ty}, RDs C δ ts ↔ ∀ t ∈ ts, RD C δ t
  | [] => by simp [RDs]
  | t :: ts => by simp [RDs, RDs_iff (ts := ts)]

theorem RDps_iff : ∀ {ps : List Param}, RDps C δ ps ↔ ∀ x t, Param.Param x t ∈ ps → RD C δ t
  | [] => by simp [RDps]
  | .Param x t :: ps => by
    simp only [RDps, RDps_iff (ps := ps), List.mem_cons, Param.Param.injEq]
    constructor
    · rintro ⟨h1, h2⟩ y u (⟨rfl, rfl⟩ | h)
      · exact h1
      · exact h2 y u h
    · intro h; exact ⟨h x t (.inl ⟨rfl, rfl⟩), fun y u hm => h y u (.inr hm)⟩

theorem RDat_iff : ∀ {ts : List Ty} {dom : Nat → Prop},
    RDat C δ dom ts ↔ ∀ i t, ts[i]? = some t → dom i → RD C δ t
  | [], _ => by simp [RDat]
  | t :: ts, dom => by
    simp only [RDat, RDat_iff (ts := ts)]
    constructor
    · rintro ⟨h1, h2⟩ i u hi hd
      cases i with
      | zero => simp at hi; subst hi; exact h1 hd
      | succ i => exact h2 i u (by simpa using hi) hd
    · intro h
      exact ⟨fun hd => h 0 t (by simp) hd, fun i u hi hd => h (i + 1) u (by simpa using hi) hd⟩

/-! ## `RV` by the shape of the value -/

theorem RV_tuple {vs : List Value} : RV C (.TupleV vs) ↔ ∀ v ∈ vs, RV C v := by rw [RV]
theorem RV_set {t : Ty} {vs : List Value} : RV C (.SetV t vs) ↔ ∀ v ∈ vs, RV C v := by rw [RV]
theorem RV_bag {t : Ty} {es : List BagEntry} :
    RV C (.BagV t es) ↔ ∀ v n, BagEntry.BagEntry v n ∈ es → RV C v := by rw [RV]
theorem RV_map {t u : Ty} {es : List MapEntry} {d : Value} : RV C (.MapV t u es d) ↔
    (∀ k v, MapEntry.MapEntry k v ∈ es → RV C k ∧ RV C v) ∧ RV C d := by rw [RV]
theorem RV_adt {c : Id} {tps : List Ty} {vs : List Value} : RV C (.ADTV c tps vs) ↔
    C.ctor c ∧ RDat C (fun _ => True) (C.ctorDom c) tps ∧ ∀ v ∈ vs, RV C v := by rw [RV]
theorem RV_closure {ps : List Param} {b : Expr} {tys : List TypeBinding} {vars : List Binding} :
    RV C (.ClosureV ps b (.Env tys vars)) ↔ RE C (TyOk C tys) (.Lambda ps b) ∧
      Vars C (fun x => occurs_free x (.Lambda ps b)) vars := by rw [RV]; rfl
theorem RV_prop {e : Expr} {tys : List TypeBinding} {vars : List Binding} :
    RV C (.PropV e (.Env tys vars)) ↔ RE C (TyOk C tys) e ∧
      Vars C (fun x => occurs_free x e) vars := by rw [RV]; rfl

theorem RV_scalar {v : Value} (h : Inox.Equivalent.scalar v = true) : RV C v := by
  cases v <;> simp [Inox.Equivalent.scalar] at h <;> rw [RV] <;> simp

@[simp] theorem RV_int {n : Int} : RV C (.IntV n) := RV_scalar rfl
@[simp] theorem RV_bool {b : Bool} : RV C (.BoolV b) := RV_scalar rfl

/-! ## The variables of an environment -/

theorem Vars.mono {p q : Id → Bool} {vars : List Binding} (h : Vars C p vars)
    (hq : ∀ x, q x = true → p x = true) : Vars C q vars := fun x v hx hl => h x v (hq x hx) hl

theorem Vars.nil {p : Id → Bool} : Vars C p [] := fun x v _ h => by simp [lookup_var] at h

theorem Vars.cons {p q : Id → Bool} {vars : List Binding} {x : Id} {v : Value} (h : Vars C p vars)
    (hv : RV C v) (hq : ∀ y, q y = true → y ≠ x → p y = true) :
    Vars C q (.Binding x v :: vars) := fun y w hy hl => by
  simp only [lookup_var] at hl
  split at hl
  · cases hl; exact hv
  · next hne => exact h y w (hq y hy hne) hl

theorem Vars.bind {p q : Id → Bool} {vars : List Binding} : ∀ {ids : List Id} {vs : List Value}
    {bs : List Binding}, bind_all ids vs = .Ok bs → (∀ v ∈ vs, RV C v) → Vars C p vars →
    (∀ y, q y = true → mem_id y ids = false → p y = true) → Vars C q (append_env bs vars)
  | [], [], _, h, _, hp, hq => by
    simp only [bind_all] at h; cases h
    simpa only [append_env] using hp.mono fun x hx => hq x hx (by simp [mem_id])
  | [], _ :: _, _, h, _, _, _ => by simp [bind_all] at h
  | _ :: _, [], _, h, _, _, _ => by simp [bind_all] at h
  | x :: ids, v :: vs, bs, h, hv, hp, hq => by
    simp only [bind_all] at h
    split at h
    · next bs' hb =>
      cases h
      simp only [append_env]
      exact (Vars.bind (q := fun y => q y && !decide (y = x)) hb
        (fun w hw => hv w (List.mem_cons_of_mem _ hw)) hp
        (fun y hy hm => by
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hy
          exact hq y hy.1 (by simp [mem_id, hy.2, hm]))).cons (hv v List.mem_cons_self)
        (fun y hy hne => by simp [hy, hne])
    · cases h
    · cases h

theorem append_env_nil : ∀ bs : List Binding, append_env bs [] = bs
  | [] => rfl
  | b :: bs => by simp only [append_env, append_env_nil bs]

theorem Vars.bind' {q : Id → Bool} {ids : List Id} {vs : List Value} {bs : List Binding}
    (h : bind_all ids vs = .Ok bs) (hv : ∀ v ∈ vs, RV C v) : Vars C q bs := by
  have := Vars.bind (C := C) (p := fun _ => true) (q := q) h hv Vars.nil (fun _ _ _ => rfl)
  rwa [append_env_nil] at this

/-- What an expression captures of an environment. -/
theorem Vars.capture {e : Expr} {tys : List TypeBinding} {vars : List Binding}
    (h : Vars C (fun x => occurs_free x e) vars) :
    ∃ vars', capture (.Env tys vars) e = .Env tys vars' ∧
      Vars C (fun x => occurs_free x e) vars' :=
  ⟨_, rfl, fun x v hx hl => h x v hx (by rwa [Inox.Canon.lookup_sort_trim hx] at hl)⟩

/-! ## The bindings of type parameters -/

theorem tyOk_bind {dom : Nat → Prop} {tys : List TypeBinding} : ∀ {tparams : List Id}
    {tps : List Ty}, RDat C (TyOk C tys) dom tps → ∀ x, bound dom tparams x →
      TyOk C (bind_types tparams tps tys) x := by
  intro tparams
  induction tparams generalizing dom with
  | nil => intro _ _ x _; exact tyOk_none (by simp [bind_types, lookup_type])
  | cons y ys ih =>
    intro tps h x hx
    cases tps with
    | nil => exact tyOk_none (by simp [bind_types, lookup_type])
    | cons t ts =>
      simp only [RDat] at h
      by_cases hxy : x = y
      · subst hxy
        refine (tyOk_some (a := x) (u := t) (uenv := tys)
          (by simp [bind_types, lookup_type])).2 (h.1 (hx 0 (by simp)))
      · have e : lookup_type (bind_types (y :: ys) (t :: ts) tys) x =
            lookup_type (bind_types ys ts tys) x := by simp [bind_types, lookup_type, hxy]
        have := ih h.2 x fun i hi => hx (i + 1) (by simpa using hi)
        cases hl : lookup_type (bind_types ys ts tys) x with
        | none => exact tyOk_none (e.trans hl)
        | some b =>
          obtain ⟨a, u, uenv⟩ := b
          exact (tyOk_some (e.trans hl)).2 ((tyOk_some hl).1 this)

/-! ## Results that are the same -/

/-- The results are the same, and a value satisfies `R`. -/
def Same {α : Type} (R : α → Prop) (r r' : Result α) : Prop := r = r' ∧ ∀ v, r = .Ok v → R v

theorem Same.ok {α : Type} {R : α → Prop} {v : α} (h : R v) : Same R (.Ok v) (.Ok v) :=
  ⟨rfl, fun _ e => by cases e; exact h⟩
theorem Same.stuck {α : Type} {R : α → Prop} : Same R (.Stuck) (.Stuck) :=
  ⟨rfl, fun _ e => by cases e⟩
theorem Same.oof {α : Type} {R : α → Prop} : Same R (.OutOfFuel) (.OutOfFuel) :=
  ⟨rfl, fun _ e => by cases e⟩
theorem Same.of_eq {α : Type} {r r' : Result α} (h : r = r') : Same (fun _ => True) r r' :=
  ⟨h, fun _ _ => trivial⟩
theorem Same.refl {α : Type} {R : α → Prop} {r : Result α} (h : ∀ v, r = .Ok v → R v) :
    Same R r r := ⟨rfl, h⟩

/-- Goes through the results of `h`, which both sides match on. -/
macro "same_step " h:term " with " v:ident hv:ident : tactic => `(tactic| (
  have hsame := $h
  rw [← hsame.1]
  have hsame2 := hsame.2
  clear hsame
  split <;> first | exact Same.stuck | exact Same.oof | skip
  rename_i $v:ident heq
  have $hv:ident := hsame2 _ (by first | exact heq | rfl)
  clear hsame2 heq))

/-! ## The operations of sets, bags and maps -/

/-- Two values compare alike in both programs. -/
def VE (O : Oracle) (P Q : Program) (n : Int) (a b : Value) : Prop :=
  O.value_eq P n a b = O.value_eq Q n a b

section
variable {O : Oracle} {P Q : Program} {n : Int}

theorem values_eq_same (hO : O.SoundRest) : ∀ {xs ys : List Value},
    (∀ x ∈ xs, ∀ y ∈ ys, VE O P Q n x y) → O.values_eq P n xs ys = O.values_eq Q n xs ys
  | [], ys, _ => by rw [hO.values_eq, hO.values_eq]
  | x :: xs, [], _ => by rw [hO.values_eq, hO.values_eq]
  | x :: xs, y :: ys, h => by
    rw [hO.values_eq, hO.values_eq Q]
    simp only [show O.value_eq P n x y = O.value_eq Q n x y from
      h x List.mem_cons_self y List.mem_cons_self, values_eq_same hO (xs := xs) (ys := ys)
        fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)]

theorem set_contains_same (hO : O.SoundRest) {v : Value} : ∀ {xs : List Value},
    (∀ x ∈ xs, VE O P Q n x v) → O.set_contains P n xs v = O.set_contains Q n xs v
  | [], _ => by rw [hO.set_contains, hO.set_contains]
  | x :: xs, h => by
    rw [hO.set_contains, hO.set_contains Q]
    simp only [show O.value_eq P n x v = O.value_eq Q n x v from h x List.mem_cons_self,
      set_contains_same hO (xs := xs) fun a ha => h a (List.mem_cons_of_mem _ ha)]

theorem subset_same (hO : O.SoundRest) {ys : List Value} : ∀ {xs : List Value},
    (∀ x ∈ xs, ∀ y ∈ ys, VE O P Q n y x) → O.subset P n xs ys = O.subset Q n xs ys
  | [], _ => by rw [hO.subset, hO.subset]
  | x :: xs, h => by
    rw [hO.subset, hO.subset Q]
    simp only [set_contains_same hO (h x List.mem_cons_self),
      subset_same hO (xs := xs) fun a ha => h a (List.mem_cons_of_mem _ ha)]

theorem bag_get_same (hO : O.SoundRest) {v : Value} : ∀ {xs : List BagEntry},
    (∀ x m, BagEntry.BagEntry x m ∈ xs → VE O P Q n x v) → O.bag_get P n xs v = O.bag_get Q n xs v
  | [], _ => by rw [hO.bag_get, hO.bag_get]
  | .BagEntry x m :: xs, h => by
    rw [hO.bag_get, hO.bag_get Q]
    simp only [show O.value_eq P n x v = O.value_eq Q n x v from h x m List.mem_cons_self,
      bag_get_same hO (xs := xs) fun a m ha => h a m (List.mem_cons_of_mem _ ha)]

theorem sub_bag_same (hO : O.SoundRest) {ys : List BagEntry} : ∀ {xs : List BagEntry},
    (∀ x m, BagEntry.BagEntry x m ∈ xs → ∀ y k, BagEntry.BagEntry y k ∈ ys → VE O P Q n y x) →
    O.sub_bag P n xs ys = O.sub_bag Q n xs ys
  | [], _ => by rw [hO.sub_bag, hO.sub_bag]
  | .BagEntry x m :: xs, h => by
    rw [hO.sub_bag, hO.sub_bag Q]
    simp only [bag_get_same hO (h x m List.mem_cons_self),
      sub_bag_same hO (xs := xs) fun a m ha => h a m (List.mem_cons_of_mem _ ha)]

theorem map_get_same (hO : O.SoundRest) {k d : Value} : ∀ {xs : List MapEntry},
    (∀ x w, MapEntry.MapEntry x w ∈ xs → VE O P Q n x k) → O.map_get P n xs k d = O.map_get Q n xs k d
  | [], _ => by rw [hO.map_get, hO.map_get]
  | .MapEntry x w :: xs, h => by
    rw [hO.map_get, hO.map_get Q]
    simp only [show O.value_eq P n x k = O.value_eq Q n x k from h x w List.mem_cons_self,
      map_get_same hO (xs := xs) fun a m ha => h a m (List.mem_cons_of_mem _ ha)]

/-- The value of a key is that of an entry, or the default value. -/
theorem map_get_mem (hO : O.SoundRest) {k d v : Value} : ∀ {xs : List MapEntry},
    O.map_get P n xs k d = .Ok v → v = d ∨ ∃ x, MapEntry.MapEntry x v ∈ xs
  | [], h => by rw [hO.map_get] at h; cases h; exact .inl rfl
  | .MapEntry x w :: xs, h => by
    rw [hO.map_get] at h
    dsimp only at h
    split at h
    · split at h
      · cases h; exact .inr ⟨x, List.mem_cons_self⟩
      · rcases map_get_mem hO h with h | ⟨y, h⟩
        · exact .inl h
        · exact .inr ⟨y, List.mem_cons_of_mem _ h⟩
    · cases h
    · cases h

theorem same_entries_same (hO : O.SoundRest) {xs ys : List MapEntry} {d e : Value} :
    ∀ {ks : List MapEntry},
    (∀ k w, MapEntry.MapEntry k w ∈ ks →
      (∀ x w, MapEntry.MapEntry x w ∈ xs → VE O P Q n x k) ∧
      (∀ x w, MapEntry.MapEntry x w ∈ ys → VE O P Q n x k)) →
    (∀ a b, (a = d ∨ ∃ x, MapEntry.MapEntry x a ∈ xs) → (b = e ∨ ∃ x, MapEntry.MapEntry x b ∈ ys) →
      VE O P Q n a b) →
    O.same_entries P n ks xs d ys e = O.same_entries Q n ks xs d ys e
  | [], _, _ => by rw [hO.same_entries, hO.same_entries]
  | .MapEntry k w :: ks, h, hv => by
    rw [hO.same_entries, hO.same_entries Q]
    have hk := h k w List.mem_cons_self
    simp only [← map_get_same hO hk.1, ← map_get_same hO hk.2,
      same_entries_same hO (ks := ks) (fun a m ha => h a m (List.mem_cons_of_mem _ ha)) hv]
    split
    · next a ha =>
      split
      · next b hb =>
        rw [show O.value_eq P n a b = O.value_eq Q n a b from
          hv a b (map_get_mem hO ha) (map_get_mem hO hb)]
      · rfl
      · rfl
    · rfl
    · rfl

/-! With `VE` of all the values that only reach shared definitions. -/

variable (hve : ∀ a b, RV C a → RV C b → VE O P Q n a b)
include hve

theorem set_insert_same (hO : O.SoundRest) {xs : List Value} {v : Value} (hx : ∀ x ∈ xs, RV C x)
    (hv : RV C v) : Same (fun ys => ∀ y ∈ ys, RV C y) (set_insert O P n xs v)
      (set_insert O Q n xs v) := by
  have hc : ∀ y ∈ v :: xs, RV C y := fun y hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hv
    · exact hx y hy
  unfold set_insert
  split
  · exact Same.ok hc
  · same_step Same.of_eq (set_contains_same hO fun x hm => hve x v (hx x hm) hv) with b hb
    split
    · exact Same.ok hx
    · exact Same.ok hc

theorem set_insert_all_same (hO : O.SoundRest) : ∀ {vs xs : List Value}, (∀ x ∈ xs, RV C x) →
    (∀ v ∈ vs, RV C v) → Same (fun ys => ∀ y ∈ ys, RV C y) (set_insert_all O P n xs vs)
      (set_insert_all O Q n xs vs)
  | [], xs, hx, _ => by simp only [set_insert_all]; exact Same.ok hx
  | v :: vs, xs, hx, hv => by
    simp only [set_insert_all]
    same_step set_insert_same hve hO hx (hv v List.mem_cons_self) with ys hy
    exact set_insert_all_same hO hy fun w hw => hv w (List.mem_cons_of_mem _ hw)

theorem set_filter_same (hO : O.SoundRest) {ys : List Value} {keep : Bool} (hy : ∀ y ∈ ys, RV C y) :
    ∀ {xs : List Value}, (∀ x ∈ xs, RV C x) →
      Same (fun ys => ∀ y ∈ ys, RV C y) (set_filter O P n xs ys keep) (set_filter O Q n xs ys keep)
  | [], _ => by simp only [set_filter]; exact Same.ok (by simp)
  | x :: xs, hx => by
    simp only [set_filter]
    have h1 := hx x List.mem_cons_self
    same_step Same.of_eq (set_contains_same hO fun y hm => hve y x (hy y hm) h1) with b hb
    same_step set_filter_same hO (keep := keep) hy (xs := xs) (fun w hw => hx w (List.mem_cons_of_mem _ hw)) with zs hz
    split
    · refine Same.ok fun y hm => ?_
      rcases List.mem_cons.1 hm with rfl | hm
      · exact h1
      · exact hz y hm
    · exact Same.ok hz

/-- The elements of the entries only reach shared definitions. -/
def BagR (C : Reach) (xs : List BagEntry) : Prop := ∀ v m, BagEntry.BagEntry v m ∈ xs → RV C v
/-- The keys and values of the entries only reach shared definitions. -/
def MapR (C : Reach) (xs : List MapEntry) : Prop :=
  ∀ k v, MapEntry.MapEntry k v ∈ xs → RV C k ∧ RV C v

omit hve in
theorem BagR.cons {x : Value} {m : Int} {xs : List BagEntry} (hx : RV C x) (h : BagR C xs) :
    BagR C (.BagEntry x m :: xs) := fun v k hm => by
  rcases List.mem_cons.1 hm with e | hm
  · cases e; exact hx
  · exact h v k hm
omit hve in
theorem BagR.tail {x : BagEntry} {xs : List BagEntry} (h : BagR C (x :: xs)) : BagR C xs :=
  fun v k hm => h v k (List.mem_cons_of_mem _ hm)
omit hve in
theorem MapR.cons {k v : Value} {xs : List MapEntry} (hk : RV C k) (hv : RV C v) (h : MapR C xs) :
    MapR C (.MapEntry k v :: xs) := fun a b hm => by
  rcases List.mem_cons.1 hm with e | hm
  · cases e; exact ⟨hk, hv⟩
  · exact h a b hm
omit hve in
theorem MapR.tail {x : MapEntry} {xs : List MapEntry} (h : MapR C (x :: xs)) : MapR C xs :=
  fun v k hm => h v k (List.mem_cons_of_mem _ hm)

theorem bag_remove_same (hO : O.SoundRest) {v : Value} (hv : RV C v) : ∀ {xs : List BagEntry},
    BagR C xs → Same (BagR C) (bag_remove O P n xs v) (bag_remove O Q n xs v)
  | [], h => by simp only [bag_remove]; exact Same.ok h
  | .BagEntry x m :: xs, h => by
    simp only [bag_remove]
    have hx := h x m List.mem_cons_self
    same_step Same.of_eq (hve x v hx hv) with b hb
    split
    · exact Same.ok h.tail
    · same_step bag_remove_same hO hv h.tail with ys hy
      exact Same.ok (hy.cons hx)

theorem bag_set_same (hO : O.SoundRest) {v : Value} {m : Int} (hv : RV C v) {xs : List BagEntry}
    (h : BagR C xs) : Same (BagR C) (bag_set O P n xs v m) (bag_set O Q n xs v m) := by
  unfold bag_set
  same_step bag_remove_same hve hO hv h with ys hy
  split
  · exact Same.ok (hy.cons hv)
  · exact Same.ok hy

theorem bag_get_same' (hO : O.SoundRest) {v : Value} (hv : RV C v) {xs : List BagEntry}
    (h : BagR C xs) : O.bag_get P n xs v = O.bag_get Q n xs v :=
  bag_get_same hO fun x m hm => hve x v (h x m hm) hv

theorem bag_merge_same (hO : O.SoundRest) {op : BagOp} {ys : List BagEntry} (hy : BagR C ys) :
    ∀ {xs acc : List BagEntry}, BagR C acc → BagR C xs →
      Same (BagR C) (bag_merge O P n op acc xs ys) (bag_merge O Q n op acc xs ys)
  | [], acc, ha, _ => by simp only [bag_merge]; exact Same.ok ha
  | .BagEntry x m :: xs, acc, ha, hx => by
    simp only [bag_merge]
    have h1 := hx x m List.mem_cons_self
    same_step Same.of_eq (bag_get_same' hve hO h1 hy) with k hk
    same_step bag_set_same hve hO (m := bag_combine op m k) h1 ha with acc2 ha2
    exact bag_merge_same hO hy ha2 hx.tail

theorem bag_add_all_same (hO : O.SoundRest) : ∀ {xs acc : List BagEntry}, BagR C acc → BagR C xs →
      Same (BagR C) (bag_add_all O P n acc xs) (bag_add_all O Q n acc xs)
  | [], acc, ha, _ => by simp only [bag_add_all]; exact Same.ok ha
  | .BagEntry x m :: xs, acc, ha, hx => by
    simp only [bag_add_all]
    have h1 := hx x m List.mem_cons_self
    same_step Same.of_eq (bag_get_same' hve hO h1 ha) with k hk
    same_step bag_set_same hve hO (m := k + m) h1 ha with acc2 ha2
    exact bag_add_all_same hO ha2 hx.tail

theorem map_get_same' (hO : O.SoundRest) {xs : List MapEntry} {k d : Value} (h : MapR C xs)
    (hk : RV C k) (hd : RV C d) : Same (RV C) (O.map_get P n xs k d) (O.map_get Q n xs k d) := by
  refine ⟨map_get_same hO fun x w hm => hve x k (h x w hm).1 hk, fun v hv => ?_⟩
  rcases map_get_mem hO hv with rfl | ⟨x, hm⟩
  · exact hd
  · exact (h x v hm).2

theorem map_remove_same (hO : O.SoundRest) {k : Value} (hk : RV C k) : ∀ {xs : List MapEntry},
    MapR C xs → Same (MapR C) (map_remove O P n xs k) (map_remove O Q n xs k)
  | [], h => by simp only [map_remove]; exact Same.ok h
  | .MapEntry x w :: xs, h => by
    simp only [map_remove]
    have hx := h x w List.mem_cons_self
    same_step Same.of_eq (hve x k hx.1 hk) with b hb
    split
    · exact Same.ok h.tail
    · same_step map_remove_same hO hk h.tail with ys hy
      exact Same.ok (hy.cons hx.1 hx.2)

theorem map_put_same (hO : O.SoundRest) {k v : Value} (hk : RV C k) (hv : RV C v)
    {xs : List MapEntry} (h : MapR C xs) :
    Same (MapR C) (map_put O P n xs k v) (map_put O Q n xs k v) := by
  unfold map_put
  same_step map_remove_same hve hO hk h with ys hy
  exact Same.ok (hy.cons hk hv)

theorem map_without_same (hO : O.SoundRest) {ks : List Value} (hk : ∀ k ∈ ks, RV C k) :
    ∀ {xs : List MapEntry}, MapR C xs →
      Same (MapR C) (map_without O P n xs ks) (map_without O Q n xs ks)
  | [], h => by simp only [map_without]; exact Same.ok h
  | .MapEntry x w :: xs, h => by
    simp only [map_without]
    have hx := h x w List.mem_cons_self
    same_step Same.of_eq (set_contains_same hO fun k hm => hve k x (hk k hm) hx.1) with b hb
    same_step map_without_same hO hk h.tail with ys hy
    split
    · exact Same.ok hy
    · exact Same.ok (hy.cons hx.1 hx.2)

theorem map_take_same (hO : O.SoundRest) {xs : List MapEntry} {d : Value} (hx : MapR C xs)
    (hd : RV C d) : ∀ {ks : List Value} {acc : List MapEntry}, MapR C acc → (∀ k ∈ ks, RV C k) →
      Same (MapR C) (map_take O P n acc ks xs d) (map_take O Q n acc ks xs d)
  | [], acc, ha, _ => by simp only [map_take]; exact Same.ok ha
  | k :: ks, acc, ha, hk => by
    simp only [map_take]
    have h1 := hk k List.mem_cons_self
    same_step map_get_same' hve hO hx h1 hd with v hv
    same_step map_put_same hve hO h1 hv ha with acc2 ha2
    exact map_take_same hO hx hd ha2 fun a h => hk a (List.mem_cons_of_mem _ h)

end

end Inox.Unused
