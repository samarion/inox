/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.ExtTy
import Inox.Joined.ExtTypes
import Inox.Joined.PropLink
import Inox.Joined.Stored
import Inox.Joined.FoEq
import Inox.Lowered.TypingOf
import Inox.Joined.FnTyErase

/-!
# First-order types at which extensional equality and typing go by the shapes of values

At every first-order type, two values are extensionally equal exactly when their normal forms for
the equality are the same (`ext_canonD`). At the types of `shTy`, that is when they are the same up
to the order in which their sets and maps list their elements (`resT0_of_sh`), and the semantics
gives the type exactly the values of its shape (`argT0_of_sh`): primitive types, type parameters,
tuples, sets and maps whose elements and keys are of types that the semantics compares as values,
and datatypes of the sorts of `shSorts`, without invariants, custom equalities nor refined fields,
whose fields are of such types.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {O : Oracle} {P : Program}

/-! ## Extensional equality at first-order types -/

theorem ext_rhs (hEC : O.ExtCoherent) (a b : Value) :
    O.ext_equal P a b = O.rhsWith O.answer (.ext_equal P a b) := hEC P a b

/-- At a first-order type, extensional equality compares the normal forms for the equality. -/
theorem ext_canonD (hO : O.Sound) (hEC : O.ExtCoherent) : ∀ (s : Nat) (T : Ty) (a b : Value),
    sizeOf a < s → sizeOf b < s → Fo P T → valTy (pCs P) (pSs P) T a = true →
    valTy (pCs P) (pSs P) T b = true → (O.ext_equal P a b = true ↔ canonD a = canonD b) := by
  intro s
  induction s with
  | zero => intro T a b h; omega
  | succ s ih =>
    have hl : ∀ (Ts : List Ty) (xs ys : List Value), (∀ x ∈ xs, sizeOf x < s) →
        (∀ y ∈ ys, sizeOf y < s) →
        foTys (pSs P) (foSorts (pCs P) (pSs P)) Ts = true →
        valTys (pCs P) (pSs P) Ts xs = true → valTys (pCs P) (pSs P) Ts ys = true →
        (all_ext_equal O P xs ys = true ↔ canonDs xs = canonDs ys) := by
      intro Ts
      induction Ts with
      | nil => intro xs ys _ _ _ h1 h2; cases xs <;> cases ys <;> simp_all [valTys, all_ext_equal]
      | cons U Us ihs =>
        intro xs ys hs hs' hF h1 h2
        cases xs <;> cases ys <;> simp only [valTys, Bool.false_eq_true, Bool.and_eq_true] at h1 h2
        rename_i x xs y ys
        simp only [foTys, Bool.and_eq_true] at hF
        simp only [all_ext_equal, canonDs, Bool.and_eq_true, List.cons.injEq]
        rw [ih U x y (hs x List.mem_cons_self) (hs' y List.mem_cons_self) hF.1 h1.1 h2.1,
          ihs xs ys (fun z hz => hs z (List.mem_cons_of_mem _ hz))
            (fun z hz => hs' z (List.mem_cons_of_mem _ hz)) hF.2 h1.2 h2.2]
    intro T0 a b hs hs' hT0 h10 h20
    obtain ⟨hf, -, hnr⟩ := unref_fo_valTy (cs := pCs P) (ss := pSs P)
      (E := foSorts (pCs P) (pSs P)) T0 a
    have hT : Fo P (unrefTy T0) := hf.trans hT0
    have h1 := (unref_fo_valTy (E := foSorts (pCs P) (pSs P)) T0 a).2.1.trans h10
    have h2 := (unref_fo_valTy (E := foSorts (pCs P) (pSs P)) T0 b).2.1.trans h20
    generalize unrefTy T0 = T at hT h1 h2 hnr
    clear hf h10 h20 hT0
    have hve : (∃ fuel : Int, O.value_eq P fuel a b = .Ok true) ↔ canonD a = canonD b := by
      simp only [decide_eq_true_eq, value_eq_canonD hO.toSoundRest hT h1 h2, Result.Ok.injEq,
        exists_const]
    rw [ext_rhs hEC]
    cases T
    case RefinementType x U p => exact absurd rfl (hnr x U p)
    case TupleType Ts =>
      cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at h1
      cases b <;> simp only [valTy, baseV, Bool.false_eq_true] at h2
      simp only [Fo, foTy] at hT
      simp only [Value.TupleV.sizeOf_spec] at hs hs'
      simp only [Oracle.rhsWith, all_ext_equal_with_answer, canonD, Value.TupleV.injEq]
      exact hl Ts _ _ (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
        (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hT h1 h2
    case ADTType sn tps =>
      cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at h1
      cases b <;> simp only [valTy, baseV, Bool.false_eq_true] at h2
      rename_i c t xs c' t' ys
      simp only [Value.ADTV.sizeOf_spec] at hs hs'
      split at h1
      · rename_i Fs hFs
        have hse := sort_equality_none_of_fo hFs hT
        simp only [Oracle.rhsWith, all_ext_equal_with_answer, hse, canonD, Value.ADTV.injEq,
          true_and, Bool.and_eq_true, decide_eq_true_eq]
        by_cases hc : c = c'
        · subst hc
          simp only [hFs, Bool.and_eq_true] at h1 h2
          simp only [true_and]
          exact hl _ _ _ (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
            (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
            (ctorTys_foTys hFs hT) h1.2 h2.2
        · simp [hc]
      · simp at h1
    case SetType U =>
      cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at h1
      cases b <;> simp only [valTy, baseV, Bool.false_eq_true] at h2
      rename_i t xs t' ys
      simp only [Fo, foTy] at hT
      simp only [Bool.and_eq_true] at h1 h2
      have h1 := valAll_iff.mp h1.1
      have h2 := valAll_iff.mp h2.1
      simp only [Value.SetV.sizeOf_spec] at hs hs'
      simp only [Oracle.rhsWith, ext_subset_with_answer, Bool.and_eq_true, ext_subset_eq_true,
        ext_member_eq_true, canonD_set_eq]
      have hx : ∀ x ∈ xs, sizeOf x < s := fun x hx => by have := List.sizeOf_lt_of_mem hx; omega
      have hy : ∀ x ∈ ys, sizeOf x < s := fun x hx => by have := List.sizeOf_lt_of_mem hx; omega
      refine and_congr (forall₂_congr fun x hm => exists_congr fun y => and_congr_right fun hm' => ?_)
        (forall₂_congr fun y hm => exists_congr fun x => and_congr_right fun hm' => ?_)
      · rw [ih U x y (hx x hm) (hy y hm') hT (h1 x hm) (h2 y hm')]; exact eq_comm
      · rw [ih U y x (hy y hm) (hx x hm') hT (h2 y hm) (h1 x hm')]; exact eq_comm
    all_goals first
      | (simp [Fo, foTy] at hT; done)
      | (cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at h1
         simpa only [Oracle.rhsWith, decide_eq_true_eq] using hve)

/-! ## The types -/

/-- The types of `shTy` in the program. -/
abbrev Sh (P : Program) (T : Ty) : Prop :=
  shTy (pSs P) (shSorts (pCs P) (pSs P)) (fun _ => true) T = true

theorem shSorts_ok {cs : List Constructor} {ss : List ADTSort} {s : Id} (h : s ∈ shSorts cs ss) :
    sortFieldsSh cs ss (shSorts cs ss) s = true ∧ s ∈ foSorts cs ss := by
  unfold shSorts at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i hall
    rw [ite_eq_left hall]
    have := List.all_eq_true.mp hall s h
    simpa only [Bool.and_eq_true, List.contains_iff_mem] using this
  · simp at h

theorem shTys_iff {ss : List ADTSort} {S : List Id} {bd : Id → Bool} : ∀ {Ts : List Ty},
    shTys ss S bd Ts = true ↔ ∀ T ∈ Ts, shTy ss S bd T = true
  | [] => by simp [shTys]
  | T :: Ts => by simp [shTys, shTys_iff (Ts := Ts)]

/-- The induction principle of the types of `shTy`. -/
theorem shTy_rec {ss : List ADTSort} {S : List Id} {bd : Id → Bool} {motive : Ty → Prop}
    (prim : ∀ T, shPrim T = true → motive T)
    (tp : ∀ x, bd x = true → motive (.TypeParameter x))
    (tuple : ∀ Ts, (∀ T ∈ Ts, motive T) → motive (.TupleType Ts))
    (set : ∀ T, keyTy T = true → motive (.SetType T))
    (map : ∀ K V, keyTy K = true → motive V → motive (.MapType K V))
    (adt : ∀ s Ts, s ∈ S → sortAr ss s Ts.length = true → (∀ T ∈ Ts, motive T) →
      motive (.ADTType s Ts)) :
    ∀ (n : Nat) (T : Ty), sizeOf T < n → shTy ss S bd T = true → motive T
  | 0, _, hn, _ => by omega
  | n + 1, T, hn, h => by
    have ih := shTy_rec prim tp tuple set map adt n
    cases T
    case TypeParameter x => exact tp x (by simpa only [shTy] using h)
    case TupleType Ts =>
      simp only [shTy, shTys_iff] at h
      simp only [Ty.TupleType.sizeOf_spec] at hn
      exact tuple Ts fun T hT => ih T (by have := List.sizeOf_lt_of_mem hT; omega) (h T hT)
    case SetType T => exact set T (by simpa only [shTy] using h)
    case MapType K V =>
      simp only [shTy, Bool.and_eq_true] at h
      simp only [Ty.MapType.sizeOf_spec] at hn
      exact map K V h.1 (ih V (by omega) h.2)
    case ADTType s Ts =>
      simp only [shTy, Bool.and_eq_true, shTys_iff, List.contains_iff_mem] at h
      simp only [Ty.ADTType.sizeOf_spec] at hn
      exact adt s Ts h.1.1 h.1.2 fun T hT =>
        ih T (by have := List.sizeOf_lt_of_mem hT; omega) (h.2 T hT)
    all_goals first
      | exact prim _ (by simpa only [shTy] using h)

theorem keyTy_prim {T : Ty} (h : keyTy T = true) : shPrim T = true := by
  cases T <;> simp_all [keyTy, shPrim]

section Sh
variable {ss : List ADTSort} {S : List Id} {bd : Id → Bool}

theorem sh_fo {cs : List Constructor} : ∀ {T : Ty}, shTy ss (shSorts cs ss) bd T = true →
    foTy ss (foSorts cs ss) T = true := by
  intro T h
  refine shTy_rec (motive := fun T => foTy ss (foSorts cs ss) T = true) ?_ ?_ ?_ ?_ ?_ ?_ _ T
    (Nat.lt_succ_self _) h
  · intro T h; cases T <;> simp_all [shPrim, foTy]
  · intro x _; simp [foTy]
  · intro Ts h; simp only [foTy, foTys_all]; exact h
  · intro T h; cases T <;> simp_all [keyTy, foTy]
  · intro K V hK hV
    simp only [foTy, hV, Bool.and_true]; cases K <;> simp_all [keyTy, foTy]
  · intro s Ts hs _ h
    obtain ⟨h1, h2⟩ := shSorts_ok hs
    simp only [foTy, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, foTys_all]
    refine ⟨⟨?_, h2⟩, h⟩
    unfold sortFieldsSh at h1
    split at h1
    · next hl => simp [sortEq, hl]
    · cases h1

theorem erase_all_id : ∀ {Ts : List Ty}, (∀ T ∈ Ts, erase T = T) → erase_all Ts = Ts
  | [], _ => rfl
  | T :: Ts, h => by
    rw [erase_all_cons, h T (.head _), erase_all_id fun U hU => h U (.tail _ hU)]

theorem sh_erase {T : Ty} (h : shTy ss S bd T = true) : erase T = T := by
  refine shTy_rec (motive := fun T => erase T = T) ?_ ?_ ?_ ?_ ?_ ?_ _ T (Nat.lt_succ_self _) h
  · intro T h; cases T <;> simp_all [shPrim, erase]
  · intro x _; simp [erase]
  · intro Ts h; simp only [erase, erase_all_id h]
  · intro T h; cases T <;> simp_all [keyTy, erase]
  · intro K V hK hV; simp only [erase, hV]; cases K <;> simp_all [keyTy, erase]
  · intro s Ts _ _ h; simp only [erase, erase_all_id h]

theorem dsubsts_length (σ : Id → Option Ty) : ∀ Ts : List Ty,
    (Inox.TypeSubst.dsubsts σ Ts).length = Ts.length
  | [] => rfl
  | _ :: Ts => by simp [Inox.TypeSubst.dsubsts, dsubsts_length σ Ts]

theorem mem_dsubsts {σ : Id → Option Ty} {U : Ty} : ∀ {Ts : List Ty},
    U ∈ Inox.TypeSubst.dsubsts σ Ts → ∃ T ∈ Ts, U = Inox.TypeSubst.dsubst σ T
  | [], h => by simp [Inox.TypeSubst.dsubsts] at h
  | T :: Ts, h => by
    simp only [Inox.TypeSubst.dsubsts, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨T, .head _, rfl⟩
    · obtain ⟨T', hT, h⟩ := mem_dsubsts h; exact ⟨T', .tail _ hT, h⟩

/-- Types of `shTy` keep to it where their type parameters are replaced by such types. -/
theorem sh_dsubst {bd' : Id → Bool} {σ : Id → Option Ty}
    (hσ : ∀ x, bd x = true → ∃ U, σ x = some U ∧ shTy ss S bd' U = true) {T : Ty}
    (h : shTy ss S bd T = true) : shTy ss S bd' (Inox.TypeSubst.dsubst σ T) = true := by
  refine shTy_rec (motive := fun T => shTy ss S bd' (Inox.TypeSubst.dsubst σ T) = true)
    ?_ ?_ ?_ ?_ ?_ ?_ _ T (Nat.lt_succ_self _) h
  · intro T h; cases T <;> simp_all [shPrim, Inox.TypeSubst.dsubst, shTy]
  · intro x hx
    obtain ⟨U, h1, h2⟩ := hσ x hx
    simpa only [Inox.TypeSubst.dsubst, h1] using h2
  · intro Ts h
    simp only [Inox.TypeSubst.dsubst, shTy, shTys_iff]
    intro U hU
    obtain ⟨T, hT, rfl⟩ := mem_dsubsts hU
    exact h T hT
  · intro T h; cases T <;> simp_all [keyTy, Inox.TypeSubst.dsubst, shTy]
  · intro K V hK hV
    simp only [Inox.TypeSubst.dsubst, shTy, hV, Bool.and_true]
    cases K <;> simp_all [keyTy, Inox.TypeSubst.dsubst]
  · intro s Ts hs ha h
    simp only [Inox.TypeSubst.dsubst, shTy, dsubsts_length, ha, Bool.and_true, Bool.and_eq_true,
      shTys_iff, List.contains_iff_mem]
    refine ⟨hs, fun U hU => ?_⟩
    obtain ⟨T, hT, rfl⟩ := mem_dsubsts hU
    exact h T hT

/-- Types of `shTy` read no variables. -/
theorem sh_closed (z : Id) {T : Ty} (h : shTy ss S bd T = true) : occurs_free_type z T = false := by
  have hl : ∀ Ts : List Ty, (∀ T ∈ Ts, occurs_free_type z T = false) →
      occurs_free_types z Ts = false := by
    intro Ts
    induction Ts with
    | nil => intro _; simp [occurs_free_types]
    | cons T Ts ih =>
      intro h
      simp only [occurs_free_types, h T (.head _), ih fun U hU => h U (.tail _ hU), Bool.or_false]
  refine shTy_rec (motive := fun T => occurs_free_type z T = false) ?_ ?_ ?_ ?_ ?_ ?_ _ T
    (Nat.lt_succ_self _) h
  · intro T h; cases T <;> simp_all [shPrim, occurs_free_type]
  · intro x _; simp [occurs_free_type]
  · intro Ts h; simp only [occurs_free_type, hl Ts h]
  · intro T h; cases T <;> simp_all [keyTy, occurs_free_type]
  · intro K V hK hV
    simp only [occurs_free_type, hV, Bool.or_false]; cases K <;> simp_all [keyTy, occurs_free_type]
  · intro s Ts _ _ h; simp only [occurs_free_type, hl Ts h]

theorem sh_pair (tenv : List TypeBinding) {T : Ty} (h : shTy ss S bd T = true) :
    pair_type tenv tenv [] T T = some [] := by
  obtain ⟨ps, hps, -⟩ :=
    Inox.Equivalent.refl_type (Inox.Equivalent.TEq.self tenv) Inox.Equivalent.Diag.nil T
  rw [hps]
  cases ps with
  | nil => rfl
  | cons p ps =>
    obtain ⟨x, y⟩ := p
    have hf := ((Inox.Equivalent.fr_all (tys1 := tenv) (tys2 := tenv) (sizeOf T + 1)).2 T
      (Nat.lt_succ_self _) [] T) _ hps x y List.mem_cons_self
    exact absurd hf.2.2.1 (by simp [sh_closed x h])

end Sh

/-! ## Values of the types -/

theorem keyTy_val {T : Ty} (hT : keyTy T = true) {v : Value} {cs : List Constructor}
    {ss : List ADTSort} (h : valTy cs ss T v = true) :
    canonD v = v ∧ canonP v = v ∧ eq_prim v = true ∧ scalarK v = true := by
  cases T <;> simp only [keyTy, Bool.false_eq_true] at hT <;> cases v <;>
    simp_all [valTy, baseV, canonD, canonP, eq_prim, scalarK]

/-- Values that the semantics compares as values are distinct where `prims_distinct` finds them
so. -/
theorem prims_nodup_iff {xs : List Value} (h : ∀ x ∈ xs, eq_prim x = true) :
    prims_distinct xs = true ↔ xs.Nodup := by
  rw [prims_distinct_iff]
  exact ⟨fun hp => hp.imp_of_mem fun ha _ hne => hne (h _ ha), fun hp => hp.imp (S := fun a b => eq_prim a = true → a ≠ b) fun hne _ => hne⟩

theorem distinct_key (hO : O.Sound) {n : Int} {T : Ty} (hT : keyTy T = true) (hF : Fo P T) :
    ∀ {xs : List Value}, (∀ x ∈ xs, valTy (pCs P) (pSs P) T x = true) →
      (distinct_values O P n xs = .Ok true ↔ xs.Nodup)
  | [], _ => by simp [distinct_values]
  | x :: xs, h => by
    have ih := distinct_key hO (n := n) hT hF fun y hy => h y (.tail _ hy)
    classical
    have hx := h x (.head _)
    have hc : has_closure x = false := fo_no_closure hF hx
    have hs : O.set_contains P n xs x = .Ok (decide (x ∈ xs)) := by
      rw [set_contains_c hO.toSoundRest fun y hy =>
        value_eq_canonD hO.toSoundRest hF (h y (.tail _ hy)) hx]
      congr 1
      rw [decide_eq_decide]
      constructor
      · rintro ⟨y, hy, he⟩
        rw [(keyTy_val hT (h y (.tail _ hy))).1, (keyTy_val hT hx).1] at he
        exact he ▸ hy
      · exact fun hm => ⟨x, hm, rfl⟩
    simp only [distinct_values, hc, hs, Bool.false_eq_true, dite_false, List.nodup_cons]
    by_cases hm : x ∈ xs
    · simp [hm]
    · simp [hm, ih]

theorem eq_of_single {α : Type} {l1 l2 : List α} (h1 : l1.Nodup) (h2 : l2.Nodup)
    (hs : ∀ x ∈ l1, ∀ y ∈ l1, x = y) (hm : ∀ x, x ∈ l1 ↔ x ∈ l2) : l1 = l2 := by
  have one : ∀ {l : List α}, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, x = y) → l = [] ∨ ∃ x, l = [x] := by
    intro l hn hs
    match l with
    | [] => exact .inl rfl
    | [x] => exact .inr ⟨x, rfl⟩
    | x :: y :: l =>
      have := hs x (by simp) y (by simp)
      subst this
      simp at hn
  have hs2 : ∀ x ∈ l2, ∀ y ∈ l2, x = y := fun x hx y hy => hs x ((hm x).2 hx) y ((hm y).2 hy)
  rcases one h1 hs with rfl | ⟨x, rfl⟩ <;> rcases one h2 hs2 with rfl | ⟨y, rfl⟩
  · rfl
  · exact absurd ((hm y).2 (by simp)) (by simp)
  · exact absurd ((hm x).1 (by simp)) (by simp)
  · have := (hm x).1 (by simp)
    simp only [List.mem_singleton] at this
    rw [this]

theorem map_keys_eq : ∀ es : List MapEntry, map_keys es = es.map entryKey
  | [] => rfl
  | .MapEntry k v :: es => by simp [map_keys, entryKey, map_keys_eq es]

/-- Of entries of distinct keys that are their normal forms, at most one is of a class. -/
theorem clsE_single {es : List MapEntry} (hk : (es.map entryKey).Nodup)
    (hc : ∀ e ∈ es, canonD (entryKey e) = entryKey e) (κ : Int) :
    clsE κ es = [] ∨ ∃ e ∈ es, clsE κ es = [e] ∧ eqKey (entryKey e) = κ := by
  have hn : ((clsE κ es).map entryKey).Nodup :=
    hk.sublist ((List.filter_sublist (l := es)).map _)
  match h : clsE κ es with
  | [] => exact .inl rfl
  | [e] =>
    have : e ∈ clsE κ es := by rw [h]; simp
    simp only [clsE, List.mem_filter, decide_eq_true_eq] at this
    exact .inr ⟨e, this.1, rfl, this.2⟩
  | e :: f :: l =>
    have h1 : e ∈ clsE κ es := by rw [h]; simp
    have h2 : f ∈ clsE κ es := by rw [h]; simp
    simp only [clsE, List.mem_filter, decide_eq_true_eq] at h1 h2
    have := eqKey_eq_iff.mp (h1.2.trans h2.2.symm)
    rw [hc e h1.1, hc f h2.1] at this
    rw [h] at hn
    simp [this] at hn

/-- The fields of a constructor at type arguments of `shTy`: the types of the fields with the type
arguments in place of the type parameters, which are of `shTy`. -/
theorem sh_ctor {cs : List Constructor} {ss : List ADTSort} {s : Id} {tps : List Ty} {bd : Id → Bool}
    (hT : shTy ss (shSorts cs ss) bd (.ADTType s tps) = true) {c c0 : Id} {fs : List Param}
    (hc : lookup_ctor cs c = .Ok (.Constructor c0 s fs)) :
    ∃ s0 tparams, lookup_sort ss s = .Ok (.Sort s0 tparams none none) ∧
      (∀ F ∈ param_types fs, shTy ss (shSorts cs ss) (tparams.contains ·) F = true) ∧
      ∃ Fs, ctorTys cs ss s tps c = some Fs ∧ erase_all Fs = (param_types fs).map
        (Inox.TypeSubst.dsubst (Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types tparams tps []))) ∧
      ∀ F ∈ erase_all Fs, shTy ss (shSorts cs ss) bd F = true := by
  simp only [shTy, Bool.and_eq_true, List.contains_iff_mem, shTys_iff] at hT
  obtain ⟨⟨hs, har⟩, hts⟩ := hT
  have h1 := (shSorts_ok hs).1
  unfold sortFieldsSh at h1
  split at h1
  · next s0 tparams hl =>
    have hF := List.all_eq_true.mp h1 _ (lookup_ctor_mem' hc)
    simp only [bne_self_eq_false, Bool.false_or, List.all_eq_true] at hF
    simp only [sortAr, hl, beq_iff_eq] at har
    have hσ : ∀ x, tparams.contains x = true → ∃ U,
        Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types tparams tps []) x = some U ∧
          shTy ss (shSorts cs ss) bd U = true := by
      intro x hx
      rw [Inox.TypeSubst.bindS_bind_types_lookup]
      have key : ∀ (ids : List Id) (Us : List Ty), ids.length = Us.length → x ∈ ids →
          ∃ U ∈ Us, (ids.zip Us).lookup x = some U := by
        intro ids
        induction ids with
        | nil => intro _ _ h; simp at h
        | cons y ids ih =>
          intro Us hlen hm
          cases Us with
          | nil => simp at hlen
          | cons U Us =>
            simp only [List.zip_cons_cons, List.lookup_cons]
            by_cases hxy : x = y
            · subst hxy; exact ⟨U, by simp, by simp⟩
            · have hb : (x == y) = false := by simp [hxy]
              obtain ⟨U', hU, he⟩ := ih Us (by simpa using hlen)
                ((List.mem_cons.mp hm).resolve_left hxy)
              exact ⟨U', by simp [hU], by rw [hb]; exact he⟩
      obtain ⟨U, hU, he⟩ := key tparams tps har (by simpa using hx)
      exact ⟨U, he, hts U hU⟩
    have hsh : ∀ F ∈ param_types fs, shTy ss (shSorts cs ss) bd (Inox.TypeSubst.dsubst
        (Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types tparams tps [])) F) = true :=
      fun F hm => sh_dsubst hσ (hF F hm)
    have hFs : erase_all ((param_types fs).map (esubst fun x => (tparams.zip tps).lookup x)) =
        (param_types fs).map (Inox.TypeSubst.dsubst
          (Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types tparams tps []))) := by
      rw [show (fun x => (tparams.zip tps).lookup x) = Inox.TypeSubst.bindS Inox.TypeSubst.noS
        (bind_types tparams tps []) from
          funext fun x => (Inox.TypeSubst.bindS_bind_types_lookup tparams tps x).symm]
      generalize param_types fs = l at hsh
      induction l with
      | nil => rfl
      | cons F l ih =>
        rw [List.map_cons, List.map_cons, erase_all_cons, ih fun F h => hsh F (.tail _ h), esubst,
          erase_tsubst_dsubst (fun _ => rfl) F, sh_erase (hsh F (.head _))]
    refine ⟨s0, tparams, hl, hF, _, by simp [ctorTys, hc, hl, har], hFs, fun F hm => ?_⟩
    rw [hFs] at hm
    obtain ⟨F0, hm0, rfl⟩ := List.mem_map.mp hm
    exact hsh F0 hm0
  · cases h1

theorem sh_fields {cs : List Constructor} {ss : List ADTSort} {s : Id} {tps : List Ty}
    {bd : Id → Bool} {c : Id} {Fs : List Ty} (hF : ctorTys cs ss s tps c = some Fs)
    (hT : shTy ss (shSorts cs ss) bd (.ADTType s tps) = true) :
    ∀ F ∈ erase_all Fs, shTy ss (shSorts cs ss) bd F = true := by
  match hk : lookup_ctor cs c, hsr : lookup_sort ss s with
  | .Ok (.Constructor c' s' fl), .Ok (.Sort nm tparams inv eqf) =>
    have hF0 := hF
    simp only [ctorTys, hk, hsr] at hF
    split at hF
    · rename_i hss
      simp only [Bool.and_eq_true, beq_iff_eq] at hss
      obtain ⟨rfl, -⟩ := hss
      obtain ⟨_, _, _, _, Fs', h1, _, h2⟩ := sh_ctor hT hk
      rw [hF0] at h1
      cases h1
      exact h2
    · cases hF
  | .Ok (.Constructor ..), .Stuck | .Ok (.Constructor ..), .OutOfFuel
  | .Stuck, _ | .OutOfFuel, _ => simp [ctorTys, hk, hsr] at hF

/-- Values of a type of `shTy` that the equality finds the same are the same up to the order of
their sets and maps. -/
theorem canonP_of_canonD : ∀ (s : Nat) (T : Ty) (a b : Value), sizeOf a < s → sizeOf b < s → Sh P T →
    valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true → canonD a = canonD b →
    canonP a = canonP b := by
  intro s
  induction s with
  | zero => intro T a b h; omega
  | succ s ih =>
    have hl : ∀ (Ts : List Ty) (xs ys : List Value), (∀ x ∈ xs, sizeOf x < s) →
        (∀ y ∈ ys, sizeOf y < s) → (∀ T ∈ Ts, Sh P T) →
        valTys (pCs P) (pSs P) Ts xs = true → valTys (pCs P) (pSs P) Ts ys = true →
        canonDs xs = canonDs ys → canonPs xs = canonPs ys := by
      intro Ts
      induction Ts with
      | nil => intro xs ys _ _ _ h1 h2 _; cases xs <;> cases ys <;> simp_all [valTys]
      | cons U Us ihs =>
        intro xs ys hs hs' hF h1 h2 he
        cases xs <;> cases ys <;> simp only [valTys, Bool.false_eq_true, Bool.and_eq_true] at h1 h2
        rename_i x xs y ys
        simp only [canonDs, List.cons.injEq] at he
        simp only [canonPs]
        rw [ih U x y (hs x List.mem_cons_self) (hs' y List.mem_cons_self) (hF U (.head _)) h1.1 h2.1
            he.1,
          ihs xs ys (fun z hz => hs z (List.mem_cons_of_mem _ hz))
            (fun z hz => hs' z (List.mem_cons_of_mem _ hz)) (fun T hT => hF T (.tail _ hT)) h1.2
            h2.2 he.2]
    intro T a b hs hs' hT h1 h2 he
    cases T
    case TupleType Ts =>
      cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at h1
      cases b <;> simp only [valTy, baseV, Bool.false_eq_true] at h2
      simp only [Sh, shTy, shTys_iff] at hT
      simp only [Value.TupleV.sizeOf_spec] at hs hs'
      simp only [canonD, Value.TupleV.injEq] at he
      simp only [canonP]
      rw [hl Ts _ _ (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
        (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hT h1 h2 he]
    case ADTType sn tps =>
      cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at h1
      cases b <;> simp only [valTy, baseV, Bool.false_eq_true] at h2
      simp only [Value.ADTV.sizeOf_spec] at hs hs'
      simp only [canonD, Value.ADTV.injEq, true_and] at he
      obtain ⟨rfl, he⟩ := he
      split at h1
      · rename_i Fs hFs
        simp only [hFs, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
        simp only [canonP]
        rw [hl _ _ _ (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
          (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) (fun T hF => sh_fields hFs hT T hF)
          h1.2 h2.2 he, h1.1, h2.1]
      · simp at h1
    case SetType U =>
      cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at h1
      cases b <;> simp only [valTy, baseV, Bool.false_eq_true] at h2
      rename_i t xs t' ys
      simp only [Sh, shTy] at hT
      simp only [storedOk, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      have hx := fun x hx => keyTy_val hT (valAll_iff.mp h1.1 x hx)
      have hy := fun x hx => keyTy_val hT (valAll_iff.mp h2.1 x hx)
      have nx := (prims_nodup_iff fun x h => (hx x h).2.2.1).mp h1.2.2
      have ny := (prims_nodup_iff fun x h => (hy x h).2.2.1).mp h2.2.2
      refine canonP_set_iff.mpr ⟨h1.2.1.trans h2.2.1.symm, fun κ => congrArg canonPs ?_⟩
      obtain ⟨m1, m2⟩ := canonD_set_eq.mp he
      refine eq_of_single (nx.filter _) (ny.filter _) (fun x h y h' => ?_) fun x => ?_
      · have h := mem_cls.mp h
        have h' := mem_cls.mp h'
        have := eqKey_eq_iff.mp (h.2.trans h'.2.symm)
        rwa [(hx x h.1).1, (hx y h'.1).1] at this
      · refine mem_cls.trans (Iff.trans (and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩)
          mem_cls.symm)
        · obtain ⟨y, hm, he⟩ := m1 x h
          rw [(hy y hm).1, (hx x h).1] at he
          exact he ▸ hm
        · obtain ⟨y, hm, he⟩ := m2 x h
          rw [(hx y hm).1, (hy x h).1] at he
          exact he ▸ hm
    case MapType K V =>
      cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at h1
      cases b <;> simp only [valTy, baseV, Bool.false_eq_true] at h2
      rename_i k t xs d k' t' ys e
      simp only [Sh, shTy, Bool.and_eq_true] at hT
      simp only [storedOk, Bool.and_eq_true, decide_eq_true_eq, map_keys_eq] at h1 h2
      simp only [Value.MapV.sizeOf_spec] at hs hs'
      have vx := valMap_iff.mp h1.1.1.1
      have vy := valMap_iff.mp h2.1.1.1
      have hx := fun x hx => keyTy_val hT.1 (vx x hx).1
      have hy := fun x hx => keyTy_val hT.1 (vy x hx).1
      have nx := (prims_nodup_iff fun x h => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h; exact (hx z hz).2.2.1).mp h1.1.2.2
      have ny := (prims_nodup_iff fun x h => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h; exact (hy z hz).2.2.1).mp h2.1.2.2
      have sz : ∀ {es : List MapEntry} {z : MapEntry}, z ∈ es → sizeOf (entryVal z) < sizeOf es := by
        intro es z hz
        have := List.sizeOf_lt_of_mem hz
        obtain ⟨u, w⟩ := z
        simp only [MapEntry.MapEntry.sizeOf_spec] at this
        simp only [entryVal]; omega
      obtain ⟨hd, m1, m2⟩ := canonD_map_eq.mp he
      have hde := ih V d e (by omega) (by omega) hT.2 h1.1.1.2 h2.1.1.2 hd
      refine canonP_map_iff.mpr ⟨h1.1.2.1.trans h2.1.2.1.symm, h1.2.trans h2.2.symm, fun κ => ?_, hde⟩
      have look : ∀ (es : List MapEntry) (κ' δ : Value), eqKey κ' = κ →
          lookupC (canonDE es) (canonD κ') δ =
            ((clsE κ es).head?.map fun e => canonD (entryVal e)).getD δ := by
        rintro es κ' δ rfl; exact lookupC_filter κ' δ es
      rcases clsE_single nx (fun x h => (hx x h).1) κ with e1 | ⟨x, hmx, e1, kx⟩ <;>
        rcases clsE_single ny (fun x h => (hy x h).1) κ with e2 | ⟨y, hmy, e2, ky⟩
      · rw [e1, e2]
      · have := m2 y hmy
        rw [look ys _ _ ky, look xs _ _ ky, e1, e2] at this
        simp only [List.head?_cons, Option.map_some, Option.getD_some, List.head?_nil,
          Option.map_none, Option.getD_none] at this
        have hv := ih V _ d (by have := sz hmy; omega) (by omega) hT.2 (vy y hmy).2 h1.1.1.2 this
        obtain ⟨u, w⟩ := y
        have hs := (hy _ hmy).2
        simp only [entryKey, entryVal] at hs hv
        rw [e1, e2]
        simp [canonPE, dropC, entryKey, entryVal, hv, hs.1, hs.2.2]
      · have := m1 x hmx
        rw [look xs _ _ kx, look ys _ _ kx, e1, e2] at this
        simp only [List.head?_cons, Option.map_some, Option.getD_some, List.head?_nil,
          Option.map_none, Option.getD_none] at this
        have hv := ih V _ d (by have := sz hmx; omega) (by omega) hT.2 (vx x hmx).2 h1.1.1.2
          (this.trans hd.symm)
        obtain ⟨u, w⟩ := x
        have hs := (hx _ hmx).2
        simp only [entryKey, entryVal] at hs hv
        rw [e1, e2]
        simp [canonPE, dropC, entryKey, entryVal, hv, hs.1, hs.2.2]
      · have := m1 x hmx
        rw [look xs _ _ kx, look ys _ _ kx, e1, e2] at this
        simp only [List.head?_cons, Option.map_some, Option.getD_some] at this
        have hv := ih V _ _ (by have := sz hmx; omega) (by have := sz hmy; omega) hT.2 (vx x hmx).2
          (vy y hmy).2 this
        have hk := eqKey_eq_iff.mp (kx.trans ky.symm)
        rw [(hx x hmx).1, (hy y hmy).1] at hk
        obtain ⟨u, w⟩ := x
        obtain ⟨u', w'⟩ := y
        simp only [entryKey, entryVal] at hk hv
        rw [e1, e2]
        simp only [canonPE, hk, hv]
    all_goals first
      | (simp [Sh, shTy, shPrim] at hT; done)
      | (cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at h1
         cases b <;> simp only [valTy, baseV, Bool.false_eq_true] at h2
         first | rfl | (simp only [canonD] at he; rw [he]))

/-- At the types of `shTy`, extensional equality is the equality of values up to the order of
their sets and maps. -/
theorem resT0_of_sh (hO : O.Sound) (hEC : O.ExtCoherent) {T : Ty} (hT : Sh P T) : ResT0 O P T :=
  ⟨sh_fo hT, fun a b ha hb => (ext_canonD hO hEC (max (sizeOf a) (sizeOf b) + 1) T a b (by omega)
    (by omega) (sh_fo hT) ha hb).trans
      ⟨canonP_of_canonD _ T a b (Nat.lt_succ_of_le (le_max_left _ _))
        (Nat.lt_succ_of_le (le_max_right _ _)) hT ha hb, canonD_of_canonP⟩⟩

/-! ## Typing goes by the shape -/

theorem params_sh {PW : Program} (hTW : O.TypingWF PW) {σ : Id → Option Ty}
    {tenv : List TypeBinding} (hE : Inox.TypeSubst.ERc σ tenv) {S : List Id} {bd : Id → Bool}
    {ss : List ADTSort} : ∀ {fs : List Param} {vs : List Value} {w : List Binding},
    (∀ F ∈ param_types fs, shTy ss S bd F = true) →
    (Inox.Lowered.ParamsTyped O PW (.Env tenv w) vs fs ↔
      List.Forall₂ (fun v T => O.has_type PW (.Env [] []) v T = true) vs
        ((param_types fs).map (Inox.TypeSubst.dsubst σ)))
  | [], [], _, _ => by simp [Inox.Lowered.ParamsTyped, param_types]
  | [], _ :: _, _, _ => by simp [Inox.Lowered.ParamsTyped, param_types]
  | .Param _ _ :: _, [], _, _ => by simp [Inox.Lowered.ParamsTyped, param_types]
  | .Param x F :: fs, v :: vs, w, h => by
    simp only [param_types, List.mem_cons, forall_eq_or_imp] at h
    simp only [Inox.Lowered.ParamsTyped, param_types, List.map_cons, List.forall₂_cons, env_bind]
    rw [params_sh hTW hE h.2]
    have := Inox.TypeSubst.has_type_dsubst_closed hTW hE w [] v F (sh_pair tenv h.1)
    exact and_congr_left fun _ => by rw [show O.has_type PW (.Env tenv w) v F = _ from this]; rfl

theorem valTys_iff {cs : List Constructor} {ss : List ADTSort} : ∀ {Ts : List Ty} {xs : List Value},
    valTys cs ss Ts xs = true ↔ List.Forall₂ (fun v T => valTy cs ss T v = true) xs Ts
  | [], [] => by simp [valTys]
  | [], _ :: _ | _ :: _, [] => by simp [valTys]
  | T :: Ts, x :: xs => by simp [valTys, valTys_iff (Ts := Ts)]

theorem forall₂_congr_mem {α β : Type} {R R' : α → β → Prop} : ∀ {l : List α} {l' : List β},
    (∀ a ∈ l, ∀ b ∈ l', R a b ↔ R' a b) → (List.Forall₂ R l l' ↔ List.Forall₂ R' l l')
  | [], [], _ => by simp
  | [], _ :: _, _ | _ :: _, [], _ => by simp
  | a :: l, b :: l', h => by
    rw [List.forall₂_cons, List.forall₂_cons, h a (.head _) b (.head _),
      forall₂_congr_mem fun a ha b hb => h a (.tail _ ha) b (.tail _ hb)]

theorem prim_has_type_eq {T : Ty} (hT : shPrim T = true) (v : Value) :
    prim_has_type v T = baseV T v := by
  cases T <;> simp only [shPrim, Bool.false_eq_true, decide_eq_true_eq] at hT <;> cases v <;>
    simp only [prim_has_type, baseV, value_in_range]
  · rename_i s w s' w' x
    by_cases h1 : s = s' <;> by_cases h2 : w = w' <;> simp_all
  · rename_i e m e' m' x
    by_cases h1 : e = e' <;> by_cases h2 : m = m' <;> simp only [h1, h2, decide_true, decide_false,
      beq_self_eq_true, Bool.false_and, Bool.true_and, Bool.and_false, beq_eq_false_iff_ne.mpr,
      ne_eq, not_false_eq_true]
    subst h1 h2
    simp only [fp_bits_ok, hT, Bool.true_and, eq_comm (a := x)]

/-- The semantics gives a type of `shTy` exactly the values of its shape. -/
theorem has_type_sh (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hTP : O.TypingWF P) :
    ∀ (s : Nat) (T : Ty) (v : Value) (E : List Binding), sizeOf v < s → Sh P T →
      (O.has_type P (.Env [] E) v T = true ↔ valTy (pCs P) (pSs P) T v = true) := by
  intro s
  induction s with
  | zero => intro T v E h; omega
  | succ s ih =>
    intro T v E hs hT
    cases T
    case TupleType Ts =>
      rw [Inox.Lowered.has_type_tuple hO hTW]
      simp only [Sh, shTy, shTys_iff] at hT
      constructor
      · rintro ⟨vs, rfl, h⟩
        simp only [Value.TupleV.sizeOf_spec] at hs
        simp only [valTy, valTys_iff]
        exact (forall₂_congr_mem fun a ha T hm => ih T a E
          (by have := List.sizeOf_lt_of_mem ha; omega) (hT T hm)).1 h
      · intro h
        cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at h
        simp only [Value.TupleV.sizeOf_spec] at hs
        exact ⟨_, rfl, (forall₂_congr_mem fun a ha T hm => ih T a E
          (by have := List.sizeOf_lt_of_mem ha; omega) (hT T hm)).2 (valTys_iff.1 h)⟩
    case SetType U =>
      rw [Inox.Lowered.has_type_set hO hTW]
      simp only [Sh, shTy] at hT
      have hU : Sh P U := by cases U <;> simp_all [keyTy, Sh, shTy, shPrim]
      have key : ∀ t xs, sizeOf (Value.SetV t xs) < s + 1 →
          ((erase t = erase (O.resolve [] U) ∧ (∀ x ∈ xs, O.has_type P (.Env [] E) x U = true) ∧
            ∃ fuel, distinct_values O P fuel xs = .Ok true) ↔
          valTy (pCs P) (pSs P) (.SetType U) (.SetV t xs) = true) := by
        intro t xs hs
        simp only [Value.SetV.sizeOf_spec] at hs
        have he : ∀ x ∈ xs, (O.has_type P (.Env [] E) x U = true ↔ valTy (pCs P) (pSs P) U x = true) :=
          fun x hx => ih U x E (by have := List.sizeOf_lt_of_mem hx; omega) hU
        simp only [valTy, storedOk, Bool.and_eq_true, decide_eq_true_eq, valAll_iff,
          Inox.Bridge.resolve_empty hO]
        rw [forall₂_congr he]
        constructor
        · rintro ⟨h1, h2, n, h3⟩
          exact ⟨h2, h1, (prims_nodup_iff fun x hx => (keyTy_val hT (h2 x hx)).2.2.1).2
            ((distinct_key hO hT (sh_fo hU) h2).1 h3)⟩
        · rintro ⟨h2, h1, h3⟩
          exact ⟨h1, h2, 0, (distinct_key hO hT (sh_fo hU) h2).2
            ((prims_nodup_iff fun x hx => (keyTy_val hT (h2 x hx)).2.2.1).1 h3)⟩
      constructor
      · rintro ⟨t, xs, rfl, h⟩; exact (key t xs hs).1 h
      · intro h
        cases v
        case SetV t xs => exact ⟨t, xs, rfl, (key t xs hs).2 h⟩
        all_goals simp [valTy, baseV] at h
    case MapType K V =>
      rw [Inox.Lowered.has_type_map hO hTW]
      simp only [Sh, shTy, Bool.and_eq_true] at hT
      have hK : Sh P K := by
        have := hT.1; cases K <;> simp_all [keyTy, Sh, shTy, shPrim]
      have key : ∀ k t xs d, sizeOf (Value.MapV k t xs d) < s + 1 →
          ((erase k = erase (O.resolve [] K) ∧ erase t = erase (O.resolve [] V) ∧
            O.has_type P (.Env [] E) d V = true ∧ (∀ a b, MapEntry.MapEntry a b ∈ xs →
              O.has_type P (.Env [] E) a K = true ∧ O.has_type P (.Env [] E) b V = true) ∧
            ∃ fuel, distinct_values O P fuel (map_keys xs) = .Ok true) ↔
          valTy (pCs P) (pSs P) (.MapType K V) (.MapV k t xs d) = true) := by
        intro k t xs d hs
        simp only [Value.MapV.sizeOf_spec] at hs
        have he : (∀ a b, MapEntry.MapEntry a b ∈ xs →
            O.has_type P (.Env [] E) a K = true ∧ O.has_type P (.Env [] E) b V = true) ↔
            valMap (pCs P) (pSs P) K V xs = true := by
          rw [valMap_iff]
          constructor
          · rintro h ⟨a, b⟩ hm
            have := List.sizeOf_lt_of_mem hm
            simp only [MapEntry.MapEntry.sizeOf_spec] at this
            exact ⟨(ih K a E (by omega) hK).1 (h a b hm).1, (ih V b E (by omega) hT.2).1 (h a b hm).2⟩
          · intro h a b hm
            have := List.sizeOf_lt_of_mem hm
            simp only [MapEntry.MapEntry.sizeOf_spec] at this
            exact ⟨(ih K a E (by omega) hK).2 (h _ hm).1, (ih V b E (by omega) hT.2).2 (h _ hm).2⟩
        simp only [valTy, storedOk, Bool.and_eq_true, decide_eq_true_eq,
          Inox.Bridge.resolve_empty hO]
        rw [he, ih V d E (by omega) hT.2]
        have hk : valMap (pCs P) (pSs P) K V xs = true →
            ∀ x ∈ map_keys xs, valTy (pCs P) (pSs P) K x = true := by
          intro h x hx
          rw [map_keys_eq] at hx
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
          exact (valMap_iff.1 h e he).1
        constructor
        · rintro ⟨h1, h2, h3, h4, n, h5⟩
          exact ⟨⟨⟨h4, h3⟩, h1, (prims_nodup_iff fun x hx => (keyTy_val hT.1 (hk h4 x hx)).2.2.1).2
            ((distinct_key hO hT.1 (sh_fo hK) (hk h4)).1 h5)⟩, h2⟩
        · rintro ⟨⟨⟨h4, h3⟩, h1, h5⟩, h2⟩
          exact ⟨h1, h2, h3, h4, 0, (distinct_key hO hT.1 (sh_fo hK) (hk h4)).2
            ((prims_nodup_iff fun x hx => (keyTy_val hT.1 (hk h4 x hx)).2.2.1).1 h5)⟩
      constructor
      · rintro ⟨k, t, xs, d, rfl, h⟩; exact (key k t xs d hs).1 h
      · intro h
        cases v
        case MapV k t xs d => exact ⟨k, t, xs, d, rfl, (key k t xs d hs).2 h⟩
        all_goals simp [valTy, baseV] at h
    case ADTType sn tps =>
      obtain ⟨fns, cs, ss, is, eqs, ft⟩ := P
      rw [Inox.Lowered.has_type_adt hO hTW]
      have hts : ∀ T ∈ tps, Sh (.Program fns cs ss is eqs ft) T := by
        simp only [Sh, shTy, Bool.and_eq_true, shTys_iff] at hT; exact hT.2
      have hes : erase_all tps = tps := erase_all_id fun T h => sh_erase (hts T h)
      have hfld : ∀ {c c0 : Id} {fs : List Param} {vs : List Value} {tparams : List Id},
          (∀ v ∈ vs, sizeOf v < s) → lookup_ctor cs c = .Ok (.Constructor c0 sn fs) →
          (∀ s0, lookup_sort ss sn = .Ok (.Sort s0 tparams none none) → ∃ Fs,
            ctorTys cs ss sn tps c = some Fs ∧
            (Inox.Lowered.ParamsTyped O (.Program fns cs ss is eqs ft)
              (.Env (bind_types tparams tps []) []) vs fs ↔ valTys cs ss (erase_all Fs) vs = true)) := by
        intro c c0 fs vs tparams hsz hc s0 hl
        obtain ⟨s1, tparams1, hl1, hF, Fs, hFs, heq, hsh⟩ := sh_ctor hT hc
        rw [show pSs (.Program fns cs ss is eqs ft) = ss from rfl, hl] at hl1
        cases hl1
        refine ⟨Fs, hFs, ?_⟩
        rw [params_sh hTP (Inox.TypeSubst.erc_bind_types Inox.TypeSubst.erc_nil tparams tps
          fun U hU => sh_pair [] (hts U hU)) hF, ← heq, valTys_iff]
        exact forall₂_congr_mem fun a ha T hm => ih T a [] (hsz a ha) (hsh T hm)
      constructor
      · rintro ⟨c, tps', vs, c0, fs, s0, tparams, inv, eq, rfl, hc, hl, rfl, hp, -⟩
        simp only [Value.ADTV.sizeOf_spec] at hs
        obtain ⟨s1, tparams1, hl1, -⟩ := sh_ctor hT hc
        rw [show pSs (.Program fns cs ss is eqs ft) = ss from rfl, hl] at hl1
        cases hl1
        obtain ⟨Fs, hFs, h⟩ := hfld (vs := vs) (fun v hv => by have := List.sizeOf_lt_of_mem hv; omega) hc _ hl
        simp only [valTy, pCs, pSs, hFs, env_types, Inox.Bridge.resolve_all_empty hO, hes,
          decide_true, Bool.true_and]
        exact h.1 hp
      · intro h
        cases v
        case ADTV c t vs =>
          simp only [Value.ADTV.sizeOf_spec] at hs
          simp only [valTy, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨rfl, h⟩ := h
          split at h
          · next Fs hFs =>
            simp only [pCs, pSs] at hFs h
            match hk : lookup_ctor cs c, hsr : lookup_sort ss sn with
            | .Ok (.Constructor c' s' fl), .Ok (.Sort nm tparams inv eqf) =>
              have hF := hFs
              simp only [ctorTys, hk, hsr] at hF
              split at hF
              · rename_i hss
                simp only [Bool.and_eq_true, beq_iff_eq] at hss
                obtain ⟨rfl, -⟩ := hss
                obtain ⟨s1, tparams1, hl1, -⟩ := sh_ctor hT hk
                rw [show pSs (.Program fns cs ss is eqs ft) = ss from rfl, hsr] at hl1
                cases hl1
                obtain ⟨Fs', hFs', h'⟩ :=
                  hfld (vs := vs) (fun v hv => by have := List.sizeOf_lt_of_mem hv; omega) hk _ hsr
                rw [hFs] at hFs'
                cases hFs'
                refine ⟨c, _, vs, c', fl, _, _, _, _, rfl, hk, rfl, ?_, h'.2 h, fun f hf => by cases hf⟩
                simp only [env_types, Inox.Bridge.resolve_all_empty hO, hes]
              · cases hF
            | .Ok (.Constructor ..), .Stuck | .Ok (.Constructor ..), .OutOfFuel
            | .Stuck, _ | .OutOfFuel, _ => simp [ctorTys, hk, hsr] at hFs
          · simp at h
        all_goals simp [valTy, baseV] at h
    case TypeParameter x =>
      rw [Inox.Lowered.has_type_tparam_free hO hTW (by simp [env_types, lookup_type])]
      cases v <;> simp [valTy, baseV]
    all_goals first
      | (simp [Sh, shTy, shPrim] at hT; done)
      | (rw [hO.has_type _ _ _ _ (by wf_leaf)]
         have hp := prim_has_type_eq (by simpa only [Sh, shTy] using hT) v
         simp only [hp]
         cases v <;> simp [valTy])

/-- The semantics gives the types of `shTy` exactly the values of their shapes. -/
theorem argT0_of_sh (hO : O.Sound) (hTW : O.TypingWF P) {T : Ty} (hT : Sh P T) : ArgT0 O P T :=
  ⟨sh_fo hT, fun v => has_type_sh hO hTW hTW _ T v [] (Nat.lt_succ_self _) hT⟩

/-- Where the program compares functions by their values, function values of a type of `extTy` are
extensionally equal exactly when they are of one class (`ext_iff_csame`). -/
theorem extT_of_extTy (hO : O.Sound) (hTW : O.TypingWF P) (hEC : O.ExtCoherent) :
    ∀ {T : Ty}, extTy P T = true → ExtT O P T
  | .FunctionType Ts U, h => by
    simp only [extTy, Bool.and_eq_true, shTys_iff] at h
    exact .fn (fun T hT => argT0_of_sh hO hTW (h.1 T hT)) (extT_of_extTy hO hTW hEC h.2)
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .TupleType _, h | .SetType _, h | .BagType _, h
  | .MapType _ _, h | .ADTType _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h | .RefinementType _ _ _, h =>
    .res (resT0_of_sh hO hEC (by simpa only [extTy] using h))

/-! ## Function values of the types -/

theorem tcv_unref : ∀ {T : Ty} {v : Value}, TCV O P (unrefTy T) v → TCV O P T v
  | .RefinementType _ T _, v, h => .refine (tcv_unref (T := T) (by simpa only [unrefTy] using h))
  | .IntegerType, _, h | .BooleanType, _, h | .UnitType, _, h | .CharType, _, h | .RealType, _, h
  | .StringType, _, h | .BVType .., _, h | .FPType .., _, h | .RoundingModeType, _, h
  | .TypeParameter _, _, h | .TupleType _, _, h | .SetType _, _, h | .BagType _, _, h
  | .MapType .., _, h | .FunctionType .., _, h | .PropType, _, h | .PiType .., _, h
  | .SigmaType .., _, h | .ADTType .., _, h => by simpa only [unrefTy] using h

/-- Values of the shape of a first-order type are values of the type whose closures, of which they
have none, are type checked. -/
theorem tcv_of_valTy : ∀ (s : Nat) (T : Ty) (v : Value), sizeOf v < s → Fo P T →
    valTy (pCs P) (pSs P) T v = true → TCV O P T v := by
  intro s
  induction s with
  | zero => intro T v h; omega
  | succ s ih =>
    have hl : ∀ (Ts : List Ty) (xs : List Value), (∀ x ∈ xs, sizeOf x < s) →
        foTys (pSs P) (foSorts (pCs P) (pSs P)) Ts = true →
        valTys (pCs P) (pSs P) Ts xs = true → TCVL O P Ts xs := by
      intro Ts
      induction Ts with
      | nil => intro xs _ _ h; cases xs <;> simp only [valTys, Bool.false_eq_true] at h; exact .nil
      | cons U Us ihs =>
        intro xs hs hF h
        cases xs <;> simp only [valTys, Bool.false_eq_true, Bool.and_eq_true] at h
        simp only [foTys, Bool.and_eq_true] at hF
        exact .cons (ih U _ (hs _ List.mem_cons_self) hF.1 h.1)
          (ihs _ (fun z hz => hs z (List.mem_cons_of_mem _ hz)) hF.2 h.2)
    intro T0 v hs hT0 h0
    obtain ⟨hf, hv, hnr⟩ := unref_fo_valTy (cs := pCs P) (ss := pSs P)
      (E := foSorts (pCs P) (pSs P)) T0 v
    have hT : Fo P (unrefTy T0) := hf.trans hT0
    have h := hv.trans h0
    refine tcv_unref ?_
    generalize unrefTy T0 = T at hT h hnr
    clear hf hv h0 hT0
    cases T
    case RefinementType x U p => exact absurd rfl (hnr x U p)
    case TupleType Ts =>
      cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at h
      simp only [Fo, foTy] at hT
      simp only [Value.TupleV.sizeOf_spec] at hs
      exact .tuple (hl Ts _ (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hT h)
    case ADTType sn tps =>
      cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at h
      simp only [Value.ADTV.sizeOf_spec] at hs
      split at h
      · rename_i Fs hFs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact .adt hFs (hl _ _ (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
          (ctorTys_foTys hFs hT) h.2) h.1
      · simp at h
    case SetType U =>
      cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at h
      simp only [Fo, foTy] at hT
      simp only [Value.SetV.sizeOf_spec] at hs
      simp only [Bool.and_eq_true] at h
      exact .set (tcve_iff.2 fun x hx => ih U x (by have := List.sizeOf_lt_of_mem hx; omega) hT
        (valAll_iff.mp h.1 x hx)) h.2
    case MapType K V =>
      cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at h
      simp only [Fo, foTy, Bool.and_eq_true] at hT
      simp only [Value.MapV.sizeOf_spec] at hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      refine .map (tcvm_iff.2 fun a b hm => ?_) (ih V _ (by omega) hT.2 h.1.1.2) ⟨h.1.2, h.2⟩
      have := List.sizeOf_lt_of_mem hm
      simp only [MapEntry.MapEntry.sizeOf_spec] at this
      have hv := valMap_iff.mp h.1.1.1 _ hm
      exact ⟨ih K a (by omega) hT.1 hv.1, ih V b (by omega) hT.2 hv.2⟩
    all_goals first
      | (simp [Fo, foTy] at hT; done)
      | exact .base (by simpa only [valTy] using h)

theorem tcvl_of_trl : ∀ {Ts : List Ty} {xs ys : List Value}, (∀ T ∈ Ts, Fo P T) →
    TRL O P Ts xs ys → TCVL O P Ts xs
  | _, _, _, _, .nil => .nil
  | _, _, _, hT, .cons h t => .cons (tcv_of_valTy _ _ _ (Nat.lt_succ_self _) (hT _ (.head _))
      (tr_valTy h)) (tcvl_of_trl (fun U hU => hT U (.tail _ hU)) t)

/-- A value of a type of `extTy` whose closures are type checked is of `ExtV`. -/
theorem extV_of_tcv (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') : ∀ {T : Ty},
    extTy P T = true → ∀ {v : Value}, TCV O P T v → ExtV O P T v
  | .FunctionType Ts U, hT, v, h => by
    simp only [extTy, Bool.and_eq_true, shTys_iff] at hT
    unfold ExtV
    obtain ⟨ps, b, e, rfl⟩ := tcv_closure h
    refine ⟨tcv_tr h, ⟨ps, b, e, rfl⟩, by rw [ptypes, tcv_params hO.toSoundRest h],
      fun xs hxs a ⟨n, ha⟩ => extV_of_tcv hO hTW hT.2 ?_⟩
    exact (resAll_tcv hO h (tcvl_of_trl (fun T hm => sh_fo (hT.1 T hm)) hxs)).answer hTW n a ha
  | .IntegerType, _, _, h | .BooleanType, _, _, h | .UnitType, _, _, h | .CharType, _, _, h
  | .RealType, _, _, h | .StringType, _, _, h | .BVType _ _, _, _, h | .FPType _ _, _, _, h
  | .RoundingModeType, _, _, h | .TypeParameter _, _, _, h | .TupleType _, _, _, h
  | .SetType _, _, _, h | .BagType _, _, _, h | .MapType _ _, _, _, h | .ADTType _ _, _, _, h
  | .PropType, _, _, h | .PiType _ _, _, _, h | .SigmaType _ _, _, _, h
  | .RefinementType _ _ _, _, _, h => by simpa only [ExtV] using tcv_tr h

end Inox.Joined
