/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.TypedTerms.SetParts

/-!
# The typing of a map from its entries

A map of primitive keys and values is of a type of maps where its default and its entries are of the
types of the keys and the values (`mapElems_typed`). `MapElems` says so of a term, by the default and
the entries of some map that has its value, and holds of the parts of a map: a constant map of a
typed value, a map with one more typed entry, and a map that is known to be typed.
-/

namespace Inox.TypedTerms

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Semantics Inox.Lowered Inox.Joined

set_option linter.unusedSectionVars false

/-- The kinds of maps of the primitive keys of `A` and the primitive values of `B`, whose lowerings
are themselves. -/
def mapKind (k : LK) (A B : Ty) : Bool :=
  match k with
  | .map (.prim p) (.prim q) | .mmap (.prim p) (.prim q) =>
    decide (collPrim A = some p) && decide (collPrim B = some q)
  | _ => kindLe k .any

theorem mapKind_noFn {k : LK} {A B : Ty} (h : mapKind k A B = true) : k.noFn = true := by
  cases k <;> simp_all [mapKind, kindLe, LK.eqB, LK.noFn]

variable [FunTyping] [FunCodes]
variable {D : List Data} {O : Oracle} {P : Program} {M : SmtModel}

/-- `z` holds a map of keys of the type `A` of the query that are of the type `U`, and of values of
the type `B` that are of the type `W`. -/
def MapElems (D : List Data) (O : Oracle) (P : Program) (M : SmtModel) (E : Env) (z : SmtTerm)
    (U W A B : Ty) : Prop :=
  ∃ es d, __smtx_model_eval M z = trV D (.MapV A B es d) ∧
    HasV D (.MapV A B es d) (.MapType A B) ∧ O.has_type P E d W = true ∧
    ∀ e ∈ es, O.has_type P E (entKey e) U = true ∧ O.has_type P E (entVal e) W = true

/-- The SMT value of a map says its type of keys and its default. -/
theorem trV_map_default {A B A' B' : Ty} {es es' : List MapEntry} {d d' : Value}
    (h : trV D (.MapV A B es d) = trV D (.MapV A' B' es' d')) :
    trT D (erase A) = trT D (erase A') ∧ trV D d = trV D d' := by
  simp only [trV, SmtValue.Map.injEq] at h
  have h1 := congrArg smt_map_default_leaf h
  rw [mapOf_leaf, mapOf_leaf] at h1
  simpa using h1

theorem trV_map_retag {A B A' B' : Ty} {es : List MapEntry} {d : Value}
    (h : trT D (erase A) = trT D (erase A')) :
    trV D (.MapV A B es d) = trV D (.MapV A' B' es d) := by
  simp only [trV, h]

/-- A term that holds a constant map of a typed value is a map of typed entries. -/
theorem mapElems_const (hD : DataOk D) {E : Env} {U W A B K V : Ty} {z : SmtTerm} {d w : Value}
    (hB : (collPrim B).isSome = true) (hw : HasV D w (.MapType A B))
    (he : __smtx_model_eval M z = trV D w) (hz : __smtx_model_eval M z = trV D (.MapV K V [] d))
    (hd : ElemTyped D O P E W B (trV D d)) : MapElems D O P M E z U W A B := by
  obtain ⟨x, hx, hxd, ht⟩ := hd
  have hw0 := hw
  obtain ⟨A', B', es, d0, rfl, hA', hB', hFA, hFB, hKI, hd0, hes⟩ := hasV_map hw
  have hEq : EqTy D A ∧ EqTy D B := by simp only [HasV] at hw0; exact hw0.2.2.2.2.1.2
  have hAe : erase A = A := erase_frag hFA
  obtain ⟨h1, -⟩ := trV_map_default (he.symm.trans hz)
  refine ⟨[], x, ?_, hasV_map_of' hAe (erase_frag hFB) hFA hFB hKI hEq.1 hEq.2 hx (fun _ h => by cases h),
    ht, fun _ h => by cases h⟩
  rw [hz, trV_map_retag (A' := A) (B' := B) (by rw [← h1, hA', hAe])]
  simp only [trV, hxd]

/-- A map of typed entries with one more typed entry is one. -/
theorem mapElems_store (hD : DataOk D) {E : Env} {U W A B : Ty} {m k v : SmtTerm}
    (hm : MapElems D O P M E m U W A B) (hk : ElemTyped D O P E U A (__smtx_model_eval M k))
    (hv : ElemTyped D O P E W B (__smtx_model_eval M v)) :
    MapElems D O P M E (.store m k v) U W A B := by
  obtain ⟨es, d, he, hw, hd, hes⟩ := hm
  obtain ⟨a, ha, hak, hta⟩ := hk
  obtain ⟨b, hb, hbv, htb⟩ := hv
  have hw0 := hw
  obtain ⟨_, _, _, _, heq, hA', hB', hFA, hFB, hKI, hd0, hes0⟩ := hasV_map hw
  cases heq
  have hEq : EqTy D A ∧ EqTy D B := by simp only [HasV] at hw0; exact hw0.2.2.2.2.1.2
  have hys : ∀ e ∈ MapEntry.MapEntry a b :: es, HasV D (entKey e) A ∧ HasV D (entVal e) B := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨ha, hb⟩
    · exact hes0 e he
  refine ⟨.MapEntry a b :: es, d, ?_, hasV_map_of' hA' hB' hFA hFB hKI hEq.1 hEq.2 hd0 hys, hd,
    fun e he => ?_⟩
  · rw [__smtx_model_eval.eq_def]
    simp only
    rw [he, ← hak, ← hbv]
    exact trV_store hD hFA hKI hd0 hes0 hys ha hb fun _ _ => rfl
  · rcases List.mem_cons.mp he with rfl | he
    · exact ⟨hta, htb⟩
    · exact hes e he

section
variable (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
include hO hTW

/-- The entries of a map are typed where the map has the value of a typed map. -/
theorem mapElems_of_typed {K : Id → Option Id} {C : Codes} {E : Env} {U W A B : Ty} {z : SmtTerm}
    {k : LK} (hU : primOn U A = true) (hW : primOn W B = true) (hk : mapKind k A B = true)
    {v v' w : Value} (h : LTyped O P K C E k (.MapType U W) v v') (hw : HasV D w (.MapType A B))
    (he : __smtx_model_eval M z = trV D w) (hvw : trV D v' = trV D w) :
    MapElems D O P M E z U W A B := by
  simp only [primOn, Bool.and_eq_true] at hU hW
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hU.1
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hW.1
  have hU' := tyBeq_eq _ _ hU.2
  have hW' := tyBeq_eq _ _ hW.2
  have hw0 := hw
  obtain ⟨A0, B0, es0, d0, rfl, hA', hB', hFA, hFB, hKI, -, -⟩ := hasV_map hw
  have hEq : EqTy D A ∧ EqTy D B := by simp only [HasV] at hw0; exact hw0.2.2.2.2.1.2
  obtain ⟨A1, B1, es, d, rfl⟩ : ∃ A1 B1 es d, v' = .MapV A1 B1 es d := by
    obtain ⟨kt, vt, xs, d1, rfl, -⟩ := (has_type_map hO hTW).mp h.1
    have hv := h.2
    unfold mapKind at hk
    split at hk
    · cases v' <;> first | exact ⟨_, _, _, _, rfl⟩ | exact (hv : False).elim
    · cases v' <;> first | exact ⟨_, _, _, _, rfl⟩ | exact (hv : False).elim
    · have hv := kindLe_sound hk hv
      cases (show VR K C _ _ from hv) with
      | prim hp => simp [Inox.Encoded.IsPrim] at hp
      | map _ _ _ _ => exact ⟨_, _, _, _, rfl⟩
  obtain ⟨hdv, hes⟩ := map_typed (CT := DCodes.all) hO hTW h h.2
  -- a value of a kind of `mapKind` is lowered to itself where it is primitive
  have hself : ∀ {k' : LK} {u x : Value}, (∃ p : PK, k' = (EK.prim p).lk) ∨ k' = .any ∨
      k' = dropCodes (EK.prim p).lk → VK K C k' u x → Inox.Encoded.IsPrim u = true → x = u := by
    rintro k' u x (⟨p, rfl⟩ | rfl | rfl) hv hu
    · cases p <;> exact vr_prim (K := K) (C := C) hv hu
    · exact vr_prim (K := K) (C := C) hv hu
    · cases p <;> exact vr_prim (K := K) (C := C) hv hu
  have hks : ((∃ p : PK, valK k = (EK.prim p).lk) ∨ valK k = .any) ∧
      (keyK k = .any ∨ keyK k = dropCodes (EK.prim p).lk) := by
    unfold mapKind at hk
    split at hk
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      cases hp.symm.trans hk.1
      exact ⟨.inl ⟨_, rfl⟩, .inr rfl⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      cases hp.symm.trans hk.1
      exact ⟨.inl ⟨_, rfl⟩, .inr rfl⟩
    · cases k <;> simp_all [kindLe, LK.eqB, valK, keyK]
  have hval : ∀ {x}, (∃ u, LTyped O P K C E (valK k) W u x ∧ VK K C (valK k) u x DCodes.all) →
      HasV D x B ∧ O.has_type P E x W = true := by
    rintro x ⟨u, ⟨ht, hv⟩, -⟩
    have := hself (hks.1.elim .inl fun h => .inr (.inl h)) hv (isPrim_ofV (ofV_has hO hTW hq hW' ht))
    subst this
    exact ⟨hasV_has hO hTW hq hW' ht, ht⟩
  have hkey : ∀ {x}, (∃ u, LTyped O P K C E (keyK k) U u x ∧ VK K C (keyK k) u x DCodes.all) →
      HasV D x A ∧ O.has_type P E x U = true := by
    rintro x ⟨u, ⟨ht, hv⟩, -⟩
    have := hself (.inr hks.2) hv (isPrim_ofV (ofV_has hO hTW hp hU' ht))
    subst this
    exact ⟨hasV_has hO hTW hp hU' ht, ht⟩
  obtain ⟨hdB, hdW⟩ := hval hdv
  refine ⟨es, d, ?_, hasV_map_of' (erase_frag hFA) (erase_frag hFB) hFA hFB hKI hEq.1 hEq.2 hdB
    fun e he => ⟨(hkey (hes e he).1).1, (hval (hes e he).2).1⟩, hdW,
    fun e he => ⟨(hkey (hes e he).1).2, (hval (hes e he).2).2⟩⟩
  rw [he, ← hvw]
  exact trV_map_retag (by rw [(trV_map_default hvw).1, hA', erase_frag hFA])

/-- A map of primitive keys and values is of a type of maps where its default and its entries are of
the types of the keys and the values. -/
theorem mapElems_typed (hD : DataOk D) {K : Id → Option Id} {C : Codes}
    {tenv : List TypeBinding} {bs : List Binding} {U W A B : Ty} {z : SmtTerm}
    (hU : primOn U A = true) (hW : primOn W B = true)
    (h : MapElems D O P M (.Env tenv bs) z U W A B) :
    ∃ v, __smtx_model_eval M z = trV D v ∧ HasV D v (.MapType A B) ∧
      O.has_type P (.Env tenv bs) v (.MapType U W) = true ∧ VR K C v v := by
  classical
  simp only [primOn, Bool.and_eq_true] at hU hW
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hU.1
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hW.1
  have hU' := tyBeq_eq _ _ hU.2
  have hW' := tyBeq_eq _ _ hW.2
  obtain ⟨es, d, he, hw, hd, hes⟩ := h
  have hw0 := hw
  obtain ⟨_, _, _, _, heq, hA', hB', hFA, hFB, hKI, hd0, hes0⟩ := hasV_map hw
  cases heq
  have hEq : EqTy D A ∧ EqTy D B := by simp only [HasV] at hw0; exact hw0.2.2.2.2.1.2
  let ys := dedupTr (fun e => trV D (entKey e)) es
  have hsub : ∀ e ∈ ys, e ∈ es := fun e he => dedupTr_sub _ he
  have hys : ∀ e ∈ ys, HasV D (entKey e) A ∧ HasV D (entVal e) B := fun e he => hes0 e (hsub e he)
  have hpr : ∀ {T : Ty} {p : PK} {x : Value}, collPrim T = some p → HasV D x T → p.ofV x :=
    fun h hx => ofV_collPrim h hx
  have her : ∀ {T T' : Ty} {p : PK}, collPrim T' = some p → stripRefs T = T' →
      erase (O.resolve tenv T) = T' := by
    rintro T _ p h rfl
    exact resolve_stripRefs hO h
  refine ⟨.MapV A B ys d, ?_, hasV_map_of' hA' hB' hFA hFB hKI hEq.1 hEq.2 hd0 hys,
    (has_type_map hO hTW).mpr ⟨A, B, ys, d, rfl, ?_, ?_, hd, fun a b hab => hes _ (hsub _ hab), 0, ?_⟩,
    VR.map rfl rfl (fun a b hab => ⟨isPrim_ofV (hpr hp (hys _ hab).1),
      isPrim_ofV (hpr hq (hys _ hab).2)⟩) (isPrim_ofV (hpr hq hd0))⟩
  · rw [he]
    exact ((trV_map_eq hD hFA hKI hd0 hd0 hys hes0).mpr ⟨rfl, fun k _ => by rw [getE_dedup]⟩).symm
  · simp only [env_types]; rw [her hp hU', hA']
  · simp only [env_types]; rw [her hq hW', hB']
  · have hks : ∀ x ∈ map_keys ys, HasV D x A := keys_hasV hys
    rw [distinct_of_eq hO (κ := trV D) (fun a ha => pk_noClo (hpr hp (hks a ha))) fun a ha b hb => ?_]
    · refine congrArg _ (decide_eq_true ?_)
      rw [Inox.Bridge.map_keys_eq, List.map_map]
      exact dedupTr_nodup (fun e => trV D (entKey e)) es
    · rw [value_eq_pk hO (hpr hp (hks a ha)) (hpr hp (hks b hb))]
      congr 1
      exact decide_eq_decide.mpr ⟨fun h => by rw [h], fun h => trV_inj_pk hU.1 (hks a ha) (hks b hb) h⟩

omit hO hTW in
theorem ventries_self {K : Id → Option Id} {C : Codes} {A B : Ty} {p q : PK}
    (hp : collPrim A = some p) (hq : collPrim B = some q) : ∀ {es : List MapEntry},
    (∀ e ∈ es, HasV D (entKey e) A ∧ HasV D (entVal e) B) → VEntries K C (.prim p) (.prim q) es es
  | [], _ => trivial
  | .MapEntry _ _ :: _, h => ⟨⟨ofV_collPrim hp (h _ List.mem_cons_self).1, rfl⟩,
      ⟨ofV_collPrim hq (h _ List.mem_cons_self).2, rfl⟩,
      ventries_self hp hq fun e he => h e (List.mem_cons_of_mem _ he)⟩

omit hO hTW in
/-- A map of primitive keys and values that is its own lowering is one at the kinds of these maps. -/
theorem vk_mapKind {K : Id → Option Id} {C : Codes} {k : LK} {A B : Ty} {w : Value}
    (hk : mapKind k A B = true) (hw : HasV D w (.MapType A B)) (hr : VR K C w w) : VK K C k w w := by
  obtain ⟨A', B', es, d, rfl, -, -, -, -, -, hd, hes⟩ := hasV_map hw
  unfold mapKind at hk
  split at hk
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    simp only [VK, DCodes.all, Bool.cond_true]
    exact ⟨ventries_self hk.1 hk.2 hes, ofV_collPrim hk.2 hd, rfl⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    simp only [VK]
    exact ⟨⟨ofV_collPrim hk.2 hd, rfl⟩, es, List.Subset.refl _, keyStableD_refl entUp_refl _ _,
      ventries_self hk.1 hk.2 hes, .inl rfl⟩
  · cases k <;> first | exact hr | simp [kindLe, LK.eqB] at hk

end
end Inox.TypedTerms
