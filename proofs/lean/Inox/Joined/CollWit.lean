/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Up
import Inox.Lowered.SetDistinct

/-!
# Sets and maps of primitive values as witnesses

The counterexample of a quantifier over sets or maps of primitive values, which may be refined, is a
set or a map of the query of the types without their refinements (`collWit`): the value of the
semantics is of primitive elements, or keys and values, of these types (`CollV`), which the lowering
keeps.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Encoded (IsPrim)

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

/-- The kind of the values of a primitive type of elements of a set or a map of the query, other
than the reals. -/
def collPrim : Ty → Option PK
  | .IntegerType => some .int
  | .BooleanType => some .bool
  | .StringType => some .str
  | .BVType false w => if 0 < w then some (.bv false w) else none
  | _ => none

/-- `collPrim` of a type of keys of a map of the query, which has infinitely many values. -/
def collKey : Ty → Option PK
  | .IntegerType => some .int
  | .StringType => some .str
  | _ => none

theorem collPrim_spec {E : Ty} {p : PK} (h : collPrim E = some p) :
    QPrimTy E ∧ p.ty = E ∧ plainQField [] E = true := by
  unfold collPrim at h
  split at h
  · cases h; exact ⟨.inl rfl, rfl, rfl⟩
  · cases h; exact ⟨.inr (.inl rfl), rfl, rfl⟩
  · cases h; exact ⟨.inr (.inr (.inr rfl)), rfl, rfl⟩
  · split at h <;> cases h
    next hw => exact ⟨.inr (.inr (.inl ⟨_, _, rfl⟩)), rfl, by simpa [plainQField] using hw⟩
  · cases h

/-- The types of `collPrim` are types of the bridge. -/
theorem collPrim_frag {D : List Data} {E : Ty} {p : PK} (h : collPrim E = some p) :
    FragTy D E ∧ EqTy D E ∧ fieldTyN [] E = true := by
  unfold collPrim at h
  split at h
  · exact ⟨trivial, ⟨trivial, .inl trivial⟩, rfl⟩
  · exact ⟨trivial, ⟨trivial, .inl trivial⟩, rfl⟩
  · exact ⟨trivial, ⟨trivial, .inl trivial⟩, rfl⟩
  · split at h <;> cases h
    next hw => exact ⟨by simpa [FragTy] using hw, ⟨trivial, .inl trivial⟩, by simp [fieldTyN, hw]⟩
  · cases h

/-- The values of a type of `collPrim` are of its kind. -/
theorem collPrim_has {D : List Data} {T : Id → Option (Id × List Ty × List LK)}
    {Cd : Id → Value → Prop} {E : Ty} {p : PK} (h : collPrim E = some p) {v : Value}
    (hv : HasV D v E) : Has T Cd (EK.prim p).lk v ∧ p.ofV v := by
  unfold collPrim at h
  split at h
  · cases h; cases v <;> simp only [HasV] at hv
    exact ⟨.int _, _, rfl⟩
  · cases h; cases v <;> simp only [HasV] at hv
    exact ⟨.bool _, _, rfl⟩
  · cases h; cases v <;> simp only [HasV] at hv
    exact ⟨.str hv, _, rfl⟩
  · split at h <;> cases h
    cases v <;> simp only [HasV] at hv
    obtain ⟨rfl, rfl, h1⟩ := hv
    exact ⟨.bv h1, _, rfl⟩
  · cases h

/-- Values of a type of `collPrim` are those of the bridge, in any program. -/
theorem collPrim_hasV {O : Oracle} (hO : O.Sound) {D : List Data} {P : Program}
    {E : Ty} {p : PK} (h : collPrim E = some p) {env : Env} {v : Value}
    (hv : O.has_type P env v E = true) : HasV D v E := by
  unfold collPrim at h
  split at h
  · rw [hO.has_type _ _ _ _ (by wf_leaf)] at hv; cases v <;> simp_all [HasV]
  · rw [hO.has_type _ _ _ _ (by wf_leaf)] at hv; cases v <;> simp_all [HasV]
  · exact (str_has_type_iff hO).mp hv
  · rw [hO.has_type _ _ _ _ (by wf_leaf)] at hv
    split at h <;> cases h
    next hw =>
      cases v <;> simp_all [HasV]
      rw [← pow2_eq hw.le, ← hv.1.2]; exact hv.2.2
  · cases h

theorem veq_of_pw {K : Id → Option Id} {C : Codes} {p : PK} : ∀ {xs xs' : List Value},
    VEs K C (.prim p) xs xs' → xs' = xs
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => h.elim
  | _ :: _, _ :: _, ⟨h, hs⟩ => by rw [h.2, veq_of_pw hs]

theorem veq_of_pwE {K : Id → Option Id} {C : Codes} {p q : PK} : ∀ {xs xs' : List MapEntry},
    VEntries K C (.prim p) (.prim q) xs xs' → xs' = xs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [PwE] at h
  | .MapEntry _ _ :: _, [], h => by simp [PwE] at h
  | .MapEntry _ _ :: _, .MapEntry _ _ :: _, ⟨h1, h2, hs⟩ => by rw [h1.2, h2.2, veq_of_pwE hs]

theorem pw_self {K : Id → Option Id} {C : Codes} {p : PK} : ∀ {xs : List Value},
    (∀ x ∈ xs, p.ofV x) → VEs K C (.prim p) xs xs
  | [], _ => trivial
  | _ :: _, h => ⟨⟨h _ (.head _), rfl⟩, pw_self fun x hx => h x (.tail _ hx)⟩

theorem pwE_self {K : Id → Option Id} {C : Codes} {p q : PK} : ∀ {xs : List MapEntry},
    (∀ a b, MapEntry.MapEntry a b ∈ xs → p.ofV a ∧ q.ofV b) →
      VEntries K C (.prim p) (.prim q) xs xs
  | [], _ => trivial
  | .MapEntry _ _ :: _, h => ⟨⟨(h _ _ (.head _)).1, rfl⟩, ⟨(h _ _ (.head _)).2, rfl⟩,
      pwE_self fun a b hx => h a b (.tail _ hx)⟩

/-- The values of a type of `collPrim` don't depend on the datatypes of the query. -/
theorem collPrim_any {D D' : List Data} {E : Ty} {p : PK} (h : collPrim E = some p) {v : Value}
    (hv : HasV D v E) : HasV D' v E := by
  unfold collPrim at h
  split at h
  · cases v <;> simp_all [HasV]
  · cases v <;> simp_all [HasV]
  · cases v <;> simp_all [HasV]
  · cases v <;> simp_all [HasV]
  · cases h

/-- `collPrim_hasV`, conversely. -/
theorem collPrim_has_type {O : Oracle} (hO : O.Sound) {D : List Data} {P : Program}
    {E : Ty} {p : PK} (h : collPrim E = some p) {env : Env} {v : Value}
    (hv : HasV D v E) : O.has_type P env v E = true := by
  unfold collPrim at h
  split at h
  · rw [hO.has_type _ _ _ _ (by wf_leaf)]; cases v <;> simp_all [HasV]
  · rw [hO.has_type _ _ _ _ (by wf_leaf)]; cases v <;> simp_all [HasV]
  · exact (str_has_type_iff hO).mpr hv
  · rw [hO.has_type _ _ _ _ (by wf_leaf)]
    split at h <;> cases h
    next hw =>
      cases v <;> simp only [HasV] at hv
      obtain ⟨rfl, rfl, h0, h1, h2⟩ := hv
      simp [h1, pow2_eq hw.le, h2]
  · cases h

theorem collPrim_isPrim {D : List Data} {E : Ty} {p : PK} (h : collPrim E = some p) {v : Value}
    (hv : HasV D v E) : IsPrim v = true := by
  unfold collPrim at h
  split at h <;> first | (cases h; done) | (cases v <;> simp_all [HasV, IsPrim])

/-- The type `E` of `collPrim` is its own erasure, whatever types the type parameters have. -/
theorem collPrim_resolve {O : Oracle} (hO : O.Sound) {tenv : List TypeBinding} {p : PK} :
    ∀ {T : Ty}, collPrim (baseTy T) = some p → erase (O.resolve tenv T) = baseTy T
  | .RefinementType x U q, h => by
    rw [resolve_refinement hO]
    simp only [erase, baseTy] at h ⊢
    exact collPrim_resolve hO h
  | .IntegerType, h | .BooleanType, h | .StringType, h | .BVType _ _, h => by
    simp only [baseTy] at h ⊢
    rw [resolve_frag (D := []) hO tenv _ (collPrim_frag h).1]
    exact erase_frag (D := []) (collPrim_frag h).1
  | .TupleType _, h | .FunctionType _ _, h | .PiType _ _, h | .SigmaType _ _, h | .UnitType, h
  | .CharType, h | .RealType, h | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .ADTType _ _, h | .PropType, h => by
    simp [baseTy, collPrim] at h

/-- Distinct primitive values of one kind are those that the semantics finds distinct. -/
theorem distinct_of_nodup_pk {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int} {p : PK} :
    ∀ {xs : List Value}, (∀ x ∈ xs, p.ofV x) → xs.Nodup →
      distinct_values O P fuel xs = .Ok true
  | [], _, _ => by simp [distinct_values]
  | x :: xs, hx, h => by
    obtain ⟨hm, hn⟩ := List.nodup_cons.mp h
    unfold distinct_values
    rw [dite_eq_right (by simp [pk_noClo (hx x List.mem_cons_self)]),
      set_contains_pk hO (hx x List.mem_cons_self)
      (fun y hy => hx y (List.mem_cons_of_mem _ hy))]
    simp only [hm, decide_false, Bool.false_eq_true, ↓reduceDIte]
    exact distinct_of_nodup_pk hO (fun y hy => hx y (List.mem_cons_of_mem _ hy)) hn

/-- The type of the variable of the query that witnesses a parameter of a type of sets or maps of
primitive values, which is the type without the refinements of these values, and its kind. -/
def collWit : Ty → Option (Ty × LK)
  | .SetType A => (collPrim (baseTy A)).map fun p => (.SetType (baseTy A), .set (.prim p))
  | .MapType A B => match collKey (baseTy A), collPrim (baseTy B) with
    | some p, some q => some (.MapType (baseTy A) (baseTy B), .map (.prim p) (.prim q))
    | _, _ => none
  | _ => none

/-- The value is a set or a map of the type `T` of the query, of distinct primitive elements, or
keys, of the kind `k`. -/
def CollV : Value → Ty → LK → Prop
  | .SetV A xs, .SetType E, .set (.prim p) =>
    collPrim E = some p ∧ erase A = E ∧ (∀ x ∈ xs, HasV [] x E) ∧ xs.Nodup
  | .MapV A B es d, .MapType E F, .map (.prim p) (.prim q) =>
    collKey E = some p ∧ collPrim F = some q ∧ erase A = E ∧ erase B = F ∧ HasV [] d F ∧
      (∀ e ∈ es, HasV [] (entKey e) E ∧ HasV [] (entVal e) F) ∧ (map_keys es).Nodup
  | _, _, _ => False

theorem collKey_prim {E : Ty} {p : PK} (h : collKey E = some p) : collPrim E = some p := by
  unfold collKey at h
  split at h <;> cases h <;> rfl

theorem collKey_inf {D : List Data} {E : Ty} {p : PK} (h : collKey E = some p) : KeyInf D E := by
  unfold collKey at h
  split at h
  · exact fun _ => by simp [trT, Smtm.__smtx_is_finite_type, Smtm.__smtx_type_bounded]
  · exact fun _ => by simp [trT, Smtm.__smtx_is_finite_type, Smtm.__smtx_type_bounded]
  · cases h

theorem entKeys_hasV {D : List Data} {E F : Ty} {es : List MapEntry}
    (h : ∀ e ∈ es, HasV D (entKey e) E ∧ HasV D (entVal e) F) :
    ∀ k ∈ map_keys es, HasV D k E := by
  intro k hk
  rw [Inox.Bridge.map_keys_eq] at hk
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
  exact (h e he).1

/-- A value of a type of `collWit` is one of its witness. -/
theorem collWit_v {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {E : Env}
    {T T' : Ty} {k : LK} (h : collWit T = some (T', k)) {v : Value}
    (hv : O.has_type P E v T = true) : CollV v T' k := by
  unfold collWit at h
  split at h
  · next A =>
    obtain ⟨p, hA, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    obtain ⟨B, xs, rfl, hB, hx, f, hd⟩ := (has_type_set hO hTW).mp hv
    have hxs : ∀ x ∈ xs, HasV [] x (baseTy A) := fun x hm =>
      collPrim_hasV hO hA (has_type_base hO hTW _ (hx x hm))
    exact ⟨hA, hB.trans (collPrim_resolve hO hA), hxs, nodup_of_distinct_pk hO
      (fun x hm => (collPrim_has (T := fun _ => none) (Cd := fun _ _ => False) hA (hxs x hm)).2) hd⟩
  · next A B =>
    split at h
    · next p q hA hB =>
      cases h
      have hA' := collKey_prim hA
      obtain ⟨A', B', es, d, rfl, h1, h2, hd, hes, f, hn⟩ := (has_type_map hO hTW).mp hv
      have hx : ∀ e ∈ es, HasV [] (entKey e) (baseTy A) ∧ HasV [] (entVal e) (baseTy B) := by
        rintro ⟨a, b⟩ hm
        exact ⟨collPrim_hasV hO hA' (has_type_base hO hTW _ (hes a b hm).1),
          collPrim_hasV hO hB (has_type_base hO hTW _ (hes a b hm).2)⟩
      exact ⟨hA, hB, h1.trans (collPrim_resolve hO hA'), h2.trans (collPrim_resolve hO hB),
        collPrim_hasV hO hB (has_type_base hO hTW _ hd), hx, nodup_of_distinct_pk hO
          (fun x hm => (collPrim_has (T := fun _ => none) (Cd := fun _ _ => False) hA'
            (entKeys_hasV hx x hm)).2) hn⟩
    · cases h
  · cases h

theorem collV_cases {v : Value} {T : Ty} {k : LK} (h : CollV v T k) :
    (∃ A xs E p, v = .SetV A xs ∧ T = .SetType E ∧ k = .set (.prim p) ∧
      collPrim E = some p ∧ erase A = E ∧ (∀ x ∈ xs, HasV [] x E) ∧ xs.Nodup) ∨
    ∃ A B es d E F p q, v = .MapV A B es d ∧ T = .MapType E F ∧ k = .map (.prim p) (.prim q) ∧
      collKey E = some p ∧ collPrim F = some q ∧ erase A = E ∧ erase B = F ∧ HasV [] d F ∧
      (∀ e ∈ es, HasV [] (entKey e) E ∧ HasV [] (entVal e) F) ∧ (map_keys es).Nodup := by
  unfold CollV at h
  split at h
  · exact .inl ⟨_, _, _, _, rfl, rfl, rfl, h⟩
  · exact .inr ⟨_, _, _, _, _, _, _, _, rfl, rfl, rfl, h⟩
  · exact h.elim

theorem df_primK {CT : DCodes} {p : PK} {v w : Value} : DF CT (EK.prim p).lk v w := by
  cases p <;> (refine .other ?_ ?_ ?_ <;> simp [EK.lk])

/-- The witness is of its kind. -/
theorem collV_has {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {v : Value}
    {U : Ty} {k : LK} (h : CollV v U k) : Has T Cd k v := by
  rcases collV_cases h with ⟨A, xs, E, p, rfl, rfl, rfl, hE, hA, hx, hn⟩ |
    ⟨A, B, es, d, E, F, p, q, rfl, rfl, rfl, hE, hF, hA, hB, hd, hes, hn⟩
  · refine .set (fun x hm => (collPrim_has hE (hx x hm)).1) ?_ hn
    simp only [EK.StoredOk]
    rw [hA, (collPrim_spec hE).2.1]
  · have hE' := collKey_prim hE
    refine .map (fun a b hab => (collPrim_has hE' (hes _ hab).1).1)
      (fun a b hab => (collPrim_has hF (hes _ hab).2).1) (collPrim_has hF hd).1 ?_ ?_ hn
    · simp only [EK.StoredOk]
      rw [hA, (collPrim_spec hE').2.1]
    · simp only [EK.StoredOk]
      rw [hB, (collPrim_spec hF).2.1]

/-- The witness is related to its lowerings at its kind. -/
theorem collV_vk {CT : DCodes} {K : Id → Option Id} {C : Codes} {v v' : Value} {U : Ty} {k : LK}
    (h : CollV v U k) (hr : VR K C v v') : VK K C k v v' CT := by
  rcases collV_cases h with ⟨A, xs, E, p, rfl, rfl, rfl, hE, hA, hx, hn⟩ |
    ⟨A, B, es, d, E, F, p, q, rfl, rfl, rfl, hE, hF, hA, hB, hd, hes, hn⟩
  · cases hr with
    | prim h => simp [IsPrim] at h
    | set _ _ =>
      simp only [VK]
      exact pw_self fun x hm => (collPrim_has (T := fun _ => none) (Cd := fun _ _ => False) hE
        (hx x hm)).2
  · cases hr with
    | prim h => simp [IsPrim] at h
    | map _ _ hp _ =>
      have hE' := collKey_prim hE
      have hk := fun {v} => collPrim_has (D := []) (T := fun _ => none) (Cd := fun _ _ => False)
        (v := v) hE'
      have hw := fun {v} => collPrim_has (D := []) (T := fun _ => none) (Cd := fun _ _ => False)
        (v := v) hF
      refine vk_map_iff.mpr ⟨⟨pwE_self fun a b hab => ⟨(hk (hes _ hab).1).2, (hw (hes _ hab).2).2⟩,
        (hw hd).2, rfl⟩, .inr ⟨?_, df_primK⟩⟩
      clear hes hn h hp
      induction es with
      | nil => trivial
      | cons e es ih => cases e; exact ⟨trivial, df_primK, ih⟩

theorem collV_noClo {v : Value} {U : Ty} {k : LK} (h : CollV v U k) : has_closure v = false := by
  rcases collV_cases h with ⟨_, _, _, _, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, rfl, -⟩ <;>
    simp [has_closure]

/-- The witness is of its type, in any program. -/
theorem collV_has_type {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {E : Env}
    {v : Value} {U : Ty} {k : LK} (h : CollV v U k) : O.has_type P E v U = true := by
  rcases collV_cases h with ⟨A, xs, G, p, rfl, rfl, rfl, hE, hA, hx, hn⟩ |
    ⟨A, B, es, d, G, F, p, q, rfl, rfl, rfl, hE, hF, hA, hB, hd, hes, hn⟩
  · have hb : baseTy G = G := by cases G <;> first | rfl | simp [collPrim] at hE
    refine (has_type_set hO hTW).mpr ⟨A, xs, rfl, ?_, fun x hm => collPrim_has_type hO hE (hx x hm),
      0, distinct_of_nodup_pk hO (fun x hm => (collPrim_has (T := fun _ => none)
        (Cd := fun _ _ => False) hE (hx x hm)).2) hn⟩
    rw [collPrim_resolve hO (p := p) (by rw [hb]; exact hE), hb, hA]
  · have hE' := collKey_prim hE
    have hb : baseTy G = G := by cases G <;> first | rfl | simp [collPrim] at hE'
    have hb' : baseTy F = F := by cases F <;> first | rfl | simp [collPrim] at hF
    refine (has_type_map hO hTW).mpr ⟨A, B, es, d, rfl, ?_, ?_, collPrim_has_type hO hF hd,
      fun a b hab => ⟨collPrim_has_type hO hE' (hes _ hab).1, collPrim_has_type hO hF (hes _ hab).2⟩,
      0, distinct_of_nodup_pk hO (fun x hm => (collPrim_has (T := fun _ => none)
        (Cd := fun _ _ => False) hE' (entKeys_hasV hes x hm)).2) hn⟩
    · rw [collPrim_resolve hO (p := p) (by rw [hb]; exact hE'), hb, hA]
    · rw [collPrim_resolve hO (p := q) (by rw [hb']; exact hF), hb', hB]

/-- The lowering of the witness, which is itself up to its stored types, is one, of its type in the
query. -/
theorem collV_low {cd : Value → Int} {K : Id → Option Id} {C : Codes} {D : List Data} {v : Value}
    {U : Ty} {k : LK} (h : CollV v U k) :
    VR K C v (lowerV cd K v) ∧ HasV D (lowerV cd K v) U ∧ CollV (lowerV cd K v) U k := by
  have h0 := h
  rcases collV_cases h with ⟨A, xs, G, p, rfl, rfl, rfl, hE, hA, hx, hn⟩ |
    ⟨A, B, es, d, G, F, p, q, rfl, rfl, rfl, hE, hF, hA, hB, hd, hes, hn⟩
  · obtain ⟨hF, hQ, -⟩ := collPrim_frag (D := D) hE
    have he : erase (erase A) = G := by rw [hA, erase_frag hF]
    simp only [lowerV]
    exact ⟨.set (by rw [he, hA]) fun x hm => collPrim_isPrim hE (hx x hm),
      hasV_set_of' he hF (.inl hQ) fun x hm => collPrim_any hE (hx x hm), hE, he, hx, hn⟩
  · have hE' := collKey_prim hE
    obtain ⟨hFA, hEA, -⟩ := collPrim_frag (D := D) hE'
    obtain ⟨hFB, hEB, -⟩ := collPrim_frag (D := D) hF
    have he : erase (erase A) = G := by rw [hA, erase_frag hFA]
    have he' : erase (erase B) = F := by rw [hB, erase_frag hFB]
    simp only [lowerV]
    exact ⟨.map (by rw [he, hA]) (by rw [he', hB])
        (fun a b hab => ⟨collPrim_isPrim hE' (hes _ hab).1, collPrim_isPrim hF (hes _ hab).2⟩)
        (collPrim_isPrim hF hd),
      hasV_map_of' he he' hFA hFB (collKey_inf hE) hEA hEB (collPrim_any hF hd)
        fun e hm => ⟨collPrim_any hE' (hes e hm).1, collPrim_any hF (hes e hm).2⟩,
      hE, hF, he, he', hd, hes, hn⟩

end Inox.Joined
