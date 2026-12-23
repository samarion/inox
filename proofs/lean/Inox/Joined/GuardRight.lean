/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.ElemGuard
import Inox.Joined.KeyTypes
import Inox.Joined.KeyUp
import Inox.Joined.ParamTyping

/-!
# Where a typing symbol holds of a value of the query, a value of its type is lowered to it

A typing symbol of the query holds of the values with the SMT value of the lowering `v'` of a value
`v` of its type. Such a value `w` of the sort of the type is itself what `v` is lowered to
(`ek_right`), for sets, maps and tuples of any elements, at any depth. The keys of the maps are of
types whose values are told apart by the SMT values of what they are lowered to, whatever `v'` is
(`keyTyOk`): there, `v'` may have entries that no lookup finds, whose keys are of no type.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Encoded (IsPrim)
open Inox.Simplified (OfTy OfTys)

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

/-- A value without sets, maps and function values, whose SMT value depends on its normal form
only. -/
inductive Tagless : Value → Prop
  | prim {v : Value} (h : IsPrim v = true) : Tagless v
  | tuple {vs : List Value} (h : ∀ x ∈ vs, Tagless x) : Tagless (.TupleV vs)
  | adt {c : Id} {tps : List Ty} {vs : List Value} (h : ∀ x ∈ vs, Tagless x) :
      Tagless (.ADTV c tps vs)

theorem tagless_tuple {vs : List Value} (h : Tagless (.TupleV vs)) : ∀ x ∈ vs, Tagless x := by
  cases h with
  | prim h => simp [IsPrim] at h
  | tuple h => exact h

theorem tagless_adt {c : Id} {tps : List Ty} {vs : List Value} (h : Tagless (.ADTV c tps vs)) :
    ∀ x ∈ vs, Tagless x := by
  cases h with
  | prim h => simp [IsPrim] at h
  | adt h => exact h

/-- Values without sets and maps of the same normal form have the same SMT value. -/
theorem tagless_trV {D : List Data} {a : Value} (ha : Tagless a) :
    ∀ {b : Value}, Tagless b → canonD a = canonD b → trV D a = trV D b := by
  have hl : ∀ {xs ys : List Value},
      (∀ x ∈ xs, ∀ {b : Value}, Tagless b → canonD x = canonD b → trV D x = trV D b) →
      (∀ y ∈ ys, Tagless y) → canonDs xs = canonDs ys → xs.map (trV D) = ys.map (trV D) := by
    intro xs
    induction xs with
    | nil => intro ys _ _ h; cases ys <;> simp [canonDs] at h ⊢
    | cons x xs ih =>
      intro ys hx hy h
      cases ys with
      | nil => simp [canonDs] at h
      | cons y ys =>
        simp only [canonDs, List.cons.injEq] at h
        simp only [List.map_cons, hx x (.head _) (hy y (.head _)) h.1,
          ih (fun x h => hx x (.tail _ h)) (fun y h => hy y (.tail _ h)) h.2]
  induction ha with
  | prim h => intro b _ he; rw [canonD_prim_eq h he]
  | tuple _ ih =>
    intro b hb he
    cases b <;> simp only [canonD, Value.TupleV.injEq, reduceCtorEq] at he
    simp only [trV, trVl_eq, trVs_eq, hl ih (tagless_tuple hb) he]
  | adt _ ih =>
    intro b hb he
    cases b <;> simp only [canonD, Value.ADTV.injEq, reduceCtorEq] at he
    obtain ⟨rfl, -, he⟩ := he
    simp only [trV, trVs_eq, hl ih (tagless_adt hb) he]

mutual
theorem keyTyOk_up {τs : List (Id × Id)} {dk : Id → Bool} :
    ∀ {A : Ty}, keyTyOk τs dk A = true → upTy τs A = true
  | .IntegerType, _ | .BooleanType, _ | .BVType _ _, _ | .CharType, _ | .UnitType, _
  | .FPType _ _, _ | .ADTType _ _, _ => rfl
  | .TypeParameter a, h => by simpa only [keyTyOk, upTy] using h
  | .RefinementType _ T _, h => keyTyOk_up (A := T) (by simpa only [keyTyOk] using h)
  | .TupleType Ts, h => by
    simp only [upTy]; exact keyTysOk_up (by simpa only [keyTyOk] using h)
  | .RealType, h | .StringType, h | .RoundingModeType, h | .SetType _, h | .MapType _ _, h
  | .BagType _, h | .FunctionType _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp [keyTyOk] at h
theorem keyTysOk_up {τs : List (Id × Id)} {dk : Id → Bool} :
    ∀ {As : List Ty}, keyTysOk τs dk As = true → upTys τs As = true
  | [], _ => rfl
  | A :: As, h => by
    simp only [keyTysOk, Bool.and_eq_true] at h
    simp only [upTys, keyTyOk_up h.1, keyTysOk_up h.2, Bool.and_self]
end

mutual
theorem mapKeysOk_up {τs : List (Id × Id)} {dk : Id → Bool} :
    ∀ {A : Ty}, mapKeysOk τs dk A = true → keyUp τs A = true
  | .RefinementType _ T _, h => mapKeysOk_up (A := T) (by simpa only [mapKeysOk] using h)
  | .TupleType Ts, h => by
    simp only [keyUp]; exact mapsKeysOk_up (by simpa only [mapKeysOk] using h)
  | .SetType A, h => mapKeysOk_up (A := A) (by simpa only [mapKeysOk] using h)
  | .MapType A B, h => by
    simp only [mapKeysOk, Bool.and_eq_true] at h
    simp only [keyUp, keyTyOk_up h.1, mapKeysOk_up h.2, Bool.and_self]
  | .TypeParameter a, h => by simpa only [keyUp, mapKeysOk] using h
  | .IntegerType, _ | .BooleanType, _ | .BVType _ _, _ | .CharType, _ | .UnitType, _
  | .FPType _ _, _ | .ADTType _ _, _ | .RealType, _ | .StringType, _
  | .RoundingModeType, _ | .BagType _, _ | .FunctionType _ _, _ | .PropType, _ | .PiType _ _, _
  | .SigmaType _ _, _ => by simp [keyUp]
theorem mapsKeysOk_up {τs : List (Id × Id)} {dk : Id → Bool} :
    ∀ {As : List Ty}, mapsKeysOk τs dk As = true → keyUps τs As = true
  | [], _ => rfl
  | A :: As, h => by
    simp only [mapsKeysOk, Bool.and_eq_true] at h
    simp only [keyUps, mapKeysOk_up h.1, mapsKeysOk_up h.2, Bool.and_self]
end

/-! ## The values that Inox types -/

section
variable {O : Oracle} {P : Program} {vars : List Binding} {τ τs : List (Id × Id)} {ds dk : Id → Bool}

mutual
/-- The maps in a type of keys have keys of `keyTyOk`: there are none. -/
theorem mapKeysOk_key {τs : List (Id × Id)} {dk : Id → Bool} :
    ∀ {A : Ty}, keyTyOk τs dk A = true → mapKeysOk τs dk A = true
  | .RefinementType _ T _, h => mapKeysOk_key (A := T) (by simpa only [keyTyOk] using h)
  | .TupleType Ts, h => by
    simp only [mapKeysOk]; exact mapsKeysOk_key (by simpa only [keyTyOk] using h)
  | .TypeParameter _, h | .FPType _ _, h => by simpa only [keyTyOk, mapKeysOk] using h
  | .SetType _, h | .MapType _ _, h => by simp [keyTyOk] at h
  | .IntegerType, _ | .BooleanType, _ | .BVType _ _, _ | .CharType, _ | .UnitType, _
  | .ADTType _ _, _ | .RealType, _ | .StringType, _ | .RoundingModeType, _ | .BagType _, _
  | .FunctionType _ _, _ | .PropType, _ | .PiType _ _, _ | .SigmaType _ _, _ => by simp [mapKeysOk]
/-- `mapKeysOk_key` of each type. -/
theorem mapsKeysOk_key {τs : List (Id × Id)} {dk : Id → Bool} :
    ∀ {As : List Ty}, keyTysOk τs dk As = true → mapsKeysOk τs dk As = true
  | [], _ => rfl
  | A :: As, h => by
    simp only [keyTysOk, Bool.and_eq_true] at h
    simp only [mapsKeysOk, mapKeysOk_key h.1, mapsKeysOk_key h.2, Bool.and_self]
end

mutual
/-- The values that Inox gives a type that has a kind are of it for `OfTy`, where those of the
datatypes in it are. -/
theorem ek_ofTy (hO : O.Sound) (hTW : O.TypingWF P)
    (hd : ∀ s, ds s = true → ∀ v, O.has_type P (.Env [] vars) v (.ADTType s []) = true →
      OfTy (pCs P) (pSs P) (.ADTType s []) v) :
    ∀ {A : Ty} {k : LK}, ekOf τ ds A = some k → mapKeysOk τs dk A = true → ∀ {v : Value},
      O.has_type P (.Env [] vars) v A = true → OfTy (pCs P) (pSs P) A v
  | .IntegerType, _, _, _, _, hv | .BooleanType, _, _, _, _, hv | .RealType, _, _, _, _, hv
  | .StringType, _, _, _, _, hv | .CharType, _, _, _, _, hv | .UnitType, _, _, _, _, hv
  | .RoundingModeType, _, _, _, _, hv | .TypeParameter _, _, _, _, _, hv =>
    ofTy_of_typed hO hTW (by simp [erase, tcvTy]) hv
  | .BVType _ _, _, h, _, _, hv => by
    simp only [ekOf] at h
    split at h
    · next hw => exact ofTy_of_typed hO hTW (by simpa [erase, tcvTy] using hw) hv
    · cases h
  | .FPType _ _, _, _, hm, _, hv =>
    ofTy_of_typed hO hTW (by simpa [erase, tcvTy, mapKeysOk] using hm) hv
  | .ADTType s [], _, h, _, v, hv => by
    simp only [ekOf] at h
    split at h
    · next hs => exact hd s hs v hv
    · cases h
  | .RefinementType _ T _, _, h, hm, _, hv =>
    .refine (ek_ofTy hO hTW hd (A := T) h (by simpa only [mapKeysOk] using hm)
      ((has_type_ref hO hTW).mp hv).1)
  | .TupleType Ts, _, h, hm, v, hv => by
    obtain ⟨ks, hks, -⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨vs, rfl, hvs⟩ := (has_type_tuple hO hTW).mp hv
    exact .tuple (ek_ofTys hO hTW hd hks (by simpa only [mapKeysOk] using hm) hvs)
  | .SetType A, _, h, hm, v, hv => by
    obtain ⟨k, hk, -⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨b, xs, rfl, hb, hx, f, hdi⟩ := (has_type_set hO hTW).mp hv
    rw [env_types, resolve_empty hO] at hb
    exact .set (fun x hx' => ek_ofTy hO hTW hd hk (by simpa only [mapKeysOk] using hm) (hx x hx')) hb
      fun hp => nodup_of_distinct_values hO hdi hp
  | .MapType A B, _, h, hm, v, hv => by
    simp only [ekOf] at h
    split at h
    case h_2 => cases h
    case h_1 hkk hkv =>
    simp only [mapKeysOk, Bool.and_eq_true] at hm
    obtain ⟨a, b, xs, d, rfl, ha, hb, hdt, hx, f, hdi⟩ := (has_type_map hO hTW).mp hv
    rw [env_types, resolve_empty hO] at ha hb
    exact .map (fun k w he => ek_ofTy hO hTW hd hkk (mapKeysOk_key hm.1) (hx k w he).1)
      (fun k w he => ek_ofTy hO hTW hd hkv hm.2 (hx k w he).2)
      (ek_ofTy hO hTW hd hkv hm.2 hdt) ha hb fun hp => nodup_of_distinct_values hO hdi hp
  | .ADTType _ (_ :: _), _, h, _, _, _ | .BagType _, _, h, _, _, _ | .FunctionType _ _, _, h, _, _, _
  | .PropType, _, h, _, _, _ | .PiType _ _, _, h, _, _, _ | .SigmaType _ _, _, h, _, _, _ => by
    simp [ekOf] at h
/-- `ek_ofTy` of each component. -/
theorem ek_ofTys (hO : O.Sound) (hTW : O.TypingWF P)
    (hd : ∀ s, ds s = true → ∀ v, O.has_type P (.Env [] vars) v (.ADTType s []) = true →
      OfTy (pCs P) (pSs P) (.ADTType s []) v) :
    ∀ {As : List Ty} {ks : List LK}, ekOfs τ ds As = some ks → mapsKeysOk τs dk As = true → ∀ {vs : List Value},
      List.Forall₂ (fun v T => O.has_type P (.Env [] vars) v T = true) vs As →
        Inox.Simplified.OfTys (pCs P) (pSs P) (As.map (Param.Param "")) vs
  | [], _, _, _, _, .nil => .nil
  | A :: As, _, h, hm, _, .cons hv hvs => by
    simp only [mapsKeysOk, Bool.and_eq_true] at hm
    simp only [ekOfs] at h
    split at h <;> cases h
    next hk hks => exact .cons (ek_ofTy hO hTW hd hk hm.1 hv) (ek_ofTys hO hTW hd hks hm.2 hvs)
end

end

theorem ekOfs_length {τ : List (Id × Id)} {ds : Id → Bool} :
    ∀ {As : List Ty} {ks : List LK}, ekOfs τ ds As = some ks → ks.length = As.length
  | [], _, h => by cases h; rfl
  | A :: As, _, h => by
    simp only [ekOfs] at h
    split at h <;> cases h
    next hks => simp only [List.length_cons, ekOfs_length hks]

/-- A primitive value and the empty tuple are the only ones of their normal forms. -/
theorem canonD_atom {b w : Value} (hb : IsPrim b = true ∨ b = .TupleV [])
    (h : canonD b = canonD w) : w = b := by
  rcases hb with hb | rfl
  · exact canonD_prim_eq hb h
  · cases w <;> simp only [canonD, Value.TupleV.injEq, reduceCtorEq] at h
    rename_i ws
    cases ws <;> simp [canonDs] at h ⊢

/-- The values of the datatypes of `ds` that have the SMT value of what `v` is lowered to are what
`v` is lowered to, and those of `dk` are told apart by their SMT values. -/
structure DataRight (D : List Data) (K : CMap) (C : Codes) (CT : DCodes) (O : Oracle)
    (P : Program) (ds dk : Id → Bool) (M : List (Ty × Id)) : Prop where
  right : ∀ s, ds s = true → ∀ v v' w, O.has_type P (.Env [] []) v (.ADTType s []) = true →
    VK K C (.data s) v v' CT →
    trV D v' = trV D w → HasV D w (.ADTType (lowData M s) []) → nrm w = w → VK K C (.data s) v w CT
  key : ∀ s, dk s = true → ∀ x b, VK K C (.data s) x b CT → Tagless b ∧
    ∀ a, HasV D a (.ADTType (lowData M s) []) → trV D b = trV D a → canonD b = canonD a

section
variable {D : List Data} {K : CMap} {C : Codes} {CT : DCodes} {O : Oracle}
  {P : Program} {τ τs : List (Id × Id)} {ds dk : Id → Bool} {M : List (Ty × Id)}
  {Cd : Id → Value → Prop} {cd : Ty → Value → Int}

mutual
/-- What a key is lowered to has no sets and maps in it, and is told apart by its SMT value from the
values of its sort. -/
theorem key_right (hD : DataOk D) (hF : FoData D) (hR : DataRight D K C CT O P ds dk M) :
    ∀ {A : Ty} {k : LK}, ekOf τ ds A = some k → ekTyOk D τ τs M A = true →
      keyTyOk τs dk A = true → ∀ {x b : Value}, VK K C k x b CT → Tagless b ∧
        ∀ a, HasV D a (lowTy τs M A) → trV D b = trV D a → canonD b = canonD a
  | .IntegerType, _, h, _, _, x, b, hx => by
    cases h
    obtain ⟨⟨i, rfl⟩, rfl⟩ := hx
    refine ⟨.prim rfl, fun a ha he => ?_⟩
    obtain ⟨j, rfl⟩ := hasV_int ha
    simp only [trV, Smtm.SmtValue.Numeral.injEq] at he; rw [he]
  | .BooleanType, _, h, _, _, x, b, hx => by
    cases h
    obtain ⟨⟨i, rfl⟩, rfl⟩ := hx
    refine ⟨.prim rfl, fun a ha he => ?_⟩
    obtain ⟨j, rfl⟩ := hasV_bool ha
    simp only [trV, Smtm.SmtValue.Boolean.injEq] at he; rw [he]
  | .CharType, _, h, _, _, x, b, hx => by
    cases h
    obtain ⟨c, rfl, rfl⟩ := hx
    refine ⟨.prim rfl, fun a ha he => ?_⟩
    obtain ⟨j, rfl, -⟩ := hasV_bv ha
    simp only [trV, Smtm.SmtValue.Binary.injEq] at he; rw [he.2]
  | .UnitType, _, h, _, _, x, b, hx => by
    cases h
    obtain ⟨rfl, rfl⟩ := hx
    refine ⟨.tuple (by simp), fun a ha he => ?_⟩
    obtain ⟨vs, rfl, hv⟩ := hasV_tuple ha
    cases hv; rfl
  | .BVType s n, _, h, _, _, x, b, hx => by
    simp only [ekOf] at h
    split at h <;> cases h
    cases s
    · obtain ⟨⟨y, rfl⟩, rfl⟩ := hx
      refine ⟨.prim rfl, fun a ha he => ?_⟩
      obtain ⟨j, rfl, -⟩ := hasV_bv ha
      simp only [trV, Smtm.SmtValue.Binary.injEq] at he; rw [he.2]
    · obtain ⟨y, rfl, rfl⟩ := hx
      refine ⟨.prim rfl, fun a ha he => ?_⟩
      obtain ⟨j, rfl, -⟩ := hasV_bv ha
      simp only [trV, Smtm.SmtValue.Binary.injEq] at he; rw [he.2]
  | .FPType e s, _, h, _, _, x, b, hx => by
    simp only [ekOf] at h
    split at h <;> cases h
    obtain ⟨y, rfl, rfl⟩ := hx
    refine ⟨.prim rfl, fun a ha he => ?_⟩
    obtain ⟨j, rfl, -⟩ := hasV_bv ha
    simp only [trV, Smtm.SmtValue.Binary.injEq] at he; rw [he.2]
  | .TypeParameter p, _, h, hok, _, x, b, hx => by
    simp only [ekTyOk] at hok
    split at hok
    · next c s hc hs =>
      simp only [Bool.and_eq_true] at hok
      simp only [ekOf, hc, Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨i, tps, rfl, rfl⟩ := hx
      refine ⟨.adt (by simpa using .prim rfl), fun a ha he => ?_⟩
      simp only [lowTy, hs] at ha
      have h0 := wrapOk_hasV hok.1.1 i
      have := (trV_canonD_eq hD (by have := ek_eq (τ := τ) (τs := τs) (M := M) hF (A := .TypeParameter p) (by
        simp only [ekTyOk, hc, hs, Bool.and_eq_true]; exact hok); simpa only [lowTy, hs] using this)
        h0 ha).mp ((show trV D (.ADTV c [] [.IntV i]) = trV D (.ADTV c tps [.IntV i]) by
          simp only [trV]).trans he)
      rw [← this]; simp only [canonD]
    · cases hok
  | .ADTType s [], _, h, _, hk, x, b, hx => by
    simp only [ekOf] at h
    split at h <;> cases h
    simpa only [lowTy] using hR.key s (by simpa only [keyTyOk] using hk) x b hx
  | .RefinementType _ T _, _, h, hok, hk, x, b, hx =>
    key_right hD hF hR (A := T) h hok (by simpa only [keyTyOk] using hk) hx
  | .TupleType Ts, _, h, hok, hk, x, b, hx => by
    obtain ⟨ks, hks, rfl⟩ := Option.map_eq_some_iff.mp h
    have hfr := ek_frag hF hok
    simp only [ekTyOk, Bool.and_eq_true] at hok
    simp only [lowTy] at hfr ⊢
    cases x <;> cases b <;> simp only [VK] at hx
    rename_i xs bs
    obtain ⟨h1, h2⟩ := keys_right hD hF hR hks hok.1 (by simpa only [keyTyOk] using hk) hx
    refine ⟨.tuple h1, fun a ha he => ?_⟩
    obtain ⟨as, rfl, has⟩ := hasV_tuple ha
    obtain ⟨_, d, hf, -, -, -⟩ := fragTy_tuple hfr
    have hlen : bs.length = as.length := by
      rw [has.length_eq, lowTys_length, ← (Inox.Lowered.vks_length hx).1, ← (Inox.Lowered.vks_length hx).2, ekOfs_length hks]
    rw [trV_tuple hD hf has] at he
    simp only [trV] at he
    split at he
    · rw [trVs_eq] at he
      simp only [canonD, h2 as has (applyVs_inj _ _ _ _ (by simp [hlen]) he).2]
    · exact absurd he.symm (applyVs_ne_notValue _ _ (by simp))
  | .RealType, _, _, _, h, _, _, _ | .StringType, _, _, _, h, _, _, _
  | .RoundingModeType, _, _, _, h, _, _, _ | .SetType _, _, _, _, h, _, _, _
  | .MapType _ _, _, _, _, h, _, _, _ | .BagType _, _, _, _, h, _, _, _
  | .FunctionType _ _, _, _, _, h, _, _, _ | .PropType, _, _, _, h, _, _, _
  | .PiType _ _, _, _, _, h, _, _, _ | .SigmaType _ _, _, _, _, h, _, _, _
  | .ADTType _ (_ :: _), _, _, _, h, _, _, _ => by simp [keyTyOk] at h
/-- `key_right` of each component. -/
theorem keys_right (hD : DataOk D) (hF : FoData D) (hR : DataRight D K C CT O P ds dk M) :
    ∀ {As : List Ty} {ks : List LK}, ekOfs τ ds As = some ks → ekTysOk D τ τs M As = true →
      keyTysOk τs dk As = true → ∀ {xs bs : List Value}, VKs K C ks xs bs CT →
        (∀ b ∈ bs, Tagless b) ∧ ∀ as, List.Forall₂ (HasV D) as (lowTys τs M As) →
          bs.map (trV D) = as.map (trV D) → canonDs bs = canonDs as
  | [], _, h, _, _, xs, bs, hx => by
    cases h
    cases xs <;> cases bs <;> simp only [VKs] at hx
    refine ⟨by simp, fun as has _ => ?_⟩
    simp only [lowTys] at has
    cases has; rfl
  | A :: As, _, h, hok, hk, xs, bs, hx => by
    simp only [ekOfs] at h
    split at h <;> cases h
    next hk1 hks =>
    simp only [ekTysOk, Bool.and_eq_true] at hok
    simp only [keyTysOk, Bool.and_eq_true] at hk
    cases xs <;> cases bs <;> simp only [VKs] at hx
    obtain ⟨h1, h2⟩ := key_right hD hF hR hk1 hok.1 hk.1 hx.1
    obtain ⟨h3, h4⟩ := keys_right hD hF hR hks hok.2 hk.2 hx.2
    refine ⟨List.forall_mem_cons.mpr ⟨h1, h3⟩, fun as has he => ?_⟩
    simp only [lowTys] at has
    cases has with
    | cons ha has =>
    simp only [List.map_cons, List.cons.injEq] at he
    simp only [canonDs, h2 _ ha he.1, h4 _ has he.2]
end

/-- The values that a map finds are of the type of its values. -/
theorem typed_mget {E : Env} {B : Ty} {es : List MapEntry} {d : Value}
    (hd : O.has_type P E d B = true)
    (h : ∀ a b, MapEntry.MapEntry a b ∈ es → O.has_type P E b B = true) (a : Value) :
    O.has_type P E (mget es d a) B = true := by
  rcases mget_mem es d a with e | ⟨b, hb, -⟩
  · rw [e]; exact hd
  · exact h _ _ hb

mutual
/-- **A value `w` of the sort of a type `A` that has the SMT value of what a value `v` of `A` is
lowered to is what `v` is lowered to.** -/
theorem ek_right (hO : O.Sound) (hTW : O.TypingWF P) (hD : DataOk D) (hF : FoData D)
    (hd : ∀ s, ds s = true → ∀ v, O.has_type P (.Env [] []) v (.ADTType s []) = true →
      OfTy (pCs P) (pSs P) (.ADTType s []) v) (hR : DataRight D K C CT O P ds dk M)
    {E : Id → Bool} (hE : FoCtors E K.kinds) (hdE : ∀ s, ds s = true → E s = true)
    (hK : ∀ c d c', K c = some c' → K d = some c' → c = d)
    (hDt : DataHas cd Cd K C CT (pCs P) (pSs P) ds)
    (hDV : ∀ s, ds s = true → ∀ y, Rep (pCs P) (pSs P) (.ADTType s []) y →
      HasV D (lowerT (pCs P) (pSs P) cd K (.ADTType s []) y) (.ADTType (lowData M s) [])) :
    ∀ {A : Ty} {k : LK}, ekOf τ ds A = some k → ekTyOk D τ τs M A = true →
      mapKeysOk τs dk A = true → ∀ {v v' w : Value}, O.has_type P (.Env [] []) v A = true → VK K C k v v' CT →
        trV D v' = trV D w → HasV D w (lowTy τs M A) → KeysAt K C CT k w → VK K C k v w CT
  | .IntegerType, _, h, hok, _, v, v', w, _, hk, ht, hw, _ => by
    rw [canonD_atom (b := v') (by
      cases h; exact .inl (by rw [hk.2]; obtain ⟨⟨_, rfl⟩, -⟩ := hk; rfl)) ((key_right (τs := τs) hD hF hR h hok rfl hk).2 w hw ht)]
    exact hk
  | .BooleanType, _, h, hok, _, v, v', w, _, hk, ht, hw, _ => by
    rw [canonD_atom (b := v') (by
      cases h; exact .inl (by rw [hk.2]; obtain ⟨⟨_, rfl⟩, -⟩ := hk; rfl)) ((key_right (τs := τs) hD hF hR h hok rfl hk).2 w hw ht)]
    exact hk
  | .CharType, _, h, hok, _, v, v', w, _, hk, ht, hw, _ => by
    rw [canonD_atom (b := v') (by
      cases h; obtain ⟨_, -, rfl⟩ := hk; exact .inl rfl) ((key_right (τs := τs) hD hF hR h hok rfl hk).2 w hw ht)]
    exact hk
  | .UnitType, _, h, hok, _, v, v', w, _, hk, ht, hw, _ => by
    rw [canonD_atom (b := v') (by
      cases h; exact .inr hk.2) ((key_right (τs := τs) hD hF hR h hok rfl hk).2 w hw ht)]
    exact hk
  | .BVType s _, _, h, hok, _, v, v', w, _, hk, ht, hw, _ => by
    rw [canonD_atom (b := v') (by
      simp only [ekOf] at h
      split at h <;> cases h
      cases s
      · obtain ⟨⟨_, rfl⟩, rfl⟩ := hk; exact .inl rfl
      · obtain ⟨_, -, rfl⟩ := hk; exact .inl rfl) ((key_right (τs := τs) hD hF hR h hok rfl hk).2 w hw ht)]
    exact hk
  | .FPType _ _, _, h, hok, hm, v, v', w, _, hk, ht, hw, _ => by
    rw [canonD_atom (b := v') (by
      simp only [ekOf] at h
      split at h <;> cases h
      obtain ⟨_, -, rfl⟩ := hk; exact .inl rfl) ((key_right (τs := τs) hD hF hR h hok
        (by simpa only [keyTyOk, mapKeysOk] using hm) hk).2 w hw ht)]
    exact hk
  | .RealType, _, h, _, _, v, v', w, hv, hk, ht, hw, _ => by
    cases h
    obtain ⟨hv0, rfl⟩ := hk
    have hvV : HasV D v' .RealType := (real_has_type_iff hO).mp hv
    have he := (trV_canonD_eq hD (T := .RealType) ⟨trivial, .inl trivial⟩ hvV hw).mp ht
    obtain rfl := canonD_prim_eq (by obtain ⟨_, _, rfl⟩ := hv0; rfl) he
    exact ⟨hv0, rfl⟩
  | .StringType, _, h, _, _, v, v', w, hv, hk, ht, hw, _ => by
    cases h
    obtain ⟨hv0, rfl⟩ := hk
    have hvV : HasV D v' .StringType := by
      cases ek_ofTy (τ := τ) (τs := τs) (ds := ds) (dk := dk) hO hTW hd (A := .StringType) rfl rfl hv with
      | str h => simpa only [HasV] using h
    have he := (trV_canonD_eq hD (T := .StringType) ⟨trivial, .inl trivial⟩ hvV hw).mp ht
    obtain rfl := canonD_prim_eq (by obtain ⟨_, rfl⟩ := hv0; rfl) he
    exact ⟨hv0, rfl⟩
  | .RoundingModeType, _, h, _, _, v, v', w, hv, hk, ht, hw, _ => by
    cases h
    obtain ⟨m, rfl, rfl⟩ := hk
    obtain ⟨j, rfl, -⟩ := hasV_bv hw
    simp only [trV, Smtm.SmtValue.Binary.injEq] at ht
    exact ⟨m, rfl, by rw [ht.2]⟩
  | .TypeParameter p, _, h, hok, _, v, v', w, _, hk, ht, hw, _ => by
    have := (key_right (τs := τs) (dk := dk) hD hF hR (A := .TypeParameter p) h hok (by
      simp only [ekTyOk] at hok
      split at hok
      · next hs => simp [keyTyOk, hs]
      · cases hok) hk).2 w hw ht
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨i, tps, rfl, rfl⟩ := hk
    cases w <;> simp only [canonD, Value.ADTV.injEq, reduceCtorEq] at this
    rename_i c' tps' ws _
    obtain ⟨rfl, -, this⟩ := this
    match ws, this with
    | [x], this =>
      simp only [canonDs, List.cons.injEq, and_true] at this
      cases canonD_prim_eq rfl this
      exact ⟨i, tps', rfl, rfl⟩
    | _ :: _ :: _, this => simp [canonDs] at this
  | .ADTType s [], _, h, _, _, v, v', w, hv, hk, ht, hw, hn => by
    simp only [ekOf] at h
    split at h <;> cases h
    next hs =>
    simp only [lowTy] at hw
    exact hR.right s hs v v' w hv hk ht hw (by simpa only [KeysAt] using hn)
  | .RefinementType _ T _, _, h, hok, hm, v, v', w, hv, hk, ht, hw, hn => by
    exact ek_right hO hTW hD hF hd hR hE hdE hK hDt hDV (A := T) h hok (by simpa only [mapKeysOk] using hm)
      ((has_type_ref hO hTW).mp hv).1 hk ht hw hn
  | .TupleType Ts, _, h, hok, hm, v, v', w, hv, hk, ht, hw, hn => by
    obtain ⟨ks, hks, rfl⟩ := Option.map_eq_some_iff.mp h
    have hfr := ek_frag hF hok
    simp only [ekTyOk, Bool.and_eq_true] at hok
    simp only [lowTy] at hfr hw
    obtain ⟨vs, rfl, hvs⟩ := (has_type_tuple hO hTW).mp hv
    obtain ⟨ws, rfl, hws⟩ := hasV_tuple hw
    cases v' <;> simp only [VK] at hk
    rename_i vs'
    obtain ⟨_, d, hf, -, -, -⟩ := fragTy_tuple hfr
    have hlen : vs'.length = ws.length := by
      rw [← (Inox.Lowered.vks_length hk).1, ← (Inox.Lowered.vks_length hk).2, ekOfs_length hks, hws.length_eq, lowTys_length]
    have he : vs'.map (trV D) = ws.map (trV D) := by
      rw [trV_tuple hD hf hws] at ht
      simp only [trV] at ht
      split at ht
      · rw [trVs_eq] at ht
        exact (applyVs_inj _ _ _ _ (by simp [hlen]) ht).2
      · exact absurd ht.symm (applyVs_ne_notValue _ _ (by simp))
    simp only [KeysAt] at hn
    simp only [VK]
    exact eks_right hO hTW hD hF hd hR hE hdE hK hDt hDV hks hok.1 (by simpa only [mapKeysOk] using hm)
      hvs hk he hws hn
  | .SetType A, _, h, hok, hm, v, v', w, hv, hk, ht, hw, hn => by
    obtain ⟨k, hkk, rfl⟩ := Option.map_eq_some_iff.mp h
    have hok : ekTyOk D τ τs M A = true := hok
    simp only [lowTy] at hw
    obtain ⟨_, xs, rfl, -, hxs, -⟩ := (has_type_set hO hTW).mp hv
    obtain ⟨B, ws, rfl, hB, hFA, hws⟩ := hasV_set hw
    cases v' <;> simp only [VK] at hk
    rename_i b' ys
    simp only [KeysAt] at hn
    have hm : mapKeysOk τs dk A = true := by simpa only [mapKeysOk] using hm
    have hmem : ∀ s, s ∈ ys.map (trV D) ↔ s ∈ ws.map (trV D) := fun s => by
      simp only [trV, Smtm.SmtValue.Set.injEq] at ht
      have h1 := mem_setOf_any (trT D (erase B)) s (trVl D ws)
      rw [← ht, mem_setOf_any, trVl_eq, trVl_eq] at h1
      exact Smtm.SmtValue.Boolean.inj h1 |> decide_eq_decide.mp
    simp only [VK]
    refine ⟨fun x hx => ?_, fun z hz => ?_⟩
    · obtain ⟨y, hy, hr⟩ := hk.1 x hx
      obtain ⟨z, hz, he⟩ := List.mem_map.mp ((hmem _).mp (List.mem_map_of_mem hy))
      exact ⟨z, hz, ek_right hO hTW hD hF hd hR hE hdE hK hDt hDV hkk hok hm (hxs x hx) hr he.symm (hws z hz)
        (hn z hz)⟩
    · obtain ⟨y, hy, he⟩ := List.mem_map.mp ((hmem _).mpr (List.mem_map_of_mem hz))
      obtain ⟨x, hx, hr⟩ := hk.2 y hy
      exact ⟨x, hx, ek_right hO hTW hD hF hd hR hE hdE hK hDt hDV hkk hok hm (hxs x hx) hr he (hws z hz)
        (hn z hz)⟩
  | .MapType A B, _, h, hok, hm, v, v', w, hv, hk, ht, hw, hn => by
    simp only [ekOf] at h
    split at h
    case h_2 => cases h
    case h_1 kk kv hkk hkv =>
    cases h
    simp only [mapKeysOk, Bool.and_eq_true] at hm
    simp only [ekTyOk, Bool.and_eq_true] at hok
    have hokA : ekTyOk D τ τs M A = true := by exact hok.1.1
    have hokB : ekTyOk D τ τs M B = true := by exact hok.1.2
    simp only [lowTy] at hw
    obtain ⟨_, _, es, d, rfl, -, -, hdt, hes, -⟩ := (has_type_map hO hTW).mp hv
    have hks := fun a b he => ek_ofTy hO hTW hd hkk (mapKeysOk_key hm.1) (hes a b he).1
    have hvs := fun a b hm => (hes a b hm).2
    obtain ⟨A', B', ws, dw, rfl, hA', hB', hFA, hFB, hKI, hdw, hws⟩ := hasV_map hw
    cases v' <;> simp only [VK] at hk
    rename_i A2 B2 es' d'
    simp only [KeysAt] at hn
    have hkey := fun {x b} => key_right (τs := τs) hD hF hR hkk hokA hm.1 (x := x) (b := b)
    have hkD : KeepsD fun a b => VK K C kk a b CT := vk_keepsD hK hE (ekOf_foK hdE hkk)
    have hfo : ∀ a ∈ entryKeys es, FoV a := fun a ha => by
      obtain ⟨b, hm⟩ := entryKeys_mem ha
      exact ek_foV hDt ⟨E, hdE, hE⟩ hkk (rep_self (hks a b hm))
    have hget : ∀ {x b}, FoV x → VK K C kk x b CT → VK K C kv (mget es d x) (mget es' d' b) CT :=
      fun fx hx => lookRel_get (A := A') (B := B') hkD (vk_leftD kv) (.inr hfo) hk fx hx
    simp only [trV, Smtm.SmtValue.Map.injEq] at ht
    -- the two maps find the same SMT value at each key of the sort that a value is lowered to
    have heq : ∀ {x b}, VK K C kk x b CT → HasV D b (lowTy τs M A) →
        trV D (mget es' d' b) = trV D (mget ws dw b) := fun {x b} hx hb => by
      rw [← Joined.getE_mget hD (ek_eq hF hokA) (fun e he => (hws e he).1) hb, trV_getE,
        ← mapOf_lookup_any (trT D (erase A')), ← ht, mapOf_lookup_any, ← trV_getE]
      congr 1
      symm
      refine getE_cls fun e he => ?_
      obtain ⟨c, u⟩ := e
      obtain ⟨y, -, hy, -⟩ := hk.2.2.1 c (mem_entryKeys he)
      exact ⟨(hkey hy).2 b hb, tagless_trV (hkey hy).1 (hkey hx).1⟩
    have hdd : trV D d' = trV D dw := by
      have hl := congrArg Smtm.smt_map_default_leaf ht
      rw [mapOf_leaf, mapOf_leaf, Smtm.SmtMap.default.injEq] at hl
      exact hl.2
    have hB : ∀ {x b}, FoV x → VK K C kk x b CT → HasV D b (lowTy τs M A) →
        VK K C kv (mget es d x) (mget ws dw b) CT := fun {x b} fx hx hb => by
      refine ek_right hO hTW hD hF hd hR hE hdE hK hDt hDV hkv hokB hm.2 (typed_mget hdt hvs x) (hget fx hx)
        (heq hx hb) ?_ ?_
      · rcases mget_mem ws dw b with e | ⟨a, ha, -⟩
        · rw [e]; exact hdw
        · exact (hws _ ha).2
      · rcases mget_mem ws dw b with e | ⟨a, ha, -⟩
        · rw [e]; exact hn.1
        · exact (hn.2 _ _ ha).2.1
    simp only [VK]
    refine ⟨ek_right hO hTW hD hF hd hR hE hdE hK hDt hDV hkv hokB hm.2 hdt hk.1 hdd hdw hn.1,
      fun a ha _ => ?_, fun a ha => ?_, fun a b hab => ?_⟩
    · obtain ⟨b, hab⟩ := entryKeys_mem ha
      have hr := rep_self (hks a b hab)
      have h1 := ek_vk (τs := τs) (M := M) hDt ⟨E, hdE, hE⟩ hK hkk hr
      exact ⟨_, h1, hB (hfo a ha) h1 (ek_hasV hF hDV hkk hokA hr)⟩
    · obtain ⟨b, hab⟩ := entryKeys_mem ha
      obtain ⟨⟨x, fx, hx⟩, -⟩ := hn.2 a b hab
      exact ⟨x, fx, hx, hB fx hx (hws _ hab).1⟩
    · obtain ⟨⟨x, fx, hx⟩, -, he⟩ := hn.2 a b hab
      exact ⟨_, he ▸ hB fx hx (hws _ hab).1⟩
  | .ADTType _ (_ :: _), _, h, _, _, _, _, _, _, _, _, _, _ | .BagType _, _, h, _, _, _, _, _, _, _, _, _, _
  | .FunctionType _ _, _, h, _, _, _, _, _, _, _, _, _, _ | .PropType, _, h, _, _, _, _, _, _, _, _, _, _
  | .PiType _ _, _, h, _, _, _, _, _, _, _, _, _, _
  | .SigmaType _ _, _, h, _, _, _, _, _, _, _, _, _, _ => by simp [ekOf] at h
/-- `ek_right` of each component. -/
theorem eks_right (hO : O.Sound) (hTW : O.TypingWF P) (hD : DataOk D) (hF : FoData D)
    (hd : ∀ s, ds s = true → ∀ v, O.has_type P (.Env [] []) v (.ADTType s []) = true →
      OfTy (pCs P) (pSs P) (.ADTType s []) v) (hR : DataRight D K C CT O P ds dk M)
    {E : Id → Bool} (hE : FoCtors E K.kinds) (hdE : ∀ s, ds s = true → E s = true)
    (hK : ∀ c d c', K c = some c' → K d = some c' → c = d)
    (hDt : DataHas cd Cd K C CT (pCs P) (pSs P) ds)
    (hDV : ∀ s, ds s = true → ∀ y, Rep (pCs P) (pSs P) (.ADTType s []) y →
      HasV D (lowerT (pCs P) (pSs P) cd K (.ADTType s []) y) (.ADTType (lowData M s) [])) :
    ∀ {As : List Ty} {ks : List LK}, ekOfs τ ds As = some ks → ekTysOk D τ τs M As = true →
      mapsKeysOk τs dk As = true → ∀ {vs vs' ws : List Value},
        List.Forall₂ (fun v T => O.has_type P (.Env [] []) v T = true) vs As → VKs K C ks vs vs' CT →
          vs'.map (trV D) = ws.map (trV D) → List.Forall₂ (HasV D) ws (lowTys τs M As) →
            KeysAtL K C CT ks ws → VKs K C ks vs ws CT
  | [], _, h, _, _, vs, vs', ws, hvs, _, _, hws, _ => by
    cases h
    simp only [lowTys] at hws
    cases hws; cases hvs
    simp only [VKs]
  | A :: As, _, h, hok, hm, vs, vs', ws, hvs, hk, he, hws, hn => by
    simp only [ekOfs] at h
    split at h <;> cases h
    next hk1 hks =>
    simp only [ekTysOk, Bool.and_eq_true] at hok
    simp only [mapsKeysOk, Bool.and_eq_true] at hm
    simp only [lowTys] at hws
    cases hws with
    | cons hw hws =>
    cases hvs with
    | cons hv hvs =>
    cases vs' with
    | nil => simp at he
    | cons v' vs' =>
    simp only [List.map_cons, List.cons.injEq] at he
    simp only [VKs] at hk
    simp only [KeysAtL] at hn
    simp only [VKs]
    exact ⟨ek_right hO hTW hD hF hd hR hE hdE hK hDt hDV hk1 hok.1 hm.1 hv hk.1 he.1 hw hn.1,
      eks_right hO hTW hD hF hd hR hE hdE hK hDt hDV hks hok.2 hm.2 hvs hk.2 he.2 hws hn.2⟩
end

end

end Inox.Joined
