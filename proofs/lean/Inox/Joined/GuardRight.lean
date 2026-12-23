/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.ElemGuard
import Inox.Joined.KeyTypes
import Inox.Joined.KeyUp
import Inox.Joined.LowTyped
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
theorem keyTyOk_up {τs : List (Id × Id)} {dk : Id → List Ty → Bool} :
    ∀ {A : Ty}, keyTyOk τs dk A = true → upTy τs dk A = true
  | .IntegerType, _ | .BooleanType, _ | .BVType _ _, _ | .CharType, _ | .UnitType, _
  | .FPType _ _, _ => rfl
  | .ADTType _ _, h => by simpa only [keyTyOk, upTy] using h
  | .TypeParameter a, h => by simpa only [keyTyOk, upTy] using h
  | .RefinementType _ T _, h => keyTyOk_up (A := T) (by simpa only [keyTyOk] using h)
  | .TupleType Ts, h => by
    simp only [upTy]; exact keyTysOk_up (by simpa only [keyTyOk] using h)
  | .RealType, h | .StringType, h | .RoundingModeType, h | .SetType _, h | .MapType _ _, h
  | .BagType _, h | .FunctionType _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp [keyTyOk] at h
theorem keyTysOk_up {τs : List (Id × Id)} {dk : Id → List Ty → Bool} :
    ∀ {As : List Ty}, keyTysOk τs dk As = true → upTys τs dk As = true
  | [], _ => rfl
  | A :: As, h => by
    simp only [keyTysOk, Bool.and_eq_true] at h
    simp only [upTys, keyTyOk_up h.1, keyTysOk_up h.2, Bool.and_self]
end

/-! ## The values that Inox types -/

section
variable {O : Oracle} {P : Program} {vars : List Binding} {τ τs : List (Id × Id)} {ds : Insts}

/-- The values, smaller than `n`, that Inox gives a type in an environment of `Q` are, for `OfTy`, of the
type that it is there, where this has a kind and those of the datatypes in it are. The environments of
the values of the type arguments are of `Q` too. -/
theorem ek_ofTyE (hO : O.Sound) (hTW : O.TypingWF P) {n : Nat} {Q : Env → Prop}
    (hQ : ∀ tys vs x y u uenv, Q (.Env tys vs) → lookup_type tys x = some (.TypeBinding y u uenv) →
      Q (.Env uenv []))
    (hd : ∀ s args E e, Q E →
      ekOf τ ds (.ADTType s (O.resolve_all (env_types E) args)) = some e → ∀ v, sizeOf v < n →
        O.has_type P E v (.ADTType s args) = true →
          OfTy (pCs P) (pSs P) (.ADTType s (O.resolve_all (env_types E) args)) v) :
    ∀ (m : Nat) (T : Ty) (E : Env) (v : Value), sizeOf (env_types E) + sizeOf T < m → sizeOf v < n →
      Q E → O.has_type P E v T = true → ∀ {k : LK},
        ekOf τ ds (O.resolve (env_types E) T) = some k →
          OfTy (pCs P) (pSs P) (O.resolve (env_types E) T) v
  | 0, _, _, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | m + 1, T, E, v, hm, hs, hE, hv => by
    have hl : ∀ (Ts : List Ty) (vs : List Value), sizeOf (env_types E) + sizeOf Ts < m →
        (∀ v ∈ vs, sizeOf v < n) → List.Forall₂ (fun v t => O.has_type P E v t = true) vs Ts →
        ∀ {ks}, ekOfs τ ds (O.resolve_all (env_types E) Ts) = some ks →
          Inox.Simplified.OfTys (pCs P) (pSs P)
            ((O.resolve_all (env_types E) Ts).map (Param.Param "")) vs := by
      intro Ts vs hT hvs h
      induction h with
      | nil => intro ks _; rw [hO.resolve_all]; exact .nil
      | @cons v T vs Ts hv _ ih =>
        rw [hO.resolve_all]
        intro ks hk
        simp only [ekOfs] at hk
        split at hk <;> cases hk
        next hk hks =>
        simp only [List.cons.sizeOf_spec] at hT
        exact .cons (ek_ofTyE hO hTW hQ hd m T E v (by omega) (hvs _ (.head _)) hE hv hk)
          (ih (by omega) (fun v h => hvs v (.tail _ h)) hks)
    intro k hk
    have hp : tcvTy (pSs P) (tcvSorts (pCs P) (pSs P)) (erase T) = true →
        O.resolve (env_types E) T = T → (∀ E', O.has_type P E v T = O.has_type P E' v T) →
        OfTy (pCs P) (pSs P) (O.resolve (env_types E) T) v := fun h1 h2 h3 => by
      rw [h2]
      exact ofTy_of_typed (vars := []) hO hTW h1 ((h3 _).symm.trans hv)
    cases T with
    | IntegerType | BooleanType | StringType | RealType | CharType | UnitType | RoundingModeType =>
      exact hp (by simp [erase, tcvTy]) (by rw [hO.resolve]) (fun E' => by
        rw [hO.has_type P E _ _ (by wf_leaf), hO.has_type P E' _ _ (by wf_leaf)])
    | BVType s w =>
      rw [hO.resolve] at hk
      simp only [ekOf] at hk
      split at hk
      · next h => exact hp (by simpa [erase, tcvTy] using h) (by rw [hO.resolve]) (fun E' => by
        rw [hO.has_type P E _ _ (by wf_leaf), hO.has_type P E' _ _ (by wf_leaf)])
      · cases hk
    | FPType e s =>
      rw [hO.resolve] at hk
      simp only [ekOf] at hk
      split at hk
      · next h => exact hp (by simpa [erase, tcvTy] using h) (by rw [hO.resolve]) (fun E' => by
        rw [hO.has_type P E _ _ (by wf_leaf), hO.has_type P E' _ _ (by wf_leaf)])
      · cases hk
    | TypeParameter a =>
      rw [hO.resolve] at hk ⊢
      (rw [(hTW.so hO).has_type] at hv <;> try twf)
      dsimp only at hk hv ⊢
      split at hk
      · next b u uenv hl =>
        have := lookup_type_size2 hl
        simp only [hl] at hv ⊢
        exact ek_ofTyE hO hTW hQ hd m u (.Env uenv []) v (by
          have : sizeOf (Ty.TypeParameter a) = 1 + sizeOf a := rfl
          show sizeOf uenv + sizeOf u < m
          omega) hs (hQ _ _ _ _ _ _ hE hl) hv hk
      · next hl =>
        simp only [hl] at hv ⊢
        cases v <;> simp at hv
        subst hv
        exact .tparam _ _
    | RefinementType y U p =>
      rw [hO.resolve] at hk ⊢
      exact .refine (ek_ofTyE hO hTW hQ hd m U E v (by
        simp only [Ty.RefinementType.sizeOf_spec] at hm; omega) hs hE ((has_type_ref hO hTW).mp hv).1 hk)
    | ADTType s args =>
      rw [hO.resolve] at hk ⊢
      exact hd s args E k hE hk v hs hv
    | TupleType Ts =>
      rw [hO.resolve] at hk ⊢
      obtain ⟨ks, hks, -⟩ := Option.map_eq_some_iff.mp hk
      obtain ⟨vs, rfl, hvs⟩ := (has_type_tuple hO hTW).mp hv
      refine .tuple (hl Ts vs (by simp only [Ty.TupleType.sizeOf_spec] at hm; omega) (fun x hx => ?_) hvs hks)
      have := List.sizeOf_lt_of_mem hx
      simp only [Value.TupleV.sizeOf_spec] at hs
      omega
    | SetType A =>
      rw [hO.resolve] at hk ⊢
      obtain ⟨k', hk', -⟩ := Option.map_eq_some_iff.mp hk
      obtain ⟨b, xs, rfl, hb, hx, f, hdi⟩ := (has_type_set hO hTW).mp hv
      refine .set (fun x hx' => ek_ofTyE hO hTW hQ hd m A E x (by
        simp only [Ty.SetType.sizeOf_spec] at hm; omega) ?_ hE (hx x hx') hk') hb
        fun hp => nodup_of_distinct_values hO hdi hp
      have := List.sizeOf_lt_of_mem hx'
      simp only [Value.SetV.sizeOf_spec] at hs
      omega
    | MapType A B =>
      rw [hO.resolve] at hk ⊢
      simp only [ekOf] at hk
      split at hk
      case h_2 => cases hk
      case h_1 hkk hkv =>
      obtain ⟨a, b, xs, d, rfl, ha, hb, hdt, hx, f, hdi⟩ := (has_type_map hO hTW).mp hv
      simp only [Ty.MapType.sizeOf_spec] at hm
      simp only [Value.MapV.sizeOf_spec] at hs
      have hsz := fun a b (h : MapEntry.MapEntry a b ∈ xs) => sizeOf_entries h
      simp only [entKey, entVal] at hsz
      exact .map (fun k w he => ek_ofTyE hO hTW hQ hd m A E k (by omega) (by have := hsz k w he; omega) hE
          (hx k w he).1 hkk)
        (fun k w he => ek_ofTyE hO hTW hQ hd m B E w (by omega) (by have := hsz k w he; omega) hE
          (hx k w he).2 hkv)
        (ek_ofTyE hO hTW hQ hd m B E d (by omega) (by omega) hE hdt hkv) ha hb
        fun hp => nodup_of_distinct_values hO hdi hp
    | _ => rw [hO.resolve] at hk; simp [ekOf] at hk

/-- The values that Inox gives a type that has a kind are of it for `OfTy`, where those of the
datatypes in it are. -/
theorem ek_ofTy (hO : O.Sound) (hTW : O.TypingWF P)
    (hd : ∀ s Us e, ekOf τ ds (.ADTType s Us) = some e → ∀ v,
      O.has_type P (.Env [] vars) v (.ADTType s Us) = true → OfTy (pCs P) (pSs P) (.ADTType s Us) v)
    {A : Ty} {k : LK} (h : ekOf τ ds A = some k) {v : Value}
    (hv : O.has_type P (.Env [] vars) v A = true) : OfTy (pCs P) (pSs P) A v := by
  have := ek_ofTyE (n := sizeOf v + 1) (Q := fun E => E = .Env [] vars) hO hTW
    (fun tys vs x y u uenv hE hl => by cases hE; simp [lookup_type] at hl)
    (fun s args E e hE he v _ hv => by
      subst hE
      simp only [env_types, resolve_all_empty hO] at he ⊢
      exact hd s args e he v hv) _ A (.Env [] vars) v (Nat.lt_succ_self _) (Nat.lt_succ_self _) rfl hv
    (k := k) (by simpa only [env_types, resolve_empty hO] using h)
  simpa only [env_types, resolve_empty hO] using this

end

theorem ekOfs_length {τ : List (Id × Id)} {ds : Insts} :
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

/-- A construction that has the SMT value of one of a constructor of `D` is of that constructor, and
their fields have the same SMT values. -/
theorem trV_adt_ctor {D : List Data} (hD : DataOk D) {c c' : Id} {tps tps' : List Ty}
    {xs ys : List Value} {r : Data × Nat × List (Id × Ty)} (hc' : findCtor D c' = some r)
    (h : trV D (.ADTV c tps xs) = trV D (.ADTV c' tps' ys)) :
    c = c' ∧ (xs.length = ys.length → xs.map (trV D) = ys.map (trV D)) := by
  obtain ⟨d', i', fs'⟩ := r
  cases hc : findCtor D c with
  | none =>
    simp only [trV, hc, hc', trVs_eq] at h
    have hh := congrArg Smtm.__smtx_apply_head_value h
    rw [head_applyVs] at hh
    simp [Smtm.__smtx_apply_head_value] at hh
  | some r =>
    obtain ⟨d, i, fs⟩ := r
    simp only [trV, hc, hc', trVs_eq] at h
    have hh := congrArg Smtm.__smtx_apply_head_value h
    rw [head_applyVs, head_applyVs] at hh
    simp only [Smtm.__smtx_apply_head_value, Smtm.SmtValue.DtCons.injEq] at hh
    obtain ⟨hn, _, rfl⟩ := hh
    have hdd := data_eq_of_name hD.nodup (findCtor_spec hc).1 (findCtor_spec hc').1 (nm_inj hn)
    subst hdd
    have h1 := (findCtor_spec hc).2
    rw [(findCtor_spec hc').2] at h1
    cases h1
    exact ⟨rfl, fun hl => (applyVs_inj _ _ _ _ (by simpa using hl) h).2⟩

/-- What the keys of the datatypes of `ds` and `dk` are lowered to, smaller than `n`, are told apart
by their SMT values from the values of their sorts. -/
def DataKey (D : List Data) (K : CMap) (C : Codes) (CT : DCodes) (τ : List (Id × Id)) (ds : Insts)
    (dk : Id → List Ty → Bool) (M : List (Ty × Id)) (n : Nat) : Prop :=
  ∀ s Us e, ekOf τ ds (.ADTType s Us) = some e → dk s Us = true → ∀ x b, sizeOf b < n →
    VK K C e x b CT → Tagless b ∧ ∀ a, HasV D a (.ADTType (lowData M s Us) []) →
      trV D b = trV D a → canonD b = canonD a

/-- The values, smaller than `n`, of the datatypes that those of `ds` and `md` are lowered to, are what
a value `v` is lowered to where they have the SMT value of what `v` is lowered to. -/
def DataRight (D : List Data) (K : CMap) (C : Codes) (CT : DCodes) (O : Oracle) (P : Program)
    (cs : List Constructor) (ss : List ADTSort) (τ : List (Id × Id)) (ds : Insts)
    (md : Id → List Ty → Bool) (M : List (Ty × Id)) (n : Nat) : Prop :=
  ∀ s Us e, ekOf τ ds (.ADTType s Us) = some e → md s Us = true → ∀ v v' w E, sizeOf w < n →
    OfTy cs ss (.ADTType s Us) v → VK K C e v v' CT → trV D v' = trV D w →
      HasV D w (.ADTType (lowData M s Us) []) →
        O.has_type P E w (.ADTType (lowData M s Us) []) = true → VK K C e v w CT

section
variable {D : List Data} {K : CMap} {C : Codes} {CT : DCodes} {O : Oracle}
  {P PW : Program} {τ τs : List (Id × Id)} {ds : Insts} {dk md : Id → List Ty → Bool}
  {M : List (Ty × Id)} {Cd : Id → Value → Prop} {cd : Ty → Value → Int} {n : Nat}
  {cs : List Constructor} {ss : List ADTSort}

mutual
/-- What a key is lowered to has no sets and maps in it, and is told apart by its SMT value from the
values of its sort. -/
theorem key_right (hD : DataOk D) (hF : FoData D) (hR : DataKey D K C CT τ ds dk M n) :
    ∀ {A : Ty} {k : LK}, ekOf τ ds A = some k → ekTyOk D τ τs M A = true →
      keyTyOk τs dk A = true → ∀ {x b : Value}, sizeOf b < n → VK K C k x b CT → Tagless b ∧
        ∀ a, HasV D a (lowTy τs M A) → trV D b = trV D a → canonD b = canonD a
  | .IntegerType, _, h, _, _, x, b, _, hx => by
    cases h
    obtain ⟨⟨i, rfl⟩, rfl⟩ := hx
    refine ⟨.prim rfl, fun a ha he => ?_⟩
    obtain ⟨j, rfl⟩ := hasV_int ha
    simp only [trV, Smtm.SmtValue.Numeral.injEq] at he; rw [he]
  | .BooleanType, _, h, _, _, x, b, _, hx => by
    cases h
    obtain ⟨⟨i, rfl⟩, rfl⟩ := hx
    refine ⟨.prim rfl, fun a ha he => ?_⟩
    obtain ⟨j, rfl⟩ := hasV_bool ha
    simp only [trV, Smtm.SmtValue.Boolean.injEq] at he; rw [he]
  | .CharType, _, h, _, _, x, b, _, hx => by
    cases h
    obtain ⟨c, rfl, rfl⟩ := hx
    refine ⟨.prim rfl, fun a ha he => ?_⟩
    obtain ⟨j, rfl, -⟩ := hasV_bv ha
    simp only [trV, Smtm.SmtValue.Binary.injEq] at he; rw [he.2]
  | .UnitType, _, h, _, _, x, b, _, hx => by
    cases h
    obtain ⟨rfl, rfl⟩ := hx
    refine ⟨.tuple (by simp), fun a ha he => ?_⟩
    obtain ⟨vs, rfl, hv⟩ := hasV_tuple ha
    cases hv; rfl
  | .BVType s n, _, h, _, _, x, b, _, hx => by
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
  | .FPType e s, _, h, _, _, x, b, _, hx => by
    simp only [ekOf] at h
    split at h <;> cases h
    obtain ⟨y, rfl, rfl⟩ := hx
    refine ⟨.prim rfl, fun a ha he => ?_⟩
    obtain ⟨j, rfl, -⟩ := hasV_bv ha
    simp only [trV, Smtm.SmtValue.Binary.injEq] at he; rw [he.2]
  | .TypeParameter p, _, h, hok, _, x, b, _, hx => by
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
  | .ADTType s Us, _, h, _, hk, x, b, hs, hx => by
    simpa only [lowTy] using hR s Us _ h (by simpa only [keyTyOk] using hk) x b hs hx
  | .RefinementType _ T _, _, h, hok, hk, x, b, hs, hx =>
    key_right hD hF hR (A := T) h hok (by simpa only [keyTyOk] using hk) hs hx
  | .TupleType Ts, _, h, hok, hk, x, b, hs, hx => by
    obtain ⟨ks, hks, rfl⟩ := Option.map_eq_some_iff.mp h
    have hfr := ek_frag hF hok
    simp only [ekTyOk, Bool.and_eq_true] at hok
    simp only [lowTy] at hfr ⊢
    cases x <;> cases b <;> simp only [VK] at hx
    rename_i xs bs
    obtain ⟨h1, h2⟩ := keys_right hD hF hR hks hok.1 (by simpa only [keyTyOk] using hk) (fun y hy => by
      have := List.sizeOf_lt_of_mem hy
      simp only [Value.TupleV.sizeOf_spec] at hs
      omega) hx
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
  | .RealType, _, _, _, h, _, _, _, _ | .StringType, _, _, _, h, _, _, _, _
  | .RoundingModeType, _, _, _, h, _, _, _, _ | .SetType _, _, _, _, h, _, _, _, _
  | .MapType _ _, _, _, _, h, _, _, _, _ | .BagType _, _, _, _, h, _, _, _, _
  | .FunctionType _ _, _, _, _, h, _, _, _, _ | .PropType, _, _, _, h, _, _, _, _
  | .PiType _ _, _, _, _, h, _, _, _, _ | .SigmaType _ _, _, _, _, h, _, _, _, _ => by
    simp [keyTyOk] at h
/-- `key_right` of each component. -/
theorem keys_right (hD : DataOk D) (hF : FoData D) (hR : DataKey D K C CT τ ds dk M n) :
    ∀ {As : List Ty} {ks : List LK}, ekOfs τ ds As = some ks → ekTysOk D τ τs M As = true →
      keyTysOk τs dk As = true → ∀ {xs bs : List Value}, (∀ b ∈ bs, sizeOf b < n) → VKs K C ks xs bs CT →
        (∀ b ∈ bs, Tagless b) ∧ ∀ as, List.Forall₂ (HasV D) as (lowTys τs M As) →
          bs.map (trV D) = as.map (trV D) → canonDs bs = canonDs as
  | [], _, h, _, _, xs, bs, _, hx => by
    cases h
    cases xs <;> cases bs <;> simp only [VKs] at hx
    refine ⟨by simp, fun as has _ => ?_⟩
    simp only [lowTys] at has
    cases has; rfl
  | A :: As, _, h, hok, hk, xs, bs, hs, hx => by
    simp only [ekOfs] at h
    split at h <;> cases h
    next hk1 hks =>
    simp only [ekTysOk, Bool.and_eq_true] at hok
    simp only [keyTysOk, Bool.and_eq_true] at hk
    cases xs <;> cases bs <;> simp only [VKs] at hx
    obtain ⟨h1, h2⟩ := key_right hD hF hR hk1 hok.1 hk.1 (hs _ (.head _)) hx.1
    obtain ⟨h3, h4⟩ := keys_right hD hF hR hks hok.2 hk.2 (fun b h => hs b (.tail _ h)) hx.2
    refine ⟨List.forall_mem_cons.mpr ⟨h1, h3⟩, fun as has he => ?_⟩
    simp only [lowTys] at has
    cases has with
    | cons ha has =>
    simp only [List.map_cons, List.cons.injEq] at he
    simp only [canonDs, h2 _ ha he.1, h4 _ has he.2]
end

/-- The values of the types that have a kind are first-order, and lowered to values of the types that
`lowTy` gives. -/
def ElLow (D : List Data) (K : CMap) (C : Codes) (CT : DCodes) (cs : List Constructor)
    (ss : List ADTSort) (τ τs : List (Id × Id)) (ds : Insts) (M : List (Ty × Id)) : Prop :=
  ∀ A k, ekOf τ ds A = some k → ekTyOk D τ τs M A = true → ∀ x, OfTy cs ss A x →
    FoV x ∧ ∃ b, VK K C k x b CT ∧ HasV D b (lowTy τs M A)

/-- `ElLow` of the datatypes of `DataHas`, by `lowC`. -/
theorem elLow_of (hF : FoData D) (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hE : DataFo τ ds K.kinds) (hDt : DataHas cd Cd K C CT cs ss τ τs M ds)
    (hDV : DataHasV cd K cs ss D τ τs M ds) : ElLow D K C CT cs ss τ τs ds M :=
  fun _ _ hk hok _ hx => ⟨ek_foV hDt hE hk (rep_self hx), _, ek_vk hDt hE hK hk (rep_self hx),
    ek_hasV hF hDV hk hok (rep_self hx)⟩

/-- The values that a map finds are of the type of its values. -/
theorem ofTy_mget {B : Ty} {es : List MapEntry} {d : Value} (hd : OfTy cs ss B d)
    (h : ∀ a b, MapEntry.MapEntry a b ∈ es → OfTy cs ss B b) (a : Value) :
    OfTy cs ss B (mget es d a) := by
  rcases mget_mem es d a with e | ⟨b, hb, -⟩
  · rw [e]; exact hd
  · exact h _ _ hb

mutual
/-- **A value `w` of the sort of a type `A` that has the SMT value of what a value `v` of `A` is
lowered to is what `v` is lowered to.** -/
theorem ek_right (hO : O.Sound) (hTW : O.TypingWF PW) (hD : DataOk D) (hF : FoData D)
    (hR : DataRight D K C CT O P cs ss τ ds md M n) (hk0 : ∀ n, DataKey D K C CT τ ds dk M n)
    (hU : DataUp O P K C CT τ τs ds dk M n) {E : Id → Bool} (hE : ElCtors E K.kinds)
    (hdE : ∀ s Us e, ekOf τ ds (.ADTType s Us) = some e → elK E e = true)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hne : ∀ c, sort_equality P c = none)
    (hL : ElLow D K C CT cs ss τ τs ds M) :
    ∀ {A : Ty} {k : LK}, ekOf τ ds A = some k → ekTyOk D τ τs M A = true →
      mapKeysOk τs dk md A = true → ∀ {v v' w : Value} {env : Env}, sizeOf w < n →
        OfTy cs ss A v → VK K C k v v' CT → trV D v' = trV D w → HasV D w (lowTy τs M A) →
          O.has_type P env w (lowTy τs M A) = true → VK K C k v w CT
  | .IntegerType, _, h, hok, _, v, v', w, env, hsz, _, hk, ht, hw, _ => by
    rw [canonD_atom (b := v') (by
      cases h; exact .inl (by rw [hk.2]; obtain ⟨⟨_, rfl⟩, -⟩ := hk; rfl)) ((key_right (τs := τs) hD hF (hk0 _) h hok rfl (Nat.lt_succ_self _) hk).2 w hw ht)]
    exact hk
  | .BooleanType, _, h, hok, _, v, v', w, env, hsz, _, hk, ht, hw, _ => by
    rw [canonD_atom (b := v') (by
      cases h; exact .inl (by rw [hk.2]; obtain ⟨⟨_, rfl⟩, -⟩ := hk; rfl)) ((key_right (τs := τs) hD hF (hk0 _) h hok rfl (Nat.lt_succ_self _) hk).2 w hw ht)]
    exact hk
  | .CharType, _, h, hok, _, v, v', w, env, hsz, _, hk, ht, hw, _ => by
    rw [canonD_atom (b := v') (by
      cases h; obtain ⟨_, -, rfl⟩ := hk; exact .inl rfl) ((key_right (τs := τs) hD hF (hk0 _) h hok rfl (Nat.lt_succ_self _) hk).2 w hw ht)]
    exact hk
  | .UnitType, _, h, hok, _, v, v', w, env, hsz, _, hk, ht, hw, _ => by
    rw [canonD_atom (b := v') (by
      cases h; exact .inr hk.2) ((key_right (τs := τs) hD hF (hk0 _) h hok rfl (Nat.lt_succ_self _) hk).2 w hw ht)]
    exact hk
  | .BVType s _, _, h, hok, _, v, v', w, env, hsz, _, hk, ht, hw, _ => by
    rw [canonD_atom (b := v') (by
      simp only [ekOf] at h
      split at h <;> cases h
      cases s
      · obtain ⟨⟨_, rfl⟩, rfl⟩ := hk; exact .inl rfl
      · obtain ⟨_, -, rfl⟩ := hk; exact .inl rfl) ((key_right (τs := τs) hD hF (hk0 _) h hok rfl (Nat.lt_succ_self _) hk).2 w hw ht)]
    exact hk
  | .FPType _ _, _, h, hok, _, v, v', w, env, hsz, _, hk, ht, hw, _ => by
    rw [canonD_atom (b := v') (by
      simp only [ekOf] at h
      split at h <;> cases h
      obtain ⟨_, -, rfl⟩ := hk; exact .inl rfl) ((key_right (τs := τs) hD hF (hk0 _) h hok
        rfl (Nat.lt_succ_self _) hk).2 w hw ht)]
    exact hk
  | .RealType, _, h, _, _, v, v', w, env, _, hv, hk, ht, hw, _ => by
    cases h
    obtain ⟨hv0, rfl⟩ := hk
    have hvV : HasV D v' .RealType := by
      cases hv with
      | real h => obtain ⟨q, rfl, rfl⟩ := h; simp [HasV, rat_canon]
    have he := (trV_canonD_eq hD (T := .RealType) ⟨trivial, .inl trivial⟩ hvV hw).mp ht
    obtain rfl := canonD_prim_eq (by obtain ⟨_, _, rfl⟩ := hv0; rfl) he
    exact ⟨hv0, rfl⟩
  | .StringType, _, h, _, _, v, v', w, env, _, hv, hk, ht, hw, _ => by
    cases h
    obtain ⟨hv0, rfl⟩ := hk
    have hvV : HasV D v' .StringType := by
      cases hv with
      | str h => simpa only [HasV] using h
    have he := (trV_canonD_eq hD (T := .StringType) ⟨trivial, .inl trivial⟩ hvV hw).mp ht
    obtain rfl := canonD_prim_eq (by obtain ⟨_, rfl⟩ := hv0; rfl) he
    exact ⟨hv0, rfl⟩
  | .RoundingModeType, _, h, _, _, v, v', w, env, _, hv, hk, ht, hw, _ => by
    cases h
    obtain ⟨m, rfl, rfl⟩ := hk
    obtain ⟨j, rfl, -⟩ := hasV_bv hw
    simp only [trV, Smtm.SmtValue.Binary.injEq] at ht
    exact ⟨m, rfl, by rw [ht.2]⟩
  | .TypeParameter p, _, h, hok, _, v, v', w, env, hsz, _, hk, ht, hw, _ => by
    have := (key_right (τs := τs) (dk := dk) hD hF (hk0 _) (A := .TypeParameter p) h hok (by
      simp only [ekTyOk] at hok
      split at hok
      · next hs => simp [keyTyOk, hs]
      · cases hok) (Nat.lt_succ_self _) hk).2 w hw ht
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
  | .ADTType s Us, _, h, _, hm, v, v', w, env, hsz, hv, hk, ht, hw, hn => by
    simp only [lowTy] at hw hn
    exact hR s Us _ h (by simpa only [mapKeysOk] using hm) v v' w env hsz hv hk ht hw hn
  | .RefinementType _ T _, _, h, hok, hm, v, v', w, env, hsz, hv, hk, ht, hw, hn => by
    cases hv with
    | refine hv =>
      exact ek_right hO hTW hD hF hR hk0 hU hE hdE hK hne hL (A := T) h hok
        (by simpa only [mapKeysOk] using hm) hsz hv hk ht hw (by simpa only [lowTy] using hn)
  | .TupleType Ts, _, h, hok, hm, v, v', w, env, hsz, hv, hk, ht, hw, hn => by
    obtain ⟨ks, hks, rfl⟩ := Option.map_eq_some_iff.mp h
    have hfr := ek_frag hF hok
    simp only [ekTyOk, Bool.and_eq_true] at hok
    simp only [lowTy] at hfr hw hn
    obtain ⟨vs, rfl, hvs⟩ := ofTy_tuple hv
    obtain ⟨ws, rfl, hws⟩ := hasV_tuple hw
    obtain ⟨_, hwe, hnt⟩ := (has_type_tuple hO hTW).mp hn
    cases hwe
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
    simp only [VK]
    refine eks_right hO hTW hD hF hR hk0 hU hE hdE hK hne hL hks hok.1
      (by simpa only [mapKeysOk] using hm) (fun x hx => ?_) hvs hk he hws
      (hnt.imp fun _ _ h => ⟨env, h⟩)
    have := List.sizeOf_lt_of_mem hx
    simp only [Value.TupleV.sizeOf_spec] at hsz
    omega
  | .SetType A, _, h, hok, hm, v, v', w, env, hsz, hv, hk, ht, hw, hn => by
    obtain ⟨k, hkk, rfl⟩ := Option.map_eq_some_iff.mp h
    have hok : ekTyOk D τ τs M A = true := hok
    simp only [lowTy] at hw hn
    obtain ⟨_, xs, rfl, hxs⟩ := ofTy_set hv
    obtain ⟨B, ws, rfl, hB, hFA, hws⟩ := hasV_set hw
    obtain ⟨_, _, hwe, -, hnt, -⟩ := (has_type_set hO hTW).mp hn
    cases hwe
    have hsw : ∀ z ∈ ws, sizeOf z < n := fun z hz => by
      have := List.sizeOf_lt_of_mem hz
      simp only [Value.SetV.sizeOf_spec] at hsz
      omega
    cases v' <;> simp only [VK] at hk
    rename_i b' ys
    have hm : mapKeysOk τs dk md A = true := by simpa only [mapKeysOk] using hm
    have hmem : ∀ s, s ∈ ys.map (trV D) ↔ s ∈ ws.map (trV D) := fun s => by
      simp only [trV, Smtm.SmtValue.Set.injEq] at ht
      have h1 := mem_setOf_any (trT D (erase B)) s (trVl D ws)
      rw [← ht, mem_setOf_any, trVl_eq, trVl_eq] at h1
      exact Smtm.SmtValue.Boolean.inj h1 |> decide_eq_decide.mp
    simp only [VK]
    refine ⟨fun x hx => ?_, fun z hz => ?_⟩
    · obtain ⟨y, hy, hr⟩ := hk.1 x hx
      obtain ⟨z, hz, he⟩ := List.mem_map.mp ((hmem _).mp (List.mem_map_of_mem hy))
      exact ⟨z, hz, ek_right hO hTW hD hF hR hk0 hU hE hdE hK hne hL hkk hok hm (hsw z hz)
        (hxs x hx) hr he.symm (hws z hz) (hnt z hz)⟩
    · obtain ⟨y, hy, he⟩ := List.mem_map.mp ((hmem _).mpr (List.mem_map_of_mem hz))
      obtain ⟨x, hx, hr⟩ := hk.2 y hy
      exact ⟨x, hx, ek_right hO hTW hD hF hR hk0 hU hE hdE hK hne hL hkk hok hm (hsw z hz)
        (hxs x hx) hr he (hws z hz) (hnt z hz)⟩
  | .MapType A B, _, h, hok, hm, v, v', w, env, hsz, hv, hk, ht, hw, hn => by
    simp only [ekOf] at h
    split at h
    case h_2 => cases h
    case h_1 kk kv hkk hkv =>
    cases h
    simp only [mapKeysOk, Bool.and_eq_true] at hm
    simp only [ekTyOk, Bool.and_eq_true] at hok
    have hokA : ekTyOk D τ τs M A = true := by exact hok.1.1
    have hokB : ekTyOk D τ τs M B = true := by exact hok.1.2
    simp only [lowTy] at hw hn
    obtain ⟨_, _, es, d, rfl, hdt, hes⟩ := ofTy_entries hv
    have hks := fun a b he => (hes a b he).1
    have hvs := fun a b hm => (hes a b hm).2
    obtain ⟨A', B', ws, dw, rfl, hA', hB', hFA, hFB, hKI, hdw, hws⟩ := hasV_map hw
    cases v' <;> simp only [VK] at hk
    rename_i A2 B2 es' d'
    have hn2 := entries_ek hO hTW hU hK hE hdE hne hkk (keyTyOk_up hm.1) (Nat.le_of_lt hsz) hn
    obtain ⟨_, _, _, _, hwe, -, -, hnd, hnt, -⟩ := (has_type_map hO hTW).mp hn
    cases hwe
    have hsw : sizeOf dw < n ∧ ∀ a b, MapEntry.MapEntry a b ∈ ws → sizeOf b < n := by
      simp only [Value.MapV.sizeOf_spec] at hsz
      refine ⟨by omega, fun a b h => ?_⟩
      have := sizeOf_entries h
      simp only [entVal] at this
      omega
    have hkey := fun {x b} => key_right (τs := τs) hD hF (hk0 _) hkk hokA hm.1 (x := x) (b := b)
      (Nat.lt_succ_self _)
    have hdF := fun s Us e h => elK_foK (hdE s Us e h)
    have hkD : KeepsD fun a b => VK K C kk a b CT := vk_keepsD hK hE.fo (ekOf_foK hdF hkk)
    have hfo : ∀ a ∈ entryKeys es, FoV a := fun a ha => by
      obtain ⟨b, hm⟩ := entryKeys_mem ha
      exact (hL _ _ hkk hokA a (hks a b hm)).1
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
      refine ek_right hO hTW hD hF hR hk0 hU hE hdE hK hne hL hkv hokB hm.2 (env := env) ?_
        (ofTy_mget hdt hvs x) (hget fx hx) (heq hx hb) ?_ ?_
      · rcases mget_mem ws dw b with e | ⟨a, ha, -⟩
        · rw [e]; exact hsw.1
        · exact hsw.2 _ _ ha
      · rcases mget_mem ws dw b with e | ⟨a, ha, -⟩
        · rw [e]; exact hdw
        · exact (hws _ ha).2
      · rcases mget_mem ws dw b with e | ⟨a, ha, -⟩
        · rw [e]; exact hnd
        · exact (hnt _ _ ha).2
    simp only [VK]
    refine ⟨ek_right hO hTW hD hF hR hk0 hU hE hdE hK hne hL hkv hokB hm.2 hsw.1 hdt hk.1 hdd hdw hnd,
      fun a ha _ => ?_, fun a ha => ?_, fun a b hab => ?_⟩
    · obtain ⟨b, hab⟩ := entryKeys_mem ha
      obtain ⟨_, _, h1, h2⟩ := hL _ _ hkk hokA a (hks a b hab)
      exact ⟨_, h1, hB (hfo a ha) h1 h2⟩
    · obtain ⟨b, hab⟩ := entryKeys_mem ha
      obtain ⟨⟨x, fx, hx⟩, -⟩ := hn2 a b hab
      exact ⟨x, fx, hx, hB fx hx (hws _ hab).1⟩
    · obtain ⟨⟨x, fx, hx⟩, he⟩ := hn2 a b hab
      exact ⟨_, he ▸ hB fx hx (hws _ hab).1⟩
  | .BagType _, _, h, _, _, _, _, _, _, _, _, _, _, _, _
  | .FunctionType _ _, _, h, _, _, _, _, _, _, _, _, _, _, _, _
  | .PropType, _, h, _, _, _, _, _, _, _, _, _, _, _, _
  | .PiType _ _, _, h, _, _, _, _, _, _, _, _, _, _, _, _
  | .SigmaType _ _, _, h, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [ekOf] at h
/-- `ek_right` of each component. -/
theorem eks_right (hO : O.Sound) (hTW : O.TypingWF PW) (hD : DataOk D) (hF : FoData D)
    (hR : DataRight D K C CT O P cs ss τ ds md M n) (hk0 : ∀ n, DataKey D K C CT τ ds dk M n)
    (hU : DataUp O P K C CT τ τs ds dk M n) {E : Id → Bool} (hE : ElCtors E K.kinds)
    (hdE : ∀ s Us e, ekOf τ ds (.ADTType s Us) = some e → elK E e = true)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hne : ∀ c, sort_equality P c = none)
    (hL : ElLow D K C CT cs ss τ τs ds M) :
    ∀ {As : List Ty} {ks : List LK}, ekOfs τ ds As = some ks → ekTysOk D τ τs M As = true →
      mapsKeysOk τs dk md As = true → ∀ {vs vs' ws : List Value}, (∀ w ∈ ws, sizeOf w < n) →
        List.Forall₂ (OfTy cs ss) As vs → VKs K C ks vs vs' CT →
          vs'.map (trV D) = ws.map (trV D) → List.Forall₂ (HasV D) ws (lowTys τs M As) →
            List.Forall₂ (fun w T => ∃ env, O.has_type P env w T = true) ws (lowTys τs M As) →
              VKs K C ks vs ws CT
  | [], _, h, _, _, vs, vs', ws, _, hvs, _, _, hws, _ => by
    cases h
    simp only [lowTys] at hws
    cases hws; cases hvs
    simp only [VKs]
  | A :: As, _, h, hok, hm, vs, vs', ws, hsz, hvs, hk, he, hws, hn => by
    simp only [ekOfs] at h
    split at h <;> cases h
    next hk1 hks =>
    simp only [ekTysOk, Bool.and_eq_true] at hok
    simp only [mapsKeysOk, Bool.and_eq_true] at hm
    simp only [lowTys] at hws hn
    cases hws with
    | cons hw hws =>
    cases hn with
    | cons hn hns =>
    obtain ⟨env, hn⟩ := hn
    cases hvs with
    | cons hv hvs =>
    cases vs' with
    | nil => simp at he
    | cons v' vs' =>
    simp only [List.map_cons, List.cons.injEq] at he
    simp only [VKs] at hk
    simp only [VKs]
    exact ⟨ek_right hO hTW hD hF hR hk0 hU hE hdE hK hne hL hk1 hok.1 hm.1 (hsz _ (.head _)) hv hk.1
        he.1 hw hn,
      eks_right hO hTW hD hF hR hk0 hU hE hdE hK hne hL hks hok.2 hm.2 (fun w h => hsz w (.tail _ h))
        hvs hk.2 he.2 hws hns⟩
end

end

end Inox.Joined
