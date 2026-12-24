/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ClassSet
public import Inox.Joined.FnFields
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Values made of function values that are the same as themselves

A value of a type of `perTy` is related with itself by results as soon as the function values inside
of it are: values without function values (`perS_foV`), and values of a kind that lowers them along
their type (`kA_per`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes Inox.Lowered Inox.Encoded
open Inox.Simplified (OfTy)

variable [ByResults] {O : Oracle} {P : Program}

/-- Values related with themselves position by position. -/
theorem perL_self : ∀ {Ts : List Ty} {xs : List Value}, TCVL O P Ts xs →
    (∀ x ∈ xs, ∀ T ∈ Ts, TCV O P T x → PerS O P T x x) → PerL (fnSpec O P) Ts xs xs
  | _, _, .nil, _ => by simp only [PerL]
  | _, _, .cons h hr, hs => by
    simp only [PerL]
    exact ⟨hs _ (.head _) _ (.head _) h,
      perL_self hr fun x hx T hT => hs x (.tail _ hx) T (.tail _ hT)⟩

/-- A map of a type of `perTy` is related with itself where its values are. -/
theorem perS_map {K V k t : Ty} {es : List MapEntry} {d : Value}
    (hp : perTy P (.MapType K V) = true) (h : TCV O P (.MapType K V) (.MapV k t es d))
    (hd : PerS O P V d d) (he : ∀ a b, MapEntry.MapEntry a b ∈ es → PerS O P V b b) :
    PerS O P (.MapType K V) (.MapV k t es d) (.MapV k t es d) := by
  cases hf : foTy (pSs P) (foSorts (pCs P) (pSs P)) (.MapType K V)
  swap
  · exact perT_self_fo hf h
  obtain ⟨_, _, _, _, e, hes, -, hk, ht⟩ := tcv_map h
  cases e
  have hK := (perTy_rk_map hp hf).1
  have key : ∀ l : List MapEntry, (∀ e ∈ l, e ∈ es) → RelM P (PerT (fnSpec O P)) K V l l := by
    intro l
    induction l with
    | nil => intro _; trivial
    | cons e l ih =>
      intro hm
      obtain ⟨a, b⟩ := e
      have hab := hm _ (.head _)
      have hv := tcv_valTy (hes a b hab).1
      exact ⟨⟨hK, hv, hv, rfl⟩, he a b hab, ih fun e h => hm e (.tail _ h)⟩
  exact perT_map_intro hf ⟨h, h⟩ hp hd ⟨⟨hk, hk⟩, ht, ht⟩ fun κ =>
    .inl (key _ fun e h => (List.mem_filter.mp h).1)

/-- Values without function values are related with themselves at the types of `perTy`. -/
theorem perS_foV : ∀ (n : Nat) (x : Value) (T : Ty), sizeOf x < n → FoV x → perTy P T = true →
    TCV O P T x → PerS O P T x x
  | 0, _, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, x, T, hn, hx, hp, h => by
    cases hf : foTy (pSs P) (foSorts (pCs P) (pSs P)) T
    swap
    · exact perT_self_fo hf h
    cases T with
    | FunctionType Ts U =>
      have hv := tcv_valTy h
      cases hx with
      | prim hx => cases x <;> simp [valTy, baseV] at hv; simp [IsPrim] at hx
      | _ => simp [valTy, baseV] at hv
    | TupleType Ts =>
      obtain ⟨vs, rfl, hvs⟩ := tcv_tuple h
      cases hx with
      | prim hx => simp [IsPrim] at hx
      | tuple hx =>
      simp only [perTy, perTys_iff] at hp
      refine perT_tuple.2 ⟨vs, vs, rfl, rfl, perL_self hvs fun y hy T hT ht =>
        perS_foV n y T ?_ (hx y hy) (hp T hT) ht⟩
      have := List.sizeOf_lt_of_mem hy
      simp only [Value.TupleV.sizeOf_spec] at hn
      omega
    | ADTType s tps =>
      obtain ⟨c, vs, Fs, rfl, hF, hvs⟩ := tcv_adt h
      cases hx with
      | prim hx => simp [IsPrim] at hx
      | adt hx =>
      refine perT_adt_intro hp hF h (perL_self hvs fun y hy T hT ht =>
        perS_foV n y T ?_ (hx y hy) (perTy_rk_adt hp hf hF T hT).1 ht)
      have := List.sizeOf_lt_of_mem hy
      simp only [Value.ADTV.sizeOf_spec] at hn
      omega
    | MapType K V =>
      obtain ⟨k, t, es, d, rfl, hes, hd, -⟩ := tcv_map h
      cases hx with
      | prim hx => simp [IsPrim] at hx
      | map hxd _ hxw =>
      have hV := (perTy_rk_map hp hf).2.1
      simp only [Value.MapV.sizeOf_spec] at hn
      refine perS_map hp h (perS_foV n d V (by omega) hxd hV hd) fun a b hm =>
        perS_foV n b V ?_ (hxw a b hm) hV (hes a b hm).2
      have := List.sizeOf_lt_of_mem hm
      simp only [MapEntry.MapEntry.sizeOf_spec] at this
      omega
    | SetType T =>
      obtain ⟨t, xs, rfl, hxs, -⟩ := tcv_set h
      cases hx with
      | prim hx => simp [IsPrim] at hx
      | set hx =>
      refine perS_set hp h fun y hy => perS_foV n y T ?_ (hx y hy) (perTy_rk_set hp hf).1 (hxs y hy)
      have := List.sizeOf_lt_of_mem hy
      simp only [Value.SetV.sizeOf_spec] at hn
      omega
    | _ => simp only [perTy, hf, Bool.false_eq_true] at hp

/-- First-order values of one normal form are of one class, position by position. -/
theorem relTs_canon : ∀ {Ts : List Ty} {xs ys : List Value}, (∀ T ∈ Ts, FoTy P T) → TCVL O P Ts xs →
    TCVL O P Ts ys → canonDs xs = canonDs ys → RelTs (CSame O P) Ts xs ys
  | [], _, _, _, hx, hy, _ => by cases hx; cases hy; trivial
  | T :: Ts, _, _, hT, hx, hy, h => by
    cases hx with | cons hx hxs =>
    cases hy with | cons hy hys =>
    simp only [canonDs, List.cons.injEq] at h
    exact ⟨.step ⟨(val_fo (hT _ (.head _)) hx).selfT, (val_fo (hT _ (.head _)) hy).selfT,
      .inl (both_fo (hT _ (.head _)) (tcv_valTy hx) (tcv_valTy hy) h.1)⟩,
      relTs_canon (fun T h => hT T (.tail _ h)) hxs hys h.2⟩

/-- **Function values that needn't terminate are the same as themselves as functions**, at a type of
first-order parameters and results: evaluation gives them one result at most, the same one at arguments
of one normal form. -/
theorem perS_looseFo [KeepsAdmitted O P] (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') {T : Ty} {f : Value}
    (hT : looseFo ByResults.looses (pCs P) (pSs P) T = true) (hp : perTy P T = true)
    (hE : erase T = T) (hf : TCV O P T f) : PerS O P T f f := by
  cases T <;> simp only [looseFo, Bool.false_eq_true, Bool.and_eq_true] at hT
  rename_i Ts U
  obtain ⟨⟨hl, hTs⟩, hU⟩ := hT
  replace hTs := foTys_all.1 hTs
  have hadm : (fnSpec O P).adm (.FunctionType Ts U) f := ⟨hE, hp, tcva_fn_ask hf, hf⟩
  refine perT_fn_intro hp hadm hadm fun xs ys hxy => ?_
  have hc := perL_fo hTs hxy
  have hx := perL_tcvl hxy
  have hy := perL_tcvl_right hxy
  -- without the classes by results, arguments of one normal form are of one class
  have key : ∀ {xs ys : List Value}, TCVL O P Ts xs → TCVL O P Ts ys → canonDs xs = canonDs ys →
      ∀ n r, apply O P true n f xs = .Ok r → ∃ m s, apply O P true m f ys = .Ok s ∧ PerS O P U r s := by
    intro xs ys hx hy hc n r hr
    obtain ⟨m, s, hs, hrs⟩ : ∃ m s, apply O P true m f ys = .Ok s ∧ canonD r = canonD s := by
      let _ : ByResults := ⟨false, [], []⟩
      have off : ¬ByResults.on := fun h => by cases h
      have hff : SelfT O P (.FunctionType Ts U) f := selfT_of_tcv hf fun on => (off on).elim
      obtain ⟨m, s, hs, h⟩ := csame_apply hO hTW (.step (cstep_self hff)) (relTs_canon hTs hx hy hc) hr
      exact ⟨m, s, hs, sameW_fo world_self hU h⟩
    have hr' := tcva_apply (fun _ => tcva_eval_at hO.toSoundRest (runs_of_sound hO hTW).mono _) hf hx hr
    have hs' := tcva_apply (fun _ => tcva_eval_at hO.toSoundRest (runs_of_sound hO hTW).mono _) hf hy hs
    exact ⟨m, s, hs, perT_of_fo U r s hU hr' hs' hrs⟩
  exact ⟨fun ht => absurd (hl.symm.trans ht.2) (by simp), fun n r hr => key hx hy hc n r hr, fun m s hs =>
    let ⟨n, r, hr, h⟩ := key hy hx hc.symm m s hs
    ⟨n, r, hr, perT_symm _ _ _ h⟩⟩

section
variable {τ : List (Id × Id)} {dom : Id → List Ty → Bool} {nm : Id → List Ty → Id} {cg : Ty → Option Id}
  {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}

/-- The values of the kind of a type of `perTy` are related with themselves, where the function
values of the code kinds are. -/
theorem kA_per (hT : KindsA (pCs P) (pSs P) T τ dom nm cg)
    (hq : ∀ s tps, dom s tps = true → sortEq (pSs P) s = true → ∀ c Fs,
      ctorTys (pCs P) (pSs P) s (erase_all tps) c = some Fs → EqEv P s (erase_all tps) Fs)
    (hC : ∀ F g v, cg (erase F) = some g → Cd g v → PerS O P (erase F) v v)
    (hcl : ∀ xs, Cd.coll xs → Dist O P xs) :
    ∀ (n : Nat) (x : Value) (A : Ty), sizeOf x < n → ∀ {k : LK}, kA τ dom nm cg A = some k →
      Lowered.Has T Cd k x → OfTy (pCs P) (pSs P) A x → perTy P (erase A) = true →
        PerS O P (erase A) x x
  | 0, _, _, h, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, x, A, hsz, k, hk, hx, ho, hp => by
    have ht := kA_tcv (O := O) hT hq (fun F g v h1 h2 => perT_tcv _ _ _ (hC F g v h1 h2)) hcl _ x A
      (Nat.lt_succ_self _) hk hx ho
    have hl : ∀ (ks : List LK) (ys : List Value) (Ts : List Ty), (∀ y ∈ ys, sizeOf y < n) →
        List.Forall₂ (Lowered.Has T Cd) ks ys → List.Forall₂ (OfTy (pCs P) (pSs P)) Ts ys →
        kAs τ dom nm cg Ts = some ks → perTys P (erase_all Ts) = true →
          PerL (fnSpec O P) (erase_all Ts) ys ys := by
      intro ks ys Ts hs h ho
      induction ho generalizing ks with
      | nil => intro _ _; simp only [erase_all, PerL]
      | @cons A y Ts ys ho _ ih =>
        intro h1 hp
        simp only [kAs] at h1
        split at h1 <;> cases h1
        next hk1 hks =>
        cases h with
        | cons h hr =>
        simp only [erase_all, perTys, Bool.and_eq_true] at hp
        simp only [erase_all, PerL]
        exact ⟨kA_per hT hq hC hcl n y A (hs _ (.head _)) hk1 h ho hp.1,
          ih _ (fun z hz => hs z (.tail _ hz)) hr hks hp.2⟩
    rw [← erase_bareTy] at hp ht ⊢
    replace ho := ofTy_bareTy.mpr ho
    rw [← kA_bareTy] at hk
    have hne := fun x U p => bareTy_ne x U p A
    have hns := fun ps U => bareTy_ne_sigma ps U A
    generalize bareTy A = A at ho hk hne hns hp ht ⊢
    cases hf : foTy (pSs P) (foSorts (pCs P) (pSs P)) (erase A)
    swap
    · exact perT_self_fo hf ht
    cases ho with
    | refine => exact absurd rfl (hne _ _ _)
    | sigma => exact absurd rfl (hns _ _)
    | fn | pi =>
      obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hk
      cases hx with | code h => exact hC _ _ _ hg h
    | tuple h =>
      obtain ⟨ks, hks, rfl⟩ := Option.map_eq_some_iff.mp hk
      obtain ⟨vs, he, hvs⟩ := has_tuple_all hx
      cases he
      have h := forall_ofTys h
      rw [map_paramTy] at h
      simp only [erase, perTy] at hp ⊢
      refine perT_tuple.2 ⟨_, _, rfl, rfl, hl ks _ _ (fun y hy => ?_) hvs h hks hp⟩
      have := List.sizeOf_lt_of_mem hy
      simp only [Value.TupleV.sizeOf_spec] at hsz
      omega
    | @map A B A' B' es d h1 h2 hd hA hB hn =>
      simp only [kA] at hk
      split at hk <;> cases hk
      next hk1 hk2 =>
      cases hx with
      | mmap hx1 hx2 hxd _ _ hdk =>
      simp only [Value.MapV.sizeOf_spec] at hsz
      simp only [erase] at hp hf ht ⊢
      have hV := (perTy_rk_map hp hf).2.1
      refine perS_map hp ht (kA_per hT hq hC hcl n d B (by omega) hk2 hxd hd hV) fun a b hm =>
        kA_per hT hq hC hcl n b B ?_ hk2 (hx2 a b hm) (h2 a b hm) hV
      have := List.sizeOf_lt_of_mem hm
      simp only [MapEntry.MapEntry.sizeOf_spec] at this
      omega
    | @set A A' xs h he =>
      obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.mp hk
      cases hx with
      | mset hx =>
      simp only [erase] at hp hf ht ⊢
      refine perS_set hp ht fun y hy => kA_per hT hq hC hcl n y A ?_ hk' (hx y hy) (h y hy) (perTy_rk_set hp hf).1
      have := List.sizeOf_lt_of_mem hy
      simp only [Value.SetV.sizeOf_spec] at hsz
      omega
    | @adt c s tps fs vs tparams inv eq hc hs hlen hvs vtps he =>
      simp only [kA] at hk
      split at hk <;> cases hk
      next hd =>
      obtain ⟨ks, hks, hK⟩ := hT.fwd s tps hd c fs hc
      cases hx with
      | @data _ _ _ ks' _ hc' h =>
      rw [← he, hK] at hc'
      cases hc'
      obtain ⟨_, he', hvs'⟩ := has_tuple_all h
      cases he'
      have hF := erase_fieldsAt hT hd hc hs
      have hF' : ctorTys (pCs P) (pSs P) s (erase_all tps) c = some ((param_types fs).map
          (esubst fun x => (tparams.zip (erase_all tps)).lookup x)) := by
        simp [ctorTys, hc, hs, hlen, erase_all_len]
      subst he
      simp only [erase] at hp hf ht ⊢
      refine perT_adt_intro hp hF' ht ?_
      rw [← hF]
      refine hl _ _ _ (fun y hy => ?_) hvs' (by simpa only [fieldsAt, hc, hs] using forall_ofTys hvs) hks
        (perTys_iff.2 fun F hm => (perTy_rk_adt hp hf hF' F (hF ▸ hm)).1)
      have := List.sizeOf_lt_of_mem hy
      simp only [Value.ADTV.sizeOf_spec] at hsz
      omega
    | _ => simp only [erase, perTy] at hp hf; rw [hf] at hp; cases hp

end

end Inox.Joined
