/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.ElemOnto
import Inox.Joined.LowTyped
import Inox.Joined.ParamTyping

/-!
# The values that Inox gives a type of elements

The values that Inox gives a type that has a kind (`ekOf`) are of the type for `OfTy`, at any depth
and in any environment, where those of the datatypes in the type are (`ek_ofTyE`, `ek_ofTy`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Simplified (OfTy OfTys)

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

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
    intro hk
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
      obtain ⟨tys, vars⟩ := E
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
      exact hd s args E _ hE hk v hs hv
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

end Inox.Joined
