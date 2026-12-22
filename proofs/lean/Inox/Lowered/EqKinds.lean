/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.Eval
import Inox.Lowered.CloKinds

/-! The kinds whose equality the lowering keeps: values of these kinds compare as their lowerings do,
so an equality of two of them is lowered to the equality of their lowerings. -/

namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim)

/-- Values of the kind `k` compare as their lowerings do. -/
def EqK (O : Oracle) (Ps P : Program) (T : Id → List Ty → Option (Id × List LK))
    (Cd : Id → Value → Prop) (K : CMap) (C : Codes) (CT : DCodes) (k : LK) : Prop :=
  ∀ {fuel : Int} {a a' b b' : Value} {r : Bool}, Has T Cd k a → Has T Cd k b → VK K C k a a' CT →
    VK K C k b b' CT → O.value_eq Ps fuel a b = .Ok r → O.value_eq P fuel a' b' = .Ok r

/-- Primitive values compare alike in every program. -/
theorem value_eq_prims {O : Oracle} (hO : O.Sound) {Ps P : Program} {fuel : Int} {a b : Value}
    (ha : IsPrim a = true) : O.value_eq Ps fuel a b = O.value_eq P fuel a b := by
  rw [hO.value_eq, hO.value_eq (P := P)]
  cases a <;> simp_all [IsPrim]

variable {O : Oracle} {CT : DCodes} {Ps P : Program} {Cd : Id → Value → Prop} {E F : Id → Bool}
  {K : CMap} {C : Codes}

theorem eq_kept_cl (hO : O.Sound)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) (hE : ElCtors E K.kinds)
    (hF : ClCtors E F K.kinds) (hs : NoOwnEq F K.kinds Ps) (hne : ∀ c, sort_equality P c = none)
    {k : LK} (hk : clK E F k = true) {fuel : Int} {a a' b b' : Value} {r : Bool}
    (ha : VH K.kinds Cd K C k a a' CT) (hb : VH K.kinds Cd K C k b b' CT)
    (h : O.value_eq Ps fuel a b = .Ok r) : O.value_eq P fuel a' b' = .Ok r := by
  rw [cl_eq hO hK hE hF hs hk ha hb h]
  exact (eqC2_cl hO hK hF hne hk ha.2 hb.2).1 fuel

mutual
/-- Values of the kinds whose equality the lowering keeps compare as their lowerings do. -/
theorem eq_kept (hO : O.Sound)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) (hE : ElCtors E K.kinds)
    (hF : ClCtors E F K.kinds) (hs : NoOwnEq F K.kinds Ps)
    (hne : ∀ c, sort_equality P c = none) :
    ∀ {k : LK}, eqLK E F k = true → ∀ {fuel : Int} {a a' b b' : Value} {r : Bool},
    VH K.kinds Cd K C k a a' CT → VH K.kinds Cd K C k b b' CT → O.value_eq Ps fuel a b = .Ok r →
      O.value_eq P fuel a' b' = .Ok r
  | .prim, _, _, _, _, _, _, _, ⟨_, hp, e⟩, ⟨_, _, e'⟩, h => by
    subst e e'; rw [← value_eq_prims hO hp]; exact h
  | .tuple ks, hk, fuel, a, a', b, b', r, ha, hb, h => by
    cases a <;> cases a' <;> try exact ha.2.elim
    cases b <;> cases b' <;> try exact hb.2.elim
    rw [hO.value_eq] at h ⊢
    exact eqs_kept hO hK hE hF hs hne hk ha.1 hb.1 ha.2 hb.2 h
  | .int, hk, _, _, _, _, _, _, ha, hb, h | .bool, hk, _, _, _, _, _, _, ha, hb, h
  | .real, hk, _, _, _, _, _, _, ha, hb, h | .bv _ _, hk, _, _, _, _, _, _, ha, hb, h
  | .str, hk, _, _, _, _, _, _, ha, hb, h | .char, hk, _, _, _, _, _, _, ha, hb, h
  | .unit, hk, _, _, _, _, _, _, ha, hb, h | .wrap _, hk, _, _, _, _, _, _, ha, hb, h
  | .sbv _, hk, _, _, _, _, _, _, ha, hb, h | .fp _ _, hk, _, _, _, _, _, _, ha, hb, h
  | .rm, hk, _, _, _, _, _, _, ha, hb, h | .data _, hk, _, _, _, _, _, _, ha, hb, h
  | .mset _ _, hk, _, _, _, _, _, _, ha, hb, h | .code _, hk, _, _, _, _, _, _, ha, hb, h
  | .mmap _ _ _ _, hk, _, _, _, _, _, _, ha, hb, h =>
    eq_kept_cl hO hK hE hF hs hne (by exact hk) ha hb h
  | .any, hk, _, _, _, _, _, _, _, _, _ 
  | .fn _ _, hk, _, _, _, _, _, _, _, _, _ | .tupd _ _, hk, _, _, _, _, _, _, _, _, _ => by
    simp [eqLK] at hk
/-- `eq_kept` of each component of two tuples. -/
theorem eqs_kept (hO : O.Sound)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) (hE : ElCtors E K.kinds)
    (hF : ClCtors E F K.kinds) (hs : NoOwnEq F K.kinds Ps)
    (hne : ∀ c, sort_equality P c = none) :
    ∀ {ks : List LK}, eqLKs E F ks = true → ∀ {fuel : Int}
    {vs vs' ws ws' : List Value} {r : Bool}, Has K.kinds Cd (.tuple ks) (.TupleV vs) →
      Has K.kinds Cd (.tuple ks) (.TupleV ws) → VKs K C ks vs vs' CT → VKs K C ks ws ws' CT →
      O.values_eq Ps fuel vs ws = .Ok r → O.values_eq P fuel vs' ws' = .Ok r
  | [], _, _, [], [], [], [], _, _, _, _, _, h => by
    rw [hO.values_eq] at h ⊢; exact h
  | k :: ks, hk, _, v :: vs, v' :: vs', w :: ws, w' :: ws', _, .tupleCons h1 h2, .tupleCons h3 h4,
      hv, hw, h => by
    simp only [VKs] at hv hw
    simp only [eqLKs, Bool.and_eq_true] at hk
    rw [hO.values_eq] at h ⊢
    dsimp only at h ⊢
    split at h
    · next b hb =>
      rw [eq_kept hO hK hE hF hs hne hk.1 ⟨h1, hv.1⟩ ⟨h3, hw.1⟩ hb]
      cases b
      · simpa using h
      · simp only [dite_true] at h ⊢
        exact eqs_kept hO hK hE hF hs hne hk.2 h2 h4 hv.2 hw.2 h
    all_goals cases h
  | [], _, _, [], _ :: _, _, _, _, _, _, h, _, _ | [], _, _, [], _, [], _ :: _, _, _, _, _, h, _
  | _ :: _, _, _, _ :: _, [], _, _, _, _, _, h, _, _
  | _ :: _, _, _, _ :: _, _, _ :: _, [], _, _, _, _, h, _ => by simp [VKs] at h
  | [], _, _, _ :: _, _, _, _, _, h, _, _, _, _ | [], _, _, _, _, _ :: _, _, _, _, h, _, _, _
  | _ :: _, _, _, [], _, _, _, _, h, _, _, _, _ | _ :: _, _, _, _, _, [], _, _, _, h, _, _, _ => by
    cases h
end

mutual
theorem eqLKt_eqLK : ∀ {k : LK}, eqLKt E k = true → eqLK E E k = true
  | .tuple _, h => eqLKts_eqLKs (by exact h)
  | .mset _ _, h => elK_clK (fun _ h => h) (by exact h)
  | .mmap _ _ _ _, h => by
    simp only [eqLKt, Bool.and_eq_true] at h
    simp only [eqLK, Bool.and_eq_true]
    exact ⟨h.1, elK_clK (fun _ h => h) h.2⟩
  | .data _, h => h
  | .prim, _ | .int, _ | .bool, _ | .real, _ | .bv _ _, _ | .str, _ | .char, _ | .unit, _ | .wrap _, _
  | .sbv _, _ | .fp _ _, _ | .rm, _ => rfl
  | .any, h | .code _, h | .fn _ _, h | .tupd _ _, h => by simp [eqLKt] at h
theorem eqLKts_eqLKs : ∀ {ks : List LK}, eqLKts E ks = true → eqLKs E E ks = true
  | [], _ => rfl
  | _ :: _, h => by
    simp only [eqLKts, Bool.and_eq_true] at h
    simp only [eqLKs, Bool.and_eq_true]
    exact ⟨eqLKt_eqLK h.1, eqLKts_eqLKs h.2⟩
end

mutual
/-- Where the input's comparison of values without function values of the kinds whose equality the
lowering keeps gets stuck, so does the comparison of their lowerings. -/
theorem eq_kept_stuck (hO : O.Sound)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) (hE : ElCtors E K.kinds)
    (hs : NoOwnEq E K.kinds Ps) (hne : ∀ c, sort_equality P c = none) :
    ∀ {k : LK}, eqLKt E k = true → ∀ {fuel : Int} {a a' b b' : Value},
    VH K.kinds Cd K C k a a' CT → VH K.kinds Cd K C k b b' CT → O.value_eq Ps fuel a b = .Stuck →
      O.value_eq P fuel a' b' = .Stuck
  | .prim, _, _, _, _, _, _, ⟨_, hp, e⟩, ⟨_, _, e'⟩, h => by
    subst e e'; rw [← value_eq_prims hO hp]; exact h
  | .tuple ks, hk, fuel, a, a', b, b', ha, hb, h => by
    cases a <;> cases a' <;> try exact ha.2.elim
    cases b <;> cases b' <;> try exact hb.2.elim
    rw [hO.value_eq] at h ⊢
    exact eqs_kept_stuck hO hK hE hs hne hk ha.1 hb.1 ha.2 hb.2 h
  | .int, hk, fuel, _, _, _, _, ha, hb, h | .bool, hk, fuel, _, _, _, _, ha, hb, h
  | .real, hk, fuel, _, _, _, _, ha, hb, h | .bv _ _, hk, fuel, _, _, _, _, ha, hb, h
  | .str, hk, fuel, _, _, _, _, ha, hb, h | .char, hk, fuel, _, _, _, _, ha, hb, h
  | .unit, hk, fuel, _, _, _, _, ha, hb, h | .wrap _, hk, fuel, _, _, _, _, ha, hb, h
  | .sbv _, hk, fuel, _, _, _, _, ha, hb, h | .fp _ _, hk, fuel, _, _, _, _, ha, hb, h
  | .rm, hk, fuel, _, _, _, _, ha, hb, h | .data _, hk, fuel, _, _, _, _, ha, hb, h
  | .mset _ _, hk, fuel, _, _, _, _, ha, hb, h
  | .mmap _ _ _ _, hk, fuel, _, _, _, _, ha, hb, h => by
    rw [(eq_low hO hK hE hs hne (by exact hk) ha hb fuel).1] at h; cases h
  | .any, hk, _, _, _, _, _, _, _, _ | .code _, hk, _, _, _, _, _, _, _, _
  | .fn _ _, hk, _, _, _, _, _, _, _, _ | .tupd _ _, hk, _, _, _, _, _, _, _, _ => by
    simp [eqLKt] at hk
/-- `eq_kept_stuck` of each component of two tuples. -/
theorem eqs_kept_stuck (hO : O.Sound)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) (hE : ElCtors E K.kinds)
    (hs : NoOwnEq E K.kinds Ps) (hne : ∀ c, sort_equality P c = none) :
    ∀ {ks : List LK}, eqLKts E ks = true → ∀ {fuel : Int}
    {vs vs' ws ws' : List Value}, Has K.kinds Cd (.tuple ks) (.TupleV vs) →
      Has K.kinds Cd (.tuple ks) (.TupleV ws) → VKs K C ks vs vs' CT → VKs K C ks ws ws' CT →
      O.values_eq Ps fuel vs ws = .Stuck → O.values_eq P fuel vs' ws' = .Stuck
  | [], _, _, [], [], [], [], _, _, _, _, h => by
    rw [hO.values_eq] at h; cases h
  | k :: ks, hk, _, v :: vs, v' :: vs', w :: ws, w' :: ws', .tupleCons h1 h2, .tupleCons h3 h4,
      hv, hw, h => by
    simp only [VKs] at hv hw
    simp only [eqLKts, Bool.and_eq_true] at hk
    rw [hO.values_eq] at h ⊢
    dsimp only at h ⊢
    split at h
    · next b hb =>
      rw [eq_kept hO hK hE hE.cl hs hne (eqLKt_eqLK hk.1) ⟨h1, hv.1⟩ ⟨h3, hw.1⟩ hb]
      cases b
      · simp at h
      · simp only [dite_true] at h ⊢
        exact eqs_kept_stuck hO hK hE hs hne hk.2 h2 h4 hv.2 hw.2 h
    · next hb => rw [eq_kept_stuck hO hK hE hs hne hk.1 ⟨h1, hv.1⟩ ⟨h3, hw.1⟩ hb]
    · cases h
  | [], _, _, [], _ :: _, _, _, _, _, h, _, _ | [], _, _, [], _, [], _ :: _, _, _, _, h, _
  | _ :: _, _, _, _ :: _, [], _, _, _, _, h, _, _
  | _ :: _, _, _, _ :: _, _, _ :: _, [], _, _, _, h, _ => by simp [VKs] at h
  | [], _, _, _ :: _, _, _, _, h, _, _, _, _ | [], _, _, _, _, _ :: _, _, _, h, _, _, _
  | _ :: _, _, _, [], _, _, _, h, _, _, _, _ | _ :: _, _, _, _, _, [], _, _, h, _, _, _ => by
    cases h
end

end Inox.Lowered
