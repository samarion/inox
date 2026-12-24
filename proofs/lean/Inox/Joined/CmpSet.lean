module

public import Inox.Joined.CmpEq
public import Inox.SetOps
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# Sets of values that may contain functions

The equality says that two values of a type of `CmpTy` are the same only where neither has
closures in its normal form (`value_eq_cf`), and related values without closures have the same
normal form (`tr_cf`). So membership, inclusion and equality give the same results on sets whose
elements match each other in any order (`SetRel`), and insertion, union, intersection and
difference keep such sets matched.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes
open Classical

/-! ## Values that the equality finds the same -/

section True
variable {Ws : Oracle → Prop} {O : Oracle} {P : Program} {n : Int} (hO : O.SoundRest)
include hO

theorem values_eq_true : ∀ {Ts : List Ty} {xs ys : List Value},
    List.Forall₂ (fun T x => valTy (pCs P) (pSs P) T x = true) Ts xs →
    List.Forall₂ (fun T x => valTy (pCs P) (pSs P) T x = true) Ts ys →
    (∀ T ∈ Ts, ∀ x ∈ xs, ∀ y ∈ ys, valTy (pCs P) (pSs P) T x = true →
      valTy (pCs P) (pSs P) T y = true → O.value_eq P n x y = .Ok true →
      cfV x ∧ canonD x = canonD y) →
    O.values_eq P n xs ys = .Ok true → (∀ x ∈ xs, cfV x) ∧ canonDs xs = canonDs ys
  | _, _, _, .nil, .nil, _, _ => by simp
  | _, _, _, .cons h t, .cons h' t', H, hr => by
    rw [hO.values_eq] at hr; dsimp only at hr
    split at hr
    · rename_i b hb
      by_cases hbt : b = true
      · subst hbt
        rw [dite_eq_left rfl] at hr
        obtain ⟨h1, h2⟩ := H _ (.head _) _ (.head _) _ (.head _) h h' hb
        obtain ⟨h3, h4⟩ := values_eq_true t t'
          (fun T hT x hx y hy => H T (.tail _ hT) x (.tail _ hx) y (.tail _ hy)) hr
        exact ⟨List.forall_mem_cons.mpr ⟨h1, h3⟩, by simp only [canonDs, h2, h4]⟩
      · rw [dite_eq_right hbt] at hr; cases hr
    · cases hr
    · cases hr

theorem value_eq_cf_step {s : Nat}
    (IH : ∀ T a b, max (sizeOf a) (sizeOf b) < s → CmpP P T →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      O.value_eq P n a b = .Ok true → cfV a ∧ canonD a = canonD b) :
    ∀ T a b, max (sizeOf a) (sizeOf b) < s + 1 → CmpP P T →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      O.value_eq P n a b = .Ok true → cfV a ∧ canonD a = canonD b
  | .RefinementType _ U _, a, b, hs, hT, ha, hb, hr => by
    rw [valTy_refine] at ha hb
    exact value_eq_cf_step IH U a b hs hT.step ha hb hr
  | .IntegerType, a, b, _, _, ha, hb, hr | .BooleanType, a, b, _, _, ha, hb, hr
  | .UnitType, a, b, _, _, ha, hb, hr | .CharType, a, b, _, _, ha, hb, hr
  | .RealType, a, b, _, _, ha, hb, hr | .StringType, a, b, _, _, ha, hb, hr
  | .BVType _ _, a, b, _, _, ha, hb, hr | .FPType _ _, a, b, _, _, ha, hb, hr
  | .RoundingModeType, a, b, _, _, ha, hb, hr | .TypeParameter _, a, b, _, _, ha, hb, hr => by
    cases a <;> simp [valTy, baseV] at ha; cases b <;> simp [valTy, baseV] at hb;
      rw [hO.value_eq] at hr; simp_all [canonD, cfV, contains_function]
  | .FunctionType _ _, a, b, _, _, ha, hb, hr => by
    cases a <;> simp [valTy, baseV] at ha; cases b <;> simp [valTy, baseV] at hb
    rw [hO.value_eq] at hr; cases hr
  | .TupleType Ts, a, b, hs, hT, ha, hb, hr => by
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at ha
    rename_i xs
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true] at hb
    rename_i ys
    replace hT := hT.step
    simp only [CmpStep] at hT
    simp only [Value.TupleV.sizeOf_spec, max_lt_iff] at hs
    rw [hO.value_eq] at hr; dsimp only at hr
    obtain ⟨h1, h2⟩ := values_eq_true hO (valTys_iff.mp ha) (valTys_iff.mp hb)
      (fun T hm x hx y hy hvx hvy => IH T x y
        (by have := List.sizeOf_lt_of_mem hx; have := List.sizeOf_lt_of_mem hy; omega)
        (hT T hm) hvx hvy) hr
    exact ⟨cfV_tuple.mpr h1, by simp only [canonD, h2]⟩
  | .ADTType sn tps, a, b, hs, hT, ha, hb, hr => by
    replace hT := hT.step
    simp only [CmpStep] at hT
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at ha
    rename_i c t xs
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true] at hb
    rename_i d t' ys
    split at ha
    · rename_i Fs hF
      split at hb
      · rename_i Fs' hF'
        simp only [Value.ADTV.sizeOf_spec, max_lt_iff] at hs
        rw [hO.value_eq] at hr; dsimp only at hr
        rw [sort_equality_none_of_cmp hF hT.1] at hr; dsimp only at hr
        by_cases hcd : c = d
        · subst hcd
          rw [dite_eq_left rfl] at hr
          rw [hF] at hF'; cases hF'
          simp only [Bool.and_eq_true] at ha hb
          obtain ⟨h1, h2⟩ := values_eq_true hO (valTys_iff.mp ha.2) (valTys_iff.mp hb.2)
            (fun T hm x hx y hy hvx hvy => IH T x y
              (by have := List.sizeOf_lt_of_mem hx; have := List.sizeOf_lt_of_mem hy; omega)
              (hT.2 _ _ hF T hm) hvx hvy) hr
          exact ⟨cfV_adt.mpr h1, by simp only [canonD, h2]⟩
        · rw [dite_eq_right hcd] at hr; cases hr
      · simp at hb
    · simp at ha
  | .SetType U, a, b, hs, hT, ha, hb, hr => by
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at ha
    rename_i t xs
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at hb
    rename_i t' ys
    replace ha := ha.1
    replace hb := hb.1
    replace hT := hT.step
    simp only [CmpStep] at hT
    simp only [Value.SetV.sizeOf_spec, max_lt_iff] at hs
    rw [valAll_iff] at ha hb
    rw [hO.value_eq] at hr; dsimp only at hr
    split at hr
    · rename_i sub hsub
      by_cases hst : sub = true
      · subst hst
        rw [dite_eq_left rfl] at hr
        have key : ∀ {xs ys : List Value}, sizeOf xs < s → sizeOf ys < s →
            (∀ x ∈ xs, valTy (pCs P) (pSs P) U x = true) →
            (∀ x ∈ ys, valTy (pCs P) (pSs P) U x = true) → O.subset P n xs ys = .Ok true →
            ∀ x ∈ xs, ∃ y ∈ ys, cfV y ∧ canonD y = canonD x := by
          intro xs ys h1 h2 hx hy h x hm
          have h := subset_cases hO h
          simp only [true_and, Bool.true_eq_false, false_and, or_false] at h
          obtain ⟨y, hy', hyx⟩ := (contains_inv hO (h x hm)).1 rfl
          have := List.sizeOf_lt_of_mem hm; have := List.sizeOf_lt_of_mem hy'
          exact ⟨y, hy', IH U y x (by omega) hT (hy y hy') (hx x hm) hyx⟩
        have h1 := key (by omega) (by omega) ha hb hsub
        have h2 := key (by omega) (by omega) hb ha hr
        refine ⟨cfV_set.mpr fun x hx => ?_, canonD_set_eq.mpr
          ⟨fun x hx => ?_, fun y hy => ?_⟩⟩
        · obtain ⟨y, -, hc, he⟩ := h1 x hx; exact (cfV_of_canonD he).mp hc
        · obtain ⟨y, hy, -, he⟩ := h1 x hx; exact ⟨y, hy, he⟩
        · obtain ⟨x, hx, -, he⟩ := h2 y hy; exact ⟨x, hx, he⟩
      · rw [dite_eq_right hst] at hr; cases hr
    · cases hr
    · cases hr
  | .MapType K V, a, b, hs, hT, ha, hb, hr => by
    cases a <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at ha
    rename_i k t xs d
    cases b <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at hb
    rename_i k' t' ys e
    replace ha := ha.1.1
    replace hb := hb.1.1
    replace hT := hT.step
    simp only [CmpStep] at hT
    simp only [Value.MapV.sizeOf_spec, max_lt_iff] at hs
    rw [valMap_iff] at ha hb
    have kx := fun x hx => (ha.1 x hx).1
    have ky := fun y hy => (hb.1 y hy).1
    have lx := look_ok (P := P) (V := V) (es := xs) (δ := d) (s := s) (by omega) (by omega) (fun x hx => (ha.1 x hx).2) ha.2
    have ly := look_ok (P := P) (V := V) (es := ys) (δ := e) (s := s) (by omega) (by omega) (fun x hx => (hb.1 x hx).2) hb.2
    rw [hO.value_eq] at hr; dsimp only at hr
    split at hr
    · rename_i same hsame
      by_cases hst : same = true
      · subst hst
        rw [dite_eq_left rfl] at hr
        split at hr
        · rename_i l hl
          by_cases hlt : l = true
          · subst hlt
            rw [dite_eq_left rfl] at hr
            have hd := IH V d e (by omega) hT.2 ha.2 hb.2 hsame
            have hκ : ∀ κ, cfV (lookupK κ xs d) ∧
                canonD (lookupK κ xs d) = canonD (lookupK κ ys e) := fun κ => by
              by_cases hx : clsE κ xs = []
              · by_cases hy : clsE κ ys = []
                · rw [lookupK_nil hx, lookupK_nil hy]; exact hd
                · obtain ⟨y, hm, rfl⟩ := exists_of_clsE hy
                  exact IH V _ _ (max_lt (lx _).1 (ly _).1) hT.2 (lx _).2 (ly _).2
                    (se_true hO hT.1 kx ky ky hr y hm)
              · obtain ⟨x, hm, rfl⟩ := exists_of_clsE hx
                exact IH V _ _ (max_lt (lx _).1 (ly _).1) hT.2 (lx _).2 (ly _).2
                  (se_true hO hT.1 kx ky kx hl x hm)
            exact ⟨(cfV_map fun x hx => cfV_of_noClo (fo_no_closure hT.1 (kx x hx))).mpr
              ⟨hd.1, fun κ => (hκ κ).1⟩, canonD_map_iff.mpr ⟨hd.2, fun κ => (hκ κ).2⟩⟩
          · rw [dite_eq_right hlt] at hr; cases hr
        · cases hr
        · cases hr
      · rw [dite_eq_right hst] at hr; cases hr
    · cases hr
    · cases hr
  | .BagType _, _, _, _, hT, _, _, _ | .PropType, _, _, _, hT, _, _, _
  | .PiType _ _, _, _, _, hT, _, _, _ | .SigmaType _ _, _, _, _, hT, _, _, _ => by
    have := hT.step; simp [CmpStep] at this

/-- At the types of `CmpTy`, the equality finds two values the same only if they have the same
normal form, without closures. -/
theorem value_eq_cf {T : Ty} {a b : Value} (hT : CmpP P T)
    (ha : valTy (pCs P) (pSs P) T a = true) (hb : valTy (pCs P) (pSs P) T b = true)
    (h : O.value_eq P n a b = .Ok true) : cfV a ∧ canonD a = canonD b := by
  suffices h : ∀ s T a b, max (sizeOf a) (sizeOf b) < s → CmpP P T →
      valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
      O.value_eq P n a b = .Ok true → cfV a ∧ canonD a = canonD b from
    h _ T a b (Nat.lt_succ_self _) hT ha hb ‹_›
  intro s
  induction s with
  | zero => intro T a b h; omega
  | succ s ih => exact value_eq_cf_step hO ih

end True

/-! ## Related values without closures -/

section Rel
variable {Ws : Oracle → Prop} {O : Oracle} {P : Program}

mutual
/-- Related values have the same normal form if one of them has no closures in its. -/
theorem tr_cf : ∀ {l : Leaf} {T : Ty} {a b : Value}, TRq Ws P l T a b → CmpP P T → (cfV a ∨ cfV b) →
    canonD a = canonD b
  | _, _, _, _, .base _, _, _ => rfl
  | _, _, _, _, .tuple h, hT, hc => by
    rw [cfV_tuple, cfV_tuple] at hc
    simp only [canonD]; rw [trl_cf h (by simpa only [CmpStep] using hT.step) hc]
  | _, _, _, _, .adt hF h _ _, hT, hc => by
    rw [cfV_adt, cfV_adt] at hc
    have hT := hT.step; simp only [CmpStep] at hT
    simp only [canonD]; rw [trl_cf h (hT.2 _ _ hF) hc]
  | _, _, _, _, .set h _, hT, hc => by
    rw [cfV_set, cfV_set] at hc
    have h := tre_cf h (by simpa only [CmpStep] using hT.step)
    exact canonD_set_eq.mpr ⟨fun x hx => by
        obtain ⟨y, hy, h⟩ := h.1 x hx
        exact ⟨y, hy, (h (hc.imp (fun h => h x hx) (fun h => h y hy))).symm⟩,
      fun y hy => by
        obtain ⟨x, hx, h⟩ := h.2.1 y hy
        exact ⟨x, hx, h (hc.imp (fun h => h x hx) (fun h => h y hy))⟩⟩
  | _, _, _, _, .setS _ _ _ h hm _, hT, hc => by
    rw [cfV_set, cfV_set] at hc
    have h := (tre_cf h (by simpa only [CmpStep] using hT.step)).2.2
    exact canonD_set_eq.mpr ⟨fun x hx => by
        obtain ⟨y, hy, hp | hp⟩ := hm.1 x hx
        · exact ⟨y, hy, (h _ hp (hc.imp (fun h => h x hx) (fun h => h y hy))).symm⟩
        · exact ⟨y, hy, hp.1.symm⟩,
      fun y hy => by
        obtain ⟨x, hx, hp | hp⟩ := hm.2 y hy
        · exact ⟨x, hx, h _ hp (hc.imp (fun h => h x hx) (fun h => h y hy))⟩
        · exact ⟨x, hx, hp.1⟩⟩
  | _, _, _, _, .map h hd hok, hT, hc => by
    have hv := trm_valMap h
    have hv' := trm_valMap_r h
    have hT := hT.step; simp only [CmpStep] at hT
    rw [cfV_map fun x hx => cfV_of_noClo (fo_no_closure hT.1 (valMap_iff.mp hv x hx).1),
      cfV_map fun y hy => cfV_of_noClo (fo_no_closure hT.1 (valMap_iff.mp hv' y hy).1)] at hc
    have hd := tr_cf hd hT.2
    exact canonD_map_iff.mpr ⟨hd (hc.imp And.left And.left), fun κ =>
      trm_cf h hT.1 hT.2 κ hd (hc.imp (fun h => h.2 κ) (fun h => h.2 κ))⟩
  | _, _, _, _, .mapS (xs := xs) (ys := ys) _ h hd hok, hT, hc => by
    have hT := hT.step; simp only [CmpStep] at hT
    have hk : ∀ x ∈ xs, cfV (entryKey x) := fun x hx =>
      cfV_of_noClo (fo_no_closure hT.1 (valMap_iff.mp (trc_valMap (h (eqKey (entryKey x)))) x
        (List.mem_filter.mpr ⟨hx, by simp⟩)).1)
    have hk' : ∀ x ∈ ys, cfV (entryKey x) := fun x hx =>
      cfV_of_noClo (fo_no_closure hT.1 (valMap_iff.mp (trc_valMap_r (h (eqKey (entryKey x)))) x
        (List.mem_filter.mpr ⟨hx, by simp⟩)).1)
    rw [cfV_map hk, cfV_map hk'] at hc
    have hd := tr_cf hd hT.2
    refine canonD_map_iff.mpr ⟨hd (hc.imp And.left And.left), fun κ => ?_⟩
    have hs : ∀ (es : List MapEntry) δ, lookupK κ (clsE κ es) δ = lookupK κ es δ := fun es δ => by
      simp [lookupK, clsE, List.filter_filter]
    have := trc_cf (h κ) hT.1 hT.2 κ hd
    rw [hs, hs] at this
    exact this (hc.imp (fun h => h.2 κ) (fun h => h.2 κ))
  | _, _, _, _, .refine h, hT, hc => tr_cf h hT.step hc
  | _, _, _, _, .perm _ _ _ h, _, _ => h
  | _, _, _, _, .fo _ _ _ _ _ _ _ _ _ hf hg, _, hc => by
    obtain ⟨_, _, _, rfl⟩ := hf; obtain ⟨_, _, _, rfl⟩ := hg
    rcases hc with hc | hc <;> exact absurd hc not_cfV_closure
  | _, _, _, _, .comp _ _ hf hg, _, hc | _, _, _, _, .sem _ hf hg, _, hc => by
    obtain ⟨_, _, _, rfl⟩ := hf; obtain ⟨_, _, _, rfl⟩ := hg
    rcases hc with hc | hc <;> exact absurd hc not_cfV_closure
  | _, _, _, _, .clo (hsd := _) .., _, hc => by rcases hc with hc | hc <;> exact absurd hc not_cfV_closure
  | _, _, _, _, .bag (hsd := _) _, hT, _ | _, _, _, _, .prop (hsd := _) .., hT, _ => by
    have := hT.step; simp [CmpStep] at this

theorem trl_cf : ∀ {l : Leaf} {Ts : List Ty} {xs ys : List Value}, TRLq Ws P l Ts xs ys →
    (∀ T ∈ Ts, CmpP P T) → ((∀ x ∈ xs, cfV x) ∨ ∀ y ∈ ys, cfV y) → canonDs xs = canonDs ys
  | _, _, _, _, .nil, _, _ => rfl
  | _, _, _, _, .cons h t, hT, hc => by
    simp only [canonDs]
    rw [tr_cf h (hT _ (.head _)) (hc.imp (fun h => h _ (.head _)) (fun h => h _ (.head _))),
      trl_cf t (fun T hm => hT T (.tail _ hm)) (hc.imp (fun h z hz => h z (.tail _ hz))
        (fun h z hz => h z (.tail _ hz)))]

theorem tre_cf : ∀ {l : Leaf} {T : Ty} {xs ys : List Value}, TREq Ws P l T xs ys → CmpP P T →
    (∀ x ∈ xs, ∃ y ∈ ys, (cfV x ∨ cfV y) → canonD x = canonD y) ∧
      (∀ y ∈ ys, ∃ x ∈ xs, (cfV x ∨ cfV y) → canonD x = canonD y) ∧
      ∀ p ∈ xs.zip ys, (cfV p.1 ∨ cfV p.2) → canonD p.1 = canonD p.2
  | _, _, _, _, .nil, _ => by simp
  | _, _, _, _, .cons h t, hT => by
    have h0 := tr_cf h hT
    obtain ⟨h1, h2, h3⟩ := tre_cf t hT
    refine ⟨fun x hx => ?_, fun y hy => ?_, fun p hp => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨_, .head _, h0⟩
      · obtain ⟨y, hy, h⟩ := h1 x hx; exact ⟨y, .tail _ hy, h⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨_, .head _, h0⟩
      · obtain ⟨x, hx, h⟩ := h2 y hy; exact ⟨x, .tail _ hx, h⟩
    · rw [List.zip_cons_cons] at hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact h0
      · exact h3 p hp

theorem trm_cf : ∀ {l : Leaf} {K V : Ty} {xs ys : List MapEntry}, TRMq Ws P l K V xs ys →
    foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true → CmpP P V → ∀ (κ : Int) {d d' : Value},
    ((cfV d ∨ cfV d') → canonD d = canonD d') →
    (cfV (lookupK κ xs d) ∨ cfV (lookupK κ ys d')) →
    canonD (lookupK κ xs d) = canonD (lookupK κ ys d')
  | _, _, _, _, _, .nil, _, _, κ, _, _, hd, hc => hd hc
  | _, _, _, _, _, .cons (a := a) (b := b) (c := c) (d := e) (as := as) (bs := bs) h hv t, hK, hV, κ,
      d, d', hd, hc => by
    have hk : eqKey a = eqKey b := eqKey_eq_iff.mpr (tr_fo h hK)
    by_cases hκ : eqKey a = κ
    · have e1 : lookupK κ (.MapEntry a c :: as) d = c := by
        rw [lookupK_cons]; exact ite_eq_left hκ
      have e2 : lookupK κ (.MapEntry b e :: bs) d' = e := by
        rw [lookupK_cons]; exact ite_eq_left (hk ▸ hκ)
      rw [e1, e2] at hc ⊢
      exact tr_cf hv hV hc
    · have e1 : lookupK κ (.MapEntry a c :: as) d = lookupK κ as d := by
        rw [lookupK_cons]; exact ite_eq_right hκ
      have e2 : lookupK κ (.MapEntry b e :: bs) d' = lookupK κ bs d' := by
        rw [lookupK_cons]; exact ite_eq_right (hk ▸ hκ)
      rw [e1, e2] at hc ⊢
      exact trm_cf t hK hV κ hd hc

theorem trc_cf : ∀ {l : Leaf} {K V : Ty} {d d' : Value} {xs ys : List MapEntry}, TRCq Ws P l K V d d' xs ys →
    foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true → CmpP P V → ∀ (κ : Int),
    ((cfV d ∨ cfV d') → canonD d = canonD d') →
    (cfV (lookupK κ xs d) ∨ cfV (lookupK κ ys d')) →
    canonD (lookupK κ xs d) = canonD (lookupK κ ys d')
  | _, _, _, _, _, _, _, .same h, hK, hV, κ, hd, hc => trm_cf h hK hV κ hd hc
  | _, _, _, _, _, _, _, .left _ _ h, _, hV, κ, hd, hc => by
    rw [lookupK_cons] at hc ⊢
    split at hc
    · next hk => rw [ite_eq_left hk]; exact tr_cf h hV hc
    · next hk => rw [ite_eq_right hk]; exact hd hc
  | _, _, _, _, _, _, _, .right _ _ h, _, hV, κ, hd, hc => by
    rw [lookupK_cons] at hc ⊢
    split at hc
    · next hk => rw [ite_eq_left hk]; exact tr_cf h hV hc
    · next hk => rw [ite_eq_right hk]; exact hd hc
end

mutual
theorem tr_contains_function : ∀ {l : Leaf} {T : Ty} {a b : Value}, TRq Ws P l T a b → contains_function a = contains_function b
  | _, _, _, _, .base _ => rfl
  | _, _, _, _, .tuple h => by simp only [contains_function]; exact trl_contains_function h
  | _, _, _, _, .adt _ h _ _ => by simp only [contains_function]; exact trl_contains_function h
  | _, _, _, _, .fo _ _ _ _ _ _ _ _ _ hf hg => by
    obtain ⟨_, _, _, rfl⟩ := hf; obtain ⟨_, _, _, rfl⟩ := hg; rfl
  | _, _, _, _, .comp _ _ hf hg | _, _, _, _, .sem _ hf hg => by
    obtain ⟨_, _, _, rfl⟩ := hf; obtain ⟨_, _, _, rfl⟩ := hg; rfl
  | _, _, _, _, .clo (hsd := _) .. => rfl
  | _, _, _, _, .prop (hsd := _) .. => rfl
  | _, _, _, _, .set h _ => by simp only [contains_function]; exact tre_contains_function h
  | _, _, _, _, .setS (as := as) (bs := bs) (xs := xs) (ys := ys) _ _ _ h hm _ => by
    -- related elements both have closures or both none, and the others match without closures
    have hp : ∀ p ∈ as.zip bs, contains_function p.1 = contains_function p.2 := tre_contains_function_zip h
    simp only [contains_function]
    rw [Bool.eq_iff_iff, any_contains_function_iff, any_contains_function_iff]
    constructor
    · rintro ⟨x, hx, hc⟩
      obtain ⟨y, hy, h | h⟩ := hm.1 x hx
      · exact ⟨y, hy, (hp _ h).symm.trans hc⟩
      · rw [h.2.1] at hc; cases hc
    · rintro ⟨y, hy, hc⟩
      obtain ⟨x, hx, h | h⟩ := hm.2 y hy
      · exact ⟨x, hx, (hp _ h).trans hc⟩
      · rw [h.2.2] at hc; cases hc
  | _, _, _, _, .bag (hsd := _) h => by simp only [contains_function]; exact trb_contains_function h
  | _, _, _, _, .map h hd _ => by
    simp only [contains_function]; rw [trm_contains_function h, tr_contains_function hd]
  | _, _, _, _, .mapS (xs := xs) (ys := ys) hK h hd _ => by
    simp only [contains_function]
    have hd := tr_contains_function hd
    -- the entries of each class of keys are related, given the defaults
    have hc := fun κ => trc_contains_function (h κ) hK hd
    have key : ∀ {xs ys : List MapEntry} {d d' : Value},
        (∀ κ, (any_contains_function_map (clsE κ xs) || contains_function d) =
          (any_contains_function_map (clsE κ ys) || contains_function d')) → contains_function d = contains_function d' →
        (any_contains_function_map xs || contains_function d) = true →
          (any_contains_function_map ys || contains_function d') = true := by
      intro xs ys d d' hc hd h
      rw [Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · obtain ⟨k, v, hm, hkv⟩ := any_contains_function_map_iff.mp h
        have hm : MapEntry.MapEntry k v ∈ clsE (eqKey k) xs := by
          simp only [clsE]; exact List.mem_filter.mpr ⟨hm, by simp [entryKey]⟩
        have h1 := hc (eqKey k)
        rw [any_contains_function_map_iff.mpr ⟨k, v, hm, hkv⟩, Bool.true_or, eq_comm, Bool.or_eq_true] at h1
        refine h1.imp (fun h1 => ?_) id
        obtain ⟨k', v', hm', h'⟩ := any_contains_function_map_iff.mp h1
        exact any_contains_function_map_iff.mpr ⟨k', v', (List.mem_filter.mp hm').1, h'⟩
      · exact .inr (hd ▸ h)
    rw [Bool.eq_iff_iff]
    exact ⟨key hc hd, key (fun κ => (hc κ).symm) hd.symm⟩
  | _, _, _, _, .refine h => tr_contains_function h
  | _, _, _, _, .perm hT ha hb _ => by rw [fo_no_closure hT ha, fo_no_closure hT hb]

theorem trl_contains_function : ∀ {l : Leaf} {Ts : List Ty} {xs ys : List Value}, TRLq Ws P l Ts xs ys →
    any_contains_function xs = any_contains_function ys
  | _, _, _, _, .nil => rfl
  | _, _, _, _, .cons h t => by
    simp only [any_contains_function]; rw [tr_contains_function h, trl_contains_function t]

theorem tre_contains_function : ∀ {l : Leaf} {T : Ty} {xs ys : List Value}, TREq Ws P l T xs ys →
    any_contains_function xs = any_contains_function ys
  | _, _, _, _, .nil => rfl
  | _, _, _, _, .cons h t => by
    simp only [any_contains_function]; rw [tr_contains_function h, tre_contains_function t]

theorem tre_contains_function_zip : ∀ {l : Leaf} {T : Ty} {xs ys : List Value}, TREq Ws P l T xs ys →
    ∀ p ∈ xs.zip ys, contains_function p.1 = contains_function p.2
  | _, _, _, _, .nil, _, hp => by simp at hp
  | _, _, _, _, .cons h t, p, hp => by
    rw [List.zip_cons_cons] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact tr_contains_function h
    · exact tre_contains_function_zip t p hp

theorem trb_contains_function : ∀ {l : Leaf} {T : Ty} {xs ys : List BagEntry}, TRBq Ws P l T xs ys →
    any_contains_function_bag xs = any_contains_function_bag ys
  | _, _, _, _, .nil => rfl
  | _, _, _, _, .cons h t => by
    simp only [any_contains_function_bag]; rw [tr_contains_function h, trb_contains_function t]

theorem trm_contains_function : ∀ {l : Leaf} {K V : Ty} {xs ys : List MapEntry}, TRMq Ws P l K V xs ys →
    any_contains_function_map xs = any_contains_function_map ys
  | _, _, _, _, _, .nil => rfl
  | _, _, _, _, _, .cons h hv t => by
    simp only [any_contains_function_map]
    rw [tr_contains_function h, tr_contains_function hv, trm_contains_function t]

theorem trc_contains_function : ∀ {l : Leaf} {K V : Ty} {d d' : Value} {xs ys : List MapEntry},
    TRCq Ws P l K V d d' xs ys → foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true →
    contains_function d = contains_function d' →
    (any_contains_function_map xs || contains_function d) = (any_contains_function_map ys || contains_function d')
  | _, _, _, _, _, _, _, .same h, _, hd => by rw [trm_contains_function h, hd]
  | _, _, _, _, _, _, _, .left _ hk h, hK, hd => by
    simp [any_contains_function_map, fo_no_closure hK hk, tr_contains_function h, hd]
  | _, _, _, _, _, _, _, .right _ hk h, hK, hd => by
    simp [any_contains_function_map, fo_no_closure hK hk, ← tr_contains_function h, hd]
end

end Rel

end Inox.Joined
