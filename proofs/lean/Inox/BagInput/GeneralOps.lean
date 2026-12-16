/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.BagInput.GeneralSim

/-!
# Generalized bag input soundness: Value operations and unguarded evaluation simulation

Stage A foundational lemmas for the generalized bag encoding:
1. Structural destructors and environment helpers for `ValRel`, `TenvMatchRel`, and `EnvRelFor`.
2. Bag, Set, Map, Tuple, ADT, and custom equality (`value_eq`) correspondence under `ValRel`.
3. Forward (`R0 -> Re`) and backward (`Re -> R0`) unguarded evaluation simulation
   (`eval`, `call`, `apply`, `value_eq` with `guarded = false`).
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Inox.BagInput.General

open Inox.Semantics
open Inox.Simplified
open Inox.Bags
open Inox.Truth
open Inox.FMono
open Inox.Local
open Inox.Joined
open Classical

section Helpers

variable {O : Oracle} {N : BagNames} {inv bi eq b1 b2 : Semantics.Id} {R0 Re : InputRead}

/-! ### Section 1: `TenvMatchRel`, `checkMatch*`, and `ValRel` constructors/destructors -/

lemma tenvBound_of_tenvMatchRel (hO : O.Sound) {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {tparamsOpt : Option (List Semantics.Id)} {rk rfo : List Semantics.Id}
    {etys0 etys1 : List TypeBinding}
    (hTM : TenvMatchRel O hG tparamsOpt rk rfo etys0 etys1) :
    TenvBound O hG tparamsOpt rk rfo etys0 :=
  tenvMatchRel_to_tenvBound hO hTM

lemma eraseTenvRel_of_tenvMatchRel (hO : O.Sound)
    {tparamsOpt : Option (List Semantics.Id)} {rk rfo : List Semantics.Id}
    {etys0 etys1 : List TypeBinding}
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    (hTM : TenvMatchRel O hG tparamsOpt rk rfo etys0 etys1) :
    EraseTenvRel O N etys0 etys1 :=
  tenvMatchRel_to_eraseTenvRel hO hTM

lemma resolve_encTy_of_checkMatchTy (hO : O.Sound) (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    {tparamsOpt : Option (List Semantics.Id)} {rk rfo ck cfo : List Semantics.Id}
    {etys0 etys1 : List TypeBinding}
    {n : Nat} {env : List (Semantics.Id × Ty)} {T0 T1 : Ty}
    (_hk : ∀ a ∈ ck, a ∈ rk) (_hf : ∀ a ∈ cfo, a ∈ rfo)
    (hTM : TenvMatchRel O hG tparamsOpt rk rfo etys0 etys1)
    (hcm : checkMatchTy { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n env T0 T1 = true) :
    erase (O.resolve etys1 T1) = encTy N (erase (O.resolve etys0 T0)) :=
  erase_resolve_encTy_req_of_checkMatchTy hO hG
    (tenvMatchRel_to_eraseTenvRel hO hTM) hcm

lemma resolve_all_encTy_of_checkMatchTys (hO : O.Sound) (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    {tparamsOpt : Option (List Semantics.Id)} {rk rfo ck cfo : List Semantics.Id}
    {etys0 etys1 : List TypeBinding}
    {n : Nat} {env : List (Semantics.Id × Ty)}
    (hk : ∀ a ∈ ck, a ∈ rk) (hf : ∀ a ∈ cfo, a ∈ rfo)
    (hTM : TenvMatchRel O hG tparamsOpt rk rfo etys0 etys1) :
    ∀ (ts0 ts1 : List Ty),
      checkMatchTys { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n env ts0 ts1 = true →
      erase_all (O.resolve_all etys1 ts1) = encTys N (erase_all (O.resolve_all etys0 ts0))
  | [], [], _ => by
    rw [hO.resolve_all, hO.resolve_all]; rfl
  | t0 :: ts0, t1 :: ts1, hcm => by
    simp only [checkMatchTys, Bool.and_eq_true] at hcm
    rw [hO.resolve_all, hO.resolve_all]
    simp only [erase_all, encTys, List.cons.injEq]
    exact ⟨resolve_encTy_of_checkMatchTy hO hG hk hf hTM hcm.1,
      resolve_all_encTy_of_checkMatchTys hO hG hk hf hTM ts0 ts1 hcm.2⟩
  | [], _ :: _, hcm => by simp [checkMatchTys] at hcm
  | _ :: _, [], hcm => by simp [checkMatchTys] at hcm

lemma checkMatchParams_length {ctx : MatchCtx} {tparamsOpt : Option (List Semantics.Id)}
    {n : Nat} : ∀ {env : List (Semantics.Id × Ty)} (ps0 ps1 : List Param)
      {envOut : List (Semantics.Id × Ty)},
      checkMatchParams ctx tparamsOpt n env ps0 ps1 = some envOut → ps0.length = ps1.length
  | _, [], [], _, _ => rfl
  | _, .Param x0 t0 :: ps0, .Param x1 t1 :: ps1, envOut, h => by
    simp only [checkMatchParams] at h
    split at h
    · exact congrArg Nat.succ (checkMatchParams_length ps0 ps1 h)
    · cases h
  | _, [], _ :: _, _, h => by simp [checkMatchParams] at h
  | _, _ :: _, [], _, h => by simp [checkMatchParams] at h

lemma checkMatchParams_ids {ctx : MatchCtx} {tparamsOpt : Option (List Semantics.Id)}
    {n : Nat} : ∀ {env : List (Semantics.Id × Ty)} (ps0 ps1 : List Param)
      {envOut : List (Semantics.Id × Ty)},
      checkMatchParams ctx tparamsOpt n env ps0 ps1 = some envOut →
      param_ids ps0 = param_ids ps1
  | _, [], [], _, _ => rfl
  | _, .Param x0 t0 :: ps0, .Param x1 t1 :: ps1, envOut, h => by
    simp only [checkMatchParams] at h
    split at h
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      simp only [param_ids, hc.1, List.cons.injEq, true_and]
      exact checkMatchParams_ids ps0 ps1 h
    · cases h
  | _, [], _ :: _, _, h => by simp [checkMatchParams] at h
  | _, _ :: _, [], _, h => by simp [checkMatchParams] at h

lemma tpsAllowed_mono_req {tparamsOpt : Option (List Semantics.Id)}
    {rk1 rk2 allBound : List Semantics.Id} (hsub : ∀ a ∈ rk1, a ∈ rk2) {T : Ty}
    (h : tpsAllowed tparamsOpt rk1 allBound T = true) :
    tpsAllowed tparamsOpt rk2 allBound T = true := by
  cases tparamsOpt with
  | none => exact h
  | some tps =>
    simp only [tpsAllowed, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
    intro a ha
    rcases h a ha with h1 | h2
    · exact Or.inl (h1.elim (fun hmem => Or.inl (hsub a hmem)) (fun hnot => Or.inr hnot))
    · exact Or.inr h2

lemma flaggedReqOk_mono_req {tparamsOpt : Option (List Semantics.Id)}
    {rk1 rk2 allBound : List Semantics.Id} (hsub : ∀ a ∈ rk1, a ∈ rk2)
    {fl : List Bool} {tps : List Ty}
    (h : flaggedReqOk tparamsOpt rk1 allBound fl tps = true) :
    flaggedReqOk tparamsOpt rk2 allBound fl tps = true := by
  simp only [flaggedReqOk, List.all_eq_true] at h ⊢
  intro p hp
  have h1 := h p hp
  rcases p with ⟨b, t⟩
  dsimp only at h1 ⊢
  cases b
  · rfl
  · exact tpsAllowed_mono_req hsub h1

lemma valRel_of_noBagKey_eq (hO : O.Sound) {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {T : Ty} {v0 v1 : Value}
    (hnb : noBagKeyTy (lookupSortKey hG.keySorts) T = true)
    (hv : ValRel O hG T v0 v1) : v0 = v1 :=
  valRel_noBagKey_eq hO hnb hv

lemma valRel_bool_intro {hG : CheckedGen N inv bi eq b1 b2 R0 Re} (b : Bool) :
    ValRel O hG .BooleanType (.BoolV b) (.BoolV b) := by
  simp only [ValRel]

lemma valRel_int_intro {hG : CheckedGen N inv bi eq b1 b2 R0 Re} (i : Int) :
    ValRel O hG .IntegerType (.IntV i) (.IntV i) := by
  simp only [ValRel]

lemma valRel_unit_intro {hG : CheckedGen N inv bi eq b1 b2 R0 Re} :
    ValRel O hG .UnitType .UnitV .UnitV := by
  simp only [ValRel]

lemma valRel_char_intro {hG : CheckedGen N inv bi eq b1 b2 R0 Re} {c : Int}
    (hc : 0 ≤ c ∧ c < 65536) :
    ValRel O hG .CharType (.CharV c) (.CharV c) := by
  simp only [ValRel, hc.1, hc.2, and_self]

lemma valRel_real_intro {hG : CheckedGen N inv bi eq b1 b2 R0 Re} {n d : Int}
    (hd : 0 < d ∧ gcd (Semantics.abs n) d = 1) :
    ValRel O hG .RealType (.RealV n d) (.RealV n d) := by
  simp only [ValRel, hd.1, hd.2, and_self]

lemma valRel_string_intro {hG : CheckedGen N inv bi eq b1 b2 R0 Re} {cs : List Int}
    (hcs : valid_chars cs = true) :
    ValRel O hG .StringType (.StringV cs) (.StringV cs) := by
  simp only [ValRel, hcs, and_self]

lemma valRel_bv_intro {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {s : Bool} {w x : Int}
    (hbv : 0 < w ∧ 0 ≤ x ∧ x < pow2 w) :
    ValRel O hG (.BVType s w) (.BVV s w x) (.BVV s w x) := by
  rw [ValRel.eq_def]
  exact ⟨rfl, rfl, rfl, rfl, rfl, hbv.1, hbv.2.1, hbv.2.2⟩

lemma valRel_fp_intro {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {e s x : Int}
    (hfp : 0 ≤ e + s ∧ 0 ≤ x ∧ x < pow2 (e + s) ∧ x = fp_canonical e s x) :
    ValRel O hG (.FPType e s) (.FPV e s x) (.FPV e s x) := by
  rw [ValRel.eq_def]
  exact ⟨rfl, rfl, rfl, rfl, rfl, hfp.1, hfp.2.1, hfp.2.2.1, hfp.2.2.2⟩

lemma valRel_rm_intro {hG : CheckedGen N inv bi eq b1 b2 R0 Re} (m : RoundingMode) :
    ValRel O hG .RoundingModeType (.RoundingModeV m) (.RoundingModeV m) := by
  rw [ValRel.eq_def]

lemma valRel_tparam_intro {hG : CheckedGen N inv bi eq b1 b2 R0 Re} (a : Semantics.Id) (i : Int) :
    ValRel O hG (.TypeParameter a) (.IntV i) (.IntV i) := by
  rw [ValRel.eq_def]

lemma valRel_prop_bool_intro {hG : CheckedGen N inv bi eq b1 b2 R0 Re} (b : Bool) :
    ValRel O hG .PropType (.BoolV b) (.BoolV b) := by
  rw [ValRel.eq_def]

lemma valRel_tuple_intro {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {ts0 : List Ty} {vs0 vs1 : List Value}
    (h0 : ts0.length = vs0.length) (h1 : vs0.length = vs1.length)
    (hrel : ∀ (i : Nat) (hi0 : i < vs0.length) (hi1 : i < vs1.length) (hit : i < ts0.length),
      ValRel O hG ts0[i] vs0[i] vs1[i]) :
    ValRel O hG (.TupleType ts0) (.TupleV vs0) (.TupleV vs1) := by
  rw [ValRel.eq_def]; exact ⟨h0, h1, hrel⟩

lemma valRel_set_intro {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {u0 b0 b1_v : Ty} {xs0 xs1 : List Value}
    (hb0 : erase b0 = u0) (hb1 : erase b1_v = encTy N u0)
    (hlen : xs0.length = xs1.length)
    (hrel : ∀ (i : Nat) (h0 : i < xs0.length) (h1 : i < xs1.length),
      ValRel O hG u0 xs0[i] xs1[i]) :
    ValRel O hG (.SetType u0) (.SetV b0 xs0) (.SetV b1_v xs1) := by
  rw [ValRel.eq_def]; exact ⟨hb0, hb1, hlen, hrel⟩

lemma valRel_map_intro {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {k0 v0 kt0 vt0 kt1 vt1 : Ty} {es0 es1 : List MapEntry} {d0 d1 : Value}
    (hkt0 : erase kt0 = k0) (hvt0 : erase vt0 = v0)
    (hkt1 : erase kt1 = encTy N k0) (hvt1 : erase vt1 = encTy N v0)
    (hd : ValRel O hG v0 d0 d1)
    (hlen : es0.length = es1.length)
    (hrel : ∀ (i : Nat) (h0 : i < es0.length) (h1 : i < es1.length),
      ValRel O hG k0 (mapEntryK es0[i]) (mapEntryK es1[i]) ∧
        ValRel O hG v0 (mapEntryV es0[i]) (mapEntryV es1[i])) :
    ValRel O hG (.MapType k0 v0) (.MapV kt0 vt0 es0 d0) (.MapV kt1 vt1 es1 d1) := by
  rw [ValRel.eq_def]; exact ⟨hkt0, hvt0, hkt1, hvt1, hd, hlen, hrel⟩

lemma valRel_bag_intro {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {u0 t0 : Ty} {xs0 : List BagEntry} {v1 : Value}
    (hnb : noBagKeyTy (lookupSortKey hG.keySorts) u0 = true)
    (ht0 : erase t0 = u0)
    (hcan0 : Canon valEq (KeyVal R0.ctors R0.sorts u0) xs0)
    (ys0 : List BagEntry) (hcan1 : Canon valEq (KeyVal Re.ctors Re.sorts u0) ys0)
    (henc : Enc O Re.program N (KeyVal Re.ctors Re.sorts u0) valEq ys0 v1)
    (hmult : ∀ w, KeyVal R0.ctors R0.sorts u0 w → mult valEq xs0 w = mult valEq ys0 w) :
    ValRel O hG (.BagType u0) (.BagV t0 xs0) v1 := by
  rw [ValRel.eq_def]
  exact ⟨hnb, ht0, hcan0, ys0, hcan1, henc, hmult⟩

lemma valRel_adt_intro {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {s c : Semantics.Id} {args0 : List Ty} {vs0 vs1 : List Value}
    {stps : List Semantics.Id} {si0 se0 : Option Semantics.Id} {fs0 : List Param}
    (hs : lookup_sort R0.sorts s = .Ok (.Sort s stps si0 se0))
    (hc : lookup_ctor R0.ctors c = .Ok (.Constructor c s fs0))
    (hsl : stps.length = args0.length)
    (hvl0 : vs0.length = fs0.length) (hvl1 : vs1.length = fs0.length)
    (hrel : ∀ (i : Nat) (h0 : i < vs0.length) (h1 : i < vs1.length) (hf : i < fs0.length),
      have F := match fs0[i] with | .Param _ T => T
      ValRel O hG (erase (O.resolve (bind_types stps args0 []) F)) vs0[i] vs1[i]) :
    ValRel O hG (.ADTType s args0) (.ADTV c args0 vs0) (.ADTV c (encTys N args0) vs1) := by
  rw [ValRel.eq_def]
  exact ⟨rfl, rfl, rfl, stps, si0, se0, fs0, hs, hc, hsl, hvl0, hvl1, hrel⟩

lemma valRel_char_of {hG : CheckedGen N inv bi eq b1 b2 R0 Re} {v0 v1 : Value}
    (h : ValRel O hG .CharType v0 v1) :
    ∃ c, v0 = .CharV c ∧ v1 = .CharV c ∧ 0 ≤ c ∧ c < 65536 := by
  rw [ValRel.eq_def] at h
  cases v0 <;> cases v1 <;> simp only at h
  · exact ⟨_, rfl, congrArg Value.CharV h.1.symm, h.2⟩
  all_goals exact False.elim h

lemma valRel_real_of {hG : CheckedGen N inv bi eq b1 b2 R0 Re} {v0 v1 : Value}
    (h : ValRel O hG .RealType v0 v1) :
    ∃ n d, v0 = .RealV n d ∧ v1 = .RealV n d ∧ 0 < d ∧ gcd (Semantics.abs n) d = 1 := by
  rw [ValRel.eq_def] at h
  cases v0 <;> cases v1 <;> simp only at h
  · rcases h with ⟨rfl, rfl, hd, hg⟩; exact ⟨_, _, rfl, rfl, hd, hg⟩
  all_goals exact False.elim h

lemma valRel_bv_of {hG : CheckedGen N inv bi eq b1 b2 R0 Re} {s0 : Bool} {w0 : Int} {v0 v1 : Value}
    (h : ValRel O hG (.BVType s0 w0) v0 v1) :
    ∃ x, v0 = .BVV s0 w0 x ∧ v1 = .BVV s0 w0 x ∧ 0 < w0 ∧ 0 ≤ x ∧ x < pow2 w0 := by
  rw [ValRel.eq_def] at h
  cases v0 <;> cases v1 <;> simp only at h
  · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, hw, hx0, hxp⟩
    exact ⟨_, rfl, rfl, hw, hx0, hxp⟩
  all_goals exact False.elim h

lemma valRel_fp_of {hG : CheckedGen N inv bi eq b1 b2 R0 Re} {e0 s0 : Int} {v0 v1 : Value}
    (h : ValRel O hG (.FPType e0 s0) v0 v1) :
    ∃ x, v0 = .FPV e0 s0 x ∧ v1 = .FPV e0 s0 x ∧
      0 ≤ e0 + s0 ∧ 0 ≤ x ∧ x < pow2 (e0 + s0) ∧ x = fp_canonical e0 s0 x := by
  rw [ValRel.eq_def] at h
  cases v0 <;> cases v1 <;> simp only at h
  · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, hes, hx0, hxp, hcan⟩
    exact ⟨_, rfl, rfl, hes, hx0, hxp, hcan⟩
  all_goals exact False.elim h

lemma valRel_rm_of {hG : CheckedGen N inv bi eq b1 b2 R0 Re} {v0 v1 : Value}
    (h : ValRel O hG .RoundingModeType v0 v1) :
    ∃ m, v0 = .RoundingModeV m ∧ v1 = .RoundingModeV m := by
  rw [ValRel.eq_def] at h
  cases v0 <;> cases v1 <;> simp only at h
  · exact ⟨_, rfl, congrArg Value.RoundingModeV h.symm⟩
  all_goals exact False.elim h

lemma valRel_unit_of {hG : CheckedGen N inv bi eq b1 b2 R0 Re} {v0 v1 : Value}
    (h : ValRel O hG .UnitType v0 v1) :
    v0 = .UnitV ∧ v1 = .UnitV := by
  rw [ValRel.eq_def] at h
  cases v0 <;> cases v1 <;> simp only at h
  · exact ⟨rfl, rfl⟩
  all_goals exact False.elim h

lemma valRel_tparam_of {hG : CheckedGen N inv bi eq b1 b2 R0 Re} {a : Semantics.Id}
    {v0 v1 : Value} (h : ValRel O hG (.TypeParameter a) v0 v1) :
    ∃ i, v0 = .IntV i ∧ v1 = .IntV i := by
  rw [ValRel.eq_def] at h
  cases v0 <;> cases v1 <;> simp only at h
  · exact ⟨_, rfl, congrArg Value.IntV h.symm⟩
  all_goals exact False.elim h

lemma valRel_prop_of {hG : CheckedGen N inv bi eq b1 b2 R0 Re} {v0 v1 : Value}
    (h : ValRel O hG .PropType v0 v1) :
    (∃ b, v0 = .BoolV b ∧ v1 = .BoolV b) ∨
      (∃ t0 penv0 t1 penv1, v0 = .PropV t0 penv0 ∧ v1 = .PropV t1 penv1) := by
  rw [ValRel.eq_def] at h
  cases v0 <;> cases v1 <;> simp only at h
  · exact Or.inl ⟨_, rfl, congrArg Value.BoolV h.symm⟩
  · exact Or.inr ⟨_, _, _, _, rfl, rfl⟩
  all_goals exact False.elim h


/-! ### Section 2: Fuel monotonicity & `O.value_eq` / collection operations -/

lemma value_eq_mono (hO : O.Sound) {P : Program} {n m : Int} (hnm : n ≤ m)
    {a b : Value} {r : Bool} (h : O.value_eq P n a b = .Ok r) :
    O.value_eq P m a b = .Ok r :=
  (Inox.Bridge.value_eq_mono_all hO hnm a b).ok h

lemma values_eq_mono (hO : O.Sound) {P : Program} {n m : Int} (hnm : n ≤ m) :
    ∀ {xs ys : List Value} {r : Bool}, O.values_eq P n xs ys = .Ok r →
      O.values_eq P m xs ys = .Ok r
  | [], [], _, h => by rw [hO.values_eq] at h ⊢; exact h
  | [], _ :: _, _, h => by rw [hO.values_eq] at h ⊢; exact h
  | _ :: _, [], _, h => by rw [hO.values_eq] at h ⊢; exact h
  | x :: xs, y :: ys, r, h => by
    rw [hO.values_eq] at h ⊢
    dsimp only at h ⊢
    cases hv : O.value_eq P n x y with
    | Stuck => rw [hv] at h; cases h
    | OutOfFuel => rw [hv] at h; cases h
    | Ok same =>
      rw [hv] at h
      rw [value_eq_mono hO hnm hv]
      dsimp only at h ⊢
      cases same
      · exact h
      · exact values_eq_mono hO hnm h

lemma set_contains_mono (hO : O.Sound) {P : Program} {n m : Int} (hnm : n ≤ m) :
    ∀ {xs : List Value} {v : Value} {r : Bool}, O.set_contains P n xs v = .Ok r →
      O.set_contains P m xs v = .Ok r
  | [], _, _, h => by rw [hO.set_contains] at h ⊢; exact h
  | x :: xs, v, r, h => by
    rw [hO.set_contains] at h ⊢
    dsimp only at h ⊢
    cases hv : O.value_eq P n x v with
    | Stuck => rw [hv] at h; cases h
    | OutOfFuel => rw [hv] at h; cases h
    | Ok same =>
      rw [hv] at h
      rw [value_eq_mono hO hnm hv]
      dsimp only at h ⊢
      cases same
      · exact set_contains_mono hO hnm h
      · exact h

lemma subset_mono (hO : O.Sound) {P : Program} {n m : Int} (hnm : n ≤ m) :
    ∀ {xs ys : List Value} {r : Bool}, O.subset P n xs ys = .Ok r →
      O.subset P m xs ys = .Ok r
  | [], _, _, h => by rw [hO.subset] at h ⊢; exact h
  | x :: xs, ys, r, h => by
    rw [hO.subset] at h ⊢
    dsimp only at h ⊢
    cases hv : O.set_contains P n ys x with
    | Stuck => rw [hv] at h; cases h
    | OutOfFuel => rw [hv] at h; cases h
    | Ok in_ =>
      rw [hv] at h
      rw [set_contains_mono hO hnm hv]
      dsimp only at h ⊢
      cases in_
      · exact h
      · exact subset_mono hO hnm h

lemma distinct_values_mono (hO : O.Sound) {P : Program} {n m : Int} (hnm : n ≤ m) :
    ∀ {xs : List Value} {r : Bool}, distinct_values O P n xs = .Ok r →
      distinct_values O P m xs = .Ok r
  | [], _, h => by simpa [distinct_values] using h
  | x :: xs, r, h => by
    simp only [distinct_values] at h ⊢
    cases hv : O.set_contains P n xs x with
    | Stuck => rw [hv] at h; cases h
    | OutOfFuel => rw [hv] at h; cases h
    | Ok in_ =>
      rw [hv] at h
      rw [set_contains_mono hO hnm hv]
      dsimp only at h ⊢
      cases in_
      · exact distinct_values_mono hO hnm h
      · exact h

lemma map_get_mono (hO : O.Sound) {P : Program} {n m : Int} (hnm : n ≤ m) :
    ∀ {xs : List MapEntry} {k d v : Value}, O.map_get P n xs k d = .Ok v →
      O.map_get P m xs k d = .Ok v
  | [], _, _, _, h => by rw [hO.map_get] at h ⊢; exact h
  | .MapEntry x w :: xs, k, d, v, h => by
    rw [hO.map_get] at h ⊢
    dsimp only at h ⊢
    cases hv : O.value_eq P n x k with
    | Stuck => rw [hv] at h; cases h
    | OutOfFuel => rw [hv] at h; cases h
    | Ok same =>
      rw [hv] at h
      rw [value_eq_mono hO hnm hv]
      dsimp only at h ⊢
      cases same
      · exact map_get_mono hO hnm h
      · exact h

lemma map_remove_mono (hO : O.Sound) {P : Program} {n m : Int} (hnm : n ≤ m) :
    ∀ {xs ys : List MapEntry} {k : Value}, map_remove O P n xs k = .Ok ys →
      map_remove O P m xs k = .Ok ys
  | [], _, _, h => by simpa [map_remove] using h
  | .MapEntry x w :: xs, ys, k, h => by
    simp only [map_remove] at h ⊢
    cases hv : O.value_eq P n x k with
    | Stuck => rw [hv] at h; cases h
    | OutOfFuel => rw [hv] at h; cases h
    | Ok same =>
      rw [hv] at h
      rw [value_eq_mono hO hnm hv]
      dsimp only at h ⊢
      cases same
      · cases hr : map_remove O P n xs k with
        | Stuck => rw [hr] at h; cases h
        | OutOfFuel => rw [hr] at h; cases h
        | Ok zs =>
          rw [hr] at h
          rw [map_remove_mono hO hnm hr]
          exact h
      · exact h

lemma map_put_mono (hO : O.Sound) {P : Program} {n m : Int} (hnm : n ≤ m)
    {xs ys : List MapEntry} {k v : Value} (h : map_put O P n xs k v = .Ok ys) :
    map_put O P m xs k v = .Ok ys := by
  simp only [map_put] at h ⊢
  cases hr : map_remove O P n xs k with
  | Stuck => rw [hr] at h; cases h
  | OutOfFuel => rw [hr] at h; cases h
  | Ok zs =>
    rw [hr] at h
    rw [map_remove_mono hO hnm hr]
    exact h

lemma map_without_mono (hO : O.Sound) {P : Program} {n m : Int} (hnm : n ≤ m) :
    ∀ {xs ys : List MapEntry} {ks : List Value}, map_without O P n xs ks = .Ok ys →
      map_without O P m xs ks = .Ok ys
  | [], _, _, h => by simpa [map_without] using h
  | .MapEntry k v :: xs, ys, ks, h => by
    simp only [map_without] at h ⊢
    cases hc : O.set_contains P n ks k with
    | Stuck => rw [hc] at h; cases h
    | OutOfFuel => rw [hc] at h; cases h
    | Ok in_ =>
      rw [hc] at h
      rw [set_contains_mono hO hnm hc]
      dsimp only at h ⊢
      cases hw : map_without O P n xs ks with
      | Stuck => rw [hw] at h; cases h
      | OutOfFuel => rw [hw] at h; cases h
      | Ok zs =>
        rw [hw] at h
        rw [map_without_mono hO hnm hw]
        exact h

lemma map_take_mono (hO : O.Sound) {P : Program} {n m : Int} (hnm : n ≤ m) :
    ∀ {acc ys xs : List MapEntry} {ks : List Value} {d : Value},
      map_take O P n acc ks xs d = .Ok ys →
      map_take O P m acc ks xs d = .Ok ys
  | _, _, _, [], _, h => by simpa [map_take] using h
  | acc, ys, xs, k :: ks, d, h => by
    simp only [map_take] at h ⊢
    cases hg : O.map_get P n xs k d with
    | Stuck => rw [hg] at h; cases h
    | OutOfFuel => rw [hg] at h; cases h
    | Ok v =>
      rw [hg] at h
      rw [map_get_mono hO hnm hg]
      dsimp only at h ⊢
      cases hp : map_put O P n acc k v with
      | Stuck => rw [hp] at h; cases h
      | OutOfFuel => rw [hp] at h; cases h
      | Ok acc2 =>
        rw [hp] at h
        rw [map_put_mono hO hnm hp]
        exact map_take_mono hO hnm h

lemma same_entries_mono (hO : O.Sound) {P : Program} {n m : Int} (hnm : n ≤ m) :
    ∀ {ks xs ys : List MapEntry} {d e : Value} {r : Bool},
      O.same_entries P n ks xs d ys e = .Ok r →
      O.same_entries P m ks xs d ys e = .Ok r
  | [], _, _, _, _, _, h => by rw [hO.same_entries] at h ⊢; exact h
  | .MapEntry k _ :: ks, xs, ys, d, e, r, h => by
    rw [hO.same_entries] at h ⊢
    dsimp only at h ⊢
    cases ha : O.map_get P n xs k d with
    | Stuck => rw [ha] at h; cases h
    | OutOfFuel => rw [ha] at h; cases h
    | Ok a =>
      rw [ha] at h
      rw [map_get_mono hO hnm ha]
      dsimp only at h ⊢
      cases hb : O.map_get P n ys k e with
      | Stuck => rw [hb] at h; cases h
      | OutOfFuel => rw [hb] at h; cases h
      | Ok b =>
        rw [hb] at h
        rw [map_get_mono hO hnm hb]
        dsimp only at h ⊢
        cases hv : O.value_eq P n a b with
        | Stuck => rw [hv] at h; cases h
        | OutOfFuel => rw [hv] at h; cases h
        | Ok same =>
          rw [hv] at h
          rw [value_eq_mono hO hnm hv]
          dsimp only at h ⊢
          cases same
          · exact h
          · exact same_entries_mono hO hnm h

lemma set_insert_mono (hO : O.Sound) {P : Program} {n m : Int} (hnm : n ≤ m)
    {xs ys : List Value} {v : Value} (h : set_insert O P n xs v = .Ok ys) :
    set_insert O P m xs v = .Ok ys := by
  simp only [set_insert] at h ⊢
  by_cases hc : has_closure v = true
  · simp [hc] at h ⊢; exact h
  · simp only [hc, Bool.false_eq_true, ↓reduceDIte] at h ⊢
    cases hs : O.set_contains P n xs v with
    | Stuck => rw [hs] at h; cases h
    | OutOfFuel => rw [hs] at h; cases h
    | Ok in_ =>
      rw [hs] at h
      rw [set_contains_mono hO hnm hs]
      exact h

lemma set_insert_all_mono (hO : O.Sound) {P : Program} {n m : Int} (hnm : n ≤ m) :
    ∀ {xs ys vs : List Value}, set_insert_all O P n xs vs = .Ok ys →
      set_insert_all O P m xs vs = .Ok ys
  | _, _, [], h => by simpa [set_insert_all] using h
  | xs, ys, v :: vs, h => by
    simp only [set_insert_all] at h ⊢
    cases hi : set_insert O P n xs v with
    | Stuck => rw [hi] at h; cases h
    | OutOfFuel => rw [hi] at h; cases h
    | Ok zs =>
      rw [hi] at h
      rw [set_insert_mono hO hnm hi]
      exact set_insert_all_mono hO hnm h

lemma set_filter_mono (hO : O.Sound) {P : Program} {n m : Int} (hnm : n ≤ m) :
    ∀ {xs ys zs : List Value} {keep : Bool}, set_filter O P n xs ys keep = .Ok zs →
      set_filter O P m xs ys keep = .Ok zs
  | [], _, _, _, h => by simpa [set_filter] using h
  | x :: xs, ys, zs, keep, h => by
    simp only [set_filter] at h ⊢
    cases hc : O.set_contains P n ys x with
    | Stuck => rw [hc] at h; cases h
    | OutOfFuel => rw [hc] at h; cases h
    | Ok in_ =>
      rw [hc] at h
      rw [set_contains_mono hO hnm hc]
      dsimp only at h ⊢
      cases hf : set_filter O P n xs ys keep with
      | Stuck => rw [hf] at h; cases h
      | OutOfFuel => rw [hf] at h; cases h
      | Ok rest =>
        rw [hf] at h
        rw [set_filter_mono hO hnm hf]
        exact h

lemma values_eq_fwd (hO : O.Sound) {P0 P1 : Program} {R : Value → Value → Prop}
    (hve : ∀ a0 a1 b0 b1, R a0 a1 → R b0 b1 → ∀ n0 r,
      O.value_eq P0 n0 a0 b0 = .Ok r → ∃ n1, O.value_eq P1 n1 a1 b1 = .Ok r) :
    ∀ {xs0 xs1 ys0 ys1 : List Value},
      List.Forall₂ R xs0 xs1 → List.Forall₂ R ys0 ys1 →
      ∀ n0 r, O.values_eq P0 n0 xs0 ys0 = .Ok r →
        ∃ n1, O.values_eq P1 n1 xs1 ys1 = .Ok r
  | [], [], [], [], .nil, .nil, n0, r, h => by
    rw [hO.values_eq] at h; cases h; exact ⟨0, by rw [hO.values_eq]⟩
  | [], [], _ :: _, _ :: _, .nil, .cons _ _, n0, r, h => by
    rw [hO.values_eq] at h; cases h; exact ⟨0, by rw [hO.values_eq]⟩
  | _ :: _, _ :: _, [], [], .cons _ _, .nil, n0, r, h => by
    rw [hO.values_eq] at h; cases h; exact ⟨0, by rw [hO.values_eq]⟩
  | x0 :: xs0, x1 :: xs1, y0 :: ys0, y1 :: ys1, .cons hx hxs, .cons hy hys, n0, r, h => by
    rw [hO.values_eq] at h
    dsimp only at h
    cases hv : O.value_eq P0 n0 x0 y0 with
    | Stuck => rw [hv] at h; cases h
    | OutOfFuel => rw [hv] at h; cases h
    | Ok same =>
      rw [hv] at h
      dsimp only at h
      obtain ⟨n1a, h1a⟩ := hve x0 x1 y0 y1 hx hy n0 same hv
      cases same
      · cases h
        exact ⟨n1a, by rw [hO.values_eq]; dsimp only; rw [h1a]; rfl⟩
      · obtain ⟨n1b, h1b⟩ := values_eq_fwd hO hve hxs hys n0 r h
        refine ⟨max n1a n1b, ?_⟩
        rw [hO.values_eq]
        dsimp only
        rw [value_eq_mono hO (le_max_left n1a n1b) h1a]
        dsimp only
        exact values_eq_mono hO (le_max_right n1a n1b) h1b

lemma set_contains_fwd (hO : O.Sound) {P0 P1 : Program} {R : Value → Value → Prop}
    (hve : ∀ a0 a1 b0 b1, R a0 a1 → R b0 b1 → ∀ n0 r,
      O.value_eq P0 n0 a0 b0 = .Ok r → ∃ n1, O.value_eq P1 n1 a1 b1 = .Ok r) :
    ∀ {xs0 xs1 : List Value} {v0 v1 : Value},
      List.Forall₂ R xs0 xs1 → R v0 v1 →
      ∀ n0 r, O.set_contains P0 n0 xs0 v0 = .Ok r →
        ∃ n1, O.set_contains P1 n1 xs1 v1 = .Ok r
  | [], [], _, _, .nil, _, n0, r, h => by
    rw [hO.set_contains] at h; cases h; exact ⟨0, by rw [hO.set_contains]⟩
  | x0 :: xs0, x1 :: xs1, v0, v1, .cons hx hxs, hvrel, n0, r, h => by
    rw [hO.set_contains] at h
    dsimp only at h
    cases hv : O.value_eq P0 n0 x0 v0 with
    | Stuck => rw [hv] at h; cases h
    | OutOfFuel => rw [hv] at h; cases h
    | Ok same =>
      rw [hv] at h
      dsimp only at h
      obtain ⟨n1a, h1a⟩ := hve x0 x1 v0 v1 hx hvrel n0 same hv
      cases same
      · obtain ⟨n1b, h1b⟩ := set_contains_fwd hO hve hxs hvrel n0 r h
        refine ⟨max n1a n1b, ?_⟩
        rw [hO.set_contains]
        dsimp only
        rw [value_eq_mono hO (le_max_left n1a n1b) h1a]
        dsimp only
        exact set_contains_mono hO (le_max_right n1a n1b) h1b
      · cases h
        exact ⟨n1a, by rw [hO.set_contains]; dsimp only; rw [h1a]; rfl⟩

lemma subset_fwd (hO : O.Sound) {P0 P1 : Program} {R : Value → Value → Prop}
    (hve : ∀ a0 a1 b0 b1, R a0 a1 → R b0 b1 → ∀ n0 r,
      O.value_eq P0 n0 a0 b0 = .Ok r → ∃ n1, O.value_eq P1 n1 a1 b1 = .Ok r) :
    ∀ {xs0 xs1 ys0 ys1 : List Value},
      List.Forall₂ R xs0 xs1 → List.Forall₂ R ys0 ys1 →
      ∀ n0 r, O.subset P0 n0 xs0 ys0 = .Ok r →
        ∃ n1, O.subset P1 n1 xs1 ys1 = .Ok r
  | [], [], _, _, .nil, _, n0, r, h => by
    rw [hO.subset] at h; cases h; exact ⟨0, by rw [hO.subset]⟩
  | x0 :: xs0, x1 :: xs1, ys0, ys1, .cons hx hxs, hys, n0, r, h => by
    rw [hO.subset] at h
    dsimp only at h
    cases hc : O.set_contains P0 n0 ys0 x0 with
    | Stuck => rw [hc] at h; cases h
    | OutOfFuel => rw [hc] at h; cases h
    | Ok in_ =>
      rw [hc] at h
      dsimp only at h
      obtain ⟨n1a, h1a⟩ := set_contains_fwd hO hve hys hx n0 in_ hc
      cases in_
      · cases h
        exact ⟨n1a, by rw [hO.subset]; dsimp only; rw [h1a]; rfl⟩
      · obtain ⟨n1b, h1b⟩ := subset_fwd hO hve hxs hys n0 r h
        refine ⟨max n1a n1b, ?_⟩
        rw [hO.subset]
        dsimp only
        rw [set_contains_mono hO (le_max_left n1a n1b) h1a]
        dsimp only
        exact subset_mono hO (le_max_right n1a n1b) h1b

lemma distinct_values_fwd (hO : O.Sound) {P0 P1 : Program} {R : Value → Value → Prop}
    (hve : ∀ a0 a1 b0 b1, R a0 a1 → R b0 b1 → ∀ n0 r,
      O.value_eq P0 n0 a0 b0 = .Ok r → ∃ n1, O.value_eq P1 n1 a1 b1 = .Ok r) :
    ∀ {xs0 xs1 : List Value},
      List.Forall₂ R xs0 xs1 →
      ∀ n0 r, distinct_values O P0 n0 xs0 = .Ok r →
        ∃ n1, distinct_values O P1 n1 xs1 = .Ok r
  | [], [], .nil, n0, r, h => by
    simp only [distinct_values, Result.Ok.injEq] at h
    subst r
    exact ⟨0, rfl⟩
  | x0 :: xs0, x1 :: xs1, .cons hx hxs, n0, r, h => by
    simp only [distinct_values] at h
    cases hc : O.set_contains P0 n0 xs0 x0 with
    | Stuck => rw [hc] at h; cases h
    | OutOfFuel => rw [hc] at h; cases h
    | Ok in_ =>
      rw [hc] at h
      dsimp only at h
      obtain ⟨n1a, h1a⟩ := set_contains_fwd hO hve hxs hx n0 in_ hc
      cases in_
      · obtain ⟨n1b, h1b⟩ := distinct_values_fwd hO hve hxs n0 r h
        refine ⟨max n1a n1b, ?_⟩
        simp only [distinct_values, set_contains_mono hO (le_max_left n1a n1b) h1a,
          Bool.false_eq_true, ↓reduceDIte]
        exact distinct_values_mono hO (le_max_right n1a n1b) h1b
      · cases h
        exact ⟨n1a, by simp [distinct_values, h1a]⟩

lemma set_insert_fwd (hO : O.Sound) {P0 P1 : Program} {R : Value → Value → Prop}
    (hve : ∀ a0 a1 b0 b1, R a0 a1 → R b0 b1 → ∀ n0 r,
      O.value_eq P0 n0 a0 b0 = .Ok r → ∃ n1, O.value_eq P1 n1 a1 b1 = .Ok r)
    (hclo : ∀ v0 v1, R v0 v1 → has_closure v0 = has_closure v1)
    {xs0 xs1 : List Value} {v0 v1 : Value}
    (hxs : List.Forall₂ R xs0 xs1) (hv : R v0 v1)
    {n0 : Int} {ys0 : List Value} (h : set_insert O P0 n0 xs0 v0 = .Ok ys0) :
    ∃ n1 ys1, set_insert O P1 n1 xs1 v1 = .Ok ys1 ∧ List.Forall₂ R ys0 ys1 := by
  simp only [set_insert] at h
  rw [hclo v0 v1 hv] at h
  by_cases hc : has_closure v1 = true
  · simp only [hc, ↓reduceDIte, Result.Ok.injEq] at h
    subst ys0
    exact ⟨0, v1 :: xs1, by simp [set_insert, hc], .cons hv hxs⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceDIte] at h
    cases hs : O.set_contains P0 n0 xs0 v0 with
    | Stuck => rw [hs] at h; cases h
    | OutOfFuel => rw [hs] at h; cases h
    | Ok in_ =>
      rw [hs] at h
      dsimp only at h
      obtain ⟨n1, h1⟩ := set_contains_fwd hO hve hxs hv n0 in_ hs
      cases in_
      · cases h
        exact ⟨n1, v1 :: xs1, by simp [set_insert, hc, h1], .cons hv hxs⟩
      · cases h
        exact ⟨n1, xs1, by simp [set_insert, hc, h1], hxs⟩

lemma set_insert_all_fwd (hO : O.Sound) {P0 P1 : Program} {R : Value → Value → Prop}
    (hve : ∀ a0 a1 b0 b1, R a0 a1 → R b0 b1 → ∀ n0 r,
      O.value_eq P0 n0 a0 b0 = .Ok r → ∃ n1, O.value_eq P1 n1 a1 b1 = .Ok r)
    (hclo : ∀ v0 v1, R v0 v1 → has_closure v0 = has_closure v1) :
    ∀ {xs0 xs1 vs0 vs1 : List Value},
      List.Forall₂ R xs0 xs1 → List.Forall₂ R vs0 vs1 →
      ∀ {n0 : Int} {ys0 : List Value},
        set_insert_all O P0 n0 xs0 vs0 = .Ok ys0 →
        ∃ n1 ys1, set_insert_all O P1 n1 xs1 vs1 = .Ok ys1 ∧ List.Forall₂ R ys0 ys1
  | xs0, xs1, [], [], hxs, .nil, n0, ys0, h => by
    simp only [set_insert_all, Result.Ok.injEq] at h
    subst ys0
    exact ⟨0, xs1, rfl, hxs⟩
  | xs0, xs1, v0 :: vs0, v1 :: vs1, hxs, .cons hv hvs, n0, ys0, h => by
    simp only [set_insert_all] at h
    cases hi : set_insert O P0 n0 xs0 v0 with
    | Stuck => rw [hi] at h; cases h
    | OutOfFuel => rw [hi] at h; cases h
    | Ok zs0 =>
      rw [hi] at h
      obtain ⟨n1a, zs1, h1a, hzs⟩ := set_insert_fwd hO hve hclo hxs hv hi
      obtain ⟨n1b, ys1, h1b, hys⟩ := set_insert_all_fwd hO hve hclo hzs hvs h
      refine ⟨max n1a n1b, ys1, ?_, hys⟩
      simp only [set_insert_all, set_insert_mono hO (le_max_left n1a n1b) h1a]
      exact set_insert_all_mono hO (le_max_right n1a n1b) h1b

lemma set_filter_fwd (hO : O.Sound) {P0 P1 : Program} {R : Value → Value → Prop}
    (hve : ∀ a0 a1 b0 b1, R a0 a1 → R b0 b1 → ∀ n0 r,
      O.value_eq P0 n0 a0 b0 = .Ok r → ∃ n1, O.value_eq P1 n1 a1 b1 = .Ok r) :
    ∀ {xs0 xs1 ys0 ys1 : List Value} {keep : Bool},
      List.Forall₂ R xs0 xs1 → List.Forall₂ R ys0 ys1 →
      ∀ {n0 : Int} {zs0 : List Value},
        set_filter O P0 n0 xs0 ys0 keep = .Ok zs0 →
        ∃ n1 zs1, set_filter O P1 n1 xs1 ys1 keep = .Ok zs1 ∧ List.Forall₂ R zs0 zs1
  | [], [], _, _, _, .nil, _, n0, zs0, h => by
    simp only [set_filter, Result.Ok.injEq] at h
    subst zs0
    exact ⟨0, [], rfl, .nil⟩
  | x0 :: xs0, x1 :: xs1, ys0, ys1, keep, .cons hx hxs, hys, n0, zs0, h => by
    simp only [set_filter] at h
    cases hc : O.set_contains P0 n0 ys0 x0 with
    | Stuck => rw [hc] at h; cases h
    | OutOfFuel => rw [hc] at h; cases h
    | Ok in_ =>
      rw [hc] at h
      dsimp only at h
      obtain ⟨n1a, h1a⟩ := set_contains_fwd hO hve hys hx n0 in_ hc
      cases hf : set_filter O P0 n0 xs0 ys0 keep with
      | Stuck => rw [hf] at h; cases h
      | OutOfFuel => rw [hf] at h; cases h
      | Ok rest0 =>
        rw [hf] at h
        obtain ⟨n1b, rest1, h1b, hrest⟩ := set_filter_fwd hO hve hxs hys hf
        refine ⟨max n1a n1b, if in_ = keep then x1 :: rest1 else rest1, ?_, ?_⟩
        · simp only [set_filter, set_contains_mono hO (le_max_left n1a n1b) h1a,
            set_filter_mono hO (le_max_right n1a n1b) h1b]
          by_cases hk : in_ = keep
          · simp [hk]
          · simp [hk]
        · by_cases hk : in_ = keep
          · simp only [hk, ↓reduceDIte, Result.Ok.injEq] at h
            subst zs0
            simp [hk, List.Forall₂.cons hx hrest]
          · simp only [hk, ↓reduceDIte, Result.Ok.injEq] at h
            subst zs0
            simp [hk, hrest]

lemma map_get_fwd (hO : O.Sound) {P0 P1 : Program} {RK RV : Value → Value → Prop}
    (hve : ∀ a0 a1 b0 b1, RK a0 a1 → RK b0 b1 → ∀ n0 r,
      O.value_eq P0 n0 a0 b0 = .Ok r → ∃ n1, O.value_eq P1 n1 a1 b1 = .Ok r) :
    ∀ {xs0 xs1 : List MapEntry} {k0 k1 d0 d1 : Value},
      List.Forall₂ (fun p q => match p, q with
        | .MapEntry x0 w0, .MapEntry x1 w1 => RK x0 x1 ∧ RV w0 w1) xs0 xs1 →
      RK k0 k1 → RV d0 d1 →
      ∀ n0 v0, O.map_get P0 n0 xs0 k0 d0 = .Ok v0 →
        ∃ n1 v1, O.map_get P1 n1 xs1 k1 d1 = .Ok v1 ∧ RV v0 v1
  | [], [], _, _, _, _, .nil, _, hd, n0, v0, h => by
    rw [hO.map_get] at h; cases h; exact ⟨0, _, by rw [hO.map_get], hd⟩
  | .MapEntry x0 w0 :: xs0, .MapEntry x1 w1 :: xs1, k0, k1, d0, d1,
      .cons ⟨hx, hw⟩ hxs, hk, hd, n0, v0, h => by
    rw [hO.map_get] at h
    dsimp only at h
    cases hv : O.value_eq P0 n0 x0 k0 with
    | Stuck => rw [hv] at h; cases h
    | OutOfFuel => rw [hv] at h; cases h
    | Ok same =>
      rw [hv] at h
      dsimp only at h
      obtain ⟨n1a, h1a⟩ := hve x0 x1 k0 k1 hx hk n0 same hv
      cases same
      · obtain ⟨n1b, v1, h1b, hvrel⟩ := map_get_fwd hO hve hxs hk hd n0 v0 h
        refine ⟨max n1a n1b, v1, ?_, hvrel⟩
        rw [hO.map_get]; dsimp only
        rw [value_eq_mono hO (le_max_left n1a n1b) h1a]; dsimp only
        exact map_get_mono hO (le_max_right n1a n1b) h1b
      · cases h
        exact ⟨n1a, w1, by rw [hO.map_get]; dsimp only; rw [h1a]; rfl, hw⟩

lemma map_remove_fwd (hO : O.Sound) {P0 P1 : Program} {RK RV : Value → Value → Prop}
    (hve : ∀ a0 a1 b0 b1, RK a0 a1 → RK b0 b1 → ∀ n0 r,
      O.value_eq P0 n0 a0 b0 = .Ok r → ∃ n1, O.value_eq P1 n1 a1 b1 = .Ok r) :
    ∀ {xs0 xs1 : List MapEntry} {k0 k1 : Value},
      List.Forall₂ (fun p q => match p, q with
        | .MapEntry x0 w0, .MapEntry x1 w1 => RK x0 x1 ∧ RV w0 w1) xs0 xs1 →
      RK k0 k1 →
      ∀ n0 ys0, map_remove O P0 n0 xs0 k0 = .Ok ys0 →
        ∃ n1 ys1, map_remove O P1 n1 xs1 k1 = .Ok ys1 ∧
          List.Forall₂ (fun p q => match p, q with
            | .MapEntry x0 w0, .MapEntry x1 w1 => RK x0 x1 ∧ RV w0 w1) ys0 ys1
  | [], [], _, _, .nil, _, n0, ys0, h => by
    simp only [map_remove, Result.Ok.injEq] at h; subst ys0; exact ⟨0, [], rfl, .nil⟩
  | .MapEntry x0 w0 :: xs0, .MapEntry x1 w1 :: xs1, k0, k1,
      .cons ⟨hx, hw⟩ hxs, hk, n0, ys0, h => by
    simp only [map_remove] at h
    cases hv : O.value_eq P0 n0 x0 k0 with
    | Stuck => rw [hv] at h; cases h
    | OutOfFuel => rw [hv] at h; cases h
    | Ok same =>
      rw [hv] at h
      dsimp only at h
      obtain ⟨n1a, h1a⟩ := hve x0 x1 k0 k1 hx hk n0 same hv
      cases same
      · simp only [Bool.false_eq_true, ↓reduceDIte] at h
        cases hr : map_remove O P0 n0 xs0 k0 with
        | Stuck => rw [hr] at h; cases h
        | OutOfFuel => rw [hr] at h; cases h
        | Ok rest0 =>
          rw [hr] at h
          cases h
          obtain ⟨n1b, rest1, h1b, hrest⟩ := map_remove_fwd hO hve hxs hk n0 rest0 hr
          refine ⟨max n1a n1b, .MapEntry x1 w1 :: rest1, ?_, .cons ⟨hx, hw⟩ hrest⟩
          simp only [map_remove, value_eq_mono hO (le_max_left n1a n1b) h1a,
            Bool.false_eq_true, ↓reduceDIte, map_remove_mono hO (le_max_right n1a n1b) h1b]
      · cases h
        exact ⟨n1a, xs1, by simp [map_remove, h1a], hxs⟩

lemma map_put_fwd (hO : O.Sound) {P0 P1 : Program} {RK RV : Value → Value → Prop}
    (hve : ∀ a0 a1 b0 b1, RK a0 a1 → RK b0 b1 → ∀ n0 r,
      O.value_eq P0 n0 a0 b0 = .Ok r → ∃ n1, O.value_eq P1 n1 a1 b1 = .Ok r)
    {xs0 xs1 : List MapEntry} {k0 k1 v0 v1 : Value}
    (hxs : List.Forall₂ (fun p q => match p, q with
      | .MapEntry x0 w0, .MapEntry x1 w1 => RK x0 x1 ∧ RV w0 w1) xs0 xs1)
    (hk : RK k0 k1) (hv : RV v0 v1)
    {n0 : Int} {ys0 : List MapEntry} (h : map_put O P0 n0 xs0 k0 v0 = .Ok ys0) :
    ∃ n1 ys1, map_put O P1 n1 xs1 k1 v1 = .Ok ys1 ∧
      List.Forall₂ (fun p q => match p, q with
        | .MapEntry x0 w0, .MapEntry x1 w1 => RK x0 x1 ∧ RV w0 w1) ys0 ys1 := by
  simp only [map_put] at h
  cases hr : map_remove O P0 n0 xs0 k0 with
  | Stuck => rw [hr] at h; cases h
  | OutOfFuel => rw [hr] at h; cases h
  | Ok zs0 =>
    rw [hr] at h
    cases h
    obtain ⟨n1, zs1, h1, hzs⟩ := map_remove_fwd hO hve hxs hk n0 zs0 hr
    exact ⟨n1, .MapEntry k1 v1 :: zs1, by simp [map_put, h1], .cons ⟨hk, hv⟩ hzs⟩

lemma map_without_fwd (hO : O.Sound) {P0 P1 : Program} {RK RV : Value → Value → Prop}
    (hve : ∀ a0 a1 b0 b1, RK a0 a1 → RK b0 b1 → ∀ n0 r,
      O.value_eq P0 n0 a0 b0 = .Ok r → ∃ n1, O.value_eq P1 n1 a1 b1 = .Ok r) :
    ∀ {xs0 xs1 : List MapEntry} {ks0 ks1 : List Value},
      List.Forall₂ (fun p q => match p, q with
        | .MapEntry x0 w0, .MapEntry x1 w1 => RK x0 x1 ∧ RV w0 w1) xs0 xs1 →
      List.Forall₂ RK ks0 ks1 →
      ∀ n0 ys0, map_without O P0 n0 xs0 ks0 = .Ok ys0 →
        ∃ n1 ys1, map_without O P1 n1 xs1 ks1 = .Ok ys1 ∧
          List.Forall₂ (fun p q => match p, q with
            | .MapEntry x0 w0, .MapEntry x1 w1 => RK x0 x1 ∧ RV w0 w1) ys0 ys1
  | [], [], _, _, .nil, _, n0, ys0, h => by
    simp only [map_without, Result.Ok.injEq] at h; subst ys0; exact ⟨0, [], rfl, .nil⟩
  | .MapEntry k0 v0 :: xs0, .MapEntry k1 v1 :: xs1, ks0, ks1,
      .cons ⟨hk, hv⟩ hxs, hks, n0, ys0, h => by
    simp only [map_without] at h
    cases hc : O.set_contains P0 n0 ks0 k0 with
    | Stuck => rw [hc] at h; cases h
    | OutOfFuel => rw [hc] at h; cases h
    | Ok in_ =>
      rw [hc] at h
      dsimp only at h
      obtain ⟨n1a, h1a⟩ := set_contains_fwd hO hve hks hk n0 in_ hc
      cases hw : map_without O P0 n0 xs0 ks0 with
      | Stuck => rw [hw] at h; cases h
      | OutOfFuel => rw [hw] at h; cases h
      | Ok rest0 =>
        rw [hw] at h
        obtain ⟨n1b, rest1, h1b, hrest⟩ := map_without_fwd hO hve hxs hks n0 rest0 hw
        cases in_
        · cases h
          refine ⟨max n1a n1b, .MapEntry k1 v1 :: rest1, ?_, .cons ⟨hk, hv⟩ hrest⟩
          simp only [map_without, set_contains_mono hO (le_max_left n1a n1b) h1a,
            map_without_mono hO (le_max_right n1a n1b) h1b, Bool.false_eq_true, ↓reduceDIte]
        · cases h
          refine ⟨max n1a n1b, rest1, ?_, hrest⟩
          simp only [map_without, set_contains_mono hO (le_max_left n1a n1b) h1a,
            map_without_mono hO (le_max_right n1a n1b) h1b, ↓reduceDIte]

lemma map_take_fwd (hO : O.Sound) {P0 P1 : Program} {RK RV : Value → Value → Prop}
    (hve : ∀ a0 a1 b0 b1, RK a0 a1 → RK b0 b1 → ∀ n0 r,
      O.value_eq P0 n0 a0 b0 = .Ok r → ∃ n1, O.value_eq P1 n1 a1 b1 = .Ok r) :
    ∀ {acc0 acc1 xs0 xs1 : List MapEntry} {ks0 ks1 : List Value} {d0 d1 : Value},
      List.Forall₂ (fun p q => match p, q with
        | .MapEntry x0 w0, .MapEntry x1 w1 => RK x0 x1 ∧ RV w0 w1) acc0 acc1 →
      List.Forall₂ RK ks0 ks1 →
      List.Forall₂ (fun p q => match p, q with
        | .MapEntry x0 w0, .MapEntry x1 w1 => RK x0 x1 ∧ RV w0 w1) xs0 xs1 →
      RV d0 d1 →
      ∀ n0 ys0, map_take O P0 n0 acc0 ks0 xs0 d0 = .Ok ys0 →
        ∃ n1 ys1, map_take O P1 n1 acc1 ks1 xs1 d1 = .Ok ys1 ∧
          List.Forall₂ (fun p q => match p, q with
            | .MapEntry x0 w0, .MapEntry x1 w1 => RK x0 x1 ∧ RV w0 w1) ys0 ys1
  | acc0, acc1, _, _, [], [], _, _, hacc, .nil, _, _, n0, ys0, h => by
    simp only [map_take, Result.Ok.injEq] at h; subst ys0; exact ⟨0, acc1, rfl, hacc⟩
  | acc0, acc1, xs0, xs1, k0 :: ks0, k1 :: ks1, d0, d1,
      hacc, .cons hk hks, hxs, hd, n0, ys0, h => by
    simp only [map_take] at h
    cases hg : O.map_get P0 n0 xs0 k0 d0 with
    | Stuck => rw [hg] at h; cases h
    | OutOfFuel => rw [hg] at h; cases h
    | Ok v0 =>
      rw [hg] at h
      dsimp only at h
      obtain ⟨n1a, v1, h1a, hvrel⟩ := map_get_fwd hO hve hxs hk hd n0 v0 hg
      cases hp : map_put O P0 n0 acc0 k0 v0 with
      | Stuck => rw [hp] at h; cases h
      | OutOfFuel => rw [hp] at h; cases h
      | Ok acc0' =>
        rw [hp] at h
        obtain ⟨n1b, acc1', h1b, hacc'⟩ := map_put_fwd hO hve hacc hk hvrel hp
        obtain ⟨n1c, ys1, h1c, hys⟩ := map_take_fwd hO hve hacc' hks hxs hd n0 ys0 h
        refine ⟨max (max n1a n1b) n1c, ys1, ?_, hys⟩
        simp only [map_take,
          map_get_mono hO (le_trans (le_max_left _ _) (le_max_left _ _)) h1a,
          map_put_mono hO (le_trans (le_max_right _ _) (le_max_left _ _)) h1b]
        exact map_take_mono hO (le_max_right _ _) h1c

lemma same_entries_fwd (hO : O.Sound) {P0 P1 : Program} {RK RV : Value → Value → Prop}
    (hveK : ∀ a0 a1 b0 b1, RK a0 a1 → RK b0 b1 → ∀ n0 r,
      O.value_eq P0 n0 a0 b0 = .Ok r → ∃ n1, O.value_eq P1 n1 a1 b1 = .Ok r)
    (hveV : ∀ a0 a1 b0 b1, RV a0 a1 → RV b0 b1 → ∀ n0 r,
      O.value_eq P0 n0 a0 b0 = .Ok r → ∃ n1, O.value_eq P1 n1 a1 b1 = .Ok r) :
    ∀ {ks0 ks1 xs0 xs1 ys0 ys1 : List MapEntry} {d0 d1 e0 e1 : Value},
      List.Forall₂ (fun p q => match p, q with
        | .MapEntry x0 w0, .MapEntry x1 w1 => RK x0 x1 ∧ RV w0 w1) ks0 ks1 →
      List.Forall₂ (fun p q => match p, q with
        | .MapEntry x0 w0, .MapEntry x1 w1 => RK x0 x1 ∧ RV w0 w1) xs0 xs1 →
      RV d0 d1 →
      List.Forall₂ (fun p q => match p, q with
        | .MapEntry x0 w0, .MapEntry x1 w1 => RK x0 x1 ∧ RV w0 w1) ys0 ys1 →
      RV e0 e1 →
      ∀ n0 r, O.same_entries P0 n0 ks0 xs0 d0 ys0 e0 = .Ok r →
        ∃ n1, O.same_entries P1 n1 ks1 xs1 d1 ys1 e1 = .Ok r
  | [], [], _, _, _, _, _, _, _, _, .nil, _, _, _, _, n0, r, h => by
    rw [hO.same_entries] at h; cases h; exact ⟨0, by rw [hO.same_entries]⟩
  | .MapEntry k0 _ :: ks0, .MapEntry k1 _ :: ks1, xs0, xs1, ys0, ys1, d0, d1, e0, e1,
      .cons ⟨hk, _⟩ hks, hxs, hd, hys, he, n0, r, h => by
    rw [hO.same_entries] at h
    dsimp only at h
    cases ha : O.map_get P0 n0 xs0 k0 d0 with
    | Stuck => rw [ha] at h; cases h
    | OutOfFuel => rw [ha] at h; cases h
    | Ok a0 =>
      rw [ha] at h
      dsimp only at h
      obtain ⟨n1a, a1, h1a, ha_rel⟩ := map_get_fwd hO hveK hxs hk hd n0 a0 ha
      cases hb : O.map_get P0 n0 ys0 k0 e0 with
      | Stuck => rw [hb] at h; cases h
      | OutOfFuel => rw [hb] at h; cases h
      | Ok b0 =>
        rw [hb] at h
        dsimp only at h
        obtain ⟨n1b, b1, h1b, hb_rel⟩ := map_get_fwd hO hveK hys hk he n0 b0 hb
        cases hv : O.value_eq P0 n0 a0 b0 with
        | Stuck => rw [hv] at h; cases h
        | OutOfFuel => rw [hv] at h; cases h
        | Ok same =>
          rw [hv] at h
          dsimp only at h
          obtain ⟨n1v, h1v⟩ := hveV a0 a1 b0 b1 ha_rel hb_rel n0 same hv
          cases same
          · cases h
            refine ⟨max (max n1a n1b) n1v, ?_⟩
            rw [hO.same_entries]; dsimp only
            rw [map_get_mono hO (le_trans (le_max_left _ _) (le_max_left _ _)) h1a]
            dsimp only
            rw [map_get_mono hO (le_trans (le_max_right _ _) (le_max_left _ _)) h1b]
            dsimp only
            rw [value_eq_mono hO (le_max_right _ _) h1v]
            rfl
          · obtain ⟨n1c, h1c⟩ := same_entries_fwd hO hveK hveV hks hxs hd hys he n0 r h
            refine ⟨max (max n1a n1b) (max n1v n1c), ?_⟩
            rw [hO.same_entries]; dsimp only
            rw [map_get_mono hO (le_trans (le_max_left _ _) (le_max_left _ _)) h1a]
            dsimp only
            rw [map_get_mono hO (le_trans (le_max_right _ _) (le_max_left _ _)) h1b]
            dsimp only
            rw [value_eq_mono hO (le_trans (le_max_left _ _) (le_max_right _ _)) h1v]
            dsimp only
            exact same_entries_mono hO (le_trans (le_max_right _ _) (le_max_right _ _)) h1c

end Helpers

section StageA

variable {O : Oracle} {N : BagNames} {inv bi eq b1 b2 : Semantics.Id} {R0 Re : InputRead}

/-! ### Section 3.1: `eval_with` unguarded collapse, guarded-to-unguarded, and `fcallA` bridges -/

private lemma eval_bool_with_eq {qa : Question → Bool} {P : Program} {g : Bool} {fuel : Int}
    {env : Env} {e : Expr} (h : eval_with O qa P g fuel env e = eval O P false fuel env e) :
    eval_bool_with O qa P g fuel env e = Semantics.eval_bool O P false fuel env e := by
  simp only [eval_bool_with, Semantics.eval_bool, h]

private lemma eval_int_with_eq {qa : Question → Bool} {P : Program} {g : Bool} {fuel : Int}
    {env : Env} {e : Expr} (h : eval_with O qa P g fuel env e = eval O P false fuel env e) :
    eval_int_with O qa P g fuel env e = Semantics.eval_int O P false fuel env e := by
  simp only [eval_int_with, Semantics.eval_int, h]

private lemma eval_string_with_eq {qa : Question → Bool} {P : Program} {g : Bool} {fuel : Int}
    {env : Env} {e : Expr} (h : eval_with O qa P g fuel env e = eval O P false fuel env e) :
    eval_string_with O qa P g fuel env e = Semantics.eval_string O P false fuel env e := by
  simp only [eval_string_with, Semantics.eval_string, h]

private lemma eval_rm_with_eq {qa : Question → Bool} {P : Program} {g : Bool} {fuel : Int}
    {env : Env} {e : Expr} (h : eval_with O qa P g fuel env e = eval O P false fuel env e) :
    eval_rm_with O qa P g fuel env e = Semantics.eval_rm O P false fuel env e := by
  simp only [eval_rm_with, Semantics.eval_rm, h]

private lemma eval_set_with_eq {qa : Question → Bool} {P : Program} {g : Bool} {fuel : Int}
    {env : Env} {e : Expr} (h : eval_with O qa P g fuel env e = eval O P false fuel env e) :
    eval_set_with O qa P g fuel env e = Semantics.eval_set O P false fuel env e := by
  simp only [eval_set_with, Semantics.eval_set, h]

private lemma eval_bag_with_eq {qa : Question → Bool} {P : Program} {g : Bool} {fuel : Int}
    {env : Env} {e : Expr} (h : eval_with O qa P g fuel env e = eval O P false fuel env e) :
    eval_bag_with O qa P g fuel env e = Semantics.eval_bag O P false fuel env e := by
  simp only [eval_bag_with, Semantics.eval_bag, h]

private lemma eval_list_with_eq {qa : Question → Bool} {P : Program} {g : Bool} {fuel : Int}
    {env : Env} : ∀ {es : List Expr},
      (∀ e ∈ es, eval_with O qa P g fuel env e = eval O P false fuel env e) →
      eval_list_with O qa P g fuel env es = Semantics.eval_list O P false fuel env es
  | [], _ => by rw [eval_list_with, Semantics.eval_list]
  | e :: es, h => by
    rw [eval_list_with, Semantics.eval_list, h e List.mem_cons_self]
    cases eval O P false fuel env e with
    | Ok v =>
      dsimp only
      rw [eval_list_with_eq fun x hx => h x (List.mem_cons_of_mem _ hx)]
    | Stuck | OutOfFuel => rfl

private lemma eval_and_with_eq {qa : Question → Bool} {P : Program} {g : Bool} {fuel : Int}
    {env : Env} : ∀ {es : List Expr},
      (∀ e ∈ es, eval_with O qa P g fuel env e = eval O P false fuel env e) →
      eval_and_with O qa P g fuel env es = Semantics.eval_and O P false fuel env es
  | [], _ => by rw [eval_and_with, Semantics.eval_and]
  | e :: es, h => by
    rw [eval_and_with, Semantics.eval_and, eval_bool_with_eq (h e List.mem_cons_self)]
    cases Semantics.eval_bool O P false fuel env e with
    | Ok b =>
      dsimp only
      split
      · exact eval_and_with_eq fun x hx => h x (List.mem_cons_of_mem _ hx)
      · rfl
    | Stuck | OutOfFuel => rfl

private lemma eval_or_with_eq {qa : Question → Bool} {P : Program} {g : Bool} {fuel : Int}
    {env : Env} : ∀ {es : List Expr},
      (∀ e ∈ es, eval_with O qa P g fuel env e = eval O P false fuel env e) →
      eval_or_with O qa P g fuel env es = Semantics.eval_or O P false fuel env es
  | [], _ => by rw [eval_or_with, Semantics.eval_or]
  | e :: es, h => by
    rw [eval_or_with, Semantics.eval_or, eval_bool_with_eq (h e List.mem_cons_self)]
    cases Semantics.eval_bool O P false fuel env e with
    | Ok b =>
      dsimp only
      split
      · rfl
      · exact eval_or_with_eq fun x hx => h x (List.mem_cons_of_mem _ hx)
    | Stuck | OutOfFuel => rfl

private lemma eval_bag_entries_with_eq {qa : Question → Bool} {P : Program} {g : Bool} {fuel : Int}
    {env : Env} : ∀ {acc : List BagEntry} {es : List ExprPair},
      (∀ k c, .ExprPair k c ∈ es →
        eval_with O qa P g fuel env k = eval O P false fuel env k ∧
        eval_with O qa P g fuel env c = eval O P false fuel env c) →
      eval_bag_entries_with O qa P g fuel env acc es = eval_bag_entries O P false fuel env acc es
  | _, [], _ => by rw [eval_bag_entries_with, eval_bag_entries]
  | acc, .ExprPair k c :: es, h => by
    have hk := h k c List.mem_cons_self
    rw [eval_bag_entries_with, eval_bag_entries, hk.1]
    cases eval O P false fuel env k with
    | Ok kv =>
      dsimp only
      rw [eval_int_with_eq hk.2]
      cases Semantics.eval_int O P false fuel env c with
      | Ok cv =>
        dsimp only
        cases bag_set O P fuel acc kv cv with
        | Ok acc' =>
          dsimp only
          exact eval_bag_entries_with_eq fun k' c' hm => h k' c' (List.mem_cons_of_mem _ hm)
        | Stuck | OutOfFuel => rfl
      | Stuck | OutOfFuel => rfl
    | Stuck | OutOfFuel => rfl

private lemma eval_map_entries_with_eq {qa : Question → Bool} {P : Program} {g : Bool} {fuel : Int}
    {env : Env} : ∀ {acc : List MapEntry} {es : List ExprPair},
      (∀ k c, .ExprPair k c ∈ es →
        eval_with O qa P g fuel env k = eval O P false fuel env k ∧
        eval_with O qa P g fuel env c = eval O P false fuel env c) →
      eval_map_entries_with O qa P g fuel env acc es = eval_map_entries O P false fuel env acc es
  | _, [], _ => by rw [eval_map_entries_with, eval_map_entries]
  | acc, .ExprPair k c :: es, h => by
    have hk := h k c List.mem_cons_self
    rw [eval_map_entries_with, eval_map_entries, hk.1]
    cases eval O P false fuel env k with
    | Ok kv =>
      dsimp only
      rw [hk.2]
      cases eval O P false fuel env c with
      | Ok cv =>
        dsimp only
        cases map_put O P fuel acc kv cv with
        | Ok acc' =>
          dsimp only
          exact eval_map_entries_with_eq fun k' c' hm => h k' c' (List.mem_cons_of_mem _ hm)
        | Stuck | OutOfFuel => rfl
      | Stuck | OutOfFuel => rfl
    | Stuck | OutOfFuel => rfl

set_option maxHeartbeats 1200000 in
private lemma eval_with_false_step {qa : Question → Bool} {P : Program} {fuel : Int}
    (hc : ∀ f tps tenv args, call_with O qa P false fuel f tps tenv args = call O P false fuel f tps tenv args)
    (ha : ∀ f args, apply_with O qa P false fuel f args = apply O P false fuel f args)
    (hpred : ¬ fuel ≤ 0 → ∀ body env',
      eval_with O qa P false (fuel - 1) env' body = eval O P false (fuel - 1) env' body)
    (e : Expr)
    (hsub : ∀ e', sizeOf e' < sizeOf e → ∀ env',
      eval_with O qa P false fuel env' e' = eval O P false fuel env' e')
    (env : Env) :
    eval_with O qa P false fuel env e = eval O P false fuel env e := by
  cases e <;> rw [eval_with, eval]
  all_goals
    try rfl
  all_goals
    try (
      dsimp only
      rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true),
        dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)]
      exact hsub _ (by simp; try omega) _)
  all_goals
    try (
      dsimp only
      by_cases hfl : fuel ≤ 0
      · rw [eval_list_with_eq (fun a ha => hsub a (by have := List.sizeOf_lt_of_mem ha; simp; try omega) _)]
        cases Semantics.eval_list O P false fuel env _ <;> dsimp only <;> try rfl
        rw [dite_eq_left_of_eq_true (eq_true hfl), dite_eq_left_of_eq_true (eq_true hfl)]
      · rw [eval_list_with_eq (fun a ha => hsub a (by have := List.sizeOf_lt_of_mem ha; simp; try omega) _)]
        cases Semantics.eval_list O P false fuel env _ <;> dsimp only <;> try rfl
        rw [dite_eq_right_of_eq_false (eq_false hfl), dite_eq_right_of_eq_false (eq_false hfl)]
        cases P; dsimp only
        cases lookup_interpretation _ _ _ <;> dsimp only <;> try rfl
        rename_i i; cases i; dsimp only
        cases bind_all _ _ <;> dsimp only <;> try rfl
        exact hpred hfl _ _)
  all_goals
    repeat' (first
      | rfl
      | rw [hsub _ (by simp; try omega) _]
      | rw [eval_bool_with_eq (hsub _ (by simp; try omega) _)]
      | rw [eval_int_with_eq (hsub _ (by simp; try omega) _)]
      | rw [eval_string_with_eq (hsub _ (by simp; try omega) _)]
      | rw [eval_rm_with_eq (hsub _ (by simp; try omega) _)]
      | rw [eval_set_with_eq (hsub _ (by simp; try omega) _)]
      | rw [eval_bag_with_eq (hsub _ (by simp; try omega) _)]
      | rw [eval_list_with_eq (fun a ha => hsub a (by have := List.sizeOf_lt_of_mem ha; simp; try omega) _)]
      | rw [eval_and_with_eq (fun a ha => hsub a (by have := List.sizeOf_lt_of_mem ha; simp; try omega) _)]
      | rw [eval_or_with_eq (fun a ha => hsub a (by have := List.sizeOf_lt_of_mem ha; simp; try omega) _)]
      | rw [eval_bag_entries_with_eq (fun k c hm => by
          have hlt := List.sizeOf_lt_of_mem hm
          simp only [ExprPair.ExprPair.sizeOf_spec] at hlt
          exact ⟨hsub k (by simp; try omega) _, hsub c (by simp; try omega) _⟩)]
      | rw [eval_map_entries_with_eq (fun k c hm => by
          have hlt := List.sizeOf_lt_of_mem hm
          simp only [ExprPair.ExprPair.sizeOf_spec] at hlt
          exact ⟨hsub k (by simp; try omega) _, hsub c (by simp; try omega) _⟩)]
      | (rw [construct_with, construct]; simp only [hc])
      | rw [hc]
      | rw [ha]
      | (cases eval O P false fuel _ _ <;> dsimp only)
      | (cases Semantics.eval_bool O P false fuel _ _ <;> dsimp only)
      | (cases Semantics.eval_int O P false fuel _ _ <;> dsimp only)
      | (cases Semantics.eval_string O P false fuel _ _ <;> dsimp only)
      | (cases Semantics.eval_rm O P false fuel _ _ <;> dsimp only)
      | (cases Semantics.eval_set O P false fuel _ _ <;> dsimp only)
      | (cases Semantics.eval_bag O P false fuel _ _ <;> dsimp only)
      | (cases Semantics.eval_list O P false fuel _ _ <;> dsimp only)
      | (cases eval_bag_entries O P false fuel _ _ _ <;> dsimp only)
      | (cases eval_map_entries O P false fuel _ _ _ <;> dsimp only))

private lemma eval_with_false_mut {qa : Question → Bool} {P : Program} :
    ∀ (F : Nat) (fuel : Int), fuel.toNat ≤ F →
      (∀ (e : Expr) (env : Env), eval_with O qa P false fuel env e = eval O P false fuel env e) ∧
      (∀ f tps tenv args, call_with O qa P false fuel f tps tenv args = call O P false fuel f tps tenv args) ∧
      (∀ f args, apply_with O qa P false fuel f args = apply O P false fuel f args)
  | 0, fuel, hF => by
    have hfl : fuel ≤ 0 := by omega
    have hc : ∀ f tps tenv args,
        call_with O qa P false fuel f tps tenv args = call O P false fuel f tps tenv args := by
      intro f tps tenv args
      rw [call_with, call, dite_eq_left_of_eq_true (eq_true hfl), dite_eq_left_of_eq_true (eq_true hfl)]
    have ha : ∀ f args,
        apply_with O qa P false fuel f args = apply O P false fuel f args := by
      intro f args
      cases f
      case ClosureV _ _ env =>
        cases env
        rw [apply_with, apply, dite_eq_left_of_eq_true (eq_true hfl),
          dite_eq_left_of_eq_true (eq_true hfl)]
      all_goals rw [apply_with, apply] <;> first | rfl | (intro _ _ _ _ h0; cases h0)
    refine ⟨?_, hc, ha⟩
    have hsz : ∀ sz e, sizeOf e < sz → ∀ env,
        eval_with O qa P false fuel env e = eval O P false fuel env e := by
      intro sz
      induction sz with
      | zero => intro e hs; omega
      | succ sz' ih =>
        intro e hs env
        exact eval_with_false_step hc ha (fun hbad => absurd hfl hbad) e
          (fun e' hlt env' => ih e' (by omega) env') env
    exact fun e env => hsz (sizeOf e + 1) e (Nat.lt_succ_self _) env
  | F' + 1, fuel, hF => by
    by_cases hfl : fuel ≤ 0
    · exact eval_with_false_mut (qa := qa) (P := P) 0 fuel (by omega)
    have hpred := eval_with_false_mut (qa := qa) (P := P) F' (fuel - 1) (by omega)
    have hc : ∀ f tps tenv args,
        call_with O qa P false fuel f tps tenv args = call O P false fuel f tps tenv args := by
      intro f tps tenv args
      cases P
      rw [call_with, call, dite_eq_right_of_eq_false (eq_false hfl),
        dite_eq_right_of_eq_false (eq_false hfl)]
      dsimp only
      split
      · rename_i fd _; rcases fd with ⟨g, tps', ps', body⟩; dsimp only
        split
        · exact hpred.1 body _
        · rfl
        · rfl
      · rfl
      · rfl
    have ha : ∀ f args,
        apply_with O qa P false fuel f args = apply O P false fuel f args := by
      intro f args
      cases f
      case ClosureV _ _ env =>
        cases env
        rw [apply_with, apply]
        try dsimp only
        rw [dite_eq_right_of_eq_false (eq_false hfl), dite_eq_right_of_eq_false (eq_false hfl)]
        try dsimp only
        split
        · exact hpred.1 _ _
        · rfl
        · rfl
      all_goals rw [apply_with, apply] <;> first | rfl | (intro _ _ _ _ h0; cases h0)
    refine ⟨?_, hc, ha⟩
    have hsz : ∀ sz e, sizeOf e < sz → ∀ env,
        eval_with O qa P false fuel env e = eval O P false fuel env e := by
      intro sz
      induction sz with
      | zero => intro e hs; omega
      | succ sz' ih =>
        intro e hs env
        exact eval_with_false_step hc ha (fun _ body env' => hpred.1 body env') e
          (fun e' hlt env' => ih e' (by omega) env') env
    exact fun e env => hsz (sizeOf e + 1) e (Nat.lt_succ_self _) env

lemma eval_with_false_eq {qa : Question → Bool} {P : Program} (fuel : Int) (env : Env) (e : Expr) :
    eval_with O qa P false fuel env e = eval O P false fuel env e :=
  (eval_with_false_mut fuel.toNat fuel (le_refl _)).1 e env

lemma call_with_false_eq {qa : Question → Bool} {P : Program} (fuel : Int) (f : Semantics.Id)
    (tps : List Ty) (tenv : List TypeBinding) (args : List Value) :
    call_with O qa P false fuel f tps tenv args = call O P false fuel f tps tenv args :=
  (eval_with_false_mut fuel.toNat fuel (le_refl _)).2.1 f tps tenv args

lemma apply_with_false_eq {qa : Question → Bool} {P : Program} (fuel : Int) (f : Value)
    (args : List Value) :
    apply_with O qa P false fuel f args = apply O P false fuel f args :=
  (eval_with_false_mut fuel.toNat fuel (le_refl _)).2.2 f args

private lemma eval_bool_guarded_ok {P : Program} {g : Bool} {fuel : Int} {env : Env} {e : Expr} {b : Bool}
    (he : ∀ {v}, eval O P g fuel env e = .Ok v → eval O P false fuel env e = .Ok v)
    (hb : Semantics.eval_bool O P g fuel env e = .Ok b) :
    Semantics.eval_bool O P false fuel env e = .Ok b := by
  simp only [Semantics.eval_bool] at hb ⊢
  cases h : eval O P g fuel env e with
  | Stuck => rw [h] at hb; cases hb
  | OutOfFuel => rw [h] at hb; cases hb
  | Ok v =>
    rw [h] at hb
    rw [he h]
    exact hb

private lemma eval_int_guarded_ok {P : Program} {g : Bool} {fuel : Int} {env : Env} {e : Expr} {i : Int}
    (he : ∀ {v}, eval O P g fuel env e = .Ok v → eval O P false fuel env e = .Ok v)
    (hi : Semantics.eval_int O P g fuel env e = .Ok i) :
    Semantics.eval_int O P false fuel env e = .Ok i := by
  simp only [Semantics.eval_int] at hi ⊢
  cases h : eval O P g fuel env e with
  | Stuck => rw [h] at hi; cases hi
  | OutOfFuel => rw [h] at hi; cases hi
  | Ok v => rw [h] at hi; rw [he h]; exact hi

private lemma eval_string_guarded_ok {P : Program} {g : Bool} {fuel : Int} {env : Env} {e : Expr}
    {s : List Int}
    (he : ∀ {v}, eval O P g fuel env e = .Ok v → eval O P false fuel env e = .Ok v)
    (hs : Semantics.eval_string O P g fuel env e = .Ok s) :
    Semantics.eval_string O P false fuel env e = .Ok s := by
  simp only [Semantics.eval_string] at hs ⊢
  cases h : eval O P g fuel env e with
  | Stuck => rw [h] at hs; cases hs
  | OutOfFuel => rw [h] at hs; cases hs
  | Ok v => rw [h] at hs; rw [he h]; exact hs

private lemma eval_rm_guarded_ok {P : Program} {g : Bool} {fuel : Int} {env : Env} {e : Expr}
    {m : RoundingMode}
    (he : ∀ {v}, eval O P g fuel env e = .Ok v → eval O P false fuel env e = .Ok v)
    (hm : Semantics.eval_rm O P g fuel env e = .Ok m) :
    Semantics.eval_rm O P false fuel env e = .Ok m := by
  simp only [Semantics.eval_rm] at hm ⊢
  cases h : eval O P g fuel env e with
  | Stuck => rw [h] at hm; cases hm
  | OutOfFuel => rw [h] at hm; cases hm
  | Ok v => rw [h] at hm; rw [he h]; exact hm

private lemma eval_set_guarded_ok {P : Program} {g : Bool} {fuel : Int} {env : Env} {e : Expr}
    {s : Value}
    (he : ∀ {v}, eval O P g fuel env e = .Ok v → eval O P false fuel env e = .Ok v)
    (hs : Semantics.eval_set O P g fuel env e = .Ok s) :
    Semantics.eval_set O P false fuel env e = .Ok s := by
  simp only [Semantics.eval_set] at hs ⊢
  cases h : eval O P g fuel env e with
  | Stuck => rw [h] at hs; cases hs
  | OutOfFuel => rw [h] at hs; cases hs
  | Ok v => rw [h] at hs; rw [he h]; exact hs

private lemma eval_bag_guarded_ok {P : Program} {g : Bool} {fuel : Int} {env : Env} {e : Expr}
    {b : Value}
    (he : ∀ {v}, eval O P g fuel env e = .Ok v → eval O P false fuel env e = .Ok v)
    (hb : Semantics.eval_bag O P g fuel env e = .Ok b) :
    Semantics.eval_bag O P false fuel env e = .Ok b := by
  simp only [Semantics.eval_bag] at hb ⊢
  cases h : eval O P g fuel env e with
  | Stuck => rw [h] at hb; cases hb
  | OutOfFuel => rw [h] at hb; cases hb
  | Ok v => rw [h] at hb; rw [he h]; exact hb

private lemma eval_list_guarded_ok {P : Program} {g : Bool} {fuel : Int} {env : Env} :
    ∀ {es : List Expr} {vs : List Value},
      (∀ e ∈ es, ∀ {v}, eval O P g fuel env e = .Ok v → eval O P false fuel env e = .Ok v) →
      Semantics.eval_list O P g fuel env es = .Ok vs →
      Semantics.eval_list O P false fuel env es = .Ok vs
  | [], _, _, h => by rw [Semantics.eval_list] at h ⊢; exact h
  | e :: es, vs, he, h => by
    rw [Semantics.eval_list] at h ⊢
    cases h1 : eval O P g fuel env e with
    | Stuck => rw [h1] at h; cases h
    | OutOfFuel => rw [h1] at h; cases h
    | Ok v =>
      rw [h1] at h; dsimp only at h
      rw [he e List.mem_cons_self h1]; dsimp only
      cases h2 : Semantics.eval_list O P g fuel env es with
      | Stuck => rw [h2] at h; cases h
      | OutOfFuel => rw [h2] at h; cases h
      | Ok vs' =>
        rw [h2] at h
        rw [eval_list_guarded_ok (fun x hx => he x (List.mem_cons_of_mem _ hx)) h2]
        exact h

private lemma eval_and_guarded_ok {P : Program} {g : Bool} {fuel : Int} {env : Env} :
    ∀ {es : List Expr} {v : Value},
      (∀ e ∈ es, ∀ {w}, eval O P g fuel env e = .Ok w → eval O P false fuel env e = .Ok w) →
      Semantics.eval_and O P g fuel env es = .Ok v →
      Semantics.eval_and O P false fuel env es = .Ok v
  | [], _, _, h => by rw [Semantics.eval_and] at h ⊢; exact h
  | e :: es, v, he, h => by
    rw [Semantics.eval_and] at h ⊢
    cases h1 : Semantics.eval_bool O P g fuel env e with
    | Stuck => rw [h1] at h; cases h
    | OutOfFuel => rw [h1] at h; cases h
    | Ok b =>
      rw [h1] at h; dsimp only at h
      rw [eval_bool_guarded_ok (he e List.mem_cons_self) h1]; dsimp only
      cases b
      · simp only [Bool.false_eq_true, ↓reduceDIte] at h ⊢; exact h
      · simp only [↓reduceDIte] at h ⊢
        exact eval_and_guarded_ok (fun x hx => he x (List.mem_cons_of_mem _ hx)) h

private lemma eval_or_guarded_ok {P : Program} {g : Bool} {fuel : Int} {env : Env} :
    ∀ {es : List Expr} {v : Value},
      (∀ e ∈ es, ∀ {w}, eval O P g fuel env e = .Ok w → eval O P false fuel env e = .Ok w) →
      Semantics.eval_or O P g fuel env es = .Ok v →
      Semantics.eval_or O P false fuel env es = .Ok v
  | [], _, _, h => by rw [Semantics.eval_or] at h ⊢; exact h
  | e :: es, v, he, h => by
    rw [Semantics.eval_or] at h ⊢
    cases h1 : Semantics.eval_bool O P g fuel env e with
    | Stuck => rw [h1] at h; cases h
    | OutOfFuel => rw [h1] at h; cases h
    | Ok b =>
      rw [h1] at h; dsimp only at h
      rw [eval_bool_guarded_ok (he e List.mem_cons_self) h1]; dsimp only
      cases b
      · simp only [Bool.false_eq_true, ↓reduceDIte] at h ⊢
        exact eval_or_guarded_ok (fun x hx => he x (List.mem_cons_of_mem _ hx)) h
      · simp only [↓reduceDIte] at h ⊢; exact h

private lemma eval_bag_entries_guarded_ok {P : Program} {g : Bool} {fuel : Int} {env : Env} :
    ∀ {acc : List BagEntry} {es : List ExprPair} {xs : List BagEntry},
      (∀ k c, .ExprPair k c ∈ es →
        (∀ {w}, eval O P g fuel env k = .Ok w → eval O P false fuel env k = .Ok w) ∧
        (∀ {w}, eval O P g fuel env c = .Ok w → eval O P false fuel env c = .Ok w)) →
      eval_bag_entries O P g fuel env acc es = .Ok xs →
      eval_bag_entries O P false fuel env acc es = .Ok xs
  | _, [], _, _, h => by rw [eval_bag_entries] at h ⊢; exact h
  | acc, .ExprPair k c :: es, xs, he, h => by
    have hk := he k c List.mem_cons_self
    rw [eval_bag_entries] at h ⊢
    cases h1 : eval O P g fuel env k with
    | Stuck => rw [h1] at h; cases h
    | OutOfFuel => rw [h1] at h; cases h
    | Ok kv =>
      rw [h1] at h; dsimp only at h
      rw [hk.1 h1]; dsimp only
      cases h2 : Semantics.eval_int O P g fuel env c with
      | Stuck => rw [h2] at h; cases h
      | OutOfFuel => rw [h2] at h; cases h
      | Ok cv =>
        rw [h2] at h; dsimp only at h
        rw [eval_int_guarded_ok hk.2 h2]; dsimp only
        cases h3 : bag_set O P fuel acc kv cv with
        | Stuck => rw [h3] at h; cases h
        | OutOfFuel => rw [h3] at h; cases h
        | Ok acc' =>
          rw [h3] at h; dsimp only at h ⊢
          exact eval_bag_entries_guarded_ok (fun k' c' hm => he k' c' (List.mem_cons_of_mem _ hm)) h

private lemma eval_map_entries_guarded_ok {P : Program} {g : Bool} {fuel : Int} {env : Env} :
    ∀ {acc : List MapEntry} {es : List ExprPair} {xs : List MapEntry},
      (∀ k c, .ExprPair k c ∈ es →
        (∀ {w}, eval O P g fuel env k = .Ok w → eval O P false fuel env k = .Ok w) ∧
        (∀ {w}, eval O P g fuel env c = .Ok w → eval O P false fuel env c = .Ok w)) →
      eval_map_entries O P g fuel env acc es = .Ok xs →
      eval_map_entries O P false fuel env acc es = .Ok xs
  | _, [], _, _, h => by rw [eval_map_entries] at h ⊢; exact h
  | acc, .ExprPair k c :: es, xs, he, h => by
    have hk := he k c List.mem_cons_self
    rw [eval_map_entries] at h ⊢
    cases h1 : eval O P g fuel env k with
    | Stuck => rw [h1] at h; cases h
    | OutOfFuel => rw [h1] at h; cases h
    | Ok kv =>
      rw [h1] at h; dsimp only at h
      rw [hk.1 h1]; dsimp only
      cases h2 : eval O P g fuel env c with
      | Stuck => rw [h2] at h; cases h
      | OutOfFuel => rw [h2] at h; cases h
      | Ok cv =>
        rw [h2] at h; dsimp only at h
        rw [hk.2 h2]; dsimp only
        cases h3 : map_put O P fuel acc kv cv with
        | Stuck => rw [h3] at h; cases h
        | OutOfFuel => rw [h3] at h; cases h
        | Ok acc' =>
          rw [h3] at h; dsimp only at h ⊢
          exact eval_map_entries_guarded_ok (fun k' c' hm => he k' c' (List.mem_cons_of_mem _ hm)) h

private lemma construct_guarded_ok {P : Program} {g : Bool} {fuel : Int} {env : Env}
    {c : Semantics.Id} {tps : List Ty} {vs : List Value} {v : Value}
    (hc : ∀ f tps' tenv args {w}, call O P g fuel f tps' tenv args = .Ok w →
      call O P false fuel f tps' tenv args = .Ok w)
    (h : construct O P g fuel env c tps vs = .Ok v) :
    construct O P false fuel env c tps vs = .Ok v := by
  rcases P with ⟨functions, constructors, sorts, interpretations, equality, function_types⟩
  rw [construct.eq_def] at h ⊢
  dsimp at h ⊢
  cases hk : lookup_ctor constructors c with
  | Stuck => rw [hk] at h; dsimp at h; cases h
  | OutOfFuel => rw [hk] at h; dsimp at h; cases h
  | Ok k =>
    rw [hk] at h
    rcases k with ⟨kid, ksrt, kfs⟩
    dsimp at h ⊢
    cases hs : lookup_sort sorts ksrt with
    | Stuck => rw [hs] at h; dsimp at h; cases h
    | OutOfFuel => rw [hs] at h; dsimp at h; cases h
    | Ok srt =>
      rw [hs] at h
      rcases srt with ⟨sid, stps, si, seq⟩
      dsimp at h ⊢
      cases si with
      | none => dsimp at h ⊢; exact h
      | some invId =>
        dsimp at h ⊢
        cases hinv : call O ⟨functions, constructors, sorts, interpretations, equality, function_types⟩
            g fuel invId tps (env_types env) [Value.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs] with
        | Stuck => rw [hinv] at h; dsimp at h; cases h
        | OutOfFuel => rw [hinv] at h; dsimp at h; cases h
        | Ok hv =>
          rw [hinv] at h
          rw [hc _ _ _ _ hinv]
          exact h

set_option maxHeartbeats 1200000 in
private lemma eval_guarded_to_unguarded_step {P : Program} {g : Bool} {fuel : Int}
    (hc : ∀ f tps tenv args {v}, call O P g fuel f tps tenv args = .Ok v →
      call O P false fuel f tps tenv args = .Ok v)
    (ha : ∀ f args {v}, apply O P g fuel f args = .Ok v →
      apply O P false fuel f args = .Ok v)
    (hpred : ¬ fuel ≤ 0 → ∀ body env' {v},
      eval O P g (fuel - 1) env' body = .Ok v → eval O P false (fuel - 1) env' body = .Ok v)
    (e : Expr)
    (hsub : ∀ e', sizeOf e' < sizeOf e → ∀ env' {v},
      eval O P g fuel env' e' = .Ok v → eval O P false fuel env' e' = .Ok v)
    (env : Env) {v : Value} (h : eval O P g fuel env e = .Ok v) :
    eval O P false fuel env e = .Ok v := by
  cases e <;> rw [eval] at h ⊢
  all_goals
    try exact h
  all_goals
    try (
      try dsimp only at h ⊢
      rw [dite_eq_right_of_eq_false (eq_false Bool.false_ne_true)]
      cases g
      · simp only [Bool.false_eq_true, ↓reduceDIte] at h
        exact hsub _ (by simp; try omega) _ h
      · simp only [↓reduceDIte] at h
        split at h
        · exact hsub _ (by simp; try omega) _ h
        · split at h <;> cases h)
  all_goals
    try (
      try dsimp only at h ⊢
      cases hl : Semantics.eval_list O P g fuel env _ with
      | Stuck => rw [hl] at h; cases h
      | OutOfFuel => rw [hl] at h; cases h
      | Ok vs =>
        rw [hl] at h; try dsimp only at h
        rw [eval_list_guarded_ok (fun a ha => hsub a (by have := List.sizeOf_lt_of_mem ha; simp; try omega) env) hl]
        try dsimp only
        by_cases hfl : fuel ≤ 0
        · rw [dite_eq_left_of_eq_true (eq_true hfl)] at h; cases h
        · rw [dite_eq_right_of_eq_false (eq_false hfl)] at h ⊢
          cases P; try dsimp only at h ⊢
          cases hi : lookup_interpretation _ _ _ with
          | Stuck => rw [hi] at h; cases h
          | OutOfFuel => rw [hi] at h; cases h
          | Ok i =>
            rw [hi] at h; cases i; try dsimp only at h ⊢
            cases hb : bind_all _ _ with
            | Stuck => rw [hb] at h; cases h
            | OutOfFuel => rw [hb] at h; cases h
            | Ok bs => rw [hb] at h; try dsimp only at h ⊢; exact hpred hfl _ _ h)
  all_goals
    revert h
    repeat' (first
      | exact fun h => h
      | exact fun h => hc _ _ _ _ h
      | exact fun h => ha _ _ h
      | exact fun h => construct_guarded_ok hc h
      | exact fun h => eval_and_guarded_ok (fun a ha => hsub a (by have := List.sizeOf_lt_of_mem ha; simp; try omega) _) h
      | exact fun h => eval_or_guarded_ok (fun a ha => hsub a (by have := List.sizeOf_lt_of_mem ha; simp; try omega) _) h
      | (cases h1 : eval O P g fuel _ _ <;>
         first
         | (intro h; cases h; done)
         | (rename_i v1; rw [hsub _ (by simp; try omega) _ h1]; clear h1; try dsimp))
      | (cases h1 : Semantics.eval_bool O P g fuel _ _ <;>
         first
         | (intro h; cases h; done)
         | (rename_i b1
            rw [eval_bool_guarded_ok (hsub _ (by simp; try omega) _) h1]
            clear h1; try dsimp
            try (cases b1 <;> simp only [Bool.false_eq_true] <;>
              repeat' (first | rw [dite_true] | rw [dite_false] | rw [ite_true] | rw [ite_false]))))
      | (cases h1 : Semantics.eval_int O P g fuel _ _ <;>
         first
         | (intro h; cases h; done)
         | (rename_i i1; rw [eval_int_guarded_ok (hsub _ (by simp; try omega) _) h1]; clear h1; try dsimp))
      | (cases h1 : Semantics.eval_string O P g fuel _ _ <;>
         first
         | (intro h; cases h; done)
         | (rename_i s1; rw [eval_string_guarded_ok (hsub _ (by simp; try omega) _) h1]; clear h1; try dsimp))
      | (cases h1 : Semantics.eval_rm O P g fuel _ _ <;>
         first
         | (intro h; cases h; done)
         | (rename_i m1; rw [eval_rm_guarded_ok (hsub _ (by simp; try omega) _) h1]; clear h1; try dsimp))
      | (cases h1 : Semantics.eval_set O P g fuel _ _ <;>
         first
         | (intro h; cases h; done)
         | (rename_i s1; rw [eval_set_guarded_ok (hsub _ (by simp; try omega) _) h1]; clear h1; try dsimp))
      | (cases h1 : Semantics.eval_bag O P g fuel _ _ <;>
         first
         | (intro h; cases h; done)
         | (rename_i b1; rw [eval_bag_guarded_ok (hsub _ (by simp; try omega) _) h1]; clear h1; try dsimp))
      | (cases h1 : Semantics.eval_list O P g fuel _ _ <;>
         first
         | (intro h; cases h; done)
         | (rename_i vs1
            rw [eval_list_guarded_ok (fun a ha => hsub a (by have := List.sizeOf_lt_of_mem ha; simp; try omega) _) h1]
            clear h1; try dsimp))
      | (cases h1 : eval_bag_entries O P g fuel _ _ _ <;>
         first
         | (intro h; cases h; done)
         | (rename_i xs1
            rw [eval_bag_entries_guarded_ok (fun k c hm => by
              have hlt := List.sizeOf_lt_of_mem hm
              simp only [ExprPair.ExprPair.sizeOf_spec] at hlt
              exact ⟨hsub k (by simp; try omega) _, hsub c (by simp; try omega) _⟩) h1]
            clear h1; try dsimp))
      | (cases h1 : eval_map_entries O P g fuel _ _ _ <;>
         first
         | (intro h; cases h; done)
         | (rename_i xs1
            rw [eval_map_entries_guarded_ok (fun k c hm => by
              have hlt := List.sizeOf_lt_of_mem hm
              simp only [ExprPair.ExprPair.sizeOf_spec] at hlt
              exact ⟨hsub k (by simp; try omega) _, hsub c (by simp; try omega) _⟩) h1]
            clear h1; try dsimp)))

private lemma eval_guarded_to_unguarded_mut {P : Program} {g : Bool} :
    ∀ (F : Nat) (fuel : Int), fuel.toNat ≤ F →
      (∀ e env {v}, eval O P g fuel env e = .Ok v → eval O P false fuel env e = .Ok v) ∧
      (∀ f tps tenv args {v}, call O P g fuel f tps tenv args = .Ok v →
        call O P false fuel f tps tenv args = .Ok v) ∧
      (∀ f args {v}, apply O P g fuel f args = .Ok v → apply O P false fuel f args = .Ok v)
  | 0, fuel, hF => by
    have hfl : fuel ≤ 0 := by omega
    have hc : ∀ f tps tenv args {v}, call O P g fuel f tps tenv args = .Ok v →
        call O P false fuel f tps tenv args = .Ok v := by
      intro f tps tenv args v h
      rw [call, dite_eq_left_of_eq_true (eq_true hfl)] at h; cases h
    have ha : ∀ f args {v}, apply O P g fuel f args = .Ok v →
        apply O P false fuel f args = .Ok v := by
      intro f args v h
      cases f
      case ClosureV _ _ env =>
        cases env
        rw [apply, dite_eq_left_of_eq_true (eq_true hfl)] at h; cases h
      all_goals rw [apply] at h <;> first | cases h | (intro _ _ _ _ h0; cases h0)
    refine ⟨?_, hc, ha⟩
    have hsz : ∀ sz e, sizeOf e < sz → ∀ env {v},
        eval O P g fuel env e = .Ok v → eval O P false fuel env e = .Ok v := by
      intro sz
      induction sz with
      | zero => intro e hs; omega
      | succ sz' ih =>
        intro e hs env v h
        exact eval_guarded_to_unguarded_step hc ha (fun hbad => absurd hfl hbad) e
          (fun e' hlt env' _ h' => ih e' (by omega) env' h') env h
    exact fun e env _ h => hsz (sizeOf e + 1) e (Nat.lt_succ_self _) env h
  | F' + 1, fuel, hF => by
    by_cases hfl : fuel ≤ 0
    · exact eval_guarded_to_unguarded_mut (P := P) (g := g) 0 fuel (by omega)
    have hpred := eval_guarded_to_unguarded_mut (P := P) (g := g) F' (fuel - 1) (by omega)
    have hc : ∀ f tps tenv args {v}, call O P g fuel f tps tenv args = .Ok v →
        call O P false fuel f tps tenv args = .Ok v := by
      intro f tps tenv args v h
      cases P
      rw [call, dite_eq_right_of_eq_false (eq_false hfl)] at h ⊢
      dsimp only at h ⊢
      revert h; split <;> try (intro h; cases h)
      rename_i fd _; rcases fd with ⟨gf, tps', ps', body⟩; dsimp only
      split <;> try (intro h; cases h)
      intro h; exact hpred.1 body _ h
    have ha : ∀ f args {v}, apply O P g fuel f args = .Ok v →
        apply O P false fuel f args = .Ok v := by
      intro f args v h
      cases f
      case ClosureV _ _ env =>
        cases env
        rw [apply, dite_eq_right_of_eq_false (eq_false hfl)] at h ⊢
        try dsimp only at h ⊢
        revert h; split <;> try (intro h; cases h)
        intro h; exact hpred.1 _ _ h
      all_goals rw [apply] at h <;> first | cases h | (intro _ _ _ _ h0; cases h0)
    refine ⟨?_, hc, ha⟩
    have hsz : ∀ sz e, sizeOf e < sz → ∀ env {v},
        eval O P g fuel env e = .Ok v → eval O P false fuel env e = .Ok v := by
      intro sz
      induction sz with
      | zero => intro e hs; omega
      | succ sz' ih =>
        intro e hs env v h
        exact eval_guarded_to_unguarded_step hc ha (fun _ body env' _ h' => hpred.1 body env' h') e
          (fun e' hlt env' _ h' => ih e' (by omega) env' h') env h
    exact fun e env _ h => hsz (sizeOf e + 1) e (Nat.lt_succ_self _) env h

lemma eval_guarded_to_unguarded {P : Program} {g : Bool} {fuel : Int} {env : Env} {e : Expr} {v : Value}
    (h : eval O P g fuel env e = .Ok v) : eval O P false fuel env e = .Ok v :=
  (eval_guarded_to_unguarded_mut fuel.toNat fuel (le_refl _)).1 e env h

lemma apply_guarded_to_unguarded {P : Program} {g : Bool} {fuel : Int} {f : Value}
    {args : List Value} {v : Value}
    (h : apply O P g fuel f args = .Ok v) :
    apply O P false fuel f args = .Ok v :=
  (eval_guarded_to_unguarded_mut fuel.toNat fuel (le_refl _)).2.2 f args h

end StageA

/-! ### Section 3.2: `TySafe` closure, bag bridges, and unguarded simulation -/

section StageA_Ops

variable {O : Oracle} {N : BagNames} {inv bi eq b1 b2 : Semantics.Id} {R0 Re : InputRead}

lemma envRelFor_bind_exact (hO : O.Sound)
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {tparamsOpt : Option (List Semantics.Id)} {rk rfo : List Semantics.Id}
    {env : List (Semantics.Id × Ty)} {x : Semantics.Id} {T0 : Ty}
    {b0 b1_e e0 e1 : Expr} {env0 env1 : Env} {v0 v1 : Value}
    (hf0 : ∀ z, z ≠ x → occurs_free z b0 = true → occurs_free z e0 = true)
    (hf1 : ∀ z, z ≠ x → occurs_free z b1_e = true → occurs_free z e1 = true)
    (hE : EnvRelFor O hG tparamsOpt rk rfo env e0 e1 env0 env1)
    (hv : ValRel O hG (erase (O.resolve (env_types env0) T0)) v0 v1) :
    EnvRelFor O hG tparamsOpt rk rfo ((x, T0) :: env) b0 b1_e
      (env_bind env0 x v0) (env_bind env1 x v1) := by
  rcases env0 with ⟨tys0, vars0⟩
  rcases env1 with ⟨tys1, vars1⟩
  refine ⟨hE.1, hE.2.1, fun z U0 hl => ?_⟩
  simp only [List.lookup, env_bind, env_types, env_vars, lookup_var] at hl ⊢
  by_cases hzx : z = x
  · subst hzx
    simp only [beq_self_eq_true] at hl ⊢
    cases hl
    exact ⟨fun _ => ⟨v0, rfl, fun _ => ⟨v1, rfl, hv⟩⟩,
           fun _ => ⟨v1, rfl, fun _ => ⟨v0, rfl, hv⟩⟩⟩
  · have hbeq : (z == x) = false := beq_false_of_ne hzx
    simp only [hbeq] at hl ⊢
    obtain ⟨h0, h1⟩ := hE.2.2 z U0 hl
    refine ⟨fun hz0 => ?_, fun hz1 => ?_⟩
    · obtain ⟨w0, hw0, hrest⟩ := h0 (hf0 z hzx hz0)
      refine ⟨w0, ?_, fun hz1 => ?_⟩
      · rw [dite_eq_right_of_eq_false (eq_false hzx)]; exact hw0
      · obtain ⟨w1, hw1, hvr⟩ := hrest (hf1 z hzx hz1)
        exact ⟨w1, by rw [dite_eq_right_of_eq_false (eq_false hzx)]; exact hw1, hvr⟩
    · obtain ⟨w1, hw1, hrest⟩ := h1 (hf1 z hzx hz1)
      refine ⟨w1, ?_, fun hz0 => ?_⟩
      · rw [dite_eq_right_of_eq_false (eq_false hzx)]; exact hw1
      · obtain ⟨w0, hw0, hvr⟩ := hrest (hf0 z hzx hz0)
        exact ⟨w0, by rw [dite_eq_right_of_eq_false (eq_false hzx)]; exact hw0, hvr⟩

mutual
lemma tySize_erase_le_of_firstOrder (foSorts : List Semantics.Id) :
    ∀ T : Ty, firstOrderTy foSorts T = true → tySize (erase T) ≤ tySize T
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ => by simp [erase]
  | .TupleType ts, h => by
    simp only [firstOrderTy, noFnSyntaxTy] at h
    simp only [erase, tySize]
    have hl := tySizeList_erase_le_of_firstOrder foSorts ts h
    omega
  | .SetType u, h | .BagType u, h => by
    simp only [firstOrderTy, noFnSyntaxTy] at h
    simp only [erase, tySize]
    have hu := tySize_erase_le_of_firstOrder foSorts u h
    omega
  | .MapType k v, h => by
    simp only [firstOrderTy, noFnSyntaxTy, Bool.and_eq_true] at h
    simp only [erase, tySize]
    have hk := tySize_erase_le_of_firstOrder foSorts k h.1
    have hv := tySize_erase_le_of_firstOrder foSorts v h.2
    omega
  | .ADTType _ args, h => by
    simp only [firstOrderTy, noFnSyntaxTy, Bool.and_eq_true] at h
    simp only [erase, tySize]
    have hl := tySizeList_erase_le_of_firstOrder foSorts args h.2
    omega
  | .RefinementType _ b _, h => by
    simp only [firstOrderTy, noFnSyntaxTy] at h
    simp only [erase, tySize]
    have hb := tySize_erase_le_of_firstOrder foSorts b h
    omega
  | .FunctionType _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp [firstOrderTy, noFnSyntaxTy] at h
termination_by T => sizeOf T

lemma tySizeList_erase_le_of_firstOrder (foSorts : List Semantics.Id) :
    ∀ ts : List Ty, noFnSyntaxTys foSorts ts = true → tySizeList (erase_all ts) ≤ tySizeList ts
  | [], _ => by simp [erase_all, tySizeList]
  | t :: ts, h => by
    simp only [noFnSyntaxTys, Bool.and_eq_true] at h
    simp only [erase_all, tySizeList]
    have ht := tySize_erase_le_of_firstOrder foSorts t h.1
    have hts := tySizeList_erase_le_of_firstOrder foSorts ts h.2
    omega
termination_by ts => sizeOf ts
end

mutual
lemma tyBackwardSafe_erase_of_firstOrder (foSorts safeFuns : List Semantics.Id) :
    ∀ (n : Nat) (v1 v2 : List (Semantics.Id × Ty)) (T : Ty),
      (∀ x, (v1.lookup x).isSome = true → (v2.lookup x).isSome = true) →
      firstOrderTy foSorts T = true →
      tyBackwardSafe safeFuns n v1 T = true →
      tyBackwardSafe safeFuns n v2 (erase T) = true
  | 0, _, _, _, _, _, h => by simp [tyBackwardSafe] at h
  | n + 1, v1, v2, T, hv, hfo, h => by
    cases T with
    | IntegerType | BooleanType | UnitType | CharType | RealType | StringType
    | BVType _ _ | FPType _ _ | RoundingModeType | TypeParameter _ =>
      simp [erase, tyBackwardSafe]
    | TupleType ts =>
      simp only [firstOrderTy, noFnSyntaxTy] at hfo
      simp only [erase, tyBackwardSafe] at h ⊢
      exact tyBackwardSafeList_erase_of_firstOrder foSorts safeFuns n v1 v2 ts hv hfo h
    | SetType u =>
      simp only [firstOrderTy, noFnSyntaxTy] at hfo
      simp only [erase, tyBackwardSafe] at h ⊢
      exact tyBackwardSafe_erase_of_firstOrder foSorts safeFuns n v1 v2 u hv hfo h
    | BagType u =>
      simp only [firstOrderTy, noFnSyntaxTy] at hfo
      simp only [erase, tyBackwardSafe] at h ⊢
      exact tyBackwardSafe_erase_of_firstOrder foSorts safeFuns n [] [] u (fun _ hx => hx) hfo h
    | MapType k v =>
      simp only [firstOrderTy, noFnSyntaxTy, Bool.and_eq_true] at hfo
      simp only [erase, tyBackwardSafe, Bool.and_eq_true] at h ⊢
      exact ⟨tyBackwardSafe_erase_of_firstOrder foSorts safeFuns n v1 v2 k hv hfo.1 h.1,
        tyBackwardSafe_erase_of_firstOrder foSorts safeFuns n v1 v2 v hv hfo.2 h.2⟩
    | ADTType _ args =>
      simp only [firstOrderTy, noFnSyntaxTy, Bool.and_eq_true] at hfo
      simp only [erase, tyBackwardSafe] at h ⊢
      exact tyBackwardSafeList_erase_of_firstOrder foSorts safeFuns n [] [] args (fun _ hx => hx) hfo.2 h
    | RefinementType x b p =>
      simp only [firstOrderTy, noFnSyntaxTy] at hfo
      simp only [erase]
      simp only [tyBackwardSafe, Bool.and_eq_true] at h
      have hb := tyBackwardSafe_erase_of_firstOrder foSorts safeFuns n v1 v2 b hv hfo h.1
      exact tyBackwardSafe_mono n (n + 1) v2 v2 (erase b) (by omega) (fun _ hx => hx) hb
    | FunctionType _ _ | PropType | «PiType» _ _ | «SigmaType» _ _ =>
      simp [firstOrderTy, noFnSyntaxTy] at hfo
termination_by n _ _ T => (n, sizeOf T)

lemma tyBackwardSafeList_erase_of_firstOrder (foSorts safeFuns : List Semantics.Id) :
    ∀ (n : Nat) (v1 v2 : List (Semantics.Id × Ty)) (ts : List Ty),
      (∀ x, (v1.lookup x).isSome = true → (v2.lookup x).isSome = true) →
      noFnSyntaxTys foSorts ts = true →
      tyBackwardSafeList safeFuns n v1 ts = true →
      tyBackwardSafeList safeFuns n v2 (erase_all ts) = true
  | n, _, _, [], _, _, _ => by simp [erase_all, tyBackwardSafeList]
  | n, v1, v2, t :: ts, hv, hfo, h => by
    simp only [noFnSyntaxTys, Bool.and_eq_true] at hfo
    simp only [erase_all, tyBackwardSafeList, Bool.and_eq_true] at h ⊢
    exact ⟨tyBackwardSafe_erase_of_firstOrder foSorts safeFuns n v1 v2 t hv hfo.1 h.1,
      tyBackwardSafeList_erase_of_firstOrder foSorts safeFuns n v1 v2 ts hv hfo.2 h.2⟩
termination_by n _ _ ts => (n, sizeOf ts)
end

lemma freeTpsBound_of_checkR0Ty {ctx : MatchCtx} {tparamsOpt : Option (List Semantics.Id)} :
    ∀ (n : Nat) (env : List (Semantics.Id × Ty)) (T0 : Ty),
      checkR0Ty ctx tparamsOpt n env T0 = true →
      freeTpsBound tparamsOpt ctx.allBoundTps T0 = true := by
  cases tparamsOpt with
  | none => intro _ _ _ _; rfl
  | some tps =>
    intro n
    induction n with
    | zero => intro _ _ h; simp [checkR0Ty] at h
    | succ n' ih =>
      have hTys : ∀ ts0 env', checkR0Tys ctx (some tps) n' env' ts0 = true →
          ((freeTpsTys ts0).all fun a => a ∈ tps || !(a ∈ ctx.allBoundTps)) = true := by
        intro ts0
        induction ts0 with
        | nil => intro _ _; rfl
        | cons t ts' iht =>
          intro env' htys
          simp only [checkR0Tys, Bool.and_eq_true] at htys
          simp only [freeTpsTys, List.all_append, Bool.and_eq_true]
          exact ⟨ih env' t htys.1, iht env' htys.2⟩
      have hPs : ∀ ps0 env' envOut, checkR0Params ctx (some tps) n' env' ps0 = some envOut →
          ((freeTpsParams ps0).all fun a => a ∈ tps || !(a ∈ ctx.allBoundTps)) = true := by
        intro ps0
        induction ps0 with
        | nil => intro _ _ _; rfl
        | cons p0 ps' ihp =>
          intro env' envOut hps
          rcases p0 with ⟨x0, t0⟩
          simp only [checkR0Params] at hps
          split at hps
          · next hc =>
            simp only [freeTpsParams, List.all_append, Bool.and_eq_true]
            exact ⟨ih env' t0 hc, ihp ((x0, erase t0) :: env') envOut hps⟩
          · cases hps
      intro env T0 h
      cases T0 with
      | IntegerType | BooleanType | UnitType
      | CharType | RealType | StringType
      | RoundingModeType | PropType
      | BVType _ _ | FPType _ _ =>
        simp [freeTpsBound, freeTpsTy]
      | TypeParameter a0 =>
        simp only [checkR0Ty] at h; exact h
      | TupleType ts0 =>
        simp only [checkR0Ty] at h
        simpa [freeTpsBound, freeTpsTy] using hTys ts0 env h
      | SetType u0 =>
        simp only [checkR0Ty] at h
        simpa [freeTpsBound, freeTpsTy] using ih env u0 h
      | BagType u0 =>
        simp only [checkR0Ty, Bool.and_eq_true] at h
        simpa [freeTpsBound, freeTpsTy] using ih [] u0 h.2
      | MapType k0 v0 =>
        simp only [checkR0Ty, Bool.and_eq_true] at h
        simp only [freeTpsBound, freeTpsTy, List.all_append, Bool.and_eq_true]
        exact ⟨ih env k0 h.1, ih env v0 h.2⟩
      | FunctionType ps0 u0 =>
        simp only [checkR0Ty, Bool.and_eq_true] at h
        simp only [freeTpsBound, freeTpsTy, List.all_append, Bool.and_eq_true]
        exact ⟨hTys ps0 env h.1, ih env u0 h.2⟩
      | ADTType s0 args0 =>
        simp only [checkR0Ty, Bool.and_eq_true] at h
        rcases h with ⟨_, hrest⟩
        cases hs0 : lookup_sort ctx.sorts0 s0 with
        | Stuck | OutOfFuel => rw [hs0] at hrest; cases hrest
        | Ok srt =>
          cases srt with
          | «Sort» _ stps _ _ =>
            cases hsk : ctx.sortKeyFlags.lookup s0 with
            | none => rw [hs0, hsk] at hrest; cases hrest
            | some kf =>
              cases hsf : ctx.sortFoFlags.lookup s0 with
              | none => rw [hs0, hsk, hsf] at hrest; cases hrest
              | some ff =>
                rw [hs0, hsk, hsf] at hrest
                simp only [Bool.and_eq_true, and_assoc] at hrest
                simpa [freeTpsBound, freeTpsTy] using hTys args0 [] hrest.2.1
      | RefinementType x0 b0 p0 =>
        simp only [checkR0Ty, Bool.and_eq_true] at h
        simpa [freeTpsBound, freeTpsTy] using ih env b0 h.1
      | «PiType» ps0 u0 | «SigmaType» ps0 u0 =>
        simp only [checkR0Ty] at h
        split at h
        · cases hps : checkR0Params ctx (some tps) n' env ps0 with
          | none => rw [hps] at h; cases h
          | some env' =>
            rw [hps] at h
            simp only [freeTpsBound, freeTpsTy, List.all_append, Bool.and_eq_true]
            exact ⟨hPs ps0 env env' hps, ih env' u0 h⟩
        · cases h

def TySafe (hG : CheckedGen N inv bi eq b1 b2 R0 Re) : Ty → Prop
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .RoundingModeType | .PropType | .TypeParameter _ => True
  | .BVType _ w => 0 < w
  | .FPType e s => 1 ≤ e ∧ 2 ≤ s
  | .TupleType ts => ∀ t ∈ ts, TySafe hG t
  | .SetType u => TySafe hG u
  | .BagType u => noBagKeyTy (lookupSortKey hG.keySorts) u = true ∧ TySafe hG u
  | .MapType k v => TySafe hG k ∧ TySafe hG v
  | .FunctionType ps u => (∀ p ∈ ps, TySafe hG p) ∧ TySafe hG u
  | .ADTType s args =>
    ∃ stps inv0 eq0 skFl sfFl,
      lookup_sort R0.sorts s = .Ok (.Sort s stps inv0 eq0) ∧
      hG.skf.lookup s = some skFl ∧ hG.sff.lookup s = some sfFl ∧
      args.length = stps.length ∧ skFl.length = stps.length ∧ sfFl.length = stps.length ∧
      checkFlaggedTps hG.keySorts hG.foSorts hG.backwardSafeFuns [] skFl sfFl args = true ∧
      ∀ a ∈ args, TySafe hG a
  | .RefinementType _ _ _ | .PiType _ _ | .SigmaType _ _ => False

lemma tySafe_erase_eq {hG : CheckedGen N inv bi eq b1 b2 R0 Re} :
    ∀ T : Ty, TySafe hG T → erase T = T := by
  intro T hT
  suffices h : ∀ (m : Nat) (U : Ty), sizeOf U < m → TySafe hG U → erase U = U from
    h (sizeOf T + 1) T (Nat.lt_succ_self _) hT
  intro m
  induction m with
  | zero => intro U hsz; omega
  | succ m' ih =>
    have ihAll : ∀ l : List Ty, sizeOf l < m' + 1 → (∀ t ∈ l, TySafe hG t) → erase_all l = l := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons t rest ihl =>
        intro hsz hl
        simp only [erase_all,
          ih t (by simp [List.cons.sizeOf_spec] at hsz; omega) (hl t List.mem_cons_self),
          ihl (by simp [List.cons.sizeOf_spec] at hsz; omega) (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
    intro U hsz hU
    cases U with
    | IntegerType | BooleanType | UnitType | CharType | RealType
    | StringType | BVType _ _ | FPType _ _ | RoundingModeType
    | PropType | TypeParameter _ => rfl
    | TupleType ts =>
      simp only [TySafe] at hU
      simp only [erase, ihAll ts (by simp [Ty.TupleType.sizeOf_spec] at hsz; omega) hU]
    | SetType u =>
      simp only [TySafe] at hU
      simp only [erase, ih u (by simp [Ty.SetType.sizeOf_spec] at hsz; omega) hU]
    | BagType u =>
      simp only [TySafe] at hU
      simp only [erase, ih u (by simp [Ty.BagType.sizeOf_spec] at hsz; omega) hU.2]
    | MapType k v =>
      simp only [TySafe] at hU
      simp only [erase,
        ih k (by simp [Ty.MapType.sizeOf_spec] at hsz; omega) hU.1,
        ih v (by simp [Ty.MapType.sizeOf_spec] at hsz; omega) hU.2]
    | FunctionType ps u =>
      simp only [TySafe] at hU
      simp only [erase,
        ihAll ps (by simp [Ty.FunctionType.sizeOf_spec] at hsz; omega) hU.1,
        ih u (by simp [Ty.FunctionType.sizeOf_spec] at hsz; omega) hU.2]
    | ADTType s args =>
      simp only [TySafe] at hU
      rcases hU with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hargs⟩
      simp only [erase, ihAll args (by simp [Ty.ADTType.sizeOf_spec] at hsz; omega) hargs]
    | RefinementType _ _ _ | «PiType» _ _ | «SigmaType» _ _ =>
      simp [TySafe] at hU

private lemma erase_not_ref_pi_sigma : ∀ (m : Nat) (T : Ty), sizeOf T < m →
    (∀ x b p, erase T ≠ .RefinementType x b p) ∧
    (∀ ps u, erase T ≠ .«PiType» ps u) ∧
    (∀ ps u, erase T ≠ .«SigmaType» ps u) := by
  intro m
  induction m with
  | zero => intro T h; omega
  | succ m' ih =>
    intro T h
    cases T with
    | RefinementType _ b _ =>
      simpa [erase] using ih b (by simp [Ty.RefinementType.sizeOf_spec] at h; omega)
    | IntegerType | BooleanType | UnitType | CharType | RealType | StringType
    | BVType _ _ | FPType _ _ | RoundingModeType | TypeParameter _ | TupleType _
    | SetType _ | BagType _ | MapType _ _ | FunctionType _ _ | ADTType _ _
    | PropType | «PiType» _ _ | «SigmaType» _ _ =>
      simp [erase]

private lemma tyBackwardSafe_ge_size_gen (foSorts safeFuns : List Semantics.Id) :
    ∀ (n m : Nat) (env : List (Semantics.Id × Ty)) (T : Ty),
      firstOrderTy foSorts T = true → erase T = T → tySize T ≤ m →
      tyBackwardSafe safeFuns n env T = true →
      tyBackwardSafe safeFuns m env T = true
  | 0, _, _, _, _, _, _, h => by simp [tyBackwardSafe] at h
  | n + 1, m, env, T, hfo, her, hm, h => by
    have hm1 : ∃ m', m = m' + 1 := ⟨m - 1, by have := tySize_resolve_ge1 T; omega⟩
    rcases hm1 with ⟨m', rfl⟩
    have ihList : ∀ (env' : List (Semantics.Id × Ty)) (ts : List Ty),
        noFnSyntaxTys foSorts ts = true → erase_all ts = ts →
        tySizeList ts ≤ m' → tyBackwardSafeList safeFuns n env' ts = true →
        tyBackwardSafeList safeFuns m' env' ts = true := by
      intro env' ts
      induction ts with
      | nil => intro _ _ _ _; simp [tyBackwardSafeList]
      | cons t rest iht =>
        intro hts herts hsz hl
        simp only [noFnSyntaxTys, Bool.and_eq_true] at hts
        simp only [erase_all, List.cons.injEq] at herts
        rcases herts with ⟨ht_er, hrest_er⟩
        simp only [tySizeList] at hsz
        simp only [tyBackwardSafeList, Bool.and_eq_true] at hl ⊢
        exact ⟨tyBackwardSafe_ge_size_gen foSorts safeFuns n m' env' t hts.1 ht_er (by omega) hl.1,
          iht hts.2 hrest_er (by omega) hl.2⟩
    cases T with
    | IntegerType | BooleanType | UnitType | CharType | RealType | StringType
    | BVType _ _ | FPType _ _ | RoundingModeType | TypeParameter _ =>
      simp [tyBackwardSafe]
    | TupleType ts =>
      simp only [firstOrderTy, noFnSyntaxTy] at hfo
      have herts : erase_all ts = ts := by simpa [erase] using her
      simp only [tySize] at hm
      simp only [tyBackwardSafe] at h ⊢
      exact ihList env ts hfo herts (by omega) h
    | SetType u =>
      simp only [firstOrderTy, noFnSyntaxTy] at hfo
      have hu : erase u = u := by simpa [erase] using her
      simp only [tySize] at hm
      simp only [tyBackwardSafe] at h ⊢
      exact tyBackwardSafe_ge_size_gen foSorts safeFuns n m' env u hfo hu (by omega) h
    | BagType u =>
      simp only [firstOrderTy, noFnSyntaxTy] at hfo
      have hu : erase u = u := by simpa [erase] using her
      simp only [tySize] at hm
      simp only [tyBackwardSafe] at h ⊢
      exact tyBackwardSafe_ge_size_gen foSorts safeFuns n m' [] u hfo hu (by omega) h
    | MapType k v =>
      simp only [firstOrderTy, noFnSyntaxTy, Bool.and_eq_true] at hfo
      have hk : erase k = k := by simpa [erase] using congrArg (fun x => match x with | .MapType a _ => a | _ => .UnitType) her
      have hv : erase v = v := by simpa [erase] using congrArg (fun x => match x with | .MapType _ b => b | _ => .UnitType) her
      simp only [tySize] at hm
      simp only [tyBackwardSafe, Bool.and_eq_true] at h ⊢
      exact ⟨tyBackwardSafe_ge_size_gen foSorts safeFuns n m' env k hfo.1 hk (by omega) h.1,
        tyBackwardSafe_ge_size_gen foSorts safeFuns n m' env v hfo.2 hv (by omega) h.2⟩
    | ADTType s args =>
      simp only [firstOrderTy, noFnSyntaxTy, Bool.and_eq_true] at hfo
      have herts : erase_all args = args := by simpa [erase] using her
      simp only [tySize] at hm
      simp only [tyBackwardSafe] at h ⊢
      exact ihList [] args hfo.2 herts (by omega) h
    | RefinementType _ b _ =>
      exact absurd her ((erase_not_ref_pi_sigma _ b (Nat.lt_succ_self _)).1 _ _ _)
    | FunctionType _ _ | PropType | «PiType» _ _ | «SigmaType» _ _ =>
      simp [firstOrderTy, noFnSyntaxTy] at hfo

lemma checkFlaggedTps_shrink_of_checkMatchTys
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {tparamsOpt : Option (List Semantics.Id)} {ck cfo : List Semantics.Id}
    {n : Nat} {env : List (Semantics.Id × Ty)} :
    ∀ {kf ff : List Bool} {tps0 tps1 : List Ty},
      checkMatchTys { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n [] tps0 tps1 = true →
      checkFlaggedTps hG.keySorts hG.foSorts hG.backwardSafeFuns env kf ff tps0 = true →
      checkFlaggedTps hG.keySorts hG.foSorts hG.backwardSafeFuns [] kf ff tps0 = true := by
  intro kf ff tps0 tps1 hcm hfl
  simp only [checkFlaggedTps, Bool.and_eq_true, beq_iff_eq] at hfl ⊢
  rcases hfl with ⟨⟨⟨hlk, hlf⟩, hk⟩, hf⟩
  refine ⟨⟨⟨hlk, hlf⟩, hk⟩, ?_⟩
  have aux : ∀ (l : List Bool) (ts us : List Ty),
      ts.length = l.length →
      checkMatchTys { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n [] ts us = true →
      ((l.zip ts).all fun p => !p.1 || (firstOrderTy hG.foSorts p.2 &&
        tyBackwardSafe hG.backwardSafeFuns (tySize p.2 + 20) env p.2)) = true →
      ((l.zip ts).all fun p => !p.1 || (firstOrderTy hG.foSorts p.2 &&
        tyBackwardSafe hG.backwardSafeFuns (tySize p.2 + 20) [] p.2)) = true := by
    intro l
    induction l with
    | nil => intro ts _ hlen _ _; cases ts <;> simp at hlen ⊢
    | cons b bs ih =>
      intro ts us hlen hm ha
      cases ts with
      | nil => simp at hlen
      | cons t rest =>
        cases us with
        | nil => rw [checkMatchTys.eq_def] at hm; dsimp only at hm; cases hm
        | cons u urest =>
          rw [checkMatchTys.eq_def] at hm; dsimp only at hm; rw [Bool.and_eq_true] at hm
          simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at ha ⊢
          refine ⟨?_, ih rest urest (Nat.succ.inj hlen) hm.2 ha.2⟩
          cases b
          · rfl
          · simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at ha ⊢
            refine ⟨ha.1.1, ?_⟩
            have hs := tyBackwardSafe_shrink_of_checkMatch n (tySize t + 20) [] env t u hm.1
              (by rw [hG.hctx]; exact ha.1.2)
            rw [hG.hctx] at hs; exact hs
  exact aux ff tps0 tps1 hlf hcm hf

lemma checkFlaggedTps_resolve (hO : O.Sound)
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {tparamsOpt : Option (List Semantics.Id)} {rk rfo : List Semantics.Id}
    {etys0 : List TypeBinding} (hTB : TenvBound O hG tparamsOpt rk rfo etys0)
    {kf ff : List Bool} {tps0 : List Ty}
    (hflag : checkFlaggedTps hG.keySorts hG.foSorts hG.backwardSafeFuns [] kf ff tps0 = true)
    (hreqK : flaggedReqOk tparamsOpt rk hG.allBound kf tps0 = true)
    (hreqF : flaggedReqOk tparamsOpt rfo hG.allBound ff tps0 = true)
    (hfb : ∀ t ∈ tps0, freeTpsBound tparamsOpt hG.allBound t = true) :
    checkFlaggedTps hG.keySorts hG.foSorts hG.backwardSafeFuns [] kf ff
      (erase_all (O.resolve_all etys0 tps0)) = true := by
  simp only [checkFlaggedTps, flaggedReqOk, Bool.and_eq_true, beq_iff_eq] at hflag hreqK hreqF ⊢
  rcases hflag with ⟨⟨⟨hlk, hlf⟩, hk⟩, hf⟩
  rw [erase_all_length, resolve_all_length hO]
  refine ⟨⟨⟨hlk, hlf⟩, ?_⟩, ?_⟩
  · have auxK : ∀ (l : List Bool) (ts : List Ty),
        ts.length = l.length →
        ((l.zip ts).all fun p => !p.1 || noBagKeyTy (lookupSortKey hG.keySorts) (erase p.2)) = true →
        ((l.zip ts).all fun p => !p.1 || tpsAllowed tparamsOpt rk hG.allBound p.2) = true →
        (∀ t ∈ ts, freeTpsBound tparamsOpt hG.allBound t = true) →
        ((l.zip (erase_all (O.resolve_all etys0 ts))).all
          fun p => !p.1 || noBagKeyTy (lookupSortKey hG.keySorts) (erase p.2)) = true := by
      intro l
      induction l with
      | nil => intro ts hlen _ _ _; cases ts <;> simp at hlen ⊢
      | cons b bs ih =>
        intro ts hlen ha hr hft
        cases ts with
        | nil => simp at hlen
        | cons t rest =>
          have hres := hO.resolve_all etys0 (t :: rest); dsimp only at hres
          rw [hres]
          simp only [erase_all, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at ha hr ⊢
          refine ⟨?_, ih rest (Nat.succ.inj hlen) ha.2 hr.2 (fun x hx => hft x (List.mem_cons_of_mem _ hx))⟩
          cases b
          · rfl
          · simp only [Bool.not_true, Bool.false_or] at ha hr ⊢
            rw [erase_erase]
            exact noBagKeyTy_resolve hO hG hTB t ha.1 hr.1 (hft t List.mem_cons_self)
    exact auxK kf tps0 hlk hk hreqK hfb
  · have auxF : ∀ (l : List Bool) (ts : List Ty),
        ts.length = l.length →
        ((l.zip ts).all fun p => !p.1 || (firstOrderTy hG.foSorts p.2 &&
          tyBackwardSafe hG.backwardSafeFuns (tySize p.2 + 20) [] p.2)) = true →
        ((l.zip ts).all fun p => !p.1 || tpsAllowed tparamsOpt rfo hG.allBound p.2) = true →
        (∀ t ∈ ts, freeTpsBound tparamsOpt hG.allBound t = true) →
        ((l.zip (erase_all (O.resolve_all etys0 ts))).all fun p => !p.1 || (firstOrderTy hG.foSorts p.2 &&
          tyBackwardSafe hG.backwardSafeFuns (tySize p.2 + 20) [] p.2)) = true := by
      intro l
      induction l with
      | nil => intro ts hlen _ _ _; cases ts <;> simp at hlen ⊢
      | cons b bs ih =>
        intro ts hlen ha hr hft
        cases ts with
        | nil => simp at hlen
        | cons t rest =>
          have hres := hO.resolve_all etys0 (t :: rest); dsimp only at hres
          rw [hres]
          simp only [erase_all, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at ha hr ⊢
          refine ⟨?_, ih rest (Nat.succ.inj hlen) ha.2 hr.2 (fun x hx => hft x (List.mem_cons_of_mem _ hx))⟩
          cases b
          · rfl
          · simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at ha hr ⊢
            have hfo_r := firstOrderTy_resolve hO hG hTB t ha.1.1 hr.1 (hft t List.mem_cons_self)
            have hfo_e := firstOrderTy_erase _ hfo_r
            refine ⟨hfo_e, ?_⟩
            have hb_r := tyBackwardSafe_resolve_fo hO hG hTB t (tySize t + 20) [] []
              (fun _ hx => hx) ha.1.1 hr.1 (hft t List.mem_cons_self) ha.1.2
            have hb_e := tyBackwardSafe_erase_of_firstOrder hG.foSorts hG.backwardSafeFuns
              (tySize (O.resolve etys0 t) + 20) [] [] (O.resolve etys0 t) (fun _ hx => hx) hfo_r hb_r
            exact tyBackwardSafe_ge_size_gen hG.foSorts hG.backwardSafeFuns
              (tySize (O.resolve etys0 t) + 20) (tySize (erase (O.resolve etys0 t)) + 20) []
              (erase (O.resolve etys0 t)) hfo_e (erase_erase _) (by omega) hb_e
    exact auxF ff tps0 hlf hf hreqF hfb

def TenvTySafe (O : Oracle) (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    (etys0 : List TypeBinding) : Prop :=
  ∀ a x u uenv, lookup_type etys0 a = some (.TypeBinding x u uenv) →
    TySafe hG (erase (O.resolve uenv u))

def TenvBoundAll (tparamsOpt : Option (List Semantics.Id)) (etys0 : List TypeBinding) : Prop :=
  ∀ B, tparamsOpt = some B → ∀ a ∈ B, (lookup_type etys0 a).isSome = true

lemma tenvTySafe_nil {hG : CheckedGen N inv bi eq b1 b2 R0 Re} :
    TenvTySafe O hG [] := by
  intro a x u uenv h; cases h

lemma tenvBoundAll_none : TenvBoundAll none [] := by
  intro B h; cases h

lemma tenvBoundAll_bind {B : List Semantics.Id} {tps0 : List Ty} {etys0 : List TypeBinding}
    (hlen : tps0.length = B.length) :
    TenvBoundAll (some B) (bind_types B tps0 etys0) := by
  intro B' hB a ha
  cases hB
  induction B generalizing tps0 with
  | nil => cases ha
  | cons b bs ih =>
    cases tps0 with
    | nil => cases hlen
    | cons t ts =>
      simp only [bind_types, lookup_type]
      by_cases hab : a = b
      · subst hab; simp
      · simp only [hab, ↓reduceDIte]
        rcases List.mem_cons.1 ha with rfl | ha'
        · exact absurd rfl hab
        · exact ih (Nat.succ.inj hlen) ha'

lemma checkMatchTy_mono_erased {ctx : MatchCtx} {tparamsOpt : Option (List Semantics.Id)} :
    ∀ {n m : Nat} {env : List (Semantics.Id × Ty)} {T0 T1 : Ty},
      n ≤ m → erase T0 = T0 →
      checkMatchTy ctx tparamsOpt n env T0 T1 = true →
      checkMatchTy ctx tparamsOpt m env T0 T1 = true
  | 0, _, _, _, _, _, _, h => by rw [checkMatchTy.eq_def] at h; cases h
  | n + 1, m, env, T0, T1, hnm, her, h => by
    cases m with
    | zero => omega
    | succ m' =>
      have hTys : ∀ {ts0 ts1 : List Ty} {env' : List (Semantics.Id × Ty)},
          (∀ t ∈ ts0, erase t = t) →
          checkMatchTys ctx tparamsOpt n env' ts0 ts1 = true →
          checkMatchTys ctx tparamsOpt m' env' ts0 ts1 = true := by
        intro ts0
        induction ts0 with
        | nil =>
          intro ts1 env' _ htys
          cases ts1 with
          | nil => rw [checkMatchTys.eq_def]
          | cons _ _ => rw [checkMatchTys.eq_def] at htys; cases htys
        | cons t ts ih =>
          intro ts1 env' hts htys
          cases ts1 with
          | nil => rw [checkMatchTys.eq_def] at htys; cases htys
          | cons u us =>
            rw [checkMatchTys.eq_def, Bool.and_eq_true] at htys ⊢
            exact ⟨checkMatchTy_mono_erased (Nat.succ_le_succ_iff.1 hnm)
              (hts t List.mem_cons_self) htys.1,
              ih (fun x hx => hts x (List.mem_cons_of_mem _ hx)) htys.2⟩
      cases T0 with
      | IntegerType | BooleanType | UnitType | CharType | RealType | StringType
      | RoundingModeType | PropType | BVType _ _ | FPType _ _ | TypeParameter _ =>
        cases T1 <;> rw [checkMatchTy.eq_def] at h ⊢ <;> exact h
      | TupleType ts0 =>
        cases T1 with
        | TupleType ts1 =>
          rw [checkMatchTy.eq_def] at h ⊢
          have hts : ∀ t ∈ ts0, erase t = t := by
            intro t ht
            have he : erase_all ts0 = ts0 := by simpa [erase] using her
            exact erase_all_mem he ht
          exact hTys hts h
        | _ => rw [checkMatchTy.eq_def] at h; cases h
      | SetType u0 =>
        cases T1 with
        | SetType u1 =>
          rw [checkMatchTy.eq_def] at h ⊢
          have hu : erase u0 = u0 := congrArg (fun x => match x with | .SetType u => u | _ => .UnitType) her
          exact checkMatchTy_mono_erased (Nat.succ_le_succ_iff.1 hnm) hu h
        | _ => rw [checkMatchTy.eq_def] at h; cases h
      | BagType u0 =>
        cases T1 with
        | ADTType b us =>
          cases us with
          | cons u1 us' =>
            cases us' with
            | nil =>
              rw [checkMatchTy.eq_def] at h ⊢
              simp only [Bool.and_eq_true] at h ⊢
              have hu : erase u0 = u0 := congrArg (fun x => match x with | .BagType u => u | _ => .UnitType) her
              exact ⟨h.1, checkMatchTy_mono_erased (Nat.succ_le_succ_iff.1 hnm) hu h.2⟩
            | cons _ _ => rw [checkMatchTy.eq_def] at h; cases h
          | nil => rw [checkMatchTy.eq_def] at h; cases h
        | _ => rw [checkMatchTy.eq_def] at h; cases h
      | MapType k0 v0 =>
        cases T1 with
        | MapType k1 v1 =>
          rw [checkMatchTy.eq_def] at h ⊢
          simp only [Bool.and_eq_true] at h ⊢
          have hk : erase k0 = k0 := congrArg (fun x => match x with | .MapType k _ => k | _ => .UnitType) her
          have hv : erase v0 = v0 := congrArg (fun x => match x with | .MapType _ v => v | _ => .UnitType) her
          exact ⟨checkMatchTy_mono_erased (Nat.succ_le_succ_iff.1 hnm) hk h.1,
            checkMatchTy_mono_erased (Nat.succ_le_succ_iff.1 hnm) hv h.2⟩
        | _ => rw [checkMatchTy.eq_def] at h; cases h
      | FunctionType ps0 u0 =>
        cases T1 with
        | FunctionType ps1 u1 =>
          rw [checkMatchTy.eq_def] at h ⊢
          simp only [Bool.and_eq_true] at h ⊢
          have hps : ∀ p ∈ ps0, erase p = p := by
            intro p hp
            have he : erase_all ps0 = ps0 := by simp [erase] at her; exact her.1
            exact erase_all_mem he hp
          have hu : erase u0 = u0 := congrArg (fun x => match x with | .FunctionType _ u => u | _ => .UnitType) her
          exact ⟨hTys hps h.1, checkMatchTy_mono_erased (Nat.succ_le_succ_iff.1 hnm) hu h.2⟩
        | _ => rw [checkMatchTy.eq_def] at h; cases h
      | ADTType s0 args0 =>
        cases T1 with
        | ADTType s1 args1 =>
          rw [checkMatchTy.eq_def] at h ⊢
          dsimp only at h ⊢
          split at h
          · simp only [Bool.and_eq_true, and_assoc] at h ⊢
            have hargs : ∀ a ∈ args0, erase a = a := by
              intro a ha
              have he : erase_all args0 = args0 := by simpa [erase] using her
              exact erase_all_mem he ha
            exact ⟨h.1, h.2.1, h.2.2.1, hTys hargs h.2.2.2.1, h.2.2.2.2⟩
          · simp at h
        | _ => rw [checkMatchTy.eq_def] at h; cases h
      | RefinementType _ b _ =>
        exact absurd her ((erase_not_ref_pi_sigma _ b (Nat.lt_succ_self _)).1 _ _ _)
      | «PiType» _ _ =>
        exact absurd her ((erase_not_ref_pi_sigma _ _ (Nat.lt_succ_self _)).2.1 _ _)
      | «SigmaType» _ _ =>
        exact absurd her ((erase_not_ref_pi_sigma _ _ (Nat.lt_succ_self _)).2.2 _ _)

private lemma flaggedReqOk_none (allBound : List Semantics.Id) :
    ∀ (fl : List Bool) (ts : List Ty), flaggedReqOk none [] allBound fl ts = true
  | [], _ => rfl
  | _ :: _, [] => rfl
  | b :: bs, t :: ts => by
    simp only [flaggedReqOk, List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
    exact ⟨by simp [tpsAllowed], flaggedReqOk_none allBound bs ts⟩

lemma tySafe_checkMatchTy_self {hG : CheckedGen N inv bi eq b1 b2 R0 Re} :
    ∀ T : Ty, TySafe hG T → checkMatchTy hG.ctx none (tySize T + 20) [] T (encTy N T) = true := by
  intro T hT
  suffices h : ∀ (m : Nat) (U : Ty), sizeOf U < m → TySafe hG U →
      checkMatchTy hG.ctx none (tySize U + 20) [] U (encTy N U) = true from
    h (sizeOf T + 1) T (Nat.lt_succ_self _) hT
  intro m
  induction m with
  | zero => intro U hsz; omega
  | succ m' ih =>
    have ihTys : ∀ (l : List Ty) (k : Nat), sizeOf l < m' + 1 →
        (∀ t ∈ l, TySafe hG t) → tySizeList l + 20 ≤ k →
        checkMatchTys hG.ctx none k [] l (encTys N l) = true := by
      intro l
      induction l with
      | nil => intro k _ _ _; rw [encTys, checkMatchTys.eq_def]
      | cons t rest iht =>
        intro k hsz hl hk
        rw [encTys, checkMatchTys.eq_def]; dsimp only
        rw [Bool.and_eq_true]
        have ht := ih t (by simp [List.cons.sizeOf_spec] at hsz; omega) (hl t List.mem_cons_self)
        have hrest := iht k (by simp [List.cons.sizeOf_spec] at hsz; omega)
          (fun x hx => hl x (List.mem_cons_of_mem _ hx)) (by simp [tySizeList] at hk; omega)
        exact ⟨checkMatchTy_mono_erased (by simp [tySizeList] at hk; omega)
            (tySafe_erase_eq t (hl t List.mem_cons_self)) ht, hrest⟩
    intro U hsz hU
    cases U with
    | IntegerType | BooleanType | UnitType | CharType | RealType
    | StringType | RoundingModeType | PropType =>
      simp only [encTy, tySize]; rw [checkMatchTy.eq_def]
    | BVType s w =>
      simp only [TySafe] at hU
      simp only [encTy, tySize]; rw [checkMatchTy.eq_def]; simp [hU]
    | FPType e s =>
      simp only [TySafe] at hU
      simp only [encTy, tySize]; rw [checkMatchTy.eq_def]; simp [hU.1, hU.2]
    | TypeParameter a =>
      simp only [encTy, tySize]; rw [checkMatchTy.eq_def]; simp [freeTpsBound]
    | TupleType ts =>
      simp only [TySafe] at hU
      rw [encTy, checkMatchTy.eq_def]; dsimp only
      exact ihTys ts (tySize (Ty.TupleType ts) + 19) (by simp [Ty.TupleType.sizeOf_spec] at hsz; omega)
        hU (by simp [tySize])
    | SetType u =>
      simp only [TySafe] at hU
      rw [encTy, checkMatchTy.eq_def]; dsimp only
      exact checkMatchTy_mono_erased (by simp [tySize]) (tySafe_erase_eq u hU)
        (ih u (by simp [Ty.SetType.sizeOf_spec] at hsz; omega) hU)
    | BagType u =>
      simp only [TySafe] at hU
      rw [encTy, checkMatchTy.eq_def]; dsimp only
      have hctxN : hG.ctx.N = N := congrArg MatchCtx.N hG.hctx
      have hctxK : hG.ctx.keySorts = hG.keySorts := congrArg MatchCtx.keySorts hG.hctx
      simp only [hctxN, hctxK, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, tySafe_erase_eq u hU.2, hU.1]
      exact ⟨by simp [tpsAllowed],
        checkMatchTy_mono_erased (by simp [tySize]) (tySafe_erase_eq u hU.2)
          (ih u (by simp [Ty.BagType.sizeOf_spec] at hsz; omega) hU.2)⟩
    | MapType k v =>
      simp only [TySafe] at hU
      rw [encTy, checkMatchTy.eq_def]; dsimp only; rw [Bool.and_eq_true]
      exact ⟨checkMatchTy_mono_erased (by simp [tySize]; omega) (tySafe_erase_eq k hU.1)
          (ih k (by simp [Ty.MapType.sizeOf_spec] at hsz; omega) hU.1),
        checkMatchTy_mono_erased (by simp [tySize]) (tySafe_erase_eq v hU.2)
          (ih v (by simp [Ty.MapType.sizeOf_spec] at hsz; omega) hU.2)⟩
    | FunctionType ps u =>
      simp only [TySafe] at hU
      rw [encTy, checkMatchTy.eq_def]; dsimp only; rw [Bool.and_eq_true]
      exact ⟨ihTys ps (tySize (.FunctionType ps u) + 19)
          (by simp [Ty.FunctionType.sizeOf_spec] at hsz; omega) hU.1 (by simp [tySize]; omega),
        checkMatchTy_mono_erased (by simp [tySize]) (tySafe_erase_eq u hU.2)
          (ih u (by simp [Ty.FunctionType.sizeOf_spec] at hsz; omega) hU.2)⟩
    | ADTType s args =>
      simp only [TySafe] at hU
      rcases hU with ⟨stps, inv0, eq0, skFl, sfFl, hs0, hsk, hsf, hlen, _, _, hflag, hargs⟩
      obtain ⟨hne, _⟩ := lookup_sort_R0_Re hG hs0
      rw [encTy, checkMatchTy.eq_def]; dsimp only
      rw [hG.hctx]; dsimp only
      rw [beq_self_eq_true, Bool.true_and, bne_iff_ne.2 hne, Bool.true_and, hs0, hsk, hsf]
      dsimp only
      simp only [Bool.and_eq_true, beq_iff_eq, hlen, true_and]
      have hts := ihTys args (tySize (.ADTType s args) + 19)
        (by simp [Ty.ADTType.sizeOf_spec] at hsz; omega) hargs (by simp [tySize])
      refine ⟨⟨⟨?_, hflag⟩, flaggedReqOk_none hG.allBound skFl args⟩,
        flaggedReqOk_none hG.allBound sfFl args⟩
      simpa [hG.hctx] using hts
    | RefinementType _ _ _ | «PiType» _ _ | «SigmaType» _ _ =>
      simp [TySafe] at hU

lemma tySafe_of_checkMatchTy (hO : O.Sound)
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {tparamsOpt : Option (List Semantics.Id)} {rk rfo ck cfo : List Semantics.Id}
    {etys0 : List TypeBinding}
    (hTB : TenvBound O hG tparamsOpt rk rfo etys0)
    (hBA : TenvBoundAll tparamsOpt etys0)
    (hTS : TenvTySafe O hG etys0)
    (hck : ∀ a ∈ ck, a ∈ rk) (hcfo : ∀ a ∈ cfo, a ∈ rfo) :
    ∀ (n : Nat) (env : List (Semantics.Id × Ty)) (T0 T1 : Ty),
      checkMatchTy { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n env T0 T1 = true →
      TySafe hG (erase (O.resolve etys0 T0)) := by
  intro n
  induction n with
  | zero => intro _ _ _ h; rw [checkMatchTy.eq_def] at h; cases h
  | succ n' ih =>
    have hPs : ∀ (ps0 ps1 : List Param) (env envOut : List (Semantics.Id × Ty)),
        checkMatchParams { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n' env ps0 ps1 = some envOut →
        ∀ t ∈ erase_params (O.resolve_params etys0 ps0), TySafe hG t := by
      intro ps0
      induction ps0 with
      | nil =>
        intro ps1 env envOut _ t ht
        rw [hO.resolve_params] at ht
        simp [erase_params] at ht
      | cons p0 ps ihp =>
        intro ps1 env envOut hmp t ht
        rcases p0 with ⟨x0, t0⟩
        cases ps1 with
        | nil => rw [checkMatchParams.eq_def] at hmp; cases hmp
        | cons p1 rest1 =>
          rcases p1 with ⟨x1, t1⟩
          rw [checkMatchParams.eq_def] at hmp
          dsimp only at hmp
          split_ifs at hmp with hc
          simp only [Bool.and_eq_true] at hc
          have hres := hO.resolve_params etys0 (.Param x0 t0 :: ps)
          dsimp only at hres
          rw [hres] at ht
          simp only [erase_params, List.mem_cons] at ht
          rcases ht with rfl | ht'
          · exact ih env t0 t1 hc.2
          · exact ihp rest1 ((x0, erase t0) :: env) envOut hmp t ht'
    intro env T0 T1 hcm
    cases T0 with
    | IntegerType | BooleanType | UnitType | CharType | RealType | StringType
    | RoundingModeType | PropType =>
      rw [hO.resolve]; dsimp only; simp [erase, TySafe]
    | BVType s0 w0 =>
      cases T1 <;> rw [checkMatchTy.eq_def] at hcm <;> try cases hcm
      dsimp only at hcm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcm
      rw [hO.resolve]; dsimp only; simp only [erase, TySafe]; exact hcm.2
    | FPType e0 s0 =>
      cases T1 <;> rw [checkMatchTy.eq_def] at hcm <;> try cases hcm
      dsimp only at hcm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcm
      rw [hO.resolve]; dsimp only; simp only [erase, TySafe]; exact hcm.2
    | TypeParameter a0 =>
      cases T1 <;> rw [checkMatchTy.eq_def] at hcm <;> try cases hcm
      dsimp only at hcm
      simp only [Bool.and_eq_true, beq_iff_eq] at hcm
      rw [hO.resolve]; dsimp only
      cases hl : lookup_type etys0 a0 with
      | some b =>
        rcases b with ⟨x, u, uenv⟩
        exact hTS a0 x u uenv hl
      | none =>
        simp only [erase, TySafe]
    | TupleType ts0 =>
      cases T1 with
      | TupleType ts1 =>
        rw [checkMatchTy.eq_def] at hcm; dsimp only at hcm
        rw [hO.resolve]; dsimp only; simp only [erase, TySafe]
        intro t ht
        induction ts0 generalizing ts1 with
        | nil =>
          rw [hO.resolve_all] at ht; simp [erase_all] at ht
        | cons a as ihT =>
          cases ts1 with
          | nil => rw [checkMatchTys.eq_def] at hcm; dsimp only at hcm; cases hcm
          | cons b bs =>
            rw [checkMatchTys.eq_def] at hcm; dsimp only at hcm
            rw [Bool.and_eq_true] at hcm
            have hr := hO.resolve_all etys0 (a :: as); dsimp only at hr
            rw [hr] at ht
            simp only [erase_all, List.mem_cons] at ht
            rcases ht with rfl | ht'
            · exact ih env a b hcm.1
            · exact ihT bs hcm.2 ht'
      | _ => rw [checkMatchTy.eq_def] at hcm; dsimp only at hcm; cases hcm
    | SetType u0 =>
      cases T1 with
      | SetType u1 =>
        rw [checkMatchTy.eq_def] at hcm; dsimp only at hcm
        rw [hO.resolve]; dsimp only; simp only [erase, TySafe]; exact ih env u0 u1 hcm
      | _ => rw [checkMatchTy.eq_def] at hcm; dsimp only at hcm; cases hcm
    | BagType u0 =>
      cases T1 with
      | ADTType b us =>
        cases us with
        | cons u1 us' =>
          cases us' with
          | nil =>
            rw [checkMatchTy.eq_def] at hcm; dsimp only at hcm
            simp only [Bool.and_eq_true] at hcm
            have hctxK : { hG.ctx with reqK := ck, reqFo := cfo }.keySorts = hG.keySorts := by rw [hG.hctx]
            have hctxA : { hG.ctx with reqK := ck, reqFo := cfo }.allBoundTps = hG.allBound := by rw [hG.hctx]
            have hnb := noBagKeyTy_resolve hO hG hTB u0
              (by rw [hctxK] at hcm; exact hcm.1.1.2)
              (tpsAllowed_mono_req hck (by rw [hctxA] at hcm; exact hcm.1.2))
              (by simpa [hG.hctx] using freeTpsBound_of_checkMatchTy n' [] u0 u1 hcm.2)
            rw [hO.resolve]; dsimp only; simp only [erase, TySafe]
            exact ⟨hnb, ih [] u0 u1 hcm.2⟩
          | cons _ _ => rw [checkMatchTy.eq_def] at hcm; dsimp only at hcm; cases hcm
        | nil => rw [checkMatchTy.eq_def] at hcm; dsimp only at hcm; cases hcm
      | _ => rw [checkMatchTy.eq_def] at hcm; dsimp only at hcm; cases hcm
    | MapType k0 v0 =>
      cases T1 with
      | MapType k1 v1 =>
        rw [checkMatchTy.eq_def] at hcm; dsimp only at hcm
        rw [Bool.and_eq_true] at hcm
        rw [hO.resolve]; dsimp only; simp only [erase, TySafe]
        exact ⟨ih env k0 k1 hcm.1, ih env v0 v1 hcm.2⟩
      | _ => rw [checkMatchTy.eq_def] at hcm; dsimp only at hcm; cases hcm
    | FunctionType ps0 u0 =>
      cases T1 with
      | FunctionType ps1 u1 =>
        rw [checkMatchTy.eq_def] at hcm; dsimp only at hcm
        rw [Bool.and_eq_true] at hcm
        rw [hO.resolve]; dsimp only; simp only [erase, TySafe]
        refine ⟨fun p hp => ?_, ih env u0 u1 hcm.2⟩
        induction ps0 generalizing ps1 with
        | nil => rw [hO.resolve_all] at hp; simp [erase_all] at hp
        | cons a as ihp =>
          cases ps1 with
          | nil => rw [checkMatchTys.eq_def] at hcm; dsimp only at hcm; cases hcm.1
          | cons b bs =>
            rw [checkMatchTys.eq_def] at hcm; dsimp only at hcm
            rw [Bool.and_eq_true] at hcm
            have hr := hO.resolve_all etys0 (a :: as); dsimp only at hr
            rw [hr] at hp; simp only [erase_all, List.mem_cons] at hp
            rcases hp with rfl | hp'
            · exact ih env a b hcm.1.1
            · exact ihp bs ⟨hcm.1.2, hcm.2⟩ hp'
      | _ => rw [checkMatchTy.eq_def] at hcm; dsimp only at hcm; cases hcm
    | ADTType s0 args0 =>
      cases T1 with
      | ADTType s1 args1 =>
        rw [checkMatchTy.eq_def] at hcm
        dsimp only at hcm
        have hctxS : { hG.ctx with reqK := ck, reqFo := cfo }.sorts0 = R0.sorts := by rw [hG.hctx]
        have hctxSK : { hG.ctx with reqK := ck, reqFo := cfo }.sortKeyFlags = hG.skf := by rw [hG.hctx]
        have hctxSF : { hG.ctx with reqK := ck, reqFo := cfo }.sortFoFlags = hG.sff := by rw [hG.hctx]
        have hctxK : { hG.ctx with reqK := ck, reqFo := cfo }.keySorts = hG.keySorts := by rw [hG.hctx]
        have hctxF : { hG.ctx with reqK := ck, reqFo := cfo }.foSorts = hG.foSorts := by rw [hG.hctx]
        have hctxB : { hG.ctx with reqK := ck, reqFo := cfo }.backwardSafeFuns = hG.backwardSafeFuns := by rw [hG.hctx]
        have hctxA : { hG.ctx with reqK := ck, reqFo := cfo }.allBoundTps = hG.allBound := by rw [hG.hctx]
        cases hs0 : lookup_sort R0.sorts s0 with
        | Stuck | OutOfFuel => rw [hctxS, hs0] at hcm; simp at hcm
        | Ok srt =>
          cases srt with
          | «Sort» sid stps inv0 eq0 =>
            cases hsk : hG.skf.lookup s0 with
            | none => rw [hctxS, hs0, hctxSK, hsk] at hcm; simp at hcm
            | some skFl =>
              cases hsf : hG.sff.lookup s0 with
              | none => rw [hctxS, hs0, hctxSK, hsk, hctxSF, hsf] at hcm; simp at hcm
              | some sfFl =>
                rw [hctxS, hs0, hctxSK, hsk, hctxSF, hsf] at hcm
                dsimp only at hcm
                simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hcm
                rcases hcm with ⟨_, _, hlen, hcm_args, hflag, hreqK, hreqF⟩
                rw [hctxK, hctxF, hctxB] at hflag
                rw [hctxA] at hreqK hreqF
                obtain ⟨rfl, hs_mem⟩ := lookup_sort_eq_ok hs0
                have hs_info := hG.hsorts _ stps inv0 eq0 hs_mem
                obtain ⟨_, ⟨skFl', sfFl', hsk', hsf', hskL', hsfL', _⟩, _⟩ := hs_info
                rw [hsk] at hsk'; cases hsk'
                rw [hsf] at hsf'; cases hsf'
                have hcm_args0 : checkMatchTys { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n' [] args0 args1 = true := by
                  rw [hG.hctx] at hcm_args ⊢; exact hcm_args
                have hfb_args : ∀ t ∈ args0, freeTpsBound tparamsOpt hG.allBound t = true := by
                  intro t ht
                  clear hs0 hsk hsf hflag hreqK hreqF hskL' hsfL' hlen hcm_args hs_mem
                  induction args0 generalizing args1 with
                  | nil => cases ht
                  | cons a as iha =>
                    cases args1 with
                    | nil => rw [checkMatchTys.eq_def] at hcm_args0; dsimp only at hcm_args0; cases hcm_args0
                    | cons b bs =>
                      rw [checkMatchTys.eq_def] at hcm_args0; dsimp only at hcm_args0
                      rw [Bool.and_eq_true] at hcm_args0
                      rcases List.mem_cons.1 ht with rfl | ht'
                      · simpa [hG.hctx] using freeTpsBound_of_checkMatchTy n' [] t b hcm_args0.1
                      · exact iha bs hcm_args0.2 ht'
                have hflag_res := checkFlaggedTps_resolve hO hTB hflag
                  (flaggedReqOk_mono_req hck hreqK) (flaggedReqOk_mono_req hcfo hreqF) hfb_args
                rw [hO.resolve]; dsimp only; simp only [erase, TySafe]
                refine ⟨stps, inv0, eq0, skFl, sfFl, hs0, hsk, hsf, ?_, hskL', hsfL', hflag_res, ?_⟩
                · rw [erase_all_length, resolve_all_length hO, hlen]
                · intro a ha
                  clear hs0 hsk hsf hflag hreqK hreqF hskL' hsfL' hfb_args hflag_res hlen hcm_args hs_mem
                  induction args0 generalizing args1 with
                  | nil => rw [hO.resolve_all] at ha; simp [erase_all] at ha
                  | cons x xs ihx =>
                    cases args1 with
                    | nil => rw [checkMatchTys.eq_def] at hcm_args0; dsimp only at hcm_args0; cases hcm_args0
                    | cons y ys =>
                      rw [checkMatchTys.eq_def] at hcm_args0; dsimp only at hcm_args0
                      rw [Bool.and_eq_true] at hcm_args0
                      have hr := hO.resolve_all etys0 (x :: xs); dsimp only at hr
                      rw [hr] at ha; simp only [erase_all, List.mem_cons] at ha
                      rcases ha with rfl | ha'
                      · exact ih [] x y hcm_args0.1
                      · exact ihx ys hcm_args0.2 ha'
      | _ => rw [checkMatchTy.eq_def] at hcm; dsimp only at hcm; cases hcm
    | RefinementType _ b0 _ =>
      obtain ⟨_, b1', _, _, _, hcm', _⟩ := checkMatchTy_Refinement_inv hcm
      rw [hO.resolve]; dsimp only; simp only [erase]
      exact ih env b0 b1' hcm'
    | «PiType» ps0 u0 =>
      cases T1 with
      | «PiType» ps1 u1 =>
        rw [checkMatchTy.eq_def] at hcm; dsimp only at hcm
        split_ifs at hcm with hnd
        cases hmp : checkMatchParams { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n' env ps0 ps1 with
        | none => rw [hmp] at hcm; cases hcm
        | some env' =>
          rw [hmp] at hcm
          rw [hO.resolve]; dsimp only; simp only [erase, TySafe]
          exact ⟨hPs ps0 ps1 env env' hmp, ih env' u0 u1 hcm⟩
      | _ => rw [checkMatchTy.eq_def] at hcm; dsimp only at hcm; cases hcm
    | «SigmaType» ps0 u0 =>
      cases T1 with
      | «SigmaType» ps1 u1 =>
        rw [checkMatchTy.eq_def] at hcm; dsimp only at hcm
        split_ifs at hcm with hnd
        cases hmp : checkMatchParams { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n' env ps0 ps1 with
        | none => rw [hmp] at hcm; cases hcm
        | some env' =>
          rw [hmp] at hcm
          rw [hO.resolve]; dsimp only; simp only [erase, TySafe]
          intro t ht
          rw [append_types_eq_append] at ht
          rcases List.mem_append.1 ht with ht1 | ht2
          · exact hPs ps0 ps1 env env' hmp t ht1
          · simp only [List.mem_singleton] at ht2; subst ht2
            exact ih env' u0 u1 hcm
      | _ => rw [checkMatchTy.eq_def] at hcm; dsimp only at hcm; cases hcm

lemma tySafe_of_checkR0Ty (hO : O.Sound)
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {tparamsOpt : Option (List Semantics.Id)} {rk rfo ck cfo : List Semantics.Id}
    {etys0 : List TypeBinding}
    (hTB : TenvBound O hG tparamsOpt rk rfo etys0)
    (hBA : TenvBoundAll tparamsOpt etys0)
    (hTS : TenvTySafe O hG etys0)
    (hck : ∀ a ∈ ck, a ∈ rk) (hcfo : ∀ a ∈ cfo, a ∈ rfo) :
    ∀ (n : Nat) (env : List (Semantics.Id × Ty)) (T0 : Ty),
      checkR0Ty { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n env T0 = true →
      TySafe hG (erase (O.resolve etys0 T0)) := by
  intro n
  induction n with
  | zero => intro _ _ h; simp [checkR0Ty] at h
  | succ n' ih =>
    have hPs : ∀ (ps0 : List Param) (env envOut : List (Semantics.Id × Ty)),
        checkR0Params { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n' env ps0 = some envOut →
        ∀ t ∈ erase_params (O.resolve_params etys0 ps0), TySafe hG t := by
      intro ps0
      induction ps0 with
      | nil =>
        intro env envOut _ t ht; rw [hO.resolve_params] at ht; simp [erase_params] at ht
      | cons p0 ps ihp =>
        intro env envOut hmp t ht
        rcases p0 with ⟨x0, t0⟩
        simp only [checkR0Params] at hmp
        split_ifs at hmp with hc
        have hres := hO.resolve_params etys0 (.Param x0 t0 :: ps); dsimp only at hres
        rw [hres] at ht; simp only [erase_params, List.mem_cons] at ht
        rcases ht with rfl | ht'
        · exact ih env t0 hc
        · exact ihp ((x0, erase t0) :: env) envOut hmp t ht'
    intro env T0 hcm
    cases T0 with
    | IntegerType | BooleanType | UnitType | CharType | RealType | StringType
    | RoundingModeType | PropType =>
      rw [hO.resolve]; dsimp only; simp [erase, TySafe]
    | BVType s0 w0 =>
      simp only [checkR0Ty, decide_eq_true_eq] at hcm
      rw [hO.resolve]; dsimp only; simp only [erase, TySafe]; exact hcm
    | FPType e0 s0 =>
      simp only [checkR0Ty, decide_eq_true_eq] at hcm
      rw [hO.resolve]; dsimp only; simp only [erase, TySafe]; exact hcm
    | TypeParameter a0 =>
      simp only [checkR0Ty] at hcm
      rw [hO.resolve]; dsimp only
      cases hl : lookup_type etys0 a0 with
      | some b => rcases b with ⟨x, u, uenv⟩; exact hTS a0 x u uenv hl
      | none => simp only [erase, TySafe]
    | TupleType ts0 =>
      simp only [checkR0Ty] at hcm
      rw [hO.resolve]; dsimp only; simp only [erase, TySafe]
      intro t ht
      induction ts0 with
      | nil => rw [hO.resolve_all] at ht; simp [erase_all] at ht
      | cons a as ihT =>
        simp only [checkR0Tys, Bool.and_eq_true] at hcm
        have hr := hO.resolve_all etys0 (a :: as); dsimp only at hr
        rw [hr] at ht; simp only [erase_all, List.mem_cons] at ht
        rcases ht with rfl | ht'
        · exact ih env a hcm.1
        · exact ihT hcm.2 ht'
    | SetType u0 =>
      simp only [checkR0Ty] at hcm
      rw [hO.resolve]; dsimp only; simp only [erase, TySafe]; exact ih env u0 hcm
    | BagType u0 =>
      simp only [checkR0Ty, Bool.and_eq_true] at hcm
      have hctxK : { hG.ctx with reqK := ck, reqFo := cfo }.keySorts = hG.keySorts := by rw [hG.hctx]
      have hctxA : { hG.ctx with reqK := ck, reqFo := cfo }.allBoundTps = hG.allBound := by rw [hG.hctx]
      have hfb := freeTpsBound_of_checkR0Ty n' [] u0 hcm.2
      rw [hctxA] at hfb
      have hnb := noBagKeyTy_resolve hO hG hTB u0
        (by rw [hctxK] at hcm; exact hcm.1.1)
        (tpsAllowed_mono_req hck (by rw [hctxA] at hcm; exact hcm.1.2)) hfb
      rw [hO.resolve]; dsimp only; simp only [erase, TySafe]
      exact ⟨hnb, ih [] u0 hcm.2⟩
    | MapType k0 v0 =>
      simp only [checkR0Ty, Bool.and_eq_true] at hcm
      rw [hO.resolve]; dsimp only; simp only [erase, TySafe]; exact ⟨ih env k0 hcm.1, ih env v0 hcm.2⟩
    | FunctionType ps0 u0 =>
      simp only [checkR0Ty, Bool.and_eq_true] at hcm
      rw [hO.resolve]; dsimp only; simp only [erase, TySafe]
      refine ⟨fun p hp => ?_, ih env u0 hcm.2⟩
      induction ps0 with
      | nil => rw [hO.resolve_all] at hp; simp [erase_all] at hp
      | cons a as ihp =>
        simp only [checkR0Tys, Bool.and_eq_true] at hcm
        have hr := hO.resolve_all etys0 (a :: as); dsimp only at hr
        rw [hr] at hp; simp only [erase_all, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact ih env a hcm.1.1
        · exact ihp ⟨hcm.1.2, hcm.2⟩ hp'
    | ADTType s0 args0 =>
      simp only [checkR0Ty, Bool.and_eq_true, bne_iff_ne] at hcm
      rcases hcm with ⟨_, hrest⟩
      have hctxS : { hG.ctx with reqK := ck, reqFo := cfo }.sorts0 = R0.sorts := by rw [hG.hctx]
      have hctxSK : { hG.ctx with reqK := ck, reqFo := cfo }.sortKeyFlags = hG.skf := by rw [hG.hctx]
      have hctxSF : { hG.ctx with reqK := ck, reqFo := cfo }.sortFoFlags = hG.sff := by rw [hG.hctx]
      have hctxK : { hG.ctx with reqK := ck, reqFo := cfo }.keySorts = hG.keySorts := by rw [hG.hctx]
      have hctxF : { hG.ctx with reqK := ck, reqFo := cfo }.foSorts = hG.foSorts := by rw [hG.hctx]
      have hctxB : { hG.ctx with reqK := ck, reqFo := cfo }.backwardSafeFuns = hG.backwardSafeFuns := by rw [hG.hctx]
      have hctxA : { hG.ctx with reqK := ck, reqFo := cfo }.allBoundTps = hG.allBound := by rw [hG.hctx]
      cases hs0 : lookup_sort R0.sorts s0 with
      | Stuck | OutOfFuel => rw [hctxS, hs0] at hrest; cases hrest
      | Ok srt =>
        cases srt with
        | «Sort» sid stps inv0 eq0 =>
          cases hsk : hG.skf.lookup s0 with
          | none => rw [hctxS, hs0, hctxSK, hsk] at hrest; cases hrest
          | some skFl =>
            cases hsf : hG.sff.lookup s0 with
            | none => rw [hctxS, hs0, hctxSK, hsk, hctxSF, hsf] at hrest; cases hrest
            | some sfFl =>
              rw [hctxS, hs0, hctxSK, hsk, hctxSF, hsf] at hrest
              simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hrest
              rcases hrest with ⟨hlen, hcm_args, hflag, hreqK, hreqF⟩
              rw [hctxK, hctxF, hctxB] at hflag
              rw [hctxA] at hreqK hreqF
              obtain ⟨rfl, hs_mem⟩ := lookup_sort_eq_ok hs0
              have hs_info := hG.hsorts _ stps inv0 eq0 hs_mem
              obtain ⟨_, ⟨skFl', sfFl', hsk', hsf', hskL', hsfL', _⟩, _⟩ := hs_info
              rw [hsk] at hsk'; cases hsk'
              rw [hsf] at hsf'; cases hsf'
              have hcm_args0 : checkR0Tys { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n' [] args0 = true := by
                rw [hG.hctx] at hcm_args ⊢; exact hcm_args
              have hfb_args : ∀ t ∈ args0, freeTpsBound tparamsOpt hG.allBound t = true := by
                intro t ht
                clear hs0 hsk hsf hflag hreqK hreqF hskL' hsfL' hlen hcm_args hs_mem
                induction args0 with
                | nil => cases ht
                | cons a as iha =>
                  simp only [checkR0Tys, Bool.and_eq_true] at hcm_args0
                  rcases List.mem_cons.1 ht with rfl | ht'
                  · simpa [hG.hctx] using freeTpsBound_of_checkR0Ty n' [] t hcm_args0.1
                  · exact iha hcm_args0.2 ht'
              have hflag_res := checkFlaggedTps_resolve hO hTB hflag
                (flaggedReqOk_mono_req hck hreqK) (flaggedReqOk_mono_req hcfo hreqF) hfb_args
              rw [hO.resolve]; dsimp only; simp only [erase, TySafe]
              refine ⟨stps, inv0, eq0, skFl, sfFl, hs0, hsk, hsf, ?_, hskL', hsfL', hflag_res, ?_⟩
              · rw [erase_all_length, resolve_all_length hO, hlen]
              · intro a ha
                clear hs0 hsk hsf hflag hreqK hreqF hskL' hsfL' hfb_args hflag_res hlen hcm_args hs_mem
                induction args0 with
                | nil => rw [hO.resolve_all] at ha; simp [erase_all] at ha
                | cons x xs ihx =>
                  simp only [checkR0Tys, Bool.and_eq_true] at hcm_args0
                  have hr := hO.resolve_all etys0 (x :: xs); dsimp only at hr
                  rw [hr] at ha; simp only [erase_all, List.mem_cons] at ha
                  rcases ha with rfl | ha'
                  · exact ih [] x hcm_args0.1
                  · exact ihx hcm_args0.2 ha'
    | RefinementType _ b0 _ =>
      simp only [checkR0Ty, Bool.and_eq_true] at hcm
      rw [hO.resolve]; dsimp only; simp only [erase]
      exact ih env b0 hcm.1
    | «PiType» ps0 u0 =>
      simp only [checkR0Ty] at hcm
      split_ifs at hcm with hnd
      cases hmp : checkR0Params { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n' env ps0 with
      | none => rw [hmp] at hcm; cases hcm
      | some env' =>
        rw [hmp] at hcm
        rw [hO.resolve]; dsimp only; simp only [erase, TySafe]
        exact ⟨hPs ps0 env env' hmp, ih env' u0 hcm⟩
    | «SigmaType» ps0 u0 =>
      simp only [checkR0Ty] at hcm
      split_ifs at hcm with hnd
      cases hmp : checkR0Params { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n' env ps0 with
      | none => rw [hmp] at hcm; cases hcm
      | some env' =>
        rw [hmp] at hcm
        rw [hO.resolve]; dsimp only; simp only [erase, TySafe]
        intro t ht
        rw [append_types_eq_append] at ht
        rcases List.mem_append.1 ht with ht1 | ht2
        · exact hPs ps0 env env' hmp t ht1
        · simp only [List.mem_singleton] at ht2; subst ht2
          exact ih env' u0 hcm

lemma tenvTySafe_bind (hO : O.Sound)
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {tparamsOpt : Option (List Semantics.Id)} {rk rfo ck cfo : List Semantics.Id}
    {etys0 : List TypeBinding}
    (hTB : TenvBound O hG tparamsOpt rk rfo etys0)
    (hBA : TenvBoundAll tparamsOpt etys0)
    (hTS : TenvTySafe O hG etys0)
    (hck : ∀ a ∈ ck, a ∈ rk) (hcfo : ∀ a ∈ cfo, a ∈ rfo)
    {B : List Semantics.Id} {tps0 tps1 : List Ty} {n : Nat}
    (hlen : tps0.length = B.length) (hlen1 : tps0.length = tps1.length)
    (hcm : ∀ p ∈ tps0.zip tps1,
      checkMatchTy { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n [] p.1 p.2 = true) :
    TenvTySafe O hG (bind_types B tps0 etys0) := by
  intro a x u uenv hl
  induction B generalizing tps0 tps1 with
  | nil =>
    cases tps0 with
    | nil => simp only [bind_types] at hl; cases hl
    | cons _ _ => cases hlen
  | cons b bs ih =>
    cases tps0 with
    | nil => cases hlen
    | cons t ts =>
      cases tps1 with
      | nil => cases hlen1
      | cons t1 ts1 =>
        simp only [bind_types, lookup_type] at hl
        by_cases hab : a = b
        · subst hab
          simp only [↓reduceDIte, Option.some.injEq, TypeBinding.TypeBinding.injEq] at hl
          rcases hl with ⟨_, rfl, rfl⟩
          exact tySafe_of_checkMatchTy hO hTB hBA hTS hck hcfo n [] t t1 (hcm (t, t1) List.mem_cons_self)
        · simp only [hab, ↓reduceDIte] at hl
          exact ih (Nat.succ.inj hlen) (Nat.succ.inj hlen1)
            (fun p hp => hcm p (List.mem_cons_of_mem _ hp)) hl

private lemma matchCtx_empty_reqs {hG : CheckedGen N inv bi eq b1 b2 R0 Re} :
    { hG.ctx with reqK := [], reqFo := [] } = hG.ctx := by
  rw [hG.hctx]

lemma tySafe_of_checkMatchParams (hO : O.Sound)
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {tparamsOpt : Option (List Semantics.Id)} {rk rfo ck cfo : List Semantics.Id}
    {etys0 : List TypeBinding}
    (hTB : TenvBound O hG tparamsOpt rk rfo etys0)
    (hBA : TenvBoundAll tparamsOpt etys0)
    (hTS : TenvTySafe O hG etys0)
    (hck : ∀ a ∈ ck, a ∈ rk) (hcfo : ∀ a ∈ cfo, a ∈ rfo) :
    ∀ (n : Nat) (env envOut : List (Semantics.Id × Ty)) (ps0 ps1 : List Param),
      checkMatchParams { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n env ps0 ps1 = some envOut →
      ∀ p ∈ ps0, TySafe hG (erase (O.resolve etys0 (match p with | .Param _ F => F))) := by
  intro n env envOut ps0
  induction ps0 generalizing env with
  | nil => intro _ _ p hp; cases hp
  | cons p0 rest0 ihp =>
    intro ps1 hmp p hp
    cases ps1 with
    | nil => simp only [checkMatchParams] at hmp; cases hmp
    | cons p1 rest1 =>
      rcases p0 with ⟨x0, t0⟩; rcases p1 with ⟨x1, t1⟩
      rw [checkMatchParams.eq_def] at hmp
      dsimp only at hmp
      split_ifs at hmp with hc
      simp only [Bool.and_eq_true] at hc
      rcases List.mem_cons.1 hp with rfl | hp'
      · exact tySafe_of_checkMatchTy hO hTB hBA hTS hck hcfo n env t0 t1 hc.2
      · exact ihp ((x0, erase t0) :: env) rest1 hmp p hp'

private lemma tySafe_enc_match_zip {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    (n : Nat) :
    ∀ (args : List Ty), (∀ a ∈ args, TySafe hG a) → tySizeList args + 20 ≤ n →
      ∀ p ∈ args.zip (encTys N args),
        checkMatchTy { hG.ctx with reqK := [], reqFo := [] } none n [] p.1 p.2 = true
  | [], _, _, _, h => by cases h
  | a :: rest, hargs, hn, p, hp => by
    simp only [encTys, List.zip_cons_cons, List.mem_cons] at hp
    have ha := hargs a List.mem_cons_self
    have hrest := fun x hx => hargs x (List.mem_cons_of_mem _ hx)
    rcases hp with rfl | hp'
    · rw [matchCtx_empty_reqs]
      have hself := tySafe_checkMatchTy_self a ha
      exact checkMatchTy_mono_erased (by simp only [tySizeList] at hn; omega) (tySafe_erase_eq a ha) hself
    · exact tySafe_enc_match_zip n rest hrest (by simp only [tySizeList] at hn; omega) p hp'

lemma tySafe_adt_field (hO : O.Sound)
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {c s : Semantics.Id} {fs0 : List Param} {args : List Ty}
    (hc : lookup_ctor R0.ctors c = .Ok (.Constructor c s fs0))
    (hs_safe : TySafe hG (.ADTType s args)) :
    ∀ stps inv0 eq0, lookup_sort R0.sorts s = .Ok (.Sort s stps inv0 eq0) →
      ∀ p ∈ fs0, TySafe hG (erase (O.resolve (bind_types stps args [])
        (match p with | .Param _ F => F))) := by
  intro stps inv0 eq0 hs0 p hp
  simp only [TySafe] at hs_safe
  rcases hs_safe with ⟨stps', inv0', eq0', skFl, sfFl, hs0', hsk, hsf, hlen, hskLen, hsfLen, hflag, hargs⟩
  rw [hs0] at hs0'; cases hs0'
  have hm_sort : ADTSort.Sort s stps inv0 eq0 ∈ R0.sorts := (lookup_sort_eq_ok hs0).2
  have hstps_nd : stps.Nodup := (hG.hsorts s stps inv0 eq0 hm_sort).1
  obtain ⟨_, stps1, inv1, eq1, fs1, skFl1, sfFl1, envOut, hs01, _, hsk1, hsf1, _, _, hmp, _, _⟩ :=
    hG.hctors c s fs0 (lookup_ctor_eq_ok hc).2
  rw [hs0] at hs01; cases hs01
  rw [hsk] at hsk1; cases hsk1
  rw [hsf] at hsf1; cases hsf1
  have hBall : ∀ a ∈ stps, a ∈ hG.allBound := by
    intro a ha; rw [hG.hallBound]
    exact List.mem_append_right _ (List.mem_flatMap.2 ⟨.Sort s stps inv0 eq0, hm_sort, ha⟩)
  have hlenEnc : (encTys N args).length = stps.length := by
    rw [encTys_eq_map, List.length_map, hlen]
  have hcm_zip := tySafe_enc_match_zip (tySizeList args + 20) args hargs (le_refl _)
  have hTMR : TenvMatchRel O hG (some stps) (flaggedList skFl stps) (flaggedList sfFl stps)
      (bind_types stps args []) (bind_types stps (encTys N args) []) :=
    TenvMatchRel.bind stps skFl sfFl args (encTys N args) (tySizeList args + 20) [] []
      (fun _ h => h) (fun _ h => h) .emptyNone hstps_nd hBall hlen hlenEnc
      hskLen hsfLen hcm_zip hflag (flaggedReqOk_none hG.allBound skFl args)
      (flaggedReqOk_none hG.allBound sfFl args)
  have hTB := tenvMatchRel_to_tenvBound hO hTMR
  have hBA := @tenvBoundAll_bind stps args [] hlen
  have hTB0 := tenvBound_empty hO (hG := hG) none [] [] (fun _ => trivial) (fun _ => rfl)
  have hTS := tenvTySafe_bind hO hTB0 tenvBoundAll_none tenvTySafe_nil
    (fun _ h => h) (fun _ h => h) hlen (by rw [encTys_eq_map, List.length_map]) hcm_zip
  exact tySafe_of_checkMatchParams hO hTB hBA hTS (fun _ h => h) (fun _ h => h) _ [] envOut fs0 fs1 hmp p hp

lemma substTysG_append_types (σ : List (Semantics.Id × Ty)) : ∀ ts us : List Ty,
    substTysG σ (append_types ts us) = append_types (substTysG σ ts) (substTysG σ us)
  | [], _ => rfl
  | t :: ts, us => by simp [append_types, substTysG, substTysG_append_types σ ts us]

lemma substTyG_erase_comm (σ : List (Semantics.Id × Ty)) (hσ : ∀ p ∈ σ, erase p.2 = p.2) :
    ∀ T : Ty, erase (substTyG σ T) = substTyG σ (erase T) := by
  intro T
  suffices h : ∀ (m : Nat) (U : Ty), sizeOf U < m → erase (substTyG σ U) = substTyG σ (erase U) from
    h (sizeOf T + 1) T (Nat.lt_succ_self _)
  intro m
  induction m with
  | zero => intro U hsz; omega
  | succ m' ih =>
    have ihAll : ∀ ts : List Ty, sizeOf ts < m' + 1 →
        erase_all (substTysG σ ts) = substTysG σ (erase_all ts) := by
      intro ts
      induction ts with
      | nil => intro _; rfl
      | cons t rest iht =>
        intro hsz
        simp only [substTysG, erase_all,
          ih t (by simp [List.cons.sizeOf_spec] at hsz; omega),
          iht (by simp [List.cons.sizeOf_spec] at hsz; omega)]
    have ihParams : ∀ ps : List Param, sizeOf ps < m' + 1 →
        erase_params (substParamsG σ ps) = substTysG σ (erase_params ps) := by
      intro ps
      induction ps with
      | nil => intro _; rfl
      | cons p rest ihp =>
        rcases p with ⟨x, t⟩
        intro hsz
        simp only [substParamsG, erase_params, substTysG,
          ih t (by simp [List.cons.sizeOf_spec, Param.Param.sizeOf_spec] at hsz; omega),
          ihp (by simp [List.cons.sizeOf_spec] at hsz; omega)]
    intro U hsz
    cases U with
    | TypeParameter a =>
      simp only [erase, substTyG]
      cases hl : σ.lookup a with
      | none => rfl
      | some V => exact hσ (a, V) (Inox.Input.mem_of_lookup hl)
    | TupleType ts =>
      simp only [substTyG, erase, ihAll ts (by simp [Ty.TupleType.sizeOf_spec] at hsz; omega)]
    | SetType u =>
      simp only [substTyG, erase, ih u (by simp [Ty.SetType.sizeOf_spec] at hsz; omega)]
    | BagType u =>
      simp only [substTyG, erase, ih u (by simp [Ty.BagType.sizeOf_spec] at hsz; omega)]
    | MapType k v =>
      simp only [substTyG, erase,
        ih k (by simp [Ty.MapType.sizeOf_spec] at hsz; omega),
        ih v (by simp [Ty.MapType.sizeOf_spec] at hsz; omega)]
    | FunctionType ts u =>
      simp only [substTyG, erase,
        ihAll ts (by simp [Ty.FunctionType.sizeOf_spec] at hsz; omega),
        ih u (by simp [Ty.FunctionType.sizeOf_spec] at hsz; omega)]
    | ADTType s args =>
      simp only [substTyG, erase, ihAll args (by simp [Ty.ADTType.sizeOf_spec] at hsz; omega)]
    | RefinementType x b p =>
      simp only [substTyG, erase]
      exact ih b (by simp [Ty.RefinementType.sizeOf_spec] at hsz; omega)
    | «PiType» ps u =>
      simp only [substTyG, erase,
        ihParams ps (by simp [Ty.PiType.sizeOf_spec] at hsz; omega),
        ih u (by simp [Ty.PiType.sizeOf_spec] at hsz; omega)]
    | «SigmaType» ps u =>
      simp only [substTyG, erase,
        ihParams ps (by simp [Ty.SigmaType.sizeOf_spec] at hsz; omega),
        ih u (by simp [Ty.SigmaType.sizeOf_spec] at hsz; omega),
        substTysG_append_types, substTysG]
    | IntegerType | BooleanType | UnitType | CharType | RealType
    | StringType | BVType _ _ | FPType _ _ | RoundingModeType | PropType => rfl

private lemma erase_resolve_substTyG_args (hO : O.Sound)
    (B : List Semantics.Id) (args : List Ty) (etys0 : List TypeBinding) (hlen : B.length = args.length) :
    ∀ (m : Nat) (U : Ty), sizeOf U < m → erase U = U →
      (∀ a ∈ freeTpsTy U, a ∈ B ∨ lookup_type etys0 a = none) →
      erase (O.resolve etys0 (substTyG (B.zip args) U)) =
        erase (O.resolve (bind_types B (erase_all (O.resolve_all etys0 args)) []) U) := by
  intro m
  induction m with
  | zero => intro U hsz; omega
  | succ m' ih =>
    have ihAll : ∀ ts : List Ty, sizeOf ts < m' + 1 → erase_all ts = ts →
        (∀ a ∈ freeTpsTys ts, a ∈ B ∨ lookup_type etys0 a = none) →
        erase_all (O.resolve_all etys0 (substTysG (B.zip args) ts)) =
          erase_all (O.resolve_all (bind_types B (erase_all (O.resolve_all etys0 args)) []) ts) := by
      intro ts
      induction ts with
      | nil =>
        intro _ _ _
        have h1 := hO.resolve_all etys0 []
        have h2 := hO.resolve_all (bind_types B (erase_all (O.resolve_all etys0 args)) []) []
        dsimp only at h1 h2
        simp [substTysG, h1, h2]
      | cons t rest iht =>
        intro hszl herl hfl
        have htEr : erase t = t := by
          have := congrArg List.head? herl; simpa [erase_all] using this
        have hrEr : erase_all rest = rest := by
          have := congrArg List.tail herl; simpa [erase_all] using this
        have ht := ih t (by simp [List.cons.sizeOf_spec] at hszl; omega) htEr
          (fun a ha => hfl a (by simp [freeTpsTys, ha]))
        have hr := iht (by simp [List.cons.sizeOf_spec] at hszl; omega) hrEr
          (fun a ha => hfl a (by simp [freeTpsTys, ha]))
        have h1 := hO.resolve_all etys0 (substTyG (B.zip args) t :: substTysG (B.zip args) rest)
        have h2 := hO.resolve_all (bind_types B (erase_all (O.resolve_all etys0 args)) []) (t :: rest)
        dsimp only at h1 h2
        simp only [substTysG, h1, h2, erase_all, ht, hr]
    intro U hsz hUer hfree
    cases U with
    | TypeParameter a =>
      simp only [freeTpsTy, List.mem_singleton] at hfree
      by_cases haB : a ∈ B
      · have h1 : ∃ i, ∃ (_hi : i < B.length), ∃ (_hit : i < args.length),
            (B.zip args).lookup a = some args[i] ∧
            lookup_type (bind_types B (erase_all (O.resolve_all etys0 args)) []) a =
              some (.TypeBinding a (erase (O.resolve etys0 args[i])) []) := by
          clear ih ihAll hsz hUer hfree
          induction B generalizing args with
          | nil => cases haB
          | cons b B' ihB =>
            cases args with
            | nil => cases hlen
            | cons t ts =>
              simp only [List.length_cons, Nat.succ.injEq] at hlen
              have hr := hO.resolve_all etys0 (t :: ts); dsimp only at hr
              by_cases hab : a = b
              · subst hab
                refine ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, by simp, ?_⟩
                rw [hr]; simp [erase_all, bind_types, lookup_type]
              · have ha' : a ∈ B' := (List.mem_cons.1 haB).resolve_left hab
                obtain ⟨i, hi, hit, hl1, hl2⟩ := ihB ts hlen ha'
                refine ⟨i + 1, Nat.succ_lt_succ hi, Nat.succ_lt_succ hit, ?_, ?_⟩
                · have hneq : (a == b) = false := beq_false_of_ne hab
                  simpa [List.zip_cons_cons, List.lookup, hneq] using hl1
                · rw [hr]; simp only [erase_all, bind_types, lookup_type, hab, ↓reduceDIte]
                  exact hl2
        obtain ⟨i, _, _, hl1, hl2⟩ := h1
        have hr1 := hO.resolve (bind_types B (erase_all (O.resolve_all etys0 args)) []) (.TypeParameter a)
        dsimp only at hr1
        rw [hl2] at hr1
        simp only [substTyG, hl1, Option.getD_some, hr1]
        rw [resolve_nil_eq hO, erase_erase]
      · have hnone : lookup_type etys0 a = none := (hfree a rfl).resolve_left haB
        have hl1 : (B.zip args).lookup a = none := lookup_zip_not_mem haB
        have hl2 : lookup_type (bind_types B (erase_all (O.resolve_all etys0 args)) []) a = none :=
          (lookup_type_bind_types_not_mem haB).1
        have hr1 := hO.resolve etys0 (.TypeParameter a)
        have hr2 := hO.resolve (bind_types B (erase_all (O.resolve_all etys0 args)) []) (.TypeParameter a)
        dsimp only at hr1 hr2
        rw [hnone] at hr1; rw [hl2] at hr2
        simp only [substTyG, hl1, Option.getD_none, hr1, hr2]
    | TupleType ts =>
      simp only [erase] at hUer
      have hts : erase_all ts = ts := by injection hUer
      have h1 := hO.resolve etys0 (.TupleType (substTysG (B.zip args) ts))
      have h2 := hO.resolve (bind_types B (erase_all (O.resolve_all etys0 args)) []) (.TupleType ts)
      dsimp only at h1 h2
      simp only [substTyG, h1, h2, erase]
      congr 1
      exact ihAll ts (by simp [Ty.TupleType.sizeOf_spec] at hsz; omega) hts
        (fun a ha => hfree a (by simpa [freeTpsTy] using ha))
    | SetType u =>
      simp only [erase] at hUer
      have hu : erase u = u := by injection hUer
      have h1 := hO.resolve etys0 (.SetType (substTyG (B.zip args) u))
      have h2 := hO.resolve (bind_types B (erase_all (O.resolve_all etys0 args)) []) (.SetType u)
      dsimp only at h1 h2
      simp only [substTyG, h1, h2, erase]
      congr 1
      exact ih u (by simp [Ty.SetType.sizeOf_spec] at hsz; omega) hu
        (fun a ha => hfree a (by simpa [freeTpsTy] using ha))
    | BagType u =>
      simp only [erase] at hUer
      have hu : erase u = u := by injection hUer
      have h1 := hO.resolve etys0 (.BagType (substTyG (B.zip args) u))
      have h2 := hO.resolve (bind_types B (erase_all (O.resolve_all etys0 args)) []) (.BagType u)
      dsimp only at h1 h2
      simp only [substTyG, h1, h2, erase]
      congr 1
      exact ih u (by simp [Ty.BagType.sizeOf_spec] at hsz; omega) hu
        (fun a ha => hfree a (by simpa [freeTpsTy] using ha))
    | MapType k v =>
      simp only [erase] at hUer
      have hk : erase k = k := by injection hUer
      have hv : erase v = v := by injection hUer
      have h1 := hO.resolve etys0 (.MapType (substTyG (B.zip args) k) (substTyG (B.zip args) v))
      have h2 := hO.resolve (bind_types B (erase_all (O.resolve_all etys0 args)) []) (.MapType k v)
      dsimp only at h1 h2
      simp only [substTyG, h1, h2, erase]
      congr 1
      · exact ih k (by simp [Ty.MapType.sizeOf_spec] at hsz; omega) hk
          (fun a ha => hfree a (by simp [freeTpsTy, ha]))
      · exact ih v (by simp [Ty.MapType.sizeOf_spec] at hsz; omega) hv
          (fun a ha => hfree a (by simp [freeTpsTy, ha]))
    | FunctionType ts u =>
      simp only [erase] at hUer
      have hts : erase_all ts = ts := by injection hUer
      have hu : erase u = u := by injection hUer
      have h1 := hO.resolve etys0 (.FunctionType (substTysG (B.zip args) ts) (substTyG (B.zip args) u))
      have h2 := hO.resolve (bind_types B (erase_all (O.resolve_all etys0 args)) []) (.FunctionType ts u)
      dsimp only at h1 h2
      simp only [substTyG, h1, h2, erase]
      congr 1
      · exact ihAll ts (by simp [Ty.FunctionType.sizeOf_spec] at hsz; omega) hts
          (fun a ha => hfree a (by simp [freeTpsTy, ha]))
      · exact ih u (by simp [Ty.FunctionType.sizeOf_spec] at hsz; omega) hu
          (fun a ha => hfree a (by simp [freeTpsTy, ha]))
    | ADTType s args' =>
      simp only [erase] at hUer
      have hargs' : erase_all args' = args' := by injection hUer
      have h1 := hO.resolve etys0 (.ADTType s (substTysG (B.zip args) args'))
      have h2 := hO.resolve (bind_types B (erase_all (O.resolve_all etys0 args)) []) (.ADTType s args')
      dsimp only at h1 h2
      simp only [substTyG, h1, h2, erase]
      congr 1
      exact ihAll args' (by simp [Ty.ADTType.sizeOf_spec] at hsz; omega) hargs'
        (fun a ha => hfree a (by simpa [freeTpsTy] using ha))
    | RefinementType _ b _ =>
      exact absurd hUer ((erase_not_ref_pi_sigma _ b (Nat.lt_succ_self _)).1 _ _ _)
    | «PiType» _ _ =>
      exact absurd hUer ((erase_not_ref_pi_sigma _ _ (Nat.lt_succ_self _)).2.1 _ _)
    | «SigmaType» _ _ =>
      exact absurd hUer ((erase_not_ref_pi_sigma _ _ (Nat.lt_succ_self _)).2.2 _ _)
    | IntegerType | BooleanType | UnitType | CharType | RealType
    | StringType | BVType _ _ | FPType _ _ | RoundingModeType | PropType =>
      simp only [substTyG]; rw [hO.resolve, hO.resolve]

private lemma freeTpsBound_of_checkMatchParams {ctx : MatchCtx} {tparamsOpt : Option (List Semantics.Id)} :
    ∀ (n : Nat) (env envOut : List (Semantics.Id × Ty)) (ps0 ps1 : List Param),
      checkMatchParams ctx tparamsOpt n env ps0 ps1 = some envOut →
      ∀ p ∈ ps0, freeTpsBound tparamsOpt ctx.allBoundTps (match p with | .Param _ F => F) = true := by
  intro n env envOut ps0
  induction ps0 generalizing env with
  | nil => intro _ _ p hp; cases hp
  | cons p0 rest0 ihp =>
    intro ps1 hmp p hp
    cases ps1 with
    | nil => simp only [checkMatchParams] at hmp; cases hmp
    | cons p1 rest1 =>
      rcases p0 with ⟨x0, t0⟩; rcases p1 with ⟨x1, t1⟩
      rw [checkMatchParams.eq_def] at hmp; dsimp only at hmp
      split_ifs at hmp with hc
      simp only [Bool.and_eq_true] at hc
      rcases List.mem_cons.1 hp with rfl | hp'
      · exact freeTpsBound_of_checkMatchTy n env t0 t1 hc.2
      · exact ihp ((x0, erase t0) :: env) rest1 hmp p hp'

lemma tySafe_adt_sel (hO : O.Sound)
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {tparamsOpt : Option (List Semantics.Id)} {rk rfo : List Semantics.Id}
    {etys0 : List TypeBinding} (hTB : TenvBound O hG tparamsOpt rk rfo etys0)
    {c s : Semantics.Id} {fs0 : List Param} {stps : List Semantics.Id} {inv0 eq0 : Option Semantics.Id}
    {args : List Ty} {F : Ty}
    (hc : lookup_ctor R0.ctors c = .Ok (.Constructor c s fs0))
    (hs0 : lookup_sort R0.sorts s = .Ok (.Sort s stps inv0 eq0))
    (hp : ∃ fn, Param.Param fn F ∈ fs0)
    (hs_safe : TySafe hG (erase (O.resolve etys0 (.ADTType s args)))) :
    TySafe hG (erase (O.resolve etys0 (substTyG (stps.zip args) (erase F)))) := by
  rcases hp with ⟨fn, hmem⟩
  have hs_safe0 := hs_safe
  rw [hO.resolve] at hs_safe; simp only [erase] at hs_safe
  have hs_safe' : TySafe hG (.ADTType s (erase_all (O.resolve_all etys0 args))) := hs_safe
  simp only [TySafe] at hs_safe'
  rcases hs_safe' with ⟨stps', inv0', eq0', _, _, hs0', _, _, hlen, _, _, _, _⟩
  rw [hs0] at hs0'; cases hs0'
  rw [erase_all_length, resolve_all_length hO] at hlen
  obtain ⟨_, stps1, inv1, eq1, fs1, skFl1, sfFl1, envOut, hs01, _, hsk1, hsf1, _, _, hmp, _, _⟩ :=
    hG.hctors c s fs0 (lookup_ctor_eq_ok hc).2
  rw [hs0] at hs01; cases hs01
  have hfb := freeTpsBound_of_checkMatchParams _ [] envOut fs0 fs1 hmp (.Param fn F) hmem
  rw [hG.hctx] at hfb
  have hfree : ∀ a ∈ freeTpsTy (erase F), a ∈ stps ∨ lookup_type etys0 a = none := by
    intro a ha
    have ha0 := erase_freeTpsTy F ha
    rcases freeTpsBound_all hfb stps rfl a ha0 with ha1 | ha2
    · exact Or.inl ha1
    · exact Or.inr (hTB.2.2.2 a ha2)
  rw [erase_resolve_substTyG_args hO stps args etys0 hlen.symm _ (erase F) (Nat.lt_succ_self _) (erase_erase F) hfree]
  rw [← erase_resolve hO (bind_types stps (erase_all (O.resolve_all etys0 args)) []) F]
  exact tySafe_adt_field hO hc hs_safe _ _ _ hs0 (.Param fn F) hmem

private lemma tySafe_erase_resolve_all (hO : O.Sound)
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re} (etys0 : List TypeBinding) :
    ∀ ts : List Ty,
      (∀ t ∈ ts, TySafe hG (erase (O.resolve etys0 t))) →
      ∀ u ∈ erase_all (O.resolve_all etys0 ts), TySafe hG u
  | [], _, _, hu => by rw [hO.resolve_all] at hu; simp [erase_all] at hu
  | t :: ts, ht, u, hu => by
    have hr := hO.resolve_all etys0 (t :: ts); dsimp only at hr
    rw [hr] at hu; simp only [erase_all, List.mem_cons] at hu
    rcases hu with rfl | hu'
    · exact ht t List.mem_cons_self
    · exact tySafe_erase_resolve_all hO etys0 ts (fun x hx => ht x (List.mem_cons_of_mem _ hx)) u hu'

private lemma erase_params_eq_map (ps : List Param) :
    erase_params ps = ps.map (fun | .Param _ t => erase t) := by
  induction ps with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨x, t⟩; simp [erase_params, ih]

private lemma mem_zip_of_mem_fst {α β : Type} :
    ∀ {l1 : List α} {l2 : List β} {a : α}, l1.length = l2.length → a ∈ l1 → ∃ b, (a, b) ∈ l1.zip l2
  | [], _, _, _, h => by cases h
  | _ :: _, [], _, hl, _ => by cases hl
  | x :: xs, y :: ys, a, hl, ha => by
    rcases List.mem_cons.1 ha with rfl | ha'
    · exact ⟨y, List.mem_cons_self⟩
    · obtain ⟨u, hu⟩ := mem_zip_of_mem_fst (Nat.succ.inj hl) ha'
      exact ⟨u, List.mem_cons_of_mem _ hu⟩

private lemma mem_snd_map_erase_of_mem_zip :
    ∀ {B : List Semantics.Id} {ts : List Ty} {p : Semantics.Id × Ty},
      p ∈ B.zip (ts.map erase) → ∃ a ∈ ts, p.2 = erase a
  | [], _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | _ :: bs, x :: xs, p, hp => by
    rcases List.mem_cons.1 hp with rfl | hp'
    · exact ⟨x, List.mem_cons_self, rfl⟩
    · obtain ⟨a, ha, he⟩ := mem_snd_map_erase_of_mem_zip hp'
      exact ⟨a, List.mem_cons_of_mem _ ha, he⟩

lemma tySafe_fun_inst (hO : O.Sound)
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {tparamsOpt : Option (List Semantics.Id)} {rk rfo ck cfo : List Semantics.Id}
    {etys0 : List TypeBinding}
    (hTB : TenvBound O hG tparamsOpt rk rfo etys0)
    (hBA : TenvBoundAll tparamsOpt etys0)
    (hTS : TenvTySafe O hG etys0)
    (hck : ∀ a ∈ ck, a ∈ rk) (hcfo : ∀ a ∈ cfo, a ∈ rfo)
    {f : Semantics.Id} {ftps ps0 : List Semantics.Id} {b0 : Expr}
    {psTys : List Ty} {retTy : Ty} {fkFl ffFl : List Bool}
    {ck0 cfo0 : List Semantics.Id} (hck0 : ∀ a ∈ ck0, a ∈ rk) (hcfo0 : ∀ a ∈ cfo0, a ∈ rfo)
    {m : Nat} {tps0 tps1 : List Ty}
    (hf : lookup_fun R0.funs f = .Ok (.FunDef f ftps ps0 b0))
    (hsig : hG.sigs.lookup f = some (psTys, retTy))
    (hkf : hG.kf.lookup f = some fkFl)
    (hff : hG.ff.lookup f = some ffFl)
    (hlen : tps0.length = ftps.length)
    (hlen1 : tps0.length = tps1.length)
    (hcm : ∀ p ∈ tps0.zip tps1,
      checkMatchTy { hG.ctx with reqK := ck0, reqFo := cfo0 } tparamsOpt m [] p.1 p.2 = true)
    (hflag : checkFlaggedTps hG.keySorts hG.foSorts hG.backwardSafeFuns [] fkFl ffFl tps0 = true)
    (hreqK : flaggedReqOk tparamsOpt ck hG.allBound fkFl tps0 = true)
    (hreqF : flaggedReqOk tparamsOpt cfo hG.allBound ffFl tps0 = true) :
    ∀ t ∈ retTy :: psTys, TySafe hG (erase (O.resolve etys0 (substTyG (ftps.zip (tps0.map erase)) t))) := by
  intro t ht
  obtain ⟨hftps_nd, _, b1, psTys', retTy', fkFl', ffFl', _, hsig', _, hkf', hff', hfkLen, hffLen, hR0t, _⟩ :=
    hG.hfuns f ftps ps0 b0 (lookup_fun_eq_ok hf).2
  rw [hsig] at hsig'; cases hsig'
  rw [hkf] at hkf'; cases hkf'
  rw [hff] at hff'; cases hff'
  have hBall : ∀ a ∈ ftps, a ∈ hG.allBound := by
    intro a ha; rw [hG.hallBound]
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨.FunDef f ftps ps0 b0, (lookup_fun_eq_ok hf).2, ha⟩)
  let tpsR := erase_all (O.resolve_all etys0 tps0)
  have hlenR : tpsR.length = ftps.length := by
    rw [erase_all_length, resolve_all_length hO, hlen]
  have hTS_tpsR : ∀ a ∈ tpsR, TySafe hG a := by
    apply tySafe_erase_resolve_all hO etys0 tps0
    intro t0 ht0
    obtain ⟨t1, hzip⟩ := mem_zip_of_mem_fst hlen1 ht0
    exact tySafe_of_checkMatchTy hO hTB hBA hTS hck0 hcfo0 m [] t0 t1 (hcm (t0, t1) hzip)
  have hfb_tps : ∀ a ∈ tps0, freeTpsBound tparamsOpt hG.allBound a = true := by
    intro a ha
    obtain ⟨t1, hzip⟩ := mem_zip_of_mem_fst hlen1 ha
    simpa [hG.hctx] using freeTpsBound_of_checkMatchTy m [] a t1 (hcm (a, t1) hzip)
  have hflagR : checkFlaggedTps hG.keySorts hG.foSorts hG.backwardSafeFuns [] fkFl ffFl tpsR = true :=
    checkFlaggedTps_resolve hO hTB hflag
      (flaggedReqOk_mono_req hck hreqK) (flaggedReqOk_mono_req hcfo hreqF) hfb_tps
  have hcmR := tySafe_enc_match_zip (tySizeList tpsR + 20) tpsR hTS_tpsR (le_refl _)
  have hlenEncR : (encTys N tpsR).length = ftps.length := by
    rw [encTys_eq_map, List.length_map, hlenR]
  have hTMR : TenvMatchRel O hG (some ftps) (flaggedList fkFl ftps) (flaggedList ffFl ftps)
      (bind_types ftps tpsR []) (bind_types ftps (encTys N tpsR) []) :=
    TenvMatchRel.bind ftps fkFl ffFl tpsR (encTys N tpsR) (tySizeList tpsR + 20) [] []
      (fun _ h => h) (fun _ h => h) .emptyNone hftps_nd hBall hlenR hlenEncR
      hfkLen hffLen hcmR hflagR (flaggedReqOk_none hG.allBound fkFl tpsR)
      (flaggedReqOk_none hG.allBound ffFl tpsR)
  have hTB' := tenvMatchRel_to_tenvBound hO hTMR
  have hBA' := @tenvBoundAll_bind ftps tpsR [] hlenR
  have hTB0 := tenvBound_empty hO (hG := hG) none [] [] (fun _ => trivial) (fun _ => rfl)
  have hTS' := tenvTySafe_bind hO hTB0 tenvBoundAll_none tenvTySafe_nil
    (fun _ h => h) (fun _ h => h) hlenR (by rw [encTys_eq_map, List.length_map]) hcmR
  have hR0_safe := tySafe_of_checkR0Ty hO hTB' hBA' hTS' (fun _ h => h) (fun _ h => h)
    (tySize t + 20) [] t (hR0t t ht)
  have hfb_t := freeTpsBound_of_checkR0Ty (tySize t + 20) [] t (hR0t t ht)
  rw [hG.hctx] at hfb_t
  have hfree : ∀ a ∈ freeTpsTy (erase t), a ∈ ftps ∨ lookup_type etys0 a = none := by
    intro a ha
    have ha0 := erase_freeTpsTy t ha
    rcases freeTpsBound_all hfb_t ftps rfl a ha0 with ha1 | ha2
    · exact Or.inl ha1
    · exact Or.inr (hTB.2.2.2 a ha2)
  have hσ_er : ∀ p ∈ ftps.zip (tps0.map erase), erase p.2 = p.2 := fun p hp => by
    obtain ⟨a, _, he⟩ := mem_snd_map_erase_of_mem_zip hp
    rw [he, erase_erase]
  rw [erase_resolve hO, substTyG_erase_comm _ hσ_er t]
  rw [erase_resolve_substTyG_args hO ftps (tps0.map erase) etys0 (by rw [List.length_map, hlen])
    _ (erase t) (Nat.lt_succ_self _) (erase_erase t) hfree]
  have hme_er : erase_all (O.resolve_all etys0 (tps0.map erase)) = tpsR := by
    dsimp only [tpsR]
    clear hf hsig hkf hff hlen hlen1 hcm hflag hreqK hreqF hftps_nd hfkLen hffLen hR0t hBall hlenR hTS_tpsR hfb_tps hflagR hcmR hlenEncR hTMR hTB' hBA' hTB0 hTS' hR0_safe hfb_t hfree hσ_er ht
    induction tps0 with
    | nil => rfl
    | cons x xs ihx =>
      have h1 := hO.resolve_all etys0 (erase x :: xs.map erase)
      have h2 := hO.resolve_all etys0 (x :: xs)
      dsimp only at h1 h2
      simp only [List.map_cons, h1, h2, erase_all, erase_resolve hO etys0 x, ihx]
  rw [hme_er, ← erase_resolve hO (bind_types ftps tpsR []) t]
  exact hR0_safe

private lemma mergeERes_ok {n : Nat} {r1 r2 : ERes} {T : Ty}
    (h : mergeERes n r1 r2 = .ok T) : r1 = .ok T ∨ r2 = .ok T := by
  cases r1 with
  | ok t1 =>
    cases r2 with
    | ok t2 =>
      simp only [mergeERes] at h
      split_ifs at h; cases h; exact Or.inl rfl
    | any => simp only [mergeERes] at h; cases h; exact Or.inl rfl
    | err => simp only [mergeERes] at h; cases h
  | any =>
    cases r2 with
    | ok t2 => simp only [mergeERes] at h; cases h; exact Or.inr rfl
    | any => simp only [mergeERes] at h; cases h
    | err => simp only [mergeERes] at h; cases h
  | err => simp only [mergeERes] at h; cases h

private lemma checkMatchBag_FiniteBag_inv {ctx : MatchCtx}
    {n : Nat} {checkT : List (Semantics.Id × Ty) → Ty → Ty → Bool}
    {checkE : List (Semantics.Id × Ty) → Expr → Expr → ERes}
    {tparamsOpt : Option (List Semantics.Id)} {env : List (Semantics.Id × Ty)}
    {ps0 : List ExprPair} {b0 : Ty} {e1 : Expr} {canL : Bool} {T : Ty}
    (h : checkMatchBag ctx n checkT checkE tparamsOpt env (.FiniteBag ps0 b0) e1 canL = .ok T) :
    T = .BagType (erase b0) ∧
    noBagKeyTy (lookupSortKey ctx.keySorts) (erase b0) = true ∧
    tpsAllowed tparamsOpt ctx.reqK ctx.allBoundTps (erase b0) = true ∧
    ∃ u1, checkT [] b0 u1 = true := by
  simp only [checkMatchBag] at h
  split at h <;> try cases h
  split_ifs at h with hok
  split at h <;> try cases h
  simp only [Bool.and_eq_true, and_assoc] at hok
  exact ⟨rfl, hok.2.1, hok.2.2.1, _, hok.1⟩

private lemma env_safe_of_checkMatchParams (hO : O.Sound)
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {tparamsOpt : Option (List Semantics.Id)} {rk rfo ck cfo : List Semantics.Id}
    {etys0 : List TypeBinding}
    (hTB : TenvBound O hG tparamsOpt rk rfo etys0)
    (hBA : TenvBoundAll tparamsOpt etys0)
    (hTS : TenvTySafe O hG etys0)
    (hck : ∀ a ∈ ck, a ∈ rk) (hcfo : ∀ a ∈ cfo, a ∈ rfo) :
    ∀ (n : Nat) (env envOut : List (Semantics.Id × Ty)) (ps0 ps1 : List Param),
      (∀ p ∈ env, TySafe hG (erase (O.resolve etys0 p.2))) →
      checkMatchParams { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n env ps0 ps1 = some envOut →
      ∀ p ∈ envOut, TySafe hG (erase (O.resolve etys0 p.2)) := by
  intro n env envOut ps0
  induction ps0 generalizing env with
  | nil =>
    intro ps1 hEnv hmp
    cases ps1 with
    | nil => simp only [checkMatchParams] at hmp; cases hmp; exact hEnv
    | cons _ _ => simp only [checkMatchParams] at hmp; cases hmp
  | cons p0 rest0 ihp =>
    intro ps1 hEnv hmp
    cases ps1 with
    | nil => simp only [checkMatchParams] at hmp; cases hmp
    | cons p1 rest1 =>
      rcases p0 with ⟨x0, t0⟩; rcases p1 with ⟨x1, t1⟩
      rw [checkMatchParams.eq_def] at hmp; dsimp only at hmp
      split_ifs at hmp with hc
      simp only [Bool.and_eq_true] at hc
      apply ihp ((x0, erase t0) :: env) rest1 _ hmp
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq'
      · dsimp only
        rw [← erase_resolve hO etys0 t0]
        exact tySafe_of_checkMatchTy hO hTB hBA hTS hck hcfo n env t0 t1 hc.2
      · exact hEnv q hq'

private lemma mem_of_list_lookup {env : List (Semantics.Id × Ty)} {x : Semantics.Id} {T : Ty}
    (h : env.lookup x = some T) : (x, T) ∈ env := by
  induction env with
  | nil => cases h
  | cons p rest ih =>
    rcases p with ⟨y, U⟩
    simp only [List.lookup] at h
    split at h
    · next heq =>
      simp only [beq_iff_eq] at heq
      subst heq; cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

private lemma erase_all_resolve_map_erase (hO : O.Sound) (etys0 : List TypeBinding) :
    ∀ ps0 : List Param,
      erase_all (O.resolve_all etys0 (ps0.map fun | .Param _ t => erase t)) =
        erase_params (O.resolve_params etys0 ps0)
  | [] => by rw [hO.resolve_all, hO.resolve_params]; rfl
  | .Param x t :: rest => by
    have h1 := hO.resolve_all etys0 (erase t :: rest.map fun | .Param _ u => erase u)
    have h2 := hO.resolve_params etys0 (.Param x t :: rest)
    dsimp only at h1 h2
    simp only [List.map_cons, h1, h2, erase_all, erase_params, erase_resolve hO etys0 t,
      erase_all_resolve_map_erase hO etys0 rest]

private lemma mem_erase_all_resolve_of_mem (hO : O.Sound) (etys0 : List TypeBinding) :
    ∀ (ts : List Ty) (t : Ty), t ∈ ts →
      erase (O.resolve etys0 t) ∈ erase_all (O.resolve_all etys0 ts)
  | [], _, ht => by cases ht
  | u :: rest, t, ht => by
    have hr := hO.resolve_all etys0 (u :: rest); dsimp only at hr
    rw [hr, erase_all]
    rcases List.mem_cons.1 ht with rfl | ht'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_erase_all_resolve_of_mem hO etys0 rest t ht')

private lemma fun_of_funTps_lookup
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {f : Semantics.Id} {ftps : List Semantics.Id}
    (h : hG.ctx.funTps.lookup f = some ftps) :
    ∃ ps0 b0, lookup_fun R0.funs f = .Ok (.FunDef f ftps ps0 b0) := by
  rw [hG.hctx] at h
  dsimp only at h
  have aux : ∀ l : List FunDef,
      (l.map fun | .FunDef fid _ _ _ => fid).Nodup →
      (l.map fun fDef => match fDef with | .FunDef fid tps _ _ => (fid, tps)).lookup f = some ftps →
      ∃ ps0 b0, lookup_fun l f = .Ok (.FunDef f ftps ps0 b0) := by
    intro l
    induction l with
    | nil => intro _ hl; cases hl
    | cons fd rest ih =>
      rcases fd with ⟨fid, tps, ps0, b0⟩
      intro hnd hl
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [List.map_cons, List.lookup] at hl
      by_cases hfe : f = fid
      · subst hfe
        simp only [beq_self_eq_true] at hl
        cases hl
        exact ⟨ps0, b0, by simp [lookup_fun]⟩
      · have hbeq : (f == fid) = false := beq_false_of_ne hfe
        simp only [hbeq] at hl
        obtain ⟨ps', b', hres⟩ := ih hnd.2 hl
        exact ⟨ps', b', by simp [lookup_fun, hfe, hres]⟩
  exact aux R0.funs hG.nodup_f0 h

private lemma findSome_param_mem :
    ∀ (fs : List Param) (sel : Semantics.Id) (F0 : Ty),
      (fs.findSome? fun | .Param fn F => if fn == sel then some (erase F) else none) = some F0 →
      ∃ F, Param.Param sel F ∈ fs ∧ F0 = erase F
  | [], _, _, h => by cases h
  | .Param fn F :: rest, sel, F0, h => by
    simp only [List.findSome?] at h
    split_ifs at h with heq
    · cases h
      simp only [beq_iff_eq] at heq
      subst heq
      exact ⟨F, List.mem_cons_self, rfl⟩
    · obtain ⟨F', hm, rfl⟩ := findSome_param_mem rest sel F0 h
      exact ⟨F', List.mem_cons_of_mem _ hm, rfl⟩

private lemma tySafe_of_checkMatchBag (hO : O.Sound)
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {tparamsOpt : Option (List Semantics.Id)} {rk rfo ck cfo : List Semantics.Id}
    {etys0 : List TypeBinding}
    (hTB : TenvBound O hG tparamsOpt rk rfo etys0)
    (hBA : TenvBoundAll tparamsOpt etys0)
    (hTS : TenvTySafe O hG etys0)
    (hck : ∀ a ∈ ck, a ∈ rk) (hcfo : ∀ a ∈ cfo, a ∈ rfo)
    {n' : Nat} {env : List (Semantics.Id × Ty)} {e0 e1 : Expr} {canL : Bool} {T : Ty}
    (hEnv : ∀ p ∈ env, TySafe hG (erase (O.resolve etys0 p.2)))
    (hE : ∀ env' a0 a1 U,
      (∀ p ∈ env', TySafe hG (erase (O.resolve etys0 p.2))) →
      checkMatchExprWith { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n' env' a0 a1 false = .ok U →
      TySafe hG (erase (O.resolve etys0 U)))
    (h : checkMatchBag { hG.ctx with reqK := ck, reqFo := cfo } n'
        (checkMatchTy { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n')
        (fun env' a b => checkMatchExprWith { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n' env' a b false)
        tparamsOpt env e0 e1 canL = .ok T) :
    TySafe hG (erase (O.resolve etys0 T)) := by
  cases e0 with
  | FiniteBag ps0 base0 =>
    obtain ⟨rfl, hnk, hta, u1, hct⟩ := checkMatchBag_FiniteBag_inv h
    have hctxK : { hG.ctx with reqK := ck, reqFo := cfo }.keySorts = hG.keySorts := by rw [hG.hctx]
    have hctxA : { hG.ctx with reqK := ck, reqFo := cfo }.allBoundTps = hG.allBound := by rw [hG.hctx]
    rw [hctxK] at hnk; rw [hctxA] at hta
    have hfb : freeTpsBound tparamsOpt hG.allBound base0 = true := by
      simpa [hG.hctx] using freeTpsBound_of_checkMatchTy n' [] base0 u1 hct
    have hfb_er : freeTpsBound tparamsOpt hG.allBound (erase base0) = true :=
      freeTpsBound_of_free (fun _ => freeTpsTy_erase_sub_all) hfb
    have hnb := noBagKeyTy_resolve hO hG hTB (erase base0)
      (by rw [erase_erase]; exact hnk) (tpsAllowed_mono_req hck hta) hfb_er
    have hts_b0 := tySafe_of_checkMatchTy hO hTB hBA hTS hck hcfo n' [] base0 u1 hct
    rw [erase_resolve hO etys0 base0] at hts_b0
    rw [hO.resolve]; dsimp only; simp only [erase, TySafe]
    exact ⟨hnb, hts_b0⟩
  | BagAdd a0 _ =>
    simp only [checkMatchBag] at h
    split at h <;> try cases h
    split_ifs at h
    split at h <;> try cases h
    · split_ifs at h; cases h; exact hE env a0 _ (.BagType _) hEnv ‹_›
    · split_ifs at h; cases h; exact hE env a0 _ (.BagType _) hEnv ‹_›
  | MultiplicityInBag _ _ =>
    simp only [checkMatchBag] at h
    split at h <;> try cases h
    split_ifs at h
    split at h <;> try cases h
    · split_ifs at h; cases h; rw [hO.resolve]; simp [erase, TySafe]
    · split_ifs at h; cases h; rw [hO.resolve]; simp [erase, TySafe]
  | BagUnion l0 r0 | BagDifference l0 r0 | BagIntersection l0 r0 =>
    simp only [checkMatchBag] at h
    split at h <;> try cases h
    split_ifs at h
    split at h <;> try cases h
    next hm =>
    split_ifs at h; cases h
    rcases mergeERes_ok hm with ha | hb
    · exact hE env l0 _ (.BagType _) hEnv ha
    · exact hE env r0 _ (.BagType _) hEnv hb
  | Equals _ _ =>
    simp only [checkMatchBag] at h
    split at h <;> try cases h
    · split at h <;> try cases h
      all_goals first
        | (cases h; rw [hO.resolve]; simp [erase, TySafe])
        | (rw [hO.resolve]; simp [erase, TySafe])
    · split_ifs at h; split at h <;> try cases h
      · split_ifs at h; cases h; rw [hO.resolve]; simp [erase, TySafe]
      · rw [hO.resolve]; simp [erase, TySafe]
  | ExtEquals _ _ =>
    simp only [checkMatchBag] at h
    split_ifs at h
    split at h <;> try cases h
    · split at h <;> try cases h
      all_goals first
        | (split_ifs at h; cases h; rw [hO.resolve]; simp [erase, TySafe])
        | (rw [hO.resolve]; simp [erase, TySafe])
    · split_ifs at h; split at h <;> try cases h
      · split_ifs at h; cases h; rw [hO.resolve]; simp [erase, TySafe]
      · rw [hO.resolve]; simp [erase, TySafe]
  | _ => simp only [checkMatchBag] at h; cases h

private lemma tySafe_of_checkMatchOps (hO : O.Sound)
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {tparamsOpt : Option (List Semantics.Id)} {rk rfo ck cfo : List Semantics.Id}
    {etys0 : List TypeBinding}
    (hTB : TenvBound O hG tparamsOpt rk rfo etys0)
    (hBA : TenvBoundAll tparamsOpt etys0)
    (hTS : TenvTySafe O hG etys0)
    (hck : ∀ a ∈ ck, a ∈ rk) (hcfo : ∀ a ∈ cfo, a ∈ rfo)
    {n' : Nat} {env : List (Semantics.Id × Ty)} {e0 e1 : Expr} {canL : Bool} {T : Ty}
    (hEnv : ∀ p ∈ env, TySafe hG (erase (O.resolve etys0 p.2)))
    (hEVal : ∀ env' a0 a1 U,
      (∀ p ∈ env', TySafe hG (erase (O.resolve etys0 p.2))) →
      checkMatchExprWith { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n' env' a0 a1 false = .ok U →
      TySafe hG (erase (O.resolve etys0 U)))
    (h : checkMatchOps { hG.ctx with reqK := ck, reqFo := cfo } n'
        (checkMatchTy { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n')
        (fun env' a b => checkMatchExprWith { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n' env' a b false)
        (fun env' a b => checkMatchExprWith { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n' env' a b canL)
        tparamsOpt env e0 e1 = .ok T) :
    TySafe hG (erase (O.resolve etys0 T)) := by
  unfold checkMatchOps at h
  split at h
  -- First close all catch-all / constant-primitive-return arms
  all_goals try solve
    | cases h
    | (cases h; rw [hO.resolve]; simp [erase, TySafe])
    | (dsimp only at h; split_ifs at h <;> (try cases h; try (rw [hO.resolve]; simp [erase, TySafe])))
    | ((split at h <;> try cases h) <;> (rw [hO.resolve]; simp [erase, TySafe]))
    | ((split at h <;> try cases h) <;>
        ((try (split_ifs at h <;> try cases h)) <;> (rw [hO.resolve]; simp [erase, TySafe])))
    | ( (split_ifs at h with hw <;> try cases h) <;>
        (split at h <;> try cases h) <;>
        (try cases h
         simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hw
         rw [hO.resolve]; simp only [erase, TySafe]
         first | exact hw.2 | exact hw.2.2))
    | ( (split at h <;> try cases h) <;>
        (split_ifs at h with hfp <;> try cases h) <;>
        (simp only [decide_eq_true_eq] at hfp
         rw [hO.resolve]; simp only [erase, TySafe]; exact hfp))
  -- Arith / BV / FP / Set / Map recursive arms
  all_goals try solve
    | (-- Plus, Minus, Times, Division
      rename_i a0 b0 a1 b1
      split at h <;> try cases h
      split_ifs at h <;> try cases h
      refine Or.elim ?_ (fun ha => hEVal env a0 a1 T hEnv ha) (fun hb => hEVal env b0 b1 T hEnv hb)
      apply mergeERes_ok; assumption)
    | (-- Remainder, Modulo
      rename_i a0 b0 a1 b1
      split at h <;> try cases h
      split at h <;> try cases h
      · rw [hO.resolve]; simp [erase, TySafe]
      · refine Or.elim ?_
          (fun ha => hEVal env a0 a1 (.BVType _ _) hEnv ha)
          (fun hb => hEVal env b0 b1 (.BVType _ _) hEnv hb)
        apply mergeERes_ok; assumption)
    | (-- UMinus, BVNot
      rename_i a0 a1
      split at h <;> try cases h
      · next ha =>
        first
          | (split_ifs at h <;> try cases h; exact hEVal env a0 a1 T hEnv ha)
          | exact hEVal env a0 a1 (.BVType _ _) hEnv ha)
    | (-- BV binary ops, Set binary ops
      rename_i a0 b0 a1 b1
      split at h <;> try cases h
      try cases h
      refine Or.elim ?_
        (fun ha => by first | exact hEVal env a0 a1 (.BVType _ _) hEnv ha | exact hEVal env a0 a1 (.SetType _) hEnv ha)
        (fun hb => by first | exact hEVal env b0 b1 (.BVType _ _) hEnv hb | exact hEVal env b0 b1 (.SetType _) hEnv hb)
      apply mergeERes_ok; assumption)
    | (-- BVUnsignedToSigned, BVSignedToUnsigned
      rename_i a0 a1
      split at h <;> try cases h
      next ha =>
      try cases h
      have hs := hEVal env a0 a1 (.BVType _ _) hEnv ha
      rw [hO.resolve] at hs ⊢; simp only [erase, TySafe] at hs ⊢; exact hs)
    | (-- SetAdd
      rename_i s0 _ s1 _
      split at h <;> try cases h
      · split_ifs at h <;> try cases h; exact hEVal env s0 s1 (.SetType _) hEnv ‹_›
      · exact hEVal env s0 s1 (.SetType _) hEnv ‹_›)
    | (-- MapUpdated
      rename_i m0 _ _ m1 _ _
      split at h <;> try cases h
      dsimp only at h
      split_ifs at h <;> try cases h
      exact hEVal env m0 m1 (.MapType _ _) hEnv ‹_›)
    | (-- MapMerge
      rename_i _ a0 b0 _ a1 b1
      split at h <;> try cases h
      · split_ifs at h <;> try cases h
        refine Or.elim ?_
          (fun ha => hEVal env a0 a1 (.MapType _ _) hEnv ha)
          (fun hb => hEVal env b0 b1 (.MapType _ _) hEnv hb)
        apply mergeERes_ok; assumption
      · refine Or.elim ?_
          (fun ha => hEVal env a0 a1 (.MapType _ _) hEnv ha)
          (fun hb => hEVal env b0 b1 (.MapType _ _) hEnv hb)
        apply mergeERes_ok; assumption)
  -- Remaining 5 structural arms: Tuple, TupleSelect, FiniteSet, FiniteMap, MapApply
  · -- Tuple
    rename_i es0 es1
    split_ifs at h with hlen
    dsimp only at h
    split_ifs at h
    cases h
    rw [hO.resolve]; dsimp only; simp only [erase, TySafe]
    apply tySafe_erase_resolve_all hO etys0
    intro t ht
    obtain ⟨r, hr_mem, hr_eq⟩ := List.mem_filterMap.1 ht
    cases r with
    | ok t' =>
      simp at hr_eq; subst hr_eq
      obtain ⟨p, _, hp_eq⟩ := List.mem_map.1 hr_mem
      exact hEVal env p.1 p.2 t' hEnv hp_eq
    | any => simp at hr_eq
    | err => simp at hr_eq
  · -- TupleSelect
    rename_i t0 i0 t1 i1
    split_ifs at h
    split at h <;> try cases h
    next ts ht =>
    split_ifs at h
    split at h <;> try cases h
    next hmem =>
    try cases h
    have hts := hEVal env t0 t1 (.TupleType ts) hEnv ht
    rw [hO.resolve] at hts; simp only [erase, TySafe] at hts
    exact hts _ (mem_erase_all_resolve_of_mem hO etys0 ts T (List.mem_of_getElem? hmem))
  · -- FiniteSet
    rename_i es0 b0 es1 b1
    split_ifs at h with hc
    simp only [Bool.and_eq_true] at hc
    dsimp only at h
    split_ifs at h
    cases h
    rw [hO.resolve]; dsimp only; simp only [erase, TySafe]
    rw [← erase_resolve hO etys0 b0]
    exact tySafe_of_checkMatchTy hO hTB hBA hTS hck hcfo n' env b0 b1 hc.2
  · -- FiniteMap
    rename_i ps0 d0 k0 v0 ps1 d1 k1 v1
    split_ifs at h with hc
    simp only [Bool.and_eq_true] at hc
    dsimp only at h
    split_ifs at h
    cases h
    rw [hO.resolve]; dsimp only; simp only [erase, TySafe]
    rw [← erase_resolve hO etys0 k0, ← erase_resolve hO etys0 v0]
    exact ⟨tySafe_of_checkMatchTy hO hTB hBA hTS hck hcfo n' env k0 k1 hc.1.2,
      tySafe_of_checkMatchTy hO hTB hBA hTS hck hcfo n' env v0 v1 hc.2⟩
  · -- MapApply
    rename_i m0 _ m1 _
    split at h <;> try cases h
    · split_ifs at h; cases h
      have hs := hEVal env m0 m1 (.MapType _ T) hEnv (by assumption)
      rw [hO.resolve] at hs; simp only [erase, TySafe] at hs; exact hs.2
    · have hs := hEVal env m0 m1 (.MapType _ T) hEnv (by assumption)
      rw [hO.resolve] at hs; simp only [erase, TySafe] at hs; exact hs.2

private lemma checkMatchTys_of_zip {ctx : MatchCtx} {tparamsOpt : Option (List Semantics.Id)}
    {n : Nat} {env : List (Semantics.Id × Ty)} :
    ∀ {ts0 ts1 : List Ty}, ts0.length = ts1.length →
      (∀ p ∈ ts0.zip ts1, checkMatchTy ctx tparamsOpt n env p.1 p.2 = true) →
      checkMatchTys ctx tparamsOpt n env ts0 ts1 = true
  | [], [], _, _ => by rw [checkMatchTys.eq_def]
  | x :: xs, y :: ys, hl, h => by
    rw [checkMatchTys.eq_def]; dsimp only; rw [Bool.and_eq_true]
    exact ⟨h (x, y) List.mem_cons_self,
      checkMatchTys_of_zip (Nat.succ.inj hl) (fun p hp => h p (List.mem_cons_of_mem _ hp))⟩
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by cases hl

private lemma erase_all_resolve_all_map_erase (hO : O.Sound) (etys0 : List TypeBinding) :
    ∀ ts : List Ty, erase_all (O.resolve_all etys0 (ts.map erase)) = erase_all (O.resolve_all etys0 ts)
  | [] => rfl
  | x :: xs => by
    have h1 := hO.resolve_all etys0 (erase x :: xs.map erase)
    have h2 := hO.resolve_all etys0 (x :: xs)
    dsimp only at h1 h2
    simp only [List.map_cons, h1, h2, erase_all, erase_resolve hO etys0 x,
      erase_all_resolve_all_map_erase hO etys0 xs]

private lemma tySafe_of_checkMatchCore (hO : O.Sound)
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {tparamsOpt : Option (List Semantics.Id)} {rk rfo ck cfo : List Semantics.Id}
    {etys0 : List TypeBinding}
    (hTB : TenvBound O hG tparamsOpt rk rfo etys0)
    (hBA : TenvBoundAll tparamsOpt etys0)
    (hTS : TenvTySafe O hG etys0)
    (hck : ∀ a ∈ ck, a ∈ rk) (hcfo : ∀ a ∈ cfo, a ∈ rfo)
    {n' : Nat} {env : List (Semantics.Id × Ty)} {e0 e1 : Expr} {canL : Bool} {T : Ty}
    (hEnv : ∀ p ∈ env, TySafe hG (erase (O.resolve etys0 p.2)))
    (hEVal : ∀ env' a0 a1 U,
      (∀ p ∈ env', TySafe hG (erase (O.resolve etys0 p.2))) →
      checkMatchExprWith { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n' env' a0 a1 false = .ok U →
      TySafe hG (erase (O.resolve etys0 U)))
    (hEProp : ∀ env' a0 a1 U,
      (∀ p ∈ env', TySafe hG (erase (O.resolve etys0 p.2))) →
      checkMatchExprWith { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n' env' a0 a1 canL = .ok U →
      TySafe hG (erase (O.resolve etys0 U)))
    (h : checkMatchCore { hG.ctx with reqK := ck, reqFo := cfo } n'
        (checkMatchTy { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n')
        (checkMatchParams { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n')
        (fun env' a b => checkMatchExprWith { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n' env' a b false)
        (fun env' a b => checkMatchExprWith { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n' env' a b canL)
        tparamsOpt env e0 e1 = .ok T) :
    TySafe hG (erase (O.resolve etys0 T)) := by
  unfold checkMatchCore at h
  split at h
  -- First close all catch-all / constant-primitive-return arms (Error, Int, Bool, Unit, Char, Real, String, RM, Forall, IsCtor, And, Or, Implies, Not, _)
  all_goals try solve
    | cases h
    | (cases h; rw [hO.resolve]; simp [erase, TySafe])
    | (split_ifs at h <;> (try cases h; try (rw [hO.resolve]; simp [erase, TySafe])))
    | ( (split_ifs at h <;> try cases h) <;>
        (split at h <;> try cases h) <;>
        (split_ifs at h <;> (try cases h; try (rw [hO.resolve]; simp [erase, TySafe]))))
    | ( (split_ifs at h <;> try cases h) <;>
        (split at h <;> try cases h) <;>
        (split at h <;> try cases h) <;>
        (split_ifs at h <;> (try cases h; try (rw [hO.resolve]; simp [erase, TySafe]))))
  · -- Variable
    rename_i x0 x1
    split_ifs at h
    split at h <;> cases h
    next hlkp => exact hEnv (x0, T) (mem_of_list_lookup hlkp)
  · -- BVLiteral
    rename_i s0 w0 _ s1 w1 _
    split_ifs at h with hc
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hc
    rw [hO.resolve]; simp only [erase, TySafe]; exact hc.2.2.2.1
  · -- FPLiteral
    rename_i fe0 fs0 _ fe1 fs1 _
    dsimp only at h
    split_ifs at h with hc
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hc
    rw [hO.resolve]; simp only [erase, TySafe]; exact ⟨hc.2.2.2.1, hc.2.2.2.2.1⟩
  · -- Assume
    rename_i _ b0 _ b1
    split_ifs at h
    exact hEProp env b0 b1 T hEnv h
  · -- PropAssume
    rename_i _ b0 _ b1
    split_ifs at h
    exact hEProp env b0 b1 T hEnv h
  · -- Let
    rename_i x0 v0 b0 x1 v1 b1
    split_ifs at h
    split at h <;> try cases h
    next Tv hv =>
    have hEnv' : ∀ p ∈ (x0, Tv) :: env, TySafe hG (erase (O.resolve etys0 p.2)) := by
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp'
      · exact hEVal env v0 v1 Tv hEnv hv
      · exact hEnv p hp'
    exact hEProp ((x0, Tv) :: env) b0 b1 T hEnv' h
  · -- IfExpr
    rename_i _ t0 f0 _ t1 f1
    split_ifs at h
    rcases mergeERes_ok h with ht | hf
    · exact hEProp env t0 t1 T hEnv ht
    · exact hEProp env f0 f1 T hEnv hf
  · -- Lambda
    rename_i ps0 b0 ps1 b1
    split_ifs at h
    split at h <;> try cases h
    next env' hcp =>
    split_ifs at h
    split at h <;> try cases h
    next U hb =>
    have hPs := tySafe_of_checkMatchParams hO hTB hBA hTS hck hcfo n' env env' ps0 ps1 hcp
    have hEnv' := env_safe_of_checkMatchParams hO hTB hBA hTS hck hcfo n' env env' ps0 ps1 hEnv hcp
    have hU := hEVal env' b0 b1 U hEnv' hb
    rw [hO.resolve]; dsimp only; simp only [erase, TySafe]
    refine ⟨tySafe_erase_resolve_all hO etys0 _ (fun p hp => ?_), hU⟩
    obtain ⟨⟨id, F⟩, hr, rfl⟩ := List.mem_map.1 hp
    rw [← erase_resolve hO etys0 F]
    exact hPs (.Param id F) hr
  · -- Application
    rename_i f0 _ f1 _
    split_ifs at h
    dsimp only at h
    split_ifs at h
    split at h <;> try cases h
    next psTys _ hf =>
    split_ifs at h
    cases h
    have hfSafe := hEVal env f0 f1 (.FunctionType psTys T) hEnv hf
    rw [hO.resolve] at hfSafe; simp only [erase, TySafe] at hfSafe
    exact hfSafe.2
  · -- FunctionInvocation
    rename_i f0 tps0 _ f1 tps1 _
    split_ifs at h with hc
    simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hc
    rcases hc with ⟨rfl, hlen1, _, hcm⟩
    split at h <;> try cases h
    next ftps psTys retTy kf ff hftps hsig hkf hff =>
    dsimp only at h
    split_ifs at h with hc2
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, and_assoc] at hc2 hcm
    rcases hc2 with ⟨hlenFtps, _, hflag, hreqK, hreqF⟩
    cases h
    obtain ⟨ps0, b0, hf⟩ := fun_of_funTps_lookup (by rw [hG.hctx]; rw [hG.hctx] at hftps; exact hftps)
    rw [hG.hctx] at hsig hkf hff hreqK hreqF hflag
    have hcm' : ∀ p ∈ tps0.zip tps1,
        checkMatchTy { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n' [] p.1 p.2 = true :=
      fun p hp => hcm p hp
    have hcmTys := checkMatchTys_of_zip hlen1 hcm'
    have hflag0 := checkFlaggedTps_shrink_of_checkMatchTys hcmTys hflag
    exact tySafe_fun_inst hO hTB hBA hTS hck hcfo hck hcfo hf hsig hkf hff
      hlenFtps hlen1 hcm' hflag0 hreqK hreqF retTy List.mem_cons_self
  · -- ADT
    rename_i c0 tps0 _ _ tps1 _
    split_ifs at h with hc
    simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hc
    rcases hc with ⟨_, _, _, _, hlen1, _, hcm⟩
    split at h <;> try cases h
    next s fs hc0 =>
    split at h <;> try cases h
    next stps inv0 eq0 kf ff hs0 hsk hsf =>
    dsimp only at h
    split_ifs at h with hc2
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, and_assoc] at hc2 hcm
    rcases hc2 with ⟨hlenStps, _, hflag, hreqK, hreqF⟩
    cases h
    rw [hG.hctx] at hs0 hsk hsf hreqK hreqF hflag
    have hcm' : ∀ p ∈ tps0.zip tps1,
        checkMatchTy { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n' [] p.1 p.2 = true :=
      fun p hp => hcm p hp
    have hcmTys := checkMatchTys_of_zip hlen1 hcm'
    have hflag0 := checkFlaggedTps_shrink_of_checkMatchTys hcmTys hflag
    have hfl_lens := hflag0
    simp only [checkFlaggedTps, Bool.and_eq_true, beq_iff_eq] at hfl_lens
    have hlen_kf : kf.length = stps.length := by rw [← hfl_lens.1.1.1, hlenStps]
    have hlen_ff : ff.length = stps.length := by rw [← hfl_lens.1.1.2, hlenStps]
    let tpsR := erase_all (O.resolve_all etys0 tps0)
    have hlenR : tpsR.length = stps.length := by
      rw [erase_all_length, resolve_all_length hO, hlenStps]
    have hTS_tpsR : ∀ a ∈ tpsR, TySafe hG a := by
      apply tySafe_erase_resolve_all hO etys0 tps0
      intro t0 ht0
      obtain ⟨t1, hzip⟩ := mem_zip_of_mem_fst hlen1 ht0
      exact tySafe_of_checkMatchTy hO hTB hBA hTS hck hcfo n' [] t0 t1 (hcm' (t0, t1) hzip)
    have hfb_tps : ∀ a ∈ tps0, freeTpsBound tparamsOpt hG.allBound a = true := by
      intro a ha
      obtain ⟨t1, hzip⟩ := mem_zip_of_mem_fst hlen1 ha
      simpa [hG.hctx] using freeTpsBound_of_checkMatchTy n' [] a t1 (hcm' (a, t1) hzip)
    have hflagR : checkFlaggedTps hG.keySorts hG.foSorts hG.backwardSafeFuns [] kf ff tpsR = true :=
      checkFlaggedTps_resolve hO hTB hflag0
        (flaggedReqOk_mono_req hck hreqK) (flaggedReqOk_mono_req hcfo hreqF) hfb_tps
    rw [hO.resolve]; dsimp only; simp only [erase, TySafe]
    change ∃ stps' inv0' eq0' skFl' sfFl',
      lookup_sort R0.sorts s = .Ok (.Sort s stps' inv0' eq0') ∧
      hG.skf.lookup s = some skFl' ∧ hG.sff.lookup s = some sfFl' ∧
      (erase_all (O.resolve_all etys0 (tps0.map erase))).length = stps'.length ∧
      skFl'.length = stps'.length ∧ sfFl'.length = stps'.length ∧
      checkFlaggedTps hG.keySorts hG.foSorts hG.backwardSafeFuns [] skFl' sfFl'
        (erase_all (O.resolve_all etys0 (tps0.map erase))) = true ∧
      ∀ a ∈ erase_all (O.resolve_all etys0 (tps0.map erase)), TySafe hG a
    rw [erase_all_resolve_all_map_erase hO etys0 tps0]
    obtain ⟨rfl, _⟩ := lookup_sort_eq_ok hs0
    exact ⟨stps, inv0, eq0, kf, ff, hs0, hsk, hsf, hlenR, hlen_kf, hlen_ff, hflagR, hTS_tpsR⟩
  · -- ADTSelector
    rename_i a0 sel0 a1 _
    split_ifs at h with hsel
    split at h <;> try cases h
    next s args ha =>
    split at h <;> try cases h
    next stps inv0 eq0 hs0 =>
    dsimp only at h
    split at h <;> try cases h
    next F0 rest hfilt =>
    split_ifs at h; cases h
    rw [hG.hctx] at hs0 hfilt
    obtain ⟨hs_eq, _⟩ := lookup_sort_eq_ok hs0
    rw [hs_eq] at hs0
    have hs0' : lookup_sort R0.sorts s = .Ok (.Sort s stps inv0 eq0) := hs0
    have hfilt' : R0.ctors.filterMap (fun
        | .Constructor _ csSort fs =>
          if csSort == s then fs.findSome? fun | .Param fn F => if fn == sel0 then some (erase F) else none
          else none) = F0 :: rest := hfilt
    have hmemF : F0 ∈ R0.ctors.filterMap (fun
        | .Constructor _ csSort fs =>
          if csSort == s then fs.findSome? fun | .Param fn F => if fn == sel0 then some (erase F) else none
          else none) := by
      rw [hfilt']; exact List.mem_cons_self
    obtain ⟨cDef, hcDef_mem, hfm⟩ := List.mem_filterMap.1 hmemF
    rcases cDef with ⟨c, csSort, fs⟩
    dsimp only at hfm
    split_ifs at hfm with hcs
    simp only [beq_iff_eq] at hcs
    rw [hcs] at hcDef_mem
    obtain ⟨F, hmem, rfl⟩ := findSome_param_mem fs sel0 F0 hfm
    have hc := mem_lookup_ctor hG.nodup_c0 hcDef_mem
    have hs_safe := hEVal env a0 _ (.ADTType s args) hEnv ha
    exact tySafe_adt_sel hO hTB hc hs0' ⟨sel0, hmem⟩ hs_safe

lemma tySafe_of_checkMatchExprWith (hO : O.Sound)
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {tparamsOpt : Option (List Semantics.Id)} {rk rfo ck cfo : List Semantics.Id}
    {etys0 : List TypeBinding}
    (hTB : TenvBound O hG tparamsOpt rk rfo etys0)
    (hBA : TenvBoundAll tparamsOpt etys0)
    (hTS : TenvTySafe O hG etys0)
    (hck : ∀ a ∈ ck, a ∈ rk) (hcfo : ∀ a ∈ cfo, a ∈ rfo) :
    ∀ (n : Nat) (env : List (Semantics.Id × Ty)) (e0 e1 : Expr) (canL : Bool) (T : Ty),
      (∀ p ∈ env, TySafe hG (erase (O.resolve etys0 p.2))) →
      checkMatchExprWith { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n env e0 e1 canL = .ok T →
      TySafe hG (erase (O.resolve etys0 T)) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ h; rw [checkMatchExprWith.eq_def] at h; cases h
  | succ n' ih =>
    intro env e0 e1 canL T hEnv h
    rw [checkMatchExprWith.eq_def] at h
    dsimp only at h
    split_ifs at h with hbag_ne hcore_ne
    · exact tySafe_of_checkMatchBag hO hTB hBA hTS hck hcfo hEnv (fun env' a b U hE' hU => ih env' a b false U hE' hU) h
    · exact tySafe_of_checkMatchCore hO hTB hBA hTS hck hcfo hEnv
        (fun env' a b U hE' hU => ih env' a b false U hE' hU)
        (fun env' a b U hE' hU => ih env' a b canL U hE' hU) h
    · exact tySafe_of_checkMatchOps hO hTB hBA hTS hck hcfo hEnv
        (fun env' a b U hE' hU => ih env' a b false U hE' hU) h

end StageA_Ops

end Inox.BagInput.General
