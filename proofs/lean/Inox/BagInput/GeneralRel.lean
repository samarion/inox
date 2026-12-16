/- Copyright 2009-2026 EPFL, Lausanne -/

import Inox.BagInput.GeneralSound
import Inox.Local
import Inox.Truth
import Inox.Typing

namespace Inox.BagInput.General

section Layer3B

open Inox.Semantics Inox.Bags Inox.Joined Inox.Simplified

/-! ### 1. KeyVal equivalence between R0 and Re -/

lemma keyVal_Re_to_R0 {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re) {T : Ty} {v : Value}
    (hnb : noBagKeyTy (lookupSortKey hG.keySorts) T = true)
    (hk : KeyVal Re.ctors Re.sorts T v) : KeyVal R0.ctors R0.sorts T v :=
  keyVal_P1_to_P0 hG.hkey hnb hk

lemma keyVal_R0_to_Re {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re) {T : Ty} {v : Value}
    (hnb : noBagKeyTy (lookupSortKey hG.keySorts) T = true)
    (hk : KeyVal R0.ctors R0.sorts T v) : KeyVal Re.ctors Re.sorts T v :=
  keyVal_P1_to_P0 (keySortsCheck_symm hG.nodup_c1 hG.hkey) hnb hk

lemma keyVal_R0_iff_Re {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re) {T : Ty} {v : Value}
    (hnb : noBagKeyTy (lookupSortKey hG.keySorts) T = true) :
    KeyVal R0.ctors R0.sorts T v ↔ KeyVal Re.ctors Re.sorts T v :=
  ⟨keyVal_R0_to_Re hG hnb, keyVal_Re_to_R0 hG hnb⟩

/-! ### 2. Resolve, Erase, encTy, and EraseTenvRel -/

mutual
lemma resolve_nil_aux {O : Oracle} (hO : O.Sound) : ∀ T : Ty, O.resolve [] T = T
  | .IntegerType => by rw [hO.resolve]
  | .BooleanType => by rw [hO.resolve]
  | .UnitType => by rw [hO.resolve]
  | .CharType => by rw [hO.resolve]
  | .RealType => by rw [hO.resolve]
  | .StringType => by rw [hO.resolve]
  | .BVType _ _ => by rw [hO.resolve]
  | .FPType _ _ => by rw [hO.resolve]
  | .RoundingModeType => by rw [hO.resolve]
  | .PropType => by rw [hO.resolve]
  | .TypeParameter _ => by rw [hO.resolve]; rfl
  | .TupleType ts => by rw [hO.resolve]; exact congrArg Ty.TupleType (resolve_all_nil_aux hO ts)
  | .SetType t => by rw [hO.resolve]; exact congrArg Ty.SetType (resolve_nil_aux hO t)
  | .BagType t => by rw [hO.resolve]; exact congrArg Ty.BagType (resolve_nil_aux hO t)
  | .MapType k v => by rw [hO.resolve]; exact congrArg₂ Ty.MapType (resolve_nil_aux hO k) (resolve_nil_aux hO v)
  | .FunctionType ts u => by
    rw [hO.resolve]; exact congrArg₂ Ty.FunctionType (resolve_all_nil_aux hO ts) (resolve_nil_aux hO u)
  | .ADTType s ts => by rw [hO.resolve]; exact congrArg (Ty.ADTType s) (resolve_all_nil_aux hO ts)
  | .RefinementType x t p => by
    rw [hO.resolve]; exact congrArg (fun b => Ty.RefinementType x b p) (resolve_nil_aux hO t)
  | .PiType ps u => by
    rw [hO.resolve]; exact congrArg₂ Ty.PiType (resolve_params_nil_aux hO ps) (resolve_nil_aux hO u)
  | .SigmaType ps u => by
    rw [hO.resolve]; exact congrArg₂ Ty.SigmaType (resolve_params_nil_aux hO ps) (resolve_nil_aux hO u)
termination_by T => sizeOf T

lemma resolve_all_nil_aux {O : Oracle} (hO : O.Sound) : ∀ ts : List Ty, O.resolve_all [] ts = ts
  | [] => by rw [hO.resolve_all]
  | t :: ts => by rw [hO.resolve_all]; exact congrArg₂ List.cons (resolve_nil_aux hO t) (resolve_all_nil_aux hO ts)
termination_by ts => sizeOf ts

lemma resolve_params_nil_aux {O : Oracle} (hO : O.Sound) : ∀ ps : List Param, O.resolve_params [] ps = ps
  | [] => by rw [hO.resolve_params]
  | .Param x t :: ps => by
    rw [hO.resolve_params]
    exact congrArg₂ List.cons (congrArg (Param.Param x) (resolve_nil_aux hO t)) (resolve_params_nil_aux hO ps)
termination_by ps => sizeOf ps
end

lemma erase_params_encTy (N : BagNames) :
    ∀ ps : List Param, erase_params (encParams N ps) = encTys N (erase_params ps)
  | [] => rfl
  | .Param _ t :: ps => by
    simp only [encParams, erase_params, encTys, erase_encTy N t, erase_params_encTy N ps]

mutual
lemma noBagKeyTy_encTy_eq (N : BagNames) (isKeySort : Id → Option (List Id)) :
    ∀ T : Ty, noBagKeyTy isKeySort T = true → encTy N T = T
  | .IntegerType, _ => rfl
  | .BooleanType, _ => rfl
  | .UnitType, _ => rfl
  | .CharType, _ => rfl
  | .RealType, _ => rfl
  | .StringType, _ => rfl
  | .BVType _ _, _ => rfl
  | .FPType _ _, _ => rfl
  | .RoundingModeType, _ => rfl
  | .TypeParameter _, _ => rfl
  | .TupleType ts, h => by
    simp only [noBagKeyTy] at h
    simp only [encTy, noBagKeyTys_encTys_eq N isKeySort ts h]
  | .ADTType s ts, h => by
    simp only [noBagKeyTy] at h
    cases hls : isKeySort s with
    | none => simp [hls] at h
    | some _ =>
      simp only [hls, Bool.and_eq_true] at h
      simp only [encTy, noBagKeyTys_encTys_eq N isKeySort ts h.2]
  | .RefinementType _ _ _, h => by simp [noBagKeyTy] at h
  | .BagType _, h => by simp [noBagKeyTy] at h
  | .SetType _, h => by simp [noBagKeyTy] at h
  | .MapType _ _, h => by simp [noBagKeyTy] at h
  | .FunctionType _ _, h => by simp [noBagKeyTy] at h
  | .PiType _ _, h => by simp [noBagKeyTy] at h
  | .SigmaType _ _, h => by simp [noBagKeyTy] at h
  | .PropType, h => by simp [noBagKeyTy] at h
termination_by T => sizeOf T

lemma noBagKeyTys_encTys_eq (N : BagNames) (isKeySort : Id → Option (List Id)) :
    ∀ ts : List Ty, noBagKeyTys isKeySort ts = true → encTys N ts = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [noBagKeyTys, Bool.and_eq_true] at h
    simp only [encTys, noBagKeyTy_encTy_eq N isKeySort t h.1, noBagKeyTys_encTys_eq N isKeySort ts h.2]
termination_by ts => sizeOf ts
end

mutual
lemma noBagKeyTy_erase_self (isKeySort : Id → Option (List Id)) :
    ∀ T : Ty, noBagKeyTy isKeySort T = true → erase T = T
  | .IntegerType, _ => rfl
  | .BooleanType, _ => rfl
  | .UnitType, _ => rfl
  | .CharType, _ => rfl
  | .RealType, _ => rfl
  | .StringType, _ => rfl
  | .BVType _ _, _ => rfl
  | .FPType _ _, _ => rfl
  | .RoundingModeType, _ => rfl
  | .TypeParameter _, _ => rfl
  | .TupleType ts, h => by
    simp only [noBagKeyTy] at h
    simp only [erase, noBagKeyTys_erase_all_self isKeySort ts h]
  | .ADTType s ts, h => by
    simp only [noBagKeyTy] at h
    cases hls : isKeySort s with
    | none => simp [hls] at h
    | some _ =>
      simp only [hls, Bool.and_eq_true] at h
      simp only [erase, noBagKeyTys_erase_all_self isKeySort ts h.2]
  | .RefinementType _ _ _, h => by simp [noBagKeyTy] at h
  | .BagType _, h => by simp [noBagKeyTy] at h
  | .SetType _, h => by simp [noBagKeyTy] at h
  | .MapType _ _, h => by simp [noBagKeyTy] at h
  | .FunctionType _ _, h => by simp [noBagKeyTy] at h
  | .PiType _ _, h => by simp [noBagKeyTy] at h
  | .SigmaType _ _, h => by simp [noBagKeyTy] at h
  | .PropType, h => by simp [noBagKeyTy] at h
termination_by T => sizeOf T

lemma noBagKeyTys_erase_all_self (isKeySort : Id → Option (List Id)) :
    ∀ ts : List Ty, noBagKeyTys isKeySort ts = true → erase_all ts = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [noBagKeyTys, Bool.and_eq_true] at h
    simp only [erase_all, noBagKeyTy_erase_self isKeySort t h.1, noBagKeyTys_erase_all_self isKeySort ts h.2]
termination_by ts => sizeOf ts
end

def EraseTenvRel (O : Oracle) (N : BagNames) (etys0 etys1 : List TypeBinding) : Prop :=
  ∀ a : Id, erase (O.resolve etys1 (.TypeParameter a)) = encTy N (erase (O.resolve etys0 (.TypeParameter a)))

lemma eraseTenvRel_of_tenvRel {O : Oracle} (_hO : O.Sound) {N : BagNames} {etys0 etys1 : List TypeBinding}
    (hT : TenvRel O N [] etys0 etys1) : EraseTenvRel O N etys0 etys1 := by
  intro a
  have h := hT a
  simp only [List.lookup, Option.getD_none] at h
  rw [h, erase_encTy]

lemma eraseTenvRel_nil {O : Oracle} (hO : O.Sound) (N : BagNames) : EraseTenvRel O N [] [] := by
  intro a
  rw [resolve_nil_aux hO (.TypeParameter a)]; simp [erase, encTy]

lemma eraseTenvRel_bind_types {O : Oracle} (hO : O.Sound) {N : BagNames}
    {etys0 etys1 : List TypeBinding}
    {B : List Id} {ts0 ts1 : List Ty}
    (hLen0 : B.length = ts0.length) (hLen1 : ts0.length = ts1.length)
    (hEq : ∀ p ∈ ts0.zip ts1, erase (O.resolve etys1 p.2) = encTy N (erase (O.resolve etys0 p.1))) :
    EraseTenvRel O N (bind_types B (O.resolve_all etys0 ts0) []) (bind_types B (O.resolve_all etys1 ts1) []) := by
  intro a
  induction B generalizing ts0 ts1 with
  | nil =>
    cases ts0 with
    | nil =>
      cases ts1 with
      | nil =>
        rw [hO.resolve_all, hO.resolve_all]
        simp only [bind_types]
        rw [resolve_nil_aux hO (.TypeParameter a)]; simp [erase, encTy]
      | cons _ _ => simp at hLen1
    | cons _ _ => simp at hLen0
  | cons b bs ih =>
    cases ts0 with
    | nil => simp at hLen0
    | cons t0 rs0 =>
      cases ts1 with
      | nil => simp at hLen1
      | cons t1 rs1 =>
        simp only [List.length_cons, Nat.succ.injEq] at hLen0 hLen1
        rw [hO.resolve_all etys0 (t0 :: rs0), hO.resolve_all etys1 (t1 :: rs1)]
        simp only [bind_types]
        rw [hO.resolve _ (.TypeParameter a), hO.resolve _ (.TypeParameter a)]
        simp only [lookup_type]
        by_cases hab : a = b
        · simp only [hab, ↓reduceDIte]
          rw [resolve_nil_aux hO, resolve_nil_aux hO]
          exact hEq (t0, t1) (by simp)
        · simp only [hab, ↓reduceDIte]
          have hSub : ∀ p ∈ rs0.zip rs1, erase (O.resolve etys1 p.2) = encTy N (erase (O.resolve etys0 p.1)) :=
            fun p hp => hEq p (by simp [hp])
          have hRec := ih hLen0 hLen1 hSub
          rw [hO.resolve _ (.TypeParameter a), hO.resolve _ (.TypeParameter a)] at hRec
          exact hRec

/-! ### 3. Mutual soundness of checkMatchTy/checkMatchTys/checkMatchParams wrt EraseTenvRel -/

lemma checkMatchTy_zero (ctx : MatchCtx) (tparamsOpt : Option (List Id))
    (env : List (Id × Ty)) (T0 T1 : Ty) :
    checkMatchTy ctx tparamsOpt 0 env T0 T1 = false := by
  simp [checkMatchTy]

lemma encTys_append_types (N : BagNames) : ∀ ts us : List Ty,
    encTys N (append_types ts us) = append_types (encTys N ts) (encTys N us)
  | [], us => rfl
  | t :: ts, us => by simp [append_types, encTys, encTys_append_types N ts us]

lemma erase_resolve_encTy_req_mutual {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    {tparamsOpt : Option (List Id)} {etys0 etys1 : List TypeBinding}
    (hE : EraseTenvRel O N etys0 etys1) (ck cfo : List Id) :
    ∀ n : Nat,
      (∀ (env : List (Id × Ty)) (T0 T1 : Ty),
        checkMatchTy { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n env T0 T1 = true →
        erase (O.resolve etys1 T1) = encTy N (erase (O.resolve etys0 T0))) ∧
      (∀ (env : List (Id × Ty)) (ts0 ts1 : List Ty),
        checkMatchTys { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n env ts0 ts1 = true →
        erase_all (O.resolve_all etys1 ts1) = encTys N (erase_all (O.resolve_all etys0 ts0))) ∧
      (∀ (env envOut : List (Id × Ty)) (ps0 ps1 : List Param),
        checkMatchParams { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n env ps0 ps1 = some envOut →
        erase_params (O.resolve_params etys1 ps1) = encTys N (erase_params (O.resolve_params etys0 ps0))) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro env T0 T1 h; rw [checkMatchTy_zero] at h; cases h
    · intro env ts0 ts1 h
      cases ts0 with
      | nil => cases ts1 <;> [ (rw [hO.resolve_all, hO.resolve_all]; rfl); simp [checkMatchTys] at h ]
      | cons t0 rs0 =>
        cases ts1 with
        | nil => simp [checkMatchTys] at h
        | cons t1 rs1 =>
          simp only [checkMatchTys, Bool.and_eq_true] at h
          rw [checkMatchTy_zero] at h; cases h.1
    · intro env envOut ps0 ps1 h
      cases ps0 with
      | nil => cases ps1 <;> [ (rw [hO.resolve_params, hO.resolve_params]; rfl); simp [checkMatchParams] at h ]
      | cons p0 rs0 =>
        cases ps1 with
        | nil => simp [checkMatchParams] at h
        | cons p1 rs1 =>
          cases p0; cases p1; simp only [checkMatchParams] at h
          rw [checkMatchTy_zero] at h; simp at h
  | succ n ih =>
    have ihTy := ih.1
    have ihTys := ih.2.1
    have ihParams := ih.2.2
    have hTySucc : ∀ (env : List (Id × Ty)) (T0 T1 : Ty),
        checkMatchTy { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt (n + 1) env T0 T1 = true →
        erase (O.resolve etys1 T1) = encTy N (erase (O.resolve etys0 T0)) := by
      intro env T0 T1 h
      cases T0 with
      | IntegerType =>
        cases T1 with
        | IntegerType => rw [hO.resolve, hO.resolve]; rfl
        | _ => simp [checkMatchTy] at h
      | BooleanType =>
        cases T1 with
        | BooleanType => rw [hO.resolve, hO.resolve]; rfl
        | _ => simp [checkMatchTy] at h
      | UnitType =>
        cases T1 with
        | UnitType => rw [hO.resolve, hO.resolve]; rfl
        | _ => simp [checkMatchTy] at h
      | CharType =>
        cases T1 with
        | CharType => rw [hO.resolve, hO.resolve]; rfl
        | _ => simp [checkMatchTy] at h
      | RealType =>
        cases T1 with
        | RealType => rw [hO.resolve, hO.resolve]; rfl
        | _ => simp [checkMatchTy] at h
      | StringType =>
        cases T1 with
        | StringType => rw [hO.resolve, hO.resolve]; rfl
        | _ => simp [checkMatchTy] at h
      | RoundingModeType =>
        cases T1 with
        | RoundingModeType => rw [hO.resolve, hO.resolve]; rfl
        | _ => simp [checkMatchTy] at h
      | PropType =>
        cases T1 with
        | PropType => rw [hO.resolve, hO.resolve]; rfl
        | _ => simp [checkMatchTy] at h
      | BVType s0 w0 =>
        cases T1 with
        | BVType s1 w1 =>
          simp only [checkMatchTy, Bool.and_eq_true, beq_iff_eq] at h
          rcases h with ⟨⟨rfl, rfl⟩, _⟩
          rw [hO.resolve, hO.resolve]; rfl
        | _ => simp [checkMatchTy] at h
      | FPType e0 s0 =>
        cases T1 with
        | FPType e1 s1 =>
          simp only [checkMatchTy, Bool.and_eq_true, beq_iff_eq] at h
          rcases h with ⟨⟨rfl, rfl⟩, _⟩
          rw [hO.resolve, hO.resolve]; rfl
        | _ => simp [checkMatchTy] at h
      | TypeParameter a0 =>
        cases T1 with
        | TypeParameter a1 =>
          simp only [checkMatchTy, Bool.and_eq_true, beq_iff_eq] at h
          rcases h with ⟨rfl, _⟩
          exact hE a0
        | _ => simp [checkMatchTy] at h
      | TupleType ts0 =>
        cases T1 with
        | TupleType ts1 =>
          simp only [checkMatchTy] at h
          rw [hO.resolve, hO.resolve]; simp only [erase, encTy]
          exact congrArg Ty.TupleType (ihTys env ts0 ts1 h)
        | _ => simp [checkMatchTy] at h
      | SetType u0 =>
        cases T1 with
        | SetType u1 =>
          simp only [checkMatchTy] at h
          rw [hO.resolve, hO.resolve]; simp only [erase, encTy]
          exact congrArg Ty.SetType (ihTy env u0 u1 h)
        | _ => simp [checkMatchTy] at h
      | BagType u0 =>
        cases T1 with
        | ADTType b ts1 =>
          cases ts1 with
          | nil => simp [checkMatchTy] at h
          | cons u1 rest =>
            cases rest with
            | cons _ _ => simp [checkMatchTy] at h
            | nil =>
              simp only [checkMatchTy, Bool.and_eq_true, beq_iff_eq] at h
              rcases h with ⟨⟨⟨rfl, _⟩, _⟩, hmatch⟩
              have hctxN : ({ hG.ctx with reqK := ck, reqFo := cfo } : MatchCtx).N = N :=
                congrArg MatchCtx.N hG.hctx
              rw [hctxN]
              rw [hO.resolve, hO.resolve]; simp only
              rw [hO.resolve_all]; simp only
              rw [hO.resolve_all]
              simp only [erase, erase_all, encTy]
              congr 2; exact ihTy [] u0 u1 hmatch
        | _ => simp [checkMatchTy] at h
      | MapType k0 v0 =>
        cases T1 with
        | MapType k1 v1 =>
          simp only [checkMatchTy, Bool.and_eq_true] at h
          rw [hO.resolve, hO.resolve]; simp only [erase, encTy]
          exact congrArg₂ Ty.MapType (ihTy env k0 k1 h.1) (ihTy env v0 v1 h.2)
        | _ => simp [checkMatchTy] at h
      | FunctionType ps0 u0 =>
        cases T1 with
        | FunctionType ps1 u1 =>
          simp only [checkMatchTy, Bool.and_eq_true] at h
          rw [hO.resolve, hO.resolve]; simp only [erase, encTy]
          exact congrArg₂ Ty.FunctionType (ihTys env ps0 ps1 h.1) (ihTy env u0 u1 h.2)
        | _ => simp [checkMatchTy] at h
      | ADTType s0 args0 =>
        cases T1 with
        | ADTType s1 args1 =>
          simp only [checkMatchTy, Bool.and_eq_true, beq_iff_eq] at h
          rcases h with ⟨⟨rfl, _⟩, hm⟩
          rw [hO.resolve, hO.resolve]; simp only [erase, encTy]; congr 1
          revert hm
          cases lookup_sort hG.ctx.sorts0 s0 with
          | Ok sd =>
            rcases sd with ⟨id, stps, invOpt, eqOpt⟩
            cases List.lookup s0 hG.ctx.sortKeyFlags with
            | none => simp
            | some kf =>
              cases List.lookup s0 hG.ctx.sortFoFlags with
              | none => simp
              | some ff =>
                simp only [Bool.and_eq_true]
                rintro ⟨⟨⟨⟨_, hargs⟩, _⟩, _⟩, _⟩
                exact ihTys [] args0 args1 hargs
          | Stuck => simp
          | OutOfFuel => simp
        | _ => simp [checkMatchTy] at h
      | RefinementType x0 b0 p0 =>
        obtain ⟨x1, b1, p1, heq, _, hsub, _⟩ := checkMatchTy_Refinement_inv h
        subst heq; rw [hO.resolve, hO.resolve]; simp only [erase]
        exact ihTy env b0 b1 hsub
      | «PiType» ps0 u0 =>
        cases T1 with
        | «PiType» ps1 u1 =>
          simp only [checkMatchTy] at h
          split at h
          · cases hmp : checkMatchParams { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n env ps0 ps1 with
            | none => simp [hmp] at h
            | some env' =>
              simp only [hmp] at h; rw [hO.resolve, hO.resolve]; simp only [erase, encTy]
              exact congrArg₂ Ty.FunctionType (ihParams env env' ps0 ps1 hmp) (ihTy env' u0 u1 h)
          · cases h
        | _ => simp [checkMatchTy] at h
      | «SigmaType» ps0 u0 =>
        cases T1 with
        | «SigmaType» ps1 u1 =>
          simp only [checkMatchTy] at h
          split at h
          · cases hmp : checkMatchParams { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n env ps0 ps1 with
            | none => simp [hmp] at h
            | some env' =>
              simp only [hmp] at h; rw [hO.resolve, hO.resolve]; simp only [erase, encTy]
              rw [encTys_append_types]; congr 1
              exact congrArg₂ append_types (ihParams env env' ps0 ps1 hmp)
                (by simp only [encTys]; exact congrArg (List.cons · []) (ihTy env' u0 u1 h))
          · cases h
        | _ => simp [checkMatchTy] at h
    refine ⟨hTySucc, ?_, ?_⟩
    · intro env ts0 ts1 h
      induction ts0 generalizing ts1 with
      | nil => cases ts1 <;> [ (rw [hO.resolve_all, hO.resolve_all]; rfl); simp [checkMatchTys] at h ]
      | cons t0 rs0 ihList =>
        cases ts1 with
        | nil => simp [checkMatchTys] at h
        | cons t1 rs1 =>
          simp only [checkMatchTys, Bool.and_eq_true] at h
          rw [hO.resolve_all, hO.resolve_all]; simp only [erase_all, encTys]
          congr 1; exact hTySucc env t0 t1 h.1; exact ihList rs1 h.2
    · intro env envOut ps0 ps1 h
      induction ps0 generalizing env ps1 with
      | nil => cases ps1 <;> [ (rw [hO.resolve_params, hO.resolve_params]; rfl); simp [checkMatchParams] at h ]
      | cons p0 rs0 ihList =>
        cases ps1 with
        | nil => simp [checkMatchParams] at h
        | cons p1 rs1 =>
          cases p0 with
          | Param id0 ty0 =>
            cases p1 with
            | Param id1 ty1 =>
              simp only [checkMatchParams] at h
              split at h <;> first
                | simp at h
                | (rename_i hcond
                   simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                   rw [hO.resolve_params, hO.resolve_params]; simp only [erase_params, encTys]
                   exact congrArg₂ List.cons (hTySucc env ty0 ty1 hcond.2)
                     (ihList ((id0, erase ty0) :: env) rs1 h))

lemma erase_resolve_encTy_req_of_checkMatchTy {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    {tparamsOpt : Option (List Id)} {etys0 etys1 : List TypeBinding}
    (hE : EraseTenvRel O N etys0 etys1)
    {n : Nat} {env : List (Id × Ty)} {T0 T1 : Ty} {ck cfo : List Id}
    (h : checkMatchTy { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n env T0 T1 = true) :
    erase (O.resolve etys1 T1) = encTy N (erase (O.resolve etys0 T0)) :=
  (erase_resolve_encTy_req_mutual hO hG hE ck cfo n).1 env T0 T1 h

lemma erase_all_resolve_encTy_req_of_checkMatchTys {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    {tparamsOpt : Option (List Id)} {etys0 etys1 : List TypeBinding}
    (hE : EraseTenvRel O N etys0 etys1)
    {n : Nat} {env : List (Id × Ty)} {ts0 ts1 : List Ty} {ck cfo : List Id}
    (h : checkMatchTys { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n env ts0 ts1 = true) :
    erase_all (O.resolve_all etys1 ts1) = encTys N (erase_all (O.resolve_all etys0 ts0)) :=
  (erase_resolve_encTy_req_mutual hO hG hE ck cfo n).2.1 env ts0 ts1 h

lemma erase_params_resolve_encTy_req_of_checkMatchParams {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    {tparamsOpt : Option (List Id)} {etys0 etys1 : List TypeBinding}
    (hE : EraseTenvRel O N etys0 etys1)
    {n : Nat} {env envOut : List (Id × Ty)} {ps0 ps1 : List Param} {ck cfo : List Id}
    (h : checkMatchParams { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n env ps0 ps1 = some envOut) :
    erase_params (O.resolve_params etys1 ps1) = encTys N (erase_params (O.resolve_params etys0 ps0)) :=
  (erase_resolve_encTy_req_mutual hO hG hE ck cfo n).2.2 env envOut ps0 ps1 h

lemma erase_resolve_encTy_mutual {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    {tparamsOpt : Option (List Id)} {etys0 etys1 : List TypeBinding}
    (hE : EraseTenvRel O N etys0 etys1) :
    ∀ n : Nat,
      (∀ (env : List (Id × Ty)) (T0 T1 : Ty),
        checkMatchTy hG.ctx tparamsOpt n env T0 T1 = true →
        erase (O.resolve etys1 T1) = encTy N (erase (O.resolve etys0 T0))) ∧
      (∀ (env : List (Id × Ty)) (ts0 ts1 : List Ty),
        checkMatchTys hG.ctx tparamsOpt n env ts0 ts1 = true →
        erase_all (O.resolve_all etys1 ts1) = encTys N (erase_all (O.resolve_all etys0 ts0))) ∧
      (∀ (env envOut : List (Id × Ty)) (ps0 ps1 : List Param),
        checkMatchParams hG.ctx tparamsOpt n env ps0 ps1 = some envOut →
        erase_params (O.resolve_params etys1 ps1) = encTys N (erase_params (O.resolve_params etys0 ps0))) :=
  erase_resolve_encTy_req_mutual hO hG hE hG.ctx.reqK hG.ctx.reqFo

lemma erase_resolve_encTy_of_checkMatchTy {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    {tparamsOpt : Option (List Id)} {etys0 etys1 : List TypeBinding}
    (hE : EraseTenvRel O N etys0 etys1)
    {n : Nat} {env : List (Id × Ty)} {T0 T1 : Ty}
    (h : checkMatchTy hG.ctx tparamsOpt n env T0 T1 = true) :
    erase (O.resolve etys1 T1) = encTy N (erase (O.resolve etys0 T0)) :=
  (erase_resolve_encTy_mutual hO hG hE n).1 env T0 T1 h

lemma erase_all_resolve_encTy_of_checkMatchTys {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    {tparamsOpt : Option (List Id)} {etys0 etys1 : List TypeBinding}
    (hE : EraseTenvRel O N etys0 etys1)
    {n : Nat} {env : List (Id × Ty)} {ts0 ts1 : List Ty}
    (h : checkMatchTys hG.ctx tparamsOpt n env ts0 ts1 = true) :
    erase_all (O.resolve_all etys1 ts1) = encTys N (erase_all (O.resolve_all etys0 ts0)) :=
  (erase_resolve_encTy_mutual hO hG hE n).2.1 env ts0 ts1 h

lemma erase_params_resolve_encTy_of_checkMatchParams {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    {tparamsOpt : Option (List Id)} {etys0 etys1 : List TypeBinding}
    (hE : EraseTenvRel O N etys0 etys1)
    {n : Nat} {env envOut : List (Id × Ty)} {ps0 ps1 : List Param}
    (h : checkMatchParams hG.ctx tparamsOpt n env ps0 ps1 = some envOut) :
    erase_params (O.resolve_params etys1 ps1) = encTys N (erase_params (O.resolve_params etys0 ps0)) :=
  (erase_resolve_encTy_mutual hO hG hE n).2.2 env envOut ps0 ps1 h

lemma checkMatchTy_isFnTy_false {ctx : MatchCtx} {tparamsOpt : Option (List Id)} :
    ∀ {n : Nat} {env : List (Id × Ty)} {T0 T1 : Ty},
      firstOrderTy ctx.foSorts T0 = true →
      checkMatchTy ctx tparamsOpt n env T0 T1 = true →
      isFnTy T1 = false
  | 0, _, _, _, _, h => by rw [checkMatchTy_zero] at h; cases h
  | n + 1, env, T0, T1, hfo, h => by
    cases T0 with
    | RefinementType x0 b0 p0 =>
      obtain ⟨x1, b1, p1, heq, _, hsub, _⟩ := checkMatchTy_Refinement_inv h
      subst heq
      simp only [firstOrderTy, noFnSyntaxTy] at hfo
      simpa [isFnTy] using @checkMatchTy_isFnTy_false ctx tparamsOpt n env b0 b1 hfo hsub
    | FunctionType _ _ => simp [firstOrderTy, noFnSyntaxTy] at hfo
    | «PiType» _ _ => simp [firstOrderTy, noFnSyntaxTy] at hfo
    | «SigmaType» _ _ => simp [firstOrderTy, noFnSyntaxTy] at hfo
    | _ =>
      cases T1 with
      | RefinementType _ _ _ => simp [checkMatchTy] at h
      | FunctionType _ _ => simp [checkMatchTy] at h
      | «PiType» _ _ => simp [checkMatchTy] at h
      | «SigmaType» _ _ => simp [checkMatchTy] at h
      | _ => simp [isFnTy]

/-! ### 4. Value and Environment Relation (ValRel / EnvRelFor) -/

lemma lookup_var_sizeOf {vars : List Binding} {x : Id} {v : Value}
    (h : lookup_var vars x = .Ok v) : sizeOf v < sizeOf vars := by
  induction vars with
  | nil => simp [lookup_var] at h
  | cons b bs ih =>
    cases b with
    | Binding y w =>
      simp only [lookup_var] at h
      split at h
      · cases h; simp_wf; omega
      · have ih' := ih h; simp_wf; omega

lemma sizeOf_getElem_lt {α : Type _} [SizeOf α] (xs : List α) {i : Nat} (h : i < xs.length) :
    sizeOf xs[i] < sizeOf xs := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x rs ih =>
    cases i with
    | zero => simp_wf; omega
    | succ j => have := ih (Nat.lt_of_succ_lt_succ h); simp_wf; omega

def mapEntryK : MapEntry → Value | .MapEntry k _ => k
def mapEntryV : MapEntry → Value | .MapEntry _ v => v

lemma mapEntryK_lt (m : MapEntry) : sizeOf (mapEntryK m) < sizeOf m := by
  cases m; simp [mapEntryK]; omega

lemma mapEntryV_lt (m : MapEntry) : sizeOf (mapEntryV m) < sizeOf m := by
  cases m; simp [mapEntryV]

inductive TenvMatchRel (O : Oracle) {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re) :
    Option (List Id) → List Id → List Id → List TypeBinding → List TypeBinding → Prop
  | emptyNone : TenvMatchRel O hG none [] [] [] []
  | emptySome (B rk rfo : List Id) : TenvMatchRel O hG (some B) rk rfo [] []
  | weaken {tparamsOpt rk1 rk2 rfo1 rfo2 etys0 etys1} :
    (∀ a ∈ rk2, a ∈ rk1) →
    (∀ a ∈ rfo2, a ∈ rfo1) →
    TenvMatchRel O hG tparamsOpt rk1 rfo1 etys0 etys1 →
    TenvMatchRel O hG tparamsOpt rk2 rfo2 etys0 etys1
  | bind {tparamsOpt rk rfo etys0 etys1} (B : List Id) (kf ff : List Bool)
      (tps0 tps1 : List Ty) (n : Nat) (ck cfo : List Id) :
    (∀ a ∈ ck, a ∈ rk) →
    (∀ a ∈ cfo, a ∈ rfo) →
    TenvMatchRel O hG tparamsOpt rk rfo etys0 etys1 →
    B.Nodup →
    (∀ a ∈ B, a ∈ hG.allBound) →
    tps0.length = B.length →
    tps1.length = B.length →
    kf.length = B.length →
    ff.length = B.length →
    (∀ p ∈ tps0.zip tps1,
      checkMatchTy { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n [] p.1 p.2 = true) →
    checkFlaggedTps hG.keySorts hG.foSorts hG.backwardSafeFuns [] kf ff tps0 = true →
    flaggedReqOk tparamsOpt rk hG.allBound kf tps0 = true →
    flaggedReqOk tparamsOpt rfo hG.allBound ff tps0 = true →
    TenvMatchRel O hG (some B) (flaggedList kf B) (flaggedList ff B)
      (bind_types B tps0 etys0) (bind_types B tps1 etys1)

lemma resolve_bind_types_step {O : Oracle} (hO : O.Sound) (b : Id) (t : Ty)
    (B : List Id) (tps : List Ty) (etys : List TypeBinding) (a : Id) (hne : a ≠ b) :
    O.resolve (bind_types (b :: B) (t :: tps) etys) (.TypeParameter a) =
      O.resolve (bind_types B tps etys) (.TypeParameter a) := by
  rw [hO.resolve, hO.resolve]
  simp only [bind_types, lookup_type, hne, ↓reduceDIte]

lemma lookup_type_bind_types_eq {O : Oracle} (hO : O.Sound) :
    ∀ (B : List Id) (tps : List Ty) (etys : List TypeBinding) (a : Id),
      tps.length = B.length →
      O.resolve (bind_types B tps etys) (.TypeParameter a) =
        O.resolve (bind_types B (O.resolve_all etys tps) []) (.TypeParameter a) ∧
      (lookup_type (bind_types B tps etys) a = none ↔
        lookup_type (bind_types B (O.resolve_all etys tps) []) a = none)
  | [], [], etys, a, _ => by simp [bind_types]
  | b :: B, t :: tps, etys, a, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    rw [hO.resolve_all]; dsimp only
    by_cases hab : a = b
    · subst hab
      refine ⟨?_, ?_⟩
      · rw [hO.resolve, hO.resolve]
        simp only [bind_types, lookup_type, ↓reduceDIte]
        exact (resolve_nil_aux hO (O.resolve etys t)).symm
      · simp [bind_types, lookup_type]
    · have hne : a ≠ b := hab
      have ih := lookup_type_bind_types_eq hO B tps etys a hlen
      refine ⟨?_, ?_⟩
      · rw [resolve_bind_types_step hO b t B tps etys a hne,
          resolve_bind_types_step hO b (O.resolve etys t) B (O.resolve_all etys tps) [] a hne]
        exact ih.1
      · simp only [bind_types, lookup_type, hne, ↓reduceDIte]
        exact ih.2

lemma erase_resolve_bind_types_pair {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {tparamsOpt : Option (List Id)} {n : Nat} {ck cfo : List Id}
    {etys0 etys1 : List TypeBinding}
    (hE : EraseTenvRel O N etys0 etys1) :
    ∀ (B : List Id) (tps0 tps1 : List Ty),
      tps0.length = B.length →
      tps1.length = B.length →
      (∀ p ∈ tps0.zip tps1,
        checkMatchTy { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n [] p.1 p.2 = true) →
      ∀ a, erase (O.resolve (bind_types B tps1 etys1) (.TypeParameter a)) =
        encTy N (erase (O.resolve (bind_types B tps0 etys0) (.TypeParameter a)))
  | [], [], [], _, _, _, a => by
    simp only [bind_types]
    rw [hO.resolve]
    simp [lookup_type, erase, encTy]
  | b :: B, t0 :: tps0, t1 :: tps1, h0, h1, hchk, a => by
    simp only [List.length_cons, Nat.succ.injEq] at h0 h1
    by_cases hab : a = b
    · subst hab
      rw [hO.resolve, hO.resolve]
      simp only [bind_types, lookup_type, ↓reduceDIte]
      have hm : checkMatchTy { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n [] t0 t1 = true :=
        hchk (t0, t1) (by simp)
      exact erase_resolve_encTy_req_of_checkMatchTy hO hG hE hm
    · have hne : a ≠ b := hab
      rw [resolve_bind_types_step hO b t1 B tps1 etys1 a hne,
        resolve_bind_types_step hO b t0 B tps0 etys0 a hne]
      exact erase_resolve_bind_types_pair hO hE B tps0 tps1 h0 h1
        (fun p hp => hchk p (by simp [hp])) a

lemma tenvMatchRel_to_eraseTenvRel {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re} :
    ∀ {tparamsOpt : Option (List Id)} {rk rfo : List Id} {etys0 etys1 : List TypeBinding},
      TenvMatchRel O hG tparamsOpt rk rfo etys0 etys1 →
      EraseTenvRel O N etys0 etys1
  | _, _, _, _, _, .emptyNone => eraseTenvRel_nil hO N
  | _, _, _, _, _, .emptySome _ _ _ => eraseTenvRel_nil hO N
  | _, _, _, _, _, .weaken _ _ h => tenvMatchRel_to_eraseTenvRel hO h
  | _, _, _, _, _, .bind B _ _ tps0 tps1 _ _ _ _ _ h _ _ h0 h1 _ _ hchk _ _ _ =>
    erase_resolve_bind_types_pair hO (tenvMatchRel_to_eraseTenvRel hO h) B tps0 tps1 h0 h1 hchk

lemma tenvBound_empty {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    (tparamsOpt : Option (List Id)) (rk rfo : List Id) (_htp : tparamsOpt = none → True) :
    (tparamsOpt = none → ([] : List TypeBinding) = []) →
      TenvBound O hG tparamsOpt rk rfo [] := by
  intro htp'
  refine ⟨htp', fun a _ => ?_, fun a _ => ?_, fun a _ => rfl⟩
  · rw [resolve_nil_aux hO]
    simp [erase, noBagKeyTy]
  · rw [resolve_nil_aux hO]
    exact ⟨by simp [firstOrderTy, noFnSyntaxTy], by simp [tyBackwardSafe]⟩

private lemma tenvBound_bind_req {O : Oracle} (hO : O.Sound) {N : BagNames} {inv bi eq b1 b2 : Id}
    {R0 Re : InputRead} {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {tparamsOpt : Option (List Id)} {rk rfo ck cfo : List Id} {etys0 : List TypeBinding}
    (hTB : TenvBound O hG tparamsOpt rk rfo etys0)
    {n : Nat} {env : List (Id × Ty)} {B : List Id} {kf ff : List Bool} {tps0 tps1 : List Ty}
    (hnd : B.Nodup) (hBall : ∀ a ∈ B, a ∈ hG.allBound)
    (hlt : tps0.length = B.length) (hlk : tps0.length = kf.length) (hlf : tps0.length = ff.length)
    (htps : ∀ p ∈ tps0.zip tps1,
      checkMatchTy { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n [] p.1 p.2 = true)
    (htpsLen : tps0.length = tps1.length)
    (hflag : checkFlaggedTps hG.keySorts hG.foSorts hG.backwardSafeFuns [] kf ff tps0 = true)
    (hreqK : flaggedReqOk tparamsOpt rk hG.allBound kf tps0 = true)
    (hreqF : flaggedReqOk tparamsOpt rfo hG.allBound ff tps0 = true) :
    TenvBound O hG (some B) (flaggedList kf B) (flaggedList ff B)
      (bind_types B (O.resolve_all etys0 tps0) []) := by
  have hmemTps : ∀ l1 l2 : List Ty, l1.length = l2.length → ∀ t ∈ l1, ∃ u, (t, u) ∈ l1.zip l2 := by
    intro l1; induction l1 with
    | nil => intro _ _ t ht; cases ht
    | cons a as iha =>
      intro l2 hlen t ht; cases l2 with
      | nil => cases hlen
      | cons b bs =>
        rcases List.mem_cons.1 ht with rfl | ht'
        · exact ⟨b, List.mem_cons_self⟩
        · obtain ⟨u, hu⟩ := iha bs (Nat.succ.inj hlen) t ht'
          exact ⟨u, List.mem_cons_of_mem _ hu⟩
  have hzip_mem : ∀ {α β : Type} (xs : List α) (ys : List β) (x : α) (y : β),
      (x, y) ∈ xs.zip ys → x ∈ xs ∧ y ∈ ys := by
    intro α β xs; induction xs with
    | nil => intro ys x y h; cases ys <;> simp at h
    | cons a as ih =>
      intro ys x y h; cases ys with
      | nil => simp at h
      | cons b bs =>
        rcases List.mem_cons.1 h with hEq | hrest
        · cases hEq; exact ⟨List.mem_cons_self, List.mem_cons_self⟩
        · obtain ⟨hx, hy⟩ := ih bs x y hrest
          exact ⟨List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy⟩
  simp only [checkFlaggedTps, Bool.and_eq_true, flaggedReqOk] at hflag hreqK hreqF
  refine ⟨(fun h => absurd h (by simp)), ?_, ?_, ?_⟩
  · intro a ha
    have hlenR : B.length = (O.resolve_all etys0 tps0).length := by
      rw [resolve_all_length hO]; exact hlt.symm
    obtain ⟨rt, hrt_zip, hres⟩ := resolve_bind_types_mem hO hnd hlenR (hlt.symm.trans hlk) a ha
    rw [hres]; clear ha hres
    obtain ⟨t, ht_zip, rfl⟩ := mem_zip_resolve_all hO etys0 kf tps0 rt hrt_zip
    have ht_mem : t ∈ tps0 := (hzip_mem _ _ _ _ ht_zip).2
    obtain ⟨u, hu_zip⟩ := hmemTps tps0 tps1 htpsLen t ht_mem
    have hchk := htps (t, u) hu_zip
    have hfb : freeTpsBound tparamsOpt hG.allBound t = true := by
      have := freeTpsBound_of_checkMatchTy n [] t u hchk; simpa [hG.hctx] using this
    have hnk := all_mem_true hflag.1.2 (true, t) ht_zip
    have hta := all_mem_true hreqK (true, t) ht_zip
    dsimp only [Bool.not_true, Bool.false_or] at hnk hta
    exact noBagKeyTy_resolve hO hG hTB t hnk hta hfb
  · intro a ha
    have hlenR : B.length = (O.resolve_all etys0 tps0).length := by
      rw [resolve_all_length hO]; exact hlt.symm
    obtain ⟨rt, hrt_zip, hres⟩ := resolve_bind_types_mem hO hnd hlenR (hlt.symm.trans hlf) a ha
    rw [hres]; clear ha hres
    obtain ⟨t, ht_zip, rfl⟩ := mem_zip_resolve_all hO etys0 ff tps0 rt hrt_zip
    have ht_mem : t ∈ tps0 := (hzip_mem _ _ _ _ ht_zip).2
    obtain ⟨u, hu_zip⟩ := hmemTps tps0 tps1 htpsLen t ht_mem
    have hchk := htps (t, u) hu_zip
    have hfb : freeTpsBound tparamsOpt hG.allBound t = true := by
      have := freeTpsBound_of_checkMatchTy n [] t u hchk; simpa [hG.hctx] using this
    have hfo_bwd := all_mem_true hflag.2 (true, t) ht_zip
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hfo_bwd
    have hta := all_mem_true hreqF (true, t) ht_zip
    dsimp only [Bool.not_true, Bool.false_or] at hta
    have hbwd_nil : tyBackwardSafe hG.backwardSafeFuns (tySize t + 20) [] t = true := by
      have ht := tyBackwardSafe_shrink_of_checkMatch n (tySize t + 20) [] [] t u hchk
        (by simpa [hG.hctx] using hfo_bwd.2)
      simpa [hG.hctx] using ht
    refine ⟨firstOrderTy_resolve hO hG hTB t hfo_bwd.1 hta hfb, ?_⟩
    exact tyBackwardSafe_resolve_fo hO hG hTB t (tySize t + 20) [] []
      (fun _ hx => hx) hfo_bwd.1 hta hfb hbwd_nil
  · intro a ha
    exact lookup_type_bind_types_none (fun hmem => ha (hBall a hmem))

lemma tenvMatchRel_to_tenvBound {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re} :
    ∀ {tparamsOpt : Option (List Id)} {rk rfo : List Id} {etys0 etys1 : List TypeBinding},
      TenvMatchRel O hG tparamsOpt rk rfo etys0 etys1 →
      TenvBound O hG tparamsOpt rk rfo etys0
  | _, _, _, _, _, .emptyNone => tenvBound_empty hO none [] [] (fun _ => trivial) (fun _ => rfl)
  | _, _, _, _, _, .emptySome B rk rfo =>
    tenvBound_empty hO (some B) rk rfo (fun _ => trivial) (fun h => by cases h)
  | _, _, _, _, _, .weaken hsubK hsubF h =>
    tenvBound_weaken hsubK hsubF (tenvMatchRel_to_tenvBound hO h)
  | _, _, _, _, _, .bind B kf ff tps0 tps1 n ck cfo _ _ h hnd hB h0 h1 hkf hff hchk hfl hreqK hreqF => by
    have hTB0 := tenvMatchRel_to_tenvBound hO h
    have hTB' := tenvBound_bind_req hO hTB0 (env := []) (B := B) (kf := kf) (ff := ff)
      (tps0 := tps0) (tps1 := tps1) (ck := ck) (cfo := cfo)
      hnd hB h0 (by omega) (by omega) hchk (by omega) hfl hreqK hreqF
    refine ⟨(fun hc => by cases hc), (fun a ha => ?_), (fun a ha => ?_), (fun a ha => ?_)⟩
    · rw [(lookup_type_bind_types_eq hO B tps0 _ a h0).1]
      exact hTB'.2.1 a ha
    · rw [(lookup_type_bind_types_eq hO B tps0 _ a h0).1]
      exact hTB'.2.2.1 a ha
    · rw [(lookup_type_bind_types_eq hO B tps0 _ a h0).2]
      exact hTB'.2.2.2 a ha

lemma mem_flaggedList_sub : ∀ {fl : List Bool} {B : List Id} {a : Id},
    a ∈ flaggedList fl B → a ∈ B
  | [], _, _, h => by simp [flaggedList] at h
  | _ :: _, [], _, h => by simp [flaggedList] at h
  | true :: fl, b :: B, a, h => by
    simp only [flaggedList, List.zip_cons_cons, List.filterMap_cons, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · exact List.mem_cons_of_mem b (mem_flaggedList_sub h)
  | false :: fl, b :: B, a, h => by
    simp only [flaggedList, List.zip_cons_cons, List.filterMap_cons] at h
    exact List.mem_cons_of_mem b (mem_flaggedList_sub h)

lemma checkFlaggedTps_tail {keySorts : List (Id × List Id)} {foSorts safeFuns : List Id}
    {env : List (Id × Ty)} {bk bf : Bool} {kf ff : List Bool} {t : Ty} {ts : List Ty}
    (h : checkFlaggedTps keySorts foSorts safeFuns env (bk :: kf) (bf :: ff) (t :: ts) = true) :
    checkFlaggedTps keySorts foSorts safeFuns env kf ff ts = true := by
  simp only [checkFlaggedTps, List.length_cons, Nat.succ.injEq, List.zip_cons_cons, List.all_cons,
    Bool.and_eq_true, beq_iff_eq] at h ⊢
  exact ⟨⟨⟨h.1.1.1, h.1.1.2⟩, h.1.2.2⟩, h.2.2⟩

lemma bind_types_sizeOf_gt : ∀ (B : List Id) (tps : List Ty) (etys : List TypeBinding) (a x u : Id) (t : Ty)
    (uenv : List TypeBinding),
    lookup_type (bind_types B tps etys) a = some (.TypeBinding x t uenv) →
    sizeOf uenv < sizeOf (bind_types B tps etys)
  | [], _, _, _, _, _, _, _, h => by simp [bind_types, lookup_type] at h
  | B, [], _, _, _, _, _, _, h => by cases B <;> simp [bind_types, lookup_type] at h
  | b :: B, s :: tps, etys, a, x, u, t, uenv, h => by
    simp only [bind_types, lookup_type] at h
    split at h
    · cases h
      simp only [bind_types]
      have hpos : 0 < sizeOf (TypeBinding.TypeBinding b s etys) := by
        simp only [TypeBinding.TypeBinding.sizeOf_spec]; omega
      have hgt : sizeOf etys < sizeOf (TypeBinding.TypeBinding b s etys) := by
        simp only [TypeBinding.TypeBinding.sizeOf_spec]; omega
      have : sizeOf (TypeBinding.TypeBinding b s etys :: bind_types B tps etys) =
          1 + sizeOf (TypeBinding.TypeBinding b s etys) + sizeOf (bind_types B tps etys) := by
        rfl
      omega
    · have ih := bind_types_sizeOf_gt B tps etys a x u t uenv h
      simp only [bind_types]
      have : sizeOf (TypeBinding.TypeBinding b s etys :: bind_types B tps etys) =
          1 + sizeOf (TypeBinding.TypeBinding b s etys) + sizeOf (bind_types B tps etys) := by
        rfl
      omega

lemma lookup_type_bind_types_props {O : Oracle} {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {tparamsOpt : Option (List Id)} {rk rfo : List Id} {etys0 etys1 : List TypeBinding}
    {n : Nat} {ck cfo : List Id}
    (hTM : TenvMatchRel O hG tparamsOpt rk rfo etys0 etys1) :
    ∀ (B : List Id) (kf ff : List Bool) (tps0 tps1 : List Ty),
      B.Nodup →
      tps0.length = B.length →
      tps1.length = B.length →
      kf.length = B.length →
      ff.length = B.length →
      (∀ p ∈ tps0.zip tps1,
        checkMatchTy { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n [] p.1 p.2 = true) →
      checkFlaggedTps hG.keySorts hG.foSorts hG.backwardSafeFuns [] kf ff tps0 = true →
      ∀ (a : Id),
        (lookup_type (bind_types B tps0 etys0) a = none ↔
          lookup_type (bind_types B tps1 etys1) a = none) ∧
        (∀ x0 u0 uenv0 x1 u1 uenv1,
          lookup_type (bind_types B tps0 etys0) a = some (.TypeBinding x0 u0 uenv0) →
          lookup_type (bind_types B tps1 etys1) a = some (.TypeBinding x1 u1 uenv1) →
          x0 = a ∧ x1 = a ∧
          sizeOf uenv0 < sizeOf (bind_types B tps0 etys0) ∧
          TenvMatchRel O hG tparamsOpt rk rfo uenv0 uenv1 ∧
          checkMatchTy { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n [] u0 u1 = true ∧
          (a ∈ flaggedList ff B → firstOrderTy hG.foSorts u0 = true ∧
            tyBackwardSafe hG.backwardSafeFuns (tySize u0 + 20) [] u0 = true) ∧
          (a ∈ flaggedList kf B → noBagKeyTy (lookupSortKey hG.keySorts) (erase u0) = true))
  | [], [], [], [], [], _, _, _, _, _, _, _, a => by
    simp [bind_types, lookup_type]
  | b :: B, bk :: kf, bf :: ff, t0 :: tps0, t1 :: tps1, hnd, h0, h1, hkf, hff, hchk, hfl, a => by
    simp only [List.length_cons, Nat.succ.injEq] at h0 h1 hkf hff
    rw [List.nodup_cons] at hnd
    by_cases hab : a = b
    · subst hab
      refine ⟨by simp [bind_types, lookup_type], fun x0 u0 uenv0 x1 u1 uenv1 hl0 hl1 => ?_⟩
      simp only [bind_types, lookup_type, ↓reduceDIte, Option.some.injEq, TypeBinding.TypeBinding.injEq] at hl0 hl1
      rcases hl0 with ⟨rfl, rfl, rfl⟩
      rcases hl1 with ⟨rfl, rfl, rfl⟩
      have hsz : sizeOf etys0 < sizeOf (bind_types (a :: B) (t0 :: tps0) etys0) := by
        apply bind_types_sizeOf_gt (a :: B) (t0 :: tps0) etys0 a a a t0 etys0
        simp [bind_types, lookup_type]
      have hm : checkMatchTy { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n [] t0 t1 = true :=
        hchk (t0, t1) (by simp)
      refine ⟨rfl, rfl, hsz, hTM, hm, fun hmf => ?_, fun hmk => ?_⟩
      · cases bf
        · simp only [flaggedList, List.zip_cons_cons, List.filterMap_cons] at hmf
          exact False.elim (hnd.1 (mem_flaggedList_sub hmf))
        · simp only [checkFlaggedTps, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
            Bool.not_true, Bool.false_or] at hfl
          exact hfl.2.1
      · cases bk
        · simp only [flaggedList, List.zip_cons_cons, List.filterMap_cons] at hmk
          exact False.elim (hnd.1 (mem_flaggedList_sub hmk))
        · simp only [checkFlaggedTps, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
            Bool.not_true, Bool.false_or] at hfl
          exact hfl.1.2.1
    · have hne : a ≠ b := hab
      have ih := lookup_type_bind_types_props (ck := ck) (cfo := cfo) hTM B kf ff tps0 tps1
        hnd.2 h0 h1 hkf hff (fun p hp => hchk p (by simp [hp])) (checkFlaggedTps_tail hfl) a
      refine ⟨?_, fun x0 u0 uenv0 x1 u1 uenv1 hl0 hl1 => ?_⟩
      · simp only [bind_types, lookup_type, hne, ↓reduceDIte]
        exact ih.1
      · simp only [bind_types, lookup_type, hne, ↓reduceDIte] at hl0 hl1
        obtain ⟨hx0, hx1, hsz, htm', hm, hfo, hk⟩ := ih.2 x0 u0 uenv0 x1 u1 uenv1 hl0 hl1
        have hsz' : sizeOf uenv0 < sizeOf (bind_types (b :: B) (t0 :: tps0) etys0) := by
          have : sizeOf (bind_types B tps0 etys0) <
              sizeOf (bind_types (b :: B) (t0 :: tps0) etys0) := by
            simp only [bind_types]
            have : sizeOf (TypeBinding.TypeBinding b t0 etys0 :: bind_types B tps0 etys0) =
                1 + sizeOf (TypeBinding.TypeBinding b t0 etys0) + sizeOf (bind_types B tps0 etys0) := rfl
            omega
          exact Nat.lt_trans hsz this
        refine ⟨hx0, hx1, hsz', htm', hm, fun hmf => hfo ?_, fun hmk => hk ?_⟩
        · cases bf
          · simp only [flaggedList, List.zip_cons_cons, List.filterMap_cons] at hmf; exact hmf
          · simp only [flaggedList, List.zip_cons_cons, List.filterMap_cons, List.mem_cons] at hmf
            rcases hmf with rfl | hmf'
            · exact False.elim (hne rfl)
            · exact hmf'
        · cases bk
          · simp only [flaggedList, List.zip_cons_cons, List.filterMap_cons] at hmk; exact hmk
          · simp only [flaggedList, List.zip_cons_cons, List.filterMap_cons, List.mem_cons] at hmk
            rcases hmk with rfl | hmk'
            · exact False.elim (hne rfl)
            · exact hmk'

lemma tenvMatchRel_lookup {O : Oracle} {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re} :
    ∀ {tparamsOpt : Option (List Id)} {rk rfo : List Id} {etys0 etys1 : List TypeBinding},
      TenvMatchRel O hG tparamsOpt rk rfo etys0 etys1 →
      ∀ (a : Id),
        (lookup_type etys0 a = none ↔ lookup_type etys1 a = none) ∧
        (∀ x0 u0 uenv0 x1 u1 uenv1,
          lookup_type etys0 a = some (.TypeBinding x0 u0 uenv0) →
          lookup_type etys1 a = some (.TypeBinding x1 u1 uenv1) →
          x0 = a ∧ x1 = a ∧
          sizeOf uenv0 < sizeOf etys0 ∧
          ∃ tparamsOpt' rk' rfo' ck' cfo' n',
            (∀ z ∈ ck', z ∈ rk') ∧
            (∀ z ∈ cfo', z ∈ rfo') ∧
            TenvMatchRel O hG tparamsOpt' rk' rfo' uenv0 uenv1 ∧
            checkMatchTy { hG.ctx with reqK := ck', reqFo := cfo' } tparamsOpt' n' [] u0 u1 = true ∧
            (a ∈ rfo → firstOrderTy hG.foSorts u0 = true ∧
              tyBackwardSafe hG.backwardSafeFuns (tySize u0 + 20) [] u0 = true) ∧
            (a ∈ rk → noBagKeyTy (lookupSortKey hG.keySorts) (erase u0) = true))
  | _, _, _, _, _, .emptyNone, _ => ⟨Iff.rfl, fun _ _ _ _ _ _ h => by simp [lookup_type] at h⟩
  | _, _, _, _, _, .emptySome _ _ _, _ => ⟨Iff.rfl, fun _ _ _ _ _ _ h => by simp [lookup_type] at h⟩
  | _, _, _, _, _, .weaken hsubK hsubF h, a => by
    obtain ⟨hnone, hsome⟩ := tenvMatchRel_lookup h a
    refine ⟨hnone, fun x0 u0 uenv0 x1 u1 uenv1 hl0 hl1 => ?_⟩
    obtain ⟨hx0, hx1, hsz, tp', rk', rfo', ck', cfo', n', hck, hcfo, htm', hchk', hfo, hk⟩ :=
      hsome x0 u0 uenv0 x1 u1 uenv1 hl0 hl1
    exact ⟨hx0, hx1, hsz, tp', rk', rfo', ck', cfo', n', hck, hcfo, htm', hchk',
      fun ha => hfo (hsubF a ha), fun ha => hk (hsubK a ha)⟩
  | _, _, _, _, _, .bind B kf ff tps0 tps1 n ck cfo hck hcfo h hnd _ h0 h1 hkf hff hchk hfl _ _, a => by
    obtain ⟨hnone, hsome⟩ := lookup_type_bind_types_props (O := O) (ck := ck) (cfo := cfo)
      h B kf ff tps0 tps1 hnd h0 h1 hkf hff hchk hfl a
    refine ⟨hnone, fun x0 u0 uenv0 x1 u1 uenv1 hl0 hl1 => ?_⟩
    obtain ⟨hx0, hx1, hsz, htm', hm', hfo, hk⟩ := hsome x0 u0 uenv0 x1 u1 uenv1 hl0 hl1
    exact ⟨hx0, hx1, hsz, _, _, _, ck, cfo, n, hck, hcfo, htm', hm', hfo, hk⟩

def ValRel (O : Oracle) {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re) : Ty → Value → Value → Prop
  | .IntegerType, .IntV i0, .IntV i1 => i0 = i1
  | .BooleanType, .BoolV b0, .BoolV b1 => b0 = b1
  | .UnitType, .UnitV, .UnitV => True
  | .CharType, .CharV c0, .CharV c1 => c0 = c1 ∧ 0 ≤ c0 ∧ c0 < 65536
  | .RealType, .RealV n0 d0, .RealV n1 d1 => n0 = n1 ∧ d0 = d1 ∧ 0 < d0 ∧ gcd (Semantics.abs n0) d0 = 1
  | .StringType, .StringV cs0, .StringV cs1 => cs0 = cs1 ∧ valid_chars cs0 = true
  | .BVType s0 w0, .BVV s1 w1 x1, .BVV s2 w2 x2 =>
    s1 = s0 ∧ w1 = w0 ∧ s2 = s0 ∧ w2 = w0 ∧ x1 = x2 ∧ 0 < w0 ∧ 0 ≤ x1 ∧ x1 < pow2 w0
  | .FPType e0 s0, .FPV e1 s1 x1, .FPV e2 s2 x2 =>
    e1 = e0 ∧ s1 = s0 ∧ e2 = e0 ∧ s2 = s0 ∧ x1 = x2 ∧
    0 ≤ e0 + s0 ∧ 0 ≤ x1 ∧ x1 < pow2 (e0 + s0) ∧ x1 = fp_canonical e0 s0 x1
  | .RoundingModeType, .RoundingModeV m0, .RoundingModeV m1 => m0 = m1
  | .TypeParameter _, .IntV i0, .IntV i1 => i0 = i1
  | .BagType u0, .BagV t0 xs0, v1 =>
    noBagKeyTy (lookupSortKey hG.keySorts) u0 = true ∧
    erase t0 = u0 ∧
    Canon valEq (KeyVal R0.ctors R0.sorts u0) xs0 ∧
    ∃ ys0, Canon valEq (KeyVal Re.ctors Re.sorts u0) ys0 ∧
      Enc O Re.program N (KeyVal Re.ctors Re.sorts u0) valEq ys0 v1 ∧
      (∀ w, KeyVal R0.ctors R0.sorts u0 w → mult valEq xs0 w = mult valEq ys0 w)
  | .TupleType ts0, .TupleV vs0, .TupleV vs1 =>
    ts0.length = vs0.length ∧ vs0.length = vs1.length ∧
    ∀ (i : Nat) (h0 : i < vs0.length) (h1 : i < vs1.length) (ht : i < ts0.length),
      ValRel O hG ts0[i] vs0[i] vs1[i]
  | .SetType u0, .SetV b0 xs0, .SetV b1 xs1 =>
    erase b0 = u0 ∧ erase b1 = encTy N u0 ∧
    xs0.length = xs1.length ∧
    ∀ (i : Nat) (h0 : i < xs0.length) (h1 : i < xs1.length),
      ValRel O hG u0 xs0[i] xs1[i]
  | .MapType k0 v0, .MapV kt0 vt0 es0 d0, .MapV kt1 vt1 es1 d1 =>
    erase kt0 = k0 ∧ erase vt0 = v0 ∧
    erase kt1 = encTy N k0 ∧ erase vt1 = encTy N v0 ∧
    ValRel O hG v0 d0 d1 ∧
    es0.length = es1.length ∧
    ∀ (i : Nat) (h0 : i < es0.length) (h1 : i < es1.length),
      ValRel O hG k0 (mapEntryK es0[i]) (mapEntryK es1[i]) ∧
      ValRel O hG v0 (mapEntryV es0[i]) (mapEntryV es1[i])
  | .ADTType s args0, .ADTV c0 vtps0 vs0, .ADTV c1 vtps1 vs1 =>
    c0 = c1 ∧
    vtps0 = args0 ∧
    vtps1 = encTys N args0 ∧
    ∃ stps si0 se0 fs0,
      lookup_sort R0.sorts s = .Ok (.Sort s stps si0 se0) ∧
      lookup_ctor R0.ctors c0 = .Ok (.Constructor c0 s fs0) ∧
      stps.length = args0.length ∧
      vs0.length = fs0.length ∧
      vs1.length = fs0.length ∧
      ∀ (i : Nat) (h0 : i < vs0.length) (h1 : i < vs1.length) (hf : i < fs0.length),
        let F := match fs0[i] with | .Param _ T => T
        ValRel O hG (erase (O.resolve (bind_types stps args0 []) F)) vs0[i] vs1[i]
  | .FunctionType ts0 u0, .ClosureV ps0 b0 cenv0, .ClosureV ps1 b1 cenv1 =>
    ps0.length = ps1.length ∧
    (param_ids ps0).Nodup ∧
    erase_params (O.resolve_params (env_types cenv0) ps0) = ts0 ∧
    erase_params (O.resolve_params (env_types cenv1) ps1) = encTys N ts0 ∧
    ∃ tparamsOpt, ∃ rk, ∃ rfo, ∃ (n : Nat) (env env' : List (Id × Ty)),
      EraseTenvRel O N (env_types cenv0) (env_types cenv1) ∧
      TenvBound O hG tparamsOpt rk rfo (env_types cenv0) ∧
      TenvMatchRel O hG tparamsOpt rk rfo (env_types cenv0) (env_types cenv1) ∧
      checkMatchParams hG.ctx tparamsOpt n env ps0 ps1 = some env' ∧
      (match checkMatchExprWith hG.ctx tparamsOpt n env' b0 b1 false with
       | .ok U => erase (O.resolve (env_types cenv0) U) = u0
       | .any => True
       | .err => False) ∧
      (hG.noExt0 = true ∨ (checkParamsBackwardSafe hG.backwardSafeFuns n env ps0 = true ∧
        exprBackwardSafe hG.backwardSafeFuns env' b0 = true)) ∧
      (∀ x T0, List.lookup x env = some T0 →
        (occurs_free x (.Lambda ps0 b0) = true → ∃ v0', lookup_var (env_vars cenv0) x = .Ok v0' ∧
          (occurs_free x (.Lambda ps1 b1) = true → ∃ v1', lookup_var (env_vars cenv1) x = .Ok v1' ∧
            (lookup_var (env_vars cenv0) x = .Ok v0' →
              ValRel O hG (erase (O.resolve (env_types cenv0) T0)) v0' v1'))) ∧
        (occurs_free x (.Lambda ps1 b1) = true → ∃ v1', lookup_var (env_vars cenv1) x = .Ok v1' ∧
          (occurs_free x (.Lambda ps0 b0) = true → ∃ v0', lookup_var (env_vars cenv0) x = .Ok v0' ∧
            (lookup_var (env_vars cenv0) x = .Ok v0' →
              ValRel O hG (erase (O.resolve (env_types cenv0) T0)) v0' v1'))))
  | .PropType, .BoolV b0, .BoolV b1 => b0 = b1
  | .PropType, .PropV t0 penv0, .PropV t1 penv1 =>
    ∃ tparamsOpt, ∃ rk, ∃ rfo, ∃ (n : Nat) (env : List (Id × Ty)),
      EraseTenvRel O N (env_types penv0) (env_types penv1) ∧
      TenvBound O hG tparamsOpt rk rfo (env_types penv0) ∧
      TenvMatchRel O hG tparamsOpt rk rfo (env_types penv0) (env_types penv1) ∧
      propResOk (checkMatchExprWith hG.ctx tparamsOpt n env t0 t1 true) = true ∧
      (∀ x T0, List.lookup x env = some T0 →
        (occurs_free x t0 = true → ∃ v0', lookup_var (env_vars penv0) x = .Ok v0' ∧
          (occurs_free x t1 = true → ∃ v1', lookup_var (env_vars penv1) x = .Ok v1' ∧
            (lookup_var (env_vars penv0) x = .Ok v0' →
              ValRel O hG (erase (O.resolve (env_types penv0) T0)) v0' v1'))) ∧
        (occurs_free x t1 = true → ∃ v1', lookup_var (env_vars penv1) x = .Ok v1' ∧
          (occurs_free x t0 = true → ∃ v0', lookup_var (env_vars penv0) x = .Ok v0' ∧
            (lookup_var (env_vars penv0) x = .Ok v0' →
              ValRel O hG (erase (O.resolve (env_types penv0) T0)) v0' v1'))))
  | _, _, _ => False
termination_by _ v0 _ => sizeOf v0
decreasing_by
  all_goals simp_wf
  · exact Nat.lt_trans (sizeOf_getElem_lt vs0 h0) (by omega)
  · exact Nat.lt_trans (sizeOf_getElem_lt xs0 h0) (by omega)
  · exact Nat.lt_trans (mapEntryK_lt es0[i]) (Nat.lt_trans (sizeOf_getElem_lt es0 h0) (by omega))
  · exact Nat.lt_trans (mapEntryV_lt es0[i]) (Nat.lt_trans (sizeOf_getElem_lt es0 h0) (by omega))
  · exact Nat.lt_trans (sizeOf_getElem_lt vs0 h0) (by omega)
  · have hsz := lookup_var_sizeOf ‹lookup_var (env_vars cenv0) _ = .Ok _›
    cases cenv0; simp only [env_vars] at hsz; simp_wf; omega
  · have hsz := lookup_var_sizeOf ‹lookup_var (env_vars cenv0) _ = .Ok _›
    cases cenv0; simp only [env_vars] at hsz; simp_wf; omega
  · have hsz := lookup_var_sizeOf ‹lookup_var (env_vars penv0) _ = .Ok _›
    cases penv0; simp only [env_vars] at hsz; simp_wf; omega
  · have hsz := lookup_var_sizeOf ‹lookup_var (env_vars penv0) _ = .Ok _›
    cases penv0; simp only [env_vars] at hsz; simp_wf; omega

/-! ### 5. KeyVal & ValRel Bridge -/

lemma keySorts_mem_of_lookup {sorts : List (Id × List Id)} {s : Id} {stps : List Id}
    (hs : lookupSortKey sorts s = some stps) : (s, stps) ∈ sorts := by
  induction sorts with
  | nil => simp [lookupSortKey] at hs
  | cons p ps ih =>
    rcases p with ⟨s', tps'⟩
    simp only [lookupSortKey, List.lookup] at hs
    by_cases heq : s == s'
    · simp only [heq, Option.some.injEq] at hs
      have hs' := beq_iff_eq.1 heq
      subst hs' hs
      exact List.mem_cons_self
    · simp only [heq] at hs
      exact List.mem_cons_of_mem _ (ih hs)

lemma allEq_paramEqG_eq {n : Nat} : ∀ {ps0 ps1 : List Param},
    allEq (paramEqG n) ps0 ps1 = true → ps0 = ps1
  | [], [], _ => rfl
  | [], _ :: _, h => by rw [allEq.eq_def] at h; cases h
  | _ :: _, [], h => by rw [allEq.eq_def] at h; cases h
  | p0 :: ps0, p1 :: ps1, h => by
    rw [allEq.eq_def] at h
    simp only [Bool.and_eq_true] at h
    rw [paramEqG_eq h.1, allEq_paramEqG_eq h.2]

lemma keySorts_sort_info {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    {s : Id} {stps : List Id}
    (hs : lookupSortKey hG.keySorts s = some stps) :
    stps.Nodup ∧
    lookup_sort R0.sorts s = .Ok (.Sort s stps none none) ∧
    lookup_sort Re.sorts s = .Ok (.Sort s stps none none) ∧
    ∀ c fs0, lookup_ctor R0.ctors c = .Ok (.Constructor c s fs0) →
      lookup_ctor Re.ctors c = .Ok (.Constructor c s fs0) ∧
      ∀ fn F, Param.Param fn F ∈ fs0 →
        noBagKeyTy (lookupSortKey hG.keySorts) F = true ∧ boundTps stps F = true := by
  have hk := hG.hkey
  simp only [keySortsCheck, List.all_eq_true] at hk
  have hm := hk (s, stps) (keySorts_mem_of_lookup hs)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  rcases hm with ⟨⟨⟨⟨_, hnodup⟩, hsorts⟩, hcs0⟩, _⟩
  have ⟨hs0, hs1⟩ : lookup_sort R0.sorts s = .Ok (.Sort s stps none none) ∧
      lookup_sort Re.sorts s = .Ok (.Sort s stps none none) := by
    cases h0 : lookup_sort R0.sorts s with
    | Ok sd0 =>
      rcases sd0 with ⟨s0, tps0, inv0, eq0⟩
      cases h1 : lookup_sort Re.sorts s with
      | Ok sd1 =>
        rcases sd1 with ⟨s1, tps1, inv1, eq1⟩
        cases inv0 <;> cases eq0 <;> cases inv1 <;> cases eq1 <;>
          first
          | (simp only [h0, h1] at hsorts; cases hsorts)
          | (simp only [h0, h1, Bool.and_eq_true, beq_iff_eq] at hsorts
             rcases hsorts with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
             exact ⟨rfl, rfl⟩)
      | Stuck => simp only [h0, h1] at hsorts; cases hsorts
      | OutOfFuel => simp only [h0, h1] at hsorts; cases hsorts
    | Stuck => simp only [h0] at hsorts; cases hsorts
    | OutOfFuel => simp only [h0] at hsorts; cases hsorts
  refine ⟨hnodup, hs0, hs1, ?_⟩
  intro c fs0 hc0
  have hmem : Constructor.Constructor c s fs0 ∈ R0.ctors := by
    have hgen : ∀ cs : List Constructor, lookup_ctor cs c = .Ok (.Constructor c s fs0) →
        Constructor.Constructor c s fs0 ∈ cs := by
      intro cs hlk
      induction cs with
      | nil => rw [lookup_ctor.eq_def] at hlk; cases hlk
      | cons a rest ih =>
        rcases a with ⟨c', s', fs'⟩
        rw [lookup_ctor.eq_def] at hlk
        dsimp only at hlk
        split at hlk
        · cases hlk; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hlk)
    exact hgen R0.ctors hc0
  simp only [List.all_eq_true] at hcs0
  have hitem := hcs0 (.Constructor c s fs0) hmem
  simp only [bne_self_eq_false, Bool.false_or] at hitem
  revert hitem
  cases hl0 : lookup_ctor R0.ctors c with
  | Ok cd0 =>
    cases cd0 with
    | Constructor c0' s0' ps0 =>
      cases hl1 : lookup_ctor Re.ctors c with
      | Ok cd1 =>
        cases cd1 with
        | Constructor c1' s1' ps1 =>
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
          rintro ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, ha0⟩, ha1⟩, hps⟩
          rw [hl0] at hc0; cases hc0
          have hps1 : ps1 = fs0 := allEq_paramEqG_eq ha1
          subst hps1
          refine ⟨rfl, fun fn F hF => ?_⟩
          have hf := hps (.Param fn F) hF
          simp only [Bool.and_eq_true] at hf
          exact ⟨hf.1.1, hf.1.2⟩
      | Stuck => simp
      | OutOfFuel => simp
  | Stuck => simp
  | OutOfFuel => simp

mutual
lemma substTyG_resolve_bind_key {O : Oracle} (hO : O.Sound)
    (isKeySort : Id → Option (List Id))
    (stps : List Id) (args : List Ty)
    (hnodup : stps.Nodup) (hlen : stps.length = args.length)
    (hargs : ∀ t ∈ args, erase t = t) :
    ∀ T : Ty, noBagKeyTy isKeySort T = true → boundTps stps T = true →
      erase (O.resolve (bind_types stps args []) T) = substTyG (stps.zip args) T
  | .IntegerType, _, _ => by rw [hO.resolve]; rfl
  | .BooleanType, _, _ => by rw [hO.resolve]; rfl
  | .UnitType, _, _ => by rw [hO.resolve]; rfl
  | .CharType, _, _ => by rw [hO.resolve]; rfl
  | .RealType, _, _ => by rw [hO.resolve]; rfl
  | .StringType, _, _ => by rw [hO.resolve]; rfl
  | .BVType _ _, _, _ => by rw [hO.resolve]; rfl
  | .FPType _ _, _, _ => by rw [hO.resolve]; rfl
  | .RoundingModeType, _, _ => by rw [hO.resolve]; rfl
  | .PropType, hnb, _ => by simp [noBagKeyTy] at hnb
  | .TypeParameter a, _, hb => by
    simp only [boundTps] at hb
    rw [hO.resolve]
    simp only [substTyG]
    induction stps generalizing args with
    | nil => simp at hb
    | cons b bs ih =>
      cases args with
      | nil => simp at hlen
      | cons arg rest =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [List.nodup_cons] at hnodup
        simp only [bind_types, lookup_type, List.zip_cons_cons, List.lookup]
        by_cases hab : a = b
        · subst hab
          simp only [↓reduceDIte, beq_self_eq_true]
          rw [resolve_nil_aux hO arg]
          exact hargs arg (by simp)
        · have hbeq : (a == b) = false := beq_false_of_ne hab
          simp only [hab, ↓reduceDIte, hbeq]
          have hmem : bs.contains a = true := by
            rcases List.mem_cons.1 (List.contains_iff_mem.1 hb) with rfl | hm
            · exact absurd rfl hab
            · exact List.contains_iff_mem.2 hm
          exact ih rest hnodup.2 hlen (fun t ht => hargs t (by simp [ht])) hmem
  | .TupleType ts, hnb, hb => by
    simp only [noBagKeyTy] at hnb
    simp only [boundTps] at hb
    rw [hO.resolve]; simp only [erase, substTyG]
    congr 1; exact substTysG_resolve_bind_key hO isKeySort stps args hnodup hlen hargs ts hnb hb
  | .SetType _, hnb, _ => by simp [noBagKeyTy] at hnb
  | .BagType _, hnb, _ => by simp [noBagKeyTy] at hnb
  | .MapType _ _, hnb, _ => by simp [noBagKeyTy] at hnb
  | .FunctionType _ _, hnb, _ => by simp [noBagKeyTy] at hnb
  | .ADTType s ts, hnb, hb => by
    simp only [noBagKeyTy] at hnb
    cases hls : isKeySort s with
    | none => simp [hls] at hnb
    | some _ =>
      simp only [hls, Bool.and_eq_true] at hnb
      simp only [boundTps] at hb
      rw [hO.resolve]; simp only [erase, substTyG]
      congr 1; exact substTysG_resolve_bind_key hO isKeySort stps args hnodup hlen hargs ts hnb.2 hb
  | .RefinementType _ _ _, hnb, _ => by simp [noBagKeyTy] at hnb
  | .PiType _ _, hnb, _ => by simp [noBagKeyTy] at hnb
  | .SigmaType _ _, hnb, _ => by simp [noBagKeyTy] at hnb
termination_by T => sizeOf T

lemma substTysG_resolve_bind_key {O : Oracle} (hO : O.Sound)
    (isKeySort : Id → Option (List Id))
    (stps : List Id) (args : List Ty)
    (hnodup : stps.Nodup) (hlen : stps.length = args.length)
    (hargs : ∀ t ∈ args, erase t = t) :
    ∀ ts : List Ty, noBagKeyTys isKeySort ts = true → boundTpsList stps ts = true →
      erase_all (O.resolve_all (bind_types stps args []) ts) = substTysG (stps.zip args) ts
  | [], _, _ => by rw [hO.resolve_all]; rfl
  | t :: ts, hnb, hb => by
    simp only [noBagKeyTys, Bool.and_eq_true] at hnb
    simp only [boundTpsList, Bool.and_eq_true] at hb
    rw [hO.resolve_all]; simp only [erase_all, substTysG]
    congr 1
    · exact substTyG_resolve_bind_key hO isKeySort stps args hnodup hlen hargs t hnb.1 hb.1
    · exact substTysG_resolve_bind_key hO isKeySort stps args hnodup hlen hargs ts hnb.2 hb.2
termination_by ts => sizeOf ts
end

lemma substTysG_length (σ : List (Id × Ty)) : ∀ ts : List Ty, (substTysG σ ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [substTysG, substTysG_length σ ts]

mutual
lemma noBagKeyTy_substTyG (isKeySort : Id → Option (List Id)) (σ : List (Id × Ty))
    (hσ : ∀ p ∈ σ, noBagKeyTy isKeySort p.2 = true) :
    ∀ T : Ty, noBagKeyTy isKeySort T = true → noBagKeyTy isKeySort (substTyG σ T) = true
  | .IntegerType, _ => rfl
  | .BooleanType, _ => rfl
  | .UnitType, _ => rfl
  | .CharType, _ => rfl
  | .RealType, _ => rfl
  | .StringType, _ => rfl
  | .BVType _ _, h => by simp only [substTyG]; exact h
  | .FPType _ _, h => by simp only [substTyG]; exact h
  | .RoundingModeType, _ => rfl
  | .PropType, h => by simp [noBagKeyTy] at h
  | .TypeParameter a, _ => by
    simp only [substTyG]
    induction σ with
    | nil => simp [noBagKeyTy]
    | cons p ps ih =>
      simp only [List.lookup]
      by_cases heq : a == p.1
      · simp only [heq]; exact hσ p (List.mem_cons_self)
      · simp only [heq]; exact ih (fun q hq => hσ q (List.mem_cons_of_mem _ hq))
  | .TupleType ts, h => by
    simp only [substTyG, noBagKeyTy] at h ⊢
    exact noBagKeyTys_substTysG isKeySort σ hσ ts h
  | .SetType _, h => by simp [noBagKeyTy] at h
  | .BagType _, h => by simp [noBagKeyTy] at h
  | .MapType _ _, h => by simp [noBagKeyTy] at h
  | .FunctionType _ _, h => by simp [noBagKeyTy] at h
  | .ADTType s ts, h => by
    simp only [substTyG, noBagKeyTy] at h ⊢
    cases hls : isKeySort s with
    | none => simp [hls] at h
    | some _ =>
      simp only [hls, Bool.and_eq_true] at h ⊢
      rw [substTysG_length]
      exact ⟨h.1, noBagKeyTys_substTysG isKeySort σ hσ ts h.2⟩
  | .RefinementType _ _ _, h => by simp [noBagKeyTy] at h
  | .PiType _ _, h => by simp [noBagKeyTy] at h
  | .SigmaType _ _, h => by simp [noBagKeyTy] at h
termination_by T => sizeOf T

lemma noBagKeyTys_substTysG (isKeySort : Id → Option (List Id)) (σ : List (Id × Ty))
    (hσ : ∀ p ∈ σ, noBagKeyTy isKeySort p.2 = true) :
    ∀ ts : List Ty, noBagKeyTys isKeySort ts = true → noBagKeyTys isKeySort (substTysG σ ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [substTysG, noBagKeyTys, Bool.and_eq_true] at h ⊢
    exact ⟨noBagKeyTy_substTyG isKeySort σ hσ t h.1, noBagKeyTys_substTysG isKeySort σ hσ ts h.2⟩
termination_by ts => sizeOf ts
end

lemma keyVals_of_getElem {cs : List Constructor} {ss : List ADTSort} :
    ∀ (ts : List Ty) (vs : List Value), ts.length = vs.length →
      (∀ (i : Nat) (ht : i < ts.length) (hv : i < vs.length), KeyVal cs ss ts[i] vs[i]) →
      KeyVals cs ss ts vs
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | t :: ts, v :: vs, hlen, h => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    refine .cons (h 0 (by simp) (by simp)) (keyVals_of_getElem ts vs hlen fun i ht hv => ?_)
    exact h (i + 1) (Nat.succ_lt_succ ht) (Nat.succ_lt_succ hv)

lemma noBagKeyTys_mem {isKeySort : Id → Option (List Id)} :
    ∀ {ts : List Ty}, noBagKeyTys isKeySort ts = true → ∀ {t : Ty}, t ∈ ts → noBagKeyTy isKeySort t = true
  | [], _, _, ht => by cases ht
  | x :: xs, h, t, ht => by
    simp only [noBagKeyTys, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ht with rfl | hm
    · exact h.1
    · exact noBagKeyTys_mem h.2 hm

lemma erase_all_mem : ∀ {ts : List Ty}, erase_all ts = ts → ∀ {t : Ty}, t ∈ ts → erase t = t
  | [], _, _, ht => by cases ht
  | x :: xs, h, t, ht => by
    simp only [erase_all, List.cons.injEq] at h
    rcases List.mem_cons.1 ht with rfl | hm
    · exact h.1
    · exact erase_all_mem h.2 hm

lemma valRel_noBagKey_eq_and_keyVal {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re) :
    ∀ (m : Nat) (τ0 : Ty) (v0 v1 : Value), sizeOf v0 < m →
      noBagKeyTy (lookupSortKey hG.keySorts) τ0 = true →
      ValRel O hG τ0 v0 v1 →
      v0 = v1 ∧ KeyVal R0.ctors R0.sorts τ0 v0 := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ihm =>
    intro τ0 v0 v1 hsz hnb hV
    cases τ0 with
    | IntegerType =>
      cases v0 with
      | IntV _ => cases v1 with
        | IntV _ => rw [ValRel.eq_def] at hV; dsimp only at hV; subst hV; exact ⟨rfl, .int _⟩
        | _ => rw [ValRel.eq_def] at hV; cases hV
      | _ => rw [ValRel.eq_def] at hV; cases hV
    | BooleanType =>
      cases v0 with
      | BoolV _ => cases v1 with
        | BoolV _ => rw [ValRel.eq_def] at hV; dsimp only at hV; subst hV; exact ⟨rfl, .bool _⟩
        | _ => rw [ValRel.eq_def] at hV; cases hV
      | _ => rw [ValRel.eq_def] at hV; cases hV
    | UnitType =>
      cases v0 with
      | UnitV => cases v1 with
        | UnitV => exact ⟨rfl, .unit⟩
        | _ => rw [ValRel.eq_def] at hV; cases hV
      | _ => rw [ValRel.eq_def] at hV; cases hV
    | CharType =>
      cases v0 with
      | CharV _ => cases v1 with
        | CharV _ =>
          rw [ValRel.eq_def] at hV; dsimp only at hV
          rcases hV with ⟨rfl, h1, h2⟩
          exact ⟨rfl, .char ⟨h1, h2⟩⟩
        | _ => rw [ValRel.eq_def] at hV; cases hV
      | _ => rw [ValRel.eq_def] at hV; cases hV
    | RealType =>
      cases v0 with
      | RealV _ _ => cases v1 with
        | RealV _ _ =>
          rw [ValRel.eq_def] at hV; dsimp only at hV
          rcases hV with ⟨rfl, rfl, h1, h2⟩
          exact ⟨rfl, .real h1 h2⟩
        | _ => rw [ValRel.eq_def] at hV; cases hV
      | _ => rw [ValRel.eq_def] at hV; cases hV
    | StringType =>
      cases v0 with
      | StringV _ => cases v1 with
        | StringV _ =>
          rw [ValRel.eq_def] at hV; dsimp only at hV
          rcases hV with ⟨rfl, h1⟩
          exact ⟨rfl, .str h1⟩
        | _ => rw [ValRel.eq_def] at hV; cases hV
      | _ => rw [ValRel.eq_def] at hV; cases hV
    | BVType _ _ =>
      cases v0 with
      | BVV _ _ _ => cases v1 with
        | BVV _ _ _ =>
          rw [ValRel.eq_def] at hV; dsimp only at hV
          rcases hV with ⟨rfl, rfl, rfl, rfl, rfl, h1, h2, h3⟩
          exact ⟨rfl, .bv h1 ⟨h2, h3⟩⟩
        | _ => rw [ValRel.eq_def] at hV; cases hV
      | _ => rw [ValRel.eq_def] at hV; cases hV
    | FPType _ _ =>
      cases v0 with
      | FPV _ _ _ => cases v1 with
        | FPV _ _ _ =>
          rw [ValRel.eq_def] at hV; dsimp only at hV
          rcases hV with ⟨rfl, rfl, rfl, rfl, rfl, h1, h2, h3, h4⟩
          exact ⟨rfl, .fp h1 ⟨h2, h3, h4⟩⟩
        | _ => rw [ValRel.eq_def] at hV; cases hV
      | _ => rw [ValRel.eq_def] at hV; cases hV
    | RoundingModeType =>
      cases v0 with
      | RoundingModeV _ => cases v1 with
        | RoundingModeV _ => rw [ValRel.eq_def] at hV; dsimp only at hV; subst hV; exact ⟨rfl, .rm _⟩
        | _ => rw [ValRel.eq_def] at hV; cases hV
      | _ => rw [ValRel.eq_def] at hV; cases hV
    | TypeParameter _ =>
      cases v0 with
      | IntV _ => cases v1 with
        | IntV _ => rw [ValRel.eq_def] at hV; dsimp only at hV; subst hV; exact ⟨rfl, .tparam _ _⟩
        | _ => rw [ValRel.eq_def] at hV; cases hV
      | _ => rw [ValRel.eq_def] at hV; cases hV
    | TupleType ts0 =>
      simp only [noBagKeyTy] at hnb
      cases v0 with
      | TupleV vs0 => cases v1 with
        | TupleV vs1 =>
          rw [ValRel.eq_def] at hV; dsimp only at hV
          rcases hV with ⟨hlen0, hlen1, hitems⟩
          have hsub : ∀ i (h0 : i < vs0.length) (h1 : i < vs1.length) (ht : i < ts0.length),
              vs0[i] = vs1[i] ∧ KeyVal R0.ctors R0.sorts ts0[i] vs0[i] := by
            intro i h0 h1 ht
            have hszi : sizeOf vs0[i] + 1 < m := by
              have hmem := sizeOf_getElem_lt vs0 h0
              simp only [Value.TupleV.sizeOf_spec] at hsz; omega
            have hnbi : noBagKeyTy (lookupSortKey hG.keySorts) ts0[i] = true :=
              noBagKeyTys_mem hnb (List.getElem_mem ht)
            exact ihm (sizeOf vs0[i] + 1) hszi ts0[i] vs0[i] vs1[i] (Nat.lt_succ_self _) hnbi (hitems i h0 h1 ht)
          have heq : vs0 = vs1 := List.ext_getElem hlen1 fun i h0 h1 => (hsub i h0 h1 (by omega)).1
          subst heq
          refine ⟨rfl, .tuple (keyVals_of_getElem ts0 vs0 hlen0 fun i ht h0 => (hsub i h0 h0 ht).2)⟩
        | _ => rw [ValRel.eq_def] at hV; cases hV
      | _ => rw [ValRel.eq_def] at hV; cases hV
    | ADTType s args0 =>
      simp only [noBagKeyTy] at hnb
      cases hls : lookupSortKey hG.keySorts s with
      | none => simp [hls] at hnb
      | some stps0 =>
        simp only [hls, Bool.and_eq_true] at hnb
        cases v0 with
        | ADTV c0 vtps0 vs0 =>
          cases v1 with
          | ADTV c1 vtps1 vs1 =>
            rw [ValRel.eq_def] at hV; dsimp only at hV
            rcases hV with ⟨rfl, hvt0, hvt1, stps, si0, se0, fs0, hls0, hlc0, hstps, hlen0, hlen1, hfields⟩
            obtain ⟨hnodup, hs0, _, hct⟩ := keySorts_sort_info hG hls
            rw [hs0] at hls0; cases hls0
            obtain ⟨_, hfsProp⟩ := hct c0 fs0 hlc0
            have hencArgs : encTys N args0 = args0 :=
              noBagKeyTys_encTys_eq N (lookupSortKey hG.keySorts) args0 hnb.2
            have herArgs : erase_all args0 = args0 :=
              noBagKeyTys_erase_all_self (lookupSortKey hG.keySorts) args0 hnb.2
            have hargsSelf : ∀ t ∈ args0, erase t = t := fun t ht => erase_all_mem herArgs ht
            have hargsNb : ∀ p ∈ stps0.zip args0, noBagKeyTy (lookupSortKey hG.keySorts) p.2 = true :=
              fun p hp => noBagKeyTys_mem hnb.2 (List.of_mem_zip hp).2
            have hsub : ∀ i (h0 : i < vs0.length) (h1 : i < vs1.length) (hf : i < fs0.length),
                vs0[i] = vs1[i] ∧
                  KeyVal R0.ctors R0.sorts (substTyG (stps0.zip args0) (match fs0[i] with | .Param _ T => T)) vs0[i] := by
              intro i h0 h1 hf
              have hszi : sizeOf vs0[i] + 1 < m := by
                have hmem := sizeOf_getElem_lt vs0 h0
                simp only [Value.ADTV.sizeOf_spec] at hsz; omega
              obtain ⟨hnbF, hbF⟩ := hfsProp (match fs0[i] with | .Param id _ => id)
                (match fs0[i] with | .Param _ T => T) (by
                  have hm := List.getElem_mem hf
                  cases hfp : fs0[i] with
                  | Param _ _ => rw [hfp] at hm; exact hm)
              have heqTy : erase (O.resolve (bind_types stps0 args0 []) (match fs0[i] with | .Param _ T => T)) =
                  substTyG (stps0.zip args0) (match fs0[i] with | .Param _ T => T) :=
                substTyG_resolve_bind_key hO (lookupSortKey hG.keySorts) stps0 args0 hnodup hstps hargsSelf _ hnbF hbF
              have hnbSub : noBagKeyTy (lookupSortKey hG.keySorts)
                  (substTyG (stps0.zip args0) (match fs0[i] with | .Param _ T => T)) = true :=
                noBagKeyTy_substTyG (lookupSortKey hG.keySorts) (stps0.zip args0) hargsNb _ hnbF
              have hfRel := hfields i h0 h1 hf
              rw [heqTy] at hfRel
              exact ihm (sizeOf vs0[i] + 1) hszi _ vs0[i] vs1[i] (Nat.lt_succ_self _) hnbSub hfRel
            have heqVs : vs0 = vs1 := List.ext_getElem (by omega : vs0.length = vs1.length) fun i h0 h1 => (hsub i h0 h1 (by omega)).1
            subst heqVs
            rw [hvt0, hvt1, hencArgs]
            refine ⟨rfl, .adt hlc0 hs0 hstps ?_ herArgs⟩
            refine keyVals_of_getElem _ vs0 (by simp [hlen0]) fun i ht h0 => ?_
            have hf : i < fs0.length := by simp at ht; omega
            cases hfp : fs0[i] with
            | Param _ FT =>
              have hkv := (hsub i h0 h0 hf).2
              simp only [hfp] at hkv
              simp only [List.getElem_map, hfp]
              exact hkv
          | _ => rw [ValRel.eq_def] at hV; cases hV
        | _ => rw [ValRel.eq_def] at hV; cases hV
    | SetType _ | BagType _ | MapType _ _ | FunctionType _ _
    | RefinementType _ _ _ | PropType | «PiType» _ _ | «SigmaType» _ _ =>
      simp [noBagKeyTy] at hnb

end Layer3B

section Layer3C

open Inox.Semantics Inox.Bags Inox.Joined Inox.Simplified

/-! ### 6. Type-erasure commutativity and `EnvRelFor` -/

lemma append_types_nil (ys : List Ty) : append_types [] ys = ys := by
  rw [Inox.Semantics.append_types.eq_def]

lemma append_types_cons (x : Ty) (xs ys : List Ty) :
    append_types (x :: xs) ys = x :: append_types xs ys := by
  conv_lhs => rw [Inox.Semantics.append_types.eq_def]

lemma resolve_all_append_types {O : Oracle} (hO : O.Sound) (etys : List TypeBinding) :
    ∀ xs ys : List Ty,
      O.resolve_all etys (append_types xs ys) =
        append_types (O.resolve_all etys xs) (O.resolve_all etys ys)
  | [], ys => by
    rw [append_types_nil]
    conv_rhs => rw [hO.resolve_all]; dsimp only
    rw [append_types_nil]
  | x :: xs, ys => by
    rw [append_types_cons, hO.resolve_all]; dsimp only
    conv_rhs => rw [hO.resolve_all]; dsimp only
    rw [append_types_cons, resolve_all_append_types hO etys xs ys]

mutual
lemma erase_resolve_erase {O : Oracle} (hO : O.Sound) (etys : List TypeBinding) :
    ∀ T : Ty, erase (O.resolve etys (erase T)) = erase (O.resolve etys T)
  | .IntegerType => by simp [erase, hO.resolve]
  | .BooleanType => by simp [erase, hO.resolve]
  | .UnitType => by simp [erase, hO.resolve]
  | .CharType => by simp [erase, hO.resolve]
  | .RealType => by simp [erase, hO.resolve]
  | .StringType => by simp [erase, hO.resolve]
  | .BVType _ _ => by simp [erase, hO.resolve]
  | .FPType _ _ => by simp [erase, hO.resolve]
  | .RoundingModeType => by simp [erase, hO.resolve]
  | .TypeParameter _ => rfl
  | .TupleType ts => by
    simp only [erase]
    rw [hO.resolve, hO.resolve]
    simp only [erase, erase_all_resolve_all_erase hO etys ts]
  | .SetType u => by
    simp only [erase]
    rw [hO.resolve, hO.resolve]
    simp only [erase, erase_resolve_erase hO etys u]
  | .BagType u => by
    simp only [erase]
    rw [hO.resolve, hO.resolve]
    simp only [erase, erase_resolve_erase hO etys u]
  | .MapType k v => by
    simp only [erase]
    rw [hO.resolve, hO.resolve]
    simp only [erase, erase_resolve_erase hO etys k, erase_resolve_erase hO etys v]
  | .FunctionType ts u => by
    simp only [erase]
    rw [hO.resolve, hO.resolve]
    simp only [erase, erase_all_resolve_all_erase hO etys ts, erase_resolve_erase hO etys u]
  | .ADTType s ts => by
    simp only [erase]
    rw [hO.resolve, hO.resolve]
    simp only [erase, erase_all_resolve_all_erase hO etys ts]
  | .RefinementType x b p => by
    simp only [erase]
    rw [hO.resolve (t := .RefinementType x b p)]
    simp only [erase]
    exact erase_resolve_erase hO etys b
  | .PropType => rfl
  | .PiType ps u => by
    simp only [erase]
    rw [hO.resolve, hO.resolve]
    simp only [erase, erase_all_resolve_erase_params hO etys ps, erase_resolve_erase hO etys u]
  | .SigmaType ps u => by
    simp only [erase]
    rw [hO.resolve, hO.resolve]
    simp only [erase]
    rw [resolve_all_append_types hO etys, Inox.Semantics.erase_all_append,
      erase_all_resolve_erase_params hO etys ps]
    rw [hO.resolve_all]; dsimp only
    rw [hO.resolve_all]; dsimp only
    simp only [erase_all, erase_resolve_erase hO etys u]
termination_by T => sizeOf T

lemma erase_all_resolve_all_erase {O : Oracle} (hO : O.Sound) (etys : List TypeBinding) :
    ∀ ts : List Ty, erase_all (O.resolve_all etys (erase_all ts)) = erase_all (O.resolve_all etys ts)
  | [] => by simp [erase_all, hO.resolve_all]
  | t :: ts => by
    simp only [erase_all]
    rw [hO.resolve_all, hO.resolve_all]
    simp only [erase_all, erase_resolve_erase hO etys t, erase_all_resolve_all_erase hO etys ts]
termination_by ts => sizeOf ts

lemma erase_all_resolve_erase_params {O : Oracle} (hO : O.Sound) (etys : List TypeBinding) :
    ∀ ps : List Param,
      erase_all (O.resolve_all etys (erase_params ps)) = erase_params (O.resolve_params etys ps)
  | [] => by simp [erase_params, hO.resolve_all, hO.resolve_params]
  | .Param x t :: ps => by
    simp only [erase_params]
    rw [hO.resolve_all, hO.resolve_params]
    simp only [erase_all, erase_params, erase_resolve_erase hO etys t,
      erase_all_resolve_erase_params hO etys ps]
termination_by ps => sizeOf ps
end

lemma erase_resolve_idem {O : Oracle} (_hO : O.Sound) (etys : List TypeBinding) (T : Ty) :
    erase (erase (O.resolve etys T)) = erase (O.resolve etys T) :=
  Inox.Semantics.erase_erase _

lemma checkMatchParams_ids_and_len {ctx : MatchCtx} {tparamsOpt : Option (List Id)} {n : Nat} :
    ∀ {env env' : List (Id × Ty)} {ps0 ps1 : List Param},
      checkMatchParams ctx tparamsOpt n env ps0 ps1 = some env' →
        ps0.length = ps1.length ∧ param_ids ps0 = param_ids ps1
  | _, _, [], [], _ => ⟨rfl, rfl⟩
  | _, _, [], _ :: _, h => by simp [checkMatchParams] at h
  | _, _, _ :: _, [], h => by simp [checkMatchParams] at h
  | env, env', .Param x0 t0 :: ps0, .Param x1 t1 :: ps1, h => by
    simp only [checkMatchParams] at h
    split at h
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨hlen, hids⟩ := checkMatchParams_ids_and_len h
      simp only [List.length_cons, param_ids, hc.1, hlen, hids, and_self]
    · cases h

lemma allNoDup_iff_nodup : ∀ xs : List Id, allNoDup xs = true ↔ xs.Nodup
  | [] => by simp [allNoDup]
  | _ :: xs => by
    simp [allNoDup]

lemma lookup_var_append_env : ∀ (bs vars : List Binding) (x : Id),
    lookup_var (append_env bs vars) x =
      match lookup_var bs x with
      | .Ok v => .Ok v
      | .Stuck => lookup_var vars x
      | .OutOfFuel => .OutOfFuel
  | [], vars, x => by simp [append_env, lookup_var]
  | .Binding y v :: bs, vars, x => by
    simp only [append_env, lookup_var]
    split
    · rfl
    · exact lookup_var_append_env bs vars x

lemma param_id_getElem_mem : ∀ (ps : List Param) (i : Nat) (hi : i < ps.length),
    (match ps[i] with | .Param y _ => y) ∈ param_ids ps
  | [], i, hi => by cases hi
  | .Param y _ :: ps, 0, _ => List.mem_cons_self
  | .Param _ _ :: ps, i + 1, hi =>
    List.mem_cons_of_mem _ (param_id_getElem_mem ps i (by simp at hi; omega))

lemma param_mem_getElem : ∀ (ps : List Param) (z : Id),
    z ∈ param_ids ps →
      ∃ (i : Nat) (hi : i < ps.length), (match ps[i] with | .Param y _ => y) = z
  | [], _, hz => by cases hz
  | .Param y _ :: ps, z, hz => by
    simp only [param_ids, List.mem_cons] at hz
    rcases hz with rfl | hqs
    · exact ⟨0, by simp, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := param_mem_getElem ps z hqs
      exact ⟨j + 1, by simp; omega, rfl⟩

lemma param_ids_eq_getElem : ∀ (ps0 ps1 : List Param),
    param_ids ps0 = param_ids ps1 → ps0.length = ps1.length →
    ∀ (i : Nat) (h0 : i < ps0.length) (h1 : i < ps1.length),
      (match ps0[i] with | .Param y _ => y) = (match ps1[i] with | .Param y _ => y)
  | [], [], _, _, _, h0, _ => by cases h0
  | .Param x0 _ :: ps0, .Param x1 _ :: ps1, hids, hlen, 0, _, _ => by
    simp only [param_ids, List.cons.injEq] at hids
    exact hids.1
  | .Param _ _ :: ps0, .Param _ _ :: ps1, hids, hlen, i + 1, h0, h1 => by
    simp only [param_ids, List.cons.injEq] at hids
    exact param_ids_eq_getElem ps0 ps1 hids.2 (Nat.succ.inj hlen) i
      (by simp at h0; omega) (by simp at h1; omega)

lemma mem_rev_params_iff : ∀ (ps : List Param) (z : Id),
    (∃ p ∈ (List.map (fun x => match x with | Param.Param x t => (x, erase t)) ps.reverse), p.1 = z) ↔
      z ∈ param_ids ps
  | [], _ => by simp [param_ids]
  | .Param y t :: ps, z => by
    simp only [List.reverse_cons, List.map_append, List.mem_append, List.map_cons,
      List.map_nil, List.mem_cons, List.not_mem_nil, or_false, param_ids]
    constructor
    · rintro ⟨p, hp | rfl, rfl⟩
      · exact .inr ((mem_rev_params_iff ps p.1).1 ⟨p, hp, rfl⟩)
      · exact .inl rfl
    · intro h
      rcases h with rfl | hz
      · exact ⟨(z, erase t), .inr rfl, rfl⟩
      · obtain ⟨p, hp, rfl⟩ := (mem_rev_params_iff ps z).2 hz
        exact ⟨p, .inl hp, rfl⟩

lemma bind_all_length_and_lookup :
    ∀ (ps : List Param) (vs : List Value) (bs : List Binding),
      bind_all (param_ids ps) vs = .Ok bs →
        ps.length = vs.length ∧ bs.length = ps.length ∧
          (∀ x, x ∉ param_ids ps → lookup_var bs x = .Stuck) ∧
          ((param_ids ps).Nodup →
            ∀ (i : Nat) (hp : i < ps.length) (hv : i < vs.length),
              lookup_var bs (match ps[i] with | .Param x _ => x) = .Ok vs[i])
  | [], [], bs, h => by
    simp only [param_ids, bind_all] at h
    cases h
    refine ⟨rfl, rfl, fun _ _ => rfl, fun _ i hp => by simp at hp⟩
  | [], _ :: _, _, h => by rw [param_ids] at h; unfold bind_all at h; simp at h
  | .Param _ _ :: _, [], _, h => by rw [param_ids] at h; rw [bind_all.eq_def] at h; cases h
  | .Param y T :: ps, v :: vs, bs, h => by
    rw [param_ids, bind_all] at h
    cases hb : bind_all (param_ids ps) vs with
    | Stuck => rw [hb] at h; cases h
    | OutOfFuel => rw [hb] at h; cases h
    | Ok bs' =>
      rw [hb] at h
      cases h
      obtain ⟨hlen, hblen, hnot, hget⟩ := bind_all_length_and_lookup ps vs bs' hb
      refine ⟨by simp [hlen], by simp [hblen], ?_, ?_⟩
      · intro x hnx
        simp only [param_ids, List.mem_cons, not_or] at hnx
        rw [lookup_var, dite_eq_right_of_eq_false (eq_false hnx.1)]
        exact hnot x hnx.2
      · intro hnd i hp hv
        simp only [param_ids, List.nodup_cons] at hnd
        cases i with
        | zero => simp [lookup_var]
        | succ j =>
          have hj : j < ps.length := by simp at hp; omega
          have hjv : j < vs.length := by simp at hv; omega
          have hmem : (match ps[j] with | .Param x _ => x) ∈ param_ids ps :=
            param_id_getElem_mem ps j hj
          have hne : (match ps[j] with | .Param x _ => x) ≠ y := fun heq => by
            rw [heq] at hmem; exact hnd.1 hmem
          simp only [List.getElem_cons_succ]
          rw [lookup_var, dite_eq_right_of_eq_false (eq_false hne)]
          exact hget hnd.2 j hj hjv

lemma lookup_rev_params_nodup :
    ∀ (ps : List Param) (env : List (Id × Ty)),
      (param_ids ps).Nodup →
        (∀ x, x ∉ param_ids ps →
          List.lookup x ((List.map (fun x => match x with | Param.Param x t => (x, erase t)) ps.reverse) ++ env) =
            List.lookup x env) ∧
        (∀ (i : Nat) (hi : i < ps.length),
          List.lookup (match ps[i] with | .Param y _ => y)
            ((List.map (fun x => match x with | Param.Param x t => (x, erase t)) ps.reverse) ++ env) =
            some (erase (match ps[i] with | .Param _ t => t)))
  | [], env, _ => ⟨fun _ _ => rfl, fun i hi => by cases hi⟩
  | .Param y t :: ps, env, hnd => by
    simp only [param_ids, List.nodup_cons] at hnd
    obtain ⟨hnot, hget⟩ := lookup_rev_params_nodup ps env hnd.2
    have hcons : (List.map (fun x => match x with | Param.Param x t => (x, erase t)) (Param.Param y t :: ps).reverse) ++ env =
        (List.map (fun x => match x with | Param.Param x t => (x, erase t)) ps.reverse) ++ ((y, erase t) :: env) := by
      simp [List.reverse_cons, List.map_append, List.append_assoc]
    refine ⟨?_, ?_⟩
    · intro x hnx
      simp only [param_ids, List.mem_cons, not_or] at hnx
      rw [hcons, List.lookup_append]
      have hl1 : List.lookup x (List.map (fun x => match x with | Param.Param x t => (x, erase t)) ps.reverse) = none := by
        rw [List.lookup_eq_none_iff]
        intro p hp
        simp only [bne_iff_ne, ne_eq]
        intro hpeq
        exact hnx.2 ((mem_rev_params_iff ps x).1 ⟨p, hp, hpeq.symm⟩)
      rw [hl1, Option.none_or, List.lookup, beq_false_of_ne hnx.1]
    · intro i hi
      cases i with
      | zero =>
        rw [hcons, List.lookup_append]
        have hl1 : List.lookup y (List.map (fun x => match x with | Param.Param x t => (x, erase t)) ps.reverse) = none := by
          rw [List.lookup_eq_none_iff]
          intro p hp
          simp only [bne_iff_ne, ne_eq]
          intro hpeq
          exact hnd.1 ((mem_rev_params_iff ps y).1 ⟨p, hp, hpeq.symm⟩)
        dsimp only [List.getElem_cons_zero]
        rw [hl1, Option.none_or]
        simp [List.lookup]
      | succ j =>
        have hj : j < ps.length := by simp at hi; omega
        rw [hcons]
        simp only [List.getElem_cons_succ]
        have hmem : (match ps[j] with | .Param z _ => z) ∈ param_ids ps :=
          param_id_getElem_mem ps j hj
        have hne : (match ps[j] with | .Param z _ => z) ≠ y := fun heq => by
          rw [heq] at hmem; exact hnd.1 hmem
        have h2 := hget j hj
        rw [List.lookup_append] at h2 ⊢
        cases hl : List.lookup (match ps[j] with | .Param z _ => z)
            (List.map (fun x => match x with | Param.Param x t => (x, erase t)) ps.reverse) with
        | some v => rw [hl] at h2; exact h2
        | none =>
          rw [hl] at h2
          simp only [Option.none_or] at h2 ⊢
          rw [List.lookup, beq_false_of_ne hne]
          exact h2

def EnvRelFor (O : Oracle) {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    (tparamsOpt : Option (List Id)) (rk rfo : List Id)
    (env : List (Id × Ty)) (e0 e1 : Expr) (env0 env1 : Env) : Prop :=
  EraseTenvRel O N (env_types env0) (env_types env1) ∧
  (TenvBound O hG tparamsOpt rk rfo (env_types env0) ∧
    TenvMatchRel O hG tparamsOpt rk rfo (env_types env0) (env_types env1)) ∧
  ∀ x T0, List.lookup x env = some T0 →
    (occurs_free x e0 = true → ∃ v0, lookup_var (env_vars env0) x = .Ok v0 ∧
      (occurs_free x e1 = true → ∃ v1, lookup_var (env_vars env1) x = .Ok v1 ∧
        ValRel O hG (erase (O.resolve (env_types env0) T0)) v0 v1)) ∧
    (occurs_free x e1 = true → ∃ v1, lookup_var (env_vars env1) x = .Ok v1 ∧
      (occurs_free x e0 = true → ∃ v0, lookup_var (env_vars env0) x = .Ok v0 ∧
        ValRel O hG (erase (O.resolve (env_types env0) T0)) v0 v1))

lemma envRelFor_weaken {O : Oracle} {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {tparamsOpt : Option (List Id)} {rk1 rk2 rfo1 rfo2 : List Id}
    {env : List (Id × Ty)} {e0 e1 e0' e1' : Expr} {env0 env1 : Env}
    (hsubK : ∀ a ∈ rk2, a ∈ rk1) (hsubF : ∀ a ∈ rfo2, a ∈ rfo1)
    (hf0 : ∀ x, occurs_free x e0' = true → occurs_free x e0 = true)
    (hf1 : ∀ x, occurs_free x e1' = true → occurs_free x e1 = true)
    (hE : EnvRelFor O hG tparamsOpt rk1 rfo1 env e0 e1 env0 env1) :
    EnvRelFor O hG tparamsOpt rk2 rfo2 env e0' e1' env0 env1 := by
  refine ⟨hE.1, ⟨tenvBound_weaken hsubK hsubF hE.2.1.1, .weaken hsubK hsubF hE.2.1.2⟩, fun x T0 hl => ?_⟩
  obtain ⟨h0, h1⟩ := hE.2.2 x T0 hl
  refine ⟨fun hx0 => ?_, fun hx1 => ?_⟩
  · obtain ⟨v0, hv0, hrest⟩ := h0 (hf0 x hx0)
    exact ⟨v0, hv0, fun hx1 => hrest (hf1 x hx1)⟩
  · obtain ⟨v1, hv1, hrest⟩ := h1 (hf1 x hx1)
    exact ⟨v1, hv1, fun hx0 => hrest (hf0 x hx0)⟩

lemma envRelFor_capture {O : Oracle} {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {tparamsOpt : Option (List Id)} {rk rfo : List Id}
    {env : List (Id × Ty)} {e0 e1 : Expr} {env0 env1 : Env}
    (hE : EnvRelFor O hG tparamsOpt rk rfo env e0 e1 env0 env1) :
    EnvRelFor O hG tparamsOpt rk rfo env e0 e1 (capture env0 e0) (capture env1 e1) := by
  rcases env0 with ⟨tys0, vars0⟩
  rcases env1 with ⟨tys1, vars1⟩
  refine ⟨hE.1, hE.2.1, fun x T0 hl => ?_⟩
  obtain ⟨h0, h1⟩ := hE.2.2 x T0 hl
  refine ⟨fun hx0 => ?_, fun hx1 => ?_⟩
  · obtain ⟨v0, hv0, hrest⟩ := h0 hx0
    refine ⟨v0, ?_, fun hx1 => ?_⟩
    · rw [Inox.Local.agree_capture e0 tys0 vars0 x hx0]; exact hv0
    · obtain ⟨v1, hv1, hvr⟩ := hrest hx1
      refine ⟨v1, ?_, hvr⟩
      rw [Inox.Local.agree_capture e1 tys1 vars1 x hx1]; exact hv1
  · obtain ⟨v1, hv1, hrest⟩ := h1 hx1
    refine ⟨v1, ?_, fun hx0 => ?_⟩
    · rw [Inox.Local.agree_capture e1 tys1 vars1 x hx1]; exact hv1
    · obtain ⟨v0, hv0, hvr⟩ := hrest hx0
      refine ⟨v0, ?_, hvr⟩
      rw [Inox.Local.agree_capture e0 tys0 vars0 x hx0]; exact hv0

lemma envRelFor_bind {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {tparamsOpt : Option (List Id)} {rk rfo : List Id}
    {env : List (Id × Ty)} {x : Id} {T0 : Ty}
    {b0 b1 e0 e1 : Expr} {env0 env1 : Env} {v0 v1 : Value}
    (hf0 : ∀ z, z ≠ x → occurs_free z b0 = true → occurs_free z e0 = true)
    (hf1 : ∀ z, z ≠ x → occurs_free z b1 = true → occurs_free z e1 = true)
    (hE : EnvRelFor O hG tparamsOpt rk rfo env e0 e1 env0 env1)
    (hv : ValRel O hG (erase (O.resolve (env_types env0) T0)) v0 v1) :
    EnvRelFor O hG tparamsOpt rk rfo ((x, erase T0) :: env) b0 b1
      (env_bind env0 x v0) (env_bind env1 x v1) := by
  rcases env0 with ⟨tys0, vars0⟩
  rcases env1 with ⟨tys1, vars1⟩
  refine ⟨hE.1, hE.2.1, fun z U0 hl => ?_⟩
  simp only [List.lookup, env_bind, env_types, env_vars, lookup_var] at hl ⊢
  by_cases hzx : z = x
  · subst hzx
    simp only [beq_self_eq_true] at hl ⊢
    cases hl
    rw [erase_resolve_erase hO]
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

lemma envRelFor_bind_params {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {tparamsOpt : Option (List Id)} {rk rfo : List Id} {n : Nat}
    {env env' : List (Id × Ty)} {ps0 ps1 : List Param}
    {b0 b1 e0 e1 : Expr} {env0 env1 : Env} {vs0 vs1 : List Value}
    {bs0 bs1 : List Binding}
    (hf0 : ∀ z, z ∉ param_ids ps0 → occurs_free z b0 = true → occurs_free z e0 = true)
    (hf1 : ∀ z, z ∉ param_ids ps1 → occurs_free z b1 = true → occurs_free z e1 = true)
    (hE : EnvRelFor O hG tparamsOpt rk rfo env e0 e1 env0 env1)
    (hmp : checkMatchParams hG.ctx tparamsOpt n env ps0 ps1 = some env')
    (hnd : (param_ids ps0).Nodup)
    (hb0 : bind_all (param_ids ps0) vs0 = .Ok bs0)
    (hb1 : bind_all (param_ids ps1) vs1 = .Ok bs1)
    (hvs : ∀ (i : Nat) (h0 : i < ps0.length) (h1 : i < vs0.length) (h2 : i < vs1.length),
      ValRel O hG (erase (O.resolve (env_types env0) (match ps0[i] with | .Param _ T => T))) vs0[i] vs1[i]) :
    EnvRelFor O hG tparamsOpt rk rfo env' b0 b1
      (Env.Env (env_types env0) (append_env bs0 (env_vars env0)))
      (Env.Env (env_types env1) (append_env bs1 (env_vars env1))) := by
  obtain ⟨pfx, rfl, hpfx⟩ := checkMatchParams_append hmp
  obtain ⟨hlen_ps, hids⟩ := checkMatchParams_ids_and_len hmp
  have hnd1 : (param_ids ps1).Nodup := hids ▸ hnd
  obtain ⟨hlen0, _, hnot0, hget0⟩ := bind_all_length_and_lookup ps0 vs0 bs0 hb0
  obtain ⟨hlen1, _, hnot1, hget1⟩ := bind_all_length_and_lookup ps1 vs1 bs1 hb1
  obtain ⟨hrevNot, hrevGet⟩ := lookup_rev_params_nodup ps0 env hnd
  refine ⟨hE.1, hE.2.1, fun z U0 hl => ?_⟩
  subst hpfx
  by_cases hz : z ∈ param_ids ps0
  · obtain ⟨i, hi, rfl⟩ := param_mem_getElem ps0 z hz
    have hhl := hrevGet i hi
    erw [hhl] at hl
    cases hl
    have hi1 : i < ps1.length := by omega
    have hv0i : i < vs0.length := by omega
    have hv1i : i < vs1.length := by omega
    have hlk0 : lookup_var (append_env bs0 (env_vars env0))
        (match ps0[i] with | .Param y _ => y) = .Ok vs0[i] := by
      rw [lookup_var_append_env, hget0 hnd i hi hv0i]
    have hlk1 : lookup_var (append_env bs1 (env_vars env1))
        (match ps0[i] with | .Param y _ => y) = .Ok vs1[i] := by
      rw [lookup_var_append_env, param_ids_eq_getElem ps0 ps1 hids hlen_ps i hi hi1,
        hget1 hnd1 i hi1 hv1i]
    have hvr : ValRel O hG (erase (O.resolve (env_types env0)
        (erase (match ps0[i] with | .Param _ T => T)))) vs0[i] vs1[i] := by
      rw [erase_resolve_erase hO]
      exact hvs i hi hv0i hv1i
    exact ⟨fun _ => ⟨vs0[i], hlk0, fun _ => ⟨vs1[i], hlk1, hvr⟩⟩,
           fun _ => ⟨vs1[i], hlk1, fun _ => ⟨vs0[i], hlk0, hvr⟩⟩⟩
  · have hz1 : z ∉ param_ids ps1 := hids ▸ hz
    erw [hrevNot z hz] at hl
    obtain ⟨h0, h1⟩ := hE.2.2 z U0 hl
    refine ⟨fun hzb0 => ?_, fun hzb1 => ?_⟩
    · obtain ⟨w0, hw0, hrest⟩ := h0 (hf0 z hz hzb0)
      have hlk0 : lookup_var (append_env bs0 (env_vars env0)) z = .Ok w0 := by
        rw [lookup_var_append_env, hnot0 z hz, hw0]
      refine ⟨w0, hlk0, fun hzb1 => ?_⟩
      obtain ⟨w1, hw1, hvr⟩ := hrest (hf1 z hz1 hzb1)
      have hlk1 : lookup_var (append_env bs1 (env_vars env1)) z = .Ok w1 := by
        rw [lookup_var_append_env, hnot1 z hz1, hw1]
      exact ⟨w1, hlk1, hvr⟩
    · obtain ⟨w1, hw1, hrest⟩ := h1 (hf1 z hz1 hzb1)
      have hlk1 : lookup_var (append_env bs1 (env_vars env1)) z = .Ok w1 := by
        rw [lookup_var_append_env, hnot1 z hz1, hw1]
      refine ⟨w1, hlk1, fun hzb0 => ?_⟩
      obtain ⟨w0, hw0, hvr⟩ := hrest (hf0 z hz hzb0)
      have hlk0 : lookup_var (append_env bs0 (env_vars env0)) z = .Ok w0 := by
        rw [lookup_var_append_env, hnot0 z hz, hw0]
      exact ⟨w0, hlk0, hvr⟩

lemma envRelFor_of_closureV {O : Oracle} {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {ts0 : List Ty} {u0 : Ty} {ps0 ps1 : List Param} {b0 b1 : Expr} {cenv0 cenv1 : Env}
    (hV : ValRel O hG (.FunctionType ts0 u0) (.ClosureV ps0 b0 cenv0) (.ClosureV ps1 b1 cenv1)) :
    ps0.length = ps1.length ∧
    (param_ids ps0).Nodup ∧
    erase_params (O.resolve_params (env_types cenv0) ps0) = ts0 ∧
    erase_params (O.resolve_params (env_types cenv1) ps1) = encTys N ts0 ∧
    ∃ tparamsOpt rk rfo n env env',
      EnvRelFor O hG tparamsOpt rk rfo env (.Lambda ps0 b0) (.Lambda ps1 b1) cenv0 cenv1 ∧
      checkMatchParams hG.ctx tparamsOpt n env ps0 ps1 = some env' ∧
      (match checkMatchExprWith hG.ctx tparamsOpt n env' b0 b1 false with
       | .ok U => erase (O.resolve (env_types cenv0) U) = u0
       | .any => True
       | .err => False) ∧
      (hG.noExt0 = true ∨ (checkParamsBackwardSafe hG.backwardSafeFuns n env ps0 = true ∧
        exprBackwardSafe hG.backwardSafeFuns env' b0 = true)) := by
  rw [ValRel.eq_def] at hV
  rcases hV with ⟨hlen, hnd, hps0, hps1, tp, rk, rfo, n, env, env', hEt, hTB, hTM, hmp, hres, hbwd, hvars⟩
  refine ⟨hlen, hnd, hps0, hps1, tp, rk, rfo, n, env, env', ⟨hEt, ⟨hTB, hTM⟩, fun x T0 hl => ?_⟩, hmp, hres, hbwd⟩
  obtain ⟨h0, h1⟩ := hvars x T0 hl
  refine ⟨fun hx0 => ?_, fun hx1 => ?_⟩
  · obtain ⟨v0, hv0, hrest⟩ := h0 hx0
    exact ⟨v0, hv0, fun hx1 => let ⟨v1, hv1, hf⟩ := hrest hx1; ⟨v1, hv1, hf hv0⟩⟩
  · obtain ⟨v1, hv1, hrest⟩ := h1 hx1
    exact ⟨v1, hv1, fun hx0 => let ⟨v0, hv0, hf⟩ := hrest hx0; ⟨v0, hv0, hf hv0⟩⟩

lemma closureV_of_envRelFor {O : Oracle} {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {ts0 : List Ty} {u0 : Ty} {ps0 ps1 : List Param} {b0 b1 : Expr} {cenv0 cenv1 : Env}
    (hlen : ps0.length = ps1.length)
    (hnodup : (param_ids ps0).Nodup)
    (hps0 : erase_params (O.resolve_params (env_types cenv0) ps0) = ts0)
    (hps1 : erase_params (O.resolve_params (env_types cenv1) ps1) = encTys N ts0)
    {tparamsOpt : Option (List Id)} {rk rfo : List Id} {n : Nat} {env env' : List (Id × Ty)}
    (hE : EnvRelFor O hG tparamsOpt rk rfo env (.Lambda ps0 b0) (.Lambda ps1 b1) cenv0 cenv1)
    (hmp : checkMatchParams hG.ctx tparamsOpt n env ps0 ps1 = some env')
    (hres : match checkMatchExprWith hG.ctx tparamsOpt n env' b0 b1 false with
            | .ok U => erase (O.resolve (env_types cenv0) U) = u0
            | .any => True
            | .err => False)
    (hbwd : hG.noExt0 = true ∨ (checkParamsBackwardSafe hG.backwardSafeFuns n env ps0 = true ∧
      exprBackwardSafe hG.backwardSafeFuns env' b0 = true)) :
    ValRel O hG (.FunctionType ts0 u0) (.ClosureV ps0 b0 cenv0) (.ClosureV ps1 b1 cenv1) := by
  rw [ValRel.eq_def]
  refine ⟨hlen, hnodup, hps0, hps1, tparamsOpt, rk, rfo, n, env, env', hE.1, hE.2.1.1, hE.2.1.2, hmp, hres, hbwd, ?_⟩
  intro x T0 hl
  obtain ⟨h0, h1⟩ := hE.2.2 x T0 hl
  refine ⟨fun hx0 => ?_, fun hx1 => ?_⟩
  · obtain ⟨v0, hv0, hrest⟩ := h0 hx0
    exact ⟨v0, hv0, fun hx1 => let ⟨v1, hv1, hvr⟩ := hrest hx1; ⟨v1, hv1, fun _ => hvr⟩⟩
  · obtain ⟨v1, hv1, hrest⟩ := h1 hx1
    exact ⟨v1, hv1, fun hx0 => let ⟨v0, hv0, hvr⟩ := hrest hx0; ⟨v0, hv0, fun _ => hvr⟩⟩

lemma envRelFor_of_propV {O : Oracle} {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {t0 t1 : Expr} {penv0 penv1 : Env}
    (hV : ValRel O hG .PropType (.PropV t0 penv0) (.PropV t1 penv1)) :
    ∃ tparamsOpt rk rfo n env,
      EnvRelFor O hG tparamsOpt rk rfo env t0 t1 penv0 penv1 ∧
      propResOk (checkMatchExprWith hG.ctx tparamsOpt n env t0 t1 true) = true := by
  rw [ValRel.eq_def] at hV
  rcases hV with ⟨tp, rk, rfo, n, env, hEt, hTB, hTM, hok, hvars⟩
  refine ⟨tp, rk, rfo, n, env, ⟨hEt, ⟨hTB, hTM⟩, fun x T0 hl => ?_⟩, hok⟩
  obtain ⟨h0, h1⟩ := hvars x T0 hl
  refine ⟨fun hx0 => ?_, fun hx1 => ?_⟩
  · obtain ⟨v0, hv0, hrest⟩ := h0 hx0
    exact ⟨v0, hv0, fun hx1 => let ⟨v1, hv1, hf⟩ := hrest hx1; ⟨v1, hv1, hf hv0⟩⟩
  · obtain ⟨v1, hv1, hrest⟩ := h1 hx1
    exact ⟨v1, hv1, fun hx0 => let ⟨v0, hv0, hf⟩ := hrest hx0; ⟨v0, hv0, hf hv0⟩⟩

lemma propV_of_envRelFor {O : Oracle} {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {tparamsOpt : Option (List Id)} {rk rfo : List Id} {n : Nat} {env : List (Id × Ty)}
    {t0 t1 : Expr} {penv0 penv1 : Env}
    (hE : EnvRelFor O hG tparamsOpt rk rfo env t0 t1 penv0 penv1)
    (hok : propResOk (checkMatchExprWith hG.ctx tparamsOpt n env t0 t1 true) = true) :
    ValRel O hG .PropType (.PropV t0 penv0) (.PropV t1 penv1) := by
  rw [ValRel.eq_def]
  refine ⟨tparamsOpt, rk, rfo, n, env, hE.1, hE.2.1.1, hE.2.1.2, hok, ?_⟩
  intro x T0 hl
  obtain ⟨h0, h1⟩ := hE.2.2 x T0 hl
  refine ⟨fun hx0 => ?_, fun hx1 => ?_⟩
  · obtain ⟨v0, hv0, hrest⟩ := h0 hx0
    exact ⟨v0, hv0, fun hx1 => let ⟨v1, hv1, hvr⟩ := hrest hx1; ⟨v1, hv1, fun _ => hvr⟩⟩
  · obtain ⟨v1, hv1, hrest⟩ := h1 hx1
    exact ⟨v1, hv1, fun hx0 => let ⟨v0, hv0, hvr⟩ := hrest hx0; ⟨v0, hv0, fun _ => hvr⟩⟩

end Layer3C

section Layer3D

open Inox.Semantics Inox.Bags Inox.Joined Inox.Simplified

lemma rhsWith_of_detC {O : Oracle} {P : Program} (hTW : O.TypingWF P)
    {q : Question} {β : Bool} (hD : O.DetC Inox.QEquiv.SQ q β) :
    O.rhsWith O.answer q = β := by
  let D : Question → Bool → Prop := fun q' γ' =>
    O.DetC Inox.QEquiv.SQ q' γ' ∧ O.rhsWith O.answer q' = γ'
  have hstep : ∀ q' γ', O.stepC Inox.QEquiv.SQ D q' γ' → D q' γ' := by
    intro q' γ' ⟨E, hED, hCF, hdet⟩
    refine ⟨fun D' hD' => hD' q' γ' ⟨E, fun r δ hr => (hED r δ hr).1 D' hD', hCF, hdet⟩, ?_⟩
    exact hdet O.answer hTW.respecting (fun r δ hr => hTW.detC r δ (hED r δ hr).1)
  exact (hD D hstep).2

lemma has_type_rhs_of_typingWF {O : Oracle} {P : Program} (hTW : O.TypingWF P)
    {env : Env} {v : Value} {T : Ty}
    (h : O.has_type P env v T = true) :
    O.rhsWith O.answer (Question.has_type P env v T) = true :=
  rhsWith_of_detC hTW (hTW.true_detC (Question.has_type P env v T) (by simp [Question.IsExt]) h)

lemma params_have_types_rhs_of_typingWF {O : Oracle} {P : Program} (hTW : O.TypingWF P)
    {env : Env} {vs : List Value} {ps : List Param}
    (h : O.params_have_types P env vs ps = true) :
    O.rhsWith O.answer (Question.params_have_types P env vs ps) = true :=
  rhsWith_of_detC hTW (hTW.true_detC (Question.params_have_types P env vs ps) (by simp [Question.IsExt]) h)

lemma have_types_rhs_of_typingWF {O : Oracle} {P : Program} (hTW : O.TypingWF P)
    {env : Env} {vs : List Value} {ts : List Ty}
    (h : O.have_types P env vs ts = true) :
    O.rhsWith O.answer (Question.have_types P env vs ts) = true :=
  rhsWith_of_detC hTW (hTW.true_detC (Question.have_types P env vs ts) (by simp [Question.IsExt]) h)

lemma all_have_type_rhs_of_typingWF {O : Oracle} {P : Program} (hTW : O.TypingWF P)
    {env : Env} {xs : List Value} {t : Ty}
    (h : O.all_have_type P env xs t = true) :
    O.rhsWith O.answer (Question.all_have_type P env xs t) = true :=
  rhsWith_of_detC hTW (hTW.true_detC (Question.all_have_type P env xs t) (by simp [Question.IsExt]) h)

lemma bag_has_type_rhs_of_typingWF {O : Oracle} {P : Program} (hTW : O.TypingWF P)
    {env : Env} {xs : List BagEntry} {t : Ty}
    (h : O.bag_has_type P env xs t = true) :
    O.rhsWith O.answer (Question.bag_has_type P env xs t) = true :=
  rhsWith_of_detC hTW (hTW.true_detC (Question.bag_has_type P env xs t) (by simp [Question.IsExt]) h)

lemma map_has_type_rhs_of_typingWF {O : Oracle} {P : Program} (hTW : O.TypingWF P)
    {env : Env} {xs : List MapEntry} {k v : Ty}
    (h : O.map_has_type P env xs k v = true) :
    O.rhsWith O.answer (Question.map_has_type P env xs k v) = true :=
  rhsWith_of_detC hTW (hTW.true_detC (Question.map_has_type P env xs k v) (by simp [Question.IsExt]) h)

lemma valRel_noBagKey_eq {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {τ0 : Ty} {v0 v1 : Value}
    (hNB : noBagKeyTy (lookupSortKey hG.keySorts) τ0 = true)
    (hV : ValRel O hG τ0 v0 v1) : v0 = v1 :=
  (valRel_noBagKey_eq_and_keyVal hO hG (sizeOf v0 + 1) τ0 v0 v1 (Nat.lt_succ_self _) hNB hV).1

lemma valRel_noBagKey_keyVal {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {τ0 : Ty} {v0 v1 : Value}
    (hNB : noBagKeyTy (lookupSortKey hG.keySorts) τ0 = true)
    (hV : ValRel O hG τ0 v0 v1) : KeyVal R0.ctors R0.sorts τ0 v0 :=
  (valRel_noBagKey_eq_and_keyVal hO hG (sizeOf v0 + 1) τ0 v0 v1 (Nat.lt_succ_self _) hNB hV).2

lemma valRel_bool_of {O : Oracle} {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re} {v0 v1 : Value}
    (hV : ValRel O hG .BooleanType v0 v1) : ∃ b, v0 = .BoolV b ∧ v1 = .BoolV b := by
  rw [ValRel.eq_def] at hV
  cases v0 <;> cases v1 <;> simp at hV
  subst hV; exact ⟨_, rfl, rfl⟩

lemma valRel_int_of {O : Oracle} {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re} {v0 v1 : Value}
    (hV : ValRel O hG .IntegerType v0 v1) : ∃ i, v0 = .IntV i ∧ v1 = .IntV i := by
  rw [ValRel.eq_def] at hV
  cases v0 <;> cases v1 <;> simp at hV
  subst hV; exact ⟨_, rfl, rfl⟩

lemma valRel_string_of {O : Oracle} {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re} {v0 v1 : Value}
    (hV : ValRel O hG .StringType v0 v1) : ∃ cs, v0 = .StringV cs ∧ v1 = .StringV cs ∧ valid_chars cs = true := by
  rw [ValRel.eq_def] at hV
  cases v0 <;> cases v1 <;> simp at hV
  rcases hV with ⟨rfl, hc⟩; exact ⟨_, rfl, rfl, hc⟩

lemma valRel_tuple_of {O : Oracle} {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re} {ts0 : List Ty} {v0 v1 : Value}
    (hV : ValRel O hG (.TupleType ts0) v0 v1) :
    ∃ vs0 vs1, v0 = .TupleV vs0 ∧ v1 = .TupleV vs1 ∧
      ts0.length = vs0.length ∧ vs0.length = vs1.length ∧
      ∀ (i : Nat) (h0 : i < vs0.length) (h1 : i < vs1.length) (ht : i < ts0.length),
        ValRel O hG ts0[i] vs0[i] vs1[i] := by
  rw [ValRel.eq_def] at hV
  cases v0 <;> cases v1 <;> simp at hV
  exact ⟨_, _, rfl, rfl, hV⟩

lemma valRel_set_of {O : Oracle} {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re} {u0 : Ty} {v0 v1 : Value}
    (hV : ValRel O hG (.SetType u0) v0 v1) :
    ∃ b0 b1 xs0 xs1, v0 = .SetV b0 xs0 ∧ v1 = .SetV b1 xs1 ∧
      erase b0 = u0 ∧ erase b1 = encTy N u0 ∧ xs0.length = xs1.length ∧
      ∀ (i : Nat) (h0 : i < xs0.length) (h1 : i < xs1.length), ValRel O hG u0 xs0[i] xs1[i] := by
  rw [ValRel.eq_def] at hV
  cases v0 <;> cases v1 <;> simp at hV
  exact ⟨_, _, _, _, rfl, rfl, hV⟩

lemma valRel_map_of {O : Oracle} {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re} {k0 v0_ty : Ty} {v0 v1 : Value}
    (hV : ValRel O hG (.MapType k0 v0_ty) v0 v1) :
    ∃ kt0 vt0 es0 d0 kt1 vt1 es1 d1,
      v0 = .MapV kt0 vt0 es0 d0 ∧ v1 = .MapV kt1 vt1 es1 d1 ∧
      erase kt0 = k0 ∧ erase vt0 = v0_ty ∧
      erase kt1 = encTy N k0 ∧ erase vt1 = encTy N v0_ty ∧
      ValRel O hG v0_ty d0 d1 ∧ es0.length = es1.length ∧
      ∀ (i : Nat) (h0 : i < es0.length) (h1 : i < es1.length),
        ValRel O hG k0 (mapEntryK es0[i]) (mapEntryK es1[i]) ∧
        ValRel O hG v0_ty (mapEntryV es0[i]) (mapEntryV es1[i]) := by
  rw [ValRel.eq_def] at hV
  cases v0 <;> cases v1 <;> simp at hV
  exact ⟨_, _, _, _, _, _, _, _, rfl, rfl, hV⟩

lemma valRel_bag_of {O : Oracle} {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re} {u0 : Ty} {v0 v1 : Value}
    (hV : ValRel O hG (.BagType u0) v0 v1) :
    ∃ t0 xs0, v0 = .BagV t0 xs0 ∧
      noBagKeyTy (lookupSortKey hG.keySorts) u0 = true ∧
      erase t0 = u0 ∧
      Inox.Bags.Canon valEq (KeyVal R0.ctors R0.sorts u0) xs0 ∧
      ∃ ys0, Inox.Bags.Canon valEq (KeyVal Re.ctors Re.sorts u0) ys0 ∧
        Inox.Bags.Enc O Re.program N (KeyVal Re.ctors Re.sorts u0) valEq ys0 v1 ∧
        (∀ w, KeyVal R0.ctors R0.sorts u0 w → Inox.Bags.mult valEq xs0 w = Inox.Bags.mult valEq ys0 w) := by
  rw [ValRel.eq_def] at hV
  cases v0 <;> simp at hV
  exact ⟨_, _, rfl, hV⟩

lemma valRel_adt_of {O : Oracle} {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re} {s : Id} {args0 : List Ty} {v0 v1 : Value}
    (hV : ValRel O hG (.ADTType s args0) v0 v1) :
    ∃ c vtps0 vs0 vtps1 vs1 stps si0 se0 fs0,
      v0 = .ADTV c vtps0 vs0 ∧ v1 = .ADTV c vtps1 vs1 ∧
      vtps0 = args0 ∧ vtps1 = encTys N args0 ∧
      lookup_sort R0.sorts s = .Ok (.Sort s stps si0 se0) ∧
      lookup_ctor R0.ctors c = .Ok (.Constructor c s fs0) ∧
      stps.length = args0.length ∧ vs0.length = fs0.length ∧ vs1.length = fs0.length ∧
      ∀ (i : Nat) (h0 : i < vs0.length) (h1 : i < vs1.length) (hf : i < fs0.length),
        let F := match fs0[i] with | .Param _ T => T
        ValRel O hG (erase (O.resolve (bind_types stps args0 []) F)) vs0[i] vs1[i] := by
  rw [ValRel.eq_def] at hV
  cases v0 <;> cases v1 <;> dsimp only at hV <;> try exact False.elim hV
  rcases hV with ⟨rfl, rfl, rfl, stps, si0, se0, fs0, hrest⟩
  exact ⟨_, _, _, _, _, stps, si0, se0, fs0, rfl, rfl, rfl, rfl, hrest⟩

private lemma keyVals_length : ∀ {cs ss Ts vs}, KeyVals cs ss Ts vs → Ts.length = vs.length
  | _, _, [], [], .nil => rfl
  | _, _, _ :: _, _ :: _, .cons _ hr => congrArg Nat.succ (keyVals_length hr)

private lemma keyVals_getElem : ∀ {cs ss} (ts : List Ty) (vs : List Value),
    KeyVals cs ss ts vs → ∀ (i : Nat) (ht : i < ts.length) (hv : i < vs.length), KeyVal cs ss ts[i] vs[i]
  | _, _, _ :: _, _ :: _, .cons hv _, 0, _, _ => hv
  | _, _, _ :: ts, _ :: vs, .cons _ hr, i + 1, ht, hv =>
    keyVals_getElem ts vs hr i (Nat.lt_of_succ_lt_succ ht) (Nat.lt_of_succ_lt_succ hv)

lemma valRel_refl_of_keyVal {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re) :
    ∀ (m : Nat) (τ0 : Ty) (v : Value),
      sizeOf v < m →
      noBagKeyTy (lookupSortKey hG.keySorts) τ0 = true →
      KeyVal R0.ctors R0.sorts τ0 v →
      ValRel O hG τ0 v v
  | 0, _, v, hm, _, _ => by omega
  | m + 1, τ0, v, hm, hNB, hKV => by
    cases hKV with
    | int i => rw [ValRel.eq_def]
    | bool b => rw [ValRel.eq_def]
    | unit => rw [ValRel.eq_def]; trivial
    | char h => rw [ValRel.eq_def]; exact ⟨rfl, h.1, h.2⟩
    | real hd hg => rw [ValRel.eq_def]; exact ⟨rfl, rfl, hd, hg⟩
    | str hxs => rw [ValRel.eq_def]; exact ⟨rfl, hxs⟩
    | bv hw hx => rw [ValRel.eq_def]; exact ⟨rfl, rfl, rfl, rfl, rfl, hw, hx.1, hx.2⟩
    | fp he hx => rw [ValRel.eq_def]; exact ⟨rfl, rfl, rfl, rfl, rfl, he, hx.1, hx.2.1, hx.2.2⟩
    | rm mode => rw [ValRel.eq_def]
    | tparam a i => rw [ValRel.eq_def]
    | @tuple Ts vs hKVs =>
      simp only [noBagKeyTy] at hNB
      have hlen : Ts.length = vs.length := keyVals_length hKVs
      rw [ValRel.eq_def]
      refine ⟨hlen, rfl, fun i h0 _ ht => ?_⟩
      have hsz : sizeOf vs[i] < m := by
        have hlt := sizeOf_getElem_lt vs h0
        have : sizeOf vs < sizeOf (Value.TupleV vs) := by
          simp only [Value.TupleV.sizeOf_spec]; omega
        omega
      have hNBt := noBagKeyTys_mem hNB (List.getElem_mem ht)
      have hKVi := keyVals_getElem Ts vs hKVs i ht h0
      exact valRel_refl_of_keyVal hO hG m Ts[i] vs[i] hsz hNBt hKVi
    | @adt c s args fs tparams vs hctor hsort hlen hKVs herase =>
      simp only [noBagKeyTy] at hNB
      cases hks : lookupSortKey hG.keySorts s with
      | none => rw [hks] at hNB; cases hNB
      | some stps =>
        rw [hks] at hNB
        simp only [Bool.and_eq_true, beq_iff_eq] at hNB
        obtain ⟨hstps, hNBargs⟩ := hNB
        obtain ⟨hnodup, hs0_eq, _hs_re, hctor_info⟩ := keySorts_sort_info hG hks
        rw [hs0_eq] at hsort
        cases hsort
        obtain ⟨_hc_re, hfs_info⟩ := hctor_info c fs hctor
        have hlen_vs : vs.length = fs.length := by
          have := keyVals_length hKVs
          simpa using this.symm
        have hargs_enc : encTys N args = args :=
          noBagKeyTys_encTys_eq N (lookupSortKey hG.keySorts) args hNBargs
        have herArgs : erase_all args = args :=
          noBagKeyTys_erase_all_self (lookupSortKey hG.keySorts) args hNBargs
        have hargsSelf : ∀ t ∈ args, erase t = t := fun t ht => erase_all_mem herArgs ht
        have hargsNb : ∀ p ∈ tparams.zip args, noBagKeyTy (lookupSortKey hG.keySorts) p.2 = true :=
          fun p hp => noBagKeyTys_mem hNBargs (List.of_mem_zip hp).2
        rw [ValRel.eq_def]
        refine ⟨rfl, rfl, hargs_enc.symm, tparams, none, none, fs, hs0_eq, hctor, hlen, hlen_vs, hlen_vs, ?_⟩
        intro i h0 _ hf
        obtain ⟨fi_nb, fi_bnd⟩ :=
          hfs_info (match fs[i] with | .Param fn _ => fn) (match fs[i] with | .Param _ T => T)
            (by cases hfp : fs[i]; exact hfp ▸ List.getElem_mem hf)
        have hres : erase (O.resolve (bind_types tparams args []) (match fs[i] with | .Param _ T => T)) =
            substTyG (tparams.zip args) (match fs[i] with | .Param _ T => T) :=
          substTyG_resolve_bind_key hO (lookupSortKey hG.keySorts) tparams args hnodup hlen hargsSelf
            (match fs[i] with | .Param _ T => T) fi_nb fi_bnd
        dsimp only
        rw [hres]
        have hKVi : KeyVal R0.ctors R0.sorts (substTyG (tparams.zip args) (match fs[i] with | .Param _ T => T)) vs[i] := by
          have hi' : i < (fs.map fun p => match p with | .Param _ F => substTyG (tparams.zip args) F).length := by
            simp [hf]
          have hkv := keyVals_getElem _ vs hKVs i hi' h0
          cases hfp : fs[i] with
          | Param _ FT =>
            simp only [List.getElem_map, hfp] at hkv
            exact hkv
        have hNBi : noBagKeyTy (lookupSortKey hG.keySorts)
            (substTyG (tparams.zip args) (match fs[i] with | .Param _ T => T)) = true :=
          noBagKeyTy_substTyG (lookupSortKey hG.keySorts) (tparams.zip args) hargsNb _ fi_nb
        have hsz : sizeOf vs[i] < m := by
          have hlt := sizeOf_getElem_lt vs h0
          have : sizeOf vs < sizeOf (Value.ADTV c args vs) := by
            simp only [Value.ADTV.sizeOf_spec]; omega
          omega
        exact valRel_refl_of_keyVal hO hG m _ vs[i] hsz hNBi hKVi

/-! ### Bag Decoding and Element Typing -/

inductive HasElem (N : Inox.Bags.Names) (k : Value) (n : Int) : Value → Prop
  | here (tps : List Ty) : HasElem N k n (.ADTV N.elem tps [k, .IntV n])
  | left (tps : List Ty) (op : Int) (l r : Value) :
    HasElem N k n l → HasElem N k n (.ADTV N.node tps [.IntV op, l, r])
  | right (tps : List Ty) (op : Int) (l r : Value) :
    HasElem N k n r → HasElem N k n (.ADTV N.node tps [.IntV op, l, r])

private lemma invariant_holds_rhs_of_typingWF {O : Oracle} {P : Program} (hTW : O.TypingWF P)
    {inv : Id} {tps : List Ty} {tenv : List TypeBinding} {v : Value}
    (h : O.invariant_holds P inv tps tenv v = true) :
    O.rhsWith O.answer (Question.invariant_holds P inv tps tenv v) = true :=
  rhsWith_of_detC hTW (hTW.true_detC (Question.invariant_holds P inv tps tenv v) (by simp [Question.IsExt]) h)

private lemma hasElem_nonneg {O : Oracle} {P : Program} (hO : O.Sound) (hTW : O.TypingWF P)
    {N : Inox.Bags.Names} {inv bi eq : Id} (hN : N.Distinct)
    (hB : Inox.Bags.HasBags N P) (hS : Inox.Bags.HasSort N inv bi eq P) :
    ∀ {t1 : Value} {etys1 : List TypeBinding} {A : Ty} {bs1 : List Binding} {k : Value} {n : Int},
      HasElem N k n t1 →
      O.has_type P (.Env etys1 bs1) t1 (.ADTType N.bag [A]) = true →
      0 ≤ n
  | _, etys1, A, bs1, k, n, .here tps, hht => by
    cases hP : P with
    | Program fs cs ss ints eqm ftys =>
      subst hP
      have hB' := hB
      have hS' := hS
      simp only [Inox.Bags.HasBags] at hB'
      simp only [Inox.Bags.HasSort] at hS'
      have hr := has_type_rhs_of_typingWF hTW hht
      simp only [Oracle.rhsWith, env_types, hB'.2.2, hS'.2.1, decide_true, Bool.true_and, Bool.and_eq_true] at hr
      have hir := invariant_holds_rhs_of_typingWF hTW hr.2.2
      simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true] at hir
      obtain ⟨fuel, r, hcall, hvh⟩ := hir
      by_contra hn
      have hlt : n < 0 := Int.lt_of_not_ge hn
      have hc1 : call_with O O.answer (.Program fs cs ss ints eqm ftys) true 2 inv
          [A] etys1 [.ADTV N.elem tps [k, .IntV n]] = .Ok (.BoolV false) := by
        rw [call_with, dite_eq_right_of_eq_false (eq_false (by omega))]
        simp only [hS'.1, bind_all, Inox.Bags.invBody]
        simp [eval, eval_or, eval_bool, lookup_var, env_vars, hB'.2.2,
          select_field, hN.key_value, arith_le, arith_lt, decide_eq_true hlt]
      have hdet := Inox.BridgeWith.call_det hO (by rw [hcall]; simp) (by rw [hc1]; simp)
      have heq_res := Result.Ok.inj (hcall.symm.trans (hdet.trans hc1))
      subst heq_res
      simp [value_holds_with] at hvh
  | _, etys1, A, bs1, k, n, .left tps op l r he, hht => by
    cases hP : P with
    | Program fs cs ss _ _ _ =>
      subst hP
      have hB' := hB
      have hS' := hS
      simp only [Inox.Bags.HasBags] at hB'
      simp only [Inox.Bags.HasSort] at hS'
      have hr := has_type_rhs_of_typingWF hTW hht
      simp only [Oracle.rhsWith, env_types, hB'.2.1, hS'.2.1, decide_true, Bool.true_and, Bool.and_eq_true] at hr
      have hp := params_have_types_rhs_of_typingWF hTW hr.2.1
      simp only [Oracle.rhsWith, env_bind, Bool.and_eq_true] at hp
      have hp2 := params_have_types_rhs_of_typingWF hTW hp.2
      simp only [Oracle.rhsWith, env_bind, Bool.and_eq_true] at hp2
      exact hasElem_nonneg hO hTW hN hB hS he hp2.1
  | _, etys1, A, bs1, k, n, .right tps op l r he, hht => by
    cases hP : P with
    | Program fs cs ss _ _ _ =>
      subst hP
      have hB' := hB
      have hS' := hS
      simp only [Inox.Bags.HasBags] at hB'
      simp only [Inox.Bags.HasSort] at hS'
      have hr := has_type_rhs_of_typingWF hTW hht
      simp only [Oracle.rhsWith, env_types, hB'.2.1, hS'.2.1, decide_true, Bool.true_and, Bool.and_eq_true] at hr
      have hp := params_have_types_rhs_of_typingWF hTW hr.2.1
      simp only [Oracle.rhsWith, env_bind, Bool.and_eq_true] at hp
      have hp2 := params_have_types_rhs_of_typingWF hTW hp.2
      simp only [Oracle.rhsWith, env_bind, Bool.and_eq_true] at hp2
      have hp3 := params_have_types_rhs_of_typingWF hTW hp2.2
      simp only [Oracle.rhsWith, env_bind, Bool.and_eq_true] at hp3
      exact hasElem_nonneg hO hTW hN hB hS he hp3.1

private lemma mult_nonneg_of_hasElem {O : Oracle} {P : Program} {N : Inox.Bags.Names} {w : Value}
    {t : Value} {d' : Nat} {m : Int}
    (hnn : ∀ k n, HasElem N k n t → 0 ≤ n)
    (hMult : Inox.Bags.Mult O P N t w d' m) :
    0 ≤ m := by
  induction hMult with
  | leaf => omega
  | elem tps k _ n same _ =>
    have := hnn k n (.here tps)
    split <;> omega
  | node tps op l r _ _ _ m1 m2 hml hmr ih1 ih2 =>
    have hm1 := ih1 fun k n h => hnn k n (.left tps op l r h)
    have hm2 := ih2 fun k n h => hnn k n (.right tps op l r h)
    simp only [Inox.Bags.combine]
    split_ifs <;> omega

lemma mult_pos_exists_elem {O : Oracle} {P : Program} {N : Inox.Bags.Names} {K : Value → Prop}
    (hN : N.Distinct) (hEq : Inox.Bags.KeyEq O P K valEq) {w : Value} (hw : K w) :
    ∀ {t : Value} {d ks} {d' : Nat} {m : Int},
      (∀ k n, HasElem N k n t → 0 ≤ n) →
      Inox.Bags.Shape N K t d ks →
      Inox.Bags.Mult O P N t w d' m →
      0 < m →
      ∃ k n, HasElem N k n t ∧ k = w ∧ 0 < n ∧ K k := by
  intro t d ks d' m hPos hSh hMult hm
  have aux : ∀ {t1 t2 : Value} {d ks d' m},
      t1 = t2 →
      (∀ k n, HasElem N k n t1 → 0 ≤ n) →
      Inox.Bags.Shape N K t1 d ks →
      Inox.Bags.Mult O P N t2 w d' m →
      0 < m →
      ∃ k n, HasElem N k n t1 ∧ k = w ∧ 0 < n ∧ K k := by
    intro t1 t2 d ks d' m hteq hnn hSh
    revert t2 d' m hteq
    induction hSh with
    | leaf tps =>
      intro t2 d' m hteq hMult hm
      cases hMult with
      | leaf => omega
      | elem => injection hteq with hc; exact absurd hc.symm hN.elem_leaf
      | node => injection hteq with hc; exact absurd hc.symm hN.node_leaf
    | elem tps k n hk =>
      intro t2 d' m hteq hMult hm
      cases hMult with
      | leaf => injection hteq with hc; exact absurd hc hN.elem_leaf
      | node => injection hteq with hc; exact absurd hc.symm hN.node_elem
      | elem _ _ _ _ same heq =>
        injection hteq with _ _ hargs
        injection hargs with hkw hrest
        injection hrest with hn
        injection hn with hnn_eq
        subst hkw hnn_eq
        have hsame : same = true ∧ 0 < n := by
          by_cases hs : same = true
          · simp [hs] at hm; exact ⟨hs, hm⟩
          · simp [hs] at hm
        have hv := heq 1
        rw [hEq.eq 1 k w hk hw] at hv
        cases hv
        simp only [valEq, decide_eq_true_eq] at hsame
        exact ⟨k, n, .here tps, hsame.1, hsame.2, hk⟩
    | node tps op l r _ _ _ _ hsl hsr ihl ihr =>
      intro t2 d' m hteq hMult hm
      cases hMult with
      | leaf => injection hteq with hc; exact absurd hc hN.node_leaf
      | elem => injection hteq with hc; exact absurd hc hN.node_elem
      | node _ op2 l2 r2 _ _ _ m1 m2 hml hmr =>
        injection hteq with _ _ hargs
        injection hargs with hop hrest
        injection hop with hop_eq
        injection hrest with hl_eq hrest2
        injection hrest2 with hr_eq
        subst hop_eq
        have hnnL : ∀ k n, HasElem N k n l → 0 ≤ n := fun k n h => hnn k n (.left tps op l r h)
        have hnnR : ∀ k n, HasElem N k n r → 0 ≤ n := fun k n h => hnn k n (.right tps op l r h)
        have hm2_nn : 0 ≤ m2 := mult_nonneg_of_hasElem hnnR (hr_eq ▸ hmr)
        simp only [Inox.Bags.combine] at hm
        by_cases hop0 : op = 0
        · simp only [hop0, ↓reduceIte] at hm
          by_cases hm1 : 0 < m1
          · obtain ⟨k, n, he, hkw, hn, hk⟩ := ihl hnnL hl_eq hml hm1
            exact ⟨k, n, .left tps op l r he, hkw, hn, hk⟩
          · have hm2 : 0 < m2 := by omega
            obtain ⟨k, n, he, hkw, hn, hk⟩ := ihr hnnR hr_eq hmr hm2
            exact ⟨k, n, .right tps op l r he, hkw, hn, hk⟩
        · simp only [hop0, ↓reduceIte] at hm
          by_cases hop1 : op = 1
          · simp only [hop1, ↓reduceIte] at hm
            split_ifs at hm with hle
            · omega
            · have hm1 : 0 < m1 := by omega
              obtain ⟨k, n, he, hkw, hn, hk⟩ := ihl hnnL hl_eq hml hm1
              exact ⟨k, n, .left tps op l r he, hkw, hn, hk⟩
          · simp only [hop1, ↓reduceIte] at hm
            split_ifs at hm with hle
            · obtain ⟨k, n, he, hkw, hn, hk⟩ := ihl hnnL hl_eq hml hm
              exact ⟨k, n, .left tps op l r he, hkw, hn, hk⟩
            · obtain ⟨k, n, he, hkw, hn, hk⟩ := ihr hnnR hr_eq hmr hm
              exact ⟨k, n, .right tps op l r he, hkw, hn, hk⟩
  exact aux rfl hPos hSh hMult hm

inductive ChainEnv (N : Inox.Bags.Names) (u0 : Ty) (etys0 : List TypeBinding) :
    List TypeBinding → Ty → Prop
  | base : ChainEnv N u0 etys0 etys0 u0
  | step {etys A} : ChainEnv N u0 etys0 etys A →
    ChainEnv N u0 etys0 (bind_types [N.T] [A] etys) (.TypeParameter N.T)

lemma chainEnv_resolve {O : Oracle} (hO : O.Sound) {N : Inox.Bags.Names} {u0 : Ty}
    {etys0 : List TypeBinding} :
    ∀ {etys : List TypeBinding} {A : Ty},
      ChainEnv N u0 etys0 etys A → O.resolve etys A = O.resolve etys0 u0
  | _, _, .base => rfl
  | _, _, .step hc => by
    rw [hO.resolve]
    simp [bind_types, lookup_type]
    exact chainEnv_resolve hO hc

lemma chainEnv_has_type_base {O : Oracle} {P : Program} (hTW : O.TypingWF P)
    {N : Inox.Bags.Names} {u0 : Ty} {etys0 : List TypeBinding} {k : Value} :
    ∀ {etys : List TypeBinding} {A : Ty},
      ChainEnv N u0 etys0 etys A →
      O.has_type P (.Env etys []) k A = true →
      O.has_type P (.Env etys0 []) k u0 = true
  | _, _, .base, h => h
  | _, _, .step hc, h => by
    have hr := has_type_rhs_of_typingWF hTW h
    simp only [Oracle.rhsWith, env_types, bind_types, lookup_type, ↓reduceDIte] at hr
    exact chainEnv_has_type_base hTW hc hr

lemma has_type_elem_of_hasElem {O : Oracle} {P : Program} (hTW : O.TypingWF P)
    {N : Inox.Bags.Names} {inv bi eq : Id} (hB : Inox.Bags.HasBags N P) (hS : Inox.Bags.HasSort N inv bi eq P)
    {u0 : Ty} {etys0 : List TypeBinding} {k : Value} {n : Int} :
    ∀ {t1 : Value} {etys1 : List TypeBinding} {A : Ty} {bs1 : List Binding},
      ChainEnv N u0 etys0 etys1 A →
      HasElem N k n t1 →
      O.has_type P (.Env etys1 bs1) t1 (.ADTType N.bag [A]) = true →
      O.has_type P (.Env etys0 []) k u0 = true
  | _, etys1, A, bs1, hc, .here tps, hht => by
    cases hP : P with
    | Program fs cs ss _ _ _ =>
      subst hP
      simp only [Inox.Bags.HasBags] at hB
      simp only [Inox.Bags.HasSort] at hS
      have hr := has_type_rhs_of_typingWF hTW hht
      simp only [Oracle.rhsWith, env_types, hB.2.2, hS.2.1, decide_true, Bool.true_and, Bool.and_eq_true] at hr
      have hp := params_have_types_rhs_of_typingWF hTW hr.2.1
      simp only [Oracle.rhsWith, env_types, env_bind, Bool.and_eq_true] at hp
      have htp := has_type_rhs_of_typingWF hTW hp.1
      simp only [Oracle.rhsWith, env_types, bind_types, lookup_type, ↓reduceDIte] at htp
      exact chainEnv_has_type_base hTW hc htp
  | _, etys1, A, bs1, hc, .left tps op l r he, hht => by
    cases hP : P with
    | Program fs cs ss _ _ _ =>
      subst hP
      simp only [Inox.Bags.HasBags] at hB
      simp only [Inox.Bags.HasSort] at hS
      have hr := has_type_rhs_of_typingWF hTW hht
      simp only [Oracle.rhsWith, env_types, hB.2.1, hS.2.1, decide_true, Bool.true_and, Bool.and_eq_true] at hr
      have hp := params_have_types_rhs_of_typingWF hTW hr.2.1
      simp only [Oracle.rhsWith, env_types, env_bind, Bool.and_eq_true] at hp
      have hp2 := params_have_types_rhs_of_typingWF hTW hp.2
      simp only [Oracle.rhsWith, env_types, env_bind, Bool.and_eq_true] at hp2
      exact has_type_elem_of_hasElem hTW hB hS (.step hc) he hp2.1
  | _, etys1, A, bs1, hc, .right tps op l r he, hht => by
    cases hP : P with
    | Program fs cs ss _ _ _ =>
      subst hP
      simp only [Inox.Bags.HasBags] at hB
      simp only [Inox.Bags.HasSort] at hS
      have hr := has_type_rhs_of_typingWF hTW hht
      simp only [Oracle.rhsWith, env_types, hB.2.1, hS.2.1, decide_true, Bool.true_and, Bool.and_eq_true] at hr
      have hp := params_have_types_rhs_of_typingWF hTW hr.2.1
      simp only [Oracle.rhsWith, env_types, env_bind, Bool.and_eq_true] at hp
      have hp2 := params_have_types_rhs_of_typingWF hTW hp.2
      simp only [Oracle.rhsWith, env_types, env_bind, Bool.and_eq_true] at hp2
      have hp3 := params_have_types_rhs_of_typingWF hTW hp2.2
      simp only [Oracle.rhsWith, env_types, env_bind, Bool.and_eq_true] at hp3
      exact has_type_elem_of_hasElem hTW hB hS (.step hc) he hp3.1

lemma decode_bag_of_has_type_Re {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re) (hTW1 : O.TypingWF Re.program)
    {t1 : Value} {u0 u1 : Ty} {env0 env1 : Env}
    (hNB : noBagKeyTy (lookupSortKey hG.keySorts) (erase (O.resolve (env_types env0) u0)) = true)
    (heq : erase (O.resolve (env_types env1) u1) = erase (O.resolve (env_types env0) u0))
    (hht : O.has_type Re.program env1 t1 (.ADTType N.bag [u1]) = true) :
    let τ0 := erase (O.resolve (env_types env0) u0)
    ∃ ys,
      Inox.Bags.Canon valEq (KeyVal R0.ctors R0.sorts τ0) ys ∧
      Inox.Bags.Enc O Re.program N (KeyVal Re.ctors Re.sorts τ0) valEq ys t1 ∧
      ValRel O hG (.BagType τ0) (.BagV τ0 ys) t1 ∧
      (∀ k m, BagEntry.BagEntry k m ∈ ys → 0 < m ∧ O.has_type Re.program (.Env (env_types env1) []) k u1 = true) := by
  intro τ0
  rcases env1 with ⟨etys1, bs1⟩
  dsimp only [env_types] at heq ⊢
  have hNB1 : noBagKeyTy (lookupSortKey hG.keySorts) (erase (O.resolve etys1 u1)) = true := by
    rw [heq]; exact hNB
  obtain ⟨ys, hCan1, hEnc1⟩ := decodeBag hO hG hTW1 (sizeOf t1 + 1) t1 u1 (.Env etys1 bs1)
    (Nat.lt_succ_self _) hNB1 hht
  simp only [env_types] at hCan1 hEnc1
  rw [heq] at hCan1 hEnc1
  have hCan0 : Inox.Bags.Canon valEq (KeyVal R0.ctors R0.sorts τ0) ys := by
    have hiff : ∀ v, KeyVal Re.ctors Re.sorts τ0 v → KeyVal R0.ctors R0.sorts τ0 v :=
      fun v => (keyVal_P0_iff_P1 hG.hkey hNB).2
    clear hEnc1 hht hNB1 heq
    induction ys with
    | nil => exact hCan1
    | cons e rest ih =>
      rcases e with ⟨k, m⟩
      simp only [Inox.Bags.Canon] at hCan1 ⊢
      exact ⟨hiff k hCan1.1, hCan1.2.1, hCan1.2.2.1, ih hCan1.2.2.2⟩
  have hValRel : ValRel O hG (.BagType τ0) (.BagV τ0 ys) t1 := by
    rw [ValRel.eq_def]
    exact ⟨hNB, erase_erase _, hCan0, ys, hCan1, hEnc1, fun _ _ => rfl⟩
  refine ⟨ys, hCan0, hEnc1, hValRel, fun k m hmem => ?_⟩
  have hm_pos : 0 < m := Inox.Bags.canon_pos hCan1 hmem
  have hKeyEq : Inox.Bags.KeyEq O Re.program (KeyVal Re.ctors Re.sorts τ0) valEq :=
    keyVal_keyEq hO Re.program τ0
  have hmult : Inox.Bags.mult valEq ys k = m := Inox.Bags.mult_mem hKeyEq hCan1 hmem
  obtain ⟨⟨d, ks, hSh⟩, ⟨d', hMultAll⟩⟩ := hEnc1
  have hk_key : KeyVal Re.ctors Re.sorts τ0 k := Inox.Bags.canon_key hCan1 hmem
  have hMult := hMultAll k hk_key
  rw [hmult] at hMult
  have hPos : ∀ k' n', HasElem N k' n' t1 → 0 ≤ n' :=
    fun k' n' he => hasElem_nonneg hO hTW1 (bags_dist hG) (bags_hasBags hG) (bags_hasSort hG) he hht
  obtain ⟨k', n', hElem, rfl, _, _⟩ := mult_pos_exists_elem (bags_dist hG) hKeyEq hk_key hPos hSh hMult hm_pos
  exact ⟨hm_pos, has_type_elem_of_hasElem hTW1 (bags_hasBags hG) (bags_hasSort hG) .base hElem hht⟩

/-! ### Bag Encoding (`encodeEntries` Typing and `ValRel`) -/

lemma chainEnv_det_has_type {O : Oracle} {N : Inox.Bags.Names} {P : Program}
    {u1 : Ty} {etys10 : List TypeBinding} {k : Value}
    (hDet0 : O.Det (Question.has_type P (.Env etys10 []) k u1) true) :
    ∀ {etys1 : List TypeBinding} {A : Ty},
      ChainEnv N u1 etys10 etys1 A →
      O.Det (Question.has_type P (.Env etys1 []) k A) true
  | _, _, .base => hDet0
  | _, _, .step hc => by
    apply Oracle.Det.step
    intro qa hqa
    simp only [Oracle.rhsWith, env_types, bind_types, lookup_type, ↓reduceDIte]
    exact hqa _ _ (chainEnv_det_has_type hDet0 hc)

lemma has_type_elem_gen {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    {u1 τ0 : Ty} {etys10 : List TypeBinding} {k : Value} {n : Int}
    (herase : erase (O.resolve etys10 u1) = τ0)
    (hDet0 : O.Det (Question.has_type Re.program (.Env etys10 []) k u1) true)
    (hn : 0 ≤ n) :
    ∀ {etys1 : List TypeBinding} {A : Ty},
      ChainEnv N u1 etys10 etys1 A →
      ∀ bs, O.Det (Question.has_type Re.program (.Env etys1 bs)
        (.ADTV N.elem [τ0] [k, .IntV n]) (.ADTType N.bag [A])) true
  | etys1, A, hc, bs => by
    have hDist := bags_dist hG
    have hBags := bags_hasBags hG
    have hSort := bags_hasSort hG
    have hRes : erase_all (O.resolve_all etys1 [A]) = [τ0] := by
      rw [hO.resolve_all]; dsimp only
      rw [hO.resolve_all]; dsimp only
      simp only [erase_all, chainEnv_resolve hO hc, herase]
    have hPht : O.Det (Question.params_have_types Re.program (.Env (bind_types [N.T] [A] etys1) [])
        [k, .IntV n] [Param.Param N.key (.TypeParameter N.T), Param.Param N.value .IntegerType]) true := by
      apply Oracle.Det.step
      intro qa hqa
      simp only [Oracle.rhsWith, env_bind, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · have htp : O.Det (Question.has_type Re.program (.Env (bind_types [N.T] [A] etys1) [])
            k (.TypeParameter N.T)) true := by
          apply Oracle.Det.step
          intro qa' hqa'
          simp only [Oracle.rhsWith, env_types, bind_types, lookup_type, ↓reduceDIte]
          exact hqa' _ _ (chainEnv_det_has_type hDet0 hc)
        exact hqa _ _ htp
      · have hrest : O.Det (Question.params_have_types Re.program
            (env_bind (Env.Env (bind_types [N.T] [A] etys1) []) N.key k)
            [.IntV n] [Param.Param N.value .IntegerType]) true := by
          apply Oracle.Det.step
          intro qa' hqa'
          simp only [Oracle.rhsWith, Bool.and_eq_true]
          refine ⟨?_, ?_⟩
          · have hint : O.Det (Question.has_type Re.program
                (env_bind (Env.Env (bind_types [N.T] [A] etys1) []) N.key k) (.IntV n) .IntegerType) true := by
              apply Oracle.Det.step
              intro _ _; rfl
            exact hqa' _ _ hint
          · have hnil : O.Det (Question.params_have_types Re.program
                (env_bind (env_bind (Env.Env (bind_types [N.T] [A] etys1) []) N.key k) N.value (.IntV n))
                [] []) true := by
              apply Oracle.Det.step; intro _ _; rfl
            exact hqa' _ _ hnil
        exact hqa _ _ hrest
    have hInv := Inox.Bags.inv_det (O := O) hDist hBags hSort [A] etys1
      (Or.inr (Or.inr ⟨[τ0], k, n, rfl, hn⟩))
    apply Oracle.Det.step
    intro qa hqa
    cases hP : Re.program with
    | Program fs cs ss _ _ _ =>
      have hB' := hBags; rw [hP] at hB'; simp only [Inox.Bags.HasBags] at hB'
      have hS' := hSort; rw [hP] at hS'; simp only [Inox.Bags.HasSort] at hS'
      simp only [Oracle.rhsWith, env_types, hB'.2.2, hS'.2.1, decide_true, Bool.true_and,
        Bool.and_eq_true, hRes, ← hP]
      exact ⟨hqa _ _ hPht, hqa _ _ hInv⟩

lemma has_type_encodeEntries_gen {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    {u1 τ0 : Ty} {etys10 : List TypeBinding}
    (herase : erase (O.resolve etys10 u1) = τ0) :
    ∀ {xs : List BagEntry} {etys1 : List TypeBinding} {A : Ty},
      (∀ k m, BagEntry.BagEntry k m ∈ xs → 0 < m ∧
        O.Det (Question.has_type Re.program (.Env etys10 []) k u1) true) →
      ChainEnv N u1 etys10 etys1 A →
      ∀ bs, O.Det (Question.has_type Re.program (.Env etys1 bs)
        (Inox.Bags.encodeEntries N τ0 xs) (.ADTType N.bag [A])) true
  | [], etys1, A, _, hc, bs => by
    have hDist := bags_dist hG
    have hBags := bags_hasBags hG
    have hSort := bags_hasSort hG
    have hRes : erase_all (O.resolve_all etys1 [A]) = [τ0] := by
      rw [hO.resolve_all]; dsimp only
      rw [hO.resolve_all]; dsimp only
      simp only [erase_all, chainEnv_resolve hO hc, herase]
    have hPht : O.Det (Question.params_have_types Re.program
        (.Env (bind_types [N.T] [A] etys1) []) [] []) true := by
      apply Oracle.Det.step; intro _ _; rfl
    have hInv := Inox.Bags.inv_det (O := O) hDist hBags hSort [A] etys1 (Or.inr (Or.inl ⟨[τ0], rfl⟩))
    simp only [Inox.Bags.encodeEntries, List.brecOn]
    apply Oracle.Det.step
    intro qa hqa
    cases hP : Re.program with
    | Program fs cs ss _ _ _ =>
      have hS' := hSort; rw [hP] at hS'; simp only [Inox.Bags.HasSort] at hS'
      simp only [Oracle.rhsWith, env_types, hS'.2.2, hS'.2.1, decide_true, Bool.true_and,
        Bool.and_eq_true, hRes, ← hP]
      exact ⟨hqa _ _ hPht, hqa _ _ hInv⟩
  | .BagEntry k m :: rest, etys1, A, hkAll, hc, bs => by
    have hDist := bags_dist hG
    have hBags := bags_hasBags hG
    have hSort := bags_hasSort hG
    have hRes : erase_all (O.resolve_all etys1 [A]) = [τ0] := by
      rw [hO.resolve_all]; dsimp only
      rw [hO.resolve_all]; dsimp only
      simp only [erase_all, chainEnv_resolve hO hc, herase]
    have hkm := hkAll k m (by simp)
    have hElem : ∀ bs', O.Det (Question.has_type Re.program (.Env (bind_types [N.T] [A] etys1) bs')
        (.ADTV N.elem [τ0] [k, .IntV m]) (.ADTType N.bag [.TypeParameter N.T])) true :=
      fun bs' => has_type_elem_gen hO hG herase hkm.2 (le_of_lt hkm.1) (.step hc) bs'
    have hRest : ∀ bs', O.Det (Question.has_type Re.program (.Env (bind_types [N.T] [A] etys1) bs')
        (Inox.Bags.encodeEntries N τ0 rest) (.ADTType N.bag [.TypeParameter N.T])) true :=
      has_type_encodeEntries_gen hO hG herase (fun k' m' hm' => hkAll k' m' (by simp [hm'])) (.step hc)
    have hPht : O.Det (Question.params_have_types Re.program
        (.Env (bind_types [N.T] [A] etys1) [])
        [.IntV 0, .ADTV N.elem [τ0] [k, .IntV m], Inox.Bags.encodeEntries N τ0 rest]
        [Param.Param N.op .IntegerType,
         Param.Param N.left (.ADTType N.bag [.TypeParameter N.T]),
         Param.Param N.right (.ADTType N.bag [.TypeParameter N.T])]) true := by
      apply Oracle.Det.step
      intro qa hqa
      simp only [Oracle.rhsWith, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · have hint : O.Det (Question.has_type Re.program (.Env (bind_types [N.T] [A] etys1) [])
            (.IntV 0) .IntegerType) true := by
          apply Oracle.Det.step; intro _ _; rfl
        exact hqa _ _ hint
      · have hp2 : O.Det (Question.params_have_types Re.program
            (env_bind (Env.Env (bind_types [N.T] [A] etys1) []) N.op (.IntV 0))
            [.ADTV N.elem [τ0] [k, .IntV m], Inox.Bags.encodeEntries N τ0 rest]
            [Param.Param N.left (.ADTType N.bag [.TypeParameter N.T]),
             Param.Param N.right (.ADTType N.bag [.TypeParameter N.T])]) true := by
          apply Oracle.Det.step
          intro qa2 hqa2
          simp only [Oracle.rhsWith, Bool.and_eq_true]
          refine ⟨hqa2 _ _ (hElem _), ?_⟩
          have hp3 : O.Det (Question.params_have_types Re.program
                (env_bind (env_bind (Env.Env (bind_types [N.T] [A] etys1) []) N.op (.IntV 0))
                  N.left (.ADTV N.elem [τ0] [k, .IntV m]))
                [Inox.Bags.encodeEntries N τ0 rest]
                [Param.Param N.right (.ADTType N.bag [.TypeParameter N.T])]) true := by
            apply Oracle.Det.step
            intro qa3 hqa3
            simp only [Oracle.rhsWith, Bool.and_eq_true]
            refine ⟨hqa3 _ _ (hRest _), ?_⟩
            have hnil : O.Det (Question.params_have_types Re.program
                (env_bind (env_bind (env_bind (Env.Env (bind_types [N.T] [A] etys1) []) N.op (.IntV 0))
                  N.left (.ADTV N.elem [τ0] [k, .IntV m])) N.right (Inox.Bags.encodeEntries N τ0 rest))
                [] []) true := by
              apply Oracle.Det.step; intro _ _; rfl
            exact hqa3 _ _ hnil
          exact hqa2 _ _ hp3
        exact hqa _ _ hp2
    have hInv := Inox.Bags.inv_det (O := O) hDist hBags hSort [A] etys1
      (Or.inl ⟨[τ0], [.IntV 0, .ADTV N.elem [τ0] [k, .IntV m], Inox.Bags.encodeEntries N τ0 rest], rfl⟩)
    simp only [Inox.Bags.encodeEntries, List.brecOn]
    apply Oracle.Det.step
    intro qa hqa
    cases hP : Re.program with
    | Program fs cs ss _ _ _ =>
      have hB' := hBags; rw [hP] at hB'; simp only [Inox.Bags.HasBags] at hB'
      have hS' := hSort; rw [hP] at hS'; simp only [Inox.Bags.HasSort] at hS'
      simp only [Oracle.rhsWith, env_types, hB'.2.1, hS'.2.1, decide_true, Bool.true_and,
        Bool.and_eq_true, hRes, ← hP]
      exact ⟨hqa _ _ hPht, hqa _ _ hInv⟩

lemma has_type_encodeEntries_of_elem_det {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    {u1 τ0 : Ty} {env1 : Env} {xs : List BagEntry}
    (herase : erase (O.resolve (env_types env1) u1) = τ0)
    (hAll : ∀ k m, BagEntry.BagEntry k m ∈ xs → 0 < m ∧
      O.Det (Question.has_type Re.program (.Env (env_types env1) []) k u1) true) :
    O.Det (Question.has_type Re.program env1 (Inox.Bags.encodeEntries N τ0 xs) (.ADTType N.bag [u1])) true := by
  rcases env1 with ⟨etys1, bs1⟩
  exact has_type_encodeEntries_gen hO hG herase hAll .base bs1

lemma valRel_encodeEntries {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    {t0 τ0 : Ty} {xs : List BagEntry}
    (hNB : noBagKeyTy (lookupSortKey hG.keySorts) τ0 = true)
    (herase : erase t0 = τ0)
    (hCan0 : Inox.Bags.Canon valEq (KeyVal R0.ctors R0.sorts τ0) xs) :
    ValRel O hG (.BagType τ0) (.BagV t0 xs) (Inox.Bags.encodeEntries N τ0 xs) := by
  have hCan1 : Inox.Bags.Canon valEq (KeyVal Re.ctors Re.sorts τ0) xs := by
    have hiff : ∀ v, KeyVal R0.ctors R0.sorts τ0 v → KeyVal Re.ctors Re.sorts τ0 v :=
      fun v => (keyVal_P0_iff_P1 hG.hkey hNB).1
    clear herase
    induction xs with
    | nil => exact hCan0
    | cons e rest ih =>
      rcases e with ⟨k, m⟩
      simp only [Inox.Bags.Canon] at hCan0 ⊢
      exact ⟨hiff k hCan0.1, hCan0.2.1, hCan0.2.2.1, ih hCan0.2.2.2⟩
  have hEnc1 := Inox.Bags.enc_entries (N := N) (keyVal_keyEq hO Re.program τ0) τ0 hCan1
  rw [ValRel.eq_def]
  exact ⟨hNB, herase, hCan0, xs, hCan1, hEnc1, fun _ _ => rfl⟩

/-! ### `value_eq` Simulation for Keys and Bags -/

lemma valRel_noBagKey_value_eq {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    {τ0 : Ty} {a0 a1 b0 b1_v : Value}
    (hNB : noBagKeyTy (lookupSortKey hG.keySorts) τ0 = true)
    (ha : ValRel O hG τ0 a0 a1) (hb : ValRel O hG τ0 b0 b1_v) (fuel : Int) :
    O.value_eq R0.program fuel a0 b0 = .Ok (valEq a0 b0) ∧
    O.value_eq Re.program fuel a1 b1_v = .Ok (valEq a0 b0) := by
  obtain ⟨rfl, hKa⟩ := valRel_noBagKey_eq_and_keyVal hO hG (sizeOf a0 + 1) τ0 a0 a1 (Nat.lt_succ_self _) hNB ha
  obtain ⟨rfl, hKb⟩ := valRel_noBagKey_eq_and_keyVal hO hG (sizeOf b0 + 1) τ0 b0 b1_v (Nat.lt_succ_self _) hNB hb
  have hKa1 := (keyVal_P0_iff_P1 hG.hkey hNB).1 hKa
  have hKb1 := (keyVal_P0_iff_P1 hG.hkey hNB).1 hKb
  exact ⟨(keyVal_keyEq hO R0.program τ0).eq fuel a0 b0 hKa hKb,
    (keyVal_keyEq hO Re.program τ0).eq fuel a0 b0 hKa1 hKb1⟩

open Classical in
lemma valRel_bag_value_eq {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    {τ0 : Ty} {a0 a1 b0 b1_v : Value}
    (ha : ValRel O hG (.BagType τ0) a0 a1) (hb : ValRel O hG (.BagType τ0) b0 b1_v) :
    ∃ r : Bool,
      (∀ fuel : Int, O.value_eq R0.program fuel a0 b0 = .Ok r) ∧
      ((∀ fuel : Int,
          fcallA (asmC noGraph O Re.program) noGraph O Re.program fuel eq [τ0] [] [a1, b1_v] = .Ok (.BoolV r) ∨
          fcallA (asmC noGraph O Re.program) noGraph O Re.program fuel eq [τ0] [] [a1, b1_v] = .OutOfFuel) ∧
        ∃ m : Int, ∀ fuel : Int, m ≤ fuel →
          fcallA (asmC noGraph O Re.program) noGraph O Re.program fuel eq [τ0] [] [a1, b1_v] = .Ok (.BoolV r)) := by
  obtain ⟨ta, xsa, rfl, hNBa, _, hCana, xs1, hCan1a, hEnc1a, hma⟩ := valRel_bag_of ha
  obtain ⟨tb, ysa, rfl, _, _, hCanb, ys1, hCan1b, hEnc1b, hmb⟩ := valRel_bag_of hb
  have hKeyEq0 := keyVal_keyEq hO R0.program τ0
  have hKeyEq1 := keyVal_keyEq hO Re.program τ0
  have hveq0 := fun fuel => Inox.Bags.bag_value_eq hO hKeyEq0 hCana hCanb ta tb (fuel := fuel)
  have hne : b1 ≠ b2 := (bagsCheck_sound hG.hbags).2.2.2.2.2.2
  have henc := Inox.Bags.enc_equal hO (bags_dist hG) (bags_hasBags hG) (bags_hasEquals hG) hne hKeyEq1
    hCan1a hCan1b hEnc1a hEnc1b (tps := [τ0])
  by_cases h0 : ∀ w, KeyVal (ctorsOf R0.program) (sortsOf R0.program) τ0 w →
      Inox.Bags.mult valEq xsa w = Inox.Bags.mult valEq ysa w
  · have h1 : ∀ w, KeyVal (ctorsOf Re.program) (sortsOf Re.program) τ0 w →
        Inox.Bags.mult valEq xs1 w = Inox.Bags.mult valEq ys1 w := by
      intro w hw1
      dsimp only [ctorsOf, sortsOf, InputRead.program] at hw1
      have hw0 := (keyVal_P0_iff_P1 hG.hkey hNBa).2 hw1
      rw [← hma w hw0, ← hmb w hw0]
      exact h0 w hw0
    rw [decide_eq_true h0] at hveq0
    rw [decide_eq_true h1] at henc
    exact ⟨true, hveq0, henc⟩
  · have h1 : ¬∀ w, KeyVal (ctorsOf Re.program) (sortsOf Re.program) τ0 w →
        Inox.Bags.mult valEq xs1 w = Inox.Bags.mult valEq ys1 w := by
      intro hw1; apply h0; intro w hw0
      dsimp only [ctorsOf, sortsOf, InputRead.program] at hw0 hw1
      have hw1' := (keyVal_P0_iff_P1 hG.hkey hNBa).1 hw0
      rw [hma w hw0, hmb w hw0]
      exact hw1 w hw1'
    rw [decide_eq_false h0] at hveq0
    rw [decide_eq_false h1] at henc
    exact ⟨false, hveq0, henc⟩

/-! ### Value Encoder, `OfTy`, and `FieldFns` -/

mutual
def encGenVal (N : BagNames) : Value → Value
  | .TupleV vs => .TupleV (encGenValList N vs)
  | .SetV b xs => .SetV (encTy N b) (encGenValList N xs)
  | .BagV b xs => Inox.Bags.encodeEntries N (erase b) xs
  | .MapV kt vt es d => .MapV (encTy N kt) (encTy N vt) (encGenMap N es) (encGenVal N d)
  | .ADTV c tps vs => .ADTV c (encTys N tps) (encGenValList N vs)
  | v => v

def encGenValList (N : BagNames) : List Value → List Value
  | [] => []
  | v :: vs => encGenVal N v :: encGenValList N vs

def encGenMap (N : BagNames) : List MapEntry → List MapEntry
  | [] => []
  | .MapEntry k v :: es => .MapEntry (encGenVal N k) (encGenVal N v) :: encGenMap N es
end

lemma encGenValList_eq_map (N : BagNames) : ∀ vs : List Value,
    encGenValList N vs = vs.map (encGenVal N)
  | [] => rfl
  | v :: vs => by simp [encGenValList, encGenValList_eq_map N vs]

lemma encGenVal_noBagKey {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re) :
    ∀ (m : Nat) (τ0 : Ty) (v : Value),
      sizeOf v < m →
      noBagKeyTy (lookupSortKey hG.keySorts) τ0 = true →
      KeyVal R0.ctors R0.sorts τ0 v →
      encGenVal N v = v
  | 0, _, v, hm, _, _ => by omega
  | m + 1, τ0, v, hm, hNB, hKV => by
    cases hKV with
    | int | bool | unit | char | real | str | bv | fp | rm | tparam => rfl
    | @tuple Ts vs hKVs =>
      simp only [noBagKeyTy] at hNB
      simp only [encGenVal, encGenValList_eq_map]
      congr 1
      have hlen : Ts.length = vs.length := keyVals_length hKVs
      apply List.ext_getElem (by simp)
      intro i h1 h2
      have hsz : sizeOf vs[i] < m := by
        have hlt := sizeOf_getElem_lt vs h2
        have : sizeOf vs < sizeOf (Value.TupleV vs) := by
          simp only [Value.TupleV.sizeOf_spec]; omega
        omega
      have hlt : i < Ts.length := by omega
      have hNBt := noBagKeyTys_mem hNB (List.getElem_mem hlt)
      have hKVi := keyVals_getElem Ts vs hKVs i hlt h2
      simpa using encGenVal_noBagKey hO hG m Ts[i] vs[i] hsz hNBt hKVi
    | @adt c s args fs tparams vs hctor hsort hlen hKVs herase =>
      simp only [noBagKeyTy] at hNB
      cases hks : lookupSortKey hG.keySorts s with
      | none => rw [hks] at hNB; cases hNB
      | some stps =>
        rw [hks] at hNB
        simp only [Bool.and_eq_true, beq_iff_eq] at hNB
        obtain ⟨hstps, hNBargs⟩ := hNB
        obtain ⟨_hstps_nd, hs0_eq, _hs_re, hctor_info⟩ := keySorts_sort_info hG hks
        rw [hs0_eq] at hsort
        cases hsort
        obtain ⟨_hc_re, hfs_info⟩ := hctor_info c fs hctor
        have hlen_vs : vs.length = fs.length := by
          have := keyVals_length hKVs
          simpa using this.symm
        have hargs_enc : encTys N args = args :=
          noBagKeyTys_encTys_eq N (lookupSortKey hG.keySorts) args hNBargs
        simp only [encGenVal, encGenValList_eq_map, hargs_enc]
        congr 1
        apply List.ext_getElem (by simp)
        intro i h1 h2
        have hf : i < fs.length := by omega
        have hi' : i < (fs.map fun p => match p with | .Param _ F => substTyG (tparams.zip args) F).length := by
          simp [hf]
        have hKVi : KeyVal R0.ctors R0.sorts
            (substTyG (tparams.zip args) (match fs[i] with | .Param _ T => T)) vs[i] := by
          have hkv := keyVals_getElem _ vs hKVs i hi' h2
          cases hfp : fs[i] with
          | Param _ FT =>
            simp only [List.getElem_map, hfp] at hkv
            exact hkv
        have fi_nb : noBagKeyTy (lookupSortKey hG.keySorts) (match fs[i] with | .Param _ T => T) = true :=
          (hfs_info (match fs[i] with | .Param fn _ => fn) (match fs[i] with | .Param _ T => T)
            (by cases hfp : fs[i]; exact hfp ▸ List.getElem_mem hf)).1
        have hargsNb : ∀ p ∈ tparams.zip args, noBagKeyTy (lookupSortKey hG.keySorts) p.2 = true :=
          fun p hp => noBagKeyTys_mem hNBargs (List.of_mem_zip hp).2
        have hNBi : noBagKeyTy (lookupSortKey hG.keySorts)
            (substTyG (tparams.zip args) (match fs[i] with | .Param _ T => T)) = true :=
          noBagKeyTy_substTyG (lookupSortKey hG.keySorts) (tparams.zip args) hargsNb _ fi_nb
        have hsz : sizeOf vs[i] < m := by
          have hlt := sizeOf_getElem_lt vs h2
          have : sizeOf vs < sizeOf (Value.ADTV c args vs) := by
            simp only [Value.ADTV.sizeOf_spec]; omega
          omega
        simpa using encGenVal_noBagKey hO hG m _ vs[i] hsz hNBi hKVi

lemma lookup_zip_erase_all : ∀ (tparams : List Id) (tps : List Ty) (a : Id),
    List.lookup a (tparams.zip (erase_all tps)) = (List.lookup a (tparams.zip tps)).map erase
  | [], _, _ => by simp
  | _, [], _ => by simp [erase_all]
  | x :: xs, t :: ts, a => by
    simp only [erase_all, List.zip_cons_cons, List.lookup]
    by_cases hax : a = x
    · subst hax; simp
    · have hne : (a == x) = false := beq_false_of_ne hax
      simp only [hne]
      exact lookup_zip_erase_all xs ts a

private lemma substTys_eq_map (σ : List (Id × Ty)) :
    ∀ ts : List Ty, Inox.Simplified.substTys σ ts = ts.map (Inox.Simplified.substTy σ)
  | [] => rfl
  | _ :: ts => by simp [Inox.Simplified.substTys, substTys_eq_map σ ts]

inductive OfTySub : Ty → Ty → Prop
  | refl (T : Ty) : OfTySub T T
  | erase_left (T : Ty) : OfTySub T (erase T)
  | adt (s : Id) (args0 args1 : List Ty) :
      args0.length = args1.length →
      erase_all args0 = erase_all args1 →
      (∀ (i : Nat) (h0 : i < args0.length) (h1 : i < args1.length), OfTySub args0[i] args1[i]) →
      OfTySub (.ADTType s args0) (.ADTType s args1)

lemma ofTySub_erase : ∀ {T0 T1 : Ty}, OfTySub T0 T1 → erase T0 = erase T1
  | _, _, .refl _ => rfl
  | T, _, .erase_left _ => (erase_erase T).symm
  | _, _, .adt s _ _ _ her _ => by simp [erase, her]

mutual
lemma ofTySub_substTy {σ0 σ1 : List (Id × Ty)}
    (hσ : ∀ a, match List.lookup a σ0, List.lookup a σ1 with
      | some u0, some u1 => OfTySub u0 u1
      | none, none => True
      | _, _ => False) :
    ∀ F : Ty, OfTySub (Inox.Simplified.substTy σ0 F) (Inox.Simplified.substTy σ1 F)
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TupleType _ | .SetType _
  | .BagType _ | .MapType _ _ | .FunctionType _ _ | .RefinementType _ _ _
  | .PropType | .PiType _ _ | .SigmaType _ _ => .refl _
  | .TypeParameter a => by
    simp only [Inox.Simplified.substTy]
    have ha := hσ a
    cases h0 : List.lookup a σ0 with
    | none =>
      cases h1 : List.lookup a σ1 with
      | none => exact .refl _
      | some u1 => simp [h0, h1] at ha
    | some u0 =>
      cases h1 : List.lookup a σ1 with
      | none => simp [h0, h1] at ha
      | some u1 => simp only [h0, h1] at ha; exact ha
  | .ADTType s args => by
    simp only [Inox.Simplified.substTy]
    have h := ofTySub_substTys hσ args
    exact .adt s _ _ h.1 h.2.1 h.2.2

lemma ofTySub_substTys {σ0 σ1 : List (Id × Ty)}
    (hσ : ∀ a, match List.lookup a σ0, List.lookup a σ1 with
      | some u0, some u1 => OfTySub u0 u1
      | none, none => True
      | _, _ => False) :
    ∀ ts : List Ty,
      (Inox.Simplified.substTys σ0 ts).length = (Inox.Simplified.substTys σ1 ts).length ∧
      erase_all (Inox.Simplified.substTys σ0 ts) = erase_all (Inox.Simplified.substTys σ1 ts) ∧
      ∀ (i : Nat) (h0 : i < (Inox.Simplified.substTys σ0 ts).length)
          (h1 : i < (Inox.Simplified.substTys σ1 ts).length),
        OfTySub (Inox.Simplified.substTys σ0 ts)[i] (Inox.Simplified.substTys σ1 ts)[i]
  | [] => by simp [Inox.Simplified.substTys]
  | t :: ts => by
    have ht := ofTySub_substTy hσ t
    have ih := ofTySub_substTys hσ ts
    refine ⟨by simp [Inox.Simplified.substTys, ih.1], ?_, ?_⟩
    · simp only [Inox.Simplified.substTys, erase_all, ofTySub_erase ht, ih.2.1]
    · intro i h0 h1
      cases i with
      | zero => simpa [Inox.Simplified.substTys] using ht
      | succ j =>
        simpa [Inox.Simplified.substTys] using
          ih.2.2 j (by simpa [Inox.Simplified.substTys] using Nat.lt_of_succ_lt_succ h0)
            (by simpa [Inox.Simplified.substTys] using Nat.lt_of_succ_lt_succ h1)
end

lemma subst_zip_ofTySub : ∀ (tparams : List Id) (args0 args1 : List Ty),
    args0.length = args1.length →
    (∀ (i : Nat) (h0 : i < args0.length) (h1 : i < args1.length), OfTySub args0[i] args1[i]) →
    ∀ a, match List.lookup a (tparams.zip args0), List.lookup a (tparams.zip args1) with
      | some u0, some u1 => OfTySub u0 u1
      | none, none => True
      | _, _ => False
  | [], _, _, _, _, _ => by simp
  | _, [], args1, hlen, _, _ => by cases args1 with | nil => simp | cons => simp at hlen
  | x :: xs, t0 :: ts0, [], hlen, _, _ => by simp at hlen
  | x :: xs, t0 :: ts0, t1 :: ts1, hlen, hargs, a => by
    simp only [List.zip_cons_cons, List.lookup]
    by_cases hax : a = x
    · subst hax; simp only [beq_self_eq_true]
      exact hargs 0 (by simp) (by simp)
    · have hne : (a == x) = false := beq_false_of_ne hax
      simp only [hne]
      exact subst_zip_ofTySub xs ts0 ts1 (by simpa using hlen)
        (fun i h0 h1 => hargs (i + 1) (by simpa using Nat.succ_lt_succ h0)
          (by simpa using Nat.succ_lt_succ h1)) a

lemma erase_all_getElem (ts : List Ty) (i : Nat) (hi : i < ts.length)
    (hi' : i < (erase_all ts).length) : (erase_all ts)[i] = erase ts[i] := by
  induction ts generalizing i with
  | nil => simp at hi
  | cons t ts ih =>
    cases i with
    | zero => simp [erase_all]
    | succ j =>
      simp only [erase_all, List.getElem_cons_succ]
      exact ih j (by simpa using Nat.lt_of_succ_lt_succ hi)
        (by simpa [erase_all] using Nat.lt_of_succ_lt_succ hi')

mutual
lemma ofTy_of_ofTySub {cs : List Constructor} {ss : List ADTSort} :
    ∀ (m k : Nat) {T0 T1 : Ty} {v : Value},
      sizeOf v < m →
      sizeOf T0 < k →
      OfTySub T0 T1 →
      Inox.Simplified.OfTy cs ss T0 v →
      Inox.Simplified.OfTy cs ss T1 v
  | 0, _, _, _, _, hm, _, _, _ => by omega
  | _, 0, _, _, _, _, hk, _, _ => by omega
  | m + 1, k + 1, T0, T1, v, hm, hk, hSub, h0 => by
    cases hSub with
    | refl _ => exact h0
    | erase_left _ =>
      cases h0 with
      | int i => exact .int i
      | bool b => exact .bool b
      | real h => exact .real h
      | bv h => exact .bv h
      | char h => exact .char h
      | unit => exact .unit
      | fp h => exact .fp h
      | rm mode => exact .rm mode
      | str h => exact .str h
      | tparam a i => exact .tparam a i
      | fn => exact .fn
      | @refine x b p _ hb =>
        have hlt : sizeOf b < k := by
          simp only [Ty.RefinementType.sizeOf_spec] at hk; omega
        exact ofTy_of_ofTySub (m + 1) k hm hlt (.erase_left b) hb
      | @set A A' xs hx =>
        refine .set fun y hy => ofTy_of_ofTySub m (sizeOf A + 1) ?_ (Nat.lt_succ_self _)
          (.erase_left A) (hx y hy)
        have hlt := List.sizeOf_lt_of_mem hy
        have : sizeOf xs < sizeOf (Value.SetV A' xs) := by
          simp only [Value.SetV.sizeOf_spec]; omega
        omega
      | @map A B A' B' es d hks hws hd =>
        refine .map (fun x y hmem => ?_) (fun x y hmem => ?_) ?_
        · refine ofTy_of_ofTySub m (sizeOf A + 1) ?_ (Nat.lt_succ_self _) (.erase_left A) (hks x y hmem)
          have h1 : sizeOf x < sizeOf (MapEntry.MapEntry x y) := by
            simp only [MapEntry.MapEntry.sizeOf_spec]; omega
          have h2 := List.sizeOf_lt_of_mem hmem
          have h3 : sizeOf es < sizeOf (Value.MapV A' B' es d) := by
            simp only [Value.MapV.sizeOf_spec]; omega
          omega
        · refine ofTy_of_ofTySub m (sizeOf B + 1) ?_ (Nat.lt_succ_self _) (.erase_left B) (hws x y hmem)
          have h1 : sizeOf y < sizeOf (MapEntry.MapEntry x y) := by
            simp only [MapEntry.MapEntry.sizeOf_spec]; omega
          have h2 := List.sizeOf_lt_of_mem hmem
          have h3 : sizeOf es < sizeOf (Value.MapV A' B' es d) := by
            simp only [Value.MapV.sizeOf_spec]; omega
          omega
        · refine ofTy_of_ofTySub m (sizeOf B + 1) ?_ (Nat.lt_succ_self _) (.erase_left B) hd
          have h3 : sizeOf d < sizeOf (Value.MapV A' B' es d) := by
            simp only [Value.MapV.sizeOf_spec]; omega
          omega
      | @tuple Ts vs hts =>
        refine .tuple (ofTys_tuple_erase m Ts vs ?_ hts)
        intro w hw
        have hlt := List.sizeOf_lt_of_mem hw
        have : sizeOf vs < sizeOf (Value.TupleV vs) := by
          simp only [Value.TupleV.sizeOf_spec]; omega
        omega
      | @adt c s tps fs vs tparams inv0 eq0 hc hs hl hvs vtps he =>
        refine .adt hc hs (by simp [hl, erase_all_length]) ?_
          (by rw [← he, erase_all_erase_all])
        have hmem_sz : ∀ w ∈ vs, sizeOf w < m := by
          intro w hw
          have hlt := List.sizeOf_lt_of_mem hw
          have : sizeOf vs < sizeOf (Value.ADTV c vtps vs) := by
            simp only [Value.ADTV.sizeOf_spec]; omega
          omega
        have hzip := subst_zip_ofTySub tparams tps (erase_all tps)
          (by simp [erase_all_length])
          (fun i hi1 hi2 => by
            rw [erase_all_getElem tps i hi1 hi2]
            exact .erase_left tps[i])
        exact ofTys_substParams_sub m (tparams.zip tps) (tparams.zip (erase_all tps)) hzip fs vs hmem_sz hvs
    | adt s args0 args1 hlen herase hargs =>
      cases h0 with
      | @adt c _ _ fs vs tparams inv0 eq0 hc hs hl hvs vtps he =>
        refine .adt hc hs (by omega) ?_ (by rw [← herase]; exact he)
        have hmem_sz : ∀ w ∈ vs, sizeOf w < m := by
          intro w hw
          have hlt := List.sizeOf_lt_of_mem hw
          have : sizeOf vs < sizeOf (Value.ADTV c vtps vs) := by
            simp only [Value.ADTV.sizeOf_spec]; omega
          omega
        have hzip := subst_zip_ofTySub tparams args0 args1 hlen hargs
        exact ofTys_substParams_sub m (tparams.zip args0) (tparams.zip args1) hzip fs vs hmem_sz hvs
termination_by m k _ _ _ _ _ _ _ => (m, 0, k)
decreasing_by
  all_goals (simp_wf; first
    | exact Prod.Lex.left _ _ (by omega)
    | exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))
    | exact Prod.Lex.right _ (Prod.Lex.right _ (by omega)))

lemma ofTys_tuple_erase {cs : List Constructor} {ss : List ADTSort} (m : Nat) :
    ∀ (ts : List Ty) (ws : List Value),
      (∀ w ∈ ws, sizeOf w < m) →
      Inox.Simplified.OfTys cs ss (ts.map (Param.Param "")) ws →
      Inox.Simplified.OfTys cs ss ((erase_all ts).map (Param.Param "")) ws
  | [], [], _, .nil => .nil
  | t :: ts, w :: ws, hwsz, .cons hw hws =>
    .cons (ofTy_of_ofTySub m (sizeOf t + 1) (hwsz w (by simp))
      (Nat.lt_succ_self _) (.erase_left t) hw)
      (ofTys_tuple_erase m ts ws (fun u hu => hwsz u (by simp [hu])) hws)
termination_by ts _ _ _ => (m, 1, sizeOf ts)
decreasing_by
  all_goals (simp_wf; first
    | exact Prod.Lex.left _ _ (by omega)
    | exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))
    | exact Prod.Lex.right _ (Prod.Lex.right _ (by omega)))

lemma ofTys_substParams_sub {cs : List Constructor} {ss : List ADTSort} (m : Nat)
    (σ0 σ1 : List (Id × Ty))
    (hzip : ∀ a, match List.lookup a σ0, List.lookup a σ1 with
      | some u0, some u1 => OfTySub u0 u1
      | none, none => True
      | _, _ => False) :
    ∀ (ps : List Param) (ws : List Value),
      (∀ w ∈ ws, sizeOf w < m) →
      Inox.Simplified.OfTys cs ss (Inox.Simplified.substParams σ0 ps) ws →
      Inox.Simplified.OfTys cs ss (Inox.Simplified.substParams σ1 ps) ws
  | [], [], _, .nil => .nil
  | .Param _ F :: ps, w :: ws, hwsz, .cons hw hws =>
    .cons (ofTy_of_ofTySub m (sizeOf (Inox.Simplified.substTy σ0 F) + 1) (hwsz w (by simp))
      (Nat.lt_succ_self _) (ofTySub_substTy hzip F) hw)
      (ofTys_substParams_sub m σ0 σ1 hzip ps ws (fun u hu => hwsz u (by simp [hu])) hws)
termination_by ps _ _ _ => (m, 1, sizeOf ps)
decreasing_by
  all_goals (simp_wf; first
    | exact Prod.Lex.left _ _ (by omega)
    | exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))
    | exact Prod.Lex.right _ (Prod.Lex.right _ (by omega)))
end

lemma ofTy_erase_fwd {cs : List Constructor} {ss : List ADTSort} {T : Ty} {v : Value}
    (h : Inox.Simplified.OfTy cs ss T v) : Inox.Simplified.OfTy cs ss (erase T) v :=
  ofTy_of_ofTySub (sizeOf v + 1) (sizeOf T + 1) (Nat.lt_succ_self _) (Nat.lt_succ_self _) (.erase_left T) h

lemma lookup_zip_encTys (N : BagNames) : ∀ (tparams : List Id) (args : List Ty) (a : Id),
    List.lookup a (tparams.zip (encTys N args)) = (List.lookup a (tparams.zip args)).map (encTy N)
  | [], _, _ => by simp
  | _, [], _ => by simp [encTys]
  | x :: xs, t :: ts, a => by
    simp only [encTys, List.zip_cons_cons, List.lookup]
    by_cases hax : a = x
    · subst hax; simp
    · have hne : (a == x) = false := beq_false_of_ne hax
      simp only [hne]
      exact lookup_zip_encTys N xs ts a

private lemma lookup_type_sizeOf_lt :
    ∀ (etys : List TypeBinding) (a x : Id) (u : Ty) (uenv : List TypeBinding),
      lookup_type etys a = some (.TypeBinding x u uenv) → sizeOf uenv + sizeOf u < sizeOf etys
  | [], _, _, _, _, h => by simp [lookup_type] at h
  | .TypeBinding y t env' :: rest, a, x, u, uenv, h => by
    simp only [lookup_type] at h
    split at h
    · cases h
      simp only [List.cons.sizeOf_spec, TypeBinding.TypeBinding.sizeOf_spec]; omega
    · have ih := lookup_type_sizeOf_lt rest a x u uenv h
      simp only [List.cons.sizeOf_spec]; omega

private lemma lookup_type_bind_types_none_of :
    ∀ (B : List Id) (tps : List Ty) (etys : List TypeBinding) (a : Id),
      a ∉ B → lookup_type etys a = none → lookup_type (bind_types B tps etys) a = none
  | [], _, _, _, _, h => by simp only [bind_types, lookup_type]
  | _ :: _, [], _, _, _, h => by simp only [bind_types, lookup_type]
  | b :: B, _ :: tps, etys, a, ha, h => by
    have hne : a ≠ b := fun heq => ha (heq ▸ List.mem_cons_self)
    have ha' : a ∉ B := fun hm => ha (List.mem_cons_of_mem _ hm)
    simp only [bind_types, lookup_type, hne, ↓reduceDIte]
    exact lookup_type_bind_types_none_of B tps etys a ha' h

mutual
private lemma boundTps_freeTps : ∀ (stps : List Id) (T : Ty),
    boundTps stps T = true → ∀ a ∈ freeTpsTy T, a ∈ stps
  | stps, .TypeParameter x, hb, a, ha => by
    simp only [freeTpsTy, List.mem_singleton] at ha; subst ha
    simp only [boundTps, List.contains_iff_mem] at hb; exact hb
  | stps, .TupleType ts, hb, a, ha =>
    boundTpsList_freeTps stps ts hb a ha
  | stps, .SetType t, hb, a, ha =>
    boundTps_freeTps stps t hb a ha
  | stps, .BagType t, hb, a, ha =>
    boundTps_freeTps stps t hb a ha
  | stps, .MapType k v, hb, a, ha => by
    simp only [boundTps, Bool.and_eq_true] at hb
    simp only [freeTpsTy, List.mem_append] at ha
    rcases ha with ha | ha
    · exact boundTps_freeTps stps k hb.1 a ha
    · exact boundTps_freeTps stps v hb.2 a ha
  | stps, .ADTType _ args, hb, a, ha =>
    boundTpsList_freeTps stps args hb a ha
  | stps, .FunctionType ts u, hb, a, ha => by
    simp only [boundTps, Bool.and_eq_true] at hb
    simp only [freeTpsTy, List.mem_append] at ha
    rcases ha with ha | ha
    · exact boundTpsList_freeTps stps ts hb.1 a ha
    · exact boundTps_freeTps stps u hb.2 a ha
  | stps, .RefinementType _ t _, hb, a, ha =>
    boundTps_freeTps stps t hb a ha
  | _, .PiType _ _, hb, _, _ => by simp [boundTps] at hb
  | _, .SigmaType _ _, hb, _, _ => by simp [boundTps] at hb
  | _, .IntegerType, _, _, ha | _, .BooleanType, _, _, ha | _, .UnitType, _, _, ha
  | _, .CharType, _, _, ha | _, .RealType, _, _, ha | _, .StringType, _, _, ha
  | _, .BVType _ _, _, _, ha | _, .FPType _ _, _, _, ha
  | _, .RoundingModeType, _, _, ha | _, .PropType, _, _, ha => by
    simp [freeTpsTy] at ha
termination_by _ T _ _ _ => sizeOf T

private lemma boundTpsList_freeTps : ∀ (stps : List Id) (ts : List Ty),
    boundTpsList stps ts = true → ∀ a ∈ freeTpsTys ts, a ∈ stps
  | _, [], _, _, ha => by simp [freeTpsTys] at ha
  | stps, t :: ts, hb, a, ha => by
    simp only [boundTpsList, Bool.and_eq_true] at hb
    simp only [freeTpsTys, List.mem_append] at ha
    rcases ha with ha | ha
    · exact boundTps_freeTps stps t hb.1 a ha
    · exact boundTpsList_freeTps stps ts hb.2 a ha
termination_by _ ts _ _ _ => sizeOf ts
end

private lemma erase_resolve_bind_types_erase_nil {O : Oracle} (hO : O.Sound) :
    ∀ (B : List Id) (ts : List Ty) (a : Id),
      B.Nodup → ts.length = B.length → a ∈ B →
      erase (O.resolve (bind_types B ts []) (.TypeParameter a)) =
        erase (O.resolve (bind_types B (erase_all ts) []) (.TypeParameter a))
  | [], _, _, _, _, ha => by cases ha
  | b :: B, t :: ts, a, hnd, hlen, ha => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.nodup_cons] at hnd
    by_cases hab : a = b
    · subst hab
      rw [hO.resolve, hO.resolve]
      simp only [bind_types, erase_all, lookup_type, ↓reduceDIte]
      rw [resolve_nil_aux hO t, resolve_nil_aux hO (erase t), erase_erase]
    · have ha' : a ∈ B := (List.mem_cons.1 ha).resolve_left hab
      simp only [erase_all]
      rw [resolve_bind_types_step hO b t B ts [] a hab,
        resolve_bind_types_step hO b (erase t) B (erase_all ts) [] a hab]
      exact erase_resolve_bind_types_erase_nil hO B ts a hnd.2 hlen ha'

mutual
private lemma erase_resolve_bind_types_sub {O : Oracle} (hO : O.Sound)
    (stps : List Id) (args : List Ty) (etys : List TypeBinding)
    (hnd : stps.Nodup) (hlen : stps.length = args.length) :
    ∀ (T : Ty), (∀ a ∈ freeTpsTy T, a ∈ stps ∨ lookup_type etys a = none) →
      erase (O.resolve (bind_types stps args etys) T) =
        erase (O.resolve (bind_types stps (erase_all (O.resolve_all etys args)) []) T)
  | .IntegerType, _ => by rw [hO.resolve, hO.resolve]
  | .BooleanType, _ => by rw [hO.resolve, hO.resolve]
  | .UnitType, _ => by rw [hO.resolve, hO.resolve]
  | .CharType, _ => by rw [hO.resolve, hO.resolve]
  | .RealType, _ => by rw [hO.resolve, hO.resolve]
  | .StringType, _ => by rw [hO.resolve, hO.resolve]
  | .BVType _ _, _ => by rw [hO.resolve, hO.resolve]
  | .FPType _ _, _ => by rw [hO.resolve, hO.resolve]
  | .RoundingModeType, _ => by rw [hO.resolve, hO.resolve]
  | .PropType, _ => by rw [hO.resolve, hO.resolve]
  | .TypeParameter a, hf => by
    rcases hf a (by simp [freeTpsTy]) with ha | ha
    · rw [(lookup_type_bind_types_eq hO stps args etys a hlen.symm).1]
      have hlenR : (O.resolve_all etys args).length = stps.length := by
        rw [resolve_all_length hO]; exact hlen.symm
      simpa using erase_resolve_bind_types_erase_nil hO stps (O.resolve_all etys args) a hnd hlenR ha
    · by_cases hs : a ∈ stps
      · rw [(lookup_type_bind_types_eq hO stps args etys a hlen.symm).1]
        have hlenR : (O.resolve_all etys args).length = stps.length := by
          rw [resolve_all_length hO]; exact hlen.symm
        simpa using erase_resolve_bind_types_erase_nil hO stps (O.resolve_all etys args) a hnd hlenR hs
      · rw [hO.resolve, hO.resolve]; dsimp only
        rw [lookup_type_bind_types_none_of stps args etys a hs ha,
          lookup_type_bind_types_none_of stps (erase_all (O.resolve_all etys args)) [] a hs rfl]
  | .TupleType ts, hf => by
    rw [hO.resolve, hO.resolve]; simp only [erase, Ty.TupleType.injEq]
    exact erase_all_resolve_bind_types_sub hO stps args etys hnd hlen ts
      (fun a ha => hf a (by simpa [freeTpsTy] using ha))
  | .SetType t, hf => by
    rw [hO.resolve, hO.resolve]; simp only [erase, Ty.SetType.injEq]
    exact erase_resolve_bind_types_sub hO stps args etys hnd hlen t
      (fun a ha => hf a (by simpa [freeTpsTy] using ha))
  | .BagType t, hf => by
    rw [hO.resolve, hO.resolve]; simp only [erase, Ty.BagType.injEq]
    exact erase_resolve_bind_types_sub hO stps args etys hnd hlen t
      (fun a ha => hf a (by simpa [freeTpsTy] using ha))
  | .MapType k v, hf => by
    rw [hO.resolve, hO.resolve]; simp only [erase, Ty.MapType.injEq]
    exact ⟨erase_resolve_bind_types_sub hO stps args etys hnd hlen k
        (fun a ha => hf a (by simp [freeTpsTy, ha])),
      erase_resolve_bind_types_sub hO stps args etys hnd hlen v
        (fun a ha => hf a (by simp [freeTpsTy, ha]))⟩
  | .FunctionType ts u, hf => by
    rw [hO.resolve, hO.resolve]; simp only [erase, Ty.FunctionType.injEq]
    exact ⟨erase_all_resolve_bind_types_sub hO stps args etys hnd hlen ts
        (fun a ha => hf a (by simp [freeTpsTy, ha])),
      erase_resolve_bind_types_sub hO stps args etys hnd hlen u
        (fun a ha => hf a (by simp [freeTpsTy, ha]))⟩
  | .ADTType s ts, hf => by
    rw [hO.resolve, hO.resolve]; simp only [erase, Ty.ADTType.injEq, true_and]
    exact erase_all_resolve_bind_types_sub hO stps args etys hnd hlen ts
      (fun a ha => hf a (by simpa [freeTpsTy] using ha))
  | .RefinementType _ t _, hf => by
    rw [hO.resolve, hO.resolve]; simp only [erase]
    exact erase_resolve_bind_types_sub hO stps args etys hnd hlen t
      (fun a ha => hf a (by simpa [freeTpsTy] using ha))
  | .PiType ps u, hf => by
    rw [hO.resolve, hO.resolve]; simp only [erase, Ty.FunctionType.injEq]
    exact ⟨erase_params_resolve_bind_types_sub hO stps args etys hnd hlen ps
        (fun a ha => hf a (by simp [freeTpsTy, ha])),
      erase_resolve_bind_types_sub hO stps args etys hnd hlen u
        (fun a ha => hf a (by simp [freeTpsTy, ha]))⟩
  | .SigmaType ps u, hf => by
    rw [hO.resolve, hO.resolve]; simp only [erase, Ty.TupleType.injEq]
    exact congrArg₂ append_types
      (erase_params_resolve_bind_types_sub hO stps args etys hnd hlen ps
        (fun a ha => hf a (by simp [freeTpsTy, ha])))
      (congrArg (· :: []) (erase_resolve_bind_types_sub hO stps args etys hnd hlen u
        (fun a ha => hf a (by simp [freeTpsTy, ha]))))
termination_by T _ => sizeOf T

private lemma erase_all_resolve_bind_types_sub {O : Oracle} (hO : O.Sound)
    (stps : List Id) (args : List Ty) (etys : List TypeBinding)
    (hnd : stps.Nodup) (hlen : stps.length = args.length) :
    ∀ (ts : List Ty), (∀ a ∈ freeTpsTys ts, a ∈ stps ∨ lookup_type etys a = none) →
      erase_all (O.resolve_all (bind_types stps args etys) ts) =
        erase_all (O.resolve_all (bind_types stps (erase_all (O.resolve_all etys args)) []) ts)
  | [], _ => by rw [hO.resolve_all, hO.resolve_all]
  | t :: ts, hf => by
    rw [hO.resolve_all, hO.resolve_all]; simp only [erase_all, List.cons.injEq]
    exact ⟨erase_resolve_bind_types_sub hO stps args etys hnd hlen t
        (fun a ha => hf a (by simp [freeTpsTys, ha])),
      erase_all_resolve_bind_types_sub hO stps args etys hnd hlen ts
        (fun a ha => hf a (by simp [freeTpsTys, ha]))⟩
termination_by ts _ => sizeOf ts

private lemma erase_params_resolve_bind_types_sub {O : Oracle} (hO : O.Sound)
    (stps : List Id) (args : List Ty) (etys : List TypeBinding)
    (hnd : stps.Nodup) (hlen : stps.length = args.length) :
    ∀ (ps : List Param), (∀ a ∈ freeTpsParams ps, a ∈ stps ∨ lookup_type etys a = none) →
      erase_params (O.resolve_params (bind_types stps args etys) ps) =
        erase_params (O.resolve_params (bind_types stps (erase_all (O.resolve_all etys args)) []) ps)
  | [], _ => by rw [hO.resolve_params, hO.resolve_params]
  | .Param _ t :: ps, hf => by
    rw [hO.resolve_params, hO.resolve_params]; simp only [erase_params, List.cons.injEq]
    exact ⟨erase_resolve_bind_types_sub hO stps args etys hnd hlen t
        (fun a ha => hf a (by simp [freeTpsParams, ha])),
      erase_params_resolve_bind_types_sub hO stps args etys hnd hlen ps
        (fun a ha => hf a (by simp [freeTpsParams, ha]))⟩
termination_by ps _ => sizeOf ps
end

private lemma ctor_mem_of_lookup {c s : Id} {fs : List Param} :
    ∀ {cs : List Constructor}, lookup_ctor cs c = .Ok (.Constructor c s fs) → .Constructor c s fs ∈ cs
  | [], h => by rw [lookup_ctor.eq_def] at h; cases h
  | a :: rest, h => by
    rcases a with ⟨c', s', fs'⟩
    rw [lookup_ctor.eq_def] at h
    dsimp only at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ctor_mem_of_lookup h)

private lemma sort_mem_of_lookup {s : Id} {stps : List Id} {inv eq0 : Option Id} :
    ∀ {ss : List ADTSort}, lookup_sort ss s = .Ok (.Sort s stps inv eq0) → .Sort s stps inv eq0 ∈ ss
  | [], h => by rw [lookup_sort.eq_def] at h; cases h
  | a :: rest, h => by
    rcases a with ⟨s', tps', i', e'⟩
    rw [lookup_sort.eq_def] at h
    dsimp only at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (sort_mem_of_lookup h)

mutual
private lemma firstOrderTy_resolve_bind_types {O : Oracle} (hO : O.Sound) (foSorts : List Id)
    (stps : List Id) (args : List Ty) (etys0 : List TypeBinding)
    (hargs_fo : noFnSyntaxTys foSorts (O.resolve_all etys0 args) = true)
    (hlen : stps.length = args.length) :
    ∀ T : Ty, firstOrderTy foSorts T = true →
      (∀ a ∈ freeTpsTy T, a ∈ stps ∨ lookup_type etys0 a = none) →
      firstOrderTy foSorts (O.resolve (bind_types stps args etys0) T) = true
  | .IntegerType, _, _ => by rw [hO.resolve]; rfl
  | .BooleanType, _, _ => by rw [hO.resolve]; rfl
  | .UnitType, _, _ => by rw [hO.resolve]; rfl
  | .CharType, _, _ => by rw [hO.resolve]; rfl
  | .RealType, _, _ => by rw [hO.resolve]; rfl
  | .StringType, _, _ => by rw [hO.resolve]; rfl
  | .BVType _ _, _, _ => by rw [hO.resolve]; rfl
  | .FPType _ _, _, _ => by rw [hO.resolve]; rfl
  | .RoundingModeType, _, _ => by rw [hO.resolve]; rfl
  | .PropType, hfo, _ => by simp [firstOrderTy, noFnSyntaxTy] at hfo
  | .FunctionType _ _, hfo, _ => by simp [firstOrderTy, noFnSyntaxTy] at hfo
  | .PiType _ _, hfo, _ => by simp [firstOrderTy, noFnSyntaxTy] at hfo
  | .SigmaType _ _, hfo, _ => by simp [firstOrderTy, noFnSyntaxTy] at hfo
  | .TypeParameter a, _, hf => by
    have hlookup : ∀ (B : List Id) (ts : List Ty) (b : Id),
        noFnSyntaxTys foSorts (O.resolve_all etys0 ts) = true →
        B.length = ts.length → b ∈ B →
        firstOrderTy foSorts (O.resolve (bind_types B (O.resolve_all etys0 ts) []) (.TypeParameter b)) = true := by
      intro B ts b hts hbl hb
      induction B generalizing ts with
      | nil => cases hb
      | cons x xs ih =>
        cases ts with
        | nil => cases hbl
        | cons t rest =>
          simp only [List.length_cons, Nat.succ.injEq] at hbl
          rw [hO.resolve_all] at hts ⊢
          simp only [noFnSyntaxTys, Bool.and_eq_true] at hts
          by_cases hbx : b = x
          · subst hbx; rw [hO.resolve]; dsimp only
            simp only [bind_types, lookup_type, ↓reduceDIte]
            rw [resolve_nil_aux hO]; exact hts.1
          · rw [resolve_bind_types_step hO x (O.resolve etys0 t) xs (O.resolve_all etys0 rest) [] b hbx]
            exact ih rest hts.2 hbl ((List.mem_cons.1 hb).resolve_left hbx)
    rcases hf a (by simp [freeTpsTy]) with ha | ha
    · rw [(lookup_type_bind_types_eq hO stps args etys0 a hlen.symm).1]
      exact hlookup stps args a hargs_fo hlen ha
    · by_cases hs : a ∈ stps
      · rw [(lookup_type_bind_types_eq hO stps args etys0 a hlen.symm).1]
        exact hlookup stps args a hargs_fo hlen hs
      · rw [hO.resolve]; dsimp only
        rw [lookup_type_bind_types_none_of stps args etys0 a hs ha]; rfl
  | .TupleType ts, hfo, hf => by
    rw [hO.resolve]; dsimp only; simp only [firstOrderTy, noFnSyntaxTy] at hfo ⊢
    exact firstOrderTys_resolve_bind_types hO foSorts stps args etys0 hargs_fo hlen ts hfo
      (fun a ha => hf a (by simpa [freeTpsTy] using ha))
  | .SetType t, hfo, hf => by
    rw [hO.resolve]; dsimp only; simp only [firstOrderTy, noFnSyntaxTy] at hfo ⊢
    exact firstOrderTy_resolve_bind_types hO foSorts stps args etys0 hargs_fo hlen t hfo
      (fun a ha => hf a (by simpa [freeTpsTy] using ha))
  | .BagType t, hfo, hf => by
    rw [hO.resolve]; dsimp only; simp only [firstOrderTy, noFnSyntaxTy] at hfo ⊢
    exact firstOrderTy_resolve_bind_types hO foSorts stps args etys0 hargs_fo hlen t hfo
      (fun a ha => hf a (by simpa [freeTpsTy] using ha))
  | .MapType k v, hfo, hf => by
    rw [hO.resolve]; dsimp only; simp only [firstOrderTy, noFnSyntaxTy, Bool.and_eq_true] at hfo ⊢
    exact ⟨firstOrderTy_resolve_bind_types hO foSorts stps args etys0 hargs_fo hlen k hfo.1
        (fun a ha => hf a (by simp [freeTpsTy, ha])),
      firstOrderTy_resolve_bind_types hO foSorts stps args etys0 hargs_fo hlen v hfo.2
        (fun a ha => hf a (by simp [freeTpsTy, ha]))⟩
  | .ADTType s ts, hfo, hf => by
    rw [hO.resolve]; dsimp only; simp only [firstOrderTy, noFnSyntaxTy, Bool.and_eq_true] at hfo ⊢
    exact ⟨hfo.1, firstOrderTys_resolve_bind_types hO foSorts stps args etys0 hargs_fo hlen ts hfo.2
      (fun a ha => hf a (by simpa [freeTpsTy] using ha))⟩
  | .RefinementType _ t _, hfo, hf => by
    rw [hO.resolve]; dsimp only; simp only [firstOrderTy, noFnSyntaxTy] at hfo ⊢
    exact firstOrderTy_resolve_bind_types hO foSorts stps args etys0 hargs_fo hlen t hfo
      (fun a ha => hf a (by simpa [freeTpsTy] using ha))
termination_by T _ _ => sizeOf T

private lemma firstOrderTys_resolve_bind_types {O : Oracle} (hO : O.Sound) (foSorts : List Id)
    (stps : List Id) (args : List Ty) (etys0 : List TypeBinding)
    (hargs_fo : noFnSyntaxTys foSorts (O.resolve_all etys0 args) = true)
    (hlen : stps.length = args.length) :
    ∀ ts : List Ty, noFnSyntaxTys foSorts ts = true →
      (∀ a ∈ freeTpsTys ts, a ∈ stps ∨ lookup_type etys0 a = none) →
      noFnSyntaxTys foSorts (O.resolve_all (bind_types stps args etys0) ts) = true
  | [], _, _ => by rw [hO.resolve_all]; rfl
  | t :: ts, hfo, hf => by
    rw [hO.resolve_all]; simp only [noFnSyntaxTys, Bool.and_eq_true] at hfo ⊢
    exact ⟨firstOrderTy_resolve_bind_types hO foSorts stps args etys0 hargs_fo hlen t hfo.1
        (fun a ha => hf a (by simp [freeTpsTys, ha])),
      firstOrderTys_resolve_bind_types hO foSorts stps args etys0 hargs_fo hlen ts hfo.2
        (fun a ha => hf a (by simp [freeTpsTys, ha]))⟩
termination_by ts _ _ => sizeOf ts
end

mutual
private lemma freeTpsTy_of_checkMatchTy {ctx : MatchCtx} {tparamsOpt : Option (List Id)} :
    ∀ {n : Nat} {env : List (Id × Ty)} {T0 T1 : Ty},
      checkMatchTy ctx tparamsOpt n env T0 T1 = true →
      ∀ a ∈ freeTpsTy T1, a ∈ freeTpsTy T0
  | 0, _, _, _, h => by rw [checkMatchTy_zero] at h; cases h
  | n + 1, env, T0, T1, h => by
    cases T0 with
    | IntegerType | BooleanType | UnitType | CharType | RealType | StringType
    | RoundingModeType | PropType =>
      cases T1 <;> simp [checkMatchTy] at h <;> intro _ ha <;> simp [freeTpsTy] at ha
    | BVType _ _ =>
      cases T1 <;> simp [checkMatchTy] at h
      intro _ ha; simp [freeTpsTy] at ha
    | FPType _ _ =>
      cases T1 <;> simp [checkMatchTy] at h
      intro _ ha; simp [freeTpsTy] at ha
    | TypeParameter a0 =>
      cases T1 with
      | TypeParameter a1 =>
        simp only [checkMatchTy, Bool.and_eq_true, beq_iff_eq] at h
        intro a ha; simp only [freeTpsTy, List.mem_singleton] at ha ⊢
        subst ha; exact h.1.symm
      | _ => simp [checkMatchTy] at h
    | TupleType ts0 =>
      cases T1 with
      | TupleType ts1 =>
        simp only [checkMatchTy] at h
        simpa [freeTpsTy] using freeTpsTys_of_checkMatchTys h
      | _ => simp [checkMatchTy] at h
    | SetType u0 =>
      cases T1 with
      | SetType u1 =>
        simp only [checkMatchTy] at h
        simpa [freeTpsTy] using freeTpsTy_of_checkMatchTy h
      | _ => simp [checkMatchTy] at h
    | BagType u0 =>
      cases T1 with
      | ADTType b ts1 =>
        rcases ts1 with _ | ⟨u1, _ | _⟩
        · simp [checkMatchTy] at h
        · simp only [checkMatchTy, Bool.and_eq_true] at h
          intro a ha
          simp only [freeTpsTy, freeTpsTys, List.append_nil] at ha ⊢
          exact freeTpsTy_of_checkMatchTy h.2 a ha
        · simp [checkMatchTy] at h
      | _ => simp [checkMatchTy] at h
    | MapType k0 v0 =>
      cases T1 with
      | MapType k1 v1 =>
        simp only [checkMatchTy, Bool.and_eq_true] at h
        intro a ha; simp only [freeTpsTy, List.mem_append] at ha ⊢
        rcases ha with ha | ha
        · exact .inl (freeTpsTy_of_checkMatchTy h.1 a ha)
        · exact .inr (freeTpsTy_of_checkMatchTy h.2 a ha)
      | _ => simp [checkMatchTy] at h
    | FunctionType ps0 u0 =>
      cases T1 with
      | FunctionType ps1 u1 =>
        simp only [checkMatchTy, Bool.and_eq_true] at h
        intro a ha; simp only [freeTpsTy, List.mem_append] at ha ⊢
        rcases ha with ha | ha
        · exact .inl (freeTpsTys_of_checkMatchTys h.1 a ha)
        · exact .inr (freeTpsTy_of_checkMatchTy h.2 a ha)
      | _ => simp [checkMatchTy] at h
    | ADTType s0 args0 =>
      cases T1 with
      | ADTType s1 args1 =>
        simp only [checkMatchTy, Bool.and_eq_true] at h
        rcases h with ⟨_, hrest⟩
        cases hls : lookup_sort ctx.sorts0 s0 with
        | Ok sd =>
          rcases sd with ⟨id, stps, invOpt, eqOpt⟩
          cases hkf : List.lookup s0 ctx.sortKeyFlags with
          | none => simp [hls, hkf] at hrest
          | some kf =>
            cases hff : List.lookup s0 ctx.sortFoFlags with
            | none => simp [hls, hkf, hff] at hrest
            | some ff =>
              simp only [hls, hkf, hff, Bool.and_eq_true] at hrest
              rcases hrest with ⟨⟨⟨⟨_, hargs⟩, _⟩, _⟩, _⟩
              simpa [freeTpsTy] using freeTpsTys_of_checkMatchTys hargs
        | Stuck => simp [hls] at hrest
        | OutOfFuel => simp [hls] at hrest
      | _ => simp [checkMatchTy] at h
    | RefinementType _ b0 _ =>
      obtain ⟨x1, b1, p1, heq, _, hsub, _⟩ := checkMatchTy_Refinement_inv h
      subst heq
      simpa [freeTpsTy] using freeTpsTy_of_checkMatchTy hsub
    | «PiType» ps0 u0 =>
      cases T1 with
      | «PiType» ps1 u1 =>
        simp only [checkMatchTy] at h
        split at h
        · cases hmp : checkMatchParams ctx tparamsOpt n env ps0 ps1 with
          | none => simp [hmp] at h
          | some env' =>
            simp only [hmp] at h
            intro a ha; simp only [freeTpsTy, List.mem_append] at ha ⊢
            rcases ha with ha | ha
            · exact .inl (freeTpsParams_of_checkMatchParams hmp a ha)
            · exact .inr (freeTpsTy_of_checkMatchTy h a ha)
        · cases h
      | _ => simp [checkMatchTy] at h
    | «SigmaType» ps0 u0 =>
      cases T1 with
      | «SigmaType» ps1 u1 =>
        simp only [checkMatchTy] at h
        split at h
        · cases hmp : checkMatchParams ctx tparamsOpt n env ps0 ps1 with
          | none => simp [hmp] at h
          | some env' =>
            simp only [hmp] at h
            intro a ha; simp only [freeTpsTy, List.mem_append] at ha ⊢
            rcases ha with ha | ha
            · exact .inl (freeTpsParams_of_checkMatchParams hmp a ha)
            · exact .inr (freeTpsTy_of_checkMatchTy h a ha)
        · cases h
      | _ => simp [checkMatchTy] at h
termination_by n _ _ _ _ => (n, 0, 0)

private lemma freeTpsTys_of_checkMatchTys {ctx : MatchCtx} {tparamsOpt : Option (List Id)} :
    ∀ {n : Nat} {env : List (Id × Ty)} {ts0 ts1 : List Ty},
      checkMatchTys ctx tparamsOpt n env ts0 ts1 = true →
      ∀ a ∈ freeTpsTys ts1, a ∈ freeTpsTys ts0
  | _, _, [], ts1, h => by cases ts1 <;> [ (intro _ ha; cases ha); simp [checkMatchTys] at h ]
  | n, env, t0 :: ts0, ts1, h => by
    cases ts1 with
    | nil => simp [checkMatchTys] at h
    | cons t1 rs1 =>
      simp only [checkMatchTys, Bool.and_eq_true] at h
      intro a ha; simp only [freeTpsTys, List.mem_append] at ha ⊢
      rcases ha with ha | ha
      · exact .inl (freeTpsTy_of_checkMatchTy h.1 a ha)
      · exact .inr (freeTpsTys_of_checkMatchTys h.2 a ha)
termination_by n _ ts0 _ _ => (n, 1, sizeOf ts0)

private lemma freeTpsParams_of_checkMatchParams {ctx : MatchCtx} {tparamsOpt : Option (List Id)} :
    ∀ {n : Nat} {env envOut : List (Id × Ty)} {ps0 ps1 : List Param},
      checkMatchParams ctx tparamsOpt n env ps0 ps1 = some envOut →
      ∀ a ∈ freeTpsParams ps1, a ∈ freeTpsParams ps0
  | _, _, _, [], ps1, h => by cases ps1 <;> [ (intro _ ha; cases ha); simp [checkMatchParams] at h ]
  | n, env, envOut, .Param x0 t0 :: ps0, ps1, h => by
    cases ps1 with
    | nil => simp [checkMatchParams] at h
    | cons p1 rs1 =>
      cases p1 with
      | Param x1 t1 =>
        simp only [checkMatchParams] at h
        split at h
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          intro a ha; simp only [freeTpsParams, List.mem_append] at ha ⊢
          rcases ha with ha | ha
          · exact .inl (freeTpsTy_of_checkMatchTy hcond.2 a ha)
          · exact .inr (freeTpsParams_of_checkMatchParams h a ha)
        · cases h
termination_by n _ _ ps0 _ _ => (n, 1, sizeOf ps0)
end

private lemma substSafeTy_false_to_true : ∀ T : Ty, substSafeTy false T = true → substSafeTy true T = true
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _
  | .RealType, _ | .StringType, _ | .BVType _ _, _ | .FPType _ _, _
  | .RoundingModeType, _ | .TypeParameter _, _ => by simp [substSafeTy]
  | .ADTType _ args, h => by
    simp only [substSafeTy, List.all_eq_true] at h ⊢
    intro t ht; exact substSafeTy_false_to_true t (h t ht)
  | .BagType _, h => by simp [substSafeTy] at h
  | .TupleType _, h | .SetType _, h | .MapType _ _, h | .FunctionType _ _, h
  | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp [substSafeTy] at h

private lemma substSafeTy_of_checkMatchTy {ctx : MatchCtx} {tparamsOpt : Option (List Id)} :
    ∀ {n : Nat} {env : List (Id × Ty)} {T0 T1 : Ty},
      checkMatchTy ctx tparamsOpt n env T0 T1 = true →
      substSafeTy true T0 = true →
      substSafeTy false T1 = true
  | 0, _, _, _, h, _ => by rw [checkMatchTy_zero] at h; cases h
  | n + 1, env, T0, T1, h, hs => by
    cases T0 with
    | IntegerType | BooleanType | UnitType | CharType | RealType | StringType | RoundingModeType =>
      cases T1 <;> simp [checkMatchTy] at h <;> simp [substSafeTy]
    | BVType _ _ =>
      cases T1 <;> simp [checkMatchTy] at h; simp [substSafeTy]
    | FPType _ _ =>
      cases T1 <;> simp [checkMatchTy] at h; simp [substSafeTy]
    | TypeParameter a0 =>
      cases T1 <;> simp [checkMatchTy] at h; simp [substSafeTy]
    | BagType u0 =>
      simp only [substSafeTy, Bool.true_and] at hs
      cases T1 with
      | ADTType b ts1 =>
        rcases ts1 with _ | ⟨u1, _ | _⟩
        · simp [checkMatchTy] at h
        · simp only [checkMatchTy, Bool.and_eq_true] at h
          simp only [substSafeTy, List.all_cons, List.all_nil, Bool.and_true]
          exact substSafeTy_of_checkMatchTy h.2 (substSafeTy_false_to_true u0 hs)
        · simp [checkMatchTy] at h
      | _ => simp [checkMatchTy] at h
    | ADTType s0 args0 =>
      simp only [substSafeTy, List.all_eq_true] at hs
      cases T1 with
      | ADTType s1 args1 =>
        simp only [checkMatchTy, Bool.and_eq_true] at h
        rcases h with ⟨_, hrest⟩
        cases hls : lookup_sort ctx.sorts0 s0 with
        | Ok sd =>
          rcases sd with ⟨id, stps, invOpt, eqOpt⟩
          cases hkf : List.lookup s0 ctx.sortKeyFlags with
          | none => simp [hls, hkf] at hrest
          | some kf =>
            cases hff : List.lookup s0 ctx.sortFoFlags with
            | none => simp [hls, hkf, hff] at hrest
            | some ff =>
              simp only [hls, hkf, hff, Bool.and_eq_true] at hrest
              rcases hrest with ⟨⟨⟨⟨_, hargs⟩, _⟩, _⟩, _⟩
              simp only [substSafeTy, List.all_eq_true]
              have hall : ∀ (l0 l1 : List Ty),
                  checkMatchTys ctx tparamsOpt n [] l0 l1 = true →
                  (∀ x ∈ l0, substSafeTy true x = true) →
                  ∀ y ∈ l1, substSafeTy false y = true := by
                intro l0
                induction l0 with
                | nil => intro l1 hc _ y hy; cases l1 <;> [cases hy; simp [checkMatchTys] at hc]
                | cons a as ih =>
                  intro l1 hc hsa y hy
                  cases l1 with
                  | nil => simp [checkMatchTys] at hc
                  | cons b bs =>
                    simp only [checkMatchTys, Bool.and_eq_true] at hc
                    rcases List.mem_cons.1 hy with rfl | hy'
                    · exact substSafeTy_of_checkMatchTy hc.1 (hsa a List.mem_cons_self)
                    · exact ih bs hc.2 (fun z hz => hsa z (List.mem_cons_of_mem _ hz)) y hy'
              exact hall args0 args1 hargs hs
        | Stuck => simp [hls] at hrest
        | OutOfFuel => simp [hls] at hrest
      | _ => simp [checkMatchTy] at h
    | PropType | TupleType _ | SetType _ | MapType _ _ | FunctionType _ _
    | RefinementType _ _ _ | «PiType» _ _ | «SigmaType» _ _ =>
      simp [substSafeTy] at hs

mutual
private lemma resolve_eq_self_of_lookup_none {O : Oracle} (hO : O.Sound)
    (etys : List TypeBinding) :
    ∀ T : Ty, (∀ a ∈ freeTpsTy T, lookup_type etys a = none) →
      O.resolve etys T = T
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by
    rw [hO.resolve]
  | .TypeParameter a, h => by
    rw [hO.resolve]; dsimp only; rw [h a (by simp [freeTpsTy])]
  | .TupleType ts, h => by
    rw [hO.resolve]; dsimp only; congr 1
    exact resolve_all_eq_self_of_lookup_none hO etys ts (fun a ha => h a (by simpa [freeTpsTy] using ha))
  | .SetType t, h => by
    rw [hO.resolve]; dsimp only; congr 1
    exact resolve_eq_self_of_lookup_none hO etys t (fun a ha => h a (by simpa [freeTpsTy] using ha))
  | .BagType t, h => by
    rw [hO.resolve]; dsimp only; congr 1
    exact resolve_eq_self_of_lookup_none hO etys t (fun a ha => h a (by simpa [freeTpsTy] using ha))
  | .MapType k v, h => by
    rw [hO.resolve]; dsimp only; congr 1
    · exact resolve_eq_self_of_lookup_none hO etys k (fun a ha => h a (by simp [freeTpsTy, ha]))
    · exact resolve_eq_self_of_lookup_none hO etys v (fun a ha => h a (by simp [freeTpsTy, ha]))
  | .FunctionType ts u, h => by
    rw [hO.resolve]; dsimp only; congr 1
    · exact resolve_all_eq_self_of_lookup_none hO etys ts (fun a ha => h a (by simp [freeTpsTy, ha]))
    · exact resolve_eq_self_of_lookup_none hO etys u (fun a ha => h a (by simp [freeTpsTy, ha]))
  | .ADTType s ts, h => by
    rw [hO.resolve]; dsimp only; congr 1
    exact resolve_all_eq_self_of_lookup_none hO etys ts (fun a ha => h a (by simpa [freeTpsTy] using ha))
  | .RefinementType x t p, h => by
    rw [hO.resolve]; dsimp only; congr 1
    exact resolve_eq_self_of_lookup_none hO etys t (fun a ha => h a (by simpa [freeTpsTy] using ha))
  | .PiType ps u, h => by
    rw [hO.resolve]; dsimp only; congr 1
    · exact resolve_params_eq_self_of_lookup_none hO etys ps (fun a ha => h a (by simp [freeTpsTy, ha]))
    · exact resolve_eq_self_of_lookup_none hO etys u (fun a ha => h a (by simp [freeTpsTy, ha]))
  | .SigmaType ps u, h => by
    rw [hO.resolve]; dsimp only; congr 1
    · exact resolve_params_eq_self_of_lookup_none hO etys ps (fun a ha => h a (by simp [freeTpsTy, ha]))
    · exact resolve_eq_self_of_lookup_none hO etys u (fun a ha => h a (by simp [freeTpsTy, ha]))

private lemma resolve_all_eq_self_of_lookup_none {O : Oracle} (hO : O.Sound)
    (etys : List TypeBinding) :
    ∀ ts : List Ty, (∀ a ∈ freeTpsTys ts, lookup_type etys a = none) →
      O.resolve_all etys ts = ts
  | [], _ => by rw [hO.resolve_all]
  | t :: rest, h => by
    rw [hO.resolve_all]; dsimp only; simp only [List.cons.injEq]
    exact ⟨resolve_eq_self_of_lookup_none hO etys t (fun a ha => h a (by simp [freeTpsTys, ha])),
      resolve_all_eq_self_of_lookup_none hO etys rest (fun a ha => h a (by simp [freeTpsTys, ha]))⟩

private lemma resolve_params_eq_self_of_lookup_none {O : Oracle} (hO : O.Sound)
    (etys : List TypeBinding) :
    ∀ ps : List Param, (∀ a ∈ freeTpsParams ps, lookup_type etys a = none) →
      O.resolve_params etys ps = ps
  | [], _ => by rw [hO.resolve_params]
  | .Param _ t :: rest, h => by
    rw [hO.resolve_params]; dsimp only; simp only [List.cons.injEq, Param.Param.injEq, true_and]
    exact ⟨resolve_eq_self_of_lookup_none hO etys t (fun a ha => h a (by simp [freeTpsParams, ha])),
      resolve_params_eq_self_of_lookup_none hO etys rest (fun a ha => h a (by simp [freeTpsParams, ha]))⟩
end

mutual
private lemma resolve_bind_types_eq_substTy_safe {O : Oracle} (hO : O.Sound)
    (stps : List Id) (args : List Ty) (etys : List TypeBinding)
    (hnd : stps.Nodup) (hlen : stps.length = args.length) :
    ∀ T : Ty, substSafeTy false T = true →
      (∀ a ∈ freeTpsTy T, a ∈ stps ∨ lookup_type etys a = none) →
      O.resolve (bind_types stps args etys) T =
        Inox.Simplified.substTy (stps.zip (O.resolve_all etys args)) T
  | .IntegerType, _, _ => by rw [hO.resolve]; rfl
  | .BooleanType, _, _ => by rw [hO.resolve]; rfl
  | .UnitType, _, _ => by rw [hO.resolve]; rfl
  | .CharType, _, _ => by rw [hO.resolve]; rfl
  | .RealType, _, _ => by rw [hO.resolve]; rfl
  | .StringType, _, _ => by rw [hO.resolve]; rfl
  | .BVType _ _, _, _ => by rw [hO.resolve]; rfl
  | .FPType _ _, _, _ => by rw [hO.resolve]; rfl
  | .RoundingModeType, _, _ => by rw [hO.resolve]; rfl
  | .TypeParameter a, _, hf => by
    rw [Inox.Simplified.substTy]
    by_cases hs : a ∈ stps
    · rw [(lookup_type_bind_types_eq hO stps args etys a hlen.symm).1]
      clear hf
      induction stps generalizing args with
      | nil => cases hs
      | cons b bs ih =>
        cases args with
        | nil => cases hlen
        | cons arg rest =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          rw [hO.resolve_all]
          simp only [List.zip_cons_cons, List.lookup]
          by_cases hab : a = b
          · subst hab
            simp only [beq_self_eq_true, Option.getD_some]
            rw [hO.resolve]; simp only [bind_types, lookup_type, ↓reduceDIte]
            exact resolve_nil_aux hO (O.resolve etys arg)
          · have hbeq : (a == b) = false := beq_false_of_ne hab
            simp only [hbeq]
            rw [resolve_bind_types_step hO b (O.resolve etys arg) bs (O.resolve_all etys rest) [] a hab]
            exact ih rest (List.nodup_cons.1 hnd).2 hlen ((List.mem_cons.1 hs).resolve_left hab)
    · have hnone : lookup_type etys a = none := (hf a (by simp [freeTpsTy])).resolve_left hs
      rw [hO.resolve]; dsimp only
      rw [lookup_type_bind_types_none_of stps args etys a hs hnone]
      have hl_none : List.lookup a (stps.zip (O.resolve_all etys args)) = none := by
        have hmem : ∀ (B : List Id) (ts : List Ty), a ∉ B → List.lookup a (B.zip ts) = none := by
          intro B
          induction B with
          | nil => intro ts _; simp
          | cons b bs ih =>
            intro ts hnb
            cases ts with
            | nil => simp
            | cons t rest =>
              have hne : a ≠ b := fun e => hnb (e ▸ List.mem_cons_self)
              simp only [List.zip_cons_cons, List.lookup, beq_false_of_ne hne]
              exact ih rest (fun hm => hnb (List.mem_cons_of_mem _ hm))
        exact hmem stps (O.resolve_all etys args) hs
      rw [hl_none]; rfl
  | .ADTType s ts, hs, hf => by
    simp only [substSafeTy, List.all_eq_true] at hs
    rw [hO.resolve]; dsimp only
    simp only [Inox.Simplified.substTy, Ty.ADTType.injEq, true_and]
    exact resolve_all_bind_types_eq_substTys_safe hO stps args etys hnd hlen ts hs
      (fun a ha => hf a (by simpa [freeTpsTy] using ha))
  | .BagType _, hs, _ | .TupleType _, hs, _ | .SetType _, hs, _ | .MapType _ _, hs, _
  | .FunctionType _ _, hs, _ | .RefinementType _ _ _, hs, _ | .PropType, hs, _
  | .PiType _ _, hs, _ | .SigmaType _ _, hs, _ => by simp [substSafeTy] at hs

private lemma resolve_all_bind_types_eq_substTys_safe {O : Oracle} (hO : O.Sound)
    (stps : List Id) (args : List Ty) (etys : List TypeBinding)
    (hnd : stps.Nodup) (hlen : stps.length = args.length) :
    ∀ ts : List Ty, (∀ x ∈ ts, substSafeTy false x = true) →
      (∀ a ∈ freeTpsTys ts, a ∈ stps ∨ lookup_type etys a = none) →
      O.resolve_all (bind_types stps args etys) ts =
        Inox.Simplified.substTys (stps.zip (O.resolve_all etys args)) ts
  | [], _, _ => by rw [hO.resolve_all]; rfl
  | t :: rest, hs, hf => by
    rw [hO.resolve_all]; simp only [Inox.Simplified.substTys, List.cons.injEq]
    exact ⟨resolve_bind_types_eq_substTy_safe hO stps args etys hnd hlen t
        (hs t List.mem_cons_self) (fun a ha => hf a (by simp [freeTpsTys, ha])),
      resolve_all_bind_types_eq_substTys_safe hO stps args etys hnd hlen rest
        (fun x hx => hs x (List.mem_cons_of_mem _ hx)) (fun a ha => hf a (by simp [freeTpsTys, ha]))⟩
end

mutual
private lemma substTy_eq_self_of_notin (σ : List (Id × Ty)) :
    ∀ T : Ty, (∀ a ∈ freeTpsTy T, List.lookup a σ = none) →
      Inox.Simplified.substTy σ T = T
  | .TypeParameter a, h => by
    simp only [Inox.Simplified.substTy, h a (by simp [freeTpsTy])]; rfl
  | .ADTType s ts, h => by
    simp only [Inox.Simplified.substTy, Ty.ADTType.injEq, true_and]
    exact substTys_eq_self_of_notin σ ts (fun a ha => h a (by simpa [freeTpsTy] using ha))
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TupleType _, _ | .SetType _, _ | .BagType _, _ | .MapType _ _, _
  | .FunctionType _ _, _ | .RefinementType _ _ _, _ | .PropType, _
  | .PiType _ _, _ | .SigmaType _ _, _ => rfl

private lemma substTys_eq_self_of_notin (σ : List (Id × Ty)) :
    ∀ ts : List Ty, (∀ a ∈ freeTpsTys ts, List.lookup a σ = none) →
      Inox.Simplified.substTys σ ts = ts
  | [], _ => rfl
  | t :: rest, h => by
    simp only [Inox.Simplified.substTys, List.cons.injEq]
    exact ⟨substTy_eq_self_of_notin σ t (fun a ha => h a (by simp [freeTpsTys, ha])),
      substTys_eq_self_of_notin σ rest (fun a ha => h a (by simp [freeTpsTys, ha]))⟩
end

private lemma resolve_bind_types_eq_substTy_of_ctor {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    {stps : List Id} {args1 : List Ty} {etys1 : List TypeBinding}
    (hnd : stps.Nodup) (hlen : stps.length = args1.length)
    (h_etys1_out : ∀ a, a ∉ hG.allBound → lookup_type etys1 a = none)
    {n : Nat} {env : List (Id × Ty)} {ck cfo : List Id}
    {F0 F1 : Ty}
    (hchk : checkMatchTy { hG.ctx with reqK := ck, reqFo := cfo } (some stps) n env F0 F1 = true)
    (hspec : stps = [] ∨ substSafeTy true F0 = true ∨ ∀ a ∈ freeTpsTy F0, a ∉ stps) :
    O.resolve (bind_types stps args1 etys1) F1 =
      Inox.Simplified.substTy (stps.zip (O.resolve_all etys1 args1)) F1 := by
  have hfb0 : freeTpsBound (some stps) hG.allBound F0 = true := by
    have hfb := freeTpsBound_of_checkMatchTy n env F0 F1 hchk
    simpa [hG.hctx] using hfb
  have hf1_sub : ∀ a ∈ freeTpsTy F1, a ∈ freeTpsTy F0 := freeTpsTy_of_checkMatchTy hchk
  have hfb1 : ∀ a ∈ freeTpsTy F1, a ∈ stps ∨ lookup_type etys1 a = none := by
    intro a ha
    have ha0 := hf1_sub a ha
    simp only [freeTpsBound, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hfb0
    rcases hfb0 a ha0 with hs | hnb
    · exact .inl hs
    · exact .inr (h_etys1_out a (by simpa using hnb))
  rcases hspec with rfl | hsafe0 | hnotin0
  · have ha1_out : ∀ a ∈ freeTpsTy F1, lookup_type (bind_types [] args1 etys1) a = none := by
      intro a _; simp [bind_types, lookup_type]
    rw [resolve_eq_self_of_lookup_none hO _ F1 ha1_out]
    simp [Inox.Simplified.substTy_nil]
  · have hsafe1 : substSafeTy false F1 = true := substSafeTy_of_checkMatchTy hchk hsafe0
    exact resolve_bind_types_eq_substTy_safe hO stps args1 etys1 hnd hlen F1 hsafe1 hfb1
  · have ha1_notin : ∀ a ∈ freeTpsTy F1, a ∉ stps := fun a ha => hnotin0 a (hf1_sub a ha)
    have hnone_bt : ∀ a ∈ freeTpsTy F1, lookup_type (bind_types stps args1 etys1) a = none := by
      intro a ha
      have hns := ha1_notin a ha
      have hne : lookup_type etys1 a = none := (hfb1 a ha).resolve_left hns
      exact lookup_type_bind_types_none_of stps args1 etys1 a hns hne
    have hnone_zip : ∀ a ∈ freeTpsTy F1, List.lookup a (stps.zip (O.resolve_all etys1 args1)) = none := by
      intro a ha
      have hns := ha1_notin a ha
      have hmem : ∀ (B : List Id) (ts : List Ty), a ∉ B → List.lookup a (B.zip ts) = none := by
        intro B; induction B with
        | nil => intro ts _; simp
        | cons b bs ih =>
          intro ts hb; cases ts with
          | nil => simp
          | cons _ rest =>
            have hne : a ≠ b := fun e => hb (e ▸ List.mem_cons_self)
            simp only [List.zip_cons_cons, List.lookup, beq_false_of_ne hne]
            exact ih rest (fun hm => hb (List.mem_cons_of_mem _ hm))
      exact hmem stps _ hns
    rw [resolve_eq_self_of_lookup_none hO _ F1 hnone_bt,
      substTy_eq_self_of_notin _ F1 hnone_zip]


private lemma decide_eq_true_of_inst {p : Prop} {inst : Decidable p}
    (h : @decide p inst = true) : p :=
  @of_decide_eq_true p inst h

private lemma sigma_has_type_rhs_of_typingWF {O : Oracle} {P : Program} (hTW : O.TypingWF P)
    {e : Env} {ws : List Value} {qs : List Param} {u : Ty}
    (hs : O.sigma_has_type P e ws qs u = true) :
    O.rhsWith O.answer (.sigma_has_type P e ws qs u) = true :=
  (hTW.answer (hTW.wf (q := .sigma_has_type P e ws qs u) hs)).symm.trans hs

private lemma lookup_ctor_id :
    ∀ {cs : List Constructor} {c id s : Id} {fs : List Param},
      lookup_ctor cs c = .Ok (.Constructor id s fs) → id = c
  | [], _, _, _, _, h => by rw [lookup_ctor.eq_def] at h; cases h
  | .Constructor a b d :: rest, c, id, s, fs, h => by
    rw [lookup_ctor.eq_def] at h; dsimp only at h
    split at h
    · next heq => cases h; exact heq.symm
    · exact lookup_ctor_id h

private lemma lookup_sort_id :
    ∀ {ss : List ADTSort} {s id : Id} {stps : List Id} {inv eq0 : Option Id},
      lookup_sort ss s = .Ok (.Sort id stps inv eq0) → id = s
  | [], _, _, _, _, _, h => by rw [lookup_sort.eq_def] at h; cases h
  | .Sort a b c d :: rest, s, id, stps, inv, eq0, h => by
    rw [lookup_sort.eq_def] at h; dsimp only at h
    split at h
    · next heq => cases h; exact heq.symm
    · exact lookup_sort_id h

lemma keyVal_of_has_type_R0 {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hTW0 : O.TypingWF R0.program) (hG : CheckedGen N inv bi eq b1 b2 R0 Re) :
    ∀ (m k : Nat) (etys0 : List TypeBinding) (bs0 : List Binding) (T0 : Ty) (v0 : Value),
      sizeOf v0 < m →
      sizeOf etys0 + sizeOf T0 < k →
      noBagKeyTy (lookupSortKey hG.keySorts) (erase (O.resolve etys0 T0)) = true →
      O.has_type R0.program (.Env etys0 bs0) v0 T0 = true →
      KeyVal R0.ctors R0.sorts (erase (O.resolve etys0 T0)) v0
  | 0, _, _, _, _, _, hm, _, _, _ => by omega
  | _, 0, _, _, _, _, _, hk, _, _ => by omega
  | m + 1, k + 1, etys0, bs0, T0, v0, hm, hk, hnb, hht => by
    cases T0 with
    | IntegerType =>
      rw [hO.resolve]; simp only [erase]
      have hr := has_type_rhs_of_typingWF hTW0 hht
      cases v0 <;> simp [Oracle.rhsWith, Semantics.prim_has_type] at hr
      exact .int _
    | BooleanType =>
      rw [hO.resolve]; simp only [erase]
      have hr := has_type_rhs_of_typingWF hTW0 hht
      cases v0 <;> simp [Oracle.rhsWith, Semantics.prim_has_type] at hr
      exact .bool _
    | UnitType =>
      rw [hO.resolve]; simp only [erase]
      have hr := has_type_rhs_of_typingWF hTW0 hht
      cases v0 <;> simp [Oracle.rhsWith, Semantics.prim_has_type] at hr
      exact .unit
    | CharType =>
      rw [hO.resolve]; simp only [erase]
      have hr := has_type_rhs_of_typingWF hTW0 hht
      cases v0 <;> simp [Oracle.rhsWith, Semantics.prim_has_type] at hr
      exact .char hr
    | RealType =>
      rw [hO.resolve]; simp only [erase]
      have hr := has_type_rhs_of_typingWF hTW0 hht
      cases v0 <;> simp [Oracle.rhsWith, Semantics.prim_has_type] at hr
      exact .real hr.1 hr.2
    | StringType =>
      rw [hO.resolve]; simp only [erase]
      have hr := has_type_rhs_of_typingWF hTW0 hht
      cases v0 <;> simp [Oracle.rhsWith, Semantics.prim_has_type] at hr
      exact .str hr
    | BVType s w =>
      rw [hO.resolve] at hnb ⊢; simp only [erase] at hnb ⊢
      simp only [noBagKeyTy, decide_eq_true_eq] at hnb
      have hr := has_type_rhs_of_typingWF hTW0 hht
      cases v0 <;> simp [Oracle.rhsWith, Semantics.prim_has_type] at hr
      rcases hr with ⟨⟨rfl, rfl⟩, hx⟩
      exact .bv hnb hx
    | FPType e s =>
      rw [hO.resolve] at hnb ⊢; simp only [erase] at hnb ⊢
      simp only [noBagKeyTy, decide_eq_true_eq] at hnb
      have hr := has_type_rhs_of_typingWF hTW0 hht
      cases v0 <;> simp [Oracle.rhsWith, Semantics.prim_has_type] at hr
      rcases hr with ⟨⟨rfl, rfl⟩, ⟨h0, hlt⟩, hcan⟩
      exact .fp hnb ⟨h0, hlt, hcan⟩
    | RoundingModeType =>
      rw [hO.resolve]; simp only [erase]
      have hr := has_type_rhs_of_typingWF hTW0 hht
      cases v0 <;> simp [Oracle.rhsWith, Semantics.prim_has_type] at hr
      exact .rm _
    | PropType | SetType _ | BagType _ | MapType _ _ | FunctionType _ _
    | «PiType» _ _ =>
      rw [hO.resolve] at hnb; simp [erase, noBagKeyTy] at hnb
    | «SigmaType» ps u =>
      rw [hO.resolve] at hnb ⊢; simp only [erase, noBagKeyTy] at hnb ⊢
      have hr := has_type_rhs_of_typingWF hTW0 hht
      cases v0 with
      | TupleV vs =>
        simp only [Oracle.rhsWith] at hr
        have hmem_sz : ∀ w ∈ vs, sizeOf w < m := by
          intro w hw
          have h1 := List.sizeOf_lt_of_mem hw
          have : sizeOf vs < sizeOf (Value.TupleV vs) := by simp only [Value.TupleV.sizeOf_spec]; omega
          omega
        have haux : ∀ (qs : List Param) (bs' : List Binding) (ws : List Value),
            (∀ w ∈ ws, sizeOf w < m) →
            noBagKeyTys (lookupSortKey hG.keySorts)
              (append_types (erase_params (O.resolve_params etys0 qs)) [erase (O.resolve etys0 u)]) = true →
            O.sigma_has_type R0.program (.Env etys0 bs') ws qs u = true →
            KeyVals R0.ctors R0.sorts
              (append_types (erase_params (O.resolve_params etys0 qs)) [erase (O.resolve etys0 u)]) ws := by
          intro qs
          induction qs with
          | nil =>
            intro bs' ws hsz' hnb' hs'
            rw [hO.resolve_params] at hnb' ⊢
            simp only [erase_params, append_types, noBagKeyTys, Bool.and_true] at hnb' ⊢
            have hsr := sigma_has_type_rhs_of_typingWF hTW0 hs'
            cases ws with
            | nil => simp [Oracle.rhsWith] at hsr
            | cons v rest =>
              cases rest with
              | cons _ _ => simp [Oracle.rhsWith] at hsr
              | nil =>
                simp only [Oracle.rhsWith] at hsr
                have hv_sz : sizeOf v < m := hsz' v List.mem_cons_self
                exact .cons (keyVal_of_has_type_R0 hO hTW0 hG m (sizeOf etys0 + sizeOf u + 1)
                  etys0 bs' u v hv_sz (Nat.lt_succ_self _) hnb' hsr) .nil
          | cons p rest ih =>
            cases p with
            | Param x t =>
              intro bs' ws hsz' hnb' hs'
              rw [hO.resolve_params] at hnb' ⊢; dsimp only at hnb' ⊢
              simp only [erase_params, append_types, noBagKeyTys, Bool.and_eq_true] at hnb' ⊢
              have hsr := sigma_has_type_rhs_of_typingWF hTW0 hs'
              cases ws with
              | nil => simp [Oracle.rhsWith] at hsr
              | cons w ws' =>
                simp only [Oracle.rhsWith, env_bind, Bool.and_eq_true] at hsr
                have hw_sz : sizeOf w < m := hsz' w List.mem_cons_self
                exact .cons (keyVal_of_has_type_R0 hO hTW0 hG m (sizeOf etys0 + sizeOf t + 1)
                    etys0 bs' t w hw_sz (Nat.lt_succ_self _) hnb'.1 hsr.1)
                  (ih (.Binding x w :: bs') ws' (fun z hz => hsz' z (List.mem_cons_of_mem _ hz)) hnb'.2 hsr.2)
        exact .tuple (haux ps bs0 vs hmem_sz hnb hr)
      | _ => simp [Oracle.rhsWith] at hr
    | RefinementType x b p =>
      rw [hO.resolve] at hnb ⊢; simp only [erase] at hnb ⊢
      have hr := has_type_rhs_of_typingWF hTW0 hht
      simp only [Oracle.rhsWith, Bool.and_eq_true] at hr
      have hsz : sizeOf etys0 + sizeOf b < k := by
        simp only [Ty.RefinementType.sizeOf_spec] at hk; omega
      exact keyVal_of_has_type_R0 hO hTW0 hG (m + 1) k etys0 bs0 b v0 hm hsz hnb hr.1
    | TypeParameter a =>
      rw [hO.resolve] at hnb ⊢
      have hr := has_type_rhs_of_typingWF hTW0 hht
      simp only [Oracle.rhsWith, env_types] at hr
      cases hl : lookup_type etys0 a with
      | none =>
        simp only [hl] at hr hnb ⊢
        cases v0 <;> simp at hr
        exact .tparam a _
      | some tb =>
        rcases tb with ⟨x, u, uenv⟩
        simp only [hl] at hr hnb ⊢
        have hlt := lookup_type_sizeOf_lt etys0 a x u uenv hl
        have hsz : sizeOf uenv + sizeOf u < k := by
          simp only [Ty.TypeParameter.sizeOf_spec] at hk; omega
        exact keyVal_of_has_type_R0 hO hTW0 hG (m + 1) k uenv [] u v0 hm hsz hnb hr
    | TupleType ts =>
      rw [hO.resolve] at hnb ⊢; simp only [erase, noBagKeyTy] at hnb ⊢
      have hr := has_type_rhs_of_typingWF hTW0 hht
      cases v0 with
      | TupleV vs =>
        simp only [Oracle.rhsWith] at hr
        have haux : ∀ (ts' : List Ty) (vs' : List Value),
            (∀ w ∈ vs', sizeOf w < m) →
            noBagKeyTys (lookupSortKey hG.keySorts) (erase_all (O.resolve_all etys0 ts')) = true →
            O.have_types R0.program (.Env etys0 bs0) vs' ts' = true →
            KeyVals R0.ctors R0.sorts (erase_all (O.resolve_all etys0 ts')) vs' := by
          intro ts'
          induction ts' with
          | nil =>
            intro vs' _ _ hht'
            have hrr := have_types_rhs_of_typingWF hTW0 hht'
            cases vs' <;> simp [Oracle.rhsWith] at hrr
            rw [hO.resolve_all]; exact .nil
          | cons t rest ih =>
            intro vs' hsz' hnb' hht'
            have hrr := have_types_rhs_of_typingWF hTW0 hht'
            cases vs' with
            | nil => simp [Oracle.rhsWith] at hrr
            | cons w ws =>
              simp only [Oracle.rhsWith, Bool.and_eq_true] at hrr
              rw [hO.resolve_all] at hnb' ⊢
              simp only [erase_all, noBagKeyTys, Bool.and_eq_true] at hnb' ⊢
              have hw_sz : sizeOf w < m := hsz' w List.mem_cons_self
              have hkv := keyVal_of_has_type_R0 hO hTW0 hG m (sizeOf etys0 + sizeOf t + 1)
                etys0 bs0 t w hw_sz (Nat.lt_succ_self _) hnb'.1 hrr.1
              exact .cons hkv (ih ws (fun u hu => hsz' u (List.mem_cons_of_mem _ hu)) hnb'.2 hrr.2)
        have hmem_sz : ∀ w ∈ vs, sizeOf w < m := by
          intro w hw
          have h1 := List.sizeOf_lt_of_mem hw
          have : sizeOf vs < sizeOf (Value.TupleV vs) := by simp only [Value.TupleV.sizeOf_spec]; omega
          omega
        exact .tuple (haux ts vs hmem_sz hnb hr)
      | _ => simp [Oracle.rhsWith] at hr
    | ADTType s args =>
      rw [hO.resolve] at hnb ⊢
      simp only [erase, noBagKeyTy] at hnb ⊢
      cases hks : lookupSortKey hG.keySorts s with
      | none => rw [hks] at hnb; cases hnb
      | some stps =>
        rw [hks, Bool.and_eq_true, beq_iff_eq] at hnb
        obtain ⟨hstps_len, hnb_args⟩ := hnb
        obtain ⟨hstps_nd, hs0_eq, _, hctor_info⟩ := keySorts_sort_info hG hks
        have hr := has_type_rhs_of_typingWF hTW0 hht
        cases v0 with
        | ADTV c vtps vs =>
          simp only [Oracle.rhsWith] at hr
          cases hP0 : R0.program with
          | Program fs0 cs0 ss0 ints0 eq0 ft0 =>
            simp only [hP0, env_types] at hr
            have hcs0_eq : R0.ctors = cs0 := by
              have := congrArg ctorsOf hP0; simpa [InputRead.program, ctorsOf] using this
            have hss0_eq : R0.sorts = ss0 := by
              have := congrArg sortsOf hP0; simpa [InputRead.program, sortsOf] using this
            rw [← hcs0_eq, ← hss0_eq] at hr
            rw [hs0_eq] at hr
            cases hlc : lookup_ctor R0.ctors c with
            | Stuck => simp [hlc] at hr
            | OutOfFuel => simp [hlc] at hr
            | Ok cd0 =>
              rcases cd0 with ⟨c', s2, fs_ctor⟩
              simp only [hlc, Bool.and_eq_true] at hr
              obtain ⟨⟨hr_s, hvtps_dec⟩, hpht⟩ := hr
              have hs2_eq : s = s2 := decide_eq_true_of_inst hr_s
              subst s2
              have hc'_eq := lookup_ctor_id hlc
              subst c'
              have hvtps : vtps = erase_all (O.resolve_all etys0 args) := decide_eq_true_of_inst hvtps_dec
              subst hvtps
              have hhp := hpht.1
              have hsort_len : stps.length = (erase_all (O.resolve_all etys0 args)).length := by
                rw [hstps_len]
              have hargs_len : stps.length = args.length := by
                rw [erase_all_length, resolve_all_length hO] at hsort_len; exact hsort_len
              have hargs_nb : ∀ p ∈ stps.zip (erase_all (O.resolve_all etys0 args)),
                  noBagKeyTy (lookupSortKey hG.keySorts) p.2 = true :=
                fun p hp => noBagKeyTys_mem hnb_args (List.of_mem_zip hp).2
              have hvtps_erase : ∀ t ∈ erase_all (O.resolve_all etys0 args), erase t = t := by
                have h_idem : ∀ xs : List Ty, ∀ t ∈ erase_all xs, erase t = t := by
                  intro xs
                  induction xs with
                  | nil => intro t ht; cases ht
                  | cons a as ih =>
                    intro t ht
                    simp only [erase_all, List.mem_cons] at ht
                    rcases ht with rfl | ht'
                    · exact erase_erase a
                    · exact ih t ht'
                exact h_idem _
              obtain ⟨_, hfs_info⟩ := hctor_info c fs_ctor hlc
              have hmem_sz : ∀ w ∈ vs, sizeOf w < m := by
                intro w hw
                have h1 := List.sizeOf_lt_of_mem hw
                have : sizeOf vs < sizeOf (Value.ADTV c (erase_all (O.resolve_all etys0 args)) vs) := by
                  simp only [Value.ADTV.sizeOf_spec]; omega
                omega
              have hp_aux : ∀ (ps : List Param) (ws : List Value) (bs' : List Binding),
                  (∀ p ∈ ps, match p with
                    | .Param _ F =>
                      noBagKeyTy (lookupSortKey hG.keySorts) F = true ∧ boundTps stps F = true) →
                  (∀ w ∈ ws, sizeOf w < m) →
                  O.params_have_types R0.program (.Env (bind_types stps args etys0) bs') ws ps = true →
                  KeyVals R0.ctors R0.sorts
                    (ps.map fun | .Param _ F => substTyG (stps.zip (erase_all (O.resolve_all etys0 args))) F) ws := by
                intro ps
                induction ps with
                | nil =>
                  intro ws bs' _ _ hpt
                  have hpr := params_have_types_rhs_of_typingWF hTW0 hpt
                  cases ws <;> simp [Oracle.rhsWith] at hpr
                  exact .nil
                | cons pr rest ih =>
                  cases pr with
                  | Param fn F =>
                    intro ws bs' hps_inf hws hpt
                    have hpr := params_have_types_rhs_of_typingWF hTW0 hpt
                    cases ws with
                    | nil => simp [Oracle.rhsWith] at hpr
                    | cons w ws' =>
                      simp only [Oracle.rhsWith, env_bind, Bool.and_eq_true] at hpr
                      have ⟨hF_nb, hF_bd⟩ := hps_inf (.Param fn F) List.mem_cons_self
                      have hF_er : erase (O.resolve (bind_types stps args etys0) F) =
                          substTyG (stps.zip (erase_all (O.resolve_all etys0 args))) F := by
                        rw [erase_resolve_bind_types_sub hO stps args etys0 hstps_nd hargs_len F
                          (fun a ha => .inl (boundTps_freeTps stps F hF_bd a ha))]
                        exact substTyG_resolve_bind_key hO (lookupSortKey hG.keySorts) stps
                          (erase_all (O.resolve_all etys0 args)) hstps_nd hsort_len hvtps_erase F hF_nb hF_bd
                      have hsub_nb : noBagKeyTy (lookupSortKey hG.keySorts)
                          (erase (O.resolve (bind_types stps args etys0) F)) = true := by
                        rw [hF_er]
                        exact noBagKeyTy_substTyG (lookupSortKey hG.keySorts) _ hargs_nb F hF_nb
                      have hkv := keyVal_of_has_type_R0 hO hTW0 hG m
                        (sizeOf (bind_types stps args etys0) + sizeOf F + 1)
                        (bind_types stps args etys0) bs' F w (hws w List.mem_cons_self) (Nat.lt_succ_self _) hsub_nb hpr.1
                      rw [hF_er] at hkv
                      exact .cons hkv (ih ws' (.Binding fn w :: bs')
                        (fun q hq => hps_inf q (List.mem_cons_of_mem _ hq))
                        (fun u hu => hws u (List.mem_cons_of_mem _ hu)) hpr.2)
              have hkvs := hp_aux fs_ctor vs []
                (fun p hp => by cases p with | Param fn F => exact hfs_info fn F hp)
                hmem_sz (by rw [hP0, ← hcs0_eq, ← hss0_eq]; exact hhp)
              exact .adt hlc hs0_eq hsort_len hkvs (erase_all_erase_all _)
        | _ => simp [Oracle.rhsWith] at hr
termination_by m k _ _ _ _ _ _ _ _ => (m, k)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma valRel_encGenVal_of_has_type {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hTW0 : O.TypingWF R0.program) (hG : CheckedGen N inv bi eq b1 b2 R0 Re) :
    ∀ (m k tsz : Nat) {tparamsOpt : Option (List Id)} {rk rfo ctx_k ctx_fo : List Id}
      {etys0 etys1 : List TypeBinding} {bs0 : List Binding}
      {n : Nat} {env : List (Id × Ty)} {T0 T1 : Ty} {v0 : Value},
      sizeOf v0 < m →
      sizeOf etys0 < k →
      sizeOf T0 < tsz →
      (∀ a ∈ ctx_k, a ∈ rk) →
      (∀ a ∈ ctx_fo, a ∈ rfo) →
      TenvMatchRel O hG tparamsOpt rk rfo etys0 etys1 →
      checkMatchTy { hG.ctx with reqK := ctx_k, reqFo := ctx_fo } tparamsOpt n env T0 T1 = true →
      firstOrderTy hG.foSorts (O.resolve etys0 T0) = true →
      O.has_type R0.program (.Env etys0 bs0) v0 T0 = true →
      ValRel O hG (erase (O.resolve etys0 T0)) v0 (encGenVal N v0)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, _, _, _, _, _, _, _, _ => by omega
  | _, 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hk, _, _, _, _, _, _, _ => by omega
  | _, _, 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ht, _, _, _, _, _, _ => by omega
  | m + 1, k + 1, tsz + 1, tparamsOpt, rk, rfo, ctx_k, ctx_fo, etys0, etys1, bs0, n, env, T0, T1, v0,
      hm, hk, ht, hsubK, hsubF, hTM, hcm, hfo, hht => by
    cases n with
    | zero => rw [checkMatchTy_zero] at hcm; cases hcm
    | succ n' =>
      cases T0 with
      | IntegerType =>
        cases T1 <;> try simp [checkMatchTy] at hcm
        rw [hO.resolve]; simp only [erase]
        have hr := has_type_rhs_of_typingWF hTW0 hht
        cases v0 <;> simp [Oracle.rhsWith, Semantics.prim_has_type] at hr
        rw [ValRel.eq_def]; simp [encGenVal]
      | BooleanType =>
        cases T1 <;> try simp [checkMatchTy] at hcm
        rw [hO.resolve]; simp only [erase]
        have hr := has_type_rhs_of_typingWF hTW0 hht
        cases v0 <;> simp [Oracle.rhsWith, Semantics.prim_has_type] at hr
        rw [ValRel.eq_def]; simp [encGenVal]
      | UnitType =>
        cases T1 <;> try simp [checkMatchTy] at hcm
        rw [hO.resolve]; simp only [erase]
        have hr := has_type_rhs_of_typingWF hTW0 hht
        cases v0 <;> simp [Oracle.rhsWith, Semantics.prim_has_type] at hr
        rw [ValRel.eq_def]; simp [encGenVal]
      | CharType =>
        cases T1 <;> try simp [checkMatchTy] at hcm
        rw [hO.resolve]; simp only [erase]
        have hr := has_type_rhs_of_typingWF hTW0 hht
        cases v0 <;> simp [Oracle.rhsWith, Semantics.prim_has_type] at hr
        rw [ValRel.eq_def]; simp [encGenVal, hr]
      | RealType =>
        cases T1 <;> try simp [checkMatchTy] at hcm
        rw [hO.resolve]; simp only [erase]
        have hr := has_type_rhs_of_typingWF hTW0 hht
        cases v0 <;> simp [Oracle.rhsWith, Semantics.prim_has_type] at hr
        rw [ValRel.eq_def]; simp [encGenVal, hr]
      | StringType =>
        cases T1 <;> try simp [checkMatchTy] at hcm
        rw [hO.resolve]; simp only [erase]
        have hr := has_type_rhs_of_typingWF hTW0 hht
        cases v0 <;> simp [Oracle.rhsWith, Semantics.prim_has_type] at hr
        rw [ValRel.eq_def]; simp [encGenVal, hr]
      | BVType s0 w0 =>
        cases T1 with
        | BVType s1 w1 =>
          simp only [checkMatchTy, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcm
          rcases hcm with ⟨⟨rfl, rfl⟩, hw0⟩
          rw [hO.resolve]; simp only [erase]
          have hr := has_type_rhs_of_typingWF hTW0 hht
          cases v0 <;> simp [Oracle.rhsWith, Semantics.prim_has_type] at hr
          rcases hr with ⟨⟨rfl, rfl⟩, hx⟩
          rw [ValRel.eq_def]; simp [encGenVal, hw0, hx]
        | _ => simp [checkMatchTy] at hcm
      | FPType e0 s0 =>
        cases T1 with
        | FPType e1 s1 =>
          simp only [checkMatchTy, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcm
          rcases hcm with ⟨⟨rfl, rfl⟩, ⟨he1, hs2⟩⟩
          rw [hO.resolve]; simp only [erase]
          have hr := has_type_rhs_of_typingWF hTW0 hht
          cases v0 <;> simp [Oracle.rhsWith, Semantics.prim_has_type] at hr
          rcases hr with ⟨⟨rfl, rfl⟩, ⟨h0, hlt⟩, hcan⟩
          rw [ValRel.eq_def]; simp only [encGenVal]
          exact ⟨trivial, trivial, trivial, trivial, trivial, by omega, h0, hlt, hcan⟩
        | _ => simp [checkMatchTy] at hcm
      | RoundingModeType =>
        cases T1 <;> try simp [checkMatchTy] at hcm
        rw [hO.resolve]; simp only [erase]
        have hr := has_type_rhs_of_typingWF hTW0 hht
        cases v0 <;> simp [Oracle.rhsWith, Semantics.prim_has_type] at hr
        rw [ValRel.eq_def]; simp [encGenVal]
      | PropType =>
        rw [hO.resolve] at hfo; simp [firstOrderTy, noFnSyntaxTy] at hfo
      | FunctionType _ _ =>
        rw [hO.resolve] at hfo; simp [firstOrderTy, noFnSyntaxTy] at hfo
      | «PiType» _ _ =>
        rw [hO.resolve] at hfo; simp [firstOrderTy, noFnSyntaxTy] at hfo
      | «SigmaType» _ _ =>
        rw [hO.resolve] at hfo; simp [firstOrderTy, noFnSyntaxTy] at hfo
      | RefinementType x0 b0 p0 =>
        obtain ⟨x1, b1, p1, heq, _, hsub, _⟩ := checkMatchTy_Refinement_inv hcm
        subst heq
        rw [hO.resolve] at hfo ⊢; simp only [erase, firstOrderTy, noFnSyntaxTy] at hfo ⊢
        have hr := has_type_rhs_of_typingWF hTW0 hht
        simp only [Oracle.rhsWith, Bool.and_eq_true] at hr
        have hbt : sizeOf b0 < tsz := by simp only [Ty.RefinementType.sizeOf_spec] at ht; omega
        exact valRel_encGenVal_of_has_type hO hTW0 hG (m + 1) (k + 1) tsz hm hk hbt hsubK hsubF hTM hsub hfo hr.1
      | TypeParameter a =>
        cases T1 with
        | TypeParameter a1 =>
          rw [hO.resolve] at hfo ⊢
          have hr := has_type_rhs_of_typingWF hTW0 hht
          simp only [Oracle.rhsWith, env_types] at hr
          cases hl0 : lookup_type etys0 a with
          | none =>
            simp only [hl0] at hr hfo ⊢
            cases v0 <;> simp at hr
            rw [ValRel.eq_def]; simp [encGenVal]
          | some tb0 =>
            rcases tb0 with ⟨x0, u0, uenv0⟩
            simp only [hl0] at hr hfo ⊢
            obtain ⟨hnone, hsome⟩ := tenvMatchRel_lookup hTM a
            cases hl1 : lookup_type etys1 a with
            | none => rw [hnone.2 hl1] at hl0; cases hl0
            | some tb1 =>
              rcases tb1 with ⟨x1, u1, uenv1⟩
              obtain ⟨_, _, hsz, tp', rk', rfo', ck', cfo', n_u, hsubK', hsubF', hTM', hchk', _, _⟩ :=
                hsome x0 u0 uenv0 x1 u1 uenv1 hl0 hl1
              have hk_u : sizeOf uenv0 < k := by
                have h1 := lookup_type_sizeOf_lt etys0 a x0 u0 uenv0 hl0; omega
              exact valRel_encGenVal_of_has_type hO hTW0 hG (m + 1) k (sizeOf u0 + 1) hm hk_u (Nat.lt_succ_self _)
                hsubK' hsubF' hTM' hchk' hfo hr
        | _ => simp [checkMatchTy] at hcm
      | TupleType ts0 =>
        cases T1 with
        | TupleType ts1 =>
          simp only [checkMatchTy] at hcm
          rw [hO.resolve] at hfo ⊢; simp only [erase, firstOrderTy, noFnSyntaxTy] at hfo ⊢
          have hr := has_type_rhs_of_typingWF hTW0 hht
          cases v0 with
          | TupleV vs0 =>
            simp only [Oracle.rhsWith] at hr
            have haux : ∀ (ts' ts1' : List Ty) (vs' : List Value),
                checkMatchTys { hG.ctx with reqK := ctx_k, reqFo := ctx_fo } tparamsOpt n' env ts' ts1' = true →
                noFnSyntaxTys hG.foSorts (O.resolve_all etys0 ts') = true →
                (∀ w ∈ vs', sizeOf w < m) →
                O.have_types R0.program (.Env etys0 bs0) vs' ts' = true →
                (erase_all (O.resolve_all etys0 ts')).length = vs'.length ∧
                vs'.length = (encGenValList N vs').length ∧
                ∀ (i : Nat) (h0 : i < vs'.length) (h1 : i < (encGenValList N vs').length)
                    (ht' : i < (erase_all (O.resolve_all etys0 ts')).length),
                  ValRel O hG (erase_all (O.resolve_all etys0 ts'))[i] vs'[i] (encGenValList N vs')[i] := by
              intro ts'
              induction ts' with
              | nil =>
                intro ts1' vs' hcm' _ _ hht'
                cases ts1' <;> try simp [checkMatchTys] at hcm'
                have hrr := have_types_rhs_of_typingWF hTW0 hht'
                cases vs' <;> try simp [Oracle.rhsWith] at hrr
                rw [hO.resolve_all]; exact ⟨rfl, rfl, fun i h0 => by simp at h0⟩
              | cons t rest ih =>
                intro ts1' vs' hcm' hfo' hsz' hht'
                cases ts1' with
                | nil => simp [checkMatchTys] at hcm'
                | cons t1 rest1 =>
                  simp only [checkMatchTys, Bool.and_eq_true] at hcm'
                  have hrr := have_types_rhs_of_typingWF hTW0 hht'
                  cases vs' with
                  | nil => simp [Oracle.rhsWith] at hrr
                  | cons w ws =>
                    simp only [Oracle.rhsWith, Bool.and_eq_true] at hrr
                    rw [hO.resolve_all] at hfo' ⊢
                    simp only [noFnSyntaxTys, Bool.and_eq_true] at hfo'
                    simp only [erase_all, encGenValList]
                    obtain ⟨hl1, hl2, hmem⟩ := ih rest1 ws hcm'.2 hfo'.2
                      (fun u hu => hsz' u (List.mem_cons_of_mem _ hu)) hrr.2
                    have hw := valRel_encGenVal_of_has_type hO hTW0 hG m (k + 1) (sizeOf t + 1)
                      (hsz' w List.mem_cons_self) hk (Nat.lt_succ_self _) hsubK hsubF hTM hcm'.1 hfo'.1 hrr.1
                    refine ⟨by simp [hl1], by simp [hl2], fun i h0 h1 ht' => ?_⟩
                    cases i with
                    | zero => exact hw
                    | succ j => exact hmem j (by simp at h0; omega) (by simp at h1; omega) (by simp at ht'; omega)
            have hmem_sz : ∀ w ∈ vs0, sizeOf w < m := by
              intro w hw
              have h1 := List.sizeOf_lt_of_mem hw
              have : sizeOf vs0 < sizeOf (Value.TupleV vs0) := by simp only [Value.TupleV.sizeOf_spec]; omega
              omega
            rw [ValRel.eq_def]
            simpa [encGenVal] using haux ts0 ts1 vs0 hcm hfo hmem_sz hr
          | _ => simp [Oracle.rhsWith] at hr
        | _ => simp [checkMatchTy] at hcm
      | SetType u0 =>
        cases T1 with
        | SetType u1 =>
          simp only [checkMatchTy] at hcm
          rw [hO.resolve] at hfo ⊢; simp only [erase, firstOrderTy, noFnSyntaxTy] at hfo ⊢
          have hr := has_type_rhs_of_typingWF hTW0 hht
          cases v0 with
          | SetV b0 xs0 =>
            simp only [Oracle.rhsWith, env_types, Bool.and_eq_true] at hr
            obtain ⟨her_dec, hall, _⟩ := hr
            have her : erase b0 = erase (O.resolve etys0 u0) := decide_eq_true_of_inst her_dec
            have haux : ∀ xs' : List Value,
                (∀ w ∈ xs', sizeOf w < m) →
                O.all_have_type R0.program (.Env etys0 bs0) xs' u0 = true →
                xs'.length = (encGenValList N xs').length ∧
                ∀ (i : Nat) (h0 : i < xs'.length) (h1 : i < (encGenValList N xs').length),
                  ValRel O hG (erase (O.resolve etys0 u0)) xs'[i] (encGenValList N xs')[i] := by
              intro xs'
              induction xs' with
              | nil => intro _ _; exact ⟨rfl, fun i h0 => by simp at h0⟩
              | cons w ws ih =>
                intro hsz' ha'
                have har := all_have_type_rhs_of_typingWF hTW0 ha'
                simp only [Oracle.rhsWith, Bool.and_eq_true] at har
                obtain ⟨hl, hmem⟩ := ih (fun u hu => hsz' u (List.mem_cons_of_mem _ hu)) har.2
                have hw := valRel_encGenVal_of_has_type hO hTW0 hG m (k + 1) (sizeOf u0 + 1)
                  (hsz' w List.mem_cons_self) hk (Nat.lt_succ_self _) hsubK hsubF hTM hcm hfo har.1
                refine ⟨by simp [encGenValList, hl], fun i h0 h1 => ?_⟩
                cases i with
                | zero => exact hw
                | succ j => exact hmem j (by simp at h0; omega) (by simp [encGenValList] at h1; omega)
            have hmem_sz : ∀ w ∈ xs0, sizeOf w < m := by
              intro w hw
              have h1 := List.sizeOf_lt_of_mem hw
              have : sizeOf xs0 < sizeOf (Value.SetV b0 xs0) := by simp only [Value.SetV.sizeOf_spec]; omega
              omega
            obtain ⟨hl, hmem⟩ := haux xs0 hmem_sz hall
            rw [ValRel.eq_def]
            refine ⟨her, ?_, hl, hmem⟩
            rw [erase_encTy, her]
          | _ => simp [Oracle.rhsWith] at hr
        | _ => simp [checkMatchTy] at hcm
      | MapType k0 v0_ty =>
        cases T1 with
        | MapType k1 v1_ty =>
          simp only [checkMatchTy, Bool.and_eq_true] at hcm
          rw [hO.resolve] at hfo ⊢; simp only [erase, firstOrderTy, noFnSyntaxTy, Bool.and_eq_true] at hfo ⊢
          have hr := has_type_rhs_of_typingWF hTW0 hht
          cases v0 with
          | MapV kt0 vt0 es0 d0 =>
            simp only [Oracle.rhsWith, env_types, Bool.and_eq_true] at hr
            obtain ⟨⟨hek_dec, hev_dec⟩, hd, hmht, _⟩ := hr
            have hek : erase kt0 = erase (O.resolve etys0 k0) := decide_eq_true_of_inst hek_dec
            have hev : erase vt0 = erase (O.resolve etys0 v0_ty) := decide_eq_true_of_inst hev_dec
            have hd_sz : sizeOf d0 < m := by simp only [Value.MapV.sizeOf_spec] at hm; omega
            have hd_rel := valRel_encGenVal_of_has_type hO hTW0 hG m (k + 1) (sizeOf v0_ty + 1)
              hd_sz hk (Nat.lt_succ_self _) hsubK hsubF hTM hcm.2 hfo.2 hd
            have haux : ∀ es' : List MapEntry,
                (∀ e ∈ es', sizeOf (mapEntryK e) < m ∧ sizeOf (mapEntryV e) < m) →
                O.map_has_type R0.program (.Env etys0 bs0) es' k0 v0_ty = true →
                es'.length = (encGenMap N es').length ∧
                ∀ (i : Nat) (h0 : i < es'.length) (h1 : i < (encGenMap N es').length),
                  ValRel O hG (erase (O.resolve etys0 k0)) (mapEntryK es'[i]) (mapEntryK (encGenMap N es')[i]) ∧
                  ValRel O hG (erase (O.resolve etys0 v0_ty)) (mapEntryV es'[i]) (mapEntryV (encGenMap N es')[i]) := by
              intro es'
              induction es' with
              | nil => intro _ _; exact ⟨rfl, fun i h0 => by simp at h0⟩
              | cons e rest ih =>
                rcases e with ⟨ek, ev⟩
                intro hsz' hmt'
                have hmr := map_has_type_rhs_of_typingWF hTW0 hmt'
                simp only [Oracle.rhsWith, Bool.and_eq_true] at hmr
                have hsz_e := hsz' (.MapEntry ek ev) List.mem_cons_self
                have hkr := valRel_encGenVal_of_has_type hO hTW0 hG m (k + 1) (sizeOf k0 + 1)
                  hsz_e.1 hk (Nat.lt_succ_self _) hsubK hsubF hTM hcm.1 hfo.1 hmr.1.1
                have hvr := valRel_encGenVal_of_has_type hO hTW0 hG m (k + 1) (sizeOf v0_ty + 1)
                  hsz_e.2 hk (Nat.lt_succ_self _) hsubK hsubF hTM hcm.2 hfo.2 hmr.1.2
                obtain ⟨hl, hmem⟩ := ih (fun u hu => hsz' u (List.mem_cons_of_mem _ hu)) hmr.2
                refine ⟨by simp [encGenMap, hl], fun i h0 h1 => ?_⟩
                cases i with
                | zero => exact ⟨hkr, hvr⟩
                | succ j => exact hmem j (by simp at h0; omega) (by simp [encGenMap] at h1; omega)
            have hmem_sz : ∀ e ∈ es0, sizeOf (mapEntryK e) < m ∧ sizeOf (mapEntryV e) < m := by
              intro e he
              have h1 := List.sizeOf_lt_of_mem he
              have hMap : sizeOf es0 < sizeOf (Value.MapV kt0 vt0 es0 d0) := by
                simp only [Value.MapV.sizeOf_spec]; omega
              exact ⟨Nat.lt_trans (mapEntryK_lt e) (by omega), Nat.lt_trans (mapEntryV_lt e) (by omega)⟩
            obtain ⟨hl, hmem⟩ := haux es0 hmem_sz hmht
            rw [ValRel.eq_def]
            refine ⟨hek, hev, ?_, ?_, hd_rel, hl, hmem⟩
            · rw [erase_encTy, hek]
            · rw [erase_encTy, hev]
          | _ => simp [Oracle.rhsWith] at hr
        | _ => simp [checkMatchTy] at hcm
      | BagType u0 =>
        cases T1 with
        | ADTType b ts1 =>
          rcases ts1 with _ | ⟨u1, _ | _⟩
          · simp [checkMatchTy] at hcm
          · simp only [checkMatchTy, Bool.and_eq_true, beq_iff_eq] at hcm
            rcases hcm with ⟨⟨⟨_, hnb_u0⟩, hta⟩, hcm_u⟩
            have hta' : tpsAllowed tparamsOpt rk hG.allBound u0 = true := by
              revert hta
              cases tparamsOpt with
              | none => intro _; rfl
              | some tps =>
                simp only [tpsAllowed, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
                intro h a ha
                rcases h a ha with (ha1 | ha2) | ha3
                · exact .inl (.inl (decide_eq_true (hsubK a (by simpa [hG.hctx] using ha1))))
                · exact .inl (.inr (by simpa [hG.hctx] using ha2))
                · exact .inr (by simpa [hG.hctx] using ha3)
            have hfb0 : freeTpsBound tparamsOpt hG.allBound u0 = true := by
              have hfb := freeTpsBound_of_checkMatchTy n' [] u0 u1 hcm_u
              simpa [hG.hctx] using hfb
            have hTB := tenvMatchRel_to_tenvBound hO hTM
            have hNB : noBagKeyTy (lookupSortKey hG.keySorts) (erase (O.resolve etys0 u0)) = true :=
              noBagKeyTy_resolve hO hG hTB u0 (by simpa [hG.hctx] using hnb_u0) hta' hfb0
            rw [hO.resolve]; simp only [erase]
            have hr := has_type_rhs_of_typingWF hTW0 hht
            cases v0 with
            | BagV t0 xs0 =>
              simp only [Oracle.rhsWith, env_types, Bool.and_eq_true] at hr
              obtain ⟨her_dec, hbag, hdist_dec⟩ := hr
              have her : erase t0 = erase (O.resolve etys0 u0) := decide_eq_true_of_inst her_dec
              have hdist_f : ∃ fuel, distinct_values O R0.program fuel (bag_elems xs0) = .Ok true := by
                obtain ⟨fuel, hf⟩ := decide_eq_true_of_inst hdist_dec
                exact ⟨fuel, decide_eq_true_of_inst hf⟩
              obtain ⟨fuel, hdist⟩ := hdist_f
              have hCan0 : Inox.Bags.Canon valEq (KeyVal R0.ctors R0.sorts (erase (O.resolve etys0 u0))) xs0 :=
                Inox.Bags.canon_of_typed hO hTW0 (keyVal_keyEq hO R0.program _)
                  (fun w hw => keyVal_of_has_type_R0 hO hTW0 hG (sizeOf w + 1) (sizeOf etys0 + sizeOf u0 + 1)
                    etys0 bs0 u0 w (Nat.lt_succ_self _) (Nat.lt_succ_self _) hNB hw) hbag hdist
              simp only [encGenVal, her]
              exact valRel_encodeEntries hO hG hNB her hCan0
            | _ => simp [Oracle.rhsWith] at hr
          · simp [checkMatchTy] at hcm
        | _ => simp [checkMatchTy] at hcm
      | ADTType s0 args0 =>
        cases T1 with
        | ADTType s1 args1 =>
          simp only [checkMatchTy, Bool.and_eq_true, beq_iff_eq] at hcm
          rcases hcm with ⟨⟨rfl, hs0_ne⟩, hm_rest⟩
          rw [hG.hctx] at hm_rest
          dsimp only at hm_rest
          cases hls : lookup_sort R0.sorts s0 with
          | Stuck => simp [hls] at hm_rest
          | OutOfFuel => simp [hls] at hm_rest
          | Ok sd =>
            rcases sd with ⟨sd_id, stps, inv0, eq0⟩
            cases hskf : List.lookup s0 hG.skf with
            | none => simp [hls, hskf] at hm_rest
            | some skFl =>
              cases hsff : List.lookup s0 hG.sff with
              | none => simp [hls, hskf, hsff] at hm_rest
              | some sfFl =>
                simp only [hls, hskf, hsff, Bool.and_eq_true, beq_iff_eq] at hm_rest
                obtain ⟨⟨⟨⟨hlen_args, hargs⟩, hflag⟩, hreqK⟩, hreqF⟩ := hm_rest
                have hsd_eq := lookup_sort_id hls
                subst sd_id
                have hs0_mem : ADTSort.Sort s0 stps inv0 eq0 ∈ R0.sorts := sort_mem_of_lookup hls
                obtain ⟨hstps_nd, _, _⟩ := hG.hsorts s0 stps inv0 eq0 hs0_mem
                rw [hO.resolve] at hfo ⊢
                simp only [firstOrderTy, noFnSyntaxTy, Bool.and_eq_true] at hfo
                obtain ⟨hs0_fo, hargs_fo⟩ := hfo
                have hr := has_type_rhs_of_typingWF hTW0 hht
                cases v0 with
                | ADTV c0 vtps0 vs0 =>
                  simp only [Oracle.rhsWith] at hr
                  cases hP0 : R0.program with
                  | Program fs0 cs0 ss0 ints0 eq0p ft0 =>
                    simp only [hP0, env_types] at hr
                    have hcs0_eq : R0.ctors = cs0 := by
                      have := congrArg ctorsOf hP0; simpa [InputRead.program, ctorsOf] using this
                    have hss0_eq : R0.sorts = ss0 := by
                      have := congrArg sortsOf hP0; simpa [InputRead.program, sortsOf] using this
                    rw [← hcs0_eq, ← hss0_eq] at hr
                    rw [hls] at hr
                    cases hlc : lookup_ctor R0.ctors c0 with
                    | Stuck => simp [hlc] at hr
                    | OutOfFuel => simp [hlc] at hr
                    | Ok cd0 =>
                      rcases cd0 with ⟨c0', s0', fs0_ctor⟩
                      simp only [hlc, Bool.and_eq_true] at hr
                      obtain ⟨⟨hs0_dec, hvtps_dec⟩, hpht⟩ := hr
                      have hs0_eq_s : s0 = s0' := decide_eq_true_of_inst hs0_dec
                      subst s0'
                      have hvtps0 : vtps0 = erase_all (O.resolve_all etys0 args0) := decide_eq_true_of_inst hvtps_dec
                      subst vtps0
                      have hc0_eq := lookup_ctor_id hlc
                      subst c0'
                      have hc0_mem := ctor_mem_of_lookup hlc
                      obtain ⟨_, stps', inv0', eq0', fs1_ctor, skFl', sfFl', envOut,
                        hls', hlc1, hskf', hsff', hsk_len, hsf_len, hcmp_fs, _, _⟩ :=
                        hG.hctors c0 s0 fs0_ctor hc0_mem
                      rw [hls] at hls'; cases hls'
                      rw [hskf] at hskf'; cases hskf'
                      rw [hsff] at hsff'; cases hsff'
                      have hargs_len_eq : args0.length = args1.length := by
                        have haux : ∀ (ctx' : MatchCtx) (l0 l1 : List Ty),
                            checkMatchTys ctx' tparamsOpt n' [] l0 l1 = true → l0.length = l1.length := by
                          intro ctx' l0
                          induction l0 with
                          | nil => intro l1 hc; cases l1 <;> [rfl; simp [checkMatchTys] at hc]
                          | cons a as ih =>
                            intro l1 hc; cases l1 with
                            | nil => simp [checkMatchTys] at hc
                            | cons b bs =>
                              simp only [checkMatchTys, Bool.and_eq_true] at hc
                              simp [ih bs hc.2]
                        exact haux _ args0 args1 hargs
                      have hBall : ∀ a ∈ stps, a ∈ hG.allBound := by
                        intro a ha
                        rw [hG.hallBound]
                        refine List.mem_append_right _ (List.mem_flatMap.2 ⟨.Sort s0 stps inv0 eq0, hs0_mem, ha⟩)
                      have hreqK_rk : flaggedReqOk tparamsOpt rk hG.allBound skFl args0 = true := by
                        revert hreqK
                        simp only [flaggedReqOk, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
                        intro h p hp_zip
                        rcases h p hp_zip with hfl | hta
                        · exact .inl hfl
                        · right; revert hta; cases tparamsOpt with
                          | none => intro _; rfl
                          | some tps =>
                            simp only [tpsAllowed, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
                            intro ht x hx; rcases ht x hx with (hx1 | hx2) | hx3
                            · exact .inl (.inl (decide_eq_true (hsubK x (decide_eq_true_of_inst hx1))))
                            · exact .inl (.inr hx2)
                            · exact .inr hx3
                      have hreqF_rfo : flaggedReqOk tparamsOpt rfo hG.allBound sfFl args0 = true := by
                        revert hreqF
                        simp only [flaggedReqOk, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
                        intro h p hp_zip
                        rcases h p hp_zip with hfl | hta
                        · exact .inl hfl
                        · right; revert hta; cases tparamsOpt with
                          | none => intro _; rfl
                          | some tps =>
                            simp only [tpsAllowed, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
                            intro ht x hx; rcases ht x hx with (hx1 | hx2) | hx3
                            · exact .inl (.inl (decide_eq_true (hsubF x (decide_eq_true_of_inst hx1))))
                            · exact .inl (.inr hx2)
                            · exact .inr hx3
                      have hargs_zip : ∀ p ∈ args0.zip args1,
                          checkMatchTy { hG.ctx with reqK := ctx_k, reqFo := ctx_fo } tparamsOpt n' [] p.1 p.2 = true := by
                        have haux : ∀ (ctx' : MatchCtx) (l0 l1 : List Ty),
                            checkMatchTys ctx' tparamsOpt n' [] l0 l1 = true →
                            ∀ p ∈ l0.zip l1, checkMatchTy ctx' tparamsOpt n' [] p.1 p.2 = true := by
                          intro ctx' l0
                          induction l0 with
                          | nil => intro l1 _ p hp; cases hp
                          | cons a as ih =>
                            intro l1 hc p hp; cases l1 with
                            | nil => cases hp
                            | cons b bs =>
                              simp only [checkMatchTys, Bool.and_eq_true] at hc
                              rcases List.mem_cons.1 hp with hEq | hrest
                              · cases hEq; exact hc.1
                              · exact ih bs hc.2 p hrest
                        exact haux _ args0 args1 (by simpa [hG.hctx] using hargs)
                      have hTM_bind : TenvMatchRel O hG (some stps) (flaggedList skFl stps) (flaggedList sfFl stps)
                          (bind_types stps args0 etys0) (bind_types stps args1 etys1) :=
                        .bind stps skFl sfFl args0 args1 n' ctx_k ctx_fo hsubK hsubF hTM hstps_nd hBall
                          hlen_args (by rw [← hargs_len_eq, hlen_args]) hsk_len hsf_len hargs_zip
                          (by simpa [hG.hctx] using hflag) hreqK_rk hreqF_rfo
                      have hTB0 := tenvMatchRel_to_tenvBound hO hTM
                      have hmem_sz : ∀ w ∈ vs0, sizeOf w < m := by
                        intro w hw
                        have h1 := List.sizeOf_lt_of_mem hw
                        have : sizeOf vs0 < sizeOf (Value.ADTV c0 (erase_all (O.resolve_all etys0 args0)) vs0) := by
                          simp only [Value.ADTV.sizeOf_spec]; omega
                        omega
                      have hFoF : ∀ fn F0, .Param fn F0 ∈ fs0_ctor → firstOrderTy hG.foSorts F0 = true :=
                        (hG.hFoOk s0 (decide_eq_true_of_inst hs0_fo)).2 c0 s0 fs0_ctor hc0_mem rfl
                      have hFields : ∀ (m_cmp : Nat) (ps0 ps1 : List Param) (ws : List Value)
                          (env_p env_out : List (Id × Ty)) (bs' : List Binding),
                          checkMatchParams { hG.ctx with reqK := flaggedList skFl stps, reqFo := flaggedList sfFl stps }
                            (some stps) m_cmp env_p ps0 ps1 = some env_out →
                          (∀ fn F0, .Param fn F0 ∈ ps0 → firstOrderTy hG.foSorts F0 = true) →
                          (∀ w ∈ ws, sizeOf w < m) →
                          O.params_have_types R0.program (.Env (bind_types stps args0 etys0) bs') ws ps0 = true →
                          ws.length = ps0.length ∧
                          ∀ (i : Nat) (h0 : i < ws.length) (hf : i < ps0.length),
                            let F0 := match ps0[i] with | .Param _ T => T
                            ValRel O hG (erase (O.resolve (bind_types stps (erase_all (O.resolve_all etys0 args0)) []) F0))
                              ws[i] (encGenVal N ws[i]) := by
                        intro m_cmp ps0
                        induction ps0 with
                        | nil =>
                          intro ps1 ws env_p env_out bs' _ _ _ hpt
                          have hpr := params_have_types_rhs_of_typingWF hTW0 hpt
                          cases ws <;> simp [Oracle.rhsWith] at hpr
                          exact ⟨rfl, fun i h0 => by simp at h0⟩
                        | cons p0 rest0 ih =>
                          cases p0 with
                          | Param fn0 F0 =>
                            intro ps1 ws env_p env_out bs' hcmp' hps_fo hws hpt
                            cases ps1 with
                            | nil => simp [checkMatchParams] at hcmp'
                            | cons p1 rest1 =>
                              cases p1 with
                              | Param fn1 F1 =>
                                simp only [checkMatchParams] at hcmp'
                                split at hcmp'
                                · rename_i hcond
                                  simp only [Bool.and_eq_true] at hcond
                                  have hpr := params_have_types_rhs_of_typingWF hTW0 hpt
                                  cases ws with
                                  | nil => simp [Oracle.rhsWith] at hpr
                                  | cons w ws' =>
                                    simp only [Oracle.rhsWith, env_bind, Bool.and_eq_true] at hpr
                                    have hF0_fo := hps_fo fn0 F0 List.mem_cons_self
                                    have hfb0 : freeTpsBound (some stps) hG.allBound F0 = true := by
                                      have := freeTpsBound_of_checkMatchTy _ env_p F0 F1 hcond.2
                                      simpa [hG.hctx] using this
                                    have hF0_free : ∀ a ∈ freeTpsTy F0, a ∈ stps ∨ lookup_type etys0 a = none := by
                                      intro a ha
                                      simp only [freeTpsBound, List.all_eq_true, Bool.or_eq_true,
                                        Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hfb0
                                      rcases hfb0 a ha with ha1 | ha2
                                      · exact .inl ha1
                                      · exact .inr (hTB0.2.2.2 a ha2)
                                    have hF0_res_fo := firstOrderTy_resolve_bind_types hO hG.foSorts stps args0 etys0
                                      hargs_fo hlen_args.symm F0 hF0_fo hF0_free
                                    have hw := valRel_encGenVal_of_has_type hO hTW0 hG m
                                      (sizeOf (bind_types stps args0 etys0) + 1) (sizeOf F0 + 1)
                                      (hws w List.mem_cons_self) (Nat.lt_succ_self _) (Nat.lt_succ_self _)
                                      (fun _ ha => ha) (fun _ ha => ha) hTM_bind hcond.2 hF0_res_fo hpr.1
                                    rw [erase_resolve_bind_types_sub hO stps args0 etys0 hstps_nd hlen_args.symm F0 hF0_free] at hw
                                    obtain ⟨hl_rest, h_rest⟩ := ih rest1 ws' ((fn0, erase F0) :: env_p) env_out
                                      (.Binding fn0 w :: bs') hcmp'
                                      (fun g G hg => hps_fo g G (List.mem_cons_of_mem _ hg))
                                      (fun u hu => hws u (List.mem_cons_of_mem _ hu)) hpr.2
                                    refine ⟨by simp [hl_rest], fun i h0 hf => ?_⟩
                                    cases i with
                                    | zero => exact hw
                                    | succ j => exact h_rest j (by simp at h0; omega) (by simp at hf; omega)
                                · cases hcmp'
                      obtain ⟨hvs_len, hvs_rel⟩ := hFields _ fs0_ctor fs1_ctor vs0 [] envOut []
                        (by simpa [hG.hctx] using hcmp_fs) hFoF hmem_sz (by have hp1 := hpht.1; rw [hP0, ← hcs0_eq, ← hss0_eq]; exact hp1)
                      rw [ValRel.eq_def]
                      simp only [erase, encGenVal, encGenValList_eq_map]
                      refine ⟨trivial, trivial, trivial, stps, inv0, eq0, fs0_ctor, hls, hlc, ?_, hvs_len, ?_, ?_⟩
                      · rw [erase_all_length, resolve_all_length hO]; exact hlen_args.symm
                      · simp [hvs_len]
                      · intro i h0 h1 hf
                        simpa using hvs_rel i h0 hf
                | _ => simp [Oracle.rhsWith] at hr
        | _ => simp [checkMatchTy] at hcm
termination_by m k tsz _ _ _ _ _ _ _ _ _ _ _ _ _ => (m, k, tsz)

private lemma ofTy_encodeEntries_resolved {cs : List Constructor} {ss : List ADTSort}
    {N : Inox.Bags.Names} {inv eq : Id}
    (hnode : lookup_ctor cs N.node = .Ok (.Constructor N.node N.bag
      [.Param N.op .IntegerType, .Param N.left (.ADTType N.bag [.TypeParameter N.T]),
        .Param N.right (.ADTType N.bag [.TypeParameter N.T])]))
    (helem : lookup_ctor cs N.elem = .Ok (.Constructor N.elem N.bag
      [.Param N.key (.TypeParameter N.T), .Param N.value .IntegerType]))
    (hleaf : lookup_ctor cs N.leaf = .Ok (.Constructor N.leaf N.bag []))
    (hsort : lookup_sort ss N.bag = .Ok (.Sort N.bag [N.T] (some inv) (some eq)))
    {T1 τ0 : Ty} (her : erase T1 = τ0) :
    ∀ {xs : List BagEntry},
      (∀ k m, BagEntry.BagEntry k m ∈ xs → Inox.Simplified.OfTy cs ss T1 k) →
      Inox.Simplified.OfTy cs ss (.ADTType N.bag [T1]) (Inox.Bags.encodeEntries N τ0 xs)
  | [], _ =>
    .adt hleaf hsort rfl (by simp [Inox.Simplified.substParams]; exact .nil)
      (by simp only [erase_all, her])
  | .BagEntry x n :: rest, hxs => by
    have hr := ofTy_encodeEntries_resolved hnode helem hleaf hsort her fun k m hm =>
      hxs k m (List.mem_cons_of_mem _ hm)
    refine .adt hnode hsort rfl ?_ (by simp only [erase_all, her])
    simp only [Inox.Simplified.substParams, Inox.Simplified.substTy, Inox.Simplified.substTys,
      List.zip, List.zipWith, List.lookup, beq_self_eq_true, Option.getD_some]
    refine .cons (.int 0) (.cons ?_ (.cons hr .nil))
    refine .adt helem hsort rfl ?_ (by simp only [erase_all, her])
    simp only [Inox.Simplified.substParams, Inox.Simplified.substTy, List.zip, List.zipWith,
      List.lookup, beq_self_eq_true, Option.getD_some]
    exact .cons (hxs x n List.mem_cons_self) (.cons (.int n) .nil)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma ofTy_encGenVal_of_has_type {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hTW0 : O.TypingWF R0.program) (hG : CheckedGen N inv bi eq b1 b2 R0 Re) :
    ∀ (m k tsz : Nat) {tparamsOpt : Option (List Id)} {rk rfo ctx_k ctx_fo : List Id}
      {etys0 etys1 : List TypeBinding} {bs0 : List Binding}
      {n : Nat} {env : List (Id × Ty)} {T0 T1 : Ty} {v0 : Value},
      sizeOf v0 < m →
      sizeOf etys0 < k →
      sizeOf T0 < tsz →
      (∀ a ∈ ctx_k, a ∈ rk) →
      (∀ a ∈ ctx_fo, a ∈ rfo) →
      TenvMatchRel O hG tparamsOpt rk rfo etys0 etys1 →
      checkMatchTy { hG.ctx with reqK := ctx_k, reqFo := ctx_fo } tparamsOpt n env T0 T1 = true →
      firstOrderTy hG.foSorts (O.resolve etys0 T0) = true →
      O.has_type R0.program (.Env etys0 bs0) v0 T0 = true →
      Inox.Simplified.OfTy Re.ctors Re.sorts (O.resolve etys1 T1) (encGenVal N v0)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, _, _, _, _, _, _, _, _ => by omega
  | _, 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hk, _, _, _, _, _, _, _ => by omega
  | _, _, 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ht, _, _, _, _, _, _ => by omega
  | m + 1, k + 1, tsz + 1, tparamsOpt, rk, rfo, ctx_k, ctx_fo, etys0, etys1, bs0, n, env, T0, T1, v0,
      hm, hk, ht, hsubK, hsubF, hTM, hcm, hfo, hht => by
    cases n with
    | zero => rw [checkMatchTy_zero] at hcm; cases hcm
    | succ n' =>
      cases T0 with
      | IntegerType =>
        cases T1 <;> try simp [checkMatchTy] at hcm
        rw [hO.resolve]
        have hr := has_type_rhs_of_typingWF hTW0 hht
        cases v0 <;> simp [Oracle.rhsWith, Semantics.prim_has_type] at hr
        exact .int _
      | BooleanType =>
        cases T1 <;> try simp [checkMatchTy] at hcm
        rw [hO.resolve]
        have hr := has_type_rhs_of_typingWF hTW0 hht
        cases v0 <;> simp [Oracle.rhsWith, Semantics.prim_has_type] at hr
        exact .bool _
      | UnitType =>
        cases T1 <;> try simp [checkMatchTy] at hcm
        rw [hO.resolve]
        have hr := has_type_rhs_of_typingWF hTW0 hht
        cases v0 <;> simp [Oracle.rhsWith, Semantics.prim_has_type] at hr
        exact .unit
      | CharType =>
        cases T1 <;> try simp [checkMatchTy] at hcm
        rw [hO.resolve]
        have hr := has_type_rhs_of_typingWF hTW0 hht
        cases v0 <;> simp [Oracle.rhsWith, Semantics.prim_has_type] at hr
        exact .char hr
      | RealType =>
        cases T1 <;> try simp [checkMatchTy] at hcm
        rw [hO.resolve]
        have hr := has_type_rhs_of_typingWF hTW0 hht
        cases v0 <;> simp [Oracle.rhsWith, Semantics.prim_has_type] at hr
        exact real_ofTy hr.1 hr.2
      | StringType =>
        cases T1 <;> try simp [checkMatchTy] at hcm
        rw [hO.resolve]
        have hr := has_type_rhs_of_typingWF hTW0 hht
        cases v0 <;> simp [Oracle.rhsWith, Semantics.prim_has_type] at hr
        exact .str (valid_chars_iff.1 hr)
      | BVType s0 w0 =>
        cases T1 with
        | BVType s1 w1 =>
          simp only [checkMatchTy, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcm
          rcases hcm with ⟨⟨rfl, rfl⟩, hw0⟩
          rw [hO.resolve]
          have hr := has_type_rhs_of_typingWF hTW0 hht
          cases v0 <;> simp [Oracle.rhsWith, Semantics.prim_has_type] at hr
          rcases hr with ⟨⟨rfl, rfl⟩, hx⟩
          exact .bv ⟨hw0, hx.1, (Inox.Bridge.pow2_eq (Int.le_of_lt hw0)) ▸ hx.2⟩
        | _ => simp [checkMatchTy] at hcm
      | FPType e0 s0 =>
        cases T1 with
        | FPType e1 s1 =>
          simp only [checkMatchTy, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcm
          rcases hcm with ⟨⟨rfl, rfl⟩, ⟨he1, hs2⟩⟩
          rw [hO.resolve]
          have hr := has_type_rhs_of_typingWF hTW0 hht
          cases v0 <;> simp [Oracle.rhsWith, Semantics.prim_has_type] at hr
          rcases hr with ⟨⟨rfl, rfl⟩, ⟨h0, hlt⟩, _⟩
          exact .fp ⟨h0, (Inox.Bridge.pow2_eq (by omega : 0 ≤ e0 + s0)) ▸ hlt⟩
        | _ => simp [checkMatchTy] at hcm
      | RoundingModeType =>
        cases T1 <;> try simp [checkMatchTy] at hcm
        rw [hO.resolve]
        have hr := has_type_rhs_of_typingWF hTW0 hht
        cases v0 <;> simp [Oracle.rhsWith, Semantics.prim_has_type] at hr
        exact .rm _
      | PropType =>
        rw [hO.resolve] at hfo; simp [firstOrderTy, noFnSyntaxTy] at hfo
      | FunctionType _ _ =>
        rw [hO.resolve] at hfo; simp [firstOrderTy, noFnSyntaxTy] at hfo
      | «PiType» _ _ =>
        rw [hO.resolve] at hfo; simp [firstOrderTy, noFnSyntaxTy] at hfo
      | «SigmaType» _ _ =>
        rw [hO.resolve] at hfo; simp [firstOrderTy, noFnSyntaxTy] at hfo
      | RefinementType x0 b0 p0 =>
        obtain ⟨x1, b1, p1, heq, _, hsub, _⟩ := checkMatchTy_Refinement_inv hcm
        subst heq
        rw [hO.resolve] at hfo ⊢; simp only [firstOrderTy, noFnSyntaxTy] at hfo ⊢
        have hr := has_type_rhs_of_typingWF hTW0 hht
        simp only [Oracle.rhsWith, Bool.and_eq_true] at hr
        have hbt : sizeOf b0 < tsz := by simp only [Ty.RefinementType.sizeOf_spec] at ht; omega
        exact .refine (ofTy_encGenVal_of_has_type hO hTW0 hG (m + 1) (k + 1) tsz hm hk hbt hsubK hsubF hTM hsub hfo hr.1)
      | TypeParameter a =>
        cases T1 with
        | TypeParameter a1 =>
          simp only [checkMatchTy, Bool.and_eq_true, beq_iff_eq] at hcm
          rcases hcm with ⟨rfl, _⟩
          rw [hO.resolve] at hfo
          rw [hO.resolve]
          have hr := has_type_rhs_of_typingWF hTW0 hht
          simp only [Oracle.rhsWith, env_types] at hr
          obtain ⟨hnone, hsome⟩ := tenvMatchRel_lookup hTM a
          cases hl0 : lookup_type etys0 a with
          | none =>
            have hl1 : lookup_type etys1 a = none := hnone.1 hl0
            simp only [hl0] at hr
            simp only [hl1]
            cases v0 <;> simp at hr
            exact .tparam a _
          | some tb0 =>
            rcases tb0 with ⟨x0, u0, uenv0⟩
            simp only [hl0] at hr hfo
            cases hl1 : lookup_type etys1 a with
            | none => rw [hnone.2 hl1] at hl0; cases hl0
            | some tb1 =>
              rcases tb1 with ⟨x1, u1, uenv1⟩
              simp only [hl1]
              obtain ⟨_, _, _, tp', rk', rfo', ck', cfo', n_u, hsubK', hsubF', hTM', hchk', _, _⟩ :=
                hsome x0 u0 uenv0 x1 u1 uenv1 hl0 hl1
              have hk_u : sizeOf uenv0 < k := by
                have h1 := lookup_type_sizeOf_lt etys0 a x0 u0 uenv0 hl0; omega
              exact ofTy_encGenVal_of_has_type hO hTW0 hG (m + 1) k (sizeOf u0 + 1) hm hk_u (Nat.lt_succ_self _)
                hsubK' hsubF' hTM' hchk' hfo hr
        | _ => simp [checkMatchTy] at hcm
      | TupleType ts0 =>
        cases T1 with
        | TupleType ts1 =>
          simp only [checkMatchTy] at hcm
          rw [hO.resolve] at hfo
          rw [hO.resolve]; simp only [firstOrderTy, noFnSyntaxTy] at hfo
          have hr := has_type_rhs_of_typingWF hTW0 hht
          cases v0 with
          | TupleV vs0 =>
            simp only [Oracle.rhsWith] at hr
            have haux : ∀ (ts' ts1' : List Ty) (vs' : List Value),
                checkMatchTys { hG.ctx with reqK := ctx_k, reqFo := ctx_fo } tparamsOpt n' env ts' ts1' = true →
                noFnSyntaxTys hG.foSorts (O.resolve_all etys0 ts') = true →
                (∀ w ∈ vs', sizeOf w < m) →
                O.have_types R0.program (.Env etys0 bs0) vs' ts' = true →
                Inox.Simplified.OfTys Re.ctors Re.sorts
                  ((O.resolve_all etys1 ts1').map (Param.Param "")) (encGenValList N vs') := by
              intro ts'
              induction ts' with
              | nil =>
                intro ts1' vs' hcm' _ _ hht'
                cases ts1' <;> try simp [checkMatchTys] at hcm'
                have hrr := have_types_rhs_of_typingWF hTW0 hht'
                cases vs' <;> try simp [Oracle.rhsWith] at hrr
                rw [hO.resolve_all]; exact .nil
              | cons t rest ih =>
                intro ts1' vs' hcm' hfo' hsz' hht'
                cases ts1' with
                | nil => simp [checkMatchTys] at hcm'
                | cons t1 rest1 =>
                  simp only [checkMatchTys, Bool.and_eq_true] at hcm'
                  have hrr := have_types_rhs_of_typingWF hTW0 hht'
                  cases vs' with
                  | nil => simp [Oracle.rhsWith] at hrr
                  | cons w ws =>
                    simp only [Oracle.rhsWith, Bool.and_eq_true] at hrr
                    rw [hO.resolve_all] at hfo'
                    simp only [noFnSyntaxTys, Bool.and_eq_true] at hfo'
                    rw [hO.resolve_all]; simp only [List.map_cons, encGenValList]
                    have hw := ofTy_encGenVal_of_has_type hO hTW0 hG m (k + 1) (sizeOf t + 1)
                      (hsz' w List.mem_cons_self) hk (Nat.lt_succ_self _) hsubK hsubF hTM hcm'.1 hfo'.1 hrr.1
                    exact .cons hw (ih rest1 ws hcm'.2 hfo'.2 (fun u hu => hsz' u (List.mem_cons_of_mem _ hu)) hrr.2)
            have hmem_sz : ∀ w ∈ vs0, sizeOf w < m := by
              intro w hw
              have h1 := List.sizeOf_lt_of_mem hw
              have : sizeOf vs0 < sizeOf (Value.TupleV vs0) := by simp only [Value.TupleV.sizeOf_spec]; omega
              omega
            exact .tuple (haux ts0 ts1 vs0 hcm hfo hmem_sz hr)
          | _ => simp [Oracle.rhsWith] at hr
        | _ => simp [checkMatchTy] at hcm
      | SetType u0 =>
        cases T1 with
        | SetType u1 =>
          simp only [checkMatchTy] at hcm
          rw [hO.resolve] at hfo; rw [hO.resolve]
          simp only [firstOrderTy, noFnSyntaxTy] at hfo
          have hr := has_type_rhs_of_typingWF hTW0 hht
          cases v0 with
          | SetV b0 xs0 =>
            simp only [Oracle.rhsWith, Bool.and_eq_true] at hr
            have haux : ∀ xs' : List Value,
                (∀ w ∈ xs', sizeOf w < m) →
                O.all_have_type R0.program (.Env etys0 bs0) xs' u0 = true →
                ∀ x ∈ encGenValList N xs', Inox.Simplified.OfTy Re.ctors Re.sorts (O.resolve etys1 u1) x := by
              intro xs'
              induction xs' with
              | nil => intro _ _ x hx; cases hx
              | cons w ws ih =>
                intro hsz' ha' x hx
                have har := all_have_type_rhs_of_typingWF hTW0 ha'
                simp only [Oracle.rhsWith, Bool.and_eq_true] at har
                simp only [encGenValList, List.mem_cons] at hx
                rcases hx with rfl | hx'
                · exact ofTy_encGenVal_of_has_type hO hTW0 hG m (k + 1) (sizeOf u0 + 1)
                    (hsz' w List.mem_cons_self) hk (Nat.lt_succ_self _) hsubK hsubF hTM hcm hfo har.1
                · exact ih (fun u hu => hsz' u (List.mem_cons_of_mem _ hu)) har.2 x hx'
            have hmem_sz : ∀ w ∈ xs0, sizeOf w < m := by
              intro w hw
              have h1 := List.sizeOf_lt_of_mem hw
              have : sizeOf xs0 < sizeOf (Value.SetV b0 xs0) := by simp only [Value.SetV.sizeOf_spec]; omega
              omega
            exact .set (haux xs0 hmem_sz hr.2.1)
          | _ => simp [Oracle.rhsWith] at hr
        | _ => simp [checkMatchTy] at hcm
      | MapType k0 v0_ty =>
        cases T1 with
        | MapType k1 v1_ty =>
          simp only [checkMatchTy, Bool.and_eq_true] at hcm
          rw [hO.resolve] at hfo; rw [hO.resolve]
          simp only [firstOrderTy, noFnSyntaxTy, Bool.and_eq_true] at hfo
          have hr := has_type_rhs_of_typingWF hTW0 hht
          cases v0 with
          | MapV kt0 vt0 es0 d0 =>
            simp only [Oracle.rhsWith, Bool.and_eq_true] at hr
            obtain ⟨_, hd, hmht, _⟩ := hr
            have hd_sz : sizeOf d0 < m := by simp only [Value.MapV.sizeOf_spec] at hm; omega
            have hd_of := ofTy_encGenVal_of_has_type hO hTW0 hG m (k + 1) (sizeOf v0_ty + 1)
              hd_sz hk (Nat.lt_succ_self _) hsubK hsubF hTM hcm.2 hfo.2 hd
            have haux : ∀ es' : List MapEntry,
                (∀ e ∈ es', sizeOf (mapEntryK e) < m ∧ sizeOf (mapEntryV e) < m) →
                O.map_has_type R0.program (.Env etys0 bs0) es' k0 v0_ty = true →
                ∀ mk mv, MapEntry.MapEntry mk mv ∈ encGenMap N es' →
                  Inox.Simplified.OfTy Re.ctors Re.sorts (O.resolve etys1 k1) mk ∧
                  Inox.Simplified.OfTy Re.ctors Re.sorts (O.resolve etys1 v1_ty) mv := by
              intro es'
              induction es' with
              | nil => intro _ _ _ _ hmem; cases hmem
              | cons e rest ih =>
                rcases e with ⟨ek, ev⟩
                intro hsz' hmt' mk mv hmem
                have hmr := map_has_type_rhs_of_typingWF hTW0 hmt'
                simp only [Oracle.rhsWith, Bool.and_eq_true] at hmr
                have hsz_e := hsz' (.MapEntry ek ev) List.mem_cons_self
                simp only [encGenMap, List.mem_cons, MapEntry.MapEntry.injEq] at hmem
                rcases hmem with ⟨rfl, rfl⟩ | hmem'
                · exact ⟨ofTy_encGenVal_of_has_type hO hTW0 hG m (k + 1) (sizeOf k0 + 1)
                      hsz_e.1 hk (Nat.lt_succ_self _) hsubK hsubF hTM hcm.1 hfo.1 hmr.1.1,
                    ofTy_encGenVal_of_has_type hO hTW0 hG m (k + 1) (sizeOf v0_ty + 1)
                      hsz_e.2 hk (Nat.lt_succ_self _) hsubK hsubF hTM hcm.2 hfo.2 hmr.1.2⟩
                · exact ih (fun u hu => hsz' u (List.mem_cons_of_mem _ hu)) hmr.2 mk mv hmem'
            have hmem_sz : ∀ e ∈ es0, sizeOf (mapEntryK e) < m ∧ sizeOf (mapEntryV e) < m := by
              intro e he
              have h1 := List.sizeOf_lt_of_mem he
              have hMap : sizeOf es0 < sizeOf (Value.MapV kt0 vt0 es0 d0) := by
                simp only [Value.MapV.sizeOf_spec]; omega
              exact ⟨Nat.lt_trans (mapEntryK_lt e) (by omega), Nat.lt_trans (mapEntryV_lt e) (by omega)⟩
            have hkv := haux es0 hmem_sz hmht
            exact .map (fun mk mv h => (hkv mk mv h).1) (fun mk mv h => (hkv mk mv h).2) hd_of
          | _ => simp [Oracle.rhsWith] at hr
        | _ => simp [checkMatchTy] at hcm
      | BagType u0 =>
        cases T1 with
        | ADTType b ts1 =>
          rcases ts1 with _ | ⟨u1, _ | _⟩
          · simp [checkMatchTy] at hcm
          · simp only [checkMatchTy, Bool.and_eq_true, beq_iff_eq] at hcm
            rcases hcm with ⟨⟨⟨rfl, hnb_u0⟩, hta⟩, hcm_u⟩
            have hctxN : hG.ctx.N = N := congrArg MatchCtx.N hG.hctx
            rw [hctxN]
            have hta' : tpsAllowed tparamsOpt rk hG.allBound u0 = true := by
              revert hta; cases tparamsOpt with
              | none => intro _; rfl
              | some tps =>
                simp only [tpsAllowed, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
                intro h a ha; rcases h a ha with (ha1 | ha2) | ha3
                · exact .inl (.inl (decide_eq_true (hsubK a (by simpa [hG.hctx] using ha1))))
                · exact .inl (.inr (by simpa [hG.hctx] using ha2))
                · exact .inr (by simpa [hG.hctx] using ha3)
            have hfb0 : freeTpsBound tparamsOpt hG.allBound u0 = true := by
              have hfb := freeTpsBound_of_checkMatchTy n' [] u0 u1 hcm_u
              simpa [hG.hctx] using hfb
            have hTB := tenvMatchRel_to_tenvBound hO hTM
            have hE := tenvMatchRel_to_eraseTenvRel hO hTM
            have hNB : noBagKeyTy (lookupSortKey hG.keySorts) (erase (O.resolve etys0 u0)) = true :=
              noBagKeyTy_resolve hO hG hTB u0 (by simpa [hG.hctx] using hnb_u0) hta' hfb0
            have her_u1 : erase (O.resolve etys1 u1) = erase (O.resolve etys0 u0) := by
              have h1 := erase_resolve_encTy_req_of_checkMatchTy hO hG hE hcm_u
              rw [h1, noBagKeyTy_encTy N (lookupSortKey hG.keySorts) _ hNB]
            rw [hO.resolve] at hfo; simp only [firstOrderTy, noFnSyntaxTy] at hfo
            rw [hO.resolve]; dsimp only
            rw [hO.resolve_all]; dsimp only
            rw [hO.resolve_all]
            have hr := has_type_rhs_of_typingWF hTW0 hht
            cases v0 with
            | BagV t0 xs0 =>
              simp only [encGenVal]
              simp only [Oracle.rhsWith, env_types, Bool.and_eq_true] at hr
              obtain ⟨her_dec, hbag, _⟩ := hr
              have her_t0 : erase t0 = erase (O.resolve etys0 u0) := decide_eq_true_of_inst her_dec
              have hmem_of : ∀ k cnt, BagEntry.BagEntry k cnt ∈ xs0 →
                  Inox.Simplified.OfTy Re.ctors Re.sorts (O.resolve etys1 u1) k := by
                intro key cnt hmem
                have hsz_k : sizeOf key < m := by
                  have h1 := List.sizeOf_lt_of_mem hmem
                  have h2 : sizeOf key < sizeOf (BagEntry.BagEntry key cnt) := by
                    simp only [BagEntry.BagEntry.sizeOf_spec]; omega
                  have h3 : sizeOf xs0 < sizeOf (Value.BagV t0 xs0) := by
                    simp only [Value.BagV.sizeOf_spec]; omega
                  omega
                have hbag_mem : ∀ xs' : List BagEntry,
                    O.bag_has_type R0.program (.Env etys0 bs0) xs' u0 = true →
                    ∀ key' cnt', BagEntry.BagEntry key' cnt' ∈ xs' →
                      O.has_type R0.program (.Env etys0 bs0) key' u0 = true := by
                  intro xs'
                  induction xs' with
                  | nil => intro _ _ _ h; cases h
                  | cons e rest ih =>
                    rcases e with ⟨ek, ec⟩
                    intro hb' key' cnt' hmem'
                    have hbr := bag_has_type_rhs_of_typingWF hTW0 hb'
                    simp only [Oracle.rhsWith, Bool.and_eq_true] at hbr
                    rcases List.mem_cons.1 hmem' with hEq | hrest
                    · cases hEq; exact hbr.1.2
                    · exact ih hbr.2 key' cnt' hrest
                have hht_k := hbag_mem xs0 hbag key cnt hmem
                have hof_k := ofTy_encGenVal_of_has_type hO hTW0 hG m (k + 1) (sizeOf u0 + 1)
                  hsz_k hk (Nat.lt_succ_self _) hsubK hsubF hTM hcm_u hfo hht_k
                have hkv_k := keyVal_of_has_type_R0 hO hTW0 hG m (sizeOf etys0 + sizeOf u0 + 1)
                  etys0 bs0 u0 key hsz_k (Nat.lt_succ_self _) hNB hht_k
                have henc_k : encGenVal N key = key :=
                  encGenVal_noBagKey hO hG m (erase (O.resolve etys0 u0)) key hsz_k hNB hkv_k
                rwa [henc_k] at hof_k
              have hBags := bags_hasBags hG
              have hSort := bags_hasSort hG
              cases hP1 : Re.program with
              | Program fs1 cs1 ss1 ints1 eq1 ft1 =>
                have hcs1 : Re.ctors = cs1 := by
                  have := congrArg ctorsOf hP1; simpa [InputRead.program, ctorsOf] using this
                have hss1 : Re.sorts = ss1 := by
                  have := congrArg sortsOf hP1; simpa [InputRead.program, sortsOf] using this
                rw [hP1] at hBags hSort
                simp only [Inox.Bags.HasBags, Inox.Bags.HasSort] at hBags hSort
                rw [← hcs1] at hBags hSort
                rw [← hss1] at hSort
                exact ofTy_encodeEntries_resolved hBags.2.1 hBags.2.2 hSort.2.2 hSort.2.1
                  (by rw [her_t0, ← her_u1]) hmem_of
            | _ => simp [Oracle.rhsWith] at hr
          · simp [checkMatchTy] at hcm
        | _ => simp [checkMatchTy] at hcm
      | ADTType s0 args0 =>
        cases T1 with
        | ADTType s1 args1 =>
          simp only [checkMatchTy, Bool.and_eq_true, beq_iff_eq] at hcm
          rcases hcm with ⟨⟨rfl, _⟩, hm_rest⟩
          rw [hG.hctx] at hm_rest
          dsimp only at hm_rest
          cases hls : lookup_sort R0.sorts s0 with
          | Stuck => simp [hls] at hm_rest
          | OutOfFuel => simp [hls] at hm_rest
          | Ok sd =>
            rcases sd with ⟨sd_id, stps, inv0, eq0⟩
            cases hskf : List.lookup s0 hG.skf with
            | none => simp [hls, hskf] at hm_rest
            | some skFl =>
              cases hsff : List.lookup s0 hG.sff with
              | none => simp [hls, hskf, hsff] at hm_rest
              | some sfFl =>
                simp only [hls, hskf, hsff, Bool.and_eq_true, beq_iff_eq] at hm_rest
                obtain ⟨⟨⟨⟨hlen_args, hargs⟩, hflag⟩, hreqK⟩, hreqF⟩ := hm_rest
                have hsd_eq := lookup_sort_id hls
                subst sd_id
                have hs0_mem : ADTSort.Sort s0 stps inv0 eq0 ∈ R0.sorts := sort_mem_of_lookup hls
                obtain ⟨hstps_nd, _, hls1⟩ := hG.hsorts s0 stps inv0 eq0 hs0_mem
                rw [hO.resolve] at hfo
                simp only [firstOrderTy, noFnSyntaxTy, Bool.and_eq_true] at hfo
                obtain ⟨hs0_fo, hargs_fo⟩ := hfo
                rw [hO.resolve]
                have hr := has_type_rhs_of_typingWF hTW0 hht
                cases v0 with
                | ADTV c0 vtps0 vs0 =>
                  simp only [Oracle.rhsWith] at hr
                  cases hP0 : R0.program with
                  | Program fs0 cs0 ss0 ints0 eq0p ft0 =>
                    simp only [hP0, env_types] at hr
                    have hcs0_eq : R0.ctors = cs0 := by
                      have := congrArg ctorsOf hP0; simpa [InputRead.program, ctorsOf] using this
                    have hss0_eq : R0.sorts = ss0 := by
                      have := congrArg sortsOf hP0; simpa [InputRead.program, sortsOf] using this
                    rw [← hcs0_eq, ← hss0_eq] at hr
                    rw [hls] at hr
                    cases hlc : lookup_ctor R0.ctors c0 with
                    | Stuck => simp [hlc] at hr
                    | OutOfFuel => simp [hlc] at hr
                    | Ok cd0 =>
                      rcases cd0 with ⟨c0', s0', fs0_ctor⟩
                      simp only [hlc, Bool.and_eq_true] at hr
                      obtain ⟨⟨hs0_dec, hvtps_dec⟩, hpht⟩ := hr
                      have hs0_eq_s : s0 = s0' := decide_eq_true_of_inst hs0_dec
                      subst s0'
                      have hvtps0 : vtps0 = erase_all (O.resolve_all etys0 args0) := decide_eq_true_of_inst hvtps_dec
                      subst vtps0
                      have hc0_eq := lookup_ctor_id hlc
                      subst c0'
                      have hc0_mem := ctor_mem_of_lookup hlc
                      obtain ⟨_, stps', inv0', eq0', fs1_ctor, skFl', sfFl', envOut,
                        hls', hlc1, hskf', hsff', hsk_len, hsf_len, hcmp_fs, _, hspec_fs⟩ :=
                        hG.hctors c0 s0 fs0_ctor hc0_mem
                      rw [hls] at hls'; cases hls'
                      rw [hskf] at hskf'; cases hskf'
                      rw [hsff] at hsff'; cases hsff'
                      have hargs_len_eq : args0.length = args1.length := by
                        have haux : ∀ (ctx' : MatchCtx) (l0 l1 : List Ty),
                            checkMatchTys ctx' tparamsOpt n' [] l0 l1 = true → l0.length = l1.length := by
                          intro ctx' l0
                          induction l0 with
                          | nil => intro l1 hc; cases l1 <;> [rfl; simp [checkMatchTys] at hc]
                          | cons a as ih =>
                            intro l1 hc; cases l1 with
                            | nil => simp [checkMatchTys] at hc
                            | cons b bs =>
                              simp only [checkMatchTys, Bool.and_eq_true] at hc
                              simp [ih bs hc.2]
                        exact haux _ args0 args1 hargs
                      have hBall : ∀ a ∈ stps, a ∈ hG.allBound := by
                        intro a ha
                        rw [hG.hallBound]
                        exact List.mem_append_right _ (List.mem_flatMap.2 ⟨.Sort s0 stps inv0 eq0, hs0_mem, ha⟩)
                      have hreqK_rk : flaggedReqOk tparamsOpt rk hG.allBound skFl args0 = true := by
                        revert hreqK
                        simp only [flaggedReqOk, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
                        intro h p hp_zip
                        rcases h p hp_zip with hfl | hta
                        · exact .inl hfl
                        · right; revert hta; cases tparamsOpt with
                          | none => intro _; rfl
                          | some tps =>
                            simp only [tpsAllowed, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
                            intro ht x hx; rcases ht x hx with (hx1 | hx2) | hx3
                            · exact .inl (.inl (decide_eq_true (hsubK x (decide_eq_true_of_inst hx1))))
                            · exact .inl (.inr hx2)
                            · exact .inr hx3
                      have hreqF_rfo : flaggedReqOk tparamsOpt rfo hG.allBound sfFl args0 = true := by
                        revert hreqF
                        simp only [flaggedReqOk, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
                        intro h p hp_zip
                        rcases h p hp_zip with hfl | hta
                        · exact .inl hfl
                        · right; revert hta; cases tparamsOpt with
                          | none => intro _; rfl
                          | some tps =>
                            simp only [tpsAllowed, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
                            intro ht x hx; rcases ht x hx with (hx1 | hx2) | hx3
                            · exact .inl (.inl (decide_eq_true (hsubF x (decide_eq_true_of_inst hx1))))
                            · exact .inl (.inr hx2)
                            · exact .inr hx3
                      have hargs_zip : ∀ p ∈ args0.zip args1,
                          checkMatchTy { hG.ctx with reqK := ctx_k, reqFo := ctx_fo } tparamsOpt n' [] p.1 p.2 = true := by
                        have haux : ∀ (ctx' : MatchCtx) (l0 l1 : List Ty),
                            checkMatchTys ctx' tparamsOpt n' [] l0 l1 = true →
                            ∀ p ∈ l0.zip l1, checkMatchTy ctx' tparamsOpt n' [] p.1 p.2 = true := by
                          intro ctx' l0
                          induction l0 with
                          | nil => intro l1 _ p hp; cases hp
                          | cons a as ih =>
                            intro l1 hc p hp; cases l1 with
                            | nil => cases hp
                            | cons b bs =>
                              simp only [checkMatchTys, Bool.and_eq_true] at hc
                              rcases List.mem_cons.1 hp with hEq | hrest
                              · cases hEq; exact hc.1
                              · exact ih bs hc.2 p hrest
                        exact haux _ args0 args1 (by simpa [hG.hctx] using hargs)
                      have hTM_bind : TenvMatchRel O hG (some stps) (flaggedList skFl stps) (flaggedList sfFl stps)
                          (bind_types stps args0 etys0) (bind_types stps args1 etys1) :=
                        .bind stps skFl sfFl args0 args1 n' ctx_k ctx_fo hsubK hsubF hTM hstps_nd hBall
                          hlen_args (by rw [← hargs_len_eq, hlen_args]) hsk_len hsf_len hargs_zip
                          (by simpa [hG.hctx] using hflag) hreqK_rk hreqF_rfo
                      have hTB0 := tenvMatchRel_to_tenvBound hO hTM
                      have h_etys1_out : ∀ a, a ∉ hG.allBound → lookup_type etys1 a = none := by
                        intro a ha
                        exact (tenvMatchRel_lookup hTM a).1.1 (hTB0.2.2.2 a ha)
                      have hmem_sz : ∀ w ∈ vs0, sizeOf w < m := by
                        intro w hw
                        have h1 := List.sizeOf_lt_of_mem hw
                        have : sizeOf vs0 < sizeOf (Value.ADTV c0 (erase_all (O.resolve_all etys0 args0)) vs0) := by
                          simp only [Value.ADTV.sizeOf_spec]; omega
                        omega
                      have hFoF : ∀ fn F0, .Param fn F0 ∈ fs0_ctor → firstOrderTy hG.foSorts F0 = true :=
                        (hG.hFoOk s0 (decide_eq_true_of_inst hs0_fo)).2 c0 s0 fs0_ctor hc0_mem rfl
                      have hFields : ∀ (m_cmp : Nat) (ps0 ps1 : List Param) (ws : List Value)
                          (env_p env_out : List (Id × Ty)) (bs' : List Binding),
                          checkMatchParams { hG.ctx with reqK := flaggedList skFl stps, reqFo := flaggedList sfFl stps }
                            (some stps) m_cmp env_p ps0 ps1 = some env_out →
                          (∀ fn F0, .Param fn F0 ∈ ps0 → firstOrderTy hG.foSorts F0 = true) →
                          (∀ fn F0, .Param fn F0 ∈ ps0 →
                            stps = [] ∨ substSafeTy true F0 = true ∨ ∀ a ∈ freeTpsTy F0, a ∉ stps) →
                          (∀ w ∈ ws, sizeOf w < m) →
                          O.params_have_types R0.program (.Env (bind_types stps args0 etys0) bs') ws ps0 = true →
                          Inox.Simplified.OfTys Re.ctors Re.sorts
                            (Inox.Simplified.substParams (stps.zip (O.resolve_all etys1 args1)) ps1)
                            (encGenValList N ws) := by
                        intro m_cmp ps0
                        induction ps0 with
                        | nil =>
                          intro ps1 ws env_p env_out bs' hcmp' _ _ _ hpt
                          cases ps1 <;> try simp [checkMatchParams] at hcmp'
                          have hpr := params_have_types_rhs_of_typingWF hTW0 hpt
                          cases ws <;> try simp [Oracle.rhsWith] at hpr
                          simp [Inox.Simplified.substParams, encGenValList]; exact .nil
                        | cons p0 rest0 ih =>
                          cases p0 with
                          | Param fn0 F0 =>
                            intro ps1 ws env_p env_out bs' hcmp' hps_fo hps_sp hws hpt
                            cases ps1 with
                            | nil => simp [checkMatchParams] at hcmp'
                            | cons p1 rest1 =>
                              cases p1 with
                              | Param fn1 F1 =>
                                simp only [checkMatchParams] at hcmp'
                                split at hcmp'
                                · rename_i hcond
                                  simp only [Bool.and_eq_true] at hcond
                                  have hpr := params_have_types_rhs_of_typingWF hTW0 hpt
                                  cases ws with
                                  | nil => simp [Oracle.rhsWith] at hpr
                                  | cons w ws' =>
                                    simp only [Oracle.rhsWith, env_bind, Bool.and_eq_true] at hpr
                                    have hF0_fo := hps_fo fn0 F0 List.mem_cons_self
                                    have hF0_sp := hps_sp fn0 F0 List.mem_cons_self
                                    have hfb0 : freeTpsBound (some stps) hG.allBound F0 = true := by
                                      have := freeTpsBound_of_checkMatchTy _ env_p F0 F1 hcond.2
                                      simpa [hG.hctx] using this
                                    have hF0_free : ∀ a ∈ freeTpsTy F0, a ∈ stps ∨ lookup_type etys0 a = none := by
                                      intro a ha
                                      simp only [freeTpsBound, List.all_eq_true, Bool.or_eq_true,
                                        Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hfb0
                                      rcases hfb0 a ha with ha1 | ha2
                                      · exact .inl ha1
                                      · exact .inr (hTB0.2.2.2 a ha2)
                                    have hF0_res_fo := firstOrderTy_resolve_bind_types hO hG.foSorts stps args0 etys0
                                      hargs_fo hlen_args.symm F0 hF0_fo hF0_free
                                    have hw := ofTy_encGenVal_of_has_type hO hTW0 hG m
                                      (sizeOf (bind_types stps args0 etys0) + 1) (sizeOf F0 + 1)
                                      (hws w List.mem_cons_self) (Nat.lt_succ_self _) (Nat.lt_succ_self _)
                                      (fun _ ha => ha) (fun _ ha => ha) hTM_bind hcond.2 hF0_res_fo hpr.1
                                    have heq_sub := resolve_bind_types_eq_substTy_of_ctor hO hG hstps_nd
                                      (by rw [← hargs_len_eq, hlen_args]) h_etys1_out hcond.2 hF0_sp
                                    rw [heq_sub] at hw
                                    simp only [Inox.Simplified.substParams, encGenValList]
                                    exact .cons hw (ih rest1 ws' ((fn0, erase F0) :: env_p) env_out
                                      (.Binding fn0 w :: bs') hcmp'
                                      (fun g G hg => hps_fo g G (List.mem_cons_of_mem _ hg))
                                      (fun g G hg => hps_sp g G (List.mem_cons_of_mem _ hg))
                                      (fun u hu => hws u (List.mem_cons_of_mem _ hu)) hpr.2)
                                · cases hcmp'
                      have hvs_of := hFields _ fs0_ctor fs1_ctor vs0 [] envOut []
                        (by simpa [hG.hctx] using hcmp_fs) hFoF hspec_fs hmem_sz
                        (by have hp1 := hpht.1; rw [hP0, ← hcs0_eq, ← hss0_eq]; exact hp1)
                      have hE := tenvMatchRel_to_eraseTenvRel hO hTM
                      have he_vtps : erase_all (O.resolve_all etys1 args1) =
                          encTys N (erase_all (O.resolve_all etys0 args0)) :=
                        erase_all_resolve_encTy_req_of_checkMatchTys hO hG hE (by simpa [hG.hctx] using hargs)
                      simp only [encGenVal]
                      exact .adt hlc1 hls1 (by rw [resolve_all_length hO, ← hargs_len_eq, hlen_args])
                        hvs_of he_vtps
                | _ => simp [Oracle.rhsWith] at hr
        | _ => simp [checkMatchTy] at hcm
termination_by m k tsz _ _ _ _ _ _ _ _ _ _ _ _ _ => (m, k, tsz)

private lemma isArrow_false_of_isFnTy_false {T : Ty} (h : isFnTy T = false) : isArrow T = false := by
  cases T <;> simp [isFnTy, isArrow] at h ⊢

private lemma ofTys_length_eq {cs : List Constructor} {ss : List ADTSort} :
    ∀ {ps : List Param} {vs : List Value},
      Inox.Simplified.OfTys cs ss ps vs → ps.length = vs.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [ofTys_length_eq h]

private lemma list_forall₂_of_getElem {α β : Type} {P : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length →
      (∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length), P xs[i] ys[i]) →
      List.Forall₂ P xs ys
  | [], [], _, _ => .nil
  | _ :: _, _ :: _, hlen, hmem =>
    .cons (hmem 0 (by simp) (by simp))
      (list_forall₂_of_getElem (Nat.succ.inj hlen)
        (fun i hx hy => hmem (i + 1) (by simp [hx]) (by simp [hy])))

lemma fieldFns_of_firstOrder {O : Oracle} {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    {tparamsOpt : Option (List Id)} {rk rfo : List Id}
    {n : Nat} {env : List (Id × Ty)} {T0 T1 : Ty} {v1 : Value}
    (hfo : firstOrderTy hG.foSorts T0 = true)
    (hm : checkMatchTy { hG.ctx with reqK := rk, reqFo := rfo } tparamsOpt n env T0 T1 = true)
    (hof : Inox.Simplified.OfTy Re.ctors Re.sorts T1 v1) :
    Inox.Joined.FieldFns O Re T1 v1 := by
  cases hof with
  | @adt c s tps fs vs tparams inv0 eq0 hc hs hl hvs vtps he =>
    intro fs' tparams' inv' eq' hc' hs'
    rw [hc] at hc'; cases hc'
    rw [hs] at hs'; cases hs'
    have hlen : fs.length = vs.length := by
      have h := ofTys_length_eq hvs
      rwa [Inox.Simplified.substParams_length] at h
    refine list_forall₂_of_getElem hlen (fun i hfi hvi => ?_)
    cases hfp : fs[i] with
    | Param _ F1 =>
      intro har
      exfalso
      have hF_mem : Param.Param _ F1 ∈ fs := hfp ▸ List.getElem_mem hfi
      have hc_mem := ctor_mem_of_lookup hc
      rcases hG.hc1_sub c s fs hc_mem with rfl | rfl | rfl | ⟨s0, fs0, hlc0⟩
      · have hBags := bags_hasBags hG
        simp only [Inox.Bags.HasBags] at hBags
        cases hP1 : Re.program with
        | Program _ cs1 _ _ _ _ =>
          have hcs1 : Re.ctors = cs1 := by
            have := congrArg ctorsOf hP1; simpa [InputRead.program, ctorsOf] using this
          rw [hP1] at hBags; simp only at hBags; rw [← hcs1, hc] at hBags
          cases hBags.2.1
          simp only [List.mem_cons, List.not_mem_nil, or_false, Param.Param.injEq] at hF_mem
          rcases hF_mem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [isArrow] at har
      · have hBags := bags_hasBags hG
        simp only [Inox.Bags.HasBags] at hBags
        cases hP1 : Re.program with
        | Program _ cs1 _ _ _ _ =>
          have hcs1 : Re.ctors = cs1 := by
            have := congrArg ctorsOf hP1; simpa [InputRead.program, ctorsOf] using this
          rw [hP1] at hBags; simp only at hBags; rw [← hcs1, hc] at hBags
          cases hBags.2.2
          simp only [List.mem_cons, List.not_mem_nil, or_false, Param.Param.injEq] at hF_mem
          rcases hF_mem with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [isArrow] at har
      · have hSort := bags_hasSort hG
        simp only [Inox.Bags.HasSort] at hSort
        cases hP1 : Re.program with
        | Program _ cs1 _ _ _ _ =>
          have hcs1 : Re.ctors = cs1 := by
            have := congrArg ctorsOf hP1; simpa [InputRead.program, ctorsOf] using this
          rw [hP1] at hSort; simp only at hSort; rw [← hcs1, hc] at hSort
          cases hSort.2.2; simp at hF_mem
      · have hc0_mem := ctor_mem_of_lookup hlc0
        obtain ⟨_, stps, _, _, fs1, _, _, envOut, _, hlc1, _, _, _, _, hcmp_fs, _, _⟩ :=
          hG.hctors c s0 fs0 hc0_mem
        rw [hc] at hlc1; cases hlc1
        cases n with
        | zero => rw [checkMatchTy_zero] at hm; cases hm
        | succ n' =>
          have hs_fo : s ∈ hG.foSorts := by
            cases T0 with
            | BagType _ =>
              rcases tps with _ | ⟨u1, _ | _⟩
              · simp [checkMatchTy] at hm
              · simp only [checkMatchTy, Bool.and_eq_true, beq_iff_eq] at hm
                rcases hm with ⟨⟨⟨rfl, _⟩, _⟩, _⟩
                exfalso
                have hctxN : hG.ctx.N = N := congrArg MatchCtx.N hG.hctx
                rw [hctxN] at hc0_mem
                obtain ⟨_, stps_bag, inv0', eq0', _, _, _, _, hls0, _⟩ := hG.hctors c N.bag fs0 hc0_mem
                exact hG.nbag (List.mem_map.2 ⟨.Sort N.bag stps_bag inv0' eq0', sort_mem_of_lookup hls0, rfl⟩)
              · simp [checkMatchTy] at hm
            | ADTType s0' args0' =>
              simp only [checkMatchTy, Bool.and_eq_true, beq_iff_eq] at hm
              rcases hm with ⟨⟨rfl, _⟩, _⟩
              simp only [firstOrderTy, noFnSyntaxTy, Bool.and_eq_true] at hfo
              exact decide_eq_true_of_inst hfo.1
            | IntegerType | BooleanType | UnitType | CharType | RealType | StringType
            | BVType _ _ | FPType _ _ | RoundingModeType | TypeParameter _
            | TupleType _ | SetType _ | MapType _ _ | FunctionType _ _
            | RefinementType _ _ _ | PropType | «PiType» _ _ | «SigmaType» _ _ =>
              simp [checkMatchTy] at hm
          have hFoF : ∀ fn F0, .Param fn F0 ∈ fs0 → firstOrderTy hG.foSorts F0 = true :=
            (hG.hFoOk s hs_fo).2 c s fs0 hc0_mem rfl
          have hpar_fo : ∀ (ck cfo : List Id) (m : Nat) (ps0 ps1 : List Param) (env_p env_out : List (Id × Ty)),
              checkMatchParams { hG.ctx with reqK := ck, reqFo := cfo }
                (some stps) m env_p ps0 ps1 = some env_out →
              (∀ fn F0, .Param fn F0 ∈ ps0 → firstOrderTy hG.foSorts F0 = true) →
              ∀ fn F1, .Param fn F1 ∈ ps1 → isArrow F1 = false := by
            intro ck cfo m ps0
            induction ps0 with
            | nil =>
              intro ps1 env_p env_out hcmp _ _ _ hmem
              cases ps1 <;> [cases hmem; simp [checkMatchParams] at hcmp]
            | cons p0 rest0 ih =>
              cases p0 with
              | Param fn0 F0 =>
                intro ps1 env_p env_out hcmp hps_fo fn_q F_q hmem
                cases ps1 with
                | nil => simp [checkMatchParams] at hcmp
                | cons p1 rest1 =>
                  cases p1 with
                  | Param fn1 F1' =>
                    simp only [checkMatchParams] at hcmp
                    split at hcmp
                    · rename_i hcond
                      simp only [Bool.and_eq_true] at hcond
                      rcases List.mem_cons.1 hmem with hEq | hrest
                      · cases hEq
                        have hfn := checkMatchTy_isFnTy_false
                          (by simpa [hG.hctx] using hps_fo fn0 F0 List.mem_cons_self) hcond.2
                        exact isArrow_false_of_isFnTy_false hfn
                      · exact ih rest1 ((fn0, erase F0) :: env_p) env_out hcmp
                          (fun g G hg => hps_fo g G (List.mem_cons_of_mem _ hg)) fn_q F_q hrest
                    · cases hcmp
          have hfa := hpar_fo _ _ _ fs0 fs [] envOut (by simpa [hG.hctx] using hcmp_fs) hFoF _ F1 hF_mem
          rw [har] at hfa; cases hfa
  | int _ | bool _ | real _ | bv _ | char _ | unit | fp _ | rm _ | str _
  | tparam _ _ | refine _ | fn | set _ | map _ _ _ | tuple _ => trivial

end Layer3D
end Inox.BagInput.General





