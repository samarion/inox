/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.BagInput.General
import Inox.Truth
import Inox.FMono
import Inox.LocalTyping
import Inox.Extensional
import Inox.Joined.Read

namespace Inox.BagInput.General

section GeneralSoundness

open Inox.Semantics
open Inox.Simplified
open Inox.Bags
open Inox.Truth
open Inox.FMono
open Inox.Local
open Inox.Joined
open Classical

/-! ### Layer 1: Unpacking `generalCheck`, lookup preservation, and helper inversions -/

lemma decide_nodup {xs : List Id} (h : allNoDup xs = true) : xs.Nodup :=
  of_decide_eq_true h

lemma lookup_sort_eq_ok {ss : List ADTSort} {s s' : Id} {tps : List Id} {inv eq : Option Id}
    (h : lookup_sort ss s = .Ok (.Sort s' tps inv eq)) :
    s' = s ∧ ADTSort.Sort s tps inv eq ∈ ss := by
  induction ss with
  | nil => simp [lookup_sort] at h
  | cons a rest ih =>
    rcases a with ⟨sid, stps, si, se⟩
    simp only [lookup_sort] at h
    split at h
    · next heq =>
      cases h; subst heq
      exact ⟨rfl, List.mem_cons_self⟩
    · obtain ⟨rfl, hm⟩ := ih h
      exact ⟨rfl, List.mem_cons_of_mem _ hm⟩

lemma mem_lookup_sort {ss : List ADTSort}
    (hnd : (ss.map fun | .Sort id _ _ _ => id).Nodup)
    {s : Id} {tps : List Id} {inv eq : Option Id}
    (hm : ADTSort.Sort s tps inv eq ∈ ss) :
    lookup_sort ss s = .Ok (.Sort s tps inv eq) := by
  induction ss with
  | nil => cases hm
  | cons a rest ih =>
    rcases a with ⟨sid, stps, si, se⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [List.mem_cons] at hm
    rcases hm with hEq | hm
    · cases hEq; simp [lookup_sort]
    · have hne : s ≠ sid := by
        intro heq; subst heq
        apply hnd.1
        exact List.mem_map.2 ⟨.Sort s tps inv eq, hm, rfl⟩
      simp [lookup_sort, hne, ih hnd.2 hm]

lemma lookup_ctor_eq_ok {cs : List Constructor} {c c' s : Id} {fs : List Param}
    (h : lookup_ctor cs c = .Ok (.Constructor c' s fs)) :
    c' = c ∧ Constructor.Constructor c s fs ∈ cs := by
  induction cs with
  | nil => simp [lookup_ctor] at h
  | cons a rest ih =>
    rcases a with ⟨cid, cs_s, cfs⟩
    simp only [lookup_ctor] at h
    split at h
    · next heq =>
      cases h; subst heq
      exact ⟨rfl, List.mem_cons_self⟩
    · obtain ⟨rfl, hm⟩ := ih h
      exact ⟨rfl, List.mem_cons_of_mem _ hm⟩

lemma mem_lookup_ctor {cs : List Constructor}
    (hnd : (cs.map fun | .Constructor id _ _ => id).Nodup)
    {c s : Id} {fs : List Param}
    (hm : Constructor.Constructor c s fs ∈ cs) :
    lookup_ctor cs c = .Ok (.Constructor c s fs) := by
  induction cs with
  | nil => cases hm
  | cons a rest ih =>
    rcases a with ⟨cid, cs_s, cfs⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [List.mem_cons] at hm
    rcases hm with hEq | hm
    · cases hEq; simp [lookup_ctor]
    · have hne : c ≠ cid := by
        intro heq; subst heq
        apply hnd.1
        exact List.mem_map.2 ⟨.Constructor c s fs, hm, rfl⟩
      simp [lookup_ctor, hne, ih hnd.2 hm]

lemma lookup_fun_eq_ok {fns : List FunDef} {f f' : Id} {tps ps : List Id} {b : Expr}
    (h : lookup_fun fns f = .Ok (.FunDef f' tps ps b)) :
    f' = f ∧ FunDef.FunDef f tps ps b ∈ fns := by
  induction fns with
  | nil => simp [lookup_fun] at h
  | cons a rest ih =>
    rcases a with ⟨fid, ftps, fps, fb⟩
    simp only [lookup_fun] at h
    split at h
    · next heq =>
      cases h; subst heq
      exact ⟨rfl, List.mem_cons_self⟩
    · obtain ⟨rfl, hm⟩ := ih h
      exact ⟨rfl, List.mem_cons_of_mem _ hm⟩

lemma mem_lookup_fun {fns : List FunDef}
    (hnd : (fns.map fun | .FunDef id _ _ _ => id).Nodup)
    {f : Id} {tps ps : List Id} {b : Expr}
    (hm : FunDef.FunDef f tps ps b ∈ fns) :
    lookup_fun fns f = .Ok (.FunDef f tps ps b) := by
  induction fns with
  | nil => cases hm
  | cons a rest ih =>
    rcases a with ⟨fid, ftps, fps, fb⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [List.mem_cons] at hm
    rcases hm with hEq | hm
    · cases hEq; simp [lookup_fun]
    · have hne : f ≠ fid := by
        intro heq; subst heq
        apply hnd.1
        exact List.mem_map.2 ⟨.FunDef f tps ps b, hm, rfl⟩
      simp [lookup_fun, hne, ih hnd.2 hm]

structure CheckedGen (N : BagNames) (inv bi eq b1 b2 : Id) (R0 Re : InputRead) where
  same : Id
  keySorts : List (Id × List Id)
  foSorts : List Id
  extSafeSorts : List Id
  extDomFlags : List (Id × List Bool)
  backwardSafeFuns : List Id
  noExt0 : Bool
  sigs : List (Id × FunSig)
  kf : List (Id × List Bool)
  skf : List (Id × List Bool)
  ff : List (Id × List Bool)
  sff : List (Id × List Bool)
  allBound : List Id
  hallBound : allBound = R0.funs.flatMap (fun fDef => match fDef with | .FunDef _ tps _ _ => tps) ++
    R0.sorts.flatMap (fun sDef => match sDef with | .Sort _ tps _ _ => tps)
  ctx : MatchCtx
  hctx : ctx = {
    N := N, eqId := eq, ctors0 := R0.ctors, sorts0 := R0.sorts,
    keySorts := keySorts, foSorts := foSorts, extSafeSorts := extSafeSorts,
    extDomFlags := extDomFlags, extEq0 := R0.extEq, noExt0 := noExt0, sigs := sigs,
    funTps := R0.funs.map fun fDef => match fDef with | .FunDef f tps _ _ => (f, tps),
    keyParamFlags := kf, foParamFlags := ff, sortKeyFlags := skf, sortFoFlags := sff,
    backwardSafeFuns := backwardSafeFuns, allBoundTps := allBound
  }
  funTys0 : R0.funTys = []
  funTys1 : Re.funTys = []
  unintTys1 : Re.unintTys = []
  nodup_s0 : (R0.sorts.map fun | .Sort s _ _ _ => s).Nodup
  nodup_c0 : (R0.ctors.map fun | .Constructor c _ _ => c).Nodup
  nodup_f0 : (R0.funs.map fun | .FunDef f _ _ _ => f).Nodup
  nodup_s1 : (Re.sorts.map fun | .Sort s _ _ _ => s).Nodup
  nodup_c1 : (Re.ctors.map fun | .Constructor c _ _ => c).Nodup
  nodup_f1 : (Re.funs.map fun | .FunDef f _ _ _ => f).Nodup
  nodup_v0 : (R0.vars.map Prod.fst).Nodup
  vars_names : R0.vars.map Prod.fst = Re.vars.map Prod.fst
  hbags : bagsCheck N inv bi eq b1 b2 Re.program = true
  hsame : ∃ ftps fps ftps_arg fargs rest,
    lookup_fun Re.funs eq = .Ok (.FunDef eq ftps fps (.And (.FunctionInvocation same ftps_arg fargs :: rest)))
  nbag : N.bag ∉ (R0.sorts.map fun | .Sort s _ _ _ => s)
  nnode : N.node ∉ (R0.ctors.map fun | .Constructor c _ _ => c)
  nelem : N.elem ∉ (R0.ctors.map fun | .Constructor c _ _ => c)
  nleaf : N.leaf ∉ (R0.ctors.map fun | .Constructor c _ _ => c)
  nget : N.get ∉ (R0.funs.map fun | .FunDef f _ _ _ => f)
  ninv : inv ∉ (R0.funs.map fun | .FunDef f _ _ _ => f)
  neq : eq ∉ (R0.funs.map fun | .FunDef f _ _ _ => f)
  nsame : same ∉ (R0.funs.map fun | .FunDef f _ _ _ => f)
  hs1_sub : ∀ s stps si se, .Sort s stps si se ∈ Re.sorts →
    s = N.bag ∨ ∃ stps0 si0 se0, lookup_sort R0.sorts s = .Ok (.Sort s stps0 si0 se0)
  hc1_sub : ∀ c s fs, .Constructor c s fs ∈ Re.ctors →
    c = N.node ∨ c = N.elem ∨ c = N.leaf ∨ ∃ s0 fs0, lookup_ctor R0.ctors c = .Ok (.Constructor c s0 fs0)
  hf1_sub : ∀ f tps ps b, .FunDef f tps ps b ∈ Re.funs →
    f = N.get ∨ f = inv ∨ f = eq ∨ f = same ∨ ∃ tps0 ps0 b0, lookup_fun R0.funs f = .Ok (.FunDef f tps0 ps0 b0)
  hextEq : Re.extEq = R0.extEq ∨ (R0.extEq = false ∧ noExt0 = true)
  hnoExt_eq : noExt0 = noExtProgram R0
  hkey : keySortsCheck R0.ctors Re.ctors R0.sorts Re.sorts N.bag keySorts = true
  hFoOk : ∀ s ∈ foSorts,
    (∃ stps si se, lookup_sort R0.sorts s = .Ok (.Sort s stps si se)) ∧
    ∀ c csSort fs, .Constructor c csSort fs ∈ R0.ctors → csSort = s →
      ∀ fn F, .Param fn F ∈ fs → firstOrderTy foSorts F = true
  hExtOk : ∀ s ∈ extSafeSorts,
    (∃ stps si fe, lookup_sort R0.sorts s = .Ok (.Sort s stps si (some fe))) ∨
    (∃ stps si, lookup_sort R0.sorts s = .Ok (.Sort s stps si none)) ∧
      ∀ c csSort fs, .Constructor c csSort fs ∈ R0.ctors → csSort = s →
        ∀ fn F, .Param fn F ∈ fs → firstOrderArgsExt extSafeSorts foSorts F = true
  hExtDomOk : ∀ s ∈ extSafeSorts,
    (∃ stps si fe, lookup_sort R0.sorts s = .Ok (.Sort s stps si (some fe)) ∧ extDomFlags.lookup s = none) ∨
    (∃ stps si fl, lookup_sort R0.sorts s = .Ok (.Sort s stps si none) ∧
      extDomFlags.lookup s = some fl ∧ fl.length = stps.length ∧
      ∀ c csSort fs, .Constructor c csSort fs ∈ R0.ctors → csSort = s →
        ∀ fn F, .Param fn F ∈ fs →
          ∀ a ∈ collectExtArgDomTpsTy extDomFlags (tySize F + 5) F,
            a ∈ flaggedList fl stps ∨ a ∉ stps)
  hBwdOk : ∀ f ∈ backwardSafeFuns, ∃ ftps ps b,
    lookup_fun R0.funs f = .Ok (.FunDef f ftps ps b) ∧
    exprBackwardSafe backwardSafeFuns (ps.map fun x => (x, .IntegerType)) b = true
  hsorts : ∀ s stps inv0 eq0, .Sort s stps inv0 eq0 ∈ R0.sorts →
    stps.Nodup ∧
    (∃ skFl sfFl, skf.lookup s = some skFl ∧ sff.lookup s = some sfFl ∧
      skFl.length = stps.length ∧ sfFl.length = stps.length ∧
      (∀ fi, inv0 = some fi → ∃ x pTy rTy bInv fkFl ffFl,
        lookup_fun R0.funs fi = .Ok (.FunDef fi stps [x] bInv) ∧
        sigs.lookup fi = some ([pTy], rTy) ∧
        kf.lookup fi = some fkFl ∧ ff.lookup fi = some ffFl ∧
        fkFl.length = stps.length ∧ ffFl.length = stps.length ∧
        (∀ bf bs, (bf, bs) ∈ fkFl.zip skFl → bf = true → bs = true) ∧
        (∀ bf bs, (bf, bs) ∈ ffFl.zip sfFl → bf = true → bs = true) ∧
        fi ∈ backwardSafeFuns ∧
        pTy = .ADTType s (stps.map .TypeParameter) ∧
        (rTy = .BooleanType ∨ rTy = .PropType)) ∧
      (∀ fe, eq0 = some fe → ∃ x y bEq fkFl ffFl,
        lookup_fun R0.funs fe = .Ok (.FunDef fe stps [x, y] bEq) ∧
        sigs.lookup fe = some ([.ADTType s (stps.map .TypeParameter), .ADTType s (stps.map .TypeParameter)], .BooleanType) ∧
        kf.lookup fe = some fkFl ∧ ff.lookup fe = some ffFl ∧
        fkFl.length = stps.length ∧ ffFl.length = stps.length ∧
        (∀ bf bs, (bf, bs) ∈ fkFl.zip skFl → bf = true → bs = true) ∧
        (∀ bf bs, (bf, bs) ∈ ffFl.zip sfFl → bf = true → bs = true) ∧
        fe ∈ backwardSafeFuns ∧
        exprNoPropAssume bEq = true ∧
        ∀ f' ftps' ps' b0', .FunDef f' ftps' ps' b0' ∈ R0.funs →
          exprNoPropAssume b0' = true ∧ ∃ ft1 ps1 b1',
            lookup_fun Re.funs f' = .Ok (.FunDef f' ft1 ps1 b1') ∧ exprNoPropAssume b1' = true)) ∧
    lookup_sort Re.sorts s = .Ok (.Sort s stps inv0 eq0)
  hctors : ∀ c s fs0, .Constructor c s fs0 ∈ R0.ctors →
    (fs0.map fun p => match p with | .Param fn _ => fn).Nodup ∧
    ∃ stps inv0 eq0 fs1 skFl sfFl envOut,
      lookup_sort R0.sorts s = .Ok (.Sort s stps inv0 eq0) ∧
      lookup_ctor Re.ctors c = .Ok (.Constructor c s fs1) ∧
      skf.lookup s = some skFl ∧ sff.lookup s = some sfFl ∧
      skFl.length = stps.length ∧ sfFl.length = stps.length ∧
      let ctorCtx := { ctx with reqK := flaggedList skFl stps, reqFo := flaggedList sfFl stps }
      let cFuel := fs0.foldl (fun acc p => match p with | .Param _ F => acc + tySize F) 0 +
        fs1.foldl (fun acc p => match p with | .Param _ F => acc + tySize F) 0 + 50
      checkMatchParams ctorCtx (some stps) cFuel [] fs0 fs1 = some envOut ∧
      checkParamsBackwardSafe backwardSafeFuns cFuel [] fs0 = true ∧
      ∀ fn F, .Param fn F ∈ fs0 →
        stps = [] ∨ substSafeTy true F = true ∨ ∀ a ∈ freeTpsTy F, a ∉ stps
  hfuns : ∀ f ftps ps0 b0, .FunDef f ftps ps0 b0 ∈ R0.funs →
    ftps.Nodup ∧ ps0.Nodup ∧
    ∃ b1 psTys retTy fkFl ffFl,
      lookup_fun Re.funs f = .Ok (.FunDef f ftps ps0 b1) ∧
      sigs.lookup f = some (psTys, retTy) ∧
      psTys.length = ps0.length ∧
      kf.lookup f = some fkFl ∧ ff.lookup f = some ffFl ∧
      fkFl.length = ftps.length ∧ ffFl.length = ftps.length ∧
      let funCtx := { ctx with reqK := flaggedList fkFl ftps, reqFo := flaggedList ffFl ftps }
      (∀ t ∈ retTy :: psTys, checkR0Ty funCtx (some ftps) (tySize t + 20) [] t = true) ∧
      (match checkMatchExpr funCtx (some ftps) (exprSize b0 + exprSize b1 + 20) (ps0.zip psTys) b0 b1 with
       | .ok T => T = retTy
       | .any => True
       | .err => False)
  hvars : R0.vars.length = Re.vars.length ∧
    ∀ x T0 y T1, ((x, T0), (y, T1)) ∈ R0.vars.zip Re.vars →
      x = y ∧ firstOrderTy foSorts T0 = true ∧
      checkMatchTy ctx none (tySize T0 + tySize T1 + 20) (R0.vars.map fun | (x, T) => (x, erase T)) T0 T1 = true
  hquery : R0.query.length = Re.query.length ∧
    ∀ q0 q1, (q0, q1) ∈ R0.query.zip Re.query →
      propResOk (checkMatchExprWith ctx none (exprSize q0 + exprSize q1 + 20)
        (R0.vars.map fun | (x, T) => (x, erase T)) q0 q1 true) = true

lemma all_mem_true {α : Type} {p : α → Bool} {xs : List α} (h : xs.all p = true) :
    ∀ x ∈ xs, p x = true := by
  rw [List.all_eq_true] at h
  exact h

theorem checkedGen_of_generalCheck {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (h : generalCheck N inv bi eq b1 b2 R0 Re = true) :
    Nonempty (CheckedGen N inv bi eq b1 b2 R0 Re) := by
  unfold generalCheck generalCheckFields at h
  dsimp only at h
  let R0' : InputRead := {
    funs := R0.funs, sigs := R0.sigs, query := R0.query, vars := R0.vars,
    ctors := R0.ctors, sorts := R0.sorts, extEq := R0.extEq, simps := R0.simps,
    funTys := R0.funTys, interps := [], unintTys := R0.unintTys, ptps := R0.ptps
  }
  split at h
  · cases h
  next hbase =>
  simp only [imp_false, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hbase
  rcases hbase with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hft0, hft1⟩, hut1⟩, hnd_s0⟩, hnd_c0⟩, hnd_f0⟩, hnd_s1⟩, hnd_c1⟩, hnd_f1⟩, hnd_v0⟩, hvnames⟩, hbags⟩
  split at h
  · cases h
  next same heqSame =>
  split at h
  · cases h
  next hnoCol =>
  simp only [imp_false, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hnoCol
  rcases hnoCol with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnbag, hnnode⟩, hnelem⟩, hnleaf⟩, hnget⟩, hninv⟩, hneq⟩, hnsame⟩, hs1_all⟩, hc1_all⟩, hf1_all⟩
  split at h
  · cases h
  next hextEq =>
  split at h
  · cases h
  next hkey =>
  simp only [imp_false, Bool.not_eq_true', Bool.not_eq_false] at hextEq hkey
  split at h
  · cases h
  next hFoExtBwd =>
  simp only [imp_false, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hFoExtBwd
  split at h
  · cases h
  next sigs hSigs =>
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hsortsB, hctorsB⟩, hfunsB⟩, hvarsB⟩, hqueryB⟩ := h
  let gCtx : MatchCtx := {
    N := N, eqId := eq, ctors0 := R0.ctors, sorts0 := R0.sorts,
    keySorts := inferKeySorts R0.ctors Re.ctors R0.sorts Re.sorts N.bag,
    foSorts := inferFoSorts R0.ctors R0.sorts,
    extSafeSorts := inferExtSafeSorts R0.ctors R0.sorts (inferFoSorts R0.ctors R0.sorts),
    extDomFlags := inferExtDomFlags R0.ctors R0.sorts,
    extEq0 := R0.extEq, noExt0 := noExtProgram R0, sigs := sigs,
    funTps := R0.funs.map fun fDef => match fDef with | .FunDef f tps _ _ => (f, tps),
    keyParamFlags := (inferKeyAndFoFlags R0 sigs).1,
    foParamFlags := (inferKeyAndFoFlags R0 sigs).2.2.1,
    sortKeyFlags := (inferKeyAndFoFlags R0 sigs).2.1,
    sortFoFlags := (inferKeyAndFoFlags R0 sigs).2.2.2,
    backwardSafeFuns := inferBackwardSafeFuns R0.funs,
    allBoundTps := R0.funs.flatMap (fun fDef => match fDef with | .FunDef _ tps _ _ => tps) ++
      R0.sorts.flatMap (fun sDef => match sDef with | .Sort _ tps _ _ => tps)
  }
  refine ⟨{
    same := same
    keySorts := inferKeySorts R0.ctors Re.ctors R0.sorts Re.sorts N.bag
    foSorts := inferFoSorts R0.ctors R0.sorts
    extSafeSorts := inferExtSafeSorts R0.ctors R0.sorts (inferFoSorts R0.ctors R0.sorts)
    extDomFlags := inferExtDomFlags R0.ctors R0.sorts
    backwardSafeFuns := inferBackwardSafeFuns R0.funs
    noExt0 := noExtProgram R0
    sigs := sigs
    kf := (inferKeyAndFoFlags R0 sigs).1
    skf := (inferKeyAndFoFlags R0 sigs).2.1
    ff := (inferKeyAndFoFlags R0 sigs).2.2.1
    sff := (inferKeyAndFoFlags R0 sigs).2.2.2
    allBound := R0.funs.flatMap (fun fDef => match fDef with | .FunDef _ tps _ _ => tps) ++
      R0.sorts.flatMap (fun sDef => match sDef with | .Sort _ tps _ _ => tps)
    hallBound := rfl
    ctx := gCtx
    hctx := rfl
    funTys0 := by simpa [List.isEmpty_iff] using hft0
    funTys1 := by simpa [List.isEmpty_iff] using hft1
    unintTys1 := by simpa [List.isEmpty_iff] using hut1
    nodup_s0 := decide_nodup hnd_s0
    nodup_c0 := decide_nodup hnd_c0
    nodup_f0 := decide_nodup hnd_f0
    nodup_s1 := decide_nodup hnd_s1
    nodup_c1 := decide_nodup hnd_c1
    nodup_f1 := decide_nodup hnd_f1
    nodup_v0 := decide_nodup hnd_v0
    vars_names := hvnames
    hbags := hbags
    hsame := by
      split at heqSame
      · next fid ftps fps _ ftps_arg fargs rest heqLkp =>
        cases heqSame
        obtain ⟨rfl, _⟩ := lookup_fun_eq_ok heqLkp
        exact ⟨ftps, fps, ftps_arg, fargs, rest, heqLkp⟩
      · cases heqSame
    nbag := by simpa using hnbag
    nnode := by simpa using hnnode
    nelem := by simpa using hnelem
    nleaf := by simpa using hnleaf
    nget := by simpa using hnget
    ninv := by simpa using hninv
    neq := by simpa using hneq
    nsame := by simpa using hnsame
    hs1_sub := by
      intro s stps si se hm
      have h1 := all_mem_true hs1_all (.Sort s stps si se) hm
      dsimp only at h1
      rw [Bool.or_eq_true, beq_iff_eq] at h1
      rcases h1 with rfl | h1
      · exact Or.inl rfl
      · right
        cases hl : lookup_sort R0.sorts s with
        | Ok sDef0 =>
          rcases sDef0 with ⟨sid, stps0, si0, se0⟩
          obtain ⟨hsEq, _⟩ := lookup_sort_eq_ok hl
          exact ⟨stps0, si0, se0, by rw [hsEq]⟩
        | Stuck | OutOfFuel => rw [hl] at h1; cases h1
    hc1_sub := by
      intro c s fs hm
      have h1 := all_mem_true hc1_all (.Constructor c s fs) hm
      dsimp only at h1
      simp only [Bool.or_eq_true, beq_iff_eq] at h1
      rcases h1 with ((rfl | rfl) | rfl) | h1
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · right; right; right
        cases hl : lookup_ctor R0.ctors c with
        | Ok cDef0 =>
          rcases cDef0 with ⟨cid, s0, fs0⟩
          obtain ⟨hcEq, _⟩ := lookup_ctor_eq_ok hl
          exact ⟨s0, fs0, by rw [hcEq]⟩
        | Stuck | OutOfFuel => rw [hl] at h1; cases h1
    hf1_sub := by
      intro f tps ps b hm
      have h1 := all_mem_true hf1_all (.FunDef f tps ps b) hm
      dsimp only at h1
      simp only [Bool.or_eq_true, beq_iff_eq] at h1
      rcases h1 with (((rfl | rfl) | rfl) | rfl) | h1
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · right; right; right; right
        cases hl : lookup_fun R0.funs f with
        | Ok fDef0 =>
          rcases fDef0 with ⟨fid, tps0, ps0, b0⟩
          obtain ⟨hfEq, _⟩ := lookup_fun_eq_ok hl
          exact ⟨tps0, ps0, b0, by rw [hfEq]⟩
        | Stuck | OutOfFuel => rw [hl] at h1; cases h1
    hextEq := by
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true'] at hextEq
      exact hextEq
    hnoExt_eq := rfl
    hkey := hkey
    hFoOk := by
      intro s hs
      have h1 := all_mem_true hFoExtBwd.1.1.1 s hs
      simp only [Bool.and_eq_true] at h1
      obtain ⟨h1a, h1b⟩ := h1
      refine ⟨?_, ?_⟩
      · cases hl : lookup_sort R0.sorts s with
        | Ok sDef =>
          rcases sDef with ⟨sid, stps, si, se⟩
          obtain ⟨hsEq, _⟩ := lookup_sort_eq_ok hl
          exact ⟨stps, si, se, by rw [hsEq]⟩
        | Stuck | OutOfFuel => rw [hl] at h1a; cases h1a
      · intro c csSort fs hc hcs fn F hmem
        have h2 := all_mem_true h1b (.Constructor c csSort fs) hc
        dsimp only at h2
        rw [Bool.or_eq_true, bne_iff_ne] at h2
        rcases h2 with hne | hfs
        · exact absurd hcs hne
        · exact all_mem_true hfs (.Param fn F) hmem
    hExtOk := by
      intro s hs
      have h1 := all_mem_true hFoExtBwd.1.1.2 s hs
      split at h1
      · next sid stps si fe heqLkp =>
        obtain ⟨rfl, _⟩ := lookup_sort_eq_ok heqLkp
        exact Or.inl ⟨stps, si, fe, heqLkp⟩
      · next sid stps si heqLkp =>
        obtain ⟨rfl, _⟩ := lookup_sort_eq_ok heqLkp
        right
        refine ⟨⟨stps, si, heqLkp⟩, ?_⟩
        intro c csSort fs hc hcs fn F hmem
        have h2 := all_mem_true h1 (.Constructor c csSort fs) hc
        dsimp only at h2
        rw [Bool.or_eq_true, bne_iff_ne] at h2
        rcases h2 with hne | hfs
        · exact absurd hcs hne
        · exact all_mem_true hfs (.Param fn F) hmem
      · cases h1
    hExtDomOk := by
      intro s hs
      have h1 := all_mem_true hFoExtBwd.1.2 s hs
      split at h1
      · next sid stps si fe heqLkp =>
        obtain ⟨rfl, _⟩ := lookup_sort_eq_ok heqLkp
        left
        refine ⟨stps, si, fe, heqLkp, ?_⟩
        split at h1
        · assumption
        · cases h1
      · next sid stps si heqLkp =>
        obtain ⟨rfl, _⟩ := lookup_sort_eq_ok heqLkp
        right
        split at h1
        · next fl heqFl =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h1
          refine ⟨stps, si, fl, heqLkp, heqFl, h1.1, ?_⟩
          intro c csSort fs hc hcs fn F hmem a ha
          have h2 := all_mem_true h1.2 (.Constructor c csSort fs) hc
          dsimp only at h2
          rw [Bool.or_eq_true, bne_iff_ne] at h2
          rcases h2 with hne | hfs
          · exact absurd hcs hne
          · have hF := all_mem_true hfs (.Param fn F) hmem
            have hA := all_mem_true hF a ha
            simpa [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] using hA
        · cases h1
      · cases h1
    hBwdOk := by
      intro f hf
      have h1 := all_mem_true hFoExtBwd.2 f hf
      split at h1
      · next fid ftps ps b heqLkp =>
        obtain ⟨rfl, _⟩ := lookup_fun_eq_ok heqLkp
        exact ⟨ftps, ps, b, heqLkp, h1⟩
      · cases h1
    hsorts := by
      intro s stps inv0 eq0 hm
      have h1 := all_mem_true hsortsB (.Sort s stps inv0 eq0) hm
      dsimp only at h1
      simp only [Bool.and_eq_true] at h1
      rcases h1 with ⟨⟨h1_nd, h1_fl⟩, h1_s1⟩
      refine ⟨decide_nodup h1_nd, ?_, ?_⟩
      · cases hSk : (inferKeyAndFoFlags R0' sigs).2.1.lookup s with
        | none => rw [hSk] at h1_fl; cases h1_fl
        | some skFl =>
          cases hSf : (inferKeyAndFoFlags R0' sigs).2.2.2.lookup s with
          | none => rw [hSk, hSf] at h1_fl; cases h1_fl
          | some sfFl =>
            rw [hSk, hSf] at h1_fl; dsimp only at h1_fl
            simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at h1_fl
            obtain ⟨hlen1, hlen2, hinvB, heqB⟩ := h1_fl
            refine ⟨skFl, sfFl, hSk, hSf, hlen1, hlen2, ?_, ?_⟩
            · intro fi rfl
              dsimp only at hinvB
              cases hF : lookup_fun R0.funs fi with
              | Stuck | OutOfFuel => rw [hF] at hinvB; cases hinvB
              | Ok fd =>
                rcases fd with ⟨fid, ftps', psInv, bInv⟩
                obtain ⟨hfEq, _⟩ := lookup_fun_eq_ok hF
                cases psInv with
                | nil => rw [hF] at hinvB; cases hinvB
                | cons x psRest =>
                  cases psRest with
                  | cons _ _ => rw [hF] at hinvB; cases hinvB
                  | nil =>
                    cases hSig : sigs.lookup fi with
                    | none => rw [hF, hSig] at hinvB; cases hinvB
                    | some sig =>
                      rcases sig with ⟨pTys, rTy⟩
                      cases pTys with
                      | nil => rw [hF, hSig] at hinvB; cases hinvB
                      | cons pTy pRest =>
                        cases pRest with
                        | cons _ _ => rw [hF, hSig] at hinvB; cases hinvB
                        | nil =>
                          cases hKf : (inferKeyAndFoFlags R0' sigs).1.lookup fi with
                          | none => rw [hF, hSig, hKf] at hinvB; cases hinvB
                          | some fkFl =>
                            cases hFf : (inferKeyAndFoFlags R0' sigs).2.2.1.lookup fi with
                            | none => rw [hF, hSig, hKf, hFf] at hinvB; cases hinvB
                            | some ffFl =>
                              rw [hF, hSig, hKf, hFf] at hinvB; dsimp only at hinvB
                              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hinvB
                              obtain ⟨hft, hfkLen, hffLen, hsubK, hsubF, hfiMem, hpTy, hrTy⟩ := hinvB
                              have hpTyEq : pTy = .ADTType s (stps.map .TypeParameter) := tyEqG_eq hpTy
                              have hrTyEq : rTy = .BooleanType ∨ rTy = .PropType := by
                                cases rTy <;> first | exact Or.inl rfl | exact Or.inr rfl | cases hrTy
                              refine ⟨x, pTy, rTy, bInv, fkFl, ffFl, by rw [← hft, ← hfEq], rfl, hKf, hFf,
                                by rw [← hft]; exact hfkLen, by rw [← hft]; exact hffLen, ?_, ?_, hfiMem, hpTyEq, hrTyEq⟩
                              · intro bf bs hmem hbf
                                have h2 := all_mem_true hsubK (bf, bs) hmem
                                simp [hbf] at h2; exact h2
                              · intro bf bs hmem hbf
                                have h2 := all_mem_true hsubF (bf, bs) hmem
                                simp [hbf] at h2; exact h2
            · intro fe rfl
              dsimp only at heqB
              cases hF : lookup_fun R0.funs fe with
              | Stuck | OutOfFuel => rw [hF] at heqB; cases heqB
              | Ok fd =>
                rcases fd with ⟨fid, ftps', psEq, bEq⟩
                obtain ⟨hfEq, _⟩ := lookup_fun_eq_ok hF
                cases psEq with
                | nil => rw [hF] at heqB; cases heqB
                | cons x ps1 =>
                  cases ps1 with
                  | nil => rw [hF] at heqB; cases heqB
                  | cons y ps2 =>
                    cases ps2 with
                    | cons _ _ => rw [hF] at heqB; cases heqB
                    | nil =>
                      cases hSig : sigs.lookup fe with
                      | none => rw [hF, hSig] at heqB; cases heqB
                      | some sig =>
                        rcases sig with ⟨pTys, rTy⟩
                        cases pTys with
                        | nil => rw [hF, hSig] at heqB; cases heqB
                        | cons p0 pRest =>
                          cases pRest with
                          | nil => rw [hF, hSig] at heqB; cases heqB
                          | cons p1 pRest2 =>
                            cases pRest2 with
                            | cons _ _ => rw [hF, hSig] at heqB; cases heqB
                            | nil =>
                              cases rTy <;> try (rw [hF, hSig] at heqB; cases heqB)
                              cases hKf : (inferKeyAndFoFlags R0' sigs).1.lookup fe with
                              | none => rw [hF, hSig, hKf] at heqB; cases heqB
                              | some fkFl =>
                                cases hFf : (inferKeyAndFoFlags R0' sigs).2.2.1.lookup fe with
                                | none => rw [hF, hSig, hKf, hFf] at heqB; cases heqB
                                | some ffFl =>
                                  rw [hF, hSig, hKf, hFf] at heqB; dsimp only at heqB
                                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at heqB
                                  obtain ⟨hft, hfkLen, hffLen, hsubK, hsubF, hfeMem, hnoPA, hp0, hp1, hallF⟩ := heqB
                                  have hp0Eq : p0 = .ADTType s (stps.map .TypeParameter) := tyEqG_eq hp0
                                  have hp1Eq : p1 = .ADTType s (stps.map .TypeParameter) := tyEqG_eq hp1
                                  subst hp0Eq; subst hp1Eq
                                  refine ⟨x, y, bEq, fkFl, ffFl, by rw [← hft, ← hfEq], rfl, hKf, hFf,
                                    by rw [← hft]; exact hfkLen, by rw [← hft]; exact hffLen, ?_, ?_, hfeMem, hnoPA, ?_⟩
                                  · intro bf bs hmem hbf
                                    have h2 := all_mem_true hsubK (bf, bs) hmem
                                    simp [hbf] at h2; exact h2
                                  · intro bf bs hmem hbf
                                    have h2 := all_mem_true hsubF (bf, bs) hmem
                                    simp [hbf] at h2; exact h2
                                  · intro f' ftps' ps' b0' hf'
                                    have h2 := all_mem_true hallF (.FunDef f' ftps' ps' b0') hf'
                                    dsimp only at h2
                                    rw [Bool.and_eq_true] at h2
                                    rcases h2 with ⟨h2a, h2b⟩
                                    refine ⟨h2a, ?_⟩
                                    cases hF' : lookup_fun Re.funs f' with
                                    | Stuck | OutOfFuel => rw [hF'] at h2b; cases h2b
                                    | Ok fd' =>
                                      rcases fd' with ⟨fid', ft1, ps1, b1'⟩
                                      obtain ⟨hfEq', _⟩ := lookup_fun_eq_ok hF'
                                      rw [hF'] at h2b; dsimp only at h2b
                                      exact ⟨ft1, ps1, b1', by rw [hfEq'], h2b⟩
      · cases hS1 : lookup_sort Re.sorts s with
        | Stuck | OutOfFuel => rw [hS1] at h1_s1; cases h1_s1
        | Ok sd1 =>
          rcases sd1 with ⟨s1, stps1, inv1, eq1⟩
          rw [hS1] at h1_s1; dsimp only at h1_s1
          simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at h1_s1
          obtain ⟨hs1, hstps1, hinv1, heq1⟩ := h1_s1
          simp [hs1, hstps1, hinv1, heq1]
    hctors := by
      intro c s fs0 hm
      have h1 := all_mem_true hctorsB (.Constructor c s fs0) hm
      dsimp only at h1
      rw [Bool.and_eq_true] at h1
      rcases h1 with ⟨h1_nd, h1_c⟩
      refine ⟨decide_nodup h1_nd, ?_⟩
      cases hS : lookup_sort R0.sorts s with
      | Stuck | OutOfFuel => rw [hS] at h1_c; cases h1_c
      | Ok sDef =>
        rcases sDef with ⟨sid, stps, inv0, eq0⟩
        obtain ⟨hsEq, _⟩ := lookup_sort_eq_ok hS
        cases hC : lookup_ctor Re.ctors c with
        | Stuck | OutOfFuel => rw [hS, hC] at h1_c; cases h1_c
        | Ok cDef =>
          rcases cDef with ⟨c1, s1, fs1⟩
          cases hSk : (inferKeyAndFoFlags R0' sigs).2.1.lookup s with
          | none => rw [hS, hC, hSk] at h1_c; cases h1_c
          | some skFl =>
            cases hSf : (inferKeyAndFoFlags R0' sigs).2.2.2.lookup s with
            | none => rw [hS, hC, hSk, hSf] at h1_c; cases h1_c
            | some sfFl =>
              rw [hS, hC, hSk, hSf] at h1_c; dsimp only at h1_c
              simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists, and_assoc] at h1_c
              obtain ⟨hc1, hs1, hskLen, hsfLen, ⟨envOut, henvOut⟩, hbwd, hfsAll⟩ := h1_c
              refine ⟨stps, inv0, eq0, fs1, skFl, sfFl, envOut, by rw [hsEq], by simp [hc1, hs1],
                hSk, hSf, hskLen, hsfLen, henvOut, hbwd, ?_⟩
              intro fn F hF
              have h2 := all_mem_true hfsAll (.Param fn F) hF
              dsimp only at h2
              simp only [Bool.or_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at h2
              rcases h2 with (rfl | h2) | h2
              · exact Or.inl rfl
              · exact Or.inr (Or.inl h2)
              · exact Or.inr (Or.inr fun a ha => by simpa using all_mem_true h2 a ha)
    hfuns := by
      intro f ftps ps0 b0 hm
      have h1 := all_mem_true hfunsB (.FunDef f ftps ps0 b0) hm
      dsimp only at h1
      simp only [Bool.and_eq_true] at h1
      rcases h1 with ⟨⟨h1_nd1, h1_nd2⟩, h1_f⟩
      refine ⟨decide_nodup h1_nd1, decide_nodup h1_nd2, ?_⟩
      cases hF : lookup_fun Re.funs f with
      | Stuck | OutOfFuel => rw [hF] at h1_f; cases h1_f
      | Ok fDef =>
        rcases fDef with ⟨f1, ftps1, ps1, b1⟩
        cases hSig : sigs.lookup f with
        | none => rw [hF, hSig] at h1_f; cases h1_f
        | some sig =>
          rcases sig with ⟨psTys, retTy⟩
          cases hKf : (inferKeyAndFoFlags R0' sigs).1.lookup f with
          | none => rw [hF, hSig, hKf] at h1_f; cases h1_f
          | some fkFl =>
            cases hFf : (inferKeyAndFoFlags R0' sigs).2.2.1.lookup f with
            | none => rw [hF, hSig, hKf, hFf] at h1_f; cases h1_f
            | some ffFl =>
              rw [hF, hSig, hKf, hFf] at h1_f; dsimp only at h1_f
              simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at h1_f
              obtain ⟨hf1, hft1, hps1, hpsLen, hfkLen, hffLen, hsigTys, hmatch⟩ := h1_f
              refine ⟨b1, psTys, retTy, fkFl, ffFl, by simp [hf1, hft1, hps1], rfl, hpsLen, hKf, hFf,
                hfkLen, hffLen, ?_, ?_⟩
              · intro t ht
                exact all_mem_true hsigTys t ht
              · have hmatch' : (match checkMatchExpr { gCtx with reqK := flaggedList fkFl ftps, reqFo := flaggedList ffFl ftps }
                    (some ftps) (exprSize b0 + exprSize b1 + 20) (ps0.zip psTys) b0 b1 with
                    | .ok T => tyEqG (tySize T + tySize retTy + 1) T retTy
                    | .any => true
                    | .err => false) = true := hmatch
                cases hRes : checkMatchExpr { gCtx with reqK := flaggedList fkFl ftps, reqFo := flaggedList ffFl ftps }
                    (some ftps) (exprSize b0 + exprSize b1 + 20) (ps0.zip psTys) b0 b1 with
                | ok T =>
                  rw [hRes] at hmatch'
                  exact tyEqG_eq hmatch'
                | any => trivial
                | err => rw [hRes] at hmatch'; cases hmatch'
    hvars := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hvarsB
      refine ⟨hvarsB.1, ?_⟩
      intro x T0 y T1 hm
      have h1 := all_mem_true hvarsB.2 ((x, T0), (y, T1)) hm
      dsimp only at h1
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      exact ⟨h1.1.1, h1.1.2, h1.2⟩
    hquery := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hqueryB
      refine ⟨hqueryB.1, ?_⟩
      intro q0 q1 hm
      exact all_mem_true hqueryB.2 (q0, q1) hm
  }⟩

/-! ### Lookup preservation between `R0` and `Re` -/

lemma lookup_sort_R0_Re {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    {s : Id} {stps : List Id} {inv0 eq0 : Option Id}
    (h : lookup_sort R0.sorts s = .Ok (.Sort s stps inv0 eq0)) :
    s ≠ N.bag ∧ lookup_sort Re.sorts s = .Ok (.Sort s stps inv0 eq0) := by
  obtain ⟨_, hm⟩ := lookup_sort_eq_ok h
  have hne : s ≠ N.bag := by
    intro heq
    exact hG.nbag (heq ▸ List.mem_map.2 ⟨.Sort s stps inv0 eq0, hm, rfl⟩)
  exact ⟨hne, (hG.hsorts s stps inv0 eq0 hm).2.2⟩

lemma lookup_sort_Re_R0 {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    {s : Id} {stps : List Id} {inv1 eq1 : Option Id}
    (h : lookup_sort Re.sorts s = .Ok (.Sort s stps inv1 eq1)) :
    s = N.bag ∨ lookup_sort R0.sorts s = .Ok (.Sort s stps inv1 eq1) := by
  obtain ⟨_, hm⟩ := lookup_sort_eq_ok h
  rcases hG.hs1_sub s stps inv1 eq1 hm with rfl | ⟨stps0, si0, se0, h0⟩
  · exact Or.inl rfl
  · right
    have heq := (lookup_sort_R0_Re hG h0).2
    rw [h] at heq; cases heq
    exact h0

lemma lookup_ctor_R0_Re {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    {c s : Id} {fs0 : List Param}
    (h : lookup_ctor R0.ctors c = .Ok (.Constructor c s fs0)) :
    c ≠ N.node ∧ c ≠ N.elem ∧ c ≠ N.leaf ∧
    ∃ stps inv0 eq0 fs1 skFl sfFl envOut,
      lookup_sort R0.sorts s = .Ok (.Sort s stps inv0 eq0) ∧
      lookup_ctor Re.ctors c = .Ok (.Constructor c s fs1) ∧
      hG.skf.lookup s = some skFl ∧ hG.sff.lookup s = some sfFl ∧
      skFl.length = stps.length ∧ sfFl.length = stps.length ∧
      let ctorCtx := { hG.ctx with reqK := flaggedList skFl stps, reqFo := flaggedList sfFl stps }
      let cFuel := fs0.foldl (fun acc p => match p with | .Param _ F => acc + tySize F) 0 +
        fs1.foldl (fun acc p => match p with | .Param _ F => acc + tySize F) 0 + 50
      checkMatchParams ctorCtx (some stps) cFuel [] fs0 fs1 = some envOut ∧
      checkParamsBackwardSafe hG.backwardSafeFuns cFuel [] fs0 = true ∧
      ∀ fn F, .Param fn F ∈ fs0 →
        stps = [] ∨ substSafeTy true F = true ∨ ∀ a ∈ freeTpsTy F, a ∉ stps := by
  obtain ⟨_, hm⟩ := lookup_ctor_eq_ok h
  have h1 : c ≠ N.node := fun heq => hG.nnode (heq ▸ List.mem_map.2 ⟨.Constructor c s fs0, hm, rfl⟩)
  have h2 : c ≠ N.elem := fun heq => hG.nelem (heq ▸ List.mem_map.2 ⟨.Constructor c s fs0, hm, rfl⟩)
  have h3 : c ≠ N.leaf := fun heq => hG.nleaf (heq ▸ List.mem_map.2 ⟨.Constructor c s fs0, hm, rfl⟩)
  exact ⟨h1, h2, h3, (hG.hctors c s fs0 hm).2⟩

lemma lookup_ctor_Re_R0 {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    {c s : Id} {fs1 : List Param}
    (h : lookup_ctor Re.ctors c = .Ok (.Constructor c s fs1)) :
    c = N.node ∨ c = N.elem ∨ c = N.leaf ∨
    ∃ fs0, lookup_ctor R0.ctors c = .Ok (.Constructor c s fs0) := by
  obtain ⟨_, hm⟩ := lookup_ctor_eq_ok h
  rcases hG.hc1_sub c s fs1 hm with rfl | rfl | rfl | ⟨s0, fs0, h0⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · right; right; right
    obtain ⟨_, _, _, stps, inv0, eq0, fs1', skFl, sfFl, envOut, hs0, hc1, _⟩ :=
      lookup_ctor_R0_Re hG h0
    rw [h] at hc1; cases hc1
    exact ⟨fs0, h0⟩

lemma lookup_fun_R0_Re {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    {f : Id} {ftps ps0 : List Id} {b0 : Expr}
    (h : lookup_fun R0.funs f = .Ok (.FunDef f ftps ps0 b0)) :
    f ≠ N.get ∧ f ≠ inv ∧ f ≠ eq ∧ f ≠ hG.same ∧
    ∃ b1 psTys retTy fkFl ffFl,
      lookup_fun Re.funs f = .Ok (.FunDef f ftps ps0 b1) ∧
      hG.sigs.lookup f = some (psTys, retTy) ∧
      psTys.length = ps0.length ∧
      hG.kf.lookup f = some fkFl ∧ hG.ff.lookup f = some ffFl ∧
      fkFl.length = ftps.length ∧ ffFl.length = ftps.length ∧
      let funCtx := { hG.ctx with reqK := flaggedList fkFl ftps, reqFo := flaggedList ffFl ftps }
      (∀ t ∈ retTy :: psTys, checkR0Ty funCtx (some ftps) (tySize t + 20) [] t = true) ∧
      (match checkMatchExpr funCtx (some ftps) (exprSize b0 + exprSize b1 + 20) (ps0.zip psTys) b0 b1 with
       | .ok T => T = retTy
       | .any => True
       | .err => False) := by
  obtain ⟨_, hm⟩ := lookup_fun_eq_ok h
  have h1 : f ≠ N.get := fun heq => hG.nget (heq ▸ List.mem_map.2 ⟨.FunDef f ftps ps0 b0, hm, rfl⟩)
  have h2 : f ≠ inv := fun heq => hG.ninv (heq ▸ List.mem_map.2 ⟨.FunDef f ftps ps0 b0, hm, rfl⟩)
  have h3 : f ≠ eq := fun heq => hG.neq (heq ▸ List.mem_map.2 ⟨.FunDef f ftps ps0 b0, hm, rfl⟩)
  have h4 : f ≠ hG.same := fun heq => hG.nsame (heq ▸ List.mem_map.2 ⟨.FunDef f ftps ps0 b0, hm, rfl⟩)
  exact ⟨h1, h2, h3, h4, (hG.hfuns f ftps ps0 b0 hm).2.2⟩

lemma lookup_fun_Re_R0 {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    {f : Id} {ftps ps1 : List Id} {b1' : Expr}
    (h : lookup_fun Re.funs f = .Ok (.FunDef f ftps ps1 b1')) :
    f = N.get ∨ f = inv ∨ f = eq ∨ f = hG.same ∨
    ∃ b0, lookup_fun R0.funs f = .Ok (.FunDef f ftps ps1 b0) := by
  obtain ⟨_, hm⟩ := lookup_fun_eq_ok h
  rcases hG.hf1_sub f ftps ps1 b1' hm with rfl | rfl | rfl | rfl | ⟨tps0, ps0, b0, h0⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · right; right; right; right
    obtain ⟨_, _, _, _, b1'', psTys, retTy, fkFl, ffFl, hf1, _⟩ := lookup_fun_R0_Re hG h0
    rw [h] at hf1; cases hf1
    exact ⟨b0, h0⟩

lemma sort_equality_R0_Re {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re) {c : Id}
    (hc : c ≠ N.node ∧ c ≠ N.elem ∧ c ≠ N.leaf) :
    sort_equality R0.program c = sort_equality Re.program c := by
  simp only [InputRead.program, sort_equality]
  cases hc0 : lookup_ctor R0.ctors c with
  | Stuck | OutOfFuel =>
    cases hc1 : lookup_ctor Re.ctors c with
    | Stuck | OutOfFuel => rfl
    | Ok cDef1 =>
      rcases cDef1 with ⟨c1, s1, fs1⟩
      obtain ⟨rfl, _⟩ := lookup_ctor_eq_ok hc1
      rcases lookup_ctor_Re_R0 hG hc1 with rfl | rfl | rfl | ⟨fs0, h0⟩
      · exact absurd rfl hc.1
      · exact absurd rfl hc.2.1
      · exact absurd rfl hc.2.2
      · rw [h0] at hc0; cases hc0
  | Ok cDef0 =>
    rcases cDef0 with ⟨c', s, fs0⟩
    obtain ⟨rfl, _⟩ := lookup_ctor_eq_ok hc0
    obtain ⟨_, _, _, stps, inv0, eq0, fs1, _, _, _, hs0, hc1, _⟩ := lookup_ctor_R0_Re hG hc0
    obtain ⟨_, hs1⟩ := lookup_sort_R0_Re hG hs0
    simp only [hc1, hs0, hs1]

/-! ### Layer 2: Key Types, `KeyVal`, `KeyEq`, and Bag Decoding (`decodeBag`) -/

lemma zip_map_erase (tps : List Id) (ts : List Ty) :
    (tps.zip ts).map (fun (a, t) => (a, erase t)) = tps.zip (erase_all ts) := by
  induction tps generalizing ts with
  | nil => simp
  | cons a tps ih =>
    cases ts with
    | nil => simp
    | cons t ts => simp [erase_all, ih]

mutual
lemma erase_substTyG_of_noBagKeyTy (sorts : Id → Option (List Id)) (σ : List (Id × Ty)) :
    ∀ T : Ty, noBagKeyTy sorts T = true →
      erase (substTyG σ T) = substTyG (σ.map fun (a, t) => (a, erase t)) T
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .RoundingModeType, _ | .BVType _ _, _ | .FPType _ _, _ => rfl
  | .TypeParameter a, _ => by
    simp only [substTyG]
    induction σ with
    | nil => simp [erase]
    | cons kv rest ih =>
      rcases kv with ⟨k, v⟩
      simp only [List.map_cons, List.lookup]
      split
      · rfl
      · exact ih
  | .TupleType ts, hNT => by
    simp only [noBagKeyTy] at hNT
    simp only [substTyG, erase]
    rw [substTysG_eq_map, substTysG_eq_map, erase_substTysG_of_noBagKeyTys sorts σ ts hNT]
  | .ADTType s args, hNT => by
    simp only [noBagKeyTy] at hNT
    split at hNT
    · simp only [Bool.and_eq_true] at hNT
      simp only [substTyG, erase]
      rw [substTysG_eq_map, substTysG_eq_map, erase_substTysG_of_noBagKeyTys sorts σ args hNT.2]
    · cases hNT
  | .SetType _, hNT | .BagType _, hNT | .MapType _ _, hNT | .FunctionType _ _, hNT
  | .RefinementType _ _ _, hNT | .PropType, hNT | .PiType _ _, hNT | .SigmaType _ _, hNT => by
    simp [noBagKeyTy] at hNT

lemma erase_substTysG_of_noBagKeyTys (sorts : Id → Option (List Id)) (σ : List (Id × Ty)) :
    ∀ Ts : List Ty, noBagKeyTys sorts Ts = true →
      erase_all (Ts.map (substTyG σ)) = Ts.map (substTyG (σ.map fun (a, t) => (a, erase t)))
  | [], _ => rfl
  | T :: Ts, hTs => by
    simp only [noBagKeyTys, Bool.and_eq_true] at hTs
    simp only [List.map_cons, erase_all, List.cons.injEq]
    exact ⟨erase_substTyG_of_noBagKeyTy sorts σ T hTs.1,
      erase_substTysG_of_noBagKeyTys sorts σ Ts hTs.2⟩
end

lemma erase_all_length (ts : List Ty) : (erase_all ts).length = ts.length := by
  induction ts with
  | nil => rfl
  | cons _ _ ih => simp [erase_all, ih]

lemma keyVal_of_has_type_erase_gen {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    {cs1 : List Constructor} {ss1 : List ADTSort} {bagSort : Id} {sorts : List (Id × List Id)}
    (hK : keySortsCheck (ctorsOf P) cs1 (sortsOf P) ss1 bagSort sorts = true) :
    ∀ (k m j : Nat) (v : Value) (T : Ty) (env : Env),
      sizeOf v < k → sizeOf (env_types env) < m → sizeOf (O.resolve (env_types env) T) < j →
      noBagKeyTy (lookupSortKey sorts) (erase (O.resolve (env_types env) T)) = true →
      O.has_type P env v T = true →
      KeyVal (ctorsOf P) (sortsOf P) (erase (O.resolve (env_types env) T)) v := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ihk =>
    intro m
    induction m using Nat.strongRecOn with
    | _ m ihm =>
      intro j
      induction j using Nat.strongRecOn with
      | _ j ihj =>
        intro v T env hk hm hj hNT ht
        cases T
        case TypeParameter a =>
          cases hl : lookup_type (env_types env) a with
          | none =>
            rw [hO.resolve] at hNT ⊢; dsimp only at hNT ⊢; rw [hl] at hNT ⊢; dsimp only at hNT ⊢
            have ht' := wf_has_type_rhs hTW ht
            dsimp only [Oracle.rhsWith, Oracle.answer] at ht'
            simp only [hl] at ht'
            cases v <;> simp at ht'
            exact .tparam a _
          | some b =>
            cases b with
            | TypeBinding y u uenv =>
              rw [hO.resolve] at hNT hj ⊢; dsimp only at hNT hj ⊢; rw [hl] at hNT hj ⊢; dsimp only at hNT hj ⊢
              have ht' := wf_has_type_rhs hTW ht
              dsimp only [Oracle.rhsWith, Oracle.answer] at ht'
              simp only [hl] at ht'
              have hsz := Inox.Encoded.lookup_type_size hl
              exact ihm (sizeOf uenv + 1) (by omega) (sizeOf (O.resolve uenv u) + 1)
                v u (.Env uenv []) hk (Nat.lt_succ_self _) (Nat.lt_succ_self _) hNT ht'
        case RefinementType x b p =>
          rw [hO.resolve] at hNT hj ⊢; dsimp only at hNT hj ⊢
          simp only [erase] at hNT ⊢
          have ht' := wf_has_type_rhs hTW ht
          dsimp only [Oracle.rhsWith, Oracle.answer] at ht'
          rw [Bool.and_eq_true] at ht'
          simp only [Ty.RefinementType.sizeOf_spec] at hj
          exact ihj (sizeOf (O.resolve (env_types env) b) + 1) (by omega)
            v b env hk hm (Nat.lt_succ_self _) hNT ht'.1
        case IntegerType =>
          rw [hO.resolve] at hNT ⊢
          have ht' := wf_has_type_rhs hTW ht
          cases v <;> simp [Oracle.rhsWith, Inox.Semantics.prim_has_type] at ht'
          exact .int _
        case BooleanType =>
          rw [hO.resolve] at hNT ⊢
          have ht' := wf_has_type_rhs hTW ht
          cases v <;> simp [Oracle.rhsWith, Inox.Semantics.prim_has_type] at ht'
          exact .bool _
        case UnitType =>
          rw [hO.resolve] at hNT ⊢
          have ht' := wf_has_type_rhs hTW ht
          cases v <;> simp [Oracle.rhsWith, Inox.Semantics.prim_has_type] at ht'
          exact .unit
        case CharType =>
          rw [hO.resolve] at hNT ⊢
          have ht' := wf_has_type_rhs hTW ht
          cases v <;> simp [Oracle.rhsWith, Inox.Semantics.prim_has_type, decide_eq_true_eq] at ht'
          exact .char ht'
        case RealType =>
          rw [hO.resolve] at hNT ⊢
          have ht' := wf_has_type_rhs hTW ht
          cases v <;> simp [Oracle.rhsWith, Inox.Semantics.prim_has_type, decide_eq_true_eq] at ht'
          exact .real ht'.1 ht'.2
        case StringType =>
          rw [hO.resolve] at hNT ⊢
          have ht' := wf_has_type_rhs hTW ht
          cases v <;> simp [Oracle.rhsWith, Inox.Semantics.prim_has_type] at ht'
          exact .str ht'
        case BVType s w =>
          rw [hO.resolve] at hNT ⊢
          simp only [erase, noBagKeyTy, decide_eq_true_eq] at hNT
          have ht' := wf_has_type_rhs hTW ht
          cases v <;> simp [Oracle.rhsWith, Inox.Semantics.prim_has_type] at ht'
          rcases ht' with ⟨⟨rfl, rfl⟩, hx1, hx2⟩
          exact .bv hNT ⟨hx1, hx2⟩
        case FPType e s =>
          rw [hO.resolve] at hNT ⊢
          simp only [erase, noBagKeyTy, decide_eq_true_eq] at hNT
          have ht' := wf_has_type_rhs hTW ht
          cases v <;> simp [Oracle.rhsWith, Inox.Semantics.prim_has_type] at ht'
          rcases ht' with ⟨⟨he, hs⟩, ⟨hx1, hx2⟩, hx3⟩
          subst he hs
          exact .fp hNT ⟨hx1, hx2, hx3⟩
        case RoundingModeType =>
          rw [hO.resolve] at hNT ⊢
          have ht' := wf_has_type_rhs hTW ht
          cases v <;> simp [Oracle.rhsWith, Inox.Semantics.prim_has_type] at ht'
          exact .rm _
        case TupleType Ts =>
          rw [hO.resolve] at hNT ⊢; dsimp only at hNT ⊢
          cases v with
          | TupleV vs =>
            simp only [erase, noBagKeyTy] at hNT ⊢
            have ht' := wf_has_type_rhs hTW ht
            dsimp only [Oracle.rhsWith, Oracle.answer] at ht'
            have hsz : ∀ w ∈ vs, sizeOf w + 1 < k := fun w hmem => by
              have := List.sizeOf_lt_of_mem hmem
              simp only [Value.TupleV.sizeOf_spec] at hk
              omega
            refine .tuple ?_
            suffices hgen : ∀ (Us : List Ty) (ws : List Value),
                noBagKeyTys (lookupSortKey sorts) (erase_all (O.resolve_all (env_types env) Us)) = true →
                O.have_types P env ws Us = true →
                (∀ w ∈ ws, sizeOf w + 1 < k) →
                KeyVals (ctorsOf P) (sortsOf P) (erase_all (O.resolve_all (env_types env) Us)) ws from
              hgen Ts vs hNT ht' hsz
            intro Us
            induction Us with
            | nil =>
              intro ws _ hht _
              cases ws with
              | nil => rw [hO.resolve_all]; exact .nil
              | cons w ws =>
                have hht := wf_have_types_rhs hTW hht
                simp [Oracle.rhsWith] at hht
            | cons U Us ihTs =>
              intro ws hNT' hht hsz'
              cases ws with
              | nil =>
                have hht := wf_have_types_rhs hTW hht
                simp [Oracle.rhsWith] at hht
              | cons w ws =>
                have hht := wf_have_types_rhs hTW hht
                dsimp only [Oracle.rhsWith, Oracle.answer] at hht
                rw [Bool.and_eq_true] at hht
                rw [hO.resolve_all] at hNT' ⊢
                simp only [erase_all, noBagKeyTys, Bool.and_eq_true] at hNT' ⊢
                have hkv := ihk (sizeOf w + 1) (hsz' w List.mem_cons_self)
                  (sizeOf (env_types env) + 1) (sizeOf (O.resolve (env_types env) U) + 1) w U env
                  (Nat.lt_succ_self _) (Nat.lt_succ_self _) (Nat.lt_succ_self _) hNT'.1 hht.1
                exact .cons hkv (ihTs ws hNT'.2 hht.2 (fun x hx => hsz' x (List.mem_cons_of_mem _ hx)))
          | _ =>
            have ht' := wf_has_type_rhs hTW ht
            dsimp only [Oracle.rhsWith, Oracle.answer] at ht'
            cases ht'
        case ADTType s args =>
          rw [hO.resolve] at hNT ⊢; dsimp only at hNT ⊢
          simp only [erase, noBagKeyTy] at hNT ⊢
          cases hs_lkp : lookupSortKey sorts s with
          | none => simp [hs_lkp] at hNT
          | some tps =>
            simp only [hs_lkp, Bool.and_eq_true, beq_iff_eq, erase_all_length] at hNT
            obtain ⟨hlen_tps, hNT_args⟩ := hNT
            obtain ⟨_, hnd_tps, ⟨hs0_lkp, _⟩, hc_all, _⟩ := keySortsCheck_lookup hK hs_lkp
            cases v with
            | ADTV c vtps vs =>
              rcases P with ⟨fns, cs, ss, is, eqp, ftp⟩
              simp only [ctorsOf, sortsOf] at hs0_lkp hc_all hO hTW ⊢
              have ht' := wf_has_type_rhs hTW ht
              dsimp only [Oracle.rhsWith, Oracle.answer] at ht'
              simp only [hs0_lkp] at ht'
              split at ht'
              · next c1 s2 fields hc_lkp =>
                simp only [Bool.and_eq_true, decide_eq_true_eq] at ht'
                obtain ⟨⟨hs_eq, hvtps⟩, ⟨hparams_bool, _⟩⟩ := ht'
                subst s2
                obtain ⟨hmem_c, _, _, hc1_eq⟩ := Inox.Simplified.lookup_ctor_mem hc_lkp
                cases hc1_eq
                obtain ⟨hc0_exact, _, hfs_all⟩ := hc_all c s fields hmem_c rfl
                have hlen_args : tps.length = args.length := by
                  simpa [resolve_all_length hO (env_types env) args] using hlen_tps.symm
                have hσ_nt : ∀ a t, (a, t) ∈ tps.zip (erase_all (O.resolve_all (env_types env) args)) →
                    noBagKeyTy (lookupSortKey sorts) t = true := by
                  intro a t hat
                  have ht_mem : t ∈ erase_all (O.resolve_all (env_types env) args) := (List.of_mem_zip hat).2
                  rw [noBagKeyTys_eq_all (lookupSortKey sorts), List.all_eq_true] at hNT_args
                  exact hNT_args t ht_mem
                have hsz : ∀ w ∈ vs, sizeOf w < sizeOf (Value.ADTV c vtps vs) :=
                  fun w hw_mem => by
                    have := List.sizeOf_lt_of_mem hw_mem
                    simp only [Value.ADTV.sizeOf_spec]
                    omega
                have h_er_idem : erase_all (erase_all (O.resolve_all (env_types env) args)) =
                    erase_all (O.resolve_all (env_types env) args) :=
                  noBagKeyTys_erase (lookupSortKey sorts) _ hNT_args
                rw [hvtps]
                refine .adt hc0_exact hs0_lkp (by simpa [erase_all_length, resolve_all_length] using hlen_tps.symm) ?_ h_er_idem
                have hfields : ∀ f F, Param.Param f F ∈ fields →
                    noBagKeyTy (lookupSortKey sorts) F = true ∧ boundTps tps F = true := fun f F hf =>
                  ⟨(hfs_all f F hf).1, (hfs_all f F hf).2.1⟩
                suffices hgen : ∀ (fs0 : List Param) (bvars : List Binding) (ws : List Value),
                    (∀ f F, Param.Param f F ∈ fs0 →
                      noBagKeyTy (lookupSortKey sorts) F = true ∧ boundTps tps F = true) →
                    (∀ w ∈ ws, sizeOf w < sizeOf (Value.ADTV c vtps vs)) →
                    O.params_have_types ⟨fns, cs, ss, is, eqp, ftp⟩
                      (.Env (bind_types tps args (env_types env)) bvars) ws fs0 = true →
                    KeyVals cs ss (fs0.map (fun p => match p with
                      | .Param _ F => substTyG (tps.zip (erase_all (O.resolve_all (env_types env) args))) F)) ws by
                  exact hgen fields [] vs hfields hsz hparams_bool
                intro fs0
                induction fs0 with
                | nil =>
                  intro bvars ws _ _ hdp
                  cases ws with
                  | nil => exact .nil
                  | cons w rest =>
                    have hdp := wf_params_rhs hTW hdp
                    simp [Oracle.rhsWith] at hdp
                | cons p rest ihf =>
                  intro bvars ws hfp hwsz hdp
                  cases p with
                  | Param fn FT =>
                    cases ws with
                    | nil =>
                      have hdp := wf_params_rhs hTW hdp
                      simp [Oracle.rhsWith] at hdp
                    | cons w rest_w =>
                      have hdp := wf_params_rhs hTW hdp
                      dsimp only [Oracle.rhsWith, Oracle.answer] at hdp
                      rw [Bool.and_eq_true] at hdp
                      have hFT := hfp fn FT List.mem_cons_self
                      have hres := resolve_bind_boundTps hO tps args (env_types env) hnd_tps hlen_args FT hFT.2
                      have her_FT : erase (substTyG (tps.zip (O.resolve_all (env_types env) args)) FT) =
                          substTyG (tps.zip (erase_all (O.resolve_all (env_types env) args))) FT := by
                        rw [erase_substTyG_of_noBagKeyTy (lookupSortKey sorts) _ FT hFT.1, zip_map_erase]
                      have hNT_FT : noBagKeyTy (lookupSortKey sorts)
                          (substTyG (tps.zip (erase_all (O.resolve_all (env_types env) args))) FT) = true :=
                        noBagKeyTy_subst (lookupSortKey sorts) _ hσ_nt FT hFT.1
                      have hres' : O.resolve (env_types (.Env (bind_types tps args (env_types env)) bvars)) FT =
                          substTyG (tps.zip (O.resolve_all (env_types env) args)) FT := hres
                      have hkv := ihk (sizeOf w + 1) (by have := hwsz w List.mem_cons_self; omega)
                        (sizeOf (bind_types tps args (env_types env)) + 1)
                        (sizeOf (O.resolve (bind_types tps args (env_types env)) FT) + 1)
                        w FT (.Env (bind_types tps args (env_types env)) bvars)
                        (Nat.lt_succ_self _) (Nat.lt_succ_self _) (Nat.lt_succ_self _)
                        (by rw [hres', her_FT]; exact hNT_FT)
                        hdp.1
                      simp only [ctorsOf, sortsOf] at hkv
                      rw [hres', her_FT] at hkv
                      have hdp2 := hdp.2
                      simp only [env_bind, env_types] at hdp2
                      exact .cons hkv (ihf (.Binding fn w :: bvars) rest_w
                        (fun g G hg => hfp g G (List.mem_cons_of_mem _ hg))
                        (fun x hx => hwsz x (List.mem_cons_of_mem _ hx))
                        hdp2)
              · simp at ht'
            | _ =>
              have ht' := wf_has_type_rhs hTW ht
              cases P
              dsimp only [Oracle.rhsWith, Oracle.answer] at ht'
              simp at ht'
        case SigmaType ps u =>
          rw [hO.resolve] at hNT ⊢; dsimp only at hNT ⊢
          simp only [erase, noBagKeyTy] at hNT ⊢
          cases v with
          | TupleV vs =>
            have ht' := wf_has_type_rhs hTW ht
            dsimp only [Oracle.rhsWith, Oracle.answer] at ht'
            have hsz : ∀ w ∈ vs, sizeOf w + 1 < k := fun w hw_mem => by
              have := List.sizeOf_lt_of_mem hw_mem
              simp only [Value.TupleV.sizeOf_spec] at hk
              omega
            refine .tuple ?_
            suffices hgen : ∀ (qs : List Param) (e : Env) (ws : List Value),
                env_types e = env_types env →
                noBagKeyTys (lookupSortKey sorts) (append_types (erase_params (O.resolve_params (env_types env) qs)) [erase (O.resolve (env_types env) u)]) = true →
                (∀ w ∈ ws, sizeOf w + 1 < k) →
                O.sigma_has_type P e ws qs u = true →
                KeyVals (ctorsOf P) (sortsOf P) (append_types (erase_params (O.resolve_params (env_types env) qs)) [erase (O.resolve (env_types env) u)]) ws from
              hgen ps env vs rfl hNT hsz ht'
            intro qs
            induction qs with
            | nil =>
              intro e ws het hNT' hwsz hs
              have hs' : O.rhsWith O.answer (.sigma_has_type P e ws [] u) = true :=
                (hTW.answer (hTW.wf (q := .sigma_has_type P e ws [] u) hs)).symm.trans hs
              dsimp only [Oracle.rhsWith, Oracle.answer] at hs'
              cases ws with
              | nil => simp at hs'
              | cons w rest =>
                cases rest with
                | cons _ _ => simp at hs'
                | nil =>
                  rw [hO.resolve_params] at hNT' ⊢
                  simp only [erase_params, append_types, noBagKeyTys, Bool.and_eq_true, Bool.and_true] at hNT' ⊢
                  have hkv := ihk (sizeOf w + 1) (hwsz w List.mem_cons_self)
                    (sizeOf (env_types e) + 1) (sizeOf (O.resolve (env_types e) u) + 1)
                    w u e (Nat.lt_succ_self _) (Nat.lt_succ_self _) (Nat.lt_succ_self _)
                    (by rw [het]; exact hNT') hs'
                  rw [het] at hkv
                  exact .cons hkv .nil
            | cons q qs ihq =>
              intro e ws het hNT' hwsz hs
              rcases q with ⟨x, t⟩
              have hs' : O.rhsWith O.answer (.sigma_has_type P e ws (.Param x t :: qs) u) = true :=
                (hTW.answer (hTW.wf (q := .sigma_has_type P e ws (.Param x t :: qs) u) hs)).symm.trans hs
              dsimp only [Oracle.rhsWith, Oracle.answer] at hs'
              cases ws with
              | nil => simp at hs'
              | cons w rest =>
                rw [Bool.and_eq_true] at hs'
                rw [hO.resolve_params] at hNT' ⊢
                simp only [erase_params, append_types, noBagKeyTys, Bool.and_eq_true] at hNT' ⊢
                have hkv := ihk (sizeOf w + 1) (hwsz w List.mem_cons_self)
                  (sizeOf (env_types e) + 1) (sizeOf (O.resolve (env_types e) t) + 1)
                  w t e (Nat.lt_succ_self _) (Nat.lt_succ_self _) (Nat.lt_succ_self _)
                  (by rw [het]; exact hNT'.1) hs'.1
                rw [het] at hkv
                rcases e with ⟨etys, evars⟩
                exact .cons hkv (ihq (env_bind (.Env etys evars) x w) rest het hNT'.2
                  (fun v' hv' => hwsz v' (List.mem_cons_of_mem _ hv')) hs'.2)
          | _ =>
            have ht' := wf_has_type_rhs hTW ht
            simp [Oracle.rhsWith] at ht'
        all_goals (rw [hO.resolve] at hNT; simp [erase, noBagKeyTy] at hNT)

lemma keyVal_of_has_type_erase {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    {cs1 : List Constructor} {ss1 : List ADTSort} {bagSort : Id} {sorts : List (Id × List Id)}
    (hK : keySortsCheck (ctorsOf P) cs1 (sortsOf P) ss1 bagSort sorts = true)
    {v : Value} {T : Ty} {env : Env}
    (hNT : noBagKeyTy (lookupSortKey sorts) (erase (O.resolve (env_types env) T)) = true)
    (ht : O.has_type P env v T = true) :
    KeyVal (ctorsOf P) (sortsOf P) (erase (O.resolve (env_types env) T)) v :=
  keyVal_of_has_type_erase_gen hO hTW hK _ _ _ v T env
    (Nat.lt_succ_self _) (Nat.lt_succ_self _) (Nat.lt_succ_self _) hNT ht

lemma keySortsCheck_lookup_rev {cs0 cs1 : List Constructor} {ss0 ss1 : List ADTSort} {bagSort : Id}
    {sorts : List (Id × List Id)}
    (hK : keySortsCheck cs0 cs1 ss0 ss1 bagSort sorts = true)
    {s : Id} {tps : List Id} (hsl : lookupSortKey sorts s = some tps) :
    ∀ c fs, lookup_ctor cs1 c = .Ok (.Constructor c s fs) →
      lookup_ctor cs0 c = .Ok (.Constructor c s fs) ∧
      ∀ fn F, .Param fn F ∈ fs → noBagKeyTy (lookupSortKey sorts) F = true ∧ boundTps tps F = true := by
  obtain ⟨_, _, ⟨_, hs1⟩, hcs0, hcs1⟩ := keySortsCheck_lookup hK hsl
  intro c fs hl1
  obtain ⟨fs0, h0⟩ := hcs1 c c s fs hl1 rfl
  obtain ⟨_, hm0⟩ := lookup_ctor_eq_ok h0
  obtain ⟨hl0, hl1', hfs⟩ := hcs0 c s fs0 hm0 rfl
  rw [hl1] at hl1'; cases hl1'
  exact ⟨hl0, fun fn F hF => ⟨(hfs fn F hF).1, (hfs fn F hF).2.1⟩⟩

mutual
lemma keyVal_P1_to_P0 {cs0 cs1 : List Constructor} {ss0 ss1 : List ADTSort} {bagSort : Id}
    {sorts : List (Id × List Id)}
    (hK : keySortsCheck cs0 cs1 ss0 ss1 bagSort sorts = true) :
    ∀ {T : Ty} {v : Value}, noBagKeyTy (lookupSortKey sorts) T = true →
      KeyVal cs1 ss1 T v → KeyVal cs0 ss0 T v
  | .IntegerType, _, _, .int i => .int i
  | .BooleanType, _, _, .bool b => .bool b
  | .UnitType, _, _, .unit => .unit
  | .CharType, _, _, .char h => .char h
  | .RealType, _, _, .real h0 hg => .real h0 hg
  | .StringType, _, _, .str h => .str h
  | .BVType _ _, _, _, .bv hw hx => .bv hw hx
  | .FPType _ _, _, _, .fp hes hx => .fp hes hx
  | .RoundingModeType, _, _, .rm m => .rm m
  | .TypeParameter _, _, _, .tparam a i => .tparam a i
  | .TupleType Ts, _, hT, .tuple hvs => by
    simp only [noBagKeyTy] at hT
    exact .tuple (keyVals_P1_to_P0 hK hT hvs)
  | .ADTType s args, _, hT, .adt (fs := fs) (tparams := tps0) hc hs hl hvs her => by
    simp only [noBagKeyTy] at hT
    split at hT
    · next tps hsl =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hT
      obtain ⟨_, _, ⟨hs0, hs1⟩, _, _⟩ := keySortsCheck_lookup hK hsl
      rw [hs1] at hs
      have htps : tps0 = tps := by cases hs; rfl
      rw [htps] at hl hvs
      obtain ⟨hc0, hfs⟩ := keySortsCheck_lookup_rev hK hsl _ fs hc
      have hargs : ∀ a t, (a, t) ∈ tps.zip args → noBagKeyTy (lookupSortKey sorts) t = true := by
        intro a t hat
        have ht : t ∈ args := (List.of_mem_zip hat).2
        rw [noBagKeyTys_eq_all (lookupSortKey sorts), List.all_eq_true] at hT
        exact hT.2 t ht
      refine .adt hc0 hs0 hl ?_ her
      refine keyVals_P1_to_P0 hK ?_ hvs
      clear hvs hc hc0
      induction fs with
      | nil => rfl
      | cons p fs ih =>
        cases p with
        | Param fn F =>
          simp only [List.map, noBagKeyTys, Bool.and_eq_true]
          exact ⟨noBagKeyTy_subst (lookupSortKey sorts) _ hargs F (hfs fn F List.mem_cons_self).1,
            ih (fun g G hg => hfs g G (List.mem_cons_of_mem _ hg))⟩
    · cases hT

lemma keyVals_P1_to_P0 {cs0 cs1 : List Constructor} {ss0 ss1 : List ADTSort} {bagSort : Id}
    {sorts : List (Id × List Id)}
    (hK : keySortsCheck cs0 cs1 ss0 ss1 bagSort sorts = true) :
    ∀ {Ts : List Ty} {vs : List Value}, noBagKeyTys (lookupSortKey sorts) Ts = true →
      KeyVals cs1 ss1 Ts vs → KeyVals cs0 ss0 Ts vs
  | [], [], _, .nil => .nil
  | T :: Ts, v :: vs, hTs, .cons hv hvs => by
    simp only [noBagKeyTys, Bool.and_eq_true] at hTs
    exact .cons (keyVal_P1_to_P0 hK hTs.1 hv) (keyVals_P1_to_P0 hK hTs.2 hvs)
end

lemma keyVal_P0_iff_P1 {cs0 cs1 : List Constructor} {ss0 ss1 : List ADTSort} {bagSort : Id}
    {sorts : List (Id × List Id)}
    (hK : keySortsCheck cs0 cs1 ss0 ss1 bagSort sorts = true)
    {T : Ty} {v : Value} (hNT : noBagKeyTy (lookupSortKey sorts) T = true) :
    KeyVal cs0 ss0 T v ↔ KeyVal cs1 ss1 T v :=
  ⟨keyVal_transfer hK hNT, keyVal_P1_to_P0 hK hNT⟩

lemma keySortsCheck_symm {cs0 cs1 : List Constructor} {ss0 ss1 : List ADTSort}
    {bagSort : Id} {sorts : List (Id × List Id)}
    (hnd1 : (cs1.map fun | .Constructor c _ _ => c).Nodup)
    (hK : keySortsCheck cs0 cs1 ss0 ss1 bagSort sorts = true) :
    keySortsCheck cs1 cs0 ss1 ss0 bagSort sorts = true := by
  rw [keySortsCheck, List.all_eq_true]
  intro p hmem
  rcases p with ⟨s, tps⟩
  have h1 := all_mem_true (by rw [← keySortsCheck]; exact hK) (s, tps) hmem
  dsimp only at h1 ⊢
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, and_assoc] at h1 ⊢
  obtain ⟨hne, hnd_tps, hss, hcs0, hcs1⟩ := h1
  refine ⟨hne, hnd_tps, ?_, ?_, ?_⟩
  · cases h0 : lookup_sort ss0 s with
    | Stuck | OutOfFuel => rw [h0] at hss; simp at hss
    | Ok sd0 =>
      rcases sd0 with ⟨s0, tps0, inv0, eq0⟩
      cases h1 : lookup_sort ss1 s with
      | Stuck | OutOfFuel => rw [h0, h1] at hss; simp at hss
      | Ok sd1 =>
        rcases sd1 with ⟨s1, tps1, inv1, eq1⟩
        cases inv0 <;> cases eq0 <;> cases inv1 <;> cases eq1 <;> try (rw [h0, h1] at hss; simp at hss)
        dsimp only
        simp only [and_assoc] at hss
        obtain ⟨hs0, hs1, ht0, ht1⟩ := hss
        simp [hs0, hs1, ht0, ht1]
  · rw [List.all_eq_true]
    intro c1 hc1
    rcases c1 with ⟨c, s1, fs1⟩
    dsimp only
    rw [Bool.or_eq_true, bne_iff_ne]
    by_cases hs1 : s1 ≠ s
    · exact Or.inl hs1
    · right
      have hss1 : s1 = s := Classical.byContradiction hs1
      subst s1
      have hc1_lkp : lookup_ctor cs1 c = .Ok (.Constructor c s fs1) := mem_lookup_ctor hnd1 hc1
      have h2 := all_mem_true hcs1 (.Constructor c s fs1) hc1
      dsimp only at h2
      rw [hc1_lkp] at h2; dsimp only at h2
      simp only [Bool.or_eq_true, bne_iff_ne] at h2
      rcases h2 with hne' | h0_match
      · exact absurd rfl hne'
      · cases hc0_lkp : lookup_ctor cs0 c with
        | Stuck | OutOfFuel => rw [hc0_lkp] at h0_match; simp at h0_match
        | Ok cd0 =>
          rcases cd0 with ⟨c0', s0', fs0'⟩
          rw [hc0_lkp] at h0_match; dsimp only at h0_match
          simp only [beq_iff_eq] at h0_match
          subst s0'
          obtain ⟨hc0_eq, hm0⟩ := lookup_ctor_eq_ok hc0_lkp
          subst c0'
          have h3 := all_mem_true hcs0 (.Constructor c s fs0') hm0
          dsimp only at h3
          simp only [Bool.or_eq_true, bne_iff_ne] at h3
          rcases h3 with hne0 | hmatch
          · exact absurd rfl hne0
          · cases hL0 : lookup_ctor cs0 c with
            | Stuck | OutOfFuel => rw [hL0] at hmatch; simp at hmatch
            | Ok d0 =>
              cases hL1 : lookup_ctor cs1 c with
              | Stuck | OutOfFuel => rw [hL0, hL1] at hmatch; simp at hmatch
              | Ok d1 =>
                rcases d0 with ⟨c0'', s0'', ps0⟩
                rcases d1 with ⟨c1'', s1'', ps1⟩
                rw [hL0, hL1] at hmatch; dsimp only at hmatch
                rw [hL1] at hc1_lkp; cases hc1_lkp
                simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hmatch
                obtain ⟨hc0_i, hc1_i, hs0_i, hs1_i, hpe0, hpe1, hfsAll⟩ := hmatch
                have hps0_eq : fs0' = fs1 :=
                  (allEq_eq (fun _ _ _ h => paramEqG_eq h) hpe1).symm
                subst fs0'
                simp [hpe0, hpe1, hfsAll]
  · rw [List.all_eq_true]
    intro c0 hc0
    rcases c0 with ⟨c, s0, fs0⟩
    dsimp only
    cases hL0 : lookup_ctor cs0 c with
    | Stuck | OutOfFuel => rfl
    | Ok d0 =>
      rcases d0 with ⟨c0', s0', fs0'⟩
      dsimp only
      rw [Bool.or_eq_true, bne_iff_ne]
      by_cases hs0' : s0' ≠ s
      · exact Or.inl hs0'
      · right
        have hs_eq : s0' = s := Classical.byContradiction hs0'
        subst s0'
        obtain ⟨hc0_eq, hm0⟩ := lookup_ctor_eq_ok hL0
        subst c0'
        have h3 := all_mem_true hcs0 (.Constructor c s fs0') hm0
        dsimp only at h3
        simp only [Bool.or_eq_true, bne_iff_ne] at h3
        rcases h3 with hne0 | hmatch
        · exact absurd rfl hne0
        · rw [hL0] at hmatch
          cases hL1 : lookup_ctor cs1 c with
          | Stuck | OutOfFuel => rw [hL1] at hmatch; simp at hmatch
          | Ok d1 =>
            rcases d1 with ⟨c1', s1', fs1'⟩
            rw [hL1] at hmatch
            simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hmatch
            obtain ⟨_, _, _, hs1_eq, _, _, _⟩ := hmatch
            simp [hs1_eq]

lemma inv_elem_nonneg {O : Oracle} (hO : O.Sound) {P : Program} {N : BagNames} {inv bi eq : Id}
    (hN : N.Distinct) (hP : HasBags N P) (hS : HasSort N inv bi eq P)
    (tps : List Ty) (tenv : List TypeBinding) (tv : List Ty) (k : Value) (n : Int)
    (hinv : O.invariant_holds P inv tps tenv (.ADTV N.elem tv [k, .IntV n]) = true) :
    0 ≤ n := by
  by_contra hlt
  have hlt' : n < 0 := Int.not_le.1 hlt
  cases P with
  | Program fs cs ss is eqs ftp =>
    have hdet : O.Det (Question.invariant_holds ⟨fs, cs, ss, is, eqs, ftp⟩ inv tps tenv
        (.ADTV N.elem tv [k, .IntV n])) false := by
      refine Oracle.Det.step fun qa _ => ?_
      simp only [Oracle.rhsWith, decide_eq_false_iff_not]
      rintro ⟨fuel, r, hr⟩
      obtain ⟨hinv_f, -, -⟩ := hS
      obtain ⟨-, -, helem⟩ := hP
      by_cases hfl : fuel ≤ 0
      · simp [call_with, hfl] at hr
      · rw [call_with, dite_eq_right_of_eq_false (eq_false hfl)] at hr
        simp [hinv_f, bind_all, invBody, eval_with, eval_or_with, eval_bool_with,
          lookup_var, env_vars, helem, select_field, hN.key_value,
          arith_le, arith_lt, decide_eq_true hlt'] at hr
        rcases hr with ⟨rfl, hvh⟩
        cases hvh
    have hff := hO.det hdet
    dsimp only [Oracle.answer] at hff
    rw [hff] at hinv
    cases hinv

lemma enc_elem_val {O : Oracle} {P : Program} {N : BagNames} {K : Value → Prop}
    (hE : KeyEq O P K valEq) {k : Value} (hk : K k) {n : Int} (hn : 0 ≤ n) (tps : List Ty) :
    Canon valEq K (if 0 < n then [.BagEntry k n] else []) ∧
    Enc O P N K valEq (if 0 < n then [.BagEntry k n] else []) (.ADTV N.elem tps [k, .IntV n]) := by
  split_ifs with hpos
  · refine ⟨⟨hk, hpos, rfl, trivial⟩,
      ⟨0, [k], .elem tps k n hk⟩, 0, fun w hw => ?_⟩
    have hm_eq : mult valEq [.BagEntry k n] w = if valEq k w = true then n else 0 := by
      simp [mult]
    rw [hm_eq]
    exact .elem tps k w n (valEq k w) (fun fuel => hE.eq fuel k w hk hw)
  · have hn0 : n = 0 := by omega
    subst hn0
    refine ⟨trivial, ⟨0, [k], .elem tps k 0 hk⟩, 0, fun w hw => ?_⟩
    have hm_eq : mult valEq ([] : List BagEntry) w = if valEq k w = true then (0 : Int) else 0 := by
      simp [mult]
    rw [hm_eq]
    exact .elem tps k w 0 (valEq k w) (fun fuel => hE.eq fuel k w hk hw)

lemma enc_node_op {O : Oracle} {P : Program} {N : BagNames} {K : Value → Prop}
    (hE : KeyEq O P K valEq) {xs ys : List BagEntry}
    (hxs : Canon valEq K xs) (hys : Canon valEq K ys) {a b : Value}
    (ha : Enc O P N K valEq xs a) (hb : Enc O P N K valEq ys b)
    (op : Int) (tps : List Ty) :
    ∃ zs, Canon valEq K zs ∧ Enc O P N K valEq zs (.ADTV N.node tps [.IntV op, a, b]) := by
  rcases ha with ⟨⟨da, ksa, hSa⟩, ⟨da', hMa⟩⟩
  rcases hb with ⟨⟨db, ksb, hSb⟩, ⟨db', hMb⟩⟩
  by_cases hop0 : op = 0
  · subst hop0
    refine ⟨addAll valEq xs ys, canon_addAll hE hxs hys, ?_⟩
    exact enc_union hE hxs hys ⟨⟨da, ksa, hSa⟩, ⟨da', hMa⟩⟩ ⟨⟨db, ksb, hSb⟩, ⟨db', hMb⟩⟩ tps
  · by_cases hop1 : op = 1
    · subst hop1
      refine ⟨merge valEq .DifferenceOp [] xs ys, canon_merge hE .DifferenceOp ys trivial hxs, ?_⟩
      exact enc_difference hE hxs hys ⟨⟨da, ksa, hSa⟩, ⟨da', hMa⟩⟩ ⟨⟨db, ksb, hSb⟩, ⟨db', hMb⟩⟩ tps
    · refine ⟨merge valEq .IntersectionOp [] xs ys, canon_merge hE .IntersectionOp ys trivial hxs, ?_⟩
      refine ⟨⟨max da db + 1, ksa ++ ksb, .node tps op a b da db ksa ksb hSa hSb⟩,
        max da' db' + 1, fun w hw => ?_⟩
      have hx := mult_nonneg hxs w
      have hy := mult_nonneg hys w
      have hcmb := mult_merge hE .IntersectionOp hys (acc := []) trivial hxs hw
      have hmult_eq : Bags.combine op (mult valEq xs w) (mult valEq ys w) =
          mult valEq (merge valEq .IntersectionOp [] xs ys) w := by
        rw [hcmb]
        generalize mult valEq xs w = p at hx
        generalize mult valEq ys w = q at hy
        by_cases c1 : 0 < p <;> by_cases c2 : p ≤ q <;> by_cases c3 : p < q <;>
          simp [bag_combine, Semantics.min, Bags.combine, mult, c1, c2, c3, hop0, hop1] <;> omega
      rw [← hmult_eq]
      exact .node tps op a b w da' db' (mult valEq xs w) (mult valEq ys w) (hMa w hw) (hMb w hw)

theorem decodeBag {O : Oracle} (hO : O.Sound) {N : BagNames} {inv bi eq b1 b2 : Id}
    {R0 Re : InputRead} (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    (hTW1 : O.TypingWF Re.program) :
    ∀ (m : Nat) (t1 : Value) (u1 : Ty) (env1 : Env),
      sizeOf t1 < m →
      noBagKeyTy (lookupSortKey hG.keySorts) (erase (O.resolve (env_types env1) u1)) = true →
      O.has_type Re.program env1 t1 (.ADTType N.bag [u1]) = true →
      ∃ xs, Canon valEq (KeyVal Re.ctors Re.sorts (erase (O.resolve (env_types env1) u1))) xs ∧
        Enc O Re.program N (KeyVal Re.ctors Re.sorts (erase (O.resolve (env_types env1) u1))) valEq xs t1 := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ihm =>
    intro t1 u1 env1 hm hNT ht
    rcases env1 with ⟨etys1, evars1⟩
    dsimp only [env_types] at hNT ⊢
    obtain ⟨hDist, hBags, hSort, _, _, _, _⟩ := bagsCheck_sound hG.hbags
    have hE : KeyEq O Re.program (KeyVal Re.ctors Re.sorts (erase (O.resolve etys1 u1))) valEq :=
      keyVal_keyEq hO Re.program (erase (O.resolve etys1 u1))
    cases t1 with
    | ADTV c vtps vs =>
      have ht' := wf_has_type_rhs hTW1 ht
      dsimp only [Oracle.rhsWith, Oracle.answer, InputRead.program] at ht'
      have hs_bag := hSort.2.1
      simp only [hs_bag] at ht'
      split at ht'
      · next c1 s2 fields hc_lkp =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ht'
        obtain ⟨⟨hs_eq, hvtps⟩, ⟨hparams_bool, hinv_bool⟩⟩ := ht'
        subst s2
        obtain ⟨rfl, _⟩ := lookup_ctor_eq_ok hc_lkp
        rcases lookup_ctor_Re_R0 hG hc_lkp with rfl | rfl | rfl | ⟨fs0, hc0⟩
        · -- Node
          have ⟨_, hnode_lkp, _⟩ := hBags
          rw [hnode_lkp] at hc_lkp; cases hc_lkp
          cases vs with
          | nil =>
            have hdp := wf_params_rhs hTW1 hparams_bool; simp [Oracle.rhsWith] at hdp
          | cons opv rest =>
            have hdp := wf_params_rhs hTW1 hparams_bool
            dsimp only [Oracle.rhsWith, Oracle.answer] at hdp; rw [Bool.and_eq_true] at hdp
            cases opv with
            | IntV op =>
              cases rest with
              | nil =>
                have hdp2 := wf_params_rhs hTW1 hdp.2; simp [Oracle.rhsWith] at hdp2
              | cons l rest2 =>
                have hdp2 := wf_params_rhs hTW1 hdp.2
                dsimp only [Oracle.rhsWith, Oracle.answer] at hdp2; rw [Bool.and_eq_true] at hdp2
                cases rest2 with
                | nil =>
                  have hdp3 := wf_params_rhs hTW1 hdp2.2; simp [Oracle.rhsWith] at hdp3
                | cons r rest3 =>
                  have hdp3 := wf_params_rhs hTW1 hdp2.2
                  dsimp only [Oracle.rhsWith, Oracle.answer] at hdp3; rw [Bool.and_eq_true] at hdp3
                  cases rest3 with
                  | nil =>
                    have hresT : O.resolve (bind_types [N.T] [u1] etys1) (.TypeParameter N.T) =
                        O.resolve etys1 u1 := by
                      rw [hO.resolve]; dsimp only; simp [bind_types, lookup_type]
                    have hNT' : noBagKeyTy (lookupSortKey hG.keySorts)
                        (erase (O.resolve (env_types (.Env (bind_types [N.T] [u1] etys1) [Binding.Binding N.op (Value.IntV op)])) (.TypeParameter N.T))) = true := by
                      dsimp only [env_types]; rw [hresT]; exact hNT
                    have hNT'' : noBagKeyTy (lookupSortKey hG.keySorts)
                        (erase (O.resolve (env_types (.Env (bind_types [N.T] [u1] etys1)
                          [Binding.Binding N.left l, Binding.Binding N.op (Value.IntV op)])) (.TypeParameter N.T))) = true := by
                      dsimp only [env_types]; rw [hresT]; exact hNT
                    have hszL : sizeOf l < sizeOf (Value.ADTV N.node vtps [Value.IntV op, l, r]) := by
                      simp only [Value.ADTV.sizeOf_spec, List.cons.sizeOf_spec]; omega
                    have hszR : sizeOf r < sizeOf (Value.ADTV N.node vtps [Value.IntV op, l, r]) := by
                      simp only [Value.ADTV.sizeOf_spec, List.cons.sizeOf_spec]; omega
                    obtain ⟨xsL, hcL, heL⟩ := ihm (sizeOf l + 1) (by omega) l (.TypeParameter N.T) _
                      (Nat.lt_succ_self _) hNT' hdp2.1
                    obtain ⟨xsR, hcR, heR⟩ := ihm (sizeOf r + 1) (by omega) r (.TypeParameter N.T) _
                      (Nat.lt_succ_self _) hNT'' hdp3.1
                    dsimp only [env_types] at hcL heL hcR heR
                    rw [hresT] at hcL heL hcR heR
                    exact enc_node_op hE hcL hcR heL heR op vtps
                  | cons _ _ =>
                    have hdp4 := wf_params_rhs hTW1 hdp3.2; simp [Oracle.rhsWith] at hdp4
            | _ =>
              have hdp1 := wf_has_type_rhs hTW1 hdp.1
              simp [Oracle.rhsWith, Inox.Semantics.prim_has_type] at hdp1
        · -- Elem
          have ⟨_, _, helem_lkp⟩ := hBags
          rw [helem_lkp] at hc_lkp; cases hc_lkp
          cases vs with
          | nil =>
            have hdp := wf_params_rhs hTW1 hparams_bool; simp [Oracle.rhsWith] at hdp
          | cons k rest =>
            have hdp := wf_params_rhs hTW1 hparams_bool
            dsimp only [Oracle.rhsWith, Oracle.answer] at hdp; rw [Bool.and_eq_true] at hdp
            cases rest with
            | nil =>
              have hdp2 := wf_params_rhs hTW1 hdp.2; simp [Oracle.rhsWith] at hdp2
            | cons nv rest2 =>
              have hdp2 := wf_params_rhs hTW1 hdp.2
              dsimp only [Oracle.rhsWith, Oracle.answer] at hdp2; rw [Bool.and_eq_true] at hdp2
              cases nv with
              | IntV n =>
                cases rest2 with
                | nil =>
                  have hresT : O.resolve (bind_types [N.T] [u1] etys1) (.TypeParameter N.T) =
                      O.resolve etys1 u1 := by
                    rw [hO.resolve]; dsimp only; simp [bind_types, lookup_type]
                  have hk : KeyVal Re.ctors Re.sorts (erase (O.resolve etys1 u1)) k := by
                    have hkv := keyVal_of_has_type_erase hO hTW1 (keySortsCheck_symm hG.nodup_c1 hG.hkey) ?_ hdp.1
                    · simp only [ctorsOf, sortsOf, env_types] at hkv
                      rw [hresT] at hkv; exact hkv
                    · dsimp only [env_types]; rw [hresT]; exact hNT
                  have hn : 0 ≤ n := inv_elem_nonneg hO hDist hBags hSort _ _ vtps k n hinv_bool
                  exact ⟨_, enc_elem_val hE hk hn vtps⟩
                | cons _ _ =>
                  have hdp3 := wf_params_rhs hTW1 hdp2.2; simp [Oracle.rhsWith] at hdp3
              | _ =>
                have hdp1 := wf_has_type_rhs hTW1 hdp2.1
                simp [Oracle.rhsWith, Inox.Semantics.prim_has_type] at hdp1
        · -- Leaf
          have ⟨_, _, hleaf_lkp⟩ := hSort
          rw [hleaf_lkp] at hc_lkp; cases hc_lkp
          cases vs with
          | nil =>
            exact ⟨[], trivial, enc_empty vtps⟩
          | cons _ _ =>
            have hdp := wf_params_rhs hTW1 hparams_bool; simp [Oracle.rhsWith] at hdp
        · -- Impossible: user ctor cannot have sort N.bag
          obtain ⟨_, _, _, stps, inv0, eq0, fs1, _, _, _, hs0, _⟩ := lookup_ctor_R0_Re hG hc0
          exact absurd rfl (lookup_sort_R0_Re hG hs0).1
      · simp at ht'
    | _ =>
      have ht' := wf_has_type_rhs hTW1 ht
      simp [Oracle.rhsWith] at ht'

/-! ## Step 3A: Bag, Type-Environment, First-Order, and Value-Shape Helpers -/

lemma lookup_ctor_R0_ne_bag {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re) {c s : Id} {fs : List Param}
    (h : lookup_ctor R0.ctors c = .Ok (.Constructor c s fs)) :
    c ≠ N.node ∧ c ≠ N.elem ∧ c ≠ N.leaf := by
  obtain ⟨_, hm⟩ := lookup_ctor_eq_ok h
  refine ⟨?_, ?_, ?_⟩
  · intro heq; subst c; exact hG.nnode (List.mem_map.2 ⟨.Constructor N.node s fs, hm, rfl⟩)
  · intro heq; subst c; exact hG.nelem (List.mem_map.2 ⟨.Constructor N.elem s fs, hm, rfl⟩)
  · intro heq; subst c; exact hG.nleaf (List.mem_map.2 ⟨.Constructor N.leaf s fs, hm, rfl⟩)

lemma lookup_sort_R0_ne_bag {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re) {s : Id} {stps : List Id} {inv0 eq0 : Option Id}
    (h : lookup_sort R0.sorts s = .Ok (.Sort s stps inv0 eq0)) :
    s ≠ N.bag := (lookup_sort_R0_Re hG h).1

lemma lookup_fun_R0_ne_bag {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re) {f : Id} {ftps ps : List Id} {b : Expr}
    (h : lookup_fun R0.funs f = .Ok (.FunDef f ftps ps b)) :
    f ≠ N.get ∧ f ≠ inv ∧ f ≠ eq ∧ f ≠ hG.same := by
  obtain ⟨_, hm⟩ := lookup_fun_eq_ok h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq; subst f; exact hG.nget (List.mem_map.2 ⟨.FunDef N.get ftps ps b, hm, rfl⟩)
  · intro heq; subst f; exact hG.ninv (List.mem_map.2 ⟨.FunDef inv ftps ps b, hm, rfl⟩)
  · intro heq; subst f; exact hG.neq (List.mem_map.2 ⟨.FunDef eq ftps ps b, hm, rfl⟩)
  · intro heq; subst f; exact hG.nsame (List.mem_map.2 ⟨.FunDef hG.same ftps ps b, hm, rfl⟩)

lemma bags_dist {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re) : N.Distinct :=
  (bagsCheck_sound hG.hbags).1

lemma bags_hasBags {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re) : HasBags N Re.program :=
  (bagsCheck_sound hG.hbags).2.1

lemma bags_hasSort {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re) : HasSort N inv bi eq Re.program :=
  (bagsCheck_sound hG.hbags).2.2.1

lemma bags_hasEquals {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re) : HasEquals N eq b1 b2 Re.program :=
  (bagsCheck_sound hG.hbags).2.2.2.1

lemma bags_b1_ne_b2 {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re) : b1 ≠ b2 :=
  (bagsCheck_sound hG.hbags).2.2.2.2.2.2

lemma sort_equality_Re_bag {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re) {c : Id}
    (hc : c = N.node ∨ c = N.elem ∨ c = N.leaf) :
    sort_equality Re.program c = some eq :=
  sort_equality_bag (bags_hasBags hG) (bags_hasSort hG) hc

lemma mem_lookup_var {bs : List Binding} {x : Id} {v : Value}
    (h : lookup_var bs x = .Ok v) : Binding.Binding x v ∈ bs := by
  induction bs with
  | nil => simp [lookup_var] at h
  | cons b rest ih =>
    rcases b with ⟨y, w⟩
    simp only [lookup_var] at h
    split at h
    · next heq => cases h; subst heq; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

lemma append_types_eq_append (xs ys : List Ty) : append_types xs ys = xs ++ ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [append_types, ih]

lemma erase_all_append (xs ys : List Ty) : erase_all (xs ++ ys) = erase_all xs ++ erase_all ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [erase_all, ih]

lemma resolve_all_append {O : Oracle} (hO : O.Sound) (tenv : List TypeBinding) (xs ys : List Ty) :
    O.resolve_all tenv (xs ++ ys) = O.resolve_all tenv xs ++ O.resolve_all tenv ys := by
  induction xs with
  | nil =>
    have h1 := hO.resolve_all tenv []
    dsimp only at h1
    rw [List.nil_append, h1, List.nil_append]
  | cons x xs ih =>
    have h1 := hO.resolve_all tenv (x :: (xs ++ ys))
    have h2 := hO.resolve_all tenv (x :: xs)
    dsimp only at h1 h2
    rw [List.cons_append, h1, h2, List.cons_append, ih]

lemma noBagKeyTys_append (sorts : Id → Option (List Id)) (xs ys : List Ty) :
    noBagKeyTys sorts (xs ++ ys) = (noBagKeyTys sorts xs && noBagKeyTys sorts ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [noBagKeyTys, ih, Bool.and_assoc]

lemma freeTpsTys_append (xs ys : List Ty) :
    freeTpsTys (xs ++ ys) = freeTpsTys xs ++ freeTpsTys ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [freeTpsTys, ih, List.append_assoc]

mutual
lemma erase_resolve {O : Oracle} (hO : O.Sound) (tenv : List TypeBinding) (T : Ty) :
    erase (O.resolve tenv T) = erase (O.resolve tenv (erase T)) := by
  match T with
  | .TypeParameter _ => rw [erase]
  | .IntegerType | .BooleanType | .UnitType | .CharType
  | .RealType | .StringType | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType =>
    rw [erase, hO.resolve]
  | .TupleType ts =>
    rw [erase]; rw [hO.resolve]; rw [hO.resolve]
    simp [erase, erase_all_resolve hO tenv ts]
  | .SetType u =>
    rw [erase]; rw [hO.resolve]; rw [hO.resolve]
    simp [erase, erase_resolve hO tenv u]
  | .BagType u =>
    rw [erase]; rw [hO.resolve]; rw [hO.resolve]
    simp [erase, erase_resolve hO tenv u]
  | .MapType k v =>
    rw [erase]; rw [hO.resolve]; rw [hO.resolve]
    simp [erase, erase_resolve hO tenv k, erase_resolve hO tenv v]
  | .FunctionType ts u =>
    rw [erase]; rw [hO.resolve]; rw [hO.resolve]
    simp [erase, erase_all_resolve hO tenv ts, erase_resolve hO tenv u]
  | .ADTType s args =>
    rw [erase]; rw [hO.resolve]; rw [hO.resolve]
    simp [erase, erase_all_resolve hO tenv args]
  | .RefinementType x u p =>
    rw [erase]; rw [hO.resolve]
    simp [erase, erase_resolve hO tenv u]
  | .PiType ps u =>
    have h1 := hO.resolve tenv (.PiType ps u)
    have h2 := hO.resolve tenv (.FunctionType (erase_params ps) (erase u))
    dsimp only at h1 h2
    rw [erase, h1, h2]
    simp only [erase, erase_params_resolve hO tenv ps, erase_resolve hO tenv u]
  | .SigmaType ps u =>
    have h1 := hO.resolve tenv (.SigmaType ps u)
    have h2 := hO.resolve tenv (.TupleType (append_types (erase_params ps) [erase u]))
    dsimp only at h1 h2
    rw [erase, h1, h2]
    have h3 := hO.resolve_all tenv [erase u]
    have h4 := hO.resolve_all tenv []
    dsimp only at h3 h4
    simp only [erase, append_types_eq_append, resolve_all_append hO, h3, h4, erase_all_append, erase_all,
      erase_params_resolve hO tenv ps, erase_resolve hO tenv u]
termination_by sizeOf T

lemma erase_all_resolve {O : Oracle} (hO : O.Sound) (tenv : List TypeBinding) (ts : List Ty) :
    erase_all (O.resolve_all tenv ts) = erase_all (O.resolve_all tenv (erase_all ts)) := by
  match ts with
  | [] =>
    have h1 := hO.resolve_all tenv []
    dsimp only at h1
    rw [erase_all, h1]
  | t :: ts' =>
    have h1 := hO.resolve_all tenv (t :: ts')
    have h2 := hO.resolve_all tenv (erase t :: erase_all ts')
    dsimp only at h1 h2
    simp only [h1, h2, erase_all, erase_resolve hO tenv t, erase_all_resolve hO tenv ts']
termination_by sizeOf ts

lemma erase_params_resolve {O : Oracle} (hO : O.Sound) (tenv : List TypeBinding) (ps : List Param) :
    erase_all (O.resolve_all tenv (erase_params ps)) = erase_params (O.resolve_params tenv ps) := by
  match ps with
  | [] =>
    have h1 := hO.resolve_all tenv []
    have h2 := hO.resolve_params tenv []
    dsimp only at h1 h2
    rw [erase_params, h1, h2, erase_params, erase_all]
  | .Param x t :: ps' =>
    have h1 := hO.resolve_all tenv (erase t :: erase_params ps')
    have h2 := hO.resolve_params tenv (.Param x t :: ps')
    dsimp only at h1 h2
    rw [erase_params, h1, h2, erase_params, erase_all]
    simp only [erase_resolve hO tenv t, erase_params_resolve hO tenv ps']
termination_by sizeOf ps
end

lemma resolve_encTy_nil {O : Oracle} (hO : O.Sound) {N : BagNames} {etys0 etys1 : List TypeBinding}
    (hTR : TenvRel O N [] etys0 etys1) (T : Ty) :
    O.resolve etys1 (encTy N T) = encTy N (O.resolve etys0 T) := by
  have h := resolve_encTy hO hTR T
  rwa [show substTpG [] T = T from substTyG_nil T] at h

lemma resolve_all_encTy_nil {O : Oracle} (hO : O.Sound) {N : BagNames} {etys0 etys1 : List TypeBinding}
    (hTR : TenvRel O N [] etys0 etys1) (ts : List Ty) :
    O.resolve_all etys1 (encTys N ts) = encTys N (O.resolve_all etys0 ts) := by
  have h := resolve_all_encTy hO hTR ts
  simpa [substTysG_nil] using h

lemma tenvRel_bind_types {O : Oracle} (hO : O.Sound) {N : BagNames}
    {etys0 etys1 : List TypeBinding} (hTR : TenvRel O N [] etys0 etys1)
    {B : List Id} {args0 : List Ty} (hlen : B.length = args0.length) :
    TenvRel O N [] (bind_types B args0 etys0) (bind_types B (encTys N args0) etys1) := by
  intro a
  change O.resolve (bind_types B (encTys N args0) etys1) (.TypeParameter a) =
    encTy N (O.resolve (bind_types B args0 etys0) (.TypeParameter a))
  induction B generalizing args0 with
  | nil =>
    cases args0 with
    | nil =>
      simp only [bind_types]
      have h1 := hO.resolve [] (.TypeParameter a)
      dsimp only at h1
      rw [h1]
      rfl
    | cons _ _ => cases hlen
  | cons b B' ih =>
    cases args0 with
    | nil => cases hlen
    | cons t ts =>
      simp only [encTys, bind_types]
      have h1 := hO.resolve (.TypeBinding b (encTy N t) etys1 :: bind_types B' (encTys N ts) etys1) (.TypeParameter a)
      have h2 := hO.resolve (.TypeBinding b t etys0 :: bind_types B' ts etys0) (.TypeParameter a)
      dsimp only at h1 h2
      rw [h1, h2]
      by_cases hab : a = b
      · subst hab
        simp [lookup_type]
        exact resolve_encTy_nil hO hTR t
      · simp [lookup_type, hab]
        have hih := ih (Nat.succ.inj hlen)
        have h3 := hO.resolve (bind_types B' (encTys N ts) etys1) (.TypeParameter a)
        have h4 := hO.resolve (bind_types B' ts etys0) (.TypeParameter a)
        dsimp only at h3 h4
        rw [h3, h4] at hih
        exact hih

def TenvBound (O : Oracle) {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    (tparamsOpt : Option (List Id)) (rk rfo : List Id) (etys0 : List TypeBinding) : Prop :=
  (tparamsOpt = none → etys0 = []) ∧
  (∀ a ∈ rk, noBagKeyTy (lookupSortKey hG.keySorts) (erase (O.resolve etys0 (.TypeParameter a))) = true) ∧
  (∀ a ∈ rfo, firstOrderTy hG.foSorts (O.resolve etys0 (.TypeParameter a)) = true ∧
    tyBackwardSafe hG.backwardSafeFuns (tySize (O.resolve etys0 (.TypeParameter a)) + 20) []
      (O.resolve etys0 (.TypeParameter a)) = true) ∧
  (∀ a, a ∉ hG.allBound → lookup_type etys0 a = none)

lemma tenvBound_nil {O : Oracle} {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re) :
    TenvBound O hG none [] [] [] :=
  ⟨fun _ => rfl, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl⟩

lemma firstOrderTy_isFnTy_false {foSorts : List Id} (T : Ty) :
    firstOrderTy foSorts T = true → isFnTy T = false := by
  match T with
  | .FunctionType _ _ | .PiType _ _ => simp [firstOrderTy, noFnSyntaxTy]
  | .RefinementType _ u _ =>
    intro h; simp only [firstOrderTy, noFnSyntaxTy] at h
    simpa [isFnTy] using firstOrderTy_isFnTy_false u h
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _
  | .TupleType _ | .SetType _ | .BagType _ | .MapType _ _ | .ADTType _ _
  | .PropType | .SigmaType _ _ =>
    intro _; rfl
termination_by sizeOf T

lemma firstOrderTy_isArrow_false {foSorts : List Id} {T : Ty}
    (h : firstOrderTy foSorts T = true) : isArrow T = false := by
  cases T <;> simp [firstOrderTy, noFnSyntaxTy] at h <;> simp [isArrow]

mutual
lemma firstOrderTy_erase {foSorts : List Id} (T : Ty) :
    firstOrderTy foSorts T = true → firstOrderTy foSorts (erase T) = true := by
  intro h
  match T with
  | .TypeParameter _ | .IntegerType | .BooleanType | .UnitType | .CharType
  | .RealType | .StringType | .BVType _ _ | .FPType _ _ | .RoundingModeType => exact h
  | .TupleType ts =>
    simp only [firstOrderTy, noFnSyntaxTy, erase] at h ⊢
    exact firstOrderTys_erase ts h
  | .SetType u =>
    simp only [firstOrderTy, noFnSyntaxTy, erase] at h ⊢
    exact firstOrderTy_erase u h
  | .BagType u =>
    simp only [firstOrderTy, noFnSyntaxTy, erase] at h ⊢
    exact firstOrderTy_erase u h
  | .MapType k v =>
    simp only [firstOrderTy, noFnSyntaxTy, erase, Bool.and_eq_true] at h ⊢
    exact ⟨firstOrderTy_erase k h.1, firstOrderTy_erase v h.2⟩
  | .ADTType s args =>
    simp only [firstOrderTy, noFnSyntaxTy, erase, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, firstOrderTys_erase args h.2⟩
  | .RefinementType _ u _ =>
    simp only [firstOrderTy, noFnSyntaxTy, erase] at h ⊢
    exact firstOrderTy_erase u h
  | .FunctionType _ _ | .PropType | .PiType _ _ | .SigmaType _ _ =>
    simp [firstOrderTy, noFnSyntaxTy] at h
termination_by sizeOf T

lemma firstOrderTys_erase {foSorts : List Id} (ts : List Ty) :
    noFnSyntaxTys foSorts ts = true → noFnSyntaxTys foSorts (erase_all ts) = true := by
  intro h
  match ts with
  | [] => rfl
  | t :: ts' =>
    simp only [noFnSyntaxTys, Bool.and_eq_true, erase_all] at h ⊢
    exact ⟨firstOrderTy_erase t h.1, firstOrderTys_erase ts' h.2⟩
termination_by sizeOf ts
end

lemma tpsAllowed_all {tparamsOpt : Option (List Id)} {req allBound : List Id} {T : Ty}
    (h : tpsAllowed tparamsOpt req allBound T = true) :
    ∀ tps, tparamsOpt = some tps → ∀ a ∈ freeTpsTy T, a ∈ req ∨ a ∉ tps ∨ a ∉ allBound := by
  intro tps hopt a ha
  subst hopt
  simp only [tpsAllowed] at h
  have ha' := all_mem_true h a ha
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at ha'
  rcases ha' with (h1 | h2) | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)

lemma freeTpsBound_all {tparamsOpt : Option (List Id)} {allBound : List Id} {T : Ty}
    (h : freeTpsBound tparamsOpt allBound T = true) :
    ∀ tps, tparamsOpt = some tps → ∀ a ∈ freeTpsTy T, a ∈ tps ∨ a ∉ allBound := by
  intro tps hopt a ha
  subst hopt
  simp only [freeTpsBound] at h
  have ha' := all_mem_true h a ha
  simpa [Bool.or_eq_true, decide_eq_true_eq] using ha'

lemma tpsAllowed_of_free {tparamsOpt : Option (List Id)} {req allBound : List Id} {T U : Ty}
    (hsub : ∀ a ∈ freeTpsTy U, a ∈ freeTpsTy T)
    (h : tpsAllowed tparamsOpt req allBound T = true) :
    tpsAllowed tparamsOpt req allBound U = true := by
  cases tparamsOpt with
  | none => rfl
  | some tps =>
    simp only [tpsAllowed, List.all_eq_true] at h ⊢
    intro a ha
    exact h a (hsub a ha)

lemma freeTpsBound_of_free {tparamsOpt : Option (List Id)} {allBound : List Id} {T U : Ty}
    (hsub : ∀ a ∈ freeTpsTy U, a ∈ freeTpsTy T)
    (h : freeTpsBound tparamsOpt allBound T = true) :
    freeTpsBound tparamsOpt allBound U = true := by
  cases tparamsOpt with
  | none => rfl
  | some tps =>
    simp only [freeTpsBound, List.all_eq_true] at h ⊢
    intro a ha
    exact h a (hsub a ha)

mutual
lemma erase_freeTpsTy (T : Ty) : ∀ {a : Id}, a ∈ freeTpsTy (erase T) → a ∈ freeTpsTy T := by
  intro a h
  match T with
  | .TypeParameter _ | .IntegerType | .BooleanType | .UnitType | .CharType
  | .RealType | .StringType | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType =>
    exact h
  | .TupleType ts =>
    simp only [erase, freeTpsTy] at h ⊢; exact erase_all_freeTpsTys ts h
  | .SetType u | .BagType u =>
    simp only [erase, freeTpsTy] at h ⊢; exact erase_freeTpsTy u h
  | .MapType k v =>
    simp only [erase, freeTpsTy, List.mem_append] at h ⊢
    rcases h with h1 | h2
    · exact Or.inl (erase_freeTpsTy k h1)
    · exact Or.inr (erase_freeTpsTy v h2)
  | .FunctionType ts u =>
    simp only [erase, freeTpsTy, List.mem_append] at h ⊢
    rcases h with h1 | h2
    · exact Or.inl (erase_all_freeTpsTys ts h1)
    · exact Or.inr (erase_freeTpsTy u h2)
  | .ADTType s args =>
    simp only [erase, freeTpsTy] at h ⊢; exact erase_all_freeTpsTys args h
  | .RefinementType _ u _ =>
    simp only [erase, freeTpsTy] at h ⊢; exact erase_freeTpsTy u h
  | .PiType ps u =>
    simp only [erase, freeTpsTy, List.mem_append] at h ⊢
    rcases h with h1 | h2
    · exact Or.inl (erase_params_freeTps ps h1)
    · exact Or.inr (erase_freeTpsTy u h2)
  | .SigmaType ps u =>
    simp only [erase, freeTpsTy, append_types_eq_append, freeTpsTys_append, freeTpsTys,
      List.append_nil, List.mem_append] at h ⊢
    rcases h with h1 | h2
    · exact Or.inl (erase_params_freeTps ps h1)
    · exact Or.inr (erase_freeTpsTy u h2)
termination_by sizeOf T

lemma erase_all_freeTpsTys (ts : List Ty) :
    ∀ {a : Id}, a ∈ freeTpsTys (erase_all ts) → a ∈ freeTpsTys ts := by
  intro a h
  match ts with
  | [] => simp [erase_all, freeTpsTys] at h
  | t :: ts' =>
    simp only [erase_all, freeTpsTys, List.mem_append] at h ⊢
    rcases h with h1 | h2
    · exact Or.inl (erase_freeTpsTy t h1)
    · exact Or.inr (erase_all_freeTpsTys ts' h2)
termination_by sizeOf ts

lemma erase_params_freeTps (ps : List Param) :
    ∀ {a : Id}, a ∈ freeTpsTys (erase_params ps) → a ∈ freeTpsParams ps := by
  intro a h
  match ps with
  | [] => simp [erase_params, freeTpsTys] at h
  | .Param _ t :: ps' =>
    simp only [erase_params, freeTpsTys, freeTpsParams, List.mem_append] at h ⊢
    rcases h with h1 | h2
    · exact Or.inl (erase_freeTpsTy t h1)
    · exact Or.inr (erase_params_freeTps ps' h2)
termination_by sizeOf ps
end

mutual
lemma noBagKeyTy_resolve {O : Oracle} (hO : O.Sound) {N : BagNames} {inv bi eq b1 b2 : Id}
    {R0 Re : InputRead} (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    {tparamsOpt : Option (List Id)} {rk rfo : List Id} {etys0 : List TypeBinding}
    (hTB : TenvBound O hG tparamsOpt rk rfo etys0) (T : Ty) :
    noBagKeyTy (lookupSortKey hG.keySorts) (erase T) = true →
    tpsAllowed tparamsOpt rk hG.allBound T = true →
    freeTpsBound tparamsOpt hG.allBound T = true →
    noBagKeyTy (lookupSortKey hG.keySorts) (erase (O.resolve etys0 T)) = true := by
  intro hnk hta hfb
  match T with
  | .TypeParameter a =>
    cases hopt : tparamsOpt with
    | none =>
      rw [hTB.1 hopt, hO.resolve]; simp [lookup_type, erase, noBagKeyTy]
    | some tps =>
      rcases tpsAllowed_all hta tps hopt a (by simp [freeTpsTy]) with hark | hnt | hna
      · exact hTB.2.1 a hark
      · rcases freeTpsBound_all hfb tps hopt a (by simp [freeTpsTy]) with hat | hna'
        · exact absurd hat hnt
        · rw [hO.resolve]; simp [hTB.2.2.2 a hna', erase, noBagKeyTy]
      · rw [hO.resolve]; simp [hTB.2.2.2 a hna, erase, noBagKeyTy]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType =>
    rw [hO.resolve]; exact hnk
  | .TupleType ts =>
    simp only [erase] at hnk
    rw [hO.resolve]; simp only [erase, noBagKeyTy] at hnk ⊢
    exact noBagKeyTys_resolve hO hG hTB ts hnk
      (tpsAllowed_of_free (fun _ hz => hz) hta) (freeTpsBound_of_free (fun _ hz => hz) hfb)
  | .ADTType s args =>
    simp only [erase] at hnk
    rw [hO.resolve]; simp only [erase, noBagKeyTy] at hnk ⊢
    cases hls : lookupSortKey hG.keySorts s with
    | none => rw [hls] at hnk; cases hnk
    | some ks =>
      simp only [hls, Bool.and_eq_true, beq_iff_eq] at hnk ⊢
      refine ⟨by simpa [erase_all_length, resolve_all_length hO] using hnk.1, ?_⟩
      exact noBagKeyTys_resolve hO hG hTB args hnk.2
        (tpsAllowed_of_free (fun _ hz => hz) hta) (freeTpsBound_of_free (fun _ hz => hz) hfb)
  | .RefinementType _ u _ =>
    simp only [erase] at hnk
    rw [hO.resolve]; simp only [erase]
    exact noBagKeyTy_resolve hO hG hTB u hnk
      (tpsAllowed_of_free (fun _ hz => hz) hta)
      (freeTpsBound_of_free (fun _ hz => hz) hfb)
  | .SigmaType ps u =>
    simp only [erase, noBagKeyTy, append_types_eq_append, noBagKeyTys_append, noBagKeyTys, Bool.and_true, Bool.and_eq_true] at hnk
    rw [hO.resolve]
    simp only [erase, noBagKeyTy, append_types_eq_append, noBagKeyTys_append, noBagKeyTys, Bool.and_true, Bool.and_eq_true]
    exact ⟨noBagKeyParams_resolve hO hG hTB ps hnk.1
        (tpsAllowed_of_free (fun z hz => by simp [freeTpsTy] at hz ⊢; exact Or.inl hz) hta)
        (freeTpsBound_of_free (fun z hz => by simp [freeTpsTy] at hz ⊢; exact Or.inl hz) hfb),
      noBagKeyTy_resolve hO hG hTB u hnk.2
        (tpsAllowed_of_free (fun z hz => by simp [freeTpsTy] at hz ⊢; exact Or.inr hz) hta)
        (freeTpsBound_of_free (fun z hz => by simp [freeTpsTy] at hz ⊢; exact Or.inr hz) hfb)⟩
  | .SetType _ | .BagType _ | .MapType _ _ | .FunctionType _ _ | .PropType | .PiType _ _ =>
    simp [erase, noBagKeyTy] at hnk
termination_by sizeOf T

lemma noBagKeyTys_resolve {O : Oracle} (hO : O.Sound) {N : BagNames} {inv bi eq b1 b2 : Id}
    {R0 Re : InputRead} (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    {tparamsOpt : Option (List Id)} {rk rfo : List Id} {etys0 : List TypeBinding}
    (hTB : TenvBound O hG tparamsOpt rk rfo etys0) (ts : List Ty) :
    noBagKeyTys (lookupSortKey hG.keySorts) (erase_all ts) = true →
    tpsAllowed tparamsOpt rk hG.allBound (.TupleType ts) = true →
    freeTpsBound tparamsOpt hG.allBound (.TupleType ts) = true →
    noBagKeyTys (lookupSortKey hG.keySorts) (erase_all (O.resolve_all etys0 ts)) = true := by
  intro hnk hta hfb
  match ts with
  | [] => rw [hO.resolve_all]; rfl
  | t :: ts' =>
    rw [hO.resolve_all]
    simp only [erase_all, noBagKeyTys, Bool.and_eq_true] at hnk ⊢
    refine ⟨noBagKeyTy_resolve hO hG hTB t hnk.1
      (tpsAllowed_of_free (fun z hz => by simp [freeTpsTy, freeTpsTys] at hz ⊢; exact Or.inl hz) hta)
      (freeTpsBound_of_free (fun z hz => by simp [freeTpsTy, freeTpsTys] at hz ⊢; exact Or.inl hz) hfb),
      noBagKeyTys_resolve hO hG hTB ts' hnk.2
        (tpsAllowed_of_free (fun z hz => by simp [freeTpsTy, freeTpsTys] at hz ⊢; exact Or.inr hz) hta)
        (freeTpsBound_of_free (fun z hz => by simp [freeTpsTy, freeTpsTys] at hz ⊢; exact Or.inr hz) hfb)⟩
termination_by sizeOf ts

lemma noBagKeyParams_resolve {O : Oracle} (hO : O.Sound) {N : BagNames} {inv bi eq b1 b2 : Id}
    {R0 Re : InputRead} (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    {tparamsOpt : Option (List Id)} {rk rfo : List Id} {etys0 : List TypeBinding}
    (hTB : TenvBound O hG tparamsOpt rk rfo etys0) (ps : List Param) :
    noBagKeyTys (lookupSortKey hG.keySorts) (erase_params ps) = true →
    tpsAllowed tparamsOpt rk hG.allBound (.PiType ps .IntegerType) = true →
    freeTpsBound tparamsOpt hG.allBound (.PiType ps .IntegerType) = true →
    noBagKeyTys (lookupSortKey hG.keySorts) (erase_params (O.resolve_params etys0 ps)) = true := by
  intro hnk hta hfb
  match ps with
  | [] => rw [hO.resolve_params]; rfl
  | .Param _ t :: ps' =>
    rw [hO.resolve_params]
    simp only [erase_params, noBagKeyTys, Bool.and_eq_true] at hnk ⊢
    refine ⟨noBagKeyTy_resolve hO hG hTB t hnk.1
      (tpsAllowed_of_free (fun z hz => by simp [freeTpsTy, freeTpsParams] at hz ⊢; exact Or.inl hz) hta)
      (freeTpsBound_of_free (fun z hz => by simp [freeTpsTy, freeTpsParams] at hz ⊢; exact Or.inl hz) hfb),
      noBagKeyParams_resolve hO hG hTB ps' hnk.2
        (tpsAllowed_of_free (fun z hz => by simp [freeTpsTy, freeTpsParams] at hz ⊢; exact Or.inr hz) hta)
        (freeTpsBound_of_free (fun z hz => by simp [freeTpsTy, freeTpsParams] at hz ⊢; exact Or.inr hz) hfb)⟩
termination_by sizeOf ps
end

lemma erase_resolve_noBagKey {O : Oracle} (hO : O.Sound) {N : BagNames} {inv bi eq b1 b2 : Id}
    {R0 Re : InputRead} (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    {tparamsOpt : Option (List Id)} {rk rfo : List Id} {etys0 etys1 : List TypeBinding}
    (hTR : TenvRel O N [] etys0 etys1) (hTB : TenvBound O hG tparamsOpt rk rfo etys0)
    (T : Ty)
    (hnk : noBagKeyTy (lookupSortKey hG.keySorts) (erase T) = true)
    (hta : tpsAllowed tparamsOpt rk hG.allBound T = true)
    (hfb : freeTpsBound tparamsOpt hG.allBound T = true) :
    noBagKeyTy (lookupSortKey hG.keySorts) (erase (O.resolve etys0 T)) = true ∧
    erase (O.resolve etys1 (encTy N T)) = erase (O.resolve etys0 T) := by
  have h1 := noBagKeyTy_resolve hO hG hTB T hnk hta hfb
  exact ⟨h1, by rw [resolve_encTy_nil hO hTR T, erase_encTy, noBagKeyTy_encTy N (lookupSortKey hG.keySorts) _ h1]⟩

mutual
lemma firstOrderTy_resolve {O : Oracle} (hO : O.Sound) {N : BagNames} {inv bi eq b1 b2 : Id}
    {R0 Re : InputRead} (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    {tparamsOpt : Option (List Id)} {rk rfo : List Id} {etys0 : List TypeBinding}
    (hTB : TenvBound O hG tparamsOpt rk rfo etys0) (T : Ty) :
    firstOrderTy hG.foSorts T = true →
    tpsAllowed tparamsOpt rfo hG.allBound T = true →
    freeTpsBound tparamsOpt hG.allBound T = true →
    firstOrderTy hG.foSorts (O.resolve etys0 T) = true := by
  intro hfo hta hfb
  match T with
  | .TypeParameter a =>
    cases hopt : tparamsOpt with
    | none => rw [hTB.1 hopt, hO.resolve]; simp [lookup_type, firstOrderTy, noFnSyntaxTy]
    | some tps =>
      rcases tpsAllowed_all hta tps hopt a (by simp [freeTpsTy]) with har | hnt | hna
      · exact (hTB.2.2.1 a har).1
      · rcases freeTpsBound_all hfb tps hopt a (by simp [freeTpsTy]) with hat | hna'
        · exact absurd hat hnt
        · rw [hO.resolve]; simp [hTB.2.2.2 a hna', firstOrderTy, noFnSyntaxTy]
      · rw [hO.resolve]; simp [hTB.2.2.2 a hna, firstOrderTy, noFnSyntaxTy]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType =>
    rw [hO.resolve]; exact hfo
  | .TupleType ts =>
    rw [hO.resolve]; simp only [firstOrderTy, noFnSyntaxTy] at hfo ⊢
    exact firstOrderTys_resolve hO hG hTB ts hfo
      (tpsAllowed_of_free (fun _ hz => hz) hta) (freeTpsBound_of_free (fun _ hz => hz) hfb)
  | .SetType u =>
    rw [hO.resolve]; simp only [firstOrderTy, noFnSyntaxTy] at hfo ⊢
    exact firstOrderTy_resolve hO hG hTB u hfo hta hfb
  | .BagType u =>
    rw [hO.resolve]; simp only [firstOrderTy, noFnSyntaxTy] at hfo ⊢
    exact firstOrderTy_resolve hO hG hTB u hfo hta hfb
  | .MapType k v =>
    rw [hO.resolve]; simp only [firstOrderTy, noFnSyntaxTy, Bool.and_eq_true] at hfo ⊢
    exact ⟨firstOrderTy_resolve hO hG hTB k hfo.1
      (tpsAllowed_of_free (fun z hz => by simp [freeTpsTy]; exact Or.inl hz) hta)
      (freeTpsBound_of_free (fun z hz => by simp [freeTpsTy]; exact Or.inl hz) hfb),
      firstOrderTy_resolve hO hG hTB v hfo.2
        (tpsAllowed_of_free (fun z hz => by simp [freeTpsTy]; exact Or.inr hz) hta)
        (freeTpsBound_of_free (fun z hz => by simp [freeTpsTy]; exact Or.inr hz) hfb)⟩
  | .ADTType s args =>
    rw [hO.resolve]; simp only [firstOrderTy, noFnSyntaxTy, Bool.and_eq_true] at hfo ⊢
    exact ⟨hfo.1, firstOrderTys_resolve hO hG hTB args hfo.2
      (tpsAllowed_of_free (fun _ hz => hz) hta) (freeTpsBound_of_free (fun _ hz => hz) hfb)⟩
  | .RefinementType _ u _ =>
    rw [hO.resolve]; simp only [firstOrderTy, noFnSyntaxTy] at hfo ⊢
    exact firstOrderTy_resolve hO hG hTB u hfo
      (tpsAllowed_of_free (fun _ hz => hz) hta)
      (freeTpsBound_of_free (fun _ hz => hz) hfb)
  | .FunctionType _ _ | .PropType | .PiType _ _ | .SigmaType _ _ =>
    simp [firstOrderTy, noFnSyntaxTy] at hfo
termination_by sizeOf T

lemma firstOrderTys_resolve {O : Oracle} (hO : O.Sound) {N : BagNames} {inv bi eq b1 b2 : Id}
    {R0 Re : InputRead} (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    {tparamsOpt : Option (List Id)} {rk rfo : List Id} {etys0 : List TypeBinding}
    (hTB : TenvBound O hG tparamsOpt rk rfo etys0) (ts : List Ty) :
    noFnSyntaxTys hG.foSorts ts = true →
    tpsAllowed tparamsOpt rfo hG.allBound (.TupleType ts) = true →
    freeTpsBound tparamsOpt hG.allBound (.TupleType ts) = true →
    noFnSyntaxTys hG.foSorts (O.resolve_all etys0 ts) = true := by
  intro hfo hta hfb
  match ts with
  | [] => rw [hO.resolve_all]; rfl
  | t :: ts' =>
    rw [hO.resolve_all]; simp only [noFnSyntaxTys, Bool.and_eq_true] at hfo ⊢
    refine ⟨firstOrderTy_resolve hO hG hTB t hfo.1
      (tpsAllowed_of_free (fun z hz => by simp [freeTpsTy, freeTpsTys]; exact Or.inl hz) hta)
      (freeTpsBound_of_free (fun z hz => by simp [freeTpsTy, freeTpsTys]; exact Or.inl hz) hfb),
      firstOrderTys_resolve hO hG hTB ts' hfo.2
        (tpsAllowed_of_free (fun z hz => by simp [freeTpsTy, freeTpsTys]; exact Or.inr hz) hta)
        (freeTpsBound_of_free (fun z hz => by simp [freeTpsTy, freeTpsTys]; exact Or.inr hz) hfb)⟩
termination_by sizeOf ts
end

lemma isVarOrPureLit_mono {v1 v2 : List (Id × Ty)} {e : Expr}
    (hv : ∀ x, (v1.lookup x).isSome = true → (v2.lookup x).isSome = true)
    (h : isVarOrPureLit v1 e = true) : isVarOrPureLit v2 e = true := by
  cases e with
  | Variable x => exact hv x h
  | _ => exact h

lemma finiteBagBackwardSafe_mono_vars {v1 v2 : List (Id × Ty)} {ps : List ExprPair}
    (hv : ∀ x, (v1.lookup x).isSome = true → (v2.lookup x).isSome = true)
    (h : finiteBagBackwardSafe v1 ps = true) : finiteBagBackwardSafe v2 ps = true := by
  match ps with
  | [] => rfl
  | [.ExprPair k (.IntegerLiteral i)] =>
    simp only [finiteBagBackwardSafe, Bool.or_eq_true] at h ⊢
    rcases h with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (isVarOrPureLit_mono hv h2)
  | [.ExprPair k (.Error)] | [.ExprPair k (.Variable _)] | [.ExprPair k (.BooleanLiteral _)]
  | [.ExprPair k (.UnitLiteral)] | [.ExprPair k (.CharLiteral _)] | [.ExprPair k (.FractionLiteral _ _)]
  | [.ExprPair k (.BVLiteral _ _ _)] | [.ExprPair k (.FPLiteral _ _ _)] | [.ExprPair k (.StringLiteral _)]
  | [.ExprPair k (.RoundNearestTiesToEven)] | [.ExprPair k (.RoundNearestTiesToAway)]
  | [.ExprPair k (.RoundTowardPositive)] | [.ExprPair k (.RoundTowardNegative)]
  | [.ExprPair k (.RoundTowardZero)] | [.ExprPair k (.Let _ _ _)] | [.ExprPair k (.Assume _ _)]
  | [.ExprPair k (.Lambda _ _)] | [.ExprPair k (.Application _ _)] | [.ExprPair k (.Forall _ _)]
  | [.ExprPair k (.UninterpretedCall _ _ _)] | [.ExprPair k (.FunctionInvocation _ _ _)]
  | [.ExprPair k (.IfExpr _ _ _)] | [.ExprPair k (.ADT _ _ _)] | [.ExprPair k (.IsConstructor _ _)]
  | [.ExprPair k (.ADTSelector _ _)] | [.ExprPair k (.Equals _ _)] | [.ExprPair k (.And _)]
  | [.ExprPair k (.Or _)] | [.ExprPair k (.Implies _ _)] | [.ExprPair k (.Not _)]
  | [.ExprPair k (.StringConcat _ _)] | [.ExprPair k (.SubString _ _ _)] | [.ExprPair k (.StringLength _)]
  | [.ExprPair k (.Plus _ _)] | [.ExprPair k (.Minus _ _)] | [.ExprPair k (.UMinus _)]
  | [.ExprPair k (.Times _ _)] | [.ExprPair k (.Division _ _)] | [.ExprPair k (.Remainder _ _)]
  | [.ExprPair k (.Modulo _ _)] | [.ExprPair k (.LessThan _ _)] | [.ExprPair k (.GreaterThan _ _)]
  | [.ExprPair k (.LessEquals _ _)] | [.ExprPair k (.GreaterEquals _ _)] | [.ExprPair k (.BVNot _)]
  | [.ExprPair k (.BVAnd _ _)] | [.ExprPair k (.BVOr _ _)] | [.ExprPair k (.BVXor _ _)]
  | [.ExprPair k (.BVShiftLeft _ _)] | [.ExprPair k (.BVAShiftRight _ _)] | [.ExprPair k (.BVLShiftRight _ _)]
  | [.ExprPair k (.BVNarrowingCast _ _)] | [.ExprPair k (.BVWideningCast _ _)]
  | [.ExprPair k (.BVUnsignedToSigned _)] | [.ExprPair k (.BVSignedToUnsigned _)]
  | [.ExprPair k (.BVToInt _)] | [.ExprPair k (.IntToBV _ _ _)]
  | [.ExprPair k (.FPEquals _ _)] | [.ExprPair k (.FPAdd _ _ _)] | [.ExprPair k (.FPSub _ _ _)]
  | [.ExprPair k (.FPUMinus _)] | [.ExprPair k (.FPFMA _ _ _ _)] | [.ExprPair k (.FPMul _ _ _)]
  | [.ExprPair k (.FPDiv _ _ _)] | [.ExprPair k (.FPAbs _)] | [.ExprPair k (.FPMax _ _)]
  | [.ExprPair k (.FPMin _ _)] | [.ExprPair k (.FPRound _ _)] | [.ExprPair k (.Sqrt _ _)]
  | [.ExprPair k (.FPCast _ _ _ _)] | [.ExprPair k (.FPFromBinary _ _ _)] | [.ExprPair k (.FPToBV _ _ _ _)]
  | [.ExprPair k (.FPToReal _)] | [.ExprPair k (.FPLessThan _ _)] | [.ExprPair k (.FPGreaterThan _ _)]
  | [.ExprPair k (.FPLessEquals _ _)] | [.ExprPair k (.FPGreaterEquals _ _)]
  | [.ExprPair k (.FPIsZero _)] | [.ExprPair k (.FPIsInfinite _)] | [.ExprPair k (.FPIsNaN _)]
  | [.ExprPair k (.FPIsNegative _)] | [.ExprPair k (.FPIsPositive _)] | [.ExprPair k (.FPIsNormal _)]
  | [.ExprPair k (.FPIsSubnormal _)] | [.ExprPair k (.Tuple _)] | [.ExprPair k (.TupleSelect _ _)]
  | [.ExprPair k (.FiniteSet _ _)] | [.ExprPair k (.SetAdd _ _)] | [.ExprPair k (.ElementOfSet _ _)]
  | [.ExprPair k (.SubsetOf _ _)] | [.ExprPair k (.SetIntersection _ _)] | [.ExprPair k (.SetUnion _ _)]
  | [.ExprPair k (.SetDifference _ _)] | [.ExprPair k (.FiniteBag _ _)] | [.ExprPair k (.BagAdd _ _)]
  | [.ExprPair k (.MultiplicityInBag _ _)] | [.ExprPair k (.BagIntersection _ _)]
  | [.ExprPair k (.BagUnion _ _)] | [.ExprPair k (.BagDifference _ _)] | [.ExprPair k (.FiniteMap _ _ _ _)]
  | [.ExprPair k (.MapApply _ _)] | [.ExprPair k (.MapUpdated _ _ _)] | [.ExprPair k (.MapMerge _ _ _)]
  | [.ExprPair k (.PropAnd _)] | [.ExprPair k (.PropOr _)] | [.ExprPair k (.PropImplies _ _)]
  | [.ExprPair k (.PropNot _)] | [.ExprPair k (.PropEquals _ _)] | [.ExprPair k (.PropIf _ _ _)]
  | [.ExprPair k (.PropAssume _ _)] | [.ExprPair k (.ExtEquals _ _)] | [.ExprPair k (.ExtElementOfSet _ _)]
  | [.ExprPair k (.ExtSubsetOf _ _)] =>
    simp only [finiteBagBackwardSafe, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h ⊢
    exact ⟨isVarOrPureLit_mono hv h.1, isVarOrPureLit_mono hv h.2⟩
  | .ExprPair k1 c1 :: .ExprPair k2 c2 :: rest =>
    simp only [finiteBagBackwardSafe, List.all_eq_true] at h ⊢
    intro p hp
    rcases p with ⟨k, c⟩
    have h2 := h (.ExprPair k c) hp
    simp only [Bool.and_eq_true] at h2 ⊢
    exact ⟨isVarOrPureLit_mono hv h2.1, isVarOrPureLit_mono hv h2.2⟩

mutual
lemma exprBackwardSafe_mono_vars {safeFuns : List Id} {v1 v2 : List (Id × Ty)} {e : Expr}
    (hv : ∀ x, (v1.lookup x).isSome = true → (v2.lookup x).isSome = true)
    (h : exprBackwardSafe safeFuns v1 e = true) :
    exprBackwardSafe safeFuns v2 e = true := by
  match e with
  | .FiniteBag ps _ =>
    simp only [exprBackwardSafe, Bool.and_eq_true] at h ⊢
    exact ⟨finiteBagBackwardSafe_mono_vars hv h.1, pairsBackwardSafe_mono_vars hv h.2⟩
  | .FunctionInvocation f _ as =>
    simp only [exprBackwardSafe, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, exprsBackwardSafe_mono_vars hv h.2⟩
  | .Assume p b =>
    simp only [exprBackwardSafe, Bool.and_eq_true] at h ⊢
    exact ⟨exprBackwardSafe_mono_vars hv h.1, exprBackwardSafe_mono_vars hv h.2⟩
  | .PropAssume _ _ => exact h
  | .Let x a b =>
    simp only [exprBackwardSafe, Bool.and_eq_true] at h ⊢
    refine ⟨exprBackwardSafe_mono_vars hv h.1, exprBackwardSafe_mono_vars (fun y hy => ?_) h.2⟩
    by_cases hyx : y = x
    · subst hyx; simp [List.lookup]
    · have hne : (y == x) = false := beq_false_of_ne hyx
      simp only [List.lookup, hne] at hy ⊢; exact hv y hy
  | .Application f as =>
    simp only [exprBackwardSafe, Bool.and_eq_true] at h ⊢
    exact ⟨exprBackwardSafe_mono_vars hv h.1, exprsBackwardSafe_mono_vars hv h.2⟩
  | .Lambda ps b | .Forall ps b =>
    simp only [exprBackwardSafe] at h ⊢
    refine exprBackwardSafe_mono_vars (fun y hy => ?_) h
    have aux : ∀ (l1 l2 : List (Id × Ty)), (∀ z, (l1.lookup z).isSome = true → (l2.lookup z).isSome = true) →
        ∀ (pfx : List (Id × Ty)) (z : Id),
          ((pfx ++ l1).lookup z).isSome = true → ((pfx ++ l2).lookup z).isSome = true := by
      intro l1 l2 hl pfx z hz
      induction pfx with
      | nil => exact hl z hz
      | cons hd tl ih =>
        rcases hd with ⟨w, _⟩
        by_cases hzw : z = w
        · subst hzw; simp [List.lookup]
        · have hne : (z == w) = false := beq_false_of_ne hzw
          simp only [List.cons_append, List.lookup, hne] at hz ⊢
          exact ih hz
    exact aux v1 v2 hv _ y hy
  | .IfExpr c t f | .PropIf c t f =>
    simp only [exprBackwardSafe, Bool.and_eq_true] at h ⊢
    exact ⟨⟨exprBackwardSafe_mono_vars hv h.1.1, exprBackwardSafe_mono_vars hv h.1.2⟩,
      exprBackwardSafe_mono_vars hv h.2⟩
  | .ADT _ _ as | .And as | .Or as | .Tuple as | .FiniteSet as _ | .PropAnd as | .PropOr as =>
    simp only [exprBackwardSafe] at h ⊢; exact exprsBackwardSafe_mono_vars hv h
  | .IsConstructor a _ | .ADTSelector a _ | .Not a | .StringLength a
  | .UMinus a | .BVNot a | .BVNarrowingCast a _ | .BVWideningCast a _
  | .BVUnsignedToSigned a | .BVSignedToUnsigned a | .BVToInt a | .IntToBV _ _ a
  | .FPUMinus a | .FPAbs a
  | .FPFromBinary _ _ a | .FPToReal a
  | .FPIsZero a | .FPIsInfinite a | .FPIsNaN a | .FPIsNegative a
  | .FPIsPositive a | .FPIsNormal a | .FPIsSubnormal a
  | .TupleSelect a _ | .PropNot a =>
    simp only [exprBackwardSafe] at h ⊢; exact exprBackwardSafe_mono_vars hv h
  | .FPRound r a | .Sqrt r a | .FPCast _ _ r a | .FPToBV _ _ r a =>
    simp only [exprBackwardSafe, Bool.and_eq_true] at h ⊢
    exact ⟨exprBackwardSafe_mono_vars hv h.1, exprBackwardSafe_mono_vars hv h.2⟩
  | .Equals a b | .Implies a b | .StringConcat a b
  | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b | .Modulo a b
  | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b
  | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b | .BVAShiftRight a b | .BVLShiftRight a b
  | .FPEquals a b | .FPMax a b | .FPMin a b
  | .FPLessThan a b | .FPGreaterThan a b | .FPLessEquals a b | .FPGreaterEquals a b
  | .SetAdd a b | .ElementOfSet a b | .SubsetOf a b
  | .SetIntersection a b | .SetUnion a b | .SetDifference a b
  | .BagAdd a b | .MultiplicityInBag a b
  | .BagIntersection a b | .BagUnion a b | .BagDifference a b
  | .MapApply a b | .PropImplies a b | .PropEquals a b
  | .ExtEquals a b | .ExtElementOfSet a b | .ExtSubsetOf a b =>
    simp only [exprBackwardSafe, Bool.and_eq_true] at h ⊢
    exact ⟨exprBackwardSafe_mono_vars hv h.1, exprBackwardSafe_mono_vars hv h.2⟩
  | .SubString a b c | .FPAdd a b c | .FPSub a b c | .FPMul a b c | .FPDiv a b c
  | .MapUpdated a b c | .MapMerge a b c =>
    simp only [exprBackwardSafe, Bool.and_eq_true] at h ⊢
    exact ⟨⟨exprBackwardSafe_mono_vars hv h.1.1, exprBackwardSafe_mono_vars hv h.1.2⟩,
      exprBackwardSafe_mono_vars hv h.2⟩
  | .FPFMA r a b c =>
    simp only [exprBackwardSafe, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨exprBackwardSafe_mono_vars hv h.1.1.1, exprBackwardSafe_mono_vars hv h.1.1.2⟩,
      exprBackwardSafe_mono_vars hv h.1.2⟩, exprBackwardSafe_mono_vars hv h.2⟩
  | .FiniteMap ps d _ _ =>
    simp only [exprBackwardSafe, Bool.and_eq_true] at h ⊢
    exact ⟨pairsBackwardSafe_mono_vars hv h.1, exprBackwardSafe_mono_vars hv h.2⟩
  | .Variable _ | .UninterpretedCall _ _ _
  | .Error | .IntegerLiteral _ | .BooleanLiteral _ | .UnitLiteral | .CharLiteral _
  | .FractionLiteral _ _ | .StringLiteral _ | .BVLiteral _ _ _ | .FPLiteral _ _ _
  | .RoundNearestTiesToEven | .RoundNearestTiesToAway | .RoundTowardPositive
  | .RoundTowardNegative | .RoundTowardZero => exact h
termination_by sizeOf e

lemma exprsBackwardSafe_mono_vars {safeFuns : List Id} {v1 v2 : List (Id × Ty)} {es : List Expr}
    (hv : ∀ x, (v1.lookup x).isSome = true → (v2.lookup x).isSome = true)
    (h : exprsBackwardSafe safeFuns v1 es = true) :
    exprsBackwardSafe safeFuns v2 es = true := by
  match es with
  | [] => rfl
  | e :: es' =>
    simp only [exprsBackwardSafe, Bool.and_eq_true] at h ⊢
    exact ⟨exprBackwardSafe_mono_vars hv h.1, exprsBackwardSafe_mono_vars hv h.2⟩
termination_by sizeOf es

lemma pairsBackwardSafe_mono_vars {safeFuns : List Id} {v1 v2 : List (Id × Ty)} {ps : List ExprPair}
    (hv : ∀ x, (v1.lookup x).isSome = true → (v2.lookup x).isSome = true)
    (h : pairsBackwardSafe safeFuns v1 ps = true) :
    pairsBackwardSafe safeFuns v2 ps = true := by
  match ps with
  | [] => rfl
  | .ExprPair a b :: ps' =>
    simp only [pairsBackwardSafe, Bool.and_eq_true] at h ⊢
    exact ⟨⟨exprBackwardSafe_mono_vars hv h.1.1, exprBackwardSafe_mono_vars hv h.1.2⟩,
      pairsBackwardSafe_mono_vars hv h.2⟩
termination_by sizeOf ps
end

lemma tyBackwardSafe_mono {safeFuns : List Id} :
    ∀ (n m : Nat) (v1 v2 : List (Id × Ty)) (T : Ty),
      n ≤ m →
      (∀ x, (v1.lookup x).isSome = true → (v2.lookup x).isSome = true) →
      tyBackwardSafe safeFuns n v1 T = true → tyBackwardSafe safeFuns m v2 T = true := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ h; simp [tyBackwardSafe] at h
  | succ n' ih =>
    have hList : ∀ (m' : Nat) (v1 v2 : List (Id × Ty)) (ts : List Ty),
        n' ≤ m' →
        (∀ x, (v1.lookup x).isSome = true → (v2.lookup x).isSome = true) →
        tyBackwardSafeList safeFuns n' v1 ts = true →
        tyBackwardSafeList safeFuns m' v2 ts = true := by
      intro m' v1 v2 ts hm hv h
      induction ts with
      | nil => rfl
      | cons t ts' iht =>
        simp only [tyBackwardSafeList, Bool.and_eq_true] at h ⊢
        exact ⟨ih m' v1 v2 t hm hv h.1, iht h.2⟩
    have hPs : ∀ (m' : Nat) (v1 v2 : List (Id × Ty)) (ps : List Param) (u : Ty),
        n' ≤ m' →
        (∀ x, (v1.lookup x).isSome = true → (v2.lookup x).isSome = true) →
        (match tyBackwardSafeParams safeFuns n' v1 ps with
         | some vs => tyBackwardSafe safeFuns n' vs u
         | none => false) = true →
        (match tyBackwardSafeParams safeFuns m' v2 ps with
         | some vs => tyBackwardSafe safeFuns m' vs u
         | none => false) = true := by
      intro m' v1 v2 ps u hm hv h
      induction ps generalizing v1 v2 with
      | nil =>
        simp only [tyBackwardSafeParams] at h ⊢
        exact ih m' v1 v2 u hm hv h
      | cons p ps' ihp =>
        rcases p with ⟨px, pt⟩
        simp only [tyBackwardSafeParams] at h ⊢
        cases ht1 : tyBackwardSafe safeFuns n' v1 pt with
        | false => simp [ht1] at h
        | true =>
          simp only [ht1, ↓reduceIte] at h
          have ht2 : tyBackwardSafe safeFuns m' v2 pt = true := ih m' v1 v2 pt hm hv ht1
          rw [if_pos ht2]
          refine ihp ((px, pt) :: v1) ((px, pt) :: v2) (fun z hz => ?_) h
          by_cases hzx : z = px
          · subst hzx; simp [List.lookup]
          · have hne : (z == px) = false := beq_false_of_ne hzx
            simp only [List.lookup, hne] at hz ⊢; exact hv z hz
    intro m v1 v2 T hnm hv h
    cases m with
    | zero => omega
    | succ m' =>
      have hm' : n' ≤ m' := Nat.succ_le_succ_iff.1 hnm
      cases T with
      | TypeParameter _ | IntegerType | BooleanType | UnitType | CharType
      | RealType | StringType | BVType _ _ | FPType _ _ | RoundingModeType | PropType =>
        simp [tyBackwardSafe]
      | TupleType ts =>
        simp only [tyBackwardSafe] at h ⊢; exact hList m' v1 v2 ts hm' hv h
      | SetType u =>
        simp only [tyBackwardSafe] at h ⊢; exact ih m' v1 v2 u hm' hv h
      | BagType u =>
        simp only [tyBackwardSafe] at h ⊢; exact ih m' [] [] u hm' (fun _ hx => hx) h
      | MapType k v =>
        simp only [tyBackwardSafe, Bool.and_eq_true] at h ⊢
        exact ⟨ih m' v1 v2 k hm' hv h.1, ih m' v1 v2 v hm' hv h.2⟩
      | FunctionType ts u =>
        simp only [tyBackwardSafe, Bool.and_eq_true] at h ⊢
        exact ⟨hList m' v1 v2 ts hm' hv h.1, ih m' v1 v2 u hm' hv h.2⟩
      | ADTType _ args =>
        simp only [tyBackwardSafe] at h ⊢; exact hList m' [] [] args hm' (fun _ hx => hx) h
      | RefinementType x u p =>
        simp only [tyBackwardSafe, Bool.and_eq_true] at h ⊢
        refine ⟨ih m' v1 v2 u hm' hv h.1, exprBackwardSafe_mono_vars (fun y hy => ?_) h.2⟩
        by_cases hyx : y = x
        · subst hyx; simp [List.lookup]
        · have hne : (y == x) = false := beq_false_of_ne hyx
          simp only [List.lookup, hne] at hy ⊢; exact hv y hy
      | «PiType» ps u =>
        simp only [tyBackwardSafe] at h ⊢; exact hPs m' v1 v2 ps u hm' hv h
      | SigmaType ps u =>
        simp only [tyBackwardSafe] at h ⊢; exact hPs m' v1 v2 ps u hm' hv h

lemma tyBackwardSafeList_mono {safeFuns : List Id} (n m : Nat) (v1 v2 : List (Id × Ty)) (ts : List Ty) :
    n ≤ m →
    (∀ x, (v1.lookup x).isSome = true → (v2.lookup x).isSome = true) →
    tyBackwardSafeList safeFuns n v1 ts = true → tyBackwardSafeList safeFuns m v2 ts = true := by
  intro hnm hv h
  induction ts with
  | nil => rfl
  | cons t ts' iht =>
    simp only [tyBackwardSafeList, Bool.and_eq_true] at h ⊢
    exact ⟨tyBackwardSafe_mono n m v1 v2 t hnm hv h.1, iht h.2⟩

lemma tyBackwardSafeParams_mono {safeFuns : List Id} (n m : Nat) (v1 v2 : List (Id × Ty)) (ps : List Param) (u : Ty) :
    n ≤ m →
    (∀ x, (v1.lookup x).isSome = true → (v2.lookup x).isSome = true) →
    (match tyBackwardSafeParams safeFuns n v1 ps with
     | some vs => tyBackwardSafe safeFuns n vs u
     | none => false) = true →
    (match tyBackwardSafeParams safeFuns m v2 ps with
     | some vs => tyBackwardSafe safeFuns m vs u
     | none => false) = true := by
  intro hnm hv h
  induction ps generalizing v1 v2 with
  | nil =>
    simp only [tyBackwardSafeParams] at h ⊢
    exact tyBackwardSafe_mono n m v1 v2 u hnm hv h
  | cons p ps' ih =>
    rcases p with ⟨px, pt⟩
    simp only [tyBackwardSafeParams] at h ⊢
    cases ht1 : tyBackwardSafe safeFuns n v1 pt with
    | false => simp [ht1] at h
    | true =>
      simp only [ht1, ↓reduceIte] at h
      have ht2 : tyBackwardSafe safeFuns m v2 pt = true :=
        tyBackwardSafe_mono n m v1 v2 pt hnm hv ht1
      rw [if_pos ht2]
      refine ih ((px, pt) :: v1) ((px, pt) :: v2) (fun z hz => ?_) h
      by_cases hzx : z = px
      · subst hzx; simp [List.lookup]
      · have hne : (z == px) = false := beq_false_of_ne hzx
        simp only [List.lookup, hne] at hz ⊢; exact hv z hz

lemma tyBackwardSafe_of_ge {safeFuns : List Id} :
    ∀ (T : Ty) (n m : Nat) (v1 v2 : List (Id × Ty)),
      tySize T ≤ m →
      (∀ x, (v1.lookup x).isSome = true → (v2.lookup x).isSome = true) →
      tyBackwardSafe safeFuns n v1 T = true → tyBackwardSafe safeFuns m v2 T = true := by
  intro T n
  induction n generalizing T with
  | zero => intro _ _ _ _ _ h; simp [tyBackwardSafe] at h
  | succ n' ih =>
    have hList : ∀ (ts : List Ty) (m' : Nat) (v1 v2 : List (Id × Ty)),
        tySizeList ts ≤ m' →
        (∀ x, (v1.lookup x).isSome = true → (v2.lookup x).isSome = true) →
        tyBackwardSafeList safeFuns n' v1 ts = true →
        tyBackwardSafeList safeFuns m' v2 ts = true := by
      intro ts m' v1 v2 hm hv h
      induction ts with
      | nil => rfl
      | cons t ts' iht =>
        simp only [tySizeList] at hm
        simp only [tyBackwardSafeList, Bool.and_eq_true] at h ⊢
        exact ⟨ih t m' v1 v2 (by omega) hv h.1, iht (by omega) h.2⟩
    have hPs : ∀ (ps : List Param) (u : Ty) (m' : Nat) (v1 v2 : List (Id × Ty)),
        paramSizeList ps + tySize u ≤ m' →
        (∀ x, (v1.lookup x).isSome = true → (v2.lookup x).isSome = true) →
        (match tyBackwardSafeParams safeFuns n' v1 ps with
         | some vs => tyBackwardSafe safeFuns n' vs u
         | none => false) = true →
        (match tyBackwardSafeParams safeFuns m' v2 ps with
         | some vs => tyBackwardSafe safeFuns m' vs u
         | none => false) = true := by
      intro ps u m' v1 v2 hm hv h
      induction ps generalizing v1 v2 with
      | nil =>
        simp only [paramSizeList] at hm
        simp only [tyBackwardSafeParams] at h ⊢
        exact ih u m' v1 v2 (by omega) hv h
      | cons p ps' ihp =>
        rcases p with ⟨px, pt⟩
        simp only [paramSizeList] at hm
        simp only [tyBackwardSafeParams] at h ⊢
        cases ht1 : tyBackwardSafe safeFuns n' v1 pt with
        | false => simp [ht1] at h
        | true =>
          simp only [ht1, ↓reduceIte] at h
          have ht2 : tyBackwardSafe safeFuns m' v2 pt = true := ih pt m' v1 v2 (by omega) hv ht1
          rw [if_pos ht2]
          refine ihp ((px, pt) :: v1) ((px, pt) :: v2) (by omega) (fun z hz => ?_) h
          by_cases hzx : z = px
          · subst hzx; simp [List.lookup]
          · have hne : (z == px) = false := beq_false_of_ne hzx
            simp only [List.lookup, hne] at hz ⊢; exact hv z hz
    intro m v1 v2 hm hv h
    have hm_pos : ∃ m', m = m' + 1 := by
      have h1 : 1 ≤ tySize T := by cases T <;> simp [tySize] <;> omega
      exact ⟨m - 1, by omega⟩
    rcases hm_pos with ⟨m', rfl⟩
    cases T with
    | TypeParameter _ | IntegerType | BooleanType | UnitType | CharType
    | RealType | StringType | BVType _ _ | FPType _ _ | RoundingModeType | PropType =>
      simp [tyBackwardSafe]
    | TupleType ts =>
      simp only [tySize] at hm; simp only [tyBackwardSafe] at h ⊢
      exact hList ts m' v1 v2 (by omega) hv h
    | SetType u =>
      simp only [tySize] at hm; simp only [tyBackwardSafe] at h ⊢
      exact ih u m' v1 v2 (by omega) hv h
    | BagType u =>
      simp only [tySize] at hm; simp only [tyBackwardSafe] at h ⊢
      exact ih u m' [] [] (by omega) (fun _ hx => hx) h
    | MapType k v =>
      simp only [tySize] at hm; simp only [tyBackwardSafe, Bool.and_eq_true] at h ⊢
      exact ⟨ih k m' v1 v2 (by omega) hv h.1, ih v m' v1 v2 (by omega) hv h.2⟩
    | FunctionType ts u =>
      simp only [tySize] at hm; simp only [tyBackwardSafe, Bool.and_eq_true] at h ⊢
      exact ⟨hList ts m' v1 v2 (by omega) hv h.1, ih u m' v1 v2 (by omega) hv h.2⟩
    | ADTType _ args =>
      simp only [tySize] at hm; simp only [tyBackwardSafe] at h ⊢
      exact hList args m' [] [] (by omega) (fun _ hx => hx) h
    | RefinementType x u p =>
      simp only [tySize] at hm; simp only [tyBackwardSafe, Bool.and_eq_true] at h ⊢
      refine ⟨ih u m' v1 v2 (by omega) hv h.1, exprBackwardSafe_mono_vars (fun y hy => ?_) h.2⟩
      by_cases hyx : y = x
      · subst hyx; simp [List.lookup]
      · have hne : (y == x) = false := beq_false_of_ne hyx
        simp only [List.lookup, hne] at hy ⊢; exact hv y hy
    | «PiType» ps u =>
      simp only [tySize] at hm; simp only [tyBackwardSafe] at h ⊢
      exact hPs ps u m' v1 v2 (by omega) hv h
    | SigmaType ps u =>
      simp only [tySize] at hm; simp only [tyBackwardSafe] at h ⊢
      exact hPs ps u m' v1 v2 (by omega) hv h

lemma tyBackwardSafeList_of_ge {safeFuns : List Id} (ts : List Ty) (n m : Nat) (v1 v2 : List (Id × Ty)) :
    tySizeList ts ≤ m →
    (∀ x, (v1.lookup x).isSome = true → (v2.lookup x).isSome = true) →
    tyBackwardSafeList safeFuns n v1 ts = true → tyBackwardSafeList safeFuns m v2 ts = true := by
  intro hm hv h
  induction ts with
  | nil => rfl
  | cons t ts' iht =>
    simp only [tySizeList] at hm
    simp only [tyBackwardSafeList, Bool.and_eq_true] at h ⊢
    exact ⟨tyBackwardSafe_of_ge t n m v1 v2 (by omega) hv h.1, iht (by omega) h.2⟩

lemma tyBackwardSafeParams_of_ge {safeFuns : List Id} (ps : List Param) (u : Ty) (n m : Nat) (v1 v2 : List (Id × Ty)) :
    paramSizeList ps + tySize u ≤ m →
    (∀ x, (v1.lookup x).isSome = true → (v2.lookup x).isSome = true) →
    (match tyBackwardSafeParams safeFuns n v1 ps with
     | some vs => tyBackwardSafe safeFuns n vs u
     | none => false) = true →
    (match tyBackwardSafeParams safeFuns m v2 ps with
     | some vs => tyBackwardSafe safeFuns m vs u
     | none => false) = true := by
  intro hm hv h
  induction ps generalizing v1 v2 with
  | nil =>
    simp only [paramSizeList] at hm
    simp only [tyBackwardSafeParams] at h ⊢
    exact tyBackwardSafe_of_ge u n m v1 v2 (by omega) hv h
  | cons p ps' ih =>
    rcases p with ⟨px, pt⟩
    simp only [paramSizeList] at hm
    simp only [tyBackwardSafeParams] at h ⊢
    cases ht1 : tyBackwardSafe safeFuns n v1 pt with
    | false => simp [ht1] at h
    | true =>
      simp only [ht1, ↓reduceIte] at h
      have ht2 : tyBackwardSafe safeFuns m v2 pt = true :=
        tyBackwardSafe_of_ge pt n m v1 v2 (by omega) hv ht1
      rw [if_pos ht2]
      refine ih ((px, pt) :: v1) ((px, pt) :: v2) (by omega) (fun z hz => ?_) h
      by_cases hzx : z = px
      · subst hzx; simp [List.lookup]
      · have hne : (z == px) = false := beq_false_of_ne hzx
        simp only [List.lookup, hne] at hz ⊢; exact hv z hz

lemma tyBackwardSafe_ge_size {safeFuns : List Id} {v1 v2 : List (Id × Ty)} {T : Ty} {n : Nat}
    (hv : ∀ x, (v1.lookup x).isSome = true → (v2.lookup x).isSome = true)
    (h : tyBackwardSafe safeFuns n v1 T = true) :
    tyBackwardSafe safeFuns (tySize T + 20) v2 T = true :=
  tyBackwardSafe_of_ge T n (tySize T + 20) v1 v2 (by omega) hv h

lemma checkMatchBag_finiteBag_safe {ctx : MatchCtx} {n : Nat}
    {checkT : List (Id × Ty) → Ty → Ty → Bool}
    {checkE : List (Id × Ty) → Expr → Expr → ERes}
    {tparamsOpt : Option (List Id)} {env : List (Id × Ty)} {ps : List ExprPair} {base0 : Ty} {e1 : Expr}
    {canL : Bool}
    (h : checkMatchBag ctx n checkT checkE tparamsOpt env (.FiniteBag ps base0) e1 canL ≠ .err) :
    finiteBagBackwardSafe env ps = true := by
  simp only [checkMatchBag] at h
  split at h
  · next t1 ht1 =>
    split at h
    · next hcond =>
      simp only [Bool.and_eq_true] at hcond
      exact hcond.2
    · exact absurd rfl h
  · exact absurd rfl h

lemma tySize_resolve_ge1 (T : Ty) : 1 ≤ tySize T := by
  cases T <;> simp [tySize] <;> omega

lemma tySizeList_resolve_ge1 (ts : List Ty) : 1 ≤ tySizeList ts := by
  cases ts <;> simp [tySizeList] <;> omega

lemma tyBackwardSafe_resolve_fo {O : Oracle} (hO : O.Sound) {N : BagNames} {inv bi eq b1 b2 : Id}
    {R0 Re : InputRead} (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    {tparamsOpt : Option (List Id)} {rk rfo : List Id} {etys0 : List TypeBinding}
    (hTB : TenvBound O hG tparamsOpt rk rfo etys0)
    (T : Ty) (n : Nat) (v1 v2 : List (Id × Ty)) :
    (∀ x, (v1.lookup x).isSome = true → (v2.lookup x).isSome = true) →
    firstOrderTy hG.foSorts T = true →
    tpsAllowed tparamsOpt rfo hG.allBound T = true →
    freeTpsBound tparamsOpt hG.allBound T = true →
    tyBackwardSafe hG.backwardSafeFuns n v1 T = true →
    tyBackwardSafe hG.backwardSafeFuns (tySize (O.resolve etys0 T) + 20) v2 (O.resolve etys0 T) = true := by
  suffices hmain : ∀ (n : Nat) (T : Ty) (v1 v2 : List (Id × Ty)),
      (∀ x, (v1.lookup x).isSome = true → (v2.lookup x).isSome = true) →
      firstOrderTy hG.foSorts T = true →
      tpsAllowed tparamsOpt rfo hG.allBound T = true →
      freeTpsBound tparamsOpt hG.allBound T = true →
      tyBackwardSafe hG.backwardSafeFuns n v1 T = true →
      tyBackwardSafe hG.backwardSafeFuns (tySize (O.resolve etys0 T) + 20) v2 (O.resolve etys0 T) = true from
    hmain n T v1 v2
  intro n
  induction n with
  | zero => intro T v1 v2 _ _ _ _ h; simp [tyBackwardSafe] at h
  | succ n' ih =>
    have hList : ∀ (ts : List Ty) (m : Nat) (v1 v2 : List (Id × Ty)),
        (∀ x, (v1.lookup x).isSome = true → (v2.lookup x).isSome = true) →
        noFnSyntaxTys hG.foSorts ts = true →
        tpsAllowed tparamsOpt rfo hG.allBound (.TupleType ts) = true →
        freeTpsBound tparamsOpt hG.allBound (.TupleType ts) = true →
        tySizeList (O.resolve_all etys0 ts) ≤ m →
        tyBackwardSafeList hG.backwardSafeFuns n' v1 ts = true →
        tyBackwardSafeList hG.backwardSafeFuns m v2 (O.resolve_all etys0 ts) = true := by
      intro ts
      induction ts with
      | nil => intro m v1 v2 _ _ _ _ _ _; rw [hO.resolve_all]; rfl
      | cons t ts' iht =>
        intro m v1 v2 hv hfo hta hfb hm h
        have hres := hO.resolve_all etys0 (t :: ts'); dsimp only at hres
        rw [hres] at hm ⊢; simp only [tySizeList] at hm
        simp only [noFnSyntaxTys, Bool.and_eq_true] at hfo
        simp only [tyBackwardSafeList, Bool.and_eq_true] at h ⊢
        have ht := ih t v1 v2 hv hfo.1
          (tpsAllowed_of_free (fun z hz => by simp [freeTpsTy, freeTpsTys]; exact Or.inl hz) hta)
          (freeTpsBound_of_free (fun z hz => by simp [freeTpsTy, freeTpsTys]; exact Or.inl hz) hfb) h.1
        refine ⟨tyBackwardSafe_of_ge _ _ _ _ _ (by omega) (fun _ hx => hx) ht,
          iht m v1 v2 hv hfo.2
            (tpsAllowed_of_free (fun z hz => by simp [freeTpsTy, freeTpsTys]; exact Or.inr hz) hta)
            (freeTpsBound_of_free (fun z hz => by simp [freeTpsTy, freeTpsTys]; exact Or.inr hz) hfb)
            (by omega) h.2⟩
    intro T v1 v2 hv hfo hta hfb h
    cases T with
    | TypeParameter a =>
      cases hopt : tparamsOpt with
      | none => rw [hTB.1 hopt, hO.resolve]; simp [lookup_type, tyBackwardSafe, tySize]
      | some tps =>
        rcases tpsAllowed_all hta tps hopt a (by simp [freeTpsTy]) with har | hnt | hna
        · exact tyBackwardSafe_ge_size (fun _ hx => by simp at hx) (hTB.2.2.1 a har).2
        · rcases freeTpsBound_all hfb tps hopt a (by simp [freeTpsTy]) with hat | hna'
          · exact absurd hat hnt
          · rw [hO.resolve]; simp [hTB.2.2.2 a hna', tyBackwardSafe, tySize]
        · rw [hO.resolve]; simp [hTB.2.2.2 a hna, tyBackwardSafe, tySize]
    | IntegerType | BooleanType | UnitType | CharType | RealType | StringType
    | BVType _ _ | FPType _ _ | RoundingModeType =>
      rw [hO.resolve]; simp [tyBackwardSafe, tySize]
    | TupleType ts =>
      rw [hO.resolve]; simp only [firstOrderTy, noFnSyntaxTy] at hfo
      simp only [tyBackwardSafe] at h
      simp only [tySize, tyBackwardSafe]
      exact hList ts (1 + tySizeList (O.resolve_all etys0 ts) + 19) v1 v2
        hv hfo (tpsAllowed_of_free (fun _ hz => hz) hta) (freeTpsBound_of_free (fun _ hz => hz) hfb)
        (by omega) h
    | SetType u =>
      rw [hO.resolve]; simp only [firstOrderTy, noFnSyntaxTy] at hfo
      simp only [tyBackwardSafe] at h
      have hu := ih u v1 v2 hv hfo hta hfb h
      simp only [tySize, tyBackwardSafe]
      exact tyBackwardSafe_mono _ _ _ _ _ (by omega) (fun _ hx => hx) hu
    | BagType u =>
      rw [hO.resolve]; simp only [firstOrderTy, noFnSyntaxTy] at hfo
      simp only [tyBackwardSafe] at h
      have hu := ih u [] [] (fun _ hx => hx) hfo hta hfb h
      simp only [tySize, tyBackwardSafe]
      exact tyBackwardSafe_mono _ _ _ _ _ (by omega) (fun _ hx => hx) hu
    | MapType k v =>
      rw [hO.resolve]; simp only [firstOrderTy, noFnSyntaxTy, Bool.and_eq_true] at hfo
      simp only [tyBackwardSafe, Bool.and_eq_true] at h
      have hk := ih k v1 v2 hv hfo.1
        (tpsAllowed_of_free (fun z hz => by simp [freeTpsTy]; exact Or.inl hz) hta)
        (freeTpsBound_of_free (fun z hz => by simp [freeTpsTy]; exact Or.inl hz) hfb) h.1
      have hvv := ih v v1 v2 hv hfo.2
        (tpsAllowed_of_free (fun z hz => by simp [freeTpsTy]; exact Or.inr hz) hta)
        (freeTpsBound_of_free (fun z hz => by simp [freeTpsTy]; exact Or.inr hz) hfb) h.2
      simp only [tySize, tyBackwardSafe, Bool.and_eq_true]
      exact ⟨tyBackwardSafe_mono _ _ _ _ _ (by omega) (fun _ hx => hx) hk,
        tyBackwardSafe_mono _ _ _ _ _ (by omega) (fun _ hx => hx) hvv⟩
    | ADTType s args =>
      rw [hO.resolve]; simp only [firstOrderTy, noFnSyntaxTy, Bool.and_eq_true] at hfo
      simp only [tyBackwardSafe] at h
      simp only [tySize, tyBackwardSafe]
      exact hList args (1 + tySizeList (O.resolve_all etys0 args) + 19) [] []
        (fun _ hx => hx) hfo.2 (tpsAllowed_of_free (fun _ hz => hz) hta)
        (freeTpsBound_of_free (fun _ hz => hz) hfb) (by omega) h
    | RefinementType x u p =>
      rw [hO.resolve]; simp only [firstOrderTy, noFnSyntaxTy] at hfo
      simp only [tyBackwardSafe, Bool.and_eq_true] at h
      have hu := ih u v1 v2 hv hfo
        (tpsAllowed_of_free (fun z hz => by simp [freeTpsTy]; exact hz) hta)
        (freeTpsBound_of_free (fun z hz => by simp [freeTpsTy]; exact hz) hfb) h.1
      simp only [tySize, tyBackwardSafe, Bool.and_eq_true]
      refine ⟨tyBackwardSafe_mono _ _ _ _ _ (by omega) (fun _ hx => hx) hu, exprBackwardSafe_mono_vars (fun y hy => ?_) h.2⟩
      by_cases hyx : y = x
      · subst hyx; simp [List.lookup]
      · have hne : (y == x) = false := beq_false_of_ne hyx
        simp only [List.lookup, hne] at hy ⊢; exact hv y hy
    | FunctionType _ _ => simp [firstOrderTy, noFnSyntaxTy] at hfo
    | PropType => simp [firstOrderTy, noFnSyntaxTy] at hfo
    | «PiType» _ _ => simp [firstOrderTy, noFnSyntaxTy] at hfo
    | SigmaType _ _ => simp [firstOrderTy, noFnSyntaxTy] at hfo

lemma tyBackwardSafeList_resolve_fo {O : Oracle} (hO : O.Sound) {N : BagNames} {inv bi eq b1 b2 : Id}
    {R0 Re : InputRead} (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    {tparamsOpt : Option (List Id)} {rk rfo : List Id} {etys0 : List TypeBinding}
    (hTB : TenvBound O hG tparamsOpt rk rfo etys0)
    (ts : List Ty) (n m : Nat) (v1 v2 : List (Id × Ty)) :
    (∀ x, (v1.lookup x).isSome = true → (v2.lookup x).isSome = true) →
    noFnSyntaxTys hG.foSorts ts = true →
    tpsAllowed tparamsOpt rfo hG.allBound (.TupleType ts) = true →
    freeTpsBound tparamsOpt hG.allBound (.TupleType ts) = true →
    tySizeList (O.resolve_all etys0 ts) ≤ m →
    tyBackwardSafeList hG.backwardSafeFuns n v1 ts = true →
    tyBackwardSafeList hG.backwardSafeFuns m v2 (O.resolve_all etys0 ts) = true := by
  intro hv hfo hta hfb hm h
  induction ts with
  | nil => rw [hO.resolve_all]; rfl
  | cons t ts' iht =>
    have hres := hO.resolve_all etys0 (t :: ts'); dsimp only at hres
    rw [hres] at hm ⊢; simp only [tySizeList] at hm
    simp only [noFnSyntaxTys, Bool.and_eq_true] at hfo
    simp only [tyBackwardSafeList, Bool.and_eq_true] at h ⊢
    have ht := tyBackwardSafe_resolve_fo hO hG hTB t n v1 v2 hv hfo.1
      (tpsAllowed_of_free (fun z hz => by simp [freeTpsTy, freeTpsTys]; exact Or.inl hz) hta)
      (freeTpsBound_of_free (fun z hz => by simp [freeTpsTy, freeTpsTys]; exact Or.inl hz) hfb) h.1
    exact ⟨tyBackwardSafe_of_ge _ _ _ _ _ (by omega) (fun _ hx => hx) ht,
      iht hfo.2 (tpsAllowed_of_free (fun z hz => by simp [freeTpsTy, freeTpsTys]; exact Or.inr hz) hta)
        (freeTpsBound_of_free (fun z hz => by simp [freeTpsTy, freeTpsTys]; exact Or.inr hz) hfb)
        (by omega) h.2⟩

lemma checkMatchTy_Refinement_inv {ctx : MatchCtx} {tparamsOpt : Option (List Id)}
    {n : Nat} {env : List (Id × Ty)} {x0 : Id} {b0 : Ty} {p0 : Expr} {t1 : Ty}
    (h : checkMatchTy ctx tparamsOpt (n + 1) env (.RefinementType x0 b0 p0) t1 = true) :
    ∃ x1 b1 p1, t1 = .RefinementType x1 b1 p1 ∧ x0 = x1 ∧
      checkMatchTy ctx tparamsOpt n env b0 b1 = true ∧
      propResOk (checkMatchExpr ctx tparamsOpt n ((x0, erase b0) :: env) p0 p1) = true := by
  cases t1 with
  | RefinementType x1 b1 p1 =>
    simp only [checkMatchTy, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨x1, b1, p1, rfl, h.1.1, h.1.2, h.2⟩
  | _ => simp [checkMatchTy] at h

lemma checkMatchBag_not_err_finiteBag {ctx : MatchCtx} {n : Nat}
    {checkT : List (Id × Ty) → Ty → Ty → Bool}
    {checkE : List (Id × Ty) → Expr → Expr → ERes}
    {tparamsOpt : Option (List Id)} {env : List (Id × Ty)} {ps : List ExprPair} {base0 : Ty} {e1 : Expr}
    {canL : Bool}
    (h : checkMatchBag ctx n checkT checkE tparamsOpt env (.FiniteBag ps base0) e1 canL ≠ .err) :
    finiteBagBackwardSafe env ps = true := checkMatchBag_finiteBag_safe h

lemma isVarOrPureLit_exprBackwardSafe {safeFuns : List Id} {vars : List (Id × Ty)} {e : Expr}
    (h : isVarOrPureLit vars e = true) : exprBackwardSafe safeFuns vars e = true := by
  cases e <;> simp [isVarOrPureLit, isPureLiteral, exprBackwardSafe] at h ⊢ <;> exact h

lemma checkElemBranch_pos_ok {n : Nat} {leafId elemId : Id}
    {checkE : Expr → Expr → ERes} {checkR0 : Expr → ERes} {t' elTy : Ty}
    {k0 : Expr} {i : Int} (hi : 0 < i) {elemE : Expr} {mk1 : Option Expr}
    (h : checkElemBranch n leafId elemId checkE checkR0 t' elTy k0 (.IntegerLiteral i) elemE = some mk1) :
    ∃ k1, checkE k0 k1 ≠ .err := by
  simp only [checkElemBranch, if_pos hi] at h
  cases elemE with
  | ADT c args xs =>
    cases args with
    | cons te args' => cases args' with
      | nil => cases xs with
        | cons k1 xs' => cases xs' with
          | cons v1 xs'' => cases v1 with
            | IntegerLiteral j => cases xs'' with
              | nil =>
                simp only at h
                split at h
                · cases hce : checkE k0 k1 <;> simp [hce] at h <;> exact ⟨k1, by simp [hce]⟩
                · simp at h
              | cons _ _ => simp at h
            | _ => simp at h
          | nil => simp at h
        | nil => simp at h
      | cons _ _ => simp at h
    | nil => simp at h
  | IfExpr cond th el =>
    cases cond with
    | GreaterThan c1 z1 => cases z1 with
      | IntegerLiteral z0 =>
        by_cases hz : z0 = 0
        · subst hz
          cases th with
          | ADT c args xs => cases args with
            | cons te args' => cases args' with
              | nil => cases xs with
                | cons k1 xs' => cases xs' with
                  | cons v1 xs'' => cases xs'' with
                    | nil => cases el with
                      | ADT cl al xl => cases al with
                        | cons tl al' => cases al' with
                          | nil => cases xl with
                            | nil =>
                              simp only at h
                              split at h
                              · cases hce : checkE k0 k1 <;> simp [hce] at h <;> exact ⟨k1, by simp [hce]⟩
                              · simp at h
                            | cons _ _ => simp at h
                          | cons _ _ => simp at h
                        | nil => simp at h
                      | _ => simp at h
                    | cons _ _ => simp at h
                  | nil => simp at h
                | nil => simp at h
              | cons _ _ => simp at h
            | nil => simp at h
          | _ => simp at h
        · simp [hz] at h
      | _ => simp at h
    | _ => simp at h
  | _ => simp at h

lemma finiteBagFold_nil_seen {n : Nat} {N : BagNames} {checkE : Expr → Expr → ERes}
    {checkR0 : Expr → ERes} {t' elTy : Ty} {e1 : Expr} {seen : List (Expr × Option Expr)}
    (h : finiteBagFold n N checkE checkR0 t' elTy [] e1 = some seen) : seen = [] := by
  by_cases hform : ∃ cl tl, e1 = .ADT cl [tl] []
  · rcases hform with ⟨cl, tl, rfl⟩
    rw [finiteBagFold.eq_1] at h
    split at h
    · cases h; rfl
    · cases h
  · rw [finiteBagFold.eq_6] at h
    · cases h
    · intro cl tl _ h2; exact hform ⟨cl, tl, h2⟩
    · intro k0' i' ce te k1 j h1 _; cases h1
    · intro k0' v0 cn tn cl tl elemE h1 _; cases h1
    · intro k0' v0 rest cond acc cn tn acc2 elemE h1 _; cases h1

lemma finiteBagFold_pos_singleton_ok {n : Nat} {N : BagNames}
    {checkE : Expr → Expr → ERes} {checkR0 : Expr → ERes} {t' elTy : Ty}
    {k0 : Expr} {i : Int} (hi : 0 < i) {e1 : Expr} {res : List (Expr × Option Expr)}
    (h : finiteBagFold n N checkE checkR0 t' elTy [.ExprPair k0 (.IntegerLiteral i)] e1 = some res) :
    ∃ k1, checkE k0 k1 ≠ .err := by
  by_cases h2 : ∃ ce te k1 j, e1 = .ADT ce [te] [k1, .IntegerLiteral j]
  · rcases h2 with ⟨ce, te, k1, j, rfl⟩
    rw [finiteBagFold.eq_2] at h
    split at h
    · cases hce : checkE k0 k1 <;> simp [hce] at h <;> exact ⟨k1, by simp [hce]⟩
    · cases h
  · by_cases h3 : ∃ cn tn cl tl elemE, e1 = .ADT cn [tn] [.IntegerLiteral 0, .ADT cl [tl] [], elemE]
    · rcases h3 with ⟨cn, tn, cl, tl, elemE, rfl⟩
      rw [finiteBagFold.eq_3] at h
      split at h
      · split at h
        · next heq => exact checkElemBranch_pos_ok hi heq
        · cases h
      · cases h
    · by_cases h4 : ∃ cond acc cn tn acc2 elemE, e1 = .IfExpr cond acc (.ADT cn [tn] [.IntegerLiteral 0, acc2, elemE])
      · rcases h4 with ⟨cond, acc, cn, tn, acc2, elemE, rfl⟩
        by_cases hcond : cond = .BooleanLiteral false
        · subst hcond
          rw [finiteBagFold.eq_4] at h
          split at h
          · split at h
            · split at h
              · next heq => exact checkElemBranch_pos_ok hi heq
              · cases h
            · cases h
          · cases h
        · rw [finiteBagFold.eq_5] at h
          · split at h
            · cases hrest : finiteBagFold n N checkE checkR0 t' elTy [] acc with
              | none => rw [hrest] at h; cases h
              | some seen =>
                obtain rfl := finiteBagFold_nil_seen hrest
                rw [hrest] at h; dsimp only at h
                cases hcb : checkElemBranch n N.leaf N.elem checkE checkR0 t' elTy k0 (.IntegerLiteral i) elemE with
                | none => rw [hcb] at h; cases h
                | some mk1 => rw [hcb] at h; cases h
            · cases h
          · exact hcond
      · rw [finiteBagFold.eq_6] at h
        · cases h
        · intro _ _ h1 _; cases h1
        · intro _ _ ce te k1 j _ h2'; exact h2 ⟨ce, te, k1, j, h2'⟩
        · intro _ _ cn tn cl tl elemE _ h3'; exact h3 ⟨cn, tn, cl, tl, elemE, h3'⟩
        · intro _ _ _ cond acc cn tn acc2 elemE _ h4'; exact h4 ⟨cond, acc, cn, tn, acc2, elemE, h4'⟩

lemma checkMatchParams_append {ctx : MatchCtx} {tparamsOpt : Option (List Id)} {n : Nat} :
    ∀ {ps0 ps1 : List Param} {env env' : List (Id × Ty)},
      checkMatchParams ctx tparamsOpt n env ps0 ps1 = some env' →
      ∃ pfx : List (Id × Ty), env' = pfx ++ env ∧ pfx = ps0.reverse.map fun | Param.Param x t => (x, erase t) := by
  intro ps0
  induction ps0 with
  | nil =>
    intro ps1 env env' h
    cases ps1 with
    | nil => simp only [checkMatchParams] at h; cases h; exact ⟨[], rfl, rfl⟩
    | cons _ _ => simp [checkMatchParams] at h
  | cons p0 ps0' ih =>
    intro ps1 env env' h
    rcases p0 with ⟨x0, t0⟩
    cases ps1 with
    | nil => simp [checkMatchParams] at h
    | cons p1 ps1' =>
      rcases p1 with ⟨x1, t1⟩
      simp only [checkMatchParams] at h
      split at h
      · obtain ⟨pfx, heq, hpfx⟩ := ih h
        refine ⟨pfx ++ [(x0, erase t0)], ?_, ?_⟩
        · rw [heq, List.append_assoc]; rfl
        · simp [hpfx]
      · cases h

lemma mergeERes_not_err {n : Nat} {r1 r2 : ERes} (h : mergeERes n r1 r2 ≠ .err) :
    r1 ≠ .err ∧ r2 ≠ .err := by
  cases r1 <;> cases r2 <;> simp [mergeERes] at h ⊢

lemma boolResOk_not_err {r : ERes} (h : boolResOk r = true) : r ≠ .err := by
  intro hbad; subst hbad; simp [boolResOk] at h

lemma propResOk_not_err {r : ERes} (h : propResOk r = true) : r ≠ .err := by
  intro hbad; subst hbad; simp [propResOk] at h

lemma mergeListERes_not_err {n : Nat} :
    ∀ {ts : List Ty} {rs : List ERes}, mergeListERes n ts rs = true → ∀ r ∈ rs, r ≠ .err := by
  intro ts
  induction ts with
  | nil =>
    intro rs h q hq
    cases rs with
    | nil => nomatch hq
    | cons _ _ => simp [mergeListERes] at h
  | cons t ts' ih =>
    intro rs h q hq
    cases rs with
    | nil => simp [mergeListERes] at h
    | cons r rs' =>
      simp only [mergeListERes, List.length_cons, Nat.add_right_cancel_iff, beq_iff_eq,
        List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
      rcases List.mem_cons.1 hq with rfl | hq'
      · intro hbad
        have hf := h.2.1
        subst hbad
        simp at hf
      · refine ih (rs := rs') ?_ q hq'
        simp only [mergeListERes, beq_iff_eq, Bool.and_eq_true]
        exact ⟨h.1, h.2.2⟩

lemma lookup_isSome_iff_mem_fst (xs : List (Id × Ty)) (z : Id) :
    (xs.lookup z).isSome = true ↔ ∃ p ∈ xs, p.1 = z := by
  induction xs with
  | nil => simp [List.lookup]
  | cons hd tl ih =>
    rcases hd with ⟨w, t⟩
    by_cases hzw : z = w
    · subst hzw; simp [List.lookup]
    · have hne : (z == w) = false := beq_false_of_ne hzw
      simp only [List.lookup, hne, ih, List.mem_cons]
      constructor
      · rintro ⟨p, hp, hp1⟩; exact ⟨p, Or.inr hp, hp1⟩
      · rintro ⟨p, rfl | hp, hp1⟩
        · exact absurd hp1.symm hzw
        · exact ⟨p, hp, hp1⟩

lemma lookup_rev_param_isSome (ps0 : List Param) (env : List (Id × Ty)) (z : Id) :
    (((ps0.reverse.map fun | Param.Param x t => (x, erase t)) ++ env).lookup z).isSome = true ↔
      (((ps0.map fun | Param.Param x t => (x, t)) ++ env).lookup z).isSome = true := by
  rw [lookup_isSome_iff_mem_fst, lookup_isSome_iff_mem_fst]
  simp only [List.mem_append, List.mem_map, List.mem_reverse]
  constructor
  · rintro ⟨p, ⟨⟨x, t⟩, hp, hpt⟩ | henv, hp1⟩
    · cases hpt; exact ⟨(x, t), Or.inl ⟨Param.Param x t, hp, rfl⟩, hp1⟩
    · exact ⟨p, Or.inr henv, hp1⟩
  · rintro ⟨p, ⟨⟨x, t⟩, hp, hpt⟩ | henv, hp1⟩
    · cases hpt; exact ⟨(x, erase t), Or.inl ⟨Param.Param x t, hp, rfl⟩, hp1⟩
    · exact ⟨p, Or.inr henv, hp1⟩

lemma exprsBackwardSafe_of_forall {safeFuns : List Id} {v1 v2 : List (Id × Ty)} :
    ∀ {as0 as1 : List Expr},
      as0.length = as1.length →
      (∀ q ∈ as0.zip as1, exprBackwardSafe safeFuns v2 q.1 = true → exprBackwardSafe safeFuns v1 q.1 = true) →
      exprsBackwardSafe safeFuns v2 as0 = true →
      exprsBackwardSafe safeFuns v1 as0 = true
  | [], [], _, _, _ => rfl
  | a0 :: as0', a1 :: as1', hlen, h, hbwd => by
    simp only [exprsBackwardSafe, Bool.and_eq_true] at hbwd ⊢
    exact ⟨h (a0, a1) List.mem_cons_self hbwd.1,
      exprsBackwardSafe_of_forall (Nat.succ.inj hlen) (fun q hq => h q (List.mem_cons_of_mem _ hq)) hbwd.2⟩
  | [], _ :: _, hlen, _, _ => by cases hlen
  | _ :: _, [], hlen, _, _ => by cases hlen

lemma pairsBackwardSafe_of_forall {safeFuns : List Id} {v1 v2 : List (Id × Ty)} :
    ∀ {ps0 ps1 : List ExprPair},
      ps0.length = ps1.length →
      (∀ q ∈ ps0.zip ps1, ∀ k v, q.1 = .ExprPair k v →
        (exprBackwardSafe safeFuns v2 k = true → exprBackwardSafe safeFuns v1 k = true) ∧
        (exprBackwardSafe safeFuns v2 v = true → exprBackwardSafe safeFuns v1 v = true)) →
      pairsBackwardSafe safeFuns v2 ps0 = true →
      pairsBackwardSafe safeFuns v1 ps0 = true
  | [], [], _, _, _ => rfl
  | .ExprPair k0 v0 :: ps0', .ExprPair k1 v1 :: ps1', hlen, h, hbwd => by
    simp only [pairsBackwardSafe, Bool.and_eq_true] at hbwd ⊢
    have hq := h (.ExprPair k0 v0, .ExprPair k1 v1) List.mem_cons_self k0 v0 rfl
    exact ⟨⟨hq.1 hbwd.1.1, hq.2 hbwd.1.2⟩,
      pairsBackwardSafe_of_forall (Nat.succ.inj hlen) (fun q hq' => h q (List.mem_cons_of_mem _ hq')) hbwd.2⟩
  | [], _ :: _, hlen, _, _ => by cases hlen
  | _ :: _, [], hlen, _, _ => by cases hlen

lemma finiteBagBackwardSafe_singleton_not_int {vars : List (Id × Ty)} {k c : Expr}
    (hc : ∀ i, c ≠ .IntegerLiteral i)
    (h : finiteBagBackwardSafe vars [.ExprPair k c] = true) :
    isVarOrPureLit vars k = true ∧ isVarOrPureLit vars c = true := by
  unfold finiteBagBackwardSafe at h
  split at h
  · contradiction
  · next heq => cases heq; exact absurd rfl (hc _)
  · simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
    exact h

private lemma checkMatchOps_sub_u1 {ctx : MatchCtx} {n : Nat}
    {checkT : List (Id × Ty) → Ty → Ty → Bool}
    {checkE checkEProp : List (Id × Ty) → Expr → Expr → ERes}
    {tparamsOpt : Option (List Id)} {env1 env2 : List (Id × Ty)}
    {e0 e1 : Expr}
    (h : checkMatchOps ctx n checkT checkE checkEProp tparamsOpt env1 e0 e1 ≠ .err)
    (hsub1 : ∀ a0 a1, checkE env1 a0 a1 ≠ .err →
      exprBackwardSafe ctx.backwardSafeFuns env2 a0 = true →
      exprBackwardSafe ctx.backwardSafeFuns env1 a0 = true)
    (hbwd : exprBackwardSafe ctx.backwardSafeFuns env2 e0 = true)
    (hdom : ∃ a0, e0 = .StringLength a0 ∨ e0 = .UMinus a0 ∨ e0 = .BVNot a0 ∨
      e0 = .BVUnsignedToSigned a0 ∨ e0 = .BVSignedToUnsigned a0 ∨ e0 = .BVToInt a0) :
    exprBackwardSafe ctx.backwardSafeFuns env1 e0 = true := by
  rcases hdom with ⟨a0, rfl | rfl | rfl | rfl | rfl | rfl⟩ <;>
    (cases e1 <;> first
      | exact False.elim (h rfl)
      | (simp only [checkMatchOps] at h
         rename_i a1
         exact hsub1 a0 a1 (by cases h1 : checkE env1 a0 a1 <;> simp [h1] at h ⊢) hbwd))

private lemma checkMatchOps_sub_u2 {ctx : MatchCtx} {n : Nat}
    {checkT : List (Id × Ty) → Ty → Ty → Bool}
    {checkE checkEProp : List (Id × Ty) → Expr → Expr → ERes}
    {tparamsOpt : Option (List Id)} {env1 env2 : List (Id × Ty)}
    {e0 e1 : Expr}
    (h : checkMatchOps ctx n checkT checkE checkEProp tparamsOpt env1 e0 e1 ≠ .err)
    (hsub1 : ∀ a0 a1, checkE env1 a0 a1 ≠ .err →
      exprBackwardSafe ctx.backwardSafeFuns env2 a0 = true →
      exprBackwardSafe ctx.backwardSafeFuns env1 a0 = true)
    (hbwd : exprBackwardSafe ctx.backwardSafeFuns env2 e0 = true)
    (hdom : ∃ a0, e0 = .FPUMinus a0 ∨ e0 = .FPAbs a0 ∨ e0 = .FPToReal a0 ∨
      e0 = .FPIsZero a0 ∨ e0 = .FPIsInfinite a0 ∨ e0 = .FPIsNaN a0 ∨
      e0 = .FPIsNegative a0 ∨ e0 = .FPIsPositive a0 ∨ e0 = .FPIsNormal a0 ∨
      e0 = .FPIsSubnormal a0) :
    exprBackwardSafe ctx.backwardSafeFuns env1 e0 = true := by
  rcases hdom with ⟨a0, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩ <;>
    (cases e1 <;> first
      | exact False.elim (h rfl)
      | (simp only [checkMatchOps] at h
         rename_i a1
         exact hsub1 a0 a1 (by cases h1 : checkE env1 a0 a1 <;> simp [h1] at h ⊢) hbwd))

private lemma checkMatchOps_sub_u_if {ctx : MatchCtx} {n : Nat}
    {checkT : List (Id × Ty) → Ty → Ty → Bool}
    {checkE checkEProp : List (Id × Ty) → Expr → Expr → ERes}
    {tparamsOpt : Option (List Id)} {env1 env2 : List (Id × Ty)}
    {e0 e1 : Expr}
    (h : checkMatchOps ctx n checkT checkE checkEProp tparamsOpt env1 e0 e1 ≠ .err)
    (hsub1 : ∀ a0 a1, checkE env1 a0 a1 ≠ .err →
      exprBackwardSafe ctx.backwardSafeFuns env2 a0 = true →
      exprBackwardSafe ctx.backwardSafeFuns env1 a0 = true)
    (hbwd : exprBackwardSafe ctx.backwardSafeFuns env2 e0 = true)
    (hdom : (∃ a0 w0, e0 = .BVNarrowingCast a0 w0 ∨ e0 = .BVWideningCast a0 w0) ∨
      (∃ w0 s0 a0, e0 = .IntToBV w0 s0 a0) ∨
      (∃ fe fs a0, e0 = .FPFromBinary fe fs a0) ∨
      (∃ t0 i0, e0 = .TupleSelect t0 i0)) :
    exprBackwardSafe ctx.backwardSafeFuns env1 e0 = true := by
  rcases hdom with ⟨a0, w0, rfl | rfl⟩ | ⟨w0, s0, a0, rfl⟩ | ⟨fe, fs, a0, rfl⟩ | ⟨t0, i0, rfl⟩
  · cases e1 with
    | BVNarrowingCast a1 w1 =>
      simp only [checkMatchOps] at h
      split at h
      · exact hsub1 a0 a1 (by cases h1 : checkE env1 a0 a1 <;> simp [h1] at h ⊢) hbwd
      · exact absurd rfl h
    | _ => exact False.elim (h rfl)
  · cases e1 with
    | BVWideningCast a1 w1 =>
      simp only [checkMatchOps] at h
      split at h
      · exact hsub1 a0 a1 (by cases h1 : checkE env1 a0 a1 <;> simp [h1] at h ⊢) hbwd
      · exact absurd rfl h
    | _ => exact False.elim (h rfl)
  · cases e1 with
    | IntToBV w1 s1 a1 =>
      simp only [checkMatchOps] at h
      split at h
      · exact hsub1 a0 a1 (by cases h1 : checkE env1 a0 a1 <;> simp [h1] at h ⊢) hbwd
      · exact absurd rfl h
    | _ => exact False.elim (h rfl)
  · cases e1 with
    | FPFromBinary fe1 fs1 a1 =>
      simp only [checkMatchOps] at h
      split at h
      · exact hsub1 a0 a1 (by cases h1 : checkE env1 a0 a1 <;> simp [h1] at h ⊢) hbwd
      · exact absurd rfl h
    | _ => exact False.elim (h rfl)
  · cases e1 with
    | TupleSelect t1 i1 =>
      simp only [checkMatchOps] at h
      split at h
      · exact hsub1 t0 t1 (by cases h1 : checkE env1 t0 t1 <;> simp [h1] at h ⊢) hbwd
      · exact absurd rfl h
    | _ => exact False.elim (h rfl)

private lemma checkMatchOps_sub_b1 {ctx : MatchCtx} {n : Nat}
    {checkT : List (Id × Ty) → Ty → Ty → Bool}
    {checkE checkEProp : List (Id × Ty) → Expr → Expr → ERes}
    {tparamsOpt : Option (List Id)} {env1 env2 : List (Id × Ty)}
    {e0 e1 : Expr}
    (h : checkMatchOps ctx n checkT checkE checkEProp tparamsOpt env1 e0 e1 ≠ .err)
    (hsub1 : ∀ a0 a1, checkE env1 a0 a1 ≠ .err →
      exprBackwardSafe ctx.backwardSafeFuns env2 a0 = true →
      exprBackwardSafe ctx.backwardSafeFuns env1 a0 = true)
    (hbwd : exprBackwardSafe ctx.backwardSafeFuns env2 e0 = true)
    (hdom : ∃ a0 b0, e0 = .Plus a0 b0 ∨ e0 = .Minus a0 b0 ∨ e0 = .Times a0 b0 ∨
      e0 = .Division a0 b0 ∨ e0 = .Remainder a0 b0 ∨ e0 = .Modulo a0 b0 ∨
      e0 = .LessThan a0 b0 ∨ e0 = .GreaterThan a0 b0 ∨ e0 = .LessEquals a0 b0 ∨ e0 = .GreaterEquals a0 b0) :
    exprBackwardSafe ctx.backwardSafeFuns env1 e0 = true := by
  rcases hdom with ⟨a0, b0, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩ <;>
    (cases e1 <;> first
      | exact False.elim (h rfl)
      | (simp only [checkMatchOps] at h
         rename_i a1 b1
         have hm : mergeERes n (checkE env1 a0 a1) (checkE env1 b0 b1) ≠ .err := by
           cases h1 : mergeERes n (checkE env1 a0 a1) (checkE env1 b0 b1) <;> simp [h1] at h ⊢
         have hsub := mergeERes_not_err hm
         simp only [exprBackwardSafe, Bool.and_eq_true] at hbwd ⊢
         exact ⟨hsub1 a0 a1 hsub.1 hbwd.1, hsub1 b0 b1 hsub.2 hbwd.2⟩))

private lemma checkMatchOps_sub_b2 {ctx : MatchCtx} {n : Nat}
    {checkT : List (Id × Ty) → Ty → Ty → Bool}
    {checkE checkEProp : List (Id × Ty) → Expr → Expr → ERes}
    {tparamsOpt : Option (List Id)} {env1 env2 : List (Id × Ty)}
    {e0 e1 : Expr}
    (h : checkMatchOps ctx n checkT checkE checkEProp tparamsOpt env1 e0 e1 ≠ .err)
    (hsub1 : ∀ a0 a1, checkE env1 a0 a1 ≠ .err →
      exprBackwardSafe ctx.backwardSafeFuns env2 a0 = true →
      exprBackwardSafe ctx.backwardSafeFuns env1 a0 = true)
    (hbwd : exprBackwardSafe ctx.backwardSafeFuns env2 e0 = true)
    (hdom : ∃ a0 b0, e0 = .BVAnd a0 b0 ∨ e0 = .BVOr a0 b0 ∨ e0 = .BVXor a0 b0 ∨
      e0 = .BVShiftLeft a0 b0 ∨ e0 = .BVAShiftRight a0 b0 ∨ e0 = .BVLShiftRight a0 b0 ∨
      e0 = .FPEquals a0 b0 ∨ e0 = .FPLessThan a0 b0 ∨ e0 = .FPGreaterThan a0 b0 ∨
      e0 = .FPLessEquals a0 b0 ∨ e0 = .FPGreaterEquals a0 b0) :
    exprBackwardSafe ctx.backwardSafeFuns env1 e0 = true := by
  rcases hdom with ⟨a0, b0, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩ <;>
    (cases e1 <;> first
      | exact False.elim (h rfl)
      | (simp only [checkMatchOps] at h
         rename_i a1 b1
         have hm : mergeERes n (checkE env1 a0 a1) (checkE env1 b0 b1) ≠ .err := by
           cases h1 : mergeERes n (checkE env1 a0 a1) (checkE env1 b0 b1) <;> simp [h1] at h ⊢
         have hsub := mergeERes_not_err hm
         simp only [exprBackwardSafe, Bool.and_eq_true] at hbwd ⊢
         exact ⟨hsub1 a0 a1 hsub.1 hbwd.1, hsub1 b0 b1 hsub.2 hbwd.2⟩))

private lemma checkMatchOps_sub_b3 {ctx : MatchCtx} {n : Nat}
    {checkT : List (Id × Ty) → Ty → Ty → Bool}
    {checkE checkEProp : List (Id × Ty) → Expr → Expr → ERes}
    {tparamsOpt : Option (List Id)} {env1 env2 : List (Id × Ty)}
    {e0 e1 : Expr}
    (h : checkMatchOps ctx n checkT checkE checkEProp tparamsOpt env1 e0 e1 ≠ .err)
    (hsub1 : ∀ a0 a1, checkE env1 a0 a1 ≠ .err →
      exprBackwardSafe ctx.backwardSafeFuns env2 a0 = true →
      exprBackwardSafe ctx.backwardSafeFuns env1 a0 = true)
    (hbwd : exprBackwardSafe ctx.backwardSafeFuns env2 e0 = true)
    (hdom : ∃ a0 b0, e0 = .FPMax a0 b0 ∨ e0 = .FPMin a0 b0 ∨ e0 = .SubsetOf a0 b0 ∨
      e0 = .SetIntersection a0 b0 ∨ e0 = .SetUnion a0 b0 ∨ e0 = .SetDifference a0 b0 ∨
      e0 = .ExtSubsetOf a0 b0) :
    exprBackwardSafe ctx.backwardSafeFuns env1 e0 = true := by
  rcases hdom with ⟨a0, b0, rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩ <;>
    (cases e1 <;> first
      | exact False.elim (h rfl)
      | (simp only [checkMatchOps] at h
         rename_i a1 b1
         have hm : mergeERes n (checkE env1 a0 a1) (checkE env1 b0 b1) ≠ .err := by
           cases h1 : mergeERes n (checkE env1 a0 a1) (checkE env1 b0 b1) <;> simp [h1] at h ⊢
         have hsub := mergeERes_not_err hm
         simp only [exprBackwardSafe, Bool.and_eq_true] at hbwd ⊢
         exact ⟨hsub1 a0 a1 hsub.1 hbwd.1, hsub1 b0 b1 hsub.2 hbwd.2⟩))

private lemma checkMatchOps_sub_fp {ctx : MatchCtx} {n : Nat}
    {checkT : List (Id × Ty) → Ty → Ty → Bool}
    {checkE checkEProp : List (Id × Ty) → Expr → Expr → ERes}
    {tparamsOpt : Option (List Id)} {env1 env2 : List (Id × Ty)}
    {e0 e1 : Expr}
    (h : checkMatchOps ctx n checkT checkE checkEProp tparamsOpt env1 e0 e1 ≠ .err)
    (hsub1 : ∀ a0 a1, checkE env1 a0 a1 ≠ .err →
      exprBackwardSafe ctx.backwardSafeFuns env2 a0 = true →
      exprBackwardSafe ctx.backwardSafeFuns env1 a0 = true)
    (hbwd : exprBackwardSafe ctx.backwardSafeFuns env2 e0 = true)
    (hdom : (∃ r0 a0, e0 = .FPRound r0 a0 ∨ e0 = .Sqrt r0 a0) ∨
      (∃ fe fs r0 a0, e0 = .FPCast fe fs r0 a0) ∨
      (∃ w0 s0 r0 a0, e0 = .FPToBV w0 s0 r0 a0) ∨
      (∃ r0 a0 b0, e0 = .FPAdd r0 a0 b0 ∨ e0 = .FPSub r0 a0 b0 ∨ e0 = .FPMul r0 a0 b0 ∨ e0 = .FPDiv r0 a0 b0) ∨
      (∃ r0 a0 b0 c0, e0 = .FPFMA r0 a0 b0 c0)) :
    exprBackwardSafe ctx.backwardSafeFuns env1 e0 = true := by
  rcases hdom with ⟨r0, a0, rfl | rfl⟩ | ⟨fe, fs, r0, a0, rfl⟩ | ⟨w0, s0, r0, a0, rfl⟩ |
      ⟨r0, a0, b0, rfl | rfl | rfl | rfl⟩ | ⟨r0, a0, b0, c0, rfl⟩
  · cases e1 with
    | FPRound r1 a1 =>
      simp only [checkMatchOps] at h
      have hr : checkE env1 r0 r1 ≠ .err := by
        cases h0 : checkE env1 r0 r1 <;> cases h1 : checkE env1 a0 a1 <;> simp [h0, h1] at h ⊢
      have ha : checkE env1 a0 a1 ≠ .err := by
        cases h0 : checkE env1 r0 r1 <;> cases h1 : checkE env1 a0 a1 <;> simp [h0, h1] at h ⊢
      simp only [exprBackwardSafe, Bool.and_eq_true] at hbwd ⊢
      exact ⟨hsub1 r0 r1 hr hbwd.1, hsub1 a0 a1 ha hbwd.2⟩
    | _ => exact False.elim (h rfl)
  · cases e1 with
    | Sqrt r1 a1 =>
      simp only [checkMatchOps] at h
      have hr : checkE env1 r0 r1 ≠ .err := by
        cases h0 : checkE env1 r0 r1 <;> cases h1 : checkE env1 a0 a1 <;> simp [h0, h1] at h ⊢
      have ha : checkE env1 a0 a1 ≠ .err := by
        cases h0 : checkE env1 r0 r1 <;> cases h1 : checkE env1 a0 a1 <;> simp [h0, h1] at h ⊢
      simp only [exprBackwardSafe, Bool.and_eq_true] at hbwd ⊢
      exact ⟨hsub1 r0 r1 hr hbwd.1, hsub1 a0 a1 ha hbwd.2⟩
    | _ => exact False.elim (h rfl)
  · cases e1 with
    | FPCast fe1 fs1 r1 a1 =>
      simp only [checkMatchOps] at h
      split at h
      · have hr : checkE env1 r0 r1 ≠ .err := by
          cases h0 : checkE env1 r0 r1 <;> cases h1 : checkE env1 a0 a1 <;> simp [h0, h1] at h ⊢
        have ha : checkE env1 a0 a1 ≠ .err := by
          cases h0 : checkE env1 r0 r1 <;> cases h1 : checkE env1 a0 a1 <;> simp [h0, h1] at h ⊢
        simp only [exprBackwardSafe, Bool.and_eq_true] at hbwd ⊢
        exact ⟨hsub1 r0 r1 hr hbwd.1, hsub1 a0 a1 ha hbwd.2⟩
      · exact absurd rfl h
    | _ => exact False.elim (h rfl)
  · cases e1 with
    | FPToBV w1 s1 r1 a1 =>
      simp only [checkMatchOps] at h
      split at h
      · have hr : checkE env1 r0 r1 ≠ .err := by
          cases h0 : checkE env1 r0 r1 <;> cases h1 : checkE env1 a0 a1 <;> simp [h0, h1] at h ⊢
        have ha : checkE env1 a0 a1 ≠ .err := by
          cases h0 : checkE env1 r0 r1 <;> cases h1 : checkE env1 a0 a1 <;> simp [h0, h1] at h ⊢
        simp only [exprBackwardSafe, Bool.and_eq_true] at hbwd ⊢
        exact ⟨hsub1 r0 r1 hr hbwd.1, hsub1 a0 a1 ha hbwd.2⟩
      · exact absurd rfl h
    | _ => exact False.elim (h rfl)
  all_goals (
    try (
      cases e1 <;> first
        | exact False.elim (h rfl)
        | (simp only [checkMatchOps] at h
           rename_i r1 a1 b1
           have hr : checkE env1 r0 r1 ≠ .err := by
             cases h1 : checkE env1 r0 r1 <;> cases h2 : mergeERes n (checkE env1 a0 a1) (checkE env1 b0 b1) <;> simp [h1, h2] at h ⊢
           have hm : mergeERes n (checkE env1 a0 a1) (checkE env1 b0 b1) ≠ .err := by
             cases h1 : checkE env1 r0 r1 <;> cases h2 : mergeERes n (checkE env1 a0 a1) (checkE env1 b0 b1) <;> simp [h1, h2] at h ⊢
           have hsub := mergeERes_not_err hm
           simp only [exprBackwardSafe, Bool.and_eq_true] at hbwd ⊢
           exact ⟨⟨hsub1 r0 r1 hr hbwd.1.1, hsub1 a0 a1 hsub.1 hbwd.1.2⟩, hsub1 b0 b1 hsub.2 hbwd.2⟩)))
  cases e1 with
  | FPFMA r1 a1 b1 c1 =>
    simp only [checkMatchOps] at h
    have hr : checkE env1 r0 r1 ≠ .err := by
      cases h1 : checkE env1 r0 r1 <;>
        cases h2 : mergeERes n (mergeERes n (checkE env1 a0 a1) (checkE env1 b0 b1)) (checkE env1 c0 c1) <;>
        simp [h1, h2] at h ⊢
    have hm : mergeERes n (mergeERes n (checkE env1 a0 a1) (checkE env1 b0 b1)) (checkE env1 c0 c1) ≠ .err := by
      cases h1 : checkE env1 r0 r1 <;>
        cases h2 : mergeERes n (mergeERes n (checkE env1 a0 a1) (checkE env1 b0 b1)) (checkE env1 c0 c1) <;>
        simp [h1, h2] at h ⊢
    have hsub12 := mergeERes_not_err hm
    have hsubab := mergeERes_not_err hsub12.1
    simp only [exprBackwardSafe, Bool.and_eq_true] at hbwd ⊢
    exact ⟨⟨⟨hsub1 r0 r1 hr hbwd.1.1.1, hsub1 a0 a1 hsubab.1 hbwd.1.1.2⟩, hsub1 b0 b1 hsubab.2 hbwd.1.2⟩,
      hsub1 c0 c1 hsub12.2 hbwd.2⟩
  | _ => exact False.elim (h rfl)

private lemma checkMatchOps_sub_col {ctx : MatchCtx} {n : Nat}
    {checkT : List (Id × Ty) → Ty → Ty → Bool}
    {checkE checkEProp : List (Id × Ty) → Expr → Expr → ERes}
    {tparamsOpt : Option (List Id)} {env1 env2 : List (Id × Ty)}
    {e0 e1 : Expr}
    (h : checkMatchOps ctx n checkT checkE checkEProp tparamsOpt env1 e0 e1 ≠ .err)
    (hsub1 : ∀ a0 a1, checkE env1 a0 a1 ≠ .err →
      exprBackwardSafe ctx.backwardSafeFuns env2 a0 = true →
      exprBackwardSafe ctx.backwardSafeFuns env1 a0 = true)
    (hbwd : exprBackwardSafe ctx.backwardSafeFuns env2 e0 = true)
    (hdom : (∃ a0 b0, e0 = .StringConcat a0 b0 ∨ e0 = .SetAdd a0 b0 ∨ e0 = .ElementOfSet a0 b0 ∨
        e0 = .ExtElementOfSet a0 b0 ∨ e0 = .MapApply a0 b0) ∨
      (∃ a0 b0 c0, e0 = .SubString a0 b0 c0 ∨ e0 = .MapUpdated a0 b0 c0 ∨ e0 = .MapMerge a0 b0 c0) ∨
      (∃ es0, e0 = .Tuple es0) ∨ (∃ es0 b0, e0 = .FiniteSet es0 b0) ∨
      (∃ ps0 d0 k0 v0, e0 = .FiniteMap ps0 d0 k0 v0)) :
    exprBackwardSafe ctx.backwardSafeFuns env1 e0 = true := by
  rcases hdom with ⟨a0, b0, rfl | rfl | rfl | rfl | rfl⟩ | ⟨a0, b0, c0, rfl | rfl | rfl⟩ |
      ⟨es0, rfl⟩ | ⟨es0, b0, rfl⟩ | ⟨ps0, d0, k0, v0, rfl⟩
  · cases e1 with
    | StringConcat a1 b1 =>
      simp only [checkMatchOps] at h
      have ha : checkE env1 a0 a1 ≠ .err := by cases h1 : checkE env1 a0 a1 <;> simp [h1] at h ⊢
      have hb : checkE env1 b0 b1 ≠ .err := by
        cases h1 : checkE env1 a0 a1 <;> cases h2 : checkE env1 b0 b1 <;> simp [h1, h2] at h ⊢
      simp only [exprBackwardSafe, Bool.and_eq_true] at hbwd ⊢
      exact ⟨hsub1 a0 a1 ha hbwd.1, hsub1 b0 b1 hb hbwd.2⟩
    | _ => exact False.elim (h rfl)
  · cases e1 with
    | SetAdd a1 b1 =>
      simp only [checkMatchOps] at h
      have ha : checkE env1 a0 a1 ≠ .err := by
        cases h1 : checkE env1 a0 a1 <;> cases h2 : checkE env1 b0 b1 <;> simp [h1, h2] at h ⊢
      have hb : checkE env1 b0 b1 ≠ .err := by
        cases h1 : checkE env1 a0 a1 <;> cases h2 : checkE env1 b0 b1 <;> simp [h1, h2] at h ⊢
      simp only [exprBackwardSafe, Bool.and_eq_true] at hbwd ⊢
      exact ⟨hsub1 a0 a1 ha hbwd.1, hsub1 b0 b1 hb hbwd.2⟩
    | _ => exact False.elim (h rfl)
  · cases e1 with
    | ElementOfSet a1 b1 =>
      simp only [checkMatchOps] at h
      have ha : checkE env1 a0 a1 ≠ .err := by
        cases h1 : checkE env1 b0 b1 <;> cases h2 : checkE env1 a0 a1 <;> simp [h1, h2] at h ⊢
      have hb : checkE env1 b0 b1 ≠ .err := by
        cases h1 : checkE env1 b0 b1 <;> cases h2 : checkE env1 a0 a1 <;> simp [h1, h2] at h ⊢
      simp only [exprBackwardSafe, Bool.and_eq_true] at hbwd ⊢
      exact ⟨hsub1 a0 a1 ha hbwd.1, hsub1 b0 b1 hb hbwd.2⟩
    | _ => exact False.elim (h rfl)
  · cases e1 with
    | ExtElementOfSet a1 b1 =>
      simp only [checkMatchOps] at h
      have ha : checkE env1 a0 a1 ≠ .err := by
        cases h1 : checkE env1 b0 b1 <;> cases h2 : checkE env1 a0 a1 <;> simp [h1, h2] at h ⊢
      have hb : checkE env1 b0 b1 ≠ .err := by
        cases h1 : checkE env1 b0 b1 <;> cases h2 : checkE env1 a0 a1 <;> simp [h1, h2] at h ⊢
      simp only [exprBackwardSafe, Bool.and_eq_true] at hbwd ⊢
      exact ⟨hsub1 a0 a1 ha hbwd.1, hsub1 b0 b1 hb hbwd.2⟩
    | _ => exact False.elim (h rfl)
  · cases e1 with
    | MapApply a1 b1 =>
      simp only [checkMatchOps] at h
      have ha : checkE env1 a0 a1 ≠ .err := by
        cases h1 : checkE env1 a0 a1 <;> cases h2 : checkE env1 b0 b1 <;> simp [h1, h2] at h ⊢
      have hb : checkE env1 b0 b1 ≠ .err := by
        cases h1 : checkE env1 a0 a1 <;> cases h2 : checkE env1 b0 b1 <;> simp [h1, h2] at h ⊢
      simp only [exprBackwardSafe, Bool.and_eq_true] at hbwd ⊢
      exact ⟨hsub1 a0 a1 ha hbwd.1, hsub1 b0 b1 hb hbwd.2⟩
    | _ => exact False.elim (h rfl)
  · cases e1 with
    | SubString a1 b1 c1 =>
      simp only [checkMatchOps] at h
      have ha : checkE env1 a0 a1 ≠ .err := by
        intro bad; rw [bad] at h; simp at h
      have hb : checkE env1 b0 b1 ≠ .err := by
        intro bad; rw [bad] at h
        cases h1 : checkE env1 a0 a1 with
        | err => simp [h1] at h
        | any => simp [h1] at h
        | ok Ta => cases Ta <;> simp [h1] at h
      have hc : checkE env1 c0 c1 ≠ .err := by
        intro bad
        simp [bad] at h
      simp only [exprBackwardSafe, Bool.and_eq_true] at hbwd ⊢
      exact ⟨⟨hsub1 a0 a1 ha hbwd.1.1, hsub1 b0 b1 hb hbwd.1.2⟩, hsub1 c0 c1 hc hbwd.2⟩
    | _ => exact False.elim (h rfl)
  · cases e1 with
    | MapUpdated a1 b1 c1 =>
      simp only [checkMatchOps] at h
      have ha : checkE env1 a0 a1 ≠ .err := by
        cases h1 : checkE env1 a0 a1 <;> cases h2 : checkE env1 b0 b1 <;>
          cases h3 : checkE env1 c0 c1 <;> simp [h1, h2, h3] at h ⊢
      have hb : checkE env1 b0 b1 ≠ .err := by
        cases h1 : checkE env1 a0 a1 with
        | err => simp [h1] at h
        | any => cases h2 : checkE env1 b0 b1 <;> cases h3 : checkE env1 c0 c1 <;> simp [h1, h2, h3] at h ⊢
        | ok T => cases T <;> cases h2 : checkE env1 b0 b1 <;> cases h3 : checkE env1 c0 c1 <;> simp [h1, h2, h3] at h ⊢
      have hc : checkE env1 c0 c1 ≠ .err := by
        cases h1 : checkE env1 a0 a1 with
        | err => simp [h1] at h
        | any => cases h2 : checkE env1 b0 b1 <;> cases h3 : checkE env1 c0 c1 <;> simp [h1, h2, h3] at h ⊢
        | ok T => cases T <;> cases h2 : checkE env1 b0 b1 <;> cases h3 : checkE env1 c0 c1 <;> simp [h1, h2, h3] at h ⊢
      simp only [exprBackwardSafe, Bool.and_eq_true] at hbwd ⊢
      exact ⟨⟨hsub1 a0 a1 ha hbwd.1.1, hsub1 b0 b1 hb hbwd.1.2⟩, hsub1 c0 c1 hc hbwd.2⟩
    | _ => exact False.elim (h rfl)
  · cases e1 with
    | MapMerge a1 b1 c1 =>
      simp only [checkMatchOps] at h
      have ha : checkE env1 a0 a1 ≠ .err := by
        cases h1 : checkE env1 a0 a1 <;>
          cases h2 : mergeERes n (checkE env1 b0 b1) (checkE env1 c0 c1) <;> simp [h1, h2] at h ⊢
      have hm : mergeERes n (checkE env1 b0 b1) (checkE env1 c0 c1) ≠ .err := by
        cases h1 : checkE env1 a0 a1 <;>
          cases h2 : mergeERes n (checkE env1 b0 b1) (checkE env1 c0 c1) <;> simp [h1, h2] at h ⊢
      have hsub := mergeERes_not_err hm
      simp only [exprBackwardSafe, Bool.and_eq_true] at hbwd ⊢
      exact ⟨⟨hsub1 a0 a1 ha hbwd.1.1, hsub1 b0 b1 hsub.1 hbwd.1.2⟩, hsub1 c0 c1 hsub.2 hbwd.2⟩
    | _ => exact False.elim (h rfl)
  · cases e1 with
    | Tuple es1 =>
      simp only [checkMatchOps] at h
      split at h
      · next hlen =>
        have hlen' : es0.length = es1.length := by simpa using hlen
        let rs := (es0.zip es1).map fun (a0, a1) => checkE env1 a0 a1
        change (if rs.any (fun r => r == ERes.err) then ERes.err else _) ≠ ERes.err at h
        split at h
        · exact absurd rfl h
        · next hnoerr =>
          have hargs : ∀ q ∈ es0.zip es1, checkE env1 q.1 q.2 ≠ .err := by
            intro q hq hbad
            have hr : ERes.err ∈ rs := List.mem_map.2 ⟨q, hq, by simpa using hbad⟩
            have : rs.any (fun r => r == .err) = true := List.any_eq_true.2 ⟨.err, hr, rfl⟩
            exact hnoerr this
          simp only [exprBackwardSafe] at hbwd ⊢
          exact exprsBackwardSafe_of_forall hlen' (fun q hq => hsub1 q.1 q.2 (hargs q hq)) hbwd
      · exact absurd rfl h
    | _ => exact False.elim (h rfl)
  · cases e1 with
    | FiniteSet es1 b1 =>
      simp only [checkMatchOps] at h
      split at h
      · next hpre =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hpre
        split at h
        · next hm =>
          have hargs : ∀ q ∈ es0.zip es1, checkE env1 q.1 q.2 ≠ .err := by
            intro q hq
            exact mergeListERes_not_err hm _ (List.mem_map.2 ⟨q, hq, rfl⟩)
          simp only [exprBackwardSafe] at hbwd ⊢
          exact exprsBackwardSafe_of_forall hpre.1 (fun q hq => hsub1 q.1 q.2 (hargs q hq)) hbwd
        · exact absurd rfl h
      · exact absurd rfl h
    | _ => exact False.elim (h rfl)
  · cases e1 with
    | FiniteMap ps1 d1 k1 v1 =>
      simp only [checkMatchOps] at h
      split at h
      · next hpre =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hpre
        have ite_ok : ∀ {b : Bool} {t : Ty},
            (if b = true then ERes.ok t else ERes.err) ≠ ERes.err → b = true := by
          intro b t hb; cases b <;> simp at hb ⊢
        have hcond := ite_ok h
        simp only [Bool.and_eq_true] at hcond
        have hd : checkE env1 d0 d1 ≠ .err := by
          cases h1 : checkE env1 d0 d1 <;> simp [h1] at hcond ⊢
        have hps : ∀ q ∈ ps0.zip ps1, ∀ k v, q.1 = .ExprPair k v →
            (exprBackwardSafe ctx.backwardSafeFuns env2 k = true → exprBackwardSafe ctx.backwardSafeFuns env1 k = true) ∧
            (exprBackwardSafe ctx.backwardSafeFuns env2 v = true → exprBackwardSafe ctx.backwardSafeFuns env1 v = true) := by
          intro q hq k v hq1
          have hq' := all_mem_true hcond.1 q hq
          rcases q with ⟨⟨a0, b0⟩, ⟨a1, b1⟩⟩
          dsimp only at hq1 hq'
          cases hq1
          simp only [Bool.and_eq_true] at hq'
          have ha : checkE env1 k a1 ≠ .err := by cases h1 : checkE env1 k a1 <;> simp [h1] at hq' ⊢
          have hb : checkE env1 v b1 ≠ .err := by cases h2 : checkE env1 v b1 <;> simp [h2] at hq' ⊢
          exact ⟨hsub1 k a1 ha, hsub1 v b1 hb⟩
        simp only [exprBackwardSafe, Bool.and_eq_true] at hbwd ⊢
        exact ⟨pairsBackwardSafe_of_forall hpre.1.1 hps hbwd.1, hsub1 d0 d1 hd hbwd.2⟩
      · exact absurd rfl h
    | _ => exact False.elim (h rfl)

private lemma checkMatchOps_sub_prop {ctx : MatchCtx} {n : Nat}
    {checkT : List (Id × Ty) → Ty → Ty → Bool}
    {checkE checkEProp : List (Id × Ty) → Expr → Expr → ERes}
    {tparamsOpt : Option (List Id)} {env1 env2 : List (Id × Ty)}
    {e0 e1 : Expr}
    (h : checkMatchOps ctx n checkT checkE checkEProp tparamsOpt env1 e0 e1 ≠ .err)
    (hsubP : ∀ a0 a1, checkEProp env1 a0 a1 ≠ .err →
      exprBackwardSafe ctx.backwardSafeFuns env2 a0 = true →
      exprBackwardSafe ctx.backwardSafeFuns env1 a0 = true)
    (hbwd : exprBackwardSafe ctx.backwardSafeFuns env2 e0 = true)
    (hdom : (∃ as0, e0 = .PropAnd as0 ∨ e0 = .PropOr as0) ∨
      (∃ a0 b0, e0 = .PropImplies a0 b0 ∨ e0 = .PropEquals a0 b0) ∨
      (∃ a0, e0 = .PropNot a0) ∨ (∃ c0 t0 f0, e0 = .PropIf c0 t0 f0)) :
    exprBackwardSafe ctx.backwardSafeFuns env1 e0 = true := by
  rcases hdom with ⟨as0, rfl | rfl⟩ | ⟨a0, b0, rfl | rfl⟩ | ⟨a0, rfl⟩ | ⟨c0, t0, f0, rfl⟩
  · cases e1 with
    | PropAnd as1 =>
      simp only [checkMatchOps] at h
      split at h
      · next hall =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hall
        have hargs : ∀ q ∈ as0.zip as1, checkEProp env1 q.1 q.2 ≠ .err :=
          fun q hq => propResOk_not_err (all_mem_true hall.2 q hq)
        simp only [exprBackwardSafe] at hbwd ⊢
        exact exprsBackwardSafe_of_forall hall.1 (fun q hq => hsubP q.1 q.2 (hargs q hq)) hbwd
      · exact absurd rfl h
    | _ => exact False.elim (h rfl)
  · cases e1 with
    | PropOr as1 =>
      simp only [checkMatchOps] at h
      split at h
      · next hall =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hall
        have hargs : ∀ q ∈ as0.zip as1, checkEProp env1 q.1 q.2 ≠ .err :=
          fun q hq => propResOk_not_err (all_mem_true hall.2 q hq)
        simp only [exprBackwardSafe] at hbwd ⊢
        exact exprsBackwardSafe_of_forall hall.1 (fun q hq => hsubP q.1 q.2 (hargs q hq)) hbwd
      · exact absurd rfl h
    | _ => exact False.elim (h rfl)
  · cases e1 with
    | PropImplies a1 b1 =>
      simp only [checkMatchOps] at h
      split at h
      · next hall =>
        simp only [Bool.and_eq_true] at hall
        simp only [exprBackwardSafe, Bool.and_eq_true] at hbwd ⊢
        exact ⟨hsubP a0 a1 (propResOk_not_err hall.1) hbwd.1, hsubP b0 b1 (propResOk_not_err hall.2) hbwd.2⟩
      · exact absurd rfl h
    | _ => exact False.elim (h rfl)
  · cases e1 with
    | PropEquals a1 b1 =>
      simp only [checkMatchOps] at h
      split at h
      · next hall =>
        simp only [Bool.and_eq_true] at hall
        simp only [exprBackwardSafe, Bool.and_eq_true] at hbwd ⊢
        exact ⟨hsubP a0 a1 (propResOk_not_err hall.1) hbwd.1, hsubP b0 b1 (propResOk_not_err hall.2) hbwd.2⟩
      · exact absurd rfl h
    | _ => exact False.elim (h rfl)
  · cases e1 with
    | PropNot a1 =>
      simp only [checkMatchOps] at h
      split at h
      · next hp =>
        simp only [exprBackwardSafe] at hbwd ⊢
        exact hsubP a0 a1 (propResOk_not_err hp) hbwd
      · exact absurd rfl h
    | _ => exact False.elim (h rfl)
  · cases e1 with
    | PropIf c1 t1 f1 =>
      simp only [checkMatchOps] at h
      split at h
      · next hall =>
        simp only [Bool.and_eq_true] at hall
        simp only [exprBackwardSafe, Bool.and_eq_true] at hbwd ⊢
        exact ⟨⟨hsubP c0 c1 (propResOk_not_err hall.1.1) hbwd.1.1,
          hsubP t0 t1 (propResOk_not_err hall.1.2) hbwd.1.2⟩,
          hsubP f0 f1 (propResOk_not_err hall.2) hbwd.2⟩
      · exact absurd rfl h
    | _ => exact False.elim (h rfl)

lemma checkMatchOps_sub_not_err {ctx : MatchCtx} {n : Nat}
    {checkT : List (Id × Ty) → Ty → Ty → Bool}
    {checkE checkEProp : List (Id × Ty) → Expr → Expr → ERes}
    {tparamsOpt : Option (List Id)} {env1 env2 : List (Id × Ty)}
    {e0 e1 : Expr}
    (h : checkMatchOps ctx n checkT checkE checkEProp tparamsOpt env1 e0 e1 ≠ .err)
    (hsub1 : ∀ a0 a1, checkE env1 a0 a1 ≠ .err →
      exprBackwardSafe ctx.backwardSafeFuns env2 a0 = true →
      exprBackwardSafe ctx.backwardSafeFuns env1 a0 = true)
    (hsubP : ∀ a0 a1, checkEProp env1 a0 a1 ≠ .err →
      exprBackwardSafe ctx.backwardSafeFuns env2 a0 = true →
      exprBackwardSafe ctx.backwardSafeFuns env1 a0 = true)
    (hbwd : exprBackwardSafe ctx.backwardSafeFuns env2 e0 = true) :
    exprBackwardSafe ctx.backwardSafeFuns env1 e0 = true := by
  cases e0 with
  | Error | Variable _ | IntegerLiteral _ | BooleanLiteral _ | UnitLiteral
  | CharLiteral _ | FractionLiteral _ _ | BVLiteral _ _ _ | FPLiteral _ _ _
  | StringLiteral _ | RoundNearestTiesToEven | RoundNearestTiesToAway
  | RoundTowardPositive | RoundTowardNegative | RoundTowardZero
  | UninterpretedCall _ _ _ => rfl
  | StringLength a0 => exact checkMatchOps_sub_u1 h hsub1 hbwd ⟨a0, Or.inl rfl⟩
  | UMinus a0 => exact checkMatchOps_sub_u1 h hsub1 hbwd ⟨a0, Or.inr (Or.inl rfl)⟩
  | BVNot a0 => exact checkMatchOps_sub_u1 h hsub1 hbwd ⟨a0, Or.inr (Or.inr (Or.inl rfl))⟩
  | BVUnsignedToSigned a0 => exact checkMatchOps_sub_u1 h hsub1 hbwd ⟨a0, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  | BVSignedToUnsigned a0 => exact checkMatchOps_sub_u1 h hsub1 hbwd ⟨a0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
  | BVToInt a0 => exact checkMatchOps_sub_u1 h hsub1 hbwd ⟨a0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
  | FPUMinus a0 => exact checkMatchOps_sub_u2 h hsub1 hbwd ⟨a0, Or.inl rfl⟩
  | FPAbs a0 => exact checkMatchOps_sub_u2 h hsub1 hbwd ⟨a0, Or.inr (Or.inl rfl)⟩
  | FPToReal a0 => exact checkMatchOps_sub_u2 h hsub1 hbwd ⟨a0, Or.inr (Or.inr (Or.inl rfl))⟩
  | FPIsZero a0 => exact checkMatchOps_sub_u2 h hsub1 hbwd ⟨a0, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  | FPIsInfinite a0 => exact checkMatchOps_sub_u2 h hsub1 hbwd ⟨a0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
  | FPIsNaN a0 => exact checkMatchOps_sub_u2 h hsub1 hbwd ⟨a0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩
  | FPIsNegative a0 => exact checkMatchOps_sub_u2 h hsub1 hbwd ⟨a0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))⟩
  | FPIsPositive a0 => exact checkMatchOps_sub_u2 h hsub1 hbwd ⟨a0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))⟩
  | FPIsNormal a0 => exact checkMatchOps_sub_u2 h hsub1 hbwd ⟨a0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))⟩
  | FPIsSubnormal a0 => exact checkMatchOps_sub_u2 h hsub1 hbwd ⟨a0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))⟩
  | BVNarrowingCast a0 w0 => exact checkMatchOps_sub_u_if h hsub1 hbwd (Or.inl ⟨a0, w0, Or.inl rfl⟩)
  | BVWideningCast a0 w0 => exact checkMatchOps_sub_u_if h hsub1 hbwd (Or.inl ⟨a0, w0, Or.inr rfl⟩)
  | IntToBV w0 s0 a0 => exact checkMatchOps_sub_u_if h hsub1 hbwd (Or.inr (Or.inl ⟨w0, s0, a0, rfl⟩))
  | FPFromBinary fe fs a0 => exact checkMatchOps_sub_u_if h hsub1 hbwd (Or.inr (Or.inr (Or.inl ⟨fe, fs, a0, rfl⟩)))
  | TupleSelect t0 i0 => exact checkMatchOps_sub_u_if h hsub1 hbwd (Or.inr (Or.inr (Or.inr ⟨t0, i0, rfl⟩)))
  | Plus a0 b0 => exact checkMatchOps_sub_b1 h hsub1 hbwd ⟨a0, b0, Or.inl rfl⟩
  | Minus a0 b0 => exact checkMatchOps_sub_b1 h hsub1 hbwd ⟨a0, b0, Or.inr (Or.inl rfl)⟩
  | Times a0 b0 => exact checkMatchOps_sub_b1 h hsub1 hbwd ⟨a0, b0, Or.inr (Or.inr (Or.inl rfl))⟩
  | Division a0 b0 => exact checkMatchOps_sub_b1 h hsub1 hbwd ⟨a0, b0, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  | Remainder a0 b0 => exact checkMatchOps_sub_b1 h hsub1 hbwd ⟨a0, b0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
  | Modulo a0 b0 => exact checkMatchOps_sub_b1 h hsub1 hbwd ⟨a0, b0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩
  | LessThan a0 b0 => exact checkMatchOps_sub_b1 h hsub1 hbwd ⟨a0, b0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))⟩
  | GreaterThan a0 b0 => exact checkMatchOps_sub_b1 h hsub1 hbwd ⟨a0, b0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))⟩
  | LessEquals a0 b0 => exact checkMatchOps_sub_b1 h hsub1 hbwd ⟨a0, b0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))⟩
  | GreaterEquals a0 b0 => exact checkMatchOps_sub_b1 h hsub1 hbwd ⟨a0, b0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))⟩
  | BVAnd a0 b0 => exact checkMatchOps_sub_b2 h hsub1 hbwd ⟨a0, b0, Or.inl rfl⟩
  | BVOr a0 b0 => exact checkMatchOps_sub_b2 h hsub1 hbwd ⟨a0, b0, Or.inr (Or.inl rfl)⟩
  | BVXor a0 b0 => exact checkMatchOps_sub_b2 h hsub1 hbwd ⟨a0, b0, Or.inr (Or.inr (Or.inl rfl))⟩
  | BVShiftLeft a0 b0 => exact checkMatchOps_sub_b2 h hsub1 hbwd ⟨a0, b0, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  | BVAShiftRight a0 b0 => exact checkMatchOps_sub_b2 h hsub1 hbwd ⟨a0, b0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
  | BVLShiftRight a0 b0 => exact checkMatchOps_sub_b2 h hsub1 hbwd ⟨a0, b0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩
  | FPEquals a0 b0 => exact checkMatchOps_sub_b2 h hsub1 hbwd ⟨a0, b0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))⟩
  | FPLessThan a0 b0 => exact checkMatchOps_sub_b2 h hsub1 hbwd ⟨a0, b0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))⟩
  | FPGreaterThan a0 b0 => exact checkMatchOps_sub_b2 h hsub1 hbwd ⟨a0, b0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))⟩
  | FPLessEquals a0 b0 => exact checkMatchOps_sub_b2 h hsub1 hbwd ⟨a0, b0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))⟩
  | FPGreaterEquals a0 b0 => exact checkMatchOps_sub_b2 h hsub1 hbwd ⟨a0, b0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))⟩
  | FPMax a0 b0 => exact checkMatchOps_sub_b3 h hsub1 hbwd ⟨a0, b0, Or.inl rfl⟩
  | FPMin a0 b0 => exact checkMatchOps_sub_b3 h hsub1 hbwd ⟨a0, b0, Or.inr (Or.inl rfl)⟩
  | SubsetOf a0 b0 => exact checkMatchOps_sub_b3 h hsub1 hbwd ⟨a0, b0, Or.inr (Or.inr (Or.inl rfl))⟩
  | SetIntersection a0 b0 => exact checkMatchOps_sub_b3 h hsub1 hbwd ⟨a0, b0, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  | SetUnion a0 b0 => exact checkMatchOps_sub_b3 h hsub1 hbwd ⟨a0, b0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
  | SetDifference a0 b0 => exact checkMatchOps_sub_b3 h hsub1 hbwd ⟨a0, b0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩
  | ExtSubsetOf a0 b0 => exact checkMatchOps_sub_b3 h hsub1 hbwd ⟨a0, b0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩
  | FPRound r0 a0 => exact checkMatchOps_sub_fp h hsub1 hbwd (Or.inl ⟨r0, a0, Or.inl rfl⟩)
  | Sqrt r0 a0 => exact checkMatchOps_sub_fp h hsub1 hbwd (Or.inl ⟨r0, a0, Or.inr rfl⟩)
  | FPCast fe fs r0 a0 => exact checkMatchOps_sub_fp h hsub1 hbwd (Or.inr (Or.inl ⟨fe, fs, r0, a0, rfl⟩))
  | FPToBV w0 s0 r0 a0 => exact checkMatchOps_sub_fp h hsub1 hbwd (Or.inr (Or.inr (Or.inl ⟨w0, s0, r0, a0, rfl⟩)))
  | FPAdd r0 a0 b0 => exact checkMatchOps_sub_fp h hsub1 hbwd (Or.inr (Or.inr (Or.inr (Or.inl ⟨r0, a0, b0, Or.inl rfl⟩))))
  | FPSub r0 a0 b0 => exact checkMatchOps_sub_fp h hsub1 hbwd (Or.inr (Or.inr (Or.inr (Or.inl ⟨r0, a0, b0, Or.inr (Or.inl rfl)⟩))))
  | FPMul r0 a0 b0 => exact checkMatchOps_sub_fp h hsub1 hbwd (Or.inr (Or.inr (Or.inr (Or.inl ⟨r0, a0, b0, Or.inr (Or.inr (Or.inl rfl))⟩))))
  | FPDiv r0 a0 b0 => exact checkMatchOps_sub_fp h hsub1 hbwd (Or.inr (Or.inr (Or.inr (Or.inl ⟨r0, a0, b0, Or.inr (Or.inr (Or.inr rfl))⟩))))
  | FPFMA r0 a0 b0 c0 => exact checkMatchOps_sub_fp h hsub1 hbwd (Or.inr (Or.inr (Or.inr (Or.inr ⟨r0, a0, b0, c0, rfl⟩))))
  | StringConcat a0 b0 => exact checkMatchOps_sub_col h hsub1 hbwd (Or.inl ⟨a0, b0, Or.inl rfl⟩)
  | SetAdd a0 b0 => exact checkMatchOps_sub_col h hsub1 hbwd (Or.inl ⟨a0, b0, Or.inr (Or.inl rfl)⟩)
  | ElementOfSet a0 b0 => exact checkMatchOps_sub_col h hsub1 hbwd (Or.inl ⟨a0, b0, Or.inr (Or.inr (Or.inl rfl))⟩)
  | ExtElementOfSet a0 b0 => exact checkMatchOps_sub_col h hsub1 hbwd (Or.inl ⟨a0, b0, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)
  | MapApply a0 b0 => exact checkMatchOps_sub_col h hsub1 hbwd (Or.inl ⟨a0, b0, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩)
  | SubString a0 b0 c0 => exact checkMatchOps_sub_col h hsub1 hbwd (Or.inr (Or.inl ⟨a0, b0, c0, Or.inl rfl⟩))
  | MapUpdated a0 b0 c0 => exact checkMatchOps_sub_col h hsub1 hbwd (Or.inr (Or.inl ⟨a0, b0, c0, Or.inr (Or.inl rfl)⟩))
  | MapMerge a0 b0 c0 => exact checkMatchOps_sub_col h hsub1 hbwd (Or.inr (Or.inl ⟨a0, b0, c0, Or.inr (Or.inr rfl)⟩))
  | Tuple es0 => exact checkMatchOps_sub_col h hsub1 hbwd (Or.inr (Or.inr (Or.inl ⟨es0, rfl⟩)))
  | FiniteSet es0 b0 => exact checkMatchOps_sub_col h hsub1 hbwd (Or.inr (Or.inr (Or.inr (Or.inl ⟨es0, b0, rfl⟩))))
  | FiniteMap ps0 d0 k0 v0 => exact checkMatchOps_sub_col h hsub1 hbwd (Or.inr (Or.inr (Or.inr (Or.inr ⟨ps0, d0, k0, v0, rfl⟩))))
  | PropAnd as0 => exact checkMatchOps_sub_prop h hsubP hbwd (Or.inl ⟨as0, Or.inl rfl⟩)
  | PropOr as0 => exact checkMatchOps_sub_prop h hsubP hbwd (Or.inl ⟨as0, Or.inr rfl⟩)
  | PropImplies a0 b0 => exact checkMatchOps_sub_prop h hsubP hbwd (Or.inr (Or.inl ⟨a0, b0, Or.inl rfl⟩))
  | PropEquals a0 b0 => exact checkMatchOps_sub_prop h hsubP hbwd (Or.inr (Or.inl ⟨a0, b0, Or.inr rfl⟩))
  | PropNot a0 => exact checkMatchOps_sub_prop h hsubP hbwd (Or.inr (Or.inr (Or.inl ⟨a0, rfl⟩)))
  | PropIf c0 t0 f0 => exact checkMatchOps_sub_prop h hsubP hbwd (Or.inr (Or.inr (Or.inr ⟨c0, t0, f0, rfl⟩)))
  | _ => exact False.elim (h rfl)

private lemma eres_bne_err_ne {r : ERes} (h : (r != .err) = true) : r ≠ .err := by
  cases r with
  | err => exact absurd h (by decide)
  | _ => intro bad; cases bad

lemma exprBackwardSafe_shrink_of_checkMatch {ctx : MatchCtx} {tparamsOpt : Option (List Id)} :
    ∀ (n : Nat) (env1 env2 : List (Id × Ty)) (e0 e1 : Expr) (canL : Bool),
      checkMatchExprWith ctx tparamsOpt n env1 e0 e1 canL ≠ .err →
      exprBackwardSafe ctx.backwardSafeFuns env2 e0 = true →
      exprBackwardSafe ctx.backwardSafeFuns env1 e0 = true := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
    intro env1 env2 e0 e1 canL hchk hbwd
    cases n with
    | zero => simp [checkMatchExprWith] at hchk
    | succ n' =>
      simp only [checkMatchExprWith] at hchk
      by_cases hbag : checkMatchBag ctx n' (checkMatchTy ctx tparamsOpt n')
          (fun env' a0 a1 => checkMatchExprWith ctx tparamsOpt n' env' a0 a1 false)
          tparamsOpt env1 e0 e1 canL != .err
      · rw [if_pos hbag] at hchk
        have hbag' : checkMatchBag ctx n' (checkMatchTy ctx tparamsOpt n')
            (fun env' a0 a1 => checkMatchExprWith ctx tparamsOpt n' env' a0 a1 false)
            tparamsOpt env1 e0 e1 canL ≠ .err := eres_bne_err_ne hbag
        clear hchk hbag
        cases e0 with
        | FiniteBag ps base0 =>
          have hfb := checkMatchBag_finiteBag_safe hbag'
          simp only [exprBackwardSafe, Bool.and_eq_true] at hbwd ⊢
          refine ⟨hfb, ?_⟩
          match ps with
          | [] => rfl
          | [.ExprPair k0 c0] =>
            by_cases hInt : ∃ i, c0 = .IntegerLiteral i
            · rcases hInt with ⟨i, rfl⟩
              by_cases hi : 0 < i
              · simp only [checkMatchBag] at hbag'
                split at hbag'
                · next t1 _ =>
                  split at hbag'
                  · split at hbag'
                    · next res hfold =>
                      obtain ⟨k1, hk1⟩ := finiteBagFold_pos_singleton_ok hi hfold
                      simp only [pairsBackwardSafe, Bool.and_true, Bool.and_eq_true] at hbwd ⊢
                      exact ⟨ihn n' (Nat.lt_succ_self _) env1 env2 k0 k1 false hk1 hbwd.2.1, hbwd.2.2⟩
                    · exact absurd rfl hbag'
                  · exact absurd rfl hbag'
                · exact absurd rfl hbag'
              · simp only [finiteBagBackwardSafe, Bool.or_eq_true, decide_eq_true_eq] at hfb
                rcases hfb with hpos | hk
                · exact absurd hpos hi
                · simp only [pairsBackwardSafe, Bool.and_true, Bool.and_eq_true]
                  exact ⟨isVarOrPureLit_exprBackwardSafe hk, rfl⟩
            · have hpair := finiteBagBackwardSafe_singleton_not_int (fun i heq => hInt ⟨i, heq⟩) hfb
              simp only [pairsBackwardSafe, Bool.and_true, Bool.and_eq_true]
              exact ⟨isVarOrPureLit_exprBackwardSafe hpair.1, isVarOrPureLit_exprBackwardSafe hpair.2⟩
          | .ExprPair k1 c1 :: .ExprPair k2 c2 :: rest =>
            simp only [finiteBagBackwardSafe, List.all_eq_true] at hfb
            have aux : ∀ ps' : List ExprPair,
                (∀ p ∈ ps', match p with | .ExprPair k c => isVarOrPureLit env1 k = true ∧ isVarOrPureLit env1 c = true) →
                pairsBackwardSafe ctx.backwardSafeFuns env1 ps' = true := by
              intro ps' hps'
              induction ps' with
              | nil => rfl
              | cons p ps'' ihps =>
                rcases p with ⟨kp, cp⟩
                have hp := hps' (.ExprPair kp cp) List.mem_cons_self
                simp only [pairsBackwardSafe, Bool.and_eq_true]
                exact ⟨⟨isVarOrPureLit_exprBackwardSafe hp.1, isVarOrPureLit_exprBackwardSafe hp.2⟩,
                  ihps (fun q hq => hps' q (List.mem_cons_of_mem _ hq))⟩
            refine aux _ (fun p hp => by
              rcases p with ⟨kp, cp⟩
              simpa [Bool.and_eq_true] using hfb (.ExprPair kp cp) hp)
        | BagAdd b0 el0 =>
          by_cases hform : ∃ cn t1 b1 ce t2 el1,
              e1 = .ADT cn [t1] [.IntegerLiteral 0, b1, .ADT ce [t2] [el1, .IntegerLiteral 1]]
          · rcases hform with ⟨cn, t1, b1, ce, t2, el1, rfl⟩
            rw [checkMatchBag.eq_4] at hbag'
            split at hbag'
            · cases hb1 : checkMatchExprWith ctx tparamsOpt n' env1 b0 b1 false <;>
              cases hel1 : checkMatchExprWith ctx tparamsOpt n' env1 el0 el1 false <;>
              simp [hb1, hel1] at hbag' <;>
              (simp only [exprBackwardSafe, Bool.and_eq_true] at hbwd ⊢;
               exact ⟨ihn n' (Nat.lt_succ_self _) env1 env2 b0 b1 false (by simp [hb1]) hbwd.1,
                 ihn n' (Nat.lt_succ_self _) env1 env2 el0 el1 false (by simp [hel1]) hbwd.2⟩)
            · exact absurd rfl hbag'
          · rw [checkMatchBag.eq_5] at hbag'
            · exact False.elim (hbag' rfl)
            · intro cn t1 b1 ce t2 el1 heq; exact hform ⟨cn, t1, b1, ce, t2, el1, heq⟩
        | MultiplicityInBag el0 b0 =>
          by_cases hform : ∃ gf t1 b1 el1, e1 = .FunctionInvocation gf [t1] [b1, el1]
          · rcases hform with ⟨gf, t1, b1, el1, rfl⟩
            rw [checkMatchBag.eq_6] at hbag'
            split at hbag'
            · cases hb1 : checkMatchExprWith ctx tparamsOpt n' env1 b0 b1 false <;>
              cases hel1 : checkMatchExprWith ctx tparamsOpt n' env1 el0 el1 false <;>
              simp [hb1, hel1] at hbag' <;>
              (simp only [exprBackwardSafe, Bool.and_eq_true] at hbwd ⊢;
               exact ⟨ihn n' (Nat.lt_succ_self _) env1 env2 el0 el1 false (by simp [hel1]) hbwd.1,
                 ihn n' (Nat.lt_succ_self _) env1 env2 b0 b1 false (by simp [hb1]) hbwd.2⟩)
            · exact absurd rfl hbag'
          · rw [checkMatchBag.eq_7] at hbag'
            · exact False.elim (hbag' rfl)
            · intro gf t1 b1 el1 heq; exact hform ⟨gf, t1, b1, el1, heq⟩
        | BagUnion l0 r0 =>
          by_cases hform : ∃ cn t1 l1 r1, e1 = .ADT cn [t1] [.IntegerLiteral 0, l1, r1]
          · rcases hform with ⟨cn, t1, l1, r1, rfl⟩
            rw [checkMatchBag.eq_8] at hbag'
            split at hbag'
            · have hm := mergeERes_not_err (by
                cases hm' : mergeERes (n' + 100)
                    (checkMatchExprWith ctx tparamsOpt n' env1 l0 l1 false)
                    (checkMatchExprWith ctx tparamsOpt n' env1 r0 r1 false) <;>
                  simp [hm'] at hbag' <;> simp [hm'])
              simp only [exprBackwardSafe, Bool.and_eq_true] at hbwd ⊢
              exact ⟨ihn n' (Nat.lt_succ_self _) env1 env2 l0 l1 false hm.1 hbwd.1,
                ihn n' (Nat.lt_succ_self _) env1 env2 r0 r1 false hm.2 hbwd.2⟩
            · exact absurd rfl hbag'
          · rw [checkMatchBag.eq_9] at hbag'
            · exact False.elim (hbag' rfl)
            · intro cn t1 l1 r1 heq; exact hform ⟨cn, t1, l1, r1, heq⟩
        | BagDifference l0 r0 =>
          by_cases hform : ∃ cn t1 l1 r1, e1 = .ADT cn [t1] [.IntegerLiteral 1, l1, r1]
          · rcases hform with ⟨cn, t1, l1, r1, rfl⟩
            rw [checkMatchBag.eq_10] at hbag'
            split at hbag'
            · have hm := mergeERes_not_err (by
                cases hm' : mergeERes (n' + 100)
                    (checkMatchExprWith ctx tparamsOpt n' env1 l0 l1 false)
                    (checkMatchExprWith ctx tparamsOpt n' env1 r0 r1 false) <;>
                  simp [hm'] at hbag' <;> simp [hm'])
              simp only [exprBackwardSafe, Bool.and_eq_true] at hbwd ⊢
              exact ⟨ihn n' (Nat.lt_succ_self _) env1 env2 l0 l1 false hm.1 hbwd.1,
                ihn n' (Nat.lt_succ_self _) env1 env2 r0 r1 false hm.2 hbwd.2⟩
            · exact absurd rfl hbag'
          · rw [checkMatchBag.eq_11] at hbag'
            · exact False.elim (hbag' rfl)
            · intro cn t1 l1 r1 heq; exact hform ⟨cn, t1, l1, r1, heq⟩
        | BagIntersection l0 r0 =>
          by_cases hform : ∃ cn t1 l1 r1, e1 = .ADT cn [t1] [.IntegerLiteral 2, l1, r1]
          · rcases hform with ⟨cn, t1, l1, r1, rfl⟩
            rw [checkMatchBag.eq_12] at hbag'
            split at hbag'
            · have hm := mergeERes_not_err (by
                cases hm' : mergeERes (n' + 100)
                    (checkMatchExprWith ctx tparamsOpt n' env1 l0 l1 false)
                    (checkMatchExprWith ctx tparamsOpt n' env1 r0 r1 false) <;>
                  simp [hm'] at hbag' <;> simp [hm'])
              simp only [exprBackwardSafe, Bool.and_eq_true] at hbwd ⊢
              exact ⟨ihn n' (Nat.lt_succ_self _) env1 env2 l0 l1 false hm.1 hbwd.1,
                ihn n' (Nat.lt_succ_self _) env1 env2 r0 r1 false hm.2 hbwd.2⟩
            · exact absurd rfl hbag'
          · rw [checkMatchBag.eq_13] at hbag'
            · exact False.elim (hbag' rfl)
            · intro cn t1 l1 r1 heq; exact hform ⟨cn, t1, l1, r1, heq⟩
        | Equals l0 r0 =>
          by_cases hform1 : ∃ l1 r1, e1 = .Equals l1 r1
          · rcases hform1 with ⟨l1, r1, rfl⟩
            rw [checkMatchBag.eq_14] at hbag'
            have hm := mergeERes_not_err (by
              cases hm' : mergeERes (n' + 100)
                  (checkMatchExprWith ctx tparamsOpt n' env1 l0 l1 false)
                  (checkMatchExprWith ctx tparamsOpt n' env1 r0 r1 false) <;>
                simp [hm'] at hbag' <;> simp [hm'])
            simp only [exprBackwardSafe, Bool.and_eq_true] at hbwd ⊢
            exact ⟨ihn n' (Nat.lt_succ_self _) env1 env2 l0 l1 false hm.1 hbwd.1,
              ihn n' (Nat.lt_succ_self _) env1 env2 r0 r1 false hm.2 hbwd.2⟩
          · by_cases hform2 : ∃ eqf t1 l1 r1, e1 = .FunctionInvocation eqf [t1] [l1, r1]
            · rcases hform2 with ⟨eqf, t1, l1, r1, rfl⟩
              rw [checkMatchBag.eq_15] at hbag'
              split at hbag'
              · have hm := mergeERes_not_err (by
                  cases hm' : mergeERes (n' + 100)
                      (checkMatchExprWith ctx tparamsOpt n' env1 l0 l1 false)
                      (checkMatchExprWith ctx tparamsOpt n' env1 r0 r1 false) <;>
                    simp [hm'] at hbag' <;> simp [hm'])
                simp only [exprBackwardSafe, Bool.and_eq_true] at hbwd ⊢
                exact ⟨ihn n' (Nat.lt_succ_self _) env1 env2 l0 l1 false hm.1 hbwd.1,
                  ihn n' (Nat.lt_succ_self _) env1 env2 r0 r1 false hm.2 hbwd.2⟩
              · exact absurd rfl hbag'
            · rw [checkMatchBag.eq_16] at hbag'
              · exact False.elim (hbag' rfl)
              · intro l1 r1 heq; exact hform1 ⟨l1, r1, heq⟩
              · intro eqf t1 l1 r1 heq; exact hform2 ⟨eqf, t1, l1, r1, heq⟩
        | ExtEquals l0 r0 =>
          simp only [checkMatchBag] at hbag'
          split at hbag'
          · next hlr =>
            simp only [Bool.and_eq_true] at hlr
            simp only [exprBackwardSafe, Bool.and_eq_true]
            exact hlr
          · exact absurd rfl hbag'
        | _ => exact False.elim (hbag' rfl)
      · rw [if_neg hbag] at hchk
        clear hbag
        by_cases hcore : checkMatchCore ctx n' (checkMatchTy ctx tparamsOpt n') (checkMatchParams ctx tparamsOpt n')
            (fun env' a0 a1 => checkMatchExprWith ctx tparamsOpt n' env' a0 a1 false)
            (fun env' a0 a1 => checkMatchExprWith ctx tparamsOpt n' env' a0 a1 canL)
            tparamsOpt env1 e0 e1 != .err
        · rw [if_pos hcore] at hchk
          have hcore' : checkMatchCore ctx n' (checkMatchTy ctx tparamsOpt n') (checkMatchParams ctx tparamsOpt n')
              (fun env' a0 a1 => checkMatchExprWith ctx tparamsOpt n' env' a0 a1 false)
              (fun env' a0 a1 => checkMatchExprWith ctx tparamsOpt n' env' a0 a1 canL)
              tparamsOpt env1 e0 e1 ≠ .err := eres_bne_err_ne hcore
          clear hchk hcore
          cases e0 with
          | Error | Variable _ | IntegerLiteral _ | BooleanLiteral _ | UnitLiteral
          | CharLiteral _ | FractionLiteral _ _ | BVLiteral _ _ _ | FPLiteral _ _ _
          | StringLiteral _ | RoundNearestTiesToEven | RoundNearestTiesToAway
          | RoundTowardPositive | RoundTowardNegative | RoundTowardZero
          | UninterpretedCall _ _ _ =>
            rfl
          | Assume p0 b0 =>
            cases e1 with
            | Assume p1 b1 =>
              simp only [checkMatchCore] at hcore'
              split at hcore'
              · next hp =>
                simp only [exprBackwardSafe, Bool.and_eq_true] at hbwd ⊢
                exact ⟨ihn n' (Nat.lt_succ_self _) env1 env2 p0 p1 false (boolResOk_not_err hp) hbwd.1,
                  ihn n' (Nat.lt_succ_self _) env1 env2 b0 b1 canL hcore' hbwd.2⟩
              · exact absurd rfl hcore'
            | _ => exact False.elim (hcore' rfl)
          | PropAssume p0 b0 =>
            cases e1 with
            | PropAssume p1 b1 =>
              simp only [checkMatchCore] at hcore'
              split at hcore'
              · next hp =>
                simp only [exprBackwardSafe] at hbwd ⊢
                exact hbwd
              · exact absurd rfl hcore'
            | _ => exact False.elim (hcore' rfl)
          | Let x0 v0 b0 =>
            cases e1 with
            | Let x1 v1 b1 =>
              simp only [checkMatchCore] at hcore'
              split at hcore'
              · cases hv : checkMatchExprWith ctx tparamsOpt n' env1 v0 v1 false with
                | err | any => rw [hv] at hcore'; exact absurd rfl hcore'
                | ok Tv =>
                  rw [hv] at hcore'; dsimp only at hcore'
                  simp only [exprBackwardSafe, Bool.and_eq_true] at hbwd ⊢
                  refine ⟨ihn n' (Nat.lt_succ_self _) env1 env2 v0 v1 false (by simp [hv]) hbwd.1, ?_⟩
                  have hb := ihn n' (Nat.lt_succ_self _) ((x0, Tv) :: env1) ((x0, .IntegerType) :: env2)
                    b0 b1 canL hcore' hbwd.2
                  refine exprBackwardSafe_mono_vars (fun z hz => ?_) hb
                  by_cases hzx : z = x0
                  · subst hzx; simp [List.lookup]
                  · have hne : (z == x0) = false := beq_false_of_ne hzx
                    simp only [List.lookup, hne] at hz ⊢; exact hz
              · exact absurd rfl hcore'
            | _ => exact False.elim (hcore' rfl)
          | IfExpr c0 t0 f0 =>
            cases e1 with
            | IfExpr c1 t1 f1 =>
              simp only [checkMatchCore] at hcore'
              split at hcore'
              · next hc =>
                have hm := mergeERes_not_err hcore'
                simp only [exprBackwardSafe, Bool.and_eq_true] at hbwd ⊢
                exact ⟨⟨ihn n' (Nat.lt_succ_self _) env1 env2 c0 c1 false (boolResOk_not_err hc) hbwd.1.1,
                  ihn n' (Nat.lt_succ_self _) env1 env2 t0 t1 canL hm.1 hbwd.1.2⟩,
                  ihn n' (Nat.lt_succ_self _) env1 env2 f0 f1 canL hm.2 hbwd.2⟩
              · exact absurd rfl hcore'
            | _ => exact False.elim (hcore' rfl)
          | Lambda ps0 b0 =>
            cases e1 with
            | Lambda ps1 b1 =>
              simp only [checkMatchCore] at hcore'
              split at hcore'
              · cases hp : checkMatchParams ctx tparamsOpt n' env1 ps0 ps1 with
                | none => rw [hp] at hcore'; exact absurd rfl hcore'
                | some env' =>
                  rw [hp] at hcore'; dsimp only at hcore'
                  split at hcore'
                  · cases hb : checkMatchExprWith ctx tparamsOpt n' env' b0 b1 false with
                    | err | any => rw [hb] at hcore'; exact absurd rfl hcore'
                    | ok U =>
                      obtain ⟨pfx, rfl, hpfx⟩ := checkMatchParams_append hp
                      simp only [exprBackwardSafe] at hbwd ⊢
                      have hb' := ihn n' (Nat.lt_succ_self _) (pfx ++ env1)
                        ((ps0.map fun | Param.Param x t => (x, t)) ++ env2) b0 b1 false (by simp [hb]) hbwd
                      subst hpfx
                      exact exprBackwardSafe_mono_vars (fun z hz => (lookup_rev_param_isSome ps0 env1 z).1 hz) hb'
                  · exact absurd rfl hcore'
              · exact absurd rfl hcore'
            | _ => exact False.elim (hcore' rfl)
          | Application f0 as0 =>
            cases e1 with
            | Application f1 as1 =>
              simp only [checkMatchCore] at hcore'
              split at hcore'
              · next hlen =>
                have hlen' : as0.length = as1.length := by simpa using hlen
                let rs := (as0.zip as1).map fun (a0, a1) => checkMatchExprWith ctx tparamsOpt n' env1 a0 a1 false
                change (if rs.any (fun r => r == ERes.err) then ERes.err else _) ≠ ERes.err at hcore'
                split at hcore'
                · exact absurd rfl hcore'
                · next hnoerr =>
                  have hargs : ∀ q ∈ as0.zip as1,
                      checkMatchExprWith ctx tparamsOpt n' env1 q.1 q.2 false ≠ .err := by
                    intro q hq hbad
                    have hr : ERes.err ∈ rs := List.mem_map.2 ⟨q, hq, by simpa using hbad⟩
                    have : rs.any (fun r => r == .err) = true := List.any_eq_true.2 ⟨.err, hr, rfl⟩
                    exact hnoerr this
                  have hf : checkMatchExprWith ctx tparamsOpt n' env1 f0 f1 false ≠ .err := by
                    intro hbad
                    simp [hbad] at hcore'
                  simp only [exprBackwardSafe, Bool.and_eq_true] at hbwd ⊢
                  exact ⟨ihn n' (Nat.lt_succ_self _) env1 env2 f0 f1 false hf hbwd.1,
                    exprsBackwardSafe_of_forall hlen'
                      (fun q hq => ihn n' (Nat.lt_succ_self _) env1 env2 q.1 q.2 false (hargs q hq)) hbwd.2⟩
              · exact absurd rfl hcore'
            | _ => exact False.elim (hcore' rfl)
          | Forall ps0 b0 =>
            cases e1 with
            | Forall ps1 b1 =>
              simp only [checkMatchCore] at hcore'
              split at hcore'
              · cases hp : checkMatchParams ctx tparamsOpt n' env1 ps0 ps1 with
                | none => rw [hp] at hcore'; exact absurd rfl hcore'
                | some env' =>
                  rw [hp] at hcore'; dsimp only at hcore'
                  split at hcore'
                  · next hprop =>
                    obtain ⟨pfx, rfl, hpfx⟩ := checkMatchParams_append hp
                    simp only [exprBackwardSafe] at hbwd ⊢
                    have hb' := ihn n' (Nat.lt_succ_self _) (pfx ++ env1)
                      ((ps0.map fun | Param.Param x t => (x, t)) ++ env2) b0 b1 canL
                      (propResOk_not_err hprop) hbwd
                    subst hpfx
                    exact exprBackwardSafe_mono_vars (fun z hz => (lookup_rev_param_isSome ps0 env1 z).1 hz) hb'
                  · exact absurd rfl hcore'
              · exact absurd rfl hcore'
            | _ => exact False.elim (hcore' rfl)
          | FunctionInvocation f0 tps0 as0 =>
            cases e1 with
            | FunctionInvocation f1 tps1 as1 =>
              simp only [checkMatchCore] at hcore'
              split at hcore'
              · next hpre =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hpre
                have hlen' : as0.length = as1.length := hpre.1.2
                cases hl1 : ctx.funTps.lookup f0 with
                | none => rw [hl1] at hcore'; exact absurd rfl hcore'
                | some ftps =>
                  cases hl2 : ctx.sigs.lookup f0 with
                  | none => rw [hl1, hl2] at hcore'; exact absurd rfl hcore'
                  | some sig =>
                    rcases sig with ⟨psTys, retTy⟩
                    cases hl3 : ctx.keyParamFlags.lookup f0 with
                    | none => rw [hl1, hl2, hl3] at hcore'; exact absurd rfl hcore'
                    | some kf =>
                      cases hl4 : ctx.foParamFlags.lookup f0 with
                      | none => rw [hl1, hl2, hl3, hl4] at hcore'; exact absurd rfl hcore'
                      | some ff =>
                        rw [hl1, hl2, hl3, hl4] at hcore'; dsimp only at hcore'
                        split at hcore'
                        · split at hcore'
                          · next hm =>
                            have hargs : ∀ q ∈ as0.zip as1,
                                checkMatchExprWith ctx tparamsOpt n' env1 q.1 q.2 false ≠ .err := by
                              intro q hq
                              exact mergeListERes_not_err hm _ (List.mem_map.2 ⟨q, hq, rfl⟩)
                            simp only [exprBackwardSafe, Bool.and_eq_true] at hbwd ⊢
                            exact ⟨hbwd.1, exprsBackwardSafe_of_forall hlen'
                              (fun q hq => ihn n' (Nat.lt_succ_self _) env1 env2 q.1 q.2 false (hargs q hq)) hbwd.2⟩
                          · exact absurd rfl hcore'
                        · exact absurd rfl hcore'
              · exact absurd rfl hcore'
            | _ => exact False.elim (hcore' rfl)
          | ADT c0 tps0 as0 =>
            cases e1 with
            | ADT c1 tps1 as1 =>
              simp only [checkMatchCore] at hcore'
              split at hcore'
              · next hpre =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hpre
                have hlen' : as0.length = as1.length := hpre.1.2
                cases hc : lookup_ctor ctx.ctors0 c0 with
                | Stuck | OutOfFuel => rw [hc] at hcore'; dsimp only at hcore'; exact absurd rfl hcore'
                | Ok cDef =>
                  rcases cDef with ⟨cid, s, fs⟩
                  rw [hc] at hcore'; dsimp only at hcore'
                  cases hs : lookup_sort ctx.sorts0 s with
                  | Stuck | OutOfFuel => rw [hs] at hcore'; dsimp only at hcore'; exact absurd rfl hcore'
                  | Ok sDef =>
                    rcases sDef with ⟨sid, stps, si, se⟩
                    rw [hs] at hcore'
                    cases hk : ctx.sortKeyFlags.lookup s with
                    | none => rw [hk] at hcore'; dsimp only at hcore'; exact absurd rfl hcore'
                    | some kf =>
                      cases hf : ctx.sortFoFlags.lookup s with
                      | none => rw [hk, hf] at hcore'; dsimp only at hcore'; exact absurd rfl hcore'
                      | some ff =>
                        rw [hk, hf] at hcore'; dsimp only at hcore'
                        split at hcore'
                        · split at hcore'
                          · next hm =>
                            have hargs : ∀ q ∈ as0.zip as1,
                                checkMatchExprWith ctx tparamsOpt n' env1 q.1 q.2 false ≠ .err := by
                              intro q hq
                              exact mergeListERes_not_err hm _ (List.mem_map.2 ⟨q, hq, rfl⟩)
                            simp only [exprBackwardSafe] at hbwd ⊢
                            exact exprsBackwardSafe_of_forall hlen'
                              (fun q hq => ihn n' (Nat.lt_succ_self _) env1 env2 q.1 q.2 false (hargs q hq)) hbwd
                          · exact absurd rfl hcore'
                        · exact absurd rfl hcore'
              · exact absurd rfl hcore'
            | _ => exact False.elim (hcore' rfl)
          | IsConstructor a0 c0 =>
            cases e1 with
            | IsConstructor a1 c1 =>
              simp only [checkMatchCore] at hcore'
              split at hcore'
              · cases hc : lookup_ctor ctx.ctors0 c0 with
                | Stuck | OutOfFuel => rw [hc] at hcore'; exact absurd rfl hcore'
                | Ok cDef =>
                  rcases cDef with ⟨cid, s, fs⟩
                  rw [hc] at hcore'; dsimp only at hcore'
                  have ha : checkMatchExprWith ctx tparamsOpt n' env1 a0 a1 false ≠ .err := by
                    intro hbad; simp [hbad] at hcore'
                  simp only [exprBackwardSafe] at hbwd ⊢
                  exact ihn n' (Nat.lt_succ_self _) env1 env2 a0 a1 false ha hbwd
              · exact absurd rfl hcore'
            | _ => exact False.elim (hcore' rfl)
          | ADTSelector a0 sel0 =>
            cases e1 with
            | ADTSelector a1 sel1 =>
              simp only [checkMatchCore] at hcore'
              split at hcore'
              · have ha : checkMatchExprWith ctx tparamsOpt n' env1 a0 a1 false ≠ .err := by
                  intro hbad; simp [hbad] at hcore'
                simp only [exprBackwardSafe] at hbwd ⊢
                exact ihn n' (Nat.lt_succ_self _) env1 env2 a0 a1 false ha hbwd
              · exact absurd rfl hcore'
            | _ => exact False.elim (hcore' rfl)
          | And as0 =>
            cases e1 with
            | And as1 =>
              simp only [checkMatchCore] at hcore'
              split at hcore'
              · next hall =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hall
                have hargs : ∀ q ∈ as0.zip as1,
                    checkMatchExprWith ctx tparamsOpt n' env1 q.1 q.2 false ≠ .err := by
                  intro q hq
                  exact boolResOk_not_err (all_mem_true hall.2 q hq)
                simp only [exprBackwardSafe] at hbwd ⊢
                exact exprsBackwardSafe_of_forall hall.1
                  (fun q hq => ihn n' (Nat.lt_succ_self _) env1 env2 q.1 q.2 false (hargs q hq)) hbwd
              · exact absurd rfl hcore'
            | _ => exact False.elim (hcore' rfl)
          | Or as0 =>
            cases e1 with
            | Or as1 =>
              simp only [checkMatchCore] at hcore'
              split at hcore'
              · next hall =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hall
                have hargs : ∀ q ∈ as0.zip as1,
                    checkMatchExprWith ctx tparamsOpt n' env1 q.1 q.2 false ≠ .err := by
                  intro q hq
                  exact boolResOk_not_err (all_mem_true hall.2 q hq)
                simp only [exprBackwardSafe] at hbwd ⊢
                exact exprsBackwardSafe_of_forall hall.1
                  (fun q hq => ihn n' (Nat.lt_succ_self _) env1 env2 q.1 q.2 false (hargs q hq)) hbwd
              · exact absurd rfl hcore'
            | _ => exact False.elim (hcore' rfl)
          | Implies a0 b0 =>
            cases e1 with
            | Implies a1 b1 =>
              simp only [checkMatchCore] at hcore'
              split at hcore'
              · next hall =>
                simp only [Bool.and_eq_true] at hall
                simp only [exprBackwardSafe, Bool.and_eq_true] at hbwd ⊢
                exact ⟨ihn n' (Nat.lt_succ_self _) env1 env2 a0 a1 false (boolResOk_not_err hall.1) hbwd.1,
                  ihn n' (Nat.lt_succ_self _) env1 env2 b0 b1 false (boolResOk_not_err hall.2) hbwd.2⟩
              · exact absurd rfl hcore'
            | _ => exact False.elim (hcore' rfl)
          | Not a0 =>
            cases e1 with
            | Not a1 =>
              simp only [checkMatchCore] at hcore'
              split at hcore'
              · next ha =>
                simp only [exprBackwardSafe] at hbwd ⊢
                exact ihn n' (Nat.lt_succ_self _) env1 env2 a0 a1 false (boolResOk_not_err ha) hbwd
              · exact absurd rfl hcore'
            | _ => exact False.elim (hcore' rfl)
          | _ => exact False.elim (hcore' rfl)
        · rw [if_neg hcore] at hchk
          clear hcore
          exact checkMatchOps_sub_not_err hchk
            (fun a0 a1 ha => ihn n' (Nat.lt_succ_self _) env1 env2 a0 a1 false ha)
            (fun a0 a1 ha => ihn n' (Nat.lt_succ_self _) env1 env2 a0 a1 canL ha)
            hbwd

lemma freeTpsList_append {tparamsOpt : Option (List Id)} {allBound xs ys : List Id} :
    (match tparamsOpt with
     | none => true
     | some tps => (xs ++ ys).all fun a => a ∈ tps || !(a ∈ allBound)) =
    ((match tparamsOpt with
      | none => true
      | some tps => xs.all fun a => a ∈ tps || !(a ∈ allBound)) &&
     (match tparamsOpt with
      | none => true
      | some tps => ys.all fun a => a ∈ tps || !(a ∈ allBound))) := by
  cases tparamsOpt with
  | none => rfl
  | some tps => simp [List.all_append]

lemma freeTpsBound_of_checkMatchTy {ctx : MatchCtx} {tparamsOpt : Option (List Id)} :
    ∀ (n : Nat) (env : List (Id × Ty)) (T0 T1 : Ty),
      checkMatchTy ctx tparamsOpt n env T0 T1 = true →
      freeTpsBound tparamsOpt ctx.allBoundTps T0 = true := by
  cases tparamsOpt with
  | none => intro _ _ _ _ _; rfl
  | some tps =>
    intro n
    induction n with
    | zero => intro _ _ _ h; simp [checkMatchTy] at h
    | succ n' ih =>
      intro env T0 T1 h
      have hTys : ∀ ts0 ts1 env', checkMatchTys ctx (some tps) n' env' ts0 ts1 = true →
          ((freeTpsTys ts0).all fun a => a ∈ tps || !(a ∈ ctx.allBoundTps)) = true := by
        intro ts0
        induction ts0 with
        | nil => intro _ _ _; rfl
        | cons t ts' iht =>
          intro ts1 env' htys
          cases ts1 with
          | nil => simp [checkMatchTys] at htys
          | cons u us' =>
            simp only [checkMatchTys, Bool.and_eq_true] at htys
            simp only [freeTpsTys, List.all_append, Bool.and_eq_true]
            exact ⟨ih env' t u htys.1, iht us' env' htys.2⟩
      have hPs : ∀ ps0 ps1 env' envOut, checkMatchParams ctx (some tps) n' env' ps0 ps1 = some envOut →
          ((freeTpsParams ps0).all fun a => a ∈ tps || !(a ∈ ctx.allBoundTps)) = true := by
        intro ps0
        induction ps0 with
        | nil => intro _ _ _ _; rfl
        | cons p0 ps' ihp =>
          intro ps1 env' envOut hps
          rcases p0 with ⟨x0, t0⟩
          cases ps1 with
          | nil => simp [checkMatchParams] at hps
          | cons p1 ps1' =>
            rcases p1 with ⟨x1, t1⟩
            simp only [checkMatchParams] at hps
            split at hps
            · next hc =>
              simp only [Bool.and_eq_true] at hc
              simp only [freeTpsParams, List.all_append, Bool.and_eq_true]
              exact ⟨ih env' t0 t1 hc.2, ihp ps1' ((x0, erase t0) :: env') envOut hps⟩
            · cases hps
      cases T0 with
      | IntegerType | BooleanType | UnitType
      | CharType | RealType | StringType
      | RoundingModeType | PropType
      | BVType _ _ | FPType _ _ =>
        simp [freeTpsBound, freeTpsTy]
      | TypeParameter a0 =>
        cases T1 <;> try (simp [checkMatchTy] at h; done)
        simp only [checkMatchTy, Bool.and_eq_true] at h
        exact h.2
      | TupleType ts0 =>
        cases T1 <;> try (simp [checkMatchTy] at h; done)
        rename_i ts1
        simp only [checkMatchTy] at h
        simpa [freeTpsBound, freeTpsTy] using hTys ts0 ts1 env h
      | SetType u0 =>
        cases T1 <;> try (simp [checkMatchTy] at h; done)
        rename_i u1
        simp only [checkMatchTy] at h
        simpa [freeTpsBound, freeTpsTy] using ih env u0 u1 h
      | BagType u0 =>
        cases T1 <;> try (simp [checkMatchTy] at h; done)
        rename_i b ts
        cases ts with
        | cons u1 rest =>
          cases rest with
          | nil =>
            simp only [checkMatchTy, Bool.and_eq_true] at h
            simpa [freeTpsBound, freeTpsTy] using ih [] u0 u1 h.2
          | cons _ _ => simp [checkMatchTy] at h
        | nil => simp [checkMatchTy] at h
      | MapType k0 v0 =>
        cases T1 <;> try (simp [checkMatchTy] at h; done)
        rename_i k1 v1
        simp only [checkMatchTy, Bool.and_eq_true] at h
        simp only [freeTpsBound, freeTpsTy, List.all_append, Bool.and_eq_true]
        exact ⟨ih env k0 k1 h.1, ih env v0 v1 h.2⟩
      | FunctionType ps0 u0 =>
        cases T1 <;> try (simp [checkMatchTy] at h; done)
        rename_i ps1 u1
        simp only [checkMatchTy, Bool.and_eq_true] at h
        simp only [freeTpsBound, freeTpsTy, List.all_append, Bool.and_eq_true]
        exact ⟨hTys ps0 ps1 env h.1, ih env u0 u1 h.2⟩
      | ADTType s0 args0 =>
        cases T1 <;> try (simp [checkMatchTy] at h; done)
        rename_i s1 args1
        simp only [checkMatchTy, Bool.and_eq_true] at h
        split at h
        · simp only [Bool.and_eq_true] at h
          simpa [freeTpsBound, freeTpsTy] using hTys args0 args1 [] h.2.1.1.1.2
        · cases h.2
      | RefinementType x0 b0 p0 =>
        cases T1 <;> try (simp [checkMatchTy] at h; done)
        rename_i x1 b1 p1
        simp only [checkMatchTy, Bool.and_eq_true] at h
        simpa [freeTpsBound, freeTpsTy] using ih env b0 b1 h.1.2
      | «PiType» ps0 u0 =>
        cases T1 <;> try (simp [checkMatchTy] at h; done)
        rename_i ps1 u1
        simp only [checkMatchTy] at h
        split at h
        · cases hps : checkMatchParams ctx (some tps) n' env ps0 ps1 with
          | none => rw [hps] at h; cases h
          | some env' =>
            rw [hps] at h
            simp only [freeTpsBound, freeTpsTy, List.all_append, Bool.and_eq_true]
            exact ⟨hPs ps0 ps1 env env' hps, ih env' u0 u1 h⟩
        · cases h
      | SigmaType ps0 u0 =>
        cases T1 <;> try (simp [checkMatchTy] at h; done)
        rename_i ps1 u1
        simp only [checkMatchTy] at h
        split at h
        · cases hps : checkMatchParams ctx (some tps) n' env ps0 ps1 with
          | none => rw [hps] at h; cases h
          | some env' =>
            rw [hps] at h
            simp only [freeTpsBound, freeTpsTy, List.all_append, Bool.and_eq_true]
            exact ⟨hPs ps0 ps1 env env' hps, ih env' u0 u1 h⟩
        · cases h

lemma tyBackwardSafe_shrink_of_checkMatch {ctx : MatchCtx} {tparamsOpt : Option (List Id)} :
    ∀ (n m : Nat) (env1 env2 : List (Id × Ty)) (T0 T1 : Ty),
      checkMatchTy ctx tparamsOpt n env1 T0 T1 = true →
      tyBackwardSafe ctx.backwardSafeFuns m env2 T0 = true →
      tyBackwardSafe ctx.backwardSafeFuns m env1 T0 = true := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ h; simp [checkMatchTy] at h
  | succ n' ih =>
    have hTys : ∀ (ts0 ts1 : List Ty) (m : Nat) (env1 env2 : List (Id × Ty)),
        checkMatchTys ctx tparamsOpt n' env1 ts0 ts1 = true →
        tyBackwardSafeList ctx.backwardSafeFuns m env2 ts0 = true →
        tyBackwardSafeList ctx.backwardSafeFuns m env1 ts0 = true := by
      intro ts0
      induction ts0 with
      | nil => intro _ _ _ _ _ _; rfl
      | cons t ts' iht =>
        intro ts1 m env1 env2 hc hb
        cases ts1 with
        | nil => simp [checkMatchTys] at hc
        | cons u us' =>
          simp only [checkMatchTys, Bool.and_eq_true] at hc
          simp only [tyBackwardSafeList, Bool.and_eq_true] at hb ⊢
          exact ⟨ih m env1 env2 t u hc.1 hb.1, iht us' m env1 env2 hc.2 hb.2⟩
    have hPs : ∀ (ps0 ps1 : List Param) (m : Nat) (env1 env2 envOut vs2 : List (Id × Ty)) (u0 u1 : Ty),
        checkMatchParams ctx tparamsOpt n' env1 ps0 ps1 = some envOut →
        checkMatchTy ctx tparamsOpt n' envOut u0 u1 = true →
        tyBackwardSafeParams ctx.backwardSafeFuns m env2 ps0 = some vs2 →
        tyBackwardSafe ctx.backwardSafeFuns m vs2 u0 = true →
        (match tyBackwardSafeParams ctx.backwardSafeFuns m env1 ps0 with
         | some vs1 => tyBackwardSafe ctx.backwardSafeFuns m vs1 u0
         | none => false) = true := by
      intro ps0
      induction ps0 with
      | nil =>
        intro ps1 m env1 env2 envOut vs2 u0 u1 hps hu hvp huv
        cases ps1 with
        | nil =>
          simp only [checkMatchParams] at hps; cases hps
          simp only [tyBackwardSafeParams] at hvp ⊢; cases hvp
          exact ih m env1 env2 u0 u1 hu huv
        | cons _ _ => simp [checkMatchParams] at hps
      | cons p0 ps' ihp =>
        intro ps1 m env1 env2 envOut vs2 u0 u1 hps hu hvp huv
        rcases p0 with ⟨x0, t0⟩
        cases ps1 with
        | nil => simp [checkMatchParams] at hps
        | cons p1 ps1' =>
          rcases p1 with ⟨x1, t1⟩
          simp only [checkMatchParams] at hps
          split at hps
          · next hc =>
            simp only [Bool.and_eq_true] at hc
            simp only [tyBackwardSafeParams] at hvp ⊢
            split at hvp
            · next ht2 =>
              have ht1 : tyBackwardSafe ctx.backwardSafeFuns m env1 t0 = true :=
                ih m env1 env2 t0 t1 hc.2 ht2
              rw [if_pos ht1]
              have hsub := ihp ps1' m ((x0, erase t0) :: env1) ((x0, t0) :: env2) envOut vs2 u0 u1
                hps hu hvp huv
              refine tyBackwardSafeParams_mono m m ((x0, erase t0) :: env1) ((x0, t0) :: env1) ps' u0
                (Nat.le_refl m) (fun z hz => ?_) hsub
              by_cases hzx : z = x0
              · subst hzx; simp [List.lookup]
              · have hne : (z == x0) = false := beq_false_of_ne hzx
                simp only [List.lookup, hne] at hz ⊢; exact hz
            · cases hvp
          · cases hps
    intro m env1 env2 T0 T1 hc hb
    cases m with
    | zero => simp [tyBackwardSafe] at hb
    | succ m' =>
      cases T0 with
      | TypeParameter _ | IntegerType | BooleanType | UnitType
      | CharType | RealType | StringType
      | RoundingModeType | PropType
      | BVType _ _ | FPType _ _ =>
        simp [tyBackwardSafe]
      | BagType _ | ADTType _ _ =>
        simp only [tyBackwardSafe] at hb ⊢; exact hb
      | TupleType ts0 =>
        cases T1 <;> try (simp [checkMatchTy] at hc; done)
        rename_i ts1
        simp only [checkMatchTy] at hc
        simp only [tyBackwardSafe] at hb ⊢
        exact hTys ts0 ts1 m' env1 env2 hc hb
      | SetType u0 =>
        cases T1 <;> try (simp [checkMatchTy] at hc; done)
        rename_i u1
        simp only [checkMatchTy] at hc
        simp only [tyBackwardSafe] at hb ⊢
        exact ih m' env1 env2 u0 u1 hc hb
      | MapType k0 v0 =>
        cases T1 <;> try (simp [checkMatchTy] at hc; done)
        rename_i k1 v1
        simp only [checkMatchTy, Bool.and_eq_true] at hc
        simp only [tyBackwardSafe, Bool.and_eq_true] at hb ⊢
        exact ⟨ih m' env1 env2 k0 k1 hc.1 hb.1, ih m' env1 env2 v0 v1 hc.2 hb.2⟩
      | FunctionType ps0 u0 =>
        cases T1 <;> try (simp [checkMatchTy] at hc; done)
        rename_i ps1 u1
        simp only [checkMatchTy, Bool.and_eq_true] at hc
        simp only [tyBackwardSafe, Bool.and_eq_true] at hb ⊢
        exact ⟨hTys ps0 ps1 m' env1 env2 hc.1 hb.1, ih m' env1 env2 u0 u1 hc.2 hb.2⟩
      | RefinementType x0 b0 p0 =>
        cases T1 <;> try (simp [checkMatchTy] at hc; done)
        rename_i x1 b1 p1
        simp only [checkMatchTy, Bool.and_eq_true] at hc
        unfold checkMatchExpr at hc
        simp only [tyBackwardSafe, Bool.and_eq_true] at hb ⊢
        refine ⟨ih m' env1 env2 b0 b1 hc.1.2 hb.1, ?_⟩
        have hp' := exprBackwardSafe_shrink_of_checkMatch n' ((x0, erase b0) :: env1) ((x0, b0) :: env2)
          p0 p1 false (propResOk_not_err hc.2) hb.2
        refine exprBackwardSafe_mono_vars (fun z hz => ?_) hp'
        by_cases hzx : z = x0
        · subst hzx; simp [List.lookup]
        · have hne : (z == x0) = false := beq_false_of_ne hzx
          simp only [List.lookup, hne] at hz ⊢; exact hz
      | «PiType» ps0 u0 =>
        cases T1 <;> try (simp [checkMatchTy] at hc; done)
        rename_i ps1 u1
        simp only [checkMatchTy] at hc
        simp only [tyBackwardSafe] at hb ⊢
        split at hc
        · cases hps : checkMatchParams ctx tparamsOpt n' env1 ps0 ps1 with
          | none => rw [hps] at hc; cases hc
          | some env' =>
            rw [hps] at hc
            cases hvp : tyBackwardSafeParams ctx.backwardSafeFuns m' env2 ps0 with
            | none => rw [hvp] at hb; cases hb
            | some vs2 =>
              rw [hvp] at hb
              exact hPs ps0 ps1 m' env1 env2 env' vs2 u0 u1 hps hc hvp hb
        · cases hc
      | SigmaType ps0 u0 =>
        cases T1 <;> try (simp [checkMatchTy] at hc; done)
        rename_i ps1 u1
        simp only [checkMatchTy] at hc
        simp only [tyBackwardSafe] at hb ⊢
        split at hc
        · cases hps : checkMatchParams ctx tparamsOpt n' env1 ps0 ps1 with
          | none => rw [hps] at hc; cases hc
          | some env' =>
            rw [hps] at hc
            cases hvp : tyBackwardSafeParams ctx.backwardSafeFuns m' env2 ps0 with
            | none => rw [hvp] at hb; cases hb
            | some vs2 =>
              rw [hvp] at hb
              exact hPs ps0 ps1 m' env1 env2 env' vs2 u0 u1 hps hc hvp hb
        · cases hc

lemma tenvBound_weaken {O : Oracle} {N : BagNames} {inv bi eq b1 b2 : Id}
    {R0 Re : InputRead} {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {tparamsOpt : Option (List Id)} {rk1 rk2 rfo1 rfo2 : List Id} {etys0 : List TypeBinding}
    (hsubK : ∀ a ∈ rk2, a ∈ rk1) (hsubF : ∀ a ∈ rfo2, a ∈ rfo1)
    (hTB : TenvBound O hG tparamsOpt rk1 rfo1 etys0) :
    TenvBound O hG tparamsOpt rk2 rfo2 etys0 :=
  ⟨hTB.1, fun a ha => hTB.2.1 a (hsubK a ha), fun a ha => hTB.2.2.1 a (hsubF a ha), hTB.2.2.2⟩

lemma lookup_type_bind_types_none {B : List Id} {ts : List Ty} {a : Id} :
    a ∉ B → lookup_type (bind_types B ts []) a = none := by
  intro ha
  induction B generalizing ts with
  | nil => simp [bind_types, lookup_type]
  | cons b B' ih =>
    cases ts with
    | nil => simp [bind_types, lookup_type]
    | cons t ts' =>
      have hab : a ≠ b := fun h => ha (h ▸ List.mem_cons_self)
      simp only [bind_types, lookup_type, hab, ↓reduceDIte]
      exact ih (ts := ts') (fun h => ha (List.mem_cons_of_mem _ h))

lemma resolve_bind_types_mem {O : Oracle} (hO : O.Sound) :
    ∀ {B : List Id} {ts : List Ty} {kf : List Bool},
      B.Nodup → B.length = ts.length → B.length = kf.length →
      ∀ (a : Id), a ∈ flaggedList kf B →
        ∃ t, (true, t) ∈ kf.zip ts ∧ O.resolve (bind_types B ts []) (.TypeParameter a) = t := by
  intro B
  induction B with
  | nil =>
    intro ts kf _ _ _ a ha
    cases kf <;> simp [flaggedList] at ha
  | cons b B' ih =>
    intro ts kf hnd hlt hlk a ha
    cases ts with
    | nil => cases hlt
    | cons t ts' =>
      cases kf with
      | nil => cases hlk
      | cons k kf' =>
        simp only [List.nodup_cons] at hnd
        by_cases hab : a = b
        · subst hab
          cases k
          · simp only [flaggedList, List.zip_cons_cons, List.filterMap_cons] at ha
            exfalso
            have hb_mem : a ∈ B' := by
              have aux : ∀ (kf0 : List Bool) (B0 : List Id), a ∈ flaggedList kf0 B0 → a ∈ B0 := by
                intro kf0
                induction kf0 with
                | nil => intro B0 hb0; cases B0 <;> simp [flaggedList] at hb0
                | cons kb kft ihk =>
                  intro B0 hb0
                  cases B0 with
                  | nil => simp [flaggedList] at hb0
                  | cons b1 B1 =>
                    cases kb
                    · simp only [flaggedList, List.zip_cons_cons, List.filterMap_cons] at hb0
                      exact List.mem_cons_of_mem _ (ihk B1 hb0)
                    · simp only [flaggedList, List.zip_cons_cons, List.filterMap_cons, List.mem_cons] at hb0
                      rcases hb0 with rfl | hrest
                      · exact List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (ihk B1 hrest)
              exact aux kf' B' ha
            exact hnd.1 hb_mem
          · refine ⟨t, List.mem_cons_self, ?_⟩
            rw [hO.resolve]; simp only [bind_types, lookup_type, ↓reduceDIte]
            exact (resolve_nil_all O hO).1 t
        · have ha' : a ∈ flaggedList kf' B' := by
            cases k <;> simp only [flaggedList, List.zip_cons_cons, List.filterMap_cons, List.mem_cons] at ha
            · exact ha
            · exact ha.resolve_left hab
          obtain ⟨u, hu, hres⟩ := ih hnd.2 (Nat.succ.inj hlt) (Nat.succ.inj hlk) a ha'
          refine ⟨u, List.mem_cons_of_mem _ hu, ?_⟩
          rw [hO.resolve] at hres ⊢
          simpa [bind_types, lookup_type, hab] using hres

lemma mem_zip_resolve_all {O : Oracle} (hO : O.Sound) (etys0 : List TypeBinding) :
    ∀ (fl : List Bool) (ts : List Ty) (rt : Ty),
      (true, rt) ∈ fl.zip (O.resolve_all etys0 ts) →
      ∃ t, (true, t) ∈ fl.zip ts ∧ rt = O.resolve etys0 t := by
  intro fl
  induction fl with
  | nil => intro ts rt h; cases h
  | cons kb fl' ih =>
    intro ts rt h
    cases ts with
    | nil => rw [hO.resolve_all] at h; cases h
    | cons t0 ts' =>
      have hres := hO.resolve_all etys0 (t0 :: ts'); dsimp only at hres
      rw [hres] at h
      rcases List.mem_cons.1 h with hEq | hrest
      · cases hEq; exact ⟨t0, List.mem_cons_self, rfl⟩
      · obtain ⟨t', ht', rfl⟩ := ih ts' rt hrest
        exact ⟨t', List.mem_cons_of_mem _ ht', rfl⟩

lemma tenvBound_bind {O : Oracle} (hO : O.Sound) {N : BagNames} {inv bi eq b1 b2 : Id}
    {R0 Re : InputRead} {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {tparamsOpt : Option (List Id)} {rk rfo : List Id} {etys0 : List TypeBinding}
    (hTB : TenvBound O hG tparamsOpt rk rfo etys0)
    {n : Nat} {env : List (Id × Ty)} {B : List Id} {kf ff : List Bool} {tps0 tps1 : List Ty}
    (hnd : B.Nodup) (hBall : ∀ a ∈ B, a ∈ hG.allBound)
    (hlt : tps0.length = B.length) (hlk : tps0.length = kf.length) (hlf : tps0.length = ff.length)
    (htps : ∀ p ∈ tps0.zip tps1, checkMatchTy hG.ctx tparamsOpt n [] p.1 p.2 = true)
    (htpsLen : tps0.length = tps1.length)
    (hflag : checkFlaggedTps hG.keySorts hG.foSorts hG.backwardSafeFuns env kf ff tps0 = true)
    (hreqK : flaggedReqOk tparamsOpt rk hG.allBound kf tps0 = true)
    (hreqF : flaggedReqOk tparamsOpt rfo hG.allBound ff tps0 = true) :
    TenvBound O hG (some B) (flaggedList kf B) (flaggedList ff B)
      (bind_types B (O.resolve_all etys0 tps0) []) := by
  have hmemTps : ∀ l1 l2 : List Ty, l1.length = l2.length → ∀ t ∈ l1, ∃ u, (t, u) ∈ l1.zip l2 := by
    intro l1
    induction l1 with
    | nil => intro _ _ t ht; cases ht
    | cons a as iha =>
      intro l2 hlen t ht
      cases l2 with
      | nil => cases hlen
      | cons b bs =>
        rcases List.mem_cons.1 ht with rfl | ht'
        · exact ⟨b, List.mem_cons_self⟩
        · obtain ⟨u, hu⟩ := iha bs (Nat.succ.inj hlen) t ht'
          exact ⟨u, List.mem_cons_of_mem _ hu⟩
  have hzip_mem : ∀ {α β : Type} (xs : List α) (ys : List β) (x : α) (y : β),
      (x, y) ∈ xs.zip ys → x ∈ xs ∧ y ∈ ys := by
    intro α β xs
    induction xs with
    | nil => intro ys x y h; cases ys <;> simp at h
    | cons a as ih =>
      intro ys x y h
      cases ys with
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
    rw [hres]
    clear ha hres
    obtain ⟨t, ht_zip, rfl⟩ := mem_zip_resolve_all hO etys0 kf tps0 rt hrt_zip
    have ht_mem : t ∈ tps0 := (hzip_mem _ _ _ _ ht_zip).2
    obtain ⟨u, hu_zip⟩ := hmemTps tps0 tps1 htpsLen t ht_mem
    have hchk := htps (t, u) hu_zip
    have hfb := freeTpsBound_of_checkMatchTy n [] t u hchk
    rw [hG.hctx] at hfb; dsimp only at hfb
    have hnk := all_mem_true hflag.1.2 (true, t) ht_zip
    have hta := all_mem_true hreqK (true, t) ht_zip
    dsimp only [Bool.not_true, Bool.false_or] at hnk hta
    exact noBagKeyTy_resolve hO hG hTB t hnk hta hfb
  · intro a ha
    have hlenR : B.length = (O.resolve_all etys0 tps0).length := by
      rw [resolve_all_length hO]; exact hlt.symm
    obtain ⟨rt, hrt_zip, hres⟩ := resolve_bind_types_mem hO hnd hlenR (hlt.symm.trans hlf) a ha
    rw [hres]
    clear ha hres
    obtain ⟨t, ht_zip, rfl⟩ := mem_zip_resolve_all hO etys0 ff tps0 rt hrt_zip
    have ht_mem : t ∈ tps0 := (hzip_mem _ _ _ _ ht_zip).2
    obtain ⟨u, hu_zip⟩ := hmemTps tps0 tps1 htpsLen t ht_mem
    have hchk := htps (t, u) hu_zip
    have hfb := freeTpsBound_of_checkMatchTy n [] t u hchk
    rw [hG.hctx] at hfb; dsimp only at hfb
    have hfo_bwd := all_mem_true hflag.2 (true, t) ht_zip
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hfo_bwd
    have hta := all_mem_true hreqF (true, t) ht_zip
    dsimp only [Bool.not_true, Bool.false_or] at hta
    have hbwd_nil : tyBackwardSafe hG.backwardSafeFuns (tySize t + 20) [] t = true := by
      have ht := tyBackwardSafe_shrink_of_checkMatch n (tySize t + 20) [] env t u hchk (by rw [hG.hctx]; exact hfo_bwd.2)
      rw [hG.hctx] at ht
      exact ht
    refine ⟨firstOrderTy_resolve hO hG hTB t hfo_bwd.1 hta hfb, ?_⟩
    exact tyBackwardSafe_resolve_fo hO hG hTB t (tySize t + 20) [] []
      (fun _ hx => hx) hfo_bwd.1 hta hfb hbwd_nil
  · intro a ha
    exact lookup_type_bind_types_none (fun hmem => ha (hBall a hmem))

end GeneralSoundness
end Inox.BagInput.General



