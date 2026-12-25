/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.LamInner
public import Inox.Joined.ClassParts
public import Inox.Joined.LamDet
public import Inox.Joined.ContractRuns
import all Inox.FEval
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# Captured values that are lowered to one value

Two values of one kind that are lowered to one value of the query are of one class (`cloK_same`), where the kind is of
primitive values, of the codes of function values, or of datatypes and tuples of these (`cloK`). A datatype that holds
function values has no equality in the query that tells its classes, as the query compares the codes in it; but
values with the same codes are of one class.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Logos
open Inox Inox.Bridge Inox.Joined Inox.Lowered Inox.Rules Inox.Model Inox.Semantics

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

mutual
/-- The kinds of values whose lowering tells their class: scalars, codes that aren't of a type that the query quantifies
over, and tuples and the datatypes of `Link.cloSorts` of these. -/
def cloK (R : InputRead) (L : Link) : LK → Bool
  | .int | .prim | .bool | .real | .str | .bv _ _ | .char | .unit | .sbv _ | .fp _ _ | .rm => true
  | .code g => !L.jfTy (erase (L.dTy R g))
  | .data s => (L.cloSorts R).contains s && (L.detSorts R).contains s
  | .tuple ks => cloKs R L ks
  | _ => false
/-- `cloK` of each kind. -/
def cloKs (R : InputRead) (L : Link) : List LK → Bool
  | [] => true
  | k :: ks => cloK R L k && cloKs R L ks
end

theorem detSorts_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    L.detSorts { R with interps := is } = L.detSorts R := rfl

/-- `cloK` reads the link by its codes that quantifiers range over, and by its sorts. -/
theorem cloK_congr {R R' : InputRead} {L L' : Link} (h1 : ∀ g, L'.jfTy (erase (L'.dTy R' g)) = L.jfTy (erase (L.dTy R g)))
    (h2 : L'.cloSorts R' = L.cloSorts R) (h3 : L'.detSorts R' = L.detSorts R) : cloK R' L' = cloK R L := by
  have key : (∀ k, cloK R' L' k = cloK R L k) ∧ ∀ ks, cloKs R' L' ks = cloKs R L ks := by
    refine ⟨fun k => ?_, fun ks => ?_⟩
    · exact cloK.induct (motive_1 := fun k => cloK R' L' k = cloK R L k) (motive_2 := fun ks => cloKs R' L' ks = cloKs R L ks)
        rfl rfl rfl rfl rfl (fun _ _ => rfl) rfl rfl (fun _ => rfl) (fun _ _ => rfl) rfl
        (fun g => by simp only [cloK, h1]) (fun s => by simp only [cloK, h2, h3]) (fun ks h => by simp only [cloK, h])
        (fun k => by intros; unfold cloK; split <;> simp_all) rfl (fun k ks a b => by simp only [cloKs, a, b]) k
    · exact cloKs.induct (motive_1 := fun k => cloK R' L' k = cloK R L k) (motive_2 := fun ks => cloKs R' L' ks = cloKs R L ks)
        rfl rfl rfl rfl rfl (fun _ _ => rfl) rfl rfl (fun _ => rfl) (fun _ _ => rfl) rfl
        (fun g => by simp only [cloK, h1]) (fun s => by simp only [cloK, h2, h3]) (fun ks h => by simp only [cloK, h])
        (fun k => by intros; unfold cloK; split <;> simp_all) rfl (fun k ks a b => by simp only [cloKs, a, b]) ks
  exact funext key.1

theorem cloK_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    cloK { R with interps := is } L = cloK R L :=
  cloK_congr (fun _ => rfl) (cloSorts_interps R is L) (detSorts_interps R is L)

/-- A field of a type of `plainField` of the sorts of `Link.cloSorts` has a kind that tells this type. -/
theorem capDTy_plainField {R : InputRead} {L : Link} [hcl : CloOk R L] : ∀ {T : Ty},
    plainField (L.cloSorts R) (L.ins R) T = true →
      (∃ T', capDTy R L (fieldKindOfTy L.nm T) = some T' ∧ erase T' = erase T) ∧
      ((detP (fun h => !L.jfTy (erase (L.dTy R h))) (L.detSorts R).contains (fieldKindOfTy L.nm T)) = true →
        cloK R L (fieldKindOfTy L.nm T) = true)
  | .IntegerType, _ | .BooleanType, _ => ⟨⟨_, rfl, rfl⟩, fun _ => rfl⟩
  | .RefinementType _ T _, h => by
    simp only [plainField] at h
    rw [erase_refinement]
    exact capDTy_plainField (T := T) h
  | .ADTType s Us, h => by
    simp only [plainField, List.contains_iff_mem, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hm, hs⟩, hU⟩ := h
    have hU := tysEqB_eq hU
    obtain ⟨_, _, _, _, he, _⟩ := hcl.clo _ hm
    have heU : erase_all Us = Us := by rw [hU]; exact he
    simp only [Link.ins] at hm hs hU
    refine ⟨⟨.ADTType s Us, ?_, rfl⟩, fun hd => ?_⟩
    · simp only [fieldKindOfTy, heU, capDTy, kindVTyOf, cloTy, List.contains_iff_mem.mpr hm, Bool.or_true, ite_true, hs,
        ← hU]
    · simp only [fieldKindOfTy, heU, detP] at hd
      simp only [fieldKindOfTy, heU, cloK, List.contains_iff_mem.mpr hm, hd, Bool.and_self]
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .TupleType _, h | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by simp [plainField] at h

/-- The kinds of the fields of a sort of `Link.cloSorts` tell their types. -/
theorem capDTy_fields {R : InputRead} {L : Link} [hcl : CloOk R L] {i : Id} {σ : List (Id × Ty)} (hri : L.rich i = false) :
    ∀ {fs : List Param}, (∀ f T, Param.Param f T ∈ fs → L.CloField R (L.cloSorts R) i σ f T) →
      (∃ Ts, kindVTysOf (L.appTy R) (cloTy R L) ((Inox.Simplified.substParams σ fs).map (L.fieldKind R i)) = some Ts ∧
        erase_all Ts = erase_all ((param_types fs).map (esubst fun x => σ.lookup x))) ∧
      (detPs (fun h => !L.jfTy (erase (L.dTy R h))) (L.detSorts R).contains
        ((Inox.Simplified.substParams σ fs).map (L.fieldKind R i)) = true →
          cloKs R L ((Inox.Simplified.substParams σ fs).map (L.fieldKind R i)) = true)
  | [], _ => ⟨⟨[], rfl, rfl⟩, fun _ => rfl⟩
  | .Param f T :: fs, h => by
    obtain ⟨⟨Ts, h1, h2⟩, h3⟩ := capDTy_fields hri (fs := fs) fun g U hm => h g U (.tail _ hm)
    have key : (∃ T', capDTy R L (L.fieldKind R i (.Param f (Inox.Simplified.substTy σ T))) = some T' ∧
        erase T' = erase (esubst (fun x => σ.lookup x) T)) ∧
        ((detP (fun h => !L.jfTy (erase (L.dTy R h))) (L.detSorts R).contains
          (L.fieldKind R i (.Param f (Inox.Simplified.substTy σ T)))) = true →
            cloK R L (L.fieldKind R i (.Param f (Inox.Simplified.substTy σ T))) = true) := by
      rcases h f T (.head _) with ⟨hpf, he⟩ | ⟨-, g, U, hg, hU, he⟩
      · rw [fieldKind_nfn L R hri (clo_notRich hcl.clo hpf) (nfn_of_plainField hpf), fieldKindOf]
        obtain ⟨⟨T', a, b⟩, c⟩ := capDTy_plainField hpf
        exact ⟨⟨T', a, b.trans he⟩, c⟩
      · rw [hg]
        exact ⟨⟨U, by simpa only [capDTy, kindVTyOf] using hU, he⟩, fun h => by simpa only [detP, cloK] using h⟩
    obtain ⟨⟨T', a, b⟩, c⟩ := key
    simp only [capDTy] at a
    refine ⟨⟨T' :: Ts, ?_, ?_⟩, fun hd => ?_⟩
    · simp only [Inox.Simplified.substParams, List.map_cons, kindVTysOf, a, h1, Option.bind_some, Option.map_some]
    · simp only [param_types, List.map_cons, erase_all, b, h2]
    · simp only [Inox.Simplified.substParams, List.map_cons, detPs, Bool.and_eq_true] at hd
      simp only [Inox.Simplified.substParams, List.map_cons, cloKs, c hd.1, h3 hd.2, Bool.and_self]

/-- The scalars of `cloK`. -/
def scalarLK : LK → Bool
  | .int | .prim | .bool | .real | .str | .bv _ _ | .char | .unit | .sbv _ | .fp _ _ | .rm => true
  | _ => false

theorem cloK_scalar {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} {K : CMap} {C : Inox.Lowered.Codes} {CT : DCodes} {k : LK}
    {a a' x : Value} (h1 : Has T Cd k a) (h2 : Has T Cd k a') (hk : scalarLK k = true) (v1 : VK K C k a x CT)
    (v2 : VK K C k a' x CT) : a' = a := by
  cases h1 <;> simp only [scalarLK, Bool.false_eq_true] at hk <;> cases h2 <;> simp only [VK] at v1 v2
  case rm.rm m m' => cases m <;> cases m' <;> simp_all [rmCode]
  all_goals simp_all

variable [FunTyping] [ByResults]

/-- **Two values of a kind of `cloK` that are lowered to one value are of one class** of the type that the kind tells. -/
theorem cloK_same {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] {L : Link} [hcl : CloOk R L]
    (hInj : ∀ c θ d θ' c', (L.sig R).cmap c θ = some c' → (L.sig R).cmap d θ' = some c' → c = d) {k : LK} {a : Value}
    (h : Has (L.sig R).kinds (CodeTy O R L) k a) :
    (∀ a' x T, cloK R L k = true → capDTy R L k = some T → (ByResults.on → perTy R.program (erase T) = true) →
      Has (L.sig R).kinds (CodeTy O R L) k a' →
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k a x (linkCT O (linkCd O R.program) R L) →
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k a' x (linkCT O (linkCd O R.program) R L) →
      CSame O R.program (erase T) a a') ∧
    ∀ ks vs vs' xs Ts, k = .tuple ks → a = .TupleV vs → cloKs R L ks = true →
      kindVTysOf (L.appTy R) (cloTy R L) ks = some Ts → (ByResults.on → perTys R.program (erase_all Ts) = true) →
      Has (L.sig R).kinds (CodeTy O R L) k (.TupleV vs') →
      VKs (L.sig R).cmap (codesT O R.program (linkCd O R.program)) ks vs xs (linkCT O (linkCd O R.program) R L) →
      VKs (L.sig R).cmap (codesT O R.program (linkCd O R.program)) ks vs' xs (linkCT O (linkCd O R.program) R L) →
      RelTs (CSame O R.program) (erase_all Ts) vs vs' := by
  have h0 := h
  have tup : ∀ {ks : List LK} {vs : List Value},
      (∀ vs' xs Ts, cloKs R L ks = true →
        kindVTysOf (L.appTy R) (cloTy R L) ks = some Ts → (ByResults.on → perTys R.program (erase_all Ts) = true) →
        Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs') →
        VKs (L.sig R).cmap (codesT O R.program (linkCd O R.program)) ks vs xs (linkCT O (linkCd O R.program) R L) →
        VKs (L.sig R).cmap (codesT O R.program (linkCd O R.program)) ks vs' xs (linkCT O (linkCd O R.program) R L) →
        RelTs (CSame O R.program) (erase_all Ts) vs vs') →
      ∀ a' x T, cloK R L (.tuple ks) = true → capDTy R L (.tuple ks) = some T →
        (ByResults.on → perTy R.program (erase T) = true) → Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) a' →
        VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) (.tuple ks) (.TupleV vs) x
          (linkCT O (linkCd O R.program) R L) →
        VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) (.tuple ks) a' x
          (linkCT O (linkCd O R.program) R L) →
        CSame O R.program (erase T) (.TupleV vs) a' := by
    intro ks vs hk a' x T hc hT hp h2 v1 v2
    simp only [capDTy, kindVTyOf, Option.map_eq_some_iff] at hT
    obtain ⟨Ts, hTs, rfl⟩ := hT
    obtain ⟨xs, rfl, v1⟩ := vk_tuple_inv v1
    obtain ⟨vs', rfl⟩ : ∃ vs', a' = .TupleV vs' := by cases h2 <;> exact ⟨_, rfl⟩
    obtain ⟨_, he, v2⟩ := vk_tuple_inv v2
    cases he
    simp only [erase, perTy] at hp ⊢
    exact csame_tuple (hk _ _ _ (by simpa only [cloK] using hc) hTs hp h2 v1 v2)
  induction h with
  | tupleNil =>
    refine ⟨tup ?_, ?_⟩
    · intro vs' xs Ts _ hT _ h2 _ _
      simp only [kindVTysOf, Option.some.injEq] at hT
      subst hT
      cases h2
      simp only [erase_all, RelTs]
    · intro ks vs vs' xs Ts e1 e2 _ hT _ h2 _ _
      cases e1; cases e2
      simp only [kindVTysOf, Option.some.injEq] at hT
      subst hT
      cases h2
      simp only [erase_all, RelTs]
  | @tupleCons k ks v vs hv hr ih1 ihr =>
    have key : ∀ vs' xs Ts, cloKs R L (k :: ks) = true →
        kindVTysOf (L.appTy R) (cloTy R L) (k :: ks) = some Ts → (ByResults.on → perTys R.program (erase_all Ts) = true) →
        Has (L.sig R).kinds (CodeTy O R L) (.tuple (k :: ks)) (.TupleV vs') →
        VKs (L.sig R).cmap (codesT O R.program (linkCd O R.program)) (k :: ks) (v :: vs) xs
          (linkCT O (linkCd O R.program) R L) →
        VKs (L.sig R).cmap (codesT O R.program (linkCd O R.program)) (k :: ks) vs' xs (linkCT O (linkCd O R.program) R L) →
        RelTs (CSame O R.program) (erase_all Ts) (v :: vs) vs' := by
      intro vs' xs Ts hc hTs hp h2 v1 v2
      simp only [kindVTysOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hTs
      obtain ⟨T, hT, Us, hUs, rfl⟩ := hTs
      cases h2 with
      | tupleCons h2 hs2 =>
      cases xs with
      | nil => simp [VKs] at v1
      | cons x xs =>
      simp only [VKs] at v1 v2
      simp only [cloKs, Bool.and_eq_true] at hc
      simp only [erase_all_cons, perTys, Bool.and_eq_true] at hp
      simp only [erase_all_cons, RelTs]
      exact ⟨(ih1 hv).1 _ _ _ hc.1 hT (fun on => (hp on).1) h2 v1.1 v2.1,
        (ihr hr).2 _ _ _ _ _ rfl rfl hc.2 hUs (fun on => (hp on).2) hs2 v1.2 v2.2⟩
    refine ⟨tup key, ?_⟩
    intro ks' vs0 vs' xs Ts e1 e2
    cases e1; cases e2
    exact key _ _ _
  | @data s c tps ks vs hc hr _ ih =>
    refine ⟨fun a' x T hk hT hp h2 v1 v2 => ?_, by simp⟩
    simp only [cloK, Bool.and_eq_true] at hk
    obtain ⟨hk1, hk2⟩ := hk
    have hm := List.contains_iff_mem.mp hk1
    simp only [capDTy, kindVTyOf, cloTy, hk1, Bool.or_true, ite_true, Option.some.injEq] at hT
    subst hT
    cases h2 with
    | @data _ c2 tps2 ks2 vs2 hc2 hr2 _ =>
    obtain ⟨d1, t1, tp1, ks1', as, rfl, m1, hk1', v1⟩ := vk_adt_iff.mp v1
    obtain ⟨d2, t2, tp2, ks2', bs, he, m2, hk2', v2⟩ := vk_adt_iff.mp v2
    cases he
    obtain rfl := hInj _ _ _ _ _ m1 m2
    have e1 := (kinds_targs hc).1
    have e2 := (kinds_targs hc2).1
    have e3 := (kinds_targs hk1').1
    have e4 := (kinds_targs hk2').1
    subst e1
    obtain rfl := e2
    have hc1 : (L.sig R).kinds c tp1 = some (s, ks1') := hk1'
    have hc3 : (L.sig R).kinds c tp2 = some (s, ks2') := hk2'
    rw [← e3] at hc1
    rw [← e4] at hc3
    have hc0 : (L.sig R).kinds c ((L.sig R).dtargs s) = _ := hc
    have hc0' : (L.sig R).kinds c ((L.sig R).dtargs s) = _ := hc2
    rw [hc0] at hc1 hc3 hc0'
    cases hc1; cases hc3; cases hc0'
    rw [codesT_plain] at v1 v2
    have hdet := detSorts_spec hc hk2
    obtain ⟨fs, hl, -, -, rfl⟩ := link_kinds_inv hc
    obtain ⟨hmem, _, _, hk⟩ := Inox.Simplified.lookup_ctor_mem hl
    cases hk
    obtain ⟨tparams, inv, hls, hlen, herase, hri, hcs⟩ := hcl.clo _ hm
    have hfs := instFieldsA_of hls (A := L.ins R) fs
    rw [instFields_eq, hfs] at ih hr2 v1 v2 hdet hr
    obtain ⟨⟨Ts, hTs, heT⟩, hck⟩ := capDTy_fields hri (hcs _ _ hmem)
    have hF : ctorTys R.ctors R.sorts (L.srt s) (L.instTargs R s) c = some ((param_types fs).map
        (esubst fun x => (tparams.zip (L.instTargs R s)).lookup x)) := by
      simp [ctorTys, hl, hls, hlen]
    simp only [erase, herase] at hp ⊢
    have hpf : ByResults.on → perTys R.program (erase_all Ts) = true := fun on => by
      rw [heT]
      have hp := hp on
      cases hf : foTy (pSs R.program) (foSorts (pCs R.program) (pSs R.program)) (.ADTType (L.srt s) (L.instTargs R s))
      · exact perTys_iff.2 fun F hF' => (perTy_rk_adt hp hf hF F hF').1
      · exact perTys_iff.2 fun F hF' => perTy_of_fo _ (foTys_all.1 (ctorTys_foTys hF hf) F hF')
    have := (ih hr).2 _ _ _ _ _ rfl rfl (hck hdet) hTs hpf hr2 v1 v2
    rw [heT] at this
    exact csame_adt (O := O) (P := R.program) hF (by simp [sortEq, pSs, InputRead.program, hls]) hp this
  | @code g v hcd =>
    refine ⟨fun a' x T hk hT _ h2 v1 v2 => ?_, by simp⟩
    have hg : L.dTy R g = T := by
      simp only [capDTy, kindVTyOf] at hT
      simp only [Link.dTy, hT, Option.getD_some]
    have c2 : CodeTy O R L g a' := by cases h2; assumption
    simp only [cloK, Bool.not_eq_true'] at hk
    obtain ⟨_, _, _, i, B, _, rfl, hi, hb⟩ := vk_code_clo v1
    obtain ⟨_, _, _, j, B', _, hij, hj, hb'⟩ := vk_code_clo v2
    cases hij
    rw [← hg]
    refine chainCodeT_inv hO.toSoundRest (T := erase (L.dTy R g)) (T' := erase (L.dTy R g)) (erase_erase _) (erase_erase _)
      (erase_erase _) ?_ (codeTy_val hcd).selfT (codeTy_val c2).selfT
    subst_vars
    rw [code_chain hk hi hb, code_chain hk hj hb']
  | _ =>
    refine ⟨fun a' x T hk hT hp h2 v1 v2 => ?_, by simp⟩
    first
    | (simp only [cloK, Bool.false_eq_true] at hk; done)
    | (rw [cloK_scalar h0 h2 rfl v1 v2]
       exact .step (cstep_self (selfT_of_tcv ((tcv_of_cap h0).1 _ hT) fun on => (per_of_cap h0 on).1 _ hT (hp on))))

end Inox.Certify
