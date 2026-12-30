/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Applications.Dispatchers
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
# The types of the values that a lambda captures

The kind of a captured variable tells the type of its values (`capDTy`): that of `kindVTy`, also for the
datatypes whose fields are function values (`Link.cloSorts`), and tuples with these. The values are of this
type (`tcv_of_cap`), and of a class of it where the relation of the classes speaks of the type (`per_of_cap`).
-/

namespace Inox.Certify

open Eo SmtEval Smtm Logos
open Inox Inox.Bridge Inox.Joined Inox.Lowered Inox.Rules Inox.Model Inox.Semantics

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-- The sorts of the link with fields of function values are of `Link.CloSorts`, as the check of the link asks
(`cloSorts_link`). -/
class CloOk (R : InputRead) (L : Link) : Prop where
  clo : L.CloSorts R (L.cloSorts R)

/-- `s` is an instance of a datatype whose values are lowered along the types of their fields (`Link.kf`): these are
of any types. -/
def kfSort (R : InputRead) (L : Link) (s : Id) : Bool :=
  L.kfOk R && L.kf.any fun p => L.nmE p.1 p.2 == s

/-- The type of the values of the sort `s`: plain ones, and those with fields of function values. -/
def cloTy (R : InputRead) (L : Link) (s : Id) : Option Ty :=
  if plainField (L.plainSorts R) (L.ins R) (.ADTType (L.srt s) (L.instTargs R s)) || (L.cloSorts R).contains s ||
      kfSort R L s then
    some (.ADTType (L.srt s) (L.instTargs R s)) else none

/-- The type of the values of the kind `k` that a lambda captures. -/
def capDTy (R : InputRead) (L : Link) : LK → Option Ty :=
  kindVTyOf (L.appTy R) (cloTy R L)

theorem cloSorts_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    L.cloSorts { R with interps := is } = L.cloSorts R := by
  unfold Link.cloSorts
  have : L.cloSort { R with interps := is } = L.cloSort R := rfl
  rw [this]
  rfl

theorem kfSort_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    kfSort { R with interps := is } L = kfSort R L := rfl

theorem capDTy_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    capDTy { R with interps := is } L = capDTy R L := by
  have h := cloSorts_interps R is L
  have h : cloTy { R with interps := is } L = cloTy R L := by
    funext s
    unfold cloTy
    rw [h, kfSort_interps]
    rfl
  unfold capDTy
  rw [h]
  rfl

theorem perTy_interps (R : InputRead) (is : List Interpretation) :
    perTy { R with interps := is }.program = perTy R.program := by
  funext T
  rw [perTy_eq, perTy_eq]
  rfl

variable [FunTyping] [ByResults]

theorem kfSort_spec {R : InputRead} {L : Link} {s : Id} (h : kfSort R L s = true) :
    L.kfOk R = true ∧ ∃ tps, L.kfdom (L.srt s) tps = true ∧ L.nmE (L.srt s) tps = s ∧ L.instTargs R s = erase_all tps := by
  simp only [kfSort, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨hk, ⟨s0, tps⟩, hm, rfl⟩ := h
  have hd : L.kfdom s0 tps = true := List.any_eq_true.mpr ⟨_, hm, by simp [tysEqB_refl]⟩
  obtain ⟨_, _, _, _, _, hs, ht, -⟩ := kfOk_spec hk hd
  exact ⟨hk, tps, by rw [hs]; exact hd, by rw [hs], ht⟩

/-- The three cases of a value of a sort of `cloTy`. -/
theorem cloTy_cases {R : InputRead} {L : Link} [hcl : CloOk R L] {s : Id} {T : Ty} (h : cloTy R L s = some T) :
    kindVTy R L (.data s) = some T ∨ erase T = .ADTType (L.srt s) (L.instTargs R s) ∧ s ∈ L.cloSorts R ∨
      L.kfOk R = true ∧ ∃ tps, L.kfdom (L.srt s) tps = true ∧ L.nmE (L.srt s) tps = s ∧
        erase T = erase (.ADTType (L.srt s) tps) := by
  unfold cloTy at h
  split at h
  swap
  · cases h
  next hs =>
  cases h
  rcases (Bool.or_eq_true ..).mp hs with hs | hs
  swap
  · obtain ⟨hk, tps, hd, hn, ht⟩ := kfSort_spec hs
    exact .inr (.inr ⟨hk, tps, hd, hn, by simp only [erase, ht, erase_all_erase_all]⟩)
  rcases (Bool.or_eq_true ..).mp hs with hs | hs
  · exact .inl (by simp only [kindVTy, kindVTyOf, hs, ite_true])
  · have hs := List.contains_iff_mem.mp hs
    obtain ⟨_, _, -, -, he, -⟩ := hcl.clo _ hs
    exact .inr (.inl ⟨by simp only [erase, he], hs⟩)

/-- A value of a sort of `kf` is of its type, and one that the classes speak of. -/
theorem kf_of_has {O : Oracle} {R : InputRead} {L : Link} (hkf : L.kfOk R = true) {s : Id} {tps : List Ty}
    (hd : L.kfdom s tps = true) {v : Value} (h : Has (L.sig R).kinds (CodeTy O R L) (.data (L.nmE s tps)) v) :
    TCV O R.program (erase (.ADTType s tps)) v ∧
      (ByResults.on → perTy R.program (erase (.ADTType s tps)) = true → PerS O R.program (erase (.ADTType s tps)) v v) := by
  have hA := kindsF_link hkf
  have hk : kA L.τ L.kfdom L.nmE (L.cgFn R) (.ADTType s tps) = some (.data (L.nmE s tps)) := by
    simp only [kA, hd, ite_true]
  have hcg : ∀ {T : Ty} {g : Id} {v : Value}, L.cgFn R T = some g → CodeTy O R L g v →
      (∃ ps b e, v = .ClosureV ps b e) ∧ TCV O R.program (erase T) v := fun hg hc =>
    cg_of_has (Option.filter_eq_some_iff.mp hg).1 (.code hc)
  have ho := kA_ofTy hA (fun _ _ _ hg hc => (hcg hg hc).1) _ v _ (Nat.lt_succ_self _) hk h
  refine ⟨kA_tcv (P := R.program) hA (kfdom_eqEv hkf) (fun _ _ _ hg hc => ?_) (fun _ h => h) _ v _
    (Nat.lt_succ_self _) hk h ho, fun on hp => ?_⟩
  · have := (hcg hg hc).2
    rwa [erase_erase] at this
  · exact kA_per (P := R.program) hA (kfdom_eqEv hkf) (fun F g v hg hc => by
      have := cg_per (Option.filter_eq_some_iff.mp hg).1 (.code hc) on
      rwa [erase_erase] at this) (fun _ h => h) _ v _ (Nat.lt_succ_self _) hk h ho hp

/-- A value of a kind that tells its type is of that type. -/
theorem tcv_of_cap {O : Oracle} {R : InputRead} {L : Link} [hcl : CloOk R L] {k : LK} {v : Value}
    (h : Has (L.sig R).kinds (CodeTy O R L) k v) :
    (∀ T, capDTy R L k = some T → TCV O R.program (erase T) v) ∧
    ∀ ks, k = .tuple ks → ∃ vs, v = .TupleV vs ∧ ∀ Ts, kindVTysOf (L.appTy R) (cloTy R L) ks = some Ts →
      TCVL O R.program (erase_all Ts) vs := by
  have h0 := h
  induction h with
  | tupleNil =>
    have hn : TCVL O R.program (erase_all []) [] := .nil
    refine ⟨fun T hT => ?_, fun ks hk => ?_⟩
    · simp only [capDTy, kindVTyOf, kindVTysOf, Option.map_some, Option.some.injEq] at hT
      subst hT
      exact .tuple hn
    · cases hk
      exact ⟨[], rfl, fun Ts hTs => by simp only [kindVTysOf, Option.some.injEq] at hTs; subst hTs; exact hn⟩
  | @tupleCons k ks v vs hv hr ih1 ihr =>
    have hc : ∀ Ts, kindVTysOf (L.appTy R) (cloTy R L) (k :: ks) = some Ts → TCVL O R.program (erase_all Ts) (v :: vs) := by
      intro Ts hTs
      simp only [kindVTysOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hTs
      obtain ⟨T, hT, Us, hUs, rfl⟩ := hTs
      obtain ⟨vs', he, h2⟩ := (ihr hr).2 ks rfl
      cases he
      rw [erase_all_cons]
      exact .cons ((ih1 hv).1 T hT) (h2 Us hUs)
    refine ⟨fun T hT => ?_, fun ks' hk => ?_⟩
    · simp only [capDTy, kindVTyOf, Option.map_eq_some_iff] at hT
      obtain ⟨Ts, hTs, rfl⟩ := hT
      exact .tuple (hc Ts hTs)
    · cases hk
      exact ⟨_, rfl, hc⟩
  | data =>
    refine ⟨fun T hT => ?_, fun _ h => by cases h⟩
    simp only [capDTy, kindVTyOf] at hT
    rcases cloTy_cases hT with hT | ⟨he, hs⟩ | ⟨hkf, tps, hd, hn, he⟩
    · exact (tcv_of_has (plainSorts_ok L R) h0).1 _ hT
    · rw [he]
      exact ((clo_of_has hcl.clo h0).1 _ rfl hs).2
    · rw [he]
      exact (kf_of_has hkf hd (by rw [hn]; exact h0)).1
  | _ => exact ⟨fun T hT => (tcv_of_has (plainSorts_ok L R) h0).1 T (by simpa only [capDTy, kindVTy, kindVTyOf] using hT),
      fun _ h => by cases h⟩

/-- A value of a kind that tells its type is one that the classes speak of, where the relation of the
classes speaks of the type. -/
theorem per_of_cap {O : Oracle} {R : InputRead} {L : Link} [hcl : CloOk R L] {k : LK} {v : Value}
    (h : Has (L.sig R).kinds (CodeTy O R L) k v) (on : ByResults.on) :
    (∀ T, capDTy R L k = some T → perTy R.program (erase T) = true → PerS O R.program (erase T) v v) ∧
    ∀ ks, k = .tuple ks → ∃ vs, v = .TupleV vs ∧ ∀ Ts, kindVTysOf (L.appTy R) (cloTy R L) ks = some Ts →
      perTys R.program (erase_all Ts) = true → PerL (fnSpec O R.program) (erase_all Ts) vs vs := by
  have h0 := h
  induction h with
  | tupleNil =>
    refine ⟨fun T hT _ => ?_, fun ks hk => ?_⟩
    · simp only [capDTy, kindVTyOf, kindVTysOf, Option.map_some, Option.some.injEq] at hT
      subst hT
      exact perT_tuple.mpr ⟨[], [], rfl, rfl, by simp [erase_all, PerL]⟩
    · cases hk
      exact ⟨[], rfl, fun Ts hTs _ => by
        simp only [kindVTysOf, Option.some.injEq] at hTs; subst hTs; simp [erase_all, PerL]⟩
  | @tupleCons k ks v vs hv hr ih1 ihr =>
    have hc : ∀ Ts, kindVTysOf (L.appTy R) (cloTy R L) (k :: ks) = some Ts → perTys R.program (erase_all Ts) = true →
        PerL (fnSpec O R.program) (erase_all Ts) (v :: vs) (v :: vs) := by
      intro Ts hTs hp
      simp only [kindVTysOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hTs
      obtain ⟨T, hT, Us, hUs, rfl⟩ := hTs
      obtain ⟨vs', he, h2⟩ := (ihr hr).2 ks rfl
      cases he
      rw [erase_all_cons] at hp ⊢
      simp only [perTys, Bool.and_eq_true] at hp
      simp only [PerL]
      exact ⟨(ih1 hv).1 T hT hp.1, h2 Us hUs hp.2⟩
    refine ⟨fun T hT hp => ?_, fun ks' hk => ?_⟩
    · simp only [capDTy, kindVTyOf, Option.map_eq_some_iff] at hT
      obtain ⟨Ts, hTs, rfl⟩ := hT
      simp only [erase, perTy] at hp ⊢
      exact perT_tuple.mpr ⟨_, _, rfl, rfl, hc Ts hTs hp⟩
    · cases hk
      exact ⟨_, rfl, hc⟩
  | data =>
    refine ⟨fun T hT hp => ?_, fun _ h => by cases h⟩
    simp only [capDTy, kindVTyOf] at hT
    rcases cloTy_cases hT with hT | ⟨he, hs⟩ | ⟨hkf, tps, hd, hn, he⟩
    · exact (val_of_has (plainSorts_ok L R) h0 on).1 _ hT hp
    · rw [he] at hp ⊢
      exact (clo_per on hcl.clo h0).1 _ rfl hs hp
    · rw [he] at hp ⊢
      exact (kf_of_has hkf hd (by rw [hn]; exact h0)).2 on hp
  | _ => exact ⟨fun T hT => (val_of_has (plainSorts_ok L R) h0 on).1 T (by simpa only [capDTy, kindVTy, kindVTyOf] using hT),
      fun _ h => by cases h⟩

end Inox.Certify
