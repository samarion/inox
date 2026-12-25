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

/-- The type of the values of the sort `s`: plain ones, and those with fields of function values. -/
def cloTy (R : InputRead) (L : Link) (s : Id) : Option Ty :=
  if plainField (L.plainSorts R) (L.ins R) (.ADTType (L.srt s) (L.instTargs R s)) || (L.cloSorts R).contains s then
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

theorem capDTy_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    capDTy { R with interps := is } L = capDTy R L := by
  have h := cloSorts_interps R is L
  have h : cloTy { R with interps := is } L = cloTy R L := by
    funext s
    unfold cloTy
    rw [h]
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

/-- The two cases of a value of a sort of `cloTy`. -/
theorem cloTy_cases {R : InputRead} {L : Link} [hcl : CloOk R L] {s : Id} {T : Ty} (h : cloTy R L s = some T) :
    kindVTy R L (.data s) = some T ∨ erase T = .ADTType (L.srt s) (L.instTargs R s) ∧ s ∈ L.cloSorts R := by
  unfold cloTy at h
  split at h
  swap
  · cases h
  next hs =>
  cases h
  rcases (Bool.or_eq_true ..).mp hs with hs | hs
  · exact .inl (by simp only [kindVTy, kindVTyOf, hs, ite_true])
  · have hs := List.contains_iff_mem.mp hs
    obtain ⟨_, _, -, -, he, -⟩ := hcl.clo _ hs
    exact .inr ⟨by simp only [erase, he], hs⟩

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
    rcases cloTy_cases hT with hT | ⟨he, hs⟩
    · exact (tcv_of_has (plainSorts_ok L R) h0).1 _ hT
    · rw [he]
      exact ((clo_of_has hcl.clo h0).1 _ rfl hs).2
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
    rcases cloTy_cases hT with hT | ⟨he, hs⟩
    · exact (val_of_has (plainSorts_ok L R) h0 on).1 _ hT hp
    · rw [he] at hp ⊢
      exact (clo_per on hcl.clo h0).1 _ rfl hs hp
  | _ => exact ⟨fun T hT => (val_of_has (plainSorts_ok L R) h0 on).1 T (by simpa only [capDTy, kindVTy, kindVTyOf] using hT),
      fun _ h => by cases h⟩

end Inox.Certify
