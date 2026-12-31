/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ClassSet
public import Inox.Joined.FnFields
public import Inox.Joined.SelfRes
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
  by_cases hf : foI P (.MapType K V)
  · exact perT_self_foI hf hp h
  obtain ⟨_, _, _, _, e, hes, -, hk, ht⟩ := tcv_map h
  cases e
  have hK := perFo_mapK hp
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
    by_cases hf : foI P T
    · exact perT_self_foI hf hp h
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
        perS_foV n y T ?_ (hx y hy) (perTy_rk_adt hp (perFo_false hf) hF T hT).1 ht)
      have := List.sizeOf_lt_of_mem hy
      simp only [Value.ADTV.sizeOf_spec] at hn
      omega
    | MapType K V =>
      obtain ⟨k, t, es, d, rfl, hes, hd, -⟩ := tcv_map h
      cases hx with
      | prim hx => simp [IsPrim] at hx
      | map hxd _ hxw =>
      have hV := (perTy_rk_map hp (perFo_false hf)).2.1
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
      refine perS_set hp h fun y hy => perS_foV n y T ?_ (hx y hy) (perTy_rk_set hp (perFo_false hf)).1 (hxs y hy)
      have := List.sizeOf_lt_of_mem hy
      simp only [Value.SetV.sizeOf_spec] at hn
      omega
    | _ => exact absurd (perFo_foI (by simpa only [perTy] using hp)) hf

/-- First-order values of one normal form are of one class, position by position. -/
theorem relTs_canon : ∀ {Ts : List Ty} {xs ys : List Value}, (∀ T ∈ Ts, FoTy P T) →
    (∀ T ∈ Ts, FoKeysB P T) → TCVL O P Ts xs →
    TCVL O P Ts ys → canonDs xs = canonDs ys → RelTs (CSame O P) Ts xs ys
  | [], _, _, _, _, hx, hy, _ => by cases hx; cases hy; trivial
  | T :: Ts, _, _, hT, hk, hx, hy, h => by
    cases hx with | cons hx hxs =>
    cases hy with | cons hy hys =>
    simp only [canonDs, List.cons.injEq] at h
    have hk0 := hk _ (.head _)
    exact ⟨.step ⟨(val_fo (hT _ (.head _)) hk0 hx).selfT, (val_fo (hT _ (.head _)) hk0 hy).selfT,
      .inl (both_fo (hT _ (.head _)) (FoKeys.of_foKeys hk0) (tcv_valTy hx) (tcv_valTy hy) h.1)⟩,
      relTs_canon (fun T h => hT T (.tail _ h)) (fun T h => hk T (.tail _ h)) hxs hys h.2⟩

omit [ByResults] in
theorem resultTy_selfRes {lo : List Ty} {D : Bool → Ty → Bool} (hD : ∀ up T, D up T = true → ResultTy P T) {up : Bool} :
    ∀ {T : Ty}, selfRes lo (pCs P) (pSs P) D up T = true → ResultTy P T
  | .FunctionType Ts U, h => by
    simp only [selfRes, Bool.and_eq_true] at h
    exact .into (.fn trivial (resultTy_selfRes hD h.2.2))
  | .TupleType Ts, h => by
    simp only [selfRes, selfRess_iff] at h
    exact .into (.tuple fun T hT => have := List.sizeOf_lt_of_mem hT; resultTy_selfRes hD (h T hT))
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .SetType _, h | .BagType _, h
  | .MapType _ _, h | .ADTType _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h | .RefinementType _ _ _, h => by
    simp only [selfRes, Bool.or_eq_true, Bool.and_eq_true] at h
    exact h.elim (fun h => .into (.fo h.1 (FoKeys.of_foKeys h.2))) (hD _ _)

omit [ByResults] in
/-- What the datatypes of `selfResData` are: ones of a family without equalities of their own, closed under fields
up to those of `selfRes`. -/
theorem selfResData_family {lo : List Ty} {n : Nat} {up : Bool} {T : Ty}
    (h : selfResData lo (pCs P) (pSs P) (n + 1) up T = true) : ∃ G : Ty → Prop, G T ∧
      (∀ {U : Ty}, G U → ∃ s tps, U = .ADTType s tps ∧ sortEq (pSs P) s = false) ∧
      ∀ {s : Id} {tps : List Ty} {c : Id} {Fs : List Ty} {F : Ty}, G (.ADTType s tps) →
        ctorTys (pCs P) (pSs P) s tps c = some Fs → F ∈ erase_all Fs → ¬G F →
        selfRes lo (pCs P) (pSs P) (selfResData lo (pCs P) (pSs P) n) up F = true := by
  simp only [selfResData, familyOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hT, h⟩ := h
  generalize fieldFamily (pCs P) (pSs P) 100 [T] = Gs at hT h
  refine ⟨(· ∈ Gs), mem_of_any_tyBeq hT, fun {U} hU => ?_, fun {s tps c Fs F} hG hc hF hn => ?_⟩
  · have hU := (h U hU).1
    split at hU
    · exact ⟨_, _, rfl, by simpa using hU⟩
    · cases hU
  · have hF := (Bool.or_eq_true _ _).mp ((h _ hG).2 F (mem_fieldTysOf hc hF))
    exact hF.resolve_left fun h => hn (mem_of_any_tyBeq h)

omit [ByResults] in
theorem resultTy_selfResData {lo : List Ty} : ∀ (n : Nat) {up : Bool} {T : Ty},
    selfResData lo (pCs P) (pSs P) n up T = true → ResultTy P T
  | 0, _, _, h => by simp [selfResData] at h
  | n + 1, up, T, h => by
    obtain ⟨G, hT, hG, hF⟩ := selfResData_family h
    refine ⟨fun T => G T ∨ ResultTy P T, fun T h => ?_, .inl hT⟩
    rcases h with h | h
    · obtain ⟨s, tps, rfl, heq⟩ := hG h
      refine .adt heq fun {c Fs F} hc hm => ?_
      by_cases hg : G F
      · exact .inl hg
      · exact .inr (resultTy_selfRes (fun _ _ => resultTy_selfResData n) (hF h hc hm hg))
    · exact h.out.mono (fun _ h => h) fun _ h => .inr h

omit [ByResults] in
/-- The types of `selfResTy` are ones at which values may have the same results. -/
theorem resultTy_self {lo : List Ty} {up : Bool} {T : Ty} (h : selfResTy lo (pCs P) (pSs P) up T = true) : ResultTy P T :=
  resultTy_selfRes (fun _ _ => resultTy_selfResData 4) h

omit [ByResults] in
/-- Values of type-checked closures have the same results as themselves. -/
theorem sameRes_self [KeepsAdmitted O P] (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') {T : Ty}
    (hT : ResultTy P T) {v : Value} (h : TCV O P T v) : SameRes O P T v v :=
  sameRes_of_trq hO hTW hT ⟨h, h, tcv_tr h, tcv_tr h⟩

omit [ByResults] in
/-- Related arguments keep the results of a function value the same, and so do function values with the same
results. -/
theorem sameRes_apply [KeepsAdmitted O P] (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') {Ts : List Ty} {U : Ty}
    (hU : ResultTy P U) {f g : Value} (h : SameRes O P (.FunctionType Ts U) f g) {xs ys : List Value}
    (hx : TCVL O P Ts xs) (hy : TCVL O P Ts ys) (hxy : RelTs (SameRes O P) Ts xs ys) {n : Int} {r : Value}
    (hr : apply O P true n f xs = .Ok r) : ∃ m s, apply O P true m g ys = .Ok s ∧ SameRes O P U r s := by
  have hR := runs_of_sound (P := P) hO hTW
  have hl := sameResLeaf_ok (P := P) hO
  have ⟨hf, hg⟩ := h.tcv
  have rel : ∀ {Ts : List Ty} {xs ys : List Value}, TCVL O P Ts xs → RelTs (SameRes O P) Ts xs ys →
      TRLq (· = O) P (some (sameResLeaf O P)) Ts xs ys := by
    intro Ts
    induction Ts with
    | nil => intro xs ys _ h; cases xs <;> cases ys <;> first | exact .nil | exact h.elim
    | cons T Ts ih =>
      intro xs ys hx h
      cases hx with | cons hx t =>
      cases ys with
      | nil => exact h.elim
      | cons y ys => exact .cons (trq_sameRes h.1 (tcv_tr hx)) (ih t h.2)
  have symm : ∀ {Ts : List Ty} {xs ys : List Value}, RelTs (SameRes O P) Ts xs ys → RelTs (SameRes O P) Ts ys xs := by
    intro Ts
    induction Ts with
    | nil => intro xs ys h; cases xs <;> cases ys <;> trivial
    | cons T Ts ih =>
      intro xs ys h
      cases xs <;> cases ys <;> try exact h.elim
      exact ⟨h.1.symm, ih h.2⟩
  have ax := leafAsksL_ask (rel := (sameResLeaf O P).rel) |>.2 hx
  have ay := leafAsksL_ask (rel := (sameResLeaf O P).rel) |>.2 hy
  obtain ⟨m, s, hs, hrs⟩ := tr_apply_allR (Ws := (· = O)) rfl hR hl (trq_sameRes h (tcv_tr hf)) (rel hx hxy) ax ay hr
  obtain ⟨n', r', hr', hsr⟩ := tr_apply_allR (Ws := (· = O)) rfl hR hl (trq_sameRes h.symm (tcv_tr hg))
    (rel hy (symm hxy)) ay ax hs
  cases hR.uniq hr hr'
  exact ⟨m, s, hs, sameRes_of_trq hO hTW hU
    ⟨has_tcv hO hTW hf hx ⟨_, hr⟩, has_tcv hO hTW hg hy ⟨_, hs⟩, hrs, hsr⟩⟩

omit [ByResults] in
/-- Lists that a relation relates position by position are related by another that it gives at their types. -/
theorem relTs_imp {R M : Ty → Value → Value → Prop} : ∀ {Ts : List Ty} {xs ys : List Value},
    (∀ T ∈ Ts, ∀ a b, R T a b → M T a b) → RelTs R Ts xs ys → RelTs M Ts xs ys :=
  fun h => relTs_map fun T hT _ _ => h T hT _ _

omit [ByResults] in
/-- Values of type-checked closures that a relation relates to themselves are related position by position. -/
theorem relTs_of_tcv {R : Ty → Value → Value → Prop} : ∀ {Ts : List Ty} {xs : List Value},
    (∀ T ∈ Ts, ∀ v, TCV O P T v → R T v v) → TCVL O P Ts xs → RelTs R Ts xs xs
  | [], _, _, .nil => trivial
  | _ :: _, _, h, .cons hx t => ⟨h _ (.head _) _ hx, relTs_of_tcv (fun T hT => h T (.tail _ hT)) t⟩

omit [ByResults] in
theorem perL_iff_relTs {S : FnSpec O P} : ∀ {Ts : List Ty} {xs ys : List Value},
    PerL S Ts xs ys ↔ RelTs (PerT S) Ts xs ys
  | [], [], [] => by simp [PerL, RelTs]
  | [], _ :: _, _ | [], [], _ :: _ => by simp [PerL, RelTs]
  | _ :: _, [], _ | _ :: _, _ :: _, [] => by simp [PerL, RelTs]
  | _ :: _, _ :: _, _ :: _ => by simp only [PerL, RelTs, perL_iff_relTs]

omit [ByResults] in
/-- Tuples with the same results have components with the same results. -/
theorem sameRes_tuple_inv {Ts : List Ty} {a b : Value} (h : SameRes O P (.TupleType Ts) a b) :
    ∃ xs ys, a = .TupleV xs ∧ b = .TupleV ys ∧ RelTs (SameRes O P) Ts xs ys := by
  have ⟨ha, hb⟩ := h.tcv
  replace h := h.out
  cases h with
  | fo hF hk h =>
    obtain ⟨xs, rfl, tx⟩ := tcv_tuple ha
    obtain ⟨ys, rfl, ty⟩ := tcv_tuple hb
    refine ⟨xs, ys, rfl, rfl, ?_⟩
    simp only [FoTy, foTy, foTys_all] at hF
    simp only [canonD, Value.TupleV.injEq] at h
    replace hk := FoKeys.tuple hk
    clear ha hb
    induction Ts generalizing xs ys with
    | nil => cases tx; cases ty; trivial
    | cons T Ts ih =>
      cases tx with | cons hx tx =>
      cases ty with | cons hy ty =>
      simp only [canonDs, List.cons.injEq] at h
      exact ⟨sameRes_fo (hF T (.head _)) (hk T (.head _)) hx hy h.1,
        ih _ tx _ ty (fun T h => hF T (.tail _ h)) h.2 (fun T h => hk T (.tail _ h))⟩
  | tuple hl => exact ⟨_, _, rfl, rfl, hl⟩

omit [ByResults] in
/-- The fields of a type of `ResultTy` are of such types. -/
theorem resultTy_field {s c : Id} {tps Fs : List Ty} (h : ResultTy P (.ADTType s tps))
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) : ∀ F ∈ erase_all Fs, ResultTy P F := fun F hm => by
  cases h.out with
  | fo h hk => exact .into (.fo (foTys_all.1 (ctorTys_foTys hF h) F hm) (FoKeys.ctorTys hF hk F hm))
  | adt _ h => exact h hF hm

omit [ByResults] in
/-- The fields of a type of `perTy` are of such types. -/
theorem perTy_field {s c : Id} {tps Fs : List Ty} (hp : perTy P (.ADTType s tps) = true)
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) : ∀ F ∈ erase_all Fs, perTy P F = true := fun F hm => by
  by_cases hf : foI P (.ADTType s tps)
  · exact perTy_fields hp hf.1 hF F hm
  · exact (perTy_rk_adt hp (perFo_false hf) hF F hm).1

omit [ByResults] in
theorem relTs_canonD : ∀ {Ts : List Ty} {xs ys : List Value}, (∀ T ∈ Ts, FoTy P T) → (∀ T ∈ Ts, FoKeys P T) →
    TCVL O P Ts xs → TCVL O P Ts ys → canonDs xs = canonDs ys → RelTs (SameRes O P) Ts xs ys
  | [], _, _, _, _, .nil, .nil, _ => trivial
  | T :: Ts, _, _, hT, hk, .cons hx hxs, .cons hy hys, h => by
    simp only [canonDs, List.cons.injEq] at h
    exact ⟨sameRes_fo (hT T (.head _)) (hk T (.head _)) hx hy h.1,
      relTs_canonD (fun T h => hT T (.tail _ h)) (fun T h => hk T (.tail _ h)) hxs hys h.2⟩

omit [ByResults] in
/-- Data values of one normal form have one constructor and fields of one normal form. -/
theorem canonD_adt {s : Id} {tps : List Ty} {a b : Value} (ha : TCV O P (.ADTType s tps) a)
    (hb : TCV O P (.ADTType s tps) b) (h : canonD a = canonD b) : ∃ c xs ys Fs, a = .ADTV c tps xs ∧ b = .ADTV c tps ys ∧
      ctorTys (pCs P) (pSs P) s tps c = some Fs ∧ TCVL O P (erase_all Fs) xs ∧ TCVL O P (erase_all Fs) ys ∧
      canonDs xs = canonDs ys := by
  obtain ⟨c, xs, Fs, rfl, hF, tx⟩ := tcv_adt ha
  obtain ⟨d, ys, Fs', rfl, hF', ty⟩ := tcv_adt hb
  simp only [canonD, Value.ADTV.injEq] at h
  obtain ⟨rfl, -, h⟩ := h
  cases hF.symm.trans hF'
  exact ⟨_, _, _, _, rfl, rfl, hF, tx, ty, h⟩

omit [ByResults] in
/-- Data values with the same results have fields with the same results. -/
theorem sameRes_adt_inv {s : Id} {tps : List Ty} {a b : Value} (_ : sortEq (pSs P) s = false)
    (h : SameRes O P (.ADTType s tps) a b) : ∃ c xs ys Fs, a = .ADTV c tps xs ∧ b = .ADTV c tps ys ∧
      ctorTys (pCs P) (pSs P) s tps c = some Fs ∧ RelTs (SameRes O P) (erase_all Fs) xs ys := by
  have ⟨ha, hb⟩ := h.tcv
  cases h.out with
  | fo hT hk h =>
    obtain ⟨c, xs, ys, Fs, rfl, rfl, hF, tx, ty, h⟩ := canonD_adt ha hb h
    exact ⟨c, xs, ys, Fs, rfl, rfl, hF, relTs_canonD (foTys_all.1 (ctorTys_foTys hF hT)) (FoKeys.ctorTys hF hk) tx ty h⟩
  | adt _ hF hl => exact ⟨_, _, _, _, rfl, rfl, hF, hl⟩

/-- Data values that are the same as functions have fields that are. -/
theorem perS_adt_inv {s : Id} {tps : List Ty} {a b : Value} (_ : sortEq (pSs P) s = false)
    (h : PerS O P (.ADTType s tps) a b) : ∃ c xs ys Fs, a = .ADTV c tps xs ∧ b = .ADTV c tps ys ∧
      ctorTys (pCs P) (pSs P) s tps c = some Fs ∧ RelTs (PerS O P) (erase_all Fs) xs ys := by
  by_cases hf : foI P (.ADTType s tps)
  · have ⟨⟨ha, hb⟩, hc⟩ := perT_foI hf (fun _ h => by cases h) h
    obtain ⟨c, xs, ys, Fs, rfl, rfl, hF, tx, ty, hc⟩ := canonD_adt ha hb hc
    exact ⟨c, xs, ys, Fs, rfl, rfl, hF, perL_iff_relTs.1 (perL_of_foI (foTys_all.1 (ctorTys_foTys hF hf.1))
      (FoKeys.ctorTys hF hf.2) (perTy_fields (perT_perTy h) hf.1 hF) tx ty hc)⟩
  · obtain ⟨-, c, xs, ys, Fs, rfl, rfl, hF, h⟩ := (perT_adt hf).1 h
    exact ⟨c, xs, ys, Fs, rfl, rfl, hF, perL_iff_relTs.1 h⟩

/-- `perS_sameRes`, where it holds of the datatypes of `D`. -/
theorem perS_selfRes [KeepsAdmitted O P] (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') {D : Bool → Ty → Bool}
    (hRes : ∀ up T, D up T = true → ResultTy P T)
    (hD : ∀ T, perTy P T = true → erase T = T → (D true T = true → ∀ a b, SameRes O P T a b → PerS O P T a b) ∧
      (D false T = true → ∀ a b, PerS O P T a b → SameRes O P T a b)) :
    ∀ (T : Ty), perTy P T = true → erase T = T →
      (selfRes ByResults.looses (pCs P) (pSs P) D true T = true → ∀ a b, SameRes O P T a b → PerS O P T a b) ∧
      (selfRes ByResults.looses (pCs P) (pSs P) D false T = true → ∀ a b, PerS O P T a b → SameRes O P T a b)
  | .FunctionType Ts U, hp, hE => by
    have hE' := hE
    simp only [erase, Ty.FunctionType.injEq] at hE'
    have hp' := hp
    simp only [perTy, Bool.and_eq_true] at hp'
    have eT : ∀ T ∈ Ts, erase T = T := fun _ h => erase_mem_self hE'.1 h
    have ihT := fun T (hT : T ∈ Ts) => have := List.sizeOf_lt_of_mem hT
      perS_selfRes hO hTW hRes hD T (perTys_iff.1 hp'.1 T hT) (eT T hT)
    have ihU := perS_selfRes hO hTW hRes hD U hp'.2 hE'.2
    constructor
    · intro h f g hfg
      simp only [selfRes, Bool.and_eq_true, Bool.not_true, Bool.false_or, selfRess_iff] at h
      obtain ⟨hl, hTs, hU⟩ := h
      have hr := resultTy_selfRes hRes hU
      have ⟨hf, hg⟩ := hfg.tcv
      refine perT_fn_intro hp ⟨hE, hp, hf⟩ ⟨hE, hp, hg⟩ fun xs ys hxy => ?_
      have hx := perL_tcvl hxy
      have hy := perL_tcvl_right hxy
      have rel : ∀ {xs ys}, PerL (fnSpec O P) Ts xs ys → RelTs (SameRes O P) Ts xs ys := fun h =>
        relTs_imp (fun T hT => (ihT T hT).2 (hTs T hT)) (perL_iff_relTs.1 h)
      refine ⟨fun ht => absurd (hl.symm.trans ht.2) (by simp), fun n r hr' => ?_, fun m s hs => ?_⟩
      · obtain ⟨m, s, hs, h⟩ := sameRes_apply hO hTW hr hfg hx hy (rel hxy) hr'
        exact ⟨m, s, hs, ihU.1 hU _ _ h⟩
      · obtain ⟨n, r, hr', h⟩ := sameRes_apply hO hTW hr hfg.symm hy hx (rel (perL_symm hxy)) hs
        exact ⟨n, r, hr', ihU.1 hU _ _ h.symm⟩
    · intro h f g hfg
      simp only [selfRes, Bool.and_eq_true, Bool.not_false, Bool.true_or, true_and, selfRess_iff] at h
      obtain ⟨hTs, hU⟩ := h
      have hr := resultTy_selfRes hRes hU
      have ⟨⟨_, _, hf⟩, ⟨_, _, hg⟩, ha⟩ := perT_fn hfg
      have self : ∀ {xs}, TCVL O P Ts xs → PerL (fnSpec O P) Ts xs xs := by
        intro xs hx
        exact perL_iff_relTs.2 (relTs_imp (fun T hT => (ihT T hT).1 (hTs T hT))
          (relTs_of_tcv (fun T hT _ => sameRes_self hO hTW (resultTy_selfRes hRes (hTs T hT))) hx))
      refine .into ⟨.into (.fn trivial hr), hf, hg⟩ <| .fn (fun xs a hx ⟨n, h⟩ => ?_) (fun xs b hx ⟨n, h⟩ => ?_) fun xs a b hx ⟨n, h⟩ ⟨m, h'⟩ => ?_
      · obtain ⟨m, s, hs, -⟩ := (ha xs xs (self hx)).2.1 n a h
        exact ⟨s, m, hs⟩
      · obtain ⟨m, s, hs, -⟩ := (ha xs xs (self hx)).2.2 n b h
        exact ⟨s, m, hs⟩
      · obtain ⟨m', s, hs, hrs⟩ := (ha xs xs (self hx)).2.1 n a h
        cases (runs_of_sound (P := P) hO hTW).uniq h' hs
        exact ihU.2 hU _ _ hrs
  | .TupleType Ts, hp, hE => by
    simp only [erase, Ty.TupleType.injEq] at hE
    simp only [perTy] at hp
    have ihT := fun T (hT : T ∈ Ts) => have := List.sizeOf_lt_of_mem hT
      perS_selfRes hO hTW hRes hD T (perTys_iff.1 hp T hT) (erase_mem_self hE hT)
    constructor
    · intro h a b hab
      simp only [selfRes, selfRess_iff] at h
      obtain ⟨xs, ys, rfl, rfl, h'⟩ := sameRes_tuple_inv hab
      exact perT_tuple.2 ⟨xs, ys, rfl, rfl, perL_iff_relTs.2 (relTs_imp (fun T hT => (ihT T hT).1 (h T hT)) h')⟩
    · intro h a b hab
      simp only [selfRes, selfRess_iff] at h
      obtain ⟨xs, ys, rfl, rfl, h'⟩ := perT_tuple.1 hab
      exact sameRes_tuple (relTs_imp (fun T hT => (ihT T hT).2 (h T hT)) (perL_iff_relTs.1 h'))
  | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _ | .RealType, _, _
  | .StringType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _ | .RoundingModeType, _, _
  | .TypeParameter _, _, _ | .SetType _, _, _ | .BagType _, _, _
  | .MapType _ _, _, _ | .ADTType _ _, _, _ | .PropType, _, _ | .PiType _ _, _, _
  | .SigmaType _ _, _, _ | .RefinementType _ _ _, _, _ => by
    rename_i hp hE
    simp only [selfRes, Bool.or_eq_true, Bool.and_eq_true]
    refine ⟨fun h => h.elim (fun h a b hab => ?_) ((hD _ hp hE).1), fun h => h.elim (fun h a b hab => ?_) ((hD _ hp hE).2)⟩
    · have h := Bool.and_eq_true_iff.2 h
      exact perT_of_fo _ a b (perFo_fo h) (perFo_keysB h) hab.tcv.1 hab.tcv.2
        (tr_fo (trq_sameRes hab (tcv_tr hab.tcv.1)) (perFo_fo h))
    · have h := Bool.and_eq_true_iff.2 h
      exact sameRes_fo (perFo_fo h) (perFo_keys h) (perT_tcvB hab).1 (perT_tcvB hab).2
        ((perT_fo_iff h (fun _ h => by cases h)).1 hab).2
termination_by T => sizeOf T

/-- `perS_sameRes` at datatypes. -/
theorem perS_selfResData [KeepsAdmitted O P] (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') : ∀ (n : Nat) (T : Ty),
    perTy P T = true → erase T = T →
      (selfResData ByResults.looses (pCs P) (pSs P) n true T = true → ∀ a b, SameRes O P T a b → PerS O P T a b) ∧
      (selfResData ByResults.looses (pCs P) (pSs P) n false T = true → ∀ a b, PerS O P T a b → SameRes O P T a b)
  | 0, _, _, _ => by simp [selfResData]
  | n + 1, T, hp, _ => by
    have ih := perS_selfRes (P := P) hO hTW (D := selfResData ByResults.looses (pCs P) (pSs P) n) (fun _ _ => resultTy_selfResData n) (perS_selfResData hO hTW n)
    constructor
    · intro h a b hab
      obtain ⟨G, hT, hG, hF⟩ := selfResData_family h
      refine adt_pairs (G := G) (R := SameRes O P) (M := fun T a b => perTy P T = true → PerS O P T a b) hG
        (fun heq h => sameRes_adt_inv heq h) (fun {s tps c Fs xs ys} heq h hc hl hp => ?_)
        (fun {s tps c Fs F} hU hc hm hg a b hab hp => (ih F hp (erase_mem_self (erase_all_erase_all Fs) hm)).1
          (hF hU hc hm hg) a b hab) hT hab hp
      exact perT_adt_intro hp hc h.tcv.1 (perL_iff_relTs.2
        (relTs_imp (fun F hm _ _ h => h (perTy_field hp hc F hm)) hl))
    · intro h a b hab
      obtain ⟨G, hT, hG, hF⟩ := selfResData_family h
      refine adt_pairs (G := G) (R := PerS O P) (M := fun T a b => ResultTy P T → SameRes O P T a b) hG
        (fun heq h => perS_adt_inv heq h) (fun {s tps c Fs xs ys} heq h hc hl hr => ?_)
        (fun {s tps c Fs F} hU hc hm hg a b hab _ => (ih F (perT_perTy hab) (erase_mem_self (erase_all_erase_all Fs) hm)).2
          (hF hU hc hm hg) a b hab) hT hab (resultTy_selfResData _ h)
      exact .into ⟨hr, (perT_tcvB h).1, (perT_tcvB h).2⟩ (.adt heq hc
        (relTs_imp (fun F hm _ _ h => h (resultTy_field hr hc F hm)) hl))

/-- At the types of `selfResTy`, values with the same results are the same as functions, or the other way around. -/
theorem perS_sameRes [KeepsAdmitted O P] (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') (T : Ty)
    (hp : perTy P T = true) (hE : erase T = T) :
      (selfResTy ByResults.looses (pCs P) (pSs P) true T = true → ∀ a b, SameRes O P T a b → PerS O P T a b) ∧
      (selfResTy ByResults.looses (pCs P) (pSs P) false T = true → ∀ a b, PerS O P T a b → SameRes O P T a b) :=
  perS_selfRes (P := P) hO hTW (D := selfResData ByResults.looses (pCs P) (pSs P) 4) (fun _ _ => resultTy_selfResData 4) (perS_selfResData hO hTW 4) T hp hE

/-- **Function values that needn't terminate are the same as themselves as functions**, at the types of
`selfFn`: what they do with related arguments is what evaluation gives them. -/
theorem perS_selfFn [KeepsAdmitted O P] (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') {T : Ty} {f : Value}
    (hT : selfFn ByResults.looses (pCs P) (pSs P) T = true) (hp : perTy P T = true)
    (hE : erase T = T) (hf : TCV O P T f) : PerS O P T f f := by
  cases T <;> simp only [selfFn, Bool.false_eq_true] at hT
  exact (perS_sameRes hO hTW _ hp hE).1 hT _ _ (sameRes_self hO hTW (resultTy_self hT) hf)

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
    by_cases hf : foI P (erase A)
    · exact perT_self_foI hf hp ht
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
      have hV := (perTy_rk_map hp (perFo_false hf)).2.1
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
      refine perS_set hp ht fun y hy => kA_per hT hq hC hcl n y A ?_ hk' (hx y hy) (h y hy)
        (perTy_rk_set hp (perFo_false hf)).1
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
        (perTys_iff.2 fun F hm => (perTy_rk_adt hp (perFo_false hf) hF' F (hF ▸ hm)).1)
      have := List.sizeOf_lt_of_mem hy
      simp only [Value.ADTV.sizeOf_spec] at hsz
      omega
    | _ => simp only [erase] at hp hf; exact absurd (perFo_foI (by simpa only [perTy] using hp)) hf

end

end Inox.Joined
