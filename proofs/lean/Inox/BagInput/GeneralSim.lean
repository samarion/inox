/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.BagInput.GeneralRel
import Inox.Truth
import Inox.FMono
import Inox.FSound
import Inox.FLocal
import Inox.Bags
import Inox.Joined.Read

/-!
# Generalized Bag Encoding Simulation (`eval`, `DetC`, `feval`, `solution_encoded_general`)

This file completes Layer 4 of the generalized bag encoding soundness proof:
1. Checked program lookup helpers, type substitution/resolution lemmas (`substTyG_erase_resolve`),
   and `ValRel` inversion helpers.
2. `not_detC_false` key/bag/value decoding (`keyVal_of_not_detC_false`, `decode_bag_of_not_detC_false`,
   `decodeGenVal_of_not_detC_false`) and un-guarded `eval false` / `O.value_eq` simulation.
3. Stage A: `RelQFwd` / `Oracle.DetC.induct` simulation and `eval_with` simulation.
4. Stage B: Fuel-indexed `fevalA` / `ftruthA` simulation and `solution_encoded_general`.
-/

namespace Inox.BagInput.General

section GeneralSimulation

open Inox.Semantics
open Inox.Simplified
open Inox.Bags
open Inox.Truth
open Inox.FMono
open Inox.Local
open Inox.Joined
open Classical

/-! ### Part 1: Program Lookups, `substTyG` / `resolve` Preservation, and `ValRel` Helpers -/

lemma resolve_unbound_eq {O : Oracle} (hO : O.Sound) (etys : List TypeBinding) :
    ∀ T : Ty, (∀ a ∈ freeTpsTy T, lookup_type etys a = none) → O.resolve etys T = T := by
  intro T
  suffices h : ∀ (m : Nat) (U : Ty), sizeOf U < m →
      (∀ a ∈ freeTpsTy U, lookup_type etys a = none) → O.resolve etys U = U from
    h (sizeOf T + 1) T (Nat.lt_succ_self _)
  intro m
  induction m with
  | zero => intro U hsz; omega
  | succ m' ih =>
    have ihAll : ∀ (ts : List Ty), sizeOf ts < m' + 1 →
        (∀ a ∈ freeTpsTys ts, lookup_type etys a = none) → O.resolve_all etys ts = ts := by
      intro ts
      induction ts with
      | nil => intro _ _; rw [hO.resolve_all]
      | cons t rest iht =>
        intro hsz hf
        rw [hO.resolve_all]; dsimp only
        have ht := ih t (by simp [List.cons.sizeOf_spec] at hsz; omega)
          (fun a ha => hf a (by simp [freeTpsTys, ha]))
        have hr := iht (by simp [List.cons.sizeOf_spec] at hsz; omega)
          (fun a ha => hf a (by simp [freeTpsTys, ha]))
        rw [ht, hr]
    have ihParams : ∀ (ps : List Param), sizeOf ps < m' + 1 →
        (∀ a ∈ freeTpsParams ps, lookup_type etys a = none) → O.resolve_params etys ps = ps := by
      intro ps
      induction ps with
      | nil => intro _ _; rw [hO.resolve_params]
      | cons p rest ihp =>
        rcases p with ⟨x, t⟩
        intro hsz hf
        rw [hO.resolve_params]; dsimp only
        have ht := ih t (by simp [List.cons.sizeOf_spec, Param.Param.sizeOf_spec] at hsz; omega)
          (fun a ha => hf a (by simp [freeTpsParams, ha]))
        have hr := ihp (by simp [List.cons.sizeOf_spec] at hsz; omega)
          (fun a ha => hf a (by simp [freeTpsParams, ha]))
        rw [ht, hr]
    intro U hsz hf
    rw [hO.resolve]
    cases U with
    | TypeParameter a =>
      dsimp only
      simp only [freeTpsTy, List.mem_singleton] at hf
      rw [hf a rfl]
    | TupleType ts =>
      dsimp only
      rw [ihAll ts (by simp [Ty.TupleType.sizeOf_spec] at hsz; omega)
        (fun a ha => hf a (by simpa [freeTpsTy] using ha))]
    | SetType u =>
      dsimp only
      rw [ih u (by simp [Ty.SetType.sizeOf_spec] at hsz; omega)
        (fun a ha => hf a (by simpa [freeTpsTy] using ha))]
    | BagType u =>
      dsimp only
      rw [ih u (by simp [Ty.BagType.sizeOf_spec] at hsz; omega)
        (fun a ha => hf a (by simpa [freeTpsTy] using ha))]
    | MapType k v =>
      dsimp only
      rw [ih k (by simp [Ty.MapType.sizeOf_spec] at hsz; omega)
            (fun a ha => hf a (by simp [freeTpsTy, ha])),
          ih v (by simp [Ty.MapType.sizeOf_spec] at hsz; omega)
            (fun a ha => hf a (by simp [freeTpsTy, ha]))]
    | FunctionType ts u =>
      dsimp only
      rw [ihAll ts (by simp [Ty.FunctionType.sizeOf_spec] at hsz; omega)
            (fun a ha => hf a (by simp [freeTpsTy, ha])),
          ih u (by simp [Ty.FunctionType.sizeOf_spec] at hsz; omega)
            (fun a ha => hf a (by simp [freeTpsTy, ha]))]
    | ADTType s args =>
      dsimp only
      rw [ihAll args (by simp [Ty.ADTType.sizeOf_spec] at hsz; omega)
        (fun a ha => hf a (by simpa [freeTpsTy] using ha))]
    | RefinementType x u p =>
      dsimp only
      rw [ih u (by simp [Ty.RefinementType.sizeOf_spec] at hsz; omega)
        (fun a ha => hf a (by simpa [freeTpsTy] using ha))]
    | «PiType» ps u =>
      dsimp only
      rw [ihParams ps (by simp [Ty.PiType.sizeOf_spec] at hsz; omega)
            (fun a ha => hf a (by simp [freeTpsTy, ha])),
          ih u (by simp [Ty.PiType.sizeOf_spec] at hsz; omega)
            (fun a ha => hf a (by simp [freeTpsTy, ha]))]
    | «SigmaType» ps u =>
      dsimp only
      rw [ihParams ps (by simp [Ty.SigmaType.sizeOf_spec] at hsz; omega)
            (fun a ha => hf a (by simp [freeTpsTy, ha])),
          ih u (by simp [Ty.SigmaType.sizeOf_spec] at hsz; omega)
            (fun a ha => hf a (by simp [freeTpsTy, ha]))]
    | IntegerType | BooleanType | UnitType | CharType | RealType
    | StringType | BVType _ _ | FPType _ _ | RoundingModeType | PropType => rfl

lemma resolve_nil_eq {O : Oracle} (hO : O.Sound) (T : Ty) : O.resolve [] T = T :=
  resolve_unbound_eq hO [] T (fun _ _ => rfl)

lemma lookup_type_bind_types_mem {B : List Id} {tps : List Ty} {etys : List TypeBinding} {a : Id} :
    B.length = tps.length → a ∈ B →
    ∃ i : Nat, ∃ _hi : i < B.length, ∃ _hit : i < tps.length,
      lookup_type (bind_types B tps etys) a = some (.TypeBinding a tps[i] etys) ∧
      (B.zip (tps.map erase)).lookup a = some (erase tps[i]) := by
  intro hlen ha
  induction B generalizing tps with
  | nil => cases ha
  | cons b B' ih =>
    cases tps with
    | nil => simp at hlen
    | cons t tps' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.mem_cons] at ha
      by_cases hab : a = b
      · subst hab
        refine ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, ?_, ?_⟩
        · simp [bind_types, lookup_type]
        · simp [List.zip_cons_cons, List.lookup]
      · rcases ha with rfl | ha'
        · exact absurd rfl hab
        · obtain ⟨i, hi, hit, hl1, hl2⟩ := ih hlen ha'
          refine ⟨i + 1, Nat.succ_lt_succ hi, Nat.succ_lt_succ hit, ?_, ?_⟩
          · simp [bind_types, lookup_type, hab, hl1]
          · have hneq : (a == b) = false := beq_false_of_ne hab
            simp [List.zip_cons_cons, List.lookup, hneq, hl2]

lemma lookup_zip_resolved_eq {O : Oracle} (hO : O.Sound) :
    ∀ (B : List Id) (tps : List Ty) (etys : List TypeBinding) (a : Id),
      B.length = tps.length → a ∈ B →
      ∃ t, (B.zip (tps.map erase)).lookup a = some (erase t) ∧
        (B.zip (erase_all (O.resolve_all etys tps))).lookup a = some (erase (O.resolve etys t)) := by
  intro B tps etys a hlen ha
  induction B generalizing tps with
  | nil => cases ha
  | cons b B' ih =>
    cases tps with
    | nil => simp at hlen
    | cons t tps' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hres := hO.resolve_all etys (t :: tps'); dsimp only at hres
      rw [hres]
      simp only [erase_all, List.map_cons, List.zip_cons_cons, List.lookup]
      by_cases hab : a = b
      · subst hab
        exact ⟨t, by simp, by simp⟩
      · have hneq : (a == b) = false := beq_false_of_ne hab
        rcases List.mem_cons.1 ha with rfl | ha'
        · exact absurd rfl hab
        · obtain ⟨u, hu1, hu2⟩ := ih tps' hlen ha'
          refine ⟨u, ?_, ?_⟩
          · simpa [hneq] using hu1
          · simpa [hneq] using hu2

lemma lookup_type_bind_types_not_mem {B : List Id} {tps : List Ty} {etys : List TypeBinding} {a : Id} :
    a ∉ B → lookup_type (bind_types B tps etys) a = none ∧ (B.zip (tps.map erase)).lookup a = none := by
  intro hna
  induction B generalizing tps with
  | nil => simp [bind_types, lookup_type]
  | cons b B' ih =>
    have hab : a ≠ b := fun h => hna (h ▸ List.mem_cons_self)
    have hna' : a ∉ B' := fun h => hna (List.mem_cons_of_mem _ h)
    cases tps with
    | nil => simp [bind_types, lookup_type]
    | cons t tps' =>
      obtain ⟨h1, h2⟩ := @ih tps' hna'
      have hneq : (a == b) = false := beq_false_of_ne hab
      refine ⟨?_, ?_⟩
      · simp [bind_types, lookup_type, hab, h1]
      · simp [List.zip_cons_cons, List.lookup, hneq, h2]

lemma lookup_zip_not_mem {B : List Id} {tps : List Ty} {a : Id} :
    a ∉ B → (B.zip tps).lookup a = none := by
  intro hna
  induction B generalizing tps with
  | nil => simp
  | cons b B' ih =>
    have hab : a ≠ b := fun h => hna (h ▸ List.mem_cons_self)
    have hna' : a ∉ B' := fun h => hna (List.mem_cons_of_mem _ h)
    cases tps with
    | nil => simp
    | cons t tps' =>
      have hneq : (a == b) = false := beq_false_of_ne hab
      simp [List.zip_cons_cons, List.lookup, hneq, ih hna']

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

lemma substTyG_erase_idem (σ : List (Id × Ty)) (hσ : ∀ p ∈ σ, erase p.2 = p.2) :
    ∀ (m : Nat) (T : Ty), sizeOf T < m → erase T = T → erase (substTyG σ T) = substTyG σ T := by
  intro m
  induction m with
  | zero => intro T hsz; omega
  | succ m' ih =>
    have ihAll : ∀ ts : List Ty, sizeOf ts < m' + 1 →
        erase_all ts = ts → erase_all (substTysG σ ts) = substTysG σ ts := by
      intro ts
      induction ts with
      | nil => intro _ _; rfl
      | cons t rest iht =>
        intro hsz her
        simp only [erase_all] at her
        have htEq : erase t = t := by
          have := congrArg List.head? her; simpa using this
        have hrEq : erase_all rest = rest := by
          have := congrArg List.tail her; simpa using this
        simp only [substTysG, erase_all]
        rw [ih t (by simp [List.cons.sizeOf_spec] at hsz; omega) htEq,
            iht (by simp [List.cons.sizeOf_spec] at hsz; omega) hrEq]
    intro T hsz her
    cases T with
    | TypeParameter a =>
      simp only [substTyG]
      cases hl : σ.lookup a with
      | none => exact rfl
      | some U => exact hσ (a, U) (Inox.Input.mem_of_lookup hl)
    | TupleType ts =>
      simp only [erase] at her
      have hts : erase_all ts = ts := by injection her
      simp only [substTyG, erase, ihAll ts (by simp [Ty.TupleType.sizeOf_spec] at hsz; omega) hts]
    | SetType u =>
      simp only [erase] at her
      have hu : erase u = u := by injection her
      simp only [substTyG, erase, ih u (by simp [Ty.SetType.sizeOf_spec] at hsz; omega) hu]
    | BagType u =>
      simp only [erase] at her
      have hu : erase u = u := by injection her
      simp only [substTyG, erase, ih u (by simp [Ty.BagType.sizeOf_spec] at hsz; omega) hu]
    | MapType k v =>
      simp only [erase] at her
      have hk : erase k = k := by injection her
      have hv : erase v = v := by injection her
      simp only [substTyG, erase,
        ih k (by simp [Ty.MapType.sizeOf_spec] at hsz; omega) hk,
        ih v (by simp [Ty.MapType.sizeOf_spec] at hsz; omega) hv]
    | FunctionType ts u =>
      simp only [erase] at her
      have hts : erase_all ts = ts := by injection her
      have hu : erase u = u := by injection her
      simp only [substTyG, erase,
        ihAll ts (by simp [Ty.FunctionType.sizeOf_spec] at hsz; omega) hts,
        ih u (by simp [Ty.FunctionType.sizeOf_spec] at hsz; omega) hu]
    | ADTType s args =>
      simp only [erase] at her
      have hargs : erase_all args = args := by injection her
      simp only [substTyG, erase, ihAll args (by simp [Ty.ADTType.sizeOf_spec] at hsz; omega) hargs]
    | RefinementType _ b _ =>
      exact absurd her ((erase_not_ref_pi_sigma _ b (Nat.lt_succ_self _)).1 _ _ _)
    | «PiType» _ _ =>
      exact absurd her ((erase_not_ref_pi_sigma _ _ (Nat.lt_succ_self _)).2.1 _ _)
    | «SigmaType» _ _ =>
      exact absurd her ((erase_not_ref_pi_sigma _ _ (Nat.lt_succ_self _)).2.2 _ _)
    | IntegerType | BooleanType | UnitType | CharType | RealType
    | StringType | BVType _ _ | FPType _ _ | RoundingModeType | PropType => rfl

private lemma substTyG_erase_resolve_erased {O : Oracle} (hO : O.Sound)
    (B : List Id) (tps : List Ty) (etys : List TypeBinding) (hlen : B.length = tps.length) :
    ∀ (m : Nat) (U : Ty), sizeOf U < m → erase U = U →
      (∀ a ∈ freeTpsTy U, a ∈ B ∨ lookup_type etys a = none) →
      erase (O.resolve (bind_types B tps etys) U) =
        erase (O.resolve etys (substTyG (B.zip (tps.map erase)) U)) := by
  intro m
  induction m with
  | zero => intro U hsz; omega
  | succ m' ih =>
    have ihAll : ∀ ts : List Ty, sizeOf ts < m' + 1 →
        erase_all ts = ts →
        (∀ a ∈ freeTpsTys ts, a ∈ B ∨ lookup_type etys a = none) →
        erase_all (O.resolve_all (bind_types B tps etys) ts) =
          erase_all (O.resolve_all etys (substTysG (B.zip (tps.map erase)) ts)) := by
      intro ts
      induction ts with
      | nil =>
        intro _ _ _
        have h1 := hO.resolve_all (bind_types B tps etys) []
        have h2 := hO.resolve_all etys []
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
        have h1 := hO.resolve_all (bind_types B tps etys) (t :: rest)
        have h2 := hO.resolve_all etys (substTyG (B.zip (tps.map erase)) t :: substTysG (B.zip (tps.map erase)) rest)
        dsimp only at h1 h2
        simp only [substTysG, h1, h2, erase_all, ht, hr]
    intro U hsz hUer hfree
    cases U with
    | TypeParameter a =>
      simp only [freeTpsTy, List.mem_singleton] at hfree
      by_cases haB : a ∈ B
      · obtain ⟨i, _, _, hl1, hl2⟩ := lookup_type_bind_types_mem hlen haB
        have h1 := hO.resolve (bind_types B tps etys) (.TypeParameter a)
        dsimp only at h1
        rw [hl1] at h1
        rw [h1]
        simp only [substTyG, hl2]
        exact erase_resolve hO etys tps[i]
      · have hnone : lookup_type etys a = none := by
          rcases hfree a rfl with h | h
          · exact absurd h haB
          · exact h
        obtain ⟨hl1, hl2⟩ := lookup_type_bind_types_not_mem haB
        have h1 := hO.resolve (bind_types B tps etys) (.TypeParameter a)
        have h2 := hO.resolve etys (.TypeParameter a)
        dsimp only at h1 h2
        rw [hl1] at h1
        rw [hnone] at h2
        simp only [substTyG, hl2, Option.getD_none, h1, h2]
    | TupleType ts =>
      simp only [erase] at hUer
      have hts : erase_all ts = ts := by injection hUer
      have h1 := hO.resolve (bind_types B tps etys) (.TupleType ts)
      have h2 := hO.resolve etys (.TupleType (substTysG (B.zip (tps.map erase)) ts))
      dsimp only at h1 h2
      simp only [substTyG, h1, h2, erase]
      congr 1
      exact ihAll ts (by simp [Ty.TupleType.sizeOf_spec] at hsz; omega) hts
        (fun a ha => hfree a (by simpa [freeTpsTy] using ha))
    | SetType u =>
      simp only [erase] at hUer
      have hu : erase u = u := by injection hUer
      have h1 := hO.resolve (bind_types B tps etys) (.SetType u)
      have h2 := hO.resolve etys (.SetType (substTyG (B.zip (tps.map erase)) u))
      dsimp only at h1 h2
      simp only [substTyG, h1, h2, erase]
      congr 1
      exact ih u (by simp [Ty.SetType.sizeOf_spec] at hsz; omega) hu
        (fun a ha => hfree a (by simpa [freeTpsTy] using ha))
    | BagType u =>
      simp only [erase] at hUer
      have hu : erase u = u := by injection hUer
      have h1 := hO.resolve (bind_types B tps etys) (.BagType u)
      have h2 := hO.resolve etys (.BagType (substTyG (B.zip (tps.map erase)) u))
      dsimp only at h1 h2
      simp only [substTyG, h1, h2, erase]
      congr 1
      exact ih u (by simp [Ty.BagType.sizeOf_spec] at hsz; omega) hu
        (fun a ha => hfree a (by simpa [freeTpsTy] using ha))
    | MapType k v =>
      simp only [erase] at hUer
      have hk : erase k = k := by injection hUer
      have hv : erase v = v := by injection hUer
      have h1 := hO.resolve (bind_types B tps etys) (.MapType k v)
      have h2 := hO.resolve etys (.MapType (substTyG (B.zip (tps.map erase)) k) (substTyG (B.zip (tps.map erase)) v))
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
      have h1 := hO.resolve (bind_types B tps etys) (.FunctionType ts u)
      have h2 := hO.resolve etys (.FunctionType (substTysG (B.zip (tps.map erase)) ts) (substTyG (B.zip (tps.map erase)) u))
      dsimp only at h1 h2
      simp only [substTyG, h1, h2, erase]
      congr 1
      · exact ihAll ts (by simp [Ty.FunctionType.sizeOf_spec] at hsz; omega) hts
          (fun a ha => hfree a (by simp [freeTpsTy, ha]))
      · exact ih u (by simp [Ty.FunctionType.sizeOf_spec] at hsz; omega) hu
          (fun a ha => hfree a (by simp [freeTpsTy, ha]))
    | ADTType s args =>
      simp only [erase] at hUer
      have hargs : erase_all args = args := by injection hUer
      have h1 := hO.resolve (bind_types B tps etys) (.ADTType s args)
      have h2 := hO.resolve etys (.ADTType s (substTysG (B.zip (tps.map erase)) args))
      dsimp only at h1 h2
      simp only [substTyG, h1, h2, erase]
      congr 1
      exact ihAll args (by simp [Ty.ADTType.sizeOf_spec] at hsz; omega) hargs
        (fun a ha => hfree a (by simpa [freeTpsTy] using ha))
    | RefinementType _ b _ =>
      exact absurd hUer ((erase_not_ref_pi_sigma _ b (Nat.lt_succ_self _)).1 _ _ _)
    | «PiType» _ _ =>
      exact absurd hUer ((erase_not_ref_pi_sigma _ _ (Nat.lt_succ_self _)).2.1 _ _)
    | «SigmaType» _ _ =>
      exact absurd hUer ((erase_not_ref_pi_sigma _ _ (Nat.lt_succ_self _)).2.2 _ _)
    | IntegerType | BooleanType | UnitType | CharType | RealType
    | StringType | BVType _ _ | FPType _ _ | RoundingModeType | PropType =>
      rw [hO.resolve, hO.resolve]
      dsimp only
      simp [substTyG]

lemma map_erase_of_erased : ∀ ts : List Ty, erase_all ts = ts → ts.map erase = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [erase_all, List.cons.injEq] at h
    simp only [List.map_cons, h.1, map_erase_of_erased ts h.2]

lemma substTyG_erase_resolve {O : Oracle} (hO : O.Sound)
    (B : List Id) (tps : List Ty) (etys : List TypeBinding) (hlen : B.length = tps.length)
    (T : Ty) (hfree : ∀ a ∈ freeTpsTy (erase T), a ∈ B ∨ lookup_type etys a = none) :
    erase (O.resolve (bind_types B tps etys) T) =
      erase (O.resolve etys (substTyG (B.zip (tps.map erase)) (erase T))) := by
  rw [erase_resolve hO]
  exact substTyG_erase_resolve_erased hO B tps etys hlen (sizeOf (erase T) + 1) (erase T)
    (Nat.lt_succ_self _) (erase_erase T) hfree

lemma substTysG_erase_resolve_all {O : Oracle} (hO : O.Sound)
    (B : List Id) (tps : List Ty) (etys : List TypeBinding) (hlen : B.length = tps.length) :
    ∀ ts : List Ty, (∀ a ∈ freeTpsTys (erase_all ts), a ∈ B ∨ lookup_type etys a = none) →
      erase_all (O.resolve_all (bind_types B tps etys) ts) =
        erase_all (O.resolve_all etys (substTysG (B.zip (tps.map erase)) (erase_all ts))) := by
  intro ts hfree
  induction ts with
  | nil =>
    have h1 := hO.resolve_all (bind_types B tps etys) []
    have h2 := hO.resolve_all etys []
    dsimp only at h1 h2
    simp [erase_all, substTysG, h1, h2]
  | cons t rest ih =>
    have h1 := hO.resolve_all (bind_types B tps etys) (t :: rest)
    have h2 := hO.resolve_all etys (substTyG (B.zip (tps.map erase)) (erase t) :: substTysG (B.zip (tps.map erase)) (erase_all rest))
    dsimp only at h1 h2
    simp only [erase_all, substTysG, h1, h2]
    congr 1
    · exact substTyG_erase_resolve hO B tps etys hlen t
        (fun a ha => hfree a (by simp [erase_all, freeTpsTys, ha]))
    · exact ih (fun a ha => hfree a (by simp [erase_all, freeTpsTys, ha]))

private lemma erase_substTyG_resolved_eq {O : Oracle} (hO : O.Sound)
    (B : List Id) (tps : List Ty) (etys : List TypeBinding) (hlen : B.length = tps.length) :
    ∀ (m : Nat) (U : Ty), sizeOf U < m → erase U = U →
      (∀ a ∈ freeTpsTy U, a ∈ B ∨ lookup_type etys a = none) →
      erase (substTyG (B.zip (erase_all (O.resolve_all etys tps))) U) =
        erase (O.resolve etys (substTyG (B.zip (tps.map erase)) U)) := by
  intro m
  induction m with
  | zero => intro U hsz; omega
  | succ m' ih =>
    have ihAll : ∀ ts : List Ty, sizeOf ts < m' + 1 → erase_all ts = ts →
        (∀ a ∈ freeTpsTys ts, a ∈ B ∨ lookup_type etys a = none) →
        erase_all (substTysG (B.zip (erase_all (O.resolve_all etys tps))) ts) =
          erase_all (O.resolve_all etys (substTysG (B.zip (tps.map erase)) ts)) := by
      intro ts
      induction ts with
      | nil =>
        intro _ _ _
        have h2 := hO.resolve_all etys []
        dsimp only at h2
        simp [substTysG, erase_all, h2]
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
        have h2 := hO.resolve_all etys (substTyG (B.zip (tps.map erase)) t :: substTysG (B.zip (tps.map erase)) rest)
        dsimp only at h2
        simp only [substTysG, erase_all, h2, ht, hr]
    intro U hsz hUer hfree
    cases U with
    | TypeParameter a =>
      simp only [freeTpsTy, List.mem_singleton] at hfree
      by_cases haB : a ∈ B
      · obtain ⟨t, ht1, ht2⟩ := lookup_zip_resolved_eq hO B tps etys a hlen haB
        simp only [substTyG, ht1, ht2, Option.getD_some]
        rw [erase_erase, erase_resolve hO]
      · have hnone : lookup_type etys a = none := by
          rcases hfree a rfl with h | h
          · exact absurd h haB
          · exact h
        have hl1 : (B.zip (erase_all (O.resolve_all etys tps))).lookup a = none :=
          lookup_zip_not_mem haB
        have hl2 : (B.zip (tps.map erase)).lookup a = none :=
          lookup_zip_not_mem haB
        have h2 := hO.resolve etys (.TypeParameter a)
        dsimp only at h2
        rw [hnone] at h2
        simp only [substTyG, hl1, hl2, Option.getD_none, h2]
    | TupleType ts =>
      simp only [erase] at hUer
      have hts : erase_all ts = ts := by injection hUer
      have h2 := hO.resolve etys (.TupleType (substTysG (B.zip (tps.map erase)) ts))
      dsimp only at h2
      simp only [substTyG, h2, erase]
      congr 1
      exact ihAll ts (by simp [Ty.TupleType.sizeOf_spec] at hsz; omega) hts
        (fun a ha => hfree a (by simpa [freeTpsTy] using ha))
    | SetType u =>
      simp only [erase] at hUer
      have hu : erase u = u := by injection hUer
      have h2 := hO.resolve etys (.SetType (substTyG (B.zip (tps.map erase)) u))
      dsimp only at h2
      simp only [substTyG, h2, erase]
      congr 1
      exact ih u (by simp [Ty.SetType.sizeOf_spec] at hsz; omega) hu
        (fun a ha => hfree a (by simpa [freeTpsTy] using ha))
    | BagType u =>
      simp only [erase] at hUer
      have hu : erase u = u := by injection hUer
      have h2 := hO.resolve etys (.BagType (substTyG (B.zip (tps.map erase)) u))
      dsimp only at h2
      simp only [substTyG, h2, erase]
      congr 1
      exact ih u (by simp [Ty.BagType.sizeOf_spec] at hsz; omega) hu
        (fun a ha => hfree a (by simpa [freeTpsTy] using ha))
    | MapType k v =>
      simp only [erase] at hUer
      have hk : erase k = k := by injection hUer
      have hv : erase v = v := by injection hUer
      have h2 := hO.resolve etys (.MapType (substTyG (B.zip (tps.map erase)) k) (substTyG (B.zip (tps.map erase)) v))
      dsimp only at h2
      simp only [substTyG, h2, erase]
      congr 1
      · exact ih k (by simp [Ty.MapType.sizeOf_spec] at hsz; omega) hk
          (fun a ha => hfree a (by simp [freeTpsTy, ha]))
      · exact ih v (by simp [Ty.MapType.sizeOf_spec] at hsz; omega) hv
          (fun a ha => hfree a (by simp [freeTpsTy, ha]))
    | FunctionType ts u =>
      simp only [erase] at hUer
      have hts : erase_all ts = ts := by injection hUer
      have hu : erase u = u := by injection hUer
      have h2 := hO.resolve etys (.FunctionType (substTysG (B.zip (tps.map erase)) ts) (substTyG (B.zip (tps.map erase)) u))
      dsimp only at h2
      simp only [substTyG, h2, erase]
      congr 1
      · exact ihAll ts (by simp [Ty.FunctionType.sizeOf_spec] at hsz; omega) hts
          (fun a ha => hfree a (by simp [freeTpsTy, ha]))
      · exact ih u (by simp [Ty.FunctionType.sizeOf_spec] at hsz; omega) hu
          (fun a ha => hfree a (by simp [freeTpsTy, ha]))
    | ADTType s args =>
      simp only [erase] at hUer
      have hargs : erase_all args = args := by injection hUer
      have h2 := hO.resolve etys (.ADTType s (substTysG (B.zip (tps.map erase)) args))
      dsimp only at h2
      simp only [substTyG, h2, erase]
      congr 1
      exact ihAll args (by simp [Ty.ADTType.sizeOf_spec] at hsz; omega) hargs
        (fun a ha => hfree a (by simpa [freeTpsTy] using ha))
    | RefinementType _ b _ =>
      exact absurd hUer ((erase_not_ref_pi_sigma _ b (Nat.lt_succ_self _)).1 _ _ _)
    | «PiType» _ _ =>
      exact absurd hUer ((erase_not_ref_pi_sigma _ _ (Nat.lt_succ_self _)).2.1 _ _)
    | «SigmaType» _ _ =>
      exact absurd hUer ((erase_not_ref_pi_sigma _ _ (Nat.lt_succ_self _)).2.2 _ _)
    | IntegerType | BooleanType | UnitType | CharType | RealType
    | StringType | BVType _ _ | FPType _ _ | RoundingModeType | PropType =>
      rw [hO.resolve]
      simp [substTyG]

lemma erase_resolve_bind_types_resolved {O : Oracle} (hO : O.Sound)
    (B : List Id) (tps : List Ty) (etys : List TypeBinding) (hlen : B.length = tps.length)
    (T : Ty) (hfree : ∀ a ∈ freeTpsTy (erase T), a ∈ B ∨ lookup_type etys a = none) :
    erase (O.resolve (bind_types B (erase_all (O.resolve_all etys tps)) []) T) =
      erase (O.resolve (bind_types B tps etys) T) := by
  have hlen2 : B.length = (erase_all (O.resolve_all etys tps)).length := by
    rw [hlen, erase_all_length, resolve_all_length hO]
  rw [substTyG_erase_resolve hO B tps etys hlen T hfree]
  rw [substTyG_erase_resolve hO B (erase_all (O.resolve_all etys tps)) [] hlen2 T
    (fun a ha => by
      rcases hfree a ha with h | _
      · exact Or.inl h
      · exact Or.inr rfl)]
  rw [map_erase_of_erased _ (erase_all_erase_all _)]
  rw [resolve_nil_eq hO]
  exact erase_substTyG_resolved_eq hO B tps etys hlen (sizeOf (erase T) + 1) (erase T)
    (Nat.lt_succ_self _) (erase_erase T) hfree

lemma freeTpsTy_erase_sub_all {T : Ty} {a : Id} :
    a ∈ freeTpsTy (erase T) → a ∈ freeTpsTy T :=
  erase_freeTpsTy T

lemma freeTpsBound_mem_or_unbound {tparamsOpt : Option (List Id)} {allBound : List Id}
    {etys : List TypeBinding} {T : Ty} (hb : freeTpsBound tparamsOpt allBound T = true)
    (htb : tparamsOpt = none → etys = [])
    (hun : ∀ a, a ∉ allBound → lookup_type etys a = none) :
    ∀ a ∈ freeTpsTy (erase T),
      (∃ B, tparamsOpt = some B ∧ a ∈ B) ∨ lookup_type etys a = none := by
  intro a ha
  have ha0 := erase_freeTpsTy T ha
  rcases tparamsOpt with _ | B
  · rw [htb rfl]
    exact Or.inr rfl
  · rcases freeTpsBound_all hb B rfl a ha0 with hB | hna
    · exact Or.inl ⟨B, rfl, hB⟩
    · exact Or.inr (hun a hna)

lemma lookup_ctor_R0_eq_Re {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re) {c s : Id} {fs0 : List Param}
    (hc0 : lookup_ctor R0.ctors c = .Ok (.Constructor c s fs0)) :
    c ≠ N.node ∧ c ≠ N.elem ∧ c ≠ N.leaf ∧ s ≠ N.bag ∧
    ∃ stps inv0 eq0 fs1,
      lookup_sort R0.sorts s = .Ok (.Sort s stps inv0 eq0) ∧
      lookup_sort Re.sorts s = .Ok (.Sort s stps inv0 eq0) ∧
      lookup_ctor Re.ctors c = .Ok (.Constructor c s fs1) := by
  obtain ⟨h1, h2, h3, stps, inv0, eq0, fs1, _, _, _, hs0, hc1, _⟩ :=
    lookup_ctor_R0_Re hG hc0
  obtain ⟨hsne, hs1⟩ := lookup_sort_R0_Re hG hs0
  exact ⟨h1, h2, h3, hsne, stps, inv0, eq0, fs1, hs0, hs1, hc1⟩

lemma hG_sort_eq_spec {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    {s : Id} {stps : List Id} {inv0 : Option Id} {fe : Id}
    (hs0 : lookup_sort R0.sorts s = .Ok (.Sort s stps inv0 (some fe))) :
    ∃ x y bEq fkFl ffFl,
      lookup_fun R0.funs fe = .Ok (.FunDef fe stps [x, y] bEq) ∧
      hG.sigs.lookup fe = some ([.ADTType s (stps.map .TypeParameter), .ADTType s (stps.map .TypeParameter)], .BooleanType) ∧
      hG.kf.lookup fe = some fkFl ∧ hG.ff.lookup fe = some ffFl ∧
      fkFl.length = stps.length ∧ ffFl.length = stps.length ∧
      (∀ skFl, hG.skf.lookup s = some skFl →
        ∀ i : Nat, (hi : i < stps.length) → (hk : i < skFl.length) → (hfk : i < fkFl.length) →
          fkFl[i] = true → skFl[i] = true) ∧
      (∀ sfFl, hG.sff.lookup s = some sfFl →
        ∀ i : Nat, (hi : i < stps.length) → (hsf : i < sfFl.length) → (hff : i < ffFl.length) →
          ffFl[i] = true → sfFl[i] = true) ∧
      fe ∈ hG.backwardSafeFuns ∧
      exprNoPropAssume bEq = true ∧
      (∀ f' ftps' ps' b0', FunDef.FunDef f' ftps' ps' b0' ∈ R0.funs →
        exprNoPropAssume b0' = true ∧
        ∃ ft1 ps1 b1', lookup_fun Re.funs f' = .Ok (.FunDef f' ft1 ps1 b1') ∧ exprNoPropAssume b1' = true) := by
  obtain ⟨_, hm⟩ := lookup_sort_eq_ok hs0
  obtain ⟨_, ⟨skFl, sfFl, hSk, hSf, hlen1, hlen2, _, heqSpec⟩, _⟩ := hG.hsorts s stps inv0 (some fe) hm
  obtain ⟨x, y, bEq, fkFl, ffFl, hF0, hSig, hKf, hFf, hfkL, hffL, hsubK, hsubF, hfeMem, hnoPA, hallF⟩ :=
    heqSpec fe rfl
  refine ⟨x, y, bEq, fkFl, ffFl, hF0, hSig, hKf, hFf, hfkL, hffL, ?_, ?_, hfeMem, hnoPA, hallF⟩
  · intro skFl' hSk' i hi hk hfk hb
    rw [hSk] at hSk'; cases hSk'
    have hmem : (fkFl[i], skFl[i]) ∈ fkFl.zip skFl := by
      have hz : (fkFl.zip skFl)[i]'(by simp [List.length_zip, hfk, hk]) = (fkFl[i], skFl[i]) := by
        simp [List.getElem_zip]
      rw [← hz]
      exact List.getElem_mem _
    rw [hb] at hmem
    exact hsubK true skFl[i] hmem rfl
  · intro sfFl' hSf' i hi hsf hff hb
    rw [hSf] at hSf'; cases hSf'
    have hmem : (ffFl[i], sfFl[i]) ∈ ffFl.zip sfFl := by
      have hz : (ffFl.zip sfFl)[i]'(by simp [List.length_zip, hff, hsf]) = (ffFl[i], sfFl[i]) := by
        simp [List.getElem_zip]
      rw [← hz]
      exact List.getElem_mem _
    rw [hb] at hmem
    exact hsubF true sfFl[i] hmem rfl

/-! ### Part 2B: `not_detC_false` Inversions, `keyVal_of_not_detC_false`, and Value Decoding -/

lemma detC_false_of_rhs {O : Oracle} (q : Question)
    (h : ∀ qa, Respecting Inox.QEquiv.SQ qa → O.rhsWith qa q = false) :
    O.DetC Inox.QEquiv.SQ q false :=
  Oracle.DetC.closed ⟨fun _ _ => False, fun _ _ h' => False.elim h',
    fun _ _ _ _ _ h' => False.elim h', fun qa hqa _ => h qa hqa⟩

lemma detC_false_of_sub_false {O : Oracle} {q r : Question}
    (hr : O.DetC Inox.QEquiv.SQ r false)
    (h : ∀ qa, Respecting Inox.QEquiv.SQ qa → qa r = false → O.rhsWith qa q = false) :
    O.DetC Inox.QEquiv.SQ q false :=
  Oracle.DetC.closed ⟨fun r' γ => r' = r ∧ γ = false,
    fun _ _ h' => h'.1 ▸ h'.2 ▸ hr,
    fun _ _ _ _ _ h1 h2 => by rw [h1.2, h2.2],
    fun qa hqa hag => h qa hqa (hag r false ⟨rfl, rfl⟩)⟩

lemma not_detC_false_of_refinement {O : Oracle} (_hO : O.Sound) {P : Program} {env : Env}
    {v : Value} {x : Id} {b : Ty} {p : Expr}
    (h : ¬ O.DetC Inox.QEquiv.SQ (.has_type P env v (.RefinementType x b p)) false) :
    ¬ O.DetC Inox.QEquiv.SQ (.has_type P env v b) false := by
  intro hbad
  apply h
  exact detC_false_of_sub_false hbad fun qa _ hqa => by
    dsimp only [Oracle.rhsWith]; simp [hqa]

lemma not_detC_false_typeParam {O : Oracle} (_hO : O.Sound) {P : Program} {etys : List TypeBinding}
    {bs : List Binding} {v : Value} {a : Id} {y : Id} {u : Ty} {uenv : List TypeBinding}
    (hl : lookup_type etys a = some (.TypeBinding y u uenv))
    (h : ¬ O.DetC Inox.QEquiv.SQ (.has_type P (.Env etys bs) v (.TypeParameter a)) false) :
    ¬ O.DetC Inox.QEquiv.SQ (.has_type P (.Env uenv []) v u) false := by
  intro hbad
  apply h
  exact detC_false_of_sub_false hbad fun qa _ hqa => by
    dsimp only [Oracle.rhsWith, env_types]
    simp [hl, hqa]

lemma not_detC_false_have_types_cons {O : Oracle} (_hO : O.Sound) {P : Program} {env : Env}
    {v : Value} {vs : List Value} {t : Ty} {ts : List Ty}
    (h : ¬ O.DetC Inox.QEquiv.SQ (.have_types P env (v :: vs) (t :: ts)) false) :
    ¬ O.DetC Inox.QEquiv.SQ (.has_type P env v t) false ∧
      ¬ O.DetC Inox.QEquiv.SQ (.have_types P env vs ts) false := by
  constructor
  · intro hbad
    apply h
    exact detC_false_of_sub_false hbad fun qa _ hqa => by
      dsimp only [Oracle.rhsWith]; simp [hqa]
  · intro hbad
    apply h
    exact detC_false_of_sub_false hbad fun qa _ hqa => by
      dsimp only [Oracle.rhsWith]; simp [hqa]

lemma not_detC_false_params_cons {O : Oracle} (_hO : O.Sound) {P : Program} {env : Env}
    {v : Value} {vs : List Value} {x : Id} {t : Ty} {ps : List Param}
    (h : ¬ O.DetC Inox.QEquiv.SQ (.params_have_types P env (v :: vs) (.Param x t :: ps)) false) :
    ¬ O.DetC Inox.QEquiv.SQ (.has_type P env v t) false ∧
      ¬ O.DetC Inox.QEquiv.SQ (.params_have_types P (env_bind env x v) vs ps) false := by
  constructor
  · intro hbad
    apply h
    exact detC_false_of_sub_false hbad fun qa _ hqa => by
      dsimp only [Oracle.rhsWith]; simp [hqa]
  · intro hbad
    apply h
    exact detC_false_of_sub_false hbad fun qa _ hqa => by
      dsimp only [Oracle.rhsWith]; simp [hqa]

lemma not_detC_false_all_have_type_cons {O : Oracle} (_hO : O.Sound) {P : Program} {env : Env}
    {v : Value} {vs : List Value} {t : Ty}
    (h : ¬ O.DetC Inox.QEquiv.SQ (.all_have_type P env (v :: vs) t) false) :
    ¬ O.DetC Inox.QEquiv.SQ (.has_type P env v t) false ∧
      ¬ O.DetC Inox.QEquiv.SQ (.all_have_type P env vs t) false := by
  constructor
  · intro hbad
    apply h
    exact detC_false_of_sub_false hbad fun qa _ hqa => by
      dsimp only [Oracle.rhsWith]; simp [hqa]
  · intro hbad
    apply h
    exact detC_false_of_sub_false hbad fun qa _ hqa => by
      dsimp only [Oracle.rhsWith]; simp [hqa]

lemma not_detC_false_all_have_type_mem {O : Oracle} (hO : O.Sound) {P : Program} {env : Env}
    {vs : List Value} {t : Ty}
    (h : ¬ O.DetC Inox.QEquiv.SQ (.all_have_type P env vs t) false) :
    ∀ v ∈ vs, ¬ O.DetC Inox.QEquiv.SQ (.has_type P env v t) false := by
  induction vs with
  | nil => intro v hv; cases hv
  | cons w ws ih =>
    have hc := not_detC_false_all_have_type_cons hO h
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hmem
    · exact hc.1
    · exact ih hc.2 v hmem

lemma not_detC_false_map_has_type_cons {O : Oracle} (_hO : O.Sound) {P : Program} {env : Env}
    {k v : Value} {es : List MapEntry} {kt vt : Ty}
    (h : ¬ O.DetC Inox.QEquiv.SQ (.map_has_type P env (.MapEntry k v :: es) kt vt) false) :
    ¬ O.DetC Inox.QEquiv.SQ (.has_type P env k kt) false ∧
      ¬ O.DetC Inox.QEquiv.SQ (.has_type P env v vt) false ∧
      ¬ O.DetC Inox.QEquiv.SQ (.map_has_type P env es kt vt) false := by
  refine ⟨?_, ?_, ?_⟩
  · intro hbad; apply h
    exact detC_false_of_sub_false hbad fun qa _ hqa => by
      dsimp only [Oracle.rhsWith]; simp [hqa]
  · intro hbad; apply h
    exact detC_false_of_sub_false hbad fun qa _ hqa => by
      dsimp only [Oracle.rhsWith]; simp [hqa]
  · intro hbad; apply h
    exact detC_false_of_sub_false hbad fun qa _ hqa => by
      dsimp only [Oracle.rhsWith]; simp [hqa]

lemma not_detC_false_sigma_has_type_cons {O : Oracle} (_hO : O.Sound) {P : Program} {env : Env}
    {v : Value} {vs : List Value} {x : Id} {t : Ty} {ps : List Param} {to_ : Ty}
    (h : ¬ O.DetC Inox.QEquiv.SQ (.sigma_has_type P env (v :: vs) (.Param x t :: ps) to_) false) :
    ¬ O.DetC Inox.QEquiv.SQ (.has_type P env v t) false ∧
      ¬ O.DetC Inox.QEquiv.SQ (.sigma_has_type P (env_bind env x v) vs ps to_) false := by
  constructor
  · intro hbad; apply h
    exact detC_false_of_sub_false hbad fun qa _ hqa => by
      dsimp only [Oracle.rhsWith]; simp [hqa]
  · intro hbad; apply h
    exact detC_false_of_sub_false hbad fun qa _ hqa => by
      dsimp only [Oracle.rhsWith]; simp [hqa]

lemma noBagKeyTy_mem_of_noBagKeyTys {isKeySort : Id → Option (List Id)} :
    ∀ {ts : List Ty}, noBagKeyTys isKeySort ts = true → ∀ t ∈ ts, noBagKeyTy isKeySort t = true
  | [], _, _, h => by cases h
  | t :: ts, hnt, u, hu => by
    simp only [noBagKeyTys, Bool.and_eq_true] at hnt
    rcases List.mem_cons.1 hu with rfl | hmem
    · exact hnt.1
    · exact noBagKeyTy_mem_of_noBagKeyTys hnt.2 u hmem

lemma boundTps_freeTps_local : ∀ (stps : List Id) (T : Ty),
    boundTps stps T = true → ∀ a ∈ freeTpsTy T, a ∈ stps := by
  intro stps T hb a ha
  suffices h : ∀ (m : Nat) (U : Ty), sizeOf U < m → boundTps stps U = true →
      ∀ x ∈ freeTpsTy U, x ∈ stps from
    h (sizeOf T + 1) T (Nat.lt_succ_self _) hb a ha
  intro m
  induction m with
  | zero => intro U hsz; omega
  | succ m' ih =>
    have ihList : ∀ (ts : List Ty), sizeOf ts < m' + 1 → boundTpsList stps ts = true →
        ∀ x ∈ freeTpsTys ts, x ∈ stps := by
      intro ts
      induction ts with
      | nil => intro _ _ x hx; cases hx
      | cons t rest iht =>
        intro hsz hbt x hx
        simp only [boundTpsList, Bool.and_eq_true] at hbt
        simp only [freeTpsTys, List.mem_append] at hx
        rcases hx with hx1 | hx2
        · exact ih t (by simp [List.cons.sizeOf_spec] at hsz; omega) hbt.1 x hx1
        · exact iht (by simp [List.cons.sizeOf_spec] at hsz; omega) hbt.2 x hx2
    intro U hsz hbt x hx
    cases U with
    | TypeParameter b =>
      simp only [boundTps, List.contains_eq_mem, decide_eq_true_eq] at hbt
      simp only [freeTpsTy, List.mem_singleton] at hx
      exact hx ▸ hbt
    | TupleType ts =>
      simp only [boundTps] at hbt; simp only [freeTpsTy] at hx
      exact ihList ts (by simp [Ty.TupleType.sizeOf_spec] at hsz; omega) hbt x hx
    | SetType t =>
      simp only [boundTps] at hbt; simp only [freeTpsTy] at hx
      exact ih t (by simp [Ty.SetType.sizeOf_spec] at hsz; omega) hbt x hx
    | BagType t =>
      simp only [boundTps] at hbt; simp only [freeTpsTy] at hx
      exact ih t (by simp [Ty.BagType.sizeOf_spec] at hsz; omega) hbt x hx
    | MapType k v =>
      simp only [boundTps, Bool.and_eq_true] at hbt
      simp only [freeTpsTy, List.mem_append] at hx
      rcases hx with hx1 | hx2
      · exact ih k (by simp [Ty.MapType.sizeOf_spec] at hsz; omega) hbt.1 x hx1
      · exact ih v (by simp [Ty.MapType.sizeOf_spec] at hsz; omega) hbt.2 x hx2
    | FunctionType ts u =>
      simp only [boundTps, Bool.and_eq_true] at hbt
      simp only [freeTpsTy, List.mem_append] at hx
      rcases hx with hx1 | hx2
      · exact ihList ts (by simp [Ty.FunctionType.sizeOf_spec] at hsz; omega) hbt.1 x hx1
      · exact ih u (by simp [Ty.FunctionType.sizeOf_spec] at hsz; omega) hbt.2 x hx2
    | ADTType _ ts =>
      simp only [boundTps] at hbt; simp only [freeTpsTy] at hx
      exact ihList ts (by simp [Ty.ADTType.sizeOf_spec] at hsz; omega) hbt x hx
    | RefinementType _ t _ =>
      simp only [boundTps] at hbt; simp only [freeTpsTy] at hx
      exact ih t (by simp [Ty.RefinementType.sizeOf_spec] at hsz; omega) hbt x hx
    | «PiType» _ _ | «SigmaType» _ _ => simp [boundTps] at hbt
    | IntegerType | BooleanType | UnitType | CharType | RealType | StringType
    | BVType _ _ | FPType _ _ | RoundingModeType | PropType =>
      simp [freeTpsTy] at hx

lemma keyVal_of_not_detC_false_gen {O : Oracle} (hO : O.Sound) {P : Program}
    {cs1 : List Constructor} {ss1 : List ADTSort} {bagSort : Id} {sorts : List (Id × List Id)}
    (hK : keySortsCheck (ctorsOf P) cs1 (sortsOf P) ss1 bagSort sorts = true) :
    ∀ (m k tsz : Nat) (v : Value) (T : Ty) (env : Env),
      sizeOf v < m → sizeOf (env_types env) < k → sizeOf T < tsz →
      noBagKeyTy (lookupSortKey sorts) (erase (O.resolve (env_types env) T)) = true →
      ¬ O.DetC Inox.QEquiv.SQ (.has_type P env v T) false →
      KeyVal (ctorsOf P) (sortsOf P) (erase (O.resolve (env_types env) T)) v := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ihm =>
    intro k
    induction k using Nat.strongRecOn with
    | _ k ihk =>
      intro tsz
      induction tsz using Nat.strongRecOn with
      | _ tsz ihtsz =>
        intro v T env hmv hk htsz hNT hnd
        cases T with
        | RefinementType x b p =>
          have h1 : O.resolve (env_types env) (.RefinementType x b p) =
              .RefinementType x (O.resolve (env_types env) b) p := by
            rw [hO.resolve]
          rw [h1] at hNT ⊢
          simp only [erase] at hNT ⊢
          exact ihtsz (sizeOf b + 1) (by simp [Ty.RefinementType.sizeOf_spec] at htsz; omega)
            v b env hmv hk (Nat.lt_succ_self _) hNT (not_detC_false_of_refinement hO hnd)
        | TypeParameter a =>
          cases env with
          | Env etys bs =>
            cases hl : lookup_type etys a with
            | none =>
              rw [hO.resolve] at hNT ⊢; dsimp only [env_types] at hNT ⊢
              rw [hl] at hNT ⊢; dsimp only at hNT ⊢
              simp only [erase] at hNT ⊢
              cases v with
              | IntV i => exact .tparam a i
              | _ =>
                exfalso; apply hnd
                exact detC_false_of_rhs _ fun qa _ => by
                  dsimp only [Oracle.rhsWith, env_types]; simp [hl]
            | some b =>
              rcases b with ⟨y, u, uenv⟩
              rw [hO.resolve] at hNT ⊢; dsimp only [env_types] at hNT ⊢
              rw [hl] at hNT ⊢; dsimp only at hNT ⊢
              have hsz := Inox.Encoded.lookup_type_size hl
              simp only [env_types] at hk
              exact ihk (sizeOf uenv + 1) (by omega) (sizeOf u + 1) v u (.Env uenv [])
                hmv (Nat.lt_succ_self _) (Nat.lt_succ_self _) hNT
                (not_detC_false_typeParam hO hl hnd)
        | IntegerType =>
          rw [hO.resolve] at hNT ⊢; simp only [erase] at hNT ⊢
          cases v with
          | IntV i => exact .int i
          | _ =>
            exfalso; apply hnd
            exact detC_false_of_rhs _ fun qa _ => by
              dsimp only [Oracle.rhsWith]; simp [Inox.Semantics.prim_has_type]
        | BooleanType =>
          rw [hO.resolve] at hNT ⊢; simp only [erase] at hNT ⊢
          cases v with
          | BoolV b => exact .bool b
          | _ =>
            exfalso; apply hnd
            exact detC_false_of_rhs _ fun qa _ => by
              dsimp only [Oracle.rhsWith]; simp [Inox.Semantics.prim_has_type]
        | UnitType =>
          rw [hO.resolve] at hNT ⊢; simp only [erase] at hNT ⊢
          cases v with
          | UnitV => exact .unit
          | _ =>
            exfalso; apply hnd
            exact detC_false_of_rhs _ fun qa _ => by
              dsimp only [Oracle.rhsWith]; simp [Inox.Semantics.prim_has_type]
        | CharType =>
          rw [hO.resolve] at hNT ⊢; simp only [erase] at hNT ⊢
          cases v with
          | CharV c =>
            by_cases hc : 0 ≤ c ∧ c < 65536
            · exact .char hc
            · exfalso; apply hnd
              exact detC_false_of_rhs _ fun qa _ => by
                dsimp only [Oracle.rhsWith]
                simp [Inox.Semantics.prim_has_type]; omega
          | _ =>
            exfalso; apply hnd
            exact detC_false_of_rhs _ fun qa _ => by
              dsimp only [Oracle.rhsWith]; simp [Inox.Semantics.prim_has_type]
        | RealType =>
          rw [hO.resolve] at hNT ⊢; simp only [erase] at hNT ⊢
          cases v with
          | RealV n d =>
            by_cases hr : 0 < d ∧ Inox.Semantics.gcd (Inox.Semantics.abs n) d = 1
            · exact .real hr.1 hr.2
            · exfalso; apply hnd
              exact detC_false_of_rhs _ fun qa _ => by
                dsimp only [Oracle.rhsWith]
                simp [Inox.Semantics.prim_has_type]; tauto
          | _ =>
            exfalso; apply hnd
            exact detC_false_of_rhs _ fun qa _ => by
              dsimp only [Oracle.rhsWith]; simp [Inox.Semantics.prim_has_type]
        | StringType =>
          rw [hO.resolve] at hNT ⊢; simp only [erase] at hNT ⊢
          cases v with
          | StringV cs =>
            by_cases hs : valid_chars cs = true
            · exact .str hs
            · exfalso; apply hnd
              exact detC_false_of_rhs _ fun qa _ => by
                dsimp only [Oracle.rhsWith]
                simp [Inox.Semantics.prim_has_type, hs]
          | _ =>
            exfalso; apply hnd
            exact detC_false_of_rhs _ fun qa _ => by
              dsimp only [Oracle.rhsWith]; simp [Inox.Semantics.prim_has_type]
        | BVType s w =>
          rw [hO.resolve] at hNT ⊢; simp only [erase] at hNT ⊢
          simp only [noBagKeyTy, decide_eq_true_eq] at hNT
          cases v with
          | BVV s2 w2 x =>
            by_cases hbv : s = s2 ∧ w = w2 ∧ 0 ≤ x ∧ x < pow2 w
            · rcases hbv with ⟨rfl, rfl, hx⟩
              exact .bv hNT hx
            · exfalso; apply hnd
              exact detC_false_of_rhs _ fun qa _ => by
                dsimp only [Oracle.rhsWith]
                simp only [Inox.Semantics.prim_has_type, Bool.and_eq_false_iff, decide_eq_false_iff_not]
                tauto
          | _ =>
            exfalso; apply hnd
            exact detC_false_of_rhs _ fun qa _ => by
              dsimp only [Oracle.rhsWith]; simp [Inox.Semantics.prim_has_type]
        | FPType fe fs =>
          rw [hO.resolve] at hNT ⊢; simp only [erase] at hNT ⊢
          simp only [noBagKeyTy, decide_eq_true_eq] at hNT
          cases v with
          | FPV e2 s2 x =>
            by_cases hfp : (fe = e2 ∧ fs = s2) ∧ (0 ≤ x ∧ x < pow2 (fe + fs)) ∧ x = fp_canonical fe fs x
            · rcases hfp with ⟨⟨rfl, rfl⟩, ⟨h1, h2⟩, h3⟩
              exact .fp hNT ⟨h1, h2, h3⟩
            · exfalso; apply hnd
              exact detC_false_of_rhs _ fun qa _ => by
                dsimp only [Oracle.rhsWith]
                simp only [Inox.Semantics.prim_has_type, Bool.and_eq_false_iff, decide_eq_false_iff_not]
                tauto
          | _ =>
            exfalso; apply hnd
            exact detC_false_of_rhs _ fun qa _ => by
              dsimp only [Oracle.rhsWith]; simp [Inox.Semantics.prim_has_type]
        | RoundingModeType =>
          rw [hO.resolve] at hNT ⊢; simp only [erase] at hNT ⊢
          cases v with
          | RoundingModeV rm => exact .rm rm
          | _ =>
            exfalso; apply hnd
            exact detC_false_of_rhs _ fun qa _ => by
              dsimp only [Oracle.rhsWith]; simp [Inox.Semantics.prim_has_type]
        | TupleType ts =>
          cases v with
          | TupleV vs =>
            rw [hO.resolve] at hNT ⊢; dsimp only at hNT ⊢
            simp only [erase, noBagKeyTy] at hNT ⊢
            have hNT_ts : noBagKeyTys (lookupSortKey sorts) (erase_all (O.resolve_all (env_types env) ts)) = true := hNT
            have hsz : ∀ w ∈ vs, sizeOf w + 1 < m := fun w hw => by
              have := List.sizeOf_lt_of_mem hw
              simp only [Value.TupleV.sizeOf_spec] at hmv; omega
            refine .tuple ?_
            have hhave : ¬ O.DetC Inox.QEquiv.SQ (.have_types P env vs ts) false := by
              intro hbad; apply hnd
              exact detC_false_of_sub_false hbad fun qa _ hqa => by
                dsimp only [Oracle.rhsWith]; simp [hqa]
            clear hnd hNT
            suffices hgen : ∀ (Us : List Ty) (ws : List Value),
                noBagKeyTys (lookupSortKey sorts) (erase_all (O.resolve_all (env_types env) Us)) = true →
                (∀ w ∈ ws, sizeOf w + 1 < m) →
                ¬ O.DetC Inox.QEquiv.SQ (.have_types P env ws Us) false →
                KeyVals (ctorsOf P) (sortsOf P) (erase_all (O.resolve_all (env_types env) Us)) ws from
              hgen ts vs hNT_ts hsz hhave
            intro Us
            induction Us with
            | nil =>
              intro ws _ _ hht
              cases ws with
              | nil =>
                have hres := hO.resolve_all (env_types env) []
                dsimp only at hres; rw [hres]; exact .nil
              | cons _ _ =>
                exfalso; apply hht
                exact detC_false_of_rhs _ fun qa _ => by dsimp only [Oracle.rhsWith]; try rfl
            | cons U rest ihU =>
              intro ws hNU hwsz hht
              cases ws with
              | nil =>
                exfalso; apply hht
                exact detC_false_of_rhs _ fun qa _ => by dsimp only [Oracle.rhsWith]; try rfl
              | cons w w_rest =>
                have hcons := not_detC_false_have_types_cons hO hht
                have hres := hO.resolve_all (env_types env) (U :: rest); dsimp only at hres
                rw [hres] at hNU ⊢
                simp only [erase_all, noBagKeyTys, Bool.and_eq_true] at hNU ⊢
                exact .cons
                  (ihm (sizeOf w + 1) (hwsz w List.mem_cons_self)
                    (sizeOf (env_types env) + 1) (sizeOf U + 1) w U env
                    (Nat.lt_succ_self _) (Nat.lt_succ_self _) (Nat.lt_succ_self _) hNU.1 hcons.1)
                  (ihU w_rest hNU.2 (fun x hx => hwsz x (List.mem_cons_of_mem _ hx)) hcons.2)
          | _ =>
            exfalso; apply hnd
            exact detC_false_of_rhs _ fun qa _ => by dsimp only [Oracle.rhsWith]; try rfl
        | ADTType s args =>
          cases v with
          | ADTV c vtps vs =>
            rw [hO.resolve] at hNT ⊢; dsimp only at hNT ⊢
            simp only [erase, noBagKeyTy] at hNT ⊢
            cases hs_lkp : lookupSortKey sorts s with
            | none => simp [hs_lkp] at hNT
            | some tps =>
              simp only [hs_lkp, Bool.and_eq_true, beq_iff_eq] at hNT
              obtain ⟨hlen_tps, hNT_args⟩ := hNT
              have hlen_args : tps.length = args.length := by
                rw [← hlen_tps, erase_all_length, resolve_all_length hO]
              obtain ⟨_, _, ⟨hs0_lkp, _⟩, hc_all, _⟩ := keySortsCheck_lookup hK hs_lkp
              rcases P with ⟨fns, cs, ss, is, eqp, ftp⟩
              simp only [ctorsOf, sortsOf] at hs0_lkp hc_all ⊢
              cases hc_lkp : lookup_ctor cs c with
              | Stuck | OutOfFuel =>
                exfalso; apply hnd
                exact detC_false_of_rhs _ fun qa _ => by
                  dsimp only [Oracle.rhsWith, Oracle.answer]; simp [hc_lkp]
              | Ok ctor =>
                rcases ctor with ⟨c1, s2, fields⟩
                by_cases hs2 : s = s2
                · subst hs2
                  obtain ⟨hmem_c, _, _, hc1_eq⟩ := Inox.Simplified.lookup_ctor_mem hc_lkp
                  cases hc1_eq
                  by_cases hvtps : vtps = erase_all (O.resolve_all (env_types env) args)
                  · rw [hvtps]
                    obtain ⟨_, _, hfields_spec⟩ := hc_all c s fields hmem_c rfl
                    have hparams : ¬ O.DetC Inox.QEquiv.SQ
                        (.params_have_types ⟨fns, cs, ss, is, eqp, ftp⟩
                          (.Env (bind_types tps args (env_types env)) []) vs fields) false := by
                      intro hbad; apply hnd
                      exact detC_false_of_sub_false hbad fun qa _ hqa => by
                        dsimp only [Oracle.rhsWith, Oracle.answer]
                        simp [hc_lkp, hs0_lkp, hqa]
                    have hsz : ∀ w ∈ vs, sizeOf w + 1 < m := fun w hw => by
                      have := List.sizeOf_lt_of_mem hw
                      simp only [Value.ADTV.sizeOf_spec] at hmv; omega
                    let args' := erase_all (O.resolve_all (env_types env) args)
                    have hargs'_nb : ∀ p ∈ tps.zip args', noBagKeyTy (lookupSortKey sorts) p.2 = true :=
                      fun p hp => noBagKeyTy_mem_of_noBagKeyTys hNT_args p.2 (List.of_mem_zip hp).2
                    have hargs'_er : ∀ p ∈ tps.zip args', erase p.2 = p.2 :=
                      fun p hp => noBagKeyTy_erase_self (lookupSortKey sorts) p.2 (hargs'_nb p hp)
                    have her_args' : erase_all args' = args' := erase_all_erase_all _
                    refine .adt hc_lkp hs0_lkp hlen_tps.symm ?_ her_args'
                    suffices hps : ∀ (ps : List Param) (ws : List Value) (envP : Env),
                        env_types envP = bind_types tps args (env_types env) →
                        (∀ f F, Param.Param f F ∈ ps →
                          noBagKeyTy (lookupSortKey sorts) F = true ∧ boundTps tps F = true) →
                        (∀ w ∈ ws, sizeOf w + 1 < m) →
                        ¬ O.DetC Inox.QEquiv.SQ
                          (.params_have_types ⟨fns, cs, ss, is, eqp, ftp⟩ envP ws ps) false →
                        KeyVals cs ss (ps.map fun | .Param _ F => substTyG (tps.zip args') F) ws from
                      hps fields vs (.Env (bind_types tps args (env_types env)) []) rfl
                        (fun f F hf => ⟨(hfields_spec f F hf).1, (hfields_spec f F hf).2.1⟩)
                        hsz hparams
                    intro ps
                    induction ps with
                    | nil =>
                      intro ws envP _ _ _ hpt
                      cases ws with
                      | nil => exact .nil
                      | cons _ _ =>
                        exfalso; apply hpt
                        exact detC_false_of_rhs _ fun qa _ => by dsimp only [Oracle.rhsWith]; try rfl
                    | cons p rest ihp =>
                      intro ws envP henvP hps_spec hwsz hpt
                      rcases p with ⟨fid, F⟩
                      cases ws with
                      | nil =>
                        exfalso; apply hpt
                        exact detC_false_of_rhs _ fun qa _ => by dsimp only [Oracle.rhsWith]; try rfl
                      | cons w w_rest =>
                        have hcons := not_detC_false_params_cons hO hpt
                        obtain ⟨hnbF, hbdF⟩ := hps_spec fid F List.mem_cons_self
                        have hsub_nb : noBagKeyTy (lookupSortKey sorts) (substTyG (tps.zip args') F) = true :=
                          noBagKeyTy_substTyG (lookupSortKey sorts) (tps.zip args') hargs'_nb F hnbF
                        have herF : erase F = F := noBagKeyTy_erase_self (lookupSortKey sorts) F hnbF
                        have hfreeF : ∀ a ∈ freeTpsTy (erase F),
                            a ∈ tps ∨ lookup_type (env_types env) a = none := by
                          rw [herF]
                          exact fun a ha => Or.inl (boundTps_freeTps_local tps F hbdF a ha)
                        have heq_ty : erase (O.resolve (env_types envP) F) =
                            substTyG (tps.zip args') F := by
                          rw [henvP]
                          rw [← erase_resolve_bind_types_resolved hO tps args (env_types env) hlen_args F hfreeF]
                          rw [substTyG_erase_resolve hO tps args' [] hlen_tps.symm F
                            (fun a _ => Or.inr rfl)]
                          rw [map_erase_of_erased args' her_args', resolve_nil_eq hO, herF,
                            substTyG_erase_idem (tps.zip args') hargs'_er _ F (Nat.lt_succ_self _) herF]
                        have hkv_w : KeyVal cs ss (substTyG (tps.zip args') F) w := by
                          rw [← heq_ty]
                          exact ihm (sizeOf w + 1) (hwsz w List.mem_cons_self)
                            (sizeOf (env_types envP) + 1) (sizeOf F + 1)
                            w F envP (Nat.lt_succ_self _) (Nat.lt_succ_self _) (Nat.lt_succ_self _)
                            (by rw [heq_ty]; exact hsub_nb) hcons.1
                        exact .cons hkv_w (ihp w_rest (env_bind envP fid w)
                          (by cases envP; exact henvP)
                          (fun f' F' hf' => hps_spec f' F' (List.mem_cons_of_mem _ hf'))
                          (fun x hx => hwsz x (List.mem_cons_of_mem _ hx)) hcons.2)
                  · exfalso; apply hnd
                    exact detC_false_of_rhs _ fun qa _ => by
                      dsimp only [Oracle.rhsWith, Oracle.answer]
                      simp [hc_lkp, hs0_lkp, hvtps]
                · exfalso; apply hnd
                  exact detC_false_of_rhs _ fun qa _ => by
                    dsimp only [Oracle.rhsWith, Oracle.answer]
                    simp [hc_lkp, hs0_lkp, hs2]
          | _ =>
            exfalso; apply hnd
            exact detC_false_of_rhs _ fun qa _ => by dsimp only [Oracle.rhsWith]; try rfl
        | «SigmaType» ps to_ =>
          cases v with
          | TupleV vs =>
            rw [hO.resolve] at hNT ⊢; dsimp only at hNT ⊢
            simp only [erase, noBagKeyTy] at hNT ⊢
            have hsigma : ¬ O.DetC Inox.QEquiv.SQ (.sigma_has_type P env vs ps to_) false := by
              intro hbad; apply hnd
              exact detC_false_of_sub_false hbad fun qa _ hqa => by
                dsimp only [Oracle.rhsWith]; simp [hqa]
            have hsz : ∀ w ∈ vs, sizeOf w + 1 < m := fun w hw => by
              have := List.sizeOf_lt_of_mem hw
              simp only [Value.TupleV.sizeOf_spec] at hmv; omega
            have hNT' : noBagKeyTys (lookupSortKey sorts)
                (append_types (erase_params (O.resolve_params (env_types env) ps))
                  [erase (O.resolve (env_types env) to_)]) = true := hNT
            refine .tuple ?_
            clear hnd hNT
            suffices hgen : ∀ (qs : List Param) (ws : List Value) (envS : Env),
                env_types envS = env_types env →
                noBagKeyTys (lookupSortKey sorts)
                  (append_types (erase_params (O.resolve_params (env_types env) qs))
                    [erase (O.resolve (env_types env) to_)]) = true →
                (∀ w ∈ ws, sizeOf w + 1 < m) →
                ¬ O.DetC Inox.QEquiv.SQ (.sigma_has_type P envS ws qs to_) false →
                KeyVals (ctorsOf P) (sortsOf P)
                  (append_types (erase_params (O.resolve_params (env_types env) qs))
                    [erase (O.resolve (env_types env) to_)]) ws from
              hgen ps vs env rfl hNT' hsz hsigma
            intro qs
            induction qs with
            | nil =>
              intro ws envS henvS hNQ hwsz hsg
              have hrp := hO.resolve_params (env_types env) []
              dsimp only at hrp
              rw [hrp] at hNQ ⊢
              simp only [erase_params, append_types, noBagKeyTys, Bool.and_eq_true] at hNQ ⊢
              cases ws with
              | nil =>
                exfalso; apply hsg
                exact detC_false_of_rhs _ fun qa _ => by dsimp only [Oracle.rhsWith]; try rfl
              | cons w ws' =>
                cases ws' with
                | nil =>
                  have hw : ¬ O.DetC Inox.QEquiv.SQ (.has_type P envS w to_) false := by
                    intro hbad; apply hsg
                    exact detC_false_of_sub_false hbad fun qa _ hqa => by
                      dsimp only [Oracle.rhsWith]; simp [hqa]
                  refine .cons ?_ .nil
                  rw [← henvS]
                  exact ihm (sizeOf w + 1) (hwsz w List.mem_cons_self)
                    (sizeOf (env_types envS) + 1) (sizeOf to_ + 1)
                    w to_ envS (Nat.lt_succ_self _) (Nat.lt_succ_self _) (Nat.lt_succ_self _)
                    (by rw [henvS]; exact hNQ.1) hw
                | cons _ _ =>
                  exfalso; apply hsg
                  exact detC_false_of_rhs _ fun qa _ => by dsimp only [Oracle.rhsWith]; try rfl
            | cons q rest ihq =>
              intro ws envS henvS hNQ hwsz hsg
              rcases q with ⟨qx, qt⟩
              have hrp := hO.resolve_params (env_types env) (.Param qx qt :: rest)
              dsimp only at hrp
              rw [hrp] at hNQ ⊢
              simp only [erase_params, append_types, noBagKeyTys, Bool.and_eq_true] at hNQ ⊢
              cases ws with
              | nil =>
                exfalso; apply hsg
                exact detC_false_of_rhs _ fun qa _ => by dsimp only [Oracle.rhsWith]; try rfl
              | cons w ws' =>
                have hcons := not_detC_false_sigma_has_type_cons hO hsg
                have hw : KeyVal (ctorsOf P) (sortsOf P) (erase (O.resolve (env_types env) qt)) w := by
                  rw [← henvS]
                  exact ihm (sizeOf w + 1) (hwsz w List.mem_cons_self)
                    (sizeOf (env_types envS) + 1) (sizeOf qt + 1)
                    w qt envS (Nat.lt_succ_self _) (Nat.lt_succ_self _) (Nat.lt_succ_self _)
                    (by rw [henvS]; exact hNQ.1) hcons.1
                exact .cons hw (ihq ws' (env_bind envS qx w)
                  (by cases envS; exact henvS) hNQ.2
                  (fun x hx => hwsz x (List.mem_cons_of_mem _ hx)) hcons.2)
          | _ =>
            exfalso; apply hnd
            exact detC_false_of_rhs _ fun qa _ => by dsimp only [Oracle.rhsWith]; try rfl
        | _ =>
          rw [hO.resolve] at hNT
          dsimp only at hNT
          simp [erase, noBagKeyTy] at hNT

lemma inv_elem_nonneg_of_not_detC_false {O : Oracle} (_hO : O.Sound) {P : Program} {N : BagNames}
    {inv bi eq : Id} (hN : Names.Distinct N) (hB : HasBags N P) (hS : HasSort N inv bi eq P)
    (tps : List Ty) (etys : List TypeBinding) (tv : List Ty) (k : Value) (n : Int)
    (hnd : ¬ O.DetC Inox.QEquiv.SQ (.invariant_holds P inv tps etys (.ADTV N.elem tv [k, .IntV n])) false) :
    0 ≤ n := by
  by_contra hn
  apply hnd
  refine detC_false_of_rhs _ fun qa _ => ?_
  dsimp only [Oracle.rhsWith]
  rw [decide_eq_false_iff_not]
  rintro ⟨fuel, r, hr⟩
  rw [Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨hcall, hhold⟩ := hr
  have hfalse : r = .BoolV false := by
    cases P with
    | Program fs cs ss is eqs ftp =>
    obtain ⟨hinv, -, -⟩ := hS
    obtain ⟨-, -, helem⟩ := hB
    by_cases h0 : fuel ≤ 0
    · rw [call_with.eq_def] at hcall
      rw [dite_eq_left_of_eq_true (eq_true h0)] at hcall
      cases hcall
    · rw [call_with.eq_def] at hcall
      rw [dite_eq_right_of_eq_false (eq_false h0)] at hcall
      dsimp only at hcall
      simp only [hinv, bind_all, invBody] at hcall
      have hlt : n < 0 := Int.not_le.1 hn
      simp only [eval_with, eval_or_with, eval_bool_with, lookup_var, env_vars, ↓reduceDIte,
        helem, select_field, hN.key_value, arith_le, arith_lt, decide_true, Bool.not_true,
        decide_eq_true hlt, Bool.false_eq_true] at hcall
      cases hcall; rfl
  subst hfalse
  simp [value_holds_with] at hhold

lemma canon_mono_local {E : Value → Value → Bool} {K1 K2 : Value → Prop}
    (hmono : ∀ v, K1 v → K2 v) : ∀ {xs : List BagEntry}, Canon E K1 xs → Canon E K2 xs
  | [], _ => trivial
  | .BagEntry x _ :: _, ⟨hx, hn, hfresh, hrest⟩ =>
    ⟨hmono x hx, hn, hfresh, canon_mono_local hmono hrest⟩

lemma decode_bag_of_not_detC_false {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    {τ0 : Ty} (hNT : noBagKeyTy (lookupSortKey hG.keySorts) τ0 = true) :
    ∀ (m : Nat) (t1 : Value) (u1 : Ty) (env1 : Env),
      sizeOf t1 < m →
      erase (O.resolve (env_types env1) u1) = τ0 →
      ¬ O.DetC Inox.QEquiv.SQ (.has_type Re.program env1 t1 (.ADTType N.bag [u1])) false →
      ∃ ys,
        Canon valEq (KeyVal R0.ctors R0.sorts τ0) ys ∧
        Enc O Re.program N (KeyVal Re.ctors Re.sorts τ0) valEq ys t1 ∧
        ValRel O hG τ0.BagType (.BagV τ0 ys) t1 := by
  have hDist := bags_dist hG
  have hBags := bags_hasBags hG
  have hSort := bags_hasSort hG
  have hKeyEq : KeyEq O Re.program (KeyVal Re.ctors Re.sorts τ0) valEq :=
    keyVal_keyEq hO Re.program τ0
  have hKRe : keySortsCheck Re.ctors R0.ctors Re.sorts R0.sorts N.bag hG.keySorts = true :=
    keySortsCheck_symm hG.nodup_c1 hG.hkey
  have hs_bag : lookup_sort Re.sorts N.bag = .Ok (.Sort N.bag [N.T] (some inv) (some eq)) :=
    hSort.2.1
  have hleaf : lookup_ctor Re.ctors N.leaf = .Ok (.Constructor N.leaf N.bag []) :=
    hSort.2.2
  have helem : lookup_ctor Re.ctors N.elem =
      .Ok (.Constructor N.elem N.bag [.Param N.key (.TypeParameter N.T), .Param N.value .IntegerType]) :=
    hBags.2.2
  have hnode : lookup_ctor Re.ctors N.node =
      .Ok (.Constructor N.node N.bag
        [.Param N.op .IntegerType,
         .Param N.left (.ADTType N.bag [.TypeParameter N.T]),
         .Param N.right (.ADTType N.bag [.TypeParameter N.T])]) :=
    hBags.2.1
  have herτ : erase τ0 = τ0 := noBagKeyTy_erase_self (lookupSortKey hG.keySorts) τ0 hNT
  intro m
  induction m with
  | zero => intro t1 _ _ hsz; omega
  | succ m' ih =>
    intro t1 u1 env1 hsz hu1 hnd
    cases t1 with
    | ADTV c vtps vs =>
      have hctor_cases : c = N.node ∨ c = N.elem ∨ c = N.leaf := by
        cases hc_lkp : lookup_ctor Re.ctors c with
        | Stuck | OutOfFuel =>
          exfalso; apply hnd
          exact detC_false_of_rhs _ fun qa _ => by
            dsimp only [Oracle.rhsWith, Oracle.answer, InputRead.program]; simp [hc_lkp]
        | Ok ctor =>
          rcases ctor with ⟨c1, s2, fields⟩
          by_cases hs2 : N.bag = s2
          · subst hs2
            obtain ⟨hmem_c, _, _, hc1_eq⟩ := Inox.Simplified.lookup_ctor_mem hc_lkp
            cases hc1_eq
            rcases hG.hc1_sub c N.bag fields hmem_c with h | h | h | ⟨s0, fs0, hc0⟩
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
            · obtain ⟨_, _, _, hsne, _, _, _, _, _, _, hc1'⟩ := lookup_ctor_R0_eq_Re hG hc0
              rw [hc_lkp] at hc1'
              injection hc1' with hcEq
              injection hcEq with _ hsEq _
              exact absurd hsEq.symm hsne
          · exfalso; apply hnd
            exact detC_false_of_rhs _ fun qa _ => by
              dsimp only [Oracle.rhsWith, Oracle.answer, InputRead.program]; simp [hc_lkp, hs_bag, hs2]
      rcases hctor_cases with rfl | rfl | rfl
      · -- N.node
        have hparams : ¬ O.DetC Inox.QEquiv.SQ
            (.params_have_types Re.program (.Env (bind_types [N.T] [u1] (env_types env1)) []) vs
              [.Param N.op .IntegerType,
               .Param N.left (.ADTType N.bag [.TypeParameter N.T]),
               .Param N.right (.ADTType N.bag [.TypeParameter N.T])]) false := by
          intro hbad; apply hnd
          exact detC_false_of_sub_false hbad fun qa _ hqa => by
            dsimp only [Oracle.rhsWith, Oracle.answer]
            rw [show Re.program.2 = Re.ctors from rfl, show Re.program.3 = Re.sorts from rfl, hnode, hs_bag]
            simp [hqa]
        rcases vs with _ | ⟨vop, _ | ⟨l, _ | ⟨r, _ | vs_extra⟩⟩⟩
        · exfalso; apply hparams
          exact detC_false_of_rhs _ fun qa _ => by dsimp only [Oracle.rhsWith]; try rfl
        · exfalso
          have h1 := (not_detC_false_params_cons hO hparams).2
          exact h1 (detC_false_of_rhs _ fun qa _ => by dsimp only [Oracle.rhsWith]; try rfl)
        · exfalso
          have h1 := (not_detC_false_params_cons hO (not_detC_false_params_cons hO hparams).2).2
          exact h1 (detC_false_of_rhs _ fun qa _ => by dsimp only [Oracle.rhsWith]; try rfl)
        · have hop_nd := (not_detC_false_params_cons hO hparams).1
          have hl_nd := (not_detC_false_params_cons hO (not_detC_false_params_cons hO hparams).2).1
          have hr_nd := (not_detC_false_params_cons hO
            (not_detC_false_params_cons hO (not_detC_false_params_cons hO hparams).2).2).1
          have hop_eq : ∃ op : Int, vop = .IntV op := by
            cases vop with
            | IntV op => exact ⟨op, rfl⟩
            | _ =>
              exfalso; apply hop_nd
              exact detC_false_of_rhs _ fun qa _ => by
                dsimp only [Oracle.rhsWith]; simp [Inox.Semantics.prim_has_type]
          rcases hop_eq with ⟨op, rfl⟩
          have hu_sub : erase (O.resolve (env_types (.Env (bind_types [N.T] [u1] (env_types env1)) []))
              (.TypeParameter N.T)) = τ0 := by
            rw [hO.resolve]; dsimp only [env_types]
            simpa [bind_types, lookup_type, env_types] using hu1
          have hl_nd' : ¬ O.DetC Inox.QEquiv.SQ
              (.has_type Re.program
                (env_bind (.Env (bind_types [N.T] [u1] (env_types env1)) []) N.op (.IntV op))
                l (.ADTType N.bag [.TypeParameter N.T])) false := hl_nd
          have hsz_l : sizeOf l < m' := by
            simp only [Value.ADTV.sizeOf_spec, List.cons.sizeOf_spec] at hsz; omega
          have hsz_r : sizeOf r < m' := by
            simp only [Value.ADTV.sizeOf_spec, List.cons.sizeOf_spec] at hsz; omega
          obtain ⟨ys_l, _, hEnc_l, hVR_l⟩ := ih l (.TypeParameter N.T)
            (env_bind (.Env (bind_types [N.T] [u1] (env_types env1)) []) N.op (.IntV op))
            hsz_l hu_sub hl_nd'
          obtain ⟨ys_r, _, hEnc_r, hVR_r⟩ := ih r (.TypeParameter N.T)
            (env_bind (env_bind (.Env (bind_types [N.T] [u1] (env_types env1)) []) N.op (.IntV op)) N.left l)
            hsz_r hu_sub hr_nd
          have hCan_l : Canon valEq (KeyVal Re.ctors Re.sorts τ0) ys_l := by
            rw [ValRel.eq_def] at hVR_l
            exact canon_mono_local (fun _ h => (keyVal_R0_iff_Re hG hNT).1 h) hVR_l.2.2.1
          have hCan_r : Canon valEq (KeyVal Re.ctors Re.sorts τ0) ys_r := by
            rw [ValRel.eq_def] at hVR_r
            exact canon_mono_local (fun _ h => (keyVal_R0_iff_Re hG hNT).1 h) hVR_r.2.2.1
          rcases hEnc_l with ⟨⟨dl, ksl, hSh_l⟩, ⟨dl', hMl⟩⟩
          rcases hEnc_r with ⟨⟨dr, ksr, hSh_r⟩, ⟨dr', hMr⟩⟩
          let ys : List BagEntry := if op = 0 then addAll valEq ys_l ys_r
            else if op = 1 then merge valEq .DifferenceOp [] ys_l ys_r
            else merge valEq .IntersectionOp [] ys_l ys_r
          have hCanRe : Canon valEq (KeyVal Re.ctors Re.sorts τ0) ys := by
            dsimp only [ys]
            split_ifs
            · exact canon_addAll hKeyEq hCan_l hCan_r
            · exact canon_merge hKeyEq .DifferenceOp ys_r trivial hCan_l
            · exact canon_merge hKeyEq .IntersectionOp ys_r trivial hCan_l
          have hCanR0 : Canon valEq (KeyVal R0.ctors R0.sorts τ0) ys :=
            canon_mono_local (fun _ h => (keyVal_R0_iff_Re hG hNT).2 h) hCanRe
          have hEncNode : Enc O Re.program N (KeyVal Re.ctors Re.sorts τ0) valEq ys
              (.ADTV N.node vtps [.IntV op, l, r]) := by
            refine ⟨⟨max dl dr + 1, ksl ++ ksr, Shape.node vtps op l r dl dr ksl ksr hSh_l hSh_r⟩,
              ⟨max dl' dr' + 1, fun w hw => ?_⟩⟩
            have hMultNode := Mult.node (O := O) (P := Re.program) (N := N) vtps op l r w dl' dr'
              (mult valEq ys_l w) (mult valEq ys_r w) (hMl w hw) (hMr w hw)
            have hml_nn : 0 ≤ mult valEq ys_l w := mult_nonneg hCan_l w
            have hmr_nn : 0 ≤ mult valEq ys_r w := mult_nonneg hCan_r w
            have heq_mult : Inox.Bags.combine op (mult valEq ys_l w) (mult valEq ys_r w) = mult valEq ys w := by
              dsimp only [ys, Inox.Bags.combine]
              by_cases h0 : op = 0
              · simp [h0, mult_addAll hKeyEq hCan_l hCan_r hw]
              · by_cases h1 : op = 1
                · have h10 : ¬ (1 : Int) = 0 := by omega
                  simp only [h1, h10, ↓reduceIte]
                  rw [@mult_merge _ _ _ _ hKeyEq .DifferenceOp _ hCan_r ys_l [] trivial hCan_l w hw]
                  simp only [bag_combine, mult]
                  split_ifs <;> omega
                · simp only [h0, h1, ↓reduceIte]
                  rw [@mult_merge _ _ _ _ hKeyEq .IntersectionOp _ hCan_r ys_l [] trivial hCan_l w hw]
                  simp only [bag_combine, mult, Inox.Semantics.min]
                  split_ifs <;> omega
            rw [heq_mult] at hMultNode
            exact hMultNode
          refine ⟨ys, hCanR0, hEncNode, ?_⟩
          rw [ValRel.eq_def]
          exact ⟨hNT, herτ, hCanR0, ys, hCanRe, hEncNode, fun _ _ => rfl⟩
        · exfalso
          have h1 := (not_detC_false_params_cons hO (not_detC_false_params_cons hO
            (not_detC_false_params_cons hO hparams).2).2).2
          exact h1 (detC_false_of_rhs _ fun qa _ => by dsimp only [Oracle.rhsWith]; try rfl)
      · -- N.elem
        have hparams : ¬ O.DetC Inox.QEquiv.SQ
            (.params_have_types Re.program (.Env (bind_types [N.T] [u1] (env_types env1)) []) vs
              [.Param N.key (.TypeParameter N.T), .Param N.value .IntegerType]) false := by
          intro hbad; apply hnd
          exact detC_false_of_sub_false hbad fun qa _ hqa => by
            dsimp only [Oracle.rhsWith, Oracle.answer]
            rw [show Re.program.2 = Re.ctors from rfl, show Re.program.3 = Re.sorts from rfl, helem, hs_bag]
            simp [hqa]
        have hinv_nd : ¬ O.DetC Inox.QEquiv.SQ
            (.invariant_holds Re.program inv [u1] (env_types env1) (.ADTV N.elem vtps vs)) false := by
          intro hbad; apply hnd
          exact detC_false_of_sub_false hbad fun qa _ hqa => by
            dsimp only [Oracle.rhsWith, Oracle.answer]
            rw [show Re.program.2 = Re.ctors from rfl, show Re.program.3 = Re.sorts from rfl, helem, hs_bag]
            simp [hqa]
        rcases vs with _ | ⟨k, _ | ⟨vn, _ | vs_extra⟩⟩
        · exfalso; apply hparams
          exact detC_false_of_rhs _ fun qa _ => by dsimp only [Oracle.rhsWith]; try rfl
        · exfalso
          exact (not_detC_false_params_cons hO hparams).2
            (detC_false_of_rhs _ fun qa _ => by dsimp only [Oracle.rhsWith]; try rfl)
        · have hk_nd := (not_detC_false_params_cons hO hparams).1
          have hvn_nd := (not_detC_false_params_cons hO (not_detC_false_params_cons hO hparams).2).1
          have hvn_eq : ∃ n : Int, vn = .IntV n := by
            cases vn with
            | IntV n => exact ⟨n, rfl⟩
            | _ =>
              exfalso; apply hvn_nd
              exact detC_false_of_rhs _ fun qa _ => by
                dsimp only [Oracle.rhsWith]; simp [Inox.Semantics.prim_has_type]
          rcases hvn_eq with ⟨n, rfl⟩
          have hn0 : 0 ≤ n := inv_elem_nonneg_of_not_detC_false hO hDist hBags hSort
            [u1] (env_types env1) vtps k n hinv_nd
          have hk_nd' : ¬ O.DetC Inox.QEquiv.SQ (.has_type Re.program (.Env (env_types env1) []) k u1) false := by
            have hlook : lookup_type (bind_types [N.T] [u1] (env_types env1)) N.T =
                some (.TypeBinding N.T u1 (env_types env1)) := by simp [bind_types, lookup_type]
            exact not_detC_false_typeParam hO hlook hk_nd
          have hkRe : KeyVal Re.ctors Re.sorts τ0 k := by
            have hKRe' : keySortsCheck (ctorsOf Re.program) R0.ctors (sortsOf Re.program) R0.sorts N.bag hG.keySorts = true := by
              dsimp only [ctorsOf, sortsOf, InputRead.program]; exact hKRe
            have hk_raw := keyVal_of_not_detC_false_gen hO hKRe'
              (sizeOf k + 1) (sizeOf (env_types env1) + 1) (sizeOf u1 + 1)
              k u1 (.Env (env_types env1) []) (Nat.lt_succ_self _) (Nat.lt_succ_self _) (Nat.lt_succ_self _)
              (by change noBagKeyTy (lookupSortKey hG.keySorts) (erase (O.resolve (env_types env1) u1)) = true; rw [hu1]; exact hNT)
              hk_nd'
            have hk_raw' : KeyVal Re.ctors Re.sorts (erase (O.resolve (env_types env1) u1)) k := hk_raw
            rw [hu1] at hk_raw'
            exact hk_raw'
          let ys : List BagEntry := if 0 < n then [.BagEntry k n] else []
          have hCanRe : Canon valEq (KeyVal Re.ctors Re.sorts τ0) ys := by
            dsimp only [ys]
            split_ifs with hn_pos
            · exact ⟨hkRe, hn_pos, rfl, trivial⟩
            · exact trivial
          have hCanR0 : Canon valEq (KeyVal R0.ctors R0.sorts τ0) ys :=
            canon_mono_local (fun _ h => (keyVal_R0_iff_Re hG hNT).2 h) hCanRe
          have hEncElem : Enc O Re.program N (KeyVal Re.ctors Re.sorts τ0) valEq ys
              (.ADTV N.elem vtps [k, .IntV n]) := by
            refine ⟨⟨0, [k], Shape.elem vtps k n hkRe⟩, ⟨0, fun w hw => ?_⟩⟩
            have hm_elem := Mult.elem (O := O) (P := Re.program) (N := N) vtps k w n (valEq k w)
              (fun fuel => hKeyEq.eq fuel k w hkRe hw)
            have hmult_eq : (if valEq k w = true then n else 0) = mult valEq ys w := by
              dsimp only [ys]
              by_cases hn_pos : 0 < n <;> by_cases heq : valEq k w = true
              · simp [hn_pos, mult, heq]
              · simp [hn_pos, mult, heq]
              · simp [hn_pos, mult]; omega
              · simp [hn_pos, mult, heq]
            rw [hmult_eq] at hm_elem
            exact hm_elem
          refine ⟨ys, hCanR0, hEncElem, ?_⟩
          rw [ValRel.eq_def]
          exact ⟨hNT, herτ, hCanR0, ys, hCanRe, hEncElem, fun _ _ => rfl⟩
        · exfalso
          have h1 := (not_detC_false_params_cons hO (not_detC_false_params_cons hO hparams).2).2
          exact h1 (detC_false_of_rhs _ fun qa _ => by dsimp only [Oracle.rhsWith]; try rfl)
      · -- N.leaf
        have hparams : ¬ O.DetC Inox.QEquiv.SQ
            (.params_have_types Re.program (.Env (bind_types [N.T] [u1] (env_types env1)) []) vs []) false := by
          intro hbad; apply hnd
          exact detC_false_of_sub_false hbad fun qa _ hqa => by
            dsimp only [Oracle.rhsWith, Oracle.answer]
            rw [show Re.program.2 = Re.ctors from rfl, show Re.program.3 = Re.sorts from rfl, hleaf, hs_bag]
            simp [hqa]
        cases vs with
        | nil =>
          have hCanR0 : Canon valEq (KeyVal R0.ctors R0.sorts τ0) [] := trivial
          have hCanRe : Canon valEq (KeyVal Re.ctors Re.sorts τ0) [] := trivial
          have hEncLeaf : Enc O Re.program N (KeyVal Re.ctors Re.sorts τ0) valEq [] (.ADTV N.leaf vtps []) :=
            enc_empty vtps
          refine ⟨[], hCanR0, hEncLeaf, ?_⟩
          rw [ValRel.eq_def]
          exact ⟨hNT, herτ, hCanR0, [], hCanRe, hEncLeaf, fun _ _ => rfl⟩
        | cons _ _ =>
          exfalso; apply hparams
          exact detC_false_of_rhs _ fun qa _ => by dsimp only [Oracle.rhsWith]; try rfl
    | _ =>
      exfalso; apply hnd
      exact detC_false_of_rhs _ fun qa _ => by dsimp only [Oracle.rhsWith]; try rfl

private lemma tpsAllowed_mono {tparamsOpt : Option (List Id)} {rk1 rk2 allBound : List Id}
    (hsub : ∀ a ∈ rk1, a ∈ rk2) {T : Ty}
    (h : tpsAllowed tparamsOpt rk1 allBound T = true) :
    tpsAllowed tparamsOpt rk2 allBound T = true := by
  cases tparamsOpt with
  | none => rfl
  | some tps =>
    simp only [tpsAllowed, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not] at h ⊢
    intro a ha
    rcases h a ha with (ha1 | ha2) | ha3
    · exact Or.inl (Or.inl (hsub a ha1))
    · exact Or.inl (Or.inr ha2)
    · exact Or.inr ha3

private lemma flaggedReqOk_mono {tparamsOpt : Option (List Id)} {rk1 rk2 allBound : List Id}
    (hsub : ∀ a ∈ rk1, a ∈ rk2) : ∀ {fl : List Bool} {ts : List Ty},
    flaggedReqOk tparamsOpt rk1 allBound fl ts = true →
    flaggedReqOk tparamsOpt rk2 allBound fl ts = true := by
  intro fl ts h
  simp only [flaggedReqOk, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h ⊢
  intro p hp
  rcases h p hp with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (tpsAllowed_mono hsub h2)

private lemma checkMatchTys_zip_mem {ctx : MatchCtx} {tparamsOpt : Option (List Id)} {n : Nat}
    {env : List (Id × Ty)} : ∀ {ts0 ts1 : List Ty},
    checkMatchTys ctx tparamsOpt n env ts0 ts1 = true →
    ts0.length = ts1.length ∧ ∀ p ∈ ts0.zip ts1, checkMatchTy ctx tparamsOpt n env p.1 p.2 = true
  | [], [], _ => ⟨rfl, fun _ h => by cases h⟩
  | [], _ :: _, h => by rw [checkMatchTys.eq_def] at h; cases h
  | _ :: _, [], h => by rw [checkMatchTys.eq_def] at h; cases h
  | t0 :: ts0, t1 :: ts1, h => by
    rw [checkMatchTys.eq_def, Bool.and_eq_true] at h
    have ih := checkMatchTys_zip_mem h.2
    refine ⟨congrArg Nat.succ ih.1, fun p hp => ?_⟩
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact h.1
    · exact ih.2 p hp'

private lemma mem_resolve_all_of_getElem {O : Oracle} (hO : O.Sound)
    (etys0 : List TypeBinding) : ∀ (args0 : List Ty) (i : Nat) (h : i < args0.length),
    O.resolve etys0 args0[i] ∈ O.resolve_all etys0 args0
  | _ :: _, 0, _ => by rw [hO.resolve_all]; exact List.mem_cons_self
  | _ :: as, i + 1, h => by
    rw [hO.resolve_all]
    exact List.mem_cons_of_mem _ (mem_resolve_all_of_getElem hO etys0 as i (Nat.lt_of_succ_lt_succ h))

private lemma freeTpsTy_mem_of_list : ∀ {ts : List Ty} {F : Ty}, F ∈ ts →
    ∀ a ∈ freeTpsTy F, a ∈ freeTpsTys ts
  | [], _, h => by cases h
  | _ :: ts, F, h => by
    intro a ha
    simp only [freeTpsTys, List.mem_append]
    rcases List.mem_cons.1 h with rfl | hm
    · exact Or.inl ha
    · exact Or.inr (freeTpsTy_mem_of_list hm a ha)

private lemma firstOrderTy_resolve_of_all {O : Oracle} (hO : O.Sound) (foSorts allBound : List Id) :
    ∀ (m : Nat) (F : Ty) (stps : List Id) (args0 : List Ty) (etys0 : List TypeBinding),
      sizeOf F < m →
      firstOrderTy foSorts F = true →
      freeTpsBound (some stps) allBound F = true →
      (∀ a ∈ freeTpsTy F, a ∈ stps ∨ lookup_type etys0 a = none) →
      (∀ t ∈ O.resolve_all etys0 args0, firstOrderTy foSorts t = true) →
      stps.length = args0.length →
      firstOrderTy foSorts (O.resolve (bind_types stps args0 etys0) F) = true := by
  intro m
  induction m with
  | zero => intro F _ _ _ hsz; omega
  | succ m' ih =>
    have ihList : ∀ (Fs : List Ty) (stps : List Id) (args0 : List Ty) (etys0 : List TypeBinding),
        sizeOf Fs < m' + 1 →
        noFnSyntaxTys foSorts Fs = true →
        (∀ F ∈ Fs, freeTpsBound (some stps) allBound F = true) →
        (∀ a ∈ freeTpsTys Fs, a ∈ stps ∨ lookup_type etys0 a = none) →
        (∀ t ∈ O.resolve_all etys0 args0, firstOrderTy foSorts t = true) →
        stps.length = args0.length →
        noFnSyntaxTys foSorts (O.resolve_all (bind_types stps args0 etys0) Fs) = true := by
      intro Fs
      induction Fs with
      | nil =>
        intro stps args0 etys0 _ _ _ _ _ _
        rw [hO.resolve_all]; rfl
      | cons F rest ihF =>
        intro stps args0 etys0 hsz hfn hfb hfree hargs hlen
        rw [hO.resolve_all]
        simp only [noFnSyntaxTys, Bool.and_eq_true] at hfn ⊢
        refine ⟨ih F stps args0 etys0 (by simp [List.cons.sizeOf_spec] at hsz; omega) hfn.1
            (hfb F List.mem_cons_self) (fun a ha => hfree a (by simp [freeTpsTys, ha])) hargs hlen,
          ihF stps args0 etys0 (by simp [List.cons.sizeOf_spec] at hsz; omega) hfn.2
            (fun F' hF' => hfb F' (List.mem_cons_of_mem _ hF'))
            (fun a ha => hfree a (by simp [freeTpsTys, ha])) hargs hlen⟩
    intro F stps args0 etys0 hsz hfo hfb hfree hargs hlen
    cases F with
    | TypeParameter a =>
      rw [hO.resolve]; dsimp only
      simp only [freeTpsTy, List.mem_singleton] at hfree
      by_cases ha : a ∈ stps
      · obtain ⟨i, hi, hit, hl1, _⟩ := lookup_type_bind_types_mem hlen ha
        rw [hl1]; dsimp only
        exact hargs _ (mem_resolve_all_of_getElem hO etys0 args0 i hit)
      · have hnone : lookup_type etys0 a = none := by
          rcases hfree a rfl with h | h
          · exact absurd h ha
          · exact h
        have hl1 := (lookup_type_bind_types_not_mem (etys := etys0) (tps := args0) ha).1
        rw [hl1]; dsimp only
        simp [firstOrderTy, noFnSyntaxTy]
    | TupleType ts =>
      rw [hO.resolve]
      simp only [firstOrderTy, noFnSyntaxTy] at hfo ⊢
      have hfbL : ∀ F ∈ ts, freeTpsBound (some stps) allBound F = true := fun F hF =>
        freeTpsBound_of_free (fun a ha => by simpa [freeTpsTy] using freeTpsTy_mem_of_list hF a ha) hfb
      exact ihList ts stps args0 etys0 (by simp [Ty.TupleType.sizeOf_spec] at hsz; omega) hfo
        hfbL (fun a ha => hfree a (by simpa [freeTpsTy] using ha)) hargs hlen
    | SetType u =>
      rw [hO.resolve]
      simp only [firstOrderTy, noFnSyntaxTy] at hfo ⊢
      exact ih u stps args0 etys0 (by simp [Ty.SetType.sizeOf_spec] at hsz; omega) hfo
        (freeTpsBound_of_free (fun a ha => by simpa [freeTpsTy] using ha) hfb)
        (fun a ha => hfree a (by simpa [freeTpsTy] using ha)) hargs hlen
    | BagType u =>
      rw [hO.resolve]
      simp only [firstOrderTy, noFnSyntaxTy] at hfo ⊢
      exact ih u stps args0 etys0 (by simp [Ty.BagType.sizeOf_spec] at hsz; omega) hfo
        (freeTpsBound_of_free (fun a ha => by simpa [freeTpsTy] using ha) hfb)
        (fun a ha => hfree a (by simpa [freeTpsTy] using ha)) hargs hlen
    | MapType k v =>
      rw [hO.resolve]
      simp only [firstOrderTy, noFnSyntaxTy, Bool.and_eq_true] at hfo ⊢
      exact ⟨ih k stps args0 etys0 (by simp [Ty.MapType.sizeOf_spec] at hsz; omega) hfo.1
          (freeTpsBound_of_free (fun a ha => by simp [freeTpsTy, ha]) hfb)
          (fun a ha => hfree a (by simp [freeTpsTy, ha])) hargs hlen,
        ih v stps args0 etys0 (by simp [Ty.MapType.sizeOf_spec] at hsz; omega) hfo.2
          (freeTpsBound_of_free (fun a ha => by simp [freeTpsTy, ha]) hfb)
          (fun a ha => hfree a (by simp [freeTpsTy, ha])) hargs hlen⟩
    | ADTType s args =>
      rw [hO.resolve]
      simp only [firstOrderTy, noFnSyntaxTy, Bool.and_eq_true] at hfo ⊢
      have hfbL : ∀ F ∈ args, freeTpsBound (some stps) allBound F = true := fun F hF =>
        freeTpsBound_of_free (fun a ha => by simpa [freeTpsTy] using freeTpsTy_mem_of_list hF a ha) hfb
      exact ⟨hfo.1, ihList args stps args0 etys0 (by simp [Ty.ADTType.sizeOf_spec] at hsz; omega) hfo.2
        hfbL (fun a ha => hfree a (by simpa [freeTpsTy] using ha)) hargs hlen⟩
    | RefinementType _ b _ =>
      rw [hO.resolve]
      simp only [firstOrderTy, noFnSyntaxTy] at hfo ⊢
      exact ih b stps args0 etys0 (by simp [Ty.RefinementType.sizeOf_spec] at hsz; omega) hfo
        (freeTpsBound_of_free (fun a ha => by simpa [freeTpsTy] using ha) hfb)
        (fun a ha => hfree a (by simpa [freeTpsTy] using ha)) hargs hlen
    | «SigmaType» _ _ | FunctionType _ _ | «PiType» _ _ | PropType =>
      simp only [firstOrderTy, noFnSyntaxTy] at hfo; cases hfo
    | IntegerType | BooleanType | UnitType | CharType | RealType
    | StringType | BVType _ _ | FPType _ _ | RoundingModeType =>
      rw [hO.resolve]
      simp [firstOrderTy, noFnSyntaxTy]

lemma decodeGenVal_of_not_detC_false {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re) :
    ∀ (m k tsz : Nat) (v1 : Value) (T0 T1 : Ty) (env0 env1 : Env)
      (tparamsOpt : Option (List Id)) (rk rfo ck cfo : List Id) (n : Nat) (env : List (Id × Ty)),
      sizeOf v1 < m → sizeOf (env_types env0) < k → sizeOf T0 < tsz →
      (∀ a ∈ ck, a ∈ rk) → (∀ a ∈ cfo, a ∈ rfo) →
      TenvMatchRel O hG tparamsOpt rk rfo (env_types env0) (env_types env1) →
      checkMatchTy { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n env T0 T1 = true →
      firstOrderTy hG.foSorts (O.resolve (env_types env0) T0) = true →
      ¬ O.DetC Inox.QEquiv.SQ (.has_type Re.program env1 v1 T1) false →
      ∃ v0, ValRel O hG (erase (O.resolve (env_types env0) T0)) v0 v1 := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ihm =>
    intro k
    induction k using Nat.strongRecOn with
    | _ k ihk =>
      intro tsz
      induction tsz using Nat.strongRecOn with
      | _ tsz ihtsz =>
        intro v1 T0 T1 env0 env1 tparamsOpt rk rfo ck cfo n env hmv hk htsz hck hcfo hTMR hcm hfo hnd
        cases n with
        | zero => rw [checkMatchTy_zero] at hcm; cases hcm
        | succ n' =>
          cases T0 with
          | RefinementType x0 b0 p0 =>
            obtain ⟨x1, b1', p1, rfl, _, hcm', _⟩ := checkMatchTy_Refinement_inv hcm
            have h1 : O.resolve (env_types env0) (.RefinementType x0 b0 p0) =
                .RefinementType x0 (O.resolve (env_types env0) b0) p0 := by
              rw [hO.resolve]
            rw [h1] at hfo ⊢
            simp only [firstOrderTy, noFnSyntaxTy, erase] at hfo ⊢
            exact ihtsz (sizeOf b0 + 1) (by simp [Ty.RefinementType.sizeOf_spec] at htsz; omega)
              v1 b0 b1' env0 env1 tparamsOpt rk rfo ck cfo n' env hmv hk (Nat.lt_succ_self _)
              hck hcfo hTMR hcm' hfo (not_detC_false_of_refinement hO hnd)
          | TypeParameter a =>
            have hT1 : ∃ a1, T1 = .TypeParameter a1 ∧ a = a1 := by
              cases T1 <;> rw [checkMatchTy.eq_def] at hcm <;> try cases hcm
              dsimp only at hcm
              simp only [Bool.and_eq_true, beq_iff_eq] at hcm
              exact ⟨_, rfl, hcm.1⟩
            rcases hT1 with ⟨a1, rfl, rfl⟩
            cases env0 with
            | Env etys0 bs0 =>
              cases env1 with
              | Env etys1 bs1 =>
                obtain ⟨hnone_iff, hsome⟩ := tenvMatchRel_lookup hTMR a
                dsimp only [env_types] at hnone_iff hsome hk
                cases hl0 : lookup_type etys0 a with
                | none =>
                  have hl1 : lookup_type etys1 a = none := hnone_iff.1 hl0
                  rw [hO.resolve]; dsimp only [env_types]
                  rw [hl0]; dsimp only
                  simp only [erase]
                  cases v1 with
                  | IntV i =>
                    refine ⟨.IntV i, ?_⟩
                    rw [ValRel.eq_def]
                  | _ =>
                    exfalso; apply hnd
                    exact detC_false_of_rhs _ fun qa _ => by
                      dsimp only [Oracle.rhsWith, env_types]; simp [hl1]
                | some b =>
                  rcases b with ⟨x0, u0, uenv0⟩
                  have hne1 : lookup_type etys1 a ≠ none := by
                    intro h1; rw [hnone_iff.2 h1] at hl0; cases hl0
                  cases hl1 : lookup_type etys1 a with
                  | none => exact absurd hl1 hne1
                  | some b1 =>
                    rcases b1 with ⟨x1, u1, uenv1⟩
                    obtain ⟨_, _, hsz_u0, tparamsOpt', rk', rfo', ck', cfo', m', hck', hcfo', hTMR', hcm', _, _⟩ :=
                      hsome x0 u0 uenv0 x1 u1 uenv1 hl0 hl1
                    rw [hO.resolve] at hfo ⊢; dsimp only [env_types] at hfo ⊢
                    rw [hl0] at hfo ⊢; dsimp only at hfo ⊢
                    exact ihk (sizeOf uenv0 + 1) (by omega) (sizeOf u0 + 1)
                      v1 u0 u1 (.Env uenv0 []) (.Env uenv1 []) tparamsOpt' rk' rfo' ck' cfo' m' []
                      hmv (Nat.lt_succ_self _) (Nat.lt_succ_self _) hck' hcfo' hTMR' hcm' hfo
                      (not_detC_false_typeParam hO hl1 hnd)
          | IntegerType =>
            cases T1 <;> rw [checkMatchTy.eq_def] at hcm <;> try cases hcm
            rw [hO.resolve]; simp only [erase]
            cases v1 with
            | IntV i => refine ⟨.IntV i, ?_⟩; rw [ValRel.eq_def]
            | _ =>
              exfalso; apply hnd
              exact detC_false_of_rhs _ fun qa _ => by
                dsimp only [Oracle.rhsWith]; simp [Inox.Semantics.prim_has_type]
          | BooleanType =>
            cases T1 <;> rw [checkMatchTy.eq_def] at hcm <;> try cases hcm
            rw [hO.resolve]; simp only [erase]
            cases v1 with
            | BoolV b => refine ⟨.BoolV b, ?_⟩; rw [ValRel.eq_def]
            | _ =>
              exfalso; apply hnd
              exact detC_false_of_rhs _ fun qa _ => by
                dsimp only [Oracle.rhsWith]; simp [Inox.Semantics.prim_has_type]
          | UnitType =>
            cases T1 <;> rw [checkMatchTy.eq_def] at hcm <;> try cases hcm
            rw [hO.resolve]; simp only [erase]
            cases v1 with
            | UnitV => refine ⟨.UnitV, ?_⟩; rw [ValRel.eq_def]; trivial
            | _ =>
              exfalso; apply hnd
              exact detC_false_of_rhs _ fun qa _ => by
                dsimp only [Oracle.rhsWith]; simp [Inox.Semantics.prim_has_type]
          | CharType =>
            cases T1 <;> rw [checkMatchTy.eq_def] at hcm <;> try cases hcm
            rw [hO.resolve]; simp only [erase]
            cases v1 with
            | CharV c =>
              by_cases hc : 0 ≤ c ∧ c < 65536
              · refine ⟨.CharV c, ?_⟩; rw [ValRel.eq_def]; exact ⟨rfl, hc⟩
              · exfalso; apply hnd
                exact detC_false_of_rhs _ fun qa _ => by
                  dsimp only [Oracle.rhsWith]; simp [Inox.Semantics.prim_has_type]; omega
            | _ =>
              exfalso; apply hnd
              exact detC_false_of_rhs _ fun qa _ => by
                dsimp only [Oracle.rhsWith]; simp [Inox.Semantics.prim_has_type]
          | RealType =>
            cases T1 <;> rw [checkMatchTy.eq_def] at hcm <;> try cases hcm
            rw [hO.resolve]; simp only [erase]
            cases v1 with
            | RealV num den =>
              by_cases hr : 0 < den ∧ Inox.Semantics.gcd (Inox.Semantics.abs num) den = 1
              · refine ⟨.RealV num den, ?_⟩; rw [ValRel.eq_def]; exact ⟨rfl, rfl, hr⟩
              · exfalso; apply hnd
                exact detC_false_of_rhs _ fun qa _ => by
                  dsimp only [Oracle.rhsWith]; simp [Inox.Semantics.prim_has_type]; tauto
            | _ =>
              exfalso; apply hnd
              exact detC_false_of_rhs _ fun qa _ => by
                dsimp only [Oracle.rhsWith]; simp [Inox.Semantics.prim_has_type]
          | StringType =>
            cases T1 <;> rw [checkMatchTy.eq_def] at hcm <;> try cases hcm
            rw [hO.resolve]; simp only [erase]
            cases v1 with
            | StringV cs =>
              by_cases hs : valid_chars cs = true
              · refine ⟨.StringV cs, ?_⟩; rw [ValRel.eq_def]; exact ⟨rfl, hs⟩
              · exfalso; apply hnd
                exact detC_false_of_rhs _ fun qa _ => by
                  dsimp only [Oracle.rhsWith]; simp [Inox.Semantics.prim_has_type, hs]
            | _ =>
              exfalso; apply hnd
              exact detC_false_of_rhs _ fun qa _ => by
                dsimp only [Oracle.rhsWith]; simp [Inox.Semantics.prim_has_type]
          | RoundingModeType =>
            cases T1 <;> rw [checkMatchTy.eq_def] at hcm <;> try cases hcm
            rw [hO.resolve]; simp only [erase]
            cases v1 with
            | RoundingModeV rm => refine ⟨.RoundingModeV rm, ?_⟩; rw [ValRel.eq_def]
            | _ =>
              exfalso; apply hnd
              exact detC_false_of_rhs _ fun qa _ => by
                dsimp only [Oracle.rhsWith]; simp [Inox.Semantics.prim_has_type]
          | BVType s0 w0 =>
            cases T1 with
            | BVType s1 w1 =>
              rw [checkMatchTy.eq_def] at hcm
              dsimp only at hcm
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcm
              rcases hcm with ⟨⟨rfl, rfl⟩, hw⟩
              rw [hO.resolve]; simp only [erase]
              cases v1 with
              | BVV s2 w2 x =>
                by_cases hbv : s0 = s2 ∧ w0 = w2 ∧ 0 ≤ x ∧ x < pow2 w0
                · rcases hbv with ⟨rfl, rfl, hx⟩
                  refine ⟨.BVV s0 w0 x, ?_⟩; rw [ValRel.eq_def]; exact ⟨rfl, rfl, rfl, rfl, rfl, hw, hx⟩
                · exfalso; apply hnd
                  exact detC_false_of_rhs _ fun qa _ => by
                    dsimp only [Oracle.rhsWith, Inox.Semantics.prim_has_type]
                    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
                    tauto
              | _ =>
                exfalso; apply hnd
                exact detC_false_of_rhs _ fun qa _ => by
                  dsimp only [Oracle.rhsWith, Inox.Semantics.prim_has_type]
            | _ => rw [checkMatchTy.eq_def] at hcm; cases hcm
          | FPType e0 s0 =>
            cases T1 with
            | FPType e1 s1 =>
              rw [checkMatchTy.eq_def] at hcm
              dsimp only at hcm
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcm
              rcases hcm with ⟨⟨rfl, rfl⟩, ⟨he1, he2⟩⟩
              rw [hO.resolve]; simp only [erase]
              cases v1 with
              | FPV e2 s2 x =>
                by_cases hfp : (e0 = e2 ∧ s0 = s2) ∧ (0 ≤ x ∧ x < pow2 (e0 + s0)) ∧ x = fp_canonical e0 s0 x
                · rcases hfp with ⟨⟨rfl, rfl⟩, h1, h2⟩
                  refine ⟨.FPV e0 s0 x, ?_⟩; rw [ValRel.eq_def]
                  exact ⟨rfl, rfl, rfl, rfl, rfl, by omega, h1.1, h1.2, h2⟩
                · exfalso; apply hnd
                  exact detC_false_of_rhs _ fun qa _ => by
                    dsimp only [Oracle.rhsWith, Inox.Semantics.prim_has_type]
                    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
                    tauto
              | _ =>
                exfalso; apply hnd
                exact detC_false_of_rhs _ fun qa _ => by
                  dsimp only [Oracle.rhsWith, Inox.Semantics.prim_has_type]
            | _ => rw [checkMatchTy.eq_def] at hcm; cases hcm
          | PropType =>
            rw [hO.resolve] at hfo
            simp [firstOrderTy, noFnSyntaxTy] at hfo
          | FunctionType _ _ =>
            rw [hO.resolve] at hfo
            simp [firstOrderTy, noFnSyntaxTy] at hfo
          | «PiType» _ _ =>
            rw [hO.resolve] at hfo
            simp [firstOrderTy, noFnSyntaxTy] at hfo
          | «SigmaType» _ _ =>
            rw [hO.resolve] at hfo
            simp [firstOrderTy, noFnSyntaxTy] at hfo
          | BagType u0 =>
            have hT1 : ∃ b u1, T1 = .ADTType b [u1] ∧ b = N.bag ∧
                noBagKeyTy (lookupSortKey hG.keySorts) (erase u0) = true ∧
                tpsAllowed tparamsOpt ck hG.allBound u0 = true ∧
                checkMatchTy { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n' [] u0 u1 = true := by
              cases T1 with
              | ADTType b args =>
                rcases args with _ | ⟨u1, _ | _⟩
                · rw [checkMatchTy.eq_def] at hcm; cases hcm
                · rw [checkMatchTy.eq_def] at hcm
                  dsimp only at hcm
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcm
                  refine ⟨b, u1, rfl, ?_, ?_, ?_, hcm.2⟩
                  · simpa [hG.hctx] using hcm.1.1.1
                  · simpa [hG.hctx] using hcm.1.1.2
                  · simpa [hG.hctx] using hcm.1.2
                · rw [checkMatchTy.eq_def] at hcm; cases hcm
              | _ => rw [checkMatchTy.eq_def] at hcm; cases hcm
            rcases hT1 with ⟨b, u1, rfl, rfl, hnk, hta, hcm_u⟩
            have hTB := tenvMatchRel_to_tenvBound hO hTMR
            have hER := tenvMatchRel_to_eraseTenvRel hO hTMR
            have hta_rk := tpsAllowed_mono hck hta
            have hfb : freeTpsBound tparamsOpt hG.allBound u0 = true := by
              simpa [hG.hctx] using freeTpsBound_of_checkMatchTy n' [] u0 u1 hcm_u
            have hnk_res : noBagKeyTy (lookupSortKey hG.keySorts) (erase (O.resolve (env_types env0) u0)) = true :=
              noBagKeyTy_resolve hO hG hTB u0 hnk hta_rk hfb
            have hu_eq : erase (O.resolve (env_types env1) u1) = erase (O.resolve (env_types env0) u0) := by
              rw [erase_resolve_encTy_req_of_checkMatchTy hO hG hER hcm_u]
              exact noBagKeyTy_encTy N (lookupSortKey hG.keySorts) _ hnk_res
            obtain ⟨ys, _, _, hVR⟩ := decode_bag_of_not_detC_false hO hG hnk_res
              (sizeOf v1 + 1) v1 u1 env1 (Nat.lt_succ_self _) hu_eq hnd
            rw [hO.resolve]; dsimp only; simp only [erase]
            exact ⟨.BagV (erase (O.resolve (env_types env0) u0)) ys, hVR⟩
          | SetType u0 =>
            have hT1 : ∃ u1, T1 = .SetType u1 ∧
                checkMatchTy { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n' env u0 u1 = true := by
              cases T1 with
              | SetType u1 => rw [checkMatchTy.eq_def] at hcm; exact ⟨u1, rfl, hcm⟩
              | _ => rw [checkMatchTy.eq_def] at hcm; cases hcm
            rcases hT1 with ⟨u1, rfl, hcm_u⟩
            rw [hO.resolve] at hfo ⊢; dsimp only at hfo ⊢
            simp only [firstOrderTy, noFnSyntaxTy] at hfo
            simp only [erase]
            have hER := tenvMatchRel_to_eraseTenvRel hO hTMR
            have hu1_eq : erase (O.resolve (env_types env1) u1) = encTy N (erase (O.resolve (env_types env0) u0)) :=
              erase_resolve_encTy_req_of_checkMatchTy hO hG hER hcm_u
            cases v1 with
            | SetV b1 xs1 =>
              by_cases hb1 : erase b1 = erase (O.resolve (env_types env1) u1)
              · have hall : ¬ O.DetC Inox.QEquiv.SQ (.all_have_type Re.program env1 xs1 u1) false := by
                  intro hbad; apply hnd
                  exact detC_false_of_sub_false hbad fun qa _ hqa => by
                    dsimp only [Oracle.rhsWith]; simp [hqa]
                have hmem := not_detC_false_all_have_type_mem hO hall
                have hsz : ∀ x ∈ xs1, sizeOf x + 1 < m := fun x hx => by
                  have := List.sizeOf_lt_of_mem hx
                  simp only [Value.SetV.sizeOf_spec] at hmv; omega
                have hdec : ∀ (ws : List Value),
                    (∀ x ∈ ws, sizeOf x + 1 < m) →
                    (∀ x ∈ ws, ¬ O.DetC Inox.QEquiv.SQ (.has_type Re.program env1 x u1) false) →
                    ∃ ws0 : List Value, ws0.length = ws.length ∧
                      ∀ (i : Nat) (h0 : i < ws0.length) (h1 : i < ws.length),
                        ValRel O hG (erase (O.resolve (env_types env0) u0)) ws0[i] ws[i] := by
                  intro ws
                  induction ws with
                  | nil => intro _ _; exact ⟨[], rfl, fun _ h0 _ => by simp at h0⟩
                  | cons w ws' ihw =>
                    intro hwsz hwh
                    obtain ⟨w0, hVRw⟩ := ihm (sizeOf w + 1) (hwsz w List.mem_cons_self) k (tsz := sizeOf u0 + 1)
                      w u0 u1 env0 env1 tparamsOpt rk rfo ck cfo n' env
                      (Nat.lt_succ_self _) hk (Nat.lt_succ_self _) hck hcfo hTMR hcm_u hfo
                      (hwh w List.mem_cons_self)
                    obtain ⟨ws0', hlen', hVR'⟩ := ihw (fun x hx => hwsz x (List.mem_cons_of_mem _ hx))
                      (fun x hx => hwh x (List.mem_cons_of_mem _ hx))
                    refine ⟨w0 :: ws0', congrArg Nat.succ hlen', fun i h0 h1 => ?_⟩
                    cases i with
                    | zero => exact hVRw
                    | succ i' => exact hVR' i' (Nat.lt_of_succ_lt_succ h0) (Nat.lt_of_succ_lt_succ h1)
                obtain ⟨xs0, hlen0, hVRxs⟩ := hdec xs1 hsz hmem
                refine ⟨.SetV (erase (O.resolve (env_types env0) u0)) xs0, ?_⟩
                rw [ValRel.eq_def]
                refine ⟨erase_erase _, ?_, hlen0, hVRxs⟩
                rw [hb1, hu1_eq]
              · exfalso; apply hnd
                exact detC_false_of_rhs _ fun qa _ => by
                  dsimp only [Oracle.rhsWith]; simp [hb1]
            | _ =>
              exfalso; apply hnd
              exact detC_false_of_rhs _ fun qa _ => by dsimp only [Oracle.rhsWith]; try rfl
          | MapType k0 val0 =>
            have hT1 : ∃ k1 val1, T1 = .MapType k1 val1 ∧
                checkMatchTy { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n' env k0 k1 = true ∧
                checkMatchTy { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n' env val0 val1 = true := by
              cases T1 with
              | MapType k1 val1 =>
                rw [checkMatchTy.eq_def] at hcm
                dsimp only at hcm
                rw [Bool.and_eq_true] at hcm
                exact ⟨k1, val1, rfl, hcm.1, hcm.2⟩
              | _ => rw [checkMatchTy.eq_def] at hcm; cases hcm
            rcases hT1 with ⟨k1, val1, rfl, hcm_k, hcm_v⟩
            rw [hO.resolve] at hfo ⊢; dsimp only at hfo ⊢
            simp only [firstOrderTy, noFnSyntaxTy, Bool.and_eq_true] at hfo
            simp only [erase]
            have hER := tenvMatchRel_to_eraseTenvRel hO hTMR
            have hk1_eq : erase (O.resolve (env_types env1) k1) = encTy N (erase (O.resolve (env_types env0) k0)) :=
              erase_resolve_encTy_req_of_checkMatchTy hO hG hER hcm_k
            have hv1_eq : erase (O.resolve (env_types env1) val1) = encTy N (erase (O.resolve (env_types env0) val0)) :=
              erase_resolve_encTy_req_of_checkMatchTy hO hG hER hcm_v
            cases v1 with
            | MapV kt1 vt1 es1 d1 =>
              by_cases hkt : erase kt1 = erase (O.resolve (env_types env1) k1)
              · by_cases hvt : erase vt1 = erase (O.resolve (env_types env1) val1)
                · have hd_nd : ¬ O.DetC Inox.QEquiv.SQ (.has_type Re.program env1 d1 val1) false := by
                    intro hbad; apply hnd
                    exact detC_false_of_sub_false hbad fun qa _ hqa => by
                      dsimp only [Oracle.rhsWith]; simp [hqa]
                  have hes_nd : ¬ O.DetC Inox.QEquiv.SQ (.map_has_type Re.program env1 es1 k1 val1) false := by
                    intro hbad; apply hnd
                    exact detC_false_of_sub_false hbad fun qa _ hqa => by
                      dsimp only [Oracle.rhsWith]; simp [hqa]
                  have hsz_d : sizeOf d1 + 1 < m := by
                    simp only [Value.MapV.sizeOf_spec] at hmv; omega
                  obtain ⟨d0, hVRd⟩ := ihm (sizeOf d1 + 1) hsz_d k (tsz := sizeOf val0 + 1)
                    d1 val0 val1 env0 env1 tparamsOpt rk rfo ck cfo n' env
                    (Nat.lt_succ_self _) hk (Nat.lt_succ_self _) hck hcfo hTMR hcm_v hfo.2 hd_nd
                  have hsz_es : ∀ e ∈ es1, sizeOf (mapEntryK e) + 1 < m ∧ sizeOf (mapEntryV e) + 1 < m := by
                    intro e he
                    have := List.sizeOf_lt_of_mem he
                    simp only [Value.MapV.sizeOf_spec] at hmv
                    cases e with | MapEntry ek ev =>
                    simp only [mapEntryK, mapEntryV, MapEntry.MapEntry.sizeOf_spec] at *
                    omega
                  have hdec_es : ∀ (ms : List MapEntry),
                      (∀ e ∈ ms, sizeOf (mapEntryK e) + 1 < m ∧ sizeOf (mapEntryV e) + 1 < m) →
                      ¬ O.DetC Inox.QEquiv.SQ (.map_has_type Re.program env1 ms k1 val1) false →
                      ∃ ms0 : List MapEntry, ms0.length = ms.length ∧
                        ∀ (i : Nat) (h0 : i < ms0.length) (h1 : i < ms.length),
                          ValRel O hG (erase (O.resolve (env_types env0) k0)) (mapEntryK ms0[i]) (mapEntryK ms[i]) ∧
                          ValRel O hG (erase (O.resolve (env_types env0) val0)) (mapEntryV ms0[i]) (mapEntryV ms[i]) := by
                    intro ms
                    induction ms with
                    | nil => intro _ _; exact ⟨[], rfl, fun _ h0 _ => by simp at h0⟩
                    | cons e ms' ihm_es =>
                      intro hmsz hm_nd
                      cases e with
                      | MapEntry ek1 ev1 =>
                        have hcons := not_detC_false_map_has_type_cons hO hm_nd
                        have he_sz := hmsz (.MapEntry ek1 ev1) List.mem_cons_self
                        simp only [mapEntryK, mapEntryV] at he_sz
                        obtain ⟨ek0, hVRk⟩ := ihm (sizeOf ek1 + 1) he_sz.1 k (tsz := sizeOf k0 + 1)
                          ek1 k0 k1 env0 env1 tparamsOpt rk rfo ck cfo n' env
                          (Nat.lt_succ_self _) hk (Nat.lt_succ_self _) hck hcfo hTMR hcm_k hfo.1 hcons.1
                        obtain ⟨ev0, hVRv⟩ := ihm (sizeOf ev1 + 1) he_sz.2 k (tsz := sizeOf val0 + 1)
                          ev1 val0 val1 env0 env1 tparamsOpt rk rfo ck cfo n' env
                          (Nat.lt_succ_self _) hk (Nat.lt_succ_self _) hck hcfo hTMR hcm_v hfo.2 hcons.2.1
                        obtain ⟨ms0', hlen', hVRes'⟩ := ihm_es (fun e' he' => hmsz e' (List.mem_cons_of_mem _ he')) hcons.2.2
                        refine ⟨.MapEntry ek0 ev0 :: ms0', congrArg Nat.succ hlen', fun i h0 h1 => ?_⟩
                        cases i with
                        | zero => exact ⟨hVRk, hVRv⟩
                        | succ i' => exact hVRes' i' (Nat.lt_of_succ_lt_succ h0) (Nat.lt_of_succ_lt_succ h1)
                  obtain ⟨es0, hlen0, hVRes⟩ := hdec_es es1 hsz_es hes_nd
                  refine ⟨.MapV (erase (O.resolve (env_types env0) k0)) (erase (O.resolve (env_types env0) val0)) es0 d0, ?_⟩
                  rw [ValRel.eq_def]
                  refine ⟨erase_erase _, erase_erase _, ?_, ?_, hVRd, hlen0, hVRes⟩
                  · rw [hkt, hk1_eq]
                  · rw [hvt, hv1_eq]
                · exfalso; apply hnd
                  exact detC_false_of_rhs _ fun qa _ => by dsimp only [Oracle.rhsWith]; simp [hvt]
              · exfalso; apply hnd
                exact detC_false_of_rhs _ fun qa _ => by dsimp only [Oracle.rhsWith]; simp [hkt]
            | _ =>
              exfalso; apply hnd
              exact detC_false_of_rhs _ fun qa _ => by dsimp only [Oracle.rhsWith]; try rfl
          | TupleType ts0 =>
            have hT1 : ∃ ts1, T1 = .TupleType ts1 ∧
                checkMatchTys { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n' env ts0 ts1 = true := by
              cases T1 with
              | TupleType ts1 => rw [checkMatchTy.eq_def] at hcm; exact ⟨ts1, rfl, hcm⟩
              | _ => rw [checkMatchTy.eq_def] at hcm; cases hcm
            rcases hT1 with ⟨ts1, rfl, hcm_ts⟩
            rw [hO.resolve] at hfo ⊢; dsimp only at hfo ⊢
            simp only [firstOrderTy, noFnSyntaxTy] at hfo
            simp only [erase]
            cases v1 with
            | TupleV vs1 =>
              have hhave : ¬ O.DetC Inox.QEquiv.SQ (.have_types Re.program env1 vs1 ts1) false := by
                intro hbad; apply hnd
                exact detC_false_of_sub_false hbad fun qa _ hqa => by
                  dsimp only [Oracle.rhsWith]; simp [hqa]
              have hsz : ∀ w ∈ vs1, sizeOf w + 1 < m := fun w hw => by
                have := List.sizeOf_lt_of_mem hw
                simp only [Value.TupleV.sizeOf_spec] at hmv; omega
              have hdec_ts : ∀ (us0 us1 : List Ty) (ws1 : List Value),
                  noFnSyntaxTys hG.foSorts (O.resolve_all (env_types env0) us0) = true →
                  checkMatchTys { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n' env us0 us1 = true →
                  (∀ w ∈ ws1, sizeOf w + 1 < m) →
                  ¬ O.DetC Inox.QEquiv.SQ (.have_types Re.program env1 ws1 us1) false →
                  ∃ ws0 : List Value,
                    (erase_all (O.resolve_all (env_types env0) us0)).length = ws0.length ∧
                    ws0.length = ws1.length ∧
                    ∀ (i : Nat) (h0 : i < ws0.length) (h1 : i < ws1.length)
                      (ht : i < (erase_all (O.resolve_all (env_types env0) us0)).length),
                      ValRel O hG (erase_all (O.resolve_all (env_types env0) us0))[i] ws0[i] ws1[i] := by
                intro us0
                induction us0 with
                | nil =>
                  intro us1 ws1 _ hcm_us _ hht
                  cases us1 with
                  | nil =>
                    cases ws1 with
                    | nil =>
                      rw [hO.resolve_all]
                      exact ⟨[], rfl, rfl, fun _ h0 _ _ => by simp at h0⟩
                    | cons _ _ =>
                      exfalso; apply hht
                      exact detC_false_of_rhs _ fun qa _ => by dsimp only [Oracle.rhsWith]; try rfl
                  | cons _ _ => rw [checkMatchTys.eq_def] at hcm_us; cases hcm_us
                | cons u0 rest0 ihu =>
                  intro us1 ws1 hfn_us hcm_us hwsz hht
                  cases us1 with
                  | nil => rw [checkMatchTys.eq_def] at hcm_us; cases hcm_us
                  | cons u1 rest1 =>
                    rw [checkMatchTys.eq_def, Bool.and_eq_true] at hcm_us
                    cases ws1 with
                    | nil =>
                      exfalso; apply hht
                      exact detC_false_of_rhs _ fun qa _ => by dsimp only [Oracle.rhsWith]; try rfl
                    | cons w1 ws1' =>
                      have hcons := not_detC_false_have_types_cons hO hht
                      rw [hO.resolve_all] at hfn_us ⊢
                      simp only [noFnSyntaxTys, Bool.and_eq_true] at hfn_us
                      simp only [erase_all]
                      obtain ⟨w0, hVRw⟩ := ihm (sizeOf w1 + 1) (hwsz w1 List.mem_cons_self) k (tsz := sizeOf u0 + 1)
                        w1 u0 u1 env0 env1 tparamsOpt rk rfo ck cfo n' env
                        (Nat.lt_succ_self _) hk (Nat.lt_succ_self _) hck hcfo hTMR hcm_us.1 hfn_us.1 hcons.1
                      obtain ⟨ws0', hlt0, hlt1, hVRs⟩ := ihu rest1 ws1' hfn_us.2 hcm_us.2
                        (fun x hx => hwsz x (List.mem_cons_of_mem _ hx)) hcons.2
                      refine ⟨w0 :: ws0', congrArg Nat.succ hlt0, congrArg Nat.succ hlt1, fun i h0 h1 ht => ?_⟩
                      cases i with
                      | zero => exact hVRw
                      | succ i' =>
                        exact hVRs i' (Nat.lt_of_succ_lt_succ h0) (Nat.lt_of_succ_lt_succ h1)
                          (Nat.lt_of_succ_lt_succ ht)
              obtain ⟨vs0, hlenA, hlenB, hVRvs⟩ := hdec_ts ts0 ts1 vs1 hfo hcm_ts hsz hhave
              refine ⟨.TupleV vs0, ?_⟩
              rw [ValRel.eq_def]
              exact ⟨hlenA, hlenB, hVRvs⟩
            | _ =>
              exfalso; apply hnd
              exact detC_false_of_rhs _ fun qa _ => by dsimp only [Oracle.rhsWith]; try rfl
          | ADTType s args0 =>
            have hT1 : ∃ args1, T1 = .ADTType s args1 ∧ s ≠ N.bag ∧
                ∃ stps inv0 eq0 skFl sfFl,
                  lookup_sort R0.sorts s = .Ok (.Sort s stps inv0 eq0) ∧
                  hG.skf.lookup s = some skFl ∧ hG.sff.lookup s = some sfFl ∧
                  args0.length = stps.length ∧
                  checkMatchTys { hG.ctx with reqK := ck, reqFo := cfo } tparamsOpt n' [] args0 args1 = true ∧
                  checkFlaggedTps hG.keySorts hG.foSorts hG.backwardSafeFuns [] skFl sfFl args0 = true ∧
                  flaggedReqOk tparamsOpt ck hG.allBound skFl args0 = true ∧
                  flaggedReqOk tparamsOpt cfo hG.allBound sfFl args0 = true := by
              cases T1 with
              | ADTType s1 args1 =>
                rw [checkMatchTy.eq_def] at hcm
                dsimp only at hcm
                simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcm
                rcases hcm with ⟨⟨hs_eq, hs_ne⟩, hrest⟩
                subst s1
                have hs_ne' : s ≠ N.bag := by simpa [hG.hctx] using hs_ne
                rw [hG.hctx] at hrest
                dsimp only at hrest
                cases hl_s : lookup_sort R0.sorts s with
                | Stuck | OutOfFuel => rw [hl_s] at hrest; cases hrest
                | Ok sd =>
                  rcases sd with ⟨id_s, stps, inv0, eq0⟩
                  have hid_eq : id_s = s := (lookup_sort_eq_ok hl_s).1
                  subst id_s
                  rw [hl_s] at hrest
                  cases hsk : hG.skf.lookup s with
                  | none =>
                    have hsk' : List.lookup s hG.skf = none := hsk
                    rw [hsk'] at hrest; cases hrest
                  | some skFl =>
                    have hsk' : List.lookup s hG.skf = some skFl := hsk
                    rw [hsk'] at hrest
                    cases hsf : hG.sff.lookup s with
                    | none =>
                      have hsf' : List.lookup s hG.sff = none := hsf
                      rw [hsf'] at hrest; cases hrest
                    | some sfFl =>
                      have hsf' : List.lookup s hG.sff = some sfFl := hsf
                      rw [hsf'] at hrest
                      dsimp only at hrest
                      simp only [Bool.and_eq_true, beq_iff_eq] at hrest
                      rcases hrest with ⟨⟨⟨⟨hlen, hcm_args⟩, hflag⟩, hreqK⟩, hreqF⟩
                      exact ⟨args1, rfl, hs_ne', stps, inv0, eq0, skFl, sfFl,
                        rfl, rfl, rfl, hlen,
                        by simpa [hG.hctx] using hcm_args,
                        by simpa [hG.hctx] using hflag,
                        by simpa [hG.hctx] using hreqK,
                        by simpa [hG.hctx] using hreqF⟩
              | _ => rw [checkMatchTy.eq_def] at hcm; cases hcm
            rcases hT1 with ⟨args1, rfl, hs_ne, stps, inv0, eq0, skFl, sfFl,
              hs0_lkp, hsk, hsf, hlen_args, hcm_args, hflag, hreqK, hreqF⟩
            have hm_sort : .Sort s stps inv0 eq0 ∈ R0.sorts := (lookup_sort_eq_ok hs0_lkp).2
            obtain ⟨hstps_nd, ⟨skFl', sfFl', hsk', hsf', hsk_len, hsf_len, _, _⟩, hs1_lkp⟩ :=
              hG.hsorts s stps inv0 eq0 hm_sort
            rw [hsk] at hsk'; cases hsk'
            rw [hsf] at hsf'; cases hsf'
            obtain ⟨hlen_args01, hcm_zip⟩ := checkMatchTys_zip_mem hcm_args
            have hBall : ∀ a ∈ stps, a ∈ hG.allBound := by
              intro a ha
              rw [hG.hallBound]
              exact List.mem_append_right _ (List.mem_flatMap.2 ⟨.Sort s stps inv0 eq0, hm_sort, ha⟩)
            have hTMR_bind := TenvMatchRel.bind stps skFl sfFl args0 args1 n' ck cfo hck hcfo hTMR
              hstps_nd hBall hlen_args (hlen_args01.symm.trans hlen_args) hsk_len hsf_len
              hcm_zip hflag (flaggedReqOk_mono hck hreqK) (flaggedReqOk_mono hcfo hreqF)
            have hER := tenvMatchRel_to_eraseTenvRel hO hTMR
            rw [hO.resolve] at hfo ⊢; dsimp only at hfo ⊢
            simp only [firstOrderTy, noFnSyntaxTy, Bool.and_eq_true, decide_eq_true_eq] at hfo
            obtain ⟨hs_fo, hargs0_fo⟩ := hfo
            have hargs_all_fo : ∀ t ∈ O.resolve_all (env_types env0) args0, firstOrderTy hG.foSorts t = true := by
              intro t ht
              have : ∀ ts : List Ty, noFnSyntaxTys hG.foSorts ts = true → ∀ t ∈ ts, firstOrderTy hG.foSorts t = true := by
                intro ts
                induction ts with
                | nil => intro _ _ h; cases h
                | cons u us ihu =>
                  intro hfn t' ht'
                  simp only [noFnSyntaxTys, Bool.and_eq_true] at hfn
                  rcases List.mem_cons.1 ht' with rfl | hm
                  · exact hfn.1
                  · exact ihu hfn.2 t' hm
              exact this _ hargs0_fo t ht
            simp only [erase]
            cases v1 with
            | ADTV c vtps1 vs1 =>
              cases hc1_lkp : lookup_ctor Re.ctors c with
              | Stuck | OutOfFuel =>
                exfalso; apply hnd
                exact detC_false_of_rhs _ fun qa _ => by
                  dsimp only [Oracle.rhsWith, Oracle.answer, InputRead.program]; simp [hc1_lkp]
              | Ok ctor1 =>
                rcases ctor1 with ⟨c1', s1', fs1⟩
                by_cases hs1' : s = s1'
                · subst s1'
                  obtain ⟨hmem_c1, _, _, hc1_eq⟩ := Inox.Simplified.lookup_ctor_mem hc1_lkp
                  cases hc1_eq
                  by_cases hvtps1 : vtps1 = erase_all (O.resolve_all (env_types env1) args1)
                  · have hc0_exists : ∃ fs0, lookup_ctor R0.ctors c = .Ok (.Constructor c s fs0) := by
                      rcases hG.hc1_sub c s fs1 hmem_c1 with rfl | rfl | rfl | ⟨s0, fs0, hc0⟩
                      · exfalso
                        have hnode_lkp := (bags_hasBags hG).2.1
                        rw [hc1_lkp] at hnode_lkp
                        injection hnode_lkp with heq
                        have hsb : s = N.bag := by injection heq
                        exact absurd hsb hs_ne
                      · exfalso
                        have helem_lkp := (bags_hasBags hG).2.2
                        rw [hc1_lkp] at helem_lkp
                        injection helem_lkp with heq
                        have hsb : s = N.bag := by injection heq
                        exact absurd hsb hs_ne
                      · exfalso
                        have hleaf_lkp := (bags_hasSort hG).2.2
                        rw [hc1_lkp] at hleaf_lkp
                        injection hleaf_lkp with heq
                        have hsb : s = N.bag := by injection heq
                        exact absurd hsb hs_ne
                      · obtain ⟨_, _, _, _, _, _, _, _, hs0, _, hc1_dup⟩ := lookup_ctor_R0_eq_Re hG hc0
                        rw [hc1_lkp] at hc1_dup
                        injection hc1_dup with heq
                        injection heq with _ hs_eq _
                        subst hs_eq
                        exact ⟨fs0, hc0⟩
                    rcases hc0_exists with ⟨fs0, hc0_lkp⟩
                    have hmem_c0 := (Inox.Simplified.lookup_ctor_mem hc0_lkp).1
                    obtain ⟨_, stps', inv0', eq0', fs1', skFl', sfFl', envOut,
                      hs0', hc1', hsk'', hsf'', _, _, hcmp, _, _⟩ := hG.hctors c s fs0 hmem_c0
                    rw [hs0_lkp] at hs0'; cases hs0'
                    rw [hc1_lkp] at hc1'; cases hc1'
                    rw [hsk] at hsk''; cases hsk''
                    rw [hsf] at hsf''; cases hsf''
                    have hFo_fields : ∀ fn F, .Param fn F ∈ fs0 → firstOrderTy hG.foSorts F = true :=
                      (hG.hFoOk s hs_fo).2 c s fs0 hmem_c0 rfl
                    have hparams_nd : ¬ O.DetC Inox.QEquiv.SQ
                        (.params_have_types Re.program (.Env (bind_types stps args1 (env_types env1)) []) vs1 fs1) false := by
                      intro hbad; apply hnd
                      exact detC_false_of_sub_false hbad fun qa _ hqa => by
                        dsimp only [Oracle.rhsWith, Oracle.answer]
                        rw [show Re.program.2 = Re.ctors from rfl, show Re.program.3 = Re.sorts from rfl, hc1_lkp, hs1_lkp]
                        simp [hqa]
                    have hsz : ∀ w ∈ vs1, sizeOf w + 1 < m := fun w hw => by
                      have := List.sizeOf_lt_of_mem hw
                      simp only [Value.ADTV.sizeOf_spec] at hmv; omega
                    let ctorCtx : MatchCtx := { hG.ctx with reqK := flaggedList skFl stps, reqFo := flaggedList sfFl stps }
                    have hdec_ps : ∀ (cFuel : Nat) (ps0 ps1 : List Param) (ws1 : List Value)
                        (envP1 : Env) (env_p : List (Id × Ty)),
                        env_types envP1 = bind_types stps args1 (env_types env1) →
                        checkMatchParams ctorCtx (some stps) cFuel env_p ps0 ps1 = some envOut →
                        (∀ fn F, .Param fn F ∈ ps0 → firstOrderTy hG.foSorts F = true) →
                        (∀ w ∈ ws1, sizeOf w + 1 < m) →
                        ¬ O.DetC Inox.QEquiv.SQ (.params_have_types Re.program envP1 ws1 ps1) false →
                        ∃ ws0 : List Value,
                          ws0.length = ps0.length ∧
                          ws1.length = ps0.length ∧
                          ∀ (i : Nat) (h0 : i < ws0.length) (h1 : i < ws1.length) (hf : i < ps0.length),
                            let F := match ps0[i] with | .Param _ T => T
                            ValRel O hG (erase (O.resolve (bind_types stps (erase_all (O.resolve_all (env_types env0) args0)) []) F))
                              ws0[i] ws1[i] := by
                      intro cFuel ps0
                      induction ps0 with
                      | nil =>
                        intro ps1 ws1 envP1 env_p _ hcp _ _ hpt
                        cases ps1 with
                        | nil =>
                          cases ws1 with
                          | nil => exact ⟨[], rfl, rfl, fun _ h0 _ _ => by simp at h0⟩
                          | cons _ _ =>
                            exfalso; apply hpt
                            exact detC_false_of_rhs _ fun qa _ => by dsimp only [Oracle.rhsWith]; try rfl
                        | cons _ _ => rw [checkMatchParams.eq_def] at hcp; cases hcp
                      | cons p0 rest0 ihp =>
                        intro ps1 ws1 envP1 env_p henvP1 hcp hfps hwsz hpt
                        rcases p0 with ⟨fn0, F0⟩
                        cases ps1 with
                        | nil => rw [checkMatchParams.eq_def] at hcp; cases hcp
                        | cons p1 rest1 =>
                          rcases p1 with ⟨fn1, F1⟩
                          rw [checkMatchParams.eq_def] at hcp
                          dsimp only at hcp
                          split_ifs at hcp with hmatch
                          simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
                          rcases hmatch with ⟨_, hcm_F⟩
                          cases ws1 with
                          | nil =>
                            exfalso; apply hpt
                            exact detC_false_of_rhs _ fun qa _ => by dsimp only [Oracle.rhsWith]; try rfl
                          | cons w1 ws1' =>
                            have hcons := not_detC_false_params_cons hO hpt
                            have hfo_F0 := hfps fn0 F0 List.mem_cons_self
                            have hfb_F0 : freeTpsBound (some stps) hG.allBound F0 = true := by
                              simpa [ctorCtx, hG.hctx] using freeTpsBound_of_checkMatchTy cFuel env_p F0 F1 hcm_F
                            have hfree_F0 : ∀ a ∈ freeTpsTy F0, a ∈ stps ∨ lookup_type (env_types env0) a = none := by
                              intro a ha
                              rcases freeTpsBound_all hfb_F0 stps rfl a ha with hin | hout
                              · exact Or.inl hin
                              · have hTB0 := tenvMatchRel_to_tenvBound hO hTMR
                                exact Or.inr (hTB0.2.2.2 a hout)
                            have hfree_erF0 : ∀ a ∈ freeTpsTy (erase F0),
                                a ∈ stps ∨ lookup_type (env_types env0) a = none :=
                              fun a ha => hfree_F0 a (erase_freeTpsTy F0 ha)
                            have hfo_res_F0 : firstOrderTy hG.foSorts
                                (O.resolve (bind_types stps args0 (env_types env0)) F0) = true :=
                              firstOrderTy_resolve_of_all hO hG.foSorts hG.allBound (sizeOf F0 + 1) F0 stps args0
                                (env_types env0) (Nat.lt_succ_self _) hfo_F0 hfb_F0 hfree_F0 hargs_all_fo
                                hlen_args.symm
                            have hchk_F : checkMatchTy { hG.ctx with reqK := flaggedList skFl stps, reqFo := flaggedList sfFl stps }
                                (some stps) cFuel env_p F0 F1 = true := hcm_F
                            have hsub_ck : ∀ a ∈ flaggedList skFl stps, a ∈ flaggedList skFl stps := fun _ h => h
                            have hsub_cfo : ∀ a ∈ flaggedList sfFl stps, a ∈ flaggedList sfFl stps := fun _ h => h
                            have hm_w1 : sizeOf w1 + 1 < m := hwsz w1 List.mem_cons_self
                            have hw_nd : ¬ O.DetC Inox.QEquiv.SQ (.has_type Re.program envP1 w1 F1) false := hcons.1
                            obtain ⟨w0, hVRw⟩ := ihm (sizeOf w1 + 1) hm_w1
                              (sizeOf (bind_types stps args0 (env_types env0)) + 1) (tsz := sizeOf F0 + 1)
                              w1 F0 F1 (.Env (bind_types stps args0 (env_types env0)) []) envP1
                              (some stps) (flaggedList skFl stps) (flaggedList sfFl stps)
                              (flaggedList skFl stps) (flaggedList sfFl stps) cFuel env_p
                              (Nat.lt_succ_self _) (Nat.lt_succ_self _) (Nat.lt_succ_self _)
                              hsub_ck hsub_cfo
                              (by rw [henvP1]; exact hTMR_bind) hchk_F hfo_res_F0 hw_nd
                            have hVRw' : ValRel O hG (erase (O.resolve (bind_types stps (erase_all (O.resolve_all (env_types env0) args0)) []) F0)) w0 w1 := by
                              rw [erase_resolve_bind_types_resolved hO stps args0 (env_types env0) hlen_args.symm F0 hfree_erF0]
                              exact hVRw
                            obtain ⟨ws0', hlt0, hlt1, hVRs⟩ := ihp rest1 ws1' (env_bind envP1 fn1 w1)
                              ((fn0, erase F0) :: env_p) (by cases envP1; exact henvP1) hcp
                              (fun fn' F' hf' => hfps fn' F' (List.mem_cons_of_mem _ hf'))
                              (fun x hx => hwsz x (List.mem_cons_of_mem _ hx)) hcons.2
                            refine ⟨w0 :: ws0', congrArg Nat.succ hlt0, congrArg Nat.succ hlt1, fun i h0 h1 hf => ?_⟩
                            cases i with
                            | zero => exact hVRw'
                            | succ i' =>
                              exact hVRs i' (Nat.lt_of_succ_lt_succ h0) (Nat.lt_of_succ_lt_succ h1)
                                (Nat.lt_of_succ_lt_succ hf)
                    obtain ⟨vs0, hlen0, hlen1, hVRfs⟩ := hdec_ps _ fs0 fs1 vs1
                      (.Env (bind_types stps args1 (env_types env1)) []) [] rfl
                      hcmp
                      hFo_fields hsz hparams_nd
                    have hvtps1_enc : vtps1 = encTys N (erase_all (O.resolve_all (env_types env0) args0)) := by
                      rw [hvtps1]
                      exact erase_all_resolve_encTy_req_of_checkMatchTys hO hG hER hcm_args
                    refine ⟨.ADTV c (erase_all (O.resolve_all (env_types env0) args0)) vs0, ?_⟩
                    rw [ValRel.eq_def]
                    refine ⟨rfl, rfl, hvtps1_enc, stps, inv0, eq0, fs0, hs0_lkp, hc0_lkp, ?_, hlen0, hlen1, hVRfs⟩
                    rw [erase_all_length, resolve_all_length hO, hlen_args]
                  · exfalso; apply hnd
                    exact detC_false_of_rhs _ fun qa _ => by
                      dsimp only [Oracle.rhsWith, Oracle.answer, InputRead.program]; simp [hc1_lkp, hs1_lkp, hvtps1]
                · exfalso; apply hnd
                  exact detC_false_of_rhs _ fun qa _ => by
                    dsimp only [Oracle.rhsWith, Oracle.answer, InputRead.program]; simp [hc1_lkp, hs1_lkp, hs1']
            | _ =>
              exfalso; apply hnd
              exact detC_false_of_rhs _ fun qa _ => by dsimp only [Oracle.rhsWith]; try rfl

end GeneralSimulation

end Inox.BagInput.General

