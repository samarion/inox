/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.PerKnown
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
# Datatypes that hold function values, where functions are partial

The datatypes of `knSorts` have no invariant and no equality of their own, and their fields are type
parameters, datatypes of `knSorts`, tuples of these, and types of `knTy` without type parameters,
which may be function types. At type arguments of `sameTy`, evaluation tells their values apart
(`sameTy_of`), and at type arguments of `typedTy`, Inox types the values of type-checked closures of
them where functions are partial (`typed_of_data`): by induction on the size of the values, as the
datatypes may be recursive.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

variable {O : Oracle} {P : Program}

/-- Types built of datatypes of `knSorts` and tuples from types of `B` without refinements. -/
inductive BuiltB (P : Program) (B : Ty → Prop) : Ty → Prop where
  | base {T : Ty} (h : B T) (he : erasedB T = true) : BuiltB P B T
  | tuple {Ts : List Ty} (h : ∀ T ∈ Ts, BuiltB P B T) : BuiltB P B (.TupleType Ts)
  | adt {s : Id} {tps : List Ty} (hs : s ∈ knSorts (pCs P) (pSs P))
      (har : sortAr (pSs P) s tps.length = true) (h : ∀ T ∈ tps, BuiltB P B T) :
      BuiltB P B (.ADTType s tps)

theorem builtB_erasedB {B : Ty → Prop} {T : Ty} (hB : BuiltB P B T) : erasedB T = true := by
  induction hB with
  | base _ he => exact he
  | tuple _ ih => simp only [erasedB]; exact erasedBs_iff.2 ih
  | adt _ _ _ ih => simp only [erasedB]; exact erasedBs_iff.2 ih

mutual
theorem builtB_dsubst {B : Ty → Prop} (hK : ∀ T, Kn P T → erasedB T = true → B T)
    {σ : Id → Option Ty} {X : List Id} (hσ : ∀ x ∈ X, ∃ U, σ x = some U ∧ BuiltB P B U) :
    ∀ (F : Ty),
    knF (pSs P) (shSorts (pCs P) (pSs P)) (tcvSorts (pCs P) (pSs P)) (knSorts (pCs P) (pSs P)) X F = true →
      BuiltB P B (Inox.TypeSubst.dsubst σ F)
  | .TypeParameter x, h => by
    simp only [knF, decide_eq_true_eq] at h
    obtain ⟨U, h1, h2⟩ := hσ x h
    simpa only [Inox.TypeSubst.dsubst, h1] using h2
  | .ADTType s tps, h => by
    simp only [knF, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Inox.TypeSubst.dsubst]
    exact .adt h.1.1 (by rw [dsubsts_length]; exact h.1.2) (builtBs_dsubst hK hσ tps h.2)
  | .TupleType Ts, h => by
    simp only [knF] at h
    simp only [Inox.TypeSubst.dsubst]
    exact .tuple (builtBs_dsubst hK hσ Ts h)
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h => by
    simp only [knF, Bool.and_eq_true] at h
    rw [dsubst_tpFree _ h.1.1 h.1.2]
    exact .base (hK _ h.2 h.1.2) h.1.2
theorem builtBs_dsubst {B : Ty → Prop} (hK : ∀ T, Kn P T → erasedB T = true → B T)
    {σ : Id → Option Ty} {X : List Id} (hσ : ∀ x ∈ X, ∃ U, σ x = some U ∧ BuiltB P B U) :
    ∀ (Ts : List Ty),
    knFs (pSs P) (shSorts (pCs P) (pSs P)) (tcvSorts (pCs P) (pSs P)) (knSorts (pCs P) (pSs P)) X Ts = true →
      ∀ T ∈ Inox.TypeSubst.dsubsts σ Ts, BuiltB P B T
  | [], _ => by simp [Inox.TypeSubst.dsubsts]
  | T :: Ts, h => by
    simp only [knFs, Bool.and_eq_true] at h
    intro U hU
    simp only [Inox.TypeSubst.dsubsts, List.mem_cons] at hU
    rcases hU with rfl | hU
    · exact builtB_dsubst hK hσ T h.1
    · exact builtBs_dsubst hK hσ Ts h.2 U hU
end

/-- The fields of the datatypes built of datatypes of `knSorts` are built of them too. -/
theorem builtB_fields {B : Ty → Prop} (hK : ∀ T, Kn P T → erasedB T = true → B T) {s c : Id}
    {tps Fs : List Ty} (hs : s ∈ knSorts (pCs P) (pSs P)) (h : ∀ T ∈ tps, BuiltB P B T)
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) : ∀ F ∈ erase_all Fs, BuiltB P B F := by
  have he : erasedBs tps = true := erasedBs_iff.2 fun T hT => builtB_erasedB (h T hT)
  have hF' := hF
  unfold ctorTys at hF'
  split at hF'
  · rename_i c0 s' fs s0 tparams inv eq hc hl
    split at hF'
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨rfl, har⟩ := hcond
      obtain ⟨s1, tparams1, eq1, hl1, hkf⟩ := knS_ctor hs hc
      rw [hl] at hl1
      cases hl1
      obtain ⟨Fs', hFs', -, heq⟩ := knS_fields hs he hc hl har
      rw [hF] at hFs'
      cases hFs'
      rw [heq]
      intro F hm
      obtain ⟨F0, hm0, rfl⟩ := List.mem_map.mp hm
      refine builtB_dsubst hK (X := tparams) (fun x hx => ?_) F0 (hkf F0 hm0)
      rw [Inox.TypeSubst.bindS_bind_types_lookup]
      obtain ⟨U, hU, e⟩ := knLookup_zip_some har hx
      exact ⟨U, e, h U hU⟩
    · cases hF'
  · cases hF'

/-! ## Telling the values apart -/

theorem sameTy_of_builtB {T : Ty} (hB : BuiltB P (fun T => sameTy (pCs P) (pSs P) T = true) T) :
    sameTy (pCs P) (pSs P) T = true := by
  induction hB with
  | base h _ => exact h
  | tuple _ ih => simp only [sameTy]; exact sameTys_iff.2 ih
  | adt hs har hB ih =>
    simp only [sameTy, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact .inr ⟨⟨⟨hs, har⟩, erasedBs_iff.2 fun T hT => builtB_erasedB (hB T hT)⟩, sameTys_iff.2 ih⟩

/-- The fields of a datatype of `knSorts` at erased types of `sameTy` are of `sameTy`. -/
theorem sameTy_fields {s c : Id} {tps Fs : List Ty} (hs : s ∈ knSorts (pCs P) (pSs P))
    (he : erasedBs tps = true) (h : sameTys (pCs P) (pSs P) tps = true)
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) :
    ∀ F ∈ erase_all Fs, sameTy (pCs P) (pSs P) F = true := fun F hm =>
  sameTy_of_builtB (builtB_fields (fun T hk _ => knTy_same T hk) hs
    (fun T hT => .base (sameTys_iff.1 h T hT) (erasedBs_iff.1 he T hT)) hF F hm)

section
variable (hO : O.Sound) (hTW : O.TypingWF P)
include hO hTW

/-- Types of `sameTy` are of `SameTy`, where Inox gives the types of `knTy` exactly to the values of
type-checked closures, with any answers that agree with determination. -/
theorem sameTy_of {qa : Question → Bool} (hqa : O.ConsistentC qa)
    (hk : ∀ U, Kn P U → ∀ v, O.has_type P (.Env [] []) v U = true ↔ TCV O P U v) {T : Ty}
    (h : sameTy (pCs P) (pSs P) T = true) : SameTy (O.withAnswers qa) P T := by
  refine ⟨fun T => sameTy (pCs P) (pSs P) T = true, h, fun T h => ?_⟩
  cases T
  case FunctionType Ts U =>
    simp only [sameTy, Bool.and_eq_true, knTys_iff] at h
    exact .fn (argsTold_with hO hTW hqa h.1 fun T hT => hk T (h.1 T hT)) h.2
  case TupleType Ts =>
    simp only [sameTy, sameTys_iff] at h
    exact .tuple h
  case ADTType s tps =>
    simp only [sameTy, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨⟨⟨hs, -⟩, he⟩, h⟩
    · exact .fo h
    · exact .adt (perSorts_noEq (knSorts_per hs)) fun c Fs hF => sameTy_fields hs he h hF
  all_goals exact .fo (by simpa only [sameTy] using h)

/-! ## Typing the values -/

/-- Inox types the values of type-checked closures of the types built of datatypes of `knSorts`
from types at which it types them, where functions are partial. -/
theorem typed_of_builtB (hP : Inox.Typing.PartialFns P) :
    ∀ (n : Nat) (v : Value) (T : Ty), sizeOf v < n →
      BuiltB P (fun T => ∀ E v, TCV O P T v → O.has_type P (.Env [] E) v T = true) T →
      TCV O P T v → ∀ E, O.has_type P (.Env [] E) v T = true
  | 0, _, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, v, T, hs, hB, h, E => by
    have hK : ∀ T, Kn P T → erasedB T = true →
        ∀ E v, TCV O P T v → O.has_type P (.Env [] E) v T = true :=
      fun T hk _ E v hv => (has_type_kn hO hTW hP T hk E v).2 hv
    have hl : ∀ (Ts : List Ty) (xs : List Value) (E : List Binding), (∀ x ∈ xs, sizeOf x < n) →
        (∀ T ∈ Ts, BuiltB P (fun T => ∀ E v, TCV O P T v → O.has_type P (.Env [] E) v T = true) T) →
        TCVL O P Ts xs → List.Forall₂ (fun v t => O.has_type P (.Env [] E) v t = true) xs Ts := by
      intro Ts xs E hs hT h
      induction xs generalizing Ts with
      | nil => cases h; exact .nil
      | cons x xs ih =>
        cases h with | cons h hr =>
        exact .cons (typed_of_builtB hP n x _ (hs _ (.head _)) (hT _ (.head _)) h E)
          (ih _ (fun y hy => hs y (.tail _ hy)) (fun T hT' => hT T (.tail _ hT')) hr)
    cases hB with
    | base hb _ => exact hb E v h
    | tuple hB =>
      obtain ⟨xs, rfl, hxs⟩ := tcv_tuple h
      refine (Inox.Lowered.has_type_tuple hO hTW).mpr ⟨xs, rfl, hl _ xs E (fun x hx => ?_) hB hxs⟩
      have := List.sizeOf_lt_of_mem hx
      simp only [Value.TupleV.sizeOf_spec] at hs
      omega
    | adt hs' har hB =>
      obtain ⟨c, xs, Fs, rfl, hF, hxs⟩ := tcv_adt h
      have he := erasedBs_iff.2 fun T hT => builtB_erasedB (hB T hT)
      refine (has_type_knS hO hTW hs' har he E _).mpr
        ⟨c, xs, Fs, rfl, hF, hl _ xs [] (fun x hx => ?_) (builtB_fields hK hs' hB hF) hxs⟩
      have := List.sizeOf_lt_of_mem hx
      simp only [Value.ADTV.sizeOf_spec] at hs
      omega

/-- Inox types the values of type-checked closures of a datatype of `knSorts` at erased type
arguments at which it types them, where functions are partial. -/
theorem typed_of_data (hP : Inox.Typing.PartialFns P) {s : Id} {tps : List Ty}
    (hs : s ∈ knSorts (pCs P) (pSs P)) (har : sortAr (pSs P) s tps.length = true)
    (he : erasedBs tps = true)
    (h : ∀ T ∈ tps, ∀ E v, TCV O P T v → O.has_type P (.Env [] E) v T = true) {v : Value}
    (hv : TCV O P (.ADTType s tps) v) (E : List Binding) :
    O.has_type P (.Env [] E) v (.ADTType s tps) = true :=
  typed_of_builtB hO hTW hP (sizeOf v + 1) v _ (Nat.lt_succ_self _)
    (.adt hs har fun T hT => .base (h T hT) (erasedBs_iff.1 he T hT)) hv E

end
end Inox.Joined
