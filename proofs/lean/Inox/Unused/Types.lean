/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Unused.Values

/-!
# The types that evaluation makes

A value holds the types of its type arguments, resolved in the environment and without their
refinements. If a type of the program is of `RD` where its type parameters are bound to types of
`RD`, then so is the type that a value holds.
-/

namespace Inox.Unused
open Inox.Semantics

variable {C : Reach}

mutual
theorem RE_mono {δ δ' : Id → Prop} (hd : ∀ x, δ x → δ' x) : ∀ e : Expr, RE C δ e → RE C δ' e
  | e, h => by
    cases e <;> simp only [RE] at h ⊢
    case Application f es => exact ⟨RE_mono hd f h.1, REs_mono hd es h.2⟩
    case Lambda ps b => exact ⟨RE_mono hd b h.1, fun hx => RDps_mono hd ps (h.2 hx)⟩
    case Forall ps b => exact ⟨RE_mono hd b h.1, RDps_mono hd ps h.2⟩
    case UninterpretedCall f tps es => exact ⟨h.1, REs_mono hd es h.2⟩
    case FunctionInvocation f tps es => exact ⟨h.1, RDat_mono hd tps h.2.1, REs_mono hd es h.2.2⟩
    case ADT c tps es => exact ⟨h.1, RDat_mono hd tps h.2.1, REs_mono hd es h.2.2⟩
    case FiniteMap es d t u => exact ⟨REp_mono hd es h.1, RE_mono hd d h.2⟩
    all_goals first
      | exact RE_mono hd _ h
      | exact ⟨RE_mono hd _ h.1, RE_mono hd _ h.2⟩
      | exact ⟨RE_mono hd _ h.1, RE_mono hd _ h.2.1, RE_mono hd _ h.2.2⟩
      | exact ⟨RE_mono hd _ h.1, RE_mono hd _ h.2.1, h.2.2⟩
      | exact ⟨RE_mono hd _ h.1, RE_mono hd _ h.2.1, RE_mono hd _ h.2.2.1, RE_mono hd _ h.2.2.2⟩
      | exact REs_mono hd _ h
      | exact REp_mono hd _ h
theorem REs_mono {δ δ' : Id → Prop} (hd : ∀ x, δ x → δ' x) : ∀ es : List Expr,
    REs C δ es → REs C δ' es
  | [], _ => by rw [REs]; trivial
  | e :: es, h => by simp only [REs] at h ⊢; exact ⟨RE_mono hd e h.1, REs_mono hd es h.2⟩
theorem REp_mono {δ δ' : Id → Prop} (hd : ∀ x, δ x → δ' x) : ∀ es : List ExprPair,
    REp C δ es → REp C δ' es
  | [], _ => by rw [REp]; trivial
  | .ExprPair a b :: es, h => by
    simp only [REp] at h ⊢; exact ⟨RE_mono hd a h.1, RE_mono hd b h.2.1, REp_mono hd es h.2.2⟩
theorem RD_mono {δ δ' : Id → Prop} (hd : ∀ x, δ x → δ' x) : ∀ t : Ty, RD C δ t → RD C δ' t
  | t, h => by
    cases t <;> simp only [RD] at h ⊢
    case TypeParameter x => exact hd x h
    case TupleType ts => exact RDs_mono hd ts h
    case SetType t => exact RD_mono hd t h
    case BagType t => exact RD_mono hd t h
    case MapType t u => exact ⟨RD_mono hd t h.1, RD_mono hd u h.2⟩
    case ADTType s ts => exact ⟨h.1, RDat_mono hd ts h.2⟩
    case RefinementType x t p => exact ⟨RD_mono hd t h.1, RE_mono hd p h.2⟩
    case SigmaType ps t => exact ⟨RDps_mono hd ps h.1, RD_mono hd t h.2⟩
theorem RDs_mono {δ δ' : Id → Prop} (hd : ∀ x, δ x → δ' x) : ∀ ts : List Ty,
    RDs C δ ts → RDs C δ' ts
  | [], _ => by rw [RDs]; trivial
  | t :: ts, h => by simp only [RDs] at h ⊢; exact ⟨RD_mono hd t h.1, RDs_mono hd ts h.2⟩
theorem RDps_mono {δ δ' : Id → Prop} (hd : ∀ x, δ x → δ' x) : ∀ ps : List Param,
    RDps C δ ps → RDps C δ' ps
  | [], _ => by rw [RDps]; trivial
  | .Param x t :: ps, h => by
    simp only [RDps] at h ⊢; exact ⟨RD_mono hd t h.1, RDps_mono hd ps h.2⟩
theorem RDat_mono {δ δ' : Id → Prop} (hd : ∀ x, δ x → δ' x) : ∀ (ts : List Ty) {dom : Nat → Prop},
    RDat C δ dom ts → RDat C δ' dom ts
  | [], _, _ => by rw [RDat]; trivial
  | t :: ts, _, h => by
    simp only [RDat] at h ⊢; exact ⟨fun h0 => RD_mono hd t (h.1 h0), RDat_mono hd ts h.2⟩
end

/-- Fewer type arguments have to be types of `RD`. -/
theorem RDat.dom {δ : Id → Prop} {ts : List Ty} {dom dom' : Nat → Prop} (h : RDat C δ dom ts)
    (hd : ∀ i, dom' i → dom i) : RDat C δ dom' ts :=
  RDat_iff.2 fun i t hi h' => RDat_iff.1 h i t hi (hd i h')

/-! ## Resolved types -/

theorem resolve_all_getElem {O : Oracle} (hO : O.SoundRest) {tys : List TypeBinding} :
    ∀ {ts : List Ty} {i : Nat}, (O.resolve_all tys ts)[i]? = ts[i]?.map (O.resolve tys)
  | [], i => by rw [hO.resolve_all]; simp
  | t :: ts, i => by
    rw [hO.resolve_all]
    cases i with
    | zero => simp
    | succ i => simpa using resolve_all_getElem hO (ts := ts) (i := i)

theorem erase_all_getElem : ∀ {ts : List Ty} {i : Nat}, (erase_all ts)[i]? = ts[i]?.map erase
  | [], i => by simp [erase_all]
  | t :: ts, i => by
    rw [erase_all]
    cases i with
    | zero => simp
    | succ i => simpa using erase_all_getElem (ts := ts) (i := i)

/-- The type of a type parameter that is bound is resolved in the environment of the binding. -/
theorem RD_resolve {O : Oracle} (hO : O.SoundRest) : ∀ (n : Nat) (tys : List TypeBinding),
    (∀ t, sizeOf tys + sizeOf t < n → RD C (TyOk C tys) t → RD C (fun _ => True) (O.resolve tys t)) ∧
    (∀ ts, sizeOf tys + sizeOf ts < n → RDs C (TyOk C tys) ts →
      RDs C (fun _ => True) (O.resolve_all tys ts)) ∧
    (∀ ps, sizeOf tys + sizeOf ps < n → RDps C (TyOk C tys) ps →
      RDps C (fun _ => True) (O.resolve_params tys ps)) ∧
    (∀ ts, sizeOf tys + sizeOf ts < n → ∀ dom, RDat C (TyOk C tys) dom ts →
      RDat C (fun _ => True) dom (O.resolve_all tys ts)) := by
  intro n
  induction n with
  | zero => intro _; exact ⟨fun _ h => absurd h (by omega), fun _ h => absurd h (by omega),
      fun _ h => absurd h (by omega), fun _ h => absurd h (by omega)⟩
  | succ n ih =>
    intro tys
    refine ⟨fun t hs h => ?_, fun ts hs h => ?_, fun ps hs h => ?_, fun ts hs dom h => ?_⟩
    · rw [hO.resolve]
      cases t <;> simp only [RD] at h ⊢ <;> simp at hs
      case TypeParameter x =>
        cases hl : lookup_type tys x with
        | none => simp only [RD]
        | some b =>
          obtain ⟨a, u, uenv⟩ := b
          have := lookup_type_sizeOf hl
          exact (ih uenv).1 u (by omega) ((tyOk_some hl).1 h)
      case TupleType ts => exact (ih tys).2.1 ts (by omega) h
      case SetType t => exact (ih tys).1 t (by omega) h
      case BagType t => exact (ih tys).1 t (by omega) h
      case MapType t u => exact ⟨(ih tys).1 t (by omega) h.1, (ih tys).1 u (by omega) h.2⟩
      case ADTType s ts => exact ⟨h.1, (ih tys).2.2.2 ts (by omega) _ h.2⟩
      case RefinementType x t p =>
        exact ⟨(ih tys).1 t (by omega) h.1, RE_mono (fun _ _ => trivial) p h.2⟩
      case SigmaType ps t =>
        exact ⟨(ih tys).2.2.1 ps (by omega) h.1, (ih tys).1 t (by omega) h.2⟩
    · rw [hO.resolve_all]
      cases ts <;> simp only [RDs] at h ⊢; simp at hs
      exact ⟨(ih tys).1 _ (by omega) h.1, (ih tys).2.1 _ (by omega) h.2⟩
    · rw [hO.resolve_params]
      cases ps with
      | nil => simp only [RDps]
      | cons p ps =>
        obtain ⟨x, t⟩ := p
        simp only [RDps] at h ⊢; simp at hs
        exact ⟨(ih tys).1 _ (by omega) h.1, (ih tys).2.2.1 _ (by omega) h.2⟩
    · rw [hO.resolve_all]
      cases ts <;> simp only [RDat] at h ⊢; simp at hs
      exact ⟨fun h0 => (ih tys).1 _ (by omega) (h.1 h0), (ih tys).2.2.2 _ (by omega) _ h.2⟩

/-! ## Types without their refinements -/

theorem RDs_append {δ : Id → Prop} : ∀ {ts us : List Ty}, RDs C δ ts → RDs C δ us →
    RDs C δ (append_types ts us)
  | [], us, _, h => by rwa [append_types]
  | t :: ts, us, ht, h => by
    simp only [append_types, RDs] at ht ⊢; exact ⟨ht.1, RDs_append ht.2 h⟩

mutual
theorem RD_erase {δ : Id → Prop} : ∀ t : Ty, RD C δ t → RD C δ (erase t)
  | t, h => by
    cases t <;> simp only [RD, erase] at h ⊢
    case TypeParameter x => exact h
    case TupleType ts => exact RDs_erase ts h
    case SetType t => exact RD_erase t h
    case BagType t => exact RD_erase t h
    case MapType t u => exact ⟨RD_erase t h.1, RD_erase u h.2⟩
    case ADTType s ts => exact ⟨h.1, RDat_erase ts h.2⟩
    case RefinementType x t p => exact RD_erase t h.1
    case SigmaType ps t =>
      exact RDs_append (RDps_erase ps h.1) (by simp only [RDs]; exact ⟨RD_erase t h.2, trivial⟩)
theorem RDs_erase {δ : Id → Prop} : ∀ ts : List Ty, RDs C δ ts → RDs C δ (erase_all ts)
  | [], _ => by rw [erase_all, RDs]; trivial
  | t :: ts, h => by simp only [erase_all, RDs] at h ⊢; exact ⟨RD_erase t h.1, RDs_erase ts h.2⟩
theorem RDps_erase {δ : Id → Prop} : ∀ ps : List Param, RDps C δ ps → RDs C δ (erase_params ps)
  | [], _ => by rw [erase_params, RDs]; trivial
  | .Param x t :: ps, h => by
    simp only [erase_params, RDs, RDps] at h ⊢; exact ⟨RD_erase t h.1, RDps_erase ps h.2⟩
theorem RDat_erase {δ : Id → Prop} : ∀ (ts : List Ty) {dom : Nat → Prop},
    RDat C δ dom ts → RDat C δ dom (erase_all ts)
  | [], _, _ => by rw [erase_all, RDat]; trivial
  | t :: ts, _, h => by
    simp only [erase_all, RDat] at h ⊢; exact ⟨fun h0 => RD_erase t (h.1 h0), RDat_erase ts h.2⟩
end

/-- The type arguments that a constructor stores. -/
theorem RDat_stored {O : Oracle} (hO : O.SoundRest) {tys : List TypeBinding} {ts : List Ty}
    {dom : Nat → Prop} (h : RDat C (TyOk C tys) dom ts) :
    RDat C (fun _ => True) dom (erase_all (O.resolve_all tys ts)) :=
  RDat_erase _ ((RD_resolve hO _ tys).2.2.2 ts (Nat.lt_succ_self _) dom h)

end Inox.Unused
