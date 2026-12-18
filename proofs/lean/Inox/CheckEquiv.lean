/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Classes
import Inox.Guarded
import Inox.Intended

/-!
# Equivalent values check alike

Types that match erase alike (`ep_type`), and the type check of closures respects the match of
their lambdas: an expression that matches another, in contexts that give the variables that the
match pairs the same types, has its type (`type_of_pair`), so that equivalent values have one type
as far as the check goes, and check alike at every type (`checks_ev`), as do the closures that
values of function types are (`admissible_ev`).
-/

namespace Inox.QEquiv

open Inox.Semantics Inox.Equivalent

variable {O : Oracle}

/-! ## Matching types erase alike -/

section
variable (hO : O.SoundRest) (tys : List TypeBinding)

/-- Two types erase alike, before and after resolution. -/
def EP (O : Oracle) (tys : List TypeBinding) (t u : Ty) : Prop := erase t = erase u ∧ erase (O.resolve tys t) = erase (O.resolve tys u)

include hO

theorem ep_types : ∀ (ts us : List Ty) (rho ps : List IdPair),
    (∀ t ∈ ts, ∀ rho u ps, pair_type rho t u = some ps → EP O tys t u) →
    pair_types rho ts us = some ps →
    erase_all ts = erase_all us ∧
      erase_all (O.resolve_all tys ts) = erase_all (O.resolve_all tys us)
  | [], [], _, _, _, _ => ⟨rfl, rfl⟩
  | [], _ :: _, _, _, _, h => by simp [pair_types] at h
  | _ :: _, [], _, _, _, h => by simp [pair_types] at h
  | t :: ts, u :: us, rho, ps, ih, h => by
    simp only [pair_types] at h
    obtain ⟨xs, ys, h1, h2, -⟩ := join_some h
    have e1 := ih t List.mem_cons_self rho u xs h1
    have e2 := ep_types ts us rho ys (fun a ha => ih a (List.mem_cons_of_mem _ ha)) h2
    rw [hO.resolve_all tys (t :: ts), hO.resolve_all tys (u :: us)]
    simp only [erase_all]
    exact ⟨by rw [e1.1, e2.1], by rw [e1.2, e2.2]⟩

theorem ep_params : ∀ (ps qs : List Param) (rho xs : List IdPair),
    (∀ x t, Param.Param x t ∈ ps → ∀ rho u ps, pair_type rho t u = some ps → EP O tys t u) →
    pair_params rho ps qs = some xs →
    erase_params ps = erase_params qs ∧
      erase_params (O.resolve_params tys ps) = erase_params (O.resolve_params tys qs)
  | [], [], _, _, _, _ => ⟨rfl, rfl⟩
  | [], _ :: _, _, _, _, h => by simp [pair_params] at h
  | .Param _ _ :: _, [], _, _, _, h => by simp [pair_params] at h
  | .Param x t :: ps, .Param y u :: qs, rho, xs, ih, h => by
    simp only [pair_params] at h
    obtain ⟨as, bs, h1, h2, -⟩ := join_some h
    have e1 := ih x t List.mem_cons_self rho u as h1
    have e2 := ep_params ps qs _ bs (fun a b ha => ih a b (List.mem_cons_of_mem _ ha)) h2
    rw [hO.resolve_params tys (.Param x t :: ps), hO.resolve_params tys (.Param y u :: qs)]
    simp only [erase_params]
    exact ⟨by rw [e1.1, e2.1], by rw [e1.2, e2.2]⟩

theorem ep_all : ∀ s : Nat, ∀ t : Ty, sizeOf t < s →
    ∀ rho u ps, pair_type rho t u = some ps → EP O tys t u := by
  intro s
  induction s with
  | zero => intro t hs; omega
  | succ s ih =>
    intro t hs rho u ps h
    have ihl : ∀ ts : List Ty, sizeOf ts < s + 1 → ∀ t ∈ ts, ∀ rho u ps,
        pair_type rho t u = some ps → EP O tys t u :=
      fun ts hts a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega)
    have ihp : ∀ qs : List Param, sizeOf qs < s + 1 → ∀ x t, Param.Param x t ∈ qs →
        ∀ rho u ps, pair_type rho t u = some ps → EP O tys t u :=
      fun qs hqs x a ha => ih a (by have := param_size ha; omega)
    have hs' := hs
    cases t <;> cases u <;> simp only [pair_type, reduceCtorEq] at h
    all_goals simp only [EP]
    all_goals first
      | exact ⟨rfl, rfl⟩
      | exact ⟨trivial, trivial⟩
      | skip
    case TypeParameter.TypeParameter a b =>
      obtain ⟨hab, -⟩ := pairs_if_some h; simp only [decide_eq_true_eq] at hab; subst hab
      exact ⟨rfl, rfl⟩
    case BVType.BVType a b c d =>
      obtain ⟨_, _, h1, h2, -⟩ := join_some h
      obtain ⟨e1, -⟩ := pairs_if_some h1; obtain ⟨e2, -⟩ := pairs_if_some h2
      simp only [decide_eq_true_eq] at e1 e2; subst e1; subst e2; exact ⟨rfl, rfl⟩
    case FPType.FPType a b c d =>
      obtain ⟨_, _, h1, h2, -⟩ := join_some h
      obtain ⟨e1, -⟩ := pairs_if_some h1; obtain ⟨e2, -⟩ := pairs_if_some h2
      simp only [decide_eq_true_eq] at e1 e2; subst e1; subst e2; exact ⟨rfl, rfl⟩
    case ADTType.ADTType a ts b us =>
      obtain ⟨_, _, h1, h2, -⟩ := join_some h
      obtain ⟨_, _, h3, -, -⟩ := join_some h2
      obtain ⟨e1, -⟩ := pairs_if_some h1; obtain ⟨e2, -⟩ := pairs_if_some h3
      simp only [decide_eq_true_eq] at e1 e2; subst e1; subst e2; exact ⟨rfl, rfl⟩
    case TupleType.TupleType ts us =>
      have e := ep_types hO tys ts us rho ps (ihl ts (by simp at hs'; omega)) h
      simp only [hO.resolve tys (.TupleType ts), hO.resolve tys (.TupleType us), erase]
      exact ⟨by rw [e.1], by rw [e.2]⟩
    case SetType a b =>
      have e := ih a (by simp at hs'; omega) rho b ps h
      simp only [hO.resolve tys (.SetType a), hO.resolve tys (.SetType b), erase]
      exact ⟨by rw [e.1], by rw [e.2]⟩
    case BagType a b =>
      have e := ih a (by simp at hs'; omega) rho b ps h
      simp only [hO.resolve tys (.BagType a), hO.resolve tys (.BagType b), erase]
      exact ⟨by rw [e.1], by rw [e.2]⟩
    case MapType.MapType a c b d =>
      obtain ⟨_, _, h1, h2, -⟩ := join_some h
      have e1 := ih a (by simp at hs'; omega) rho b _ h1
      have e2 := ih c (by simp at hs'; omega) rho d _ h2
      simp only [hO.resolve tys (.MapType a c), hO.resolve tys (.MapType b d), erase]
      exact ⟨by rw [e1.1, e2.1], by rw [e1.2, e2.2]⟩
    case FunctionType.FunctionType ts a us b =>
      obtain ⟨_, _, h1, h2, -⟩ := join_some h
      have e1 := ep_types hO tys ts us rho _ (ihl ts (by simp at hs'; omega)) h1
      have e2 := ih a (by simp at hs'; omega) rho b _ h2
      simp only [hO.resolve tys (.FunctionType ts a), hO.resolve tys (.FunctionType us b), erase]
      exact ⟨by rw [e1.1, e2.1], by rw [e1.2, e2.2]⟩
    case RefinementType.RefinementType x a p y b q =>
      obtain ⟨_, _, h1, -, -⟩ := join_some h
      have e := ih a (by simp at hs'; omega) rho b _ h1
      simp only [hO.resolve tys (.RefinementType x a p), hO.resolve tys (.RefinementType y b q),
        erase]
      exact e
    case PiType.PiType ps1 a ps2 b =>
      obtain ⟨_, _, h1, h2, -⟩ := join_some h
      have e1 := ep_params hO tys ps1 ps2 rho _ (ihp ps1 (by simp at hs'; omega)) h1
      have e2 := ih a (by simp at hs'; omega) _ b _ h2
      simp only [hO.resolve tys (.PiType ps1 a), hO.resolve tys (.PiType ps2 b), erase]
      exact ⟨by rw [e1.1, e2.1], by rw [e1.2, e2.2]⟩
    case SigmaType.SigmaType ps1 a ps2 b =>
      obtain ⟨_, _, h1, h2, -⟩ := join_some h
      have e1 := ep_params hO tys ps1 ps2 rho _ (ihp ps1 (by simp at hs'; omega)) h1
      have e2 := ih a (by simp at hs'; omega) _ b _ h2
      simp only [hO.resolve tys (.SigmaType ps1 a), hO.resolve tys (.SigmaType ps2 b), erase]
      exact ⟨by rw [e1.1, e2.1], by rw [e1.2, e2.2]⟩

theorem ep_type {rho ps : List IdPair} {t u : Ty} (h : pair_type rho t u = some ps) :
    EP O tys t u :=
  ep_all hO tys _ t (Nat.lt_succ_self _) rho u ps h

theorem ep_types' {rho ps : List IdPair} {ts us : List Ty} (h : pair_types rho ts us = some ps) :
    erase_all ts = erase_all us ∧
      erase_all (O.resolve_all tys ts) = erase_all (O.resolve_all tys us) :=
  ep_types hO tys ts us rho ps (fun _ _ _ _ _ h => ep_type hO tys h) h

theorem ep_params' {rho xs : List IdPair} {ps qs : List Param}
    (h : pair_params rho ps qs = some xs) :
    erase_params ps = erase_params qs ∧
      erase_params (O.resolve_params tys ps) = erase_params (O.resolve_params tys qs) :=
  ep_params hO tys ps qs rho xs (fun _ _ _ _ _ _ h => ep_type hO tys h) h
end


/-! ## The substitution of the check reads only the erasure of a type -/

theorem subst_types_append (s : List Param) : ∀ ts us : List Ty,
    subst_types s (append_types ts us) = append_types (subst_types s ts) (subst_types s us)
  | [], _ => by simp [append_types, subst_types]
  | t :: ts, us => by simp [append_types, subst_types, subst_types_append s ts us]

mutual
theorem subst_erase (s : List Param) : ∀ t : Ty, subst_type s (erase t) = subst_type s t
  | .TupleType ts => by simp only [erase, subst_type, subst_erase_all s ts]
  | .SetType u => by simp only [erase, subst_type, subst_erase s u]
  | .BagType u => by simp only [erase, subst_type, subst_erase s u]
  | .MapType u w => by simp only [erase, subst_type, subst_erase s u, subst_erase s w]
  | .FunctionType ts u => by simp only [erase, subst_type, subst_erase_all s ts, subst_erase s u]
  | .ADTType _ ts => by simp only [erase, subst_type, subst_erase_all s ts]
  | .RefinementType _ u _ => by simp only [erase, subst_type]; exact subst_erase s u
  | .PiType ps u => by simp only [erase, subst_type, subst_erase_params s ps, subst_erase s u]
  | .SigmaType ps u => by
    simp only [erase, subst_type, subst_types_append, subst_erase_params s ps, subst_types,
      subst_erase s u]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .PropType => by
    simp only [erase]
theorem subst_erase_all (s : List Param) : ∀ ts : List Ty,
    subst_types s (erase_all ts) = subst_types s ts
  | [] => by simp [erase_all, subst_types]
  | t :: ts => by simp only [erase_all, subst_types, subst_erase s t, subst_erase_all s ts]
theorem subst_erase_params (s : List Param) : ∀ ps : List Param,
    subst_types s (erase_params ps) = subst_params s ps
  | [] => by simp [erase_params, subst_types, subst_params]
  | .Param _ t :: ps => by
    simp only [erase_params, subst_types, subst_params, subst_erase s t, subst_erase_params s ps]
end

theorem erase_params_eq_all : ∀ ps : List Param, erase_params ps = erase_all (param_types ps)
  | [] => by simp [erase_params, erase_all, param_types]
  | .Param _ t :: ps => by simp [erase_params, erase_all, param_types, erase_params_eq_all ps]

/-- Parameters that erase alike have one type in the check. -/
theorem subst_params_eq (s : List Param) {ps qs : List Param} (h : erase_params ps = erase_params qs) :
    subst_types s (param_types ps) = subst_types s (param_types qs) := by
  rw [← subst_erase_all s (param_types ps), ← subst_erase_all s (param_types qs),
    ← erase_params_eq_all, ← erase_params_eq_all, h]

/-! ## Contexts related by a match -/

/-- The contexts give the same types to the variables that `rho` pairs, and to those it leaves
free that are among `ps`. -/
def CRel (rho ps : List IdPair) (c1 c2 : List Param) : Prop :=
  ∀ x y qs, pair_var rho x y = some qs → (∀ q ∈ qs, q ∈ ps) → ctx_type c1 x = ctx_type c2 y

theorem CRel.mono {rho ps ps' : List IdPair} {c1 c2 : List Param} (h : CRel rho ps c1 c2)
    (hs : ∀ q ∈ ps', q ∈ ps) : CRel rho ps' c1 c2 :=
  fun x y qs hq hm => h x y qs hq fun q hq => hs q (hm q hq)

theorem CRel.cons {rho ps : List IdPair} {c1 c2 : List Param} (h : CRel rho ps c1 c2)
    (x y : Id) (t : Ty) : CRel (.IdPair x y :: rho) ps (.Param x t :: c1) (.Param y t :: c2) := by
  intro x' y' qs hq hm
  simp only [pair_var] at hq
  simp only [ctx_type]
  split at hq
  · rename_i hx
    obtain ⟨hy, -⟩ := pairs_if_some hq
    simp only [decide_eq_true_eq] at hy
    subst hx; subst hy
    simp
  · rename_i hx
    split at hq
    · cases hq
    · rename_i hy
      rw [dite_eq_right_iff.2 (fun h' => absurd h' hx), dite_eq_right_iff.2 (fun h' => absurd h' hy)]
      exact h x' y' qs hq hm

theorem CRel.binds {ps0 : List IdPair} : ∀ (ps qs : List Param) (ts : List Ty) {rho : List IdPair}
    {c1 c2 : List Param}, ps.length = qs.length → ts.length = ps.length → CRel rho ps0 c1 c2 →
    CRel (bind_pairs ps qs rho) ps0 (append_params (zip_params (param_ids ps) ts) c1)
      (append_params (zip_params (param_ids qs) ts) c2)
  | [], [], [], _, _, _, _, _, h => by simpa [bind_pairs, param_ids, zip_params, append_params] using h
  | .Param x _ :: ps, .Param y _ :: qs, t :: ts, _, _, _, hl, ht, h => by
    simp only [bind_pairs, param_ids, zip_params, append_params]
    exact CRel.cons (CRel.binds ps qs ts (by simpa using hl) (by simpa using ht) h) x y t
  | [], _ :: _, _, _, _, _, hl, _, _ | _ :: _, [], _, _, _, _, hl, _, _ => by simp at hl
  | [], [], _ :: _, _, _, _, _, ht, _ | _ :: _, _ :: _, [], _, _, _, _, ht, _ => by simp at ht

theorem subst_types_length (s : List Param) : ∀ ts : List Ty, (subst_types s ts).length = ts.length
  | [] => by simp [subst_types]
  | _ :: ts => by simp [subst_types, subst_types_length s ts]

theorem param_types_length : ∀ ps : List Param, (param_types ps).length = ps.length
  | [] => by simp [param_types]
  | .Param _ _ :: ps => by simp [param_types, param_types_length ps]

/-! ## The free variables of matching terms are paired -/

/-- Each variable of `pe` is paired under `pre` with one of `pf`, by pairs among those of the
match `m`, and back. -/
def Cv (pre : List IdPair) (m : Option (List IdPair)) (pe pf : Id → Prop) : Prop :=
  ∀ xs, m = some xs →
    (∀ z, pe z → ∃ w qs, pair_var pre z w = some qs ∧ (∀ q ∈ qs, q ∈ xs) ∧ pf w) ∧
    (∀ w, pf w → ∃ z qs, pair_var pre z w = some qs ∧ (∀ q ∈ qs, q ∈ xs) ∧ pe z)

section Cv
variable {pre : List IdPair} {pe pf : Id → Prop}

theorem Cv.none : Cv pre none pe pf := by intro xs h; cases h

theorem Cv.nil : Cv pre (some []) (fun _ => False) (fun _ => False) :=
  fun _ _ => ⟨fun _ h => h.elim, fun _ h => h.elim⟩

theorem Cv.pairs_if (c : Bool) : Cv pre (pairs_if c) (fun _ => False) (fun _ => False) :=
  fun _ _ => ⟨fun _ h => h.elim, fun _ h => h.elim⟩

theorem Cv.var (x y : Id) : Cv pre (pair_var pre x y) (fun z => z = x) (fun w => w = y) := by
  intro xs h
  exact ⟨fun z hz => ⟨y, xs, hz ▸ h, fun q hq => hq, rfl⟩,
    fun w hw => ⟨x, xs, hw ▸ h, fun q hq => hq, rfl⟩⟩

theorem Cv.iff {m : Option (List IdPair)} {pe' pf' : Id → Prop} (h : Cv pre m pe pf)
    (he : ∀ z, pe' z ↔ pe z) (hf : ∀ w, pf' w ↔ pf w) : Cv pre m pe' pf' := by
  intro xs hx
  obtain ⟨h1, h2⟩ := h xs hx
  refine ⟨fun z hz => ?_, fun w hw => ?_⟩
  · obtain ⟨w, qs, a, b, c⟩ := h1 z ((he z).1 hz); exact ⟨w, qs, a, b, (hf w).2 c⟩
  · obtain ⟨z, qs, a, b, c⟩ := h2 w ((hf w).1 hw); exact ⟨z, qs, a, b, (he z).2 c⟩

theorem Cv.join {a b : Option (List IdPair)} {pa pb fa fb : Id → Prop} (ha : Cv pre a pa fa)
    (hb : Cv pre b pb fb) :
    Cv pre (join_pairs a b) (fun z => pa z ∨ pb z) (fun w => fa w ∨ fb w) := by
  intro ps h
  obtain ⟨xs, ys, rfl, rfl, rfl⟩ := join_some h
  obtain ⟨a1, a2⟩ := ha xs rfl
  obtain ⟨b1, b2⟩ := hb ys rfl
  refine ⟨fun z hz => ?_, fun w hw => ?_⟩
  · rcases hz with hz | hz
    · obtain ⟨w, qs, p, q, r⟩ := a1 z hz
      exact ⟨w, qs, p, fun t ht => List.mem_append_left _ (q t ht), .inl r⟩
    · obtain ⟨w, qs, p, q, r⟩ := b1 z hz
      exact ⟨w, qs, p, fun t ht => List.mem_append_right _ (q t ht), .inr r⟩
  · rcases hw with hw | hw
    · obtain ⟨z, qs, p, q, r⟩ := a2 w hw
      exact ⟨z, qs, p, fun t ht => List.mem_append_left _ (q t ht), .inl r⟩
    · obtain ⟨z, qs, p, q, r⟩ := b2 w hw
      exact ⟨z, qs, p, fun t ht => List.mem_append_right _ (q t ht), .inr r⟩

/-- Out of one binder. -/
theorem Cv.bind {m : Option (List IdPair)} {a b : Id} (h : Cv (.IdPair a b :: pre) m pe pf) :
    Cv pre m (fun z => z ≠ a ∧ pe z) (fun w => w ≠ b ∧ pf w) := by
  intro xs hx
  obtain ⟨h1, h2⟩ := h xs hx
  refine ⟨fun z ⟨hza, hz⟩ => ?_, fun w ⟨hwb, hw⟩ => ?_⟩
  · obtain ⟨w, qs, p, q, r⟩ := h1 z hz
    simp only [pair_var, hza, dite_false] at p
    by_cases hwb : w = b
    · simp [hwb] at p
    · simp only [hwb, dite_false] at p; exact ⟨w, qs, p, q, hwb, r⟩
  · obtain ⟨z, qs, p, q, r⟩ := h2 w hw
    simp only [pair_var] at p
    by_cases hza : z = a
    · simp only [hza, dite_true] at p
      obtain ⟨hc, -⟩ := pairs_if_some p
      simp at hc; exact absurd hc hwb
    · simp only [hza, hwb, dite_false] at p; exact ⟨z, qs, p, q, hza, r⟩

/-- Out of the binders of parameters, all at once. -/
theorem Cv.binds {m : Option (List IdPair)} :
    ∀ (ps qs : List Param) {pre : List IdPair} {pe pf : Id → Prop}, ps.length = qs.length →
      Cv (bind_pairs ps qs pre) m pe pf →
      Cv pre m (fun x => mem_id x (param_ids ps) = false ∧ pe x)
        (fun y => mem_id y (param_ids qs) = false ∧ pf y)
  | [], [], _, _, _, _, h => h.iff (fun x => by simp [param_ids, mem_id])
      (fun y => by simp [param_ids, mem_id])
  | [], _ :: _, _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _ => by simp at hl
  | .Param a _ :: ps, .Param b _ :: qs, _, _, _, hl, h => by
    simp only [bind_pairs] at h
    refine (Cv.binds ps qs (by simpa using hl) h.bind).iff ?_ ?_
    · intro x; simp only [param_ids, mem_id, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      constructor <;> intro h <;> simp_all
    · intro y; simp only [param_ids, mem_id, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      constructor <;> intro h <;> simp_all

/-- Out of the binders of parameters, one after the other. -/
theorem Cv.binds_seq {m : Option (List IdPair)} :
    ∀ (ps qs : List Param) {pre : List IdPair} {pe pf : Id → Prop}, ps.length = qs.length →
      Cv (bind_pairs_seq ps qs pre) m pe pf →
      Cv pre m (fun x => mem_id x (param_ids ps) = false ∧ pe x)
        (fun y => mem_id y (param_ids qs) = false ∧ pf y)
  | [], [], _, _, _, _, h => h.iff (fun x => by simp [param_ids, mem_id])
      (fun y => by simp [param_ids, mem_id])
  | [], _ :: _, _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _ => by simp at hl
  | .Param a _ :: ps, .Param b _ :: qs, _, _, _, hl, h => by
    simp only [bind_pairs_seq] at h
    refine (Cv.binds_seq ps qs (by simpa using hl) h).bind.iff ?_ ?_
    · intro x; simp only [param_ids, mem_id, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      constructor <;> intro h <;> simp_all
    · intro y; simp only [param_ids, mem_id, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      constructor <;> intro h <;> simp_all

/-- A match of parameters, then of what they bind. -/
theorem Cv.join_params {ps qs : List Param} {m : Option (List IdPair)} {pa pb fa fb : Id → Prop}
    (ha : Cv pre (pair_params pre ps qs) pa fa) (hb : ps.length = qs.length → Cv pre m pb fb) :
    Cv pre (join_pairs (pair_params pre ps qs) m) (fun z => pa z ∨ pb z) (fun w => fa w ∨ fb w) := by
  intro zs h
  obtain ⟨xs, ys, h1, _, _⟩ := join_some h
  exact Cv.join ha (hb (pair_params_length h1)) zs h

end Cv

theorem cv_exprs : ∀ (es fs : List Expr) (pre : List IdPair),
    (∀ e ∈ es, ∀ pre f, Cv pre (pair_expr pre e f) (fun x => occurs_free x e = true)
      (fun y => occurs_free y f = true)) →
    Cv pre (pair_exprs pre es fs) (fun x => occurs_free_exprs x es = true)
      (fun y => occurs_free_exprs y fs = true)
  | [], [], _, _ => by
    simp only [pair_exprs]; exact Cv.nil.iff (by simp [occurs_free_exprs]) (by simp [occurs_free_exprs])
  | [], _ :: _, _, _ => by simp only [pair_exprs]; exact Cv.none
  | _ :: _, [], _, _ => by simp only [pair_exprs]; exact Cv.none
  | e :: es, f :: fs, pre, h => by
    simp only [pair_exprs]
    exact (Cv.join (h e List.mem_cons_self pre f)
      (cv_exprs es fs pre fun a ha => h a (List.mem_cons_of_mem _ ha))).iff
      (by simp [occurs_free_exprs]) (by simp [occurs_free_exprs])

theorem cv_entries : ∀ (es fs : List ExprPair) (pre : List IdPair),
    (∀ a b, ExprPair.ExprPair a b ∈ es →
      (∀ pre f, Cv pre (pair_expr pre a f) (fun x => occurs_free x a = true)
        (fun y => occurs_free y f = true)) ∧
      (∀ pre f, Cv pre (pair_expr pre b f) (fun x => occurs_free x b = true)
        (fun y => occurs_free y f = true))) →
    Cv pre (pair_entries pre es fs) (fun x => occurs_free_entries x es = true)
      (fun y => occurs_free_entries y fs = true)
  | [], [], _, _ => by
    simp only [pair_entries]
    exact Cv.nil.iff (by simp [occurs_free_entries]) (by simp [occurs_free_entries])
  | [], _ :: _, _, _ => by simp only [pair_entries]; exact Cv.none
  | .ExprPair _ _ :: _, [], _, _ => by simp only [pair_entries]; exact Cv.none
  | .ExprPair a b :: es, .ExprPair c d :: fs, pre, h => by
    simp only [pair_entries]
    have h1 := h a b List.mem_cons_self
    exact (Cv.join (Cv.join (h1.1 pre c) (h1.2 pre d))
      (cv_entries es fs pre fun a b ha => h a b (List.mem_cons_of_mem _ ha))).iff
      (by simp [occurs_free_entries, or_assoc]) (by simp [occurs_free_entries, or_assoc])

theorem cv_types : ∀ (ts us : List Ty) (pre : List IdPair),
    (∀ t ∈ ts, ∀ pre u, Cv pre (pair_type pre t u) (fun x => occurs_free_type x t = true)
      (fun y => occurs_free_type y u = true)) →
    Cv pre (pair_types pre ts us) (fun x => occurs_free_types x ts = true)
      (fun y => occurs_free_types y us = true)
  | [], [], _, _ => by
    simp only [pair_types]; exact Cv.nil.iff (by simp [occurs_free_types]) (by simp [occurs_free_types])
  | [], _ :: _, _, _ => by simp only [pair_types]; exact Cv.none
  | _ :: _, [], _, _ => by simp only [pair_types]; exact Cv.none
  | t :: ts, u :: us, pre, h => by
    simp only [pair_types]
    exact (Cv.join (h t List.mem_cons_self pre u)
      (cv_types ts us pre fun a ha => h a (List.mem_cons_of_mem _ ha))).iff
      (by simp [occurs_free_types]) (by simp [occurs_free_types])

theorem cv_params : ∀ (ps qs : List Param) (pre : List IdPair),
    (∀ x t, Param.Param x t ∈ ps → ∀ pre u, Cv pre (pair_type pre t u)
      (fun x => occurs_free_type x t = true) (fun y => occurs_free_type y u = true)) →
    Cv pre (pair_params pre ps qs) (fun x => occurs_free_params x ps = true)
      (fun y => occurs_free_params y qs = true)
  | [], [], _, _ => by
    simp only [pair_params]
    exact Cv.nil.iff (by simp [occurs_free_params]) (by simp [occurs_free_params])
  | [], _ :: _, _, _ => by simp only [pair_params]; exact Cv.none
  | .Param _ _ :: _, [], _, _ => by simp only [pair_params]; exact Cv.none
  | .Param x t :: ps, .Param y u :: qs, pre, h => by
    simp only [pair_params]
    exact (Cv.join (h x t List.mem_cons_self pre u)
      (cv_params ps qs (.IdPair x y :: pre)
        (fun x t ha => h x t (List.mem_cons_of_mem _ ha))).bind).iff
      (by simp [occurs_free_params]) (by simp [occurs_free_params])

set_option hygiene false in
/-- The structure of one step of `cv_all`: the subterms are smaller than `s`. -/
macro "cv_auto" : tactic => `(tactic| repeat' (first
  | exact Cv.none
  | exact Cv.nil
  | exact Cv.pairs_if _
  | exact Cv.var _ _
  | apply Cv.join_params
  | apply Cv.join
  | exact ih.1 _ (by omega) _ _
  | exact ih.2 _ (by omega) _ _
  | exact (ih.1 _ (by omega) _ _).bind
  | exact fun hl => Cv.binds _ _ hl (ih.1 _ (by omega) _ _)
  | exact fun hl => Cv.binds _ _ hl (ih.2 _ (by omega) _ _)
  | exact fun hl => Cv.binds_seq _ _ hl (ih.2 _ (by omega) _ _)
  | exact cv_exprs _ _ _ fun a ha => ih.1 a (by have := List.sizeOf_lt_of_mem ha; omega)
  | exact cv_types _ _ _ fun a ha => ih.2 a (by have := List.sizeOf_lt_of_mem ha; omega)
  | exact cv_params _ _ _ fun x t ha => ih.2 t (by have := param_size ha; omega)
  | exact cv_entries _ _ _ fun a b ha =>
      ⟨ih.1 a (by have := pair_size_left ha; omega), ih.1 b (by have := pair_size_left ha; omega)⟩))

/-- One step of `cv_all`: the match, then the free variables. -/
macro "cv_step" : tactic => `(tactic| first
  | exact Cv.none
  | (apply Cv.iff
     · cv_auto
     all_goals intro z
     all_goals simp [occurs_free, occurs_free_type, or_assoc, and_assoc]))

set_option maxHeartbeats 8000000 in
theorem cv_all : ∀ s : Nat,
    (∀ e : Expr, sizeOf e < s → ∀ pre f, Cv pre (pair_expr pre e f)
      (fun x => occurs_free x e = true) (fun y => occurs_free y f = true)) ∧
    (∀ t : Ty, sizeOf t < s → ∀ pre u, Cv pre (pair_type pre t u)
      (fun x => occurs_free_type x t = true) (fun y => occurs_free_type y u = true)) := by
  intro s
  induction s with
  | zero => exact ⟨fun e hs => by omega, fun t hs => by omega⟩
  | succ s ih =>
    constructor
    · intro e hs pre f
      cases e <;> (try simp at hs) <;> unfold pair_expr <;> split <;> cv_step
    · intro t hs pre u
      cases t <;> (try simp at hs) <;> unfold pair_type <;> split <;> cv_step

/-- The free variables of a match are paired by it: under `rho`, with free pairs among those of
the match. -/
theorem cv_expr {rho ps : List IdPair} {e f : Expr} (h : pair_expr rho e f = some ps) :
    (∀ z, occurs_free z e = true → ∃ w qs, pair_var rho z w = some qs ∧ (∀ q ∈ qs, q ∈ ps) ∧
      occurs_free w f = true) ∧
    (∀ w, occurs_free w f = true → ∃ z qs, pair_var rho z w = some qs ∧ (∀ q ∈ qs, q ∈ ps) ∧
      occurs_free z e = true) :=
  (cv_all _).1 e (Nat.lt_succ_self _) rho f ps h

/-! ## The type check respects matches -/

theorem join_iff {a b : Option (List IdPair)} {ps : List IdPair} :
    join_pairs a b = some ps ↔ ∃ xs ys, a = some xs ∧ b = some ys ∧ ps = xs ++ ys :=
  ⟨join_some, by rintro ⟨xs, ys, rfl, rfl, rfl⟩; simp⟩

theorem pairs_if_iff {c : Bool} {ps : List IdPair} : pairs_if c = some ps ↔ c = true ∧ ps = [] :=
  ⟨pairs_if_some, by rintro ⟨rfl, rfl⟩; simp⟩

/-- What a context says of the free variables of an expression, it says of those of a matching
one, in a related context. -/
theorem vars_pair (F : Option Ty → Bool) {rho ps : List IdPair} {e f : Expr} {c1 c2 : List Param}
    (h : pair_expr rho e f = some ps) (hc : CRel rho ps c1 c2) :
    (∀ z, ((!(occurs_free z e)) || F (ctx_type c1 z)) = true) ↔
      (∀ z, ((!(occurs_free z f)) || F (ctx_type c2 z)) = true) := by
  obtain ⟨h1, h2⟩ := cv_expr h
  constructor
  · intro H w
    cases hw : occurs_free w f
    · rfl
    · obtain ⟨z, qs, hp, hq, hz⟩ := h2 w hw
      have := H z
      rw [hz, hc z w qs hp hq] at this
      simpa using this
  · intro H z
    cases hz : occurs_free z e
    · rfl
    · obtain ⟨w, qs, hp, hq, hw⟩ := h1 z hz
      have := H w
      rw [hw, ← hc z w qs hp hq] at this
      simpa using this

theorem ctx_vars_pair {rho ps : List IdPair} {e f : Expr} {c1 c2 : List Param}
    (h : pair_expr rho e f = some ps) (hc : CRel rho ps c1 c2) : ctx_vars c1 e = ctx_vars c2 f := by
  simp only [ctx_vars]
  exact decide_eq_decide.2 (vars_pair (fun o => is_some_type o) h hc)

theorem eq_vars_pair (cs : List Constructor) (ss : List ADTSort) {rho ps : List IdPair}
    {e f : Expr} {c1 c2 : List Param} (h : pair_expr rho e f = some ps) (hc : CRel rho ps c1 c2) :
    eq_vars cs ss c1 e = eq_vars cs ss c2 f := by
  simp only [eq_vars]
  exact decide_eq_decide.2 (vars_pair (fun o => match o with
    | some t => eq_type ss (eq_sorts cs ss) [] t
    | none => false) h hc)

theorem is_error_pair {rho ps : List IdPair} {e f : Expr} (h : pair_expr rho e f = some ps) :
    is_error e = is_error f := by
  cases e <;> unfold pair_expr at h <;> split at h <;> first | rfl | (simp at h; done) | (cases h; rfl)

section
variable (hO : O.SoundRest) (P : Program) (gt : List Instance) (sub : List Param)

/-- A pair of some of the matches is one of all of them. -/
macro "mem_tac" : tactic => `(tactic| first
  | assumption
  | (simp only [List.mem_append, List.nil_append, List.append_nil, List.append_assoc] at *; simp_all))

set_option hygiene false in
open Lean Elab Tactic Meta in
/-- Rewrites the types of the subterms that the hypotheses match, in the contexts `c1` and `c2`. -/
elab "pair_rw" : tactic => withMainContext do
  for ldecl in (← getLCtx) do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    let some (_, lhs, _) := ty.eq? | continue
    let fv ← Term.exprToSyntax (mkFVar ldecl.fvarId)
    if lhs.isAppOfArity ``Inox.Semantics.pair_expr 3 then
      try evalTactic (← `(tactic| simp only [IHE _ (by omega) _ _ _ c1 c2 $fv
        (CRel.mono hc (fun q hq => by mem_tac))])) catch _ => pure ()
      try evalTactic (← `(tactic| simp only [is_error_pair $fv])) catch _ => pure ()
      try evalTactic (← `(tactic| simp only [ctx_vars_pair $fv (CRel.mono hc (fun q hq => by mem_tac))]))
        catch _ => pure ()
      try evalTactic (← `(tactic| simp only [eq_vars_pair _ _ $fv (CRel.mono hc (fun q hq => by mem_tac))]))
        catch _ => pure ()
    else if lhs.isAppOfArity ``Inox.Semantics.pair_var 3 then
      try evalTactic (← `(tactic| simp only [hc _ _ _ $fv (fun q hq => by mem_tac)])) catch _ => pure ()
    else if lhs.isAppOfArity ``Inox.Semantics.pair_exprs 3 then
      try evalTactic (← `(tactic| simp only [IHL _ (by omega) _ _ $fv c1 c2
        (CRel.mono hc (fun q hq => by mem_tac))])) catch _ => pure ()
    else if lhs.isAppOfArity ``Inox.Semantics.pair_entries 3 then
      try evalTactic (← `(tactic| simp only [IHP _ (by omega) _ _ $fv c1 c2
        (CRel.mono hc (fun q hq => by mem_tac))])) catch _ => pure ()

include hO in
set_option maxHeartbeats 8000000 in
/-- Matching expressions have one type, in contexts that give the variables that the match pairs
the same types. -/
theorem type_of_pair_all : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ f rho ps c1 c2,
    pair_expr rho e f = some ps → CRel rho ps c1 c2 →
      type_of P gt sub c1 e = type_of P gt sub c2 f := by
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s IHE =>
    intro e hs f rho ps c1 c2 h hc
    have IHL : ∀ es : List Expr, sizeOf es < s → ∀ fs xs, pair_exprs rho es fs = some xs →
        ∀ c1 c2, CRel rho xs c1 c2 → type_of_list P gt sub c1 es = type_of_list P gt sub c2 fs := by
      intro es
      induction es with
      | nil =>
        intro _ fs xs h c1 c2 _
        cases fs
        · simp [type_of_list]
        · simp [pair_exprs] at h
      | cons a es ihl =>
        intro hes fs xs h c1 c2 hc
        cases fs with
        | nil => simp [pair_exprs] at h
        | cons b fs =>
          simp only [pair_exprs, join_iff] at h
          obtain ⟨xs1, ys1, h1, h2, rfl⟩ := h
          simp only [List.cons.sizeOf_spec] at hes
          simp only [type_of_list,
            IHE a (by omega) b rho xs1 c1 c2 h1 (hc.mono fun q hq => by simp [hq]),
            ihl (by omega) fs ys1 h2 c1 c2 (hc.mono fun q hq => by simp [hq])]
    have IHP : ∀ es : List ExprPair, sizeOf es < s → ∀ fs xs, pair_entries rho es fs = some xs →
        ∀ c1 c2, CRel rho xs c1 c2 → ∀ k v,
          type_of_pairs P gt sub c1 k v es = type_of_pairs P gt sub c2 k v fs := by
      intro es
      induction es with
      | nil =>
        intro _ fs xs h c1 c2 _ k v
        cases fs
        · simp [type_of_pairs]
        · simp [pair_entries] at h
      | cons p es ihp =>
        intro hes fs xs h c1 c2 hc k v
        obtain ⟨a, b⟩ := p
        cases fs with
        | nil => simp [pair_entries] at h
        | cons q fs =>
          obtain ⟨a', b'⟩ := q
          simp only [pair_entries, join_iff] at h
          obtain ⟨xs1, ys1, ⟨xa, xb, ha, hb, rfl⟩, h2, rfl⟩ := h
          simp only [List.cons.sizeOf_spec, ExprPair.ExprPair.sizeOf_spec] at hes
          simp only [type_of_pairs,
            IHE a (by omega) a' rho xa c1 c2 ha (hc.mono fun q hq => by simp [hq]),
            IHE b (by omega) b' rho xb c1 c2 hb (hc.mono fun q hq => by simp [hq]),
            ihp (by omega) fs ys1 h2 c1 c2 (hc.mono fun q hq => by simp [hq]) k v]
    have h0 := h
    cases e <;> (try simp at hs) <;> unfold pair_expr at h <;> (try split at h) <;> (try (cases h; done))
    all_goals (try simp only [join_iff, pairs_if_iff, decide_eq_true_eq, Option.some.injEq] at h)
    all_goals (try casesm* ∃ _, _, _ ∧ _)
    all_goals (try subst_vars)
    all_goals unfold type_of
    all_goals (try dsimp only)
    all_goals pair_rw
    all_goals first
      | rfl
      | (rw [IHP _ (by omega) _ _ ‹pair_entries _ _ _ = some _› c1 c2
          (CRel.mono hc fun q hq => List.mem_append_left _ hq)])
      | (split
         · rename_i t _
           exact IHE _ (by omega) _ _ _ _ _ ‹pair_expr (IdPair.IdPair _ _ :: _) _ _ = some _›
             (CRel.cons (CRel.mono hc fun q hq => List.mem_append_right _ hq) _ _ t)
         · rfl)
      | (rw [subst_params_eq sub (ep_params' hO [] ‹pair_params _ _ _ = some _›).1,
            IHE _ (by omega) _ _ _ _ _ ‹pair_expr (bind_pairs _ _ _) _ _ = some _›
              (CRel.binds _ _ _ (pair_params_length ‹pair_params _ _ _ = some _›)
                (by simp [subst_types_length, param_types_length,
                  pair_params_length ‹pair_params _ _ _ = some _›])
                (CRel.mono hc fun q hq => List.mem_append_right _ hq))])

end

end Inox.QEquiv
