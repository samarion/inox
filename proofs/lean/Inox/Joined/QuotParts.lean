/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.QuotTypes
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The parts of what the values of the input are lowered to

A value of a kind of the kept instances `es` is lowered to one whose parts are what values of such kinds
are lowered to (`LowInst`): the fields of a construction (`lowOf_field`), of the representative of its
class where it is of a quotient, the components of a tuple (`lowOf_comp`), and the elements of a set
(`lowOf_elem`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered

/-- The constructors of the instances of `es` that are lowered to the same constructor are of the same
instance. -/
def instsApart (R : InputRead) (L : Link) (es : List Id) : Bool :=
  let tab := (quotTab R L).filter fun e => es.contains e.2.2.1
  tab.all fun e => tab.all fun e' => e.2.2.1 == e'.2.2.1 || L.ctorAt R e.1 e.2.1 != L.ctorAt R e'.1 e'.2.1

/-- The values of the kind `k` are lowered to ones whose fields are values of kinds of `es`: those of such
a kind, and tuples of them that are lowered to a datatype whose constructor is of none of `es`. -/
def partKind (R : InputRead) (L : Link) (es : List Id) : LK → Bool
  | .tupd c ks => ks.all (repKind es.contains) &&
      (quotTab R L).all fun e => !es.contains e.2.2.1 || L.ctorAt R e.1 e.2.1 != some c
  | k => repKind es.contains k

section
variable [FunTyping] [ByResults] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {Q : Quots} {es : List Id}
  {F : Value → Prop}

/-- The value `w` is what one of the input of a kind of `es` is lowered to. -/
def LowInst (O : Oracle) (R : InputRead) (L : Link) (es : List Id) (F : Value → Prop) (w : Value) : Prop :=
  ∃ k u, repKind es.contains k = true ∧ Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) k u ∧
    VK (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) k u w
      (linkCT O (linkCd O R.program) R L)

omit [FunTyping] in
/-- A construction that a value of the input is lowered to is of one of a datatype. -/
theorem lowOf_data {c : Id} {us : List Value} (h : LowInst O R L es F (.ADTV c [] us)) :
    ∃ s u, es.contains s = true ∧
      Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) (.data s) u ∧
      VK (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) (.data s) u
        (.ADTV c [] us) (linkCT O (linkCd O R.program) R L) := by
  obtain ⟨k, u, hk, hu, hv⟩ := h
  cases k with
  | data s => exact ⟨s, u, hk, hu, hv⟩
  | int | bool | real | str | bv =>
    unfold VK at hv
    obtain ⟨h1, rfl⟩ := hv
    simp at h1
  | tuple => cases u <;> simp [VK] at hv
  | mset => cases u <;> simp [VK] at hv
  | _ => simp [repKind] at hk

/-- The fields of a construction that a value of the input is lowered to are ones of its fields, or of
those of the representative of its class. -/
theorem lowOf_field (H : QuotBase (cmpSorts R.program) O R r L Q es F) {c : Id} {us : List Value}
    (h : LowInst O R L es F (.ADTV c [] us)) {j : Nat} {w : Value} (hw : us[j]? = some w) :
    LowInst O R L es F w := by
  obtain ⟨s, u, hs, hu, hv⟩ := lowOf_data h
  obtain ⟨c1, tps, vs, c', tps', tps0, ks, vs', rfl, e, k1, k2, hvs⟩ := vk_data_inv hv
  cases e
  have hB := H.hyps.kinds.eqOk
  obtain ⟨ks1, hc1⟩ : ∃ ks, (L.sig R).cmap.kinds c1 tps = some (s, ks) := by
    cases hu with | data hc _ _ => exact ⟨_, hc⟩
  obtain rfl : tps0 = tps := (hB _ _ _ _ k2 hs).2.symm.trans (hB _ _ _ _ hc1 hs).2
  -- the fields that are lowered are of their kinds
  have hrep : Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) (.tuple ks)
      (.TupleV ((linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)).rep c1 tps0 vs)) := by
    rw [H.hyps.rep]
    cases hf : sort_equality R.program c1 with
    | none =>
      rw [chosenRep_own hf]
      cases hu with | data hc h _ => cases k2.symm.trans hc; exact h
    | some f =>
      obtain ⟨y, -, e2, e3, -⟩ := chosen_spec H.hyps.sound H.hyps.kinds H.hyps.reps H.hyps.laws hs hf hu
      rw [e2]
      cases e3 with | data hc h _ => cases k2.symm.trans hc; exact h
  generalize (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)).rep c1 tps0 vs = xs at hrep hvs
  have hks := (hB _ _ _ _ k2 hs).1
  clear hu hv h k1 k2 hc1
  induction ks generalizing xs us j with
  | nil => cases xs <;> cases us <;> first | exact hvs.elim | simp at hw
  | cons k ks ih =>
    cases hrep with
    | tupleCons h1 h2 =>
    simp only [List.all_cons, Bool.and_eq_true] at hks
    cases us with
    | nil => exact hvs.elim
    | cons u us =>
      cases j with
      | zero =>
        cases hw
        exact ⟨k, _, hks.1, h1, hvs.1⟩
      | succ j => exact ih (us := us) (j := j) hw _ h2 hvs.2 hks.2

omit [FunTyping] in
/-- The components of a tuple that a value of the input is lowered to are ones of its components. -/
theorem lowOf_comp {us : List Value} (h : LowInst O R L es F (.TupleV us)) {j : Nat} {w : Value}
    (hw : us[j]? = some w) : LowInst O R L es F w := by
  obtain ⟨k, u, hk, hu, hv⟩ := h
  obtain ⟨ks, rfl⟩ : ∃ ks, k = .tuple ks := by
    cases k with
    | tuple ks => exact ⟨ks, rfl⟩
    | data s =>
      obtain ⟨c1, tps, vs, c', tps', tps0, ks, vs', rfl, e, -⟩ := vk_data_inv hv
      cases e
    | int | bool | real | str | bv =>
      unfold VK at hv
      obtain ⟨h1, rfl⟩ := hv
      simp at h1
    | mset => cases u <;> simp [VK] at hv
    | _ => simp [repKind] at hk
  rw [repKind_tuple] at hk
  obtain ⟨xs, rfl⟩ : ∃ xs, u = .TupleV xs := by
    cases u <;> first | exact ⟨_, rfl⟩ | (simp [VK] at hv)
  replace h := hu
  clear hu
  simp only [VK] at hv
  induction ks generalizing xs us j with
  | nil => cases xs <;> cases us <;> first | exact hv.elim | simp at hw
  | cons k ks ih =>
    cases h with
    | tupleCons h1 h2 =>
    simp only [List.all_cons, Bool.and_eq_true] at hk
    cases us with
    | nil => exact hv.elim
    | cons u us =>
      cases j with
      | zero =>
        cases hw
        exact ⟨k, _, hk.1, h1, hv.1⟩
      | succ j => exact ih (us := us) (j := j) hw hk.2 _ hv.2 h2

omit [ByResults] in
/-- The component of a tuple is of its type. -/
theorem hasV_comp {D : List Data} {us : List Value} {Ts : List Ty} (h : HasV D (.TupleV us) (.TupleType Ts))
    {j : Nat} {w : Value} (hw : us[j]? = some w) {U : Ty} (hU : Ts[j]? = some U) : HasV D w U := by
  obtain ⟨vs, e, hvs⟩ := hasV_tuple h
  cases e
  exact Inox.Bridge.forall₂_getElem? hvs hw hU

omit [ByResults] in
/-- The field of a construction is of its type. -/
theorem hasV_field {D : List Data} {c : Id} {us : List Value} {n : Id}
    (h : HasV D (.ADTV c [] us) (.ADTType n []))
    {d : Data} {i : Nat} {fs : List (Id × Ty)} (hc : findCtor D c = some (d, i, fs)) {j : Nat} {w : Value}
    (hw : us[j]? = some w) {f : Id × Ty} (hf : fs[j]? = some f) : HasV D w f.2 := by
  obtain ⟨c', vs, d', i', fs', e, hc', -, hvs⟩ := hasV_data h
  cases e
  cases hc.symm.trans hc'
  exact Inox.Bridge.forall₂_getElem? hvs hw (by simp [hf])

/-- The fields of a value that one of the input is lowered to are such values too. -/
theorem lowOf_part (H : QuotBase (cmpSorts R.program) O R r L Q es F) {v : Value} {T : Ty}
    (h : LowInst O R L es F v) (hT : HasV (dataOf r) v T) {w : Value} {U : Ty}
    (hw : PartOf (dataOf r) v T w U) : LowInst O R L es F w ∧ HasV (dataOf r) w U := by
  induction hw with
  | self => exact ⟨h, hT⟩
  | field _ hc hw hf ih =>
    exact ⟨lowOf_field H ih.1 hw, hasV_field ih.2 hc hw hf⟩
  | comp _ hw hU ih => exact ⟨lowOf_comp ih.1 hw, hasV_comp ih.2 hw hU⟩

omit [FunTyping] in
/-- The fields of a tuple of values of the input that is lowered to a construction are such values. -/
theorem lowOf_tupd {c c' : Id} {ks : List LK} {u : Value} {tps : List Ty} {us : List Value}
    (hk : ks.all (repKind es.contains) = true)
    (hu : Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) (.tupd c ks) u)
    (hv : VK (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) (.tupd c ks) u
      (.ADTV c' tps us) (linkCT O (linkCd O R.program) R L)) {j : Nat} {w : Value} (hw : us[j]? = some w) :
    LowInst O R L es F w := by
  cases hu with | tupd h =>
  rename_i xs
  replace hv := hv.2
  induction ks generalizing xs us j with
  | nil => cases xs <;> cases us <;> first | exact hv.elim | simp at hw
  | cons k ks ih =>
    cases h with
    | tupleCons h1 h2 =>
    simp only [List.all_cons, Bool.and_eq_true] at hk
    cases us with
    | nil => exact hv.elim
    | cons u us =>
      cases j with
      | zero =>
        cases hw
        exact ⟨k, _, hk.1, h1, hv.1⟩
      | succ j => exact ih (us := us) (j := j) hk.2 hw h2 hv.2

omit [FunTyping] in
/-- A tuple of values of the input is lowered to a construction. -/
theorem vk_tupd_adt {c : Id} {ks : List LK} {u v : Value}
    (hv : VK (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) (.tupd c ks) u v
      (linkCT O (linkCd O R.program) R L)) : ∃ tps us, v = .ADTV c tps us := by
  cases u <;> cases v <;> first | exact ⟨_, _, by rw [hv.1]⟩ | (simp [VK] at hv)

/-- A part of a tuple of values of the input that is lowered to a construction is the construction, or
such a value. -/
theorem lowOf_tupdPart (H : QuotBase (cmpSorts R.program) O R r L Q es F) {c : Id} {ks : List LK} {u : Value}
    {v : Value} {T : Ty} (hk : ks.all (repKind es.contains) = true)
    (hu : Has (L.sig R).kinds (quotVals (cmpSorts R.program) O R L es F) (.tupd c ks) u)
    (hv : VK (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) (.tupd c ks) u v
      (linkCT O (linkCd O R.program) R L))
    (hT : HasV (dataOf r) v T) {w : Value} {U : Ty} (hw : PartOf (dataOf r) v T w U) :
    (w = v ∧ U = T) ∨ LowInst O R L es F w ∧ HasV (dataOf r) w U := by
  induction hw with
  | self => exact .inl ⟨rfl, rfl⟩
  | field _ hc hw hf ih =>
    rcases ih with ⟨e1, e2⟩ | ih
    · subst e1 e2
      exact .inr ⟨lowOf_tupd hk hu hv hw, hasV_field hT hc hw hf⟩
    · exact .inr ⟨lowOf_field H ih.1 hw, hasV_field ih.2 hc hw hf⟩
  | comp _ hw hU ih =>
    rcases ih with ⟨e1, -⟩ | ih
    · obtain ⟨tps, us, rfl⟩ := vk_tupd_adt hv
      cases e1
    · exact .inr ⟨lowOf_comp ih.1 hw, hasV_comp ih.2 hw hU⟩

omit [FunTyping] in
/-- The elements of a set that a value of the input is lowered to are ones of its elements. -/
theorem lowOf_elem {B : Ty} {xs : List Value} (h : LowInst O R L es F (.SetV B xs)) :
    ∀ x ∈ xs, LowInst O R L es F x := by
  obtain ⟨k, u, hk, hu, hv⟩ := h
  cases k with
  | mset A e =>
    simp only [repKind] at hk
    cases hu with
    | mset hh _ _ =>
      unfold VK at hv
      intro x hx
      obtain ⟨w, hw, hwx⟩ := hv.2 x hx
      exact ⟨e, w, hk, hh w hw, hwx⟩
  | data s =>
    obtain ⟨c1, tps, vs, c', tps', tps0, ks, vs', rfl, e, -⟩ := vk_data_inv hv
    cases e
  | int | bool | real | str | bv =>
    unfold VK at hv
    obtain ⟨h1, rfl⟩ := hv
    simp at h1
  | tuple => cases u <;> simp [VK] at hv
  | _ => simp [repKind] at hk

end

end Inox.Joined
