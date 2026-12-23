/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Certify.BuiltLink
import Inox.Certify.PartClauses

/-!
# The quotients inside of the variables of a link

The values of the variables of the query that come from the input are what those of the input are lowered
to: a construction of a quotient in one, at any depth, is that of the representative of its class, and so
its own class. `partVars` gives these variables, and `quotClasses_parts` proves of the fields of their
values what `partX_holds` (`Inox/Certify/PartClauses.lean`) needs.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Certify (PartOf)

/-- The constructors of the instances of `es` that are lowered to the same constructor are of the same
instance. -/
def instsApart (R : InputRead) (L : Link) (es : List Id) : Bool :=
  let tab := (quotTab R L).filter fun e => es.contains e.2.2.1
  tab.all fun e => tab.all fun e' => e.2.2.1 == e'.2.2.1 || L.ctorAt R e.1 e.2.1 != L.ctorAt R e'.1 e'.2.1

/-- The variables of the query that are those of the input, of kinds of `es`. -/
def partVars (R : InputRead) (L : Link) (es : List Id) : List Id :=
  if instsApart R L es then
    R.vars.filterMap fun (x, _) => match L.ctx R x with
      | some (.Variable y, k) => if repKind es.contains k then some y else none
      | _ => none
  else []

theorem partVars_interps (R : InputRead) (is : List Interpretation) (L : Link) (es : List Id) :
    partVars { R with interps := is } L es = partVars R L es := by
  have h : instsApart { R with interps := is } L es = instsApart R L es := rfl
  simp only [partVars, h, ctx_interps]

section
variable [FunTyping] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {Q : Quots} {es : List Id}
  {F : Value → Prop}

/-- The value `w` is what one of the input of a kind of `es` is lowered to. -/
def LowInst (O : Oracle) (R : InputRead) (L : Link) (es : List Id) (F : Value → Prop) (w : Value) : Prop :=
  ∃ k u, repKind es.contains k = true ∧ Has (L.sig R).kinds (linkVals (cmpSorts R.program) O R L es F) k u ∧
    VK (L.sig R).cmap (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program)) k u w
      (linkCT O (linkCd O R.program) R L)

omit [FunTyping] in
/-- A construction that a value of the input is lowered to is of one of a datatype. -/
theorem lowOf_data {c : Id} {us : List Value} (h : LowInst O R L es F (.ADTV c [] us)) :
    ∃ s u, es.contains s = true ∧
      Has (L.sig R).kinds (linkVals (cmpSorts R.program) O R L es F) (.data s) u ∧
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
  have hrep : Has (L.sig R).kinds (linkVals (cmpSorts R.program) O R L es F) (.tuple ks)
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

/-- The fields of a value that one of the input is lowered to are such values too. -/
theorem lowOf_part (H : QuotBase (cmpSorts R.program) O R r L Q es F) {v : Value} {T : Ty}
    (h : LowInst O R L es F v) (hT : HasV (dataOf r) v T) {w : Value} {U : Ty}
    (hw : PartOf (dataOf r) v T w U) : LowInst O R L es F w ∧ HasV (dataOf r) w U := by
  induction hw with
  | self => exact ⟨h, hT⟩
  | field _ hc hw hf ih =>
    refine ⟨lowOf_field H ih.1 hw, ?_⟩
    obtain ⟨c', vs, d', i', fs', e, hc', -, hvs⟩ := hasV_data ih.2
    cases e
    cases hc.symm.trans hc'
    exact Inox.Bridge.forall₂_getElem? hvs hw (by simp [hf])

/-- **The quotients inside of the values of the variables of the input are their own classes.** -/
theorem quotClasses_parts {vs' : List Value} {Own : Value → Ty → Prop}
    (H : QuotCtx (cmpSorts R.program) O R r L Q es F Own vs')
    {q : Inox.Certify.ClassSig} (h : q ∈ quotClasses R r L Q es) {bs' : List Binding}
    (hbs : bind_all ((queryVars r).map Prod.fst) vs' = .Ok bs') {y : Id} (hy : y ∈ partVars R L es)
    {T : Ty} {v w : Value} (hv : lookup_var bs' y = .Ok v) (hT : HasV (dataOf r) v T)
    (hw : PartOf (dataOf r) v T w (.ADTType q.d [])) :
    Inox.Certify.ClassOf (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) q w w := by
  obtain ⟨bs, bs1, e1, hE, -⟩ := H.vars
  rw [hbs] at e1; cases e1
  unfold partVars at hy
  split at hy
  swap
  · cases hy
  next hap =>
  obtain ⟨⟨x, T0⟩, -, hy⟩ := List.mem_filterMap.mp hy
  dsimp only at hy
  split at hy <;> try cases hy
  next y' k hx =>
  split at hy <;> cases hy
  next hk =>
  obtain ⟨u, -, hu, v', hv', h0⟩ := hE x _ _ hx
  have h0 := h0 0 (Int.le_refl _)
  rw [fevalA] at h0
  cases hv.symm.trans h0
  obtain ⟨hl, hwT⟩ := lowOf_part H.toQuotBase ⟨k, u, hk, hu, hv'⟩ hT hw
  obtain ⟨W, hW, e, he⟩ := quotClasses_mem h
  obtain ⟨c, θ, s, k, f, kr, -, h1, h2, h3, -, -, h5, h6, h7, h8, -, -, -, -, h13, -, -⟩ := classAt_spec he
  obtain ⟨c', us, d, i, fs, rfl, hc', hd, -⟩ := hasV_data hwT
  obtain ⟨hm, p, hp, rfl⟩ := findCtor_mem hc'
  obtain ⟨s', u, hs', hu, hvk⟩ := lowOf_data hl
  -- the instance is that of the quotient, as its constructor is lowered to that of the quotient
  obtain rfl : s' = s := by
    obtain ⟨c1, tps, vs, c2, tps', tps0, ks, us', rfl, e, k1, k2, -⟩ := vk_data_inv hvk
    cases e
    have := List.all_eq_true.mp (List.all_eq_true.mp hap (c1, tps0, s', ks)
      (List.mem_filter.mpr ⟨quotTab_in R L _ _ _ _ k2, hs'⟩)) (c, θ, s, [k])
      (List.mem_filter.mpr ⟨quotTab_in R L _ _ _ _ h1, h7⟩)
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at this
    refine this.resolve_right fun hne => hne ?_
    rw [h2, ← h13 d hm hd p hp]
    exact k1
  exact quotClasses_low H.toQuotBase h1 h2 h3 h5 h6 h7 h8 h13 hu hvk hwT

end

end Inox.Joined
