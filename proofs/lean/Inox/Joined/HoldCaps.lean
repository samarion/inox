/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.HeldIn
public import Inox.Joined.HoldArgs
public import Inox.Joined.QuotCaps
public import Inox.Quotient.CapDeep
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
# Captured values that hold both function values and values of quotients

A closure captures a value of a datatype of `HoldData` by the value where the members of the classes of the quotients that
it holds are the chosen ones (`capDeep`). Its function values stay as they are. The value that is captured is then of the
type of the other, related to itself as an argument, and holds the same function values (`hold_cap_self`), and two values of
one lowering are captured by values of one class (`hold_cap_same`): these have the same chosen members, and function values
of one class.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Quotient (HasE ArgRel ArgFn FieldRel FieldRels cmpT capDeep capDeeps mayRep noInvCtor isCap isCaps capFlagT capFlagTs)

/-- The function values in the components and the fields of the value satisfy `C`. -/
def ClosIn (C : Value → Prop) (w : Value) : Prop := ∀ ps b e, ValPart w (.ClosureV ps b e) → C (.ClosureV ps b e)

theorem valPart_inv {w y : Value} (h : ValPart w y) : y = w ∨
    (∃ vs x, w = .TupleV vs ∧ x ∈ vs ∧ ValPart x y) ∨ ∃ c tps vs x, w = .ADTV c tps vs ∧ x ∈ vs ∧ ValPart x y := by
  induction h with
  | refl => exact .inl rfl
  | comp h hy ih =>
    rcases ih with e | ⟨vs, x, e, hx, h⟩ | ⟨c, tps, vs, x, e, hx, h⟩
    · exact .inr (.inl ⟨_, _, e.symm, hy, .refl⟩)
    · exact .inr (.inl ⟨vs, x, e, hx, .comp h hy⟩)
    · exact .inr (.inr ⟨c, tps, vs, x, e, hx, .comp h hy⟩)
  | field h hy ih =>
    rcases ih with e | ⟨vs, x, e, hx, h⟩ | ⟨c, tps, vs, x, e, hx, h⟩
    · exact .inr (.inr ⟨_, _, _, _, e.symm, hy, .refl⟩)
    · exact .inr (.inl ⟨vs, x, e, hx, .field h hy⟩)
    · exact .inr (.inr ⟨c, tps, vs, x, e, hx, .field h hy⟩)

theorem closIn_tuple {C : Value → Prop} {vs : List Value} (h : ∀ x ∈ vs, ClosIn C x) : ClosIn C (.TupleV vs) :=
  fun ps b e hp => by
    rcases valPart_inv hp with e | ⟨_, x, e, hx, hp⟩ | ⟨_, _, _, _, e, -⟩
    · cases e
    · cases e; exact h x hx ps b _ hp
    · cases e

theorem closIn_adt {C : Value → Prop} {c : Id} {tps : List Ty} {vs : List Value} (h : ∀ x ∈ vs, ClosIn C x) :
    ClosIn C (.ADTV c tps vs) := fun ps b e hp => by
  rcases valPart_inv hp with e | ⟨_, _, e, -⟩ | ⟨_, _, _, x, e, hx, hp⟩
  · cases e
  · cases e
  · cases e; exact h x hx ps b _ hp

/-- The closures in the components and the fields of the value are those of `cd`, and it holds closures only that these
hold. -/
def CodedIn (cd : Id → Value → Prop) (w : Value) : Prop :=
  ClosIn (fun u => ∃ g, cd g u) w ∧ ∀ C : List Param → Expr → Prop, (∀ g u, cd g u → DeepBy C u) → DeepBy C w

theorem heldIn_part {r y : Value} (h : ValPart r y) : HeldIn r y := by
  induction h with
  | refl => exact .refl _
  | comp _ hy ih => exact ih.trans (.tuple hy (.refl _))
  | field _ hy ih => exact ih.trans (.adt hy (.refl _))

theorem codedIn_foV {cd : Id → Value → Prop} {w : Value} (h : FoV w) : CodedIn cd w :=
  ⟨fun ps b e hp => by
    cases foV_heldIn (heldIn_part hp) h with
    | prim h => simp [Inox.Encoded.IsPrim] at h, fun _ _ => deepBy_foV h⟩

theorem codedIn_code {cd : Id → Value → Prop} {g : Id} {w : Value} (h : cd g w) (hc : ∃ ps b e, w = .ClosureV ps b e) :
    CodedIn cd w := by
  refine ⟨fun ps b e hp => ?_, fun C hC => hC g w h⟩
  obtain ⟨_, _, _, rfl⟩ := hc
  rcases valPart_inv hp with e | ⟨_, _, e, -⟩ | ⟨_, _, _, _, e, -⟩ <;> cases e
  exact ⟨g, h⟩

theorem codedIn_tuple {cd : Id → Value → Prop} {vs : List Value} (h : ∀ x ∈ vs, CodedIn cd x) : CodedIn cd (.TupleV vs) :=
  ⟨closIn_tuple fun x hx => (h x hx).1, fun C hC => deepBy_tuple fun x hx => (h x hx).2 C hC⟩

theorem codedIn_adt {cd : Id → Value → Prop} {c : Id} {tps : List Ty} {vs : List Value} (h : ∀ x ∈ vs, CodedIn cd x) :
    CodedIn cd (.ADTV c tps vs) :=
  ⟨closIn_adt fun x hx => (h x hx).1, fun C hC ps b e hh => by
    cases hh with
    | adt hx hh => exact (h _ hx).2 C hC ps b e hh⟩

mutual
/-- The kind has no tuples of `hardK` in tuples, but where `t` holds. -/
def tupOkK (Mc : Id → Bool) (t : Bool) : LK → Bool
  | .tuple ks => !hardKs Mc ks || t && tupOkKs Mc t ks
  | _ => true
/-- `tupOkK` of each kind. -/
def tupOkKs (Mc : Id → Bool) (t : Bool) : List LK → Bool
  | [] => true
  | k :: ks => tupOkK Mc t k && tupOkKs Mc t ks
end

mutual
theorem hardK_mono {Mc Mc' : Id → Bool} (hM : ∀ s, Mc' s = true → Mc s = true) : ∀ {k : LK}, hardK Mc' k = true →
    hardK Mc k = true
  | .code _, _ => rfl
  | .data s, h => hM s h
  | .tuple _, h => hardKs_mono hM h
  | .int, h | .bool, h | .prim, h | .any, h | .wrap _, h | .mset _ _, h | .mmap _ _ _ _, h
  | .bv _ _, h | .char, h | .real, h | .unit, h | .sbv _, h | .fn _ _, h
  | .fp _ _, h | .rm, h | .str, h | .tupd _ _, h | .truth, h => by simp [hardK] at h
theorem hardKs_mono {Mc Mc' : Id → Bool} (hM : ∀ s, Mc' s = true → Mc s = true) : ∀ {ks : List LK}, hardKs Mc' ks = true →
    hardKs Mc ks = true
  | [], h => by simp [hardKs] at h
  | _ :: _, h => by
    simp only [hardKs, Bool.or_eq_true] at h ⊢
    exact h.imp (hardK_mono hM) (hardKs_mono hM)
end

section
variable {t : Bool} {O : Oracle} {Ps : Program} {K : CMap} {C : Codes} {CT : DCodes} {Cd : Vals} {D : List Data}
  {S : List Id} {τc : Id → Ty} {τ : LK → Ty} {B : LK → Bool} {Mc : Id → Bool} {Rep : Id → List Ty → Value → Prop}

/-- The datatypes `Mc'` among those of `HoldData`, whose fields are of these and of the kinds `B'`. -/
theorem HoldData.sub (H : HoldData Ps K C D S τc τ B Mc) {B' : LK → Bool} {Mc' : Id → Bool}
    (hM : ∀ s, Mc' s = true → Mc s = true)
    (hF : ∀ c tps s ks, K.kinds c tps = some (s, ks) → Mc' s = true → ks.all (holdFieldB Ps τc Mc' B') = true) :
    HoldData Ps K C D S τc τ B' Mc' where
  ty c tps s ks hk hs := H.ty c tps s ks hk (hM s hs)
  cmp s hs := H.cmp s (hM s hs)
  fields := hF
  rep c tps s ks hk hs := H.rep c tps s ks hk (hM s hs)
  targs c tps tps' s ks ks' h1 h2 hs := H.targs c tps tps' s ks ks' h1 h2 (hM s hs)
  inj := H.inj
  low c tps s ks c' hk hs := H.low c tps s ks c' hk (hM s hs)
  code := H.code
  tup ks hk := H.tup ks (hardKs_mono hM hk)

/-- What the values of the kinds `B` are captured by, where `q` replaces them: values of the types of the kinds, which the
program compares, related to themselves, without function values. -/
structure HoldCap (O : Oracle) (Ps : Program) (K : CMap) (Cd : Vals) (τ : LK → Ty) (B : LK → Bool)
    (Rep : Id → List Ty → Value → Prop) (q : Value → Value) : Prop where
  cmp : ∀ k, B k = true → cmpT (Inox.Quotient.cmpSorts Ps) false (τ k) = true
  self : ∀ k v, B k = true → Has K.kinds Cd k v → TCV O Ps (τ k) (q v) ∧ ArgRel O Ps Rep (τ k) (q v) (q v) ∧
    FoV (q v)

/-- The replacement `q` gives values of the kinds `B` of one lowering values of one class. -/
def HoldOne (O : Oracle) (Ps : Program) (K : CMap) (C : Codes) (CT : DCodes) (Cd : Vals) (τ : LK → Ty) (B : LK → Bool)
    [ByResults] (q : Value → Value) : Prop :=
  ∀ k a b v1 v2, B k = true → Has K.kinds Cd k a → Has K.kinds Cd k b → VK K C k a v1 CT → VK K C k b v2 CT →
    canonD v1 = canonD v2 → CSame O Ps (τ k) (q a) (q b)

/-- Closures capture the datatypes of `Mc` field by field, and the tuples in their fields component by component where `t`
holds: these may not be representations of quotients, and have no invariants. -/
structure HoldDeep (Ps : Program) (K : CMap) (Mc : Id → Bool) (t : Bool) : Prop where
  data : ∀ c tps s ks, K.kinds c tps = some (s, ks) → Mc s = true →
    noInvCtor Ps c = true ∧ mayRep Ps (.ADTV c [] []) = false ∧ tupOkKs Mc t ks = true
  tup : t = true → mayRep Ps (.TupleV []) = false

theorem HoldDeep.adt (h : HoldDeep Ps K Mc t) {r : Value → Value} {c s : Id} {tps : List Ty} {ks : List LK}
    (hk : K.kinds c tps = some (s, ks)) (hm : Mc s = true) (hse : sort_equality Ps c = none) (xs : List Value) :
    capDeep Ps r (.ADTV c tps xs) = .ADTV c tps (xs.map (capDeep Ps r)) := by
  obtain ⟨h1, h2, -⟩ := h.data _ _ _ _ hk hm
  rw [Inox.Quotient.mayRep_adt [] tps [] xs] at h2
  simp only [capDeep, hse, h1, h2, Inox.Quotient.capDeeps_eq, Option.isSome_none, Bool.false_eq_true, ite_false,
    Bool.not_false, Bool.and_self, ite_true]

theorem HoldDeep.tuple (h : HoldDeep Ps K Mc t) {r : Value → Value} {ks : List LK} (hm : hardKs Mc ks = true)
    (hk : tupOkK Mc t (.tuple ks) = true) (xs : List Value) :
    capDeep Ps r (.TupleV xs) = .TupleV (xs.map (capDeep Ps r)) ∧ tupOkKs Mc t ks = true := by
  simp only [tupOkK, hm, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hk
  have h2 := h.tup hk.1
  rw [Inox.Quotient.mayRep_tuple [] xs] at h2
  simp only [capDeep, h2, Inox.Quotient.capDeeps_eq, Bool.false_eq_true, ite_false, true_and]
  exact hk.2

/-- **Captured values of the kinds of `HoldData` are of the types of the kinds, related to themselves field by field, and
have function values of `Cd` only.** -/
theorem hold_cap_self (H : HoldData Ps K C D S τc τ B Mc) {r : Value → Value} (Hd : HoldDeep Ps K Mc t)
    (hB : HoldCap O Ps K Cd τ B Rep (capDeep Ps r)) (hc : HoldCodes O Ps Cd τc Rep)
    (hcl : ∀ g w, Cd.code g w → ∃ ps b e, w = .ClosureV ps b e) {k : LK} {v : Value} (h : Has K.kinds Cd k v) :
    (holdFieldB Ps τc Mc B k = true → tupOkK Mc t k = true → TCV O Ps (τ k) (capDeep Ps r v) ∧
      FieldRel O Ps Rep (ArgFn O Ps Rep) (τ k) (capDeep Ps r v) (capDeep Ps r v) ∧
        CodedIn Cd.code (capDeep Ps r v)) ∧
    ∀ ks vs, k = .tuple ks → v = .TupleV vs → ks.all (holdFieldB Ps τc Mc B) = true → tupOkKs Mc t ks = true →
      TCVL O Ps (ks.map τ) (vs.map (capDeep Ps r)) ∧
        FieldRels O Ps Rep (ArgFn O Ps Rep) (ks.map τ) (vs.map (capDeep Ps r)) (vs.map (capDeep Ps r)) ∧
          ∀ x ∈ vs, CodedIn Cd.code (capDeep Ps r x) := by
  have base : ∀ {k v}, Has K.kinds Cd k v → B k = true → TCV O Ps (τ k) (capDeep Ps r v) ∧
      FieldRel O Ps Rep (ArgFn O Ps Rep) (τ k) (capDeep Ps r v) (capDeep Ps r v) ∧
        CodedIn Cd.code (capDeep Ps r v) := fun h hk =>
    have ⟨h1, h2, h3⟩ := hB.self _ _ hk h
    ⟨h1, fieldRel_cmp (hB.cmp _ hk) h2, codedIn_foV h3⟩
  have h0 := h
  induction h with
  | @code g w hw =>
    refine ⟨fun hk _ => ?_, fun _ _ h => by cases h⟩
    obtain ⟨ps, b, e, rfl⟩ := hcl g w hw
    rw [H.code]
    exact ⟨(hc g _ hw).1, fieldRel_code hk (hc g _ hw).2, codedIn_code hw ⟨_, _, _, rfl⟩⟩
  | tupleNil =>
    exact ⟨fun hk _ => base h0 (holdFieldB_soft (by simp [hardKs]) hk),
      fun ks vs e1 e2 _ _ => by cases e1; cases e2; exact ⟨.nil, .nil, fun _ h => by cases h⟩⟩
  | @tupleCons k ks v vs hv hvs ih ihr =>
    refine and_of_second (fun ks' vs' e1 e2 hk ht => ?_) fun H2 hk ht => ?_
    swap
    · by_cases hm : hardKs Mc (k :: ks) = true
      · have hk := holdFieldB_hard hm hk
        obtain ⟨e, ht⟩ := Hd.tuple (r := r) hm ht (v :: vs)
        have a := H2 _ _ rfl rfl hk ht
        rw [H.tup _ hm, e]
        exact ⟨.tuple a.1, .tuple (H.hards hm hk) a.2.1, codedIn_tuple fun x hx => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          exact a.2.2 y hy⟩
      · exact base h0 (holdFieldB_soft hm hk)
    cases e1; cases e2
    simp only [List.all_cons, tupOkKs, Bool.and_eq_true] at hk ht
    have a := (ih hv).1 hk.1 ht.1
    have b := (ihr hvs).2 _ _ rfl rfl hk.2 ht.2
    refine ⟨.cons a.1 b.1, .cons a.2.1 b.2.1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact a.2.2
    · exact b.2.2 x hx
  | @data s c tps ks xs hk0 hxs _ ih =>
    refine ⟨fun hk _ => ?_, fun _ _ h => by cases h⟩
    simp only [holdFieldB, Bool.or_eq_true] at hk
    by_cases hm : Mc s = true
    · obtain ⟨s', Fs, hδ, hF, hFs, hft, heq, hcs, hse⟩ := H.ty _ _ _ _ hk0 hm
      obtain ⟨_, _, hδ', hnc⟩ := H.cmp s hm
      rw [hδ] at hδ'
      obtain ⟨rfl, rfl⟩ := Ty.ADTType.inj hδ'
      have b := (ih hxs).2 ks xs rfl rfl (H.fields _ _ _ _ hk0 hm) (Hd.data _ _ _ _ hk0 hm).2.2
      rw [hδ, Hd.adt hk0 hm hse]
      exact ⟨.adt hF (hFs ▸ b.1) (by simp [heq]) rfl, .data hnc hcs hse hft b.2.1, codedIn_adt fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact b.2.2 y hy⟩
    · exact base h0 (hk.resolve_left hm)
  | int _ | bool _ | prim _ | any _ | wrap _ | mset _ _ _ _ _ | mmap _ _ _ _ _ _ _ _ _ _ | bv _ | char _ | unit
  | real _ | sbv _ | fn _ | fp _ _ | rm _ | str _ | tupd _ _ | truth _ _ =>
    exact ⟨fun hk _ => base h0 hk, fun _ _ h => by cases h⟩

/-- **Values of the kinds of `HoldData` of one lowering are captured by values of one class.** -/
theorem hold_cap_same [ByResults] [EvalAdmits (.admitted O Ps) Ps] (off : ¬ByResults.on)
    (H : HoldData Ps K C D S τc τ B Mc) {r : Value → Value} (Hd : HoldDeep Ps K Mc t)
    (hB : HoldOne O Ps K C CT Cd τ B (capDeep Ps r)) (hcl : ∀ g w, Cd.code g w → ∃ ps b e, w = .ClosureV ps b e)
    (hcm : ∀ g a b v', Has K.kinds Cd (.code g) a → Has K.kinds Cd (.code g) b → VK K C (.code g) a v' CT →
      VK K C (.code g) b v' CT → CSame O Ps (τc g) a b) {k : LK} {a : Value} (ha : Has K.kinds Cd k a) :
    (holdFieldB Ps τc Mc B k = true → tupOkK Mc t k = true → ∀ {b v1 v2 : Value}, Has K.kinds Cd k b → VK K C k a v1 CT →
      VK K C k b v2 CT → canonD v1 = canonD v2 → CSame O Ps (τ k) (capDeep Ps r a) (capDeep Ps r b)) ∧
    ∀ ks as, k = .tuple ks → a = .TupleV as → ks.all (holdFieldB Ps τc Mc B) = true → tupOkKs Mc t ks = true →
      ∀ {bs vs1 vs2 : List Value}, Has K.kinds Cd (.tuple ks) (.TupleV bs) → VKs K C ks as vs1 CT → VKs K C ks bs vs2 CT →
        canonDs vs1 = canonDs vs2 →
        RelTs (CSame O Ps) (ks.map τ) (as.map (capDeep Ps r)) (bs.map (capDeep Ps r)) := by
  have base : ∀ {k a b v1 v2}, Has K.kinds Cd k a → B k = true → Has K.kinds Cd k b → VK K C k a v1 CT → VK K C k b v2 CT →
      canonD v1 = canonD v2 →
      CSame O Ps (τ k) (capDeep Ps r a) (capDeep Ps r b) := fun ha hk hb h1 h2 h3 => hB _ _ _ _ _ hk ha hb h1 h2 h3
  have h0 := ha
  induction ha with
  | @code g w hw =>
    refine ⟨fun hk _ b v1 v2 hb h1 h2 h3 => ?_, fun _ _ h => by cases h⟩
    obtain ⟨_, _, _, _, _, _, rfl, -⟩ := vk_code_clo h1
    obtain ⟨_, _, _, _, _, _, rfl, -⟩ := vk_code_clo h2
    obtain rfl : _ = _ := by simpa [canonD] using h3
    have hs := hcm _ _ _ _ (.code hw) hb h1 h2
    cases hb with | code hb =>
    obtain ⟨_, _, _, rfl⟩ := hcl g _ hw
    obtain ⟨_, _, _, rfl⟩ := hcl g _ hb
    rw [H.code]
    exact hs
  | tupleNil =>
    refine ⟨fun hk _ b v1 v2 hb h1 h2 h3 => base h0 (holdFieldB_soft (by simp [hardKs]) hk) hb h1 h2 h3,
      fun ks as e1 e2 _ _ bs vs1 vs2 hb _ _ _ => ?_⟩
    cases e1; cases e2; cases hb
    exact trivial
  | @tupleCons k ks v vs hv hvs ih ihr =>
    refine and_of_second (fun ks' as e1 e2 hk ht bs vs1 vs2 hb h1 h2 h3 => ?_) fun H2 hk ht b v1 v2 hb h1 h2 h3 => ?_
    swap
    · by_cases hm : hardKs Mc (k :: ks) = true
      · have hk := holdFieldB_hard hm hk
        obtain ⟨bs, rfl⟩ := has_tuple_inv hb
        obtain ⟨vs1, rfl, h1⟩ := vk_tuple_inv h1
        obtain ⟨vs2, rfl, h2⟩ := vk_tuple_inv h2
        have h3 : canonDs vs1 = canonDs vs2 := by simpa only [canonD, Value.TupleV.injEq] using h3
        obtain ⟨e1, ht'⟩ := Hd.tuple (r := r) hm ht (v :: vs)
        rw [H.tup _ hm, e1, (Hd.tuple (r := r) hm ht bs).1]
        exact csame_tuple (H2 _ _ rfl rfl hk ht' hb h1 h2 h3)
      · exact base h0 (holdFieldB_soft hm hk) hb h1 h2 h3
    cases e1; cases e2
    simp only [List.all_cons, tupOkKs, Bool.and_eq_true] at hk ht
    cases hb with
    | tupleCons hb hbs =>
      match vs1, vs2, h1, h2, h3 with
      | _ :: _, _ :: _, h1, h2, h3 =>
        simp only [VKs] at h1 h2
        simp only [canonDs, List.cons.injEq] at h3
        exact ⟨(ih hv).1 hk.1 ht.1 hb h1.1 h2.1 h3.1, (ihr hvs).2 _ _ rfl rfl hk.2 ht.2 hbs h1.2 h2.2 h3.2⟩
      | [], _, h1, _, _ => simp [VKs] at h1
      | _ :: _, [], _, h2, _ => simp [VKs] at h2
  | @data s c tps ks xs hk0 hxs _ ih =>
    refine ⟨fun hk _ b v1 v2 hb h1 h2 h3 => ?_, fun _ _ h => by cases h⟩
    simp only [holdFieldB, Bool.or_eq_true] at hk
    by_cases hm : Mc s = true
    · cases hb with
      | @data _ d tps2 ks2 ys hk2 hys _ =>
      obtain ⟨c1, t1, xs', rfl, hc1, hx⟩ := vk_hold_data H hk0 hm h1
      obtain ⟨c2, t2, ys', rfl, hc2, hy⟩ := vk_hold_data H hk2 hm h2
      simp only [canonD, Value.ADTV.injEq] at h3
      obtain ⟨rfl, -, h3⟩ := h3
      obtain rfl := H.inj _ _ _ _ _ hc1 hc2
      obtain rfl := H.targs _ _ _ _ _ _ hk0 hk2 hm
      rw [hk0] at hk2
      cases hk2
      have d2 := (ih hxs).2 ks xs rfl rfl (H.fields _ _ _ _ hk0 hm) (Hd.data _ _ _ _ hk0 hm).2.2 hys hx hy h3
      obtain ⟨s', Fs, hδ, hF, hFs, hft, heq, hcs, hse⟩ := H.ty _ _ _ _ hk0 hm
      rw [hδ, Hd.adt hk0 hm hse, Hd.adt hk0 hm hse]
      exact csame_adt hF heq (fun on => absurd on off) (hFs ▸ d2)
    · exact base h0 (hk.resolve_left hm) hb h1 h2 h3
  | int _ | bool _ | prim _ | any _ | wrap _ | mset _ _ _ _ _ | mmap _ _ _ _ _ _ _ _ _ _ | bv _ | char _ | unit
  | real _ | sbv _ | fn _ | fp _ _ | rm _ | str _ | tupd _ _ | truth _ _ =>
    exact ⟨fun hk _ b v1 v2 hb h1 h2 h3 => base h0 hk hb h1 h2 h3, fun _ _ h => by cases h⟩

/-- The values of the kinds whose types have quotients are those that closures capture by the members of classes. -/
theorem hold_isCap (H : HoldData Ps K C D S τc τ B Mc)
    (hB : ∀ k v, B k = true → Has K.kinds Cd k v → capFlagT Ps (τ k) = true → isCap Ps v = true) {k : LK} {v : Value}
    (h : Has K.kinds Cd k v) :
    (holdFieldB Ps τc Mc B k = true → capFlagT Ps (τ k) = true → isCap Ps v = true) ∧
    ∀ ks vs, k = .tuple ks → v = .TupleV vs → ks.all (holdFieldB Ps τc Mc B) = true → capFlagTs Ps (ks.map τ) = true →
      isCaps Ps vs = true := by
  have h0 := h
  induction h with
  | @code g w hw =>
    refine ⟨fun hk hf => ?_, fun _ _ h => by cases h⟩
    rw [H.code] at hf
    cases he : τc g with
    | FunctionType => rw [he] at hf; simp [capFlagT] at hf
    | _ => simp [holdFieldB, he, foFnB] at hk
  | tupleNil =>
    exact ⟨fun hk => hB _ _ (holdFieldB_soft (by simp [hardKs]) hk) h0,
      fun ks vs e1 e2 _ hf => by cases e1; simp [capFlagTs] at hf⟩
  | @tupleCons k ks v vs hv hvs ih ihr =>
    refine and_of_second (fun ks' vs' e1 e2 hk hf => ?_) fun H2 hk hf => ?_
    swap
    · by_cases hm : hardKs Mc (k :: ks) = true
      · rw [H.tup _ hm] at hf
        simp only [isCap]
        exact H2 _ _ rfl rfl (holdFieldB_hard hm hk) hf
      · exact hB _ _ (holdFieldB_soft hm hk) h0 hf
    cases e1; cases e2
    simp only [List.all_cons, Bool.and_eq_true] at hk
    simp only [List.map_cons, capFlagTs, isCaps, Bool.or_eq_true] at hf ⊢
    exact hf.imp ((ih hv).1 hk.1) ((ihr hvs).2 _ _ rfl rfl hk.2)
  | @data s c tps ks xs hk0 hxs _ ih =>
    refine ⟨fun hk hf => ?_, fun _ _ h => by cases h⟩
    simp only [holdFieldB, Bool.or_eq_true] at hk
    by_cases hm : Mc s = true
    · obtain ⟨s', Fs, hδ, hF, hFs, hft, heq, hcs, hse⟩ := H.ty _ _ _ _ hk0 hm
      rw [hδ] at hf
      simp only [capFlagT, Bool.or_eq_true, Bool.and_eq_true] at hf
      simp only [isCap, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact hf.imp (Inox.Quotient.allCtors_ok · hcs) fun h =>
        ⟨Inox.Quotient.allCtors_ok h.1 hcs, _, hcs, Inox.Quotient.holdsB_ok h.2⟩
    · exact hB _ _ (hk.resolve_left hm) h0 hf
  | int _ | bool _ | prim _ | any _ | wrap _ | mset _ _ _ _ _ | mmap _ _ _ _ _ _ _ _ _ _ | bv _ | char _ | unit
  | real _ | sbv _ | fn _ | fp _ _ | rm _ | str _ | tupd _ _ | truth _ _ =>
    exact ⟨fun hk => hB _ _ hk h0, fun _ _ h => by cases h⟩

mutual
/-- The kind is one of values that hold no sets, bags and values of quotients: of scalars, of function values, of the
datatypes `Mi`, or of tuples of these. -/
def idK (Mi : Id → Bool) : LK → Bool
  | .int | .bool | .prim | .unit | .char | .real | .str | .bv _ _ | .sbv _ | .fp _ _ | .rm | .wrap _ | .code _ => true
  | .data s => Mi s
  | .tuple ks => idKs Mi ks
  | _ => false
/-- `idK` of each kind. -/
def idKs (Mi : Id → Bool) : List LK → Bool
  | [] => true
  | k :: ks => idK Mi k && idKs Mi ks
end

mutual
theorem capDeep_id : ∀ v, capDeep Ps (fun w => w) v = v
  | .ADTV c θ vs => by simp only [capDeep, capDeeps_id vs, ite_self]
  | .TupleV vs => by simp only [capDeep, capDeeps_id vs, ite_self]
  | .SetV _ _ | .BagV _ _ | .IntV _ | .BoolV _ | .ClosureV _ _ _ | .UnitV | .CharV _ | .RealV _ _ | .StringV _
  | .BVV _ _ _ | .FPV _ _ _ | .RoundingModeV _ | .GenericV _ _ | .MapV _ _ _ _ | .PropV _ _ => by simp only [capDeep]
theorem capDeeps_id : ∀ vs, capDeeps Ps (fun w => w) vs = vs
  | [] => rfl
  | v :: vs => by simp only [capDeeps, capDeep_id v, capDeeps_id vs]
end

/-- Closures capture values that hold no values of quotients as they are. -/
theorem capDeep_idK {T : Id → List Ty → Option (Id × List LK)} {Mi : Id → Bool} {r : Value → Value}
    (hM : ∀ c tps s ks, T c tps = some (s, ks) → Mi s = true → idKs Mi ks = true ∧ sort_equality Ps c = none)
    (hcl : ∀ g w, Cd.code g w → ∃ ps b e, w = .ClosureV ps b e) {k : LK} {v : Value} (h : Has T Cd k v) :
    idK Mi k = true → capDeep Ps r v = v ∧ ∀ vs, v = .TupleV vs → capDeeps Ps r vs = vs := by
  induction h with
  | code h => obtain ⟨_, _, _, rfl⟩ := hcl _ _ h; exact fun _ => ⟨rfl, fun _ h => by cases h⟩
  | @prim v h =>
    refine fun _ => ⟨?_, fun vs e => by subst e; simp [Inox.Encoded.IsPrim] at h⟩
    cases v <;> first | rfl | simp [Inox.Encoded.IsPrim] at h
  | tupleNil => exact fun _ => ⟨by simp [capDeep, capDeeps], fun vs h => by cases h; rfl⟩
  | tupleCons _ _ ih ihr =>
    intro hk
    simp only [idK, idKs, Bool.and_eq_true] at hk
    have h := (ihr (by simpa only [idK] using hk.2)).2 _ rfl
    have e := (ih hk.1).1
    refine ⟨by simp only [capDeep, capDeeps, e, h, ite_self], fun vs hv => by cases hv; simp only [capDeeps, e, h]⟩
  | data hc _ _ ih =>
    intro hk
    obtain ⟨h1, h2⟩ := hM _ _ _ _ hc hk
    have h := (ih (by simpa only [idK] using h1)).2 _ rfl
    exact ⟨by simp only [capDeep, h, h2, Option.isSome_none, Bool.false_eq_true, ite_false, ite_self], fun _ h => by cases h⟩
  | int _ | bool _ | wrap _ | bv _ | char _ | unit | real _ | sbv _ | fp _ _ | rm _ | str _ =>
    exact fun _ => ⟨rfl, fun _ h => by cases h⟩
  | _ => exact fun h => by simp [idK] at h

end

end Inox.Joined
