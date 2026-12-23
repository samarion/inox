/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.BagOwned
import Inox.BagInput.SolutionAt

/-!
# The elements of bags whose values check are typed: the check

`ownCheck` decides that the elements `C.own` of a coverage are of types of `Inox.Encoded.Checked`,
whose values in the encoded program that relate to elements (`relAt`) and check at the type are of it
(`own_of_check`, which gives `FnsEncoded.own`). `elemsCheck` decides the same of every element that
quantifiers range over (`elems_of_check`, which gives `FnsEncoded.elems`). The bags in these types are of
elements that quantifiers range over, whose encodings are types of elements (`Base.typed`), and
the sorts in them are those that quantifiers range over whose fields are of these types (`checkedRanges`).
-/

namespace Inox.BagInput
open Inox.Semantics Inox.Encoded Inox.Input Inox.Joined

/-- The sorts that quantifiers range over whose values are typed where they relate and check
(`checkedSorts`). -/
def checkedRanges (C : Coverage) (R0 Re : InputRead) (n : Nat) : List (Id × List Ty × Kind) :=
  checkedSorts C.names C.sig.noPreds (elemTy C.elems) (fun j => C.sig.sig.quant j) C.ranges R0.program
    Re.program n (C.ranges.length + 1) C.ranges

/-- Whether the element `i` is quantified and of a type of `Checked`, with bags of quantified elements and
the sorts `G`. -/
def checkedAt (C : Coverage) (G : List (Id × List Ty × Kind)) (n : Nat) (i : Nat) : Bool :=
  C.sig.sig.quant i && checkedCheck C.sig.noPreds (elemTy C.elems) (fun j => C.sig.sig.quant j) G n
    (elemTy C.elems i) (elemKindAt C.sig.noPreds i)

/-- Whether the elements `C.own` are quantified and of types of `Checked`. -/
def ownCheck (C : Coverage) (R0 Re : InputRead) (n : Nat) : Bool :=
  C.own.all (checkedAt C (checkedRanges C R0 Re n) n)

/-- Whether the elements that quantifiers range over are of types of `Checked`. -/
def elemsCheck (C : Coverage) (R0 Re : InputRead) (n : Nat) : Bool :=
  (List.range C.sig.elems.length).all fun i =>
    !C.sig.sig.quant i || checkedAt C (checkedRanges C R0 Re n) n i

/-- A type of `Checked` whose kind mentions only elements below `n` is of `Checked` for signatures, types
and kinds of elements that agree there, where the kinds of these elements mention only such elements. -/
theorem checked_move {S S' : Sig} {T0 T0' : Nat → Ty} {κ κ' : Nat → Kind} {D D' : Nat → Prop}
    {G : Id → List Ty → Kind → Prop} {n : Nat} (hp : S'.paramKind = S.paramKind)
    (hT : ∀ i, i < n → T0' i = T0 i) (hκ : ∀ i, i < n → κ' i = κ i)
    (hb : ∀ i, i < n → kindBelow n (κ i) = true) (hD : ∀ i, i < n → D i → D' i) {T : Ty} {k : Kind}
    (h : Encoded.Checked S T0 κ D G T k) : kindBelow n k = true → Encoded.Checked S' T0' κ' D' G T k := by
  induction h with
  | tparam a => exact fun _ => .tparam a
  | flat h => exact fun _ => hp ▸ .flat h
  | @elem i _ ih =>
    intro hk
    have hi : i < n := by simpa only [kindBelow, decide_eq_true_eq] using hk
    rw [← hT i hi] at ih ⊢
    exact .elem (hκ i hi ▸ ih (hb i hi))
  | @bag i _ hd ih =>
    intro hk
    have hi : i < n := by simpa only [kindBelow, decide_eq_true_eq] using hk
    rw [← hT i hi] at ih ⊢
    exact .bag (hκ i hi ▸ ih (hb i hi)) (hD i hi hd)
  | sort h => exact fun _ => .sort h
  | tupleNil => exact fun _ => .tupleNil
  | tupleCons _ _ ih ihr =>
    intro hk
    simp only [kindBelow, kindsBelow, Bool.and_eq_true] at hk
    exact .tupleCons (ih hk.1) (ihr (by simpa only [kindBelow] using hk.2))

section
variable {O : Oracle} {C : Coverage} {R0 Re : InputRead} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {inv bi eq b1 b2 : Id}

/-- The sorts of `checkedRanges` are encoded as `SortsChecked` says at `sigOf C`. -/
theorem sortsChecked_of (hp : C.sig.preds = []) (hbl : belowCheck C = true) (hfx : ElemsFixed O C Re) (n : Nat) :
    SortsChecked O R0.program Re.program C.names (sigOf C) (elemsAt C) (κOf C)
      (fun j => C.sig.sig.quant j = true) (fun s args k => (s, args, k) ∈ checkedRanges C R0 Re n) := by
  have e : C.sig.noPreds = C.sig := by unfold CSig.noPreds; rw [← hp]
  intro s args k hG
  obtain ⟨he, hI, tps, hs⟩ := checkedSortCheck_sound (List.all_eq_true.1 (checkedSorts_all _ _) _ hG)
  simp only [belowCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hbl
  obtain ⟨⟨⟨⟨hbe, hbr⟩, hbc⟩, hbp⟩, -⟩ := hbl
  have hbe : ∀ i, i < top C → kindBelow (top C) (elemKindAt C.sig.noPreds i) = true := hbe
  refine ⟨he, hI, tps, hs.len, hs.noBag, hs.kind, hs.sortS, hs.sortP, fun c ps hd => ?_, hs.ctorP⟩
  obtain ⟨ps', ks, hd', hck, hfe⟩ := hs.ctorS c ps hd
  refine ⟨ps', ks, hd', hck, fieldsEnc_move (n := top C) (fun T k hk hf => ?_) hfe ?_⟩
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hf
    exact ⟨checked_move (S := C.sig.noPreds.sig) (S' := sigOf C) rfl (fun i => elemsAt_lt) (fun i => κOf_lt) hbe
        (fun _ _ hd => hd) h2 hk,
      hfx T k (sigOf_eq (C := C) ▸ elemOf_move (S := C.sig.sig) (fun i => elemsAt_lt) (fun i => κOf_lt) hbe
        (e ▸ h1) hk) h3 h4⟩
  · rcases hck with ⟨_, rfl, fs, hfs, rfl⟩ | ⟨fs, κs, rfl, hfs, rfl⟩
    · exact hbc _ (lookup_mem hfs)
    · have hk := (hbr _ (checkedSorts_sub _ hG)).1
      simp only [kindBelow] at hk
      exact kindsBelow_map (substKind κs) (hbp _ (lookup_mem hfs)) (kindBelow_subst hk)

theorem ownedC_of_checkedAt (hp : C.sig.preds = []) (hbl : belowCheck C = true) (hfx : ElemsFixed O C Re)
    (hB : Base O R0.program Re.program C.names R E (elemsAt C) (sigOf C) inv bi eq b1 b2) {n i : Nat}
    {m : Nat} (h : checkedAt C (checkedRanges C R0 Re m) n i = true) :
    OwnedC O Re.program C.names (relAt O C R0 Re) (elemsAt C) i := by
  rw [checkedAt, Bool.and_eq_true] at h
  have low : ∀ i, C.sig.sig.quant i = true → i < top C := fun i hq => by
    by_contra hi
    rw [sig_quant_ge hi] at hq
    cases hq
  have hb : ∀ i, i < top C → kindBelow (top C) (elemKindAt C.sig i) = true := fun i hi => by
    simp only [belowCheck, Bool.and_eq_true, List.all_eq_true] at hbl
    exact hbl.1.1.1.1 i (List.mem_range.2 hi)
  have hi := low i h.1
  have hc := checked_move (S := C.sig.noPreds.sig) (S' := sigOf C) (T0 := elemTy C.elems)
    (κ := elemKindAt C.sig.noPreds) (T0' := elemsAt C) (κ' := κOf C) (n := top C)
    (D' := fun j => C.sig.sig.quant j = true) rfl (fun i => elemsAt_lt) (fun i => κOf_lt) hb
    (fun _ _ hd => hd)
    (checkedCheck_sound n h.2) (hb i hi)
  rw [← elemsAt_lt hi, show elemKindAt C.sig.noPreds i = κOf C i from (κOf_lt hi).symm] at hc
  exact elems_ownedC hB.toBaseCore (fun j hj => (hB.typed j (by rwa [sigOf_quant_lt (low j hj)])).tyP) (sortsChecked_of hp hbl hfx m)
    hc h.1

/-- The elements `C.own` of a coverage whose check holds are typed where they relate and check. -/
theorem own_of_check (hp : C.sig.preds = []) (hbl : belowCheck C = true)
    (hB : Base O R0.program Re.program C.names R E (elemsAt C) (sigOf C) inv bi eq b1 b2) {n : Nat}
    (hfx : ElemsFixed O C Re) (h : ownCheck C R0 Re n = true) :
    ∀ i ∈ C.own, OwnedC O Re.program C.names (relAt O C R0 Re) (elemsAt C) i :=
  fun i hi => ownedC_of_checkedAt hp hbl hfx hB (List.all_eq_true.1 h i hi)

/-- The values of the encoded input that relate to values of the elements that quantifiers range
over, and check, are typed, where the check holds. -/
theorem elems_of_check (hp : C.sig.preds = []) (hbl : belowCheck C = true)
    (hB : Base O R0.program Re.program C.names R E (elemsAt C) (sigOf C) inv bi eq b1 b2) {n : Nat}
    (hfx : ElemsFixed O C Re) (h : elemsCheck C R0 Re n = true) :
    ∀ i, (sigOf C).quant i = true → ∀ gt v v', relAt O C R0 Re i v v' →
      O.has_type R0.program (.Env [] []) v (elemsAt C i) = true →
      ValChecks O Re.program gt (encTy C.names (elemsAt C i)) v' →
        O.has_type Re.program (.Env [] []) v' (encTy C.names (elemsAt C i)) = true := by
  intro i hq gt v v' hr _ hc
  by_cases hl : i < top C
  swap
  · obtain ⟨a, he, hk⟩ := sigOf_quant_ge hl hq
    have hc' : Encoded.Checked (sigOf C) (elemsAt C) (κOf C) (fun j => (sigOf C).quant j = true)
        (fun _ _ _ => False) (elemsAt C i) (κOf C i) := by rw [he, hk]; exact .tparam a
    exact (elems_ownedC hB.toBaseCore (fun j hj => (hB.typed j hj).tyP) (fun _ _ _ hg => hg.elim)
      hc' hq).2 gt v v' hr hc
  rw [sigOf_quant_lt hl] at hq
  have h := List.all_eq_true.1 h i (List.mem_range.2 hl)
  simp only [hq, Bool.not_true, Bool.false_or] at h
  exact (ownedC_of_checkedAt hp hbl hfx hB h).2 gt v v' hr hc

end

end Inox.BagInput
