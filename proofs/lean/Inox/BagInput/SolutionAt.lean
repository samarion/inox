-- SPDX-License-Identifier: Apache-2.0
import Inox.BagInput.FitBase
import Inox.CoverageMove

/-!
# Solutions at the signature with every element

`solution_of` at `sigOf C`, the signature of the coverage with the elements of every other type past
those of the coverage, whose relation of elements is `relAt`: there the values of the input relate to
encodings that the encoder makes of them for any type of bags, such as those of the bags that closures
hold. `sigOfCheck` is what this takes of the coverage past `coverCheck`: it has no predicates and, for
now, no functions, its kinds are of its elements (`belowCheck`), and so are the types of elements of
the quantifiers over functions.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

/-- The relation of the elements of bags at `sigOf C`. -/
noncomputable def relAt (O : Oracle) (C : Coverage) (R0 Re : InputRead) : Nat → Value → Value → Prop :=
  elems O R0.program Re.program C.names (elemsAt C) (fun _ => False) (sigOf C) (κOf C)

/-- What `solution_at` takes of the coverage past `coverCheck`. -/
def sigOfCheck (C : Coverage) : Bool :=
  C.sig.preds.isEmpty && belowCheck C && C.sig.funs.isEmpty && C.sig.funsAt.isEmpty &&
    (C.sig.fns.all fun f => f.1.all fun p => decide (p.1 < top C)) &&
    C.fnKinds.all fun p => match p.2 with | .fn _ (.elem i) => decide (i < top C) | _ => true

section
variable {C : Coverage}

theorem sigOfCheck_sound (h : sigOfCheck C = true) :
    C.sig.preds = [] ∧ belowCheck C = true ∧ C.sig.funs = [] ∧ C.sig.funsAt = [] ∧
      (∀ L k t t', (L, k, t, t') ∈ C.sig.fns → ∀ p ∈ L, p.1 < top C) ∧
      ∀ t ks i, (t, .fn ks (.elem i)) ∈ C.fnKinds → i < top C := by
  simp only [sigOfCheck, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hp, hb⟩, hf⟩, ha⟩, hn⟩, hk⟩ := h
  exact ⟨hp, hb, hf, ha, fun L k t t' hm => hn _ hm, fun t ks i hm => by simpa using hk _ hm⟩

theorem sigOf_eq : sigOf C = C.sig.sig.withElems (sigOf C).elemKind (sigOf C).funsAt (sigOf C).totalAt :=
  rfl

/-- `sigOf C` keeps the signature of the coverage. -/
theorem sigOf_extends (hfa : C.sig.funsAt = []) :
    C.sig.sig.Extends (sigOf C).elemKind (sigOf C).funsAt (sigOf C).totalAt where
  bag i k h := by
    rcases h with h | h
    · exact .inl h
    · by_cases hi : i < top C
      · exact .inr (by rw [h]; exact (sigOf_elemKind_lt hi).symm)
      · exact .inl (by rw [h, sig_elemKind_ge hi])
  quant i h := by
    have hi : i < top C := by
      by_contra hi
      rw [sig_quant_ge hi] at h
      cases h
    exact sigOf_elemKind_lt hi
  funsAt f tps x h := by simp [CSig.sig, hfa, entryOf] at h
  totalAt f tps h := by simp only [sigOf, h, Bool.or_true]

/-- The functions of `sigOf C`, where the coverage has none. -/
theorem funs_sigOf {O : Oracle} {Ps P : Program} {T0 : Nat → Ty} (hfs : C.sig.funs = [])
    (hfa : C.sig.funsAt = []) (hu : C.sig.unint = []) (hC : Inox.CallPred.Same C.sig.sig.calls Ps P) :
    Funs O Ps P C.names T0 (sigOf C) :=
  ⟨fun f is _ _ h => by simp [sigOf, CSig.sig, hfs, entryAt] at h,
    fun f is _ _ h => by simp [sigOf, CSig.sig, hu, entryAt] at h,
    fun f tps _ _ h => by simp [sigOf, CSig.sig, hfa, entryOf] at h, hC⟩

/-- The elements of the coverage are among those below `top C`. -/
theorem elems_lt (hel : elemsOk C = true) : ∀ i T, (i, T) ∈ C.elems → i < top C := by
  intro i T hm
  simp only [elemsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hel
  exact (hel.1 _ hm).1

/-- `TysAt` at the types of the elements of `sigOf C`. -/
theorem tysAt_elemsAt {O : Oracle} {Te : Types} (hlt : ∀ p ∈ Te, p.1 < top C)
    {tys tys' : List TypeBinding} (hT : TysAt O C.names (TeOf Te) (elemTy C.elems) tys tys') :
    TysAt O C.names (TeOf Te) (elemsAt C) tys tys' :=
  ⟨fun i T h => by rw [elemsAt_lt (hlt _ h)]; exact hT.1 i T h,
    fun i T h => by rw [elemsAt_lt (hlt _ h)]; exact hT.2.1 i T h, hT.2.2⟩

end

section
variable {O : Oracle}

/-- A solution of the input with bags gives one of the encoded input, where the checks hold and the
functions that quantifiers range over correspond at `sigOf C` (`OneWay`). -/
theorem solution_at (hO : O.Sound) (hTW : O.Answered) {L : BagLink} {C : Coverage} (hok : C.Ok)
    {R0 Re : InputRead} (h : coverCheck L C R0 Re = true) (hi : Re.interps = mergeInterps C.plain.sig Re)
    (hc : sigOfCheck C = true)
    (hW : OneWay O R0.program Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program)
      (elemsAt C) (fun _ => False) (sigOf C))
    {vs : List Value} (hs : Solves O R0 vs) : ∃ vs', InputSolution O Re vs' := by
  obtain ⟨hp, hbl, hfs, hfa, -, -⟩ := sigOfCheck_sound hc
  obtain ⟨hFs, hT, -⟩ := coverCheck_base hO hTW hok h hi
  have e : C.sig.noPreds = C.sig := by unfold CSig.noPreds; rw [← hp]
  have hpl : C.plain = C := by simp only [Coverage.plain, e]
  have hB := coverCheck_base_sigOf hO hTW hok h hp hbl hfs hfa (by rw [hi, hpl])
  have h0 := h
  simp only [coverCheck, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h0
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hsig⟩, hel⟩, -⟩, hcs⟩, -⟩, -⟩, -⟩, hftE⟩, -⟩, hvars⟩, hqs⟩ := h0
  rw [hpl] at hel hsig
  have hu : C.sig.unint = [] := by
    simp only [programsCheck, funsCheck, Bool.and_eq_true, List.isEmpty_iff] at hsig
    exact hsig.2.1.2
  have hC := (Coverage.funs hok hFs).2.2.2
  have hF := funs_sigOf (O := O) (T0 := elemsAt C) hfs hfa hu hC
  have hX := sigOf_extends hfa
  have hT' := tysAt_elemsAt (fun p hp => elems_lt hel p.1 p.2 hp) hT
  obtain ⟨hty, bs, hbind, hq⟩ := hs
  have htyOfE : Re.vars.map (fun p => Re.tyOf p.1 p.2) = Re.vars.map Prod.snd := by
    simp [InputRead.tyOf, hftE]
  obtain ⟨vs', bs', hbind', hrel, htys⟩ := vars_enc hX hB (sigOk_sound hok.1) hC hT'
    hW hcs _ _ _ vs bs hvars hbind hty
  have henc := Coverage.encoded_at hok hX hB hF hW (env := .Env [] bs) (env' := .Env [] bs') hT' hrel
    (fun p hp => hq p.1 (queries_fst _ _ _ hqs p hp))
  refine ⟨vs', ?_, (htys []).2, bs', hbind', ?_⟩
  · rw [htyOfE, bindsOf_eq hbind']
    exact (htys _).1
  · intro q hq'
    obtain ⟨p, hp, rfl⟩ := queries_snd _ _ _ hqs q hq'
    exact henc p hp

end

end Inox.BagInput
