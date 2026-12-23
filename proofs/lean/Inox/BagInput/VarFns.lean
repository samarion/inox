/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.BagInput.Functions
import Inox.BagInput.LamsEncOf
import Inox.BagInput.CheckFns
import Inox.BagInput.InvFwd
import Inox.FnVars

/-!
# Inputs with bags whose variables are functions

Where no quantifier of the input ranges over functions, a solution needs an encoding of each function
that it gives to a variable, and no more (`posTy_enc`): the encoded program may admit every function, as
the oracle of the input does. `solution_vars` gives a solution of the encoded input under an oracle
that admits what the given oracle does (`varOracle_typingWF`), so that the refutation of the encoded
input under the oracles that admit every function applies (`Inox.Certify.linkedWhy_sound`).

`varsCover` is the coverage that reads the types of the variables this way (`Coverage.varFns`), where
its check accepts the constraints and the functions of the input without quantifiers over functions.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined Inox.BagInput.MergeTyped

/-- The coverage `C` without quantifiers over the types of `CSig.fns`, which are those of its variables,
where its checks hold. -/
def varsCover (C : Coverage) : Coverage :=
  gate { C with sig := { C.sig with fns := [] }, varFns := C.sig.fns }

theorem varsCover_ok (C : Coverage) : (varsCover C).Ok := gate_ok _

/-- Whether the type `t` of the kind `k` is of `PosTy`, with the types of functions of `G`. -/
def posTyCheck (N : Names) (S : CSig) (T0 : Nat → Ty) (Te : Types) (own : List Nat)
    (G : List (Ty × Kind)) : Ty → Kind → Bool
  | t, k =>
    (argTyCheck N S Te t k && bagsOfCheck Te own t) ||
    match t, k with
    | .FunctionType ts u, .fn ks k =>
      (G.any fun p => tyEq p.1 (atTy T0 Te (.FunctionType ts u)) && kindEq p.2 (.fn ks k)) &&
        argTyCheck N S Te (.TupleType ts) (.tuple ks) && bagsOfCheck Te own (.TupleType ts) &&
        posTyCheck N S T0 Te own G u k
    | .TupleType (t :: ts), .tuple (k :: ks) =>
      posTyCheck N S T0 Te own G t k && posTyCheck N S T0 Te own G (.TupleType ts) (.tuple ks)
    | _, _ => false
termination_by t => sizeOf t

theorem posTyCheck_sound {N : Names} {S : CSig} {T0 : Nat → Ty} {Te : Types} {own : List Nat}
    {G : List (Ty × Kind)} {ok : Nat → Prop} (h : ∀ i ∈ own, ok i) :
    ∀ (n : Nat) {t : Ty} {k : Kind}, sizeOf t < n → posTyCheck N S T0 Te own G t k = true →
      PosTy S.sig N (TeOf Te) (fun A => ∀ i, TeOf Te i A → ok i)
        (fun t k => (atTy T0 Te t, k) ∈ G) t k
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, t, k, hn, hc => by
    rw [posTyCheck.eq_def] at hc
    simp only [Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · simp only [Bool.and_eq_true] at hc
      exact .base (argTyCheck_sound _ (Nat.lt_succ_self _) hc.1)
        (bagsOfCheck_sound h _ (Nat.lt_succ_self _) hc.2)
    · split at hc
      · next ts u ks k =>
        simp only [Bool.and_eq_true, List.any_eq_true] at hc
        obtain ⟨⟨⟨⟨⟨t', k'⟩, hm, ht, hk⟩, h1⟩, h2⟩, h3⟩ := hc
        cases tyEq_eq ht
        cases kindEq_eq hk
        exact .fn hm (argTyCheck_sound _ (Nat.lt_succ_self _) h1)
          (bagsOfCheck_sound h _ (Nat.lt_succ_self _) h2)
          (posTyCheck_sound h n (by simp at hn; omega) h3)
      · simp only [Bool.and_eq_true] at hc
        exact .tupleCons (posTyCheck_sound h n (by simp at hn; omega) hc.1)
          (posTyCheck_sound h n (by simp at hn ⊢; omega) hc.2)
      · cases hc

/-- `PosTy` at a signature with more elements. -/
theorem _root_.Inox.Encoded.PosTy.move {S : Sig} {ek : Nat → Kind}
    {fa : Id → List Ty → Option (List Kind × Kind)} {ta : Id → List Ty → Bool} {qt : Nat → Bool}
    (hX : S.Extends ek fa ta qt) {N : Names} {Te : Nat → Ty → Prop}
    {ok : Ty → Prop} {G : Ty → Kind → Prop} {t : Ty} {k : Kind} (h : PosTy S N Te ok G t k) :
    PosTy (S.withElems ek fa ta qt) N Te ok G t k := by
  induction h with
  | base h ho => exact .base (h.move hX) ho
  | fn hg hts ho _ ih => exact .fn hg (hts.move hX) ho ih
  | tupleCons _ _ ih ihr => exact .tupleCons ih ihr

/-- Whether the type `t` of the kind `k` is of `PosTy`, with the types of functions of the coverage, and of
a kind of `argFo` for the sorts without functions of the coverage. -/
def foPosTyCheck (C : Coverage) (Te : Types) (t : Ty) (k : Kind) : Bool :=
  posTyCheck C.names C.sig (elemTy C.elems) Te C.own C.fnKinds t k && argFo (foOf C.sig) k

/-- Whether the types of elements `Te` are below the elements that the solution adds, and equal to
themselves. -/
def typesBelow (C : Coverage) (Te : Types) : Bool :=
  Te.all fun p => tyEq p.2 p.2 && decide (p.1 < top C)

/-- Whether the types of the variables that hold functions are without refinements, encoded, and hold
functions as `foPosTyCheck` says, or in the fields of the sorts `C.fnSorts` (`DataTy`). -/
def varFnsCheck (C : Coverage) : Bool :=
  C.varFns.all fun (Te, k, t, t') =>
    tyEq (erase t) t && tyEq (encTy C.names t) t' && typesBelow C Te &&
      dataCheck (foPosTyCheck C Te) C.fnSorts t k

/-- Whether the sorts of the coverage whose fields hold functions do so in types of `foPosTyCheck` and in
these sorts, or in types that refine such types (`DataSortsInv`), and whether their invariants and these
predicates are encoded. -/
def varSortsCheck (C : Coverage) (Ps P : Program) : Bool :=
  C.fnSorts.isEmpty || typesBelow C C.elems &&
    sortsInvCheck C (fnRefs C Ps P) (foPosTyCheck C C.elems) Ps P && invsFwdCheck C &&
      refsFwdCheck C (fnRefs C Ps P)

section
variable {O : Oracle} {L : BagLink} {C : Coverage} {R0 Re : InputRead}

/-- The oracle of the encoded input that lists the lambdas `Ls` for it and admits what `O` does. -/
noncomputable def varOracle (O : Oracle) (C : Coverage) (R0 Re : InputRead) (Ls : List LambdaEntry) :
    Oracle :=
  encOracle O R0.program Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program)
    (elemsAt C) (sigOf C) [] Ls

theorem varOracle_admits {Ls : List LambdaEntry} : (varOracle O C R0 Re Ls).admits = O.admits := by
  funext Q t v
  show encAdmits O R0.program Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program)
    (elemsAt C) (sigOf C) [] Q t v = O.admits Q t v
  simp [encAdmits]

/-- It admits every function where `O` does. -/
theorem varOracle_typingWF (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects)
    (hne : R0.program ≠ Re.program) {Ls : List LambdaEntry} {Q : Program} (hQ : O.TypingWF Q) :
    (varOracle O C R0 Re Ls).TypingWF Q where
  toAnswered := encOracle_answered hO hTW hR hne
  admits := fun t v => by rw [varOracle_admits]; exact hQ.admits t v

/-- What `solution_vars` takes of the encoded program, besides the checks: evaluation keeps closures
admissible (`Keeps`), at the encodings of the types of functions of the variables. -/
structure VarKeeps (O : Oracle) (C : Coverage) (R0 Re : InputRead) (plain : Ty → Prop) : Prop where
  keeps : Keeps O Re.program plain
  plain : ∀ Te tys tys', TysAt O C.names (TeOf Te) (elemsAt C) tys tys' → ∀ t k,
    FnsTy (sigOf C) C.names (TeOf Te) (fun A => ∀ i, TeOf Te i A →
      OwnedC O Re.program C.names (relAt O C R0 Re) (elemsAt C) i)
      (fun t k => (atTy (elemTy C.elems) Te t, k) ∈ C.fnKinds) t k → erase t = t →
        plain (encTy C.names (O.resolve tys t))

/-- The checks of the signature of a coverage that the functions of its variables take: functions of the
signature are total, the kinds of the type parameters of sorts have no functions, and, where bodies may
assume propositions, the input has total functions. -/
def varSigCheck (C : Coverage) (P0 : Program) : Bool :=
  C.sig.sig.totalFns && foKind (foOf C.sig) C.sig.paramKind && (!C.sig.asms || totalProg P0)

/-- The values of the types of `foPosTyCheck` have encodings under `varOracle`, in environments of the
types of elements, and what relates to a value of such a type and is admitted is of the encoded type. -/
theorem foPos_enc (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hTWF : O.TypingWF Re.program)
    (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (mergeInterps C.plain.sig Re)) (hc : sigOfCheck C = true)
    (hU : UnintsAt C R0.program Re.program (elemsAt C)) (hne : R0.program ≠ Re.program)
    (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true) {n : Nat}
    (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true) (hel : elemsCheck C R0 Re n = true)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) {plain : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) {Te : Types} {tys tys' : List TypeBinding}
    (hTe : typesBelow C Te = true)
    (hT : TysAt (varOracle O C R0 Re Ls) C.names (TeOf Te) (elemsAt C) tys tys') {t : Ty} {k : Kind}
    (hc' : foPosTyCheck C Te t k = true) (ht : erase t = t) :
    erase ((varOracle O C R0 Re Ls).resolve tys t) = (varOracle O C R0 Re Ls).resolve tys t ∧
      EncPos (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
        (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C)
        ((varOracle O C R0 Re Ls).resolve tys t) k := by
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hR1 : (varOracle O C R0 Re Ls).Respects := encOracle_respects hO hTW hR hne
  have hs1 : SameRest O (varOracle O C R0 Re Ls) := encOracle_same hO
  have hcov := tysAt_cover hO1 hT1 hok h hi hc
  have hrel : relAt O C R0 Re = relAt (varOracle O C R0 Re Ls) C R0 Re := elems_oracle hs1
  have hveq : veq O R0.program = veq (varOracle O C R0 Re Ls) R0.program := veq_oracle hs1
  have hro := rel_oracle hs1 (P := Re.program) (N := C.names) (R := relAt O C R0 Re)
    (E := fun _ => veq O R0.program) (T0 := elemsAt C) (S := sigOf C)
  have hty1 := encOracle_has_type (O := O) (Ps := R0.program) (P := Re.program) (N := C.names)
    (R := relAt O C R0 Re) (E := fun _ => veq O R0.program) (T0 := elemsAt C) (S := sigOf C)
    (G := []) (L := Ls)
  have ha := admissible_oracle hO.toSoundRest hO1.toSoundRest
  have hl : (varOracle O C R0 Re Ls).lambdas Re.program = Ls := encOracle_lambdas
  have hadO : ∀ t v, (varOracle O C R0 Re Ls).admits Re.program t v = true := fun t v => by
    rw [varOracle_admits]; exact hTWF.admits t v
  change ∀ env v t, (varOracle O C R0 Re Ls).has_type R0.program env v t = O.has_type R0.program env v t at hty1
  obtain ⟨hp, -, -, hfa, -, -⟩ := sigOfCheck_sound hc
  obtain ⟨hF, hB, hfx⟩ := coverCheck_sigOf_fixed hO1 hT1 hok h hi hc
  have hFn := funs_sigOf hO1 hok hfa (sigOfCheck_plainFuns hc) hF hU
  have hSo : (sigOf C).Ok := sigOk_sound hok.1
  have hs : FnTyping.SameFns R0.program Re.program := by
    simp only [FnTyping.SameFns, InputRead.program, htot]
  simp only [varSigCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsc
  obtain ⟨⟨ht0, hpk⟩, hna⟩ := hsc
  have hna := hna.imp id totalProg_sound
  have ownd := own_of_check (sigOfCheck_sound hc).1 hbl hB hfx how
  have elems := elems_of_check (sigOfCheck_sound hc).1 hbl hB hfx hel
  have hfr := Inox.Rules.fRespects_noGraph_answered (P := R0.program) hO1 hR1 hT1
  rw [hrel, hveq] at hro
  generalize varOracle O C R0 Re Ls = O1 at *
  simp only [typesBelow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hTe
  simp only [foPosTyCheck, Bool.and_eq_true] at hc'
  have hpos := (posTyCheck_sound ownd _ (Nat.lt_succ_self _) hc'.1).move (sigOf_extends hfa)
  have hT0 : TysAt O1 C.names (TeOf Te) (elemTy C.elems) tys tys' :=
    ⟨fun i T h => elemsAt_lt (hTe (i, T) h).2 ▸ hT.1 i T h,
      fun i T h => elemsAt_lt (hTe (i, T) h).2 ▸ hT.2.1 i T h, hT.2.2⟩
  obtain ⟨e, henc, -⟩ := posTy_enc hB hR1 hk.keeps hSo hFn ht0 (ftOf_same hs) hna
    (coverCheck_fo_sigOf h hp).1 (coverCheck_fo_sigOf h hp).2 hpk hFn.2.2.2 hs hT elems
    (fun ks k f f' hr => apply_alike_base hB hSo hFn hR1 (ftOf_same hs) ht0 hr) hpos
    (hk.plain Te tys tys' hT) (fun ts u ks k hpt hg hte => by
      have er : O1.resolve tys (.FunctionType ts u) = atTy (elemTy C.elems) Te (.FunctionType ts u) :=
        atTy_eq hO1 (fun p hp => (hTe p hp).1) hT0 hpt.fnsTy
      have ee := fnTy_erase hB.toBaseCore hT hpt.fnsTy hte
      refine ⟨fun f f' hr hc => ?_, fun f hf1 => ?_⟩
      · obtain ⟨ps, b, e, rfl⟩ := relE_closure hO1 hr
        unfold admitted
        simp only [hc, Bool.true_and, Bool.or_eq_true]
        exact .inr (hadO _ _)
      · rw [er] at hf1 ee ⊢
        rw [hty1] at hf1
        obtain ⟨w, f', q, h1, h2⟩ := hf _ _ hg ee f hf1
        rw [hrel, hveq, hro] at h1
        exact ⟨w, f', q, h1, by rw [← ha, hl]; exact h2⟩) ht hc'.2
  exact ⟨e, henc⟩

/-- The values of the types `C.varFns` have encodings under `varOracle`. -/
theorem varsFwd_of (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hTWF : O.TypingWF Re.program)
    (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (mergeInterps C.plain.sig Re)) (hc : sigOfCheck C = true)
    (hU : UnintsAt C R0.program Re.program (elemsAt C)) (hne : R0.program ≠ Re.program)
    (htot : R0.total = Re.total) (hfns : C.sig.fns = []) (hsc : varSigCheck C R0.program = true)
    (hvc : varFnsCheck C = true)
    (hvs : varSortsCheck C R0.program Re.program = true) {n : Nat} (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true) (hel : elemsCheck C R0 Re n = true)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) {plain : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) :
    VarsFwd (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
      (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C) C.varFns := by
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hR1 : (varOracle O C R0 Re Ls).Respects := encOracle_respects hO hTW hR hne
  have hcov := tysAt_cover hO1 hT1 hok h hi hc
  obtain ⟨-, -, -, hfa, -, -⟩ := sigOfCheck_sound hc
  obtain ⟨hF, hB, -⟩ := coverCheck_sigOf_fixed hO1 hT1 hok h hi hc
  have hFn := funs_sigOf hO1 hok hfa (sigOfCheck_plainFuns hc) hF hU
  have hfr := Inox.Rules.fRespects_noGraph_answered (P := R0.program) hO1 hR1 hT1
  -- the types of `foPosTyCheck`, in environments of the types of elements
  have base : ∀ {Te : Types} {tys tys' : List TypeBinding}, typesBelow C Te = true →
      TysAt (varOracle O C R0 Re Ls) C.names (TeOf Te) (elemsAt C) tys tys' → ∀ t k,
      foPosTyCheck C Te t k = true → erase t = t → _ := fun hTe hT t k hc' ht =>
    foPos_enc hO hTW hR hTWF hok h hi hc hU hne htot hsc hbl how hel hf hk hTe hT hc' ht
  generalize varOracle O C R0 Re Ls = O1 at *
  -- the sorts whose fields hold functions
  have sorts : DataSortsInv O1 R0.program Re.program (sigOf C) C.names
      (fun s args tps k x p p' => (k, x, p, p') ∈ refsFor (fnRefs C R0.program Re.program) s args tps)
      (fun t k => foPosTyCheck C C.elems t k = true) (fun s args k => (s, args, k) ∈ C.fnSorts) := by
    simp only [varSortsCheck, Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true] at hvs
    rcases hvs with hvs | hvs
    · intro s args k hd
      rw [hvs] at hd; cases hd
    · exact (sortsInvCheck_sound hO1 (fun _ _ h => h) hvs.1.1.2).move
  -- no quantifier ranges over functions
  have hW : OneWay O1 R0.program Re.program C.names (relAt O1 C R0 Re) (fun _ => veq O1 R0.program)
      (elemsAt C) (sigOf C) := fun _ _ _ _ ⟨_, h, _⟩ => by simp [hfns] at h
  obtain ⟨hpe, hsk⟩ := coverCheck_skips h
  have sortsFwd := sorts_fwdBelow (R := relAt O1 C R0 Re) (E := fun _ => veq O1 R0.program)
    (T0 := elemsAt C) (S := sigOf C) hO1 hT1 sorts
    (fun s args k hs tps _ => by
      simp only [varSortsCheck, Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true] at hvs
      rcases hvs with hvs | hvs
      · rw [hvs] at hs; cases hs
      · exact predsFwd_of_check hB hok hfa hFn hW hpe hsk hR1 hT1 hvs.2 hcov)
    (fun s args k hs => by
      simp only [varSortsCheck, Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true] at hvs
      rcases hvs with hvs | hvs
      · rw [hvs] at hs; cases hs
      · exact invsFwd_of_check hB hok hfa hFn hW hpe hsk hR1 hT1 hvs.1.2 hcov hs)
  intro Te k t t' hm tys tys' hT vars vars' v hv
  have hv1 := List.all_eq_true.1 hvc _ hm
  simp only [Bool.and_eq_true] at hv1
  obtain ⟨⟨⟨he1, he2⟩, hTe⟩, hdc⟩ := hv1
  have he1 := tyEq_eq he1
  cases tyEq_eq he2
  have hd := dataCheck_sound (B := fun t k => foPosTyCheck C Te t k = true) (fun _ _ h => h) _
    (Nat.lt_succ_self _) hdc
  have e := data_erase hO1 (tys := tys) (fun t k hc ht => (base hTe hT t k hc ht).1)
    (fun s args k hs => ⟨(sorts s args k hs).2.1 tys, (sorts s args k hs).1⟩) hd he1
  obtain ⟨w, v', h1, h2, h3⟩ := FwdBelow.typed hO1 hT1 hT e (fun n =>
    data_fwdBelow hO1 hT1 (tys := tys) (fun t k hc ht => (base hTe hT t k hc ht).2.below hT1 n)
      (fun s args k hs => (sorts s args k hs).2.1 tys)
      (fun s args k hs => by
        refine sortsFwd (fun t k hc ht n => ?_) n s args k hs
        have hTe0 : typesBelow C C.elems = true := by
          simp only [varSortsCheck, Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true] at hvs
          rcases hvs with hvs | hvs
          · rw [hvs] at hs; cases hs
          · exact hvs.1.1.1
        have := (base hTe0 hcov t k hc ht).2.below hT1 n
        rwa [Inox.Bridge.resolve_empty hO1] at this) hd he1) vars vars' hv
  exact ⟨w, v', h1, .inr hfr, h2, h3⟩

/-- A solution of the input gives one of the encoded input under `varOracle`, where the checks hold and no
quantifier ranges over functions. -/
theorem solution_vars (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hTWF : O.TypingWF Re.program)
    (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (mergeInterps C.plain.sig Re)) (hc : sigOfCheck C = true)
    (hU : UnintsAt C R0.program Re.program (elemsAt C)) (hne : R0.program ≠ Re.program)
    (htot : R0.total = Re.total) (hfns : C.sig.fns = []) (hsc : varSigCheck C R0.program = true)
    (hvc : varFnsCheck C = true) (hvs : varSortsCheck C R0.program Re.program = true)
    {n : Nat} (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true)
    (hel : elemsCheck C R0 Re n = true) {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) {plain : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) {vs : List Value} (hs : Solves O R0 vs) :
    ∃ vs', InputSolution (varOracle O C R0 Re Ls) Re vs' :=
  solution_at (encOracle_sound hO hTW hR hne) (encOracle_answered hO hTW hR hne) hok h hi hc hU
    (fun _ _ _ _ ⟨_, h, _⟩ => by simp [hfns] at h)
    (varsFwd_of hO hTW hR hTWF hok h hi hc hU hne htot hfns hsc hvc hvs hbl how hel hf hk)
    (hs.sameAt (encOracle_sameAt hO hTW hR hne))

/-- The computed hypotheses of `no_solution_of_checkVars`, each with its name. -/
def varsChecks (L : BagLink) (C : Coverage) (G0 : List Instance) (LC : LamsCert) (R0 Re : InputRead) :
    List (String × Bool) :=
  [("the encoded input is the encoding of the input", coverCheck L C R0 Re),
    ("the elements of bags are those of the coverage", sigOfCheck C),
    ("the definitions fit the coverage", fitCheck C R0),
    ("the kinds of the types of functions are those of the coverage", fnsForwardCheck C),
    ("the types of functions are of types of the input", fnKindsDeclaredCheck C R0),
    ("the input doesn't use the datatype of the encoder", plainCheck C.names R0),
    ("the sorts have the type parameters of the coverage", sortArityCheck C R0),
    ("the input declares its types", declCheck R0),
    ("the encoder's functions on bags are as defined",
      bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program),
    ("the encoder's equality of bags is as defined",
      eqFnsCheck C.names L.inv L.eq L.b1 L.b2 Re.funs),
    ("the definitions of the encoded input are encodings",
      progFitCheck C.names L.inv L.bi R0.program Re.program G0),
    ("the values of the elements of functions are typed", ownCheck C R0 Re ownFuel),
    ("the values of the elements of quantifiers are typed", elemsCheck C R0 Re ownFuel),
    ("the input has no uninterpreted functions", C.sig.unint.isEmpty),
    ("no quantifier ranges over functions", C.sig.fns.isEmpty),
    ("functions are total in both or neither", R0.total == Re.total),
    ("the programs differ", R0.ctors.length != Re.ctors.length),
    ("the interpretations of merges are typed", interpsTypedCheck Re (mergeInterps C.plain.sig Re)),
    ("the functions of the signature are total", varSigCheck C R0.program),
    ("the functions of the variables have encodings", varFnsCheck C),
    ("the datatypes that hold functions have encodings", varSortsCheck C R0.program Re.program),
    ("the lambdas of the input have encodings",
      lamsEncCheck C (Input.kindOf C.kinds C.sig ⟨C.elems, []⟩) R0 Re LC.inst LC.instE LC.entries LC.certs)]

/-- Whether the hypotheses of `no_solution_of_checkVars` that are computed hold. -/
def checkVars (L : BagLink) (C : Coverage) (G0 : List Instance) (LC : LamsCert) (R0 Re : InputRead) :
    Bool :=
  (varsChecks L C G0 LC R0 Re).all (·.2)

/-- **`checkVars` decides that the input, whose variables may be functions, has no solution where the
encoded input has none** under the oracles that admit every function. What is left is about evaluation and
the oracle, not about the certificate: the lambdas that the oracle lists for the input are those of
the certificate (`O.LamsIn`), and evaluation keeps closures admissible in the encoded program
(`VarKeeps`). -/
theorem no_solution_of_checkVars (hO : O.Sound) (hR : O.Respects) (hE : O.ExtCoherent)
    (hTW : ∀ Q, O.TypingWF Q) (hok : C.Ok) (hi : Re.interps = mergeInterps C.plain.sig Re)
    {G0 : List Instance} {LC : LamsCert} (h : checkVars L C G0 LC R0 Re = true)
    (hL : O.LamsIn R0.program (LC.certs.map Prod.fst)) {plain : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re LC.entries) C R0 Re plain)
    (hno : ∀ O1 : Oracle, O1.Sound → (∀ Q, O1.TypingWF Q) → O1.Respects → O1.ExtCoherent →
      InputRead.InterpsTyped O1 Re → ∀ vs, ¬ InputSolution O1 Re vs) :
    ∀ vs, ¬ InputSolution O R0 vs := by
  have hTA : O.Answered := (hTW R0.program).toAnswered
  simp only [checkVars, varsChecks, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    List.isEmpty_iff, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨h, hc, hfit, hfc, hfd, hpl, har, hdc, hb, hef, hpf, how, hel, hun, hfns, htot, hlen, hm, hsc, hvc,
    hvs, hls⟩ := h
  have hne : R0.program ≠ Re.program := fun e => hlen (by
    simp only [InputRead.program, Program.Program.injEq] at e
    rw [e.2.1])
  have hf : FnsForward O C R0 Re LC.entries := fnsForward_of_checks hO (hTW _) hok h (.of_eq hi) hc hfc
    hfd hfit hpl har hdc hb hpf hef
    fun _ hgt => lamsEnc_of_check hO hTA hok h (.of_eq hi) hc (plainCheck_sort hpl) hb hpf hef hls hL hgt
  have hW1 : ∀ Q, (varOracle O C R0 Re LC.entries).TypingWF Q := fun Q =>
    varOracle_typingWF hO hTA hR hne (hTW Q)
  have h1 : (varOracle O C R0 Re LC.entries).Sound := encOracle_sound hO hTA hR hne
  intro vs hs
  have hs' : Solves O R0 vs := by
    simp only [coverCheck, Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨hty, hq⟩ := hs
    have e : R0.vars.map (fun p => R0.tyOf p.1 p.2) = R0.vars.map Prod.snd := by
      simp [InputRead.tyOf, h.1.1.1.1.2]
    rw [e] at hty
    exact ⟨hty.imp fun _ _ h => h.elim (·.2.1) (·.1), hq⟩
  obtain ⟨vs', hs1⟩ := solution_vars hO hTA hR (hTW _) hok h (.of_eq hi) hc (unintsAt_nil hun) hne htot
    hfns hsc hvc hvs (sigOfCheck_sound hc).2.1 how hel hf hk hs'
  exact hno _ h1 hW1 (encOracle_respects hO hTA hR hne) (encOracle_extCoherent hO hR hne hE)
    (interpsTyped_of_check (R := Re) (is := Re.interps) h1
      (fun K V _ _ _ _ _ _ _ _ => (hW1 _).admits _ _) (by rw [hi]; exact hm)) vs' hs1

end

end Inox.BagInput
