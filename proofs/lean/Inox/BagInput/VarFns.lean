/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.BagInput.Functions
import Inox.BagInput.LamsEncOf
import Inox.BagInput.CheckFns
import Inox.BagInput.InvFwd
import Inox.DataResults

/-!
# Inputs with bags whose variables are functions

Where no quantifier of the input ranges over functions, a solution needs an encoding of each function
that it gives to a variable, and no more (`posTy_enc`): the encoded program may admit every function, as
the oracle of the input does. `solution_vars` gives a solution of the encoded input under an oracle
that admits what the given oracle does (`varOracle_typingWF`), so that the refutation of the encoded
input under the oracles that admit every function applies (`Inox.Certify.linkedWhy_sound`).

The coverage reads the types of the variables this way in `Coverage.varFns` (`varsCover`), where
its check accepts the constraints and the functions of the input without quantifiers over functions.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined Inox.BagInput.MergeTyped

/-- Whether the type `t` of the kind `k` is of `PosTy`, with the types of functions of `G` and the sorts `F` at
type arguments, and where kinds are of `argFo` for the sorts `A`. -/
def posTyCheck (N : Names) (S : CSig) (T0 : Nat → Ty) (Te : Types) (own : List Nat) (A : Id → Bool)
    (G : List (Ty × Kind)) (F : List (Id × List Ty × Kind)) : Ty → Kind → Bool
  | t, k =>
    (argTyCheck N S Te t k && bagsOfCheck Te own t && argFo A k) ||
    match t, k with
    | .ADTType s args, k => F.any fun r => r.1 == s && tysEq r.2.1 args && kindEq r.2.2 k
    | .FunctionType ts u, .fn ks k =>
      (G.any fun p => tyEq p.1 (atTy T0 Te (.FunctionType ts u)) && kindEq p.2 (.fn ks k)) &&
        argTyCheck N S Te (.TupleType ts) (.tuple ks) && bagsOfCheck Te own (.TupleType ts) &&
        argFo A (.tuple ks) && posTyCheck N S T0 Te own A G F u k
    | .TupleType (t :: ts), .tuple (k :: ks) =>
      posTyCheck N S T0 Te own A G F t k && posTyCheck N S T0 Te own A G F (.TupleType ts) (.tuple ks)
    | .SetType t, .set k => noBag N t && posTyCheck N S T0 Te own A G F t k
    | .MapType t u, .map kk kv => noBag N t && noBag N u && posTyCheck N S T0 Te own A G F t kk &&
      posTyCheck N S T0 Te own A G F u kv
    | _, _ => false
termination_by t => sizeOf t

theorem posTyCheck_sound {N : Names} {S : CSig} {T0 : Nat → Ty} {Te : Types} {own : List Nat} {A : Id → Bool}
    {G : List (Ty × Kind)} {F : List (Id × List Ty × Kind)} {ok : Nat → Prop} (h : ∀ i ∈ own, ok i) :
    ∀ (n : Nat) {t : Ty} {k : Kind}, sizeOf t < n → posTyCheck N S T0 Te own A G F t k = true →
      PosTy S.sig N (TeOf Te) (fun A => ∀ i, TeOf Te i A → ok i) (argFo A · = true)
        (fun t k => (atTy T0 Te t, k) ∈ G) (fun s args k => (s, args, k) ∈ F) t k
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, t, k, hn, hc => by
    rw [posTyCheck.eq_def] at hc
    simp only [Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · simp only [Bool.and_eq_true] at hc
      exact .base (argTyCheck_sound _ (Nat.lt_succ_self _) hc.1.1)
        (bagsOfCheck_sound h _ (Nat.lt_succ_self _) hc.1.2) hc.2
    · split at hc
      · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨s', args', k'⟩, hm, ⟨rfl, ha⟩, hk⟩ := hc
        cases tysEq_eq ha
        cases kindEq_eq hk
        exact .sort hm
      · next ts u ks k =>
        simp only [Bool.and_eq_true, List.any_eq_true] at hc
        obtain ⟨⟨⟨⟨⟨⟨t', k'⟩, hm, ht, hk⟩, h1⟩, h2⟩, h4⟩, h3⟩ := hc
        cases tyEq_eq ht
        cases kindEq_eq hk
        exact .fn hm (argTyCheck_sound _ (Nat.lt_succ_self _) h1)
          (bagsOfCheck_sound h _ (Nat.lt_succ_self _) h2) h4
          (posTyCheck_sound h n (by simp at hn; omega) h3)
      · simp only [Bool.and_eq_true] at hc
        exact .tupleCons (posTyCheck_sound h n (by simp at hn; omega) hc.1)
          (posTyCheck_sound h n (by simp at hn ⊢; omega) hc.2)
      · simp only [Bool.and_eq_true] at hc
        exact .set (posTyCheck_sound h n (by simp at hn; omega) hc.2) hc.1
      · simp only [Bool.and_eq_true] at hc
        exact .map (posTyCheck_sound h n (by simp at hn; omega) hc.1.2)
          (posTyCheck_sound h n (by simp at hn; omega) hc.2) hc.1.1.1 hc.1.1.2
      · cases hc

/-- `PosTy` at a signature with more elements. -/
theorem _root_.Inox.Encoded.PosTy.move {S : Sig} {ek : Nat → Kind}
    {fa : Id → List Ty → Option (List Kind × Kind)} {ta : Id → List Ty → Bool} {qt : Nat → Bool}
    {fu : Id → List Nat → Option (List Kind × Kind)} {fl tot : Id → List Nat → Bool}
    (hX : S.Extends ek fa ta qt fu fl tot) {N : Names} {Te : Nat → Ty → Prop}
    {ok : Ty → Prop} {F : Kind → Prop} {G : Ty → Kind → Prop} {D : Id → List Ty → Kind → Prop}
    {t : Ty} {k : Kind} (h : PosTy S N Te ok F G D t k) :
    PosTy (S.withElems ek fa ta qt fu fl tot) N Te ok F G D t k := by
  induction h with
  | base h ho hF => exact .base (h.move hX) ho hF
  | sort h => exact .sort h
  | fn hg hts ho hF _ ih => exact .fn hg (hts.move hX) ho hF ih
  | tupleCons _ _ ih ihr => exact .tupleCons ih ihr
  | set _ hn ih => exact .set ih hn
  | map _ _ hn hn' ih ihv => exact .map ih ihv hn hn'

/-- What an environment makes of a type of `PosTy`, from what it makes of the types of elements
(`atTy_eq`), where the types of the sorts of `D` have no type parameters. -/
theorem atTy_pos {O : Oracle} {N : Names} {Q : Nat → Bool} {T0 : Nat → Ty} {Te : Types}
    {tys tys' : List TypeBinding}
    (hO : O.Sound) (hr : ∀ p ∈ Te, tyEq p.2 p.2 = true) (hT : TysAt O N Q (TeOf Te) T0 tys tys') {S : Sig}
    {ok : Ty → Prop} {F : Kind → Prop} {G : Ty → Kind → Prop} {D : Id → List Ty → Kind → Prop}
    (hD : ∀ s args k, D s args k → O.resolve tys (.ADTType s args) = .ADTType s args) {t : Ty} {k : Kind}
    (h : PosTy S N (TeOf Te) ok F G D t k) (hx : erase (O.resolve tys t) = O.resolve tys t) :
    O.resolve tys t = atTy T0 Te t := by
  have e : ∀ ts, O.resolve tys (.TupleType ts) = .TupleType (O.resolve_all tys ts) := fun ts => by
    rw [hO.resolve]
  induction h with
  | base h _ _ => exact atTy_arg hO hr hT h hx
  | sort h =>
    rw [atTy]
    case _ => exact getD_eq hO hT hx (hD _ _ _ h)
    all_goals simp
  | @fn ts u _ _ _ hts _ _ _ ihu =>
    have hx' := hx
    rw [hO.resolve] at hx'
    simp only [erase, Ty.FunctionType.injEq] at hx'
    have h1 : erase (O.resolve tys (.TupleType ts)) = O.resolve tys (.TupleType ts) := by
      rw [e]; simp only [erase, hx'.1]
    rw [atTy]
    refine getD_eq hO hT hx ?_
    rw [← atTy_arg hO hr hT hts h1, ← ihu hx'.2]
    rw [e, hO.resolve]
    rfl
  | @tupleCons t ts _ _ _ _ ih ihr =>
    have hx' := hx
    rw [e, hO.resolve_all] at hx'
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at hx'
    have h2 : erase (O.resolve tys (.TupleType ts)) = O.resolve tys (.TupleType ts) := by
      rw [e]; simp only [erase, hx'.2]
    rw [atTy]; exact getD_eq hO hT hx (by rw [consTy_eq hO, ih hx'.1, ihr h2])
  | @set t _ _ _ ih =>
    have e : O.resolve tys (.SetType t) = .SetType (O.resolve tys t) := by rw [hO.resolve]
    have hx1 := hx
    rw [e] at hx1
    simp only [erase, Ty.SetType.injEq] at hx1
    rw [atTy]; exact getD_eq hO hT hx (by rw [e, ih hx1])
  | @map t u _ _ _ _ _ _ ih ihv =>
    have e : O.resolve tys (.MapType t u) = .MapType (O.resolve tys t) (O.resolve tys u) := by rw [hO.resolve]
    have hx1 := hx
    rw [e] at hx1
    simp only [erase, Ty.MapType.injEq] at hx1
    rw [atTy]; exact getD_eq hO hT hx (by rw [e, ih hx1.1, ihv hx1.2])

/-- Whether the type `t` of the kind `k` is of `PosTy`, with the types of functions of the coverage, the
sorts without functions of the coverage, and the sorts `F`, whose values hold functions. -/
def foPosTyCheck (C : Coverage) (F : List (Id × List Ty × Kind)) (Te : Types) (t : Ty) (k : Kind) : Bool :=
  posTyCheck C.names C.sig (elemTy C.elems) Te C.own (foOf C.sig) C.fnKinds F t k

/-- The sorts of the coverage whose fields hold functions in types of `foPosTyCheck` with these sorts, or in
types that refine such types (`DataSortsInv`). -/
def dataSorts (C : Coverage) (Ps P : Program) : List (Id × List Ty × Kind) :=
  keepAll (fun F => sortInvCheck C (fnRefs C Ps P) (foPosTyCheck C F C.elems) Ps P F) (C.fnSorts.length + 1)
    C.fnSorts

/-- Whether the types of elements `Te` are below the elements that the solution adds, and equal to
themselves. -/
def typesBelow (C : Coverage) (Te : Types) : Bool :=
  Te.all fun p => tyEq p.2 p.2 && decide (p.1 < top C)

/-- Whether the types of the variables that hold functions are without refinements, encoded, and hold
functions as `foPosTyCheck` says, with the sorts `F`. -/
def varFnsCheck (C : Coverage) (F : List (Id × List Ty × Kind)) : Bool :=
  C.varFns.all fun (Te, k, t, t') =>
    tyEq (erase t) t && tyEq (encTy C.names t) t' && typesBelow C Te && foPosTyCheck C F Te t k

/-- Whether the invariants of the sorts of the coverage whose fields hold functions, and the predicates that
refine the types of these fields, are encoded. -/
def varSortsCheck (C : Coverage) (Ps P : Program) : Bool :=
  C.fnSorts.isEmpty || typesBelow C C.elems && invsFwdCheck C && refsFwdCheck C (fnRefs C Ps P)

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
  plain : ∀ Te tys tys', TysAt O C.names (sigOf C).quant (TeOf Te) (elemsAt C) tys tys' → ∀ t k,
    PosTy (sigOf C) C.names (TeOf Te) (fun A => ∀ i, TeOf Te i A →
      OwnedC O Re.program C.names (relAt O C R0 Re) (elemsAt C) i) (fun _ => True)
      (fun t k => (atTy (elemTy C.elems) Te t, k) ∈ C.fnKinds) (fun s args k => (s, args, k) ∈ C.fnSorts)
      t k → erase t = t → plain (encTy C.names (O.resolve tys t))

/-- The sorts `F`, whose values hold functions, are sorts of the coverage at type arguments without type
parameters, whose values have encodings and are the same where these are. -/
def SortsPos (O : Oracle) (C : Coverage) (R0 Re : InputRead) (F : List (Id × List Ty × Kind)) : Prop :=
  ∀ s args k, (s, args, k) ∈ F → (s, args, k) ∈ C.fnSorts ∧
    (∀ tys, O.resolve tys (.ADTType s args) = .ADTType s args) ∧
    EncPos O R0.program Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C)
      (sigOf C) (.ADTType s args) k ∧
    SameTy O R0.program Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C)
      (sigOf C) (.ADTType s args) k

/-- The checks of the signature of a coverage that the functions of its variables take: functions of the
signature are total, the kinds of the type parameters of sorts have no functions, and, where bodies may
assume propositions, the input has total functions. -/
def varSigCheck (C : Coverage) (P0 : Program) : Bool :=
  C.sig.sig.totalFns && foKind (foOf C.sig) C.sig.paramKind && (!C.sig.asms || totalProg P0)

/-- `varOracle` admits the encodings of the functions of the types of `foPosTyCheck`, and these have
encodings, in environments of the types of elements. -/
theorem admitsFwd_of (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hTWF : O.TypingWF Re.program)
    (hne : R0.program ≠ Re.program) {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) {Te : Types}
    {tys tys' : List TypeBinding} (hTe : typesBelow C Te = true)
    (hT : TysAt (varOracle O C R0 Re Ls) C.names (sigOf C).quant (TeOf Te) (elemsAt C) tys tys') {S : Sig} {ok : Ty → Prop}
    {K : Kind → Prop} {D : Id → List Ty → Kind → Prop} (hD : ∀ s args k, D s args k →
      (varOracle O C R0 Re Ls).resolve tys (.ADTType s args) = .ADTType s args)
    {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind}
    (hpt : PosTy S C.names (TeOf Te) ok K (fun t k => (atTy (elemTy C.elems) Te t, k) ∈ C.fnKinds) D
      (.FunctionType ts u) (.fn ks k))
    (hg : (atTy (elemTy C.elems) Te (.FunctionType ts u), .fn ks k) ∈ C.fnKinds)
    (ee : erase ((varOracle O C R0 Re Ls).resolve tys (.FunctionType ts u)) =
      (varOracle O C R0 Re Ls).resolve tys (.FunctionType ts u)) :
    AdmitsFwd (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
      (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C)
      ((varOracle O C R0 Re Ls).resolve tys (.FunctionType ts u)) (.fn ks k) := by
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hs1 : SameRest O (varOracle O C R0 Re Ls) := encOracle_same hO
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
  rw [hrel, hveq] at hro
  generalize varOracle O C R0 Re Ls = O1 at *
  simp only [typesBelow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hTe
  have hT0 : TysAt O1 C.names (sigOf C).quant (TeOf Te) (elemTy C.elems) tys tys' :=
    ⟨fun i T h => elemsAt_lt (hTe (i, T) h).2 ▸ hT.1 i T h,
      fun i T h => elemsAt_lt (hTe (i, T) h).2 ▸ hT.2.1 i T h, hT.2.2.1,
      fun i T h hq => elemsAt_lt (hTe (i, T) h).2 ▸ hT.2.2.2 i T h hq⟩
  have er : O1.resolve tys (.FunctionType ts u) = atTy (elemTy C.elems) Te (.FunctionType ts u) :=
    atTy_pos hO1 (fun p hp => (hTe p hp).1) hT0 hD hpt ee
  refine ⟨fun f f' hr hc => ?_, fun f hf1 => ?_⟩
  · obtain ⟨ps, b, e, rfl⟩ := relE_closure hO1 hr
    unfold admitted
    simp only [hc, Bool.true_and, Bool.or_eq_true]
    exact .inr (hadO _ _)
  · rw [er] at hf1 ee ⊢
    rw [hty1] at hf1
    obtain ⟨w, f', q, h1, h2⟩ := hf _ _ hg ee f hf1
    rw [hrel, hveq, hro] at h1
    exact ⟨w, f', q, h1, by rw [← ha, hl]; exact h2⟩

/-- The values of the types of `foPosTyCheck` have encodings under `varOracle`, in environments of the
types of elements, and what relates to a value of such a type and is admitted is of the encoded type. -/
theorem foPos_enc (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hTWF : O.TypingWF Re.program)
    (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (mergeInterps C.plain.sig Re)) (hc : sigOfCheck C = true) (hQc : PolyQClosed C)
    (hU : UnintsAt C R0.program Re.program (elemsAt C)) (hne : R0.program ≠ Re.program)
    (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true) {n : Nat}
    (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true) (hel : elemsCheck C R0 Re n = true)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) {plain : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) {Te : Types} {tys tys' : List TypeBinding}
    (hTe : typesBelow C Te = true)
    (hT : TysAt (varOracle O C R0 Re Ls) C.names (sigOf C).quant (TeOf Te) (elemsAt C) tys tys')
    {F : List (Id × List Ty × Kind)} (hD : SortsPos (varOracle O C R0 Re Ls) C R0 Re F) {t : Ty} {k : Kind}
    (hc' : foPosTyCheck C F Te t k = true) (ht : erase t = t) :
    erase ((varOracle O C R0 Re Ls).resolve tys t) = (varOracle O C R0 Re Ls).resolve tys t ∧
      EncPos (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
        (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C)
        ((varOracle O C R0 Re Ls).resolve tys t) k ∧
      SameTy (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
        (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C)
        ((varOracle O C R0 Re Ls).resolve tys t) k := by
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hR1 : (varOracle O C R0 Re Ls).Respects := encOracle_respects hO hTW hR hne
  have hcov := tysAt_cover hO1 hT1 hok h hi hc (Q := (sigOf C).quant)
  have hadm := fun {S ok K D} => @admitsFwd_of O C R0 Re hO hTW hR hTWF hne _ hf _ _ _ hTe hT S ok K D
  obtain ⟨hp, -, -, hfa, -, -⟩ := sigOfCheck_sound hc
  obtain ⟨hF, hB, hfx⟩ := coverCheck_sigOf_fixed hO1 hT1 hok h hi hc
  have hFn := funs_sigOf hO1 hok hfa (sigOfCheck_plainFuns hc) (sigOfCheck_sound hc).2.2.1 hQc hF hU
  have hSo : (sigOf C).Ok := sigOk_sound hok.1
  have hs : FnTyping.SameFns R0.program Re.program := by
    simp only [FnTyping.SameFns, InputRead.program, htot]
  simp only [varSigCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsc
  obtain ⟨⟨ht0, hpk⟩, hna⟩ := hsc
  have hna := hna.imp id totalProg_sound
  have ownd := own_of_check (sigOfCheck_sound hc).1 hbl hB hfx how
  have elems := elems_of_check hO1 hT1 hok h hi hc hbl hel
  generalize varOracle O C R0 Re Ls = O1 at *
  have hpos := (posTyCheck_sound ownd _ (Nat.lt_succ_self _) hc').move (sigOf_extends hfa)
  exact posTy_enc hB hR1 hk.keeps hSo hFn ht0 (ftOf_same hs) hna
    (coverCheck_fo_sigOf h hp).1 (coverCheck_fo_sigOf h hp).2 hpk hFn.2.2.2 hs hT elems
    (fun ks k f f' hr => apply_alike_base hB hSo hFn hR1 (ftOf_same hs) ht0 hr) hpos
    (fun t k h => hk.plain Te tys tys' hT t k (h.mono id id fun hs => (hD _ _ _ hs).1))
    (fun _ _ _ _ hpt hg ee => hadm (fun s args k hs => (hD s args k hs).2.1 tys) hpt hg ee)
    (fun s args k hs => ⟨(hD s args k hs).2.1 tys, (hD s args k hs).2.2⟩) ht

/-- The values of the sorts `dataSorts` have encodings under `varOracle`. -/
theorem dataSorts_sound (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hTWF : O.TypingWF Re.program)
    (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (mergeInterps C.plain.sig Re)) (hc : sigOfCheck C = true) (hQc : PolyQClosed C)
    (hU : UnintsAt C R0.program Re.program (elemsAt C)) (hne : R0.program ≠ Re.program)
    (htot : R0.total = Re.total) (hfns : C.sig.fns = []) (hsc : varSigCheck C R0.program = true)
    (hvs : varSortsCheck C R0.program Re.program = true) {n : Nat} (hbl : belowCheck C = true)
    (how : ownCheck C R0 Re n = true) (hel : elemsCheck C R0 Re n = true)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) {plain : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) :
    SortsPos (varOracle O C R0 Re Ls) C R0 Re (dataSorts C R0.program Re.program) := by
  have hsub : ∀ {e}, e ∈ dataSorts C R0.program Re.program → e ∈ C.fnSorts := keepAll_sub _
  simp only [varSortsCheck, Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true] at hvs
  rcases hvs with hvs | ⟨⟨hTe, hin⟩, href⟩
  · intro s args k hs
    have := hsub hs
    rw [hvs] at this; cases this
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hR1 : (varOracle O C R0 Re Ls).Respects := encOracle_respects hO hTW hR hne
  have hcov := tysAt_cover hO1 hT1 hok h hi hc (Q := (sigOf C).quant)
  obtain ⟨hp, -, -, hfa, -, -⟩ := sigOfCheck_sound hc
  obtain ⟨hF, hB, hfx⟩ := coverCheck_sigOf_fixed hO1 hT1 hok h hi hc
  have hFn := funs_sigOf hO1 hok hfa (sigOfCheck_plainFuns hc) (sigOfCheck_sound hc).2.2.1 hQc hF hU
  have hSo : (sigOf C).Ok := sigOk_sound hok.1
  have hs : FnTyping.SameFns R0.program Re.program := by
    simp only [FnTyping.SameFns, InputRead.program, htot]
  simp only [varSigCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsc
  obtain ⟨⟨ht0, hpk⟩, hna⟩ := hsc
  have hna := hna.imp id totalProg_sound
  have ownd := own_of_check (sigOfCheck_sound hc).1 hbl hB hfx how
  have elems := elems_of_check hO1 hT1 hok h hi hc hbl hel
  have hadm := fun {S ok K D} => @admitsFwd_of O C R0 Re hO hTW hR hTWF hne _ hf _ _ _ hTe hcov S ok K D
  generalize varOracle O C R0 Re Ls = O1 at *
  have sorts : DataSortsInv O1 R0.program Re.program (sigOf C) C.names _ _ _ := (sortInvCheck_sound hO1 (C := C) (refs := fnRefs C R0.program Re.program)
    (fun t k h => (posTyCheck_sound ownd _ (Nat.lt_succ_self _) h).move (sigOf_extends hfa))
    (F := dataSorts C R0.program Re.program) (keepAll_all _ _)).move
  -- no quantifier ranges over functions
  have hW : OneWay O1 R0.program Re.program C.names (relAt O1 C R0 Re) (fun _ => veq O1 R0.program)
      (elemsAt C) (sigOf C) := fun _ _ _ _ ⟨_, h, _⟩ => by simp [hfns] at h
  obtain ⟨hpe, hsk⟩ := coverCheck_skips h
  intro s args k hd
  have r0 := Inox.Bridge.resolve_empty hO1
  exact ⟨hsub hd, (sorts s args k hd).2.1, dataSorts_pos hB hR1 hk.keeps hSo hFn ht0 (ftOf_same hs) hna
    (coverCheck_fo_sigOf h hp).1 (coverCheck_fo_sigOf h hp).2 hpk hFn.2.2.2 hs hcov elems
    (fun ks k f f' hr => apply_alike_base hB hSo hFn hR1 (ftOf_same hs) ht0 hr)
    (fun t k h ht => by
      have := hk.plain C.elems [] [] hcov t k (h.mono id id hsub) ht
      rwa [r0] at this)
    (fun ts u ks k hpt hg ht => by
      have := hadm (fun s args k hs => (sorts s args k hs).2.1 []) hpt hg (by rw [r0]; exact ht)
      rwa [r0] at this) sorts
    (fun s args k hs tps _ => predsFwd_of_check hB hok hfa hFn hW hpe hsk hR1 hT1 href (tysAt_cover hO1 hT1 hok h hi hc))
    (fun s args k hs => invsFwd_of_check hB hok hfa hFn hW hpe hsk hR1 hT1 hin hcov (hsub hs)) hd⟩

/-- The values of the types `C.varFns` have encodings under `varOracle`. -/
theorem varsFwd_of (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hTWF : O.TypingWF Re.program)
    (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (mergeInterps C.plain.sig Re)) (hc : sigOfCheck C = true) (hQc : PolyQClosed C)
    (hU : UnintsAt C R0.program Re.program (elemsAt C)) (hne : R0.program ≠ Re.program)
    (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true) {n : Nat}
    (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true) (hel : elemsCheck C R0 Re n = true)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) {plain : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) {F : List (Id × List Ty × Kind)}
    (hD : SortsPos (varOracle O C R0 Re Ls) C R0 Re F) (hvc : varFnsCheck C F = true) :
    VarsFwd (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
      (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C) C.varFns := by
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hR1 : (varOracle O C R0 Re Ls).Respects := encOracle_respects hO hTW hR hne
  have hfr := Inox.Rules.fRespects_noGraph_answered (P := R0.program) hO1 hR1 hT1
  intro Te k t t' hm tys tys' hT vars vars' v hv
  have hv1 := List.all_eq_true.1 hvc _ hm
  simp only [Bool.and_eq_true] at hv1
  obtain ⟨⟨⟨he1, he2⟩, hTe⟩, hdc⟩ := hv1
  cases tyEq_eq he2
  obtain ⟨e, hpos, -⟩ :=
    foPos_enc hO hTW hR hTWF hok h hi hc hQc hU hne htot hsc hbl how hel hf hk hTe hT hD hdc (tyEq_eq he1)
  obtain ⟨w, v', h1, h2, h3⟩ := FwdBelow.typed hO1 hT1 hT e (hpos.below hT1) vars vars' hv
  exact ⟨w, v', h1, .inr hfr, h2, h3⟩

/-- A solution of the input gives one of the encoded input under `varOracle`, where the checks hold and no
quantifier ranges over functions. -/
theorem solution_vars (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hTWF : O.TypingWF Re.program)
    (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (mergeInterps C.plain.sig Re)) (hc : sigOfCheck C = true) (hQc : PolyQClosed C)
    (hU : UnintsAt C R0.program Re.program (elemsAt C)) (hne : R0.program ≠ Re.program)
    (htot : R0.total = Re.total) (hfns : C.sig.fns = []) (hsc : varSigCheck C R0.program = true)
    (hvc : varFnsCheck C (dataSorts C R0.program Re.program) = true)
    (hvs : varSortsCheck C R0.program Re.program = true)
    {n : Nat} (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true)
    (hel : elemsCheck C R0 Re n = true) {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) {plain : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) {vs : List Value} (hs : Solves O R0 vs) :
    ∃ vs', InputSolution (varOracle O C R0 Re Ls) Re vs' :=
  solution_at (hQc := hQc) (encOracle_sound hO hTW hR hne) (encOracle_answered hO hTW hR hne) hok h hi hc hU
    (fun _ _ _ _ ⟨_, h, _⟩ => by simp [hfns] at h)
    (varsFwd_of hO hTW hR hTWF hok h hi hc hQc hU hne htot hsc hbl how hel hf hk
      (dataSorts_sound hO hTW hR hTWF hok h hi hc hQc hU hne htot hfns hsc hvs hbl how hel hf hk) hvc)
    (hs.sameAt (encOracle_sameAt hO hTW hR hne))

end

end Inox.BagInput
