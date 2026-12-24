/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.BagInput.VarFns
import Inox.BagInput.ClosureHook
import Inox.FnTyAdmits
import Inox.FnSortsArg

/-!
# The oracle of the encoded input admits the closures of its lambdas

`varOracle_admitsLams`: the oracle `varOracle` admits the closures of the lambdas `es` of the encoded input
(`Oracle.AdmitsLams`; `InputRead.lams Re` in the assembly), where `exactLamsCheck` holds. This is the form that
`linkedWhy_sound` takes. The lambdas have parameters, results and captured values of any of the types that
quantifiers may range over: a closure of the encoded input that Inox types relates to a closure of the input
that is of the type, as functions of the input are typed where their encodings are (`fnTy_fn_back`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

section
variable {O : Oracle} {L : BagLink} {C : Coverage} {R0 Re : InputRead}

/-- The elements of `checkedAt` are typed in the input where they relate and check. -/
theorem ownedBack_of_checkedAt (hbl : belowCheck C = true) (hfx : ElemsFixed O C Re) {inv bi eq b1 b2 : Id}
    (hB : BaseCore O R0.program Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C)
      (sigOf C) inv bi eq b1 b2) {n i m : Nat} (h : checkedAt C (checkedRanges C R0 Re m) n i = true) :
    OwnedBack O R0.program (relAt O C R0 Re) (elemsAt C) i := by
  rw [checkedAt, Bool.and_eq_true] at h
  have hi : i < top C := by
    by_contra hi
    rw [sig_quant_ge hi] at h
    cases h.1
  have hb : ∀ i, i < top C → kindBelow (top C) (elemKindAt C.sig i) = true := fun i hi => by
    simp only [belowCheck, Bool.and_eq_true, List.all_eq_true] at hbl
    exact hbl.1.1.1.1 i (List.mem_range.2 hi)
  have hc := checked_move (S := C.sig.noPreds.sig) (S' := sigOf C) (T0 := elemTy C.elems)
    (κ := elemKindAt C.sig.noPreds) (T0' := elemsAt C) (κ' := κOf C) (n := top C)
    (D' := fun j => C.sig.sig.quant j = true) rfl (fun i => elemsAt_lt) (fun i => κOf_lt) hb
    (fun _ _ hd => hd)
    (checkedCheck_sound n h.2) (hb i hi)
  rw [← elemsAt_lt hi, show elemKindAt C.sig.noPreds i = κOf C i from (κOf_lt hi).symm] at hc
  exact elems_ownedBack hB (sortsChecked_of hbl hfx m) hc

/-- The elements that quantifiers range over are typed in the input where they relate to a typed value and
check, where `elemsCheck` holds. -/
theorem elemsBack_of_check (hO : O.Sound) (hTW : O.Answered) (hok : C.Ok)
    (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (mergeInterps C.plain.sig Re))
    (hc : sigOfCheck C = true) (hbl : belowCheck C = true) {n : Nat} (he : elemsCheck C R0 Re n = true)
    (hW : ∀ d, (sigOf C).sorts C.names.wbag ≠ some d) :
    ∀ i, (sigOf C).quant i = true → ∀ gt v v', relAt O C R0 Re i v v' →
      O.has_type Re.program (.Env [] []) v' (encTy C.names (elemsAt C i)) = true →
      ValChecks O R0.program gt (elemsAt C i) v →
        O.has_type R0.program (.Env [] []) v (elemsAt C i) = true := by
  intro i hq gt v v' hr hv hv'
  obtain ⟨hF, hB, hfx⟩ := coverCheck_sigOf_fixed hO hTW hok h hi hc
  by_cases hl : i < top C
  swap
  · obtain ⟨a, he, hk⟩ := sigOf_quant_ge hl hq
    have hc' : Encoded.Checked (sigOf C) (elemsAt C) (κOf C) (fun j => (sigOf C).quant j = true)
        (fun _ _ _ => False) (elemsAt C i) (κOf C i) := by rw [he, hk]; exact .tparam a
    exact elems_ownedBack hB.toBaseCore (P := Re.program) (fun _ _ _ hg => hg.elim) hc' gt v v' hr hv'
  rw [sigOf_quant_lt hl] at hq
  have he := List.all_eq_true.1 he i (List.mem_range.2 hl)
  simp only [hq, Bool.not_true, Bool.false_or, Bool.or_eq_true] at he
  rcases he with he | he
  · exact ownedBack_of_checkedAt hbl hfx hB.toBaseCore he gt v v' hr hv'
  obtain ⟨hI, hR⟩ := coverCheck_alikes hO hok h hbl hF hB.toBaseCore
  refine elems_pairBack hB (sigOk_sound hok.1) (Coverage.funs_parts hok hF).2.2 hW
    (fun i h => ownedBack_of_checkedAt hbl hfx hB.toBaseCore h) (pairSorts_of hbl n)
    (fun s args k hs => (hI s args k (keepAll_sub _ hs)).back) (fun s args _ tps _ hl => (hR s args tps hl).back)
    ?_ gt v v' hr hv hv'
  have hbe : ∀ i, i < top C → kindBelow (top C) (elemKindAt C.sig i) = true := fun i hi => by
    simp only [belowCheck, Bool.and_eq_true, List.all_eq_true] at hbl
    exact hbl.1.1.1.1 i (List.mem_range.2 hi)
  rw [κOf_lt hl]
  have := pairCheck_sound n he
  rw [← elemsAt_lt hl] at this
  exact sigOf_eq (C := C) ▸ pairTy_move (fun i => elemsAt_lt) (fun i => κOf_lt) hbe this (hbe i hl)

/-- The sorts whose values hold functions that the lambdas of the input may capture, where the encoded program
admits only encodings: those that quantifiers may range over. -/
def captureSorts (C : Coverage) (R0 Re : InputRead) : List (Id × List Ty × Kind) :=
  if fnSortsOk C R0 Re then C.fnSorts else []

/-- Whether the values of the type `T` of the kind `k` and their encodings correspond in both directions, as
those that quantifiers range over do. -/
def captureTyCheck (C : Coverage) (R0 Re : InputRead) (T : Ty) (k : Kind) : Bool :=
  dataCheck (foFnTyCheck C.names C.sig (elemTy C.elems) C.elems C.own C.fnKinds (foOf C.sig))
    (captureSorts C R0 Re) T k

/-- The check of the lambdas `es` of the encoded input that `varOracle_admitsLams` takes, where the oracle admits
only encodings at some types: they encode lambdas of the certificate `Cc` of the input (`encLamsCheck`), the
types of functions are as `exactFnsCheck` says, and the sorts that they may take as `fnSortsOk` does. -/
def exactLamsCheck (C : Coverage) (g : List (Id × Kind) → Expr → Kind) (R0 Re : InputRead) (Gi Ge : List Inst)
    (Cc : List (LambdaEntry × LamCert)) (es : List LamEntry) : Bool :=
  (exactFns C).isEmpty || exactFnsCheck C && fnSortsOk C R0 Re && encLamsCheck R0.program Re.program Gi Ge C.names C.sig C.elems g
    (captureTyCheck C R0 Re) Cc (exactFns C) es

/-- What the typing of functions of the input takes of the input: evaluation keeps closures admissible (`Keeps`),
at the types of functions that the encoded program admits only the encodings of. -/
structure InKeeps (O : Oracle) (C : Coverage) (R0 Re : InputRead) (plain : Ty → Prop) : Prop where
  keeps : Keeps O R0.program plain
  plain : ∀ t k, FnsTy (sigOf C) C.names (TeOf C.elems) (OwnedBoth O R0.program Re.program C.names (relAt O C R0 Re)
    (elemsAt C) (TeOf C.elems)) (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C)
    (fun s args k => (s, args, k) ∈ argSorts C) t k → erase t = t → plain t

theorem argFnTyCheck_sound {ok : Nat → Prop} (h : ∀ i ∈ C.own, ok i) {t : Ty} {k : Kind}
    (hc : argFnTyCheck C t k = true) :
    FnsTy C.sig.sig C.names (TeOf C.elems) (fun A => ∀ i, TeOf C.elems i A → ok i)
      (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) (fun s args k => (s, args, k) ∈ argSorts C) t k ∧
      argFo (foOf C.sig) k = true := by
  simp only [argFnTyCheck, Bool.and_eq_true] at hc
  exact ⟨fnTyCheck_sound h _ (Nat.lt_succ_self _) hc.1, hc.2⟩

/-- **The functions of the encoded program are the encodings of those of the input**, at the types of functions where
`varOracle` admits only encodings, where the checks hold: by `fnTy_admits`; and the sorts that these functions may
take (`argSorts`) are as `SortsArg` says. These sorts hold functions of types of functions that take none, whose
encodings are the functions of the encoded program first; the sorts follow by `fnSorts_alike`, `sorts_det`,
`sorts_sameAns` and `sorts_back`, and then the types of functions that take them. -/
theorem exactAdmits_of (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects)
    (hTWF : ∀ Q, O.TypingWF Q) (hok : C.Ok)
    (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (mergeInterps C.plain.sig Re))
    (hc : sigOfCheck C = true) (hU : UnintsAt C R0.program Re.program (elemsAt C))
    (hne : R0.program ≠ Re.program) (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true)
    {n : Nat} (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true) (hel : elemsCheck C R0 Re n = true)
    (hpl : ∀ a, lookup_sort R0.sorts C.names.wbag ≠ .Ok a)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) {plain plainS : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) (hkS : InKeeps (varOracle O C R0 Re Ls) C R0 Re plainS)
    (hl : exactFns C ≠ [] → exactFnsCheck C = true ∧ fnSortsOk C R0 Re = true) :
    ExactAdmits O C R0 Re Ls ∧ SortsArg (varOracle O C R0 Re Ls) C R0 Re (argSorts C) := by
  by_cases hx : exactFns C = []
  · exact ⟨fun h => absurd hx h, fun _ _ _ h => by simp [argSorts, hx] at h⟩
  obtain ⟨hG, hfs⟩ := hl hx
  simp only [exactFnsCheck, Bool.and_eq_true] at hG
  obtain ⟨hre, hG⟩ := hG
  have hre := List.all_eq_true.1 hre
  have hG := fun p hp => List.all_eq_true.1 hG p hp
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hR1 : (varOracle O C R0 Re Ls).Respects := encOracle_respects hO hTW hR hne
  have hs1 : SameRest O (varOracle O C R0 Re Ls) := encOracle_same hO
  have hrel : relAt O C R0 Re = relAt (varOracle O C R0 Re Ls) C R0 Re := elems_oracle hs1
  have hveq : veq O R0.program = veq (varOracle O C R0 Re Ls) R0.program := veq_oracle hs1
  have hro := rel_oracle hs1 (P := Re.program) (N := C.names) (R := relAt O C R0 Re)
    (E := fun _ => veq O R0.program) (T0 := elemsAt C) (S := sigOf C)
  have had1 : ∀ t v, admitted (varOracle O C R0 Re Ls) R0.program t v = admitted O R0.program t v :=
    encOracle_admitted_Ps hO hTW hR hne
  have hae := admissible_oracle hO.toSoundRest hO1.toSoundRest
  have hlS : (varOracle O C R0 Re Ls).lambdas R0.program = O.lambdas R0.program := by
    simp [varOracle, encOracle, Oracle.splice, Oracle.withAnswers, hne]
  have hcov := tysAt_cover hO1 hT1 hok h hi hc (Q := (sigOf C).quant)
  have hlt := cover_elems_lt h hc
  have hT0 : TysAt (varOracle O C R0 Re Ls) C.names (sigOf C).quant (TeOf C.elems) (elemTy C.elems) [] [] :=
    ⟨fun i T h => elemsAt_lt (hlt (i, T) h) ▸ hcov.1 i T h,
      fun i T h => elemsAt_lt (hlt (i, T) h) ▸ hcov.2.1 i T h, hcov.2.2.1,
      fun i T h hq => elemsAt_lt (hlt (i, T) h) ▸ hcov.2.2.2 i T h hq⟩
  have r0 := Inox.Bridge.resolve_empty hO1
  have ex : exactFns C = C.fnKinds := (exactFns_or C).resolve_left hx
  have hYs : argSorts C = C.fnSorts := by simp [argSorts, hx]
  obtain ⟨-, -, hfa, -, -⟩ := sigOfCheck_sound hc
  have hS := sigOf_grows hfa
  obtain ⟨hF, hB, hfx⟩ := coverCheck_sigOf_fixed hO1 hT1 hok h hi hc
  have hFn := funs_sigOf hO1 hok hfa (sigOfCheck_plainFuns hc) (sigOfCheck_sound hc).2.1 hF hU
  have hSo : (sigOf C).Ok := sigOk_sound hok.1
  have hs : FnTyping.SameFns R0.program Re.program := by
    simp only [FnTyping.SameFns, InputRead.program, htot]
  simp only [varSigCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsc
  obtain ⟨⟨ht0, hpk⟩, hna⟩ := hsc
  have hna := hna.imp id totalProg_sound
  have hW : ∀ d, (sigOf C).sorts C.names.wbag ≠ some d := fun d hd =>
    hpl _ (hB.sortsS _ d.1 d.2 hd).1
  have ownd : ∀ i ∈ C.own, OwnedC (varOracle O C R0 Re Ls) Re.program C.names
      (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) i ∧
      OwnedBack (varOracle O C R0 Re Ls) R0.program (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) i :=
    fun i hi => ⟨own_of_check hbl hB hfx how i hi,
      ownedBack_of_checkedAt hbl hfx hB.toBaseCore (List.all_eq_true.1 how i hi)⟩
  have elems := elems_of_check hO1 hT1 hok h hi hc hbl hel
  have back := elemsBack_of_check hO1 hT1 hok h hi hc hbl hel hW
  have hel0 : elemsOk C.plain = true := by
    have h0 := h
    simp only [coverCheck, Bool.and_eq_true, decide_eq_true_eq] at h0
    exact h0.1.1.1.1.1.1.1.2
  have same := elems_same hB.toBaseCore (coverCheck_fo_sigOf h).1 (κOf_fo hel0)
  have hap := fun ks k f f' hr => apply_alike_base hB hSo hFn hR1 (ftOf_same hs) ht0 (ks := ks) (k := k)
    (f := f) (f' := f') hr
  -- the input admits the functions that check
  have hAd : ∀ t ps b e, admissible (varOracle O C R0 Re Ls) R0.program
      ((varOracle O C R0 Re Ls).lambdas R0.program) t (.ClosureV ps b e) = true →
      admitted (varOracle O C R0 Re Ls) R0.program t (.ClosureV ps b e) = true := fun t ps b e hv => by
    rw [had1]
    rw [hlS, ← hae] at hv
    unfold admitted
    simp only [hv, (hTWF R0.program).admits, Bool.or_true, Bool.and_self]
  -- the types of functions are their own types in the coverage
  have at0 : ∀ {ok : Ty → Prop} {X : Ty → Kind → Prop} {D : Id → List Ty → Kind → Prop},
      (∀ s args k, D s args k → (varOracle O C R0 Re Ls).resolve [] (.ADTType s args) = .ADTType s args) →
      ∀ {t : Ty} {k : Kind}, FnsTy (sigOf C) C.names (TeOf C.elems) ok X D t k → erase t = t →
        t = atTy (elemTy C.elems) C.elems t :=
    by
      intro ok X D hD t k hft he
      have := atTy_eq hO1 hre hT0 hD hft (by rw [r0]; exact he)
      rwa [r0] at this
  have hasm : C.sig.asms = true → ∀ {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind},
      (.FunctionType ts u, .fn ks k) ∈ exactFns C →
      ArgTy (sigOf C) C.names (TeOf C.elems) (.TupleType ts) (.tuple ks) := fun ha ts u ks k hg => by
    have := hG _ hg
    simp only [Bool.and_eq_true, ha, Bool.not_true, Bool.false_or] at this
    exact (argTyCheck_sound _ (Nat.lt_succ_self _) this.2.2).grow hS
  -- each function that the input admits at these types has an encoding
  have hfw0 : ∀ ts u ks k, (.FunctionType ts u, .fn ks k) ∈ exactFns C →
      erase (.FunctionType ts u) = .FunctionType ts u → ∀ f,
      admitted (varOracle O C R0 Re Ls) R0.program ((varOracle O C R0 Re Ls).resolve [] (.FunctionType ts u)) f = true →
      ∃ w f', equiv_value f w = true ∧ Rel (varOracle O C R0 Re Ls) Re.program C.names
        (relAt (varOracle O C R0 Re Ls) C R0 Re) (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C)
        (sigOf C) (.fn ks k) w f' := fun ts u ks k hg he f hv => by
    rw [r0, had1] at hv
    obtain ⟨w, f', q, h1, -⟩ := hf _ _ (exactFns_sub _ hg) he f (.inr hv)
    rw [hro, hrel, hveq] at h1
    exact ⟨w, f', q, h1⟩
  have henc0 : ∀ ts u ks k, (.FunctionType ts u, .fn ks k) ∈ exactFns C →
      ((sigOf C).cmpArgs ks = true → ArgTy (sigOf C) C.names (TeOf C.elems) (.TupleType ts) (.tuple ks)) →
      erase (.FunctionType ts u) = .FunctionType ts u →
      AdmitsEnc (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
        (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C)
        ((varOracle O C R0 Re Ls).resolve [] (.FunctionType ts u)) (.fn ks k) := fun ts u ks k hg hcmp he => by
    rw [r0]
    exact admitsEnc_of hO hTW hR hok h hi hc hne hf hx ⟨exactFns_sub _ hg, he, C.elems, [], [], ts, u, ks, k, hcov,
      rfl, (r0 _).symm, hcmp⟩
  -- the functions of a type of functions of the coverage, from a derivation of its type with the sorts `D`
  have admD : ∀ {D : Id → List Ty → Kind → Prop},
      (∀ s args k, D s args k → (∀ tys, (varOracle O C R0 Re Ls).resolve tys (.ADTType s args) = .ADTType s args) ∧
        EncAlike (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
          (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C) (.ADTType s args) k ∧
        SameTy (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
          (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C) (.ADTType s args) k) →
      (∀ s args k, D s args k → ((sigOf C).asms = false → TypeDet (varOracle O C R0 Re Ls) R0.program (.ADTType s args)) ∧
        SameAns (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
          (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C) (.ADTType s args) k) →
      (∀ s args k, D s args k → ∀ r r', RelE (varOracle O C R0 Re Ls) Re.program C.names
          (relAt (varOracle O C R0 Re Ls) C R0 Re) (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C)
          (sigOf C) k r r' →
        admissible (varOracle O C R0 Re Ls) R0.program ((varOracle O C R0 Re Ls).lambdas R0.program)
          (.ADTType s args) r = true →
        (varOracle O C R0 Re Ls).has_type Re.program (.Env [] []) r' (encTy C.names (.ADTType s args)) = true →
        (varOracle O C R0 Re Ls).has_type R0.program (.Env [] []) r (.ADTType s args) = true) →
      (∀ s args k, D s args k → (s, args, k) ∈ argSorts C) →
      ∀ {ts u ks k}, FnsTy (sigOf C) C.names (TeOf C.elems) (OwnedBoth (varOracle O C R0 Re Ls) R0.program
          Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) (TeOf C.elems))
          (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) D (.FunctionType ts u) (.fn ks k) →
        erase (.FunctionType ts u) = .FunctionType ts u → argFo (foOf C.sig) (.fn ks k) = true →
        Admits (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
          (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C) (.FunctionType ts u) (.fn ks k) := by
    intro D hD hDd hDb hDY ts u ks k hft he hkf
    have hDr : ∀ s args k, D s args k → (varOracle O C R0 Re Ls).resolve [] (.ADTType s args) = .ADTType s args :=
      fun s args k h => (hD s args k h).1 []
    have up : ∀ {ok : Ty → Prop} {t k}, FnsTy (sigOf C) C.names (TeOf C.elems) ok
        (fun t k => (t, k) ∈ exactFns C ∧ atTy (elemTy C.elems) C.elems t = t) D t k →
        FnsTy (sigOf C) C.names (TeOf C.elems) ok (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C)
          (fun s args k => (s, args, k) ∈ argSorts C) t k :=
      fun h => h.mono (fun _ h => h) (fun _ _ h => by rw [h.2]; exact h.1) hDY
    have hdt : (sigOf C).asms = false ∨ ∀ ts u ks k, ((.FunctionType ts u, .fn ks k) ∈ exactFns C ∧
        atTy (elemTy C.elems) C.elems (.FunctionType ts u) = .FunctionType ts u) →
          erase (.FunctionType ts u) = .FunctionType ts u →
          ArgTy (sigOf C) C.names (TeOf C.elems) (.TupleType ts) (.tuple ks) := by
      by_cases ha : C.sig.asms = true
      · exact .inr fun ts u ks k hg _ => hasm ha hg.1
      · exact .inl (show C.sig.asms = false by simpa using ha)
    have hft := (hft.within he hkf (Nat.lt_succ_self _)).mono (fun _ h => h) (G' := fun t k => (t, k) ∈ exactFns C ∧
      atTy (elemTy C.elems) C.elems t = t) (fun t k hb => by
        have := at0 hDr hb.2.2.1 hb.2.2.2.1
        have h1 : (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C := hb.1
        rw [← this] at h1
        exact ⟨h1, this.symm⟩) fun _ _ _ h => h
    have := fnTy_admits hB hR1 hk.keeps hkS.keeps hSo hFn ht0 (ftOf_same hs) hna (coverCheck_fo_sigOf h).1
      (coverCheck_fo_sigOf h).2 hpk hFn.2.2.2 hs hcov elems back hap hD hDd hDb
      (fun t k hft => hk.plain C.elems [] [] hcov t k (.base (up hft) trivial))
      (fun t k hft het => by rw [r0]; exact hkS.plain t k (up hft) het) same hW hAd hdt
      (fun ts u ks k hg he => hfw0 ts u ks k hg.1 he)
      (fun ts u ks k hg hcmp he => henc0 ts u ks k hg.1 hcmp he)
      _ (Nat.lt_succ_self _) hft he hkf
    rwa [r0] at this
  -- the types of functions without sorts
  have adm0 := @admD NoSorts (fun _ _ _ h => h.elim) (fun _ _ _ h => h.elim) (fun _ _ _ h => h.elim)
    (fun _ _ _ h => h.elim)
  -- the sorts
  have hY : SortsArg (varOracle O C R0 Re Ls) C R0 Re (argSorts C) := by
    have hDS0 : DataSorts (varOracle O C R0 Re Ls) R0.program Re.program (sigOf C) C.names
        (FoFnsTy (sigOf C) C.names (foOf C.sig) (TeOf C.elems) (OwnedBoth (varOracle O C R0 Re Ls) R0.program
          Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) (TeOf C.elems))
          (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C))
        (fun s args k => (s, args, k) ∈ argSorts C) := by
      rw [hYs, ex]
      exact (dataSortsCheck_sound hO1 (foFnTyCheck_sound ownd) hfs).move fun _ _ h => h.move (sigOf_extends hfa)
    have hDC := hDS0.mono_erased (B' := FoFnsTy (sigOf C) C.names (foOf C.sig) (TeOf C.elems)
        (fun A => ∀ i, TeOf C.elems i A → OwnedC (varOracle O C R0 Re Ls) Re.program C.names
          (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) i)
        (Owns (sigOf C) C.names (TeOf C.elems) (OwnedBoth (varOracle O C R0 Re Ls) R0.program
          Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) (TeOf C.elems))
          (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) (foOf C.sig)))
      fun t k hb ht => ⟨(hb.1.owns ht hb.2).mono (fun _ h i hi => (h i hi).1) (fun _ _ h => h)
        (fun _ _ _ h => h), hb.2⟩
    have hDB := hDS0.mono_erased (B' := FoFnsTy (sigOf C) C.names (foOf C.sig) (TeOf C.elems)
        (OwnedBoth (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
          (elemsAt C) (TeOf C.elems))
        (Owns (sigOf C) C.names (TeOf C.elems) (OwnedBoth (varOracle O C R0 Re Ls) R0.program
          Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) (TeOf C.elems))
          (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) (foOf C.sig)))
      fun t k hb ht => ⟨hb.1.owns ht hb.2, hb.2⟩
    have at1 : ∀ {ok : Ty → Prop} {X : Ty → Kind → Prop} {t : Ty} {k : Kind},
        FnsTy (sigOf C) C.names (TeOf C.elems) ok X NoSorts t k → erase t = t → t = atTy (elemTy C.elems) C.elems t :=
      at0 fun _ _ _ h => h.elim
    have p0 : ∀ t k, FnsTy (sigOf C) C.names (TeOf C.elems) (fun A => ∀ i, TeOf C.elems i A →
        OwnedC (varOracle O C R0 Re Ls) Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) i)
        (Owns (sigOf C) C.names (TeOf C.elems) (OwnedBoth (varOracle O C R0 Re Ls) R0.program
          Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) (TeOf C.elems))
          (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) (foOf C.sig)) NoSorts t k → erase t = t →
        plain (encTy C.names ((varOracle O C R0 Re Ls).resolve [] t)) :=
      fun t k hft => hk.plain C.elems [] [] hcov t k (.base (hft.mono (fun _ h => h) (fun _ _ h => h.1)
        fun _ _ _ h => h.elim) trivial)
    have p1 : ∀ t k, PosTy (sigOf C) C.names (TeOf C.elems) (fun A => ∀ i, TeOf C.elems i A →
        OwnedC (varOracle O C R0 Re Ls) Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) i)
        (fun _ => True)
        (Owns (sigOf C) C.names (TeOf C.elems) (OwnedBoth (varOracle O C R0 Re Ls) R0.program
          Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) (TeOf C.elems))
          (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) (foOf C.sig)) NoSorts
        (fun _ _ => False) (fun s args k => (s, args, k) ∈ argSorts C) t k → erase t = t →
        plain (encTy C.names t) := fun t k hp ht => by
      have := hk.plain C.elems [] [] hcov t k (hp.monoAll (fun _ h => h) (fun h => h) (fun _ _ h => h.1)
        (fun _ _ _ h => h.elim) (fun h => h.elim) fun h => by rw [hYs] at h; exact h) ht
      rwa [r0] at this
    have a1 : ∀ ts u ks k, FnsTy (sigOf C) C.names (TeOf C.elems) (fun A => ∀ i, TeOf C.elems i A →
        OwnedC (varOracle O C R0 Re Ls) Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) i)
        (Owns (sigOf C) C.names (TeOf C.elems) (OwnedBoth (varOracle O C R0 Re Ls) R0.program
          Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) (TeOf C.elems))
          (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) (foOf C.sig)) NoSorts
        (.FunctionType ts u) (.fn ks k) →
        Owns (sigOf C) C.names (TeOf C.elems) (OwnedBoth (varOracle O C R0 Re Ls) R0.program
          Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) (TeOf C.elems))
          (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) (foOf C.sig) (.FunctionType ts u) (.fn ks k) →
        ((sigOf C).cmpArgs ks = true → ArgTy (sigOf C) C.names (TeOf C.elems) (.TupleType ts) (.tuple ks)) →
        erase (.FunctionType ts u) = .FunctionType ts u →
        Admits (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
          (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C)
          ((varOracle O C R0 Re Ls).resolve [] (.FunctionType ts u)) (.fn ks k) :=
      fun ts u ks k _ hg _ he => by rw [r0]; exact adm0 hg.2.1 he hg.2.2.2
    have hdt1 : (sigOf C).asms = false ∨ ∀ ts u ks k, FnsTy (sigOf C) C.names (TeOf C.elems) (fun A => ∀ i,
        TeOf C.elems i A → OwnedC (varOracle O C R0 Re Ls) Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
          (elemsAt C) i)
        (Owns (sigOf C) C.names (TeOf C.elems) (OwnedBoth (varOracle O C R0 Re Ls) R0.program
          Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) (TeOf C.elems))
          (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) (foOf C.sig)) NoSorts
        (.FunctionType ts u) (.fn ks k) → erase (.FunctionType ts u) = .FunctionType ts u →
        ArgTy (sigOf C) C.names (TeOf C.elems) (.TupleType ts) (.tuple ks) := by
      by_cases ha : C.sig.asms = true
      · refine .inr fun ts u ks k hft he => ?_
        have hg := (hft.fn_inv (coverCheck_fo_sigOf h).2).1
        have hg1 : (atTy (elemTy C.elems) C.elems (.FunctionType ts u), .fn ks k) ∈ exactFns C := hg.1
        rw [← at1 hg.2.1 he] at hg1
        exact hasm ha hg1
      · exact .inl (show C.sig.asms = false by simpa using ha)
    have hfw1 : ∀ ts u ks k, FnsTy (sigOf C) C.names (TeOf C.elems) (fun A => ∀ i,
        TeOf C.elems i A → OwnedC (varOracle O C R0 Re Ls) Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
          (elemsAt C) i)
        (Owns (sigOf C) C.names (TeOf C.elems) (OwnedBoth (varOracle O C R0 Re Ls) R0.program
          Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) (TeOf C.elems))
          (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) (foOf C.sig)) NoSorts
        (.FunctionType ts u) (.fn ks k) → erase (.FunctionType ts u) = .FunctionType ts u → ∀ f,
        admitted (varOracle O C R0 Re Ls) R0.program ((varOracle O C R0 Re Ls).resolve [] (.FunctionType ts u)) f = true →
        ∃ w f', equiv_value f w = true ∧ Rel (varOracle O C R0 Re Ls) Re.program C.names
          (relAt (varOracle O C R0 Re Ls) C R0 Re) (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C)
          (sigOf C) (.fn ks k) w f' := fun ts u ks k hft he => by
      have hg := (hft.fn_inv (coverCheck_fo_sigOf h).2).1
      have hg1 : (atTy (elemTy C.elems) C.elems (.FunctionType ts u), .fn ks k) ∈ exactFns C := hg.1
      rw [← at1 hg.2.1 he] at hg1
      exact hfw0 ts u ks k hg1 he
    have hdet := fun {t k} (hft : FnsTy _ _ _ _ _ _ t k) => fnTy_det hB hR1 hk.keeps hSo hFn ht0 (ftOf_same hs) hna
      (coverCheck_fo_sigOf h).1 (coverCheck_fo_sigOf h).2 hpk hFn.2.2.2 hs hcov elems hap (fun _ _ _ h => h.elim) p0
      a1 same hdt1 hfw1 (fun _ _ _ h => h.elim) hft
    have hbk := fun {t k} (hft : FnsTy _ _ _ _ _ _ t k) => fnTy_back hB hR1 hk.keeps hSo hFn ht0 (ftOf_same hs) hna
      (coverCheck_fo_sigOf h).1 (coverCheck_fo_sigOf h).2 hpk hFn.2.2.2 hs hcov elems hap (fun _ _ _ h => h.elim) p0
      a1 same hdt1 hfw1 hkS.keeps (fun _ _ _ h => h.elim) (fun _ _ _ h => h.elim)
      (fun t k hft het => by
        rw [r0]; exact hkS.plain t k (hft.mono (fun _ h => h) (fun _ _ h => h.1) (fun _ _ _ h => h.elim)) het)
      hAd hW back hft
    intro s args k hm
    have al := fnSorts_alike hB hR1 hk.keeps hSo hFn ht0 (ftOf_same hs) hna (coverCheck_fo_sigOf h).1
      (coverCheck_fo_sigOf h).2 hpk hFn.2.2.2 hs elems hap hcov p1
      (fun ts u ks k h1 h2 h3 h4 => by have := a1 ts u ks k h1 h2 h3 h4; rwa [r0] at this) hDC hm
    refine ⟨al.1, al.2.1, al.2.2, fun hA0 => sorts_det hO1 hT1 hDC (fun t k hb ht => by
        have := (hdet hb.1 ht hb.2).1 hA0
        rwa [r0] at this) s args k hm,
      sorts_sameAns hB.toBaseCore hDC (fun t k hb ht => by
        have := (hdet hb.1 ht hb.2).2
        rwa [r0] at this) s args k hm,
      sorts_back hO1 hT1 hDB (fun t k hb ht => by
        have := hbk hb.1 ht hb.2
        rwa [r0] at this) s args k hm⟩
  refine ⟨fun _ t0 k0 hfa0 => ?_, hY⟩
  obtain ⟨hm, he, Te, tys, tys', ts, u, ks, k, hTy, e2, e, hcm⟩ := id hfa0
  rw [hO1.resolve] at e
  dsimp only at e
  subst e2
  clear hcm hfa0
  revert hm he
  generalize (varOracle O C R0 Re Ls).resolve_all tys ts = ts' at e
  generalize (varOracle O C R0 Re Ls).resolve tys u = u' at e
  subst e
  clear hTy ts u
  rename_i ts u
  intro he hm
  have hm1 := hm
  rw [← ex] at hm1
  have hg := hG _ hm1
  simp only [Bool.and_eq_true] at hg
  obtain ⟨-, hg, -⟩ := hg
  obtain ⟨hft, hkf⟩ := argFnTyCheck_sound ownd hg
  exact admD (fun s args k h => ⟨(hY s args k h).1, (hY s args k h).2.1, (hY s args k h).2.2.1⟩)
    (fun s args k h => ⟨(hY s args k h).2.2.2.1, (hY s args k h).2.2.2.2.1⟩) (fun s args k h => (hY s args k h).2.2.2.2.2)
    (fun _ _ _ h => h) (hft.move (sigOf_extends hfa)) he hkf

/-- **The oracle `varOracle` admits the lambdas of the encoded input**, where the checks hold and the input
admits its own. -/
theorem varOracle_admitsLams (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects)
    (hTWF : ∀ Q, O.TypingWF Q) (hok : C.Ok)
    (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (mergeInterps C.plain.sig Re))
    (hc : sigOfCheck C = true) (hU : UnintsAt C R0.program Re.program (elemsAt C))
    (hne : R0.program ≠ Re.program) (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true)
    {n : Nat} (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true) (hel : elemsCheck C R0 Re n = true)
    (hpl : ∀ a, lookup_sort R0.sorts C.names.wbag ≠ .Ok a)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) (hEx : ExactAdmits O C R0 Re Ls)
    (hY : SortsArg (varOracle O C R0 Re Ls) C R0 Re (argSorts C)) {plain plainS : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) (hkS : InKeeps (varOracle O C R0 Re Ls) C R0 Re plainS)
    {g : List (Id × Kind) → Expr → Kind} {Gi Ge : List Inst} (hGi : InstsHold R0.program Gi)
    (hGe : InstsHold Re.program Ge) {Cc : List (LambdaEntry × LamCert)} {es : List LamEntry}
    (hx : exactFns C ≠ []) (hl : exactLamsCheck C g R0 Re Gi Ge Cc es = true)
    (hin : O.AdmitsTyped R0.program (Cc.map fun | (.LambdaEntry ps b ctx, _) => (ps, b, ctx))) :
    (varOracle O C R0 Re Ls).AdmitsLams Re.program es := by
  simp only [exactLamsCheck, Bool.or_eq_true, List.isEmpty_iff, hx, false_or, Bool.and_eq_true] at hl
  obtain ⟨⟨hG, -⟩, hcl⟩ := hl
  simp only [exactFnsCheck, Bool.and_eq_true] at hG
  obtain ⟨hre, hG⟩ := hG
  have hre := List.all_eq_true.1 hre
  have hG := fun p hp => List.all_eq_true.1 hG p hp
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hR1 : (varOracle O C R0 Re Ls).Respects := encOracle_respects hO hTW hR hne
  have hs1 : SameRest O (varOracle O C R0 Re Ls) := encOracle_same hO
  have hrel : relAt O C R0 Re = relAt (varOracle O C R0 Re Ls) C R0 Re := elems_oracle hs1
  have hveq : veq O R0.program = veq (varOracle O C R0 Re Ls) R0.program := veq_oracle hs1
  have hro := rel_oracle hs1 (P := Re.program) (N := C.names) (R := relAt O C R0 Re)
    (E := fun _ => veq O R0.program) (T0 := elemsAt C) (S := sigOf C)
  have had1 : ∀ t v, admitted (varOracle O C R0 Re Ls) R0.program t v = admitted O R0.program t v :=
    encOracle_admitted_Ps hO hTW hR hne
  have hae := admissible_oracle hO.toSoundRest hO1.toSoundRest
  have hlS : (varOracle O C R0 Re Ls).lambdas R0.program = O.lambdas R0.program := by
    simp [varOracle, encOracle, Oracle.splice, Oracle.withAnswers, hne]
  have hcov := tysAt_cover hO1 hT1 hok h hi hc (Q := (sigOf C).quant)
  have hcov0 := tysAt_cover hO hTW hok h hi hc (Q := (sigOf C).quant)
  have hlt := cover_elems_lt h hc
  have hTe : typesBelow C C.elems = true := by
    simp only [typesBelow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact fun p hp => ⟨hre p hp, hlt p hp⟩
  have hT0 : TysAt (varOracle O C R0 Re Ls) C.names (sigOf C).quant (TeOf C.elems) (elemTy C.elems) [] [] :=
    ⟨fun i T h => elemsAt_lt (hlt (i, T) h) ▸ hcov.1 i T h,
      fun i T h => elemsAt_lt (hlt (i, T) h) ▸ hcov.2.1 i T h, hcov.2.2.1,
      fun i T h hq => elemsAt_lt (hlt (i, T) h) ▸ hcov.2.2.2 i T h hq⟩
  have r0 := Inox.Bridge.resolve_empty hO1
  -- the types of functions are their own types in the coverage
  have at0 : ∀ {ok : Ty → Prop} {X : Ty → Kind → Prop} {t : Ty} {k : Kind},
      FnsTy (sigOf C) C.names (TeOf C.elems) ok X (fun s args k => (s, args, k) ∈ argSorts C) t k → erase t = t →
        t = atTy (elemTy C.elems) C.elems t :=
    fun hft he => by
      have := atTy_eq hO1 hre hT0 (fun s args k h => (hY s args k h).1 []) hft (by rw [r0]; exact he)
      rwa [r0] at this
  have hex := fun {ok X Y} hY {ts u ks k} =>
    @admitsExact_of O L C R0 Re hO hTW hR hok h hi hc hne _ hEx _ _ _ hTe hcov ok X Y hY ts u ks k
  have ex : exactFns C = C.fnKinds := (exactFns_or C).resolve_left hx
  obtain ⟨-, -, hfa, -, -⟩ := sigOfCheck_sound hc
  have hS := sigOf_grows hfa
  obtain ⟨hF, hB, hfx⟩ := coverCheck_sigOf_fixed hO1 hT1 hok h hi hc
  have hFn := funs_sigOf hO1 hok hfa (sigOfCheck_plainFuns hc) (sigOfCheck_sound hc).2.1 hF hU
  have hSo : (sigOf C).Ok := sigOk_sound hok.1
  have hs : FnTyping.SameFns R0.program Re.program := by
    simp only [FnTyping.SameFns, InputRead.program, htot]
  simp only [varSigCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsc
  obtain ⟨⟨ht0, hpk⟩, hna⟩ := hsc
  have hna := hna.imp id totalProg_sound
  have hW : ∀ d, (sigOf C).sorts C.names.wbag ≠ some d := fun d hd =>
    hpl _ (hB.sortsS _ d.1 d.2 hd).1
  have ownd : ∀ i ∈ C.own, OwnedC (varOracle O C R0 Re Ls) Re.program C.names
      (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) i ∧
      OwnedBack (varOracle O C R0 Re Ls) R0.program (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) i :=
    fun i hi => ⟨own_of_check hbl hB hfx how i hi,
      ownedBack_of_checkedAt hbl hfx hB.toBaseCore (List.all_eq_true.1 how i hi)⟩
  have elems := elems_of_check hO1 hT1 hok h hi hc hbl hel
  have back := elemsBack_of_check hO1 hT1 hok h hi hc hbl hel hW
  have hel0 : elemsOk C.plain = true := by
    have h0 := h
    simp only [coverCheck, Bool.and_eq_true, decide_eq_true_eq] at h0
    exact h0.1.1.1.1.1.1.1.2
  have same := elems_same hB.toBaseCore (coverCheck_fo_sigOf h).1 (κOf_fo hel0)
  have hap := fun ks k f f' hr => apply_alike_base hB hSo hFn hR1 (ftOf_same hs) ht0 (ks := ks) (k := k)
    (f := f) (f' := f') hr
  -- the input admits the functions that check
  have hAd : ∀ t ps b e, admissible (varOracle O C R0 Re Ls) R0.program
      ((varOracle O C R0 Re Ls).lambdas R0.program) t (.ClosureV ps b e) = true →
      admitted (varOracle O C R0 Re Ls) R0.program t (.ClosureV ps b e) = true := fun t ps b e hv => by
    rw [had1]
    rw [hlS, ← hae] at hv
    unfold admitted
    simp only [hv, (hTWF R0.program).admits, Bool.or_true, Bool.and_self]
  have hp : ∀ t k, FnsTy (sigOf C) C.names (TeOf C.elems) (fun A => ∀ i, TeOf C.elems i A →
      OwnedC (varOracle O C R0 Re Ls) Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) i)
      (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) (fun s args k => (s, args, k) ∈ argSorts C) t k → erase t = t →
      plain (encTy C.names ((varOracle O C R0 Re Ls).resolve [] t)) :=
    fun t k hft => hk.plain C.elems [] [] hcov t k (.base hft trivial)
  have hadm : ∀ ts u ks k, FnsTy (sigOf C) C.names (TeOf C.elems) (fun A => ∀ i, TeOf C.elems i A →
      OwnedC (varOracle O C R0 Re Ls) Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) i)
      (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) (fun s args k => (s, args, k) ∈ argSorts C) (.FunctionType ts u) (.fn ks k) →
      (atTy (elemTy C.elems) C.elems (.FunctionType ts u), .fn ks k) ∈ exactFns C →
      ((sigOf C).cmpArgs ks = true → ArgTy (sigOf C) C.names (TeOf C.elems) (.TupleType ts) (.tuple ks)) →
      erase (.FunctionType ts u) = .FunctionType ts u →
      Admits (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
        (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C)
        ((varOracle O C R0 Re Ls).resolve [] (.FunctionType ts u)) (.fn ks k) :=
    fun ts u ks k hft hg hcmp he => hex (fun s args k h => (hY s args k h).1) hft hg hcmp he
  have hdt : (sigOf C).asms = false ∨ ∀ ts u ks k, FnsTy (sigOf C) C.names (TeOf C.elems) (fun A => ∀ i,
      TeOf C.elems i A → OwnedC (varOracle O C R0 Re Ls) Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
        (elemsAt C) i) (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) (fun s args k => (s, args, k) ∈ argSorts C) (.FunctionType ts u)
      (.fn ks k) → erase (.FunctionType ts u) = .FunctionType ts u →
      ArgTy (sigOf C) C.names (TeOf C.elems) (.TupleType ts) (.tuple ks) := by
    by_cases ha : C.sig.asms = true
    · refine .inr fun ts u ks k hft he => ?_
      have hg := (hft.fn_inv (coverCheck_fo_sigOf h).2).1
      rw [← at0 hft he] at hg
      have := hG _ hg
      simp only [Bool.and_eq_true, ha, Bool.not_true, Bool.false_or] at this
      exact (argTyCheck_sound _ (Nat.lt_succ_self _) this.2.2).grow hS
    · exact .inl (show C.sig.asms = false by simpa using ha)
  have hfw : ∀ ts u ks k, FnsTy (sigOf C) C.names (TeOf C.elems) (fun A => ∀ i,
      TeOf C.elems i A → OwnedC (varOracle O C R0 Re Ls) Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
        (elemsAt C) i) (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) (fun s args k => (s, args, k) ∈ argSorts C) (.FunctionType ts u)
      (.fn ks k) → erase (.FunctionType ts u) = .FunctionType ts u → ∀ f,
      admitted (varOracle O C R0 Re Ls) R0.program ((varOracle O C R0 Re Ls).resolve [] (.FunctionType ts u)) f = true →
      ∃ w f', equiv_value f w = true ∧ Rel (varOracle O C R0 Re Ls) Re.program C.names
        (relAt (varOracle O C R0 Re Ls) C R0 Re) (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C)
        (sigOf C) (.fn ks k) w f' := by
    intro ts u ks k hft he f hv
    have hg := (hft.fn_inv (coverCheck_fo_sigOf h).2).1
    rw [← at0 hft he] at hg
    rw [r0, had1] at hv
    obtain ⟨w, f', q, h1, -⟩ := hf _ _ (exactFns_sub _ hg) he f (.inr hv)
    rw [hro, hrel, hveq] at h1
    exact ⟨w, f', q, h1⟩
  have fnsTy : ∀ {t k}, argFnTyCheck C t k = true →
      FnsTy (sigOf C) C.names (TeOf C.elems) (OwnedBoth (varOracle O C R0 Re Ls) R0.program Re.program C.names
        (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) (TeOf C.elems))
        (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) (fun s args k => (s, args, k) ∈ argSorts C) t k ∧ argFo (foOf C.sig) k = true :=
    fun hc => (argFnTyCheck_sound ownd hc).imp (·.move (sigOf_extends hfa)) id
  have hE : (fun _ => veq O R0.program : Nat → Value → Value → Bool) =
      fun _ => veq (varOracle O C R0 Re Ls) R0.program := by rw [hveq]
  refine encOracle_admitsLams hO hTW hR hne hGi hGe hS hcl hB.erased (fun ts u ks k hm => ?_) hcov0
    (fun T k hbT he v' hv => ?_) hin (fun ts u ks k hm f f' hr hadf h1 h2 cg => ?_)
    fun t v => (hTWF Re.program).admits t v
  · have := hG _ hm
    simp only [Bool.and_eq_true] at this
    exact tyEq_eq this.1.1
  · change ∃ v, (varOracle O C R0 Re Ls).has_type R0.program (.Env [] []) v T = true ∧
      RelE (varOracle O C R0 Re Ls) Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C)
        (sigOf C) k v v'
    rw [hE, hrel]
    have hbT : dataCheck _ _ T k = true := hbT
    rw [← ex] at hbT
    have hD : FnSorts (varOracle O C R0 Re Ls) R0.program Re.program (sigOf C) C.names (foOf C.sig) (TeOf C.elems)
        (fun A => ∀ i, TeOf C.elems i A → OwnedC (varOracle O C R0 Re Ls) Re.program C.names
          (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) i)
        (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C)
        (fun s args k => (s, args, k) ∈ captureSorts C R0 Re) := by
      unfold captureSorts
      split
      · next hfs =>
        rw [ex]
        exact (dataSortsCheck_sound hO1 (foFnTyCheck_sound fun i hi => (ownd i hi).1) hfs).move fun _ _ h =>
          h.move (sigOf_extends hfa)
      · exact fun _ _ _ h => by cases h
    have hft := (dataCheck_sound (foFnTyCheck_sound fun i hi => (ownd i hi).1) _ (Nat.lt_succ_self _) hbT).mono
      fun _ _ h => h.move (sigOf_extends hfa)
    have hb := (fnsData_below hB hR1 hk.keeps hSo hFn ht0 (ftOf_same hs) hna
      (coverCheck_fo_sigOf h).1 (coverCheck_fo_sigOf h).2 hpk hFn.2.2.2 hs elems hap hcov
      (fun t k h => hp t k (h.mono (fun _ h => h) (fun _ _ h => h) fun _ _ _ h => h.elim))
      (fun ts u ks k h => hadm ts u ks k (h.mono (fun _ h => h) (fun _ _ h => h) fun _ _ _ h => h.elim)) hD hcov
      (fun t k h => hp t k (h.mono (fun _ h => h) (fun _ _ h => h) fun _ _ _ h => h.elim))
      (fun ts u ks k h => hadm ts u ks k (h.mono (fun _ h => h) (fun _ _ h => h) fun _ _ _ h => h.elim)) hft he
      (sizeOf v' + 1)).back v' (Nat.lt_succ_self _) (by rw [r0]; exact hv)
    obtain ⟨v, w', h1, h2, h3⟩ := hb
    rw [r0] at h1
    exact ⟨v, h1, w', h2, h3⟩
  · change RelE (varOracle O C R0 Re Ls) Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C)
        (sigOf C) (.fn ks k) f f' at hr
    change (varOracle O C R0 Re Ls).has_type R0.program (.Env [] []) f (.FunctionType ts u) = true
    rw [hE, hrel] at hr
    have hg := hG _ hm
    simp only [Bool.and_eq_true] at hg
    obtain ⟨⟨he, -⟩, hg, -⟩ := hg
    have he := tyEq_eq he
    obtain ⟨hft, hkf⟩ := fnsTy hg
    have low : ∀ {t k}, FnsTy (sigOf C) C.names (TeOf C.elems) (OwnedBoth (varOracle O C R0 Re Ls) R0.program Re.program
        C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) (TeOf C.elems))
        (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) (fun s args k => (s, args, k) ∈ argSorts C) t k →
        FnsTy (sigOf C) C.names (TeOf C.elems) (fun A => ∀ i, TeOf C.elems i A →
          OwnedC (varOracle O C R0 Re Ls) Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re) (elemsAt C) i)
          (fun t k => (atTy (elemTy C.elems) C.elems t, k) ∈ exactFns C) (fun s args k => (s, args, k) ∈ argSorts C)
          t k :=
      fun h => h.mono (fun _ h i hi => (h i hi).1) (fun _ _ h => h) fun _ _ _ h => h
    have he2 := he
    simp only [erase, Ty.FunctionType.injEq] at he2
    have hkf2 := hkf
    simp only [argFo, Bool.and_eq_true] at hkf2
    obtain ⟨-, -, hts, hu⟩ := hft.fn_inv (coverCheck_fo_sigOf h).2
    have hD3 := fun s args k h => (⟨(hY s args k h).1, (hY s args k h).2.1, (hY s args k h).2.2.1⟩ :
      _ ∧ _ ∧ _)
    have hDd := fun s args k h => (⟨(hY s args k h).2.2.2.1, (hY s args k h).2.2.2.2.1⟩ : _ ∧ _)
    have hDb := fun s args k h => (hY s args k h).2.2.2.2.2
    have := fnTy_fn_back hB hR1 hSo hFn ht0 (ftOf_same hs) hna (coverCheck_fo_sigOf h).1 (coverCheck_fo_sigOf h).2
      hpk hFn.2.2.2 hs hcov elems hap hD3 hp hadm same hdt hfw hk.keeps hkS.keeps hAd
      hDd (hdt.imp id fun h => h _ _ _ _ (low hft) he)
      (by
        rw [r0]
        exact hkS.plain _ _ hts (by simp only [erase, he2.1])) (low hts) (low hu) he hkf
      (fnTy_back hB hR1 hk.keeps hSo hFn ht0 (ftOf_same hs) hna (coverCheck_fo_sigOf h).1 (coverCheck_fo_sigOf h).2
        hpk hFn.2.2.2 hs hcov elems hap hD3 hp hadm same hdt hfw hkS.keeps hDd hDb
        (fun t k hft het => by rw [r0]; exact hkS.plain t k hft het)
        hAd hW back hu he2.2 hkf2.2) hr
      (by rw [r0]; exact admissible_of_admitted hadf)
      (by rw [r0, Inox.Bridge.resolve_all_empty hO1]; exact h1) (by rw [Inox.Bridge.resolve_all_empty hO1]; exact h2)
      cg
    rwa [r0] at this

end

end Inox.BagInput
