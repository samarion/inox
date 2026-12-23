-- SPDX-License-Identifier: Apache-2.0
import Inox.BagInput.Functions
import Inox.BagInput.EncodedAdmits
import Inox.BagInput.FnsForward

/-!
# A solution of the input with bags gives an oracle and a solution of the encoded input

`solution_admitsLams`: where the checks of the coverage hold, a solution of the input with bags gives
an oracle that is sound, answered, respecting and coherent on extensional equality, admits the closures of lambdas `es` of the encoded
input (`Oracle.AdmitsLams`; `InputRead.lams Re` in the assembly), and under which the encoded input has a solution. This is the form that
`linkedWhy_sound` takes.

The oracle is `fnOracle`. The facts that remain to be derived from checks are hypotheses here:
`FnsForward` (from `fnsForward_of`, where `AdmHooks` and `Ann` remain), `FnsEncoded` (where `congr`
remains), and the hypotheses of `encOracle_admitsLams` for the lambdas of the encoded input other than
`hG` (`fnKindsIbCheck`), `hA` (`fnKinds_admits`, from `fnKindsAdmitCheck`), `hTy`, `hArg` and `hP`
(from `O.TypingWF Re.program`): `ha` and `hin`.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

/-- The types of functions of `G` whose encodings take and give integers and Booleans are their own
encodings, of the kinds of `ibKind`. -/
def fnKindsIbCheck (N : Inox.Bags.Names) (G : List (Ty × Kind)) : Bool :=
  G.all fun p => match encTy N p.1 with
    | .FunctionType ts u =>
      !(ts.all intOrBool && intOrBool u) ||
        (tyEq p.1 (.FunctionType ts u) && Encoded.kindEq p.2 (.fn (ts.map ibKind) (ibKind u)))
    | _ => true

theorem fnKindsIbCheck_sound {N : Inox.Bags.Names} {G : List (Ty × Kind)} (h : fnKindsIbCheck N G = true) :
    ∀ T k, (T, k) ∈ G → ∀ ts u, encTy N T = .FunctionType ts u → (∀ t ∈ ts, intOrBool t = true) →
      intOrBool u = true → T = .FunctionType ts u ∧ k = .fn (ts.map ibKind) (ibKind u) := by
  intro T k hm ts u he hts hu
  have h1 := List.all_eq_true.1 h _ hm
  simp only [he] at h1
  have hall : ts.all intOrBool = true := List.all_eq_true.2 hts
  simp only [hall, hu, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
  exact ⟨tyEq_eq h1.1, Encoded.kindEq_eq h1.2⟩

section
variable {O : Oracle} {L : BagLink} {C : Coverage} {R0 Re : InputRead}

/-- What `fnKinds_admits` takes of the types of functions of a coverage: they are without refinements,
types of functions of kinds of functions, and the arguments of compared functions are of `ArgTy`. -/
def fnKindsAdmitCheck (C : Coverage) (S : CSig) (Te : Types) : Bool :=
  C.fnKinds.all fun p => tyEq (erase p.1) p.1 && match p.1, p.2 with
    | .FunctionType ts _, .fn ks _ => !S.sig.cmpArgs ks || argTyCheck C.names S Te (.TupleType ts) (.tuple ks)
    | _, _ => false

theorem tysAt_empty {O O' : Oracle} (hO : O.Sound) (hO' : O'.Sound) {N : Inox.Bags.Names} {Te : Nat → Ty → Prop}
    {T0 : Nat → Ty} (h : TysAt O N Te T0 [] []) : TysAt O' N Te T0 [] [] :=
  ⟨fun i T hT => by rw [Inox.Bridge.resolve_empty hO']; rw [← Inox.Bridge.resolve_empty hO T]; exact h.1 i T hT,
    fun i T hT => by
      rw [Inox.Bridge.resolve_empty hO']; rw [← Inox.Bridge.resolve_empty hO (encTy N T)]; exact h.2.1 i T hT,
    h.2.2⟩

/-- The oracle `fnOracle` admits the encodings of the functions of the input at each type of functions
of the coverage, and no others, where the checks hold. -/
theorem fnKinds_admits (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hok : C.Ok)
    (h : coverCheck L C R0 Re = true) (hi : Re.interps = mergeInterps C.plain.sig Re)
    (hc : sigOfCheck C = true) (hne : R0.program ≠ Re.program)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) {S : CSig} (hS : S.sig = sigOf C)
    {Te : Types} (hTy : TysAt O C.names (TeOf Te) (elemsAt C) [] [])
    (hk : fnKindsAdmitCheck C S Te = true) :
    ∀ t k, (t, k) ∈ C.fnKinds → Admits (fnOracle O C R0 Re Ls) R0.program Re.program C.names
      (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C) (fun _ => False) (sigOf C) t k := by
  have hO1 : (fnOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (fnOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  obtain ⟨-, -, -, -, -, hki⟩ := sigOfCheck_sound hc
  obtain ⟨-, hB⟩ := coverCheck_sigOf hO1 hT1 hok h hi hc
  intro t k hm
  have hk1 := List.all_eq_true.1 hk _ hm
  simp only [Bool.and_eq_true] at hk1
  obtain ⟨he, hk1⟩ := hk1
  have he := tyEq_eq he
  match t, k, hk1 with
  | .FunctionType ts u, .fn ks k', hk1 =>
    have := C.admits hok hO hTW hR hne hB.erased hf
      (fun i ⟨_, _, _, hm⟩ _ _ h => ⟨1, by
        simp only [stage]
        rw [κOf_lt (hki _ _ _ hm)]
        exact const_rel h⟩) (t := .FunctionType ts u) (k := .fn ks k')
      ⟨hm, he, Te, [], [], ts, u, ks, k', tysAt_empty hO hO1 hTy, rfl,
        (Inox.Bridge.resolve_empty hO1 _).symm, fun hcmp => by
          rw [← hS] at hcmp
          simp only [hcmp, Bool.not_true, Bool.false_or] at hk1
          rw [← hS]
          exact argTyCheck_sound _ (Nat.lt_succ_self _) hk1⟩
    exact this

/-- Tuples of integers and Booleans are arguments of compared functions, at the kinds of `ibKind`. -/
theorem argTy_ib {S : Sig} {N : Inox.Bags.Names} {Te : Nat → Ty → Prop} :
    ∀ ts : List Ty, (∀ t ∈ ts, intOrBool t = true) →
      ArgTy S N Te (.TupleType ts) (.tuple (ts.map ibKind))
  | [], _ => .tupleNil
  | t :: ts, h => by
    have hr := argTy_ib (S := S) (N := N) (Te := Te) ts fun t ht => h t (List.mem_cons_of_mem _ ht)
    have ht := h t List.mem_cons_self
    simp only [List.map_cons]
    refine .tupleCons ?_ hr
    cases t <;> simp only [intOrBool, Bool.false_eq_true] at ht
    · exact .pure (.int []) (by simp [closedTy]) (by simp [encTy])
    · exact .pure (.bool []) (by simp [closedTy]) (by simp [encTy])

/-- The types of the elements of the coverage are those of `elemsAt C`, where the checks hold. -/
theorem tysAt_cover (hO : O.Sound) (hTW : O.Answered) (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Re.interps = mergeInterps C.plain.sig Re) (hc : sigOfCheck C = true) : TysAt O C.names (TeOf C.elems) (elemsAt C) [] [] := by
  obtain ⟨hp, -, -, -, -, -⟩ := sigOfCheck_sound hc
  obtain ⟨-, hT, -⟩ := coverCheck_base hO hTW hok h hi
  have h0 := h
  simp only [coverCheck, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h0
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hel⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h0
  have e : C.sig.noPreds = C.sig := by unfold CSig.noPreds; rw [← hp]
  have hpl : C.plain = C := by simp only [Coverage.plain, e]
  rw [hpl] at hel
  exact tysAt_elemsAt (fun p hp => elems_lt hel p.1 p.2 hp) hT

/-- Functions that relate at `sigOf C` correspond for `fnOracle` in both directions, where the checks
hold and the functions of the signature are total. -/
theorem fns_applyBack (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hok : C.Ok)
    (h : coverCheck L C R0 Re = true) (hi : Re.interps = mergeInterps C.plain.sig Re)
    (hc : sigOfCheck C = true) (hU : UnintsAt C R0.program Re.program (elemsAt C))
    (hne : R0.program ≠ Re.program)
    (htot : R0.total = Re.total) {Ls : List LambdaEntry} (ht : (sigOf C).totalFns = true) :
    ∀ ks k f f', Rel (fnOracle O C R0 Re Ls) Re.program C.names (relAt O C R0 Re)
        (fun _ => veq O R0.program) (elemsAt C) (fun _ => False) (sigOf C) (.fn ks k) f f' →
      FnTyping.ApplyBack (fnOracle O C R0 Re Ls) R0.program Re.program
        (fun vs vs' => Rel (fnOracle O C R0 Re Ls) Re.program C.names (relAt O C R0 Re)
          (fun _ => veq O R0.program) (elemsAt C) (fun _ => False) (sigOf C) (.tuple ks) (.TupleV vs)
          (.TupleV vs'))
        (Rel (fnOracle O C R0 Re Ls) Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program)
          (elemsAt C) (fun _ => False) (sigOf C) k) f f' := by
  have hO1 : (fnOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (fnOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hR1 : (fnOracle O C R0 Re Ls).Respects := encOracle_respects hO hTW hR hne
  have hs1 : SameRest O (fnOracle O C R0 Re Ls) := encOracle_same hO
  have hrel : relAt O C R0 Re = relAt (fnOracle O C R0 Re Ls) C R0 Re := elems_oracle hs1
  have hveq : veq O R0.program = veq (fnOracle O C R0 Re Ls) R0.program := veq_oracle hs1
  obtain ⟨-, -, -, hfa, -, -⟩ := sigOfCheck_sound hc
  obtain ⟨hF, hB⟩ := coverCheck_sigOf hO1 hT1 hok h hi hc
  have hFn := funs_sigOf hO1 hok hfa hF hU
  have hSo : (sigOf C).Ok := sigOk_sound hok.1
  have hsame : FnTyping.SameFns R0.program Re.program := by
    simp only [FnTyping.SameFns, InputRead.program, htot]
  rw [hrel, hveq]
  intro ks k f f' hf
  exact applyBack_base hB hSo hFn hR1 (ftOf_same hsame) ht hf

/-- Whether a program has total functions. -/
def totalProg : Program → Bool
  | .Program _ _ _ _ _ .TotalFunctions => true
  | _ => false

theorem totalProg_sound {P0 : Program} (h : totalProg P0 = true) :
    Inox.AsmConverse.ftOf P0 = .TotalFunctions := by
  obtain ⟨_, _, _, _, _, ft⟩ := P0
  cases ft <;> simp_all [totalProg, Inox.AsmConverse.ftOf]

/-- The checks of the functions of a coverage that the assembled solution takes: of the lambdas `es`
of the encoded input (`capLamsCheck`), of the types of functions (`fnKindsIbCheck`,
`fnKindsAdmitCheck`, `fnsForwardCheck`), the totality of the functions of the signature, and, where
bodies may assume propositions, that the input has total functions. -/
def fnsCheck (P0 : Program) (C : Coverage) (S : CSig) (g : List (Id × Kind) → Expr → Kind)
    (lams : List (List Param × Expr)) (es : List LamEntry) : Bool :=
  capLamsCheck P0 C.names S C.elems g lams C.fnKinds es && fnKindsIbCheck C.names C.fnKinds &&
    fnKindsAdmitCheck C S C.elems && fnsForwardCheck C && C.sig.sig.totalFns &&
    foKind (foOf C.sig) C.sig.paramKind && C.sig.fns.all (fun e => argFo (foOf C.sig) e.2.1) &&
    (!C.sig.asms || totalProg P0)

theorem fnsCheck_sound {C : Coverage} {S : CSig} {g : List (Id × Kind) → Expr → Kind}
    {lams : List (List Param × Expr)} {es : List LamEntry} {P0 : Program} (h : fnsCheck P0 C S g lams es = true) :
    capLamsCheck P0 C.names S C.elems g lams C.fnKinds es = true ∧
      fnKindsIbCheck C.names C.fnKinds = true ∧ fnKindsAdmitCheck C S C.elems = true ∧
      fnsForwardCheck C = true ∧ (sigOf C).totalFns = true ∧
      foKind (foOf C.sig) C.sig.paramKind = true ∧
      (∀ L k t t', (L, k, t, t') ∈ C.sig.fns → argFo (foOf C.sig) k = true) ∧
      (C.sig.asms = false ∨ Inox.AsmConverse.ftOf P0 = .TotalFunctions) := by
  simp only [fnsCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2,
    fun L k t t' hm => List.all_eq_true.1 h.1.2 _ hm, h.2.imp id totalProg_sound⟩

/-- **A solution of the input with bags gives an oracle that admits the lambdas of the encoded input
and a solution of the encoded input under it**, where the checks hold. -/
theorem solution_admitsLams (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects)
    (hE : O.ExtCoherent) (hTWF : O.TypingWF Re.program) (hok : C.Ok)
    (h : coverCheck L C R0 Re = true) (hi : Re.interps = mergeInterps C.plain.sig Re)
    (hc : sigOfCheck C = true) (hU : UnintsAt C R0.program Re.program (elemsAt C))
    (hne : R0.program ≠ Re.program)
    (htot : R0.total = Re.total)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) {plain : Ty → Prop}
    (he : FnsEncoded (fnOracle O C R0 Re Ls) C R0 Re plain)
    {S : CSig} (hS : S.sig = sigOf C) {g : List (Id × Kind) → Expr → Kind}
    {lams : List (List Param × Expr)} {es : List LamEntry}
    (hfc : fnsCheck R0.program C S g lams es = true)
    (hin : ∀ ps b ctx ps' b', (ps', b', ctx) ∈ es → (ps, b) ∈ lams → ∀ u, intOrBool u = true →
      (.FunctionType (param_types ps) u, .fn ((param_types ps).map ibKind) (ibKind u)) ∈ C.fnKinds →
      lamBodyTy R0.program ps b (capCtx C.names C.fnKinds (.Lambda ps b) ctx) = some (erase u) →
      capsWf ps b (capCtx C.names C.fnKinds (.Lambda ps b) ctx) = true → ∀ vars,
      (∀ x kx, (capKinds C.names C.fnKinds ctx).lookup x = some kx → occurs_free x (.Lambda ps b) = true →
        ∃ v, lookup_var vars x = .Ok v ∧ CapQ O R0.program C.names C.fnKinds ctx x v) →
      admitted O R0.program (.FunctionType (param_types ps) u) (.ClosureV ps b (.Env [] vars)) = true)
    {vs : List Value} (hs : Solves O R0 vs) :
    ∃ O1 : Oracle, O1.Sound ∧ O1.Answered ∧ O1.Respects ∧ O1.ExtCoherent ∧
      O1.AdmitsLams Re.program es ∧
      (∀ t v, (∀ T k, (T, k) ∈ C.fnKinds → t ≠ encTy C.names T) → O1.admits Re.program t v = true) ∧
      ∃ vs', InputSolution O1 Re vs' := by
  obtain ⟨hcl, hG, hk, -, ht, hpk, hak, hna⟩ := fnsCheck_sound hfc
  have hsame : FnTyping.SameFns R0.program Re.program := by
    simp only [FnTyping.SameFns, InputRead.program, htot]
  refine ⟨fnOracle O C R0 Re Ls, encOracle_sound hO hTW hR hne, encOracle_answered hO hTW hR hne,
    encOracle_respects hO hTW hR hne, encOracle_extCoherent hO hR hne hE, ?_, fun t v ht => ?_,
    solution_fns hO hTW hR hok h hi hc hU hne htot hpk hak hna hf he hs⟩
  swap
  · show encAdmits O R0.program Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program)
      (elemsAt C) (fun _ => False) (sigOf C) C.fnKinds Re.program t v = true
    unfold encAdmits
    rw [ite_eq_right fun ⟨_, T, k, hm, e⟩ => ht T k hm e]
    exact hTWF.admits t v
  exact encOracle_admitsLams hO hTW hR hne hsame (fns_applyBack hO hTW hR hok h hi hc hU hne htot ht) hS hcl (fnKindsIbCheck_sound hG)
    (fnKinds_admits hO hTW hR hok h hi hc hne hf hS (tysAt_cover hO hTW hok h hi hc) hk)
    (tysAt_cover hO hTW hok h hi hc)
    (fun ts hts _ => argTy_ib ts hts) hin
    fun _ _ _ _ _ _ _ => hTWF.admits _ _

end

end Inox.BagInput
