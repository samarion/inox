-- SPDX-License-Identifier: Apache-2.0
import Inox.BagInput.Functions
import Inox.BagInput.EncodedAdmits
import Inox.BagInput.FnsForward

/-!
# The oracle of the encoded input admits the closures of its lambdas

`varOracle_admitsLams`: the oracle `varOracle` admits the closures of the lambdas `es` of the encoded input
(`Oracle.AdmitsLams`; `InputRead.lams Re` in the assembly), where `exactLamsCheck` holds. This is the form that
`linkedWhy_sound` takes.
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
def fnKindsAdmitCheck (C : Coverage) (Te : Types) : Bool :=
  C.fnKinds.all fun p => tyEq (erase p.1) p.1 && match p.1, p.2 with
    | .FunctionType ts _, .fn ks _ => !C.sig.sig.cmpArgs ks || argTyCheck C.names C.sig Te (.TupleType ts) (.tuple ks)
    | _, _ => false

theorem tysAt_empty {O O' : Oracle} (hO : O.Sound) (hO' : O'.Sound) {N : Inox.Bags.Names} {Q : Nat → Bool}
    {Te : Nat → Ty → Prop} {T0 : Nat → Ty} (h : TysAt O N Q Te T0 [] []) : TysAt O' N Q Te T0 [] [] :=
  ⟨fun i T hT => by rw [Inox.Bridge.resolve_empty hO']; rw [← Inox.Bridge.resolve_empty hO T]; exact h.1 i T hT,
    fun i T hT => by
      rw [Inox.Bridge.resolve_empty hO']; rw [← Inox.Bridge.resolve_empty hO (encTy N T)]; exact h.2.1 i T hT,
    h.2.2.1, fun i T hT hq => by
      rw [Inox.Bridge.resolve_empty hO']; rw [← Inox.Bridge.resolve_empty hO T]; exact h.2.2.2 i T hT hq⟩

/-- The oracle `varOracle` admits the encodings of the functions of the input at each type of `exactFns`, and no
others, where the checks hold. -/
theorem fnKinds_admits (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hok : C.Ok)
    (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (mergeInterps C.plain.sig Re))
    (hc : sigOfCheck C = true) (hne : R0.program ≠ Re.program)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls)
    {Te : Types} (hTy : TysAt O C.names (sigOf C).quant (TeOf Te) (elemsAt C) [] [])
    (hk : fnKindsAdmitCheck C Te = true) :
    ∀ t k, (t, k) ∈ exactFns C → Admits (varOracle O C R0 Re Ls) R0.program Re.program C.names
      (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C) (sigOf C) t k := by
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  obtain ⟨-, -, hfa, -, hki⟩ := sigOfCheck_sound hc
  obtain ⟨-, hB⟩ := coverCheck_sigOf hO1 hT1 hok h hi hc
  intro t k hm
  have ex := exactFns_of_mem hm
  have hm := exactFns_sub _ hm
  have hk1 := List.all_eq_true.1 hk _ hm
  simp only [Bool.and_eq_true] at hk1
  obtain ⟨he, hk1⟩ := hk1
  have he := tyEq_eq he
  match t, k, hk1 with
  | .FunctionType ts u, .fn ks k', hk1 =>
    have hv : varOracle O C R0 Re Ls = encOracle O R0.program Re.program C.names (relAt O C R0 Re)
        (fun _ => veq O R0.program) (elemsAt C) (sigOf C) C.fnKinds Ls := by
      unfold varOracle; rw [ex]
    have ha : C.FnsAt (varOracle O C R0 Re Ls) (elemsAt C) (sigOf C) (.FunctionType ts u) (.fn ks k') :=
      ⟨hm, he, Te, [], [], ts, u, ks, k', tysAt_empty hO hO1 hTy, rfl,
        (Inox.Bridge.resolve_empty hO1 _).symm, fun hcmp => by
          have hS := sigOf_grows hfa
          rw [hS.cmpArgs] at hcmp
          simp only [hcmp, Bool.not_true, Bool.false_or] at hk1
          exact (argTyCheck_sound _ (Nat.lt_succ_self _) hk1).grow hS⟩
    rw [hv] at ha ⊢
    exact C.admits hok hO hTW hR hne hB.erased (fun t k hm he f h => hf t k hm he f (.inl h))
      (fun i ⟨_, _, _, hm⟩ _ _ h => ⟨1, by
        simp only [stage]
        rw [κOf_lt (hki _ _ _ hm)]
        exact const_rel h⟩) ha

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

/-- Functions that relate at `sigOf C` correspond for `varOracle` in both directions, where the checks
hold and the functions of the signature are total. -/
theorem fns_applyBack (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hok : C.Ok)
    (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (mergeInterps C.plain.sig Re))
    (hc : sigOfCheck C = true) (hU : UnintsAt C R0.program Re.program (elemsAt C))
    (hne : R0.program ≠ Re.program)
    (htot : R0.total = Re.total) {Ls : List LambdaEntry} (ht : (sigOf C).totalFns = true) :
    ∀ ks k f f', Rel (varOracle O C R0 Re Ls) Re.program C.names (relAt O C R0 Re)
        (fun _ => veq O R0.program) (elemsAt C) (sigOf C) (.fn ks k) f f' →
      FnTyping.ApplyBack (varOracle O C R0 Re Ls) R0.program Re.program
        (fun vs vs' => Rel (varOracle O C R0 Re Ls) Re.program C.names (relAt O C R0 Re)
          (fun _ => veq O R0.program) (elemsAt C) (sigOf C) (.tuple ks) (.TupleV vs)
          (.TupleV vs'))
        (Rel (varOracle O C R0 Re Ls) Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program)
          (elemsAt C) (sigOf C) k) f f' := by
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hR1 : (varOracle O C R0 Re Ls).Respects := encOracle_respects hO hTW hR hne
  have hs1 : SameRest O (varOracle O C R0 Re Ls) := encOracle_same hO
  have hrel : relAt O C R0 Re = relAt (varOracle O C R0 Re Ls) C R0 Re := elems_oracle hs1
  have hveq : veq O R0.program = veq (varOracle O C R0 Re Ls) R0.program := veq_oracle hs1
  obtain ⟨-, -, hfa, -, -⟩ := sigOfCheck_sound hc
  obtain ⟨hF, hB⟩ := coverCheck_sigOf hO1 hT1 hok h hi hc
  have hFn := funs_sigOf hO1 hok hfa (sigOfCheck_plainFuns hc) (sigOfCheck_sound hc).2.1 hF hU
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

/-- The checks of the lambdas `es` of the encoded input that `varOracle_admitsLams` takes, where the oracle admits
only encodings at some types: they encode lambdas of the input (`capLamsCheck`), and the types of functions are as
`fnKindsIbCheck` and `fnKindsAdmitCheck` say. -/
def exactLamsCheck (P0 : Program) (C : Coverage) (g : List (Id × Kind) → Expr → Kind)
    (lams : List (List Param × Expr)) (es : List LamEntry) : Bool :=
  (exactFns C).isEmpty || capLamsCheck P0 C.names C.sig C.elems g lams (exactFns C) es &&
    fnKindsIbCheck C.names (exactFns C) && fnKindsAdmitCheck C C.elems

/-- **The oracle `varOracle` admits the lambdas of the encoded input**, where the checks hold. -/
theorem varOracle_admitsLams (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects)
    (hTWF : O.TypingWF Re.program) (hok : C.Ok)
    (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (mergeInterps C.plain.sig Re))
    (hc : sigOfCheck C = true) (hU : UnintsAt C R0.program Re.program (elemsAt C))
    (hne : R0.program ≠ Re.program) (htot : R0.total = Re.total) (ht : (sigOf C).totalFns = true)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls)
    {g : List (Id × Kind) → Expr → Kind} {lams : List (List Param × Expr)} {es : List LamEntry}
    (hx : exactFns C ≠ []) (hl : exactLamsCheck R0.program C g lams es = true)
    (hin : ∀ ps b ctx ps' b', (ps', b', ctx) ∈ es → (ps, b) ∈ lams → ∀ u, intOrBool u = true →
      (.FunctionType (param_types ps) u, .fn ((param_types ps).map ibKind) (ibKind u)) ∈ exactFns C →
      lamBodyTy R0.program ps b (capCtx C.names (exactFns C) (.Lambda ps b) ctx) = some (erase u) →
      capsWf ps b (capCtx C.names (exactFns C) (.Lambda ps b) ctx) = true → ∀ vars,
      (∀ x kx, (capKinds C.names (exactFns C) ctx).lookup x = some kx → occurs_free x (.Lambda ps b) = true →
        ∃ v, lookup_var vars x = .Ok v ∧ CapQ O R0.program C.names (exactFns C) ctx x v) →
      admitted O R0.program (.FunctionType (param_types ps) u) (.ClosureV ps b (.Env [] vars)) = true) :
    (varOracle O C R0 Re Ls).AdmitsLams Re.program es := by
  simp only [exactLamsCheck, Bool.or_eq_true, List.isEmpty_iff, hx, false_or, Bool.and_eq_true] at hl
  obtain ⟨⟨hcl, hG⟩, hk⟩ := hl
  have hsame : FnTyping.SameFns R0.program Re.program := by
    simp only [FnTyping.SameFns, InputRead.program, htot]
  obtain ⟨-, -, hfa, -, -⟩ := sigOfCheck_sound hc
  exact encOracle_admitsLams hO hTW hR hne hsame (fns_applyBack hO hTW hR hok h hi hc hU hne htot ht) (sigOf_grows hfa)
    hcl (fnKindsIbCheck_sound hG)
    (fnKinds_admits hO hTW hR hok h hi hc hne hf (tysAt_cover hO hTW hok h hi hc) hk)
    (tysAt_cover hO hTW hok h hi hc)
    (fun ts hts _ => argTy_ib ts hts) hin
    fun _ _ _ _ _ _ _ => hTWF.admits _ _

end

end Inox.BagInput
