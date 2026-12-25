/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.UnintInterps
public import Inox.BagInput.PastAdmits
public import Inox.RefPair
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
# The encodings of the instances of uninterpreted functions past the coverage

An instance of an uninterpreted function with type parameters at elements past `top C` has no entry in the tables of the
coverage. Where its type is a type of functions without refinements whose parameters and result have encodings both
ways (`EncAlike`) and are the same where these are (`SameTy`), what relates to a function of the instance is of the
encoded instance, where the encoded program admits it (`arrow_pair`).
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Bags

variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id}

section
variable (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hR : O.Respects)
  {plain : Ty → Prop} (hK : Keeps O P plain) (hSo : S.Ok) (hF : Funs O Ps P N T0 S)
  (htot : S.totalFns = true) (hFt : Inox.AsmConverse.ftOf P = Inox.AsmConverse.ftOf Ps)
  (hs : FnTyping.SameFns Ps P)
  (ha : ∀ ks k f f', Rel O P N R E T0 S (.fn ks k) f f' →
    FnTyping.ApplyAlike O Ps P
      (fun vs vs' => Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs'))
      (Rel O P N R E T0 S k) f f')
include hB hR hK hSo hF htot hFt hs ha

/-- **What relates to a function of a type without refinements goes to its encoding**, where its parameters and its
result have encodings both ways and are the same where these are, and the encoded program admits what is admissible
and relates to a function of the type. -/
theorem arrow_pair {Γ : List (Id × Kind)} {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind}
    (hts : erase_all ts = ts) (hu : erase u = u)
    (hA : EncAlike O Ps P N R E T0 S (.TupleType ts) (.tuple ks)) (hAs : SameTy O Ps P N R E T0 S (.TupleType ts) (.tuple ks))
    (hU : EncAlike O Ps P N R E T0 S u k) (hUs : SameTy O Ps P N R E T0 S u k)
    (hasm : S.asms = false ∨ Inox.AsmConverse.ftOf Ps = .TotalFunctions)
    (hadm : ∀ vars f f', O.has_type Ps (.Env [] vars) f (.FunctionType ts u) = true → RelE O P N R E T0 S (.fn ks k) f f' →
      admissible O P (O.lambdas P) (encTy N (.FunctionType ts u)) f' = true →
        admitted O P (encTy N (.FunctionType ts u)) f' = true) :
    RefPair O Ps P N R E T0 S Γ (.FunctionType ts u) (.FunctionType (encTys N ts) (encTy N u)) (.fn ks k) := by
  have hO := hB.sound
  have hT := hB.typing
  have ee : erase (.FunctionType ts u) = .FunctionType ts u := by simp only [erase, hts, hu]
  have eA : erase (.TupleType ts) = .TupleType ts := by simp only [erase, hts]
  have hets' : erase_all (encTys N ts) = encTys N ts := by
    have := erase_enc (N := N) (.TupleType ts)
    rw [eA] at this
    simpa only [encTy, erase, Ty.TupleType.injEq] using this
  have eA' : erase (.TupleType (encTys N ts)) = .TupleType (encTys N ts) := by simp only [erase, hets']
  have args := argsEnc_plain hO hT (teleQ_tuple hO hT ts) (teleQ_tuple hO hT (encTys N ts)) eA eA' eA
    (by simp only [encTy]) (hA.arg hT) hasm Γ
  have hP : RefPair O Ps P N R E T0 S Γ u (encTy N u) k :=
    ⟨by rw [erase_enc, hu], fun vars vars' v v' _ hr _ hv => (hU vars vars').pair v v' (by rwa [hu] at hr) hv⟩
  refine fnRef_pair hB hR hK hSo hF htot hFt hs ha ?_ hP
  rw [hts, hets']
  exact { args with
    shape := by rw [ee, hu]
    args0 := hA.arg hT
    sameA := hAs
    res0 := fun vars vars' v v' hr _ hv => by rw [hu] at hr hv ⊢; exact (hU vars vars').pair v v' hr hv
    sameR := by rw [hu]; exact hUs
    adm := fun vars f f' hf hr hc => by rw [ee] at hc ⊢; exact hadm vars f f' hf hr hc }

end

end Inox.Encoded

namespace Inox.BagInput
open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined Inox.TypeSubst

mutual
/-- Substituting types without refinements in a type without refinements gives a type without refinements. -/
theorem erase_dsubst_id {θ : Id → Option Ty} (hθ : ∀ a t, θ a = some t → erase t = t) :
    ∀ A : Ty, erase A = A → erase (dsubst θ A) = dsubst θ A
  | .TypeParameter a, _ => by
    simp only [dsubst]
    cases e : θ a with
    | some t => exact hθ a t e
    | none => rfl
  | .TupleType ts, h => by
    simp only [erase, Ty.TupleType.injEq, dsubst] at h ⊢; exact erase_all_dsubsts_id hθ ts h
  | .SetType u, h => by
    simp only [erase, Ty.SetType.injEq, dsubst] at h ⊢; exact erase_dsubst_id hθ u h
  | .BagType u, h => by
    simp only [erase, Ty.BagType.injEq, dsubst] at h ⊢; exact erase_dsubst_id hθ u h
  | .MapType u w, h => by
    simp only [erase, Ty.MapType.injEq, dsubst] at h ⊢; exact ⟨erase_dsubst_id hθ u h.1, erase_dsubst_id hθ w h.2⟩
  | .FunctionType ts u, h => by
    simp only [erase, Ty.FunctionType.injEq, dsubst] at h ⊢
    exact ⟨erase_all_dsubsts_id hθ ts h.1, erase_dsubst_id hθ u h.2⟩
  | .ADTType s ts, h => by
    simp only [erase, Ty.ADTType.injEq, true_and, dsubst] at h ⊢; exact erase_all_dsubsts_id hθ ts h
  | .RefinementType x u p, h => by simp only [erase] at h; exact absurd h (erase_ne_ref _ _ _ _)
  | .PiType _ _, h => by simp [erase] at h
  | .SigmaType _ _, h => by simp [erase] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => rfl
theorem erase_all_dsubsts_id {θ : Id → Option Ty} (hθ : ∀ a t, θ a = some t → erase t = t) :
    ∀ ts : List Ty, erase_all ts = ts → erase_all (dsubsts θ ts) = dsubsts θ ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [erase_all, List.cons.injEq, dsubsts] at h ⊢
    exact ⟨erase_dsubst_id hθ t h.1, erase_all_dsubsts_id hθ ts h.2⟩
end

theorem lookup_zip_encTys (N : Inox.Bags.Names) : ∀ (xs : List Id) (es : List Ty) (a : Id),
    (xs.zip (encTys N es)).lookup a = ((xs.zip es).lookup a).map (encTy N)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | x :: xs, e :: es, a => by
    simp only [encTys, List.zip_cons_cons, List.lookup_cons]
    cases a == x
    · exact lookup_zip_encTys N xs es a
    · rfl

theorem erase_lookup_zip : ∀ {xs : List Id} {es : List Ty}, erase_all es = es →
    ∀ a t, (xs.zip es).lookup a = some t → erase t = t
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | x :: xs, e :: es, he, a, t, h => by
    simp only [erase_all, List.cons.injEq] at he
    simp only [List.zip_cons_cons, List.lookup_cons] at h
    cases e' : a == x
    · rw [e'] at h; exact erase_lookup_zip he.2 a t h
    · rw [e'] at h; cases h; exact he.1

variable {O : Oracle} {L : BagLink} {C : Coverage} {R0 Re : InputRead}

/-- **An instance of a type of functions without refinements encodes to the instance of its encoding**, under
`varOracle` where no table lists exact functions (`exactFns C = []`), at any types `es` without refinements in place of
the type parameters `xs`: what relates to a function of the instance is of the encoded instance, where the parameters
and the result of the instance have encodings both ways and are the same where these are, at their kinds, and the
bodies of the input assume no propositions or its functions are total. This is the case of `GenPastEnc` at a type of
functions without refinements; `EncAlike` and `SameTy` at the parts of the instance are those of the values of the
first-order types. -/
theorem covPair_arrowInst (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hTWF : ∀ Q, O.AdmitsAll Q)
    (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re)) (hc : sigOfCheck C = true)
    (hU : UnintsAt C R0.program Re.program (elemsAt C)) (hne : R0.program ≠ Re.program)
    (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true)
    {Ls : List LambdaEntry} {plain : Ty → Prop} (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain)
    (hx : exactFns C = []) (hasm : C.sig.asms = false ∨ totalProg R0.program = true)
    {Γ : List (Id × Kind)} {xs : List Id} {es ts : List Ty} {u : Ty}
    (hes : erase_all es = es) (hts : erase_all ts = ts) (hu : erase u = u)
    (hA : EncAlike (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
      (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C)
      (.TupleType (dsubsts (fun a => (xs.zip es).lookup a) ts))
      (kindOf (K_of C) (.TupleType (dsubsts (fun a => (xs.zip es).lookup a) ts))))
    (hAs : SameTy (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
      (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C)
      (.TupleType (dsubsts (fun a => (xs.zip es).lookup a) ts))
      (kindOf (K_of C) (.TupleType (dsubsts (fun a => (xs.zip es).lookup a) ts))))
    (hR' : EncAlike (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
      (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C)
      (dsubst (fun a => (xs.zip es).lookup a) u) (kindOf (K_of C) (dsubst (fun a => (xs.zip es).lookup a) u)))
    (hRs : SameTy (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
      (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C)
      (dsubst (fun a => (xs.zip es).lookup a) u) (kindOf (K_of C) (dsubst (fun a => (xs.zip es).lookup a) u))) :
    CovPair (varOracle O C R0 Re Ls) C R0 Re Γ (tyAt (xs.zip es) (.FunctionType ts u))
      (tyAt (xs.zip (encTys C.names es)) (encTy C.names (erase (.FunctionType ts u))))
      (Encoded.kindOf (K_of C) (erase (tyAt (xs.zip es) (.FunctionType ts u)))) := by
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hR1 : (varOracle O C R0 Re Ls).Respects := encOracle_respects hO hTW hR hne
  obtain ⟨-, -, hfa, -, -⟩ := sigOfCheck_sound hc
  obtain ⟨hF, hB, -⟩ := coverCheck_sigOf_fixed hO1 hT1 hok h hi hc
  have hFn := funs_sigOf hO1 hok hfa (sigOfCheck_plainFuns hc) (sigOfCheck_sound hc).2.1 hF hU
  have hSo : (sigOf C).Ok := sigOk_sound hok.1
  have hs : FnTyping.SameFns R0.program Re.program := by
    simp only [FnTyping.SameFns, InputRead.program, htot]
  have hsc' := hsc
  simp only [varSigCheck, Bool.and_eq_true] at hsc'
  have ht0 := hsc'.1.1
  have hap := fun ks k f f' hr => apply_alike_base hB (fun _ _ => sigOf_noEqs hc) hSo hFn hR1 (ftOf_same hs) ht0
    (ks := ks) (k := k) (f := f) (f' := f') hr
  have hθ := erase_lookup_zip (xs := xs) hes
  have eT : erase (.FunctionType ts u) = .FunctionType ts u := by simp only [erase, hts, hu]
  have hts' := erase_all_dsubsts_id hθ ts hts
  have hu' := erase_dsubst_id hθ u hu
  have eI : tyAt (xs.zip es) (.FunctionType ts u) =
      .FunctionType (dsubsts (fun a => (xs.zip es).lookup a) ts) (dsubst (fun a => (xs.zip es).lookup a) u) := rfl
  have eE : tyAt (xs.zip (encTys C.names es)) (encTy C.names (erase (.FunctionType ts u))) =
      .FunctionType (encTys C.names (dsubsts (fun a => (xs.zip es).lookup a) ts))
        (encTy C.names (dsubst (fun a => (xs.zip es).lookup a) u)) := by
    rw [eT]
    exact dsubst_encTy (lookup_zip_encTys C.names xs es) _ eT
  have eK : Encoded.kindOf (K_of C) (erase (tyAt (xs.zip es) (.FunctionType ts u))) =
      .fn (kindsOf (K_of C) (dsubsts (fun a => (xs.zip es).lookup a) ts))
        (kindOf (K_of C) (dsubst (fun a => (xs.zip es).lookup a) u)) := by
    rw [eI]; simp only [erase, hts', hu', Encoded.kindOf]
  rw [eK, eI, eE]
  exact arrow_pair hB hR1 hk.keeps hSo hFn ht0 (ftOf_same hs) hs hap hts' hu' hA hAs hR' hRs
    (hasm.imp id totalProg_sound) fun _ _ _ _ hr hc => varOracle_adm_nil hO1 (hTWF _) hx hr hc

/-- The uninterpreted functions of the input with type parameters are declared at types of functions without
refinements whose parameters and result pass `dfo`. -/
def pastArrowCheck (dfo : Ty → Bool) (R0 : InputRead) : Bool :=
  R0.unintTys.all fun (_, xs, T) => xs.isEmpty || match T with
    | .FunctionType ts u => tysEq (erase_all ts) ts && tyEq (erase u) u && dfo (.TupleType ts) && dfo u
    | _ => false

theorem pastArrowCheck_spec {dfo : Ty → Bool} {R0 : InputRead} (h : pastArrowCheck dfo R0 = true) {f : Id}
    {xs : List Id} {T : Ty} (hT : unintTyAt R0 f = some (xs, T)) (hxs : xs ≠ []) :
    ∃ ts u, T = .FunctionType ts u ∧ erase_all ts = ts ∧ erase u = u ∧ dfo (.TupleType ts) = true ∧
      dfo u = true := by
  have h := List.all_eq_true.1 h _ (unintTyAt_mem hT)
  simp only [Bool.or_eq_true, List.isEmpty_iff, hxs, false_or] at h
  split at h
  · simp only [Bool.and_eq_true] at h
    exact ⟨_, _, rfl, tysEq_eq h.1.1.1, tyEq_eq h.1.1.2, h.1.2, h.2⟩
  · cases h

/-- **The elements of the instances past `top C` are first order** (`fo`), without refinements: the condition
on the instances past `top C` that `polyUnint` is to be restricted to, as `GenPastDecl`. -/
def GenPastFo (fo : Ty → Prop) (C : Coverage) (R0 : InputRead) : Prop :=
  ∀ f xs T is, PastInst C R0 f xs T is → ∀ i ∈ is, erase (elemsAt C i) = elemsAt C i ∧ fo (elemsAt C i)

/-- **Values of first-order types at first-order elements have encodings both ways and are the same**: at a
type without refinements that passes `dfo`, where first-order types `es` (`fo`) are in place of the type
parameters `xs`. This is what the lemma on first-order values gives, closed under substitution. -/
def FoInst (O1 : Oracle) (C : Coverage) (R0 Re : InputRead) (fo : Ty → Prop) (dfo : Ty → Bool) : Prop :=
  ∀ (xs : List Id) (es : List Ty) (t : Ty), erase t = t → dfo t = true → (∀ e ∈ es, fo e) →
    EncAlike O1 R0.program Re.program C.names (relAt O1 C R0 Re) (fun _ => veq O1 R0.program) (elemsAt C) (sigOf C)
      (dsubst (fun a => (xs.zip es).lookup a) t) (kindOf (K_of C) (dsubst (fun a => (xs.zip es).lookup a) t)) ∧
    SameTy O1 R0.program Re.program C.names (relAt O1 C R0 Re) (fun _ => veq O1 R0.program) (elemsAt C) (sigOf C)
      (dsubst (fun a => (xs.zip es).lookup a) t) (kindOf (K_of C) (dsubst (fun a => (xs.zip es).lookup a) t))

/-- **`GenPastEnc` where the instances past `top C` are at first-order elements** (`GenPastFo`), of declared types
of functions without refinements (`pastArrowCheck`), under `varOracle` where the encoder has no exact types of
functions, from the encodings of the first-order values (`FoInst`). -/
theorem genPastEnc_of (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hTWF : ∀ Q, O.AdmitsAll Q)
    (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re)) (hc : sigOfCheck C = true)
    (hU : UnintsAt C R0.program Re.program (elemsAt C)) (hne : R0.program ≠ Re.program)
    (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true)
    {Ls : List LambdaEntry} {plain : Ty → Prop} (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain)
    (hx : exactFns C = []) (hasm : C.sig.asms = false ∨ totalProg R0.program = true)
    {fo : Ty → Prop} {dfo : Ty → Bool} (hpa : pastArrowCheck dfo R0 = true) (hgf : GenPastFo fo C R0)
    (hfo : FoInst (varOracle O C R0 Re Ls) C R0 Re fo dfo) : GenPastEnc (varOracle O C R0 Re Ls) C R0 Re := by
  intro f xs T is hp
  have hxs : xs ≠ [] := unintTParams_ne_nil hp.1
  obtain ⟨ts, u, rfl, hts, hu, hdA, hdu⟩ := pastArrowCheck_spec hpa hp.2.1 hxs
  have hel := hgf f xs _ is hp
  have hes : erase_all (is.map (elemsAt C)) = is.map (elemsAt C) := by
    have : ∀ js : List Nat, (∀ i ∈ js, erase (elemsAt C i) = elemsAt C i) →
        erase_all (js.map (elemsAt C)) = js.map (elemsAt C) := by
      intro js hj
      induction js with
      | nil => rfl
      | cons j js ih =>
        simp only [List.map_cons, erase_all, List.cons.injEq]
        exact ⟨hj j (by simp), ih fun i hi => hj i (by simp [hi])⟩
    exact this is fun i hi => (hel i hi).1
  have hfe : ∀ e ∈ is.map (elemsAt C), fo e := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
    exact (hel i hi).2
  have eA : erase (.TupleType ts) = .TupleType ts := by simp only [erase, hts]
  obtain ⟨hA, hAs⟩ := hfo xs (is.map (elemsAt C)) _ eA hdA hfe
  obtain ⟨hR', hRs⟩ := hfo xs (is.map (elemsAt C)) _ hu hdu hfe
  exact covPair_arrowInst hO hTW hR hTWF hok h hi hc hU hne htot hsc hk hx hasm hes hts hu hA hAs hR' hRs

end Inox.BagInput

