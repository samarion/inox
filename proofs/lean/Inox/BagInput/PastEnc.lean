/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.UnintInterps
public import Inox.BagInput.PastAdmits
public import Inox.RefPair
public import Inox.BagInput.PastValues
public import Inox.BagInput.PlainCheckEnc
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
def pastArrowCheck (dfo : List Id → Ty → Bool) (R0 : InputRead) : Bool :=
  R0.unintTys.all fun (_, xs, T) => xs.isEmpty || match T with
    | .FunctionType ts u => tysEq (erase_all ts) ts && tyEq (erase u) u && dfo xs (.TupleType ts) && dfo xs u
    | _ => false

theorem pastArrowCheck_spec {dfo : List Id → Ty → Bool} {R0 : InputRead} (h : pastArrowCheck dfo R0 = true) {f : Id}
    {xs : List Id} {T : Ty} (hT : unintTyAt R0 f = some (xs, T)) (hxs : xs ≠ []) :
    ∃ ts u, T = .FunctionType ts u ∧ erase_all ts = ts ∧ erase u = u ∧ dfo xs (.TupleType ts) = true ∧
      dfo xs u = true := by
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
def FoInst (O1 : Oracle) (C : Coverage) (R0 Re : InputRead) (fo : Ty → Prop) (dfo : List Id → Ty → Bool) : Prop :=
  ∀ (xs : List Id) (es : List Ty) (t : Ty), xs.length = es.length → erase t = t → dfo xs t = true → (∀ e ∈ es, fo e) →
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
    {fo : Ty → Prop} {dfo : List Id → Ty → Bool} (hpa : pastArrowCheck dfo R0 = true) (hgf : GenPastFo fo C R0)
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
  have hl : xs.length = (is.map (elemsAt C)).length := by rw [List.length_map, hp.2.2.1]
  obtain ⟨hA, hAs⟩ := hfo xs (is.map (elemsAt C)) _ hl eA hdA hfe
  obtain ⟨hR', hRs⟩ := hfo xs (is.map (elemsAt C)) _ hl hu hdu hfe
  exact covPair_arrowInst hO hTW hR hTWF hok h hi hc hU hne htot hsc hk hx hasm hes hts hu hA hAs hR' hRs

section FirstOrder
variable {C : Coverage} {Re : InputRead}

theorem foTyIn_leafOf {xs : List Id} {t : Ty} (hf : foTyIn C xs t = true) (h1 : ∀ a, t ≠ .TypeParameter a)
    (h2 : ∀ ts, t ≠ .TupleType ts) : foLeaf t = true := by
  have hl := foTyIn_leaf h1 h2 hf
  simp only [foLeafOk, Bool.and_eq_true] at hl
  exact hl.1.1.1

mutual
/-- The instances of first-order types at types whose encodings `encOk` holds of have encodings `encOk` holds of. -/
theorem encOk_dsubst_fo {xs : List Id} {θ : Id → Option Ty}
    (hθ : ∀ a ∈ xs, ∃ u, θ a = some u ∧ encOk C Re (encTy C.names u) = true) :
    ∀ t : Ty, foTyIn C xs t = true → encOk C Re (encTy C.names t) = true →
      encOk C Re (encTy C.names (dsubst θ t)) = true
  | .TypeParameter a, hf, _ => by
    simp only [foTyIn, List.contains_iff_mem] at hf
    obtain ⟨u, hu, he⟩ := hθ a hf
    simp only [dsubst, hu]; exact he
  | .TupleType ts, hf, he => by
    simp only [foTyIn] at hf
    simp only [encOk, encTy, tyOkS, dsubst] at he ⊢
    exact encOks_dsubst_fo hθ ts hf he
  | .IntegerType, _, he | .BooleanType, _, he | .UnitType, _, he | .CharType, _, he | .RealType, _, he
  | .StringType, _, he | .BVType _ _, _, he | .FPType _ _, _, he | .RoundingModeType, _, he
  | .PropType, _, he => by simpa only [dsubst] using he
  | .ADTType _ _, hf, he | .SetType _, hf, he | .BagType _, hf, he | .MapType _ _, hf, he
  | .FunctionType _ _, hf, he | .RefinementType _ _ _, hf, he | .PiType _ _, hf, he
  | .SigmaType _ _, hf, he => by
    rw [foLeaf_dsubst θ (foTyIn_leafOf hf (by intro _ h; cases h) (by intro _ h; cases h))]; exact he
theorem encOks_dsubst_fo {xs : List Id} {θ : Id → Option Ty}
    (hθ : ∀ a ∈ xs, ∃ u, θ a = some u ∧ encOk C Re (encTy C.names u) = true) :
    ∀ ts : List Ty, foTysIn C xs ts = true →
      tysOkS (pSs Re.program) (progEqS Re.program) (encOkS C) [] (encEqS C) (fun u => cmpOkE Re.program (erase u))
        (encAds C Re.program) (encTys C.names ts) = true →
      tysOkS (pSs Re.program) (progEqS Re.program) (encOkS C) [] (encEqS C) (fun u => cmpOkE Re.program (erase u))
        (encAds C Re.program) (encTys C.names (dsubsts θ ts)) = true
  | [], _, _ => rfl
  | t :: ts, hf, he => by
    simp only [foTysIn, Bool.and_eq_true] at hf
    simp only [encTys, tysOkS, dsubsts, Bool.and_eq_true] at he ⊢
    exact ⟨encOk_dsubst_fo hθ t hf.1 he.1, encOks_dsubst_fo hθ ts hf.2 he.2⟩
end

theorem lookup_zip_len_mem : ∀ {xs : List Id} {es : List Ty}, xs.length = es.length → ∀ {a : Id}, a ∈ xs →
    ∃ u ∈ es, (xs.zip es).lookup a = some u
  | [], _, _, _, h => by simp at h
  | _ :: _, [], hl, _, _ => by simp at hl
  | x :: xs, e :: es, hl, a, h => by
    simp only [List.zip_cons_cons, List.lookup_cons]
    cases e' : a == x
    · have ha : a ∈ xs := by
        rcases List.mem_cons.1 h with h | h
        · simp [h] at e'
        · exact h
      obtain ⟨u, hu, hl'⟩ := lookup_zip_len_mem (by simpa using hl) ha
      exact ⟨u, List.mem_cons_of_mem _ hu, hl'⟩
    · exact ⟨e, List.mem_cons_self .., rfl⟩

/-- The first-order types whose encodings `encOk` holds of, at the type parameters `xs`. -/
noncomputable def foEncIn (C : Coverage) (Re : InputRead) (xs : List Id) (t : Ty) : Bool :=
  foTyIn C xs t && encOk C Re (encTy C.names t)

end FirstOrder

/-- **`FoInst` from the lemma on first-order values** (`foTy_alikeC`): at the types `foEncIn`, at first-order
elements whose encodings `encOk` holds of, where the elements that quantifiers range over are paired
(`quantPaired`). -/
theorem foInst_of (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hok : C.Ok)
    (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re))
    (hc : sigOfCheck C = true) (hU : UnintsAt C R0.program Re.program (elemsAt C)) (hne : R0.program ≠ Re.program)
    (hsc : varSigCheck C R0.program = true) (hbl : belowCheck C = true) {n : Nat} (hel : elemsCheck C R0 Re n = true)
    (hqp : quantPaired C = true) {Ls : List LambdaEntry}
    (hK : Keeps (varOracle O C R0 Re Ls) Re.program (encPlain C Re)) :
    FoInst (varOracle O C R0 Re Ls) C R0 Re (fun e => foEncIn C Re [] e = true) (foEncIn C Re) := by
  intro xs es t hl _ hd hes
  simp only [foEncIn, Bool.and_eq_true] at hd
  have hθ : ∀ a ∈ xs, ∃ u, (xs.zip es).lookup a = some u ∧ foEncIn C Re [] u = true := fun a ha => by
    obtain ⟨u, hu, hlk⟩ := lookup_zip_len_mem hl ha
    exact ⟨u, hlk, hes u hu⟩
  have hf := foTyIn_dsubst (fun a ha => (hθ a ha).imp fun u hu => ⟨hu.1, by
    have := hu.2; simp only [foEncIn, Bool.and_eq_true] at this; exact this.1⟩) t hd.1
  have he := encOk_dsubst_fo (fun a ha => (hθ a ha).imp fun u hu => ⟨hu.1, by
    have := hu.2; simp only [foEncIn, Bool.and_eq_true] at this; exact this.2⟩) t hd.1 hd.2
  exact foTy_alikeC hO hTW hR hok h hi hc hU hne hsc hbl hel hqp hK hf fun _ => he

/-- **`GenPastEnc` at first-order elements past the coverage**, from the checks: the declared types of the
uninterpreted functions with type parameters are types of functions without refinements whose parameters and
result are first order at their type parameters (`pastArrowCheck (foEncIn C Re)`), the encoder has no exact types
of functions, the bodies assume no propositions or the input is total, and the elements that quantifiers range over
are paired (`quantPaired`). That the elements past `top C` of each instance are first order is the named hypothesis
`GenPastFo`, as `GenPastDecl`, which is to come from restricting `polyUnint`. -/
theorem genPastEnc_fo (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hTWF : ∀ Q, O.AdmitsAll Q)
    (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re)) (hc : sigOfCheck C = true)
    (hU : UnintsAt C R0.program Re.program (elemsAt C)) (hne : R0.program ≠ Re.program)
    (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true) (hbl : belowCheck C = true) {n : Nat}
    (hel : elemsCheck C R0 Re n = true) (hqp : quantPaired C = true)
    {Ls : List LambdaEntry} (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re (encPlain C Re))
    (hx : exactFns C = []) (hasm : C.sig.asms = false ∨ totalProg R0.program = true)
    (hpa : pastArrowCheck (foEncIn C Re) R0 = true) (hgf : GenPastFo (fun e => foEncIn C Re [] e = true) C R0) :
    GenPastEnc (varOracle O C R0 Re Ls) C R0 Re :=
  genPastEnc_of hO hTW hR hTWF hok h hi hc hU hne htot hsc hk hx hasm hpa hgf
    (foInst_of hO hTW hR hok h hi hc hU hne hsc hbl hel hqp hk.keeps)

/-! ## Checked first-order restriction of `polyUnint` -/

section PolyUnintFo
variable {C : Coverage} {R0 Re : InputRead}

/-- `foEncIn` is preserved when substituting first-order types `es` for the type parameters `xs`. -/
theorem foEncIn_dsubst {xs : List Id} {es : List Ty} {t : Ty} (hl : xs.length = es.length)
    (hd : foEncIn C Re xs t = true) (hes : ∀ e ∈ es, foEncIn C Re [] e = true) :
    foEncIn C Re [] (dsubst (fun a => (xs.zip es).lookup a) t) = true := by
  simp only [foEncIn, Bool.and_eq_true] at hd ⊢
  have hθ : ∀ a ∈ xs, ∃ u, (xs.zip es).lookup a = some u ∧ foEncIn C Re [] u = true := fun a ha => by
    obtain ⟨u, hu, hlk⟩ := lookup_zip_len_mem hl ha
    exact ⟨u, hlk, hes u hu⟩
  exact ⟨foTyIn_dsubst (fun a ha => (hθ a ha).imp fun u hu => ⟨hu.1, by
      have := hu.2; simp only [foEncIn, Bool.and_eq_true] at this; exact this.1⟩) t hd.1,
    encOk_dsubst_fo (fun a ha => (hθ a ha).imp fun u hu => ⟨hu.1, by
      have := hu.2; simp only [foEncIn, Bool.and_eq_true] at this; exact this.2⟩) t hd.1 hd.2⟩

/-- **The checked first-order restriction of `polyUnint`**: keeps entries strictly below `top C`
unchanged, and restricts entries with an element past `top C` to instances where every element
satisfies `foEncIn C Re []`. `polyUnint` itself remains unrestricted for `PolyFns`/`UnintCalls`. -/
noncomputable def polyUnintFo (C : Coverage) (Re : InputRead) (f : Id) (is : List Nat) :
    Option (List Kind × Kind) :=
  if is.all (fun i => decide (i < top C)) || is.all (fun i => foEncIn C Re [] (elemsAt C i))
  then polyUnint C f is
  else none

theorem polyUnintFo_of_below {f : Id} {is : List Nat} (hb : ∀ i ∈ is, i < top C) :
    polyUnintFo C Re f is = polyUnint C f is := by
  have hall : is.all (fun i => decide (i < top C)) = true :=
    List.all_eq_true.2 fun i hi => decide_eq_true (hb i hi)
  simp only [polyUnintFo, hall, Bool.true_or, ↓reduceIte]

theorem polyUnintFo_past_spec {f : Id} {is : List Nat} (hp : ∃ i ∈ is, top C ≤ i)
    (h : (polyUnintFo C Re f is).isSome = true) :
    ∀ i ∈ is, foEncIn C Re [] (elemsAt C i) = true := by
  unfold polyUnintFo at h
  split at h
  · next hc =>
    rcases Bool.or_eq_true_iff.1 hc with hbl | hfo
    · obtain ⟨i, hi, hle⟩ := hp
      have hlt : i < top C := of_decide_eq_true (List.all_eq_true.1 hbl i hi)
      omega
    · exact fun i hi => List.all_eq_true.1 hfo i hi
  · simp at h

/-- `GenPastFo` holds whenever every instance past `top C` is accepted by `polyUnintFo`. -/
theorem genPastFo_of_polyUnintFo (hel0 : elemsOk C.plain = true)
    (hpu : ∀ f xs T is, PastInst C R0 f xs T is → (polyUnintFo C Re f is).isSome = true) :
    GenPastFo (fun e => foEncIn C Re [] e = true) C R0 :=
  fun f xs T is hp i hi =>
    ⟨elemsAt_erase hel0 i, polyUnintFo_past_spec hp.2.2.2.1 (hpu f xs T is hp) i hi⟩

/-- `PastInst` restricted to first-order instances past `top C` accepted by `polyUnintFo`. -/
def PastInstFo (C : Coverage) (R0 Re : InputRead) (f : Id) (xs : List Id) (T : Ty) (is : List Nat) : Prop :=
  PastInst C R0 f xs T is ∧ (∀ i ∈ is, foEncIn C Re [] (elemsAt C i) = true)

theorem pastInstFo_of_polyUnintFo {f : Id} {xs : List Id} {T : Ty} {is : List Nat}
    (hp : PastInst C R0 f xs T is) (hpu : (polyUnintFo C Re f is).isSome = true) :
    PastInstFo C R0 Re f xs T is :=
  ⟨hp, polyUnintFo_past_spec hp.2.2.2.1 hpu⟩

/-- `GenPastEnc` restricted to first-order instances past `top C` (`PastInstFo`). -/
def GenPastEncFo (O1 : Oracle) (C : Coverage) (R0 Re : InputRead) : Prop :=
  ∀ f xs T is, PastInstFo C R0 Re f xs T is →
    CovPair O1 C R0 Re [] (tyAt (xs.zip (is.map (elemsAt C))) T)
      (tyAt (xs.zip (encTys C.names (is.map (elemsAt C)))) (encTy C.names (erase T)))
      (Encoded.kindOf (K_of C) (erase (tyAt (xs.zip (is.map (elemsAt C))) T)))

theorem foLeaf_tidyFree (ow : Ty → Bool) : ∀ {t : Ty}, foLeaf t = true → tidyFree ow t = true
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => rfl
  | .ADTType _ [], _ => rfl
  | .ADTType _ (_ :: _), h | .TypeParameter _, h | .TupleType _, h | .SetType _, h | .BagType _, h
  | .MapType _ _, h | .FunctionType _ _, h | .RefinementType _ _ _, h | .PiType _ _, h | .SigmaType _ _, h
  | .PropType, h => by simp [foLeaf] at h

mutual
theorem tidyFree_foTyIn (ow : Ty → Bool) : ∀ t : Ty, foTyIn C [] t = true → tidyFree ow t = true
  | .TypeParameter _, hf => by simp [foTyIn] at hf
  | .TupleType ts, hf => by simp only [foTyIn] at hf; exact tidyFrees_foTysIn ow ts hf
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => rfl
  | .ADTType _ _, hf | .SetType _, hf | .BagType _, hf | .MapType _ _, hf
  | .FunctionType _ _, hf | .RefinementType _ _ _, hf | .PiType _ _, hf | .SigmaType _ _, hf
  | .PropType, hf => foLeaf_tidyFree ow (foTyIn_leafOf hf (by intro _ h; cases h) (by intro _ h; cases h))
theorem tidyFrees_foTysIn (ow : Ty → Bool) : ∀ ts : List Ty, foTysIn C [] ts = true → tidyFrees ow ts = true
  | [], _ => rfl
  | t :: ts, hf => by
    simp only [foTysIn, Bool.and_eq_true] at hf
    simp only [tidyFrees, tidyFree_foTyIn ow t hf.1, tidyFrees_foTysIn ow ts hf.2, Bool.and_self]
end

mutual
theorem tidyFree_dsubst_fo (ow : Ty → Bool) {xs : List Id} {θ : Id → Option Ty}
    (hθ : ∀ a ∈ xs, ∃ u, θ a = some u ∧ tidyFree ow u = true) :
    ∀ t : Ty, foTyIn C xs t = true → tidyFree ow (dsubst θ t) = true
  | .TypeParameter a, hf => by
    simp only [foTyIn, List.contains_iff_mem] at hf
    obtain ⟨u, hu, ht⟩ := hθ a hf
    simp only [dsubst, hu]; exact ht
  | .TupleType ts, hf => by
    simp only [foTyIn] at hf
    simp only [dsubst, tidyFree]
    exact tidyFrees_dsubst_fo ow hθ ts hf
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => rfl
  | .ADTType _ _, hf | .SetType _, hf | .BagType _, hf | .MapType _ _, hf
  | .FunctionType _ _, hf | .RefinementType _ _ _, hf | .PiType _ _, hf | .SigmaType _ _, hf
  | .PropType, hf => by
    have hl := foTyIn_leafOf hf (by intro _ h; cases h) (by intro _ h; cases h)
    rw [foLeaf_dsubst θ hl]
    exact foLeaf_tidyFree ow hl
theorem tidyFrees_dsubst_fo (ow : Ty → Bool) {xs : List Id} {θ : Id → Option Ty}
    (hθ : ∀ a ∈ xs, ∃ u, θ a = some u ∧ tidyFree ow u = true) :
    ∀ ts : List Ty, foTysIn C xs ts = true → tidyFrees ow (dsubsts θ ts) = true
  | [], _ => rfl
  | t :: ts, hf => by
    simp only [foTysIn, Bool.and_eq_true] at hf
    simp only [dsubsts, tidyFrees, Bool.and_eq_true]
    exact ⟨tidyFree_dsubst_fo ow hθ t hf.1, tidyFrees_dsubst_fo ow hθ ts hf.2⟩
end

/-- Instances of declarations passing `pastArrowCheck (foEncIn C Re)` at first-order elements are `tidyFree`. -/
theorem tidyFree_pastArrow_fo {ow : Ty → Bool} (hpa : pastArrowCheck (foEncIn C Re) R0 = true)
    {f : Id} {xs : List Id} {T : Ty} {is : List Nat} (hp : PastInst C R0 f xs T is)
    (hfo : ∀ i ∈ is, foEncIn C Re [] (elemsAt C i) = true) :
    tidyFree ow (tyAt (xs.zip (is.map (elemsAt C))) T) = true := by
  obtain ⟨ts, u, rfl, -, -, -, hdu⟩ := pastArrowCheck_spec hpa hp.2.1 (unintTParams_ne_nil hp.1)
  simp only [foEncIn, Bool.and_eq_true] at hdu
  have hl : xs.length = (is.map (elemsAt C)).length := by rw [List.length_map, hp.2.2.1]
  have hθ : ∀ a ∈ xs, ∃ w, (xs.zip (is.map (elemsAt C))).lookup a = some w ∧ tidyFree ow w = true :=
    fun a ha => by
      obtain ⟨w, hw, hlk⟩ := lookup_zip_len_mem hl ha
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw
      have hfi := hfo i hi
      simp only [foEncIn, Bool.and_eq_true] at hfi
      exact ⟨_, hlk, tidyFree_foTyIn ow _ hfi.1⟩
  exact tidyFree_dsubst_fo ow hθ u hdu.1

/-- `GenPastDecl` from `pastArrowCheck (foEncIn C Re)`, `GenPastFo`, and declarations of the first-order
elements: the `tidyFree` half is discharged by `tidyFree_pastArrow_fo`. -/
theorem genPastDecl_fo_of_decl (hpa : pastArrowCheck (foEncIn C Re) R0 = true)
    (hgf : GenPastFo (fun e => foEncIn C Re [] e = true) C R0)
    (hdec : ∀ i, foEncIn C Re [] (elemsAt C i) = true → declared_type R0.sorts (elemsAt C i) = true) :
    GenPastDecl C R0 := by
  intro f xs T is hp
  have hfo : ∀ i ∈ is, foEncIn C Re [] (elemsAt C i) = true := fun i hi => (hgf f xs T is hp i hi).2
  refine ⟨?_, tidyFree_pastArrow_fo hpa hp hfo⟩
  have hall : ∀ js : List Nat, (∀ i ∈ js, foEncIn C Re [] (elemsAt C i) = true) →
      declared_types R0.sorts (js.map (elemsAt C)) = true := by
    intro js hj
    induction js with
    | nil => rfl
    | cons j js ih =>
      simp only [List.map_cons, declared_types, Bool.and_eq_true]
      exact ⟨hdec j (hj j List.mem_cons_self), ih fun i hi => hj i (List.mem_cons_of_mem _ hi)⟩
  exact hall is hfo

end PolyUnintFo

/-- **`GenPastEncFo` unconditionally from the checks**, for every instance past `top C` accepted by
`polyUnintFo`: needs neither `not_pastInst` nor an external `GenPastFo` hypothesis. -/
theorem genPastEncFo_of_checks (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hTWF : ∀ Q, O.AdmitsAll Q)
    (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re)) (hc : sigOfCheck C = true)
    (hU : UnintsAt C R0.program Re.program (elemsAt C)) (hne : R0.program ≠ Re.program)
    (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true) (hbl : belowCheck C = true) {n : Nat}
    (hel : elemsCheck C R0 Re n = true) (hqp : quantPaired C = true)
    {Ls : List LambdaEntry} (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re (encPlain C Re))
    (hx : exactFns C = []) (hasm : C.sig.asms = false ∨ totalProg R0.program = true)
    (hpa : pastArrowCheck (foEncIn C Re) R0 = true) :
    GenPastEncFo (varOracle O C R0 Re Ls) C R0 Re := by
  intro f xs T is ⟨hp, hfo⟩
  have hel0 : elemsOk C.plain = true := by
    simp only [coverCheck, Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1.1.2
  have hxs : xs ≠ [] := unintTParams_ne_nil hp.1
  obtain ⟨ts, u, rfl, hts, hu, hdA, hdu⟩ := pastArrowCheck_spec hpa hp.2.1 hxs
  have hes : erase_all (is.map (elemsAt C)) = is.map (elemsAt C) := by
    have : ∀ js : List Nat, (∀ i ∈ js, erase (elemsAt C i) = elemsAt C i) →
        erase_all (js.map (elemsAt C)) = js.map (elemsAt C) := by
      intro js hj
      induction js with
      | nil => rfl
      | cons j js ih =>
        simp only [List.map_cons, erase_all, List.cons.injEq]
        exact ⟨hj j (by simp), ih fun i hi => hj i (by simp [hi])⟩
    exact this is fun i _ => elemsAt_erase hel0 i
  have hfe : ∀ e ∈ is.map (elemsAt C), foEncIn C Re [] e = true := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
    exact hfo i hi
  have eA : erase (.TupleType ts) = .TupleType ts := by simp only [erase, hts]
  have hl : xs.length = (is.map (elemsAt C)).length := by rw [List.length_map, hp.2.2.1]
  have hfi := foInst_of hO hTW hR hok h hi hc hU hne hsc hbl hel hqp hk.keeps
  obtain ⟨hA, hAs⟩ := hfi xs (is.map (elemsAt C)) _ hl eA hdA hfe
  obtain ⟨hR', hRs⟩ := hfi xs (is.map (elemsAt C)) _ hl hu hdu hfe
  exact covPair_arrowInst hO hTW hR hTWF hok h hi hc hU hne htot hsc hk hx hasm hes hts hu hA hAs hR' hRs

/-- **`GenPastEnc` via `genPastEnc_fo` and `polyUnintFo`**, without requiring `not_pastInst` or a
separate `GenPastFo` hypothesis. -/
theorem genPastEnc_fo_of_polyUnintFo (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hTWF : ∀ Q, O.AdmitsAll Q)
    (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (addedInterps C.names C.plain.sig Re)) (hc : sigOfCheck C = true)
    (hU : UnintsAt C R0.program Re.program (elemsAt C)) (hne : R0.program ≠ Re.program)
    (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true) (hbl : belowCheck C = true) {n : Nat}
    (hel : elemsCheck C R0 Re n = true) (hqp : quantPaired C = true)
    {Ls : List LambdaEntry} (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re (encPlain C Re))
    (hx : exactFns C = []) (hasm : C.sig.asms = false ∨ totalProg R0.program = true)
    (hpa : pastArrowCheck (foEncIn C Re) R0 = true)
    (hpu : ∀ f xs T is, PastInst C R0 f xs T is → (polyUnintFo C Re f is).isSome = true) :
    GenPastEnc (varOracle O C R0 Re Ls) C R0 Re := by
  have hel0 : elemsOk C.plain = true := by
    simp only [coverCheck, Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1.1.2
  exact genPastEnc_fo hO hTW hR hTWF hok h hi hc hU hne htot hsc hbl hel hqp hk hx hasm hpa
    (genPastFo_of_polyUnintFo hel0 hpu)

/-- **`GenPastRes` at first-order instances past the coverage**, where the encoded result types
satisfy `argTyOk` (`resultsRefined_of`). -/
theorem genPastRes_fo (hO : O.Sound) (hR : O.Respects) (hTW : O.Answered)
    (hne : R0.program ≠ Re.program) {Ls : List LambdaEntry}
    (hpa : pastArrowCheck (foEncIn C Re) R0 = true)
    (hgf : GenPastFo (fun e => foEncIn C Re [] e = true) C R0)
    (harg : ∀ e, foEncIn C Re [] e = true → argTyOk Re.ctors Re.sorts (encTy C.names e) = true) :
    GenPastRes O (varOracle O C R0 Re Ls) C R0 Re := by
  intro f xs T is hp _ _ _ _ _ hft _
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  obtain ⟨ts, u, rfl, hts, hu, -, hdu⟩ := pastArrowCheck_spec hpa hp.2.1 (unintTParams_ne_nil hp.1)
  have hl : xs.length = (is.map (elemsAt C)).length := by rw [List.length_map, hp.2.2.1]
  have hfe : ∀ e ∈ is.map (elemsAt C), foEncIn C Re [] e = true := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
    exact (hgf f xs _ is hp i hi).2
  have hres : foEncIn C Re [] (dsubst (fun a => (xs.zip (is.map (elemsAt C))).lookup a) u) = true :=
    foEncIn_dsubst hl hdu hfe
  have eT : erase (.FunctionType ts u) = .FunctionType ts u := by simp only [erase, hts, hu]
  have eE : tyAt (xs.zip (encTys C.names (is.map (elemsAt C)))) (encTy C.names (erase (.FunctionType ts u))) =
      .FunctionType (encTys C.names (dsubsts (fun a => (xs.zip (is.map (elemsAt C))).lookup a) ts))
        (encTy C.names (dsubst (fun a => (xs.zip (is.map (elemsAt C))).lookup a) u)) := by
    rw [eT]
    exact dsubst_encTy (lookup_zip_encTys C.names xs (is.map (elemsAt C))) _ eT
  rw [eE] at hft ⊢
  exact resultsRefined_of hO1 hT1 rfl hft (.inl (harg _ hres))

/-- **`allInterps_typed` with `GenPastEnc` discharged by `genPastEnc_fo` and `polyUnintFo`**, without
requiring `not_pastInst`, keeping `UnintInterps.allInterps_typed` and all `Certify/`-facing
signatures unchanged. -/
theorem allInterps_typed_fo (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects)
    (hTWF : ∀ Q, O.AdmitsAll Q) (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Re.interps = allInterps C R0 Re) (hc : sigOfCheck C = true)
    (hfit : FitAll C R0 ∧ fitBase C R0 = true) (hpl : plainCheck C.names R0 = true) (har : sortArityCheck C R0 = true)
    (hdc : declCheck R0 = true) (hUD : UnintDecl C R0)
    (hIF : InstsFit C.names (K_of C) R0.program Re.program)
    (hb : bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program = true)
    (hpf : progFitCheck C.names L.inv L.bi R0.program Re.program = true)
    (hef : eqFnsCheck C.names L.inv L.eq L.b1 L.b2 Re.funs = true)
    (hne : R0.program ≠ Re.program) (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true)
    (hfc : fnsForwardCheck C = true) {n : Nat} (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true)
    (hel : elemsCheck C R0 Re n = true) (hqp : quantPaired C = true)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) (hEx : ExactAdmits O C R0 Re Ls) {plainS : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re (encPlain C Re))
    (hkS : InKeeps (varOracle O C R0 Re Ls) C R0 Re plainS)
    (hY : SortsArg (varOracle O C R0 Re Ls) C R0 Re (argSorts C))
    (hD : SortsPos (varOracle O C R0 Re Ls) C R0 Re F) (hW : OneWay (varOracle O C R0 Re Ls) R0.program Re.program C.names
      (relAt (varOracle O C R0 Re Ls) C R0 Re) (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C))
    [KeepsAdmitted (varOracle O C R0 Re Ls) Re.program]
    (hck : unintInterpsCheck C F R0 Re = true) (hit : InputRead.InterpsTyped O R0) (hL : C.sig.unint ≠ [] → O.LamsPure R0)
    (hco : C.sig.unint ≠ [] → ∀ g ts, (K_of C).callOk g ts = true) (hG : GuardsOk C R0 Re)
    (hx : exactFns C = []) (hasm : C.sig.asms = false ∨ totalProg R0.program = true)
    (hpa : pastArrowCheck (foEncIn C Re) R0 = true)
    (hpu : ∀ f xs T is, PastInst C R0 f xs T is → (polyUnintFo C Re f is).isSome = true)
    (hdec : ∀ i, foEncIn C Re [] (elemsAt C i) = true → declared_type R0.sorts (elemsAt C i) = true)
    (harg : ∀ e, foEncIn C Re [] e = true → argTyOk Re.ctors Re.sorts (encTy C.names e) = true) :
    InputRead.InterpsTyped (varOracle O C R0 Re Ls) Re := by
  have hel0 : elemsOk C.plain = true := by
    simp only [coverCheck, Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1.1.2
  have hgf : GenPastFo (fun e => foEncIn C Re [] e = true) C R0 :=
    genPastFo_of_polyUnintFo hel0 hpu
  have hgd : GenPastDecl C R0 := genPastDecl_fo_of_decl hpa hgf hdec
  have hU := unintsAt_of hO h hi hfit hpl har hdc hUD hck hit hL hco hgd
  have hi' := allInterps_merges hi
  have hge := genPastEnc_fo hO hTW hR hTWF hok h hi' hc hU hne htot hsc hbl hel hqp hk hx hasm hpa hgf
  have hgr := genPastRes_fo hO hR hTW hne (Ls := Ls) hpa hgf harg
  exact allInterps_typed hO hTW hR hTWF hok h hi hc hfit hpl har hdc hUD hIF hb hpf hef hne htot hsc hfc hbl how hel
    hf hEx hk hkS hY hD hW hck hit hL hco hG hgd hge hgr

end Inox.BagInput

