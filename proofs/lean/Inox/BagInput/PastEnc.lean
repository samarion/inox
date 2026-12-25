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
