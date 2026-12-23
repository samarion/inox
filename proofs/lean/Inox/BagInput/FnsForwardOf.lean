/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.BagInput.LamChecks

/-!
# The encodings of the functions that the input admits, from checks

`fnsForward_of_checks` gives `FnsForward` from computed checks of the input, of the encoded input and
of the coverage. It puts together `fnsForward_of`, the hooks of admissibility (`admHooks_of`) and the
hook of closures of `Ann` (`closureHook_of`). What it takes that is not computed is that the closures
of the lambdas of the program have encodings (`LamsEnc`), which `lamEncD_of` gives from a certificate.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

/-- The closures of the lambdas of the input at declared type bindings have encodings. -/
def LamsEnc (O : Oracle) (C : Coverage) (R0 : InputRead) (gt : List Inst)
    (QL : List Param → Expr → List Param → List TypeBinding → List Param → Expr → List TypeBinding → Prop) :
    Prop :=
  ∀ ps b tys, declared_params R0.sorts (env_subst O tys) = true →
    LamEnc O C.names (sigOf C) (elemsAt C) (K_of C) R0.program gt (O.lambdas R0.program) QL ps b tys

section
variable {O : Oracle} {L : BagLink} {C : Coverage} {R0 Re : InputRead}

theorem fnsForward_of_fit (hO : O.Sound) (hTW : O.TypingWF R0.program) (hok : C.Ok)
    (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (mergeInterps C.plain.sig Re))
    (hc : sigOfCheck C = true) (hfc : fnsForwardCheck C = true)
    (hfd : fnKindsDeclaredCheck C R0 = true) (hFA : FitAll C R0) (hfb : fitBase C R0 = true)
    (hpl : plainCheck C.names R0 = true) (har : sortArityCheck C R0 = true) (hdc : declCheck R0 = true)
    (hUD : UnintDecl C R0) (hIF : InstsFit C.names (K_of C) R0.program Re.program)
    (hb : bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program = true)
    (hpf : progFitCheck C.names L.inv L.bi R0.program Re.program = true)
    (hef : eqFnsCheck C.names L.inv L.eq L.b1 L.b2 Re.funs = true)
    {Ls : List LambdaEntry}
    (hL : ∀ gt, instances_ok R0.program gt gt = true →
      LamsEnc O C R0 gt (QLD O R0.program Re.program Ls R0.sorts C.names)) :
    FnsForward O C R0 Re Ls := by
  have hel : elemsOk C.plain = true := by
    simp only [coverCheck, Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1.1.1.1.2
  have hW := plainCheck_sort hpl
  have hPF := progFit_of hb hpf hef
  have hgen := fitBase_eqSorts hfb
  refine fnsForward_of hO hTW hok h hi hc hfc hfd
    (admHooks_of hO hTW.toAnswered hok h hi hc hb hpf hef hdc hUD hIF)
    (fun gt hgt => (hFA gt hgt).ctor)
    (fun t ht => (hFA [] (by simp [instances_ok])).bagKind t ht)
    fun gt w T k hm he hgt hck => ?_
  have hd : declared_type R0.sorts T = true := List.all_eq_true.1 hfd _ hm
  refine ann_of_checks (annHooks_declared hel hgen hW (plainCheck_ctor hpl)
    (closureHook_of_fit hel hFA hO hgt har hgen hW
      (fun c s fl hm => ⟨(plainCheck_mem hpl c s fl hm).1, declared_noBagPs hW fl (plainCheck_mem hpl c s fl hm).2⟩)
      ((instances_declared hUD
        (fun g nm tparams ids pts r body hl => ⟨(hPF.funs g nm tparams ids pts r body hl).1,
          declCheck_funs hdc g nm tparams ids pts r body hl⟩) (instDecl_of_all hgt)).mono fun u h =>
        declared_noBag hW u h)
      fun ts u ps b tys vars _ hcv => ?_))
    _ w (Nat.lt_succ_self _) _ _ (Nat.lt_succ_self _) hd hck
  refine hL gt hgt ps b tys ?_
  simp only [value_checks, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcv
  rcases hcv.2 with h | ⟨_, h⟩
  · cases tys with
    | nil => rfl
    | cons _ _ => simp [no_type_bindings] at h
  · exact h.1.1.2


/-- `fnsForward_of_fit` at the `Fit` of `fit_of`. -/
theorem fnsForward_of_checks (hO : O.Sound) (hTW : O.TypingWF R0.program) (hok : C.Ok)
    (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (mergeInterps C.plain.sig Re))
    (hc : sigOfCheck C = true) (hfc : fnsForwardCheck C = true)
    (hfd : fnKindsDeclaredCheck C R0 = true) (hfit : fitCheck C R0 = true)
    (hpl : plainCheck C.names R0 = true) (har : sortArityCheck C R0 = true) (hdc : declCheck R0 = true)
    (hUD : UnintDecl C R0) (hIF : InstsFit C.names (K_of C) R0.program Re.program)
    (hb : bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program = true)
    (hpf : progFitCheck C.names L.inv L.bi R0.program Re.program = true)
    (hef : eqFnsCheck C.names L.inv L.eq L.b1 L.b2 Re.funs = true)
    {Ls : List LambdaEntry}
    (hL : ∀ gt, instances_ok R0.program gt gt = true →
      LamsEnc O C R0 gt (QLD O R0.program Re.program Ls R0.sorts C.names)) :
    FnsForward O C R0 Re Ls :=
  fnsForward_of_fit hO hTW hok h hi hc hfc hfd (fitAll_of (by
    simp only [coverCheck, Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1.1.1.1.2) hfit hUD) (fitBase_of hfit) hpl har hdc hUD hIF hb hpf hef hL

/-- **`FnsForward` with functions with type parameters**. -/
theorem fnsForward_of_checksP (hO : O.Sound) (hTW : O.TypingWF R0.program) (hok : C.Ok)
    (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (mergeInterps C.plain.sig Re))
    (hc : sigOfCheck C = true) (hfc : fnsForwardCheck C = true)
    (hfd : fnKindsDeclaredCheck C R0 = true) (hfit : fitCheckP C R0 = true)
    (hpl : plainCheck C.names R0 = true) (har : sortArityCheck C R0 = true) (hdc : declCheck R0 = true)
    (hUD : UnintDecl C R0) (hIF : InstsFit C.names (K_of C) R0.program Re.program)
    (hb : bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program = true)
    (hpf : progFitCheck C.names L.inv L.bi R0.program Re.program = true)
    (hef : eqFnsCheck C.names L.inv L.eq L.b1 L.b2 Re.funs = true)
    {Ls : List LambdaEntry}
    (hL : ∀ gt, instances_ok R0.program gt gt = true →
      LamsEnc O C R0 gt (QLD O R0.program Re.program Ls R0.sorts C.names)) :
    FnsForward O C R0 Re Ls :=
  fnsForward_of_fit hO hTW hok h hi hc hfc hfd (fitAll_poly (by
    simp only [coverCheck, Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1.1.1.1.2) hfit hUD) (fitBase_of_P hfit) hpl har hdc hUD hIF hb hpf hef hL
end

end Inox.BagInput
