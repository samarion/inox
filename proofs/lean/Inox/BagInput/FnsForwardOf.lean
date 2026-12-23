/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.BagInput.LamChecks

/-!
# The encodings of the functions that the input admits, from checks

`fnsForward_of_checks` gives `FnsForward` from computed checks of the input, of the encoded input and
of the coverage. It puts together `fnsForward_of`, the hooks of admissibility (`admHooks_of`) and the
hook of closures of `Ann` (`closureHook_of`). What it takes that is not computed is about the
entries of the lambdas of the program: their contexts are of declared types, and their closures have
encodings (`LamsEnc`), which `lamEncD_of` gives from a certificate.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

/-- What the encodings of values ask of the entries of the lambdas of the input: the variables that
they capture have declared types, and their closures at declared type bindings have encodings. -/
structure LamsEnc (O : Oracle) (C : Coverage) (R0 : InputRead) (gt : List Instance)
    (QL : List Param → Expr → List Param → List TypeBinding → List Param → Expr → List TypeBinding → Prop) :
    Prop where
  captured : ∀ ps b ctx, mem_lambda ps b ctx (O.lambdas R0.program) = true →
    declared_params R0.sorts ctx = true
  enc : ∀ ps b tys, declared_params R0.sorts (env_subst O tys) = true →
    LamEnc O C.names (sigOf C) (elemsAt C) (K_of C) R0.program gt (O.lambdas R0.program) QL ps b tys

section
variable {O : Oracle} {L : BagLink} {C : Coverage} {R0 Re : InputRead}

theorem fnsForward_of_checks (hO : O.Sound) (hTW : O.TypingWF R0.program) (hok : C.Ok)
    (h : coverCheck L C R0 Re = true) (hi : Re.interps = mergeInterps C.plain.sig Re)
    (hc : sigOfCheck C = true) (hfc : fnsForwardCheck C = true)
    (hfd : fnKindsDeclaredCheck C R0 = true) (hfit : fitCheck C R0 = true)
    (hpl : plainCheck C.names R0 = true) (hdc : declCheck R0 = true) {G0 : List Instance}
    (hb : bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program = true)
    (hpf : progFitCheck C.names L.inv L.bi R0.program Re.program G0 = true)
    {Ls : List LambdaEntry}
    (hL : ∀ gt, instances_ok R0.program gt gt = true →
      LamsEnc O C R0 gt (QLD O R0.program Re.program Ls R0.sorts C.names)) :
    FnsForward O C R0 Re Ls := by
  have hel : elemsOk C.plain = true := by
    simp only [coverCheck, Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1.1.1.1.2
  have hW := plainCheck_sort hpl
  have hPF := progFit_of hb hpf
  have hgen := fitCheck_eqSorts hfit
  refine fnsForward_of hO hTW hok h hi hc hfc hfd
    (admHooks_of hO hTW.toAnswered hok h hi hc hb hpf hdc)
    (fun gt hgt => (fit_of hel hfit hgt).ctor)
    (fun t ht => (fit_of (gt := []) hel hfit (by simp [instances_ok])).bagKind t ht)
    fun gt w T k hm he hgt hck => ?_
  have hd : declared_type R0.sorts T = true := List.all_eq_true.1 hfd _ hm
  refine ann_of_checks (annHooks_of hel hgen (plainCheck_ctor hpl)
    (closureHook_of hel hfit hO hgt hgen hW
      (fun c s fl hm => ⟨(plainCheck_mem hpl c s fl hm).1, (plainCheck_mem hpl c s fl hm).2.1⟩)
      (fun g us ts u hm => declared_noBag hW u (instances_declared
        (fun g nm tparams ids pts r body hl => ⟨(hPF.funs g nm tparams ids pts r body hl).1,
          declCheck_funs hdc g nm tparams ids pts r body hl⟩) hgt g us ts u hm))
      (fun ps b ctx hm x T hT => declared_noBagProp hW
        (declared_of_mem_params ((hL gt hgt).captured ps b ctx hm) hT))
      fun ts u ps b tys vars _ hcv => ?_))
    _ w (Nat.lt_succ_self _) _ _ (Nat.lt_succ_self _) ⟨declared_noBag hW T hd, declared_noProp T hd⟩ hck
  refine (hL gt hgt).enc ps b tys ?_
  simp only [value_checks, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcv
  rcases hcv.2 with h | ⟨_, h⟩
  · cases tys with
    | nil => rfl
    | cons _ _ => simp [no_type_bindings] at h
  · exact h.1.1.2

end

end Inox.BagInput
