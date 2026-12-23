/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.FnsForward
public import Inox.BagInput.ProgFitCheck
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
# The hooks of admissibility in the encoded program, from the checks

`admHooks_of`: where the checks of the coverage hold, the programs fit (`progFitCheck`, with the
encoder's datatypes and functions of `bagsCheck`), and the input declares the types of the fields of
its constructors and of the results of its functions (`declCheck`), the hooks of `value_rel` for
`EncChk` hold under every list of instances of the input that `instances-ok` accepts (`AdmHooks`),
with the closures of the lambda entries as `QLD` gives them. They are `qHooksD` at `K_of C`.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

/-- The input declares the types of the fields of its constructors and of the results of its
functions. -/
def declCheck (R0 : InputRead) : Bool :=
  R0.ctors.all (fun | .Constructor _ _ fl => declared_params R0.sorts fl) &&
    R0.funs.all (fun | .FunDef _ _ _ _ r _ => declared_type R0.sorts r)

theorem declCheck_ctors {R0 : InputRead} (h : declCheck R0 = true) :
    ∀ c s fl, Constructor.Constructor c s fl ∈ R0.ctors → declared_params R0.sorts fl = true := by
  intro c s fl hm
  simp only [declCheck, Bool.and_eq_true, List.all_eq_true] at h
  exact h.1 _ hm

theorem declCheck_funs {R0 : InputRead} (h : declCheck R0 = true) :
    ∀ g nm tparams ids pts r body, lookup_fun R0.funs g = .Ok (.FunDef nm tparams ids pts r body) →
      declared_type R0.sorts r = true := by
  intro g nm tparams ids pts r body hl
  simp only [declCheck, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 _ (lookup_fun_some hl).1

/-- The instances of the declared types have declared results, where the functions have no type parameters
and have declared results. -/
theorem instances_declared {C : Coverage} {R0 : InputRead} (hU : UnintDecl C R0)
    (hfun : ∀ g nm tparams ids pts r body, lookup_fun R0.funs g = .Ok (.FunDef nm tparams ids pts r body) →
      tparams = [] ∧ declared_type R0.sorts r = true) {gt : List Inst}
    (hgt : ∀ i ∈ gt, InstDecl R0.program i) : InstResults (declared_type R0.sorts) gt := by
  refine ⟨fun g us ts u hm => ?_, fun f us ts u hm => ?_⟩
  · obtain ⟨nm, tparams, ids, pts, r, body, hl, -, e⟩ := hgt _ hm
    obtain ⟨rfl, hr⟩ := hfun _ _ _ _ _ _ _ hl
    refine declared_of_erase _ ?_
    rw [e]; simp only [zip_params]; rw [erase_subst_nil]
    exact declared_erase _ _ hr
  · obtain ⟨-, ts', u', -, -, rfl, hd, -⟩ := hU _ _ _ _ (hgt _ hm)
    simp only [declared_type, Bool.and_eq_true] at hd
    exact declared_of_erase _ hd.2

/-- The scalars of the elements of every stage are their own encodings. -/
theorem primSame_relAt {O : Oracle} {C : Coverage} {R0 Re : InputRead} : PrimSame (relAt O C R0 Re) := by
  have h : ∀ n, PrimSame (stage O R0.program Re.program C.names (elemsAt C) (sigOf C) (κOf C) n) := by
    intro n
    induction n with
    | zero => intro _ _ _ h; exact h.elim
    | succ n ih => intro _ _ _ h hp; exact rel_prim ih h hp
  intro i v v' ⟨n, hn⟩ hp
  exact h n i v v' hn hp

section
variable {O : Oracle} {L : BagLink} {C : Coverage} {R0 Re : InputRead}

theorem admHooks_of (hO : O.Sound) (hTW : O.Answered) (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (mergeInterps C.plain.sig Re)) (hc : sigOfCheck C = true)
    (hb : bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program = true)
    (hpf : progFitCheck C.names L.inv L.bi R0.program Re.program = true)
    (hef : eqFnsCheck C.names L.inv L.eq L.b1 L.b2 Re.funs = true)
    (hdc : declCheck R0 = true) (hUD : UnintDecl C R0)
    (hIF : InstsFit C.names (K_of C) R0.program Re.program) {Ls : List LambdaEntry} :
    ∀ gt, instances_ok R0.program gt gt = true →
      AdmHooks O C R0 Re Ls (QLD O R0.program Re.program Ls R0.sorts C.names) gt := by
  obtain ⟨-, hB⟩ := coverCheck_sigOf hO hTW hok h hi hc
  have hF := progFit_of hb hpf hef
  intro gt hgt
  exact qHooksD hB.toBaseCore hF hgt hO.toSoundRest primSame_relAt
    hIF (fun x t => fv_erase x t)
    (fun t ht => declared_erase _ _ ht)
    (declCheck_ctors hdc)
    (instances_declared hUD (fun g nm tparams ids pts r body hl =>
      ⟨(hF.funs g nm tparams ids pts r body hl).1, declCheck_funs hdc g nm tparams ids pts r body hl⟩) (instDecl_of_all hgt))

end

end Inox.BagInput
