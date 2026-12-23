/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.BagInput.FnsForward
import Inox.BagInput.ProgFitCheck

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

/-- The instances that `instances-ok` accepts of functions without type parameters and with declared
results have declared results. -/
theorem instances_declared {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is' : List Interpretation} {eqv : FunctionEquality} {ft : FunctionTypes} {gt0 : List Instance}
    (hfun : ∀ g nm tparams ids pts r body, lookup_fun fs g = .Ok (.FunDef nm tparams ids pts r body) →
      tparams = [] ∧ declared_type ss r = true) :
    ∀ {gt : List Instance}, instances_ok (.Program fs cs ss is' eqv ft) gt0 gt = true →
      ∀ g us ts u, Instance.Instance g us ts u ∈ gt → declared_type ss u = true
  | [], _, _, _, _, _, hm => by cases hm
  | .Instance g0 us0 ts0 u0 :: gt, h, g, us, ts, u, hm => by
    simp only [instances_ok, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases List.mem_cons.1 hm with e | hm
    · cases e
      split at h1
      · rename_i nm tparams ids pts r body hl
        obtain ⟨rfl, hr⟩ := hfun _ _ _ _ _ _ _ hl
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        have hu : erase u0 = erase r := by
          rw [h1.1.2.2]; simp only [zip_params]; exact erase_subst_nil r
        exact declared_of_erase _ (by rw [hu]; exact declared_erase _ _ hr)
      · cases h1
    · exact instances_declared hfun h2 g us ts u hm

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
    (hi : Interprets Re.interps (mergeInterps C.plain.sig Re)) (hc : sigOfCheck C = true) {G0 : List Instance}
    (hb : bagsCheck C.names L.inv L.bi L.eq L.b1 L.b2 Re.program = true)
    (hpf : progFitCheck C.names L.inv L.bi R0.program Re.program G0 = true)
    (hef : eqFnsCheck C.names L.inv L.eq L.b1 L.b2 Re.funs = true)
    (hdc : declCheck R0 = true) {Ls : List LambdaEntry} :
    ∀ gt, instances_ok R0.program gt gt = true →
      AdmHooks O C R0 Re Ls (QLD O R0.program Re.program Ls R0.sorts C.names) gt := by
  obtain ⟨-, hB⟩ := coverCheck_sigOf hO hTW hok h hi hc
  have hF := progFit_of hb hpf hef
  intro gt hgt
  exact qHooksD hB.toBaseCore hF hgt hO.toSoundRest primSame_relAt
    (fun t ht => by show erase (erase t) = t; rw [erase_erase, ht]) refines_erase_self
    (fun x e hx => hx ▸ freshOf_not_free e) rfl (fun x t => fv_erase x t)
    (fun t ht => declared_erase _ _ ht)
    (declCheck_ctors hdc)
    (instances_declared (fun g nm tparams ids pts r body hl =>
      ⟨(hF.funs g nm tparams ids pts r body hl).1, declCheck_funs hdc g nm tparams ids pts r body hl⟩) hgt)

end

end Inox.BagInput
