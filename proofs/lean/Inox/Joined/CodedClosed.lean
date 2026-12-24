/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.CodedCheck
public import Inox.Joined.LamsBy
public import Inox.Joined.TcESubst
import all Inox.Semantics

@[expose] public section

/-!
# The lambdas that the query may name by codes are closed

Where `InputRead.codedClosedB` holds, the lambdas that evaluation comes to in the bodies of these
lambdas and of the functions are of them too (`codedClosed_body`, `codedClosed_fn`), as `LamsClosedBy`
asks, and the results of applications of function values that hold closures of these lambdas only, on
arguments that do, hold such closures only (`deepBy_apply`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Lams

section
variable {R : InputRead}

theorem lamsCoded_of_lamIn {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)}
    {σ Γ Δ : List (Id × Ty)} {e : Expr} {qs : List Param} {c : Expr} (h : R.lamsCoded e = true)
    (hm : LamIn P GT σ Γ e Δ qs c) : R.Coded qs c := by
  obtain ⟨ctx', hx⟩ := exprLams_of_lamIn (t := fun _ _ => none) hm []
  exact List.all_eq_true.mp h _ hx

/-- **The lambdas that evaluation comes to in the body of a lambda that the query may name by a code
are such lambdas too**, where `codedClosedB` holds. -/
theorem codedClosed_body (h : R.codedClosedB = true) {P : Program}
    {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ Δ : List (Id × Ty)} {ps qs : List Param}
    {b c : Expr} (hc : R.Coded ps b) (hm : LamIn P GT σ Γ b Δ qs c) : R.Coded qs c := by
  simp only [InputRead.codedClosedB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨-, hl⟩, hd⟩ := h
  simp only [InputRead.Coded, InputRead.codes, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at hc
  rcases hc with ⟨q, hq, -, he⟩ | hc
  · rw [← Inox.Lowered.exprEq_eq _ _ _ he] at hm
    exact lamsCoded_of_lamIn (hl q hq) hm
  · unfold InputRead.codesDiv at hc
    split at hc
    · next x i y d hdv =>
      simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hc
      obtain ⟨-, q, hq, -, he⟩ := hc
      have hdl := hd q hq
      rw [Inox.Lowered.exprEq_eq _ _ _ he] at hdl
      obtain ⟨ctx', hx⟩ := exprLams_of_lamIn (t := fun _ _ => none) hm []
      have hx' : (qs, c, ctx') ∈ exprLams (fun _ _ => none) [] d := by
        unfold divOf? at hdv
        split at hdv <;> cases hdv <;> simpa [exprLams] using hx
      exact List.all_eq_true.mp hdl _ hx'
    · cases hc

/-- **The lambdas that evaluation comes to in the body of a function of the input are lambdas that the
query may name by codes**, where `codedClosedB` holds. -/
theorem codedClosed_fn (h : R.codedClosedB = true) {GT : List (Callee × List Ty × List Ty × Ty)}
    {σ Γ Δ : List (Id × Ty)} {g nm : Id} {tparams ids : List Id} {pts : List Ty} {r : Ty} {body : Expr}
    {qs : List Param} {c : Expr}
    (hf : lookup_fun (progFuns R.program) g = .Ok (.FunDef nm tparams ids pts r body))
    (hm : LamIn R.program GT σ Γ body Δ qs c) : R.Coded qs c := by
  simp only [InputRead.codedClosedB, Bool.and_eq_true, List.all_eq_true] at h
  exact lamsCoded_of_lamIn (h.1.1 _ (lookup_fun_mem' hf)) hm

/-- **The results of applications of function values that hold coded closures only, on arguments
that do, hold coded closures only**, where evaluation keeps these (`EvalAdmits`). -/
theorem deepBy_apply {O : Oracle} [KeepsAdmitted O R.program]
    [EvalAdmits (.lamsBy R.Coded O R.program) R.program] (hO : O.Sound) {Ts : List Ty} {U : Ty} {f : Value}
    (hf : TCV O R.program (.FunctionType Ts U) f) (hdf : DeepBy R.Coded f) {xs : List Value}
    (hx : TCVL O R.program Ts xs) (hdx : ∀ x ∈ xs, DeepBy R.Coded x) {n : Int} {r : Value}
    (hr : apply O R.program true n f xs = .Ok r) : DeepBy R.Coded r :=
  have : CollsOk (.lamsBy R.Coded O R.program) O R.program := collsOk_lamsBy KeepsAdmitted.colls
  deepBy_of_tcva (apply_tcv hO (tcva_lamsBy hO.toSoundRest hf hdf) (tcvla_lamsBy hO.toSoundRest hx hdx) hr)

end

end Inox.Joined
