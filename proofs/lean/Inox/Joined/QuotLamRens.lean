/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.QuotLink
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics
import all Inox.FEval

@[expose] public section


/-!
# The lambdas that a link of an input with quotients names by one code

A link that `lamsClosed` accepts names each lambda of `Link.lc` by the code of its closures, and may
name others by the same constant (`Link.lr`): lambdas of the input that are that of the constant up to
the names of the variables that they bind, or once simplified (`lrCheck`). The closures of each, in an environment of the
variables that they capture, have the code of the closure of the lambda of the constant in an
environment of values of one class with these, at the type of its dispatcher (`lamRen_code`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered

section
variable [FunTyping] [ByResults] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}

/-- The closure of the lambda `ps ↦ b` in the environment of `tys` and `vs`. -/
abbrev lamClo (ps : List Param) (b : Expr) (tys : List TypeBinding) (vs : List Binding) : Value :=
  .ClosureV ps b (capture (.Env tys vs) (.Lambda ps b))

omit [FunTyping] in
/-- A lambda that type checks in the context of a constant of no captured variables has no free
variables. -/
theorem lamWf_closed {c : Id} {ps : List Param} {b : Expr} {T : Ty}
    (hwf : LamWf R (L.laCtx R c []) (.Lambda ps b) T) : ∀ y, occurs_free y (.Lambda ps b) = false := by
  intro y
  cases hy : occurs_free y (.Lambda ps b) with
  | false => rfl
  | true =>
    have := free_lam_closedIn hwf.1 (z := y) (by
      simp only [occurs_free, occurs_free_params, param_ids, mem_id, Bool.not_false, Bool.true_and,
        Bool.false_or]
      exact hy)
    simp [Link.laCtx] at this

/-- The closures of a lambda that type checks in the context of a constant of no captured variables,
where no type is bound or it names no type parameter, are function values of its type, of the code of its
closure in the empty environment. -/
theorem lamWf_code [KeepsAdmitted O R.program] [InterpsOk O R] (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hR : ByResults.on → ResultsOk O R.program) {c : Id}
    {ps : List Param} {b : Expr} {Ts : List Ty} {U : Ty}
    (hwf : LamWf R (L.laCtx R c []) (.Lambda ps b) (.FunctionType Ts U))
    {tys : List TypeBinding} (hty : tys = [] ∨ NoTyParams (.Lambda ps b)) (vs : List Binding) :
    (FunPlain O R (.FunctionType Ts U) (lamClo ps b tys vs) ∧
      (ByResults.on → PerS O R.program (erase (.FunctionType Ts U)) (lamClo ps b tys vs)
        (lamClo ps b tys vs))) ∧
      linkCd O R.program (.FunctionType Ts U) (lamClo ps b tys vs) =
        linkCd O R.program (.FunctionType Ts U) (lamClo ps b [] []) := by
  have hev : ∀ tys vs, eval O R.program true 0 (.Env tys vs) (.Lambda ps b) =
      .Ok (lamClo ps b tys vs) := fun _ _ => by simp only [eval]
  obtain ⟨hf, m, v', hv', hcd⟩ := lamWf_val (vs2 := []) hO hTW hR hwf
    (fun p hp => by simp [Link.laCtx] at hp) (fun x T hx => by simp [Link.laCtx, ibVarTy] at hx)
    hty (hev tys vs)
  simp only [eval, Result.Ok.injEq] at hv'
  subst hv'
  exact ⟨hf, hcd⟩

omit [FunTyping] [ByResults] in
theorem capture_nil (ps : List Param) (b : Expr) : capture (.Env [] []) (.Lambda ps b) = .Env [] [] := by
  simp only [capture, trim_vars, sort_bindings]

/-- **The lambdas that a link of `lamsClosed` names by one constant have one code** over values of one
class of the variables that they capture: a lambda of the constant `c` of `Link.lc` or `Link.lf`, or one of its other
names of `Link.lr`, is a lambda of the input that the query may name by codes, which type checks in the
context of the captured variables, and its closures in an environment `vs1` of these, where no type is
bound or it names no type parameter, are function values of the type of the dispatcher of the constant,
of the code of the closure of the lambda of the constant in an environment `vs2` of values of one class
with those of `vs1`. -/
theorem lamRen_code [KeepsAdmitted O R.program] [InterpsOk O R] (hO : O.Sound) (hEC : O.ExtCoherent) (hTW : O.TypingWF R.program)
    (hR : ByResults.on → ResultsOk O R.program)
    (h : lamsClosed R r L = true) {c : Id} {ps0 ps : List Param} {b0 b : Expr} {g : Id}
    (hg : (L.lc.lookup c <|> L.lf.lookup c) = some (ps0, b0, g)) (hr : (ps, b) = (ps0, b0) ∨ (c, ps, b) ∈ L.lr)
    {tys : List TypeBinding} (hty : tys = [] ∨ NoTyParams (.Lambda ps b)) {vs1 vs2 : List Binding}
    (hb : ∀ p ∈ L.laCtx R c ((L.la.lookup c).getD []), ∃ a, lookup_var vs1 p.1 = .Ok a)
    (hrel : EnvSame O R.program (L.laCtx R c ((L.la.lookup c).getD [])) vs1 vs2) :
    ∃ Ts U, L.appTy R g = some (.FunctionType Ts U) ∧
      (FunPlain O R (.FunctionType Ts U) (lamClo ps b tys vs1) ∧
        (ByResults.on → PerS O R.program (erase (.FunctionType Ts U)) (lamClo ps b tys vs1)
          (lamClo ps b tys vs1))) ∧
      linkCd O R.program (.FunctionType Ts U) (lamClo ps b tys vs1) =
        linkCd O R.program (.FunctionType Ts U) (lamClo ps0 b0 [] vs2) ∧
      R.codes (.Lambda ps b) = true ∧
      LamWf R (L.laCtx R c ((L.la.lookup c).getD [])) (.Lambda ps b) (.FunctionType Ts U) := by
  obtain ⟨-, -, hlr, hlm⟩ := lamsClosed_spec h
  obtain ⟨⟨-, -, -, Ts, U, hT, hwf0, -⟩, hld, -, hcodes0, -⟩ := lamsClosed_lam h hg
  rw [hld] at hwf0
  simp only [Option.getD_none, Inox.Lowered.letsE, List.foldr_nil] at hwf0
  have clo : ∀ ps b tys vs, eval O R.program true 0 (.Env tys vs) (.Lambda ps b) =
      .Ok (lamClo ps b tys vs) := fun _ _ _ _ => by simp only [eval]
  rcases hr with he | hmr
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨hf, m, v', hv', hcd⟩ := lamWf_val hO hTW hR hwf0 hb hrel hty (clo ps b tys vs1)
    simp only [eval, Result.Ok.injEq] at hv'
    subst hv'
    exact ⟨Ts, U, hT, hf, hcd, hcodes0, hwf0⟩
  · obtain ⟨hrc, hcodes, -⟩ := hlr _ hmr
    have hl : (L.lm.lookup c <|> (L.lc.lookup c <|> L.lf.lookup c)) = some (ps0, b0, g) := by
      simp only [hlm, List.lookup_nil]; exact hg
    obtain ⟨-, Ts1, U1, hT1, ha, hwf⟩ := lrCheck_spec hrc hl
    obtain ⟨rfl, rfl⟩ : Ts = Ts1 ∧ U = U1 := by
      have := hT.symm.trans hT1
      simpa using this
    have hf := (lamWf_val hO hTW hR hwf hb hrel hty (clo ps b tys vs1)).1
    have hf1 := (lamWf_val hO hTW hR hwf hb hrel (.inl rfl) (clo ps b [] vs1)).1
    obtain ⟨hf0, m, v', hv', hcd⟩ := lamWf_val hO hTW hR hwf0 hb hrel (.inl rfl) (clo ps0 b0 [] vs1)
    simp only [eval, Result.Ok.injEq] at hv'
    subst hv'
    refine ⟨Ts, U, hT, hf, Eq.trans (chainCodeT_eq (.trans
      (.step ⟨CVal.selfT ⟨hf.1.2, hf.2⟩, CVal.selfT ⟨hf1.1.2, hf1.2⟩, .inr (by
        rcases hty with rfl | hty
        · exact Inox.Equivalent.eqv_refl _
        · exact ev_lam_tys hty tys [] _)⟩)
      (lamAlike_csame hO hEC hTW (fun e => stepGt_ext (instsOf_ok hO hTW) e) (fun on => (hR on).told) ha (envSame_vals hb hrel)
        (CVal.selfT ⟨hf1.1.2, hf1.2⟩) (CVal.selfT ⟨hf0.1.2, hf0.2⟩)))) hcd, hcodes, hwf⟩

end

end Inox.Joined
