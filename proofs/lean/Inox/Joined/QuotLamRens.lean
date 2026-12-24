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
the names of the variables that they bind (`lrCheck`). All of them capture nothing, and the closures of
each, in any environment, have the code of the closure of the lambda of the constant in the empty
environment, at the type of its dispatcher (`lamRen_code`).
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
theorem lamWf_code (off : ¬ByResults.on) (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hit : R.InterpsTyped O) {c : Id}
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
  obtain ⟨hf, m, v', hv', hcd⟩ := lamWf_val (vs2 := []) hO hTW hit (fun on => absurd on off) hwf
    (fun p hp => by simp [Link.laCtx] at hp) (fun x T hx => by simp [Link.laCtx, ibVarTy] at hx)
    hty (hev tys vs)
  simp only [eval, Result.Ok.injEq] at hv'
  subst hv'
  exact ⟨hf, hcd⟩

omit [FunTyping] [ByResults] in
theorem capture_nil (ps : List Param) (b : Expr) : capture (.Env [] []) (.Lambda ps b) = .Env [] [] := by
  simp only [capture, trim_vars, sort_bindings]

/-- **The lambdas that a link of `lamsClosed` names by one constant have one code**: a lambda of the
constant `c` of `Link.lc`, or one of its other names of `Link.lr`, is a lambda of the input that the
query may name by codes and that captures nothing, and its closures are function values of the type of
the dispatcher of the constant, where no type is bound or it names no type parameter, of the code of the closure of the lambda of the constant in the empty
environment. -/
theorem lamRen_code (off : ¬ByResults.on) (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hit : R.InterpsTyped O)
    (h : lamsClosed R r L = true) {c : Id} {ps0 ps : List Param} {b0 b : Expr} {g : Id}
    (hg : L.lc.lookup c = some (ps0, b0, g)) (hr : (ps, b) = (ps0, b0) ∨ (c, ps, b) ∈ L.lr)
    {tys : List TypeBinding} (hty : tys = [] ∨ NoTyParams (.Lambda ps b)) (vs : List Binding) :
    ∃ Ts U, L.appTy R g = some (.FunctionType Ts U) ∧
      (FunPlain O R (.FunctionType Ts U) (lamClo ps b tys vs) ∧
        (ByResults.on → PerS O R.program (erase (.FunctionType Ts U)) (lamClo ps b tys vs)
          (lamClo ps b tys vs))) ∧
      linkCd O R.program (.FunctionType Ts U) (lamClo ps b tys vs) =
        linkCd O R.program (.FunctionType Ts U) (lamClo ps0 b0 [] []) ∧
      (∀ y, occurs_free y (.Lambda ps b) = false) ∧ R.codes (.Lambda ps b) = true ∧
      LamWf R (L.laCtx R c []) (.Lambda ps b) (.FunctionType Ts U) := by
  obtain ⟨hlc, hlr, hlm, hlf⟩ := lamsClosed_spec h
  have hm := Inox.Lowered.mem_of_lookup hg
  obtain ⟨hc, hla, -, hcodes0, -⟩ := hlc _ hm
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, Ts, U, hT, -, -, hwf0⟩ := lcCheck_spec hc
  rw [hla] at hwf0
  rcases hr with he | hmr
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨hf, hcd⟩ := lamWf_code off hO hTW hit hwf0 hty vs
    exact ⟨Ts, U, hT, hf, hcd, lamWf_closed hwf0, hcodes0, hwf0⟩
  · obtain ⟨hrc, hcodes, -⟩ := hlr _ hmr
    have hl : (L.lm.lookup c <|> (L.lc.lookup c <|> L.lf.lookup c)) = some (ps0, b0, g) := by
      simp [hlm, hlf, hg]
    obtain ⟨-, ha, Ts1, U1, hT1, hwf⟩ := lrCheck_spec hrc hl
    obtain ⟨rfl, rfl⟩ : Ts = Ts1 ∧ U = U1 := by
      have := hT.symm.trans hT1
      simpa using this
    rw [hla] at hwf
    obtain ⟨hf, hcd⟩ := lamWf_code off hO hTW hit hwf hty vs
    obtain ⟨hf1, -⟩ := lamWf_code off hO hTW hit hwf (.inl rfl) []
    obtain ⟨hf0, -⟩ := lamWf_code off hO hTW hit hwf0 (.inl rfl) []
    refine ⟨Ts, U, hT, hf, hcd.trans ?_, lamWf_closed hwf, hcodes, hwf⟩
    have hev : Inox.Equivalent.EV (lamClo ps b [] []) (lamClo ps0 b0 [] []) := by
      simp only [lamClo, capture_nil]
      exact Inox.Alpha.lamAlpha_ev ha fun _ _ _ => rfl
    simp only [linkCd]
    exact chainCodeT_eq (.step ⟨CVal.selfT ⟨hf1.1.2, hf1.2⟩, CVal.selfT ⟨hf0.1.2, hf0.2⟩, .inr hev⟩)

end

end Inox.Joined
