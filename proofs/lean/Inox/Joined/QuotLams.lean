/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.QuotLamRens
public import Inox.Lowered.QuotientLams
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
# The lambdas that a link names by codes, next to quotients

A link of an input with quotients may name lambdas by the codes of their closures (`Link.lc`), where
these capture no variables (`lamsClosed`), and by other names of `Link.lr`, lambdas of the input that are
these up to the names of the variables that they bind. The closures that such lambdas give in different
environments have one code (`lamAt_closed`, `lamRen_code`), so the graph
`lamsBy` that answers the constants of the lambdas with the lowering that their closures share gives
what the lowering asks of the graph of the query (`lamOk_link`), on any source graph `Gs` and with any
codes `C` of the classes of `codesT`. The closures are of the kinds of their dispatchers where the
function values `Cd` of these have them (`hfl`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered

section
variable [FunTyping] [ByResults] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}

omit [FunTyping] in
/-- The lambda that the signature of such a link names by the constant `c` is one of `Link.lc`, at the
kind of the codes of its dispatcher. -/
theorem lams_closed (h : lamsClosed R r L = true) {c : Id} {ps : List Param} {b : Expr} {k : LK}
    (hl : (L.sig R).lams c = some (ps, b, k)) :
    ∃ g, L.lc.lookup c = some (ps, b, g) ∧ k = .code g := by
  obtain ⟨-, -, hlm, hlf⟩ := lamsClosed_spec h
  simp only [Link.sig, hlm, hlf, List.lookup_nil, Option.map_none, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.none_or, Option.or_none] at hl
  obtain ⟨⟨ps', b', g⟩, h1, h2⟩ := Option.map_eq_some_iff.mp hl
  simp only [Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl, rfl⟩ := h2
  exact ⟨g, h1, rfl⟩

/-- **The closures of the lambdas that a link names by the constant `c` have one code**, next to quotients:
each is a closure of a lambda without free variables that the query may name by codes, one of `Link.lc` or
of its other names (`Link.lr`), or a lambda that is one of these where the type parameters in scope have
their types. It is a function value of the type of the dispatcher, of the code of the closure of the lambda
of `Link.lc` in the empty environment. -/
theorem lamAt_closed (off : ¬ByResults.on) (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hit : R.InterpsTyped O)
    (h : lamsClosed R r L = true) (hQ : L.quots.isNone = false) {CT : DCodes} {C : Codes} {Cd : Vals}
    {Gs : Graph} {c : Id} {ws : List Value} {v : Value}
    (hv : LamAt CT (L.sig R) C Cd Gs O R.program c ws v) :
    ∃ ps0 b0 g ps b tys vs Ts U, L.lc.lookup c = some (ps0, b0, g) ∧ ws = [] ∧ v = lamClo ps b tys vs ∧
      R.codes (.Lambda ps b) = true ∧ (∀ y, occurs_free y (.Lambda ps b) = false) ∧
      L.appTy R g = some (.FunctionType Ts U) ∧
      (FunPlain O R (.FunctionType Ts U) (lamClo ps b tys vs) ∧
        (ByResults.on → PerS O R.program (erase (.FunctionType Ts U)) (lamClo ps b tys vs)
          (lamClo ps b tys vs))) ∧
      linkCd O R.program (.FunctionType Ts U) (lamClo ps b tys vs) =
        linkCd O R.program (.FunctionType Ts U) (lamClo ps0 b0 [] []) := by
  obtain ⟨e, k, env, n, hn, hws, he⟩ := hv
  have hws0 : ws = [] := by
    have hla : (L.sig R).lamArgs c = [] := by
      obtain ⟨g, hg⟩ : ∃ q, L.lc.lookup c = some q := by
        rcases hn with ⟨_, ⟨_, _, hl, -⟩, -⟩ | ⟨-, _, _, hl, -⟩ <;>
          exact (lams_closed h hl).elim fun g hg => ⟨_, hg.1⟩
      exact ((lamsClosed_spec h).1 _ (Inox.Lowered.mem_of_lookup hg)).2.1
    rw [hla] at hws
    cases hws; rfl
  rcases hn with ⟨Θ, ⟨ps0, b0, hl, ⟨ps, b⟩, hren, hq⟩, hTy⟩ | ⟨hty, ps0, b0, hl, rfl⟩
  swap
  · obtain ⟨g, hg, rfl⟩ := lams_closed h hl
    obtain ⟨hc, -, -, -⟩ := (lamsClosed_spec h).1 _ (Inox.Lowered.mem_of_lookup hg)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hld, -⟩ := lcCheck_spec hc
    have hds : (L.sig R).lamDefs c = [] := by simp only [Link.sig, hld, Option.getD_none]
    obtain ⟨tys, vs⟩ := env
    simp only [env_types] at hty
    subst hty
    rw [hds] at he
    simp only [letsE, List.foldr_nil, fevalA, Result.Ok.injEq] at he
    obtain ⟨Ts, U, hT, hf, hcd, hcl, hco, -⟩ :=
      lamRen_code off hO hTW hit h hg (.inl rfl) (tys := []) (.inl rfl) vs
    exact ⟨ps0, b0, g, ps0, b0, [], vs, Ts, U, hg, hws0, he.symm, hco, hcl, hT, hf, hcd⟩
  obtain ⟨hlc, -, -, -⟩ := lamsClosed_spec h
  obtain ⟨g, hg, rfl⟩ := lams_closed h hl
  have hm := Inox.Lowered.mem_of_lookup hg
  obtain ⟨hc, -⟩ := hlc _ hm
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hld, -⟩ := lcCheck_spec hc
  have hr : (ps, b) = (ps0, b0) ∨ (c, ps, b) ∈ L.lr := by
    rcases hren with he | he
    · exact .inl he
    · right
      simp only [LSig.at, Link.sig] at he
      obtain ⟨⟨c', q⟩, hqf, hqe⟩ := List.mem_map.mp he
      obtain ⟨hq', hqc⟩ := List.mem_filter.mp hqf
      obtain rfl : c' = c := by simpa using hqc
      obtain rfl : q = (ps, b) := hqe
      exact hq'
  have hds : ((L.sig R).at Θ).lamDefs c = [] := by simp only [LSig.at, Link.sig, hld, Option.getD_none]
  rw [hds] at hq
  simp only [letsE, List.foldr_nil] at hq
  obtain ⟨tys, vs⟩ := env
  rcases hq with ⟨hn, rfl⟩ | ⟨hi, hee, hX, hq⟩
  · simp only [fevalA, Result.Ok.injEq] at he
    obtain ⟨Ts, U, hT, hf, hcd, hcl, hco, -⟩ := lamRen_code off hO hTW hit h hg hr (tys := tys) (.inr hn) vs
    exact ⟨ps0, b0, g, ps, b, tys, vs, Ts, U, hg, hws0, he.symm, hco, hcl, hT, hf, hcd⟩
  · change Inox.TypeSubst.esubst (Inox.TypeSubst.instS Θ) e = .Lambda ps b at hq
    obtain ⟨ps', b', rfl⟩ : ∃ ps' b', e = .Lambda ps' b' := by
      cases e <;> first | exact ⟨_, _, rfl⟩ | simp [Inox.TypeSubst.esubst] at hq
    obtain ⟨Ts, U, hT, -, hcd, hcl, -, hwf⟩ := lamRen_code off hO hTW hit h hg hr (tys := []) (.inl rfl) []
    obtain rfl : lamClo ps' b' tys vs = v := by simpa only [fevalA, Result.Ok.injEq] using he
    have hvE : eval O R.program true 0 (.Env tys vs) (.Lambda ps' b') = .Ok (lamClo ps' b' tys vs) := by
      simp only [eval]
    obtain ⟨hf, m, v', hv', hc⟩ := lamWf_val_inst (Θ := Θ) (vs2 := []) hO hTW hit (fun on => absurd on off) hee hX
      (hq.symm ▸ hwf) (fun p hp => by simp [Link.laCtx] at hp)
      (fun x T hx => by simp [Link.laCtx, ibVarTy] at hx) hTy hvE
    rw [hq] at hv'
    obtain rfl : lamClo ps b [] [] = v' := by simpa only [eval, Result.Ok.injEq] using hv'
    refine ⟨ps0, b0, g, ps', b', tys, vs, Ts, U, hg, hws0, rfl, ?_, fun y => ?_, hT, hf, hc.trans hcd⟩
    · simpa only [LSig.at, Link.sig, hQ, Bool.false_or] using hi
    · rw [← Inox.TypeSubst.occ_inst (σ := Inox.TypeSubst.instS Θ) hee, hq]; exact hcl y

omit [FunTyping] [ByResults] in
/-- No binding is kept of the variables that don't occur free in `e`. -/
theorem trim_vars_closed {e : Expr} (h : ∀ y, occurs_free y e = false) :
    ∀ (seen : List Id) (vs : List Binding), trim_vars e seen vs = []
  | _, [] => by simp only [trim_vars]
  | seen, .Binding y _ :: rest => by
    simp only [trim_vars, h, Bool.false_eq_true, false_and, dite_false]
    exact trim_vars_closed h _ rest

omit [FunTyping] in
/-- A lambda that such a link names by a code has no free variables. -/
theorem lc_closed (h : lamsClosed R r L = true) {c : Id} {ps : List Param} {b : Expr} {g : Id}
    (hg : L.lc.lookup c = some (ps, b, g)) : ∀ y, occurs_free y (.Lambda ps b) = false := by
  obtain ⟨hlc, -, -, -⟩ := lamsClosed_spec h
  obtain ⟨hc, hla, -⟩ := hlc _ (Inox.Lowered.mem_of_lookup hg)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, Ts, U, -, -, -, hwf⟩ := lcCheck_spec hc
  rw [hla] at hwf
  have hfree : ∀ y, occurs_free y (.Lambda ps b) = false := fun y => by
    cases hy : occurs_free y (.Lambda ps b) with
    | false => rfl
    | true =>
      have := free_lam_closedIn hwf.1 (z := y) (by
        simp only [occurs_free, occurs_free_params, param_ids, mem_id, Bool.not_false, Bool.true_and,
          Bool.false_or]
        exact hy)
      simp [Link.laCtx] at this
  exact hfree

omit [FunTyping] in
/-- **The closures of a lambda that such a link names by a code capture nothing.** -/
theorem capture_lc (h : lamsClosed R r L = true) {c : Id} {ps : List Param} {b : Expr} {g : Id}
    (hg : L.lc.lookup c = some (ps, b, g)) (tys : List TypeBinding) (vs : List Binding) :
    capture (.Env tys vs) (.Lambda ps b) = .Env tys [] := by
  simp only [capture, trim_vars_closed (lc_closed h hg), sort_bindings]

omit [FunTyping] [ByResults] in
theorem codesAt_of_code {CT : DCodes} {C C' : Codes} (hC : C.code = C'.code) (g : Id) (j : Int) :
    codesAt CT g C j = codesAt CT g C' j := by
  simp only [codesAt, hC]

/-- **The closures of a lambda that the link names by a code have one lowering**, the code of its closure
in the empty environment. -/
theorem lamOne_link (off : ¬ByResults.on) (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hit : R.InterpsTyped O) (h : lamsClosed R r L = true)
    (hQ : L.quots.isNone = false) {C : Codes} {Cd : Vals} {Gs : Graph}
    (hC : C.code = (codesT O R.program (linkCd O R.program)).code)
    {c : Id} {ps : List Param} {b : Expr} {g : Id} (hg : L.lc.lookup c = some (ps, b, g)) (ws : List Value) :
    ∀ u, LamAt (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd Gs O R.program c ws u →
      VK (L.sig R).cmap C (.code g) u (.IntV (linkCd O R.program (L.dTy R g)
        (.ClosureV ps b (capture (.Env [] []) (.Lambda ps b))))) (linkCT O (linkCd O R.program) R L) := by
  intro u hu
  obtain ⟨ps0, b0, g', ps', b', tys, vs, Ts, U, hg', -, rfl, -, -, hT, -, hcd⟩ :=
    lamAt_closed off hO hTW hit h hQ hu
  obtain ⟨rfl, rfl, rfl⟩ : ps0 = ps ∧ b0 = b ∧ g' = g := by
    have := hg'.symm.trans hg
    simpa using this
  have hdT : L.dTy R g' = .FunctionType Ts U := by simp only [Link.dTy, hT, Option.getD_some]
  obtain ⟨B, hB, hb⟩ := codesAt_cd (O := O) (cd := linkCd O R.program) (R := R) (L := L) (h := g')
    (T := L.dTy R g') linkCT_takes rfl (lamClo ps' b' tys vs)
  have hB' : codesAt (linkCT O (linkCd O R.program) R L) g' (codesT O R.program (linkCd O R.program))
      (linkCd O R.program (L.dTy R g') (.ClosureV ps0 b0 (capture (.Env [] []) (.Lambda ps0 b0)))) =
        some B := by
    rw [hdT, ← hcd, ← hdT]; exact hB
  exact vk_code_of ((codesAt_of_code hC _ _).trans hB') hb

omit [FunTyping] in
/-- The code that the link gives a function value at a dispatcher is its code at the type of the
dispatcher, where the link has no default codes. -/
theorem vk_code_link {K : CMap} {C : Codes} {g : Id} {v : Value} {j : Int} (hjf : L.jf = [])
    (hv : VK K C (.code g) v (.IntV j) (linkCT O (linkCd O R.program) R L)) :
    j = linkCd O R.program (L.dTy R g) v := by
  obtain ⟨ps, b, env, j', B, rfl, hj, hc, hb⟩ := vk_code_clo hv
  cases hj
  simp only [codesAt] at hc
  obtain ⟨B0, -, rfl⟩ := Option.map_eq_some_iff.mp hc
  have h2 := hb.2
  simp only [linkCT, decide_eq_true_eq] at h2
  rcases h2 with ⟨T, hT, hj⟩ | ⟨hq, -⟩
  · subst hj
    simp only [linkCd, hT]
  · simp [Link.jfTy, hjf] at hq

omit [FunTyping] in
/-- The signature names each lambda of `Link.lc` of such a link by its constant. -/
theorem lams_lc (h : lamsClosed R r L = true) {c : Id} {ps : List Param} {b : Expr} {g : Id}
    (hg : L.lc.lookup c = some (ps, b, g)) : (L.sig R).lams c = some (ps, b, .code g) := by
  obtain ⟨-, -, hlm, hlf⟩ := lamsClosed_spec h
  simp [Link.sig, hlm, hlf, hg]

/-- **The graph `lamsBy` answers the constant of a lambda of such a link with the code of its closure in
the empty environment.** -/
theorem lamBy_link (off : ¬ByResults.on) (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hit : R.InterpsTyped O) (h : lamsClosed R r L = true)
    (hQ : L.quots.isNone = false) (hjf : L.jf = []) {C : Codes} {Cd : Vals} {Gs : Graph}
    (hC : C.code = (codesT O R.program (linkCd O R.program)).code)
    {c : Id} {ps : List Param} {b : Expr} {g : Id} (hg : L.lc.lookup c = some (ps, b, g)) :
    lamBy (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd Gs O R.program c (.code g) [] =
      .Ok (.IntV (linkCd O R.program (L.dTy R g) (.ClosureV ps b (capture (.Env [] []) (.Lambda ps b))))) := by
  obtain ⟨hlc, -, -, -⟩ := lamsClosed_spec h
  obtain ⟨hc, hla, -⟩ := hlc _ (Inox.Lowered.mem_of_lookup hg)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hld, -⟩ := lcCheck_spec hc
  have hat : LamAt (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd Gs O R.program c []
      (.ClosureV ps b (capture (.Env [] []) (.Lambda ps b))) := by
    refine ⟨_, .code g, .Env [] [], 1, .inr ⟨rfl, ps, b, lams_lc h hg, rfl⟩, ?_, ?_⟩
    · have : (L.sig R).lamArgs c = [] := by simpa only [Link.sig] using hla
      rw [this]; exact .nil
    · have hds : (L.sig R).lamDefs c = [] := by simp only [Link.sig, hld, Option.getD_none]
      rw [hds]
      simp only [letsE, List.foldr_nil, fevalA]
  have hex : ∃ v', ∀ u, LamAt (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd Gs O R.program c [] u →
      VK (L.sig R).cmap C (.code g) u v' (linkCT O (linkCd O R.program) R L) :=
    ⟨_, lamOne_link off hO hTW hit h hQ hC hg []⟩
  simp only [lamBy, eq_true hex, dite_true]
  have hv := hex.choose_spec _ hat
  obtain ⟨-, -, -, j, -, -, hj, -⟩ := vk_code_clo hv
  rw [hj] at hv ⊢
  rw [vk_code_link hjf hv]

/-- **The closures of the lambdas that the link names by codes agree**: each is of the kind of its
dispatcher where `Cd` has the function values of the type of the dispatcher (`hfl`), and all have the code
of the closure in the empty environment, with any codes `C` of the classes of `codesT`. -/
theorem lamsAgree_link (off : ¬ByResults.on) (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hit : R.InterpsTyped O) (h : lamsClosed R r L = true)
    (hQ : L.quots.isNone = false) {C : Codes} {Cd : Vals} {Gs : Graph}
    (hC : C.code = (codesT O R.program (linkCd O R.program)).code)
    (hfl : ∀ c ps0 b0 g, L.lc.lookup c = some (ps0, b0, g) → ∀ ps b, R.codes (.Lambda ps b) = true →
      (∀ y, occurs_free y (.Lambda ps b) = false) → ∀ tys vs,
      CodeTy O R L g (lamClo ps b tys vs) → Cd.code g (lamClo ps b tys vs)) :
    LamsAgree (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd Gs O R.program where
  has c ps b k hl ws v hv := by
    obtain ⟨g, hg, rfl⟩ := lams_closed h hl
    obtain ⟨ps0, b0, g', ps', b', tys, vs, Ts, U, hg', -, rfl, hco, hcl, hT, hf, -⟩ :=
      lamAt_closed off hO hTW hit h hQ hv
    obtain ⟨rfl, rfl, rfl⟩ : ps0 = ps ∧ b0 = b ∧ g' = g := by
      have := hg'.symm.trans hg
      simpa using this
    exact .code (hfl c ps0 b0 g' hg ps' b' hco hcl tys vs (codeTy_lam hO hTW hT hf
      (List.mem_append_right _ (List.mem_append_left _ (Inox.Lowered.mem_of_lookup hg)))))
  one c ps b k hl ws v _ := by
    obtain ⟨g, hg, rfl⟩ := lams_closed h hl
    exact ⟨_, lamOne_link off hO hTW hit h hQ hC hg ws⟩

/-- **The graph that answers the constants of the lambdas by their closures' lowerings gives what the
lowering asks** of the graph of the query, for a link that names lambdas by codes only. -/
theorem lamOk_link (off : ¬ByResults.on) (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hit : R.InterpsTyped O) (h : lamsClosed R r L = true)
    (hQ : L.quots.isNone = false) {C : Codes} {Cd : Vals} {Gs G : Graph}
    (hC : C.code = (codesT O R.program (linkCd O R.program)).code)
    (hfl : ∀ c ps0 b0 g, L.lc.lookup c = some (ps0, b0, g) → ∀ ps b, R.codes (.Lambda ps b) = true →
      (∀ y, occurs_free y (.Lambda ps b) = false) → ∀ tys vs,
      CodeTy O R L g (lamClo ps b tys vs) → Cd.code g (lamClo ps b tys vs))
    (hG : ∀ c ps b k, (L.sig R).lams c = some (ps, b, k) →
      G c = some (lamBy (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd Gs O R.program c k)) :
    LamOk (linkCT O (linkCd O R.program) R L) (L.sig R) C Cd Gs G O R.program :=
  lamOk_lamsBy (lamsAgree_link off hO hTW hit h hQ hC hfl) hG

end

end Inox.Joined
