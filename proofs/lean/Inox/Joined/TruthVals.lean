/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Foralls

/-!
# The values of the variables for the truth of quantifiers

The query gives a Boolean variable that stands for the truth of a quantifier of the input
(`Link.truth`) whether the quantifier doesn't fail (`truthVal`).
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Bridge Inox.Lowered

/-- What `Link.truth` says. -/
theorem truth_spec {R : InputRead} {r : TermSteps} {L : Link} {y : Id} {e : Expr}
    (h : L.truth R r y = some e) :
    L.pre y = none ∧ (L.wkeys R).lookup y = none ∧
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y = some .BooleanType ∧
      ∀ q ∈ queryOf r.tuples (appIds r) r.query, ∀ z,
        (q = .Variable z ∨ q = .Not (.Variable z)) → z ≠ y := by
  unfold Link.truth at h
  obtain ⟨-, h⟩ := Option.filter_eq_some_iff.mp h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, ?_, fun q hq z hz => ?_⟩
  · revert h3
    cases (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y with
    | none => simp
    | some T => cases T <;> simp
  · have := h4 q hq
    rcases hz with rfl | rfl <;> simpa using this

/-- The variables that the query asserts, or asserts the negation of, stand for the truth of no
quantifier. -/
theorem truth_lit {R : InputRead} {r : TermSteps} {L : Link} {y : Id}
    (hy : .Variable y ∈ queryOf r.tuples (appIds r) r.query ∨
      .Not (.Variable y) ∈ queryOf r.tuples (appIds r) r.query) : L.truth R r y = none := by
  rcases h : L.truth R r y with _ | e
  · rfl
  · obtain ⟨-, -, -, h4⟩ := truth_spec h
    rcases hy with hy | hy
    · exact absurd rfl (h4 _ hy y (.inl rfl))
    · exact absurd rfl (h4 _ hy y (.inr rfl))

open Classical in
/-- The value that the query gives a variable `y` for the truth of a quantifier of the input, in
the environment `env` of a solution: whether the quantifier doesn't fail. -/
noncomputable def truthVal (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link) (env : Env)
    (y : Id) : Option Bool :=
  (L.truth R r y).map fun e => decide (¬ ∃ n, ftruth noGraph O R.program n env e = .Ok false)

/-- An implication whose premise is false is true. -/
theorem feval_implies_false {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {g b : Expr} (hg : feval G O P fuel env g = .Ok (.BoolV false)) :
    feval G O P fuel env (.Implies g b) = .Ok (.BoolV true) := by
  rw [fevalA]
  simp only [feval_boolA, hg]
  simp

/-- The variable for the truth of a quantifier that holds is true. -/
theorem truthVal_true {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L : Link}
    {env : Env} {y : Id} {e : Expr} (h : L.truth R r y = some e)
    (he : ∃ n, ftruth noGraph O R.program n env e = .Ok true) :
    truthVal O R r L env y = some true := by
  obtain ⟨n, hn⟩ := he
  simp only [truthVal, h, Option.map_some, Option.some.injEq, decide_eq_true_eq]
  rintro ⟨m, hm⟩
  cases Inox.FMono.ftruth_detA hO hn hm

/-- The variable for the truth of a quantifier that fails is false. -/
theorem truthVal_false {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}
    {env : Env} {y : Id} {e : Expr} (h : L.truth R r y = some e)
    (he : ∃ n, ftruth noGraph O R.program n env e = .Ok false) :
    truthVal O R r L env y = some false := by
  simp only [truthVal, h, Option.map_some, Option.some.injEq, decide_eq_false_iff_not, not_not]
  exact he

end Inox.Joined
