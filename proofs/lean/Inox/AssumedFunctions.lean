/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Truth
import all Inox.Semantics
import all Inox.Mono
import all Inox.Equivalent

@[expose] public section


/-!
# A lambda that assumes a proposition about a function it takes isn't congruent in general

`type-of` types the assumption of a proposition in the body of a lambda only where the free
variables of the proposition have types whose related values are the same (`eq-vars`). Under
`PartialFunctions` it can't leave this out, not even where the proposition quantifies over integers
and only applies the function: the closure `f => assume(forall x: Int. f(x)) 0` isn't congruent
(`taker_not_congruent`), so it is of no function type (`taker_not_typed`). Two things that
`congruent` doesn't see of the function that it takes matter to the assumption.

- Whether the function gets stuck or diverges. The closures `x => assume(false) true` and
  `x => loop()`, where `loop() = loop()`, are the same function, as neither has a value on any input.
  The quantifier holds of the first, as its instances get stuck, and does neither of the second, as
  they diverge. This needs no assumption but that of the closure itself, so a program where the reads
  of assumptions are well-founded can have it.
- Whether what the function gives is determined. With `p() = assume(p()) true`, nothing determines
  whether the assumption of `p()` holds (`asked_undetermined`), and `x => assume(p()) true` is a value
  of `Int => Bool` whatever the answer (`det_reader`). Where the answer is that it holds, this is the
  same function as `x => true`, but the assumption that it always holds isn't determined, and may be
  answered otherwise (`undetermined_differ`).

Under `TotalFunctions`, a value of a function type has a value on every input of its parameter types,
and the same one with all the answers that agree with determination (`total_value`), so neither
happens: the assumption of `forall x: T. f(x)` is determined (`every_det`), and is the same for
functions that are the same (`every_same`), for each type `T` whose values are determined.
-/

namespace Inox.AssumedFunctions
open Inox.Semantics Inox.QEquiv Inox.Classes

/-- The program of `p() = assume(p()) true` and `loop() = loop()`. -/
abbrev prog : Program := .Program
  [.FunDef "p" [] [] [] .BooleanType
      (.PropAssume (.FunctionInvocation "p" [] []) (.BooleanLiteral true)),
    .FunDef "loop" [] [] [] .BooleanType (.FunctionInvocation "loop" [] [])]
  [] [] [] .NoFunctionEquality .PartialFunctions

/-- The call `p()`. -/
abbrev callP : Expr := .FunctionInvocation "p" [] []

/-- The environment without bindings. -/
abbrev nil : Env := .Env [] []

/-- The type `Int => Bool`. -/
abbrev Pred : Ty := .FunctionType [.IntegerType] .BooleanType

/-- `x => assume(p()) true` -/
def reader : Value :=
  .ClosureV [.Param "x" .IntegerType] (.PropAssume callP (.BooleanLiteral true)) nil

/-- `x => true` -/
def const : Value := .ClosureV [.Param "x" .IntegerType] (.BooleanLiteral true) nil

/-- `x => assume(false) true`, of Booleans: it gets stuck. -/
def failing : Value :=
  .ClosureV [.Param "x" .IntegerType] (.Assume (.BooleanLiteral false) (.BooleanLiteral true)) nil

/-- `x => loop()` -/
def looping : Value :=
  .ClosureV [.Param "x" .IntegerType] (.FunctionInvocation "loop" [] []) nil

/-- `forall x: Int. f(x)` -/
def always : Expr := .Forall [.Param "x" .IntegerType] (.Application (.Variable "f") [.Variable "x"])

/-- `f => assume(forall x: Int. f(x)) 0` -/
def taker : Value := .ClosureV [.Param "f" Pred] (.PropAssume always (.IntegerLiteral 0)) nil

/-- The environment that binds `f` to `v`. -/
abbrev bound (v : Value) : Env := .Env [] [.Binding "f" v]

/-- The question whether the assumption of `p()` holds. -/
abbrev asked : Question := .assumption_holds prog nil callP

variable {O : Oracle} {qa : Question → Bool}

/-! ## Evaluation -/

theorem capture_callP (e : Env) : capture e callP = .Env (env_types e) [] := by
  obtain ⟨tys, vars⟩ := e
  have : ∀ seen, trim_vars callP seen vars = [] := by
    induction vars with
    | nil => intro; rfl
    | cons b rest ih =>
      obtain ⟨y, v⟩ := b
      intro seen
      simp [trim_vars, occurs_free, occurs_free_types, occurs_free_exprs, ih]
  simp [capture, this, sort_bindings, env_types]

theorem capture_always (v : Value) : capture (bound v) always = bound v := by
  simp [capture, always, trim_vars, occurs_free, occurs_free_params, occurs_free_exprs,
    occurs_free_type, mem_id, sort_bindings, insert_binding, param_ids]

theorem eval_assume {n : Int} {vars : List Binding} :
    eval_with O qa prog true n (.Env [] vars) (.PropAssume callP (.BooleanLiteral true)) =
      if qa asked = true then .Ok (.BoolV true)
      else if qa (.assumption_fails prog nil callP) = true then .Stuck else .OutOfFuel := by
  rw [eval_with]
  simp only [capture_callP, env_types, dite_eq_ite, ite_true]
  simp [eval_with]

theorem eval_callP {n : Int} {vars : List Binding} (hn : 0 < n) :
    eval_with O qa prog true n (.Env [] vars) callP =
      if qa asked = true then .Ok (.BoolV true)
      else if qa (.assumption_fails prog nil callP) = true then .Stuck else .OutOfFuel := by
  rw [eval_with, eval_list_with]
  simp only []
  rw [call_with]
  simp only [show ¬ n ≤ 0 by omega, dite_false, prog, lookup_fun, bind_all, bind_types, dite_true]
  exact eval_assume

theorem apply_reader {n : Int} {v : Value} (hn : 0 < n) :
    apply_with O qa prog true n reader [v] =
      if qa asked = true then .Ok (.BoolV true)
      else if qa (.assumption_fails prog nil callP) = true then .Stuck else .OutOfFuel := by
  rw [reader, apply_with]
  simp only [show ¬ n ≤ 0 by omega, dite_false, param_ids, bind_all, append_env]
  exact eval_assume

theorem apply_const {n : Int} {v : Value} (hn : 0 < n) :
    apply_with O qa prog true n const [v] = .Ok (.BoolV true) := by
  rw [const, apply_with]
  simp [show ¬ n ≤ 0 by omega, param_ids, bind_all, append_env, eval_with]

theorem apply_failing {n : Int} {v : Value} (hn : 0 < n) :
    apply_with O qa prog true n failing [v] = .Stuck := by
  rw [failing, apply_with]
  simp [show ¬ n ≤ 0 by omega, param_ids, bind_all, append_env, eval_with, eval_bool_with]

theorem call_loop (k : Nat) : ∀ {n : Int}, n.toNat ≤ k →
    call_with O qa prog true n "loop" [] [] [] = .OutOfFuel := by
  induction k with
  | zero => intro n hk; rw [call_with]; simp [show n ≤ 0 by omega]
  | succ k ih =>
    intro n hk
    rw [call_with]
    by_cases hn : n ≤ 0
    · simp [hn]
    · have := ih (n := n - 1) (by omega)
      simp only [hn, dite_false, lookup_fun, bind_all, bind_types, String.reduceEq, dite_true]
      rw [eval_with, eval_list_with]
      exact this

theorem apply_looping {n : Int} {v : Value} :
    apply_with O qa prog true n looping [v] = .OutOfFuel := by
  rw [looping, apply_with]
  by_cases hn : n ≤ 0
  · simp [hn]
  · simp [hn, param_ids, bind_all, append_env, eval_with, eval_list_with, env_types,
      call_loop _ (Nat.le_refl _)]

/-- A closure of one parameter has values on one argument only. -/
theorem apply_one {n : Int} {p : Param} {b : Expr} {e : Env} {vs : List Value} {r : Value}
    (h : apply_with O qa prog true n (.ClosureV [p] b e) vs = .Ok r) : 0 < n ∧ ∃ v, vs = [v] := by
  obtain ⟨tys, vars⟩ := e
  obtain ⟨y, t⟩ := p
  rw [apply_with] at h
  split at h
  · cases h
  · refine ⟨by omega, ?_⟩
    rcases vs with _ | ⟨v, _ | ⟨_, _⟩⟩
    · simp [param_ids, bind_all] at h
    · exact ⟨v, rfl⟩
    · simp [param_ids, bind_all] at h

theorem apply_taker {n : Int} {v : Value} (hn : 0 < n) :
    apply_with O qa prog true n taker [v] =
      if qa (.assumption_holds prog (bound v) always) = true then .Ok (.IntV 0)
      else if qa (.assumption_fails prog (bound v) always) = true then .Stuck else .OutOfFuel := by
  rw [taker, apply_with]
  simp only [show ¬ n ≤ 0 by omega, dite_false, param_ids, bind_all, append_env]
  rw [eval_with]
  simp only [capture_always, dite_eq_ite, ite_true]
  simp [eval_with]

/-! ## What the assumptions ask -/

/-- The assumption of a proposition holds, or fails, as the proposition does in what it captures. -/
theorem rhs_assumption (hT : O.Answered) (hqa : Respecting SQ qa) (pos : Bool) {P : Program}
    {env : Env} {p : Expr} :
    O.rhsWith qa (if pos then .assumption_holds P env p else .assumption_fails P env p) =
      O.rhsWith qa (if pos then .holds P (capture env p) p else .fails P (capture env p) p) := by
  have hc : ∀ (e : Env) (q : Expr) (n : Int),
      eval_with O qa P true n (capture e q) q = eval_with O qa P true n e q :=
    fun e q n => Inox.Local.eval_with_capture (fun _ h => h) e n
  rw [Bool.eq_iff_iff]
  constructor
  · intro h
    have key : ∃ vs env2 q, equiv_chain (.PropV p env) vs (.PropV q env2) = true ∧
        O.rhsWith qa (if pos then .holds P (capture env2 q) q else .fails P (capture env2 q) q)
          = true := by
      cases pos <;>
      · simp only [Bool.false_eq_true, ite_true, ite_false, Oracle.rhsWith, decide_eq_true_eq,
          Bool.and_eq_true] at h ⊢
        obtain ⟨vs, env2, q, n, v, h1, h2, h3⟩ := h
        exact ⟨vs, env2, q, h1, n, v, by rw [hc]; exact h2, h3⟩
    obtain ⟨vs, env2, q, h1, h2⟩ := key
    exact (Inox.Truth.holds_chain hT hqa pos h1).trans h2
  · intro h
    cases pos <;>
    · simp only [Bool.false_eq_true, ite_true, ite_false, Oracle.rhsWith, decide_eq_true_eq,
        Bool.and_eq_true, hc] at h ⊢
      obtain ⟨n, v, h2, h3⟩ := h
      exact ⟨[], env, p, n, v, by simp [equiv_chain, Inox.Equivalent.eqv_refl], h2, h3⟩

/-- The assumption of `p()` holds where it is answered to. -/
theorem rhs_asked (hT : O.Answered) (hqa : Respecting SQ qa) :
    O.rhsWith qa asked = qa asked := by
  refine (rhs_assumption hT hqa true).trans ?_
  simp only [ite_true, capture_callP, env_types, Oracle.rhsWith]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · rintro ⟨n, v, h, -⟩
    by_cases hn : 0 < n
    · rw [eval_callP hn] at h
      by_cases e : qa asked = true
      · exact e
      · rw [ite_eq_right e] at h; split at h <;> cases h
    · rw [eval_with, eval_list_with] at h
      simp only [] at h
      rw [call_with] at h
      simp [show n ≤ 0 by omega] at h
  · intro h
    exact ⟨1, .BoolV true, by rw [eval_callP (by omega), ite_eq_left h], rfl⟩

/-- No answers make the assumption of `p()` fail. -/
theorem rhs_fails (hT : O.Answered) (hqa : Respecting SQ qa) :
    O.rhsWith qa (.assumption_fails prog nil callP) = false := by
  refine (rhs_assumption hT hqa false).trans ?_
  simp only [Bool.false_eq_true, ite_false, capture_callP, env_types, Oracle.rhsWith,
    decide_eq_false_iff_not, decide_eq_true_eq, Bool.and_eq_true]
  rintro ⟨n, v, h, hv⟩
  by_cases hn : 0 < n
  · rw [eval_callP hn] at h
    split at h
    · cases h; simp [value_fails_with] at hv
    · split at h <;> cases h
  · rw [eval_with, eval_list_with] at h
    simp only [] at h
    rw [call_with] at h
    simp [show n ≤ 0 by omega] at h

/-- Nothing determines whether the assumption of `p()` holds. -/
theorem asked_undetermined (hT : O.Answered) (β : Bool) : ¬O.DetC SQ asked β := by
  intro h
  refine Oracle.DetC.induct (S := SQ) (fun q _ => ¬SQ asked q) ?_ h (sq_equivalence.refl _)
  rintro q γ ⟨E, hE, hf, hs⟩ hq
  classical
  let ans (b : Bool) (r : Question) : Bool :=
    if SQ asked r then b else decide (∃ r0, SQ r r0 ∧ E r0 true)
  have hr : ∀ b, Respecting SQ (ans b) := fun b r r' h => by
    have e1 : SQ asked r ↔ SQ asked r' :=
      ⟨fun h' => sq_equivalence.trans h' h, fun h' => sq_equivalence.trans h' (sq_equivalence.symm h)⟩
    have e2 : (∃ r0, SQ r r0 ∧ E r0 true) ↔ ∃ r0, SQ r' r0 ∧ E r0 true :=
      ⟨fun ⟨r0, a, b⟩ => ⟨r0, sq_equivalence.trans (sq_equivalence.symm h) a, b⟩,
        fun ⟨r0, a, b⟩ => ⟨r0, sq_equivalence.trans h a, b⟩⟩
    simp only [ans, e1, e2]
  have he : ∀ b r δ, E r δ → ans b r = δ := fun b r δ h => by
    simp only [ans, ite_eq_right (hE r δ h)]
    cases δ
    · rw [decide_eq_false_iff_not]
      rintro ⟨r0, h1, h2⟩
      cases hf r r0 _ _ h1 h h2
    · exact decide_eq_true ⟨r, sq_equivalence.refl r, h⟩
  have key : ∀ b, b = γ := fun b => by
    have h1 := hs (ans b) (hr b) (he b)
    rw [← hT.rhs_sq _ _ _ hq (hr b), rhs_asked hT (hr b)] at h1
    simpa [ans, sq_equivalence.refl asked] using h1
  exact absurd ((key true).trans (key false).symm) (by simp)

theorem fails_undetermined (hT : O.Answered) :
    ¬O.DetC SQ (.assumption_fails prog nil callP) true := fun h => by
  have := h.rhs hT.consistentC
  rw [rhs_fails hT hT.respecting] at this
  cases this

/-! ## Two answers that agree with determination -/

/-- The answers that are determined, and `false` to the other questions. -/
noncomputable abbrev lowest (O : Oracle) : Question → Bool := O.detCAnswer SQ

theorem lowest_consistent (hT : O.Answered) : O.ConsistentC (lowest O) :=
  ⟨Oracle.detCAnswer_respecting sq_equivalence hT.rhs_sq,
    fun _ _ h => Oracle.detCAnswer_eq sq_equivalence hT.rhs_sq h⟩

theorem lowest_true (hT : O.Answered) {q : Question} (h : ¬O.DetC SQ q true) :
    lowest O q = false := by
  classical
  by_cases hd : ∃ β, O.DetC SQ q β
  · obtain ⟨β, hβ⟩ := hd
    rw [lowest, Oracle.detCAnswer_eq sq_equivalence hT.rhs_sq hβ]
    cases β
    · rfl
    · exact absurd hβ h
  · simp [lowest, Oracle.detCAnswer, hd]

open Classical in
/-- The same answers, but that the assumption of `p()` holds. -/
noncomputable def raised (O : Oracle) (q : Question) : Bool :=
  if SQ asked q then true else lowest O q

theorem raised_consistent (hT : O.Answered) : O.ConsistentC (raised O) := by
  refine ⟨fun r r' h => ?_, fun r γ h => ?_⟩
  · have e1 : SQ asked r ↔ SQ asked r' :=
      ⟨fun h' => sq_equivalence.trans h' h, fun h' => sq_equivalence.trans h' (sq_equivalence.symm h)⟩
    by_cases h' : SQ asked r'
    · simp only [raised, e1.2 h', h', ite_true]
    · simp only [raised, mt e1.1 h', h', ite_false, (lowest_consistent hT).1 r r' h]
  · have : ¬SQ asked r := fun h' =>
      asked_undetermined hT γ (h.inv hT.rhs_sq (sq_equivalence.symm h'))
    rw [raised, ite_eq_right this]
    exact (lowest_consistent hT).2 r γ h

theorem raised_asked : raised O asked = true := by
  simp [raised, sq_equivalence.refl asked]

/-- Whether a question is one of the truth of a proposition. -/
def isTruth : Question → Bool
  | .prop_holds _ _ _ => true
  | _ => false

theorem isTruth_respecting : Respecting SQ isTruth := by
  rintro r r' (rfl | h)
  · rfl
  · induction h with
    | step h => cases h <;> rfl
    | symm _ ih => exact ih.symm
    | trans _ _ h1 h2 => exact h1.trans h2

theorem rhs_always (hT : O.Answered) (hqa : Respecting SQ qa) (v : Value) :
    O.rhsWith qa (.assumption_holds prog (bound v) always) =
      qa (.prop_holds prog (bound v) always) := by
  refine (rhs_assumption hT hqa true).trans ?_
  have : ∀ n, eval_with O qa prog true n (bound v) always = .Ok (.PropV always (bound v)) := by
    intro n
    have := capture_always v
    simp only [always] at this ⊢
    rw [eval_with, this]
  simp only [ite_true, capture_always, Oracle.rhsWith]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨n, w, h⟩
    simp only [this, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    cases h1; exact h2
  · intro h
    exact ⟨0, .PropV always (bound v), by rw [this]; simpa [value_holds_with] using h⟩

theorem always_not_asked (hT : O.Answered) (v : Value) :
    ¬SQ asked (.assumption_holds prog (bound v) always) := fun h => by
  have := hT.rhs_sq _ _ _ h isTruth_respecting
  rw [rhs_asked hT isTruth_respecting, rhs_always hT isTruth_respecting] at this
  cases this

/-! ## The quantifier -/

theorem det_int (env : Env) (z : Int) (hT : O.Answered) :
    O.DetC SQ (.has_type prog env (.IntV z) .IntegerType) true :=
  hT.step fun _ _ => by simp [Oracle.rhsWith, prim_has_type]

/-- That a function always holds isn't determined where its instances diverge with the lowest
answers. -/
theorem always_not_det (hT : O.Answered) (f : Value)
    (ha : ∀ n, apply_with O (lowest O) prog true n f [.IntV 0] = .OutOfFuel) :
    ¬O.DetC SQ (.assumption_holds prog (bound f) always) true := fun h => by
  have hl := lowest_consistent hT
  have h1 := h.rhs hl
  rw [rhs_always hT hl.1] at h1
  have h2 : O.DetC SQ (.prop_holds prog (bound f) always) true := by
    refine Classical.byContradiction fun hn => ?_
    rw [lowest_true hT hn] at h1; cases h1
  have h3 := h2.rhs hl
  have hp : ∀ env, O.DetC SQ
      (.params_have_types prog env [.IntV 0] [.Param "x" .IntegerType]) true := fun env =>
    hT.step fun qa hqa => by
      have : O.DetC SQ (.params_have_types prog (env_bind env "x" (.IntV 0)) [] []) true :=
        hT.step fun _ _ => by simp [Oracle.rhsWith]
      simp [Oracle.rhsWith, hqa.2 _ _ (det_int env 0 hT), hqa.2 _ _ this]
  have hc := capture_always f
  simp only [always, bound] at h3 hc
  simp only [Oracle.rhsWith, decide_eq_true_eq, hc] at h3
  have h4 := h3 [.IntV 0] 1 (.BoolV true)
  have h5 := hl.2 _ _ (hp (capture (bound f)
    (.Forall [.Param "x" .IntegerType] (.BooleanLiteral true))))
  simp only [prog, bound] at h5
  rw [h5] at h4
  simp only [param_ids, bind_all, append_env, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true'] at h4
  obtain ⟨-, n, hn⟩ := h4
  classical
  refine of_decide_eq_false hn ?_
  have := ha n
  simp only [prog] at this
  simp [eval_with, eval_list_with, env_vars, lookup_var, this]

/-- That a function always holds is determined where, whatever the answers, the values of its
instances are `true` and no instance diverges. -/
theorem always_det (hT : O.Answered) (f : Value)
    (ha : ∀ qa v, (∀ n r, apply_with O qa prog true n f [v] = .Ok r → r = .BoolV true) ∧
      ∃ n, apply_with O qa prog true n f [v] ≠ .OutOfFuel) :
    O.DetC SQ (.assumption_holds prog (bound f) always) true := by
  have h : O.DetC SQ (.prop_holds prog (bound f) always) true := hT.step fun qa hqa => by
    have hc := capture_always f
    simp only [always, bound] at hc ⊢
    simp only [Oracle.rhsWith, decide_eq_true_eq, hc]
    intro vs n r
    have hp : ∀ env vs, qa (.params_have_types prog env vs [.Param "x" .IntegerType]) = true →
        ∃ v, vs = [v] := by
      intro env vs h
      refine Classical.byContradiction fun hn => ?_
      have : O.DetC SQ (.params_have_types prog env vs [.Param "x" .IntegerType]) false := by
        rcases vs with _ | ⟨v, _ | ⟨w, vs⟩⟩
        · exact hT.step fun _ _ => by simp [Oracle.rhsWith]
        · exact absurd ⟨v, rfl⟩ hn
        · have : O.DetC SQ (.params_have_types prog (env_bind env "x" v) (w :: vs) []) false :=
            hT.step fun _ _ => by simp [Oracle.rhsWith]
          exact hT.step fun qa hqa => by simp [Oracle.rhsWith, hqa.2 _ _ this]
      rw [hqa.2 _ _ this] at h; cases h
    simp only [prog] at hp
    rw [Bool.or_eq_true, Bool.not_eq_true']
    refine (Bool.eq_false_or_eq_true _).symm.imp id fun h => ?_
    obtain ⟨v, rfl⟩ := hp _ _ h
    obtain ⟨h1, m, h2⟩ := ha qa v
    classical
    have he : ∀ n, eval_with O qa prog true n (.Env [] [.Binding "x" v, .Binding "f" f])
        (.Application (.Variable "f") [.Variable "x"]) = apply_with O qa prog true n f [v] := fun n => by
      simp [eval_with, eval_list_with, env_vars, lookup_var]
    simp only [param_ids, bind_all, append_env, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq]
    refine ⟨?_, m, decide_eq_false (by rw [he]; exact h2)⟩
    by_cases hr : r = .BoolV true
    · exact .inr (by rw [hr]; rfl)
    · exact .inl (decide_eq_false fun h => hr (h1 n r (by rw [← he]; exact h)))
  exact hT.step fun qa hqa => by rw [rhs_always hT hqa.1, hqa.2 _ _ h]

/-- Where the assumption of `p()` isn't determined, neither is that `x => assume(p()) true` always
holds. -/
theorem always_reader (hT : O.Answered) :
    ¬O.DetC SQ (.assumption_holds prog (bound reader) always) true :=
  always_not_det hT reader fun n => by
    by_cases h : 0 < n
    · rw [apply_reader h, ite_eq_right (by simp [lowest_true hT (asked_undetermined hT true)]),
        ite_eq_right (by simp [lowest_true hT (fails_undetermined hT)])]
    · rw [reader, apply_with]; simp [show n ≤ 0 by omega]

theorem always_const (hT : O.Answered) :
    O.DetC SQ (.assumption_holds prog (bound const) always) true :=
  always_det hT const fun qa v => ⟨fun n r h => by
    by_cases hn : 0 < n
    · rw [apply_const hn] at h; cases h; rfl
    · rw [const, apply_with] at h; simp [show n ≤ 0 by omega] at h,
    1, by rw [apply_const (by omega)]; simp⟩

/-! ## The types of the functions -/

theorem same_true (hO : O.SoundRest) (n : Int) :
    same_upto_with O qa prog n (.BoolV true) (.BoolV true) = true := by
  rw [same_upto_with.eq_def]
  split
  · rfl
  · simp only [decide_eq_true_eq]
    exact ⟨0, by rw [hO.value_eq]; simp⟩

/-- A closure of one integer parameter that ignores its argument and returns `true` where it returns
is determined to be a value of `Int => Bool`. -/
theorem det_pred (hO : O.SoundRest) (hT : O.Answered) {b : Expr}
    (ha : ∀ qa n vs r, apply_with O qa prog true n
      (.ClosureV [.Param "x" .IntegerType] b nil) vs = .Ok r → r = .BoolV true ∧ ∀ w,
        apply_with O qa prog true n (.ClosureV [.Param "x" .IntegerType] b nil) [w] = .Ok r)
    (hm : admitted O prog Pred (.ClosureV [.Param "x" .IntegerType] b nil) = true) (env : Env) :
    O.DetC SQ (.has_type prog env (.ClosureV [.Param "x" .IntegerType] b nil) Pred) true := by
  have hb : ∀ env, O.DetC SQ (.has_type prog env (.BoolV true) .BooleanType) true := fun env =>
    hT.step fun _ _ => by simp [Oracle.rhsWith, prim_has_type]
  have h1 : O.DetC SQ (.function_has_type prog env (.ClosureV [.Param "x" .IntegerType] b nil)
      [.IntegerType] .BooleanType) true := hT.step fun qa hqa => by
    simp only [Oracle.rhsWith, decide_eq_true_eq]
    intro vs n r
    by_cases h : apply_with O qa prog true n (.ClosureV [.Param "x" .IntegerType] b nil) vs = .Ok r
    · obtain ⟨rfl, -⟩ := ha _ _ _ _ h
      simp [hO.resolve, erase, fun env => hqa.2 _ _ (hb env)]
    · simp [h]
  have h2 : O.DetC SQ (.function_terminates prog env (.ClosureV [.Param "x" .IntegerType] b nil)
      [.IntegerType]) true := hT.step fun _ _ => by simp [Oracle.rhsWith]
  have h3 : O.DetC SQ (.congruent prog (.ClosureV [.Param "x" .IntegerType] b nil)) true :=
    hT.step fun qa _ => by
      simp only [Oracle.rhsWith, decide_eq_true_eq]
      intro vs ws
      by_cases hs : ∀ n, all_same_upto_with O qa prog n vs ws = true
      case neg => simp [hs]
      rw [Bool.or_eq_true]
      refine .inr ?_
      by_cases h : ∃ n us r, (us = vs ∨ us = ws) ∧
          apply_with O qa prog true n (.ClosureV [.Param "x" .IntegerType] b nil) us = .Ok r
      · obtain ⟨n, us, r, hus, h⟩ := h
        obtain ⟨-, u, rfl⟩ := apply_one h
        obtain ⟨rfl, h⟩ := ha _ _ _ _ h
        have : ∃ v w, vs = [v] ∧ ws = [w] := by
          have h0 := hs 0
          rcases vs with _ | ⟨v, _ | ⟨v', vs⟩⟩ <;> rcases ws with _ | ⟨w, _ | ⟨w', ws⟩⟩ <;>
            simp [all_same_upto_with] at h0 hus ⊢
        obtain ⟨v, w, rfl, rfl⟩ := this
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]
        exact .inr ⟨n, .BoolV true, .BoolV true, ⟨h v, h w⟩, fun _ => same_true hO _⟩
      · simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not]
        exact .inl fun n x => ⟨fun h' => h ⟨n, vs, x, .inl rfl, h'⟩, fun h' => h ⟨n, ws, x, .inr rfl, h'⟩⟩
  refine hT.step fun qa hqa => ?_
  have hr : ∀ tys, O.resolve tys Pred = Pred := fun tys => by simp [hO.resolve, hO.resolve_all]
  simp only [Oracle.rhsWith, hr, hm, hqa.2 _ _ h1, hqa.2 _ _ h2, hqa.2 _ _ h3]
  simp [param_types, hO.resolve_all, hO.resolve, erase_all, erase]

/-- The closures of one integer parameter that assume nothing are admissible. -/
theorem admissible_pred {b : Expr}
    (hb : b = .BooleanLiteral true ∨
      b = .Assume (.BooleanLiteral false) (.BooleanLiteral true) ∨ b = .FunctionInvocation "loop" [] []) :
    admissible O prog (O.lambdas prog) Pred (.ClosureV [.Param "x" .IntegerType] b nil) = true := by
  simp only [admissible, decide_eq_true_eq]
  refine ⟨.ClosureV [.Param "x" .IntegerType] b nil, [.Instance "loop" [] [] .BooleanType], ?_⟩
  simp only [Bool.and_eq_true]
  refine ⟨Inox.Equivalent.eqv_refl _, ?_, ?_⟩
  · simp [instances_ok, prog, lookup_fun, zip_params, ids_fit_exactly,
      erase_all, erase, subst_types, subst_type, is_type, type_of, declared_types,
      find_instance, type_of_list]
  · classical
    simp only [erase, erase_all, value_checks, Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨by simp [param_types, env_subst, subst_types, subst_type, erase_all, erase],
      .inl ⟨⟨⟨?_, ?_⟩, ?_⟩, decide_eq_true ⟨[], ?_⟩⟩⟩
    all_goals rcases hb with rfl | rfl | rfl <;>
      simp [pure_exprs, declared_types, pure_expr, reads_declared, no_type_bindings, ctx_bound, ctx_covers,
        declared_params, captured_typed, is_type, type_of, env_subst, param_types, param_ids, append_params, zip_params,
        subst_types, subst_type, erase_all, erase, find_instance, type_of_list,
        occurs_free, occurs_free_types, occurs_free_exprs]

theorem det_const (hO : O.SoundRest) (hT : O.Answered) (env : Env) :
    O.DetC SQ (.has_type prog env const Pred) true :=
  det_pred hO hT (fun qa n vs r h => by
    obtain ⟨hn, v, rfl⟩ := apply_one h
    have := fun w => apply_const (O := O) (qa := qa) (v := w) hn
    simp only [const] at this
    rw [this] at h; cases h
    exact ⟨rfl, this⟩) (admitted_of_inert (admissible_pred (.inl rfl)) rfl) env

/-- `x => assume(p()) true` is a value of `Int => Bool` where it is admitted, as the lambdas of the
program are that type check. -/
theorem det_reader (hO : O.SoundRest) (hT : O.Answered) (hm : admitted O prog Pred reader = true)
    (env : Env) : O.DetC SQ (.has_type prog env reader Pred) true :=
  det_pred hO hT (fun qa n vs r h => by
    obtain ⟨hn, v, rfl⟩ := apply_one h
    have := fun w => apply_reader (O := O) (qa := qa) (v := w) hn
    simp only [reader] at this
    rw [this] at h
    split at h
    next e => cases h; exact ⟨rfl, fun w => by rw [this, ite_eq_left e]⟩
    next => split at h <;> cases h) hm env

theorem det_failing (hO : O.SoundRest) (hT : O.TypingWF prog) (env : Env) :
    O.DetC SQ (.has_type prog env failing Pred) true :=
  det_pred hO hT.toAnswered (fun qa n vs r h => by
    obtain ⟨hn, v, rfl⟩ := apply_one h
    exact absurd ((apply_failing hn).symm.trans h) (by simp))
    (by simp [admitted, admissible_pred (.inr (.inl rfl)), hT.admits]) env

theorem det_looping (hO : O.SoundRest) (hT : O.TypingWF prog) (env : Env) :
    O.DetC SQ (.has_type prog env looping Pred) true :=
  det_pred hO hT.toAnswered (fun qa n vs r h => by
    obtain ⟨hn, v, rfl⟩ := apply_one h
    exact absurd (apply_looping.symm.trans h) (by simp))
    (by simp [admitted, admissible_pred (.inr (.inr rfl)), hT.admits]) env

/-! ## The counterexamples -/

/-- The quantifier holds of the function that gets stuck. -/
theorem always_failing (hT : O.Answered) :
    O.DetC SQ (.assumption_holds prog (bound failing) always) true :=
  always_det hT failing fun qa v => ⟨fun n r h => by
    by_cases hn : 0 < n
    · rw [apply_failing hn] at h; cases h
    · rw [failing, apply_with] at h; simp [show n ≤ 0 by omega] at h,
    1, by rw [apply_failing (by omega)]; simp⟩

/-- It doesn't hold of the function that diverges. -/
theorem always_looping (hT : O.Answered) :
    ¬O.DetC SQ (.assumption_holds prog (bound looping) always) true :=
  always_not_det hT looping fun _ => apply_looping

theorem have_pred (hT : O.Answered) (hqa : O.ConsistentC qa) {v : Value}
    (hv : ∀ env, O.DetC SQ (.has_type prog env v Pred) true) (env : Env) :
    qa (.have_types prog env [v] [Pred]) = true := by
  have h0 : O.DetC SQ (.have_types prog env [] []) true :=
    hT.step fun _ _ => by simp [Oracle.rhsWith]
  exact hqa.2 _ _ (hT.step fun qa hqa => by
    simp [Oracle.rhsWith, hqa.2 _ _ (hv env), hqa.2 _ _ h0])

/-- The closure `f => assume(forall x: Int. f(x)) 0` isn't congruent. -/
theorem taker_not_congruent (hO : O.SoundRest) (hT : O.TypingWF prog) :
    O.congruent prog taker = false := by
  refine Bool.eq_false_iff.2 fun h => ?_
  have hT' := hT.toAnswered
  have hc := lowest_consistent hT'
  have h := (hT.true_detC (.congruent prog taker) (by simp [Question.IsExt]) h).rhs hc
  simp only [taker, Oracle.rhsWith, decide_eq_true_eq] at h
  have h := h [failing] [looping]
  have he : erase_all (O.resolve_all [] (param_types [.Param "f" Pred])) = [Pred] := by
    simp [param_types, hO.resolve_all, hO.resolve, erase_all, erase]
  have hs : ∀ n, all_same_upto_with O (lowest O) prog n [failing] [looping] = true := fun n => by
    simp only [all_same_upto_with, Bool.and_true]
    rw [failing, looping, same_upto_with]
    split
    · rfl
    simp only [decide_eq_true_eq]
    intro vs
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not]
    refine .inr (.inl fun n x => ⟨fun h => ?_, fun h => ?_⟩)
    · obtain ⟨hn, v, rfl⟩ := apply_one h
      exact absurd ((apply_failing hn).symm.trans h) (by simp)
    · obtain ⟨hn, v, rfl⟩ := apply_one h
      exact absurd (apply_looping.symm.trans h) (by simp)
  simp only [env_types, he, have_pred hT' hc (det_failing hO hT),
    have_pred hT' hc (det_looping hO hT), hs, implies_true, decide_true,
    Bool.and_self, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq,
    Bool.and_eq_true, Bool.not_eq_true'] at h
  classical
  have h1 := hc.2 _ _ (always_failing hT')
  have h2 := lowest_true hT' (always_looping hT')
  rcases h with h | ⟨n, x, y, ⟨-, h⟩, -⟩
  · exact of_decide_eq_false (h 1 (.IntV 0)).1
      ((apply_taker (v := failing) (by omega)).trans (ite_eq_left h1))
  · have h := of_decide_eq_true h
    have hn := (apply_one h).1
    have h := (apply_taker (v := looping) hn).symm.trans h
    rw [ite_eq_right (by simp [h2])] at h
    split at h <;> cases h

/-- So it is no value of `(Int => Bool) => Int`, although its body is an integer wherever it has a
value. -/
theorem taker_not_typed (hO : O.SoundRest) (hT : O.TypingWF prog) (env : Env) :
    O.has_type prog env taker (.FunctionType [Pred] .IntegerType) = false := by
  refine Bool.eq_false_iff.2 fun h => ?_
  have h1 := hT.toAnswered.answer (hT.toAnswered.has_type h)
  simp only [Oracle.answer] at h1
  rw [h] at h1
  simp only [taker, Oracle.rhsWith, Oracle.answer] at h1
  have h2 := taker_not_congruent hO hT
  simp only [taker] at h2
  simp [h2] at h1

/-- Some answers that agree with all that is determined give the closures `x => assume(p()) true` and
`x => true` the same result on every integer, and answer the assumptions that the first and the second
always hold differently. -/
theorem undetermined_differ (hT : O.Answered) : ∃ qa, O.ConsistentC qa ∧
    (∀ n v, 0 < n → apply_with O qa prog true n reader [v] = apply_with O qa prog true n const [v]) ∧
    qa (.assumption_holds prog (bound reader) always) = false ∧
    qa (.assumption_holds prog (bound const) always) = true := by
  refine ⟨raised O, raised_consistent hT, fun n v hn => ?_, ?_, ?_⟩
  · rw [apply_reader hn, apply_const hn, ite_eq_left raised_asked]
  · rw [raised, ite_eq_right (always_not_asked hT reader)]
    exact lowest_true hT (always_reader hT)
  · exact (raised_consistent hT).2 _ _ (always_const hT)

/-! ## Total functions

In a program of `TotalFunctions` the assumption that a function always holds is determined, and is
the same for functions that are the same. -/

section Total

/-- `forall x: T. f(x)` -/
def every (T : Ty) : Expr := .Forall [.Param "x" T] (.Application (.Variable "f") [.Variable "x"])

/-- What the values of `T` are is determined, as `D`, in every environment, as that of a type without
functions, refinements and invariants is. -/
def TyDet (O : Oracle) (P : Program) (T : Ty) (D : Value → Bool) : Prop :=
  ∀ env v, O.DetC SQ (.has_type P env v T) (D v)

variable {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
  {eq : FunctionEquality} {T : Ty} {D : Value → Bool}

/-- The program of total functions. -/
local notation "TP" => Program.Program fs cs ss is eq FunctionTypes.TotalFunctions

theorem lowest_le (hT : O.Answered) (hqa : O.ConsistentC qa) (q : Question)
    (h : lowest O q = true) : qa q = true := by
  refine Classical.byContradiction fun hn => ?_
  by_cases hd : O.DetC SQ q true
  · exact hn (hqa.2 _ _ hd)
  · rw [lowest_true hT hd] at h; cases h

theorem det_have (hT : O.Answered) {P : Program} (hD : TyDet O P T D) (env : Env) (vs : List Value) :
    O.DetC SQ (.have_types P env vs [T]) (match vs with | [v] => D v | _ => false) := by
  have h0 : ∀ vs, O.DetC SQ (.have_types P env vs []) vs.isEmpty := fun vs =>
    hT.step fun _ _ => by cases vs <;> simp [Oracle.rhsWith]
  refine hT.step fun qa hqa => ?_
  rcases vs with _ | ⟨v, vs⟩
  · simp [Oracle.rhsWith]
  · simp only [Oracle.rhsWith, hqa.2 _ _ (hD env v), hqa.2 _ _ (h0 vs)]
    cases vs <;> simp

theorem det_params (hT : O.Answered) {P : Program} (hD : TyDet O P T D) (env : Env)
    (vs : List Value) :
    O.DetC SQ (.params_have_types P env vs [.Param "x" T]) (match vs with | [v] => D v | _ => false) := by
  have h0 : ∀ env vs, O.DetC SQ (.params_have_types P env vs []) vs.isEmpty := fun env vs =>
    hT.step fun _ _ => by cases vs <;> simp [Oracle.rhsWith]
  refine hT.step fun qa hqa => ?_
  rcases vs with _ | ⟨v, vs⟩
  · simp [Oracle.rhsWith]
  · simp only [Oracle.rhsWith, hqa.2 _ _ (hD env v), hqa.2 _ _ (h0 _ vs)]
    cases vs <;> simp

/-- A value of `T => Bool` has one value on each argument of its type, with all the answers that
agree with determination: the lowest ones give it a value, as the type asks, and the others give
the same. -/
theorem total_value (hT : O.Answered) (hD : TyDet O TP T D) {f : Value}
    (hf : O.has_type TP nil f (.FunctionType [T] .BooleanType) = true) {v : Value} (hv : D v = true) :
    ∃ b, ∀ qa, O.ConsistentC qa → ∃ n, apply_with O qa TP true n f [v] = .Ok (.BoolV b) := by
  have hl := lowest_consistent hT
  have h := (hT.has_type hf).choose_spec
  have h : O.rhsWith (lowest O) (.has_type TP nil f (.FunctionType [T] .BooleanType)) = true :=
    (hT.true_detC (.has_type TP nil f (.FunctionType [T] .BooleanType)) (by simp [Question.IsExt]) hf).rhs hl
  have det : ∀ {q}, lowest O q = true → O.DetC SQ q true := fun {q} h =>
    Classical.byContradiction fun hn => by rw [lowest_true hT hn] at h; cases h
  cases f <;> simp only [Oracle.rhsWith, Bool.and_eq_true, Bool.false_eq_true] at h
  obtain ⟨⟨-, h1⟩, ⟨h2, -⟩, -⟩ := h
  have h1 := (det h1).rhs hl
  have h2 := (det h2).rhs hl
  simp only [Oracle.rhsWith, decide_eq_true_eq] at h1 h2
  have h2 := h2 [v]
  rw [hl.2 _ _ (det_have hT hD _ _)] at h2
  simp only [hv, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h2
  obtain ⟨n, r, hr⟩ := h2
  have h1 := h1 [v] n r
  rw [hl.2 _ _ (det_have hT hD nil [v])] at h1
  simp only [hr, hv, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
  have h1 := (det h1.2).rhs hl
  cases r <;> simp only [Oracle.rhsWith, prim_has_type, Bool.false_eq_true] at h1
  exact ⟨_, fun qa hqa => ⟨n, apply_with_ok_mono (lowest_le hT hqa) hr⟩⟩

theorem capture_every (v : Value) : capture (bound v) (every T) = bound v := by
  simp [capture, every, trim_vars, occurs_free, occurs_free_params, occurs_free_exprs,
    mem_id, sort_bindings, insert_binding, param_ids]

theorem eval_every {P : Program} {n : Int} {f v : Value} :
    eval_with O qa P true n (.Env [] [.Binding "x" v, .Binding "f" f])
      (.Application (.Variable "f") [.Variable "x"]) = apply_with O qa P true n f [v] := by
  simp [eval_with, eval_list_with, env_vars, lookup_var]

/-- The assumption that a value of `T => Bool` always holds is determined: to hold where all its
values are `true`, and to fail where one of them isn't. -/
theorem every_det (hO : O.Sound) (hT : O.Answered) (hD : TyDet O TP T D) {f : Value}
    {val : Value → Bool} (hf : ∀ v, D v = true → ∀ qa, O.ConsistentC qa →
      ∃ n, apply_with O qa TP true n f [v] = .Ok (.BoolV (val v))) :
    ∃ β, (β = true ↔ ∀ v, D v = true → val v = true) ∧
      O.DetC SQ (.assumption_holds TP (bound f) (every T)) β ∧
      O.DetC SQ (.assumption_fails TP (bound f) (every T)) (!β) := by
  classical
  have hi : ∀ v, D v = true →
      O.DetC SQ (.holds TP (.Env [] [.Binding "x" v, .Binding "f" f])
        (.Application (.Variable "f") [.Variable "x"])) (val v) ∧
      O.DetC SQ (.fails TP (.Env [] [.Binding "x" v, .Binding "f" f])
        (.Application (.Variable "f") [.Variable "x"])) (!val v) := fun v hv => by
    constructor <;> refine hT.step fun qa hqa => ?_ <;>
    · obtain ⟨n, hn⟩ := hf v hv qa hqa
      rw [Bool.eq_iff_iff]
      simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true, eval_every]
      constructor
      · rintro ⟨m, w, h1, h2⟩
        cases Inox.BridgeWith.apply_ok_unique hO h1 hn
        exact h2
      · intro h
        exact ⟨n, _, hn, h⟩
  have hc := capture_every (T := T) f
  have h1 : O.DetC SQ (.prop_holds TP (bound f) (every T))
      (decide (∀ v, D v = true → val v = true)) := hT.step fun qa hqa => by
    rw [Bool.eq_iff_iff]
    simp only [every, bound] at hc ⊢
    simp only [Oracle.rhsWith, decide_eq_true_eq, hc, hqa.2 _ _ (det_params hT hD _ _)]
    constructor
    · intro h v hv
      have := h [v] 0 (.BoolV true)
      simp only [hv, param_ids, bind_all, append_env, Bool.not_true, Bool.false_or,
        Bool.and_eq_true, hqa.2 _ _ (hi v hv).1] at this
      exact this.2
    · intro h vs m r
      rcases vs with _ | ⟨v, _ | ⟨_, _⟩⟩ <;> simp only [Bool.not_false, Bool.true_or]
      by_cases hv : D v = true
      · simp only [hv, param_ids, bind_all, append_env, Bool.not_true, Bool.false_or,
          Bool.and_eq_true, hqa.2 _ _ (hi v hv).1, h v hv, eval_every, Bool.or_eq_true, and_true]
        by_cases hr : apply_with O qa TP true m f [v] = .Ok r
        · obtain ⟨n, hn⟩ := hf v hv qa hqa
          cases Inox.BridgeWith.apply_ok_unique hO hr hn
          exact .inr (h v hv)
        · exact .inl (by simp [hr])
      · simp [hv]
  have h2 : O.DetC SQ (.prop_fails TP (bound f) (every T))
      (!decide (∀ v, D v = true → val v = true)) := hT.step fun qa hqa => by
    rw [Bool.eq_iff_iff]
    simp only [every, bound] at hc ⊢
    simp only [Oracle.rhsWith, decide_eq_true_eq, hc, hqa.2 _ _ (det_params hT hD _ _),
      Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true]
    constructor
    · rintro ⟨vs, hv, h⟩ ha
      rcases vs with _ | ⟨v, _ | ⟨_, _⟩⟩ <;> simp only [Bool.false_eq_true] at hv
      simp [param_ids, bind_all, append_env, hqa.2 _ _ (hi v hv).2, ha v hv] at h
    · intro h
      obtain ⟨v, hv⟩ := Classical.not_forall.1 h
      obtain ⟨hv, hr⟩ := Classical.not_imp.1 hv
      exact ⟨[v], hv, by simpa [param_ids, bind_all, append_env, hqa.2 _ _ (hi v hv).2] using hr⟩
  have he : ∀ qa n, eval_with O qa TP true n (bound f) (every T) = .Ok (.PropV (every T) (bound f)) := by
    intro qa n
    simp only [every] at hc ⊢
    rw [eval_with, hc]
  refine ⟨_, decide_eq_true_iff, hT.step fun qa hqa => ?_, hT.step fun qa hqa => ?_⟩
  · refine (rhs_assumption hT hqa.1 true).trans ?_
    simp only [ite_true, capture_every, Oracle.rhsWith, he]
    rw [← hqa.2 _ _ h1, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.and_eq_true]
    exact ⟨fun ⟨_, w, h, hw⟩ => by cases h; exact hw, fun h => ⟨0, _, rfl, h⟩⟩
  · refine (rhs_assumption hT hqa.1 false).trans ?_
    simp only [Bool.false_eq_true, ite_false, capture_every, Oracle.rhsWith, he]
    rw [← hqa.2 _ _ h2, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.and_eq_true]
    exact ⟨fun ⟨_, w, h, hw⟩ => by cases h; exact hw, fun h => ⟨0, _, rfl, h⟩⟩

/-- In a program of total functions, answers that agree with determination answer the assumptions
that two functions always hold alike, where they find the functions the same. -/
theorem every_same (hO : O.Sound) (hT : O.Answered) (hD : TyDet O TP T D) {f g : Value}
    (hf : O.has_type TP nil f (.FunctionType [T] .BooleanType) = true)
    (hg : O.has_type TP nil g (.FunctionType [T] .BooleanType) = true)
    (hqa : O.ConsistentC qa)
    (hs : ∀ v, D v = true → ∃ n x y, apply_with O qa TP true n f [v] = .Ok x ∧
      apply_with O qa TP true n g [v] = .Ok y ∧ ∀ n, same_upto_with O qa TP n x y = true) :
    qa (.assumption_holds TP (bound f) (every T)) =
        qa (.assumption_holds TP (bound g) (every T)) ∧
      qa (.assumption_fails TP (bound f) (every T)) =
        qa (.assumption_fails TP (bound g) (every T)) := by
  classical
  have key : ∀ {f}, O.has_type TP nil f (.FunctionType [T] .BooleanType) = true →
      ∃ val : Value → Bool, ∀ v, D v = true → ∀ qa, O.ConsistentC qa →
        ∃ n, apply_with O qa TP true n f [v] = .Ok (.BoolV (val v)) := fun {f} hf =>
    ⟨fun v => if h : D v = true then (total_value hT hD hf h).choose else true,
      fun v hv => by
        simp only [dite_eq_left hv]
        exact (total_value hT hD hf hv).choose_spec⟩
  obtain ⟨vf, h1⟩ := key hf
  obtain ⟨vg, h2⟩ := key hg
  have he : ∀ v, D v = true → vf v = vg v := fun v hv => by
    obtain ⟨n, x, y, hx, hy, hxy⟩ := hs v hv
    obtain ⟨n1, h1⟩ := h1 v hv qa hqa
    obtain ⟨n2, h2⟩ := h2 v hv qa hqa
    cases Inox.BridgeWith.apply_ok_unique hO hx h1
    cases Inox.BridgeWith.apply_ok_unique hO hy h2
    have := hxy 1
    rw [same_upto_with.eq_def] at this
    simp only [show ¬ (1 : Int) ≤ 0 by omega, dite_false, decide_eq_true_eq] at this
    obtain ⟨m, hm⟩ := this
    rw [hO.value_eq] at hm
    simpa using hm
  obtain ⟨b, hb, a1, a2⟩ := every_det hO hT hD h1
  obtain ⟨c, hc, c1, c2⟩ := every_det hO hT hD h2
  have : b = c := Bool.eq_iff_iff.2 (hb.trans (.trans
    (forall_congr' fun v => imp_congr_right fun hv => by rw [he v hv]) hc.symm))
  subst this
  exact ⟨(hqa.2 _ _ a1).trans (hqa.2 _ _ c1).symm, (hqa.2 _ _ a2).trans (hqa.2 _ _ c2).symm⟩

end Total

end Inox.AssumedFunctions
