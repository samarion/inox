/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Guarded
import Inox.Founded

/-!
# Expressions that ask no question

Guarded evaluation asks the oracle only about the assumptions of propositions (`Guarded.lean`). An
expression that makes none, and that calls only functions whose bodies make none (`silent`,
`Silences`), evaluates alike whatever the answers (`eval_silent`), so that the truth of a predicate
of such expressions is well-founded where its values aren't propositions (`holds_silent_wf`).
-/

namespace Inox.Semantics

mutual
/-- The expression assumes no proposition, applies no function value and calls no uninterpreted
function, calls only the functions of `F` and constructs only by the constructors of `C`. -/
def silent (F C : Id → Bool) : Expr → Bool
  | .Assume x0 x1 => silent F C x0 && silent F C x1
  | .Variable _ => true
  | .Let _ x1 x2 => silent F C x1 && silent F C x2
  | .Application _ _ => false
  | .Lambda _ _ => true
  | .Forall _ _ => true
  | .PropAnd _ | .PropOr _ | .PropImplies _ _ | .PropNot _ | .PropEquals _ _ | .PropIf _ _ _
  | .ExtEquals _ _ | .ExtElementOfSet _ _ | .ExtSubsetOf _ _ => true
  | .PropAssume _ _ => false
  | .UninterpretedCall _ _ _ => false
  | .Error => true
  | .FunctionInvocation f _ x2 => F f && silentL F C x2
  | .IfExpr x0 x1 x2 => silent F C x0 && silent F C x1 && silent F C x2
  | .CharLiteral _ => true
  | .BVLiteral _ _ _ => true
  | .IntegerLiteral _ => true
  | .FractionLiteral _ _ => true
  | .FPLiteral _ _ _ => true
  | .BooleanLiteral _ => true
  | .StringLiteral _ => true
  | .UnitLiteral => true
  | .RoundNearestTiesToEven => true
  | .RoundNearestTiesToAway => true
  | .RoundTowardPositive => true
  | .RoundTowardNegative => true
  | .RoundTowardZero => true
  | .ADT c _ x2 => C c && silentL F C x2
  | .IsConstructor x0 _ => silent F C x0
  | .ADTSelector x0 _ => silent F C x0
  | .Equals x0 x1 => silent F C x0 && silent F C x1
  | .And x0 => silentL F C x0
  | .Or x0 => silentL F C x0
  | .Implies x0 x1 => silent F C x0 && silent F C x1
  | .Not x0 => silent F C x0
  | .StringConcat x0 x1 => silent F C x0 && silent F C x1
  | .SubString x0 x1 x2 => silent F C x0 && silent F C x1 && silent F C x2
  | .StringLength x0 => silent F C x0
  | .Plus x0 x1 => silent F C x0 && silent F C x1
  | .Minus x0 x1 => silent F C x0 && silent F C x1
  | .UMinus x0 => silent F C x0
  | .Times x0 x1 => silent F C x0 && silent F C x1
  | .Division x0 x1 => silent F C x0 && silent F C x1
  | .Remainder x0 x1 => silent F C x0 && silent F C x1
  | .Modulo x0 x1 => silent F C x0 && silent F C x1
  | .LessThan x0 x1 => silent F C x0 && silent F C x1
  | .GreaterThan x0 x1 => silent F C x0 && silent F C x1
  | .LessEquals x0 x1 => silent F C x0 && silent F C x1
  | .GreaterEquals x0 x1 => silent F C x0 && silent F C x1
  | .BVNot x0 => silent F C x0
  | .BVAnd x0 x1 => silent F C x0 && silent F C x1
  | .BVOr x0 x1 => silent F C x0 && silent F C x1
  | .BVXor x0 x1 => silent F C x0 && silent F C x1
  | .BVShiftLeft x0 x1 => silent F C x0 && silent F C x1
  | .BVAShiftRight x0 x1 => silent F C x0 && silent F C x1
  | .BVLShiftRight x0 x1 => silent F C x0 && silent F C x1
  | .BVNarrowingCast x0 _ => silent F C x0
  | .BVWideningCast x0 _ => silent F C x0
  | .BVUnsignedToSigned x0 => silent F C x0
  | .BVSignedToUnsigned x0 => silent F C x0
  | .BVToInt x0 => silent F C x0
  | .IntToBV _ _ x2 => silent F C x2
  | .FPEquals x0 x1 => silent F C x0 && silent F C x1
  | .FPAdd x0 x1 x2 => silent F C x0 && silent F C x1 && silent F C x2
  | .FPSub x0 x1 x2 => silent F C x0 && silent F C x1 && silent F C x2
  | .FPUMinus x0 => silent F C x0
  | .FPFMA x0 x1 x2 x3 => silent F C x0 && silent F C x1 && silent F C x2 && silent F C x3
  | .FPMul x0 x1 x2 => silent F C x0 && silent F C x1 && silent F C x2
  | .FPDiv x0 x1 x2 => silent F C x0 && silent F C x1 && silent F C x2
  | .FPAbs x0 => silent F C x0
  | .FPMax x0 x1 => silent F C x0 && silent F C x1
  | .FPMin x0 x1 => silent F C x0 && silent F C x1
  | .FPRound x0 x1 => silent F C x0 && silent F C x1
  | .Sqrt x0 x1 => silent F C x0 && silent F C x1
  | .FPCast _ _ x2 x3 => silent F C x2 && silent F C x3
  | .FPFromBinary _ _ x2 => silent F C x2
  | .FPToBV _ _ x2 x3 => silent F C x2 && silent F C x3
  | .FPToReal x0 => silent F C x0
  | .FPLessThan x0 x1 => silent F C x0 && silent F C x1
  | .FPGreaterThan x0 x1 => silent F C x0 && silent F C x1
  | .FPLessEquals x0 x1 => silent F C x0 && silent F C x1
  | .FPGreaterEquals x0 x1 => silent F C x0 && silent F C x1
  | .FPIsZero x0 => silent F C x0
  | .FPIsInfinite x0 => silent F C x0
  | .FPIsNaN x0 => silent F C x0
  | .FPIsNegative x0 => silent F C x0
  | .FPIsPositive x0 => silent F C x0
  | .FPIsNormal x0 => silent F C x0
  | .FPIsSubnormal x0 => silent F C x0
  | .Tuple x0 => silentL F C x0
  | .TupleSelect x0 _ => silent F C x0
  | .FiniteSet x0 _ => silentL F C x0
  | .SetAdd x0 x1 => silent F C x0 && silent F C x1
  | .ElementOfSet x0 x1 => silent F C x0 && silent F C x1
  | .SubsetOf x0 x1 => silent F C x0 && silent F C x1
  | .SetIntersection x0 x1 => silent F C x0 && silent F C x1
  | .SetUnion x0 x1 => silent F C x0 && silent F C x1
  | .SetDifference x0 x1 => silent F C x0 && silent F C x1
  | .FiniteBag x0 _ => silentP F C x0
  | .BagAdd x0 x1 => silent F C x0 && silent F C x1
  | .MultiplicityInBag x0 x1 => silent F C x0 && silent F C x1
  | .BagIntersection x0 x1 => silent F C x0 && silent F C x1
  | .BagUnion x0 x1 => silent F C x0 && silent F C x1
  | .BagDifference x0 x1 => silent F C x0 && silent F C x1
  | .FiniteMap x0 x1 _ _ => silentP F C x0 && silent F C x1
  | .MapApply x0 x1 => silent F C x0 && silent F C x1
  | .MapUpdated x0 x1 x2 => silent F C x0 && silent F C x1 && silent F C x2
  | .MapMerge x0 x1 x2 => silent F C x0 && silent F C x1 && silent F C x2
/-- The expressions are `silent`. -/
def silentL (F C : Id → Bool) : List Expr → Bool
  | [] => true
  | e :: es => silent F C e && silentL F C es
/-- The expressions of the pairs are `silent`. -/
def silentP (F C : Id → Bool) : List ExprPair → Bool
  | [] => true
  | .ExprPair a b :: es => silent F C a && silent F C b && silentP F C es
end


theorem silentL_mem {F C : Id → Bool} : ∀ {es : List Expr}, silentL F C es = true →
    ∀ e ∈ es, silent F C e = true
  | [], _, _, hm => by cases hm
  | e :: es, h, a, hm => by
    simp only [silentL, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact silentL_mem h.2 a hm

theorem silentP_mem {F C : Id → Bool} : ∀ {es : List ExprPair}, silentP F C es = true →
    ∀ k c, ExprPair.ExprPair k c ∈ es → silent F C k = true ∧ silent F C c = true
  | [], _, _, _, hm => by cases hm
  | .ExprPair a b :: es, h, k, c, hm => by
    simp only [silentP, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with hm | hm
    · cases hm; exact h.1
    · exact silentP_mem h.2 k c hm

/-- The bodies of the functions of `F` in the program are `silent`, and the invariants of the sorts of
the constructors of `C` are functions of `F`. -/
def Silences (F C : Id → Bool) : Program → Prop
  | .Program fs cs ss _ _ _ =>
    (∀ f, F f = true → ∀ f' tps ps pts r body,
      lookup_fun fs f = .Ok (.FunDef f' tps ps pts r body) → silent F C body = true) ∧
    ∀ c, C c = true → ∀ c' s ps, lookup_ctor cs c = .Ok (.Constructor c' s ps) →
      ∀ s' tps inv eqf, lookup_sort ss s = .Ok (.Sort s' tps (some inv) eqf) → F inv = true

section
variable {O : Oracle} {qa qa' : Question → Bool} {P : Program} {g : Bool} {F C : Id → Bool}

theorem call_silent {n : Int} (hP : Silences F C P)
    (hpred : 0 < n → ∀ e, silent F C e = true → ∀ env,
      eval_with O qa P g (n - 1) env e = eval_with O qa' P g (n - 1) env e)
    {f : Id} (hf : F f = true) (tps : List Ty) (tenv : List TypeBinding) (vs : List Value) :
    call_with O qa P g n f tps tenv vs = call_with O qa' P g n f tps tenv vs := by
  cases P with | Program fs cs ss is eq ft =>
  rw [call_with, call_with]
  split
  · rfl
  · next hn =>
    cases hl : lookup_fun fs f with
    | Ok fd =>
      obtain ⟨f', tparams, ps, pts, r, body⟩ := fd
      have hb := hP.1 f hf _ _ _ _ _ _ hl
      simp only [hpred (by omega) body hb]
    | Stuck => rfl
    | OutOfFuel => rfl

theorem construct_silent {n : Int} (hP : Silences F C P)
    (hpred : 0 < n → ∀ e, silent F C e = true → ∀ env,
      eval_with O qa P g (n - 1) env e = eval_with O qa' P g (n - 1) env e)
    {c : Id} (hc : C c = true) (env : Env) (tps : List Ty) (vs : List Value) :
    construct_with O qa P g n env c tps vs = construct_with O qa' P g n env c tps vs := by
  have hP' := hP
  cases P with | Program fs cs ss is eq ft =>
  rw [construct_with, construct_with]
  cases hl : lookup_ctor cs c with
  | Stuck => rfl
  | OutOfFuel => rfl
  | Ok k =>
    obtain ⟨c', s, ps⟩ := k
    simp only
    cases hs : lookup_sort ss s with
    | Stuck => rfl
    | OutOfFuel => rfl
    | Ok srt =>
      obtain ⟨s', tps', inv, eqf⟩ := srt
      cases inv with
      | none => rfl
      | some inv => simp only [call_silent hP' hpred (hP.2 c hc _ _ _ hl _ _ _ _ hs)]

/-- One step of the induction on the fuel. -/
theorem eval_silent_step {n : Int} (hP : Silences F C P)
    (hpred : 0 < n → ∀ e, silent F C e = true → ∀ env,
      eval_with O qa P g (n - 1) env e = eval_with O qa' P g (n - 1) env e) :
    ∀ e, silent F C e = true → ∀ env, eval_with O qa P g n env e = eval_with O qa' P g n env e := by
  suffices H : ∀ s, ∀ e : Expr, sizeOf e < s → silent F C e = true → ∀ env, eval_with O qa P g n env e = eval_with O qa' P g n env e from
    fun e => H _ e (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs hq env
    have hL : ∀ es : List Expr, sizeOf es < s → silentL F C es = true → ∀ env,
        eval_list_with O qa P g n env es = eval_list_with O qa' P g n env es := fun es hes hq =>
      eval_list_with_congr es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega) (silentL_mem hq e he)
    have hA : ∀ es : List Expr, sizeOf es < s → silentL F C es = true → ∀ env,
        eval_and_with O qa P g n env es = eval_and_with O qa' P g n env es := fun es hes hq =>
      eval_and_with_congr es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega) (silentL_mem hq e he)
    have hO : ∀ es : List Expr, sizeOf es < s → silentL F C es = true → ∀ env,
        eval_or_with O qa P g n env es = eval_or_with O qa' P g n env es := fun es hes hq =>
      eval_or_with_congr es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega) (silentL_mem hq e he)
    have hpair : ∀ es : List ExprPair, sizeOf es < s → silentP F C es = true → ∀ k c, ExprPair.ExprPair k c ∈ es →
        (∀ env, eval_with O qa P g n env k = eval_with O qa' P g n env k) ∧
          (∀ env, eval_with O qa P g n env c = eval_with O qa' P g n env c) := fun es hes hq k c hm => by
      have := List.sizeOf_lt_of_mem hm
      simp only [ExprPair.ExprPair.sizeOf_spec] at this
      exact ⟨ih k (by omega) (silentP_mem hq k c hm).1, ih c (by omega) (silentP_mem hq k c hm).2⟩
    have hBE : ∀ es : List ExprPair, sizeOf es < s → silentP F C es = true → ∀ env acc,
        eval_bag_entries_with O qa P g n env acc es = eval_bag_entries_with O qa' P g n env acc es := fun es hes hq =>
      eval_bag_entries_with_congr es (hpair es hes hq)
    have hME : ∀ es : List ExprPair, sizeOf es < s → silentP F C es = true → ∀ env acc,
        eval_map_entries_with O qa P g n env acc es = eval_map_entries_with O qa' P g n env acc es := fun es hes hq =>
      eval_map_entries_with_congr es (hpair es hes hq)
    have hb : ∀ e : Expr, sizeOf e < s → silent F C e = true → ∀ env, eval_bool_with O qa P g n env e = eval_bool_with O qa' P g n env e :=
      fun e he hq => eval_bool_with_congr (ih e he hq)
    have hi : ∀ e : Expr, sizeOf e < s → silent F C e = true → ∀ env, eval_int_with O qa P g n env e = eval_int_with O qa' P g n env e :=
      fun e he hq => eval_int_with_congr (ih e he hq)
    have hr : ∀ e : Expr, sizeOf e < s → silent F C e = true → ∀ env, eval_rm_with O qa P g n env e = eval_rm_with O qa' P g n env e :=
      fun e he hq => eval_rm_with_congr (ih e he hq)
    have hst : ∀ e : Expr, sizeOf e < s → silent F C e = true → ∀ env,
        eval_string_with O qa P g n env e = eval_string_with O qa' P g n env e :=
      fun e he hq => eval_string_with_congr (ih e he hq)
    have hse : ∀ e : Expr, sizeOf e < s → silent F C e = true → ∀ env, eval_set_with O qa P g n env e = eval_set_with O qa' P g n env e :=
      fun e he hq => eval_set_with_congr (ih e he hq)
    have hbg : ∀ e : Expr, sizeOf e < s → silent F C e = true → ∀ env, eval_bag_with O qa P g n env e = eval_bag_with O qa' P g n env e :=
      fun e he hq => eval_bag_with_congr (ih e he hq)
    have he : ∀ e : Expr, sizeOf e < s → silent F C e = true → ∀ env, eval_with O qa P g n env e = eval_with O qa' P g n env e := ih
    cases e <;> simp at hs <;> simp only [silent, Bool.and_eq_true, Bool.false_eq_true] at hq <;>
      rw [eval_with, eval_with] <;>
      simp (disch := first | omega | simp only [hq]) only [he, hL, hA, hO, hBE, hME, hb, hi, hr, hst,
        hse, hbg, call_silent hP hpred, construct_silent hP hpred]

/-- A `silent` expression evaluates alike whatever the answers, in a program where the functions that
it calls are `silent`. -/
theorem eval_silent (hP : Silences F C P) {e : Expr} (he : silent F C e = true) (n : Int) (env : Env) :
    eval_with O qa P g n env e = eval_with O qa' P g n env e := by
  have key : ∀ (k : Nat) (n : Int), n.toNat ≤ k → ∀ e, silent F C e = true → ∀ env,
      eval_with O qa P g n env e = eval_with O qa' P g n env e := by
    intro k
    induction k with
    | zero => exact fun n hk => eval_silent_step hP fun hn => absurd hk (by omega)
    | succ k ih => exact fun n hk => eval_silent_step hP fun _ => ih (n - 1) (by omega)
  exact key _ n (Nat.le_refl _) e he env

open Classical in
/-- The truth of a `silent` predicate is well-founded in an environment where it has no value that is
a proposition. -/
theorem holds_silent_wf (hP : Silences F C P) {p : Expr} (hp : silent F C p = true) {env : Env}
    (hv : ∀ fuel t b, eval O P true fuel env p ≠ .Ok (.PropV t b)) : O.WF (.holds P env p) :=
  Oracle.WF.intro fun qa _ => by
    have key : ∀ (qa' : Question → Bool) (fuel : Int) (w : Value),
        (decide (eval O P true fuel env p = .Ok w) && value_holds_with O qa' P w) =
        (decide (eval O P true fuel env p = .Ok w) && value_holds O P w) := by
      intro qa' fuel w
      by_cases he : eval O P true fuel env p = .Ok w
      · cases w <;> first | rfl | exact absurd he (hv _ _ _)
      · simp [he]
    have hw : ∀ (qa' : Question → Bool) (fuel : Int),
        eval_with O qa' P true fuel env p = eval O P true fuel env p := fun qa' fuel => by
      rw [eval_silent (qa' := O.answer) hP hp, eval_with_answer_eq]
    simp only [Oracle.rhsWith, hw, key]

end

end Inox.Semantics
