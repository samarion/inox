/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.BoolInv

/-!
# Evaluations that assume no proposition

The evaluator of the proofs (`fevalA`) differs from that of the semantics (`eval`) only where it
goes through the assumption of a proposition (`PropAssume`), and so, without a graph, also where
it applies a closure or calls an uninterpreted function, whose bodies the program doesn't give.
An expression is held (`heldE B`) where its evaluation goes through none of these: it assumes no
proposition, applies no closure and calls no uninterpreted function, and the functions that it
calls are those of `B`. Its closures, quantifiers and propositions are values, which neither
evaluator reads. Where the functions of `B` have held bodies and the invariants of the sorts are
of `B` (`heldOk`), a held expression has in the evaluator of the proofs, without a graph and
whatever the truth of quantifiers, the value that it has in the semantics (`eval_held`).

So the invariants of the sorts have the same values in both evaluators (`invsHeld_of_heldOk`),
and so do the predicates of refinements that are held (`refHeld_of_heldOk`), whatever the values
that they are evaluated at.
-/

namespace Inox.Joined

open Inox.Semantics Inox.FMono

mutual
/-- The evaluation of the expression goes through no assumption of a proposition, no
application of a closure and no call of an uninterpreted function, and calls functions of `B`
only. -/
def heldE (B : List Id) : Expr → Bool
  | .Assume x0 x1 => heldE B x0 && heldE B x1
  | .Variable _ => true
  | .Let _ x1 x2 => heldE B x1 && heldE B x2
  | .Application _ _ => false
  | .Lambda _ _ => true
  | .Forall _ _ => true
  | .PropAnd _ | .PropOr _ | .PropImplies _ _ | .PropNot _ | .PropEquals _ _ | .PropIf _ _ _
  | .ExtEquals _ _ => true
  | .PropAssume _ _ => false
  | .UninterpretedCall _ _ _ => false
  | .Error => true
  | .FunctionInvocation f _ x2 => B.contains f && heldL B x2
  | .IfExpr x0 x1 x2 => heldE B x0 && heldE B x1 && heldE B x2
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
  | .ADT _ _ x2 => heldL B x2
  | .IsConstructor x0 _ => heldE B x0
  | .ADTSelector x0 _ => heldE B x0
  | .Equals x0 x1 => heldE B x0 && heldE B x1
  | .And x0 => heldL B x0
  | .Or x0 => heldL B x0
  | .Implies x0 x1 => heldE B x0 && heldE B x1
  | .Not x0 => heldE B x0
  | .StringConcat x0 x1 => heldE B x0 && heldE B x1
  | .SubString x0 x1 x2 => heldE B x0 && heldE B x1 && heldE B x2
  | .StringLength x0 => heldE B x0
  | .Plus x0 x1 => heldE B x0 && heldE B x1
  | .Minus x0 x1 => heldE B x0 && heldE B x1
  | .UMinus x0 => heldE B x0
  | .Times x0 x1 => heldE B x0 && heldE B x1
  | .Division x0 x1 => heldE B x0 && heldE B x1
  | .Remainder x0 x1 => heldE B x0 && heldE B x1
  | .Modulo x0 x1 => heldE B x0 && heldE B x1
  | .LessThan x0 x1 => heldE B x0 && heldE B x1
  | .GreaterThan x0 x1 => heldE B x0 && heldE B x1
  | .LessEquals x0 x1 => heldE B x0 && heldE B x1
  | .GreaterEquals x0 x1 => heldE B x0 && heldE B x1
  | .BVNot x0 => heldE B x0
  | .BVAnd x0 x1 => heldE B x0 && heldE B x1
  | .BVOr x0 x1 => heldE B x0 && heldE B x1
  | .BVXor x0 x1 => heldE B x0 && heldE B x1
  | .BVShiftLeft x0 x1 => heldE B x0 && heldE B x1
  | .BVAShiftRight x0 x1 => heldE B x0 && heldE B x1
  | .BVLShiftRight x0 x1 => heldE B x0 && heldE B x1
  | .BVNarrowingCast x0 _ => heldE B x0
  | .BVWideningCast x0 _ => heldE B x0
  | .BVUnsignedToSigned x0 => heldE B x0
  | .BVSignedToUnsigned x0 => heldE B x0
  | .BVToInt x0 => heldE B x0
  | .IntToBV _ _ x2 => heldE B x2
  | .FPEquals x0 x1 => heldE B x0 && heldE B x1
  | .FPAdd x0 x1 x2 => heldE B x0 && heldE B x1 && heldE B x2
  | .FPSub x0 x1 x2 => heldE B x0 && heldE B x1 && heldE B x2
  | .FPUMinus x0 => heldE B x0
  | .FPFMA x0 x1 x2 x3 => heldE B x0 && heldE B x1 && heldE B x2 && heldE B x3
  | .FPMul x0 x1 x2 => heldE B x0 && heldE B x1 && heldE B x2
  | .FPDiv x0 x1 x2 => heldE B x0 && heldE B x1 && heldE B x2
  | .FPAbs x0 => heldE B x0
  | .FPMax x0 x1 => heldE B x0 && heldE B x1
  | .FPMin x0 x1 => heldE B x0 && heldE B x1
  | .FPRound x0 x1 => heldE B x0 && heldE B x1
  | .Sqrt x0 x1 => heldE B x0 && heldE B x1
  | .FPCast _ _ x2 x3 => heldE B x2 && heldE B x3
  | .FPFromBinary _ _ x2 => heldE B x2
  | .FPToBV _ _ x2 x3 => heldE B x2 && heldE B x3
  | .FPToReal x0 => heldE B x0
  | .FPLessThan x0 x1 => heldE B x0 && heldE B x1
  | .FPGreaterThan x0 x1 => heldE B x0 && heldE B x1
  | .FPLessEquals x0 x1 => heldE B x0 && heldE B x1
  | .FPGreaterEquals x0 x1 => heldE B x0 && heldE B x1
  | .FPIsZero x0 => heldE B x0
  | .FPIsInfinite x0 => heldE B x0
  | .FPIsNaN x0 => heldE B x0
  | .FPIsNegative x0 => heldE B x0
  | .FPIsPositive x0 => heldE B x0
  | .FPIsNormal x0 => heldE B x0
  | .FPIsSubnormal x0 => heldE B x0
  | .Tuple x0 => heldL B x0
  | .TupleSelect x0 _ => heldE B x0
  | .FiniteSet x0 _ => heldL B x0
  | .SetAdd x0 x1 => heldE B x0 && heldE B x1
  | .ElementOfSet x0 x1 => heldE B x0 && heldE B x1
  | .SubsetOf x0 x1 => heldE B x0 && heldE B x1
  | .SetIntersection x0 x1 => heldE B x0 && heldE B x1
  | .SetUnion x0 x1 => heldE B x0 && heldE B x1
  | .SetDifference x0 x1 => heldE B x0 && heldE B x1
  | .FiniteBag x0 _ => heldP B x0
  | .BagAdd x0 x1 => heldE B x0 && heldE B x1
  | .MultiplicityInBag x0 x1 => heldE B x0 && heldE B x1
  | .BagIntersection x0 x1 => heldE B x0 && heldE B x1
  | .BagUnion x0 x1 => heldE B x0 && heldE B x1
  | .BagDifference x0 x1 => heldE B x0 && heldE B x1
  | .FiniteMap x0 x1 _ _ => heldP B x0 && heldE B x1
  | .MapApply x0 x1 => heldE B x0 && heldE B x1
  | .MapUpdated x0 x1 x2 => heldE B x0 && heldE B x1 && heldE B x2
  | .MapMerge x0 x1 x2 => heldE B x0 && heldE B x1 && heldE B x2
/-- The expressions are held. -/
def heldL (B : List Id) : List Expr → Bool
  | [] => true
  | e :: es => heldE B e && heldL B es
/-- The pairs of expressions are held. -/
def heldP (B : List Id) : List ExprPair → Bool
  | [] => true
  | .ExprPair a b :: es => heldE B a && heldE B b && heldP B es
end

theorem heldL_mem {B : List Id} : ∀ {es : List Expr} {a : Expr}, heldL B es = true → a ∈ es →
    heldE B a = true
  | e :: es, a, h, hm => by
    simp only [heldL, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact heldL_mem h.2 hm

theorem heldP_mem {B : List Id} : ∀ {es : List ExprPair} {a b : Expr}, heldP B es = true →
    ExprPair.ExprPair a b ∈ es → heldE B a = true ∧ heldE B b = true
  | .ExprPair a' b' :: es, a, b, h, hm => by
    simp only [heldP, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with he | hm
    · cases he; exact ⟨h.1.1, h.1.2⟩
    · exact heldP_mem h.2 hm

/-- The functions of `B` have held bodies. -/
def heldFuns (fs : List FunDef) (B : List Id) : Bool :=
  B.all fun f => match lookup_fun fs f with
    | .Ok (.FunDef _ _ _ body) => heldE B body
    | _ => true

/-- The functions of `B` whose bodies are held, with the functions of `B`. -/
def heldStep (fs : List FunDef) (B : List Id) : List Id :=
  B.filter fun f => match lookup_fun fs f with
    | .Ok (.FunDef _ _ _ body) => heldE B body
    | _ => true

/-- `heldStep` `n` times. -/
def heldIter (fs : List FunDef) : Nat → List Id → List Id
  | 0, B => B
  | n + 1, B => heldIter fs n (heldStep fs B)

/-- The functions of the program that are held, as far as `heldStep` finds them: those whose
bodies are held, with the functions that remain. -/
def heldSet (fs : List FunDef) : List Id :=
  heldIter fs (fs.length + 1) (fs.map fun | .FunDef f _ _ _ => f)

/-- The functions of `heldSet` have held bodies, and the invariants of the sorts are among
them. -/
def heldOk (fs : List FunDef) (ss : List ADTSort) : Bool :=
  heldFuns fs (heldSet fs) && (invNames ss).all (heldSet fs).contains

section
variable {A : Asm} {O : Oracle} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes} {B : List Id} {n : Int}

local notation "P" => Program.Program fs cs ss is eqs ft
local notation "F" => fevalA A noGraph O P n

theorem held_body (hB : heldFuns fs B = true) {f g : Id} {tps ps} {body : Expr} (hf : B.contains f = true) (hl : lookup_fun fs f = .Ok (.FunDef g tps ps body)) :
    heldE B body = true := by
  have := List.all_eq_true.mp hB f (List.contains_iff_mem.mp hf)
  simpa [hl] using this

theorem bool_held {env : Env} {e : Expr} (h : Sub (eval O P n env e) (F env e)) :
    Sub (eval_bool O P n env e) (feval_boolA A noGraph O P n env e) := by
  rw [feval_boolA, eval_bool]; sub_step h; exact Sub.refl _

theorem set_held {env : Env} {e : Expr} (h : Sub (eval O P n env e) (F env e)) :
    Sub (eval_set O P n env e) (feval_setA A noGraph O P n env e) := by
  rw [feval_setA, eval_set]; sub_step h; exact Sub.refl _

theorem int_held {env : Env} {e : Expr} (h : Sub (eval O P n env e) (F env e)) :
    Sub (eval_int O P n env e) (feval_intA A noGraph O P n env e) := by
  rw [feval_intA, eval_int]; sub_step h; exact Sub.refl _

theorem rm_held {env : Env} {e : Expr} (h : Sub (eval O P n env e) (F env e)) :
    Sub (eval_rm O P n env e) (feval_rmA A noGraph O P n env e) := by
  rw [feval_rmA, eval_rm]; sub_step h; exact Sub.refl _

theorem string_held {env : Env} {e : Expr} (h : Sub (eval O P n env e) (F env e)) :
    Sub (eval_string O P n env e) (feval_stringA A noGraph O P n env e) := by
  rw [feval_stringA, eval_string]; sub_step h; exact Sub.refl _

theorem bag_held {env : Env} {e : Expr} (h : Sub (eval O P n env e) (F env e)) :
    Sub (eval_bag O P n env e) (feval_bagA A noGraph O P n env e) := by
  rw [feval_bagA, eval_bag]; sub_step h; exact Sub.refl _

theorem list_held {env : Env} {es : List Expr}
    (h : ∀ a ∈ es, Sub (eval O P n env a) (F env a)) :
    Sub (eval_list O P n env es) (feval_listA A noGraph O P n env es) := by
  induction es with
  | nil => rw [feval_listA, eval_list]; exact Sub.refl _
  | cons e rest ih =>
    rw [feval_listA, eval_list]
    sub_step (h e List.mem_cons_self)
    sub_step (ih fun a ha => h a (List.mem_cons_of_mem _ ha))
    exact Sub.refl _

theorem and_held {env : Env} {es : List Expr} (h : ∀ a ∈ es, Sub (eval O P n env a) (F env a)) :
    Sub (eval_and O P n env es) (feval_andA A noGraph O P n env es) := by
  induction es with
  | nil => rw [feval_andA, eval_and]; exact Sub.refl _
  | cons e rest ih =>
    rw [feval_andA, eval_and]
    sub_step (bool_held (h e List.mem_cons_self))
    split
    · exact ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    · exact Sub.refl _

theorem or_held {env : Env} {es : List Expr} (h : ∀ a ∈ es, Sub (eval O P n env a) (F env a)) :
    Sub (eval_or O P n env es) (feval_orA A noGraph O P n env es) := by
  induction es with
  | nil => rw [feval_orA, eval_or]; exact Sub.refl _
  | cons e rest ih =>
    rw [feval_orA, eval_or]
    sub_step (bool_held (h e List.mem_cons_self))
    split
    · exact Sub.refl _
    · exact ih fun a ha => h a (List.mem_cons_of_mem _ ha)

theorem bag_entries_held {env : Env} :
    ∀ {es : List ExprPair} (acc : List BagEntry),
      (∀ k c, ExprPair.ExprPair k c ∈ es →
        Sub (eval O P n env k) (F env k) ∧ Sub (eval O P n env c) (F env c)) →
      Sub (eval_bag_entries O P n env acc es) (feval_bag_entriesA A noGraph O P n env acc es)
  | [], acc, _ => by rw [feval_bag_entriesA, eval_bag_entries]; exact Sub.refl _
  | .ExprPair k c :: rest, acc, h => by
    rw [feval_bag_entriesA, eval_bag_entries]
    have h1 := h k c List.mem_cons_self
    sub_step h1.1
    sub_step (int_held h1.2)
    sub_step (Sub.refl _)
    exact bag_entries_held _ fun k c hm => h k c (List.mem_cons_of_mem _ hm)

theorem map_entries_held {env : Env} :
    ∀ {es : List ExprPair} (acc : List MapEntry),
      (∀ k c, ExprPair.ExprPair k c ∈ es →
        Sub (eval O P n env k) (F env k) ∧ Sub (eval O P n env c) (F env c)) →
      Sub (eval_map_entries O P n env acc es) (feval_map_entriesA A noGraph O P n env acc es)
  | [], acc, _ => by rw [feval_map_entriesA, eval_map_entries]; exact Sub.refl _
  | .ExprPair k c :: rest, acc, h => by
    rw [feval_map_entriesA, eval_map_entries]
    have h1 := h k c List.mem_cons_self
    sub_step h1.1
    sub_step h1.2
    sub_step (Sub.refl _)
    exact map_entries_held _ fun k c hm => h k c (List.mem_cons_of_mem _ hm)

theorem call_held_of (hB : heldFuns fs B = true)
    (hpred : 0 < n → ∀ e env, heldE B e = true →
      Sub (eval O P (n - 1) env e) (fevalA A noGraph O P (n - 1) env e))
    (f : Id) (hf : B.contains f = true) (tps tenv vs) :
    Sub (call O P n f tps tenv vs) (fcallA A noGraph O P n f tps tenv vs) := by
  by_cases h0 : n ≤ 0
  · rw [call, dite_eq_left_of_eq_true (eq_true h0)]; exact Sub.oof _
  rw [fcallA, call, dite_eq_right_of_eq_false (eq_false h0),
    dite_eq_right_of_eq_false (eq_false h0)]
  dsimp only
  cases hl : lookup_fun fs f with
  | Ok fd =>
    obtain ⟨g, tparams, params, body⟩ := fd
    dsimp only
    cases hb : bind_all params vs with
    | Ok bs => exact hpred (by omega) _ _ (held_body hB hf hl)
    | Stuck => exact Sub.stuck _
    | OutOfFuel => exact Sub.oof _
  | Stuck => exact Sub.stuck _
  | OutOfFuel => exact Sub.oof _

theorem construct_held (hI : (invNames ss).all B.contains = true)
    (hcall : ∀ f, B.contains f = true → ∀ tps tenv vs,
      Sub (call O P n f tps tenv vs) (fcallA A noGraph O P n f tps tenv vs))
    (env : Env) (c : Id) (tps : List Ty) (vs : List Value) :
    Sub (construct O P n env c tps vs) (fconstructA A noGraph O P n env c tps vs) := by
  rw [fconstructA, construct]
  dsimp only
  cases lookup_ctor cs c with
  | Ok k =>
    obtain ⟨_, s, _⟩ := k
    dsimp only
    cases hs : lookup_sort ss s with
    | Ok srt =>
      obtain ⟨s0, tps0, inv, eq⟩ := srt
      cases inv with
      | none => exact Sub.refl _
      | some inv =>
        dsimp only
        have hm : B.contains inv = true :=
          List.all_eq_true.mp hI inv (lookup_sort_inv hs)
        sub_step (hcall inv hm _ _ _)
        exact Sub.refl _
    | Stuck => exact Sub.stuck _
    | OutOfFuel => exact Sub.oof _
  | Stuck => exact Sub.stuck _
  | OutOfFuel => exact Sub.oof _

set_option hygiene false in
/-- One step of the proof of `eval_held`: the subexpressions are smaller than `s`. -/
macro "held_auto" : tactic => `(tactic| repeat' (first
  | exact Sub.refl _
  | exact Sub.stuck _
  | exact Sub.oof _
  | exact ih _ (by omega) (by simp only [he]) _
  | exact hcall _ (by simp only [he]) _ _ _
  | exact and_held fun a ha =>
      ih a (by have := List.sizeOf_lt_of_mem ha; omega) (heldL_mem (by simp only [he]) ha) _
  | exact or_held fun a ha =>
      ih a (by have := List.sizeOf_lt_of_mem ha; omega) (heldL_mem (by simp only [he]) ha) _
  | sub_step (ih _ (by omega) (by simp only [he]) _)
  | sub_step (bool_held (ih _ (by omega) (by simp only [he]) _))
  | sub_step (int_held (ih _ (by omega) (by simp only [he]) _))
  | sub_step (set_held (ih _ (by omega) (by simp only [he]) _))
  | sub_step (bag_held (ih _ (by omega) (by simp only [he]) _))
  | sub_step (rm_held (ih _ (by omega) (by simp only [he]) _))
  | sub_step (string_held (ih _ (by omega) (by simp only [he]) _))
  | sub_step (list_held fun a ha =>
      ih a (by have := List.sizeOf_lt_of_mem ha; omega) (heldL_mem (by simp only [he]) ha) _)
  | sub_step (bag_entries_held _ fun k c hm => by
      have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
      have h2 := heldP_mem (B := B) (by simp only [he]) hm
      exact ⟨ih k (by omega) h2.1 _, ih c (by omega) h2.2 _⟩)
  | sub_step (map_entries_held _ fun k c hm => by
      have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
      have h2 := heldP_mem (B := B) (by simp only [he]) hm
      exact ⟨ih k (by omega) h2.1 _, ih c (by omega) h2.2 _⟩)
  | sub_step (hcall _ (by simp only [he]) _ _ _)
  | exact construct_held hI hcall _ _ _ _
  | sub_step (construct_held hI hcall _ _ _ _)
  | (split <;> rename_i heq <;> (try rw [heq]) <;> try dsimp only)
  | (exfalso; omega)))

set_option maxHeartbeats 1000000 in
theorem eval_held_step (hB : heldFuns fs B = true) (hI : (invNames ss).all B.contains = true)
    (hpred : 0 < n → ∀ e env, heldE B e = true →
      Sub (eval O P (n - 1) env e) (fevalA A noGraph O P (n - 1) env e)) :
    ∀ e env, heldE B e = true → Sub (eval O P n env e) (F env e) := by
  have hcall := call_held_of hB hpred
  suffices h : ∀ s, ∀ e : Expr, sizeOf e < s → heldE B e = true → ∀ env,
      Sub (eval O P n env e) (F env e) from
    fun e env he => h _ e (Nat.lt_succ_self _) he env
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs he env
    cases e <;> (try simp at hs) <;> simp only [heldE, Bool.and_eq_true] at he <;>
      (try exact absurd he Bool.false_ne_true) <;> rw [eval, fevalA] <;> held_auto

end

theorem eval_held_k {A : Asm} {O : Oracle} {fs cs ss is eqs ft} {B : List Id}
    (hB : heldFuns fs B = true) (hI : (invNames ss).all B.contains = true) :
    ∀ k : Nat, ∀ n : Int, n.toNat ≤ k → ∀ e env, heldE B e = true →
      Sub (eval O (.Program fs cs ss is eqs ft) n env e)
        (fevalA A noGraph O (.Program fs cs ss is eqs ft) n env e)
  | 0 => fun _ hn => eval_held_step hB hI fun h => absurd h (by omega)
  | k + 1 => fun _ hn => eval_held_step hB hI fun _ => eval_held_k hB hI k _ (by omega)

/-- A held expression has, in the evaluator of the proofs without a graph and whatever the truth
of quantifiers, the value that it has in the semantics, where the functions that it may call
have held bodies and the invariants of the sorts are among them. -/
theorem eval_held {A : Asm} {O : Oracle} {fs cs ss is eqs ft} {B : List Id}
    (hB : heldFuns fs B = true) (hI : (invNames ss).all B.contains = true) {n : Int} {env : Env}
    {e : Expr} (he : heldE B e = true) {v : Value}
    (h : eval O (.Program fs cs ss is eqs ft) n env e = .Ok v) :
    fevalA A noGraph O (.Program fs cs ss is eqs ft) n env e = .Ok v :=
  eval_held_k hB hI _ n (Nat.le_refl _) e env he v h

/-- A call of a function of `B` has the same value in both evaluators. -/
theorem call_held {A : Asm} {O : Oracle} {fs cs ss is eqs ft} {B : List Id}
    (hB : heldFuns fs B = true) (hI : (invNames ss).all B.contains = true) {n : Int} {f : Id}
    (hf : B.contains f = true) {tps : List Ty} {tenv : List TypeBinding} {vs : List Value}
    {v : Value} (h : call O (.Program fs cs ss is eqs ft) n f tps tenv vs = .Ok v) :
    fcallA A noGraph O (.Program fs cs ss is eqs ft) n f tps tenv vs = .Ok v :=
  call_held_of hB (fun _ _ _ he _ h => eval_held hB hI he h) f hf tps tenv vs v h

/-- Where `heldOk` holds of the functions and the sorts of a program, the invariants of its
sorts have the same values in both evaluators, at any values. -/
theorem invsHeld_of_heldOk {O : Oracle} {fs cs ss is eqs ft} (h : heldOk fs ss = true) :
    InvsHeld O (.Program fs cs ss is eqs ft) := by
  simp only [heldOk, Bool.and_eq_true] at h
  intro s s0 tps f eq hs fuel targs tenv vs r hc
  exact call_held h.1 h.2 (List.all_eq_true.mp h.2 f (lookup_sort_inv hs)) hc

/-- Where `heldOk` holds of the functions and the sorts of a program, a predicate of a refinement
that is held has the same values in both evaluators, at any value and in any environment. -/
theorem refHeld_of_heldOk {O : Oracle} {fs cs ss is eqs ft} (h : heldOk fs ss = true)
    {p : Expr} (hp : heldE (heldSet fs) p = true) {E : Env} {fuel : Int} {w : Value}
    (he : eval O (.Program fs cs ss is eqs ft) fuel E p = .Ok w) :
    feval noGraph O (.Program fs cs ss is eqs ft) fuel E p = .Ok w := by
  simp only [heldOk, Bool.and_eq_true] at h
  exact eval_held h.1 h.2 hp he

end Inox.Joined

namespace Inox.Joined

open Inox.Semantics

/-- `RefsHeld` holds of no program: the predicate `assume (∀ x : Int. false) in true` of a
refinement of the integers evaluates to `true` in the semantics, which goes through the
assumption, so that `0` has the refinement, and the evaluator of the proofs is stuck on it, since
the quantifier fails. The theorems that assume `RefsHeld` hold of the predicates of refinements
that they read, which are held (`refHeld_of_heldOk`) where the input's are. -/
theorem not_refsHeld {O : Oracle} (hO : O.Sound) (P : Program) : ¬ RefsHeld O P := by
  intro h
  let x : Id := "x"
  let q : Expr := .Forall [.Param x .IntegerType] (.BooleanLiteral false)
  let p : Expr := .PropAssume q (.BooleanLiteral true)
  let E : Env := .Env [] []
  have hev : eval O P 1 (env_bind E x (.IntV 0)) p = .Ok (.BoolV true) := by
    simp [p, eval]
  have hpw : ∀ env vs, O.WF (.params_have_types P env vs [.Param x .IntegerType]) := by
    intro env vs
    match vs with
    | [] => wf_leaf
    | v :: rest =>
      exact Oracle.WF.params_cons (by wf_leaf) (by cases rest <;> wf_leaf)
  have hhw : O.WF (.holds P (env_bind E x (.IntV 0)) p) :=
    Oracle.WF.intro fun qa _ => by
      simp only [Oracle.rhsWith]
      rw [decide_eq_decide]
      constructor <;> intro _ <;> exact ⟨1, .BoolV true, by simp [hev, value_holds_with]⟩
  have hiw : O.Det (.has_type P E (.IntV 0) .IntegerType) true := Oracle.Det.leaf fun _ _ => rfl
  have htw : O.WF (.has_type P E (.IntV 0) (.RefinementType x .IntegerType p)) :=
    wf_refinement hiw fun _ => hhw
  have ht : O.has_type P E (.IntV 0) (.RefinementType x .IntegerType p) = true := by
    rw [hO.has_type _ _ _ _ htw, Bool.and_eq_true]
    refine ⟨hO.det hiw, ?_⟩
    rw [hO.holds _ _ _ hhw]
    simp only [decide_eq_true_eq]
    exact ⟨1, .BoolV true, by simp [hev, value_holds]⟩
  have hf := h E x .IntegerType p (.IntV 0) ht 1 _ hev
  have hq : asmC noGraph O P (env_bind E x (.IntV 0)) [.Param x .IntegerType]
      (.BooleanLiteral false) = some false :=
    Inox.FMono.asmC_false hO (hpw _) ⟨[.IntV 0], by
      rw [hO.params_have_types _ _ _ _ (hpw _ _)]
      simp (disch := wf_leaf) [hO.has_type, hO.params_have_types],
      1, by simp [E, env_bind, finstanceA, fevalA, bind_all, param_ids]⟩
  rw [Inox.FMono.feval_assume_forall, hq] at hf
  cases hf

end Inox.Joined

