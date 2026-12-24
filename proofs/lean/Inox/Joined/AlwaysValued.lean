/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ArgSteps
public import Inox.Joined.Never
public import Inox.Joined.TypedEval
public import Inox.Joined.TypeOfBridge
public import Inox.Joined.FoEq
public import Inox.Joined.CollTotal
public import Inox.Joined.TotalOps
public import Inox.MonoAll
public import Inox.Lowered.Mk
public import Inox.Joined.ShTy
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
# Expressions that always have a value

`valued fs cs ss GT n σ F Γ e` checks that the expression `e` has a value, in a program of the
functions `fs`, the constructors `cs` and the sorts `ss`, wherever its free variables have values
of their types in `Γ`, and the function values of the variables of `F` have values at every
argument of the types that `F` gives (`valued_sound`): it assumes nothing, it divides integers and
reals by literals only, the elements of its sets and bags and the keys of its maps are of first-order
types (`foTy`), it selects only fields that every constructor has, it applies only the variables of
`F` and lambdas, and it calls only functions whose bodies are themselves so, within `n` of its
nested expressions and calls. The operands are of the types that their operation takes, as `tcE`
finds them.

`valuedS` also takes variables `S` whose values have their types for the semantics (`TysV`), in a
program of total functions, and accepts the applications that `hasTyE` gives a type: of expressions of
types of functions for the semantics to arguments of the types of their parameters, curried ones
too (`hasTyE_sound`). `valued` is `valuedS` without such variables.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

/-- The types of sums, differences, products and opposites. -/
def numTy : Ty → Bool
  | .IntegerType | .RealType | .BVType _ _ => true
  | _ => false

/-- The types of operands that are ordered. -/
def ordTy : Ty → Bool
  | .IntegerType | .RealType | .BVType _ _ | .CharType => true
  | _ => false

/-- Both are one type, of `f`. -/
def bothTy (f : Ty → Bool) (a b : Option Ty) : Bool :=
  match a, b with
  | some T, some U => ebeq T U && f T
  | _, _ => false

/-- The types of bit-vectors. -/
def bvTy : Ty → Bool
  | .BVType _ _ => true
  | _ => false

/-- The types of floating-point numbers. -/
def fpTy : Ty → Bool
  | .FPType _ _ => true
  | _ => false

/-- The types of the values that are cast to floating-point numbers. -/
def castTy : Ty → Bool
  | .FPType _ _ | .BVType _ _ | .RealType => true
  | _ => false

/-- The type is one of sets or bags of elements, or of maps of keys, of `f`. -/
def collArg (f : Ty → Bool) : Option Ty → Bool
  | some (.SetType T) | some (.BagType T) | some (.MapType T _) => f T
  | _ => false

/-- The sort of the constructor `c` has no invariant. -/
def plainCtor (cs : List Constructor) (ss : List ADTSort) (c : Id) : Bool :=
  match lookup_ctor cs c with
  | .Ok (.Constructor _ s _) => match lookup_sort ss s with
    | .Ok (.Sort _ _ none _) => true
    | _ => false
  | _ => false

/-- Every constructor of the sort `s` has the field `f`. -/
def everyField (cs : List Constructor) (s f : Id) : Bool :=
  cs.all fun | .Constructor _ s' fs => s' != s || fs.any fun | .Param g _ => g == f

/-- The type that `tcE` gives `e`, where it is of `shTy` and `b`, that `e` has a value, holds: the
semantics then gives the value this type. -/
def shOf (cs : List Constructor) (ss : List ADTSort) (GT : List (Callee × List Ty × List Ty × Ty))
    (σ Γ : List (Id × Ty)) (e : Expr) (b : Bool) : Option Ty :=
  match tcE cs ss GT σ Γ e with
  | some T => if shTy ss (shSorts cs ss) (fun _ => true) T && b then some T else none
  | none => none

mutual
/-- The expression has a value, as found within `n` of its nested expressions and calls, where the
variables of `S` have values of their types for the semantics. -/
def valuedS (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (GT : List (Callee × List Ty × List Ty × Ty)) :
    Nat → List (Id × Ty) → List (Id × Ty) → List (Id × List Ty) → List (Id × Ty) → Expr → Bool
  | 0, _, _, _, _, _ => false
  | n + 1, σ, S, F, Γ, e =>
    let ty := tcE cs ss GT σ Γ
    let V := valuedS fs cs ss GT n σ S F Γ
    let coll := fun a => collArg (foTy ss (foSorts cs ss)) (ty a)
    match e with
    | .IntegerLiteral _ | .BooleanLiteral _ | .UnitLiteral | .CharLiteral _ | .StringLiteral _
    | .BVLiteral _ _ _ | .FPLiteral _ _ _ | .Lambda _ _ | .RoundNearestTiesToEven
    | .RoundNearestTiesToAway | .RoundTowardPositive | .RoundTowardNegative | .RoundTowardZero => true
    | .FractionLiteral _ d => d != 0
    | .Variable x => (ibVarTy Γ x).isSome
    | .Let y v b => V v && match ty v with
      | some T => valuedS fs cs ss GT n σ (S.filter (·.1 != y)) (F.filter (·.1 != y)) ((y, T) :: Γ) b
      | none => false
    | .IfExpr c t f => isTy .BooleanType (ty c) && V c && V t && V f
    | .And es | .Or es => es.all fun a => isTy .BooleanType (ty a) && V a
    | .Implies a b => isTy .BooleanType (ty a) && isTy .BooleanType (ty b) && V a && V b
    | .Not a => isTy .BooleanType (ty a) && V a
    | .Equals a b => bothTy (foTy ss (foSorts cs ss)) (ty a) (ty b) && V a && V b
    | .Plus a b | .Minus a b | .Times a b => bothTy numTy (ty a) (ty b) && V a && V b
    | .UMinus a => bothTy numTy (ty a) (ty a) && V a
    | .Division a b => (bothTy bvTy (ty a) (ty b) || nzLit b && bothTy numTy (ty a) (ty b)) && V a && V b
    | .Remainder a b | .Modulo a b =>
      (bothTy bvTy (ty a) (ty b) || nzLit b && bothTy (ebeq .IntegerType) (ty a) (ty b)) && V a && V b
    | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b | .BVAShiftRight a b
    | .BVLShiftRight a b => bothTy bvTy (ty a) (ty b) && V a && V b
    | .BVNot a | .BVNarrowingCast a _ | .BVWideningCast a _ | .BVToInt a =>
      bothTy bvTy (ty a) (ty a) && V a
    | .BVUnsignedToSigned a => bothTy (fun | .BVType s _ => !s | _ => false) (ty a) (ty a) && V a
    | .BVSignedToUnsigned a => bothTy (fun | .BVType s _ => s | _ => false) (ty a) (ty a) && V a
    | .IntToBV _ _ a => isTy .IntegerType (ty a) && V a
    | .FPAdd r a b | .FPSub r a b | .FPMul r a b | .FPDiv r a b =>
      isTy .RoundingModeType (ty r) && V r && (bothTy fpTy (ty a) (ty b) && V a && V b)
    | .FPFMA r a b c => isTy .RoundingModeType (ty r) && V r && (bothTy fpTy (ty a) (ty b) && V a && V b) &&
      (bothTy fpTy (ty a) (ty c) && V a && V c)
    | .FPMax a b | .FPMin a b | .FPEquals a b | .FPLessThan a b | .FPGreaterThan a b
    | .FPLessEquals a b | .FPGreaterEquals a b => bothTy fpTy (ty a) (ty b) && V a && V b
    | .FPUMinus a | .FPAbs a | .FPIsZero a | .FPIsInfinite a | .FPIsNaN a | .FPIsNegative a
    | .FPIsPositive a | .FPIsNormal a | .FPIsSubnormal a => bothTy fpTy (ty a) (ty a) && V a
    | .FPRound r a | .Sqrt r a =>
      isTy .RoundingModeType (ty r) && V r && (bothTy fpTy (ty a) (ty a) && V a)
    | .FPCast _ _ r a => isTy .RoundingModeType (ty r) && V r && (bothTy castTy (ty a) (ty a) && V a)
    | .SubString a b c => isTy .StringType (ty a) && isTy .IntegerType (ty b) &&
      isTy .IntegerType (ty c) && V a && V b && V c
    | .FiniteSet es _ => coll e && es.all V
    | .SetAdd a b | .SubsetOf a b | .SetIntersection a b | .SetUnion a b | .SetDifference a b
    | .BagAdd a b | .BagIntersection a b | .BagUnion a b | .BagDifference a b | .MapApply a b =>
      (ty e).isSome && coll a && V a && V b
    | .ElementOfSet a b | .MultiplicityInBag a b => (ty e).isSome && coll b && V a && V b
    | .FiniteBag es _ => coll e && es.all fun | .ExprPair k v => V k && V v
    | .FiniteMap es d _ _ => coll e && V d && es.all fun | .ExprPair k v => V k && V v
    | .MapUpdated a b c | .MapMerge a b c => (ty e).isSome && coll a && V a && V b && V c
    | .LessThan a b | .LessEquals a b | .GreaterThan a b | .GreaterEquals a b =>
      bothTy ordTy (ty a) (ty b) && V a && V b
    | .StringLength a => isTy .StringType (ty a) && V a
    | .StringConcat a b => isTy .StringType (ty a) && isTy .StringType (ty b) && V a && V b
    | .Tuple es => es.all V && (tcL cs ss GT σ Γ es).isSome
    | .TupleSelect a _ => (ty e).isSome && V a
    | .ADT c _ es => plainCtor cs ss c && es.all V && (tcL cs ss GT σ Γ es).isSome
    | .IsConstructor a _ => (ty e).isSome && V a
    | .ADTSelector a f => V a && match ty a with
      | some (.ADTType s _) => everyField cs s f
      | _ => false
    | .Application f es => (hasTyE fs cs ss GT n σ S F Γ e).isSome || es.all V && match tcL cs ss GT σ Γ es with
      | some As => match f with
        | .Variable x => match F.lookup x with
          | some Ts => (ibVarTy Γ x).isSome && ebeqs As Ts
          | none => false
        | .Lambda ps b => (param_ids ps).length == As.length &&
          (ty e).isSome &&
          valuedS fs cs ss GT n σ
            ((S.filter fun p => occurs_free p.1 (.Lambda ps b)).filter fun p => !mem_id p.1 (param_ids ps))
            (F.filter fun p => !mem_id p.1 (param_ids ps)) ((param_ids ps).zip As ++ Γ) b
        | _ => false
      | none => false
    | .FunctionInvocation f [] es => es.all V && match tcL cs ss GT σ Γ es with
      | some As => match lookup_fun fs f with
        | .Ok (.FunDef _ [] xs _ _ b) => xs.length == As.length && valuedS fs cs ss GT n [] [] [] (xs.zip As) b
        | _ => false
      | none => false
    | _ => false

/-- A type that the semantics gives the value of the expression, as found within `n` of its nested
expressions, where the variables of `S` have values of their types: the variables of `S`, the
applications of expressions of types of functions to arguments of the types of their parameters,
curried ones too, lets and conditionals of such, and the expressions of `valuedS` of types of
`shTy`. None where `S` is empty. -/
def hasTyE (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (GT : List (Callee × List Ty × List Ty × Ty)) :
    Nat → List (Id × Ty) → List (Id × Ty) → List (Id × List Ty) → List (Id × Ty) → Expr → Option Ty
  | 0, _, _, _, _, _ => none
  | n + 1, σ, S, F, Γ, e =>
    if S.isEmpty then none else
    match e with
    | .Variable x => match S.lookup x with
      | some T => some T
      | none => shOf cs ss GT σ Γ e (valuedS fs cs ss GT n σ S F Γ e)
    | .Application f es =>
      match hasTyE fs cs ss GT n σ S F Γ f, es.mapM (hasTyE fs cs ss GT n σ S F Γ) with
      | some (.FunctionType Ts U), some As =>
        if ebeqs As Ts then some U else shOf cs ss GT σ Γ e (valuedS fs cs ss GT n σ S F Γ e)
      | _, _ => shOf cs ss GT σ Γ e (valuedS fs cs ss GT n σ S F Γ e)
    | .Let y v b => match hasTyE fs cs ss GT n σ S F Γ v, tcE cs ss GT σ Γ v with
      | some T, some Tc =>
        match hasTyE fs cs ss GT n σ ((y, T) :: S.filter (·.1 != y)) (F.filter (·.1 != y)) ((y, Tc) :: Γ) b with
        | some U => some U
        | none => shOf cs ss GT σ Γ e (valuedS fs cs ss GT n σ S F Γ e)
      | _, _ => shOf cs ss GT σ Γ e (valuedS fs cs ss GT n σ S F Γ e)
    | .IfExpr c t f =>
      if isTy .BooleanType (tcE cs ss GT σ Γ c) && valuedS fs cs ss GT n σ S F Γ c then
        match hasTyE fs cs ss GT n σ S F Γ t, hasTyE fs cs ss GT n σ S F Γ f with
        | some T, some U => if ebeq T U then some T else shOf cs ss GT σ Γ e (valuedS fs cs ss GT n σ S F Γ e)
        | _, _ => shOf cs ss GT σ Γ e (valuedS fs cs ss GT n σ S F Γ e)
      else shOf cs ss GT σ Γ e (valuedS fs cs ss GT n σ S F Γ e)
    | _ => shOf cs ss GT σ Γ e (valuedS fs cs ss GT n σ S F Γ e)
end

/-- The expression has a value, as found within `n` of its nested expressions and calls (`valuedS`
without variables of semantic types). -/
def valued (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort)
    (GT : List (Callee × List Ty × List Ty × Ty)) (n : Nat) (σ : List (Id × Ty))
    (F : List (Id × List Ty)) (Γ : List (Id × Ty)) (e : Expr) : Bool :=
  valuedS fs cs ss GT n σ [] F Γ e

variable {A : Ask} {O : Oracle} {P : Program}

/-- The function values of the variables of `F` have values at every argument of the types that `F`
gives. -/
def FunsV (A : Ask) (O : Oracle) (P : Program) (F : List (Id × List Ty)) (vs : List Binding) : Prop :=
  ∀ f Ts w, F.lookup f = some Ts → lookup_var vs f = .Ok w →
    ∀ xs, TCVLA A P Ts xs → ∃ r, Has O P w xs r

theorem eval_up (hO : EvalOk O P) {m k : Int} {env : Env} {e : Expr} {v : Value} (hm : m ≤ k)
    (h : eval O P true m env e = .Ok v) : eval O P true k env e = .Ok v :=
  (hO.eval hm e env).ok h

theorem up_list (hO : EvalOk O P) {m k : Int} {env : Env} (hm : m ≤ k) (es : List Expr)
    {xs : List Value} (h : eval_list O P true m env es = .Ok xs) :
    eval_list O P true k env es = .Ok xs :=
  (le_list fun a _ => hO.eval hm a env).ok h

theorem up_and (hO : EvalOk O P) {m k : Int} {env : Env} (hm : m ≤ k) (es : List Expr)
    {v : Value} (h : eval_and O P true m env es = .Ok v) : eval_and O P true k env es = .Ok v :=
  (le_and fun a _ => hO.eval hm a env).ok h

theorem up_or (hO : EvalOk O P) {m k : Int} {env : Env} (hm : m ≤ k) (es : List Expr)
    {v : Value} (h : eval_or O P true m env es = .Ok v) : eval_or O P true k env es = .Ok v :=
  (le_or fun a _ => hO.eval hm a env).ok h

theorem lookup_filter_some {β : Type} {q : Id → Bool} : ∀ {F : List (Id × β)} {f : Id} {b : β},
    (F.filter fun p => q p.1).lookup f = some b → q f = true ∧ F.lookup f = some b
  | [], _, _, h => by simp at h
  | (g, c) :: F, f, b, h => by
    rw [List.filter_cons] at h
    by_cases hf : f = g
    · subst hf
      split at h
      · next hq => exact ⟨hq, by simpa using h⟩
      · next hq => exact absurd (lookup_filter_some h).1 hq
    · have hb : (f == g) = false := by simpa using hf
      rw [List.lookup_cons, hb]
      split at h
      · rw [List.lookup_cons, hb] at h; exact lookup_filter_some h
      · exact lookup_filter_some h

/-- The value of a typed expression, of its type. -/
def Val (A : Ask) (O : Oracle) (P : Program) (GT : List (Callee × List Ty × List Ty × Ty)) (σ : List (Id × Ty))
    (tys : List TypeBinding) (Γ : List (Id × Ty)) (vs : List Binding) (e : Expr) : Prop :=
  ∃ v, (∃ m, eval O P true m (.Env tys vs) e = .Ok v) ∧
    ∀ T, tcE (pCs P) (pSs P) GT σ Γ e = some T → TCVA A P T v

section
variable {GT : List (Callee × List Ty × List Ty × Ty)} {σ : List (Id × Ty)} {tys : List TypeBinding}
  {Γ : List (Id × Ty)} {vs : List Binding}

theorem valued_list (hO : EvalOk O P) : ∀ {es : List Expr} {As : List Ty}, (∀ e ∈ es, Val A O P GT σ tys Γ vs e) →
    tcL (pCs P) (pSs P) GT σ Γ es = some As →
    ∃ xs, (∃ m, eval_list O P true m (.Env tys vs) es = .Ok xs) ∧ TCVLA A P As xs
  | [], As, _, h => by
    simp only [tcL, Option.some.injEq] at h; subst h
    exact ⟨[], ⟨0, by simp [eval_list]⟩, .nil⟩
  | e :: es, As, hV, h => by
    simp only [tcL] at h
    split at h
    · next T Ts hT hTs =>
      cases h
      obtain ⟨v, ⟨m, hm⟩, hv⟩ := hV e (.head _)
      obtain ⟨xs, ⟨k, hk⟩, hx⟩ := valued_list hO (fun a ha => hV a (.tail _ ha)) hTs
      refine ⟨v :: xs, ⟨max m k, ?_⟩, .cons (hv T hT) hx⟩
      rw [eval_list, eval_up hO (le_max_left m k) hm]
      simp only [(up_list hO (le_max_right m k) es) hk]
    · cases h

theorem val_bool {e : Expr} (hT : isTy .BooleanType (tcE (pCs P) (pSs P) GT σ Γ e) = true)
    (h : Val A O P GT σ tys Γ vs e) : ∃ b m, eval O P true m (.Env tys vs) e = .Ok (.BoolV b) := by
  obtain ⟨v, ⟨m, hm⟩, hv⟩ := h
  have := hv _ (isTy_inv hT)
  cases this; rename_i h
  cases v <;> simp [baseV] at h
  exact ⟨_, m, hm⟩

theorem val_int {e : Expr} (hT : isTy .IntegerType (tcE (pCs P) (pSs P) GT σ Γ e) = true)
    (h : Val A O P GT σ tys Γ vs e) : ∃ i m, eval O P true m (.Env tys vs) e = .Ok (.IntV i) := by
  obtain ⟨v, ⟨m, hm⟩, hv⟩ := h
  have := hv _ (isTy_inv hT)
  cases this; rename_i h
  cases v <;> simp [baseV] at h
  exact ⟨_, m, hm⟩

theorem val_rm {e : Expr} (hT : isTy .RoundingModeType (tcE (pCs P) (pSs P) GT σ Γ e) = true)
    (h : Val A O P GT σ tys Γ vs e) : ∃ r m, eval O P true m (.Env tys vs) e = .Ok (.RoundingModeV r) := by
  obtain ⟨v, ⟨m, hm⟩, hv⟩ := h
  have := hv _ (isTy_inv hT)
  cases this; rename_i h
  cases v <;> simp [baseV] at h
  exact ⟨_, m, hm⟩

theorem val_string {e : Expr} (hT : isTy .StringType (tcE (pCs P) (pSs P) GT σ Γ e) = true)
    (h : Val A O P GT σ tys Γ vs e) : ∃ s m, eval O P true m (.Env tys vs) e = .Ok (.StringV s) := by
  obtain ⟨v, ⟨m, hm⟩, hv⟩ := h
  have := hv _ (isTy_inv hT)
  cases this; rename_i h
  cases v <;> simp [baseV] at h
  exact ⟨_, m, hm⟩

/-- The values of two operands of one type of `f`, with one fuel. -/
theorem val_two (hO : EvalOk O P) {f : Ty → Bool} {a b : Expr}
    (hT : bothTy f (tcE (pCs P) (pSs P) GT σ Γ a) (tcE (pCs P) (pSs P) GT σ Γ b) = true)
    (ha : Val A O P GT σ tys Γ vs a) (hb : Val A O P GT σ tys Γ vs b) :
    ∃ T v w, f T = true ∧ TCVA A P T v ∧ TCVA A P T w ∧ ∃ m, eval O P true m (.Env tys vs) a = .Ok v ∧
      eval O P true m (.Env tys vs) b = .Ok w := by
  unfold bothTy at hT
  split at hT
  · next T U hTa hTb =>
    simp only [Bool.and_eq_true] at hT
    obtain rfl := ebeq_sound hT.1
    obtain ⟨v, ⟨m, hm⟩, hv⟩ := ha
    obtain ⟨w, ⟨k, hk⟩, hw⟩ := hb
    exact ⟨T, v, w, hT.2, hv T hTa, hw T hTb, max m k, eval_up hO (le_max_left _ _) hm,
      eval_up hO (le_max_right _ _) hk⟩
  · cases hT

theorem num_ops {T : Ty} (hT : numTy T = true) {v w : Value} (hv : TCVA A P T v) (hw : TCVA A P T w) :
    (∃ r, arith_plus v w = .Ok r) ∧ (∃ r, arith_minus v w = .Ok r) ∧
      (∃ r, arith_times v w = .Ok r) ∧ ∃ r, arith_neg v = .Ok r := by
  cases T <;> simp only [numTy, Bool.false_eq_true] at hT <;> cases hv <;> cases hw <;>
    rename_i hv hw <;> cases v <;> simp only [baseV, Bool.false_eq_true] at hv <;> cases w <;>
    simp only [baseV, Bool.false_eq_true] at hw
  · simp [arith_plus, arith_minus, arith_times, arith_neg]
  · simp only [value_in_range, Bool.and_eq_true, decide_eq_true_eq] at hv hw
    have := mul_ne_zero (ne_of_gt hv.1) (ne_of_gt hw.1)
    simp [arith_plus, arith_minus, arith_times, arith_neg, real, this]
  · simp only [Bool.and_eq_true, beq_iff_eq] at hv hw
    obtain ⟨⟨rfl, rfl⟩, -⟩ := hv
    obtain ⟨⟨rfl, rfl⟩, -⟩ := hw
    simp [arith_plus, arith_minus, arith_times, arith_neg, same_bv]

theorem ord_ops {T : Ty} (hT : ordTy T = true) {v w : Value} (hv : TCVA A P T v) (hw : TCVA A P T w) :
    (∃ r, arith_lt v w = .Ok r) ∧ (∃ r, arith_le v w = .Ok r) := by
  suffices h : ∀ {v w : Value}, TCVA A P T v → TCVA A P T w → ∃ r, arith_lt v w = .Ok r by
    obtain ⟨r, hr⟩ := h hw hv
    exact ⟨h hv hw, _, by rw [arith_le, hr]⟩
  intro v w hv hw
  cases T <;> simp only [ordTy, Bool.false_eq_true] at hT <;> cases hv <;> cases hw <;>
    rename_i hv hw <;> cases v <;> simp only [baseV, Bool.false_eq_true] at hv <;> cases w <;>
    simp only [baseV, Bool.false_eq_true] at hw
  case BVType =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hv hw
    obtain ⟨⟨rfl, rfl⟩, -⟩ := hv
    obtain ⟨⟨rfl, rfl⟩, -⟩ := hw
    exact ⟨_, by simp only [arith_lt, same_bv, decide_true, Bool.and_self, dite_true]; rfl⟩
  all_goals exact ⟨_, by simp only [arith_lt]; rfl⟩

theorem bv_vals {T : Ty} (hT : bvTy T = true) {v w : Value} (hv : TCVA A P T v) (hw : TCVA A P T w) :
    ∃ s k x y, v = .BVV s k x ∧ w = .BVV s k y ∧ T = .BVType s k := by
  cases T <;> simp only [bvTy, Bool.false_eq_true] at hT
  cases hv; cases hw; rename_i hv hw
  cases v <;> simp only [baseV, Bool.false_eq_true] at hv
  cases w <;> simp only [baseV, Bool.false_eq_true] at hw
  simp only [Bool.and_eq_true, beq_iff_eq] at hv hw
  obtain ⟨⟨rfl, rfl⟩, -⟩ := hv
  obtain ⟨⟨rfl, rfl⟩, -⟩ := hw
  exact ⟨_, _, _, _, rfl, rfl, rfl⟩

theorem fp_vals {T : Ty} (hT : fpTy T = true) {v w : Value} (hv : TCVA A P T v) (hw : TCVA A P T w) :
    ∃ e s x y, v = .FPV e s x ∧ w = .FPV e s y := by
  cases T <;> simp only [fpTy, Bool.false_eq_true] at hT
  cases hv; cases hw; rename_i hv hw
  cases v <;> simp only [baseV, Bool.false_eq_true] at hv
  cases w <;> simp only [baseV, Bool.false_eq_true] at hw
  simp only [Bool.and_eq_true, beq_iff_eq] at hv hw
  obtain ⟨⟨rfl, rfl⟩, -⟩ := hv
  obtain ⟨⟨rfl, rfl⟩, -⟩ := hw
  exact ⟨_, _, _, _, rfl, rfl⟩

/-- The quotients and remainders of bit-vectors. -/
theorem bv_div_ops (s : Bool) (k x y : Int) :
    (∃ r, arith_div (.BVV s k x) (.BVV s k y) = .Ok r) ∧
      (∃ r, arith_rem (.BVV s k x) (.BVV s k y) = .Ok r) ∧
      ∃ r, arith_mod (.BVV s k x) (.BVV s k y) = .Ok r := by
  simp only [arith_div, arith_rem, arith_mod, same_bv, decide_true, Bool.and_self, dite_true]
  refine ⟨?_, ?_, ?_⟩ <;> repeat' split
  all_goals exact ⟨_, rfl⟩

/-- The quotients by a literal other than zero. -/
theorem num_div {T : Ty} (hT : numTy T = true) {v w : Value} (hv : TCVA A P T v) (hw : TCVA A P T w)
    (hn : NzV w) : ∃ r, arith_div v w = .Ok r := by
  cases T <;> simp only [numTy, Bool.false_eq_true] at hT <;> cases hv <;> cases hw <;>
    rename_i hv hw <;> cases v <;> simp only [baseV, Bool.false_eq_true] at hv <;> cases w <;>
    simp only [baseV, Bool.false_eq_true] at hw <;> simp only [NzV] at hn
  · simp [arith_div, hn]
  · simp only [value_in_range, Bool.and_eq_true, decide_eq_true_eq] at hv hw
    have := mul_ne_zero (ne_of_gt hv.1) hn
    simp [arith_div, real, this, hn]

theorem int_rem {T : Ty} (hT : ebeq .IntegerType T = true) {v w : Value} (hv : TCVA A P T v)
    (hw : TCVA A P T w) (hn : NzV w) :
    (∃ r, arith_rem v w = .Ok r) ∧ ∃ r, arith_mod v w = .Ok r := by
  obtain rfl := ebeq_sound hT
  cases hv; cases hw; rename_i hv hw
  cases v <;> simp only [baseV, Bool.false_eq_true] at hv
  cases w <;> simp only [baseV, Bool.false_eq_true] at hw
  simp only [NzV] at hn
  simp [arith_rem, arith_mod, hn]

/-- The value of a literal other than zero. -/
theorem nzLit_sem {e : Expr} (h : nzLit e = true) {m : Int} {env : Env} {v : Value}
    (hv : eval O P true m env e = .Ok v) : NzV v := by
  cases e <;> simp only [nzLit, Bool.false_eq_true, decide_eq_true_eq] at h
  case IntegerLiteral => rw [eval] at hv; cases hv; exact h
  case FractionLiteral n d =>
    obtain ⟨n', d', hr, -, hn⟩ := real_total n h.2
    rw [eval, hr] at hv; cases hv; exact hn h.1

/-- The values of a first-order type compare. -/
theorem cmp_fo (hO : EvalOk O P) {T : Ty} (hT : foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true)
    (m : Int) : Cmp O P m (TCVA A P T) := fun _ _ hx hy =>
  ⟨_, value_eq_canonD hO.rest hT (tcv_valTy hx) (tcv_valTy hy)⟩
end

theorem nth_get : ∀ {xs : List Value} {i : Int}, 1 ≤ i → (i - 1).toNat < xs.length →
    ∃ v, nth xs i = .Ok v
  | [], _, _, h => by simp at h
  | x :: xs, i, h1, h => by
    rw [nth]
    split
    · exact ⟨_, rfl⟩
    · exact nth_get (by omega) (by simp only [List.length_cons] at h; omega)

theorem tcvl_length : ∀ {Ts : List Ty} {xs : List Value}, TCVLA A P Ts xs → Ts.length = xs.length
  | _, _, .nil => rfl
  | _, _, .cons _ t => by simp [tcvl_length t]

theorem select_field_any : ∀ {fs : List Param} {xs : List Value} {f : Id},
    (param_types fs).length = xs.length → (fs.any fun | .Param g _ => g == f) = true →
    ∃ v, select_field fs xs f = .Ok v
  | [], _, _, _, h => by simp at h
  | .Param g T :: fs, [], _, hl, _ => by simp [param_types] at hl
  | .Param g T :: fs, x :: xs, f, hl, h => by
    rw [select_field]
    by_cases hg : g = f
    · exact ⟨x, by simp [hg]⟩
    · simp only [List.any_cons, Bool.or_eq_true, beq_iff_eq, hg, false_or] at h
      obtain ⟨v, hv⟩ := select_field_any (xs := xs) (by simpa [param_types] using hl) h
      exact ⟨v, by simp only [hg, dite_false, hv]⟩

/-- The function values of `F` but of the variables bound are those of the environment extended. -/
theorem funsV_bind {F : List (Id × List Ty)} {vs bs : List Binding} (h : FunsV A O P F vs)
    {ids : List Id} {xs : List Value} (hb : bind_all ids xs = .Ok bs) {q : Id → Bool}
    (hq : ∀ f, q f = true → f ∉ ids) : FunsV A O P (F.filter fun p => q p.1) (append_env bs vs) := by
  intro f Ts w hf hw
  obtain ⟨h1, h2⟩ := lookup_filter_some hf
  rw [Inox.Bridge.lookup_bind_not vs hb (hq f h1)] at hw
  exact h f Ts w h2 hw

theorem tcvl_same {T : Ty} : ∀ {Ts : List Ty} {xs : List Value}, TCVLA A P Ts xs → (∀ A ∈ Ts, A = T) →
    ∀ x ∈ xs, TCVA A P T x
  | [], _, h, _, _, hm => by cases h; cases hm
  | A :: Ts, _, h, hA, x, hm => by
    cases h with
    | cons h hs =>
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hA A (.head _) ▸ h
      · exact tcvl_same hs (fun B hB => hA B (.tail _ hB)) x hm

theorem tcP_mem {cs : List Constructor} {ss : List ADTSort} {GT : List (Callee × List Ty × List Ty × Ty)}
    {σ Γ : List (Id × Ty)} {K V : Ty} : ∀ {es : List ExprPair}, tcP cs ss GT σ Γ K V es = true →
      ∀ {k c : Expr}, ExprPair.ExprPair k c ∈ es →
        tcE cs ss GT σ Γ k = some K ∧ tcE cs ss GT σ Γ c = some V
  | .ExprPair a b :: es, h, k, c, hm => by
    obtain ⟨h1, h2, h3⟩ := tcP_cons h
    rcases List.mem_cons.mp hm with he | hm
    · cases he; exact ⟨h1, h2⟩
    · exact tcP_mem h3 hm

/-- The keys and the values of the entries have values with the same fuel. -/
theorem pairs_up (hO : EvalOk O P) {env : Env} {K V : Ty} : ∀ {es : List ExprPair},
    (∀ k c, ExprPair.ExprPair k c ∈ es → (∃ v m, eval O P true m env k = .Ok v ∧ TCVA A P K v) ∧
      ∃ v m, eval O P true m env c = .Ok v ∧ TCVA A P V v) →
    ∃ m, ∀ k c, ExprPair.ExprPair k c ∈ es → (∃ v, eval O P true m env k = .Ok v ∧ TCVA A P K v) ∧
      ∃ v, eval O P true m env c = .Ok v ∧ TCVA A P V v
  | [], _ => ⟨0, fun _ _ h => by cases h⟩
  | .ExprPair a b :: es, h => by
    obtain ⟨⟨v, m, hm, hv⟩, w, k, hk, hw⟩ := h a b (.head _)
    obtain ⟨l, hl⟩ := pairs_up hO fun a b hm => h a b (.tail _ hm)
    refine ⟨max m (max k l), fun a' b' hm' => ?_⟩
    rcases List.mem_cons.mp hm' with he | hm'
    · cases he
      exact ⟨⟨v, eval_up hO (by omega) hm, hv⟩, w, eval_up hO (by omega) hk, hw⟩
    · obtain ⟨⟨v, h1, h2⟩, w, h3, h4⟩ := hl a' b' hm'
      exact ⟨⟨v, eval_up hO (by omega) h1, h2⟩, w, eval_up hO (by omega) h3, h4⟩

theorem bag_entries_val {m : Int} {env : Env} {K : Ty} (hC : Cmp O P m (TCVA A P K)) :
    ∀ {es : List ExprPair},
      (∀ k c, ExprPair.ExprPair k c ∈ es → (∃ v, eval O P true m env k = .Ok v ∧ TCVA A P K v) ∧
        ∃ v, eval O P true m env c = .Ok v ∧ TCVA A P .IntegerType v) →
      ∀ {acc : List BagEntry}, EltsOf (TCVA A P K) acc →
        ∃ ys, eval_bag_entries O P true m env acc es = .Ok ys
  | [], _, _, _ => ⟨_, by rw [eval_bag_entries]⟩
  | .ExprPair a b :: es, h, acc, ha => by
    obtain ⟨⟨v, h1, hv⟩, w, h2, hw⟩ := h a b (.head _)
    cases hw; rename_i hw
    cases w <;> simp only [baseV, Bool.false_eq_true] at hw
    rename_i c
    obtain ⟨zs, hz⟩ := bag_set_val hC hv (k := c) ha
    obtain ⟨ys, hy⟩ := bag_entries_val hC (fun a b hm => h a b (.tail _ hm))
      (all_bag_set_elems hz ha hv)
    exact ⟨ys, by rw [eval_bag_entries]; simp only [h1, eval_int, h2, hz, hy]⟩

theorem map_entries_val {m : Int} {env : Env} {K V : Ty} (hC : Cmp O P m (TCVA A P K)) :
    ∀ {es : List ExprPair},
      (∀ k c, ExprPair.ExprPair k c ∈ es → (∃ v, eval O P true m env k = .Ok v ∧ TCVA A P K v) ∧
        ∃ v, eval O P true m env c = .Ok v ∧ TCVA A P V v) →
      ∀ {acc : List MapEntry}, KeysOf (TCVA A P K) acc →
        ∃ ys, eval_map_entries O P true m env acc es = .Ok ys
  | [], _, _, _ => ⟨_, by rw [eval_map_entries]⟩
  | .ExprPair a b :: es, h, acc, ha => by
    obtain ⟨⟨v, h1, hv⟩, w, h2, -⟩ := h a b (.head _)
    obtain ⟨zs, hz⟩ := map_put_val hC (v := w) hv ha
    obtain ⟨ys, hy⟩ := map_entries_val hC (fun a b hm => h a b (.tail _ hm))
      (all_map_put_kv (p := fun k _ => TCVA A P K k) hz ha hv)
    exact ⟨ys, by rw [eval_map_entries]; simp only [h1, h2, hz, hy]⟩

/-- The operand is one of `valKids`. -/
macro "kid_mem" : tactic => `(tactic| first
  | (simp [valKids]; done)
  | (simp only [valKids]; assumption)
  | (simp only [valKids, List.mem_flatMap]; exact ⟨_, by assumption, by simp⟩)
  | (simp only [valKids, List.mem_cons, List.mem_flatMap]; exact .inr ⟨_, by assumption, by simp⟩)
  | (simp only [valKids, List.mem_cons]; exact .inr (by assumption))
  | (simp only [valKids]; exact fun _ h => .tail _ h)
  | (simp only [valKids, List.mem_flatMap]; exact fun a h => ⟨_, h, by simp⟩))

/-- The program has total functions. -/
def TotalFns : Program → Prop
  | .Program _ _ _ _ _ ft => ft = .TotalFunctions

/-- The variables of `S` have values in the environment of the types that `S` gives them for the
semantics, of a sound oracle that admits every closure, in a program of total functions where `S`
is not empty. -/
def TysV (O : Oracle) (P : Program) (S : List (Id × Ty)) (vs : List Binding) : Prop :=
  (S ≠ [] → O.Sound ∧ O.TypingWF P ∧ TotalFns P) ∧
    ∀ x T, S.lookup x = some T → ∃ v, lookup_var vs x = .Ok v ∧ O.has_type P (.Env [] []) v T = true

theorem tysV_nil {vs : List Binding} : TysV O P [] vs :=
  ⟨fun h => absurd rfl h, fun _ _ h => by simp at h⟩

/-- `TysV` of the variables of `S` that `q` keeps, in an environment that gives them the same values. -/
theorem tysV_filter {S : List (Id × Ty)} {vs vs' : List Binding} (h : TysV O P S vs) {q : Id → Bool}
    (hl : ∀ x, q x = true → lookup_var vs' x = lookup_var vs x) :
    TysV O P (S.filter fun p => q p.1) vs' :=
  ⟨fun hne => h.1 fun h0 => hne (by simp [h0]), fun x T hx => by
    obtain ⟨h1, h2⟩ := lookup_filter_some hx
    rw [hl x h1]; exact h.2 x T h2⟩

/-- `TysV` of a variable bound to a value of its type, and the others of `S`. -/
theorem tysV_cons {S : List (Id × Ty)} {vs : List Binding} (h : TysV O P S vs) (hne : S ≠ [])
    {y : Id} {T : Ty} {w : Value} (hw : O.has_type P (.Env [] []) w T = true) :
    TysV O P ((y, T) :: S.filter (·.1 != y)) (.Binding y w :: vs) := by
  refine ⟨fun _ => h.1 hne, fun x U hx => ?_⟩
  by_cases hxy : x = y
  · subst hxy
    simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hx
    subst hx
    exact ⟨w, by simp [lookup_var], hw⟩
  · have hb : (x == y) = false := by simpa using hxy
    rw [List.lookup_cons, hb] at hx
    obtain ⟨-, h2⟩ := lookup_filter_some (q := fun z => z != y) hx
    obtain ⟨v, hv, ht⟩ := h.2 x U h2
    exact ⟨v, by simp [lookup_var, hxy, hv], ht⟩

/-- A function value that terminates, of a program of total functions, has a value at arguments of
the types of its parameters. -/
theorem terminates_apply (hO : O.Sound) (hTW : O.Answered) {env : Env} {f : Value} {As : List Ty}
    {vs : List Value} (hft : TotalFns P)
    (h : O.function_terminates P env f As = true) (hvs : O.have_types P env vs As = true) :
    ∃ n r, apply O P true n f vs = .Ok r := by
  (rw [(hTW.so hO).function_terminates] at h <;> try twf)
  obtain ⟨_, _, _, _, _, ft⟩ := P
  simp only [TotalFns] at hft
  subst hft
  simp only [decide_eq_true_eq] at h
  have := h vs
  simp only [hvs, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
  exact this

set_option maxHeartbeats 1600000 in
mutual
/-- An expression of `valuedS` has a value, where the type parameters of `σ` are bound as in `tys`,
and the closures that its evaluation makes are as `A` asks. -/
theorem valuedS_sound (hO : EvalOk O P) {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT) :
    ∀ (n : Nat) {A : Ask} [EvalAdmits A P] [CollsOk A O P] {σ : List (Id × Ty)} {tys : List TypeBinding} (_ : TyAgree σ tys)
      (_ : TysInv A P σ tys) (S : List (Id × Ty)) (F : List (Id × List Ty)) (Γ : List (Id × Ty)) (e : Expr) (vs : List Binding)
      {Γ0 : List (Id × Ty)} {vs0 : List Binding},
      valuedS (pFs P) (pCs P) (pSs P) GT n σ S F Γ e = true → LamsAt A P GT σ Γ0 tys vs0 Γ e →
      Rooted Γ0 vs0 Γ vs → CtxVA A P Γ vs →
      CtxBound Γ vs e → FunsV A O P F vs → TysV O P S vs → Val A O P GT σ tys Γ vs e
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _ => by simp [valuedS] at h
  | n + 1, A, _, _, σ, tys, hag, hTI, S, F, Γ, e, vs, Γ0, vs0, h, hL, hRt, hV, hB, hF, hS => by
    -- it has a value, whose type is that of the expression
    suffices hv : ∃ v m, eval O P true m (.Env tys vs) e = .Ok v by
      obtain ⟨v, m, hm⟩ := hv
      refine ⟨v, ⟨m, hm⟩, fun T hT => ?_⟩
      have := tcva_eval_at hO.rest hO.call m GT hGT σ Γ e T tys vs Γ0 vs0 hT hL hRt hV hB hag v hm
      rwa [tcE_erased' hT] at this
    have IH : ∀ {a : Expr}, valuedS (pFs P) (pCs P) (pSs P) GT n σ S F Γ a = true →
        (∀ x, occurs_free x a = true → occurs_free x e = true) →
        (_ : a ∈ valKids e := by kid_mem) → Val A O P GT σ tys Γ vs a :=
      fun ha hs hk => valuedS_sound hO hGT n hag hTI S F Γ _ vs ha (fun Δ ps b hm => hL Δ ps b (.kid hk hm)) hRt hV (fun x hx => hB x (hs x hx)) hF hS
    have IHL : ∀ {es : List Expr}, es.all (valuedS (pFs P) (pCs P) (pSs P) GT n σ S F Γ) = true →
        (∀ x, occurs_free_exprs x es = true → occurs_free x e = true) →
        (_ : ∀ a ∈ es, a ∈ valKids e := by kid_mem) →
        ∀ a ∈ es, Val A O P GT σ tys Γ vs a := fun ha hs hk a hm =>
      IH (List.all_eq_true.mp ha a hm) (fun x hx => hs x (occurs_free_exprs_of_mem hx hm)) (hk a hm)
    have two : ∀ {f : Ty → Bool} {a b : Expr},
        (bothTy f (tcE (pCs P) (pSs P) GT σ Γ a) (tcE (pCs P) (pSs P) GT σ Γ b) &&
          valuedS (pFs P) (pCs P) (pSs P) GT n σ S F Γ a && valuedS (pFs P) (pCs P) (pSs P) GT n σ S F Γ b) = true →
        (∀ x, occurs_free x a = true ∨ occurs_free x b = true → occurs_free x e = true) →
        (_ : a ∈ valKids e := by kid_mem) → (_ : b ∈ valKids e := by kid_mem) →
        ∃ T v w, f T = true ∧ TCVA A P T v ∧ TCVA A P T w ∧ ∃ m,
          eval O P true m (.Env tys vs) a = .Ok v ∧ eval O P true m (.Env tys vs) b = .Ok w := by
      intro f a b h hs ka kb
      simp only [Bool.and_eq_true] at h
      exact val_two hO h.1.1 (IH h.1.2 (fun x hx => hs x (.inl hx)) ka)
        (IH h.2 (fun x hx => hs x (.inr hx)) kb)
    have one : ∀ {f : Ty → Bool} {a : Expr},
        (bothTy f (tcE (pCs P) (pSs P) GT σ Γ a) (tcE (pCs P) (pSs P) GT σ Γ a) &&
          valuedS (pFs P) (pCs P) (pSs P) GT n σ S F Γ a) = true →
        (∀ x, occurs_free x a = true → occurs_free x e = true) →
        (_ : a ∈ valKids e := by kid_mem) →
        ∃ T v, f T = true ∧ TCVA A P T v ∧ ∃ m, eval O P true m (.Env tys vs) a = .Ok v := by
      intro f a h hs ka
      obtain ⟨T, v, _, hT, hv, _, m, h1, _⟩ := two (a := a) (b := a) (by
        simp only [Bool.and_eq_true] at h ⊢; exact ⟨h, h.2⟩) (fun x hx => hs x (hx.elim id id)) ka ka
      exact ⟨T, v, hT, hv, m, h1⟩
    have typed : ∀ {a : Expr} {T : Ty}, tcE (pCs P) (pSs P) GT σ Γ a = some T →
        valuedS (pFs P) (pCs P) (pSs P) GT n σ S F Γ a = true →
        (∀ x, occurs_free x a = true → occurs_free x e = true) →
        (_ : a ∈ valKids e := by kid_mem) →
        ∃ v m, eval O P true m (.Env tys vs) a = .Ok v ∧ TCVA A P T v := by
      intro a T hT ha hs ka
      obtain ⟨v, ⟨m, hm⟩, hv⟩ := IH ha hs ka
      exact ⟨v, m, hm, hv T hT⟩
    have up := fun {m k : Int} {a : Expr} {v : Value} (hm : m ≤ k) =>
      eval_up (P := P) (env := .Env tys vs) (e := a) (v := v) hO hm
    have andor : ∀ {es : List Expr}, (∀ a ∈ es, ∃ b m, eval O P true m (.Env tys vs) a = .Ok (.BoolV b)) →
        (∃ v m, eval_and O P true m (.Env tys vs) es = .Ok v) ∧
          ∃ v m, eval_or O P true m (.Env tys vs) es = .Ok v := by
      intro es
      induction es with
      | nil => exact fun _ => ⟨⟨_, 0, by rw [eval_and]⟩, _, 0, by rw [eval_or]⟩
      | cons a es ih =>
        intro ha
        obtain ⟨b, m, hm⟩ := ha a (.head _)
        obtain ⟨⟨v, k, hk⟩, w, l, hl⟩ := ih fun c hc => ha c (.tail _ hc)
        constructor
        · cases b
          · exact ⟨.BoolV false, m, by rw [eval_and]; simp [eval_bool, hm]⟩
          · refine ⟨v, max m k, ?_⟩
            rw [eval_and]
            simp only [eval_bool, eval_up hO (le_max_left m k) hm, dite_true]
            exact (up_and hO (le_max_right m k) es) hk
        · cases b
          · refine ⟨w, max m l, ?_⟩
            rw [eval_or]
            simp only [eval_bool, eval_up hO (le_max_left m l) hm, Bool.false_eq_true, dite_false]
            exact (up_or hO (le_max_right m l) es) hl
          · exact ⟨.BoolV true, m, by rw [eval_or]; simp [eval_bool, hm]⟩
    cases e <;> simp only [valuedS, Bool.false_eq_true] at h
    case Variable x =>
      obtain ⟨a, ha⟩ := (hB x (by simp [occurs_free])).1 h
      exact ⟨a, 0, by simp [eval, env_vars, ha]⟩
    case IntegerLiteral | BooleanLiteral | UnitLiteral | CharLiteral | StringLiteral | BVLiteral
        | FPLiteral | Lambda | RoundNearestTiesToEven | RoundNearestTiesToAway | RoundTowardPositive
        | RoundTowardNegative | RoundTowardZero => exact ⟨_, 0, by rw [eval]⟩
    case FractionLiteral p d =>
      have hd : d ≠ 0 := by simpa using h
      exact ⟨_, 0, by rw [eval, real, dite_eq_right hd]⟩
    case Let y v b =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨hv, h⟩ := h
      split at h
      rotate_left
      · cases h
      next T hT =>
      obtain ⟨w, ⟨m, hm⟩, hw⟩ := valuedS_sound hO hGT n hag hTI S F Γ v vs hv
        (fun Δ ps b hm => hL Δ ps b (.letA hm)) hRt hV (fun x hx => hB x (by simp [occurs_free, hx])) hF hS
      have hb1 : bind_all [y] [w] = .Ok [.Binding y w] := by simp [bind_all]
      obtain ⟨r, ⟨k, hk⟩, -⟩ := valuedS_sound hO hGT n hag hTI _ _ _ b (.Binding y w :: vs) h
        (fun Δ ps b hm => hL Δ ps b (.letV hT hm)) (hRt.cons y T w)
        (ctxV_cons hV y (by rw [tcE_erased' hT]; exact hw T hT))
        (CtxBound.cons (fun x hxy hx => hB x (by simp [occurs_free, hx, hxy])) T w)
        (by
          have := funsV_bind hF hb1 (q := fun f => f != y) (by simp)
          simpa [append_env] using this)
        (tysV_filter (q := fun x => x != y) hS fun x hx => by
          have hxy : x ≠ y := by simpa using hx
          simp [lookup_var, hxy])
      refine ⟨r, max m k, ?_⟩
      rw [eval, eval_up hO (le_max_left m k) hm]
      exact eval_up hO (le_max_right m k) hk
    case IfExpr c t f =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨hc, h1⟩, h2⟩, h3⟩ := h
      obtain ⟨b, m, hm⟩ := val_bool hc (IH h1 fun x hx => by simp [occurs_free, hx])
      obtain ⟨v, ⟨k, hk⟩, -⟩ := IH h2 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, ⟨l, hl⟩, -⟩ := IH h3 fun x hx => by simp [occurs_free, hx]
      cases b
      · refine ⟨w, max m l, ?_⟩
        rw [eval]
        simp only [eval_bool, eval_up hO (le_max_left m l) hm, Bool.false_eq_true, dite_false]
        exact eval_up hO (le_max_right m l) hl
      · refine ⟨v, max m k, ?_⟩
        rw [eval]
        simp only [eval_bool, eval_up hO (le_max_left m k) hm, dite_true]
        exact eval_up hO (le_max_right m k) hk
    case And es =>
      simp only [List.all_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨v, m, hm⟩, -⟩ := andor fun a ha => val_bool (h a ha).1 (IH (h a ha).2 fun x hx => by
        simp only [occurs_free]; exact occurs_free_exprs_of_mem hx ha)
      exact ⟨v, m, by rw [eval]; exact hm⟩
    case Or es =>
      simp only [List.all_eq_true, Bool.and_eq_true] at h
      obtain ⟨-, v, m, hm⟩ := andor fun a ha => val_bool (h a ha).1 (IH (h a ha).2 fun x hx => by
        simp only [occurs_free]; exact occurs_free_exprs_of_mem hx ha)
      exact ⟨v, m, by rw [eval]; exact hm⟩
    case Implies a b =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨ha, hb⟩, h1⟩, h2⟩ := h
      obtain ⟨c, m, hm⟩ := val_bool ha (IH h1 fun x hx => by simp [occurs_free, hx])
      obtain ⟨d, k, hk⟩ := val_bool hb (IH h2 fun x hx => by simp [occurs_free, hx])
      cases c
      · exact ⟨_, m, by rw [eval]; simp [eval_bool, hm]; rfl⟩
      · refine ⟨.BoolV d, max m k, ?_⟩
        rw [eval]
        simp only [eval_bool, eval_up hO (le_max_left m k) hm, eval_up hO (le_max_right m k) hk,
          dite_true]
    case Not a =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨c, m, hm⟩ := val_bool h.1 (IH h.2 fun x hx => by simp [occurs_free, hx])
      exact ⟨_, m, by rw [eval]; simp only [eval_bool, hm]; rfl⟩
    case Equals a b =>
      obtain ⟨T, v, w, hT, hv, hw, m, h1, h2⟩ := two h fun x hx => by simpa [occurs_free] using hx
      have := value_eq_canonD (n := m) hO.rest hT (tcv_valTy hv) (tcv_valTy hw)
      exact ⟨_, m, by rw [eval]; simp only [h1, h2, this]; rfl⟩
    case Plus a b =>
      obtain ⟨T, v, w, hT, hv, hw, m, h1, h2⟩ := two h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨r, hr⟩ := (num_ops hT hv hw).1
      exact ⟨r, m, by rw [eval]; simp only [h1, h2, hr]⟩
    case Minus a b =>
      obtain ⟨T, v, w, hT, hv, hw, m, h1, h2⟩ := two h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨r, hr⟩ := (num_ops hT hv hw).2.1
      exact ⟨r, m, by rw [eval]; simp only [h1, h2, hr]⟩
    case Times a b =>
      obtain ⟨T, v, w, hT, hv, hw, m, h1, h2⟩ := two h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨r, hr⟩ := (num_ops hT hv hw).2.2.1
      exact ⟨r, m, by rw [eval]; simp only [h1, h2, hr]⟩
    case UMinus a =>
      obtain ⟨T, v, w, hT, hv, hw, m, h1, h2⟩ := two (a := a) (b := a) (by
        simp only [Bool.and_eq_true] at h ⊢; exact ⟨h, h.2⟩) fun x hx => by
          simpa [occurs_free] using hx
      obtain ⟨r, hr⟩ := (num_ops hT hv hw).2.2.2
      exact ⟨r, m, by rw [eval]; simp only [h1, hr]⟩
    case Division a b =>
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨⟨h | ⟨hn, h⟩, h1⟩, h2⟩ := h
      · obtain ⟨T, v, w, hT, hv, hw, m, e1, e2⟩ := two (f := bvTy) (by rw [h, h1, h2]; rfl)
          fun x hx => by simpa [occurs_free] using hx
        obtain ⟨s, k, x, y, rfl, rfl, -⟩ := bv_vals hT hv hw
        obtain ⟨r, hr⟩ := (bv_div_ops s k x y).1
        exact ⟨r, m, by rw [eval]; simp only [e1, e2, hr]⟩
      · obtain ⟨T, v, w, hT, hv, hw, m, e1, e2⟩ := two (f := numTy) (by rw [h, h1, h2]; rfl)
          fun x hx => by simpa [occurs_free] using hx
        obtain ⟨r, hr⟩ := num_div hT hv hw (nzLit_sem hn e2)
        exact ⟨r, m, by rw [eval]; simp only [e1, e2, hr]⟩
    case Remainder a b =>
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨⟨h | ⟨hn, h⟩, h1⟩, h2⟩ := h
      · obtain ⟨T, v, w, hT, hv, hw, m, e1, e2⟩ := two (f := bvTy) (by rw [h, h1, h2]; rfl)
          fun x hx => by simpa [occurs_free] using hx
        obtain ⟨s, k, x, y, rfl, rfl, -⟩ := bv_vals hT hv hw
        obtain ⟨r, hr⟩ := (bv_div_ops s k x y).2.1
        exact ⟨r, m, by rw [eval]; simp only [e1, e2, hr]⟩
      · obtain ⟨T, v, w, hT, hv, hw, m, e1, e2⟩ := two (f := ebeq .IntegerType) (by rw [h, h1, h2]; rfl)
          fun x hx => by simpa [occurs_free] using hx
        obtain ⟨r, hr⟩ := (int_rem hT hv hw (nzLit_sem hn e2)).1
        exact ⟨r, m, by rw [eval]; simp only [e1, e2, hr]⟩
    case Modulo a b =>
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨⟨h | ⟨hn, h⟩, h1⟩, h2⟩ := h
      · obtain ⟨T, v, w, hT, hv, hw, m, e1, e2⟩ := two (f := bvTy) (by rw [h, h1, h2]; rfl)
          fun x hx => by simpa [occurs_free] using hx
        obtain ⟨s, k, x, y, rfl, rfl, -⟩ := bv_vals hT hv hw
        obtain ⟨r, hr⟩ := (bv_div_ops s k x y).2.2
        exact ⟨r, m, by rw [eval]; simp only [e1, e2, hr]⟩
      · obtain ⟨T, v, w, hT, hv, hw, m, e1, e2⟩ := two (f := ebeq .IntegerType) (by rw [h, h1, h2]; rfl)
          fun x hx => by simpa [occurs_free] using hx
        obtain ⟨r, hr⟩ := (int_rem hT hv hw (nzLit_sem hn e2)).2
        exact ⟨r, m, by rw [eval]; simp only [e1, e2, hr]⟩
    case BVAnd a b | BVOr a b | BVXor a b | BVShiftLeft a b | BVAShiftRight a b
        | BVLShiftRight a b =>
      obtain ⟨T, v, w, hT, hv, hw, m, e1, e2⟩ := two h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨s, k, x, y, rfl, rfl, -⟩ := bv_vals hT hv hw
      exact ⟨_, m, by
        rw [eval]
        simp only [e1, e2, bv_binary, same_bv, decide_true, Bool.and_self, dite_true]
        rfl⟩
    case BVNot a | BVNarrowingCast a _ | BVWideningCast a _ | BVToInt a =>
      obtain ⟨T, v, hT, hv, m, e1⟩ := one h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨s, k, x, y, rfl, -, -⟩ := bv_vals hT hv hv
      exact ⟨_, m, by rw [eval]; simp only [e1, bv_cast]; rfl⟩
    case BVUnsignedToSigned a | BVSignedToUnsigned a =>
      obtain ⟨T, v, hT, hv, m, e1⟩ := one h fun x hx => by simpa [occurs_free] using hx
      have hb : bvTy T = true := by clear * - hT; cases T <;> simp [bvTy] at hT ⊢
      obtain ⟨s, k, x, y, rfl, -, rfl⟩ := bv_vals hb hv hv
      cases s <;> simp at hT
      exact ⟨_, m, by rw [eval]; simp only [e1]; rfl⟩
    case IntToBV w s a =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨c, m, hm⟩ := val_int h.1 (IH h.2 fun x hx => by simpa [occurs_free] using hx)
      exact ⟨_, m, by rw [eval]; simp only [eval_int, hm]; rfl⟩
    case FPAdd r a b | FPSub r a b | FPMul r a b | FPDiv r a b =>
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨hr, h0⟩, h⟩ := h
      obtain ⟨c, k, hk⟩ := val_rm hr (IH h0 fun x hx => by simp [occurs_free, hx])
      obtain ⟨T, v, w, hT, hv, hw, m, e1, e2⟩ := two h fun x hx => by
        rcases hx with hx | hx <;> simp [occurs_free, hx]
      obtain ⟨e, s, x, y, rfl, rfl⟩ := fp_vals hT hv hw
      exact ⟨_, max k m, by
        rw [eval]
        simp only [eval_rm, up (le_max_left k m) hk, up (le_max_right k m) e1, up (le_max_right k m) e2,
          fp_binary, and_self, dite_true]
        rfl⟩
    case FPFMA r a b c =>
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨⟨hr, h0⟩, h⟩, h'⟩ := h
      obtain ⟨c', k, hk⟩ := val_rm hr (IH h0 fun x hx => by simp [occurs_free, hx])
      obtain ⟨T, v, w, hT, hv, hw, m, e1, e2⟩ := two h fun x hx => by
        rcases hx with hx | hx <;> simp [occurs_free, hx]
      obtain ⟨T', v', w', hT', hv', hw', m', e1', e3⟩ := two h' fun x hx => by
        rcases hx with hx | hx <;> simp [occurs_free, hx]
      obtain ⟨e, s, x, y, rfl, rfl⟩ := fp_vals hT hv hw
      obtain ⟨e', s', x', z, rfl, rfl⟩ := fp_vals hT' hv' hw'
      have h1 : m ≤ max k (max m m') := by omega
      have h2 : m' ≤ max k (max m m') := by omega
      have := up h1 e1
      rw [up h2 e1'] at this
      cases this
      exact ⟨_, max k (max m m'), by
        rw [eval]
        simp only [eval_rm, up (le_max_left k _) hk, up h1 e1, up h1 e2, up h2 e3, and_self, dite_true]
        rfl⟩
    case FPMax a b | FPMin a b =>
      obtain ⟨T, v, w, hT, hv, hw, m, e1, e2⟩ := two h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨e, s, x, y, rfl, rfl⟩ := fp_vals hT hv hw
      exact ⟨_, m, by rw [eval]; simp only [e1, e2, fp_binary, and_self, dite_true]; rfl⟩
    case FPEquals a b | FPLessThan a b | FPGreaterThan a b | FPLessEquals a b
        | FPGreaterEquals a b =>
      obtain ⟨T, v, w, hT, hv, hw, m, e1, e2⟩ := two h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨e, s, x, y, rfl, rfl⟩ := fp_vals hT hv hw
      rw [exists_comm]
      refine ⟨m, ?_⟩
      rw [eval]
      simp only [e1, e2, fp_rel, and_self, dite_true]
      split <;> exact ⟨_, rfl⟩
    case FPUMinus a | FPAbs a =>
      obtain ⟨T, v, hT, hv, m, e1⟩ := one h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨e, s, x, y, rfl, -⟩ := fp_vals hT hv hv
      exact ⟨_, m, by rw [eval]; simp only [e1]; rfl⟩
    case FPIsZero a | FPIsInfinite a | FPIsNaN a | FPIsNegative a | FPIsPositive a | FPIsNormal a
        | FPIsSubnormal a =>
      obtain ⟨T, v, hT, hv, m, e1⟩ := one h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨e, s, x, y, rfl, -⟩ := fp_vals hT hv hv
      exact ⟨_, m, by rw [eval]; simp only [e1, fp_class]; rfl⟩
    case FPRound r a | Sqrt r a =>
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨hr, h0⟩, h⟩ := h
      obtain ⟨c, k, hk⟩ := val_rm hr (IH h0 fun x hx => by simp [occurs_free, hx])
      obtain ⟨T, v, hT, hv, m, e1⟩ := one h fun x hx => by simp [occurs_free, hx]
      obtain ⟨e, s, x, y, rfl, -⟩ := fp_vals hT hv hv
      exact ⟨_, max k m, by
        rw [eval]
        simp only [eval_rm, up (le_max_left k m) hk, up (le_max_right k m) e1]
        rfl⟩
    case FPCast e s r a =>
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨hr, h0⟩, h⟩ := h
      obtain ⟨c, k, hk⟩ := val_rm hr (IH h0 fun x hx => by simp [occurs_free, hx])
      obtain ⟨T, v, hT, hv, m, e1⟩ := one h fun x hx => by simp [occurs_free, hx]
      obtain ⟨y, hy⟩ : ∃ y, fp_cast c e s v = .Ok y := by
        cases T <;> simp only [castTy, Bool.false_eq_true] at hT <;> cases hv <;> rename_i hv <;>
          cases v <;> simp only [baseV, Bool.false_eq_true] at hv <;> simp only [fp_cast]
        all_goals repeat' split
        all_goals exact ⟨_, rfl⟩
      refine ⟨.FPV e s y, max k m, ?_⟩
      rw [eval]
      simp only [eval_rm, up (le_max_left k m) hk, up (le_max_right k m) e1, hy]
    case SubString a b c =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, h1⟩, h2⟩, h3⟩ := h
      obtain ⟨x, m, hm⟩ := val_string ha (IH h1 fun x hx => by simp [occurs_free, hx])
      obtain ⟨y, k, hk⟩ := val_int hb (IH h2 fun x hx => by simp [occurs_free, hx])
      obtain ⟨z, l, hl⟩ := val_int hc (IH h3 fun x hx => by simp [occurs_free, hx])
      have h1 : m ≤ max m (max k l) := by omega
      have h2 : k ≤ max m (max k l) := by omega
      have h3 : l ≤ max m (max k l) := by omega
      rw [exists_comm]
      refine ⟨max m (max k l), ?_⟩
      rw [eval]
      simp only [eval_string, eval_int, up h1 hm, up h2 hk, up h3 hl]
      split <;> exact ⟨_, rfl⟩
    case SetAdd a b =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next T U ha hb =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      obtain rfl := ebeq_sound hU
      rw [ha] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      have hC := cmp_fo (A := A) (P := P) hO hc (max m k)
      obtain ⟨t, xs, rfl, hx, -⟩ := tcv_set hv
      obtain ⟨ys, hy⟩ := insert_val hO.rest hC hx hw
      exact ⟨_, max m k, by
        rw [eval]
        simp only [eval_set, set_elems, up (le_max_left m k) hm, up (le_max_right m k) hk, hy]
        rfl⟩
    case SubsetOf a b =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next T U ha hb =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      obtain rfl := ebeq_sound (Bool.and_eq_true_iff.mp hU).1
      rw [ha] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      have hC := cmp_fo (A := A) (P := P) hO hc (max m k)
      obtain ⟨t, xs, rfl, hx, -⟩ := tcv_set hv
      obtain ⟨u, ys, rfl, hy, -⟩ := tcv_set hw
      obtain ⟨zs, hz⟩ := subset_val hO.rest hC hy hx
      exact ⟨_, max m k, by
        rw [eval]
        simp only [eval_set, set_elems, up (le_max_left m k) hm, up (le_max_right m k) hk, hz]
        rfl⟩
    case SetIntersection a b =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next T U ha hb =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      obtain rfl := ebeq_sound (Bool.and_eq_true_iff.mp hU).1
      rw [ha] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      have hC := cmp_fo (A := A) (P := P) hO hc (max m k)
      obtain ⟨t, xs, rfl, hx, -⟩ := tcv_set hv
      obtain ⟨u, ys, rfl, hy, -⟩ := tcv_set hw
      obtain ⟨zs, hz⟩ := filter_val hO.rest hC (keep := true) hy hx
      exact ⟨_, max m k, by
        rw [eval]
        simp only [eval_set, set_elems, up (le_max_left m k) hm, up (le_max_right m k) hk, hz]
        rfl⟩
    case SetUnion a b =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next T U ha hb =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      obtain rfl := ebeq_sound hU
      rw [ha] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      have hC := cmp_fo (A := A) (P := P) hO hc (max m k)
      obtain ⟨t, xs, rfl, hx, -⟩ := tcv_set hv
      obtain ⟨u, ys, rfl, hy, -⟩ := tcv_set hw
      obtain ⟨zs, hz⟩ := insert_all_val hO.rest hC hx hy
      exact ⟨_, max m k, by
        rw [eval]
        simp only [eval_set, set_elems, up (le_max_left m k) hm, up (le_max_right m k) hk, hz]
        rfl⟩
    case SetDifference a b =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next T U ha hb =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      obtain rfl := ebeq_sound (Bool.and_eq_true_iff.mp hU).1
      rw [ha] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      have hC := cmp_fo (A := A) (P := P) hO hc (max m k)
      obtain ⟨t, xs, rfl, hx, -⟩ := tcv_set hv
      obtain ⟨u, ys, rfl, hy, -⟩ := tcv_set hw
      obtain ⟨zs, hz⟩ := filter_val hO.rest hC (keep := false) hy hx
      exact ⟨_, max m k, by
        rw [eval]
        simp only [eval_set, set_elems, up (le_max_left m k) hm, up (le_max_right m k) hk, hz]
        rfl⟩
    case ElementOfSet a b =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next U T ha hb =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      obtain rfl := ebeq_sound (Bool.and_eq_true_iff.mp hU).1
      rw [hb] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      have hC := cmp_fo (A := A) (P := P) hO hc (max m k)
      obtain ⟨t, xs, rfl, hx, -⟩ := tcv_set hw
      obtain ⟨b, hy⟩ := contains_val hO.rest hC hv hx
      exact ⟨_, max m k, by
        rw [eval]
        simp only [eval_set, set_elems, up (le_max_left m k) hm, up (le_max_right m k) hk, hy]
        rfl⟩
    case BagAdd a b =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next T U ha hb =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      obtain rfl := ebeq_sound (Bool.and_eq_true_iff.mp hU).1
      rw [ha] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      have hC := cmp_fo (A := A) (P := P) hO hc (max m k)
      obtain ⟨t, xs, rfl, hx, -⟩ := tcv_bag hv
      obtain ⟨j, hj⟩ := bag_get_val hO.rest hC hw hx
      obtain ⟨ys, hy⟩ := bag_set_val hC hw (k := j + 1) hx
      exact ⟨_, max m k, by
        rw [eval]
        simp only [eval_bag, bag_entries, up (le_max_left m k) hm, up (le_max_right m k) hk, hj, hy]
        rfl⟩
    case MultiplicityInBag a b =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next U T ha hb =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      obtain rfl := ebeq_sound (Bool.and_eq_true_iff.mp hU).1
      rw [hb] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      have hC := cmp_fo (A := A) (P := P) hO hc (max m k)
      obtain ⟨t, xs, rfl, hx, -⟩ := tcv_bag hw
      obtain ⟨j, hj⟩ := bag_get_val hO.rest hC hv hx
      exact ⟨_, max m k, by
        rw [eval]
        simp only [eval_bag, bag_entries, up (le_max_left m k) hm, up (le_max_right m k) hk, hj]
        rfl⟩
    case BagIntersection a b =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next T U ha hb =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      obtain rfl := ebeq_sound (Bool.and_eq_true_iff.mp hU).1
      rw [ha] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      have hC := cmp_fo (A := A) (P := P) hO hc (max m k)
      obtain ⟨t, xs, rfl, hx, -⟩ := tcv_bag hv
      obtain ⟨u, ys, rfl, hy, -⟩ := tcv_bag hw
      obtain ⟨zs, hz⟩ := bag_merge_val hO.rest hC (op := .IntersectionOp) hy (acc := []) (fun _ _ h => by cases h) hx
      exact ⟨_, max m k, by
        rw [eval]
        simp only [eval_bag, bag_entries, up (le_max_left m k) hm, up (le_max_right m k) hk, hz]
        rfl⟩
    case BagUnion a b =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next T U ha hb =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      obtain rfl := ebeq_sound (Bool.and_eq_true_iff.mp hU).1
      rw [ha] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      have hC := cmp_fo (A := A) (P := P) hO hc (max m k)
      obtain ⟨t, xs, rfl, hx, -⟩ := tcv_bag hv
      obtain ⟨u, ys, rfl, hy, -⟩ := tcv_bag hw
      obtain ⟨zs, hz⟩ := bag_add_all_val hO.rest hC hx hy
      exact ⟨_, max m k, by
        rw [eval]
        simp only [eval_bag, bag_entries, up (le_max_left m k) hm, up (le_max_right m k) hk, hz]
        rfl⟩
    case BagDifference a b =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next T U ha hb =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      obtain rfl := ebeq_sound (Bool.and_eq_true_iff.mp hU).1
      rw [ha] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      have hC := cmp_fo (A := A) (P := P) hO hc (max m k)
      obtain ⟨t, xs, rfl, hx, -⟩ := tcv_bag hv
      obtain ⟨u, ys, rfl, hy, -⟩ := tcv_bag hw
      obtain ⟨zs, hz⟩ := bag_merge_val hO.rest hC (op := .DifferenceOp) hy (acc := []) (fun _ _ h => by cases h) hx
      exact ⟨_, max m k, by
        rw [eval]
        simp only [eval_bag, bag_entries, up (le_max_left m k) hm, up (le_max_right m k) hk, hz]
        rfl⟩
    case MapApply a b =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next K V K' ha hb =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      obtain rfl := ebeq_sound (Bool.and_eq_true_iff.mp hU).1
      rw [ha] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      have hC := cmp_fo (A := A) (P := P) hO hc (max m k)
      obtain ⟨kt, t, xs, d, rfl, hx, -⟩ := tcv_map hv
      obtain ⟨r, hr⟩ := map_get_val hO.rest hC (d := d) hw fun k w hm => (hx k w hm).1
      exact ⟨r, max m k, by
        rw [eval]
        simp only [up (le_max_left m k) hm, up (le_max_right m k) hk, hr]⟩
    case MapUpdated a b c =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩, h3⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next K V K' V' ha hb hd =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      simp only [Bool.and_eq_true] at hU
      obtain rfl := ebeq_sound hU.1.1
      rw [ha] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      obtain ⟨u, l, hl, hu⟩ := typed hd h3 fun x hx => by simp [occurs_free, hx]
      have i1 : m ≤ max m (max k l) := by omega
      have i2 : k ≤ max m (max k l) := by omega
      have i3 : l ≤ max m (max k l) := by omega
      have hC := cmp_fo (A := A) (P := P) hO hc (max m (max k l))
      obtain ⟨kt, t, xs, d, rfl, hx, -⟩ := tcv_map hv
      obtain ⟨ys, hy⟩ := map_put_val hC (v := u) hw fun k w hm => (hx k w hm).1
      exact ⟨_, max m (max k l), by
        rw [eval]
        simp only [up i1 hm, up i2 hk, up i3 hl, hy]
        rfl⟩
    case MapMerge a b c =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨⟨⟨⟨R, hR⟩, hc⟩, h1⟩, h2⟩, h3⟩ := h
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next K0 K V K2 V2 ha hb hd =>
      split at hR
      rotate_left
      · cases hR
      next hU =>
      simp only [Bool.and_eq_true] at hU
      obtain rfl := ebeq_sound hU.1.1.1
      obtain rfl := ebeq_sound hU.1.1.2
      rw [ha] at hc
      obtain ⟨v, m, hm, hv⟩ := typed ha h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨w, k, hk, hw⟩ := typed hb h2 fun x hx => by simp [occurs_free, hx]
      obtain ⟨u, l, hl, hu⟩ := typed hd h3 fun x hx => by simp [occurs_free, hx]
      have i1 : m ≤ max m (max k l) := by omega
      have i2 : k ≤ max m (max k l) := by omega
      have i3 : l ≤ max m (max k l) := by omega
      have hC := cmp_fo (A := A) (P := P) hO hc (max m (max k l))
      obtain ⟨st, ks, rfl, hks, -⟩ := tcv_set hv
      obtain ⟨kt, t, xs, d, rfl, hx, -⟩ := tcv_map hw
      obtain ⟨kt', t', ys, d', rfl, hy, -⟩ := tcv_map hu
      obtain ⟨rs, hr⟩ := map_without_val hO.rest hC hks (xs := ys) fun k w hm => (hy k w hm).1
      obtain ⟨zs, hz⟩ := map_take_val hO.rest hC (xs := xs) (d := d) (fun k w hm => (hx k w hm).1) hks
        (all_map_without_kv (p := fun k _ => TCVA A P _ k) hr fun k w hm => (hy k w hm).1)
      exact ⟨_, max m (max k l), by
        rw [eval]
        simp only [eval_set, up i1 hm, up i2 hk, up i3 hl, set_elems, hr, hz]
        rfl⟩
    case FiniteSet es base =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨hc, h1⟩ := h
      obtain ⟨R, hR⟩ : ∃ R, tcE (pCs P) (pSs P) GT σ Γ (.FiniteSet es base) = some R := by
        cases hR : tcE (pCs P) (pSs P) GT σ Γ (.FiniteSet es base) with
        | none => rw [hR] at hc; simp [collArg] at hc
        | some R => exact ⟨R, rfl⟩
      rw [hR] at hc
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next As hAs =>
      split at hR
      rotate_left
      · cases hR
      next hA =>
      cases hR
      obtain ⟨xs, ⟨m, hm⟩, hx⟩ := valued_list hO (IHL h1 fun x hx => by simp [occurs_free, hx]) hAs
      obtain ⟨ys, hy⟩ := insert_all_val hO.rest (cmp_fo (A := A) (P := P) hO hc m) (xs := [])
        (fun _ h => by cases h) (tcvl_same hx fun A hm => ebeq_sound (List.all_eq_true.mp hA A hm))
      exact ⟨_, m, by rw [eval]; simp only [hm, hy]; rfl⟩
    case FiniteBag es base =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨hc, h1⟩ := h
      obtain ⟨R, hR⟩ : ∃ R, tcE (pCs P) (pSs P) GT σ Γ (.FiniteBag es base) = some R := by
        cases hR : tcE (pCs P) (pSs P) GT σ Γ (.FiniteBag es base) with
        | none => rw [hR] at hc; simp [collArg] at hc
        | some R => exact ⟨R, rfl⟩
      rw [hR] at hc
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next hP =>
      cases hR
      obtain ⟨m, hm⟩ := pairs_up (K := _) (V := .IntegerType) (O := O) (P := P) hO (env := .Env tys vs) fun k c hk => by
        have h0 := List.all_eq_true.mp h1 _ hk
        simp only [Bool.and_eq_true] at h0
        obtain ⟨t1, t2⟩ := tcP_mem (by simp only [Bool.and_eq_true] at hP; exact hP.2) hk
        exact ⟨typed t1 h0.1 fun x hx => by
            simp [occurs_free, occurs_free_entries_of_mem (.inl hx) hk],
          typed t2 h0.2 fun x hx => by simp [occurs_free, occurs_free_entries_of_mem (.inr hx) hk]⟩
      obtain ⟨ys, hy⟩ := bag_entries_val (cmp_fo (A := A) (P := P) hO hc m) hm (acc := []) (fun _ _ h => by cases h)
      exact ⟨_, m, by rw [eval]; simp only [hy]; rfl⟩
    case FiniteMap es d kt vt =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨hc, h2⟩, h1⟩ := h
      obtain ⟨R, hR⟩ : ∃ R, tcE (pCs P) (pSs P) GT σ Γ (.FiniteMap es d kt vt) = some R := by
        cases hR : tcE (pCs P) (pSs P) GT σ Γ (.FiniteMap es d kt vt) with
        | none => rw [hR] at hc; simp [collArg] at hc
        | some R => exact ⟨R, rfl⟩
      rw [hR] at hc
      simp only [tcE] at hR
      split at hR
      rotate_left
      · cases hR
      next V' hV' =>
      split at hR
      rotate_left
      · cases hR
      next hP =>
      cases hR
      simp only [Bool.and_eq_true] at hP
      obtain ⟨m, hm⟩ := pairs_up (O := O) (P := P) hO (env := .Env tys vs) fun k c hk => by
        have h0 := List.all_eq_true.mp h1 _ hk
        simp only [Bool.and_eq_true] at h0
        obtain ⟨t1, t2⟩ := tcP_mem hP.1.1 hk
        exact ⟨typed t1 h0.1 fun x hx => by
            simp [occurs_free, occurs_free_entries_of_mem (.inl hx) hk],
          typed t2 h0.2 fun x hx => by simp [occurs_free, occurs_free_entries_of_mem (.inr hx) hk]⟩
      obtain ⟨v, k, hk, -⟩ := typed hV' h2 fun x hx => by simp [occurs_free, hx]
      have hm' := fun a c h => (hm a c h).imp
        (Exists.imp fun _ => And.imp_left (up (le_max_left m k)))
        (Exists.imp fun _ => And.imp_left (up (le_max_left m k)))
      obtain ⟨ys, hy⟩ := map_entries_val (cmp_fo (A := A) (P := P) hO hc (max m k)) hm' (acc := []) (fun _ _ h => by cases h)
      exact ⟨_, max m k, by rw [eval]; simp only [hy, up (le_max_right m k) hk]; rfl⟩
    case LessThan a b =>
      obtain ⟨T, v, w, hT, hv, hw, m, h1, h2⟩ := two h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨r, hr⟩ := (ord_ops hT hv hw).1
      exact ⟨_, m, by rw [eval]; simp only [h1, h2, hr]; rfl⟩
    case LessEquals a b =>
      obtain ⟨T, v, w, hT, hv, hw, m, h1, h2⟩ := two h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨r, hr⟩ := (ord_ops hT hv hw).2
      exact ⟨_, m, by rw [eval]; simp only [h1, h2, hr]; rfl⟩
    case GreaterThan a b =>
      obtain ⟨T, v, w, hT, hv, hw, m, h1, h2⟩ := two h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨r, hr⟩ := (ord_ops hT hw hv).1
      exact ⟨_, m, by rw [eval]; simp only [h1, h2, hr]; rfl⟩
    case GreaterEquals a b =>
      obtain ⟨T, v, w, hT, hv, hw, m, h1, h2⟩ := two h fun x hx => by simpa [occurs_free] using hx
      obtain ⟨r, hr⟩ := (ord_ops hT hw hv).2
      exact ⟨_, m, by rw [eval]; simp only [h1, h2, hr]; rfl⟩
    case StringLength a =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨c, m, hm⟩ := val_string h.1 (IH h.2 fun x hx => by simp [occurs_free, hx])
      exact ⟨_, m, by rw [eval]; simp only [eval_string, hm]; rfl⟩
    case StringConcat a b =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨ha, hb⟩, h1⟩, h2⟩ := h
      obtain ⟨c, m, hm⟩ := val_string ha (IH h1 fun x hx => by simp [occurs_free, hx])
      obtain ⟨d, k, hk⟩ := val_string hb (IH h2 fun x hx => by simp [occurs_free, hx])
      refine ⟨.StringV (append_chars c d), max m k, ?_⟩
      rw [eval]
      simp only [eval_string, eval_up hO (le_max_left m k) hm, eval_up hO (le_max_right m k) hk]
    case Tuple es =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨h1, As, hAs⟩ := h
      obtain ⟨xs, ⟨m, hm⟩, -⟩ := valued_list hO (IHL h1 fun x hx => by simpa [occurs_free] using hx) hAs
      exact ⟨_, m, by rw [eval]; simp only [hm]; rfl⟩
    case TupleSelect a i =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨T, hT⟩, h1⟩ := h
      obtain ⟨v, ⟨m, hm⟩, hv⟩ := IH h1 fun x hx => by simpa [occurs_free] using hx
      simp only [tcE] at hT
      split at hT
      rotate_left
      · cases hT
      next Ts ha =>
      split at hT
      rotate_left
      · cases hT
      next hi =>
      obtain ⟨xs, rfl, hx⟩ := tcv_tuple (hv _ ha)
      obtain ⟨r, hr⟩ := nth_get (xs := xs) hi (by
        rw [← tcvl_length hx]; exact (List.getElem?_eq_some_iff.mp hT).1)
      exact ⟨r, m, by rw [eval]; simp only [hm, hr]⟩
    case ADT c tps es =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨hc, h1⟩, As, hAs⟩ := h
      obtain ⟨xs, ⟨m, hm⟩, -⟩ := valued_list hO (IHL h1 fun x hx => by simp [occurs_free, hx]) hAs
      refine ⟨.ADTV c (erase_all (O.resolve_all (env_types (.Env tys vs)) tps)) xs, m, ?_⟩
      rw [eval]
      simp only [hm]
      obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
      unfold plainCtor at hc
      simp only [pCs, pSs] at hc
      split at hc
      · next hk =>
        split at hc
        · next hs => simp only [construct, hk, hs]
        · cases hc
      · cases hc
    case IsConstructor a c =>
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨T, hT⟩, h1⟩ := h
      obtain ⟨v, ⟨m, hm⟩, hv⟩ := IH h1 fun x hx => by simpa [occurs_free] using hx
      simp only [tcE] at hT
      split at hT
      · next s tps ha =>
        cases hv _ ha with
        | base h => simp [baseV] at h
        | adt => exact ⟨_, m, by rw [eval]; simp only [hm]; rfl⟩
      · cases hT
    case ADTSelector a f =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h⟩ := h
      split at h
      rotate_left
      · cases h
      next s tps ha =>
      obtain ⟨v, ⟨m, hm⟩, hv⟩ := IH h1 fun x hx => by simp [occurs_free, hx]
      obtain ⟨c, xs, Fs, rfl, hFs, hx⟩ := tcv_adt (hv _ ha)
      suffices hs : ∃ k s' fs r, lookup_ctor (pCs P) c = .Ok (.Constructor k s' fs) ∧
          select_field fs xs f = .Ok r by
        obtain ⟨k, s', fs, r, hk, hr⟩ := hs
        refine ⟨r, m, ?_⟩
        rw [eval]
        obtain ⟨_, cs, _, _, _, _⟩ := P
        simp only [pCs] at hk
        simp only [hm, hk, hr]
      unfold ctorTys at hFs
      split at hFs
      rotate_left
      · cases hFs
      next k s' fs _ tparams _ _ hk _ =>
      split at hFs
      rotate_left
      · cases hFs
      next hss =>
      cases hFs
      simp only [Bool.and_eq_true, beq_iff_eq] at hss
      have hf := List.all_eq_true.mp h _ (lookup_ctor_mem' hk)
      simp only [hss.1, bne_self_eq_false, Bool.false_or] at hf
      obtain ⟨r, hr⟩ := select_field_any (xs := xs) (by
        rw [← tcvl_length hx, erase_all_len, List.length_map]) hf
      exact ⟨k, s', fs, r, hk, hr⟩
    case Application f es =>
      rw [Bool.or_eq_true] at h
      rcases h with ht | h
      · obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp ht
        obtain ⟨v, m, hm, -⟩ := hasTyE_sound hO hGT n hag hTI S F Γ _ vs hT hL hRt hV hB hF hS
        exact ⟨v, m, hm⟩
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h⟩ := h
      split at h
      rotate_left
      · cases h
      next As hAs =>
      obtain ⟨xs, ⟨m, hm⟩, hx⟩ := valued_list hO (IHL h1 fun x hx => by simp [occurs_free, hx]) hAs
      -- the function value has a value at them
      suffices hf : ∃ w k r, eval O P true k (.Env tys vs) f = .Ok w ∧ Has O P w xs r by
        obtain ⟨w, k, r, hw, l, hl⟩ := hf
        refine ⟨r, max (max m k) l, ?_⟩
        rw [eval, eval_up hO (le_trans (le_max_right m k) (le_max_left _ l)) hw]
        simp only [(up_list hO (le_trans (le_max_left m k) (le_max_left _ l)) es) hm]
        exact (hO.apply (le_max_right _ l) w xs).ok hl
      split at h
      · next x =>
        split at h
        rotate_left
        · cases h
        next Ts hTs =>
        simp only [Bool.and_eq_true] at h
        obtain rfl := ebeqs_sound h.2
        obtain ⟨w, hw⟩ := (hB x (by simp [occurs_free])).1 h.1
        obtain ⟨r, hr⟩ := hF x _ w hTs hw xs hx
        exact ⟨w, 0, r, by simp [eval, env_vars, hw], hr⟩
      · next ps b =>
        simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at h
        obtain ⟨⟨hl, T, hT⟩, h⟩ := h
        obtain ⟨bs, hbs⟩ := Inox.Lowered.bind_all_ok' (hl.trans (tcvl_length hx))
        have hocc : ∀ x, mem_id x (param_ids ps) = false → occurs_free x b = true →
            occurs_free x (.Lambda ps b) = true := fun x h1 h2 => by simp [occurs_free, h1, h2]
        have hB' : CtxBound Γ vs (.Lambda ps b) := fun x hx => hB x (by
          rw [occurs_free, hx, Bool.true_or])
        have hLb : LamsAt A P GT σ Γ tys (sort_bindings (trim_vars (.Lambda ps b) [] vs))
            ((param_ids ps).zip As ++ Γ) b := by
          simp only [tcE, hAs] at hT
          split at hT
          rotate_left
          · cases hT
          next Ts' U' As' hU hA' =>
          cases hA'
          obtain ⟨V, hb, he⟩ := Option.map_eq_some_iff.mp hU
          cases he
          split at hT
          rotate_left
          · cases hT
          next he =>
          have he := ebeqs_sound he
          subst he
          exact EvalAdmits.apply (tys := tys) hGT hb hB'.trim (ctxV_trim hV _) hag
            (hL.at (.kid (by simp [valKids]) .lam) hb hag hB'.trim (ctxV_trim hV _)
              (hRt.at fun x hx => Inox.Canon.lookup_sort_trim hx vs)).2
        obtain ⟨r, ⟨k, hk⟩, -⟩ := valuedS_sound hO hGT n hag hTI _ _ _ b
          (append_env bs (sort_bindings (trim_vars (.Lambda ps b) [] vs))) h hLb
          (Rooted.bind ⟨[], rfl, fun _ _ => rfl⟩ hl hbs)
          (ctxV_bind (ctxV_trim hV _) (by rw [tcL_erased' hAs]; exact hx) hbs)
          (CtxBound.bind hl hbs fun x h1 h2 => hB'.trim x (hocc x h1 h2))
          (funsV_bind (fun f Ts w hf hw => hF f Ts w hf (lookup_trim_ok hw).2) hbs
            (q := fun f => !mem_id f (param_ids ps)) (fun f hf hm => by
              simp [Inox.Canon.mem_id_iff.mpr hm] at hf))
          (tysV_filter (q := fun x => !mem_id x (param_ids ps))
            (tysV_filter (q := fun x => occurs_free x (.Lambda ps b)) hS
              fun x hx => Inox.Canon.lookup_sort_trim hx vs)
            fun x hx => Inox.Bridge.lookup_bind_not _ hbs fun hm => by
              simp [Inox.Canon.mem_id_iff.mpr hm] at hx)
        refine ⟨_, 0, r, by rw [eval], max k 0 + 1, ?_⟩
        have hn : ¬ (max k 0 + 1 ≤ 0) := by omega
        simp only [apply, capture, hn, hbs, dite_false, add_sub_cancel_right]
        exact eval_up hO (le_max_left _ _) hk
      · cases h
    case FunctionInvocation f tps es =>
      cases tps with
      | cons => simp at h
      | nil =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h⟩ := h
      split at h
      rotate_left
      · cases h
      next As hAs =>
      obtain ⟨xs, ⟨m, hm⟩, hx⟩ := valued_list hO (IHL h1 fun x hx => by simp [occurs_free, hx]) hAs
      split at h
      rotate_left
      · cases h
      next g ids ptys res b hg =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hl, h⟩ := h
      obtain ⟨bs, hbs⟩ := Inox.Lowered.bind_all_ok' (hl.trans (tcvl_length hx))
      have hap : append_env bs [] = bs := by rw [append_env_list, List.append_nil]
      obtain ⟨r, ⟨k, hk⟩, -⟩ := valuedS_sound (A := .none O) hO hGT n tyAgree_nil (.inl fun _ _ _ => trivial) [] [] (ids.zip As) b bs h
        (lamsOk_none.root (.inl fun _ _ _ => trivial)) rooted_self (by
          have := ctxV_bind (A := .none O) (P := P) (ctxV_nil (vs := [])) (ids := ids) (Ts := As)
            (by rw [tcL_erased' hAs]; exact hx.weak) hbs
          rwa [List.append_nil, hap] at this)
        (by
          have := CtxBound.bind (Γ := []) (vs := []) (b := b) hl hbs fun x _ _ => by
            simp [ibVarTy, lookup_var]
          rwa [List.append_nil, hap] at this)
        (fun _ _ _ hf => by simp at hf) tysV_nil
      refine ⟨r, max m (max k 0 + 1), ?_⟩
      rw [eval, up_list hO (le_max_left _ _) es hm]
      obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
      simp only [pFs] at hg
      have hn : ¬ (max m (max k 0 + 1) ≤ 0) := by omega
      simp only [call, hn, hg, hbs, bind_types, dite_false]
      exact eval_up hO (by omega) hk
  termination_by n => n

theorem hasTyE_sound (hO : EvalOk O P) {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT) :
    ∀ (n : Nat) {A : Ask} [EvalAdmits A P] [CollsOk A O P] {σ : List (Id × Ty)} {tys : List TypeBinding} (_ : TyAgree σ tys)
      (_ : TysInv A P σ tys) (S : List (Id × Ty)) (F : List (Id × List Ty)) (Γ : List (Id × Ty)) (e : Expr) (vs : List Binding)
      {Γ0 : List (Id × Ty)} {vs0 : List Binding} {T : Ty},
      hasTyE (pFs P) (pCs P) (pSs P) GT n σ S F Γ e = some T → LamsAt A P GT σ Γ0 tys vs0 Γ e →
      Rooted Γ0 vs0 Γ vs → CtxVA A P Γ vs →
      CtxBound Γ vs e → FunsV A O P F vs → TysV O P S vs →
      ∃ v m, eval O P true m (.Env tys vs) e = .Ok v ∧ O.has_type P (.Env [] []) v T = true
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _ => by simp [hasTyE] at h
  | n + 1, A, _, _, σ, tys, hag, hTI, S, F, Γ, e, vs, Γ0, vs0, T, h, hL, hRt, hV, hB, hF, hS => by
    have hne : S.isEmpty = false := by
      cases hS0 : S.isEmpty
      · rfl
      · exfalso; cases e <;> simp [hasTyE, hS0] at h
    have hne' : S ≠ [] := fun h0 => by simp [h0] at hne
    obtain ⟨hSo, hTW, hft⟩ := hS.1 hne'
    have hsh : ∀ {T : Ty}, shOf (pCs P) (pSs P) GT σ Γ e (valuedS (pFs P) (pCs P) (pSs P) GT n σ S F Γ e) = some T →
        ∃ v m, eval O P true m (.Env tys vs) e = .Ok v ∧ O.has_type P (.Env [] []) v T = true := by
      intro T h
      unfold shOf at h
      cases hTc : tcE (pCs P) (pSs P) GT σ Γ e with
      | none => rw [hTc] at h; cases h
      | some Tc =>
        rw [hTc] at h
        by_cases hc : (shTy (pSs P) (shSorts (pCs P) (pSs P)) (fun _ => true) Tc &&
            valuedS (pFs P) (pCs P) (pSs P) GT n σ S F Γ e) = true
        · simp only [hc, ↓reduceIte, Option.some.injEq] at h
          subst h
          simp only [Bool.and_eq_true] at hc
          obtain ⟨v, ⟨m, hm⟩, hv⟩ := valuedS_sound hO hGT n hag hTI S F Γ e vs hc.2 hL hRt hV hB hF hS
          exact ⟨v, m, hm, (has_type_sh hSo hTW hTW _ Tc v [] (Nat.lt_succ_self _) hc.1).mpr
            (tcv_valTy (hv Tc hTc))⟩
        · simp [hc] at h
    cases e <;> simp only [hasTyE, hne, Bool.false_eq_true, ↓reduceIte] at h
    case Variable x =>
      cases hU : S.lookup x with
      | some U =>
        rw [hU] at h
        dsimp only at h
        cases h
        obtain ⟨v, hv, ht⟩ := hS.2 x _ hU
        exact ⟨v, 0, by simp [eval, env_vars, hv], ht⟩
      | none =>
        rw [hU] at h
        exact hsh h
    case Application f es =>
      split at h
      · next Ts U As hf hes =>
        split at h
        · next he =>
          cases h
          obtain rfl := ebeqs_sound he
          obtain ⟨w, k, hw, htw⟩ := hasTyE_sound hO hGT n hag hTI S F Γ f vs hf
            (fun Δ ps b hm => hL Δ ps b (.kid (by simp [valKids]) hm)) hRt hV
            (fun x hx => hB x (by simp [occurs_free, hx])) hF hS
          have hargs : ∀ (l : List Expr) (Bs : List Ty), (∀ a ∈ l, a ∈ es) →
              l.mapM (hasTyE (pFs P) (pCs P) (pSs P) GT n σ S F Γ) = some Bs →
              ∃ xs m, eval_list O P true m (.Env tys vs) l = .Ok xs ∧
                List.Forall₂ (fun x B => O.has_type P (.Env [] []) x B = true) xs Bs := by
            intro l
            induction l with
            | nil =>
              intro Bs _ h
              simp only [List.mapM_nil] at h
              cases h
              exact ⟨[], 0, by simp [eval_list], .nil⟩
            | cons a l ih =>
              intro Bs hm h
              rw [List.mapM_cons] at h
              cases ha : hasTyE (pFs P) (pCs P) (pSs P) GT n σ S F Γ a with
              | none => simp [ha] at h
              | some B =>
              cases hl : l.mapM (hasTyE (pFs P) (pCs P) (pSs P) GT n σ S F Γ) with
              | none => simp [ha, hl] at h
              | some Bs' =>
              simp [ha, hl] at h
              subst h
              have hae := hm a (.head _)
              obtain ⟨v, m, hv, htv⟩ := hasTyE_sound hO hGT n hag hTI S F Γ a vs ha
                (fun Δ ps b hm' => hL Δ ps b (.kid (by simp [valKids, hae]) hm')) hRt hV
                (fun x hx => hB x (by simp [occurs_free, occurs_free_exprs_of_mem hx hae])) hF hS
              obtain ⟨xs, k, hk, hxs⟩ := ih Bs' (fun b hb => hm b (.tail _ hb)) hl
              refine ⟨v :: xs, max m k, ?_, .cons htv hxs⟩
              rw [eval_list, eval_up hO (le_max_left m k) hv]
              simp only [(up_list hO (le_max_right m k) l) hk]
          obtain ⟨xs, m, hm, hxs⟩ := hargs es As (fun _ h => h) hes
          have hav : O.have_types P (.Env [] []) xs As = true :=
            (Inox.Lowered.have_types_iff hSo hTW.toAnswered).mpr hxs
          obtain ⟨ps, body, cenv, rfl, -, hfh, hfr, -⟩ :=
            (Inox.Lowered.has_type_fn hSo hTW.toAnswered).mp htw
          obtain ⟨l, r, hl⟩ := terminates_apply hSo hTW.toAnswered hft hfr hav
          refine ⟨r, max (max m k) l, ?_,
            Inox.Lowered.function_has_type_apply hSo hTW.toAnswered hfh hl hav⟩
          rw [eval, eval_up hO (le_trans (le_max_right m k) (le_max_left _ l)) hw]
          simp only [(up_list hO (le_trans (le_max_left m k) (le_max_left _ l)) es) hm]
          exact (hO.apply (le_max_right _ l) _ xs).ok hl
        · exact hsh h
      · exact hsh h
    case Let y v b =>
      split at h
      · next T0 Tc hv hTc =>
        split at h
        · next U hb =>
          cases h
          have hLv : LamsAt A P GT σ Γ0 tys vs0 Γ v := fun Δ ps b hm => hL Δ ps b (.letA hm)
          have hBv : CtxBound Γ vs v := fun x hx => hB x (by simp [occurs_free, hx])
          obtain ⟨w, m, hm, hw⟩ := hasTyE_sound hO hGT n hag hTI S F Γ v vs hv hLv hRt hV hBv hF hS
          have hwc := tcva_eval_at hO.rest hO.call m GT hGT σ Γ v Tc tys vs Γ0 vs0 hTc hLv hRt hV hBv hag
            w hm
          have hb1 : bind_all [y] [w] = .Ok [.Binding y w] := by simp [bind_all]
          obtain ⟨r, k, hk, hr⟩ := hasTyE_sound hO hGT n hag hTI _ _ _ b (.Binding y w :: vs) hb
            (fun Δ ps b hm => hL Δ ps b (.letV hTc hm)) (hRt.cons y Tc w) (ctxV_cons hV y hwc)
            (CtxBound.cons (fun x hxy hx => hB x (by simp [occurs_free, hx, hxy])) Tc w)
            (by
              have := funsV_bind hF hb1 (q := fun f => f != y) (by simp)
              simpa [append_env] using this)
            (tysV_cons hS hne' hw)
          refine ⟨r, max m k, ?_, hr⟩
          rw [eval, eval_up hO (le_max_left m k) hm]
          exact eval_up hO (le_max_right m k) hk
        · exact hsh h
      · exact hsh h
    case IfExpr c t f =>
      split at h
      · next hc =>
        split at h
        · next T1 U ht hf =>
          split at h
          · next he =>
            cases h
            obtain rfl := ebeq_sound he
            simp only [Bool.and_eq_true] at hc
            obtain ⟨b, m, hm⟩ := val_bool hc.1 (valuedS_sound hO hGT n hag hTI S F Γ c vs hc.2
              (fun Δ ps b hm => hL Δ ps b (.kid (by simp [valKids]) hm)) hRt hV
              (fun x hx => hB x (by simp [occurs_free, hx])) hF hS)
            obtain ⟨v, k, hk, hvT⟩ := hasTyE_sound hO hGT n hag hTI S F Γ t vs ht
              (fun Δ ps b hm => hL Δ ps b (.kid (by simp [valKids]) hm)) hRt hV
              (fun x hx => hB x (by simp [occurs_free, hx])) hF hS
            obtain ⟨w, l, hl, hwT⟩ := hasTyE_sound hO hGT n hag hTI S F Γ f vs hf
              (fun Δ ps b hm => hL Δ ps b (.kid (by simp [valKids]) hm)) hRt hV
              (fun x hx => hB x (by simp [occurs_free, hx])) hF hS
            cases b
            · refine ⟨w, max m l, ?_, hwT⟩
              rw [eval]
              simp only [eval_bool, eval_up hO (le_max_left m l) hm, Bool.false_eq_true, dite_false]
              exact eval_up hO (le_max_right m l) hl
            · refine ⟨v, max m k, ?_, hvT⟩
              rw [eval]
              simp only [eval_bool, eval_up hO (le_max_left m k) hm, dite_true]
              exact eval_up hO (le_max_right m k) hk
          · exact hsh h
        · exact hsh h
      · exact hsh h
    all_goals exact hsh h
  termination_by n => n
end

theorem valued_sound (hO : EvalOk O P) {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT) :
    ∀ (n : Nat) {A : Ask} [EvalAdmits A P] [CollsOk A O P] {σ : List (Id × Ty)} {tys : List TypeBinding} (_ : TyAgree σ tys)
      (_ : TysInv A P σ tys) (F : List (Id × List Ty)) (Γ : List (Id × Ty)) (e : Expr) (vs : List Binding),
      valued (pFs P) (pCs P) (pSs P) GT n σ F Γ e = true → LamsOk A P GT σ Γ e → CtxVA A P Γ vs → CtxBound Γ vs e → FunsV A O P F vs →
      Val A O P GT σ tys Γ vs e := by
  intro n A _ _ σ tys hag hTI F Γ e vs h hL hV hB hF
  exact valuedS_sound hO hGT n hag hTI [] F Γ e vs h (hL.root (Γ0 := []) (vs0 := vs) hTI) rooted_self hV hB
    hF tysV_nil

end Inox.Joined
