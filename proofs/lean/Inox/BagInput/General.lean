/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.BagNames
import Inox.BagValues
import Inox.Joined
import Inox.Merged

/-!
# General bag input encoding check and soundness

Supports inputs with bags of arbitrary equality-preserving element types (integers, Booleans,
primitives, type parameters, tuples, and non-custom-equality datatypes without bags), including
multiple distinct bag element types in the same program, as well as user-defined functions and
datatypes shared between `R0` and `Re`.
-/

namespace Inox.BagInput.General

open Inox.Semantics Inox.Bags Inox.Joined Inox.Simplified

abbrev BagNames := Inox.Bags.Names

def lookupSortKey (sorts : List (Id × List Id)) (s : Id) : Option (List Id) :=
  List.lookup s sorts

/-! ## Complete structural equality on types, parameters, and expressions -/

def allEq {α : Type} (eq : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | x :: xs, y :: ys => eq x y && allEq eq xs ys
  | _, _ => false

theorem allEq_eq {α : Type} {eq : α → α → Bool} :
    ∀ {xs ys : List α}, (∀ x ∈ xs, ∀ y, eq x y = true → x = y) →
      allEq eq xs ys = true → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, h, he => by
    simp only [allEq, Bool.and_eq_true] at he
    rw [h x List.mem_cons_self y he.1,
      allEq_eq (fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b hb) he.2]
  | [], _ :: _, _, he | _ :: _, [], _, he => by simp [allEq] at he

def tyEqStep (eqT : Ty → Ty → Bool) (eqP : Param → Param → Bool) (eqE : Expr → Expr → Bool)
    (a b : Ty) : Bool :=
  match a, b with
  | .IntegerType, .IntegerType => true
  | .BooleanType, .BooleanType => true
  | .UnitType, .UnitType => true
  | .CharType, .CharType => true
  | .RealType, .RealType => true
  | .StringType, .StringType => true
  | .BVType s w, .BVType s' w' => s == s' && w == w'
  | .FPType e s, .FPType e' s' => e == e' && s == s'
  | .RoundingModeType, .RoundingModeType => true
  | .TypeParameter x, .TypeParameter y => x == y
  | .TupleType ts, .TupleType us => allEq eqT ts us
  | .SetType t, .SetType u => eqT t u
  | .BagType t, .BagType u => eqT t u
  | .MapType k v, .MapType k' v' => eqT k k' && eqT v v'
  | .FunctionType ts u, .FunctionType ts' u' => allEq eqT ts ts' && eqT u u'
  | .ADTType s ts, .ADTType s' ts' => s == s' && allEq eqT ts ts'
  | .RefinementType x t p, .RefinementType x' t' p' => x == x' && eqT t t' && eqE p p'
  | .PropType, .PropType => true
  | .PiType ps u, .PiType ps' u' => allEq eqP ps ps' && eqT u u'
  | .SigmaType ps u, .SigmaType ps' u' => allEq eqP ps ps' && eqT u u'
  | _, _ => false

theorem tyEqStep_sound {eqT : Ty → Ty → Bool} {eqP : Param → Param → Bool} {eqE : Expr → Expr → Bool}
    (hT : ∀ a b, eqT a b = true → a = b) (hP : ∀ p q, eqP p q = true → p = q)
    (hE : ∀ e f, eqE e f = true → e = f) {a b : Ty}
    (h : tyEqStep eqT eqP eqE a b = true) : a = b := by
  unfold tyEqStep at h
  split at h <;>
    (try exact absurd h Bool.false_ne_true) <;>
    (try exact rfl) <;>
    (try simp only [Bool.and_eq_true, beq_iff_eq] at h) <;>
    first
    | (rw [h.1, h.2]; done)
    | (rw [h]; done)
    | (rw [allEq_eq (fun _ _ _ hz => hT _ _ hz) h]; done)
    | (rw [hT _ _ h]; done)
    | (rw [hT _ _ h.1, hT _ _ h.2]; done)
    | (rw [allEq_eq (fun _ _ _ hz => hT _ _ hz) h.1, hT _ _ h.2]; done)
    | (rw [h.1, allEq_eq (fun _ _ _ hz => hT _ _ hz) h.2]; done)
    | (rw [h.1.1, hT _ _ h.1.2, hE _ _ h.2]; done)
    | (rw [allEq_eq (fun _ _ _ hz => hP _ _ hz) h.1, hT _ _ h.2]; done)

def exprEqG1 (eqE : Expr → Expr → Bool) (eqT : Ty → Ty → Bool) (eqP : Param → Param → Bool)
    (e e' : Expr) : Bool :=
  match e, e' with
  | .Assume p b, .Assume p' b' => eqE p p' && eqE b b'
  | .Variable x, .Variable y => x == y
  | .Let x a b, .Let y a' b' => x == y && eqE a a' && eqE b b'
  | .Application f es, .Application f' es' => eqE f f' && allEq eqE es es'
  | .Lambda ps b, .Lambda ps' b' => allEq eqP ps ps' && eqE b b'
  | .Forall ps b, .Forall ps' b' => allEq eqP ps ps' && eqE b b'
  | .UninterpretedCall f ts es, .UninterpretedCall f' ts' es' => f == f' && allEq eqT ts ts' && allEq eqE es es'
  | .Error, .Error => true
  | .FunctionInvocation f ts es, .FunctionInvocation f' ts' es' => f == f' && allEq eqT ts ts' && allEq eqE es es'
  | .IfExpr c a b, .IfExpr c' a' b' => eqE c c' && eqE a a' && eqE b b'
  | .CharLiteral a, .CharLiteral b => a == b
  | .BVLiteral s w x, .BVLiteral s' w' x' => s == s' && w == w' && x == x'
  | .IntegerLiteral a, .IntegerLiteral b => a == b
  | .FractionLiteral a b, .FractionLiteral c d => a == c && b == d
  | .FPLiteral a b c, .FPLiteral d f g => a == d && b == f && c == g
  | .BooleanLiteral a, .BooleanLiteral b => a == b
  | .StringLiteral a, .StringLiteral b => a == b
  | .UnitLiteral, .UnitLiteral => true
  | .RoundNearestTiesToEven, .RoundNearestTiesToEven => true
  | .RoundNearestTiesToAway, .RoundNearestTiesToAway => true
  | .RoundTowardPositive, .RoundTowardPositive => true
  | .RoundTowardNegative, .RoundTowardNegative => true
  | .RoundTowardZero, .RoundTowardZero => true
  | .ADT c ts es, .ADT c' ts' es' => c == c' && allEq eqT ts ts' && allEq eqE es es'
  | .IsConstructor a c, .IsConstructor a' c' => c == c' && eqE a a'
  | .ADTSelector a f, .ADTSelector a' f' => f == f' && eqE a a'
  | _, _ => false

theorem exprEqG1_sound {eqE : Expr → Expr → Bool} {eqT : Ty → Ty → Bool} {eqP : Param → Param → Bool}
    (hE : ∀ a b, eqE a b = true → a = b) (hT : ∀ a b, eqT a b = true → a = b)
    (hP : ∀ a b, eqP a b = true → a = b) {e e' : Expr}
    (h : exprEqG1 eqE eqT eqP e e' = true) : e = e' := by
  unfold exprEqG1 at h
  split at h <;>
    (try exact absurd h Bool.false_ne_true) <;>
    (try exact rfl) <;>
    (try simp only [Bool.and_eq_true, beq_iff_eq] at h) <;>
    first
    | (rw [h]; done)
    | (rw [hE _ _ h.1, hE _ _ h.2]; done)
    | (rw [h.1.1, hE _ _ h.1.2, hE _ _ h.2]; done)
    | (rw [hE _ _ h.1, allEq_eq (fun _ _ _ hz => hE _ _ hz) h.2]; done)
    | (rw [allEq_eq (fun _ _ _ hz => hP _ _ hz) h.1, hE _ _ h.2]; done)
    | (rw [h.1.1, allEq_eq (fun _ _ _ hz => hT _ _ hz) h.1.2, allEq_eq (fun _ _ _ hz => hE _ _ hz) h.2]; done)
    | (rw [hE _ _ h.1.1, hE _ _ h.1.2, hE _ _ h.2]; done)
    | (rw [h.1.1, h.1.2, h.2]; done)
    | (rw [h.1, h.2]; done)
    | (rw [h.1, hE _ _ h.2]; done)

def exprEqG2 (eqE : Expr → Expr → Bool) (e e' : Expr) : Bool :=
  match e, e' with
  | .Equals a b, .Equals a' b' => eqE a a' && eqE b b'
  | .And es, .And es' => allEq eqE es es'
  | .Or es, .Or es' => allEq eqE es es'
  | .Implies a b, .Implies a' b' => eqE a a' && eqE b b'
  | .Not a, .Not a' => eqE a a'
  | .StringConcat a b, .StringConcat a' b' => eqE a a' && eqE b b'
  | .SubString a b c, .SubString a' b' c' => eqE a a' && eqE b b' && eqE c c'
  | .StringLength a, .StringLength a' => eqE a a'
  | .Plus a b, .Plus a' b' => eqE a a' && eqE b b'
  | .Minus a b, .Minus a' b' => eqE a a' && eqE b b'
  | .UMinus a, .UMinus a' => eqE a a'
  | .Times a b, .Times a' b' => eqE a a' && eqE b b'
  | .Division a b, .Division a' b' => eqE a a' && eqE b b'
  | .Remainder a b, .Remainder a' b' => eqE a a' && eqE b b'
  | .Modulo a b, .Modulo a' b' => eqE a a' && eqE b b'
  | .LessThan a b, .LessThan a' b' => eqE a a' && eqE b b'
  | .GreaterThan a b, .GreaterThan a' b' => eqE a a' && eqE b b'
  | .LessEquals a b, .LessEquals a' b' => eqE a a' && eqE b b'
  | .GreaterEquals a b, .GreaterEquals a' b' => eqE a a' && eqE b b'
  | .BVNot a, .BVNot a' => eqE a a'
  | .BVAnd a b, .BVAnd a' b' => eqE a a' && eqE b b'
  | .BVOr a b, .BVOr a' b' => eqE a a' && eqE b b'
  | .BVXor a b, .BVXor a' b' => eqE a a' && eqE b b'
  | .BVShiftLeft a b, .BVShiftLeft a' b' => eqE a a' && eqE b b'
  | .BVAShiftRight a b, .BVAShiftRight a' b' => eqE a a' && eqE b b'
  | .BVLShiftRight a b, .BVLShiftRight a' b' => eqE a a' && eqE b b'
  | .BVNarrowingCast a w, .BVNarrowingCast a' w' => w == w' && eqE a a'
  | .BVWideningCast a w, .BVWideningCast a' w' => w == w' && eqE a a'
  | .BVUnsignedToSigned a, .BVUnsignedToSigned a' => eqE a a'
  | .BVSignedToUnsigned a, .BVSignedToUnsigned a' => eqE a a'
  | .BVToInt a, .BVToInt a' => eqE a a'
  | .IntToBV w s a, .IntToBV w' s' a' => w == w' && s == s' && eqE a a'
  | _, _ => false

theorem exprEqG2_sound {eqE : Expr → Expr → Bool} (hE : ∀ a b, eqE a b = true → a = b)
    {e e' : Expr} (h : exprEqG2 eqE e e' = true) : e = e' := by
  unfold exprEqG2 at h
  split at h <;>
    (try exact absurd h Bool.false_ne_true) <;>
    (try simp only [Bool.and_eq_true, beq_iff_eq] at h) <;>
    first
    | (rw [hE _ _ h]; done)
    | (rw [allEq_eq (fun _ _ _ hz => hE _ _ hz) h]; done)
    | (rw [hE _ _ h.1, hE _ _ h.2]; done)
    | (rw [hE _ _ h.1.1, hE _ _ h.1.2, hE _ _ h.2]; done)
    | (rw [h.1, hE _ _ h.2]; done)
    | (rw [h.1.1, h.1.2, hE _ _ h.2]; done)

def exprEqG3 (eqE : Expr → Expr → Bool) (e e' : Expr) : Bool :=
  match e, e' with
  | .FPEquals a b, .FPEquals a' b' => eqE a a' && eqE b b'
  | .FPAdd m a b, .FPAdd m' a' b' => eqE m m' && eqE a a' && eqE b b'
  | .FPSub m a b, .FPSub m' a' b' => eqE m m' && eqE a a' && eqE b b'
  | .FPUMinus a, .FPUMinus a' => eqE a a'
  | .FPFMA m a b c, .FPFMA m' a' b' c' => eqE m m' && eqE a a' && eqE b b' && eqE c c'
  | .FPMul m a b, .FPMul m' a' b' => eqE m m' && eqE a a' && eqE b b'
  | .FPDiv m a b, .FPDiv m' a' b' => eqE m m' && eqE a a' && eqE b b'
  | .FPAbs a, .FPAbs a' => eqE a a'
  | .FPMax a b, .FPMax a' b' => eqE a a' && eqE b b'
  | .FPMin a b, .FPMin a' b' => eqE a a' && eqE b b'
  | .FPRound m a, .FPRound m' a' => eqE m m' && eqE a a'
  | .Sqrt m a, .Sqrt m' a' => eqE m m' && eqE a a'
  | .FPCast e s m a, .FPCast e' s' m' a' => e == e' && s == s' && eqE m m' && eqE a a'
  | .FPFromBinary e s a, .FPFromBinary e' s' a' => e == e' && s == s' && eqE a a'
  | .FPToBV w s m a, .FPToBV w' s' m' a' => w == w' && s == s' && eqE m m' && eqE a a'
  | .FPToReal a, .FPToReal a' => eqE a a'
  | .FPLessThan a b, .FPLessThan a' b' => eqE a a' && eqE b b'
  | .FPGreaterThan a b, .FPGreaterThan a' b' => eqE a a' && eqE b b'
  | .FPLessEquals a b, .FPLessEquals a' b' => eqE a a' && eqE b b'
  | .FPGreaterEquals a b, .FPGreaterEquals a' b' => eqE a a' && eqE b b'
  | .FPIsZero a, .FPIsZero a' => eqE a a'
  | .FPIsInfinite a, .FPIsInfinite a' => eqE a a'
  | .FPIsNaN a, .FPIsNaN a' => eqE a a'
  | .FPIsNegative a, .FPIsNegative a' => eqE a a'
  | .FPIsPositive a, .FPIsPositive a' => eqE a a'
  | .FPIsNormal a, .FPIsNormal a' => eqE a a'
  | .FPIsSubnormal a, .FPIsSubnormal a' => eqE a a'
  | _, _ => false

theorem exprEqG3_sound {eqE : Expr → Expr → Bool} (hE : ∀ a b, eqE a b = true → a = b)
    {e e' : Expr} (h : exprEqG3 eqE e e' = true) : e = e' := by
  unfold exprEqG3 at h
  split at h <;>
    (try exact absurd h Bool.false_ne_true) <;>
    (try simp only [Bool.and_eq_true, beq_iff_eq] at h) <;>
    first
    | (rw [hE _ _ h]; done)
    | (rw [hE _ _ h.1, hE _ _ h.2]; done)
    | (rw [hE _ _ h.1.1, hE _ _ h.1.2, hE _ _ h.2]; done)
    | (rw [hE _ _ h.1.1.1, hE _ _ h.1.1.2, hE _ _ h.1.2, hE _ _ h.2]; done)
    | (rw [h.1.1.1, h.1.1.2, hE _ _ h.1.2, hE _ _ h.2]; done)
    | (rw [h.1.1, h.1.2, hE _ _ h.2]; done)

def exprEqG4 (eqE : Expr → Expr → Bool) (eqT : Ty → Ty → Bool) (eqPr : ExprPair → ExprPair → Bool)
    (e e' : Expr) : Bool :=
  match e, e' with
  | .Tuple es, .Tuple es' => allEq eqE es es'
  | .TupleSelect a i, .TupleSelect a' i' => i == i' && eqE a a'
  | .FiniteSet es t, .FiniteSet es' t' => allEq eqE es es' && eqT t t'
  | .SetAdd a b, .SetAdd a' b' => eqE a a' && eqE b b'
  | .ElementOfSet a b, .ElementOfSet a' b' => eqE a a' && eqE b b'
  | .SubsetOf a b, .SubsetOf a' b' => eqE a a' && eqE b b'
  | .SetIntersection a b, .SetIntersection a' b' => eqE a a' && eqE b b'
  | .SetUnion a b, .SetUnion a' b' => eqE a a' && eqE b b'
  | .SetDifference a b, .SetDifference a' b' => eqE a a' && eqE b b'
  | .FiniteBag ps t, .FiniteBag ps' t' => allEq eqPr ps ps' && eqT t t'
  | .BagAdd a b, .BagAdd a' b' => eqE a a' && eqE b b'
  | .MultiplicityInBag a b, .MultiplicityInBag a' b' => eqE a a' && eqE b b'
  | .BagIntersection a b, .BagIntersection a' b' => eqE a a' && eqE b b'
  | .BagUnion a b, .BagUnion a' b' => eqE a a' && eqE b b'
  | .BagDifference a b, .BagDifference a' b' => eqE a a' && eqE b b'
  | .FiniteMap ps d k v, .FiniteMap ps' d' k' v' => allEq eqPr ps ps' && eqE d d' && eqT k k' && eqT v v'
  | .MapApply a b, .MapApply a' b' => eqE a a' && eqE b b'
  | .MapUpdated a b c, .MapUpdated a' b' c' => eqE a a' && eqE b b' && eqE c c'
  | .MapMerge a b c, .MapMerge a' b' c' => eqE a a' && eqE b b' && eqE c c'
  | .PropAnd es, .PropAnd es' => allEq eqE es es'
  | .PropOr es, .PropOr es' => allEq eqE es es'
  | .PropImplies a b, .PropImplies a' b' => eqE a a' && eqE b b'
  | .PropNot a, .PropNot a' => eqE a a'
  | .PropEquals a b, .PropEquals a' b' => eqE a a' && eqE b b'
  | .PropIf c a b, .PropIf c' a' b' => eqE c c' && eqE a a' && eqE b b'
  | .PropAssume a b, .PropAssume a' b' => eqE a a' && eqE b b'
  | .ExtEquals a b, .ExtEquals a' b' => eqE a a' && eqE b b'
  | .ExtElementOfSet a b, .ExtElementOfSet a' b' => eqE a a' && eqE b b'
  | .ExtSubsetOf a b, .ExtSubsetOf a' b' => eqE a a' && eqE b b'
  | _, _ => false

theorem exprEqG4_sound {eqE : Expr → Expr → Bool} {eqT : Ty → Ty → Bool}
    {eqPr : ExprPair → ExprPair → Bool} (hE : ∀ a b, eqE a b = true → a = b)
    (hT : ∀ a b, eqT a b = true → a = b) (hPr : ∀ a b, eqPr a b = true → a = b)
    {e e' : Expr} (h : exprEqG4 eqE eqT eqPr e e' = true) : e = e' := by
  unfold exprEqG4 at h
  split at h <;>
    (try exact absurd h Bool.false_ne_true) <;>
    (try simp only [Bool.and_eq_true, beq_iff_eq] at h) <;>
    first
    | (rw [allEq_eq (fun _ _ _ hz => hE _ _ hz) h]; done)
    | (rw [h.1, hE _ _ h.2]; done)
    | (rw [hE _ _ h]; done)
    | (rw [hE _ _ h.1, hE _ _ h.2]; done)
    | (rw [hE _ _ h.1.1, hE _ _ h.1.2, hE _ _ h.2]; done)
    | (rw [allEq_eq (fun _ _ _ hz => hE _ _ hz) h.1, hT _ _ h.2]; done)
    | (rw [allEq_eq (fun _ _ _ hz => hPr _ _ hz) h.1, hT _ _ h.2]; done)
    | (rw [allEq_eq (fun _ _ _ hz => hPr _ _ hz) h.1.1.1, hE _ _ h.1.1.2, hT _ _ h.1.2, hT _ _ h.2]; done)

mutual
def tyEqG : Nat → Ty → Ty → Bool
  | 0, _, _ => false
  | n + 1, a, b => tyEqStep (tyEqG n) (paramEqG n) (exprEqG n) a b

def paramEqG : Nat → Param → Param → Bool
  | 0, _, _ => false
  | n + 1, .Param x t, .Param y u => x == y && tyEqG n t u

def pairEqG : Nat → ExprPair → ExprPair → Bool
  | 0, _, _ => false
  | n + 1, .ExprPair a b, .ExprPair a' b' => exprEqG n a a' && exprEqG n b b'

def exprEqG : Nat → Expr → Expr → Bool
  | 0, _, _ => false
  | n + 1, e, e' =>
    exprEqG1 (exprEqG n) (tyEqG n) (paramEqG n) e e' ||
    exprEqG2 (exprEqG n) e e' ||
    exprEqG3 (exprEqG n) e e' ||
    exprEqG4 (exprEqG n) (tyEqG n) (pairEqG n) e e'
end

theorem eqG_sound (n : Nat) :
    (∀ a b, tyEqG n a b = true → a = b) ∧
    (∀ p q, paramEqG n p q = true → p = q) ∧
    (∀ p q, pairEqG n p q = true → p = q) ∧
    (∀ e f, exprEqG n e f = true → e = f) := by
  induction n with
  | zero =>
    exact ⟨fun _ _ h => absurd h Bool.false_ne_true,
           fun _ _ h => absurd h Bool.false_ne_true,
           fun _ _ h => absurd h Bool.false_ne_true,
           fun _ _ h => absurd h Bool.false_ne_true⟩
  | succ n ih =>
    obtain ⟨ihT, ihP, ihPr, ihE⟩ := ih
    refine ⟨fun a b h => tyEqStep_sound ihT ihP ihE h, ?_, ?_, ?_⟩
    · intro p q h
      cases p; cases q
      simp only [paramEqG, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, ihT _ _ h.2]
    · intro p q h
      cases p; cases q
      simp only [pairEqG, Bool.and_eq_true] at h
      rw [ihE _ _ h.1, ihE _ _ h.2]
    · intro e f h
      simp only [exprEqG, Bool.or_eq_true] at h
      rcases h with ((h | h) | h) | h
      · exact exprEqG1_sound ihE ihT ihP h
      · exact exprEqG2_sound ihE h
      · exact exprEqG3_sound ihE h
      · exact exprEqG4_sound ihE ihT ihPr h

theorem tyEqG_eq {n : Nat} {a b : Ty} (h : tyEqG n a b = true) : a = b :=
  (eqG_sound n).1 a b h

theorem paramEqG_eq {n : Nat} {a b : Param} (h : paramEqG n a b = true) : a = b :=
  (eqG_sound n).2.1 a b h

theorem exprEqG_eq {n : Nat} {a b : Expr} (h : exprEqG n a b = true) : a = b :=
  (eqG_sound n).2.2.2 a b h

theorem paramsEqG_eq {n : Nat} {ps qs : List Param} (h : allEq (paramEqG n) ps qs = true) :
    ps = qs :=
  allEq_eq (fun _ _ _ h => paramEqG_eq h) h

/-! ## General encoding of types and values -/

mutual
def encTy (N : BagNames) : Ty → Ty
  | .TupleType ts => .TupleType (encTys N ts)
  | .SetType t => .SetType (encTy N t)
  | .BagType t => .ADTType N.bag [encTy N t]
  | .MapType k v => .MapType (encTy N k) (encTy N v)
  | .FunctionType ts u => .FunctionType (encTys N ts) (encTy N u)
  | .ADTType s ts => .ADTType s (encTys N ts)
  | .RefinementType x t p => .RefinementType x (encTy N t) p
  | .PiType ps u => .PiType (encParams N ps) (encTy N u)
  | .SigmaType ps u => .SigmaType (encParams N ps) (encTy N u)
  | T => T

def encTys (N : BagNames) : List Ty → List Ty
  | [] => []
  | t :: ts => encTy N t :: encTys N ts

def encParams (N : BagNames) : List Param → List Param
  | [] => []
  | .Param x t :: ps => .Param x (encTy N t) :: encParams N ps
end

theorem encTys_eq_map (N : BagNames) : ∀ ts : List Ty, encTys N ts = ts.map (encTy N)
  | [] => rfl
  | t :: ts => by simp [encTys, encTys_eq_map N ts]

theorem encParams_eq_map (N : BagNames) :
    ∀ ps : List Param, encParams N ps = ps.map fun | .Param x t => .Param x (encTy N t)
  | [] => rfl
  | .Param x t :: ps => by simp [encParams, encParams_eq_map N ps]

mutual
theorem erase_encTy (N : BagNames) : ∀ T : Ty, erase (encTy N T) = encTy N (erase T)
  | .TupleType ts => by
    show Ty.TupleType (erase_all (encTys N ts)) = Ty.TupleType (encTys N (erase_all ts))
    rw [erase_all_encTys N ts]
  | .SetType t => by
    show Ty.SetType (erase (encTy N t)) = Ty.SetType (encTy N (erase t))
    rw [erase_encTy N t]
  | .BagType t => by
    show Ty.ADTType N.bag (erase_all [encTy N t]) = Ty.ADTType N.bag (encTys N [erase t])
    rw [encTys, encTys, erase_all_cons, erase_all_nil, erase_encTy N t]
  | .MapType k v => by
    show Ty.MapType (erase (encTy N k)) (erase (encTy N v)) =
      Ty.MapType (encTy N (erase k)) (encTy N (erase v))
    rw [erase_encTy N k, erase_encTy N v]
  | .FunctionType ts u => by
    show Ty.FunctionType (erase_all (encTys N ts)) (erase (encTy N u)) =
      Ty.FunctionType (encTys N (erase_all ts)) (encTy N (erase u))
    rw [erase_all_encTys N ts, erase_encTy N u]
  | .ADTType s ts => by
    show Ty.ADTType s (erase_all (encTys N ts)) = Ty.ADTType s (encTys N (erase_all ts))
    rw [erase_all_encTys N ts]
  | .RefinementType x t p => by
    show erase (encTy N t) = encTy N (erase t)
    exact erase_encTy N t
  | .PiType ps u => by
    show Ty.FunctionType (erase_params (encParams N ps)) (erase (encTy N u)) =
      Ty.FunctionType (encTys N (erase_params ps)) (encTy N (erase u))
    rw [erase_params_encParams N ps, erase_encTy N u]
  | .SigmaType ps u => by
    show Ty.TupleType (append_types (erase_params (encParams N ps)) [erase (encTy N u)]) =
      Ty.TupleType (encTys N (append_types (erase_params ps) [erase u]))
    rw [erase_params_encParams N ps, erase_encTy N u, encTys_eq_append]; rfl
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .PropType => rfl

theorem erase_all_encTys (N : BagNames) :
    ∀ ts : List Ty, erase_all (encTys N ts) = encTys N (erase_all ts)
  | [] => rfl
  | t :: ts => by
    show erase (encTy N t) :: erase_all (encTys N ts) = encTy N (erase t) :: encTys N (erase_all ts)
    rw [erase_encTy N t, erase_all_encTys N ts]

theorem erase_params_encParams (N : BagNames) :
    ∀ ps : List Param, erase_params (encParams N ps) = encTys N (erase_params ps)
  | [] => rfl
  | .Param _ t :: ps => by
    show erase (encTy N t) :: erase_params (encParams N ps) =
      encTy N (erase t) :: encTys N (erase_params ps)
    rw [erase_encTy N t, erase_params_encParams N ps]

theorem encTys_eq_append (N : BagNames) :
    ∀ ts us : List Ty, encTys N (append_types ts us) = append_types (encTys N ts) (encTys N us)
  | [], _ => rfl
  | t :: ts, us => by
    show encTy N t :: encTys N (append_types ts us) = encTy N t :: append_types (encTys N ts) (encTys N us)
    rw [encTys_eq_append N ts us]
end

mutual
def substTyG (σ : List (Id × Ty)) : Ty → Ty
  | .TypeParameter a => (σ.lookup a).getD (.TypeParameter a)
  | .TupleType ts => .TupleType (substTysG σ ts)
  | .SetType t => .SetType (substTyG σ t)
  | .BagType t => .BagType (substTyG σ t)
  | .MapType k v => .MapType (substTyG σ k) (substTyG σ v)
  | .FunctionType ts u => .FunctionType (substTysG σ ts) (substTyG σ u)
  | .ADTType s ts => .ADTType s (substTysG σ ts)
  | .RefinementType x t p => .RefinementType x (substTyG σ t) p
  | .PiType ps u => .PiType (substParamsG σ ps) (substTyG σ u)
  | .SigmaType ps u => .SigmaType (substParamsG σ ps) (substTyG σ u)
  | T => T

def substTysG (σ : List (Id × Ty)) : List Ty → List Ty
  | [] => []
  | t :: ts => substTyG σ t :: substTysG σ ts

def substParamsG (σ : List (Id × Ty)) : List Param → List Param
  | [] => []
  | .Param x t :: ps => .Param x (substTyG σ t) :: substParamsG σ ps
end

def substTpG (tp : List (Id × Id)) : Ty → Ty :=
  substTyG (tp.map fun p => (p.1, .TypeParameter p.2))

theorem substTysG_eq_map (σ : List (Id × Ty)) : ∀ ts : List Ty, substTysG σ ts = ts.map (substTyG σ)
  | [] => rfl
  | t :: ts => by simp [substTysG, substTysG_eq_map σ ts]

mutual
theorem substTyG_nil : ∀ T : Ty, substTyG [] T = T
  | .TypeParameter a => by simp [substTyG]
  | .TupleType ts => by simp [substTyG, substTysG_nil ts]
  | .SetType t => by simp [substTyG, substTyG_nil t]
  | .BagType t => by simp [substTyG, substTyG_nil t]
  | .MapType k v => by simp [substTyG, substTyG_nil k, substTyG_nil v]
  | .FunctionType ts u => by simp [substTyG, substTysG_nil ts, substTyG_nil u]
  | .ADTType s ts => by simp [substTyG, substTysG_nil ts]
  | .RefinementType x t p => by simp [substTyG, substTyG_nil t]
  | .PiType ps u => by simp [substTyG, substParamsG_nil ps, substTyG_nil u]
  | .SigmaType ps u => by simp [substTyG, substParamsG_nil ps, substTyG_nil u]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType => rfl

theorem substTysG_nil : ∀ ts : List Ty, substTysG [] ts = ts
  | [] => rfl
  | t :: ts => by simp [substTysG, substTyG_nil t, substTysG_nil ts]

theorem substParamsG_nil : ∀ ps : List Param, substParamsG [] ps = ps
  | [] => rfl
  | .Param x t :: ps => by simp [substParamsG, substTyG_nil t, substParamsG_nil ps]
end

mutual
def encValG (N : BagNames) : Value → Value
  | .BagV t xs => encodeEntries N (erase (encTy N t)) (encBagEntriesG N xs)
  | .TupleV vs => .TupleV (encValsG N vs)
  | .ADTV c tps vs => .ADTV c (encTys N tps) (encValsG N vs)
  | .SetV t xs => .SetV (encTy N t) (encValsG N xs)
  | .MapV kt vt xs d => .MapV (encTy N kt) (encTy N vt) (encMapEntriesG N xs) (encValG N d)
  | v => v

def encValsG (N : BagNames) : List Value → List Value
  | [] => []
  | v :: vs => encValG N v :: encValsG N vs

def encBagEntriesG (N : BagNames) : List BagEntry → List BagEntry
  | [] => []
  | .BagEntry k n :: rest => .BagEntry (encValG N k) n :: encBagEntriesG N rest

def encMapEntriesG (N : BagNames) : List MapEntry → List MapEntry
  | [] => []
  | .MapEntry k w :: rest => .MapEntry (encValG N k) (encValG N w) :: encMapEntriesG N rest
end

theorem encValsG_eq_map (N : BagNames) : ∀ vs : List Value, encValsG N vs = vs.map (encValG N)
  | [] => rfl
  | v :: vs => by simp [encValsG, encValsG_eq_map N vs]

def encBindsG (N : BagNames) (bs : List Binding) : List Binding :=
  bs.map fun | .Binding x v => .Binding x (encValG N v)

theorem bind_all_encG (N : BagNames) :
    ∀ (xs : List Id) (vs : List Value) (bs : List Binding), bind_all xs vs = .Ok bs →
      bind_all xs (vs.map (encValG N)) = .Ok (encBindsG N bs)
  | [], [], bs, h => by simp only [bind_all] at h; cases h; rfl
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [bind_all] at h
  | x :: xs, v :: vs, bs, h => by
    simp only [bind_all] at h
    split at h
    · next bs0 h0 =>
      cases h
      simp only [List.map, bind_all, bind_all_encG N xs vs bs0 h0]
      rfl
    · cases h
    · cases h

/-! ## Type environments under encoding -/

def TenvRel (O : Oracle) (N : BagNames) (tpMap : List (Id × Id))
    (tenv tenv' : List TypeBinding) : Prop :=
  ∀ a, O.resolve tenv' (.TypeParameter ((tpMap.lookup a).getD a)) = encTy N (O.resolve tenv (.TypeParameter a))

private theorem lookup_tpMap (tpMap : List (Id × Id)) (a : Id) :
    ((tpMap.map fun p => (p.1, Ty.TypeParameter p.2)).lookup a).getD (.TypeParameter a) =
      .TypeParameter ((tpMap.lookup a).getD a) := by
  induction tpMap with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨k, v⟩
    simp only [List.map, List.lookup]
    split <;> simp [ih]

mutual
theorem resolve_encTy {O : Oracle} (hO : O.Sound) {N : BagNames} {tpMap : List (Id × Id)}
    {tenv tenv' : List TypeBinding} (hT : TenvRel O N tpMap tenv tenv') :
    ∀ T : Ty, O.resolve tenv' (encTy N (substTpG tpMap T)) = encTy N (O.resolve tenv T)
  | .TypeParameter a => by
    show O.resolve tenv' (encTy N (((tpMap.map fun p => (p.1, Ty.TypeParameter p.2)).lookup a).getD (.TypeParameter a))) =
      encTy N (O.resolve tenv (.TypeParameter a))
    rw [lookup_tpMap]
    exact hT a
  | .TupleType ts => by
    rw [substTpG, substTyG, encTy, hO.resolve, hO.resolve, encTy]
    simp only [Ty.TupleType.injEq]
    exact resolve_all_encTy hO hT ts
  | .SetType t => by
    rw [substTpG, substTyG, encTy, hO.resolve, hO.resolve, encTy]
    simp only [Ty.SetType.injEq]
    exact resolve_encTy hO hT t
  | .BagType t => by
    show O.resolve tenv' (.ADTType N.bag [encTy N (substTpG tpMap t)]) = encTy N (O.resolve tenv (.BagType t))
    rw [hO.resolve, hO.resolve]
    simp only [hO.resolve_all, encTy]
    exact congrArg (fun x => Ty.ADTType N.bag [x]) (resolve_encTy hO hT t)
  | .MapType k v => by
    rw [substTpG, substTyG, encTy, hO.resolve, hO.resolve, encTy]
    simp only [Ty.MapType.injEq]
    exact ⟨resolve_encTy hO hT k, resolve_encTy hO hT v⟩
  | .FunctionType ts u => by
    rw [substTpG, substTyG, encTy, hO.resolve, hO.resolve, encTy]
    simp only [Ty.FunctionType.injEq]
    exact ⟨resolve_all_encTy hO hT ts, resolve_encTy hO hT u⟩
  | .ADTType s ts => by
    rw [substTpG, substTyG, encTy, hO.resolve, hO.resolve, encTy]
    simp only [Ty.ADTType.injEq, true_and]
    exact resolve_all_encTy hO hT ts
  | .RefinementType x t p => by
    rw [substTpG, substTyG, encTy, hO.resolve, hO.resolve, encTy]
    simp only [Ty.RefinementType.injEq, true_and, and_true]
    exact resolve_encTy hO hT t
  | .PiType ps u => by
    rw [substTpG, substTyG, encTy, hO.resolve, hO.resolve, encTy]
    simp only [Ty.PiType.injEq]
    exact ⟨resolve_params_encTy hO hT ps, resolve_encTy hO hT u⟩
  | .SigmaType ps u => by
    rw [substTpG, substTyG, encTy, hO.resolve, hO.resolve, encTy]
    simp only [Ty.SigmaType.injEq]
    exact ⟨resolve_params_encTy hO hT ps, resolve_encTy hO hT u⟩
  | .IntegerType => by show O.resolve tenv' .IntegerType = encTy N (O.resolve tenv .IntegerType); rw [hO.resolve, hO.resolve]; rfl
  | .BooleanType => by show O.resolve tenv' .BooleanType = encTy N (O.resolve tenv .BooleanType); rw [hO.resolve, hO.resolve]; rfl
  | .UnitType => by show O.resolve tenv' .UnitType = encTy N (O.resolve tenv .UnitType); rw [hO.resolve, hO.resolve]; rfl
  | .CharType => by show O.resolve tenv' .CharType = encTy N (O.resolve tenv .CharType); rw [hO.resolve, hO.resolve]; rfl
  | .RealType => by show O.resolve tenv' .RealType = encTy N (O.resolve tenv .RealType); rw [hO.resolve, hO.resolve]; rfl
  | .StringType => by show O.resolve tenv' .StringType = encTy N (O.resolve tenv .StringType); rw [hO.resolve, hO.resolve]; rfl
  | .BVType _ _ => by show O.resolve tenv' (.BVType _ _) = encTy N (O.resolve tenv (.BVType _ _)); rw [hO.resolve, hO.resolve]; rfl
  | .FPType _ _ => by show O.resolve tenv' (.FPType _ _) = encTy N (O.resolve tenv (.FPType _ _)); rw [hO.resolve, hO.resolve]; rfl
  | .RoundingModeType => by show O.resolve tenv' .RoundingModeType = encTy N (O.resolve tenv .RoundingModeType); rw [hO.resolve, hO.resolve]; rfl
  | .PropType => by show O.resolve tenv' .PropType = encTy N (O.resolve tenv .PropType); rw [hO.resolve, hO.resolve]; rfl

theorem resolve_all_encTy {O : Oracle} (hO : O.Sound) {N : BagNames} {tpMap : List (Id × Id)}
    {tenv tenv' : List TypeBinding} (hT : TenvRel O N tpMap tenv tenv') :
    ∀ ts : List Ty,
      O.resolve_all tenv' (encTys N (substTysG (tpMap.map fun p => (p.1, .TypeParameter p.2)) ts)) =
        encTys N (O.resolve_all tenv ts)
  | [] => by rw [substTysG, encTys, hO.resolve_all, hO.resolve_all]; rfl
  | t :: ts => by
    rw [substTysG, encTys, hO.resolve_all, hO.resolve_all]
    simp only [encTys, List.cons.injEq]
    exact ⟨resolve_encTy hO hT t, resolve_all_encTy hO hT ts⟩

theorem resolve_params_encTy {O : Oracle} (hO : O.Sound) {N : BagNames} {tpMap : List (Id × Id)}
    {tenv tenv' : List TypeBinding} (hT : TenvRel O N tpMap tenv tenv') :
    ∀ ps : List Param,
      O.resolve_params tenv'
          (encParams N (substParamsG (tpMap.map fun p => (p.1, .TypeParameter p.2)) ps)) =
        encParams N (O.resolve_params tenv ps)
  | [] => by rw [substParamsG, encParams, hO.resolve_params, hO.resolve_params]; rfl
  | .Param x t :: ps => by
    rw [substParamsG, encParams, hO.resolve_params, hO.resolve_params]
    simp only [encParams, List.cons.injEq, Param.Param.injEq, true_and]
    exact ⟨resolve_encTy hO hT t, resolve_params_encTy hO hT ps⟩
end

theorem tenvRel_nil (O : Oracle) (hO : O.Sound) (N : BagNames) : TenvRel O N [] [] [] := by
  intro a
  rw [hO.resolve, hO.resolve]
  rfl

/-! ## Equality-preserving key types and structural values -/

open Classical in
noncomputable def valEq (a b : Value) : Bool := decide (a = b)

/- A type has no bags, sets, maps, functions, or refinements (`NoBagKey`), so its values are
identical in `R0` and `Re` and compare by structural equality `valEq`. -/
mutual
def noBagKeyTy (sorts : Id → Option (List Id)) : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .RoundingModeType | .TypeParameter _ => true
  | .BVType _ w => decide (0 < w)
  | .FPType e s => decide (0 ≤ e + s)
  | .TupleType ts => noBagKeyTys sorts ts
  | .ADTType s args =>
    match sorts s with
    | some tps => args.length == tps.length && noBagKeyTys sorts args
    | none => false
  | _ => false

def noBagKeyTys (sorts : Id → Option (List Id)) : List Ty → Bool
  | [] => true
  | t :: ts => noBagKeyTy sorts t && noBagKeyTys sorts ts
end

theorem noBagKeyTys_eq_all (sorts : Id → Option (List Id)) :
    ∀ ts : List Ty, noBagKeyTys sorts ts = ts.all (noBagKeyTy sorts)
  | [] => rfl
  | t :: ts => by simp [noBagKeyTys, noBagKeyTys_eq_all sorts ts]

mutual
theorem noBagKeyTy_encTy (N : BagNames) (sorts : Id → Option (List Id)) :
    ∀ T : Ty, noBagKeyTy sorts T = true → encTy N T = T
  | .TupleType ts, h => by
    simp only [noBagKeyTy] at h
    show Ty.TupleType (encTys N ts) = Ty.TupleType ts
    rw [noBagKeyTys_encTys N sorts ts h]
  | .ADTType s args, h => by
    simp only [noBagKeyTy] at h
    split at h
    · simp only [Bool.and_eq_true] at h
      show Ty.ADTType s (encTys N args) = Ty.ADTType s args
      rw [noBagKeyTys_encTys N sorts args h.2]
    · cases h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .RoundingModeType, _ | .TypeParameter _, _ | .BVType _ _, _
  | .FPType _ _, _ => rfl
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h
  | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp [noBagKeyTy] at h

theorem noBagKeyTys_encTys (N : BagNames) (sorts : Id → Option (List Id)) :
    ∀ ts : List Ty, noBagKeyTys sorts ts = true → encTys N ts = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [noBagKeyTys, Bool.and_eq_true] at h
    show encTy N t :: encTys N ts = t :: ts
    rw [noBagKeyTy_encTy N sorts t h.1, noBagKeyTys_encTys N sorts ts h.2]
end

mutual
theorem noBagKeyTy_erase (sorts : Id → Option (List Id)) :
    ∀ T : Ty, noBagKeyTy sorts T = true → erase T = T
  | .TupleType ts, h => by
    simp only [noBagKeyTy] at h
    show Ty.TupleType (erase_all ts) = Ty.TupleType ts
    rw [noBagKeyTys_erase sorts ts h]
  | .ADTType s args, h => by
    simp only [noBagKeyTy] at h
    split at h
    · simp only [Bool.and_eq_true] at h
      show Ty.ADTType s (erase_all args) = Ty.ADTType s args
      rw [noBagKeyTys_erase sorts args h.2]
    · cases h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .RoundingModeType, _ | .TypeParameter _, _ | .BVType _ _, _
  | .FPType _ _, _ => rfl
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h
  | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp [noBagKeyTy] at h

theorem noBagKeyTys_erase (sorts : Id → Option (List Id)) :
    ∀ ts : List Ty, noBagKeyTys sorts ts = true → erase_all ts = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [noBagKeyTys, Bool.and_eq_true] at h
    show erase t :: erase_all ts = t :: ts
    rw [noBagKeyTy_erase sorts t h.1, noBagKeyTys_erase sorts ts h.2]
end

mutual
theorem noBagKeyTy_subst (sorts : Id → Option (List Id)) (σ : List (Id × Ty))
    (hσ : ∀ a t, (a, t) ∈ σ → noBagKeyTy sorts t = true) :
    ∀ T : Ty, noBagKeyTy sorts T = true → noBagKeyTy sorts (substTyG σ T) = true
  | .TypeParameter a, _ => by
    simp only [substTyG]
    cases hl : σ.lookup a with
    | none => simp [noBagKeyTy]
    | some t => exact hσ a t (Inox.Input.mem_of_lookup hl)
  | .TupleType ts, h => by
    simp only [noBagKeyTy] at h ⊢
    exact noBagKeyTys_subst sorts σ hσ ts h
  | .ADTType s args, h => by
    simp only [noBagKeyTy] at h
    show noBagKeyTy sorts (.ADTType s (substTysG σ args)) = true
    simp only [noBagKeyTy]
    split at h
    · next tps _ =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [substTysG_eq_map]
      simp only [Bool.and_eq_true, beq_iff_eq, List.length_map]
      refine ⟨h.1, ?_⟩
      rw [← substTysG_eq_map]
      exact noBagKeyTys_subst sorts σ hσ args h.2
    · cases h
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .RoundingModeType, h | .BVType _ _, h | .FPType _ _, h => h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h
  | .RefinementType _ _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by
    simp [noBagKeyTy] at h

theorem noBagKeyTys_subst (sorts : Id → Option (List Id)) (σ : List (Id × Ty))
    (hσ : ∀ a t, (a, t) ∈ σ → noBagKeyTy sorts t = true) :
    ∀ ts : List Ty, noBagKeyTys sorts ts = true → noBagKeyTys sorts (substTysG σ ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [noBagKeyTys, Bool.and_eq_true] at h
    show (noBagKeyTy sorts (substTyG σ t) && noBagKeyTys sorts (substTysG σ ts)) = true
    simp only [Bool.and_eq_true]
    exact ⟨noBagKeyTy_subst sorts σ hσ t h.1, noBagKeyTys_subst sorts σ hσ ts h.2⟩
end

/- Checks whether every `TypeParameter` occurring in `T` is in `B`. -/
mutual
def boundTps (B : List Id) : Ty → Bool
  | .TypeParameter a => B.contains a
  | .TupleType ts => boundTpsList B ts
  | .SetType t => boundTps B t
  | .BagType t => boundTps B t
  | .MapType k v => boundTps B k && boundTps B v
  | .FunctionType ts u => boundTpsList B ts && boundTps B u
  | .ADTType _ ts => boundTpsList B ts
  | .RefinementType _ t _ => boundTps B t
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType => true
  | .PiType _ _ | .SigmaType _ _ => false

def boundTpsList (B : List Id) : List Ty → Bool
  | [] => true
  | t :: ts => boundTps B t && boundTpsList B ts
end

theorem lookup_bind_types (B : List Id) (args : List Ty) (tenv : List TypeBinding)
    (hnodup : B.Nodup) (hlen : B.length = args.length) :
    ∀ a ∈ B, ∃ t ∈ args, lookup_type (bind_types B args tenv) a = some (.TypeBinding a t tenv) ∧
      (B.zip args).lookup a = some t := by
  induction B generalizing args with
  | nil => intro _ h; cases h
  | cons b B ih =>
    intro a ha
    cases args with
    | nil => simp at hlen
    | cons u us =>
      rw [List.nodup_cons] at hnodup
      by_cases hab : a = b
      · subst hab
        exact ⟨u, List.mem_cons_self, by simp [bind_types, lookup_type],
          by simp [List.zip]⟩
      · have hb' : (a == b) = false := by simpa using hab
        have ha' : a ∈ B := by simpa [hab] using ha
        obtain ⟨t, ht, h1, h2⟩ := ih us hnodup.2 (by simpa using hlen) a ha'
        refine ⟨t, List.mem_cons_of_mem _ ht, ?_, ?_⟩
        · simpa [bind_types, lookup_type, hab] using h1
        · simpa [List.zip, List.lookup, hb'] using h2

mutual
theorem resolve_bind_boundTps {O : Oracle} (hO : O.Sound) (B : List Id) (args : List Ty)
    (tenv : List TypeBinding) (hnodup : B.Nodup) (hlen : B.length = args.length) :
    ∀ T : Ty, boundTps B T = true →
      O.resolve (bind_types B args tenv) T = substTyG (B.zip (O.resolve_all tenv args)) T
  | .TypeParameter a, h => by
    have ha : a ∈ B := by simpa [boundTps] using h
    obtain ⟨t, _, h1, _⟩ := lookup_bind_types B args tenv hnodup hlen a ha
    have hlkp : ∀ (bs : List Id) (as : List Ty), bs.Nodup → bs.length = as.length → a ∈ bs →
        lookup_type (bind_types bs as tenv) a = some (.TypeBinding a t tenv) →
        (bs.zip (O.resolve_all tenv as)).lookup a = some (O.resolve tenv t) := by
      intro bs
      induction bs with
      | nil => intro _ _ _ hmem; cases hmem
      | cons b bs ihb =>
        intro as hnd hl hmem hlt
        cases as with
        | nil => simp at hl
        | cons u us =>
          rw [List.nodup_cons] at hnd
          by_cases hab : a = b
          · subst hab
            have hlt' : some (TypeBinding.TypeBinding a u tenv) = some (TypeBinding.TypeBinding a t tenv) := by
              simpa [bind_types, lookup_type] using hlt
            cases hlt'
            rw [hO.resolve_all]
            simp [List.zip, List.lookup]
          · have hb' : (a == b) = false := by simpa using hab
            have hmem' : a ∈ bs := by simpa [hab] using hmem
            have hlt' : lookup_type (bind_types bs us tenv) a = some (.TypeBinding a t tenv) := by
              simpa [bind_types, lookup_type, hab] using hlt
            rw [hO.resolve_all]
            simpa [List.zip, List.lookup, hb'] using ihb us hnd.2 (by simpa using hl) hmem' hlt'
    rw [hO.resolve]; dsimp only
    rw [h1]; dsimp only
    simp only [substTyG, hlkp B args hnodup hlen ha h1, Option.getD_some]
  | .TupleType ts, h => by
    simp only [boundTps] at h
    rw [hO.resolve, substTyG]
    simp only [Ty.TupleType.injEq]
    exact resolve_all_bind_boundTps hO B args tenv hnodup hlen ts h
  | .SetType t, h => by
    simp only [boundTps] at h
    rw [hO.resolve, substTyG]
    simp only [Ty.SetType.injEq]
    exact resolve_bind_boundTps hO B args tenv hnodup hlen t h
  | .BagType t, h => by
    simp only [boundTps] at h
    rw [hO.resolve, substTyG]
    simp only [Ty.BagType.injEq]
    exact resolve_bind_boundTps hO B args tenv hnodup hlen t h
  | .MapType k v, h => by
    simp only [boundTps, Bool.and_eq_true] at h
    rw [hO.resolve, substTyG]
    simp only [Ty.MapType.injEq]
    exact ⟨resolve_bind_boundTps hO B args tenv hnodup hlen k h.1,
      resolve_bind_boundTps hO B args tenv hnodup hlen v h.2⟩
  | .FunctionType ts u, h => by
    simp only [boundTps, Bool.and_eq_true] at h
    rw [hO.resolve, substTyG]
    simp only [Ty.FunctionType.injEq]
    exact ⟨resolve_all_bind_boundTps hO B args tenv hnodup hlen ts h.1,
      resolve_bind_boundTps hO B args tenv hnodup hlen u h.2⟩
  | .ADTType s ts, h => by
    simp only [boundTps] at h
    rw [hO.resolve, substTyG]
    simp only [Ty.ADTType.injEq, true_and]
    exact resolve_all_bind_boundTps hO B args tenv hnodup hlen ts h
  | .RefinementType x t p, h => by
    simp only [boundTps] at h
    rw [hO.resolve, substTyG]
    simp only [Ty.RefinementType.injEq, true_and, and_true]
    exact resolve_bind_boundTps hO B args tenv hnodup hlen t h
  | .IntegerType, _ => by rw [hO.resolve]; rfl
  | .BooleanType, _ => by rw [hO.resolve]; rfl
  | .UnitType, _ => by rw [hO.resolve]; rfl
  | .CharType, _ => by rw [hO.resolve]; rfl
  | .RealType, _ => by rw [hO.resolve]; rfl
  | .StringType, _ => by rw [hO.resolve]; rfl
  | .BVType _ _, _ => by rw [hO.resolve]; rfl
  | .FPType _ _, _ => by rw [hO.resolve]; rfl
  | .RoundingModeType, _ => by rw [hO.resolve]; rfl
  | .PropType, _ => by rw [hO.resolve]; rfl
  | .PiType _ _, h | .SigmaType _ _, h => by simp [boundTps] at h

theorem resolve_all_bind_boundTps {O : Oracle} (hO : O.Sound) (B : List Id) (args : List Ty)
    (tenv : List TypeBinding) (hnodup : B.Nodup) (hlen : B.length = args.length) :
    ∀ ts : List Ty, boundTpsList B ts = true →
      O.resolve_all (bind_types B args tenv) ts = substTysG (B.zip (O.resolve_all tenv args)) ts
  | [], _ => by rw [hO.resolve_all]; rfl
  | t :: ts, h => by
    simp only [boundTpsList, Bool.and_eq_true] at h
    rw [hO.resolve_all, substTysG]
    simp only [List.cons.injEq]
    exact ⟨resolve_bind_boundTps hO B args tenv hnodup hlen t h.1,
      resolve_all_bind_boundTps hO B args tenv hnodup hlen ts h.2⟩
end

theorem resolve_nil_all (O : Oracle) (hO : O.Sound) :
    (∀ T : Ty, O.resolve [] T = T) ∧
    (∀ ts : List Ty, O.resolve_all [] ts = ts) ∧
    (∀ ps : List Param, O.resolve_params [] ps = ps) := by
  have h1 : ∀ (k : Nat), (∀ T : Ty, sizeOf T < k → O.resolve [] T = T) ∧
      (∀ ts : List Ty, sizeOf ts < k → O.resolve_all [] ts = ts) ∧
      (∀ ps : List Param, sizeOf ps < k → O.resolve_params [] ps = ps) := by
    intro k
    induction k with
    | zero => exact ⟨fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩
    | succ k ih =>
      obtain ⟨ihT, ihTs, ihPs⟩ := ih
      refine ⟨fun T hT => ?_, fun ts hts => ?_, fun ps hps => ?_⟩
      · cases T <;> rw [hO.resolve] <;> dsimp only <;> try rfl
        · rename_i ts; simp only [Ty.TupleType.sizeOf_spec] at hT; rw [ihTs ts (by omega)]
        · rename_i t; simp only [Ty.SetType.sizeOf_spec] at hT; rw [ihT t (by omega)]
        · rename_i t; simp only [Ty.BagType.sizeOf_spec] at hT; rw [ihT t (by omega)]
        · rename_i u v; simp only [Ty.MapType.sizeOf_spec] at hT
          rw [ihT u (by omega), ihT v (by omega)]
        · rename_i ts u; simp only [Ty.FunctionType.sizeOf_spec] at hT
          rw [ihTs ts (by omega), ihT u (by omega)]
        · rename_i s ts; simp only [Ty.ADTType.sizeOf_spec] at hT; rw [ihTs ts (by omega)]
        · rename_i x t p; simp only [Ty.RefinementType.sizeOf_spec] at hT; rw [ihT t (by omega)]
        · rename_i ps u; simp only [Ty.PiType.sizeOf_spec] at hT
          rw [ihPs ps (by omega), ihT u (by omega)]
        · rename_i ps u; simp only [Ty.SigmaType.sizeOf_spec] at hT
          rw [ihPs ps (by omega), ihT u (by omega)]
      · cases ts with
        | nil => rw [hO.resolve_all]
        | cons t ts =>
          rw [hO.resolve_all]; dsimp only
          simp only [List.cons.sizeOf_spec] at hts
          rw [ihT t (by omega), ihTs ts (by omega)]
      · cases ps with
        | nil => rw [hO.resolve_params]
        | cons p ps =>
          cases p with
          | Param x t =>
            rw [hO.resolve_params]; dsimp only
            simp only [List.cons.sizeOf_spec, Param.Param.sizeOf_spec] at hps
            rw [ihT t (by omega), ihPs ps (by omega)]
  exact ⟨fun T => (h1 (sizeOf T + 1)).1 T (Nat.lt_succ_self _),
    fun ts => (h1 (sizeOf ts + 1)).2.1 ts (Nat.lt_succ_self _),
    fun ps => (h1 (sizeOf ps + 1)).2.2 ps (Nat.lt_succ_self _)⟩

/- A value of a `noBagKeyTy` `T` under `cs, ss`: its constructors have `inv = none, eq = none`. -/
mutual
inductive KeyVal (cs : List Constructor) (ss : List ADTSort) : Ty → Value → Prop where
  | int (i : Int) : KeyVal cs ss .IntegerType (.IntV i)
  | bool (b : Bool) : KeyVal cs ss .BooleanType (.BoolV b)
  | unit : KeyVal cs ss .UnitType .UnitV
  | char {c : Int} (h : 0 ≤ c ∧ c < 65536) : KeyVal cs ss .CharType (.CharV c)
  | real {n d : Int} (h0 : 0 < d) (hg : Inox.Semantics.gcd (Inox.Semantics.abs n) d = 1) :
      KeyVal cs ss .RealType (.RealV n d)
  | str {xs : List Int} (h : valid_chars xs = true) : KeyVal cs ss .StringType (.StringV xs)
  | bv {s : Bool} {w x : Int} (hw : 0 < w) (hx : 0 ≤ x ∧ x < pow2 w) :
      KeyVal cs ss (.BVType s w) (.BVV s w x)
  | fp {e s x : Int} (hes : 0 ≤ e + s) (hx : 0 ≤ x ∧ x < pow2 (e + s) ∧ x = fp_canonical e s x) :
      KeyVal cs ss (.FPType e s) (.FPV e s x)
  | rm (m : RoundingMode) : KeyVal cs ss .RoundingModeType (.RoundingModeV m)
  | tparam (a : Id) (i : Int) : KeyVal cs ss (.TypeParameter a) (.IntV i)
  | tuple {Ts : List Ty} {vs : List Value} (hvs : KeyVals cs ss Ts vs) :
      KeyVal cs ss (.TupleType Ts) (.TupleV vs)
  | adt {c s : Id} {args : List Ty} {fs : List Param} {tparams : List Id} {vs : List Value}
      (hc : lookup_ctor cs c = .Ok (.Constructor c s fs))
      (hs : lookup_sort ss s = .Ok (.Sort s tparams none none))
      (hl : tparams.length = args.length)
      (hvs : KeyVals cs ss (fs.map fun | .Param _ F => substTyG (tparams.zip args) F) vs)
      (her : erase_all args = args) :
      KeyVal cs ss (.ADTType s args) (.ADTV c args vs)

inductive KeyVals (cs : List Constructor) (ss : List ADTSort) : List Ty → List Value → Prop where
  | nil : KeyVals cs ss [] []
  | cons {T : Ty} {Ts : List Ty} {v : Value} {vs : List Value}
      (hv : KeyVal cs ss T v) (hr : KeyVals cs ss Ts vs) : KeyVals cs ss (T :: Ts) (v :: vs)
end

/-- Checks whether a field type `F` of sort `s` is safe with `Simplified.substTy` when `tparams`
is non-empty: only primitives, `TypeParameter`, `ADTType`, and (for general sorts) `BagType`. -/
def substSafeTy (allowBag : Bool) : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ => true
  | .ADTType _ args => args.all (substSafeTy allowBag)
  | .BagType t => allowBag && substSafeTy false t
  | _ => false

mutual
theorem substTyG_eq_simplified (σ : List (Id × Ty)) : ∀ (T : Ty),
    substSafeTy false T = true → substTyG σ T = Inox.Simplified.substTy σ T
  | .TypeParameter a, _ => rfl
  | .ADTType s args, h => by
    simp only [substSafeTy, List.all_eq_true] at h
    show Ty.ADTType s (substTysG σ args) = Ty.ADTType s (Inox.Simplified.substTys σ args)
    rw [substTysG_eq_simplified σ args h]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _
  | .RealType, _ | .StringType, _ | .BVType _ _, _ | .FPType _ _, _
  | .RoundingModeType, _ => rfl
  | .TupleType _, h | .SetType _, h | .BagType _, h | .MapType _ _, h
  | .FunctionType _ _, h | .RefinementType _ _ _, h | .PropType, h
  | .PiType _ _, h | .SigmaType _ _, h => by simp [substSafeTy] at h

theorem substTysG_eq_simplified (σ : List (Id × Ty)) : ∀ (Ts : List Ty),
    (∀ T ∈ Ts, substSafeTy false T = true) → substTysG σ Ts = Inox.Simplified.substTys σ Ts
  | [], _ => rfl
  | t :: ts, h => by
    show substTyG σ t :: substTysG σ ts = Inox.Simplified.substTy σ t :: Inox.Simplified.substTys σ ts
    rw [substTyG_eq_simplified σ t (h t List.mem_cons_self),
      substTysG_eq_simplified σ ts (fun x hx => h x (List.mem_cons_of_mem _ hx))]
end

/-- Sort signatures for `KeyVal`: every sort in `sorts` has `inv = none`, `eq = none`, distinct
type parameters, matching constructors in `R0` and `Re`, and fields in `noBagKeyTy` and `boundTps`
(and `substSafeTy false` if polymorphic). -/
def keySortsCheck (cs0 cs1 : List Constructor) (ss0 ss1 : List ADTSort)
    (bagSort : Id) (sorts : List (Id × List Id)) : Bool :=
  sorts.all fun (s, tps) =>
    s != bagSort && decide tps.Nodup &&
    (match lookup_sort ss0 s, lookup_sort ss1 s with
      | .Ok (.Sort s0 tps0 none none), .Ok (.Sort s1 tps1 none none) =>
        s0 == s && s1 == s && tps0 == tps && tps1 == tps
      | _, _ => false) &&
    cs0.all (fun c0 => match c0 with
      | .Constructor c s0 fs0 => s0 != s ||
        (match lookup_ctor cs0 c, lookup_ctor cs1 c with
          | .Ok (.Constructor c0' s0' ps0), .Ok (.Constructor c1' s1' ps1) =>
            c0' == c && c1' == c && s0' == s && s1' == s &&
            allEq (paramEqG 100) ps0 fs0 && allEq (paramEqG 100) ps1 fs0 &&
            fs0.all (fun p => match p with
              | .Param _ F =>
                noBagKeyTy (lookupSortKey sorts) F && boundTps tps F && (tps.isEmpty || substSafeTy false F))
          | _, _ => false)) &&
    cs1.all (fun c1 => match c1 with
      | .Constructor c _ _ =>
        match lookup_ctor cs1 c with
        | .Ok (.Constructor _ s1' _) =>
          s1' != s || match lookup_ctor cs0 c with
            | .Ok (.Constructor _ s0' _) => s0' == s
            | _ => false
        | _ => true)

/-- Collects candidate `KeyVal` sort arities from `ss0`: sorts without `inv` or `eq` that pass
`keySortsCheck` after iteratively pruning failing sorts. -/
def inferKeySorts (cs0 cs1 : List Constructor) (ss0 ss1 : List ADTSort) (bagSort : Id) :
    List (Id × List Id) :=
  let init := ss0.filterMap fun
    | .Sort s tps none none => if s == bagSort then none else some (s, tps)
    | _ => none
  let rec loop : Nat → List (Id × List Id) → List (Id × List Id)
    | 0, acc => acc
    | n + 1, acc =>
      let kept := acc.filter fun (s, tps) =>
        decide tps.Nodup &&
        (match lookup_sort ss0 s, lookup_sort ss1 s with
          | .Ok (.Sort s0 tps0 none none), .Ok (.Sort s1 tps1 none none) =>
            s0 == s && s1 == s && tps0 == tps && tps1 == tps
          | _, _ => false) &&
        cs0.all (fun c0 => match c0 with
          | .Constructor c s0 fs0 => s0 != s ||
            (match lookup_ctor cs0 c, lookup_ctor cs1 c with
              | .Ok (.Constructor c0' s0' ps0), .Ok (.Constructor c1' s1' ps1) =>
                c0' == c && c1' == c && s0' == s && s1' == s &&
                allEq (paramEqG 100) ps0 fs0 && allEq (paramEqG 100) ps1 fs0 &&
                fs0.all (fun p => match p with
                  | .Param _ F =>
                    noBagKeyTy (lookupSortKey acc) F && boundTps tps F && (tps.isEmpty || substSafeTy false F))
              | _, _ => false)) &&
        cs1.all (fun c1 => match c1 with
          | .Constructor c _ _ =>
            match lookup_ctor cs1 c with
            | .Ok (.Constructor _ s1' _) =>
              s1' != s || match lookup_ctor cs0 c with
                | .Ok (.Constructor _ s0' _) => s0' == s
                | _ => false
            | _ => true)
      if kept.length == acc.length then acc else loop n kept
  loop (init.length + 1) init

theorem valid_chars_iff {cs : List Int} :
    valid_chars cs = true ↔ ∀ c ∈ cs, 0 ≤ c ∧ c < 196608 := by
  induction cs with
  | nil => simp [valid_chars]
  | cons c rest ih =>
    simp only [valid_chars, Bool.and_eq_true, decide_eq_true_eq, ih, List.mem_cons]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩ x (rfl | hx)
      · exact ⟨h1, by omega⟩
      · exact h3 x hx
    · intro h
      have h0 := h c (Or.inl rfl)
      exact ⟨⟨h0.1, by omega⟩, fun x hx => h x (Or.inr hx)⟩

theorem keySortsCheck_lookup {cs0 cs1 : List Constructor} {ss0 ss1 : List ADTSort}
    {bagSort : Id} {sorts : List (Id × List Id)}
    (h : keySortsCheck cs0 cs1 ss0 ss1 bagSort sorts = true)
    {s : Id} {tps : List Id} (hs : lookupSortKey sorts s = some tps) :
    s ≠ bagSort ∧ tps.Nodup ∧
    (lookup_sort ss0 s = .Ok (.Sort s tps none none) ∧
      lookup_sort ss1 s = .Ok (.Sort s tps none none)) ∧
    (∀ c s0 fs0, Constructor.Constructor c s0 fs0 ∈ cs0 → s0 = s →
      lookup_ctor cs0 c = .Ok (.Constructor c s fs0) ∧
      lookup_ctor cs1 c = .Ok (.Constructor c s fs0) ∧
      (∀ f F, Param.Param f F ∈ fs0 →
        noBagKeyTy (lookupSortKey sorts) F = true ∧ boundTps tps F = true ∧
          (tps = [] ∨ substSafeTy false F = true))) ∧
    (∀ c c1 s1 fs1, lookup_ctor cs1 c = .Ok (.Constructor c1 s1 fs1) → s1 = s →
      ∃ fs0, lookup_ctor cs0 c = .Ok (.Constructor c s fs0)) := by
  have hm := Inox.Input.mem_of_lookup hs
  unfold keySortsCheck at h
  have ha := List.all_eq_true.1 h (s, tps) hm
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at ha
  obtain ⟨⟨⟨⟨hne, hnd⟩, hss⟩, hcs0⟩, hcs1⟩ := ha
  refine ⟨hne, hnd, ?_, ?_, ?_⟩
  · split at hss
    · next s0 tps0 s1 tps1 hs0 hs1 =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hss
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hss
      exact ⟨hs0, hs1⟩
    · cases hss
  · intro c s0 fs0 hmem heq
    subst heq
    have hc := List.all_eq_true.1 hcs0 (.Constructor c s0 fs0) hmem
    dsimp only at hc
    rw [Bool.or_eq_true] at hc
    rcases hc with hne' | hc
    · simp at hne'
    · split at hc
      · next c0' s0' ps0 c1' s1' ps1 h0 h1 =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
        obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hp0⟩, hp1⟩, hfs⟩ := hc
        cases paramsEqG_eq hp0
        cases paramsEqG_eq hp1
        refine ⟨h0, h1, fun f F hf => ?_⟩
        have hff := hfs (.Param f F) hf
        dsimp only at hff
        simp only [Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff] at hff
        exact ⟨hff.1.1, hff.1.2, hff.2⟩
      · cases hc
  · intro c c1 s1 fs1 hc1 heq
    subst heq
    obtain ⟨hmem, _, _, hcc⟩ := Inox.Simplified.lookup_ctor_mem hc1
    cases hcc
    have hc := List.all_eq_true.1 hcs1 (.Constructor c s1 fs1) hmem
    dsimp only at hc
    rw [hc1, Bool.or_eq_true] at hc
    rcases hc with hne' | hc
    · simp at hne'
    · split at hc
      · next s0' fs0 h0 =>
        simp only [beq_iff_eq] at hc
        subst hc
        obtain ⟨_, _, _, hcc0⟩ := Inox.Simplified.lookup_ctor_mem h0
        cases hcc0
        exact ⟨fs0, h0⟩
      · cases hc

theorem real_ofTy {cs : List Constructor} {ss : List ADTSort} {n d : Int}
    (h0 : 0 < d) (hg : Inox.Semantics.gcd (Inox.Semantics.abs n) d = 1) :
    OfTy cs ss .RealType (.RealV n d) := by
  have ha : Inox.Semantics.abs n = (n.natAbs : Int) := by
    unfold Inox.Semantics.abs; split <;> omega
  have hd : d = (d.toNat : Int) := by omega
  rw [ha, hd, Inox.Bridge.gcd_nat] at hg
  have hc : Nat.Coprime n.natAbs d.toNat := by unfold Nat.Coprime; exact_mod_cast hg
  refine .real ⟨⟨n, d.toNat, by omega, hc⟩, rfl, ?_⟩
  omega

mutual
theorem keyVal_ofTy {cs0 cs1 : List Constructor} {ss0 ss1 : List ADTSort} {bagSort : Id}
    {sorts : List (Id × List Id)}
    (hK : keySortsCheck cs0 cs1 ss0 ss1 bagSort sorts = true)
    (hS : ∀ c s fs, lookup_ctor cs0 c = .Ok (.Constructor c s fs) →
      ∀ tps, lookup_sort ss0 s = .Ok (.Sort s tps none none) →
        tps = [] ∨ ∀ f F, Param.Param f F ∈ fs → substSafeTy false F = true) :
    ∀ {T : Ty} {v : Value}, KeyVal cs0 ss0 T v → OfTy cs0 ss0 T v
  | _, _, .int _ => .int _
  | _, _, .bool _ => .bool _
  | _, _, .unit => .unit
  | _, _, .char h => .char h
  | _, _, .real h0 hg => real_ofTy h0 hg
  | _, _, .str h => .str (valid_chars_iff.1 h)
  | _, _, .bv hw hx => .bv ⟨hw, hx.1, (Inox.Bridge.pow2_eq (Int.le_of_lt hw)) ▸ hx.2⟩
  | _, _, .fp hes hx => .fp ⟨hx.1, (Inox.Bridge.pow2_eq hes) ▸ hx.2.1⟩
  | _, _, .rm m => .rm m
  | _, _, .tparam a i => .tparam a i
  | _, _, .tuple hvs => .tuple (keyVals_ofTy_params hK hS _ _ hvs)
  | _, _, .adt (args := args) (fs := fs) (tparams := tparams) hc hs hl hvs her => by
    refine .adt hc hs hl ?_ her
    rcases hS _ _ _ hc tparams hs with rfl | hsafe
    · have ha : args = [] := List.eq_nil_of_length_eq_zero hl.symm
      subst ha
      simp only [List.zip_nil_left, substParams_nil]
      exact keyVals_ofTy_fs hK hS _ _ (by
        simpa only [List.zip_nil_left, substTyG_nil, Function.comp_def] using hvs)
    · exact keyVals_ofTy_subst hK hS (tparams.zip args) hsafe hvs

theorem keyVals_ofTy_params {cs0 cs1 : List Constructor} {ss0 ss1 : List ADTSort} {bagSort : Id}
    {sorts : List (Id × List Id)}
    (hK : keySortsCheck cs0 cs1 ss0 ss1 bagSort sorts = true)
    (hS : ∀ c s fs, lookup_ctor cs0 c = .Ok (.Constructor c s fs) →
      ∀ tps, lookup_sort ss0 s = .Ok (.Sort s tps none none) →
        tps = [] ∨ ∀ f F, Param.Param f F ∈ fs → substSafeTy false F = true) :
    ∀ (Ts : List Ty) (vs : List Value), KeyVals cs0 ss0 Ts vs →
      OfTys cs0 ss0 (Ts.map (Param.Param "")) vs
  | [], [], .nil => .nil
  | T :: Ts, v :: vs, .cons hv hr =>
    .cons (keyVal_ofTy hK hS hv) (keyVals_ofTy_params hK hS Ts vs hr)

theorem keyVals_ofTy_fs {cs0 cs1 : List Constructor} {ss0 ss1 : List ADTSort} {bagSort : Id}
    {sorts : List (Id × List Id)}
    (hK : keySortsCheck cs0 cs1 ss0 ss1 bagSort sorts = true)
    (hS : ∀ c s fs, lookup_ctor cs0 c = .Ok (.Constructor c s fs) →
      ∀ tps, lookup_sort ss0 s = .Ok (.Sort s tps none none) →
        tps = [] ∨ ∀ f F, Param.Param f F ∈ fs → substSafeTy false F = true) :
    ∀ (fs : List Param) (vs : List Value),
      KeyVals cs0 ss0 (fs.map fun | .Param _ F => F) vs → OfTys cs0 ss0 fs vs
  | [], [], .nil => .nil
  | .Param f F :: fs, v :: vs, .cons hv hr =>
    .cons (keyVal_ofTy hK hS hv) (keyVals_ofTy_fs hK hS fs vs hr)

theorem keyVals_ofTy_subst {cs0 cs1 : List Constructor} {ss0 ss1 : List ADTSort} {bagSort : Id}
    {sorts : List (Id × List Id)}
    (hK : keySortsCheck cs0 cs1 ss0 ss1 bagSort sorts = true)
    (hS : ∀ c s fs, lookup_ctor cs0 c = .Ok (.Constructor c s fs) →
      ∀ tps, lookup_sort ss0 s = .Ok (.Sort s tps none none) →
        tps = [] ∨ ∀ f F, Param.Param f F ∈ fs → substSafeTy false F = true)
    (σ : List (Id × Ty)) :
    ∀ {fs : List Param} (hsafe : ∀ f F, Param.Param f F ∈ fs → substSafeTy false F = true)
      {vs : List Value},
      KeyVals cs0 ss0 (fs.map fun | .Param _ F => substTyG σ F) vs →
      OfTys cs0 ss0 (substParams σ fs) vs
  | [], _, _, .nil => .nil
  | .Param f F :: fs, hsafe, _ :: vs, .cons hv hr => by
    simp only [substParams]
    refine .cons ?_ (keyVals_ofTy_subst hK hS σ
      (fun g G hg => hsafe g G (List.mem_cons_of_mem _ hg)) hr)
    rw [← substTyG_eq_simplified σ F (hsafe f F List.mem_cons_self)]
    exact keyVal_ofTy hK hS hv
end

mutual
theorem keyVal_transfer {cs0 cs1 : List Constructor} {ss0 ss1 : List ADTSort} {bagSort : Id}
    {sorts : List (Id × List Id)}
    (hK : keySortsCheck cs0 cs1 ss0 ss1 bagSort sorts = true) :
    ∀ {T : Ty} {v : Value}, noBagKeyTy (lookupSortKey sorts) T = true →
      KeyVal cs0 ss0 T v → KeyVal cs1 ss1 T v
  | .IntegerType, _, _, .int i => .int i
  | .BooleanType, _, _, .bool b => .bool b
  | .UnitType, _, _, .unit => .unit
  | .CharType, _, _, .char h => .char h
  | .RealType, _, _, .real h0 hg => .real h0 hg
  | .StringType, _, _, .str h => .str h
  | .BVType _ _, _, _, .bv hw hx => .bv hw hx
  | .FPType _ _, _, _, .fp hes hx => .fp hes hx
  | .RoundingModeType, _, _, .rm m => .rm m
  | .TypeParameter _, _, _, .tparam a i => .tparam a i
  | .TupleType Ts, _, hT, .tuple hvs => by
    simp only [noBagKeyTy] at hT
    exact .tuple (keyVals_transfer hK hT hvs)
  | .ADTType s args, _, hT, .adt (fs := fs) (tparams := tps0) hc hs hl hvs her => by
    simp only [noBagKeyTy] at hT
    split at hT
    · next tps hsl =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hT
      obtain ⟨_, _, ⟨hs0, hs1⟩, hcs0, _⟩ := keySortsCheck_lookup hK hsl
      rw [hs0] at hs
      have htps : tps0 = tps := by cases hs; rfl
      rw [htps] at hl hvs
      have hmem := (Inox.Simplified.lookup_ctor_mem hc).1
      obtain ⟨hc0', hc1', hfs⟩ := hcs0 _ _ _ hmem rfl
      rw [hc0'] at hc
      cases hc
      have hargs : ∀ a t, (a, t) ∈ tps.zip args → noBagKeyTy (lookupSortKey sorts) t = true := by
        intro a t hat
        have ht : t ∈ args := (List.of_mem_zip hat).2
        have hb := noBagKeyTys_eq_all (lookupSortKey sorts) args
        rw [hb, List.all_eq_true] at hT
        exact hT.2 t ht
      refine .adt hc1' hs1 hl ?_ her
      refine keyVals_transfer hK ?_ hvs
      clear hvs hmem hc0' hc1'
      induction fs with
      | nil => rfl
      | cons p fs ih =>
        cases p with
        | Param f F =>
          simp only [List.map, noBagKeyTys, Bool.and_eq_true]
          refine ⟨noBagKeyTy_subst (lookupSortKey sorts) _ hargs F (hfs f F List.mem_cons_self).1,
            ih (fun g G hg => hfs g G (List.mem_cons_of_mem _ hg))⟩
    · cases hT

theorem keyVals_transfer {cs0 cs1 : List Constructor} {ss0 ss1 : List ADTSort} {bagSort : Id}
    {sorts : List (Id × List Id)}
    (hK : keySortsCheck cs0 cs1 ss0 ss1 bagSort sorts = true) :
    ∀ {Ts : List Ty} {vs : List Value}, noBagKeyTys (lookupSortKey sorts) Ts = true →
      KeyVals cs0 ss0 Ts vs → KeyVals cs1 ss1 Ts vs
  | [], [], _, .nil => .nil
  | T :: Ts, v :: vs, hT, .cons hv hr => by
    simp only [noBagKeyTys, Bool.and_eq_true] at hT
    exact .cons (keyVal_transfer hK hT.1 hv) (keyVals_transfer hK hT.2 hr)
end

theorem resolve_all_length {O : Oracle} (hO : O.Sound) (tenv : List TypeBinding) :
    ∀ ts : List Ty, (O.resolve_all tenv ts).length = ts.length
  | [] => by rw [hO.resolve_all]; try rfl
  | t :: ts => by rw [hO.resolve_all]; simp [resolve_all_length hO tenv ts]

theorem env_types_env_bind (env : Env) (x : Id) (v : Value) :
    env_types (env_bind env x v) = env_types env := by
  cases env; rfl

theorem wf_has_type_rhs {O : Oracle} {P : Program} (hTW : O.TypingWF P) {env : Env}
    {v : Value} {T : Ty} (ht : O.has_type P env v T = true) :
    O.rhsWith O.answer (.has_type P env v T) = true :=
  (hTW.answer (hTW.has_type ht)).symm.trans ht

theorem wf_have_types_rhs {O : Oracle} {P : Program} (hTW : O.TypingWF P) {env : Env}
    {vs : List Value} {Ts : List Ty} (ht : O.have_types P env vs Ts = true) :
    O.rhsWith O.answer (.have_types P env vs Ts) = true :=
  (hTW.answer (hTW.wf (q := .have_types P env vs Ts) ht)).symm.trans ht

theorem wf_params_rhs {O : Oracle} {P : Program} (hTW : O.TypingWF P) {env : Env}
    {vs : List Value} {fs : List Param} (ht : O.params_have_types P env vs fs = true) :
    O.rhsWith O.answer (.params_have_types P env vs fs) = true :=
  (hTW.answer (hTW.wf (q := .params_have_types P env vs fs) ht)).symm.trans ht

theorem keyVal_of_has_type_gen {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    {cs1 : List Constructor} {ss1 : List ADTSort} {bagSort : Id} {sorts : List (Id × List Id)}
    (hK : keySortsCheck (ctorsOf P) cs1 (sortsOf P) ss1 bagSort sorts = true) :
    ∀ (k m : Nat) (v : Value) (T : Ty) (env : Env), sizeOf v < k → sizeOf (env_types env) < m →
      noBagKeyTy (lookupSortKey sorts) (O.resolve (env_types env) T) = true →
      O.has_type P env v T = true →
      KeyVal (ctorsOf P) (sortsOf P) (O.resolve (env_types env) T) v := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ihk =>
    intro m
    induction m using Nat.strongRecOn with
    | _ m ihm =>
      intro v T env hk hm hNT ht
      cases T with
      | IntegerType =>
        rw [hO.resolve]
        have ht := wf_has_type_rhs hTW ht
        cases v <;> simp [Oracle.rhsWith, Inox.Semantics.prim_has_type] at ht
        exact .int _
      | BooleanType =>
        rw [hO.resolve]
        have ht := wf_has_type_rhs hTW ht
        cases v <;> simp [Oracle.rhsWith, Inox.Semantics.prim_has_type] at ht
        exact .bool _
      | UnitType =>
        rw [hO.resolve]
        have ht := wf_has_type_rhs hTW ht
        cases v <;> simp [Oracle.rhsWith, Inox.Semantics.prim_has_type] at ht
        exact .unit
      | CharType =>
        rw [hO.resolve]
        have ht := wf_has_type_rhs hTW ht
        cases v <;> simp [Oracle.rhsWith, Inox.Semantics.prim_has_type] at ht
        exact .char (by simp_all)
      | RealType =>
        rw [hO.resolve]
        have ht := wf_has_type_rhs hTW ht
        cases v <;> simp [Oracle.rhsWith, Inox.Semantics.prim_has_type] at ht
        exact .real (by simp_all) (by simp_all)
      | StringType =>
        rw [hO.resolve]
        have ht := wf_has_type_rhs hTW ht
        cases v <;> simp [Oracle.rhsWith, Inox.Semantics.prim_has_type] at ht
        exact .str (by simp_all)
      | BVType s w =>
        rw [hO.resolve] at hNT ⊢
        simp only [noBagKeyTy, decide_eq_true_eq] at hNT
        have ht := wf_has_type_rhs hTW ht
        cases v <;> simp [Oracle.rhsWith, Inox.Semantics.prim_has_type] at ht
        obtain ⟨⟨rfl, rfl⟩, hx1, hx2⟩ := ht
        exact .bv hNT ⟨hx1, hx2⟩
      | FPType e s =>
        rw [hO.resolve] at hNT ⊢
        dsimp only at hNT ⊢
        simp only [noBagKeyTy, decide_eq_true_eq] at hNT
        have ht := wf_has_type_rhs hTW ht
        cases v <;> simp [Oracle.rhsWith, Inox.Semantics.prim_has_type] at ht
        obtain ⟨⟨he, hs⟩, ⟨hx1, hx2⟩, hx3⟩ := ht
        subst he hs
        exact .fp hNT ⟨hx1, hx2, hx3⟩
      | RoundingModeType =>
        rw [hO.resolve]
        have ht := wf_has_type_rhs hTW ht
        cases v <;> simp [Oracle.rhsWith, Inox.Semantics.prim_has_type] at ht
        exact .rm _
      | TypeParameter a =>
        cases hl : lookup_type (env_types env) a with
        | none =>
          rw [hO.resolve]; dsimp only
          rw [hl]; dsimp only
          have ht := wf_has_type_rhs hTW ht
          dsimp only [Oracle.rhsWith, Oracle.answer] at ht
          simp only [hl] at ht
          cases v <;> simp at ht
          exact .tparam a _
        | some b =>
          cases b with
          | TypeBinding y u uenv =>
            rw [hO.resolve] at hNT ⊢; dsimp only at hNT ⊢
            rw [hl] at hNT ⊢; dsimp only at hNT ⊢
            have ht := wf_has_type_rhs hTW ht
            dsimp only [Oracle.rhsWith, Oracle.answer] at ht
            simp only [hl] at ht
            have hsz := Inox.Encoded.lookup_type_size hl
            exact ihm (sizeOf uenv + 1) (by omega) v u (.Env uenv []) hk (Nat.lt_succ_self _) hNT ht
      | TupleType Ts =>
        cases v with
        | TupleV vs =>
          rw [hO.resolve] at hNT ⊢
          dsimp only at hNT ⊢
          simp only [noBagKeyTy] at hNT
          have ht := wf_has_type_rhs hTW ht
          dsimp only [Oracle.rhsWith, Oracle.answer] at ht
          have hsz : ∀ w ∈ vs, sizeOf w + 1 < k := fun w hmem => by
            have := List.sizeOf_lt_of_mem hmem
            simp only [Value.TupleV.sizeOf_spec] at hk
            omega
          refine .tuple ?_
          suffices hgen : ∀ (Us : List Ty) (ws : List Value),
              noBagKeyTys (lookupSortKey sorts) (O.resolve_all (env_types env) Us) = true →
              O.have_types P env ws Us = true →
              (∀ w ∈ ws, sizeOf w + 1 < k) →
              KeyVals (ctorsOf P) (sortsOf P) (O.resolve_all (env_types env) Us) ws from
            hgen Ts vs hNT ht hsz
          intro Us
          induction Us with
          | nil =>
            intro ws _ hht _
            cases ws with
            | nil =>
              rw [hO.resolve_all]
              exact .nil
            | cons w ws =>
              have hht := wf_have_types_rhs hTW hht
              simp [Oracle.rhsWith] at hht
          | cons U Us ihTs =>
            intro ws hNT hht hsz
            cases ws with
            | nil =>
              have hht := wf_have_types_rhs hTW hht
              simp [Oracle.rhsWith] at hht
            | cons w ws =>
              have hht := wf_have_types_rhs hTW hht
              dsimp only [Oracle.rhsWith, Oracle.answer] at hht
              rw [Bool.and_eq_true] at hht
              rw [hO.resolve_all] at hNT ⊢
              simp only [noBagKeyTys, Bool.and_eq_true] at hNT
              have hkv := ihk (sizeOf w + 1)
                (hsz w List.mem_cons_self)
                (sizeOf (env_types env) + 1) w U env
                (Nat.lt_succ_self _) (Nat.lt_succ_self _) hNT.1 hht.1
              exact .cons hkv (ihTs ws hNT.2 hht.2 (fun x hx => hsz x (List.mem_cons_of_mem _ hx)))
        | _ =>
          have ht := wf_has_type_rhs hTW ht
          simp [Oracle.rhsWith] at ht
      | ADTType s args =>
        cases v with
        | ADTV c vtps vs =>
          rw [hO.resolve] at hNT ⊢
          dsimp only at hNT ⊢
          simp only [noBagKeyTy] at hNT
          cases hs_lkp : lookupSortKey sorts s with
          | none => simp [hs_lkp] at hNT
          | some tps =>
            simp only [hs_lkp, Bool.and_eq_true, beq_iff_eq] at hNT
            obtain ⟨hlen_tps, hNT_args⟩ := hNT
            obtain ⟨_, hnd_tps, ⟨hs0_lkp, _⟩, hc_all, _⟩ := keySortsCheck_lookup hK hs_lkp
            rcases P with ⟨fns, cs, ss, is, eqp, ftp⟩
            simp only [ctorsOf, sortsOf] at hs0_lkp hc_all hO hTW ⊢
            have ht := wf_has_type_rhs hTW ht
            dsimp only [Oracle.rhsWith, Oracle.answer] at ht
            simp only [hs0_lkp] at ht
            split at ht
            · next c1 s2 fields hc_lkp =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
              obtain ⟨⟨hs_eq, hvtps⟩, ⟨hparams_bool, _⟩⟩ := ht
              subst s2
              obtain ⟨hmem_c, _, _, hc1_eq⟩ := Inox.Simplified.lookup_ctor_mem hc_lkp
              cases hc1_eq
              obtain ⟨hc0_exact, _, hfs_all⟩ := hc_all c s fields hmem_c rfl
              have h_erase_args :
                  erase_all (O.resolve_all (env_types env) args) = O.resolve_all (env_types env) args :=
                noBagKeyTys_erase (lookupSortKey sorts) _ hNT_args
              have hvtps_eq : vtps = O.resolve_all (env_types env) args := by
                rw [hvtps, h_erase_args]
              subst hvtps_eq
              have hlen_args : tps.length = args.length := by
                simpa [resolve_all_length hO (env_types env) args] using hlen_tps.symm
              have hσ_nt : ∀ a t, (a, t) ∈ tps.zip (O.resolve_all (env_types env) args) →
                  noBagKeyTy (lookupSortKey sorts) t = true := by
                intro a t hat
                have ht_mem : t ∈ O.resolve_all (env_types env) args := (List.of_mem_zip hat).2
                rw [noBagKeyTys_eq_all (lookupSortKey sorts), List.all_eq_true] at hNT_args
                exact hNT_args t ht_mem
              have hsz : ∀ w ∈ vs,
                  sizeOf w < sizeOf (Value.ADTV c (O.resolve_all (env_types env) args) vs) :=
                fun w hw_mem => by
                  have := List.sizeOf_lt_of_mem hw_mem
                  simp only [Value.ADTV.sizeOf_spec]
                  omega
              refine .adt hc0_exact hs0_lkp hlen_tps.symm ?_ h_erase_args
              clear hc_lkp hmem_c hvtps hc0_exact hs0_lkp h_erase_args
              have hfields : ∀ f F, Param.Param f F ∈ fields →
                  noBagKeyTy (lookupSortKey sorts) F = true ∧ boundTps tps F = true := fun f F hf =>
                ⟨(hfs_all f F hf).1, (hfs_all f F hf).2.1⟩
              clear hfs_all hc_all
              suffices hgen : ∀ (fs0 : List Param) (bvars : List Binding) (ws : List Value),
                  (∀ f F, Param.Param f F ∈ fs0 →
                    noBagKeyTy (lookupSortKey sorts) F = true ∧ boundTps tps F = true) →
                  (∀ w ∈ ws, sizeOf w < sizeOf (Value.ADTV c (O.resolve_all (env_types env) args) vs)) →
                  O.params_have_types ⟨fns, cs, ss, is, eqp, ftp⟩
                    (.Env (bind_types tps args (env_types env)) bvars) ws fs0 = true →
                  KeyVals cs ss (fs0.map (fun p => match p with
                    | .Param _ F => substTyG (tps.zip (O.resolve_all (env_types env) args)) F)) ws by
                exact hgen fields [] vs hfields hsz hparams_bool
              intro fs0
              induction fs0 with
              | nil =>
                intro bvars ws _ _ hdp
                cases ws with
                | nil => exact .nil
                | cons w rest =>
                  have hdp := wf_params_rhs hTW hdp
                  simp [Oracle.rhsWith] at hdp
              | cons p rest ihf =>
                intro bvars ws hfp hwsz hdp
                cases p with
                | Param fn FT =>
                  cases ws with
                  | nil =>
                    have hdp := wf_params_rhs hTW hdp
                    simp [Oracle.rhsWith] at hdp
                  | cons w rest_w =>
                    have hdp := wf_params_rhs hTW hdp
                    dsimp only [Oracle.rhsWith, Oracle.answer] at hdp
                    rw [Bool.and_eq_true] at hdp
                    have hFT := hfp fn FT List.mem_cons_self
                    have hres := resolve_bind_boundTps hO tps args (env_types env) hnd_tps hlen_args FT hFT.2
                    have hNT_FT : noBagKeyTy (lookupSortKey sorts)
                        (substTyG (tps.zip (O.resolve_all (env_types env) args)) FT) = true :=
                      noBagKeyTy_subst (lookupSortKey sorts) _ hσ_nt FT hFT.1
                    have hkv := ihk (sizeOf w + 1)
                      (by have := hwsz w List.mem_cons_self; omega)
                      (sizeOf (bind_types tps args (env_types env)) + 1)
                      w FT (.Env (bind_types tps args (env_types env)) bvars)
                      (Nat.lt_succ_self _) (Nat.lt_succ_self _)
                      (by have hres' := hres; dsimp only [env_types] at hres' ⊢; rw [hres']; exact hNT_FT)
                      hdp.1
                    simp only [ctorsOf, sortsOf] at hkv
                    rw [env_types, hres] at hkv
                    have hdp2 := hdp.2
                    simp only [env_bind, env_types] at hdp2
                    exact .cons hkv (ihf (.Binding fn w :: bvars) rest_w
                      (fun g G hg => hfp g G (List.mem_cons_of_mem _ hg))
                      (fun x hx => hwsz x (List.mem_cons_of_mem _ hx))
                      hdp2)
            · simp at ht
        | _ =>
          have ht := wf_has_type_rhs hTW ht
          cases P; simp [Oracle.rhsWith] at ht
      | _ =>
        rw [hO.resolve] at hNT
        dsimp only at hNT
        simp [noBagKeyTy] at hNT

theorem keyVal_of_has_type {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    {cs1 : List Constructor} {ss1 : List ADTSort} {bagSort : Id} {sorts : List (Id × List Id)}
    (hK : keySortsCheck (ctorsOf P) cs1 (sortsOf P) ss1 bagSort sorts = true) :
    ∀ (k : Nat) (v : Value) (T : Ty) (env : Env), sizeOf v < k →
      noBagKeyTy (lookupSortKey sorts) (O.resolve (env_types env) T) = true →
      O.has_type P env v T = true →
      KeyVal (ctorsOf P) (sortsOf P) (O.resolve (env_types env) T) v :=
  fun k v T env hk hNT ht =>
    keyVal_of_has_type_gen hO hTW hK k (sizeOf (env_types env) + 1) v T env hk (Nat.lt_succ_self _) hNT ht

/-! ### KeyVal inversion helpers, reverse typing (`Oracle.Det`), and `KeyEq` -/

theorem keyVal_int_inv {cs : List Constructor} {ss : List ADTSort} {v : Value}
    (h : KeyVal cs ss .IntegerType v) : ∃ i, v = .IntV i := by
  cases h with | int i => exact ⟨i, rfl⟩

theorem keyVal_bool_inv {cs : List Constructor} {ss : List ADTSort} {v : Value}
    (h : KeyVal cs ss .BooleanType v) : ∃ b, v = .BoolV b := by
  cases h with | bool b => exact ⟨b, rfl⟩

theorem keyVal_unit_inv {cs : List Constructor} {ss : List ADTSort} {v : Value}
    (h : KeyVal cs ss .UnitType v) : v = .UnitV := by
  cases h with | unit => rfl

theorem keyVal_char_inv {cs : List Constructor} {ss : List ADTSort} {v : Value}
    (h : KeyVal cs ss .CharType v) : ∃ c, v = .CharV c ∧ 0 ≤ c ∧ c < 65536 := by
  cases h with | char h => exact ⟨_, rfl, h⟩

theorem keyVal_real_inv {cs : List Constructor} {ss : List ADTSort} {v : Value}
    (h : KeyVal cs ss .RealType v) :
    ∃ n d, v = .RealV n d ∧ 0 < d ∧ Inox.Semantics.gcd (Inox.Semantics.abs n) d = 1 := by
  cases h with | real h0 hg => exact ⟨_, _, rfl, h0, hg⟩

theorem keyVal_str_inv {cs : List Constructor} {ss : List ADTSort} {v : Value}
    (h : KeyVal cs ss .StringType v) : ∃ xs, v = .StringV xs ∧ valid_chars xs = true := by
  cases h with | str h => exact ⟨_, rfl, h⟩

theorem keyVal_bv_inv {cs : List Constructor} {ss : List ADTSort} {s : Bool} {w : Int} {v : Value}
    (h : KeyVal cs ss (.BVType s w) v) : ∃ x, v = .BVV s w x ∧ 0 < w ∧ 0 ≤ x ∧ x < pow2 w := by
  cases h with | bv hw hx => exact ⟨_, rfl, hw, hx⟩

theorem keyVal_fp_inv {cs : List Constructor} {ss : List ADTSort} {e s : Int} {v : Value}
    (h : KeyVal cs ss (.FPType e s) v) :
    ∃ x, v = .FPV e s x ∧ 0 ≤ e + s ∧ 0 ≤ x ∧ x < pow2 (e + s) ∧ x = fp_canonical e s x := by
  cases h with | fp hes hx => exact ⟨_, rfl, hes, hx⟩

theorem keyVal_rm_inv {cs : List Constructor} {ss : List ADTSort} {v : Value}
    (h : KeyVal cs ss .RoundingModeType v) : ∃ m, v = .RoundingModeV m := by
  cases h with | rm m => exact ⟨m, rfl⟩

theorem keyVal_tparam_inv {cs : List Constructor} {ss : List ADTSort} {a : Id} {v : Value}
    (h : KeyVal cs ss (.TypeParameter a) v) : ∃ i, v = .IntV i := by
  cases h with | tparam _ i => exact ⟨i, rfl⟩

theorem keyVal_tuple_inv {cs : List Constructor} {ss : List ADTSort} {Ts : List Ty} {v : Value}
    (h : KeyVal cs ss (.TupleType Ts) v) : ∃ vs, v = .TupleV vs ∧ KeyVals cs ss Ts vs := by
  cases h with | tuple hvs => exact ⟨_, rfl, hvs⟩

theorem keyVal_adt_inv {cs : List Constructor} {ss : List ADTSort} {s : Id} {args : List Ty}
    {v : Value} (h : KeyVal cs ss (.ADTType s args) v) :
    ∃ c fs tparams vs, v = .ADTV c args vs ∧
      lookup_ctor cs c = .Ok (.Constructor c s fs) ∧
      lookup_sort ss s = .Ok (.Sort s tparams none none) ∧
      tparams.length = args.length ∧
      KeyVals cs ss (fs.map fun | .Param _ F => substTyG (tparams.zip args) F) vs ∧
      erase_all args = args := by
  cases h with | adt hc hs hl hvs her => exact ⟨_, _, _, _, rfl, hc, hs, hl, hvs, her⟩

theorem keyVal_det_has_type_gen {O : Oracle} (hO : O.Sound) {P : Program}
    {cs1 : List Constructor} {ss1 : List ADTSort} {bagSort : Id} {sorts : List (Id × List Id)}
    (hK : keySortsCheck (ctorsOf P) cs1 (sortsOf P) ss1 bagSort sorts = true) :
    ∀ (k m : Nat) (v : Value) (T : Ty) (env : Env), sizeOf v < k → sizeOf (env_types env) < m →
      noBagKeyTy (lookupSortKey sorts) (O.resolve (env_types env) T) = true →
      KeyVal (ctorsOf P) (sortsOf P) (O.resolve (env_types env) T) v →
      O.Det (.has_type P env v T) true := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ihk =>
    intro m
    induction m using Nat.strongRecOn with
    | _ m ihm =>
      intro v T env hk hm hNT hkv
      cases T with
      | IntegerType =>
        rw [hO.resolve] at hkv
        obtain ⟨i, rfl⟩ := keyVal_int_inv hkv
        exact Inox.Semantics.Oracle.Det.leaf fun _ _ => by simp [Oracle.rhsWith, Inox.Semantics.prim_has_type]
      | BooleanType =>
        rw [hO.resolve] at hkv
        obtain ⟨b, rfl⟩ := keyVal_bool_inv hkv
        exact Inox.Semantics.Oracle.Det.leaf fun _ _ => by simp [Oracle.rhsWith, Inox.Semantics.prim_has_type]
      | UnitType =>
        rw [hO.resolve] at hkv
        dsimp only at hkv
        rcases keyVal_unit_inv hkv with rfl
        exact Inox.Semantics.Oracle.Det.leaf fun _ _ => by simp [Oracle.rhsWith, Inox.Semantics.prim_has_type]
      | CharType =>
        rw [hO.resolve] at hkv
        dsimp only at hkv
        obtain ⟨c, rfl, h1, h2⟩ := keyVal_char_inv hkv
        exact Inox.Semantics.Oracle.Det.leaf fun _ _ => by
          simp [Oracle.rhsWith, Inox.Semantics.prim_has_type, h1, h2]
      | RealType =>
        rw [hO.resolve] at hkv
        dsimp only at hkv
        obtain ⟨n, d, rfl, h0, hg⟩ := keyVal_real_inv hkv
        exact Inox.Semantics.Oracle.Det.leaf fun _ _ => by
          simp [Oracle.rhsWith, Inox.Semantics.prim_has_type, h0, hg]
      | StringType =>
        rw [hO.resolve] at hkv
        dsimp only at hkv
        obtain ⟨xs, rfl, hxs⟩ := keyVal_str_inv hkv
        exact Inox.Semantics.Oracle.Det.leaf fun _ _ => by
          simp [Oracle.rhsWith, Inox.Semantics.prim_has_type, hxs]
      | BVType s w =>
        rw [hO.resolve] at hkv
        dsimp only at hkv
        obtain ⟨x, rfl, _hw0, hx1, hx2⟩ := keyVal_bv_inv hkv
        exact Inox.Semantics.Oracle.Det.leaf fun _ _ => by
          simp [Oracle.rhsWith, Inox.Semantics.prim_has_type, hx1, hx2]
      | FPType e s =>
        rw [hO.resolve] at hkv
        dsimp only at hkv
        obtain ⟨x, rfl, _hes, hx1, hx2, hx3⟩ := keyVal_fp_inv hkv
        exact Inox.Semantics.Oracle.Det.leaf fun _ _ => by
          simp [Oracle.rhsWith, Inox.Semantics.prim_has_type, hx1, hx2]
          exact hx3
      | RoundingModeType =>
        rw [hO.resolve] at hkv
        dsimp only at hkv
        obtain ⟨rm, rfl⟩ := keyVal_rm_inv hkv
        exact Inox.Semantics.Oracle.Det.leaf fun _ _ => by simp [Oracle.rhsWith, Inox.Semantics.prim_has_type]
      | TypeParameter a =>
        cases hl : lookup_type (env_types env) a with
        | none =>
          rw [hO.resolve] at hkv; dsimp only at hkv
          rw [hl] at hkv; dsimp only at hkv
          obtain ⟨i, rfl⟩ := keyVal_tparam_inv hkv
          exact Inox.Semantics.Oracle.Det.leaf fun _ _ => by simp [Oracle.rhsWith, hl]
        | some b =>
          cases b with
          | TypeBinding y u uenv =>
            rw [hO.resolve] at hNT hkv; dsimp only at hNT hkv
            rw [hl] at hNT hkv; dsimp only at hNT hkv
            have hsz := Inox.Encoded.lookup_type_size hl
            have hd := ihm (sizeOf uenv + 1) (by omega) v u (.Env uenv []) hk (Nat.lt_succ_self _) hNT hkv
            have hwf : O.WF (.has_type P env v (.TypeParameter a)) :=
              Inox.Semantics.Oracle.WF.intro fun qa hqa => by
                simp only [Oracle.rhsWith, hl]
                rw [hd.agree hqa, hd.agree Inox.Semantics.Oracle.consistent_detAnswer]
            have hans : O.has_type P env v (.TypeParameter a) = true := by
              rw [hO.has_type _ _ _ _ hwf]
              simp only [hl]
              exact hO.det hd
            exact hO.det_true hwf hans
      | TupleType Ts =>
        rw [hO.resolve] at hNT hkv
        dsimp only at hNT hkv
        simp only [noBagKeyTy] at hNT
        obtain ⟨vs, rfl, hkvs⟩ := keyVal_tuple_inv hkv
        have hsz : ∀ w ∈ vs, sizeOf w + 1 < k := fun w hw_mem => by
          have := List.sizeOf_lt_of_mem hw_mem
          simp only [Value.TupleV.sizeOf_spec] at hk
          omega
        have hdet_vs : O.Det (.have_types P env vs Ts) true := by
          clear hkv
          suffices hgen : ∀ (Us : List Ty) (ws : List Value),
              noBagKeyTys (lookupSortKey sorts) (O.resolve_all (env_types env) Us) = true →
              KeyVals (ctorsOf P) (sortsOf P) (O.resolve_all (env_types env) Us) ws →
              (∀ w ∈ ws, sizeOf w + 1 < k) →
              O.Det (.have_types P env ws Us) true from
            hgen Ts vs hNT hkvs hsz
          intro Us
          induction Us with
          | nil =>
            intro ws _ hkw _
            rw [hO.resolve_all] at hkw
            cases hkw
            exact Inox.Semantics.Oracle.Det.have_types_nil
          | cons U Us ihTs =>
            intro ws hNT hkw hsz
            rw [hO.resolve_all] at hNT hkw
            simp only [noBagKeyTys, Bool.and_eq_true] at hNT
            cases hkw with
            | cons hw_kv hws_kv =>
              rename_i w rest_w
              have hdw := ihk (sizeOf w + 1)
                (hsz w List.mem_cons_self)
                (sizeOf (env_types env) + 1) w U env
                (Nat.lt_succ_self _) (Nat.lt_succ_self _) hNT.1 hw_kv
              exact Inox.Semantics.Oracle.Det.have_types_cons hdw
                (ihTs rest_w hNT.2 hws_kv (fun x hx => hsz x (List.mem_cons_of_mem _ hx)))
        have hwf : O.WF (.has_type P env (.TupleV vs) (.TupleType Ts)) :=
          Inox.Semantics.Oracle.WF.intro fun qa hqa => by
            simp only [Oracle.rhsWith]
            rw [hdet_vs.agree hqa, hdet_vs.agree Inox.Semantics.Oracle.consistent_detAnswer]
        have hans : O.has_type P env (.TupleV vs) (.TupleType Ts) = true := by
          rw [hO.has_type _ _ _ _ hwf]
          exact hO.det hdet_vs
        exact hO.det_true hwf hans
      | ADTType s args =>
        rw [hO.resolve] at hNT hkv
        dsimp only at hNT hkv
        simp only [noBagKeyTy] at hNT
        cases hs_lkp : lookupSortKey sorts s with
        | none => simp [hs_lkp] at hNT
        | some tps =>
          simp only [hs_lkp, Bool.and_eq_true, beq_iff_eq] at hNT
          obtain ⟨hlen_tps, hNT_args⟩ := hNT
          obtain ⟨_, hnd_tps, ⟨hs0_lkp, _⟩, hc_all, _⟩ := keySortsCheck_lookup hK hs_lkp
          obtain ⟨c, fs, tparams, vs, rfl, hc_lkp, hs_lkp', _, hkvs, her⟩ := keyVal_adt_inv hkv
          rw [hs0_lkp] at hs_lkp'
          cases hs_lkp'
          have hmem := Inox.Simplified.lookup_ctor_mem hc_lkp
          obtain ⟨_, _, hfs_all⟩ := hc_all c s fs hmem.1 rfl
          have hlen_args : tps.length = args.length := by
            simpa [resolve_all_length hO (env_types env) args] using hlen_tps.symm
          have hσ_nt : ∀ a t, (a, t) ∈ tps.zip (O.resolve_all (env_types env) args) →
              noBagKeyTy (lookupSortKey sorts) t = true := by
            intro a t hat
            have ht_mem : t ∈ O.resolve_all (env_types env) args := (List.of_mem_zip hat).2
            rw [noBagKeyTys_eq_all (lookupSortKey sorts), List.all_eq_true] at hNT_args
            exact hNT_args t ht_mem
          have hsz : ∀ w ∈ vs,
              sizeOf w < sizeOf (Value.ADTV c (O.resolve_all (env_types env) args) vs) :=
            fun w hw_mem => by
              have := List.sizeOf_lt_of_mem hw_mem
              simp only [Value.ADTV.sizeOf_spec]
              omega
          have hfields : ∀ f F, Param.Param f F ∈ fs →
              noBagKeyTy (lookupSortKey sorts) F = true ∧ boundTps tps F = true := fun f F hf =>
            ⟨(hfs_all f F hf).1, (hfs_all f F hf).2.1⟩
          have hdet_p : O.Det (.params_have_types P
              (.Env (bind_types tps args (env_types env)) []) vs fs) true := by
            suffices hgen : ∀ (fs0 : List Param) (bvars : List Binding) (ws : List Value),
                (∀ f F, Param.Param f F ∈ fs0 →
                  noBagKeyTy (lookupSortKey sorts) F = true ∧ boundTps tps F = true) →
                (∀ w ∈ ws, sizeOf w < sizeOf (Value.ADTV c (O.resolve_all (env_types env) args) vs)) →
                KeyVals (ctorsOf P) (sortsOf P) (fs0.map (fun p => match p with
                  | .Param _ F => substTyG (tps.zip (O.resolve_all (env_types env) args)) F)) ws →
                O.Det (.params_have_types P (.Env (bind_types tps args (env_types env)) bvars) ws fs0) true by
              exact hgen fs [] vs hfields hsz hkvs
            intro fs0
            induction fs0 with
            | nil =>
              intro bvars ws _ _ hkw
              cases hkw
              exact Inox.Semantics.Oracle.Det.params_nil
            | cons p rest ihf =>
              intro bvars ws hfp hwsz hkw
              cases p with
              | Param fn FT =>
                cases hkw with
                | cons hw_kv hrest_kw =>
                  rename_i w rest_w
                  have hFT := hfp fn FT List.mem_cons_self
                  have hres := resolve_bind_boundTps hO tps args (env_types env) hnd_tps hlen_args FT hFT.2
                  have hNT_FT : noBagKeyTy (lookupSortKey sorts)
                      (substTyG (tps.zip (O.resolve_all (env_types env) args)) FT) = true :=
                    noBagKeyTy_subst (lookupSortKey sorts) _ hσ_nt FT hFT.1
                  have hdw := ihk (sizeOf w + 1)
                    (by have := hwsz w List.mem_cons_self; omega)
                    (sizeOf (bind_types tps args (env_types env)) + 1)
                    w FT (.Env (bind_types tps args (env_types env)) bvars)
                    (Nat.lt_succ_self _) (Nat.lt_succ_self _)
                    (by have hres' := hres; dsimp only [env_types] at hres' ⊢; rw [hres']; exact hNT_FT)
                    (by have hres' := hres; dsimp only [env_types] at hres' ⊢; rw [hres']; exact hw_kv)
                  refine Inox.Semantics.Oracle.Det.params_cons hdw ?_
                  simpa only [env_bind, env_vars, env_types] using
                    ihf (.Binding fn w :: bvars) rest_w
                      (fun g G hg => hfp g G (List.mem_cons_of_mem _ hg))
                      (fun x hx => hwsz x (List.mem_cons_of_mem _ hx))
                      hrest_kw
          rcases P with ⟨fns, cs, ss, is, eqp, ftp⟩
          simp only [ctorsOf, sortsOf] at hc_lkp hs0_lkp
          have hwf : O.WF (.has_type ⟨fns, cs, ss, is, eqp, ftp⟩ env
              (.ADTV c (O.resolve_all (env_types env) args) vs) (.ADTType s args)) :=
            Inox.Semantics.wf_adt fun c1 s2 fields s3 tparams1 inv eqf hc1 hs1 hss htp => by
              rw [hc_lkp] at hc1; cases hc1
              rw [hs0_lkp] at hs1; cases hs1
              exact ⟨true, hdet_p, fun _ _ hnone => by cases hnone⟩
          have hans : O.has_type ⟨fns, cs, ss, is, eqp, ftp⟩ env
              (.ADTV c (O.resolve_all (env_types env) args) vs) (.ADTType s args) = true := by
            have hp_eq : O.params_have_types ⟨fns, cs, ss, is, eqp, ftp⟩
                (.Env (bind_types tps args (env_types env)) []) vs fs = true := hO.det hdet_p
            rw [hO.has_type _ _ _ _ hwf]
            simp only [hc_lkp, hs0_lkp, her, decide_true, Bool.true_and, hp_eq]
          exact hO.det_true hwf hans
      | _ =>
        rw [hO.resolve] at hNT
        dsimp only at hNT
        simp [noBagKeyTy] at hNT

theorem keyVal_det_has_type {O : Oracle} (hO : O.Sound) {P : Program}
    {cs1 : List Constructor} {ss1 : List ADTSort} {bagSort : Id} {sorts : List (Id × List Id)}
    (hK : keySortsCheck (ctorsOf P) cs1 (sortsOf P) ss1 bagSort sorts = true)
    {T0 : Ty} (hNT : noBagKeyTy (lookupSortKey sorts) T0 = true)
    {v : Value} (hv : KeyVal (ctorsOf P) (sortsOf P) T0 v) (bs : List Binding) :
    O.Det (.has_type P (.Env [] bs) v T0) true := by
  have hres := (resolve_nil_all O hO).1 T0
  exact keyVal_det_has_type_gen hO hK (sizeOf v + 1) (sizeOf ([] : List TypeBinding) + 1)
    v T0 (.Env [] bs) (Nat.lt_succ_self _) (Nat.lt_succ_self _)
    (by simpa only [env_types, hres] using hNT)
    (by simpa only [env_types, hres] using hv)

theorem real_eq_iff_canon {n1 d1 n2 d2 : Int}
    (hd1 : 0 < d1) (hg1 : Inox.Semantics.gcd (Inox.Semantics.abs n1) d1 = 1)
    (hd2 : 0 < d2) (hg2 : Inox.Semantics.gcd (Inox.Semantics.abs n2) d2 = 1) :
    n1 * d2 = n2 * d1 ↔ n1 = n2 ∧ d1 = d2 := by
  constructor
  · intro hmul
    have ha1 : Inox.Semantics.abs n1 = (n1.natAbs : Int) := by
      unfold Inox.Semantics.abs; split <;> omega
    have ha2 : Inox.Semantics.abs n2 = (n2.natAbs : Int) := by
      unfold Inox.Semantics.abs; split <;> omega
    have hdd1 : d1 = (d1.toNat : Int) := by omega
    have hdd2 : d2 = (d2.toNat : Int) := by omega
    rw [ha1, hdd1, Inox.Bridge.gcd_nat] at hg1
    rw [ha2, hdd2, Inox.Bridge.gcd_nat] at hg2
    have hcop1 : Nat.Coprime d1.toNat n1.natAbs := (show Nat.Coprime n1.natAbs d1.toNat from by
      unfold Nat.Coprime; exact_mod_cast hg1).symm
    have hcop2 : Nat.Coprime d2.toNat n2.natAbs := (show Nat.Coprime n2.natAbs d2.toNat from by
      unfold Nat.Coprime; exact_mod_cast hg2).symm
    have habs_mul : n1.natAbs * d2.toNat = n2.natAbs * d1.toNat := by
      have hnat : (n1 * d2).natAbs = (n2 * d1).natAbs := by rw [hmul]
      simp only [Int.natAbs_mul] at hnat
      have hn1d2 : d2.natAbs = d2.toNat := by omega
      have hn2d1 : d1.natAbs = d1.toNat := by omega
      rwa [hn1d2, hn2d1] at hnat
    have hd1_dvd : d1.toNat ∣ d2.toNat := by
      refine hcop1.dvd_of_dvd_mul_left ?_
      exact ⟨n2.natAbs, by rw [habs_mul, Nat.mul_comm]⟩
    have hd2_dvd : d2.toNat ∣ d1.toNat := by
      refine hcop2.dvd_of_dvd_mul_left ?_
      exact ⟨n1.natAbs, by rw [← habs_mul, Nat.mul_comm]⟩
    have hdeq_nat : d1.toNat = d2.toNat := Nat.dvd_antisymm hd1_dvd hd2_dvd
    have hdeq : d1 = d2 := by omega
    subst hdeq
    have hneq : n1 = n2 := Int.eq_of_mul_eq_mul_right (by omega) hmul
    exact ⟨hneq, rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem keyVal_keyEq {O : Oracle} (hO : O.Sound) (P : Program) (T0 : Ty) :
    KeyEq O P (KeyVal (ctorsOf P) (sortsOf P) T0) valEq where
  eq := by
    suffices hgen : ∀ (k : Nat) (T : Ty) (x y : Value), sizeOf x < k →
        KeyVal (ctorsOf P) (sortsOf P) T x → KeyVal (ctorsOf P) (sortsOf P) T y →
        ∀ fuel : Int, O.value_eq P fuel x y = .Ok (valEq x y) by
      intro fuel x y hx hy
      exact hgen (sizeOf x + 1) T0 x y (Nat.lt_succ_self _) hx hy fuel
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      intro T x y hsz hx hy fuel
      cases T with
      | IntegerType =>
        obtain ⟨a, rfl⟩ := keyVal_int_inv hx
        obtain ⟨b, rfl⟩ := keyVal_int_inv hy
        rw [hO.value_eq]; simp [valEq]
      | BooleanType =>
        obtain ⟨a, rfl⟩ := keyVal_bool_inv hx
        obtain ⟨b, rfl⟩ := keyVal_bool_inv hy
        rw [hO.value_eq]; simp [valEq]
      | UnitType =>
        rcases keyVal_unit_inv hx with rfl
        rcases keyVal_unit_inv hy with rfl
        rw [hO.value_eq]; simp [valEq]
      | CharType =>
        obtain ⟨a, rfl, _⟩ := keyVal_char_inv hx
        obtain ⟨b, rfl, _⟩ := keyVal_char_inv hy
        rw [hO.value_eq]; simp [valEq]
      | RealType =>
        obtain ⟨n1, d1, rfl, _, _⟩ := keyVal_real_inv hx
        obtain ⟨n2, d2, rfl, _, _⟩ := keyVal_real_inv hy
        rw [hO.value_eq]; simp [valEq]
      | StringType =>
        obtain ⟨xs1, rfl, _⟩ := keyVal_str_inv hx
        obtain ⟨xs2, rfl, _⟩ := keyVal_str_inv hy
        rw [hO.value_eq]; simp [valEq]
      | BVType s w =>
        obtain ⟨a, rfl, _⟩ := keyVal_bv_inv hx
        obtain ⟨b, rfl, _⟩ := keyVal_bv_inv hy
        rw [hO.value_eq]; simp [valEq]
      | FPType e s =>
        obtain ⟨a, rfl, _⟩ := keyVal_fp_inv hx
        obtain ⟨b, rfl, _⟩ := keyVal_fp_inv hy
        rw [hO.value_eq]; simp [valEq]
      | RoundingModeType =>
        obtain ⟨a, rfl⟩ := keyVal_rm_inv hx
        obtain ⟨b, rfl⟩ := keyVal_rm_inv hy
        rw [hO.value_eq]; simp [valEq]
      | TypeParameter a =>
        obtain ⟨i, rfl⟩ := keyVal_tparam_inv hx
        obtain ⟨j, rfl⟩ := keyVal_tparam_inv hy
        rw [hO.value_eq]; simp [valEq]
      | TupleType Ts =>
        obtain ⟨vs1, rfl, hvs1⟩ := keyVal_tuple_inv hx
        obtain ⟨vs2, rfl, hvs2⟩ := keyVal_tuple_inv hy
        rw [hO.value_eq]; dsimp only
        clear hx hy
        suffices hgen : ∀ (Us : List Ty) (ws1 ws2 : List Value),
            sizeOf (Value.TupleV ws1) < k →
            KeyVals (ctorsOf P) (sortsOf P) Us ws1 →
            KeyVals (ctorsOf P) (sortsOf P) Us ws2 →
            O.values_eq P fuel ws1 ws2 = .Ok (valEq (.TupleV ws1) (.TupleV ws2)) by
          exact hgen Ts vs1 vs2 hsz hvs1 hvs2
        intro Us
        induction Us with
        | nil =>
          intro ws1 ws2 _ hw1 hw2
          cases hw1; cases hw2
          rw [hO.values_eq]; simp [valEq]
        | cons U Us ihT =>
          intro ws1 ws2 hwsz hw1 hw2
          cases hw1 with
          | cons hu1 hr1 =>
            cases hw2 with
            | cons hu2 hr2 =>
              rename_i u1 r1 u2 r2
              have hlt1 : sizeOf u1 < sizeOf (Value.TupleV (u1 :: r1)) := by
                have := List.sizeOf_lt_of_mem (a := u1) (as := u1 :: r1) List.mem_cons_self
                simp only [Value.TupleV.sizeOf_spec]; omega
              have hlt_r : sizeOf (Value.TupleV r1) < sizeOf (Value.TupleV (u1 :: r1)) := by
                simp only [Value.TupleV.sizeOf_spec, List.cons.sizeOf_spec]; omega
              have h1 := ih (sizeOf u1 + 1) (by omega)
                U u1 u2 (Nat.lt_succ_self _) hu1 hu2 fuel
              have h2 := ihT r1 r2 (by omega) hr1 hr2
              rw [hO.values_eq]; dsimp only
              rw [h1]
              by_cases hu_eq : u1 = u2
              · subst hu_eq
                rw [show valEq (.TupleV (u1 :: r1)) (.TupleV (u1 :: r2)) =
                  valEq (.TupleV r1) (.TupleV r2) by simp [valEq]]
                simp only [valEq, decide_true, dite_true]
                exact h2
              · simp [valEq, hu_eq]
      | ADTType s args =>
        obtain ⟨c1, fs1, tps1, vs1, rfl, hc1, hs1, hl1, hvs1, _⟩ := keyVal_adt_inv hx
        obtain ⟨c2, fs2, tps2, vs2, rfl, hc2, hs2, hl2, hvs2, _⟩ := keyVal_adt_inv hy
        rw [hO.value_eq]; dsimp only
        rcases P with ⟨fns, cs, ss, is, eqp, ftp⟩
        simp only [ctorsOf, sortsOf] at hc1 hs1 hc2 hs2 hvs1 hvs2
        simp only [sort_equality, hc1, hs1]
        by_cases hceq : c1 = c2
        · subst c2
          rw [hc1] at hc2; cases hc2
          rw [hs1] at hs2; cases hs2
          simp only [dite_true]
          clear hx hy hl1 hl2 hc1 hs1
          generalize fs1.map (fun p => match p with | .Param _ F => substTyG (tps1.zip args) F) = Ts at hvs1 hvs2
          suffices hgen : ∀ (Us : List Ty) (ws1 ws2 : List Value),
              sizeOf (Value.ADTV c1 args ws1) < k →
              KeyVals cs ss Us ws1 → KeyVals cs ss Us ws2 →
              O.values_eq ⟨fns, cs, ss, is, eqp, ftp⟩ fuel ws1 ws2 =
                .Ok (valEq (.ADTV c1 args ws1) (.ADTV c1 args ws2)) by
            exact hgen Ts vs1 vs2 hsz hvs1 hvs2
          intro Us
          induction Us with
          | nil =>
            intro ws1 ws2 _ hw1 hw2
            cases hw1; cases hw2
            rw [hO.values_eq]; simp [valEq]
          | cons U Us ihT =>
            intro ws1 ws2 hwsz hw1 hw2
            cases hw1 with
            | cons hu1 hr1 =>
              cases hw2 with
              | cons hu2 hr2 =>
                rename_i u1 r1 u2 r2
                have hlt1 : sizeOf u1 < sizeOf (Value.ADTV c1 args (u1 :: r1)) := by
                  have := List.sizeOf_lt_of_mem (a := u1) (as := u1 :: r1) List.mem_cons_self
                  simp only [Value.ADTV.sizeOf_spec]; omega
                have hlt_r : sizeOf (Value.ADTV c1 args r1) < sizeOf (Value.ADTV c1 args (u1 :: r1)) := by
                  simp only [Value.ADTV.sizeOf_spec, List.cons.sizeOf_spec]; omega
                have h1 := ih (sizeOf u1 + 1) (by omega)
                  U u1 u2 (Nat.lt_succ_self _) hu1 hu2 fuel
                have h2 := ihT r1 r2 (by omega) hr1 hr2
                rw [hO.values_eq]; dsimp only
                rw [h1]
                by_cases hu_eq : u1 = u2
                · subst hu_eq
                  rw [show valEq (.ADTV c1 args (u1 :: r1)) (.ADTV c1 args (u1 :: r2)) =
                    valEq (.ADTV c1 args r1) (.ADTV c1 args r2) by simp [valEq]]
                  simp only [valEq, decide_true, dite_true]
                  exact h2
                · simp [valEq, hu_eq]
        · simp [valEq, hceq]
      | _ => cases hx
  refl a _ := by simp [valEq]
  symm a b _ _ h := by simp only [valEq, decide_eq_true_eq] at h ⊢; exact h.symm
  trans a b c _ _ _ h1 h2 := by
    simp only [valEq, decide_eq_true_eq] at h1 h2 ⊢; exact h1.trans h2

/-! ## Step 1: Computable Generalized Bag Encoding and Erased Type Checker -/

section GeneralChecker

def allNoDup (xs : List Id) : Bool := decide xs.Nodup

mutual
def tySize : Ty → Nat
  | .TupleType ts => 1 + tySizeList ts
  | .SetType t | .BagType t => 1 + tySize t
  | .MapType k v => 1 + tySize k + tySize v
  | .FunctionType ts u => 1 + tySizeList ts + tySize u
  | .ADTType _ args => 1 + tySizeList args
  | .RefinementType _ t p => 1 + tySize t + exprSize p
  | .PiType ps u | .SigmaType ps u => 1 + paramSizeList ps + tySize u
  | _ => 1

def tySizeList : List Ty → Nat
  | [] => 1
  | t :: ts => 1 + tySize t + tySizeList ts

def paramSizeList : List Param → Nat
  | [] => 1
  | .Param _ t :: ps => 1 + tySize t + paramSizeList ps

def exprSize : Expr → Nat
  | .Assume p b | .PropAssume p b | .Let _ p b | .Implies p b | .Equals p b
  | .StringConcat p b | .Plus p b | .Minus p b | .Times p b | .Division p b
  | .Remainder p b | .Modulo p b | .LessThan p b | .GreaterThan p b
  | .LessEquals p b | .GreaterEquals p b | .BVAnd p b | .BVOr p b | .BVXor p b
  | .BVShiftLeft p b | .BVAShiftRight p b | .BVLShiftRight p b
  | .FPEquals p b | .FPMax p b | .FPMin p b | .FPLessThan p b
  | .FPGreaterThan p b | .FPLessEquals p b | .FPGreaterEquals p b
  | .SetAdd p b | .ElementOfSet p b | .SubsetOf p b | .SetIntersection p b
  | .SetUnion p b | .SetDifference p b | .BagAdd p b | .MultiplicityInBag p b
  | .BagIntersection p b | .BagUnion p b | .BagDifference p b
  | .MapApply p b | .PropImplies p b | .PropEquals p b
  | .ExtEquals p b | .ExtElementOfSet p b | .ExtSubsetOf p b =>
    1 + exprSize p + exprSize b
  | .Application f as => 1 + exprSize f + exprSizeList as
  | .Lambda ps b | .Forall ps b => 1 + paramSizeList ps + exprSize b
  | .IfExpr c t e | .PropIf c t e | .SubString c t e | .FPAdd c t e | .FPSub c t e
  | .FPMul c t e | .FPDiv c t e | .MapUpdated c t e | .MapMerge c t e =>
    1 + exprSize c + exprSize t + exprSize e
  | .FPFMA r a b c => 1 + exprSize r + exprSize a + exprSize b + exprSize c
  | .ADT _ tps as | .FunctionInvocation _ tps as => 1 + tySizeList tps + exprSizeList as
  | .UninterpretedCall _ tps as => 1 + tySizeList tps + exprSizeList as
  | .And as | .Or as | .Tuple as | .PropAnd as | .PropOr as => 1 + exprSizeList as
  | .FiniteSet as base => 1 + exprSizeList as + tySize base
  | .FiniteBag ps base => 1 + pairSizeList ps + tySize base
  | .FiniteMap ps d k v => 1 + pairSizeList ps + exprSize d + tySize k + tySize v
  | .IsConstructor e _ | .ADTSelector e _ | .Not e | .StringLength e
  | .UMinus e | .BVNot e | .BVNarrowingCast e _ | .BVWideningCast e _
  | .BVUnsignedToSigned e | .BVSignedToUnsigned e | .BVToInt e | .IntToBV _ _ e
  | .FPUMinus e | .FPAbs e | .FPRound _ e | .Sqrt _ e | .FPCast _ _ _ e
  | .FPFromBinary _ _ e | .FPToBV _ _ _ e | .FPToReal e
  | .FPIsZero e | .FPIsInfinite e | .FPIsNaN e | .FPIsNegative e
  | .FPIsPositive e | .FPIsNormal e | .FPIsSubnormal e
  | .TupleSelect e _ | .PropNot e => 1 + exprSize e
  | _ => 1

def exprSizeList : List Expr → Nat
  | [] => 1
  | e :: es => 1 + exprSize e + exprSizeList es

def pairSizeList : List ExprPair → Nat
  | [] => 1
  | .ExprPair a b :: ps => 1 + exprSize a + exprSize b + pairSizeList ps
end

def validCharsG (cs : List Int) : Bool :=
  cs.all fun c => decide (0 ≤ c ∧ c < 196608)

def isPureLiteral : Expr → Bool
  | .IntegerLiteral _ | .BooleanLiteral _ | .UnitLiteral
  | .RoundNearestTiesToEven | .RoundNearestTiesToAway
  | .RoundTowardPositive | .RoundTowardNegative | .RoundTowardZero => true
  | .CharLiteral c => decide (0 ≤ c ∧ c < 65536)
  | .FractionLiteral _ d => decide (d ≠ 0)
  | .BVLiteral _ w x => decide (0 < w ∧ 0 ≤ x ∧ x < pow2 w)
  | .FPLiteral e s x =>
    decide (1 ≤ e ∧ 2 ≤ s) &&
    let y := fp_canonical e s x
    decide (0 ≤ y ∧ y < pow2 (e + s) ∧ y = fp_canonical e s y)
  | .StringLiteral cs => validCharsG cs
  | _ => false

def isVarOrPureLit (vars : List (Id × Ty)) : Expr → Bool
  | .Variable x => (vars.lookup x).isSome
  | e => isPureLiteral e

mutual
def freeTpsTy : Ty → List Id
  | .TypeParameter a => [a]
  | .TupleType ts => freeTpsTys ts
  | .SetType t => freeTpsTy t
  | .BagType t => freeTpsTy t
  | .MapType k v => freeTpsTy k ++ freeTpsTy v
  | .FunctionType ts u => freeTpsTys ts ++ freeTpsTy u
  | .ADTType _ args => freeTpsTys args
  | .RefinementType _ t _ => freeTpsTy t
  | .PiType ps u => freeTpsParams ps ++ freeTpsTy u
  | .SigmaType ps u => freeTpsParams ps ++ freeTpsTy u
  | _ => []

def freeTpsTys : List Ty → List Id
  | [] => []
  | t :: ts => freeTpsTy t ++ freeTpsTys ts

def freeTpsParams : List Param → List Id
  | [] => []
  | .Param _ t :: ps => freeTpsTy t ++ freeTpsParams ps
end

def freeTpsBound (tparamsOpt : Option (List Id)) (allBound : List Id) (T : Ty) : Bool :=
  match tparamsOpt with
  | none => true
  | some tps => (freeTpsTy T).all fun a => a ∈ tps || !(a ∈ allBound)

mutual
def noFnSyntaxTy (foSorts : List Id) : Ty → Bool
  | .FunctionType _ _ | .PiType _ _ | .PropType | .SigmaType _ _ => false
  | .TupleType ts => noFnSyntaxTys foSorts ts
  | .SetType t => noFnSyntaxTy foSorts t
  | .BagType t => noFnSyntaxTy foSorts t
  | .MapType k v => noFnSyntaxTy foSorts k && noFnSyntaxTy foSorts v
  | .ADTType s args => (s ∈ foSorts) && noFnSyntaxTys foSorts args
  | .RefinementType _ t _ => noFnSyntaxTy foSorts t
  | _ => true

def noFnSyntaxTys (foSorts : List Id) : List Ty → Bool
  | [] => true
  | t :: ts => noFnSyntaxTy foSorts t && noFnSyntaxTys foSorts ts
end

def inferFoSorts (cs : List Constructor) (ss : List ADTSort) : List Id :=
  let init := ss.map fun | .Sort s _ _ _ => s
  let rec loop : Nat → List Id → List Id
    | 0, acc => acc
    | n + 1, acc =>
      let kept := acc.filter fun s =>
        cs.all fun
          | .Constructor _ csSort fs =>
            csSort != s || fs.all fun | .Param _ F => noFnSyntaxTy acc F
      if kept.length == acc.length then acc else loop n kept
  loop (init.length + 1) init

abbrev firstOrderTy := noFnSyntaxTy

def noFnSyntaxParams (foSorts : List Id) : List Param → Bool
  | [] => true
  | .Param _ t :: ps => noFnSyntaxTy foSorts t && noFnSyntaxParams foSorts ps

mutual
def firstOrderArgsExt (extSorts foSorts : List Id) : Ty → Bool
  | .FunctionType ts u => noFnSyntaxTys foSorts ts && firstOrderArgsExt extSorts foSorts u
  | .PiType ps u =>
    noFnSyntaxParams foSorts ps && firstOrderArgsExt extSorts foSorts u
  | .TupleType ts => firstOrderArgsExtList extSorts foSorts ts
  | .SetType t => firstOrderArgsExt extSorts foSorts t
  | .BagType t => firstOrderArgsExt extSorts foSorts t
  | .MapType k v => firstOrderArgsExt extSorts foSorts k && firstOrderArgsExt extSorts foSorts v
  | .ADTType s args => (s ∈ extSorts) && firstOrderArgsExtList extSorts foSorts args
  | .RefinementType _ t _ => firstOrderArgsExt extSorts foSorts t
  | .SigmaType ps u =>
    firstOrderArgsExtParams extSorts foSorts ps && firstOrderArgsExt extSorts foSorts u
  | _ => true

def firstOrderArgsExtList (extSorts foSorts : List Id) : List Ty → Bool
  | [] => true
  | t :: ts => firstOrderArgsExt extSorts foSorts t && firstOrderArgsExtList extSorts foSorts ts

def firstOrderArgsExtParams (extSorts foSorts : List Id) : List Param → Bool
  | [] => true
  | .Param _ t :: ps => firstOrderArgsExt extSorts foSorts t && firstOrderArgsExtParams extSorts foSorts ps
end

def inferExtSafeSorts (cs : List Constructor) (ss : List ADTSort) (foSorts : List Id) : List Id :=
  let init := ss.map fun | .Sort s _ _ _ => s
  let rec loop : Nat → List Id → List Id
    | 0, acc => acc
    | n + 1, acc =>
      let kept := acc.filter fun s =>
        match lookup_sort ss s with
        | .Ok (.Sort _ _ _ (some _)) => true
        | _ =>
          cs.all fun
            | .Constructor _ csSort fs =>
              csSort != s || fs.all fun | .Param _ F => firstOrderArgsExt acc foSorts F
      if kept.length == acc.length then acc else loop n kept
  loop (init.length + 1) init

/-! ### Expression traversal helpers (noPropAssume, noExtOps, noUnint, backwardSafe) -/

mutual
def exprNoPropAssume : Expr → Bool
  | .PropAssume _ _ => false
  | .Assume p b => exprNoPropAssume p && exprNoPropAssume b
  | .Let _ v b => exprNoPropAssume v && exprNoPropAssume b
  | .Application f as => exprNoPropAssume f && exprsNoPropAssume as
  | .Lambda _ b | .Forall _ b => exprNoPropAssume b
  | .IfExpr c t e | .PropIf c t e => exprNoPropAssume c && exprNoPropAssume t && exprNoPropAssume e
  | .ADT _ _ as | .FunctionInvocation _ _ as | .And as | .Or as
  | .Tuple as | .FiniteSet as _ | .PropAnd as | .PropOr as => exprsNoPropAssume as
  | .IsConstructor e _ | .ADTSelector e _ | .Not e | .StringLength e
  | .UMinus e | .BVNot e | .BVNarrowingCast e _ | .BVWideningCast e _
  | .BVUnsignedToSigned e | .BVSignedToUnsigned e | .BVToInt e | .IntToBV _ _ e
  | .FPUMinus e | .FPAbs e
  | .FPFromBinary _ _ e | .FPToReal e
  | .FPIsZero e | .FPIsInfinite e | .FPIsNaN e | .FPIsNegative e
  | .FPIsPositive e | .FPIsNormal e | .FPIsSubnormal e
  | .TupleSelect e _ | .PropNot e => exprNoPropAssume e
  | .FPRound rm e | .Sqrt rm e | .FPCast _ _ rm e | .FPToBV _ _ rm e =>
    exprNoPropAssume rm && exprNoPropAssume e
  | .Equals a b | .Implies a b | .StringConcat a b
  | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b | .Modulo a b
  | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b
  | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b | .BVAShiftRight a b | .BVLShiftRight a b
  | .FPEquals a b | .FPMax a b | .FPMin a b
  | .FPLessThan a b | .FPGreaterThan a b | .FPLessEquals a b | .FPGreaterEquals a b
  | .SetAdd a b | .ElementOfSet a b | .SubsetOf a b | .SetIntersection a b | .SetUnion a b | .SetDifference a b
  | .BagAdd a b | .MultiplicityInBag a b | .BagIntersection a b | .BagUnion a b | .BagDifference a b
  | .MapApply a b | .PropImplies a b | .PropEquals a b
  | .ExtEquals a b | .ExtElementOfSet a b | .ExtSubsetOf a b =>
    exprNoPropAssume a && exprNoPropAssume b
  | .SubString a b c | .FPAdd a b c | .FPSub a b c | .FPMul a b c | .FPDiv a b c
  | .MapUpdated a b c | .MapMerge a b c =>
    exprNoPropAssume a && exprNoPropAssume b && exprNoPropAssume c
  | .FPFMA a b c d =>
    exprNoPropAssume a && exprNoPropAssume b && exprNoPropAssume c && exprNoPropAssume d
  | .FiniteBag ps _ => pairsNoPropAssume ps
  | .FiniteMap ps d _ _ => pairsNoPropAssume ps && exprNoPropAssume d
  | _ => true

def exprsNoPropAssume : List Expr → Bool
  | [] => true
  | e :: es => exprNoPropAssume e && exprsNoPropAssume es

def pairsNoPropAssume : List ExprPair → Bool
  | [] => true
  | .ExprPair a b :: ps => exprNoPropAssume a && exprNoPropAssume b && pairsNoPropAssume ps
end

mutual
def exprNoExt : Expr → Bool
  | .ExtEquals _ _ | .ExtElementOfSet _ _ | .ExtSubsetOf _ _ => false
  | .Assume p b | .PropAssume p b | .Let _ p b => exprNoExt p && exprNoExt b
  | .Application f as => exprNoExt f && exprsNoExt as
  | .Lambda ps b | .Forall ps b => noExtParamsS ps && exprNoExt b
  | .IfExpr c t e | .PropIf c t e => exprNoExt c && exprNoExt t && exprNoExt e
  | .ADT _ tps as | .FunctionInvocation _ tps as => noExtTysS tps && exprsNoExt as
  | .And as | .Or as | .Tuple as | .PropAnd as | .PropOr as => exprsNoExt as
  | .FiniteSet as base => exprsNoExt as && noExtTyS base
  | .IsConstructor e _ | .ADTSelector e _ | .Not e | .StringLength e
  | .UMinus e | .BVNot e | .BVNarrowingCast e _ | .BVWideningCast e _
  | .BVUnsignedToSigned e | .BVSignedToUnsigned e | .BVToInt e | .IntToBV _ _ e
  | .FPUMinus e | .FPAbs e
  | .FPFromBinary _ _ e | .FPToReal e
  | .FPIsZero e | .FPIsInfinite e | .FPIsNaN e | .FPIsNegative e
  | .FPIsPositive e | .FPIsNormal e | .FPIsSubnormal e
  | .TupleSelect e _ | .PropNot e => exprNoExt e
  | .FPRound rm e | .Sqrt rm e | .FPCast _ _ rm e | .FPToBV _ _ rm e =>
    exprNoExt rm && exprNoExt e
  | .Equals a b | .Implies a b | .StringConcat a b
  | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b | .Modulo a b
  | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b
  | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b | .BVAShiftRight a b | .BVLShiftRight a b
  | .FPEquals a b | .FPMax a b | .FPMin a b
  | .FPLessThan a b | .FPGreaterThan a b | .FPLessEquals a b | .FPGreaterEquals a b
  | .SetAdd a b | .ElementOfSet a b | .SubsetOf a b | .SetIntersection a b | .SetUnion a b | .SetDifference a b
  | .BagAdd a b | .MultiplicityInBag a b | .BagIntersection a b | .BagUnion a b | .BagDifference a b
  | .MapApply a b | .PropImplies a b | .PropEquals a b => exprNoExt a && exprNoExt b
  | .SubString a b c | .FPAdd a b c | .FPSub a b c | .FPMul a b c | .FPDiv a b c
  | .MapUpdated a b c | .MapMerge a b c =>
    exprNoExt a && exprNoExt b && exprNoExt c
  | .FPFMA a b c d => exprNoExt a && exprNoExt b && exprNoExt c && exprNoExt d
  | .FiniteBag ps base => pairsNoExt ps && noExtTyS base
  | .FiniteMap ps d k v => pairsNoExt ps && exprNoExt d && noExtTyS k && noExtTyS v
  | _ => true
termination_by e => sizeOf e

def exprsNoExt : List Expr → Bool
  | [] => true
  | e :: es => exprNoExt e && exprsNoExt es
termination_by es => sizeOf es

def pairsNoExt : List ExprPair → Bool
  | [] => true
  | .ExprPair a b :: ps => exprNoExt a && exprNoExt b && pairsNoExt ps
termination_by ps => sizeOf ps

def noExtTyS : Ty → Bool
  | .TupleType ts => noExtTysS ts
  | .SetType t | .BagType t => noExtTyS t
  | .MapType k v => noExtTyS k && noExtTyS v
  | .FunctionType ts u => noExtTysS ts && noExtTyS u
  | .ADTType _ args => noExtTysS args
  | .RefinementType _ t p => noExtTyS t && exprNoExt p
  | .PiType ps u | .SigmaType ps u => noExtParamsS ps && noExtTyS u
  | _ => true
termination_by t => sizeOf t

def noExtTysS : List Ty → Bool
  | [] => true
  | t :: ts => noExtTyS t && noExtTysS ts
termination_by ts => sizeOf ts

def noExtParamsS : List Param → Bool
  | [] => true
  | .Param _ t :: ps => noExtTyS t && noExtParamsS ps
termination_by ps => sizeOf ps
end

def noExtTy : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, .TupleType ts => ts.all (noExtTy n)
  | n + 1, .SetType t | n + 1, .BagType t => noExtTy n t
  | n + 1, .MapType k v => noExtTy n k && noExtTy n v
  | n + 1, .FunctionType ts u => ts.all (noExtTy n) && noExtTy n u
  | n + 1, .ADTType _ args => args.all (noExtTy n)
  | n + 1, .RefinementType _ t p => noExtTy n t && exprNoExt p
  | n + 1, .PiType ps u | n + 1, .SigmaType ps u =>
    ps.all (fun | .Param _ t => noExtTy n t) && noExtTy n u
  | _ + 1, _ => true

def noExtProgram (R : InputRead) : Bool :=
  R.query.all exprNoExt &&
  R.funs.all (fun fDef => match fDef with | .FunDef _ _ _ b => exprNoExt b) &&
  R.ctors.all (fun cDef => match cDef with | .Constructor _ _ fs => fs.all fun p => match p with | .Param _ t => noExtTy (tySize t + 1) t) &&
  R.vars.all (fun | (_, t) => noExtTy (tySize t + 1) t)

def finiteBagBackwardSafe (vars : List (Id × Ty)) : List ExprPair → Bool
  | [] => true
  | [.ExprPair k (.IntegerLiteral i)] => decide (0 < i) || isVarOrPureLit vars k
  | ps => ps.all fun | .ExprPair k c => isVarOrPureLit vars k && isVarOrPureLit vars c

mutual
def exprBackwardSafe (safeFuns : List Id) (vars : List (Id × Ty)) : Expr → Bool
  | .FiniteBag ps _ =>
    finiteBagBackwardSafe vars ps && pairsBackwardSafe safeFuns vars ps
  | .FunctionInvocation f _ as =>
    (f ∈ safeFuns) && exprsBackwardSafe safeFuns vars as
  | .Assume p b =>
    exprBackwardSafe safeFuns vars p && exprBackwardSafe safeFuns vars b
  | .PropAssume _ _ => false
  | .Let x v b =>
    exprBackwardSafe safeFuns vars v && exprBackwardSafe safeFuns ((x, .IntegerType) :: vars) b
  | .Application f as =>
    exprBackwardSafe safeFuns vars f && exprsBackwardSafe safeFuns vars as
  | .Lambda ps b | .Forall ps b =>
    exprBackwardSafe safeFuns (ps.map (fun | .Param x t => (x, t)) ++ vars) b
  | .IfExpr c t e | .PropIf c t e =>
    exprBackwardSafe safeFuns vars c && exprBackwardSafe safeFuns vars t && exprBackwardSafe safeFuns vars e
  | .ADT _ _ as | .And as | .Or as | .Tuple as | .FiniteSet as _ | .PropAnd as | .PropOr as =>
    exprsBackwardSafe safeFuns vars as
  | .IsConstructor e _ | .ADTSelector e _ | .Not e | .StringLength e
  | .UMinus e | .BVNot e | .BVNarrowingCast e _ | .BVWideningCast e _
  | .BVUnsignedToSigned e | .BVSignedToUnsigned e | .BVToInt e | .IntToBV _ _ e
  | .FPUMinus e | .FPAbs e
  | .FPFromBinary _ _ e | .FPToReal e
  | .FPIsZero e | .FPIsInfinite e | .FPIsNaN e | .FPIsNegative e
  | .FPIsPositive e | .FPIsNormal e | .FPIsSubnormal e
  | .TupleSelect e _ | .PropNot e => exprBackwardSafe safeFuns vars e
  | .FPRound rm e | .Sqrt rm e | .FPCast _ _ rm e | .FPToBV _ _ rm e =>
    exprBackwardSafe safeFuns vars rm && exprBackwardSafe safeFuns vars e
  | .Equals a b | .Implies a b | .StringConcat a b
  | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b | .Modulo a b
  | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b
  | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b | .BVAShiftRight a b | .BVLShiftRight a b
  | .FPEquals a b | .FPMax a b | .FPMin a b
  | .FPLessThan a b | .FPGreaterThan a b | .FPLessEquals a b | .FPGreaterEquals a b
  | .SetAdd a b | .ElementOfSet a b | .SubsetOf a b | .SetIntersection a b | .SetUnion a b | .SetDifference a b
  | .BagAdd a b | .MultiplicityInBag a b | .BagIntersection a b | .BagUnion a b | .BagDifference a b
  | .MapApply a b | .PropImplies a b | .PropEquals a b
  | .ExtEquals a b | .ExtElementOfSet a b | .ExtSubsetOf a b =>
    exprBackwardSafe safeFuns vars a && exprBackwardSafe safeFuns vars b
  | .SubString a b c | .FPAdd a b c | .FPSub a b c | .FPMul a b c | .FPDiv a b c
  | .MapUpdated a b c | .MapMerge a b c =>
    exprBackwardSafe safeFuns vars a && exprBackwardSafe safeFuns vars b && exprBackwardSafe safeFuns vars c
  | .FPFMA a b c d =>
    exprBackwardSafe safeFuns vars a && exprBackwardSafe safeFuns vars b &&
    exprBackwardSafe safeFuns vars c && exprBackwardSafe safeFuns vars d
  | .FiniteMap ps d _ _ => pairsBackwardSafe safeFuns vars ps && exprBackwardSafe safeFuns vars d
  | _ => true

def exprsBackwardSafe (safeFuns : List Id) (vars : List (Id × Ty)) : List Expr → Bool
  | [] => true
  | e :: es => exprBackwardSafe safeFuns vars e && exprsBackwardSafe safeFuns vars es

def pairsBackwardSafe (safeFuns : List Id) (vars : List (Id × Ty)) : List ExprPair → Bool
  | [] => true
  | .ExprPair a b :: ps =>
    exprBackwardSafe safeFuns vars a && exprBackwardSafe safeFuns vars b &&
    pairsBackwardSafe safeFuns vars ps
end

mutual
def tyBackwardSafe (safeFuns : List Id) : Nat → List (Id × Ty) → Ty → Bool
  | 0, _, _ => false
  | n + 1, vars, .TupleType ts => tyBackwardSafeList safeFuns n vars ts
  | n + 1, vars, .SetType t => tyBackwardSafe safeFuns n vars t
  | n + 1, _, .BagType t => tyBackwardSafe safeFuns n [] t
  | n + 1, vars, .MapType k v => tyBackwardSafe safeFuns n vars k && tyBackwardSafe safeFuns n vars v
  | n + 1, vars, .FunctionType ts u =>
    tyBackwardSafeList safeFuns n vars ts && tyBackwardSafe safeFuns n vars u
  | n + 1, _, .ADTType _ args => tyBackwardSafeList safeFuns n [] args
  | n + 1, vars, .RefinementType x b p =>
    tyBackwardSafe safeFuns n vars b &&
    exprBackwardSafe safeFuns ((x, b) :: vars) p
  | n + 1, vars, .PiType ps u | n + 1, vars, .SigmaType ps u =>
    match tyBackwardSafeParams safeFuns n vars ps with
    | some vs => tyBackwardSafe safeFuns n vs u
    | none => false
  | _ + 1, _, _ => true

def tyBackwardSafeList (safeFuns : List Id) (n : Nat) (vars : List (Id × Ty)) : List Ty → Bool
  | [] => true
  | t :: ts => tyBackwardSafe safeFuns n vars t && tyBackwardSafeList safeFuns n vars ts

def tyBackwardSafeParams (safeFuns : List Id) (n : Nat) :
    List (Id × Ty) → List Param → Option (List (Id × Ty))
  | vs, [] => some vs
  | vs, .Param x t :: rest =>
    if tyBackwardSafe safeFuns n vs t then tyBackwardSafeParams safeFuns n ((x, t) :: vs) rest
    else none
end

def collectExtArgDomTpsTy (extDomFlags : List (Id × List Bool)) : Nat → Ty → List Id
  | 0, _ => []
  | n + 1, .FunctionType ts u => ts.flatMap freeTpsTy ++ collectExtArgDomTpsTy extDomFlags n u
  | n + 1, .PiType ps u =>
    ps.flatMap (fun p => match p with | .Param _ t => freeTpsTy t) ++
      collectExtArgDomTpsTy extDomFlags n u
  | n + 1, .TupleType ts => ts.flatMap (collectExtArgDomTpsTy extDomFlags n)
  | n + 1, .SetType t | n + 1, .BagType t => collectExtArgDomTpsTy extDomFlags n t
  | n + 1, .MapType k v =>
    collectExtArgDomTpsTy extDomFlags n k ++ collectExtArgDomTpsTy extDomFlags n v
  | n + 1, .ADTType s args =>
    let direct := match extDomFlags.lookup s with
      | some fl => (fl.zip args).flatMap fun (b, t) => if b then freeTpsTy t else []
      | none => []
    direct ++ args.flatMap (collectExtArgDomTpsTy extDomFlags n)
  | n + 1, .RefinementType _ t _ => collectExtArgDomTpsTy extDomFlags n t
  | n + 1, .SigmaType ps u =>
    ps.flatMap (fun p => match p with | .Param _ t => collectExtArgDomTpsTy extDomFlags n t) ++
      collectExtArgDomTpsTy extDomFlags n u
  | _ + 1, _ => []

def inferExtDomFlags (cs : List Constructor) (ss : List ADTSort) : List (Id × List Bool) :=
  let noEqSorts := ss.filterMap fun sDef => match sDef with
    | .Sort s tps _ none => some (s, tps)
    | .Sort _ _ _ (some _) => none
  let init := noEqSorts.map fun (s, tps) => (s, tps.map fun _ => false)
  let totalTps := noEqSorts.foldl (fun n (_, tps) => n + tps.length) 0 + 4
  let step (flMap : List (Id × List Bool)) : List (Id × List Bool) :=
    noEqSorts.map fun (s, tps) =>
      let marked := cs.flatMap fun cDef => match cDef with
        | .Constructor _ csSort fs =>
          if csSort == s then
            fs.flatMap fun p => match p with | .Param _ F => collectExtArgDomTpsTy flMap (tySize F + 5) F
          else []
      let old := (flMap.lookup s).getD (tps.map fun _ => false)
      (s, (tps.zip old).map fun (a, prev) => prev || decide (a ∈ marked))
  (List.range totalTps).foldl (fun m _ => step m) init

mutual
def extArgsSafe (extDomFlags : List (Id × List Bool)) (foSorts safeFuns : List Id) :
    Nat → List (Id × Ty) → Ty → Bool
  | 0, _, _ => false
  | n + 1, vars, .FunctionType ts u =>
    tyBackwardSafeList safeFuns (n + 20) vars ts && extArgsSafe extDomFlags foSorts safeFuns n vars u
  | n + 1, vars, .PiType ps u =>
    match tyBackwardSafeParams safeFuns (n + 20) vars ps with
    | some vs => extArgsSafe extDomFlags foSorts safeFuns n vs u
    | none => false
  | n + 1, vars, .TupleType ts => extArgsSafeList extDomFlags foSorts safeFuns n vars ts
  | n + 1, vars, .SetType t => extArgsSafe extDomFlags foSorts safeFuns n vars t
  | n + 1, _, .BagType t => extArgsSafe extDomFlags foSorts safeFuns n [] t
  | n + 1, vars, .MapType k v =>
    extArgsSafe extDomFlags foSorts safeFuns n vars k && extArgsSafe extDomFlags foSorts safeFuns n vars v
  | n + 1, _, .ADTType s args =>
    match extDomFlags.lookup s with
    | some fl =>
      fl.length == args.length &&
      (fl.zip args).all (fun (b, arg) =>
        !b || (firstOrderTy foSorts arg && tyBackwardSafe safeFuns (n + tySize arg + 20) [] arg)) &&
      extArgsSafeList extDomFlags foSorts safeFuns n [] args
    | none => true
  | n + 1, vars, .RefinementType _ t _ => extArgsSafe extDomFlags foSorts safeFuns n vars t
  | n + 1, vars, .SigmaType ps u =>
    match extArgsSafeParams extDomFlags foSorts safeFuns n vars ps with
    | some vs => extArgsSafe extDomFlags foSorts safeFuns n vs u
    | none => false
  | _ + 1, _, _ => true

def extArgsSafeList (extDomFlags : List (Id × List Bool)) (foSorts safeFuns : List Id) (n : Nat)
    (vars : List (Id × Ty)) : List Ty → Bool
  | [] => true
  | t :: ts =>
    extArgsSafe extDomFlags foSorts safeFuns n vars t &&
    extArgsSafeList extDomFlags foSorts safeFuns n vars ts

def extArgsSafeParams (extDomFlags : List (Id × List Bool)) (foSorts safeFuns : List Id) (n : Nat) :
    List (Id × Ty) → List Param → Option (List (Id × Ty))
  | vs, [] => some vs
  | vs, .Param x t :: rest =>
    if extArgsSafe extDomFlags foSorts safeFuns n vs t then
      extArgsSafeParams extDomFlags foSorts safeFuns n ((x, erase t) :: vs) rest
    else none
end

def checkParamsBackwardSafe (safeFuns : List Id) (n : Nat) :
    List (Id × Ty) → List Param → Bool
  | _, [] => true
  | env, .Param x t :: ps =>
    tyBackwardSafe safeFuns (n + tySize t + 20) env t &&
    checkParamsBackwardSafe safeFuns n ((x, erase t) :: env) ps


def inferBackwardSafeFuns (funs : List FunDef) : List Id :=
  let init := funs.map fun | .FunDef f _ _ _ => f
  let rec loop : Nat → List Id → List Id
    | 0, acc => acc
    | n + 1, acc =>
      let kept := acc.filter fun f =>
        match lookup_fun funs f with
        | .Ok (.FunDef _ _ ps b) =>
          exprBackwardSafe acc (ps.map fun x => (x, .IntegerType)) b
        | _ => false
      if kept.length == acc.length then acc else loop n kept
  loop (init.length + 1) init

/-! ### Pass 1: Erased Type Unification (`UTy`) -/

inductive UTy : Type where
  | uvar (id : Nat) : UTy
  | uInt | uBool | uUnit | uChar | uReal | uString | uRM | uProp
  | uBV (signed : Bool) (width : Int) : UTy
  | uFP (exp sig : Int) : UTy
  | uTParam (a : Id) : UTy
  | uTuple (ts : List UTy) : UTy
  | uSet (t : UTy) : UTy
  | uBag (t : UTy) : UTy
  | uMap (k v : UTy) : UTy
  | uFun (ts : List UTy) (u : UTy) : UTy
  | uADT (s : Id) (args : List UTy) : UTy
  deriving Repr, BEq

mutual
def uTyOfTy : Ty → UTy
  | .IntegerType => .uInt
  | .BooleanType => .uBool
  | .UnitType => .uUnit
  | .CharType => .uChar
  | .RealType => .uReal
  | .StringType => .uString
  | .BVType s w => .uBV s w
  | .FPType e s => .uFP e s
  | .RoundingModeType => .uRM
  | .TypeParameter a => .uTParam a
  | .TupleType ts => .uTuple (uTysOfTys ts)
  | .SetType t => .uSet (uTyOfTy t)
  | .BagType t => .uBag (uTyOfTy t)
  | .MapType k v => .uMap (uTyOfTy k) (uTyOfTy v)
  | .FunctionType ts u => .uFun (uTysOfTys ts) (uTyOfTy u)
  | .ADTType s args => .uADT s (uTysOfTys args)
  | .RefinementType _ t _ => uTyOfTy t
  | .PropType => .uProp
  | .PiType ps u => .uFun (uTysOfParams ps) (uTyOfTy u)
  | .SigmaType ps u => .uTuple (uTysOfParams ps ++ [uTyOfTy u])

def uTysOfTys : List Ty → List UTy
  | [] => []
  | t :: ts => uTyOfTy t :: uTysOfTys ts

def uTysOfParams : List Param → List UTy
  | [] => []
  | .Param _ t :: ps => uTyOfTy t :: uTysOfParams ps
end

mutual
def substTParamUTy (σ : List (Id × UTy)) : UTy → UTy
  | .uTParam a => (σ.lookup a).getD (.uTParam a)
  | .uTuple ts => .uTuple (substTParamUTys σ ts)
  | .uSet t => .uSet (substTParamUTy σ t)
  | .uBag t => .uBag (substTParamUTy σ t)
  | .uMap k v => .uMap (substTParamUTy σ k) (substTParamUTy σ v)
  | .uFun ts u => .uFun (substTParamUTys σ ts) (substTParamUTy σ u)
  | .uADT s args => .uADT s (substTParamUTys σ args)
  | u => u

def substTParamUTys (σ : List (Id × UTy)) : List UTy → List UTy
  | [] => []
  | t :: ts => substTParamUTy σ t :: substTParamUTys σ ts
end

structure UState where
  next : Nat := 0
  sub : List (Nat × UTy) := []
  ok : Bool := true

def UState.fresh (st : UState) : UTy × UState :=
  (.uvar st.next, { st with next := st.next + 1 })

def UState.freshList (st : UState) : Nat → List UTy × UState
  | 0 => ([], st)
  | n + 1 =>
    let (v, st1) := st.fresh
    let (vs, st2) := st1.freshList n
    (v :: vs, st2)

def resolveU (sub : List (Nat × UTy)) : Nat → UTy → UTy
  | 0, u => u
  | n + 1, .uvar k =>
    match sub.lookup k with
    | some u' => if u' == .uvar k then .uvar k else resolveU sub n u'
    | none => .uvar k
  | _ + 1, u => u

def occursU (sub : List (Nat × UTy)) (k : Nat) : Nat → UTy → Bool
  | 0, _ => false
  | n + 1, u =>
    match resolveU sub 50 u with
    | .uvar j => j == k
    | .uTuple ts | .uADT _ ts => ts.any (occursU sub k n)
    | .uSet t | .uBag t => occursU sub k n t
    | .uMap a b => occursU sub k n a || occursU sub k n b
    | .uFun ts r => ts.any (occursU sub k n) || occursU sub k n r
    | _ => false

mutual
def applyU (sub : List (Nat × UTy)) : Nat → UTy → UTy
  | 0, u => u
  | n + 1, u =>
    match resolveU sub 50 u with
    | .uTuple ts => .uTuple (applyUs sub n ts)
    | .uSet t => .uSet (applyU sub n t)
    | .uBag t => .uBag (applyU sub n t)
    | .uMap a b => .uMap (applyU sub n a) (applyU sub n b)
    | .uFun ts r => .uFun (applyUs sub n ts) (applyU sub n r)
    | .uADT s args => .uADT s (applyUs sub n args)
    | u' => u'

def applyUs (sub : List (Nat × UTy)) (n : Nat) : List UTy → List UTy
  | [] => []
  | t :: ts => applyU sub n t :: applyUs sub n ts
end

def uTyToTy : Nat → UTy → Ty
  | 0, _ => .IntegerType
  | _ + 1, .uvar _ => .IntegerType
  | _ + 1, .uInt => .IntegerType
  | _ + 1, .uBool => .BooleanType
  | _ + 1, .uUnit => .UnitType
  | _ + 1, .uChar => .CharType
  | _ + 1, .uReal => .RealType
  | _ + 1, .uString => .StringType
  | _ + 1, .uRM => .RoundingModeType
  | _ + 1, .uProp => .PropType
  | _ + 1, .uBV s w => .BVType s w
  | _ + 1, .uFP e s => .FPType e s
  | _ + 1, .uTParam a => .TypeParameter a
  | n + 1, .uTuple ts => .TupleType (ts.map (uTyToTy n))
  | n + 1, .uSet t => .SetType (uTyToTy n t)
  | n + 1, .uBag t => .BagType (uTyToTy n t)
  | n + 1, .uMap k v => .MapType (uTyToTy n k) (uTyToTy n v)
  | n + 1, .uFun ts u => .FunctionType (ts.map (uTyToTy n)) (uTyToTy n u)
  | n + 1, .uADT s args => .ADTType s (args.map (uTyToTy n))

mutual
def unifyU (fuel : Nat) (st : UState) (a b : UTy) : UState :=
  if !st.ok then st else
  match fuel with
  | 0 => { st with ok := false }
  | n + 1 =>
    let a' := resolveU st.sub 50 a
    let b' := resolveU st.sub 50 b
    if a' == b' then st
    else match a', b' with
    | .uvar k, u =>
      if occursU st.sub k 50 u then { st with ok := false }
      else { st with sub := (k, u) :: st.sub }
    | u, .uvar k =>
      if occursU st.sub k 50 u then { st with ok := false }
      else { st with sub := (k, u) :: st.sub }
    | .uTuple ts1, .uTuple ts2 => unifyUList n st ts1 ts2
    | .uSet t1, .uSet t2 => unifyU n st t1 t2
    | .uBag t1, .uBag t2 => unifyU n st t1 t2
    | .uMap k1 v1, .uMap k2 v2 => unifyU n (unifyU n st k1 k2) v1 v2
    | .uFun ts1 u1, .uFun ts2 u2 => unifyU n (unifyUList n st ts1 ts2) u1 u2
    | .uADT s1 as1, .uADT s2 as2 =>
      if s1 == s2 then unifyUList n st as1 as2 else { st with ok := false }
    | _, _ => { st with ok := false }

def unifyUList (fuel : Nat) (st : UState) : List UTy → List UTy → UState
  | [], [] => st
  | a :: as, b :: bs => unifyUList fuel (unifyU fuel st a b) as bs
  | _, _ => { st with ok := false }
end

abbrev UFunMap := List (Id × List Id × List UTy × UTy)

structure DeferC where
  tSel : List (UTy × Int × UTy) := []
  aSel : List (UTy × Id × UTy) := []
  deriving Inhabited

def ctorsWithSel (cs : List Constructor) (sel : Id) : List (Id × Param) :=
  cs.filterMap fun
    | .Constructor _ s fs =>
      match fs.find? (fun | .Param f _ => f == sel) with
      | some p => some (s, p)
      | none => none

def inferExprListU
    (inferOne : UState → DeferC → List (Id × UTy) → Expr → UTy × UState × DeferC) :
    UState → DeferC → List (Id × UTy) → List Expr → List UTy × UState × DeferC
  | st, df, _, [] => ([], st, df)
  | st, df, env, e :: es =>
    let (t, st1, df1) := inferOne st df env e
    let (ts, st2, df2) := inferExprListU inferOne st1 df1 env es
    (t :: ts, st2, df2)

def inferBagPairsU
    (inferOne : UState → DeferC → List (Id × UTy) → Expr → UTy × UState × DeferC)
    (st : UState) (df : DeferC) (env : List (Id × UTy)) (bu : UTy) :
    List ExprPair → UState × DeferC
  | [] => (st, df)
  | .ExprPair k c :: ps =>
    let (tk, st1, df1) := inferOne st df env k
    let (tc, st2, df2) := inferOne st1 df1 env c
    let st3 := unifyU 80 (unifyU 80 st2 tk bu) tc .uInt
    inferBagPairsU inferOne st3 df2 env bu ps

def inferMapPairsU
    (inferOne : UState → DeferC → List (Id × UTy) → Expr → UTy × UState × DeferC)
    (st : UState) (df : DeferC) (env : List (Id × UTy)) (ku vu : UTy) :
    List ExprPair → UState × DeferC
  | [] => (st, df)
  | .ExprPair k v :: ps =>
    let (tk, st1, df1) := inferOne st df env k
    let (tv, st2, df2) := inferOne st1 df1 env v
    let st3 := unifyU 80 (unifyU 80 st2 tk ku) tv vu
    inferMapPairsU inferOne st3 df2 env ku vu ps

def inferExprCoreU (ctors : List Constructor) (sorts : List ADTSort) (fmap : UFunMap)
    (inferOne : UState → DeferC → List (Id × UTy) → Expr → UTy × UState × DeferC)
    (st : UState) (df : DeferC) (env : List (Id × UTy)) (e : Expr) :
    Option (UTy × UState × DeferC) :=
  match e with
  | .Error =>
    let (u, st1) := st.fresh
    some (u, st1, df)
  | .UninterpretedCall _ _ _ => some (.uInt, { st with ok := false }, df)
  | .Variable x =>
    match env.lookup x with
    | some t => some (t, st, df)
    | none => some (.uInt, { st with ok := false }, df)
  | .IntegerLiteral _ => some (.uInt, st, df)
  | .BooleanLiteral _ => some (.uBool, st, df)
  | .UnitLiteral => some (.uUnit, st, df)
  | .CharLiteral _ => some (.uChar, st, df)
  | .FractionLiteral _ _ => some (.uReal, st, df)
  | .BVLiteral s w _ => some (.uBV s w, st, df)
  | .FPLiteral e s _ => some (.uFP e s, st, df)
  | .StringLiteral _ => some (.uString, st, df)
  | .RoundNearestTiesToEven | .RoundNearestTiesToAway
  | .RoundTowardPositive | .RoundTowardNegative | .RoundTowardZero => some (.uRM, st, df)
  | .Let x v b =>
    let (tv, st1, df1) := inferOne st df env v
    some (inferOne st1 df1 ((x, tv) :: env) b)
  | .Assume p b =>
    let (tp, st1, df1) := inferOne st df env p
    let st2 := unifyU 80 st1 tp .uBool
    some (inferOne st2 df1 env b)
  | .PropAssume p b =>
    let (_, st1, df1) := inferOne st df env p
    some (inferOne st1 df1 env b)
  | .IfExpr c t f =>
    let (tc, st1, df1) := inferOne st df env c
    let st2 := unifyU 80 st1 tc .uBool
    let (tt, st3, df2) := inferOne st2 df1 env t
    let (tf, st4, df3) := inferOne st3 df2 env f
    some (tt, unifyU 80 st4 tt tf, df3)
  | .Lambda ps b =>
    let pEnv := ps.map fun | .Param x t => (x, uTyOfTy t)
    let (tb, st1, df1) := inferOne st df (pEnv ++ env) b
    some (.uFun (ps.map fun | .Param _ t => uTyOfTy t) tb, st1, df1)
  | .Application fn args =>
    let (tf, st1, df1) := inferOne st df env fn
    let (argTys, st2, df2) := inferExprListU inferOne st1 df1 env args
    let (ret, st3) := st2.fresh
    some (ret, unifyU 80 st3 tf (.uFun argTys ret), df2)
  | .Forall ps b =>
    let pEnv := ps.map fun | .Param x t => (x, uTyOfTy t)
    let (_, st1, df1) := inferOne st df (pEnv ++ env) b
    some (.uProp, st1, df1)
  | .FunctionInvocation f tps args =>
    let (argTys, st1, df1) := inferExprListU inferOne st df env args
    match fmap.lookup f with
    | some (ftps, fps, fret) =>
      if ftps.length == tps.length && fps.length == args.length then
        let tpsU := tps.map uTyOfTy
        let σ := ftps.zip tpsU
        let st2 := (fps.zip argTys).foldl (fun s (fp, ap) =>
          let fp' := resolveU s.sub 50 (substTParamUTy σ fp)
          let ap' := resolveU s.sub 50 ap
          match fp', ap' with
          | .uvar _, _ =>
            match (ftps.zip tpsU).find? (fun p => applyU s.sub 50 p.2 == ap') with
            | some (tpName, _) => unifyU 80 s fp (.uTParam tpName)
            | none => unifyU 80 s fp' ap'
          | _, _ => unifyU 80 s fp' ap') st1
        some (substTParamUTy σ fret, st2, df1)
      else some (.uInt, { st1 with ok := false }, df1)
    | none => some (.uInt, { st1 with ok := false }, df1)
  | .ADT c tps args =>
    let (argTys, st1, df1) := inferExprListU inferOne st df env args
    match lookup_ctor ctors c with
    | .Ok (.Constructor _ s fs) =>
      match lookup_sort sorts s with
      | .Ok (.Sort _ stps _ _) =>
        if stps.length == tps.length && fs.length == args.length then
          let tpsU := tps.map uTyOfTy
          let σ := stps.zip tpsU
          let fTys := fs.map fun | .Param _ F => substTParamUTy σ (uTyOfTy F)
          some (.uADT s tpsU, unifyUList 80 st1 fTys argTys, df1)
        else some (.uInt, { st1 with ok := false }, df1)
      | _ => some (.uInt, { st1 with ok := false }, df1)
    | _ => some (.uInt, { st1 with ok := false }, df1)
  | .IsConstructor adt c =>
    let (ta, st1, df1) := inferOne st df env adt
    match lookup_ctor ctors c with
    | .Ok (.Constructor _ s _) =>
      match lookup_sort sorts s with
      | .Ok (.Sort _ stps _ _) =>
        let (fvs, st2) := st1.freshList stps.length
        some (.uBool, unifyU 80 st2 ta (.uADT s fvs), df1)
      | _ => some (.uBool, { st1 with ok := false }, df1)
    | _ => some (.uBool, { st1 with ok := false }, df1)
  | .ADTSelector adt sel =>
    let (ta, st1, df1) := inferOne st df env adt
    let (res, st2) := st1.fresh
    match applyU st2.sub 50 ta with
    | .uADT s args =>
      match lookup_sort sorts s with
      | .Ok (.Sort _ stps _ _) =>
        let found : Option Param := ctors.findSome? (fun (cDef : Constructor) => match cDef with
          | .Constructor _ csSort fs =>
            if csSort == s then fs.find? (fun (p : Param) => match p with | .Param fn _ => fn == sel) else none)
        match found with
        | some (.Param _ F) =>
          let σ := stps.zip args
          some (substTParamUTy σ (uTyOfTy F), unifyU 80 st2 res (substTParamUTy σ (uTyOfTy F)), df1)
        | none => some (.uInt, { st2 with ok := false }, df1)
      | _ => some (.uInt, { st2 with ok := false }, df1)
    | _ =>
      let matchesSel := ctorsWithSel ctors sel
      match matchesSel with
      | (s0, .Param _ F0) :: _ =>
        if matchesSel.all (fun p => p.1 == s0) then
          match lookup_sort sorts s0 with
          | .Ok (.Sort _ stps _ _) =>
            let (fvs, st3) := st2.freshList stps.length
            let st4 := unifyU 80 st3 ta (.uADT s0 fvs)
            let ft := substTParamUTy (stps.zip fvs) (uTyOfTy F0)
            some (ft, unifyU 80 st4 res ft, { df1 with aSel := (ta, sel, res) :: df1.aSel })
          | _ => some (res, st2, { df1 with aSel := (ta, sel, res) :: df1.aSel })
        else some (res, st2, { df1 with aSel := (ta, sel, res) :: df1.aSel })
      | [] => some (.uInt, { st2 with ok := false }, df1)
  | _ => none

def inferExprOpsU
    (inferOne : UState → DeferC → List (Id × UTy) → Expr → UTy × UState × DeferC)
    (st : UState) (df : DeferC) (env : List (Id × UTy)) (e : Expr) :
    UTy × UState × DeferC :=
  match e with
  | .Equals a b =>
    let (ta, st1, df1) := inferOne st df env a
    let (tb, st2, df2) := inferOne st1 df1 env b
    (.uBool, unifyU 80 st2 ta tb, df2)
  | .And es | .Or es =>
    let (ts, st1, df1) := inferExprListU inferOne st df env es
    let st2 := ts.foldl (fun s t => unifyU 80 s t .uBool) st1
    (.uBool, st2, df1)
  | .Implies a b =>
    let (ta, st1, df1) := inferOne st df env a
    let (tb, st2, df2) := inferOne st1 df1 env b
    (.uBool, unifyU 80 (unifyU 80 st2 ta .uBool) tb .uBool, df2)
  | .Not a =>
    let (ta, st1, df1) := inferOne st df env a
    (.uBool, unifyU 80 st1 ta .uBool, df1)
  | .StringConcat a b =>
    let (ta, st1, df1) := inferOne st df env a
    let (tb, st2, df2) := inferOne st1 df1 env b
    (.uString, unifyU 80 (unifyU 80 st2 ta .uString) tb .uString, df2)
  | .SubString a b c =>
    let (ta, st1, df1) := inferOne st df env a
    let (tb, st2, df2) := inferOne st1 df1 env b
    let (tc, st3, df3) := inferOne st2 df2 env c
    (.uString, unifyU 80 (unifyU 80 (unifyU 80 st3 ta .uString) tb .uInt) tc .uInt, df3)
  | .StringLength a =>
    let (ta, st1, df1) := inferOne st df env a
    (.uInt, unifyU 80 st1 ta .uString, df1)
  | .Plus a b | .Minus a b | .Times a b | .Division a b | .Remainder a b | .Modulo a b =>
    let (ta, st1, df1) := inferOne st df env a
    let (tb, st2, df2) := inferOne st1 df1 env b
    (ta, unifyU 80 st2 ta tb, df2)
  | .UMinus a => inferOne st df env a
  | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b =>
    let (ta, st1, df1) := inferOne st df env a
    let (tb, st2, df2) := inferOne st1 df1 env b
    (.uBool, unifyU 80 st2 ta tb, df2)
  | .BVNot a => inferOne st df env a
  | .BVAnd a b | .BVOr a b | .BVXor a b | .BVShiftLeft a b | .BVAShiftRight a b | .BVLShiftRight a b =>
    let (ta, st1, df1) := inferOne st df env a
    let (tb, st2, df2) := inferOne st1 df1 env b
    (ta, unifyU 80 st2 ta tb, df2)
  | .BVNarrowingCast a w | .BVWideningCast a w =>
    let (ta, st1, df1) := inferOne st df env a
    match applyU st1.sub 50 ta with
    | .uBV s _ => (.uBV s w, st1, df1)
    | _ => (.uBV true w, st1, df1)
  | .BVUnsignedToSigned a =>
    let (ta, st1, df1) := inferOne st df env a
    match applyU st1.sub 50 ta with
    | .uBV _ w => (.uBV true w, st1, df1)
    | _ => let (u, st2) := st1.fresh; (u, st2, df1)
  | .BVSignedToUnsigned a =>
    let (ta, st1, df1) := inferOne st df env a
    match applyU st1.sub 50 ta with
    | .uBV _ w => (.uBV false w, st1, df1)
    | _ => let (u, st2) := st1.fresh; (u, st2, df1)
  | .BVToInt a =>
    let (_, st1, df1) := inferOne st df env a
    (.uInt, st1, df1)
  | .IntToBV w s a =>
    let (ta, st1, df1) := inferOne st df env a
    (.uBV s w, unifyU 80 st1 ta .uInt, df1)
  | .FPEquals a b | .FPLessThan a b | .FPGreaterThan a b | .FPLessEquals a b | .FPGreaterEquals a b =>
    let (ta, st1, df1) := inferOne st df env a
    let (tb, st2, df2) := inferOne st1 df1 env b
    (.uBool, unifyU 80 st2 ta tb, df2)
  | .FPAdd r a b | .FPSub r a b | .FPMul r a b | .FPDiv r a b =>
    let (tr, st1, df1) := inferOne st df env r
    let st2 := unifyU 80 st1 tr .uRM
    let (ta, st3, df2) := inferOne st2 df1 env a
    let (tb, st4, df3) := inferOne st3 df2 env b
    (ta, unifyU 80 st4 ta tb, df3)
  | .FPUMinus a | .FPAbs a => inferOne st df env a
  | .FPFMA r a b c =>
    let (tr, st1, df1) := inferOne st df env r
    let st2 := unifyU 80 st1 tr .uRM
    let (ta, st3, df2) := inferOne st2 df1 env a
    let (tb, st4, df3) := inferOne st3 df2 env b
    let (tc, st5, df4) := inferOne st4 df3 env c
    (ta, unifyU 80 (unifyU 80 st5 ta tb) tb tc, df4)
  | .FPMax a b | .FPMin a b =>
    let (ta, st1, df1) := inferOne st df env a
    let (tb, st2, df2) := inferOne st1 df1 env b
    (ta, unifyU 80 st2 ta tb, df2)
  | .FPRound r a | .Sqrt r a =>
    let (tr, st1, df1) := inferOne st df env r
    let st2 := unifyU 80 st1 tr .uRM
    inferOne st2 df1 env a
  | .FPCast e s r a =>
    let (tr, st1, df1) := inferOne st df env r
    let st2 := unifyU 80 st1 tr .uRM
    let (_, st3, df2) := inferOne st2 df1 env a
    (.uFP e s, st3, df2)
  | .FPFromBinary e s a =>
    let (_, st1, df1) := inferOne st df env a
    (.uFP e s, st1, df1)
  | .FPToBV w s r a =>
    let (tr, st1, df1) := inferOne st df env r
    let st2 := unifyU 80 st1 tr .uRM
    let (_, st3, df2) := inferOne st2 df1 env a
    (.uBV s w, st3, df2)
  | .FPToReal a =>
    let (_, st1, df1) := inferOne st df env a
    (.uReal, st1, df1)
  | .FPIsZero a | .FPIsInfinite a | .FPIsNaN a | .FPIsNegative a
  | .FPIsPositive a | .FPIsNormal a | .FPIsSubnormal a =>
    let (_, st1, df1) := inferOne st df env a
    (.uBool, st1, df1)
  | .Tuple es =>
    let (ts, st1, df1) := inferExprListU inferOne st df env es
    (.uTuple ts, st1, df1)
  | .TupleSelect t idx =>
    let (tt, st1, df1) := inferOne st df env t
    let (res, st2) := st1.fresh
    match applyU st2.sub 50 tt with
    | .uTuple ts =>
      if 1 ≤ idx then
        match ts[idx.toNat - 1]? with
        | some r => (r, unifyU 80 st2 res r, df1)
        | none => (res, st2, df1)
      else (res, st2, df1)
    | _ => (res, st2, { df1 with tSel := (tt, idx, res) :: df1.tSel })
  | .FiniteSet es base =>
    let bu := uTyOfTy base
    let (ts, st1, df1) := inferExprListU inferOne st df env es
    let st2 := ts.foldl (fun s t => unifyU 80 s t bu) st1
    (.uSet bu, st2, df1)
  | .SetAdd s el =>
    let (ts, st1, df1) := inferOne st df env s
    let (tel, st2, df2) := inferOne st1 df1 env el
    (.uSet tel, unifyU 80 st2 ts (.uSet tel), df2)
  | .ElementOfSet el s =>
    let (tel, st1, df1) := inferOne st df env el
    let (ts, st2, df2) := inferOne st1 df1 env s
    (.uBool, unifyU 80 st2 ts (.uSet tel), df2)
  | .SubsetOf a b =>
    let (ta, st1, df1) := inferOne st df env a
    let (tb, st2, df2) := inferOne st1 df1 env b
    let (eu, st3) := st2.fresh
    (.uBool, unifyU 80 (unifyU 80 st3 ta (.uSet eu)) tb (.uSet eu), df2)
  | .SetIntersection a b | .SetUnion a b | .SetDifference a b =>
    let (ta, st1, df1) := inferOne st df env a
    let (tb, st2, df2) := inferOne st1 df1 env b
    let (eu, st3) := st2.fresh
    (.uSet eu, unifyU 80 (unifyU 80 st3 ta (.uSet eu)) tb (.uSet eu), df2)
  | .FiniteBag ps base =>
    let bu := uTyOfTy base
    let (st1, df1) := inferBagPairsU inferOne st df env bu ps
    (.uBag bu, st1, df1)
  | .BagAdd b el =>
    let (tb, st1, df1) := inferOne st df env b
    let (tel, st2, df2) := inferOne st1 df1 env el
    (.uBag tel, unifyU 80 st2 tb (.uBag tel), df2)
  | .MultiplicityInBag el b =>
    let (tel, st1, df1) := inferOne st df env el
    let (tb, st2, df2) := inferOne st1 df1 env b
    (.uInt, unifyU 80 st2 tb (.uBag tel), df2)
  | .BagIntersection a b | .BagUnion a b | .BagDifference a b =>
    let (ta, st1, df1) := inferOne st df env a
    let (tb, st2, df2) := inferOne st1 df1 env b
    let (eu, st3) := st2.fresh
    (.uBag eu, unifyU 80 (unifyU 80 st3 ta (.uBag eu)) tb (.uBag eu), df2)
  | .FiniteMap ps d k v =>
    let ku := uTyOfTy k
    let vu := uTyOfTy v
    let (st1, df1) := inferMapPairsU inferOne st df env ku vu ps
    let (td, st2, df2) := inferOne st1 df1 env d
    (.uMap ku vu, unifyU 80 st2 td vu, df2)
  | .MapApply m k =>
    let (tm, st1, df1) := inferOne st df env m
    let (tk, st2, df2) := inferOne st1 df1 env k
    let (vu, st3) := st2.fresh
    (vu, unifyU 80 st3 tm (.uMap tk vu), df2)
  | .MapUpdated m k v =>
    let (tm, st1, df1) := inferOne st df env m
    let (tk, st2, df2) := inferOne st1 df1 env k
    let (tv, st3, df3) := inferOne st2 df2 env v
    (.uMap tk tv, unifyU 80 st3 tm (.uMap tk tv), df3)
  | .MapMerge mask m1 m2 =>
    let (tmask, st1, df1) := inferOne st df env mask
    let (tm1, st2, df2) := inferOne st1 df1 env m1
    let (tm2, st3, df3) := inferOne st2 df2 env m2
    let (ku, st4) := st3.fresh
    let (vu, st5) := st4.fresh
    let st6 := unifyU 80 (unifyU 80 (unifyU 80 st5 tmask (.uSet ku)) tm1 (.uMap ku vu)) tm2 (.uMap ku vu)
    (.uMap ku vu, st6, df3)
  | .PropAnd es | .PropOr es =>
    let (_, st1, df1) := inferExprListU inferOne st df env es
    (.uProp, st1, df1)
  | .PropImplies a b | .PropEquals a b =>
    let (_, st1, df1) := inferOne st df env a
    let (_, st2, df2) := inferOne st1 df1 env b
    (.uProp, st2, df2)
  | .PropNot a =>
    let (_, st1, df1) := inferOne st df env a
    (.uProp, st1, df1)
  | .PropIf c t f =>
    let (_, st1, df1) := inferOne st df env c
    let (_, st2, df2) := inferOne st1 df1 env t
    let (_, st3, df3) := inferOne st2 df2 env f
    (.uProp, st3, df3)
  | .ExtEquals a b =>
    let (ta, st1, df1) := inferOne st df env a
    let (tb, st2, df2) := inferOne st1 df1 env b
    (.uProp, unifyU 80 st2 ta tb, df2)
  | .ExtElementOfSet el s =>
    let (tel, st1, df1) := inferOne st df env el
    let (ts, st2, df2) := inferOne st1 df1 env s
    (.uProp, unifyU 80 st2 ts (.uSet tel), df2)
  | .ExtSubsetOf a b =>
    let (ta, st1, df1) := inferOne st df env a
    let (tb, st2, df2) := inferOne st1 df1 env b
    let (eu, st3) := st2.fresh
    (.uProp, unifyU 80 (unifyU 80 st3 ta (.uSet eu)) tb (.uSet eu), df2)
  | _ => (.uInt, { st with ok := false }, df)

def inferExprU (ctors : List Constructor) (sorts : List ADTSort) (fmap : UFunMap) :
    Nat → UState → DeferC → List (Id × UTy) → Expr → UTy × UState × DeferC
  | 0, st, df, _, _ => (.uInt, { st with ok := false }, df)
  | n + 1, st, df, env, e =>
    let rec1 := inferExprU ctors sorts fmap n
    match inferExprCoreU ctors sorts fmap rec1 st df env e with
    | some r => r
    | none => inferExprOpsU rec1 st df env e

def resolveDefer (ctors : List Constructor) (sorts : List ADTSort) (st : UState) (df : DeferC) : UState :=
  let st1 := df.tSel.foldl (fun s (tt, idx, res) =>
    match applyU s.sub 50 tt with
    | .uTuple ts =>
      if 1 ≤ idx then
        match ts[idx.toNat - 1]? with
        | some r => unifyU 80 s res r
        | none => s
      else s
    | _ => s) st
  df.aSel.foldl (fun s (ta, sel, res) =>
    match applyU s.sub 50 ta with
    | .uADT sid args =>
      match lookup_sort sorts sid with
      | .Ok (.Sort _ stps _ _) =>
        let found : Option Param := ctors.findSome? (fun (cDef : Constructor) => match cDef with
          | .Constructor _ csSort fs =>
            if csSort == sid then fs.find? (fun (p : Param) => match p with | .Param fn _ => fn == sel) else none)
        match found with
        | some (.Param _ F) => unifyU 80 s res (substTParamUTy (stps.zip args) (uTyOfTy F))
        | none => s
      | _ => s
    | _ => s) st1

abbrev FunSig := List Ty × Ty

def inferFunSigs (R : InputRead) : Option (List (Id × FunSig)) :=
  let initSt : UState := {}
  let (fmap, st0) := R.funs.foldl (fun (acc, st) (.FunDef f ftps ps _) =>
    let (psU, st1) := st.freshList ps.length
    let (rU, st2) := st1.fresh
    (acc ++ [(f, ftps, psU, rU)], st2)) ([], initSt)
  -- Constrain sort invariants and equalities
  let st1 := R.sorts.foldl (fun st (.Sort s stps invOpt eqOpt) =>
    let sTy := UTy.uADT s (stps.map .uTParam)
    let stA := match invOpt with
      | some fi =>
        match fmap.lookup fi with
        | some (_, [p0], _) => unifyU 80 st p0 sTy
        | _ => { st with ok := false }
      | none => st
    match eqOpt with
    | some fe =>
      match fmap.lookup fe with
      | some (_, [p0, p1], r) => unifyU 80 (unifyU 80 (unifyU 80 stA p0 sTy) p1 sTy) r .uBool
      | _ => { stA with ok := false }
    | none => stA) st0
  let varEnv := R.vars.map fun | (x, T) => (x, uTyOfTy T)
  let exprFuel := 2000
  let round (st : UState) : UState :=
    let (stA, dfA) := R.funs.foldl (fun (s, df) (.FunDef f _ ps b) =>
      match fmap.lookup f with
      | some (_, psU, rU) =>
        let env := ps.zip psU
        let (tb, s1, df1) := inferExprU R.ctors R.sorts fmap exprFuel s df env b
        (unifyU 80 s1 tb rU, df1)
      | none => (s, df)) (st, {})
    let (stB, dfB) := R.query.foldl (fun (s, df) q =>
      let (_, s1, df1) := inferExprU R.ctors R.sorts fmap exprFuel s df varEnv q
      (s1, df1)) (stA, dfA)
    resolveDefer R.ctors R.sorts stB dfB
  let rounds := R.funs.length + 4
  let finalSt := (List.range rounds).foldl (fun s _ => round s) st1
  if !finalSt.ok then none
  else some (fmap.map fun (f, _, psU, rU) =>
    (f, psU.map (fun u => uTyToTy 80 (applyU finalSt.sub 80 u)),
      uTyToTy 80 (applyU finalSt.sub 80 rU)))

/-! ### Static Safety Flags (keyParamFlags, foParamFlags) -/

def collectKeyTpsExpr : Nat → Expr → List Id
  | 0, _ => []
  | n + 1, .FiniteBag ps base =>
    freeTpsTy base ++ ps.flatMap (fun | .ExprPair a b => collectKeyTpsExpr n a ++ collectKeyTpsExpr n b)
  | n + 1, .Let _ v b => collectKeyTpsExpr n v ++ collectKeyTpsExpr n b
  | n + 1, .Assume p b | n + 1, .PropAssume p b => collectKeyTpsExpr n p ++ collectKeyTpsExpr n b
  | n + 1, .IfExpr c t e | n + 1, .PropIf c t e =>
    collectKeyTpsExpr n c ++ collectKeyTpsExpr n t ++ collectKeyTpsExpr n e
  | n + 1, .Lambda ps b | n + 1, .Forall ps b =>
    ps.flatMap (fun | .Param _ t => collectBagElemTpsTy n t) ++ collectKeyTpsExpr n b
  | n + 1, .Application f as => collectKeyTpsExpr n f ++ as.flatMap (collectKeyTpsExpr n)
  | n + 1, .ADT _ tps as | n + 1, .FunctionInvocation _ tps as =>
    tps.flatMap (collectBagElemTpsTy n) ++ as.flatMap (collectKeyTpsExpr n)
  | n + 1, .And as | n + 1, .Or as | n + 1, .Tuple as | n + 1, .PropAnd as | n + 1, .PropOr as =>
    as.flatMap (collectKeyTpsExpr n)
  | n + 1, .FiniteSet as base => collectBagElemTpsTy n base ++ as.flatMap (collectKeyTpsExpr n)
  | n + 1, .FiniteMap ps d k v =>
    collectBagElemTpsTy n k ++ collectBagElemTpsTy n v ++ collectKeyTpsExpr n d ++
    ps.flatMap (fun | .ExprPair a b => collectKeyTpsExpr n a ++ collectKeyTpsExpr n b)
  | n + 1, .IsConstructor e _ | n + 1, .ADTSelector e _ | n + 1, .Not e | n + 1, .StringLength e
  | n + 1, .UMinus e | n + 1, .BVNot e | n + 1, .BVNarrowingCast e _ | n + 1, .BVWideningCast e _
  | n + 1, .BVUnsignedToSigned e | n + 1, .BVSignedToUnsigned e | n + 1, .BVToInt e | n + 1, .IntToBV _ _ e
  | n + 1, .FPUMinus e | n + 1, .FPAbs e | n + 1, .FPRound _ e | n + 1, .Sqrt _ e | n + 1, .FPCast _ _ _ e
  | n + 1, .FPFromBinary _ _ e | n + 1, .FPToBV _ _ _ e | n + 1, .FPToReal e
  | n + 1, .FPIsZero e | n + 1, .FPIsInfinite e | n + 1, .FPIsNaN e | n + 1, .FPIsNegative e
  | n + 1, .FPIsPositive e | n + 1, .FPIsNormal e | n + 1, .FPIsSubnormal e
  | n + 1, .TupleSelect e _ | n + 1, .PropNot e => collectKeyTpsExpr n e
  | n + 1, .Equals a b | n + 1, .Implies a b | n + 1, .StringConcat a b
  | n + 1, .Plus a b | n + 1, .Minus a b | n + 1, .Times a b | n + 1, .Division a b
  | n + 1, .Remainder a b | n + 1, .Modulo a b
  | n + 1, .LessThan a b | n + 1, .GreaterThan a b | n + 1, .LessEquals a b | n + 1, .GreaterEquals a b
  | n + 1, .BVAnd a b | n + 1, .BVOr a b | n + 1, .BVXor a b | n + 1, .BVShiftLeft a b
  | n + 1, .BVAShiftRight a b | n + 1, .BVLShiftRight a b
  | n + 1, .FPEquals a b | n + 1, .FPMax a b | n + 1, .FPMin a b
  | n + 1, .FPLessThan a b | n + 1, .FPGreaterThan a b | n + 1, .FPLessEquals a b | n + 1, .FPGreaterEquals a b
  | n + 1, .SetAdd a b | n + 1, .ElementOfSet a b | n + 1, .SubsetOf a b
  | n + 1, .SetIntersection a b | n + 1, .SetUnion a b | n + 1, .SetDifference a b
  | n + 1, .BagAdd a b | n + 1, .MultiplicityInBag a b | n + 1, .BagIntersection a b
  | n + 1, .BagUnion a b | n + 1, .BagDifference a b
  | n + 1, .MapApply a b | n + 1, .PropImplies a b | n + 1, .PropEquals a b
  | n + 1, .ExtEquals a b | n + 1, .ExtElementOfSet a b | n + 1, .ExtSubsetOf a b =>
    collectKeyTpsExpr n a ++ collectKeyTpsExpr n b
  | n + 1, .SubString a b c | n + 1, .FPAdd a b c | n + 1, .FPSub a b c
  | n + 1, .FPMul a b c | n + 1, .FPDiv a b c | n + 1, .MapUpdated a b c | n + 1, .MapMerge a b c =>
    collectKeyTpsExpr n a ++ collectKeyTpsExpr n b ++ collectKeyTpsExpr n c
  | n + 1, .FPFMA a b c d =>
    collectKeyTpsExpr n a ++ collectKeyTpsExpr n b ++ collectKeyTpsExpr n c ++ collectKeyTpsExpr n d
  | _ + 1, _ => []
where
  collectBagElemTpsTy : Nat → Ty → List Id
    | 0, _ => []
    | n + 1, .BagType t => freeTpsTy t ++ collectBagElemTpsTy n t
    | n + 1, .TupleType ts => ts.flatMap (collectBagElemTpsTy n)
    | n + 1, .SetType t => collectBagElemTpsTy n t
    | n + 1, .MapType k v => collectBagElemTpsTy n k ++ collectBagElemTpsTy n v
    | n + 1, .FunctionType ts u => ts.flatMap (collectBagElemTpsTy n) ++ collectBagElemTpsTy n u
    | n + 1, .ADTType _ args => args.flatMap (collectBagElemTpsTy n)
    | n + 1, .RefinementType _ t p => collectBagElemTpsTy n t ++ collectKeyTpsExpr n p
    | n + 1, .PiType ps u | n + 1, .SigmaType ps u =>
      ps.flatMap (fun | .Param _ t => collectBagElemTpsTy n t) ++ collectBagElemTpsTy n u
    | _ + 1, _ => []

def collectBagElemTpsTyTop : Nat → Ty → List Id
  | 0, _ => []
  | _ + 1, .BagType t => freeTpsTy t
  | n + 1, .TupleType ts => ts.flatMap (collectBagElemTpsTyTop n)
  | n + 1, .SetType t => collectBagElemTpsTyTop n t
  | n + 1, .MapType k v => collectBagElemTpsTyTop n k ++ collectBagElemTpsTyTop n v
  | n + 1, .FunctionType ts u => ts.flatMap (collectBagElemTpsTyTop n) ++ collectBagElemTpsTyTop n u
  | n + 1, .ADTType _ args => args.flatMap (collectBagElemTpsTyTop n)
  | n + 1, .RefinementType _ t p => collectBagElemTpsTyTop n t ++ collectKeyTpsExpr n p
  | n + 1, .PiType ps u | n + 1, .SigmaType ps u =>
    ps.flatMap (fun p => match p with | .Param _ t => collectBagElemTpsTyTop n t) ++ collectBagElemTpsTyTop n u
  | _ + 1, _ => []

mutual
def collectInvocTpsExpr (ctors : List Constructor) (fFlags : List (Id × List Bool))
    (sFlags : List (Id × List Bool)) : Nat → Expr → List Id
  | 0, _ => []
  | n + 1, .FunctionInvocation f tps as =>
    let direct := match fFlags.lookup f with
      | some fl => (fl.zip tps).flatMap fun (b, t) => if b then freeTpsTy t else []
      | none => []
    direct ++ tps.flatMap (collectInvocTpsTy ctors fFlags sFlags n) ++
      as.flatMap (collectInvocTpsExpr ctors fFlags sFlags n)
  | n + 1, .ADT c tps as =>
    let direct := match lookup_ctor ctors c with
      | .Ok (.Constructor _ s _) =>
        match sFlags.lookup s with
        | some fl => (fl.zip tps).flatMap fun (b, t) => if b then freeTpsTy t else []
        | none => []
      | _ => []
    direct ++ tps.flatMap (collectInvocTpsTy ctors fFlags sFlags n) ++
      as.flatMap (collectInvocTpsExpr ctors fFlags sFlags n)
  | n + 1, .FiniteBag ps base =>
    collectInvocTpsTy ctors fFlags sFlags n base ++
      ps.flatMap (fun | .ExprPair a b => collectInvocTpsExpr ctors fFlags sFlags n a ++ collectInvocTpsExpr ctors fFlags sFlags n b)
  | n + 1, .Let _ v b => collectInvocTpsExpr ctors fFlags sFlags n v ++ collectInvocTpsExpr ctors fFlags sFlags n b
  | n + 1, .Assume p b | n + 1, .PropAssume p b =>
    collectInvocTpsExpr ctors fFlags sFlags n p ++ collectInvocTpsExpr ctors fFlags sFlags n b
  | n + 1, .IfExpr c t e | n + 1, .PropIf c t e =>
    collectInvocTpsExpr ctors fFlags sFlags n c ++ collectInvocTpsExpr ctors fFlags sFlags n t ++
      collectInvocTpsExpr ctors fFlags sFlags n e
  | n + 1, .Lambda ps b | n + 1, .Forall ps b =>
    ps.flatMap (fun | .Param _ t => collectInvocTpsTy ctors fFlags sFlags n t) ++
      collectInvocTpsExpr ctors fFlags sFlags n b
  | n + 1, .Application f as => collectInvocTpsExpr ctors fFlags sFlags n f ++ as.flatMap (collectInvocTpsExpr ctors fFlags sFlags n)
  | n + 1, .And as | n + 1, .Or as | n + 1, .Tuple as | n + 1, .PropAnd as | n + 1, .PropOr as =>
    as.flatMap (collectInvocTpsExpr ctors fFlags sFlags n)
  | n + 1, .FiniteSet as base =>
    collectInvocTpsTy ctors fFlags sFlags n base ++ as.flatMap (collectInvocTpsExpr ctors fFlags sFlags n)
  | n + 1, .FiniteMap ps d k v =>
    collectInvocTpsTy ctors fFlags sFlags n k ++ collectInvocTpsTy ctors fFlags sFlags n v ++
      collectInvocTpsExpr ctors fFlags sFlags n d ++
      ps.flatMap (fun | .ExprPair a b => collectInvocTpsExpr ctors fFlags sFlags n a ++ collectInvocTpsExpr ctors fFlags sFlags n b)
  | n + 1, .IsConstructor e _ | n + 1, .ADTSelector e _ | n + 1, .Not e | n + 1, .StringLength e
  | n + 1, .UMinus e | n + 1, .BVNot e | n + 1, .BVNarrowingCast e _ | n + 1, .BVWideningCast e _
  | n + 1, .BVUnsignedToSigned e | n + 1, .BVSignedToUnsigned e | n + 1, .BVToInt e | n + 1, .IntToBV _ _ e
  | n + 1, .FPUMinus e | n + 1, .FPAbs e | n + 1, .FPRound _ e | n + 1, .Sqrt _ e | n + 1, .FPCast _ _ _ e
  | n + 1, .FPFromBinary _ _ e | n + 1, .FPToBV _ _ _ e | n + 1, .FPToReal e
  | n + 1, .FPIsZero e | n + 1, .FPIsInfinite e | n + 1, .FPIsNaN e | n + 1, .FPIsNegative e
  | n + 1, .FPIsPositive e | n + 1, .FPIsNormal e | n + 1, .FPIsSubnormal e
  | n + 1, .TupleSelect e _ | n + 1, .PropNot e => collectInvocTpsExpr ctors fFlags sFlags n e
  | n + 1, .Equals a b | n + 1, .Implies a b | n + 1, .StringConcat a b
  | n + 1, .Plus a b | n + 1, .Minus a b | n + 1, .Times a b | n + 1, .Division a b
  | n + 1, .Remainder a b | n + 1, .Modulo a b
  | n + 1, .LessThan a b | n + 1, .GreaterThan a b | n + 1, .LessEquals a b | n + 1, .GreaterEquals a b
  | n + 1, .BVAnd a b | n + 1, .BVOr a b | n + 1, .BVXor a b | n + 1, .BVShiftLeft a b
  | n + 1, .BVAShiftRight a b | n + 1, .BVLShiftRight a b
  | n + 1, .FPEquals a b | n + 1, .FPMax a b | n + 1, .FPMin a b
  | n + 1, .FPLessThan a b | n + 1, .FPGreaterThan a b | n + 1, .FPLessEquals a b | n + 1, .FPGreaterEquals a b
  | n + 1, .SetAdd a b | n + 1, .ElementOfSet a b | n + 1, .SubsetOf a b
  | n + 1, .SetIntersection a b | n + 1, .SetUnion a b | n + 1, .SetDifference a b
  | n + 1, .BagAdd a b | n + 1, .MultiplicityInBag a b | n + 1, .BagIntersection a b
  | n + 1, .BagUnion a b | n + 1, .BagDifference a b
  | n + 1, .MapApply a b | n + 1, .PropImplies a b | n + 1, .PropEquals a b
  | n + 1, .ExtEquals a b | n + 1, .ExtElementOfSet a b | n + 1, .ExtSubsetOf a b =>
    collectInvocTpsExpr ctors fFlags sFlags n a ++ collectInvocTpsExpr ctors fFlags sFlags n b
  | n + 1, .SubString a b c | n + 1, .FPAdd a b c | n + 1, .FPSub a b c
  | n + 1, .FPMul a b c | n + 1, .FPDiv a b c | n + 1, .MapUpdated a b c | n + 1, .MapMerge a b c =>
    collectInvocTpsExpr ctors fFlags sFlags n a ++ collectInvocTpsExpr ctors fFlags sFlags n b ++
      collectInvocTpsExpr ctors fFlags sFlags n c
  | n + 1, .FPFMA a b c d =>
    collectInvocTpsExpr ctors fFlags sFlags n a ++ collectInvocTpsExpr ctors fFlags sFlags n b ++
    collectInvocTpsExpr ctors fFlags sFlags n c ++ collectInvocTpsExpr ctors fFlags sFlags n d
  | _ + 1, _ => []

def collectInvocTpsTy (ctors : List Constructor) (fFlags : List (Id × List Bool))
    (sFlags : List (Id × List Bool)) : Nat → Ty → List Id
  | 0, _ => []
  | n + 1, .ADTType s args =>
    let direct := match sFlags.lookup s with
      | some fl => (fl.zip args).flatMap fun (b, t) => if b then freeTpsTy t else []
      | none => []
    direct ++ args.flatMap (collectInvocTpsTy ctors fFlags sFlags n)
  | n + 1, .TupleType ts => ts.flatMap (collectInvocTpsTy ctors fFlags sFlags n)
  | n + 1, .SetType t | n + 1, .BagType t => collectInvocTpsTy ctors fFlags sFlags n t
  | n + 1, .MapType k v => collectInvocTpsTy ctors fFlags sFlags n k ++ collectInvocTpsTy ctors fFlags sFlags n v
  | n + 1, .FunctionType ts u => ts.flatMap (collectInvocTpsTy ctors fFlags sFlags n) ++ collectInvocTpsTy ctors fFlags sFlags n u
  | n + 1, .RefinementType _ t p => collectInvocTpsTy ctors fFlags sFlags n t ++ collectInvocTpsExpr ctors fFlags sFlags n p
  | n + 1, .PiType ps u | n + 1, .SigmaType ps u =>
    ps.flatMap (fun | .Param _ t => collectInvocTpsTy ctors fFlags sFlags n t) ++ collectInvocTpsTy ctors fFlags sFlags n u
  | _ + 1, _ => []
end

mutual
def collectForallTpsExpr : Nat → Expr → List Id
  | 0, _ => []
  | n + 1, .Forall ps b => ps.flatMap (fun | .Param _ t => freeTpsTy t) ++ collectForallTpsExpr n b
  | n + 1, .Let _ v b => collectForallTpsExpr n v ++ collectForallTpsExpr n b
  | n + 1, .Assume p b | n + 1, .PropAssume p b => collectForallTpsExpr n p ++ collectForallTpsExpr n b
  | n + 1, .IfExpr c t e | n + 1, .PropIf c t e =>
    collectForallTpsExpr n c ++ collectForallTpsExpr n t ++ collectForallTpsExpr n e
  | n + 1, .Lambda ps b =>
    ps.flatMap (fun | .Param _ t => collectForallTpsTy n t) ++ collectForallTpsExpr n b
  | n + 1, .Application f as => collectForallTpsExpr n f ++ as.flatMap (collectForallTpsExpr n)
  | n + 1, .ADT _ tps as | n + 1, .FunctionInvocation _ tps as =>
    tps.flatMap (collectForallTpsTy n) ++ as.flatMap (collectForallTpsExpr n)
  | n + 1, .And as | n + 1, .Or as | n + 1, .Tuple as | n + 1, .PropAnd as | n + 1, .PropOr as =>
    as.flatMap (collectForallTpsExpr n)
  | n + 1, .FiniteSet as base => collectForallTpsTy n base ++ as.flatMap (collectForallTpsExpr n)
  | n + 1, .FiniteBag ps base =>
    collectForallTpsTy n base ++ ps.flatMap (fun | .ExprPair a b => collectForallTpsExpr n a ++ collectForallTpsExpr n b)
  | n + 1, .FiniteMap ps d k v =>
    collectForallTpsTy n k ++ collectForallTpsTy n v ++ collectForallTpsExpr n d ++
    ps.flatMap (fun | .ExprPair a b => collectForallTpsExpr n a ++ collectForallTpsExpr n b)
  | n + 1, .IsConstructor e _ | n + 1, .ADTSelector e _ | n + 1, .Not e | n + 1, .StringLength e
  | n + 1, .UMinus e | n + 1, .BVNot e | n + 1, .BVNarrowingCast e _ | n + 1, .BVWideningCast e _
  | n + 1, .BVUnsignedToSigned e | n + 1, .BVSignedToUnsigned e | n + 1, .BVToInt e | n + 1, .IntToBV _ _ e
  | n + 1, .FPUMinus e | n + 1, .FPAbs e | n + 1, .FPRound _ e | n + 1, .Sqrt _ e | n + 1, .FPCast _ _ _ e
  | n + 1, .FPFromBinary _ _ e | n + 1, .FPToBV _ _ _ e | n + 1, .FPToReal e
  | n + 1, .FPIsZero e | n + 1, .FPIsInfinite e | n + 1, .FPIsNaN e | n + 1, .FPIsNegative e
  | n + 1, .FPIsPositive e | n + 1, .FPIsNormal e | n + 1, .FPIsSubnormal e
  | n + 1, .TupleSelect e _ | n + 1, .PropNot e => collectForallTpsExpr n e
  | n + 1, .Equals a b | n + 1, .Implies a b | n + 1, .StringConcat a b
  | n + 1, .Plus a b | n + 1, .Minus a b | n + 1, .Times a b | n + 1, .Division a b
  | n + 1, .Remainder a b | n + 1, .Modulo a b
  | n + 1, .LessThan a b | n + 1, .GreaterThan a b | n + 1, .LessEquals a b | n + 1, .GreaterEquals a b
  | n + 1, .BVAnd a b | n + 1, .BVOr a b | n + 1, .BVXor a b | n + 1, .BVShiftLeft a b
  | n + 1, .BVAShiftRight a b | n + 1, .BVLShiftRight a b
  | n + 1, .FPEquals a b | n + 1, .FPMax a b | n + 1, .FPMin a b
  | n + 1, .FPLessThan a b | n + 1, .FPGreaterThan a b | n + 1, .FPLessEquals a b | n + 1, .FPGreaterEquals a b
  | n + 1, .SetAdd a b | n + 1, .ElementOfSet a b | n + 1, .SubsetOf a b
  | n + 1, .SetIntersection a b | n + 1, .SetUnion a b | n + 1, .SetDifference a b
  | n + 1, .BagAdd a b | n + 1, .MultiplicityInBag a b | n + 1, .BagIntersection a b
  | n + 1, .BagUnion a b | n + 1, .BagDifference a b
  | n + 1, .MapApply a b | n + 1, .PropImplies a b | n + 1, .PropEquals a b =>
    collectForallTpsExpr n a ++ collectForallTpsExpr n b
  | n + 1, .ExtEquals a b | n + 1, .ExtElementOfSet a b | n + 1, .ExtSubsetOf a b =>
    collectAllTpsExpr n a ++ collectAllTpsExpr n b
  | n + 1, .SubString a b c | n + 1, .FPAdd a b c | n + 1, .FPSub a b c
  | n + 1, .FPMul a b c | n + 1, .FPDiv a b c | n + 1, .MapUpdated a b c | n + 1, .MapMerge a b c =>
    collectForallTpsExpr n a ++ collectForallTpsExpr n b ++ collectForallTpsExpr n c
  | n + 1, .FPFMA a b c d =>
    collectForallTpsExpr n a ++ collectForallTpsExpr n b ++ collectForallTpsExpr n c ++ collectForallTpsExpr n d
  | _ + 1, _ => []

def collectForallTpsTy : Nat → Ty → List Id
  | 0, _ => []
  | n + 1, .TupleType ts => ts.flatMap (collectForallTpsTy n)
  | n + 1, .SetType t | n + 1, .BagType t => collectForallTpsTy n t
  | n + 1, .MapType k v => collectForallTpsTy n k ++ collectForallTpsTy n v
  | n + 1, .FunctionType ts u => ts.flatMap (collectForallTpsTy n) ++ collectForallTpsTy n u
  | n + 1, .ADTType _ args => args.flatMap (collectForallTpsTy n)
  | n + 1, .RefinementType _ t p => collectForallTpsTy n t ++ collectForallTpsExpr n p
  | n + 1, .PiType ps u | n + 1, .SigmaType ps u =>
    ps.flatMap (fun p => match p with | .Param _ t => collectForallTpsTy n t) ++ collectForallTpsTy n u
  | _ + 1, _ => []

def collectAllTpsExpr : Nat → Expr → List Id
  | 0, _ => []
  | n + 1, .Lambda ps b | n + 1, .Forall ps b =>
    ps.flatMap (fun p => match p with | .Param _ t => freeTpsTy t) ++ collectAllTpsExpr n b
  | n + 1, .ADT _ tps as | n + 1, .FunctionInvocation _ tps as =>
    tps.flatMap freeTpsTy ++ as.flatMap (collectAllTpsExpr n)
  | n + 1, .FiniteSet as base => freeTpsTy base ++ as.flatMap (collectAllTpsExpr n)
  | n + 1, .FiniteBag ps base =>
    freeTpsTy base ++ ps.flatMap (fun pr => match pr with | .ExprPair a b => collectAllTpsExpr n a ++ collectAllTpsExpr n b)
  | n + 1, .FiniteMap ps d k v =>
    freeTpsTy k ++ freeTpsTy v ++ collectAllTpsExpr n d ++
    ps.flatMap (fun pr => match pr with | .ExprPair a b => collectAllTpsExpr n a ++ collectAllTpsExpr n b)
  | n + 1, .Let _ v b | n + 1, .Assume v b | n + 1, .PropAssume v b => collectAllTpsExpr n v ++ collectAllTpsExpr n b
  | n + 1, .IfExpr c t e | n + 1, .PropIf c t e => collectAllTpsExpr n c ++ collectAllTpsExpr n t ++ collectAllTpsExpr n e
  | n + 1, .Application f as => collectAllTpsExpr n f ++ as.flatMap (collectAllTpsExpr n)
  | n + 1, .And as | n + 1, .Or as | n + 1, .Tuple as | n + 1, .PropAnd as | n + 1, .PropOr as => as.flatMap (collectAllTpsExpr n)
  | n + 1, .Equals a b | n + 1, .Implies a b | n + 1, .MapApply a b
  | n + 1, .PropImplies a b | n + 1, .PropEquals a b
  | n + 1, .ExtEquals a b | n + 1, .ExtElementOfSet a b | n + 1, .ExtSubsetOf a b
  | n + 1, .SetAdd a b | n + 1, .ElementOfSet a b | n + 1, .SubsetOf a b
  | n + 1, .SetIntersection a b | n + 1, .SetUnion a b | n + 1, .SetDifference a b
  | n + 1, .BagAdd a b | n + 1, .MultiplicityInBag a b
  | n + 1, .BagIntersection a b | n + 1, .BagUnion a b | n + 1, .BagDifference a b =>
    collectAllTpsExpr n a ++ collectAllTpsExpr n b
  | n + 1, .IsConstructor e _ | n + 1, .ADTSelector e _ | n + 1, .Not e
  | n + 1, .TupleSelect e _ | n + 1, .PropNot e => collectAllTpsExpr n e
  | n + 1, .MapUpdated a b c | n + 1, .MapMerge a b c =>
    collectAllTpsExpr n a ++ collectAllTpsExpr n b ++ collectAllTpsExpr n c
  | _ + 1, _ => []
end

def inferKeyAndFoFlags (R : InputRead) (sigs : List (Id × FunSig)) :
    (List (Id × List Bool) × List (Id × List Bool) × List (Id × List Bool) × List (Id × List Bool)) :=
  let initFF := R.funs.map fun | .FunDef f tps _ _ => (f, tps.map fun _ => false)
  let initSF := R.sorts.map fun | .Sort s tps _ _ => (s, tps.map fun _ => false)
  let totalTps := R.funs.foldl (fun n (.FunDef _ tps _ _) => n + tps.length) 0 +
    R.sorts.foldl (fun n (.Sort _ tps _ _) => n + tps.length) 0 + 4
  let stepKey (ff : List (Id × List Bool)) (sf : List (Id × List Bool)) :
      List (Id × List Bool) × List (Id × List Bool) :=
    let ff' : List (Id × List Bool) := R.funs.map fun (.FunDef f tps _ b) =>
      let sigTps := match sigs.lookup f with
        | some (ps, rt) => (rt :: ps).flatMap fun t =>
            collectBagElemTpsTyTop 100 t ++ collectInvocTpsTy R.ctors ff sf 100 t
        | none => []
      let marked := collectKeyTpsExpr 500 b ++ collectInvocTpsExpr R.ctors ff sf 500 b ++ sigTps
      let old := (ff.lookup f).getD (tps.map fun _ => false)
      (f, (tps.zip old).map fun (a, prev) => prev || decide (a ∈ marked))
    let sf' : List (Id × List Bool) := R.sorts.map fun (.Sort s tps invOpt eqOpt) =>
      let ctorTps := R.ctors.flatMap fun cDef => match cDef with
        | .Constructor _ csSort fs =>
          if csSort == s then
            fs.flatMap fun p => match p with
              | .Param _ F => collectBagElemTpsTyTop 100 F ++ collectInvocTpsTy R.ctors ff' sf 100 F
          else []
      let invTps := match invOpt with
        | some fi => match (ff'.lookup fi), (lookup_fun R.funs fi) with
          | some fl, .Ok (.FunDef _ ftps _ _) =>
            (fl.zip ftps).flatMap fun p => match p with | (true, a) => [a] | (false, _) => []
          | _, _ => []
        | none => []
      let eqTps := match eqOpt with
        | some fe => match (ff'.lookup fe), (lookup_fun R.funs fe) with
          | some fl, .Ok (.FunDef _ ftps _ _) =>
            (fl.zip ftps).flatMap fun p => match p with | (true, a) => [a] | (false, _) => []
          | _, _ => []
        | none => []
      let marked := ctorTps ++ invTps ++ eqTps
      let old := (sf.lookup s).getD (tps.map fun _ => false)
      (s, (tps.zip old).map fun (a, prev) => prev || decide (a ∈ marked))
    (ff', sf')
  let (finalFF, finalSF) := (List.range totalTps).foldl (fun (ff, sf) _ => stepKey ff sf) (initFF, initSF)
  let stepFo (ff : List (Id × List Bool)) (sf : List (Id × List Bool)) :
      List (Id × List Bool) × List (Id × List Bool) :=
    let ff' : List (Id × List Bool) := R.funs.map fun (.FunDef f tps _ b) =>
      let marked := collectForallTpsExpr 500 b ++ collectInvocTpsExpr R.ctors ff sf 500 b
      let old := (ff.lookup f).getD (tps.map fun _ => false)
      (f, (tps.zip old).map fun (a, prev) => prev || decide (a ∈ marked))
    let sf' : List (Id × List Bool) := R.sorts.map fun (.Sort s tps invOpt eqOpt) =>
      let ctorTps : List Id := R.ctors.flatMap fun cDef => match cDef with
        | .Constructor _ csSort fs =>
          if csSort == s then
            fs.flatMap fun p => match p with
              | .Param _ F => collectForallTpsTy 100 F ++ collectInvocTpsTy R.ctors ff' sf 100 F
          else []
      let invTps : List Id := match invOpt with
        | some fi => match (ff'.lookup fi), (lookup_fun R.funs fi) with
          | some fl, .Ok (.FunDef _ ftps _ _) =>
            (fl.zip ftps).flatMap fun (p : Bool × Id) => match p with | (true, a) => [a] | (false, _) => []
          | _, _ => []
        | none => []
      let eqTps : List Id := match eqOpt with
        | some fe => match (ff'.lookup fe), (lookup_fun R.funs fe) with
          | some fl, .Ok (.FunDef _ ftps _ _) =>
            (fl.zip ftps).flatMap fun (p : Bool × Id) => match p with | (true, a) => [a] | (false, _) => []
          | _, _ => []
        | none => []
      let marked := ctorTps ++ invTps ++ eqTps
      let old := (sf.lookup s).getD (tps.map fun _ => false)
      (s, (tps.zip old).map fun (a, prev) => prev || decide (a ∈ marked))
    (ff', sf')
  let (finalFoF, finalFoS) := (List.range totalTps).foldl (fun (ff, sf) _ => stepFo ff sf) (initFF, initSF)
  (finalFF, finalSF, finalFoF, finalFoS)

/-! ### Pass 2: Simultaneous Erased Typechecker and R0-to-Re Matcher -/

inductive ERes : Type where
  | ok (t : Ty) : ERes
  | any : ERes
  | err : ERes

instance : BEq ERes where
  beq
    | .ok a, .ok b => tyEqG (tySize a + tySize b + 1) a b
    | .any, .any => true
    | .err, .err => true
    | _, _ => false

def boolResOk : ERes → Bool
  | .ok .BooleanType | .any => true
  | _ => false

def propResOk : ERes → Bool
  | .ok .BooleanType | .ok .PropType | .any => true
  | _ => false

def mergeERes (_n : Nat) : ERes → ERes → ERes
  | .err, _ | _, .err => .err
  | .any, r | r, .any => r
  | .ok t1, .ok t2 => if tyEqG (tySize t1 + tySize t2 + 1) t1 t2 then .ok t1 else .err

def mergeListERes (_n : Nat) (ts : List Ty) (rs : List ERes) : Bool :=
  ts.length == rs.length && (ts.zip rs).all fun (t, r) =>
    match r with
    | .ok t' => tyEqG (tySize t + tySize t' + 1) t t'
    | .any => true
    | .err => false

structure MatchCtx where
  N : BagNames
  eqId : Id
  ctors0 : List Constructor
  sorts0 : List ADTSort
  keySorts : List (Id × List Id)
  foSorts : List Id
  extSafeSorts : List Id
  extDomFlags : List (Id × List Bool)
  extEq0 : Bool
  noExt0 : Bool
  sigs : List (Id × FunSig)
  funTps : List (Id × List Id)
  keyParamFlags : List (Id × List Bool)
  foParamFlags : List (Id × List Bool)
  sortKeyFlags : List (Id × List Bool)
  sortFoFlags : List (Id × List Bool)
  backwardSafeFuns : List Id
  allBoundTps : List Id
  reqK : List Id := []
  reqFo : List Id := []

def tpsAllowed (tparamsOpt : Option (List Id)) (req allBound : List Id) (T : Ty) : Bool :=
  match tparamsOpt with
  | none => true
  | some tps => (freeTpsTy T).all fun a => a ∈ req || !(a ∈ tps) || !(a ∈ allBound)

def flaggedReqOk (tparamsOpt : Option (List Id)) (req allBound : List Id)
    (fl : List Bool) (ts : List Ty) : Bool :=
  (fl.zip ts).all fun (b, t) => !b || tpsAllowed tparamsOpt req allBound t

def flaggedList (fl : List Bool) (tps : List Id) : List Id :=
  (fl.zip tps).filterMap fun p => match p with | (true, a) => some a | (false, _) => none

def checkFlaggedTps (keySorts : List (Id × List Id)) (foSorts safeFuns : List Id)
    (env : List (Id × Ty)) (kFlags foFlags : List Bool) (tps : List Ty) : Bool :=
  tps.length == kFlags.length && tps.length == foFlags.length &&
  (kFlags.zip tps).all (fun (b, t) => !b || noBagKeyTy (lookupSortKey keySorts) (erase t)) &&
  (foFlags.zip tps).all (fun (b, t) => !b || (firstOrderTy foSorts t && tyBackwardSafe safeFuns (tySize t + 20) env t))

def extractOrBranch : Expr → List Expr
  | .Or bs => bs
  | e => [e]

def checkOrJoin (_n : Nat) (checkE : Expr → Expr → ERes)
    (seen : List (Expr × Option Expr)) (_k0 : Expr) (k1 : Expr) (cond : Expr) : Bool :=
  match seen with
  | [] => match cond with | .BooleanLiteral false => true | _ => false
  | _ =>
    let branches := extractOrBranch cond
    branches.length == seen.length &&
    (seen.zip branches).all fun ((ok0, mk1), br) =>
      match br with
      | .Equals lhs rhs =>
        exprEqG (exprSize rhs + exprSize k1 + 1) rhs k1 &&
        (match mk1 with
         | some sk1 => exprEqG (exprSize lhs + exprSize sk1 + 1) lhs sk1
         | none => match checkE ok0 lhs with | .ok _ | .any => true | .err => false)
      | _ => false

def checkElemBranch (_n : Nat) (leafId elemId : Id) (checkE : Expr → Expr → ERes)
    (checkR0 : Expr → ERes) (t' elTy : Ty) (k0 v0 elemE : Expr) : Option (Option Expr) :=
  match v0 with
  | .IntegerLiteral i =>
    if 0 < i then
      match elemE with
      | .ADT c [te] [k1, .IntegerLiteral j] =>
        if c == elemId && tyEqG (tySize te + tySize t' + 1) te t' && i == j then
          match checkE k0 k1 with
          | .ok kt => if tyEqG (tySize kt + tySize elTy + 1) kt elTy then some (some k1) else none
          | .any => some (some k1)
          | .err => none
        else none
      | .IfExpr (.GreaterThan c1 (.IntegerLiteral 0)) (.ADT c [te] [k1, v1]) (.ADT cl [tl] []) =>
        if c == elemId && cl == leafId &&
           tyEqG (tySize te + tySize t' + 1) te t' && tyEqG (tySize tl + tySize t' + 1) tl t' then
          match checkE k0 k1, checkE v0 v1 with
          | .ok kt, .ok .IntegerType | .ok kt, .any =>
            if tyEqG (tySize kt + tySize elTy + 1) kt elTy &&
               exprEqG (exprSize c1 + exprSize v1 + 1) c1 v1 then some (some k1) else none
          | .any, .ok .IntegerType | .any, .any =>
            if exprEqG (exprSize c1 + exprSize v1 + 1) c1 v1 then some (some k1) else none
          | _, _ => none
        else none
      | _ => none
    else
      match elemE with
      | .ADT cl [tl] [] =>
        if cl == leafId && tyEqG (tySize tl + tySize t' + 1) tl t' then
          match checkR0 k0 with
          | .ok kt => if tyEqG (tySize kt + tySize elTy + 1) kt elTy then some none else none
          | .any => some none
          | .err => none
        else none
      | _ => none
  | _ =>
    match elemE with
    | .IfExpr (.GreaterThan c1 (.IntegerLiteral 0)) (.ADT c [te] [k1, v1]) (.ADT cl [tl] []) =>
      if c == elemId && cl == leafId &&
         tyEqG (tySize te + tySize t' + 1) te t' && tyEqG (tySize tl + tySize t' + 1) tl t' then
        match checkE k0 k1, checkE v0 v1 with
        | .ok kt, .ok .IntegerType | .ok kt, .any =>
          if tyEqG (tySize kt + tySize elTy + 1) kt elTy &&
             exprEqG (exprSize c1 + exprSize v1 + 1) c1 v1 then some (some k1) else none
        | .any, .ok .IntegerType | .any, .any =>
          if exprEqG (exprSize c1 + exprSize v1 + 1) c1 v1 then some (some k1) else none
        | _, _ => none
      else none
    | _ => none

def finiteBagFold (n : Nat) (N : BagNames) (checkE : Expr → Expr → ERes)
    (checkR0 : Expr → ERes) (t' elTy : Ty) : List ExprPair → Expr → Option (List (Expr × Option Expr))
  | [], .ADT cl [tl] [] =>
    if cl == N.leaf && tyEqG (tySize tl + tySize t' + 1) tl t' then some [] else none
  | [.ExprPair k0 (.IntegerLiteral i)], .ADT ce [te] [k1, .IntegerLiteral j] =>
    if 0 < i && ce == N.elem && tyEqG (tySize te + tySize t' + 1) te t' && i == j then
      match checkE k0 k1 with
      | .ok kt => if tyEqG (tySize kt + tySize elTy + 1) kt elTy then some [(k0, some k1)] else none
      | .any => some [(k0, some k1)]
      | .err => none
    else none
  | [.ExprPair k0 v0], .ADT cn [tn] [.IntegerLiteral 0, .ADT cl [tl] [], elemE] =>
    if cn == N.node && cl == N.leaf &&
       tyEqG (tySize tn + tySize t' + 1) tn t' && tyEqG (tySize tl + tySize t' + 1) tl t' then
      match checkElemBranch n N.leaf N.elem checkE checkR0 t' elTy k0 v0 elemE with
      | some mk1 => some [(k0, mk1)]
      | none => none
    else none
  | .ExprPair k0 v0 :: rest, .IfExpr cond acc (.ADT cn [tn] [.IntegerLiteral 0, acc2, elemE]) =>
    if cn == N.node && tyEqG (tySize tn + tySize t' + 1) tn t' &&
       exprEqG (exprSize acc + exprSize acc2 + 1) acc acc2 then
      match finiteBagFold n N checkE checkR0 t' elTy rest acc with
      | some seen =>
        match checkElemBranch n N.leaf N.elem checkE checkR0 t' elTy k0 v0 elemE with
        | some mk1 =>
          let condOk := match seen with
            | [] => match cond with | .BooleanLiteral false => true | _ => false
            | _ =>
              match mk1 with
              | some k1 => checkOrJoin n checkE seen k0 k1 cond
              | none =>
                let branches := extractOrBranch cond
                branches.length == seen.length &&
                match branches.head? with
                | some (.Equals _ rhs) =>
                  (match checkE k0 rhs with
                   | .ok kt => tyEqG (tySize kt + tySize elTy + 1) kt elTy
                   | .any => true
                   | .err => false) &&
                  checkOrJoin n checkE seen k0 rhs cond
                | _ => false
          if condOk then some ((k0, mk1) :: seen) else none
        | none => none
      | none => none
    else none
  | _, _ => none

def checkForallParamsSafeR0 (ctx : MatchCtx) (n : Nat) : List (Id × Ty) → List Param → Bool
  | _, [] => true
  | env, .Param x t :: rest =>
    firstOrderTy ctx.foSorts t &&
    tyBackwardSafe ctx.backwardSafeFuns (n + tySize t + 20) env t &&
    checkForallParamsSafeR0 ctx n ((x, erase t) :: env) rest

def checkR0Core (ctx : MatchCtx) (tparamsOpt : Option (List Id)) (n : Nat)
    (checkT : List (Id × Ty) → Ty → Bool)
    (checkP : List (Id × Ty) → List Param → Option (List (Id × Ty)))
    (checkE : List (Id × Ty) → Expr → ERes)
    (env : List (Id × Ty)) (e0 : Expr) : ERes :=
  match e0 with
  | .Error => .any
  | .Variable x0 => match env.lookup x0 with | some T => .ok T | none => .err
  | .IntegerLiteral _ => .ok .IntegerType
  | .BooleanLiteral _ => .ok .BooleanType
  | .UnitLiteral => .ok .UnitType
  | .CharLiteral c0 => if decide (0 ≤ c0 ∧ c0 < 65536) then .ok .CharType else .err
  | .FractionLiteral _ _ => .ok .RealType
  | .BVLiteral s0 w0 x0 => if decide (0 < w0 ∧ 0 ≤ x0 ∧ x0 < pow2 w0) then .ok (.BVType s0 w0) else .err
  | .FPLiteral fe0 fs0 x0 =>
    let y := fp_canonical fe0 fs0 x0
    if decide (1 ≤ fe0 ∧ 2 ≤ fs0) && decide (0 ≤ y ∧ y < pow2 (fe0 + fs0) ∧ y = fp_canonical fe0 fs0 y)
    then .ok (.FPType fe0 fs0) else .err
  | .StringLiteral cs0 => if validCharsG cs0 then .ok .StringType else .err
  | .RoundNearestTiesToEven | .RoundNearestTiesToAway
  | .RoundTowardPositive | .RoundTowardNegative | .RoundTowardZero => .ok .RoundingModeType
  | .Assume p0 b0 => if boolResOk (checkE env p0) then checkE env b0 else .err
  | .PropAssume p0 b0 => if propResOk (checkE env p0) then checkE env b0 else .err
  | .Let x0 v0 b0 =>
    match checkE env v0 with
    | .ok Tv => checkE ((x0, Tv) :: env) b0
    | _ => .err
  | .IfExpr c0 t0 f0 =>
    if boolResOk (checkE env c0) then mergeERes (n + 100) (checkE env t0) (checkE env f0) else .err
  | .Lambda ps0 b0 =>
    if allNoDup (param_ids ps0) then
      match checkP env ps0 with
      | some env' =>
        if ctx.noExt0 || (checkParamsBackwardSafe ctx.backwardSafeFuns n env ps0 && exprBackwardSafe ctx.backwardSafeFuns env' b0) then
          match checkE env' b0 with
          | .ok U => .ok (.FunctionType (ps0.map fun p => match p with | .Param _ t => erase t) U)
          | _ => .err
        else .err
      | none => .err
    else .err
  | .Application f0 as0 =>
    let rs := as0.map (checkE env)
    if rs.any (fun r => r == .err) then .err
    else match checkE env f0 with
    | .ok (.FunctionType psTys U) => if mergeListERes (n + 100) psTys rs then .ok U else .err
    | .any => .any
    | _ => .err
  | .FunctionInvocation f0 tps0 as0 =>
    if tps0.all (checkT []) then
      match ctx.funTps.lookup f0, ctx.sigs.lookup f0, ctx.keyParamFlags.lookup f0, ctx.foParamFlags.lookup f0 with
      | some ftps, some (psTys, retTy), some kf, some ff =>
        if tps0.length == ftps.length && psTys.length == as0.length &&
           checkFlaggedTps ctx.keySorts ctx.foSorts ctx.backwardSafeFuns env kf ff tps0 &&
           flaggedReqOk tparamsOpt ctx.reqK ctx.allBoundTps kf tps0 &&
           flaggedReqOk tparamsOpt ctx.reqFo ctx.allBoundTps ff tps0 then
          let σ := ftps.zip (tps0.map erase)
          let instPs := psTys.map (substTyG σ)
          let rs := as0.map (checkE env)
          if mergeListERes (n + 100) instPs rs then .ok (substTyG σ retTy) else .err
        else .err
      | _, _, _, _ => .err
    else .err
  | .ADT c0 tps0 as0 =>
    if c0 != ctx.N.node && c0 != ctx.N.elem && c0 != ctx.N.leaf && tps0.all (checkT []) then
      match lookup_ctor ctx.ctors0 c0 with
      | .Ok (.Constructor _ s fs) =>
        match lookup_sort ctx.sorts0 s, ctx.sortKeyFlags.lookup s, ctx.sortFoFlags.lookup s with
        | .Ok (.Sort _ stps _ _), some kf, some ff =>
          if tps0.length == stps.length && fs.length == as0.length &&
             checkFlaggedTps ctx.keySorts ctx.foSorts ctx.backwardSafeFuns env kf ff tps0 &&
             flaggedReqOk tparamsOpt ctx.reqK ctx.allBoundTps kf tps0 &&
             flaggedReqOk tparamsOpt ctx.reqFo ctx.allBoundTps ff tps0 then
            let σ := stps.zip (tps0.map erase)
            let fieldTys := fs.map fun p => match p with | .Param _ F => substTyG σ (erase F)
            let rs := as0.map (checkE env)
            if mergeListERes (n + 100) fieldTys rs then .ok (.ADTType s (tps0.map erase)) else .err
          else .err
        | _, _, _ => .err
      | _ => .err
    else .err
  | .IsConstructor a0 c0 =>
    match lookup_ctor ctx.ctors0 c0 with
    | .Ok (.Constructor _ s _) =>
      match checkE env a0 with
      | .ok (.ADTType s' _) => if s == s' then .ok .BooleanType else .err
      | .any => .any
      | _ => .err
    | _ => .err
  | .ADTSelector a0 sel0 =>
    match checkE env a0 with
    | .ok (.ADTType s args) =>
      match lookup_sort ctx.sorts0 s with
      | .Ok (.Sort _ stps _ _) =>
        let fieldTys := ctx.ctors0.filterMap fun cDef => match cDef with
          | .Constructor _ csSort fs =>
            if csSort == s then fs.findSome? (fun p => match p with | .Param fn F => if fn == sel0 then some (erase F) else none)
            else none
        match fieldTys with
        | F0 :: rest =>
          if rest.all (tyEqG (tySize F0 + 100) F0) && args.length == stps.length then
            .ok (substTyG (stps.zip args) F0)
          else .err
        | [] => .err
      | _ => .err
    | .any => .any
    | _ => .err
  | .Equals a0 b0 =>
    match mergeERes (n + 100) (checkE env a0) (checkE env b0) with
    | .err => .err | _ => .ok .BooleanType
  | .And as0 | .Or as0 =>
    if as0.all (fun a => boolResOk (checkE env a)) then .ok .BooleanType else .err
  | .Implies a0 b0 =>
    if boolResOk (checkE env a0) && boolResOk (checkE env b0) then .ok .BooleanType else .err
  | .Not a0 => if boolResOk (checkE env a0) then .ok .BooleanType else .err
  | .Tuple es0 =>
    let rs := es0.map (checkE env)
    if rs.any (fun r => r == .err) then .err
    else if rs.any (fun r => r == .any) then .any
    else .ok (.TupleType (rs.filterMap fun | .ok t => some t | _ => none))
  | .TupleSelect t0 i0 =>
    match checkE env t0 with
    | .ok (.TupleType ts) =>
      if 1 ≤ i0 && i0.toNat ≤ ts.length then
        match ts[i0.toNat - 1]? with | some t => .ok t | none => .any
      else .any
    | .any => .any | _ => .err
  | .FiniteBag ps0 base0 =>
    let elTy := erase base0
    if checkT [] base0 && noBagKeyTy (lookupSortKey ctx.keySorts) elTy &&
       tpsAllowed tparamsOpt ctx.reqK ctx.allBoundTps elTy &&
       ps0.all (fun pr => match pr with
         | .ExprPair k0 c0 =>
           (match checkE env k0 with
            | .ok kt => tyEqG (tySize kt + tySize elTy + 1) kt elTy | .any => true | .err => false) &&
           (match checkE env c0 with
            | .ok .IntegerType | .any => true | _ => false))
    then .ok (.BagType elTy) else .err
  | .BagAdd b0 el0 =>
    match checkE env b0, checkE env el0 with
    | .ok (.BagType u), .ok tu =>
      if noBagKeyTy (lookupSortKey ctx.keySorts) u &&
         tpsAllowed tparamsOpt ctx.reqK ctx.allBoundTps u &&
         tyEqG (tySize tu + tySize u + 1) tu u
      then .ok (.BagType u) else .err
    | .ok (.BagType u), .any =>
      if noBagKeyTy (lookupSortKey ctx.keySorts) u &&
         tpsAllowed tparamsOpt ctx.reqK ctx.allBoundTps u
      then .ok (.BagType u) else .err
    | .any, .ok _ | .any, .any => .any
    | _, _ => .err
  | .MultiplicityInBag el0 b0 =>
    match checkE env b0, checkE env el0 with
    | .ok (.BagType u), .ok tu =>
      if noBagKeyTy (lookupSortKey ctx.keySorts) u &&
         tpsAllowed tparamsOpt ctx.reqK ctx.allBoundTps u &&
         tyEqG (tySize tu + tySize u + 1) tu u
      then .ok .IntegerType else .err
    | .ok (.BagType u), .any =>
      if noBagKeyTy (lookupSortKey ctx.keySorts) u &&
         tpsAllowed tparamsOpt ctx.reqK ctx.allBoundTps u
      then .ok .IntegerType else .err
    | .any, .ok _ | .any, .any => .any
    | _, _ => .err
  | .BagUnion a0 b0 | .BagDifference a0 b0 | .BagIntersection a0 b0 =>
    match mergeERes (n + 100) (checkE env a0) (checkE env b0) with
    | .ok (.BagType u) =>
      if noBagKeyTy (lookupSortKey ctx.keySorts) u &&
         tpsAllowed tparamsOpt ctx.reqK ctx.allBoundTps u
      then .ok (.BagType u) else .err
    | .any => .any | _ => .err
  | .Forall ps0 b0 =>
    if allNoDup (param_ids ps0) && checkForallParamsSafeR0 ctx n env ps0 &&
       ps0.all (fun p => match p with | .Param _ t => tpsAllowed tparamsOpt ctx.reqFo ctx.allBoundTps t) then
      match checkP env ps0 with
      | some env' => if propResOk (checkE env' b0) then .ok .PropType else .err
      | none => .err
    else .err
  | _ => .err

def checkR0Ops (ctx : MatchCtx) (tparamsOpt : Option (List Id)) (n : Nat)
    (checkT : List (Id × Ty) → Ty → Bool)
    (checkE : List (Id × Ty) → Expr → ERes)
    (env : List (Id × Ty)) (e0 : Expr) : ERes :=
  match e0 with
  | .StringConcat a0 b0 =>
    match checkE env a0, checkE env b0 with
    | .ok .StringType, .ok .StringType | .any, .ok .StringType | .ok .StringType, .any | .any, .any => .ok .StringType
    | _, _ => .err
  | .SubString a0 b0 c0 =>
    match checkE env a0, checkE env b0, checkE env c0 with
    | ra, rb, rc =>
      let okA := match ra with | .ok .StringType | .any => true | _ => false
      let okB := match rb with | .ok .IntegerType | .any => true | _ => false
      let okC := match rc with | .ok .IntegerType | .any => true | _ => false
      if okA && okB && okC then .ok .StringType else .err
  | .StringLength a0 =>
    match checkE env a0 with | .ok .StringType | .any => .ok .IntegerType | _ => .err
  | .Plus a0 b0 | .Minus a0 b0 | .Times a0 b0 | .Division a0 b0 =>
    match mergeERes (n + 100) (checkE env a0) (checkE env b0) with
    | .ok T => if T matches .IntegerType | .RealType | .BVType _ _ then .ok T else .err
    | .any => .any | .err => .err
  | .Remainder a0 b0 | .Modulo a0 b0 =>
    match mergeERes (n + 100) (checkE env a0) (checkE env b0) with
    | .ok T => if T matches .IntegerType | .BVType _ _ then .ok T else .err
    | .any => .any | .err => .err
  | .UMinus a0 =>
    match checkE env a0 with
    | .ok T => if T matches .IntegerType | .RealType | .BVType _ _ then .ok T else .err
    | .any => .any | .err => .err
  | .LessThan a0 b0 | .GreaterThan a0 b0 | .LessEquals a0 b0 | .GreaterEquals a0 b0 =>
    match mergeERes (n + 100) (checkE env a0) (checkE env b0) with
    | .ok T => if T matches .IntegerType | .RealType | .CharType | .BVType _ _ then .ok .BooleanType else .err
    | .any => .any | .err => .err
  | .BVNot a0 =>
    match checkE env a0 with | .ok (.BVType s w) => .ok (.BVType s w) | .any => .any | _ => .err
  | .BVAnd a0 b0 | .BVOr a0 b0 | .BVXor a0 b0
  | .BVShiftLeft a0 b0 | .BVAShiftRight a0 b0 | .BVLShiftRight a0 b0 =>
    match mergeERes (n + 100) (checkE env a0) (checkE env b0) with
    | .ok (.BVType s w) => .ok (.BVType s w) | .any => .any | _ => .err
  | .BVNarrowingCast a0 w0 | .BVWideningCast a0 w0 =>
    if decide (0 < w0) then match checkE env a0 with | .ok (.BVType s _) => .ok (.BVType s w0) | .any => .any | _ => .err else .err
  | .BVUnsignedToSigned a0 =>
    match checkE env a0 with | .ok (.BVType false w) => .ok (.BVType true w) | .any => .any | _ => .err
  | .BVSignedToUnsigned a0 =>
    match checkE env a0 with | .ok (.BVType true w) => .ok (.BVType false w) | .any => .any | _ => .err
  | .BVToInt a0 =>
    match checkE env a0 with | .ok (.BVType _ _) | .any => .ok .IntegerType | _ => .err
  | .IntToBV w0 s0 a0 =>
    if decide (0 < w0) then match checkE env a0 with | .ok .IntegerType | .any => .ok (.BVType s0 w0) | _ => .err else .err
  | .FPEquals a0 b0 | .FPLessThan a0 b0 | .FPGreaterThan a0 b0 | .FPLessEquals a0 b0 | .FPGreaterEquals a0 b0 =>
    match mergeERes (n + 100) (checkE env a0) (checkE env b0) with
    | .ok (.FPType _ _) | .any => .ok .BooleanType | _ => .err
  | .FPAdd r0 a0 b0 | .FPSub r0 a0 b0 | .FPMul r0 a0 b0 | .FPDiv r0 a0 b0 =>
    match checkE env r0, mergeERes (n + 100) (checkE env a0) (checkE env b0) with
    | .ok .RoundingModeType, .ok (.FPType e s) | .any, .ok (.FPType e s) => if decide (1 ≤ e ∧ 2 ≤ s) then .ok (.FPType e s) else .err
    | .ok .RoundingModeType, .any | .any, .any => .any | _, _ => .err
  | .FPUMinus a0 | .FPAbs a0 =>
    match checkE env a0 with
    | .ok (.FPType e s) => if decide (1 ≤ e ∧ 2 ≤ s) then .ok (.FPType e s) else .err
    | .any => .any | _ => .err
  | .FPMax a0 b0 | .FPMin a0 b0 =>
    match mergeERes (n + 100) (checkE env a0) (checkE env b0) with
    | .ok (.FPType e s) => if decide (1 ≤ e ∧ 2 ≤ s) then .ok (.FPType e s) else .err
    | .any => .any | _ => .err
  | .FPFMA r0 a0 b0 c0 =>
    match checkE env r0, mergeERes (n + 100) (mergeERes (n + 100) (checkE env a0) (checkE env b0)) (checkE env c0) with
    | .ok .RoundingModeType, .ok (.FPType e s) | .any, .ok (.FPType e s) => if decide (1 ≤ e ∧ 2 ≤ s) then .ok (.FPType e s) else .err
    | .ok .RoundingModeType, .any | .any, .any => .any | _, _ => .err
  | .FPRound r0 a0 | .Sqrt r0 a0 =>
    match checkE env r0, checkE env a0 with
    | .ok .RoundingModeType, .ok (.FPType e s) | .any, .ok (.FPType e s) => if decide (1 ≤ e ∧ 2 ≤ s) then .ok (.FPType e s) else .err
    | .ok .RoundingModeType, .any | .any, .any => .any | _, _ => .err
  | .FPCast e0 s0 r0 a0 =>
    if decide (1 ≤ e0 ∧ 2 ≤ s0) then
      match checkE env r0, checkE env a0 with
      | .ok .RoundingModeType, .ok _ | .any, .ok _ | .ok .RoundingModeType, .any | .any, .any => .ok (.FPType e0 s0)
      | _, _ => .err
    else .err
  | .FPFromBinary e0 s0 a0 =>
    if decide (1 ≤ e0 ∧ 2 ≤ s0) then match checkE env a0 with | .ok (.BVType _ _) | .any => .ok (.FPType e0 s0) | _ => .err else .err
  | .FPToBV w0 s0 r0 a0 =>
    if decide (0 < w0) then
      match checkE env r0, checkE env a0 with
      | .ok .RoundingModeType, .ok (.FPType _ _) | .any, .ok (.FPType _ _) | .ok .RoundingModeType, .any | .any, .any => .ok (.BVType s0 w0)
      | _, _ => .err
    else .err
  | .FPToReal a0 =>
    match checkE env a0 with | .ok (.FPType _ _) | .any => .ok .RealType | _ => .err
  | .FPIsZero a0 | .FPIsInfinite a0 | .FPIsNaN a0 | .FPIsNegative a0 | .FPIsPositive a0 | .FPIsNormal a0 | .FPIsSubnormal a0 =>
    match checkE env a0 with | .ok (.FPType _ _) | .any => .ok .BooleanType | _ => .err
  | .FiniteSet es0 b0 =>
    if checkT env b0 && mergeListERes (n + 100) (es0.map fun _ => erase b0) (es0.map (checkE env))
    then .ok (.SetType (erase b0)) else .err
  | .SetAdd s0 el0 =>
    match checkE env s0, checkE env el0 with
    | .ok (.SetType u), .ok tu => if tyEqG (tySize tu + tySize u + 1) tu u then .ok (.SetType u) else .err
    | .ok (.SetType u), .any => .ok (.SetType u) | .any, .ok _ | .any, .any => .any | _, _ => .err
  | .ElementOfSet el0 s0 =>
    match checkE env s0, checkE env el0 with
    | .ok (.SetType u), .ok tu => if tyEqG (tySize tu + tySize u + 1) tu u then .ok .BooleanType else .err
    | .ok (.SetType _), .any => .ok .BooleanType | .any, .ok _ | .any, .any => .any | _, _ => .err
  | .SubsetOf a0 b0 =>
    match mergeERes (n + 100) (checkE env a0) (checkE env b0) with
    | .ok (.SetType _) => .ok .BooleanType | .any => .any | _ => .err
  | .SetIntersection a0 b0 | .SetUnion a0 b0 | .SetDifference a0 b0 =>
    match mergeERes (n + 100) (checkE env a0) (checkE env b0) with
    | .ok (.SetType u) => .ok (.SetType u) | .any => .any | _ => .err
  | .FiniteMap ps0 d0 k0 v0 =>
    if checkT env k0 && checkT env v0 then
      let ek := erase k0; let ev := erase v0
      let okP := ps0.all (fun pr => match pr with
        | .ExprPair a0 b0 =>
          (match checkE env a0 with | .ok ta => tyEqG (tySize ta + tySize ek + 1) ta ek | .any => true | .err => false) &&
          (match checkE env b0 with | .ok tb => tyEqG (tySize tb + tySize ev + 1) tb ev | .any => true | .err => false))
      let okD := match checkE env d0 with | .ok td => tyEqG (tySize td + tySize ev + 1) td ev | .any => true | .err => false
      if okP && okD then .ok (.MapType ek ev) else .err
    else .err
  | .MapApply m0 k0 =>
    match checkE env m0, checkE env k0 with
    | .ok (.MapType ek ev), .ok tk => if tyEqG (tySize tk + tySize ek + 1) tk ek then .ok ev else .err
    | .ok (.MapType _ ev), .any => .ok ev | .any, .ok _ | .any, .any => .any | _, _ => .err
  | .MapUpdated m0 k0 v0 =>
    match checkE env m0, checkE env k0, checkE env v0 with
    | .ok (.MapType ek ev), rk, rv =>
      let okK := match rk with | .ok tk => tyEqG (tySize tk + tySize ek + 1) tk ek | .any => true | .err => false
      let okV := match rv with | .ok tv => tyEqG (tySize tv + tySize ev + 1) tv ev | .any => true | .err => false
      if okK && okV then .ok (.MapType ek ev) else .err
    | .any, .ok _, .ok _ | .any, .any, .ok _ | .any, .ok _, .any | .any, .any, .any => .any | _, _, _ => .err
  | .MapMerge mask0 a0 b0 =>
    match checkE env mask0, mergeERes (n + 100) (checkE env a0) (checkE env b0) with
    | .ok (.SetType sk), .ok (.MapType ek ev) => if tyEqG (tySize sk + tySize ek + 1) sk ek then .ok (.MapType ek ev) else .err
    | .any, .ok (.MapType ek ev) => .ok (.MapType ek ev) | .ok (.SetType _), .any | .any, .any => .any | _, _ => .err
  | .PropAnd as0 | .PropOr as0 =>
    if as0.all (fun a => propResOk (checkE env a)) then .ok .PropType else .err
  | .PropImplies a0 b0 | .PropEquals a0 b0 =>
    if propResOk (checkE env a0) && propResOk (checkE env b0) then .ok .PropType else .err
  | .PropNot a0 => if propResOk (checkE env a0) then .ok .PropType else .err
  | .PropIf c0 t0 f0 =>
    if propResOk (checkE env c0) && propResOk (checkE env t0) && propResOk (checkE env f0)
    then .ok .PropType else .err
  | .ExtEquals a0 b0 =>
    if exprBackwardSafe ctx.backwardSafeFuns env a0 && exprBackwardSafe ctx.backwardSafeFuns env b0 then
      match mergeERes (n + 100) (checkE env a0) (checkE env b0) with
      | .ok T =>
        if firstOrderArgsExt ctx.extSafeSorts ctx.foSorts T &&
           extArgsSafe ctx.extDomFlags ctx.foSorts ctx.backwardSafeFuns (n + tySize T + 20) env T &&
           tpsAllowed tparamsOpt ctx.reqFo ctx.allBoundTps T
        then .ok .PropType else .err
      | .any => .ok .PropType | .err => .err
    else .err
  | .ExtElementOfSet el0 s0 =>
    match checkE env s0, checkE env el0 with
    | .ok (.SetType u), .ok tu =>
      if tyEqG (tySize tu + tySize u + 1) tu u &&
         firstOrderArgsExt ctx.extSafeSorts ctx.foSorts u &&
         extArgsSafe ctx.extDomFlags ctx.foSorts ctx.backwardSafeFuns (n + tySize u + 20) env u &&
         tpsAllowed tparamsOpt ctx.reqFo ctx.allBoundTps u
      then .ok .PropType else .err
    | .ok (.SetType u), .any =>
      if firstOrderArgsExt ctx.extSafeSorts ctx.foSorts u &&
         extArgsSafe ctx.extDomFlags ctx.foSorts ctx.backwardSafeFuns (n + tySize u + 20) env u &&
         tpsAllowed tparamsOpt ctx.reqFo ctx.allBoundTps u
      then .ok .PropType else .err
    | .any, .ok _ | .any, .any => .ok .PropType | _, _ => .err
  | .ExtSubsetOf a0 b0 =>
    match mergeERes (n + 100) (checkE env a0) (checkE env b0) with
    | .ok (.SetType u) =>
      if firstOrderArgsExt ctx.extSafeSorts ctx.foSorts u &&
         extArgsSafe ctx.extDomFlags ctx.foSorts ctx.backwardSafeFuns (n + tySize u + 20) env u &&
         tpsAllowed tparamsOpt ctx.reqFo ctx.allBoundTps u
      then .ok .PropType else .err
    | .any => .ok .PropType | _ => .err
  | _ => .err

mutual
def checkR0Ty (ctx : MatchCtx) (tparamsOpt : Option (List Id)) :
    Nat → List (Id × Ty) → Ty → Bool
  | 0, _, _ => false
  | n + 1, env, t0 =>
    match t0 with
    | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType
    | .StringType | .RoundingModeType | .PropType => true
    | .BVType _ w0 => decide (0 < w0)
    | .FPType e0 s0 => decide (1 ≤ e0 ∧ 2 ≤ s0)
    | .TypeParameter _ => freeTpsBound tparamsOpt ctx.allBoundTps t0
    | .TupleType ts0 => checkR0Tys ctx tparamsOpt n env ts0
    | .SetType u0 => checkR0Ty ctx tparamsOpt n env u0
    | .BagType u0 =>
      noBagKeyTy (lookupSortKey ctx.keySorts) (erase u0) &&
      tpsAllowed tparamsOpt ctx.reqK ctx.allBoundTps u0 &&
      checkR0Ty ctx tparamsOpt n [] u0
    | .MapType k0 v0 => checkR0Ty ctx tparamsOpt n env k0 && checkR0Ty ctx tparamsOpt n env v0
    | .FunctionType ps0 u0 => checkR0Tys ctx tparamsOpt n env ps0 && checkR0Ty ctx tparamsOpt n env u0
    | .ADTType s0 args0 =>
      s0 != ctx.N.bag &&
      match lookup_sort ctx.sorts0 s0, ctx.sortKeyFlags.lookup s0, ctx.sortFoFlags.lookup s0 with
      | .Ok (.Sort _ stps _ _), some kf, some ff =>
        args0.length == stps.length && checkR0Tys ctx tparamsOpt n [] args0 &&
        checkFlaggedTps ctx.keySorts ctx.foSorts ctx.backwardSafeFuns [] kf ff args0 &&
        flaggedReqOk tparamsOpt ctx.reqK ctx.allBoundTps kf args0 &&
        flaggedReqOk tparamsOpt ctx.reqFo ctx.allBoundTps ff args0
      | _, _, _ => false
    | .RefinementType x0 b0 p0 =>
      checkR0Ty ctx tparamsOpt n env b0 && propResOk (checkR0Expr ctx tparamsOpt n ((x0, erase b0) :: env) p0)
    | .PiType ps0 u0 | .SigmaType ps0 u0 =>
      if allNoDup (param_ids ps0) then
        match checkR0Params ctx tparamsOpt n env ps0 with
        | some env' => checkR0Ty ctx tparamsOpt n env' u0
        | none => false
      else false

def checkR0Tys (ctx : MatchCtx) (tparamsOpt : Option (List Id)) (n : Nat)
    (env : List (Id × Ty)) : List Ty → Bool
  | [] => true
  | t0 :: ts0 => checkR0Ty ctx tparamsOpt n env t0 && checkR0Tys ctx tparamsOpt n env ts0

def checkR0Params (ctx : MatchCtx) (tparamsOpt : Option (List Id)) (n : Nat) :
    List (Id × Ty) → List Param → Option (List (Id × Ty))
  | env, [] => some env
  | env, .Param x0 t0 :: ps0 =>
    if checkR0Ty ctx tparamsOpt n env t0 then checkR0Params ctx tparamsOpt n ((x0, erase t0) :: env) ps0
    else none

def checkR0Expr (ctx : MatchCtx) (tparamsOpt : Option (List Id)) :
    Nat → List (Id × Ty) → Expr → ERes
  | 0, _, _ => .err
  | n + 1, env, e0 =>
    let rCore := checkR0Core ctx tparamsOpt n (checkR0Ty ctx tparamsOpt n) (checkR0Params ctx tparamsOpt n)
      (checkR0Expr ctx tparamsOpt n) env e0
    if rCore != .err then rCore
    else checkR0Ops ctx tparamsOpt n (checkR0Ty ctx tparamsOpt n) (checkR0Expr ctx tparamsOpt n) env e0
end

def checkMatchBag (ctx : MatchCtx) (n : Nat)
    (checkT : List (Id × Ty) → Ty → Ty → Bool)
    (checkE : List (Id × Ty) → Expr → Expr → ERes)
    (tparamsOpt : Option (List Id)) (env : List (Id × Ty)) (e0 e1 : Expr)
    (canLowerExtEq : Bool := false) : ERes :=
  match e0 with
  | .FiniteBag ps base0 =>
    let t1? : Option Ty := match e1 with
      | .ADT c [t] _ =>
        if c == ctx.N.leaf || c == ctx.N.elem || c == ctx.N.node then some t else none
      | .IfExpr _ _ (.ADT cn [tn] _) => if cn == ctx.N.node then some tn else none
      | _ => none
    match t1? with
    | some t1 =>
      let elTy := erase base0
      if checkT [] base0 t1 && noBagKeyTy (lookupSortKey ctx.keySorts) elTy &&
         tpsAllowed tparamsOpt ctx.reqK ctx.allBoundTps elTy &&
         finiteBagBackwardSafe env ps then
        let checkR0 := fun k0 => checkR0Expr ctx tparamsOpt (n + exprSize k0 + 20) env k0
        match finiteBagFold n ctx.N (checkE env) checkR0 t1 elTy ps e1 with
        | some _ => .ok (.BagType elTy)
        | none => .err
      else .err
    | none => .err
  | .BagAdd b0 el0 =>
    match e1 with
    | .ADT cn [t1] [.IntegerLiteral 0, b1, .ADT ce [t2] [el1, .IntegerLiteral 1]] =>
      if cn == ctx.N.node && ce == ctx.N.elem && tyEqG (tySize t1 + tySize t2 + 1) t1 t2 then
        match checkE env b0 b1, checkE env el0 el1 with
        | .ok (.BagType u), .ok tu =>
          if noBagKeyTy (lookupSortKey ctx.keySorts) u &&
             tpsAllowed tparamsOpt ctx.reqK ctx.allBoundTps u &&
             tyEqG (tySize tu + tySize u + 1) tu u &&
             tyEqG (tySize t1 + tySize (encTy ctx.N u) + 1) t1 (encTy ctx.N u)
          then .ok (.BagType u) else .err
        | .ok (.BagType u), .any =>
          if noBagKeyTy (lookupSortKey ctx.keySorts) u &&
             tpsAllowed tparamsOpt ctx.reqK ctx.allBoundTps u &&
             tyEqG (tySize t1 + tySize (encTy ctx.N u) + 1) t1 (encTy ctx.N u)
          then .ok (.BagType u) else .err
        | .any, .ok _ | .any, .any => .any
        | _, _ => .err
      else .err
    | _ => .err
  | .MultiplicityInBag el0 b0 =>
    match e1 with
    | .FunctionInvocation gf [t1] [b1, el1] =>
      if gf == ctx.N.get then
        match checkE env b0 b1, checkE env el0 el1 with
        | .ok (.BagType u), .ok tu =>
          if noBagKeyTy (lookupSortKey ctx.keySorts) u &&
             tpsAllowed tparamsOpt ctx.reqK ctx.allBoundTps u &&
             tyEqG (tySize tu + tySize u + 1) tu u &&
             tyEqG (tySize t1 + tySize (encTy ctx.N u) + 1) t1 (encTy ctx.N u)
          then .ok .IntegerType else .err
        | .ok (.BagType u), .any =>
          if noBagKeyTy (lookupSortKey ctx.keySorts) u &&
             tpsAllowed tparamsOpt ctx.reqK ctx.allBoundTps u &&
             tyEqG (tySize t1 + tySize (encTy ctx.N u) + 1) t1 (encTy ctx.N u)
          then .ok .IntegerType else .err
        | .any, .ok _ | .any, .any => .any
        | _, _ => .err
      else .err
    | _ => .err
  | .BagUnion l0 r0 =>
    match e1 with
    | .ADT cn [t1] [.IntegerLiteral 0, l1, r1] =>
      if cn == ctx.N.node then
        match mergeERes (n + 100) (checkE env l0 l1) (checkE env r0 r1) with
        | .ok (.BagType u) =>
          if noBagKeyTy (lookupSortKey ctx.keySorts) u &&
             tpsAllowed tparamsOpt ctx.reqK ctx.allBoundTps u &&
             tyEqG (tySize t1 + tySize (encTy ctx.N u) + 1) t1 (encTy ctx.N u)
          then .ok (.BagType u) else .err
        | .any => .any
        | _ => .err
      else .err
    | _ => .err
  | .BagDifference l0 r0 =>
    match e1 with
    | .ADT cn [t1] [.IntegerLiteral 1, l1, r1] =>
      if cn == ctx.N.node then
        match mergeERes (n + 100) (checkE env l0 l1) (checkE env r0 r1) with
        | .ok (.BagType u) =>
          if noBagKeyTy (lookupSortKey ctx.keySorts) u &&
             tpsAllowed tparamsOpt ctx.reqK ctx.allBoundTps u &&
             tyEqG (tySize t1 + tySize (encTy ctx.N u) + 1) t1 (encTy ctx.N u)
          then .ok (.BagType u) else .err
        | .any => .any
        | _ => .err
      else .err
    | _ => .err
  | .BagIntersection l0 r0 =>
    match e1 with
    | .ADT cn [t1] [.IntegerLiteral 2, l1, r1] =>
      if cn == ctx.N.node then
        match mergeERes (n + 100) (checkE env l0 l1) (checkE env r0 r1) with
        | .ok (.BagType u) =>
          if noBagKeyTy (lookupSortKey ctx.keySorts) u &&
             tpsAllowed tparamsOpt ctx.reqK ctx.allBoundTps u &&
             tyEqG (tySize t1 + tySize (encTy ctx.N u) + 1) t1 (encTy ctx.N u)
          then .ok (.BagType u) else .err
        | .any => .any
        | _ => .err
      else .err
    | _ => .err
  | .Equals l0 r0 =>
    match e1 with
    | .Equals l1 r1 =>
      match mergeERes (n + 100) (checkE env l0 l1) (checkE env r0 r1) with
      | .err => .err
      | _ => .ok .BooleanType
    | .FunctionInvocation eqf [t1] [l1, r1] =>
      if eqf == ctx.eqId then
        match mergeERes (n + 100) (checkE env l0 l1) (checkE env r0 r1) with
        | .ok (.BagType u) =>
          if noBagKeyTy (lookupSortKey ctx.keySorts) u &&
             tpsAllowed tparamsOpt ctx.reqK ctx.allBoundTps u &&
             tyEqG (tySize t1 + tySize (encTy ctx.N u) + 1) t1 (encTy ctx.N u)
          then .ok .BooleanType else .err
        | .any => .ok .BooleanType
        | _ => .err
      else .err
    | _ => .err
  | .ExtEquals l0 r0 =>
    if exprBackwardSafe ctx.backwardSafeFuns env l0 && exprBackwardSafe ctx.backwardSafeFuns env r0 then
      match e1 with
      | .ExtEquals l1 r1 =>
        match mergeERes (n + 100) (checkE env l0 l1) (checkE env r0 r1) with
        | .ok T =>
          if firstOrderArgsExt ctx.extSafeSorts ctx.foSorts T &&
             extArgsSafe ctx.extDomFlags ctx.foSorts ctx.backwardSafeFuns (n + tySize T + 20) env T &&
             tpsAllowed tparamsOpt ctx.reqFo ctx.allBoundTps T
          then .ok .PropType else .err
        | .any => .ok .PropType
        | .err => .err
      | .FunctionInvocation eqf [t1] [l1, r1] =>
        if canLowerExtEq && eqf == ctx.eqId then
          match mergeERes (n + 100) (checkE env l0 l1) (checkE env r0 r1) with
          | .ok (.BagType u) =>
            if noBagKeyTy (lookupSortKey ctx.keySorts) u &&
               tpsAllowed tparamsOpt ctx.reqK ctx.allBoundTps u &&
               tyEqG (tySize t1 + tySize (encTy ctx.N u) + 1) t1 (encTy ctx.N u)
            then .ok .PropType else .err
          | .any => .ok .PropType
          | _ => .err
        else .err
      | _ => .err
    else .err
  | _ => .err

def checkForallParamsSafe (ctx : MatchCtx) (n : Nat) :
    List (Id × Ty) → List Param → Bool
  | _, [] => true
  | env, .Param x t :: rest =>
    firstOrderTy ctx.foSorts t &&
    tyBackwardSafe ctx.backwardSafeFuns (n + tySize t + 20) env t &&
    checkForallParamsSafe ctx n ((x, erase t) :: env) rest

def checkMatchCore (ctx : MatchCtx) (n : Nat)
    (checkT : List (Id × Ty) → Ty → Ty → Bool)
    (checkP : List (Id × Ty) → List Param → List Param → Option (List (Id × Ty)))
    (checkE : List (Id × Ty) → Expr → Expr → ERes)
    (checkEProp : List (Id × Ty) → Expr → Expr → ERes)
    (tparamsOpt : Option (List Id)) (env : List (Id × Ty)) (e0 e1 : Expr) : ERes :=
  match e0, e1 with
  | .Error, .Error => .any
  | .Variable x0, .Variable x1 =>
    if x0 == x1 then match env.lookup x0 with | some T => .ok T | none => .err else .err
  | .IntegerLiteral i0, .IntegerLiteral i1 => if i0 == i1 then .ok .IntegerType else .err
  | .BooleanLiteral b0, .BooleanLiteral b1 => if b0 == b1 then .ok .BooleanType else .err
  | .UnitLiteral, .UnitLiteral => .ok .UnitType
  | .CharLiteral c0, .CharLiteral c1 =>
    if c0 == c1 && decide (0 ≤ c0 ∧ c0 < 65536) then .ok .CharType else .err
  | .FractionLiteral n0 d0, .FractionLiteral n1 d1 =>
    if n0 == n1 && d0 == d1 then .ok .RealType else .err
  | .BVLiteral s0 w0 x0, .BVLiteral s1 w1 x1 =>
    if s0 == s1 && w0 == w1 && x0 == x1 && decide (0 < w0 ∧ 0 ≤ x0 ∧ x0 < pow2 w0)
    then .ok (.BVType s0 w0) else .err
  | .FPLiteral fe0 fs0 x0, .FPLiteral fe1 fs1 x1 =>
    let y := fp_canonical fe0 fs0 x0
    if fe0 == fe1 && fs0 == fs1 && x0 == x1 && decide (1 ≤ fe0 ∧ 2 ≤ fs0) &&
       decide (0 ≤ y ∧ y < pow2 (fe0 + fs0) ∧ y = fp_canonical fe0 fs0 y)
    then .ok (.FPType fe0 fs0) else .err
  | .StringLiteral cs0, .StringLiteral cs1 =>
    if cs0 == cs1 && validCharsG cs0 then .ok .StringType else .err
  | .RoundNearestTiesToEven, .RoundNearestTiesToEven
  | .RoundNearestTiesToAway, .RoundNearestTiesToAway
  | .RoundTowardPositive, .RoundTowardPositive
  | .RoundTowardNegative, .RoundTowardNegative
  | .RoundTowardZero, .RoundTowardZero => .ok .RoundingModeType
  | .Assume p0 b0, .Assume p1 b1 =>
    if boolResOk (checkE env p0 p1) then checkEProp env b0 b1 else .err
  | .PropAssume p0 b0, .PropAssume p1 b1 =>
    if propResOk (checkEProp env p0 p1) then checkEProp env b0 b1 else .err
  | .Let x0 v0 b0, .Let x1 v1 b1 =>
    if x0 == x1 then
      match checkE env v0 v1 with
      | .ok Tv => checkEProp ((x0, Tv) :: env) b0 b1
      | _ => .err
    else .err
  | .IfExpr c0 t0 f0, .IfExpr c1 t1 f1 =>
    if boolResOk (checkE env c0 c1) then mergeERes (n + 100) (checkEProp env t0 t1) (checkEProp env f0 f1) else .err
  | .Lambda ps0 b0, .Lambda ps1 b1 =>
    if allNoDup (param_ids ps0) then
      match checkP env ps0 ps1 with
      | some env' =>
        if ctx.noExt0 || (checkParamsBackwardSafe ctx.backwardSafeFuns n env ps0 && exprBackwardSafe ctx.backwardSafeFuns env' b0) then
          match checkE env' b0 b1 with
          | .ok U => .ok (.FunctionType (ps0.map fun | .Param _ t => erase t) U)
          | _ => .err
        else .err
      | none => .err
    else .err
  | .Application f0 as0, .Application f1 as1 =>
    if as0.length == as1.length then
      let rs := (as0.zip as1).map fun (a0, a1) => checkE env a0 a1
      if rs.any (fun r => r == .err) then .err
      else match checkE env f0 f1 with
      | .ok (.FunctionType psTys U) =>
        if mergeListERes (n + 100) psTys rs then .ok U else .err
      | .any => .any
      | _ => .err
    else .err
  | .Forall ps0 b0, .Forall ps1 b1 =>
    if allNoDup (param_ids ps0) && checkForallParamsSafe ctx n env ps0 &&
       ps0.all (fun p => match p with | .Param _ t => tpsAllowed tparamsOpt ctx.reqFo ctx.allBoundTps t) then
      match checkP env ps0 ps1 with
      | some env' => if propResOk (checkEProp env' b0 b1) then .ok .PropType else .err
      | none => .err
    else .err
  | .FunctionInvocation f0 tps0 as0, .FunctionInvocation f1 tps1 as1 =>
    if f0 == f1 && tps0.length == tps1.length && as0.length == as1.length &&
       (tps0.zip tps1).all (fun (t0, t1) => checkT [] t0 t1) then
      match ctx.funTps.lookup f0, ctx.sigs.lookup f0, ctx.keyParamFlags.lookup f0, ctx.foParamFlags.lookup f0 with
      | some ftps, some (psTys, retTy), some kf, some ff =>
        if tps0.length == ftps.length && psTys.length == as0.length &&
           checkFlaggedTps ctx.keySorts ctx.foSorts ctx.backwardSafeFuns env kf ff tps0 &&
           flaggedReqOk tparamsOpt ctx.reqK ctx.allBoundTps kf tps0 &&
           flaggedReqOk tparamsOpt ctx.reqFo ctx.allBoundTps ff tps0 then
          let σ := ftps.zip (tps0.map erase)
          let instPs := psTys.map (substTyG σ)
          let rs := (as0.zip as1).map fun (a0, a1) => checkE env a0 a1
          if mergeListERes (n + 100) instPs rs then .ok (substTyG σ retTy) else .err
        else .err
      | _, _, _, _ => .err
    else .err
  | .ADT c0 tps0 as0, .ADT c1 tps1 as1 =>
    if c0 == c1 && c0 != ctx.N.node && c0 != ctx.N.elem && c0 != ctx.N.leaf &&
       tps0.length == tps1.length && as0.length == as1.length &&
       (tps0.zip tps1).all (fun (t0, t1) => checkT [] t0 t1) then
      match lookup_ctor ctx.ctors0 c0 with
      | .Ok (.Constructor _ s fs) =>
        match lookup_sort ctx.sorts0 s, ctx.sortKeyFlags.lookup s, ctx.sortFoFlags.lookup s with
        | .Ok (.Sort _ stps _ _), some kf, some ff =>
          if tps0.length == stps.length && fs.length == as0.length &&
             checkFlaggedTps ctx.keySorts ctx.foSorts ctx.backwardSafeFuns env kf ff tps0 &&
             flaggedReqOk tparamsOpt ctx.reqK ctx.allBoundTps kf tps0 &&
             flaggedReqOk tparamsOpt ctx.reqFo ctx.allBoundTps ff tps0 then
            let σ := stps.zip (tps0.map erase)
            let fieldTys := fs.map fun | .Param _ F => substTyG σ (erase F)
            let rs := (as0.zip as1).map fun (a0, a1) => checkE env a0 a1
            if mergeListERes (n + 100) fieldTys rs then .ok (.ADTType s (tps0.map erase)) else .err
          else .err
        | _, _, _ => .err
      | _ => .err
    else .err
  | .IsConstructor a0 c0, .IsConstructor a1 c1 =>
    if c0 == c1 then
      match lookup_ctor ctx.ctors0 c0 with
      | .Ok (.Constructor _ s _) =>
        match checkE env a0 a1 with
        | .ok (.ADTType s' _) => if s == s' then .ok .BooleanType else .err
        | .any => .any
        | _ => .err
      | _ => .err
    else .err
  | .ADTSelector a0 sel0, .ADTSelector a1 sel1 =>
    if sel0 == sel1 then
      match checkE env a0 a1 with
      | .ok (.ADTType s args) =>
        match lookup_sort ctx.sorts0 s with
        | .Ok (.Sort _ stps _ _) =>
          let fieldTys := ctx.ctors0.filterMap fun
            | .Constructor _ csSort fs =>
              if csSort == s then fs.findSome? fun | .Param fn F => if fn == sel0 then some (erase F) else none
              else none
          match fieldTys with
          | F0 :: rest =>
            if rest.all (tyEqG (tySize F0 + 100) F0) && args.length == stps.length then
              .ok (substTyG (stps.zip args) F0)
            else .err
          | [] => .err
        | _ => .err
      | .any => .any
      | _ => .err
    else .err
  | .And as0, .And as1 | .Or as0, .Or as1 =>
    if as0.length == as1.length && (as0.zip as1).all (fun (a0, a1) => boolResOk (checkE env a0 a1))
    then .ok .BooleanType else .err
  | .Implies a0 b0, .Implies a1 b1 =>
    if boolResOk (checkE env a0 a1) && boolResOk (checkE env b0 b1) then .ok .BooleanType else .err
  | .Not a0, .Not a1 =>
    if boolResOk (checkE env a0 a1) then .ok .BooleanType else .err
  | _, _ => .err

def isArithOrBVOrReal : Ty → Bool
  | .IntegerType | .RealType | .BVType _ _ => true
  | _ => false

def isCmpTy : Ty → Bool
  | .IntegerType | .RealType | .CharType | .BVType _ _ => true
  | _ => false

def checkMatchOps (ctx : MatchCtx) (n : Nat)
    (checkT : List (Id × Ty) → Ty → Ty → Bool)
    (checkE : List (Id × Ty) → Expr → Expr → ERes)
    (checkEProp : List (Id × Ty) → Expr → Expr → ERes)
    (tparamsOpt : Option (List Id)) (env : List (Id × Ty)) (e0 e1 : Expr) : ERes :=
  match e0, e1 with
  | .StringConcat a0 b0, .StringConcat a1 b1 =>
    match checkE env a0 a1, checkE env b0 b1 with
    | .ok .StringType, .ok .StringType | .any, .ok .StringType
    | .ok .StringType, .any | .any, .any => .ok .StringType
    | _, _ => .err
  | .SubString a0 b0 c0, .SubString a1 b1 c1 =>
    match checkE env a0 a1, checkE env b0 b1, checkE env c0 c1 with
    | ra, rb, rc =>
      let okA := match ra with | .ok .StringType | .any => true | _ => false
      let okB := match rb with | .ok .IntegerType | .any => true | _ => false
      let okC := match rc with | .ok .IntegerType | .any => true | _ => false
      if okA && okB && okC then .ok .StringType else .err
  | .StringLength a0, .StringLength a1 =>
    match checkE env a0 a1 with | .ok .StringType | .any => .ok .IntegerType | _ => .err
  | .Plus a0 b0, .Plus a1 b1 | .Minus a0 b0, .Minus a1 b1
  | .Times a0 b0, .Times a1 b1 | .Division a0 b0, .Division a1 b1 =>
    match mergeERes n (checkE env a0 a1) (checkE env b0 b1) with
    | .ok T => if isArithOrBVOrReal T then .ok T else .err
    | .any => .any
    | .err => .err
  | .Remainder a0 b0, .Remainder a1 b1 | .Modulo a0 b0, .Modulo a1 b1 =>
    match mergeERes n (checkE env a0 a1) (checkE env b0 b1) with
    | .ok T => match T with | .IntegerType | .BVType _ _ => .ok T | _ => .err
    | .any => .any
    | .err => .err
  | .UMinus a0, .UMinus a1 =>
    match checkE env a0 a1 with
    | .ok T => if isArithOrBVOrReal T then .ok T else .err
    | .any => .any
    | .err => .err
  | .LessThan a0 b0, .LessThan a1 b1 | .GreaterThan a0 b0, .GreaterThan a1 b1
  | .LessEquals a0 b0, .LessEquals a1 b1 | .GreaterEquals a0 b0, .GreaterEquals a1 b1 =>
    match mergeERes n (checkE env a0 a1) (checkE env b0 b1) with
    | .ok T => if isCmpTy T then .ok .BooleanType else .err
    | .any => .any
    | .err => .err
  | .BVNot a0, .BVNot a1 =>
    match checkE env a0 a1 with
    | .ok (.BVType s w) => .ok (.BVType s w)
    | .any => .any
    | _ => .err
  | .BVAnd a0 b0, .BVAnd a1 b1 | .BVOr a0 b0, .BVOr a1 b1 | .BVXor a0 b0, .BVXor a1 b1
  | .BVShiftLeft a0 b0, .BVShiftLeft a1 b1 | .BVAShiftRight a0 b0, .BVAShiftRight a1 b1
  | .BVLShiftRight a0 b0, .BVLShiftRight a1 b1 =>
    match mergeERes n (checkE env a0 a1) (checkE env b0 b1) with
    | .ok (.BVType s w) => .ok (.BVType s w)
    | .any => .any
    | _ => .err
  | .BVNarrowingCast a0 w0, .BVNarrowingCast a1 w1 =>
    if w0 == w1 && decide (0 < w0) then
      match checkE env a0 a1 with | .ok (.BVType s _) => .ok (.BVType s w0) | .any => .any | _ => .err
    else .err
  | .BVWideningCast a0 w0, .BVWideningCast a1 w1 =>
    if w0 == w1 && decide (0 < w0) then
      match checkE env a0 a1 with | .ok (.BVType s _) => .ok (.BVType s w0) | .any => .any | _ => .err
    else .err
  | .BVUnsignedToSigned a0, .BVUnsignedToSigned a1 =>
    match checkE env a0 a1 with | .ok (.BVType false w) => .ok (.BVType true w) | .any => .any | _ => .err
  | .BVSignedToUnsigned a0, .BVSignedToUnsigned a1 =>
    match checkE env a0 a1 with | .ok (.BVType true w) => .ok (.BVType false w) | .any => .any | _ => .err
  | .BVToInt a0, .BVToInt a1 =>
    match checkE env a0 a1 with | .ok (.BVType _ _) | .any => .ok .IntegerType | _ => .err
  | .IntToBV w0 s0 a0, .IntToBV w1 s1 a1 =>
    if w0 == w1 && s0 == s1 && decide (0 < w0) then
      match checkE env a0 a1 with | .ok .IntegerType | .any => .ok (.BVType s0 w0) | _ => .err
    else .err
  | .FPEquals a0 b0, .FPEquals a1 b1 | .FPLessThan a0 b0, .FPLessThan a1 b1
  | .FPGreaterThan a0 b0, .FPGreaterThan a1 b1 | .FPLessEquals a0 b0, .FPLessEquals a1 b1
  | .FPGreaterEquals a0 b0, .FPGreaterEquals a1 b1 =>
    match mergeERes n (checkE env a0 a1) (checkE env b0 b1) with
    | .ok (.FPType _ _) | .any => .ok .BooleanType
    | _ => .err
  | .FPAdd r0 a0 b0, .FPAdd r1 a1 b1 | .FPSub r0 a0 b0, .FPSub r1 a1 b1
  | .FPMul r0 a0 b0, .FPMul r1 a1 b1 | .FPDiv r0 a0 b0, .FPDiv r1 a1 b1 =>
    match checkE env r0 r1, mergeERes n (checkE env a0 a1) (checkE env b0 b1) with
    | .ok .RoundingModeType, .ok (.FPType e s) | .any, .ok (.FPType e s) =>
      if decide (1 ≤ e ∧ 2 ≤ s) then .ok (.FPType e s) else .err
    | .ok .RoundingModeType, .any | .any, .any => .any
    | _, _ => .err
  | .FPUMinus a0, .FPUMinus a1 | .FPAbs a0, .FPAbs a1 =>
    match checkE env a0 a1 with
    | .ok (.FPType e s) => if decide (1 ≤ e ∧ 2 ≤ s) then .ok (.FPType e s) else .err
    | .any => .any
    | _ => .err
  | .FPMax a0 b0, .FPMax a1 b1 | .FPMin a0 b0, .FPMin a1 b1 =>
    match mergeERes n (checkE env a0 a1) (checkE env b0 b1) with
    | .ok (.FPType e s) => if decide (1 ≤ e ∧ 2 ≤ s) then .ok (.FPType e s) else .err
    | .any => .any
    | _ => .err
  | .FPFMA r0 a0 b0 c0, .FPFMA r1 a1 b1 c1 =>
    match checkE env r0 r1, mergeERes n (mergeERes n (checkE env a0 a1) (checkE env b0 b1)) (checkE env c0 c1) with
    | .ok .RoundingModeType, .ok (.FPType e s) | .any, .ok (.FPType e s) =>
      if decide (1 ≤ e ∧ 2 ≤ s) then .ok (.FPType e s) else .err
    | .ok .RoundingModeType, .any | .any, .any => .any
    | _, _ => .err
  | .FPRound r0 a0, .FPRound r1 a1 | .Sqrt r0 a0, .Sqrt r1 a1 =>
    match checkE env r0 r1, checkE env a0 a1 with
    | .ok .RoundingModeType, .ok (.FPType e s) | .any, .ok (.FPType e s) =>
      if decide (1 ≤ e ∧ 2 ≤ s) then .ok (.FPType e s) else .err
    | .ok .RoundingModeType, .any | .any, .any => .any
    | _, _ => .err
  | .FPCast e0 s0 r0 a0, .FPCast e1 s1 r1 a1 =>
    if e0 == e1 && s0 == s1 && decide (1 ≤ e0 ∧ 2 ≤ s0) then
      match checkE env r0 r1, checkE env a0 a1 with
      | .ok .RoundingModeType, .ok _ | .any, .ok _ | .ok .RoundingModeType, .any | .any, .any =>
        .ok (.FPType e0 s0)
      | _, _ => .err
    else .err
  | .FPFromBinary e0 s0 a0, .FPFromBinary e1 s1 a1 =>
    if e0 == e1 && s0 == s1 && decide (1 ≤ e0 ∧ 2 ≤ s0) then
      match checkE env a0 a1 with | .ok (.BVType _ _) | .any => .ok (.FPType e0 s0) | _ => .err
    else .err
  | .FPToBV w0 s0 r0 a0, .FPToBV w1 s1 r1 a1 =>
    if w0 == w1 && s0 == s1 && decide (0 < w0) then
      match checkE env r0 r1, checkE env a0 a1 with
      | .ok .RoundingModeType, .ok (.FPType _ _) | .any, .ok (.FPType _ _)
      | .ok .RoundingModeType, .any | .any, .any => .ok (.BVType s0 w0)
      | _, _ => .err
    else .err
  | .FPToReal a0, .FPToReal a1 =>
    match checkE env a0 a1 with | .ok (.FPType _ _) | .any => .ok .RealType | _ => .err
  | .FPIsZero a0, .FPIsZero a1 | .FPIsInfinite a0, .FPIsInfinite a1 | .FPIsNaN a0, .FPIsNaN a1
  | .FPIsNegative a0, .FPIsNegative a1 | .FPIsPositive a0, .FPIsPositive a1
  | .FPIsNormal a0, .FPIsNormal a1 | .FPIsSubnormal a0, .FPIsSubnormal a1 =>
    match checkE env a0 a1 with | .ok (.FPType _ _) | .any => .ok .BooleanType | _ => .err
  | .Tuple es0, .Tuple es1 =>
    if es0.length == es1.length then
      let rs := (es0.zip es1).map fun (a0, a1) => checkE env a0 a1
      if rs.any (fun r => r == .err) then .err
      else if rs.any (fun r => r == .any) then .any
      else .ok (.TupleType (rs.filterMap fun | .ok t => some t | _ => none))
    else .err
  | .TupleSelect t0 i0, .TupleSelect t1 i1 =>
    if i0 == i1 then
      match checkE env t0 t1 with
      | .ok (.TupleType ts) =>
        if 1 ≤ i0 && i0.toNat ≤ ts.length then
          match ts[i0.toNat - 1]? with | some t => .ok t | none => .any
        else .any
      | .any => .any
      | _ => .err
    else .err
  | .FiniteSet es0 b0, .FiniteSet es1 b1 =>
    if es0.length == es1.length && checkT env b0 b1 then
      let rs := (es0.zip es1).map fun (a0, a1) => checkE env a0 a1
      if mergeListERes n (es0.map fun _ => erase b0) rs then .ok (.SetType (erase b0)) else .err
    else .err
  | .SetAdd s0 el0, .SetAdd s1 el1 =>
    match checkE env s0 s1, checkE env el0 el1 with
    | .ok (.SetType u), .ok tu => if tyEqG (tySize tu + tySize u + 1) tu u then .ok (.SetType u) else .err
    | .ok (.SetType u), .any => .ok (.SetType u)
    | .any, .ok _ | .any, .any => .any
    | _, _ => .err
  | .ElementOfSet el0 s0, .ElementOfSet el1 s1 =>
    match checkE env s0 s1, checkE env el0 el1 with
    | .ok (.SetType u), .ok tu => if tyEqG (tySize tu + tySize u + 1) tu u then .ok .BooleanType else .err
    | .ok (.SetType _), .any => .ok .BooleanType
    | .any, .ok _ | .any, .any => .any
    | _, _ => .err
  | .SubsetOf a0 b0, .SubsetOf a1 b1 =>
    match mergeERes n (checkE env a0 a1) (checkE env b0 b1) with
    | .ok (.SetType _) => .ok .BooleanType
    | .any => .any
    | _ => .err
  | .SetIntersection a0 b0, .SetIntersection a1 b1
  | .SetUnion a0 b0, .SetUnion a1 b1
  | .SetDifference a0 b0, .SetDifference a1 b1 =>
    match mergeERes n (checkE env a0 a1) (checkE env b0 b1) with
    | .ok (.SetType u) => .ok (.SetType u)
    | .any => .any
    | _ => .err
  | .FiniteMap ps0 d0 k0 v0, .FiniteMap ps1 d1 k1 v1 =>
    if ps0.length == ps1.length && checkT env k0 k1 && checkT env v0 v1 then
      let ek := erase k0
      let ev := erase v0
      let okPairs := (ps0.zip ps1).all fun (.ExprPair a0 b0, .ExprPair a1 b1) =>
        (match checkE env a0 a1 with | .ok ta => tyEqG (tySize ta + tySize ek + 1) ta ek | .any => true | .err => false) &&
        (match checkE env b0 b1 with | .ok tb => tyEqG (tySize tb + tySize ev + 1) tb ev | .any => true | .err => false)
      let okDef := match checkE env d0 d1 with | .ok td => tyEqG (tySize td + tySize ev + 1) td ev | .any => true | .err => false
      if okPairs && okDef then .ok (.MapType ek ev) else .err
    else .err
  | .MapApply m0 k0, .MapApply m1 k1 =>
    match checkE env m0 m1, checkE env k0 k1 with
    | .ok (.MapType ek ev), .ok tk => if tyEqG (tySize tk + tySize ek + 1) tk ek then .ok ev else .err
    | .ok (.MapType _ ev), .any => .ok ev
    | .any, .ok _ | .any, .any => .any
    | _, _ => .err
  | .MapUpdated m0 k0 v0, .MapUpdated m1 k1 v1 =>
    match checkE env m0 m1, checkE env k0 k1, checkE env v0 v1 with
    | .ok (.MapType ek ev), rk, rv =>
      let okK := match rk with | .ok tk => tyEqG (tySize tk + tySize ek + 1) tk ek | .any => true | .err => false
      let okV := match rv with | .ok tv => tyEqG (tySize tv + tySize ev + 1) tv ev | .any => true | .err => false
      if okK && okV then .ok (.MapType ek ev) else .err
    | .any, .ok _, .ok _ | .any, .any, .ok _ | .any, .ok _, .any | .any, .any, .any => .any
    | _, _, _ => .err
  | .MapMerge mask0 a0 b0, .MapMerge mask1 a1 b1 =>
    match checkE env mask0 mask1, mergeERes n (checkE env a0 a1) (checkE env b0 b1) with
    | .ok (.SetType sk), .ok (.MapType ek ev) =>
      if tyEqG (tySize sk + tySize ek + 1) sk ek then .ok (.MapType ek ev) else .err
    | .any, .ok (.MapType ek ev) => .ok (.MapType ek ev)
    | .ok (.SetType _), .any | .any, .any => .any
    | _, _ => .err
  | .PropAnd as0, .PropAnd as1 | .PropOr as0, .PropOr as1 =>
    if as0.length == as1.length && (as0.zip as1).all (fun (a0, a1) => propResOk (checkEProp env a0 a1))
    then .ok .PropType else .err
  | .PropImplies a0 b0, .PropImplies a1 b1 | .PropEquals a0 b0, .PropEquals a1 b1 =>
    if propResOk (checkEProp env a0 a1) && propResOk (checkEProp env b0 b1) then .ok .PropType else .err
  | .PropNot a0, .PropNot a1 =>
    if propResOk (checkEProp env a0 a1) then .ok .PropType else .err
  | .PropIf c0 t0 f0, .PropIf c1 t1 f1 =>
    if propResOk (checkEProp env c0 c1) && propResOk (checkEProp env t0 t1) && propResOk (checkEProp env f0 f1)
    then .ok .PropType else .err
  | .ExtElementOfSet el0 s0, .ExtElementOfSet el1 s1 =>
    match checkE env s0 s1, checkE env el0 el1 with
    | .ok (.SetType u), .ok tu =>
      if tyEqG (tySize tu + tySize u + 1) tu u &&
         firstOrderArgsExt ctx.extSafeSorts ctx.foSorts u &&
         extArgsSafe ctx.extDomFlags ctx.foSorts ctx.backwardSafeFuns (n + tySize u + 20) env u &&
         tpsAllowed tparamsOpt ctx.reqFo ctx.allBoundTps u
      then .ok .PropType else .err
    | .ok (.SetType u), .any =>
      if firstOrderArgsExt ctx.extSafeSorts ctx.foSorts u &&
         extArgsSafe ctx.extDomFlags ctx.foSorts ctx.backwardSafeFuns (n + tySize u + 20) env u &&
         tpsAllowed tparamsOpt ctx.reqFo ctx.allBoundTps u
      then .ok .PropType else .err
    | .any, .ok _ | .any, .any => .ok .PropType
    | _, _ => .err
  | .ExtSubsetOf a0 b0, .ExtSubsetOf a1 b1 =>
    match mergeERes n (checkE env a0 a1) (checkE env b0 b1) with
    | .ok (.SetType u) =>
      if firstOrderArgsExt ctx.extSafeSorts ctx.foSorts u &&
         extArgsSafe ctx.extDomFlags ctx.foSorts ctx.backwardSafeFuns (n + tySize u + 20) env u &&
         tpsAllowed tparamsOpt ctx.reqFo ctx.allBoundTps u
      then .ok .PropType else .err
    | .any => .ok .PropType
    | _ => .err
  | _, _ => .err

mutual
def checkMatchTy (ctx : MatchCtx) (tparamsOpt : Option (List Id)) :
    Nat → List (Id × Ty) → Ty → Ty → Bool
  | 0, _, _, _ => false
  | n + 1, env, t0, t1 =>
    match t0, t1 with
    | .IntegerType, .IntegerType | .BooleanType, .BooleanType | .UnitType, .UnitType
    | .CharType, .CharType | .RealType, .RealType | .StringType, .StringType
    | .RoundingModeType, .RoundingModeType | .PropType, .PropType => true
    | .BVType s0 w0, .BVType s1 w1 => s0 == s1 && w0 == w1 && decide (0 < w0)
    | .FPType e0 s0, .FPType e1 s1 => e0 == e1 && s0 == s1 && decide (1 ≤ e0 ∧ 2 ≤ s0)
    | .TypeParameter a0, .TypeParameter a1 =>
      a0 == a1 && freeTpsBound tparamsOpt ctx.allBoundTps t0
    | .TupleType ts0, .TupleType ts1 => checkMatchTys ctx tparamsOpt n env ts0 ts1
    | .SetType u0, .SetType u1 => checkMatchTy ctx tparamsOpt n env u0 u1
    | .BagType u0, .ADTType b [u1] =>
      b == ctx.N.bag && noBagKeyTy (lookupSortKey ctx.keySorts) (erase u0) &&
      tpsAllowed tparamsOpt ctx.reqK ctx.allBoundTps u0 &&
      checkMatchTy ctx tparamsOpt n [] u0 u1
    | .MapType k0 v0, .MapType k1 v1 =>
      checkMatchTy ctx tparamsOpt n env k0 k1 && checkMatchTy ctx tparamsOpt n env v0 v1
    | .FunctionType ps0 u0, .FunctionType ps1 u1 =>
      checkMatchTys ctx tparamsOpt n env ps0 ps1 && checkMatchTy ctx tparamsOpt n env u0 u1
    | .ADTType s0 args0, .ADTType s1 args1 =>
      s0 == s1 && s0 != ctx.N.bag &&
      match lookup_sort ctx.sorts0 s0, ctx.sortKeyFlags.lookup s0, ctx.sortFoFlags.lookup s0 with
      | .Ok (.Sort _ stps _ _), some kf, some ff =>
        args0.length == stps.length && checkMatchTys ctx tparamsOpt n [] args0 args1 &&
        checkFlaggedTps ctx.keySorts ctx.foSorts ctx.backwardSafeFuns [] kf ff args0 &&
        flaggedReqOk tparamsOpt ctx.reqK ctx.allBoundTps kf args0 &&
        flaggedReqOk tparamsOpt ctx.reqFo ctx.allBoundTps ff args0
      | _, _, _ => false
    | .RefinementType x0 b0 p0, .RefinementType x1 b1 p1 =>
      x0 == x1 && checkMatchTy ctx tparamsOpt n env b0 b1 &&
      propResOk (checkMatchExpr ctx tparamsOpt n ((x0, erase b0) :: env) p0 p1)
    | .PiType ps0 u0, .PiType ps1 u1 | .SigmaType ps0 u0, .SigmaType ps1 u1 =>
      if allNoDup (param_ids ps0) then
        match checkMatchParams ctx tparamsOpt n env ps0 ps1 with
        | some env' => checkMatchTy ctx tparamsOpt n env' u0 u1
        | none => false
      else false
    | _, _ => false

def checkMatchTys (ctx : MatchCtx) (tparamsOpt : Option (List Id)) (n : Nat)
    (env : List (Id × Ty)) : List Ty → List Ty → Bool
  | [], [] => true
  | t0 :: ts0, t1 :: ts1 =>
    checkMatchTy ctx tparamsOpt n env t0 t1 && checkMatchTys ctx tparamsOpt n env ts0 ts1
  | _, _ => false

def checkMatchParams (ctx : MatchCtx) (tparamsOpt : Option (List Id)) (n : Nat) :
    List (Id × Ty) → List Param → List Param → Option (List (Id × Ty))
  | env, [], [] => some env
  | env, .Param x0 t0 :: ps0, .Param x1 t1 :: ps1 =>
    if x0 == x1 && checkMatchTy ctx tparamsOpt n env t0 t1 then
      checkMatchParams ctx tparamsOpt n ((x0, erase t0) :: env) ps0 ps1
    else none
  | _, _, _ => none

def checkMatchExprWith (ctx : MatchCtx) (tparamsOpt : Option (List Id)) :
    Nat → List (Id × Ty) → Expr → Expr → Bool → ERes
  | 0, _, _, _, _ => .err
  | n + 1, env, e0, e1, canLowerExtEq =>
    let checkEVal := fun env' a0 a1 => checkMatchExprWith ctx tparamsOpt n env' a0 a1 false
    let checkEProp := fun env' a0 a1 => checkMatchExprWith ctx tparamsOpt n env' a0 a1 canLowerExtEq
    let rBag := checkMatchBag ctx n (checkMatchTy ctx tparamsOpt n) checkEVal tparamsOpt env e0 e1 canLowerExtEq
    if rBag != .err then rBag
    else
      let rCore := checkMatchCore ctx n (checkMatchTy ctx tparamsOpt n) (checkMatchParams ctx tparamsOpt n)
        checkEVal checkEProp tparamsOpt env e0 e1
      if rCore != .err then rCore
      else checkMatchOps ctx n (checkMatchTy ctx tparamsOpt n) checkEVal checkEProp tparamsOpt env e0 e1

def checkMatchExpr (ctx : MatchCtx) (tparamsOpt : Option (List Id))
    (n : Nat) (env : List (Id × Ty)) (e0 e1 : Expr) : ERes :=
  checkMatchExprWith ctx tparamsOpt n env e0 e1 false
end

/-! ### Top-level `generalCheck` -/

def generalCheckFields (N : BagNames) (inv bi eq b1 b2 : Id)
    (funs0 : List FunDef) (sigs0 : List (Id × List Inox.Lowered.LK × Inox.Lowered.LK)) (query0 : List Expr)
    (vars0 : List (Id × Ty)) (ctors0 : List Constructor) (sorts0 : List ADTSort)
    (extEq0 : Bool) (simps0 : List (Expr × List Step)) (funTys0 : List (Id × Ty))
    (unintTys0 : List (Id × List Id × Ty)) (ptps0 : List (Id × List (Option Id) × Option Id))
    (Re : InputRead) : Bool :=
  let R0 : InputRead := {
    funs := funs0, sigs := sigs0, query := query0, vars := vars0,
    ctors := ctors0, sorts := sorts0, extEq := extEq0, simps := simps0,
    funTys := funTys0, interps := [], unintTys := unintTys0, ptps := ptps0
  }
  let sortIds0 := R0.sorts.map fun | .Sort s _ _ _ => s
  let ctorIds0 := R0.ctors.map fun | .Constructor c _ _ => c
  let funIds0 := R0.funs.map fun | .FunDef f _ _ _ => f
  let sortIds1 := Re.sorts.map fun | .Sort s _ _ _ => s
  let ctorIds1 := Re.ctors.map fun | .Constructor c _ _ => c
  let funIds1 := Re.funs.map fun | .FunDef f _ _ _ => f
  let varNames0 := R0.vars.map Prod.fst
  let varNames1 := Re.vars.map Prod.fst
  if !(R0.funTys.isEmpty && Re.funTys.isEmpty && Re.unintTys.isEmpty &&
       allNoDup sortIds0 && allNoDup ctorIds0 && allNoDup funIds0 &&
       allNoDup sortIds1 && allNoDup ctorIds1 && allNoDup funIds1 &&
       allNoDup varNames0 && varNames0 == varNames1 &&
       bagsCheck N inv bi eq b1 b2 Re.program)
  then false
  else
  let sameOpt : Option Id := match lookup_fun Re.funs eq with
    | .Ok (.FunDef _ _ _ (.And (.FunctionInvocation same _ _ :: _))) => some same
    | _ => none
  match sameOpt with
  | none => false
  | some same =>
  let noCollision :=
    !(N.bag ∈ sortIds0) &&
    !(N.node ∈ ctorIds0) && !(N.elem ∈ ctorIds0) && !(N.leaf ∈ ctorIds0) &&
    !(N.get ∈ funIds0) && !(inv ∈ funIds0) && !(eq ∈ funIds0) && !(same ∈ funIds0) &&
    Re.sorts.all (fun sDef => match sDef with
      | .Sort s _ _ _ => s == N.bag || match lookup_sort R0.sorts s with | .Ok _ => true | _ => false) &&
    Re.ctors.all (fun cDef => match cDef with
      | .Constructor c _ _ =>
        c == N.node || c == N.elem || c == N.leaf || match lookup_ctor R0.ctors c with | .Ok _ => true | _ => false) &&
    Re.funs.all (fun fDef => match fDef with
      | .FunDef f _ _ _ =>
        f == N.get || f == inv || f == eq || f == same || match lookup_fun R0.funs f with | .Ok _ => true | _ => false)
  if !noCollision then false
  else if !(Re.extEq == R0.extEq || (!R0.extEq && noExtProgram R0)) then false
  else
  let keySorts := inferKeySorts R0.ctors Re.ctors R0.sorts Re.sorts N.bag
  if !(keySortsCheck R0.ctors Re.ctors R0.sorts Re.sorts N.bag keySorts) then false
  else
  let foSorts := inferFoSorts R0.ctors R0.sorts
  let extSafeSorts := inferExtSafeSorts R0.ctors R0.sorts foSorts
  let extDomFlags := inferExtDomFlags R0.ctors R0.sorts
  let backwardSafeFuns := inferBackwardSafeFuns R0.funs
  let noExt0 := noExtProgram R0
  let foSortsOk := foSorts.all fun s =>
    (match lookup_sort R0.sorts s with | .Ok _ => true | _ => false) &&
    R0.ctors.all fun cDef => match cDef with
      | .Constructor _ csSort fs =>
        csSort != s || fs.all fun p => match p with | .Param _ F => firstOrderTy foSorts F
  let extSafeSortsOk := extSafeSorts.all fun s =>
    match lookup_sort R0.sorts s with
    | .Ok (.Sort _ _ _ (some _)) => true
    | .Ok (.Sort _ _ _ none) =>
      R0.ctors.all fun cDef => match cDef with
        | .Constructor _ csSort fs =>
          csSort != s || fs.all fun p => match p with | .Param _ F => firstOrderArgsExt extSafeSorts foSorts F
    | _ => false
  let extDomOk := extSafeSorts.all fun s =>
    match lookup_sort R0.sorts s with
    | .Ok (.Sort _ _ _ (some _)) =>
      match extDomFlags.lookup s with | none => true | some _ => false
    | .Ok (.Sort _ stps _ none) =>
      match extDomFlags.lookup s with
      | some fl =>
        fl.length == stps.length &&
        R0.ctors.all fun cDef => match cDef with
          | .Constructor _ csSort fs =>
            csSort != s || fs.all fun p => match p with
              | .Param _ F =>
                (collectExtArgDomTpsTy extDomFlags (tySize F + 5) F).all fun a =>
                  a ∈ flaggedList fl stps || !(a ∈ stps)
      | none => false
    | _ => false
  let bwdSafeOk := backwardSafeFuns.all fun f =>
    match lookup_fun R0.funs f with
    | .Ok (.FunDef _ _ ps b) =>
      exprBackwardSafe backwardSafeFuns (ps.map fun x => (x, .IntegerType)) b
    | _ => false
  if !(foSortsOk && extSafeSortsOk && extDomOk && bwdSafeOk) then false
  else
  match inferFunSigs R0 with
  | none => false
  | some sigs =>
  let (kf, skf, ff, sff) := inferKeyAndFoFlags R0 sigs
  let allBound := R0.funs.flatMap (fun fDef => match fDef with | .FunDef _ tps _ _ => tps) ++
    R0.sorts.flatMap (fun sDef => match sDef with | .Sort _ tps _ _ => tps)
  let ctx : MatchCtx := {
    N := N, eqId := eq, ctors0 := R0.ctors, sorts0 := R0.sorts,
    keySorts := keySorts, foSorts := foSorts, extSafeSorts := extSafeSorts,
    extDomFlags := extDomFlags, extEq0 := R0.extEq, noExt0 := noExt0, sigs := sigs,
    funTps := R0.funs.map fun fDef => match fDef with | .FunDef f tps _ _ => (f, tps),
    keyParamFlags := kf, foParamFlags := ff, sortKeyFlags := skf, sortFoFlags := sff,
    backwardSafeFuns := backwardSafeFuns, allBoundTps := allBound
  }
  let flagSubset (fFl sFl : List Bool) : Bool :=
    (fFl.zip sFl).all fun (bf, bs) => !bf || bs
  let sortsOk := R0.sorts.all fun (.Sort s stps inv0 eq0) =>
    allNoDup stps &&
    (match skf.lookup s, sff.lookup s with
     | some skFl, some sfFl =>
       skFl.length == stps.length && sfFl.length == stps.length &&
       (match inv0 with
        | some fi =>
          match lookup_fun R0.funs fi, sigs.lookup fi, kf.lookup fi, ff.lookup fi with
          | .Ok (.FunDef _ ftps [_] _), some ([pTy], rTy), some fkFl, some ffFl =>
            ftps == stps && fkFl.length == ftps.length && ffFl.length == ftps.length &&
            flagSubset fkFl skFl && flagSubset ffFl sfFl &&
            decide (fi ∈ backwardSafeFuns) &&
            tyEqG 100 pTy (.ADTType s (stps.map .TypeParameter)) &&
            (match rTy with | .BooleanType | .PropType => true | _ => false)
          | _, _, _, _ => false
        | none => true) &&
       (match eq0 with
        | some fe =>
          match lookup_fun R0.funs fe, sigs.lookup fe, kf.lookup fe, ff.lookup fe with
          | .Ok (.FunDef _ ftps [_, _] bEq), some ([p0, p1], .BooleanType), some fkFl, some ffFl =>
            ftps == stps && fkFl.length == ftps.length && ffFl.length == ftps.length &&
            flagSubset fkFl skFl && flagSubset ffFl sfFl &&
            decide (fe ∈ backwardSafeFuns) &&
            exprNoPropAssume bEq &&
            tyEqG 100 p0 (.ADTType s (stps.map .TypeParameter)) &&
            tyEqG 100 p1 (.ADTType s (stps.map .TypeParameter)) &&
            (R0.funs.all (fun fDef => match fDef with
              | .FunDef f' _ _ b =>
                exprNoPropAssume b &&
                match lookup_fun Re.funs f' with
                | .Ok (.FunDef _ _ _ b1) => exprNoPropAssume b1
                | _ => false))
          | _, _, _, _ => false
        | none => true)
     | _, _ => false) &&
    (match lookup_sort Re.sorts s with
     | .Ok (.Sort s1 stps1 inv1 eq1) => s1 == s && stps1 == stps && inv1 == inv0 && eq1 == eq0
     | _ => false)
  let ctorsOk := R0.ctors.all fun (.Constructor c s fs0) =>
    allNoDup (fs0.map fun p => match p with | .Param fn _ => fn) &&
    match lookup_sort R0.sorts s, lookup_ctor Re.ctors c, skf.lookup s, sff.lookup s with
    | .Ok (.Sort _ stps _ _), .Ok (.Constructor c1 s1 fs1), some skFl, some sfFl =>
      c1 == c && s1 == s && skFl.length == stps.length && sfFl.length == stps.length &&
      let ctorCtx := { ctx with reqK := flaggedList skFl stps, reqFo := flaggedList sfFl stps }
      let cFuel := fs0.foldl (fun acc p => match p with | .Param _ F => acc + tySize F) 0 +
        fs1.foldl (fun acc p => match p with | .Param _ F => acc + tySize F) 0 + 50
      (checkMatchParams ctorCtx (some stps) cFuel [] fs0 fs1).isSome &&
      checkParamsBackwardSafe backwardSafeFuns cFuel [] fs0 &&
      fs0.all (fun p => match p with
        | .Param _ F =>
          stps.isEmpty || substSafeTy true F || (freeTpsTy F).all (fun a => !(a ∈ stps)))
    | _, _, _, _ => false
  let funsOk := R0.funs.all fun (.FunDef f ftps ps0 b0) =>
    allNoDup ftps && allNoDup ps0 &&
    match lookup_fun Re.funs f, sigs.lookup f, kf.lookup f, ff.lookup f with
    | .Ok (.FunDef f1 ftps1 ps1 b1), some (psTys, retTy), some fkFl, some ffFl =>
      f1 == f && ftps1 == ftps && ps1 == ps0 && psTys.length == ps0.length &&
      fkFl.length == ftps.length && ffFl.length == ftps.length &&
      let funCtx := { ctx with reqK := flaggedList fkFl ftps, reqFo := flaggedList ffFl ftps }
      (retTy :: psTys).all (fun t => checkR0Ty funCtx (some ftps) (tySize t + 20) [] t) &&
      let fuel := exprSize b0 + exprSize b1 + 20
      match checkMatchExpr funCtx (some ftps) fuel (ps0.zip psTys) b0 b1 with
      | .ok T => tyEqG (tySize T + tySize retTy + 1) T retTy
      | .any => true
      | .err => false
    | _, _, _, _ => false
  let varEnv := R0.vars.map fun | (x, T) => (x, erase T)
  let varsOkG := R0.vars.length == Re.vars.length &&
    (R0.vars.zip Re.vars).all fun ((x, T0), (y, T1)) =>
      x == y && firstOrderTy foSorts T0 &&
      checkMatchTy ctx none (tySize T0 + tySize T1 + 20) varEnv T0 T1
  let queryOkG := R0.query.length == Re.query.length &&
    (R0.query.zip Re.query).all fun (q0, q1) =>
      propResOk (checkMatchExprWith ctx none (exprSize q0 + exprSize q1 + 20) varEnv q0 q1 true)
  sortsOk && ctorsOk && funsOk && varsOkG && queryOkG

def generalCheck (N : BagNames) (inv bi eq b1 b2 : Id) (R0 Re : InputRead) : Bool :=
  generalCheckFields N inv bi eq b1 b2
    R0.funs R0.sigs R0.query R0.vars R0.ctors R0.sorts
    R0.extEq R0.simps R0.funTys R0.unintTys R0.ptps Re

theorem generalCheck_interps (N : BagNames) (inv bi eq b1 b2 : Id) (R0 Re : InputRead)
    (is : List Interpretation) :
    generalCheck N inv bi eq b1 b2 { R0 with interps := is } Re =
      generalCheck N inv bi eq b1 b2 R0 Re := by
  cases R0
  rfl

end GeneralChecker




