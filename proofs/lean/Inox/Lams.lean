/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Semantics

/-!
# The lambdas of a program

The lambdas `Lambda ps b` that occur in types, expressions and definitions, at any depth (`exprLams`,
`funLams`, …): the closures of these lambdas are those that a program can build. The lists are
closed under the lambdas of the parameters and bodies of their lambdas (`exprLams_closed`).
-/

namespace Inox.Lams

open Inox.Semantics

mutual
/-- The lambdas of a type, at any depth. -/
def tyLams : Ty → List (List Param × Expr)
  | .IntegerType => []
  | .BooleanType => []
  | .UnitType => []
  | .CharType => []
  | .RealType => []
  | .StringType => []
  | .BVType _ _ => []
  | .FPType _ _ => []
  | .RoundingModeType => []
  | .TypeParameter _ => []
  | .TupleType x0 => tysLams x0
  | .SetType x0 => tyLams x0
  | .BagType x0 => tyLams x0
  | .MapType x0 x1 => tyLams x0 ++ tyLams x1
  | .FunctionType x0 x1 => tysLams x0 ++ tyLams x1
  | .ADTType _ x1 => tysLams x1
  | .RefinementType _ x1 x2 => tyLams x1 ++ exprLams x2
  | .PropType => []
  | .PiType x0 x1 => paramsLams x0 ++ tyLams x1
  | .SigmaType x0 x1 => paramsLams x0 ++ tyLams x1
/-- The lambdas of a list of them. -/
def tysLams : List Ty → List (List Param × Expr)
  | [] => []
  | x :: xs => tyLams x ++ tysLams xs
/-- The lambdas of a parameter, at any depth. -/
def paramLams : Param → List (List Param × Expr)
  | .Param _ x1 => tyLams x1
/-- The lambdas of a list of them. -/
def paramsLams : List Param → List (List Param × Expr)
  | [] => []
  | x :: xs => paramLams x ++ paramsLams xs
/-- The lambdas of an expression, at any depth. -/
def exprLams : Expr → List (List Param × Expr)
  | .Assume x0 x1 => exprLams x0 ++ exprLams x1
  | .Variable _ => []
  | .Let _ x1 x2 => exprLams x1 ++ exprLams x2
  | .Application x0 x1 => exprLams x0 ++ exprsLams x1
  | .Lambda x0 x1 => (x0, x1) :: (paramsLams x0 ++ exprLams x1)
  | .Forall x0 x1 => paramsLams x0 ++ exprLams x1
  | .UninterpretedCall _ x1 x2 => tysLams x1 ++ exprsLams x2
  | .Error => []
  | .FunctionInvocation _ x1 x2 => tysLams x1 ++ exprsLams x2
  | .IfExpr x0 x1 x2 => exprLams x0 ++ exprLams x1 ++ exprLams x2
  | .CharLiteral _ => []
  | .BVLiteral _ _ _ => []
  | .IntegerLiteral _ => []
  | .FractionLiteral _ _ => []
  | .FPLiteral _ _ _ => []
  | .BooleanLiteral _ => []
  | .StringLiteral _ => []
  | .UnitLiteral => []
  | .RoundNearestTiesToEven => []
  | .RoundNearestTiesToAway => []
  | .RoundTowardPositive => []
  | .RoundTowardNegative => []
  | .RoundTowardZero => []
  | .ADT _ x1 x2 => tysLams x1 ++ exprsLams x2
  | .IsConstructor x0 _ => exprLams x0
  | .ADTSelector x0 _ => exprLams x0
  | .Equals x0 x1 => exprLams x0 ++ exprLams x1
  | .And x0 => exprsLams x0
  | .Or x0 => exprsLams x0
  | .Implies x0 x1 => exprLams x0 ++ exprLams x1
  | .Not x0 => exprLams x0
  | .StringConcat x0 x1 => exprLams x0 ++ exprLams x1
  | .SubString x0 x1 x2 => exprLams x0 ++ exprLams x1 ++ exprLams x2
  | .StringLength x0 => exprLams x0
  | .Plus x0 x1 => exprLams x0 ++ exprLams x1
  | .Minus x0 x1 => exprLams x0 ++ exprLams x1
  | .UMinus x0 => exprLams x0
  | .Times x0 x1 => exprLams x0 ++ exprLams x1
  | .Division x0 x1 => exprLams x0 ++ exprLams x1
  | .Remainder x0 x1 => exprLams x0 ++ exprLams x1
  | .Modulo x0 x1 => exprLams x0 ++ exprLams x1
  | .LessThan x0 x1 => exprLams x0 ++ exprLams x1
  | .GreaterThan x0 x1 => exprLams x0 ++ exprLams x1
  | .LessEquals x0 x1 => exprLams x0 ++ exprLams x1
  | .GreaterEquals x0 x1 => exprLams x0 ++ exprLams x1
  | .BVNot x0 => exprLams x0
  | .BVAnd x0 x1 => exprLams x0 ++ exprLams x1
  | .BVOr x0 x1 => exprLams x0 ++ exprLams x1
  | .BVXor x0 x1 => exprLams x0 ++ exprLams x1
  | .BVShiftLeft x0 x1 => exprLams x0 ++ exprLams x1
  | .BVAShiftRight x0 x1 => exprLams x0 ++ exprLams x1
  | .BVLShiftRight x0 x1 => exprLams x0 ++ exprLams x1
  | .BVNarrowingCast x0 _ => exprLams x0
  | .BVWideningCast x0 _ => exprLams x0
  | .BVUnsignedToSigned x0 => exprLams x0
  | .BVSignedToUnsigned x0 => exprLams x0
  | .BVToInt x0 => exprLams x0
  | .IntToBV _ _ x2 => exprLams x2
  | .FPEquals x0 x1 => exprLams x0 ++ exprLams x1
  | .FPAdd x0 x1 x2 => exprLams x0 ++ exprLams x1 ++ exprLams x2
  | .FPSub x0 x1 x2 => exprLams x0 ++ exprLams x1 ++ exprLams x2
  | .FPUMinus x0 => exprLams x0
  | .FPFMA x0 x1 x2 x3 => exprLams x0 ++ exprLams x1 ++ exprLams x2 ++ exprLams x3
  | .FPMul x0 x1 x2 => exprLams x0 ++ exprLams x1 ++ exprLams x2
  | .FPDiv x0 x1 x2 => exprLams x0 ++ exprLams x1 ++ exprLams x2
  | .FPAbs x0 => exprLams x0
  | .FPMax x0 x1 => exprLams x0 ++ exprLams x1
  | .FPMin x0 x1 => exprLams x0 ++ exprLams x1
  | .FPRound x0 x1 => exprLams x0 ++ exprLams x1
  | .Sqrt x0 x1 => exprLams x0 ++ exprLams x1
  | .FPCast _ _ x2 x3 => exprLams x2 ++ exprLams x3
  | .FPFromBinary _ _ x2 => exprLams x2
  | .FPToBV _ _ x2 x3 => exprLams x2 ++ exprLams x3
  | .FPToReal x0 => exprLams x0
  | .FPLessThan x0 x1 => exprLams x0 ++ exprLams x1
  | .FPGreaterThan x0 x1 => exprLams x0 ++ exprLams x1
  | .FPLessEquals x0 x1 => exprLams x0 ++ exprLams x1
  | .FPGreaterEquals x0 x1 => exprLams x0 ++ exprLams x1
  | .FPIsZero x0 => exprLams x0
  | .FPIsInfinite x0 => exprLams x0
  | .FPIsNaN x0 => exprLams x0
  | .FPIsNegative x0 => exprLams x0
  | .FPIsPositive x0 => exprLams x0
  | .FPIsNormal x0 => exprLams x0
  | .FPIsSubnormal x0 => exprLams x0
  | .Tuple x0 => exprsLams x0
  | .TupleSelect x0 _ => exprLams x0
  | .FiniteSet x0 x1 => exprsLams x0 ++ tyLams x1
  | .SetAdd x0 x1 => exprLams x0 ++ exprLams x1
  | .ElementOfSet x0 x1 => exprLams x0 ++ exprLams x1
  | .SubsetOf x0 x1 => exprLams x0 ++ exprLams x1
  | .SetIntersection x0 x1 => exprLams x0 ++ exprLams x1
  | .SetUnion x0 x1 => exprLams x0 ++ exprLams x1
  | .SetDifference x0 x1 => exprLams x0 ++ exprLams x1
  | .FiniteBag x0 x1 => pairsLams x0 ++ tyLams x1
  | .BagAdd x0 x1 => exprLams x0 ++ exprLams x1
  | .MultiplicityInBag x0 x1 => exprLams x0 ++ exprLams x1
  | .BagIntersection x0 x1 => exprLams x0 ++ exprLams x1
  | .BagUnion x0 x1 => exprLams x0 ++ exprLams x1
  | .BagDifference x0 x1 => exprLams x0 ++ exprLams x1
  | .FiniteMap x0 x1 x2 x3 => pairsLams x0 ++ exprLams x1 ++ tyLams x2 ++ tyLams x3
  | .MapApply x0 x1 => exprLams x0 ++ exprLams x1
  | .MapUpdated x0 x1 x2 => exprLams x0 ++ exprLams x1 ++ exprLams x2
  | .MapMerge x0 x1 x2 => exprLams x0 ++ exprLams x1 ++ exprLams x2
  | .PropAnd x0 => exprsLams x0
  | .PropOr x0 => exprsLams x0
  | .PropImplies x0 x1 => exprLams x0 ++ exprLams x1
  | .PropNot x0 => exprLams x0
  | .PropEquals x0 x1 => exprLams x0 ++ exprLams x1
  | .PropIf x0 x1 x2 => exprLams x0 ++ exprLams x1 ++ exprLams x2
  | .PropAssume x0 x1 => exprLams x0 ++ exprLams x1
  | .ExtEquals x0 x1 => exprLams x0 ++ exprLams x1
  | .ExtElementOfSet x0 x1 => exprLams x0 ++ exprLams x1
  | .ExtSubsetOf x0 x1 => exprLams x0 ++ exprLams x1
/-- The lambdas of a list of them. -/
def exprsLams : List Expr → List (List Param × Expr)
  | [] => []
  | x :: xs => exprLams x ++ exprsLams xs
/-- The lambdas of a pair of expressions, at any depth. -/
def pairLams : ExprPair → List (List Param × Expr)
  | .ExprPair x0 x1 => exprLams x0 ++ exprLams x1
/-- The lambdas of a list of them. -/
def pairsLams : List ExprPair → List (List Param × Expr)
  | [] => []
  | x :: xs => pairLams x ++ pairsLams xs
end

/-- A list of lambdas that holds the lambdas of the parameters and of the body of each of its
lambdas. -/
def LamsClosed (l : List (List Param × Expr)) : Prop :=
  ∀ ps b, (ps, b) ∈ l → ∀ x ∈ paramsLams ps ++ exprLams b, x ∈ l

theorem lamsClosed_nil : LamsClosed [] := fun _ _ h => by cases h

theorem lamsClosed_append {l l' : List (List Param × Expr)} (h : LamsClosed l)
    (h' : LamsClosed l') : LamsClosed (l ++ l') := by
  intro ps b hm x hx
  rcases List.mem_append.mp hm with hm | hm
  · exact List.mem_append_left _ (h ps b hm x hx)
  · exact List.mem_append_right _ (h' ps b hm x hx)

theorem lamsClosed_lam {ps : List Param} {b : Expr} (h : LamsClosed (paramsLams ps ++ exprLams b)) :
    LamsClosed ((ps, b) :: (paramsLams ps ++ exprLams b)) := by
  intro qs c hm x hx
  rcases List.mem_cons.mp hm with he | hm
  · simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact List.mem_cons_of_mem _ hx
  · exact List.mem_cons_of_mem _ (h qs c hm x hx)

mutual
theorem tyLams_closed : ∀ x : Ty, LamsClosed (tyLams x)
  | .IntegerType => lamsClosed_nil
  | .BooleanType => lamsClosed_nil
  | .UnitType => lamsClosed_nil
  | .CharType => lamsClosed_nil
  | .RealType => lamsClosed_nil
  | .StringType => lamsClosed_nil
  | .BVType _ _ => lamsClosed_nil
  | .FPType _ _ => lamsClosed_nil
  | .RoundingModeType => lamsClosed_nil
  | .TypeParameter _ => lamsClosed_nil
  | .TupleType x0 => (tysLams_closed x0)
  | .SetType x0 => (tyLams_closed x0)
  | .BagType x0 => (tyLams_closed x0)
  | .MapType x0 x1 => (lamsClosed_append (tyLams_closed x0) (tyLams_closed x1))
  | .FunctionType x0 x1 => (lamsClosed_append (tysLams_closed x0) (tyLams_closed x1))
  | .ADTType _ x1 => (tysLams_closed x1)
  | .RefinementType _ x1 x2 => (lamsClosed_append (tyLams_closed x1) (exprLams_closed x2))
  | .PropType => lamsClosed_nil
  | .PiType x0 x1 => (lamsClosed_append (paramsLams_closed x0) (tyLams_closed x1))
  | .SigmaType x0 x1 => (lamsClosed_append (paramsLams_closed x0) (tyLams_closed x1))
theorem tysLams_closed : ∀ xs : List Ty, LamsClosed (tysLams xs)
  | [] => lamsClosed_nil
  | x :: xs => lamsClosed_append (tyLams_closed x) (tysLams_closed xs)
theorem paramLams_closed : ∀ x : Param, LamsClosed (paramLams x)
  | .Param _ x1 => (tyLams_closed x1)
theorem paramsLams_closed : ∀ xs : List Param, LamsClosed (paramsLams xs)
  | [] => lamsClosed_nil
  | x :: xs => lamsClosed_append (paramLams_closed x) (paramsLams_closed xs)
theorem exprLams_closed : ∀ x : Expr, LamsClosed (exprLams x)
  | .Assume x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .Variable _ => lamsClosed_nil
  | .Let _ x1 x2 => (lamsClosed_append (exprLams_closed x1) (exprLams_closed x2))
  | .Application x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprsLams_closed x1))
  | .Lambda x0 x1 => lamsClosed_lam (lamsClosed_append (paramsLams_closed x0) (exprLams_closed x1))
  | .Forall x0 x1 => (lamsClosed_append (paramsLams_closed x0) (exprLams_closed x1))
  | .UninterpretedCall _ x1 x2 => (lamsClosed_append (tysLams_closed x1) (exprsLams_closed x2))
  | .Error => lamsClosed_nil
  | .FunctionInvocation _ x1 x2 => (lamsClosed_append (tysLams_closed x1) (exprsLams_closed x2))
  | .IfExpr x0 x1 x2 => (lamsClosed_append (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1)) (exprLams_closed x2))
  | .CharLiteral _ => lamsClosed_nil
  | .BVLiteral _ _ _ => lamsClosed_nil
  | .IntegerLiteral _ => lamsClosed_nil
  | .FractionLiteral _ _ => lamsClosed_nil
  | .FPLiteral _ _ _ => lamsClosed_nil
  | .BooleanLiteral _ => lamsClosed_nil
  | .StringLiteral _ => lamsClosed_nil
  | .UnitLiteral => lamsClosed_nil
  | .RoundNearestTiesToEven => lamsClosed_nil
  | .RoundNearestTiesToAway => lamsClosed_nil
  | .RoundTowardPositive => lamsClosed_nil
  | .RoundTowardNegative => lamsClosed_nil
  | .RoundTowardZero => lamsClosed_nil
  | .ADT _ x1 x2 => (lamsClosed_append (tysLams_closed x1) (exprsLams_closed x2))
  | .IsConstructor x0 _ => (exprLams_closed x0)
  | .ADTSelector x0 _ => (exprLams_closed x0)
  | .Equals x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .And x0 => (exprsLams_closed x0)
  | .Or x0 => (exprsLams_closed x0)
  | .Implies x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .Not x0 => (exprLams_closed x0)
  | .StringConcat x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .SubString x0 x1 x2 => (lamsClosed_append (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1)) (exprLams_closed x2))
  | .StringLength x0 => (exprLams_closed x0)
  | .Plus x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .Minus x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .UMinus x0 => (exprLams_closed x0)
  | .Times x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .Division x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .Remainder x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .Modulo x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .LessThan x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .GreaterThan x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .LessEquals x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .GreaterEquals x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .BVNot x0 => (exprLams_closed x0)
  | .BVAnd x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .BVOr x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .BVXor x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .BVShiftLeft x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .BVAShiftRight x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .BVLShiftRight x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .BVNarrowingCast x0 _ => (exprLams_closed x0)
  | .BVWideningCast x0 _ => (exprLams_closed x0)
  | .BVUnsignedToSigned x0 => (exprLams_closed x0)
  | .BVSignedToUnsigned x0 => (exprLams_closed x0)
  | .BVToInt x0 => (exprLams_closed x0)
  | .IntToBV _ _ x2 => (exprLams_closed x2)
  | .FPEquals x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .FPAdd x0 x1 x2 => (lamsClosed_append (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1)) (exprLams_closed x2))
  | .FPSub x0 x1 x2 => (lamsClosed_append (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1)) (exprLams_closed x2))
  | .FPUMinus x0 => (exprLams_closed x0)
  | .FPFMA x0 x1 x2 x3 => (lamsClosed_append (lamsClosed_append (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1)) (exprLams_closed x2)) (exprLams_closed x3))
  | .FPMul x0 x1 x2 => (lamsClosed_append (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1)) (exprLams_closed x2))
  | .FPDiv x0 x1 x2 => (lamsClosed_append (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1)) (exprLams_closed x2))
  | .FPAbs x0 => (exprLams_closed x0)
  | .FPMax x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .FPMin x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .FPRound x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .Sqrt x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .FPCast _ _ x2 x3 => (lamsClosed_append (exprLams_closed x2) (exprLams_closed x3))
  | .FPFromBinary _ _ x2 => (exprLams_closed x2)
  | .FPToBV _ _ x2 x3 => (lamsClosed_append (exprLams_closed x2) (exprLams_closed x3))
  | .FPToReal x0 => (exprLams_closed x0)
  | .FPLessThan x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .FPGreaterThan x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .FPLessEquals x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .FPGreaterEquals x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .FPIsZero x0 => (exprLams_closed x0)
  | .FPIsInfinite x0 => (exprLams_closed x0)
  | .FPIsNaN x0 => (exprLams_closed x0)
  | .FPIsNegative x0 => (exprLams_closed x0)
  | .FPIsPositive x0 => (exprLams_closed x0)
  | .FPIsNormal x0 => (exprLams_closed x0)
  | .FPIsSubnormal x0 => (exprLams_closed x0)
  | .Tuple x0 => (exprsLams_closed x0)
  | .TupleSelect x0 _ => (exprLams_closed x0)
  | .FiniteSet x0 x1 => (lamsClosed_append (exprsLams_closed x0) (tyLams_closed x1))
  | .SetAdd x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .ElementOfSet x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .SubsetOf x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .SetIntersection x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .SetUnion x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .SetDifference x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .FiniteBag x0 x1 => (lamsClosed_append (pairsLams_closed x0) (tyLams_closed x1))
  | .BagAdd x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .MultiplicityInBag x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .BagIntersection x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .BagUnion x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .BagDifference x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .FiniteMap x0 x1 x2 x3 => (lamsClosed_append (lamsClosed_append (lamsClosed_append (pairsLams_closed x0) (exprLams_closed x1)) (tyLams_closed x2)) (tyLams_closed x3))
  | .MapApply x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .MapUpdated x0 x1 x2 => (lamsClosed_append (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1)) (exprLams_closed x2))
  | .MapMerge x0 x1 x2 => (lamsClosed_append (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1)) (exprLams_closed x2))
  | .PropAnd x0 => (exprsLams_closed x0)
  | .PropOr x0 => (exprsLams_closed x0)
  | .PropImplies x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .PropNot x0 => (exprLams_closed x0)
  | .PropEquals x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .PropIf x0 x1 x2 => (lamsClosed_append (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1)) (exprLams_closed x2))
  | .PropAssume x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .ExtEquals x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .ExtElementOfSet x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
  | .ExtSubsetOf x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
theorem exprsLams_closed : ∀ xs : List Expr, LamsClosed (exprsLams xs)
  | [] => lamsClosed_nil
  | x :: xs => lamsClosed_append (exprLams_closed x) (exprsLams_closed xs)
theorem pairLams_closed : ∀ x : ExprPair, LamsClosed (pairLams x)
  | .ExprPair x0 x1 => (lamsClosed_append (exprLams_closed x0) (exprLams_closed x1))
theorem pairsLams_closed : ∀ xs : List ExprPair, LamsClosed (pairsLams xs)
  | [] => lamsClosed_nil
  | x :: xs => lamsClosed_append (pairLams_closed x) (pairsLams_closed xs)
end

/-- The lambdas of a list of lambdas that is closed are those of its lambdas. -/
theorem LamsClosed.sub {l : List (List Param × Expr)} (h : LamsClosed l) {ps : List Param}
    {b : Expr} (hm : (ps, b) ∈ l) : ∀ x ∈ exprLams b, x ∈ l :=
  fun x hx => h ps b hm x (List.mem_append_right _ hx)

theorem lamsClosed_flatMap {α : Type} {f : α → List (List Param × Expr)}
    (h : ∀ a, LamsClosed (f a)) : ∀ l : List α, LamsClosed (l.flatMap f)
  | [] => lamsClosed_nil
  | a :: l => by rw [List.flatMap_cons]; exact lamsClosed_append (h a) (lamsClosed_flatMap h l)

/-- The lambdas of a definition of a function: those of the types of its parameters, of its
result and of its body. -/
def funLams : FunDef → List (List Param × Expr)
  | .FunDef _ _ _ pts r b => tysLams pts ++ tyLams r ++ exprLams b

/-- The lambdas of an interpretation of an uninterpreted function. -/
def interpLams : Interpretation → List (List Param × Expr)
  | .Interpretation _ tps _ b => tysLams tps ++ exprLams b

/-- The lambdas of the types of the fields of a constructor. -/
def ctorLams : Constructor → List (List Param × Expr)
  | .Constructor _ _ fs => paramsLams fs

theorem funLams_closed : ∀ f, LamsClosed (funLams f)
  | .FunDef _ _ _ pts r b =>
    lamsClosed_append (lamsClosed_append (tysLams_closed pts) (tyLams_closed r)) (exprLams_closed b)

theorem interpLams_closed : ∀ i, LamsClosed (interpLams i)
  | .Interpretation _ tps _ b => lamsClosed_append (tysLams_closed tps) (exprLams_closed b)

theorem ctorLams_closed : ∀ c, LamsClosed (ctorLams c)
  | .Constructor _ _ fs => paramsLams_closed fs

end Inox.Lams
