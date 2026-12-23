/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Founded

/-!
# Expressions and values without assumptions of propositions

Evaluation reads answers only at `PropAssume`, where guarded evaluation asks whether the assumed
proposition holds. `noAsm e` says that `e` has no `PropAssume` that its evaluation may come to: none
outside of propositions, which evaluation captures without evaluating them, the bodies of its
lambdas included. `noAsmV v` says the same of the bodies of the closures that `v` holds, outside of
propositions, and `NoAsmProg P` of the bodies of the functions and of the interpretations of `P`.
Evaluation in such a program, of such an expression, in an environment of such values, reads no
answers and gives such values.
-/

namespace Inox.Semantics

mutual
/-- `e` has no `PropAssume` that its evaluation may come to. -/
def noAsm : Expr → Bool
  | .Assume x0 x1 => noAsm x0 && noAsm x1
  | .Variable _ => true
  | .Let _ x1 x2 => noAsm x1 && noAsm x2
  | .Application x0 x1 => noAsm x0 && noAsmL x1
  | .Lambda _ x1 => noAsm x1
  | .Forall _ _ => true
  | .UninterpretedCall _ _ x2 => noAsmL x2
  | .Error => true
  | .FunctionInvocation _ _ x2 => noAsmL x2
  | .IfExpr x0 x1 x2 => noAsm x0 && noAsm x1 && noAsm x2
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
  | .ADT _ _ x2 => noAsmL x2
  | .IsConstructor x0 _ => noAsm x0
  | .ADTSelector x0 _ => noAsm x0
  | .Equals x0 x1 => noAsm x0 && noAsm x1
  | .And x0 => noAsmL x0
  | .Or x0 => noAsmL x0
  | .Implies x0 x1 => noAsm x0 && noAsm x1
  | .Not x0 => noAsm x0
  | .StringConcat x0 x1 => noAsm x0 && noAsm x1
  | .SubString x0 x1 x2 => noAsm x0 && noAsm x1 && noAsm x2
  | .StringLength x0 => noAsm x0
  | .Plus x0 x1 => noAsm x0 && noAsm x1
  | .Minus x0 x1 => noAsm x0 && noAsm x1
  | .UMinus x0 => noAsm x0
  | .Times x0 x1 => noAsm x0 && noAsm x1
  | .Division x0 x1 => noAsm x0 && noAsm x1
  | .Remainder x0 x1 => noAsm x0 && noAsm x1
  | .Modulo x0 x1 => noAsm x0 && noAsm x1
  | .LessThan x0 x1 => noAsm x0 && noAsm x1
  | .GreaterThan x0 x1 => noAsm x0 && noAsm x1
  | .LessEquals x0 x1 => noAsm x0 && noAsm x1
  | .GreaterEquals x0 x1 => noAsm x0 && noAsm x1
  | .BVNot x0 => noAsm x0
  | .BVAnd x0 x1 => noAsm x0 && noAsm x1
  | .BVOr x0 x1 => noAsm x0 && noAsm x1
  | .BVXor x0 x1 => noAsm x0 && noAsm x1
  | .BVShiftLeft x0 x1 => noAsm x0 && noAsm x1
  | .BVAShiftRight x0 x1 => noAsm x0 && noAsm x1
  | .BVLShiftRight x0 x1 => noAsm x0 && noAsm x1
  | .BVNarrowingCast x0 _ => noAsm x0
  | .BVWideningCast x0 _ => noAsm x0
  | .BVUnsignedToSigned x0 => noAsm x0
  | .BVSignedToUnsigned x0 => noAsm x0
  | .BVToInt x0 => noAsm x0
  | .IntToBV _ _ x2 => noAsm x2
  | .FPEquals x0 x1 => noAsm x0 && noAsm x1
  | .FPAdd x0 x1 x2 => noAsm x0 && noAsm x1 && noAsm x2
  | .FPSub x0 x1 x2 => noAsm x0 && noAsm x1 && noAsm x2
  | .FPUMinus x0 => noAsm x0
  | .FPFMA x0 x1 x2 x3 => noAsm x0 && noAsm x1 && noAsm x2 && noAsm x3
  | .FPMul x0 x1 x2 => noAsm x0 && noAsm x1 && noAsm x2
  | .FPDiv x0 x1 x2 => noAsm x0 && noAsm x1 && noAsm x2
  | .FPAbs x0 => noAsm x0
  | .FPMax x0 x1 => noAsm x0 && noAsm x1
  | .FPMin x0 x1 => noAsm x0 && noAsm x1
  | .FPRound x0 x1 => noAsm x0 && noAsm x1
  | .Sqrt x0 x1 => noAsm x0 && noAsm x1
  | .FPCast _ _ x2 x3 => noAsm x2 && noAsm x3
  | .FPFromBinary _ _ x2 => noAsm x2
  | .FPToBV _ _ x2 x3 => noAsm x2 && noAsm x3
  | .FPToReal x0 => noAsm x0
  | .FPLessThan x0 x1 => noAsm x0 && noAsm x1
  | .FPGreaterThan x0 x1 => noAsm x0 && noAsm x1
  | .FPLessEquals x0 x1 => noAsm x0 && noAsm x1
  | .FPGreaterEquals x0 x1 => noAsm x0 && noAsm x1
  | .FPIsZero x0 => noAsm x0
  | .FPIsInfinite x0 => noAsm x0
  | .FPIsNaN x0 => noAsm x0
  | .FPIsNegative x0 => noAsm x0
  | .FPIsPositive x0 => noAsm x0
  | .FPIsNormal x0 => noAsm x0
  | .FPIsSubnormal x0 => noAsm x0
  | .Tuple x0 => noAsmL x0
  | .TupleSelect x0 _ => noAsm x0
  | .FiniteSet x0 _ => noAsmL x0
  | .SetAdd x0 x1 => noAsm x0 && noAsm x1
  | .ElementOfSet x0 x1 => noAsm x0 && noAsm x1
  | .SubsetOf x0 x1 => noAsm x0 && noAsm x1
  | .SetIntersection x0 x1 => noAsm x0 && noAsm x1
  | .SetUnion x0 x1 => noAsm x0 && noAsm x1
  | .SetDifference x0 x1 => noAsm x0 && noAsm x1
  | .FiniteBag x0 _ => noAsmE x0
  | .BagAdd x0 x1 => noAsm x0 && noAsm x1
  | .MultiplicityInBag x0 x1 => noAsm x0 && noAsm x1
  | .BagIntersection x0 x1 => noAsm x0 && noAsm x1
  | .BagUnion x0 x1 => noAsm x0 && noAsm x1
  | .BagDifference x0 x1 => noAsm x0 && noAsm x1
  | .FiniteMap x0 x1 _ _ => noAsmE x0 && noAsm x1
  | .MapApply x0 x1 => noAsm x0 && noAsm x1
  | .MapUpdated x0 x1 x2 => noAsm x0 && noAsm x1 && noAsm x2
  | .MapMerge x0 x1 x2 => noAsm x0 && noAsm x1 && noAsm x2
  | .PropAnd _ => true
  | .PropOr _ => true
  | .PropImplies _ _ => true
  | .PropNot _ => true
  | .PropEquals _ _ => true
  | .PropIf _ _ _ => true
  | .PropAssume _ _ => false
  | .ExtEquals _ _ => true
  | .ExtElementOfSet _ _ => true
  | .ExtSubsetOf _ _ => true

/-- `noAsm` of each expression. -/
def noAsmL : List Expr → Bool
  | [] => true
  | e :: es => noAsm e && noAsmL es

/-- `noAsm` of each key and value. -/
def noAsmE : List ExprPair → Bool
  | [] => true
  | .ExprPair a b :: es => noAsm a && noAsm b && noAsmE es
end

mutual
/-- The closures that `v` holds outside of propositions have bodies of `noAsm`, and bind the
variables that their bodies capture (`noAsmFree`: the first binding of each variable free in the
body other than the parameters) to values of `noAsmV`, or
have bodies that are literals or errors (`inert_expr`), which read nothing: the semantics admits
these whatever they capture. Only the captured variables count, so that equivalent closures are
alike. -/
def noAsmV : Value → Bool
  | .TupleV xs => noAsmVs xs
  | .ClosureV ps b (.Env _ bs) => inert_expr b || (noAsm b && noAsmFree b (param_ids ps) bs)
  | .SetV _ xs => noAsmVs xs
  | .BagV _ xs => noAsmBag xs
  | .MapV _ _ xs d => noAsmMap xs && noAsmV d
  | .ADTV _ _ xs => noAsmVs xs
  | _ => true

/-- `noAsmV` of each value. -/
def noAsmVs : List Value → Bool
  | [] => true
  | v :: vs => noAsmV v && noAsmVs vs

/-- `noAsmV` of the values of the bindings. -/
def noAsmBs : List Binding → Bool
  | [] => true
  | .Binding _ v :: bs => noAsmV v && noAsmBs bs

/-- `noAsmV` of the values of the bindings that `trim_vars e seen` keeps: of the variables free in
`e`, the first binding of each that isn't of `seen`. -/
def noAsmFree (e : Expr) (seen : List Id) : List Binding → Bool
  | [] => true
  | .Binding y v :: bs =>
    (if occurs_free y e = true ∧ ¬mem_id y seen = true then noAsmV v else true) &&
      noAsmFree e (y :: seen) bs

/-- `noAsmV` of the elements of the entries. -/
def noAsmBag : List BagEntry → Bool
  | [] => true
  | .BagEntry v _ :: xs => noAsmV v && noAsmBag xs

/-- `noAsmV` of the keys and values of the entries. -/
def noAsmMap : List MapEntry → Bool
  | [] => true
  | .MapEntry k v :: xs => noAsmV k && noAsmV v && noAsmMap xs
end

/-- The values of the variables of the environment are of `noAsmV`. -/
def noAsmEnv : Env → Bool
  | .Env _ bs => noAsmBs bs

/-- The bodies of the functions and of the interpretations of the program are of `noAsm`. -/
def noAsmProg : Program → Bool
  | .Program fs _ _ is _ _ =>
    fs.all (fun | .FunDef _ _ _ _ _ b => noAsm b) && is.all (fun | .Interpretation _ _ _ b => noAsm b)

/-- `noAsmFree` is `noAsmBs` of what `trim_vars` keeps. -/
theorem noAsmFree_eq (e : Expr) : ∀ (seen : List Id) (bs : List Binding),
    noAsmFree e seen bs = noAsmBs (trim_vars e seen bs)
  | _, [] => by simp [noAsmFree, trim_vars, noAsmBs]
  | seen, .Binding y v :: bs => by
    rw [noAsmFree, trim_vars, noAsmFree_eq e (y :: seen) bs]
    split <;> simp [noAsmBs, *]

end Inox.Semantics
