/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Founded

/-!
# Expressions and values without assumptions of propositions

Evaluation reads answers only at `PropAssume`, where guarded evaluation asks whether the assumed
proposition holds. `noAsm S e` says that `e` has no `PropAssume` that its evaluation may come to,
given that the functions and interpretations of the names of `S` have none: no `PropAssume` outside
of propositions, which evaluation captures without evaluating them, the bodies of its lambdas
included, and calls only to names of `S`. `noAsmV S v` says the same of the bodies of the closures
that `v` holds, outside of propositions. `SafeIn S P` says that the bodies of the functions and of
the interpretations of `P` of names of `S` are of `noAsm S`, and `safeFns P` is the greatest such
`S`, computed (`safeIn_safeFns`). Evaluation in such a program, of such an expression, in an
environment of such values, reads no answers and gives such values.

The functions of the program may have assumptions: only those that the closures may call can't.
-/

namespace Inox.Semantics

mutual
/-- `e` has no `PropAssume` that its evaluation may come to. -/
def noAsm (S : Id → Bool) : Expr → Bool
  | .Assume x0 x1 => noAsm S x0 && noAsm S x1
  | .Variable _ => true
  | .Let _ x1 x2 => noAsm S x1 && noAsm S x2
  | .Application x0 x1 => noAsm S x0 && noAsmL S x1
  | .Lambda _ x1 => noAsm S x1
  | .Forall _ _ => true
  | .UninterpretedCall f _ x2 => S f && noAsmL S x2
  | .Error => true
  | .FunctionInvocation f _ x2 => S f && noAsmL S x2
  | .IfExpr x0 x1 x2 => noAsm S x0 && noAsm S x1 && noAsm S x2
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
  | .ADT c _ x2 => S c && noAsmL S x2
  | .IsConstructor x0 _ => noAsm S x0
  | .ADTSelector x0 _ => noAsm S x0
  | .Equals x0 x1 => noAsm S x0 && noAsm S x1
  | .And x0 => noAsmL S x0
  | .Or x0 => noAsmL S x0
  | .Implies x0 x1 => noAsm S x0 && noAsm S x1
  | .Not x0 => noAsm S x0
  | .StringConcat x0 x1 => noAsm S x0 && noAsm S x1
  | .SubString x0 x1 x2 => noAsm S x0 && noAsm S x1 && noAsm S x2
  | .StringLength x0 => noAsm S x0
  | .Plus x0 x1 => noAsm S x0 && noAsm S x1
  | .Minus x0 x1 => noAsm S x0 && noAsm S x1
  | .UMinus x0 => noAsm S x0
  | .Times x0 x1 => noAsm S x0 && noAsm S x1
  | .Division x0 x1 => noAsm S x0 && noAsm S x1
  | .Remainder x0 x1 => noAsm S x0 && noAsm S x1
  | .Modulo x0 x1 => noAsm S x0 && noAsm S x1
  | .LessThan x0 x1 => noAsm S x0 && noAsm S x1
  | .GreaterThan x0 x1 => noAsm S x0 && noAsm S x1
  | .LessEquals x0 x1 => noAsm S x0 && noAsm S x1
  | .GreaterEquals x0 x1 => noAsm S x0 && noAsm S x1
  | .BVNot x0 => noAsm S x0
  | .BVAnd x0 x1 => noAsm S x0 && noAsm S x1
  | .BVOr x0 x1 => noAsm S x0 && noAsm S x1
  | .BVXor x0 x1 => noAsm S x0 && noAsm S x1
  | .BVShiftLeft x0 x1 => noAsm S x0 && noAsm S x1
  | .BVAShiftRight x0 x1 => noAsm S x0 && noAsm S x1
  | .BVLShiftRight x0 x1 => noAsm S x0 && noAsm S x1
  | .BVNarrowingCast x0 _ => noAsm S x0
  | .BVWideningCast x0 _ => noAsm S x0
  | .BVUnsignedToSigned x0 => noAsm S x0
  | .BVSignedToUnsigned x0 => noAsm S x0
  | .BVToInt x0 => noAsm S x0
  | .IntToBV _ _ x2 => noAsm S x2
  | .FPEquals x0 x1 => noAsm S x0 && noAsm S x1
  | .FPAdd x0 x1 x2 => noAsm S x0 && noAsm S x1 && noAsm S x2
  | .FPSub x0 x1 x2 => noAsm S x0 && noAsm S x1 && noAsm S x2
  | .FPUMinus x0 => noAsm S x0
  | .FPFMA x0 x1 x2 x3 => noAsm S x0 && noAsm S x1 && noAsm S x2 && noAsm S x3
  | .FPMul x0 x1 x2 => noAsm S x0 && noAsm S x1 && noAsm S x2
  | .FPDiv x0 x1 x2 => noAsm S x0 && noAsm S x1 && noAsm S x2
  | .FPAbs x0 => noAsm S x0
  | .FPMax x0 x1 => noAsm S x0 && noAsm S x1
  | .FPMin x0 x1 => noAsm S x0 && noAsm S x1
  | .FPRound x0 x1 => noAsm S x0 && noAsm S x1
  | .Sqrt x0 x1 => noAsm S x0 && noAsm S x1
  | .FPCast _ _ x2 x3 => noAsm S x2 && noAsm S x3
  | .FPFromBinary _ _ x2 => noAsm S x2
  | .FPToBV _ _ x2 x3 => noAsm S x2 && noAsm S x3
  | .FPToReal x0 => noAsm S x0
  | .FPLessThan x0 x1 => noAsm S x0 && noAsm S x1
  | .FPGreaterThan x0 x1 => noAsm S x0 && noAsm S x1
  | .FPLessEquals x0 x1 => noAsm S x0 && noAsm S x1
  | .FPGreaterEquals x0 x1 => noAsm S x0 && noAsm S x1
  | .FPIsZero x0 => noAsm S x0
  | .FPIsInfinite x0 => noAsm S x0
  | .FPIsNaN x0 => noAsm S x0
  | .FPIsNegative x0 => noAsm S x0
  | .FPIsPositive x0 => noAsm S x0
  | .FPIsNormal x0 => noAsm S x0
  | .FPIsSubnormal x0 => noAsm S x0
  | .Tuple x0 => noAsmL S x0
  | .TupleSelect x0 _ => noAsm S x0
  | .FiniteSet x0 _ => noAsmL S x0
  | .SetAdd x0 x1 => noAsm S x0 && noAsm S x1
  | .ElementOfSet x0 x1 => noAsm S x0 && noAsm S x1
  | .SubsetOf x0 x1 => noAsm S x0 && noAsm S x1
  | .SetIntersection x0 x1 => noAsm S x0 && noAsm S x1
  | .SetUnion x0 x1 => noAsm S x0 && noAsm S x1
  | .SetDifference x0 x1 => noAsm S x0 && noAsm S x1
  | .FiniteBag x0 _ => noAsmE S x0
  | .BagAdd x0 x1 => noAsm S x0 && noAsm S x1
  | .MultiplicityInBag x0 x1 => noAsm S x0 && noAsm S x1
  | .BagIntersection x0 x1 => noAsm S x0 && noAsm S x1
  | .BagUnion x0 x1 => noAsm S x0 && noAsm S x1
  | .BagDifference x0 x1 => noAsm S x0 && noAsm S x1
  | .FiniteMap x0 x1 _ _ => noAsmE S x0 && noAsm S x1
  | .MapApply x0 x1 => noAsm S x0 && noAsm S x1
  | .MapUpdated x0 x1 x2 => noAsm S x0 && noAsm S x1 && noAsm S x2
  | .MapMerge x0 x1 x2 => noAsm S x0 && noAsm S x1 && noAsm S x2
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

/-- `noAsm S` of each expression. -/
def noAsmL (S : Id → Bool) : List Expr → Bool
  | [] => true
  | e :: es => noAsm S e && noAsmL S es

/-- `noAsm S` of each key and value. -/
def noAsmE (S : Id → Bool) : List ExprPair → Bool
  | [] => true
  | .ExprPair a b :: es => noAsm S a && noAsm S b && noAsmE S es
end

mutual
/-- The closures that `v` holds outside of propositions have bodies of `noAsm S`, and bind the
variables that their bodies capture (`noAsmFree S`: the first binding of each variable free in the
body other than the parameters) to values of `noAsmV S`, or
have bodies that are literals or errors (`inert_expr`), which read nothing: the semantics admits
these whatever they capture. Only the captured variables count, so that equivalent closures are
alike. -/
def noAsmV (S : Id → Bool) : Value → Bool
  | .TupleV xs => noAsmVs S xs
  | .ClosureV ps b (.Env _ bs) => inert_expr b || (noAsm S b && noAsmFree S b (param_ids ps) bs)
  | .SetV _ xs => noAsmVs S xs
  | .BagV _ xs => noAsmBag S xs
  | .MapV _ _ xs d => noAsmMap S xs && noAsmV S d
  | .ADTV _ _ xs => noAsmVs S xs
  | _ => true

/-- `noAsmV S` of each value. -/
def noAsmVs (S : Id → Bool) : List Value → Bool
  | [] => true
  | v :: vs => noAsmV S v && noAsmVs S vs

/-- `noAsmV S` of the values of the bindings. -/
def noAsmBs (S : Id → Bool) : List Binding → Bool
  | [] => true
  | .Binding _ v :: bs => noAsmV S v && noAsmBs S bs

/-- `noAsmV S` of the values of the bindings that `trim_vars e seen` keeps: of the variables free in
`e`, the first binding of each that isn't of `seen`. -/
def noAsmFree (S : Id → Bool) (e : Expr) (seen : List Id) : List Binding → Bool
  | [] => true
  | .Binding y v :: bs =>
    (if occurs_free y e = true ∧ ¬mem_id y seen = true then noAsmV S v else true) &&
      noAsmFree S e (y :: seen) bs

/-- `noAsmV S` of the elements of the entries. -/
def noAsmBag (S : Id → Bool) : List BagEntry → Bool
  | [] => true
  | .BagEntry v _ :: xs => noAsmV S v && noAsmBag S xs

/-- `noAsmV S` of the keys and values of the entries. -/
def noAsmMap (S : Id → Bool) : List MapEntry → Bool
  | [] => true
  | .MapEntry k v :: xs => noAsmV S k && noAsmV S v && noAsmMap S xs
end

/-- The values of the variables of the environment are of `noAsmV S`. -/
def noAsmEnv (S : Id → Bool) : Env → Bool
  | .Env _ bs => noAsmBs S bs

/-- The invariant of the sort `s`, if it has one, is of a name of `S`. -/
def invOk (S : Id → Bool) (ss : List ADTSort) (s : Id) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort _ _ (some i) _) => S i
  | _ => true

/-- The bodies of the functions and of the interpretations of `P` of names of `S` are of `noAsm S`,
and the invariants of the sorts of the constructors of names of `S` are of names of `S`. -/
def safeOk (S : Id → Bool) : Program → Bool
  | .Program fs cs ss is _ _ =>
    fs.all (fun | .FunDef f _ _ _ _ b => !S f || noAsm S b) &&
      is.all (fun | .Interpretation f _ _ b => !S f || noAsm S b) &&
      cs.all (fun | .Constructor c s _ => !S c || invOk S ss s)

/-- The bodies of the functions and of the interpretations of `P` of names of `S` are of `noAsm S`,
and so are the invariants of the constructors of names of `S`: evaluation in `P` of an expression of
`noAsm S` comes to no `PropAssume`. -/
abbrev SafeIn (S : Id → Bool) (P : Program) : Prop := safeOk S P = true

/-- The names of the functions, of the interpretations and of the constructors of the program. -/
def progNames : Program → List Id
  | .Program fs cs _ is _ _ =>
    fs.map (fun | .FunDef f _ _ _ _ _ => f) ++ is.map (fun | .Interpretation f _ _ _ => f) ++
      cs.map (fun | .Constructor c _ _ => c)

/-- The names of `S` whose functions and interpretations have bodies of `noAsm` given `S`, and
whose constructors have invariants of names of `S`. -/
def safeStep (P : Program) (S : List Id) : List Id :=
  match P with
  | .Program fs cs ss is _ _ =>
    S.filter fun g =>
      fs.all (fun | .FunDef f _ _ _ _ b => f != g || noAsm (S.contains ·) b) &&
        is.all (fun | .Interpretation f _ _ b => f != g || noAsm (S.contains ·) b) &&
        cs.all (fun | .Constructor c s _ => c != g || invOk (S.contains ·) ss s)

/-- Removes, `k` times, the names whose bodies aren't of `noAsm` given the others. -/
def safeIter (P : Program) : Nat → List Id → List Id
  | 0, S => S
  | k + 1, S => safeIter P k (safeStep P S)

/-- The functions, interpretations and constructors whose evaluation comes to no `PropAssume`:
those that call only such functions, the greatest such set, computed from all names, and
checked. -/
def safeFns (P : Program) : List Id :=
  let S := safeIter P ((progNames P).length + 1) (progNames P)
  if safeOk (S.contains ·) P then S else []

theorem safeOk_nil : ∀ P : Program, safeOk (([] : List Id).contains ·) P = true
  | .Program fs cs _ is _ _ => by simp [safeOk]

/-- `safeFns P` is safe in `P`. -/
theorem safeIn_safeFns (P : Program) : SafeIn ((safeFns P).contains ·) P := by
  unfold SafeIn safeFns
  simp only
  split
  · assumption
  · exact safeOk_nil P

/-- No function, interpretation or invariant of the program has a `PropAssume` that its evaluation
may come to: the simple check, where every name is safe. -/
def noAsmProg (P : Program) : Bool := safeOk (fun _ => true) P

/-- `noAsmFree S` is `noAsmBs S` of what `trim_vars` keeps. -/
theorem noAsmFree_eq (S : Id → Bool) (e : Expr) : ∀ (seen : List Id) (bs : List Binding),
    noAsmFree S e seen bs = noAsmBs S (trim_vars e seen bs)
  | _, [] => by simp [noAsmFree, trim_vars, noAsmBs]
  | seen, .Binding y v :: bs => by
    rw [noAsmFree, trim_vars, noAsmFree_eq S e (y :: seen) bs]
    split <;> simp [noAsmBs, *]

end Inox.Semantics
