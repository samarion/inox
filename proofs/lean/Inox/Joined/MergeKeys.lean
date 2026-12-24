/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ValueParts
public import Inox.Joined.KeyCheck
import all Inox.Semantics

@[expose] public section

/-!
# The check of the keys of map merges

The typed relation relates the merges of maps (`MapMerge`) whose keys the semantics compares by
their normal forms only where the type of the keys passes the check of the keys of maps
(`foKeys`). Where it doesn't, the masks of two related merges may list their elements in other
orders, and so the merged maps their entries, which the relation can't relate entry by entry.
`mergeKeysOk` refuses the expressions that come to such a merge, in their lambdas too, whose
bodies `lc` gives the types of the parameters of. See `doc/not-proved.md`.
-/

namespace Inox.Joined
open Inox.Semantics

mutual
/-- The merges of maps that the evaluation of `e` or of its lambdas may come to are of maps whose
type of keys passes `foKeys`; `tc` gives the types of the expressions, `lc` those of the
parameters of lambdas. -/
def mergeKeysOk (cs : List Constructor) (ss : List ADTSort) (tc : List (Id × Ty) → Expr → Option Ty)
    (lc : List Param → List (Id × Ty)) (Γ : List (Id × Ty)) : Expr → Bool
  | .Assume p b => mergeKeysOk cs ss tc lc Γ p && mergeKeysOk cs ss tc lc Γ b
  | .Variable _ => true
  | .Let y v b => mergeKeysOk cs ss tc lc Γ v && match tc Γ v with
    | some U => mergeKeysOk cs ss tc lc ((y, U) :: Γ) b
    | none => mergeKeysOk cs ss tc lc Γ b
  | .Application f as => mergeKeysOk cs ss tc lc Γ f && mergeKeysOkL cs ss tc lc Γ as
  | .Lambda ps b => mergeKeysOk cs ss tc lc (lc ps ++ Γ) b
  | .Forall _ _ => true
  | .UninterpretedCall _ _ as => mergeKeysOkL cs ss tc lc Γ as
  | .FunctionInvocation _ _ as => mergeKeysOkL cs ss tc lc Γ as
  | .IfExpr c a b => mergeKeysOk cs ss tc lc Γ c && mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b
  | .ADT _ _ as => mergeKeysOkL cs ss tc lc Γ as
  | .IsConstructor e _ => mergeKeysOk cs ss tc lc Γ e
  | .ADTSelector e _ => mergeKeysOk cs ss tc lc Γ e
  | .Equals a b => mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b
  | .And es => mergeKeysOkL cs ss tc lc Γ es
  | .Or es => mergeKeysOkL cs ss tc lc Γ es
  | .Implies a b => mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b
  | .Not e => mergeKeysOk cs ss tc lc Γ e
  | .StringConcat a b => mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b
  | .SubString e a b => mergeKeysOk cs ss tc lc Γ e && mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b
  | .StringLength e => mergeKeysOk cs ss tc lc Γ e
  | .Plus a b => mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b
  | .Minus a b => mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b
  | .UMinus e => mergeKeysOk cs ss tc lc Γ e
  | .Times a b => mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b
  | .Division a b => mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b
  | .Remainder a b => mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b
  | .Modulo a b => mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b
  | .LessThan a b => mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b
  | .GreaterThan a b => mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b
  | .LessEquals a b => mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b
  | .GreaterEquals a b => mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b
  | .BVNot e => mergeKeysOk cs ss tc lc Γ e
  | .BVAnd a b => mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b
  | .BVOr a b => mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b
  | .BVXor a b => mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b
  | .BVShiftLeft a b => mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b
  | .BVAShiftRight a b => mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b
  | .BVLShiftRight a b => mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b
  | .BVNarrowingCast e _ => mergeKeysOk cs ss tc lc Γ e
  | .BVWideningCast e _ => mergeKeysOk cs ss tc lc Γ e
  | .BVUnsignedToSigned e => mergeKeysOk cs ss tc lc Γ e
  | .BVSignedToUnsigned e => mergeKeysOk cs ss tc lc Γ e
  | .BVToInt e => mergeKeysOk cs ss tc lc Γ e
  | .IntToBV _ _ e => mergeKeysOk cs ss tc lc Γ e
  | .FPEquals a b => mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b
  | .FPAdd r a b => mergeKeysOk cs ss tc lc Γ r && mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b
  | .FPSub r a b => mergeKeysOk cs ss tc lc Γ r && mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b
  | .FPUMinus e => mergeKeysOk cs ss tc lc Γ e
  | .FPFMA r a b c => mergeKeysOk cs ss tc lc Γ r && mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b && mergeKeysOk cs ss tc lc Γ c
  | .FPMul r a b => mergeKeysOk cs ss tc lc Γ r && mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b
  | .FPDiv r a b => mergeKeysOk cs ss tc lc Γ r && mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b
  | .FPAbs e => mergeKeysOk cs ss tc lc Γ e
  | .FPMax a b => mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b
  | .FPMin a b => mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b
  | .FPRound r e => mergeKeysOk cs ss tc lc Γ r && mergeKeysOk cs ss tc lc Γ e
  | .Sqrt r e => mergeKeysOk cs ss tc lc Γ r && mergeKeysOk cs ss tc lc Γ e
  | .FPCast _ _ r e => mergeKeysOk cs ss tc lc Γ r && mergeKeysOk cs ss tc lc Γ e
  | .FPFromBinary _ _ e => mergeKeysOk cs ss tc lc Γ e
  | .FPToBV _ _ r e => mergeKeysOk cs ss tc lc Γ r && mergeKeysOk cs ss tc lc Γ e
  | .FPToReal e => mergeKeysOk cs ss tc lc Γ e
  | .FPLessThan a b => mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b
  | .FPGreaterThan a b => mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b
  | .FPLessEquals a b => mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b
  | .FPGreaterEquals a b => mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b
  | .FPIsZero e => mergeKeysOk cs ss tc lc Γ e
  | .FPIsInfinite e => mergeKeysOk cs ss tc lc Γ e
  | .FPIsNaN e => mergeKeysOk cs ss tc lc Γ e
  | .FPIsNegative e => mergeKeysOk cs ss tc lc Γ e
  | .FPIsPositive e => mergeKeysOk cs ss tc lc Γ e
  | .FPIsNormal e => mergeKeysOk cs ss tc lc Γ e
  | .FPIsSubnormal e => mergeKeysOk cs ss tc lc Γ e
  | .Tuple es => mergeKeysOkL cs ss tc lc Γ es
  | .TupleSelect e _ => mergeKeysOk cs ss tc lc Γ e
  | .FiniteSet es _ => mergeKeysOkL cs ss tc lc Γ es
  | .SetAdd s e => mergeKeysOk cs ss tc lc Γ s && mergeKeysOk cs ss tc lc Γ e
  | .ElementOfSet e s => mergeKeysOk cs ss tc lc Γ e && mergeKeysOk cs ss tc lc Γ s
  | .SubsetOf a b => mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b
  | .SetIntersection a b => mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b
  | .SetUnion a b => mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b
  | .SetDifference a b => mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b
  | .FiniteBag es _ => mergeKeysOkE cs ss tc lc Γ es
  | .BagAdd b e => mergeKeysOk cs ss tc lc Γ b && mergeKeysOk cs ss tc lc Γ e
  | .MultiplicityInBag e b => mergeKeysOk cs ss tc lc Γ e && mergeKeysOk cs ss tc lc Γ b
  | .BagIntersection a b => mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b
  | .BagUnion a b => mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b
  | .BagDifference a b => mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b
  | .FiniteMap es d _ _ => mergeKeysOkE cs ss tc lc Γ es && mergeKeysOk cs ss tc lc Γ d
  | .MapApply m k => mergeKeysOk cs ss tc lc Γ m && mergeKeysOk cs ss tc lc Γ k
  | .MapUpdated m k v => mergeKeysOk cs ss tc lc Γ m && mergeKeysOk cs ss tc lc Γ k && mergeKeysOk cs ss tc lc Γ v
  | .MapMerge mask m1 m2 => (match tc Γ m2 with
      | some (.MapType K _) => foKeys cs ss K
      | _ => true) && mergeKeysOk cs ss tc lc Γ mask && mergeKeysOk cs ss tc lc Γ m1 && mergeKeysOk cs ss tc lc Γ m2
  | .PropAnd _ => true
  | .PropOr _ => true
  | .PropImplies _ _ => true
  | .PropNot _ => true
  | .PropEquals _ _ => true
  | .PropIf _ _ _ => true
  | .PropAssume _ b => mergeKeysOk cs ss tc lc Γ b
  | .ExtEquals _ _ => true
  | .ExtElementOfSet _ _ => true
  | .ExtSubsetOf _ _ => true
  | _ => true

/-- `mergeKeysOk` of each expression. -/
def mergeKeysOkL (cs : List Constructor) (ss : List ADTSort) (tc : List (Id × Ty) → Expr → Option Ty)
    (lc : List Param → List (Id × Ty)) (Γ : List (Id × Ty)) : List Expr → Bool
  | [] => true
  | e :: es => mergeKeysOk cs ss tc lc Γ e && mergeKeysOkL cs ss tc lc Γ es

/-- `mergeKeysOk` of the expressions of each pair. -/
def mergeKeysOkE (cs : List Constructor) (ss : List ADTSort) (tc : List (Id × Ty) → Expr → Option Ty)
    (lc : List Param → List (Id × Ty)) (Γ : List (Id × Ty)) : List ExprPair → Bool
  | [] => true
  | .ExprPair a b :: es => mergeKeysOk cs ss tc lc Γ a && mergeKeysOk cs ss tc lc Γ b && mergeKeysOkE cs ss tc lc Γ es
end

section
variable {cs : List Constructor} {ss : List ADTSort} {tc : List (Id × Ty) → Expr → Option Ty}
  {lc : List Param → List (Id × Ty)} {Γ : List (Id × Ty)}

theorem mergeKeysOkL_mem : ∀ {es : List Expr} {a : Expr}, mergeKeysOkL cs ss tc lc Γ es = true →
    a ∈ es → mergeKeysOk cs ss tc lc Γ a = true
  | _ :: _, a, h, hm => by
    simp only [mergeKeysOkL, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact mergeKeysOkL_mem h.2 hm

theorem mergeKeysOkE_mem : ∀ {es : List ExprPair} {a b : Expr}, mergeKeysOkE cs ss tc lc Γ es = true →
    ExprPair.ExprPair a b ∈ es → mergeKeysOk cs ss tc lc Γ a = true ∧ mergeKeysOk cs ss tc lc Γ b = true
  | .ExprPair c d :: es, a, b, h, hm => by
    simp only [mergeKeysOkE, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with he | hm
    · cases he; exact h.1
    · exact mergeKeysOkE_mem h.2 hm

/-- `partsOk` and `mergeKeysOk` of an element of a list. -/
theorem partsMergeL_mem {Q : Parts} {es : List Expr} {a : Expr}
    (h : (partsOkL Q tc Γ es && mergeKeysOkL cs ss tc lc Γ es) = true) (ha : a ∈ es) :
    (partsOk Q tc Γ a && mergeKeysOk cs ss tc lc Γ a) = true := by
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨partsOkL_mem h.1 ha, mergeKeysOkL_mem h.2 ha⟩

/-- `partsOk` and `mergeKeysOk` of the expressions of a pair of a list. -/
theorem partsMergeE_mem {Q : Parts} {es : List ExprPair} {a b : Expr}
    (h : (partsOkE Q tc Γ es && mergeKeysOkE cs ss tc lc Γ es) = true) (hm : ExprPair.ExprPair a b ∈ es) :
    (partsOk Q tc Γ a && mergeKeysOk cs ss tc lc Γ a) = true ∧
      (partsOk Q tc Γ b && mergeKeysOk cs ss tc lc Γ b) = true := by
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨⟨(partsOkE_mem h.1 hm).1, (mergeKeysOkE_mem h.2 hm).1⟩,
    ⟨(partsOkE_mem h.1 hm).2, (mergeKeysOkE_mem h.2 hm).2⟩⟩

end

end Inox.Joined
