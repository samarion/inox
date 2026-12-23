/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Tidy

/-!
# Dropping the keys of multiplicity 0 from the encoder's trees

The encoder's trees keep the keys of their operands: the intersection of `{1 ↦ 1}` and `{2 ↦ 1}` is
`Node(2, Elem(1, 1), Elem(2, 1))`, whose keys have the multiplicity 0. The function `drop`, which the checker adds to
the encoded program as interpretations of uninterpreted functions, gives a tree of the same multiplicities whose keys
all have positive ones (`SumTree`): `walk r s acc` goes through the keys of the subtree `s` of `r`, and adds to `acc`
each key of a positive multiplicity in `r` that `acc` doesn't have yet, with that multiplicity.

The variables are those of the encoder's function `get`: `b` the whole tree, `x` the subtree, `v1` the accumulator,
`v2` the multiplicity of a key. `drop` takes and gives encodings of bags, which wrap trees.
-/

namespace Inox.Bags
open Inox.Semantics

/-- The encoder's datatype of trees of elements of the type `T`. -/
def treeTy (N : Names) (T : Ty) : Ty := .ADTType N.bag [T]

/-- The body of `walk` at the type of elements `T`, which `walk` names. -/
def walkBody (N : Names) (walk : Id) (T : Ty) : Expr :=
  let r := Expr.Variable N.b
  let s := Expr.Variable N.x
  let acc := Expr.Variable N.v1
  let m := Expr.Variable N.v2
  let key := Expr.ADTSelector s N.key
  .IfExpr (.IsConstructor s N.node)
    (.UninterpretedCall walk [T] [r, .ADTSelector s N.right,
      .UninterpretedCall walk [T] [r, .ADTSelector s N.left, acc]])
    (.IfExpr (.IsConstructor s N.elem)
      (.Let N.v2 (.FunctionInvocation N.get [T] [key, r])
        (.IfExpr (.And [.LessThan (.IntegerLiteral 0) m,
            .Equals (.FunctionInvocation N.get [T] [key, acc]) (.IntegerLiteral 0)])
          (.ADT N.node [T] [.IntegerLiteral 0, .ADT N.elem [T] [key, m], acc])
          acc))
      acc)

/-- The body of `drop` at the type of elements `T`, on the encoding of a bag, which wraps a tree: the wrapped walk of
the whole tree from the empty tree. -/
def dropBody (N : Names) (walk : Id) (T : Ty) : Expr :=
  let t := Expr.ADTSelector (.Variable N.b) N.tree
  .ADT N.wrap [T] [.UninterpretedCall walk [T] [t, t, .ADT N.leaf [T] []]]

/-- The interpretations of `walk` and `drop` at the types of elements `Ts`. -/
def dropInterps (N : Names) (walk drop : Id) (Ts : List Ty) : List Interpretation :=
  Ts.flatMap fun T =>
    [.Interpretation walk [T] [N.b, N.x, N.v1] [treeTy N T, treeTy N T, treeTy N T] (treeTy N T)
      (walkBody N walk T),
     .Interpretation drop [T] [N.b] [.ADTType N.wbag [T]] (.ADTType N.wbag [T]) (dropBody N walk T)]

end Inox.Bags
