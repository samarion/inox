# Pairs of an operation and a type that the 293 inputs do not have

Inox from `cbc21e848` with cvc5 1.4.2 made the certificates. The checker is `inox-solution-f22b980d2`, run as `inox-solution --remaining --links FILE`. The script is `proofs/lean/features/features.py` on branch `input-coverage`.

No script got `sat`, so no wrong answer of Inox was found.

| Outcome | Scripts |
|---|---|
| accepted | 1,690 |
| refused | 1,020 |
| covered | 510 |
| no answer | 158 |
| rejected by the parser | 2 |
| not the pair | 2 |

"covered" means that the 293 inputs have the pair already, so it was not run. A script is one pair under one `function-equality` mode.

Of the accepted scripts, 395 are accepted because a constraint simplifies to false. For those the term is only checked through the simplification, not through the clauses.

Of the 1,020 refusals, 455 are also refused for a bare variable of the same type, so the type is the obstacle. 238 are refused although the bare variable is accepted, so the operation is: Forall (124), Lambda (54), Let (33), FunctionInvocation (12), FiniteBag (12), FiniteSet (3). The other 327 have no run of the bare variable to compare with.

| Outcome | Reason | Scripts | Operations | Types |
|---|---|---|---|---|
| refused | the input isn't read: the variable N is of a sort that isn't read | 457 | Let 61, IfExpr 61, Assume 61, Error 60, ... | Pi 437, Ref 20 |
| refused | the input isn't read: a constraint applies the observer `g` to a value of the type | 142 | Let 19, Assume 19, IfExpr 17, FunctionInvocation 16, ... | Fn 51, Pi 39, Map 21, Tuple 9, ... |
| refused | the input is not linked with the query | 124 | Forall 47, Lambda 30, Let 29, FiniteBag 12, ... | Bag 38, Fn 30, Sigma 18, Tuple 10, ... |
| refused | N of N facts are not covered [Instance (forall body) N] | 94 | Forall 94 | Fn 66, Set 12, Map 10, Tuple 6 |
| refused | N of N facts are not covered [SameLambda N] | 84 | Lambda 84 | Fn 84 |
| refused | the input isn't read: the uninterpreted function N is of sorts that aren't read | 45 | Let 9, IfExpr 9, Assume 9, Variable 8, ... | Ref 45 |
| refused | an error of this sort is not lowered yet | 18 | Error 18 | Ref 10, Map 2, Param 1, Tuple 1, ... |
| refused | the input isn't read: a definition of the input is not that of a function or a datatype that is read | 14 | FunctionInvocation 14 | Bag 12, Set 2 |
| refused | Logos reads neither FloatingPoint nor RoundingMode | 13 | Forall 4, Let 2, FiniteSet 2, Variable 1, ... | Ref 7, Set 4, Map 2 |
| refused | the signatures of its functions are not of the fragment (maps with Bool, BV or unit keys) | 13 | Let 7, Forall 6 | Map 13 |
| refused | the checker doesn't accept it: the source of template N can't be lowered: the session has no uninterpreted function "b$N" | 10 | UninterpretedCall 10 | Ref 10 |
| refused | the input isn't read: a constraint has `the refined parameter N` | 4 | Forall 4 | Pi 3, Ref 1 |
| refused | the input isn't read: a parameter of same$N is of a sort that isn't read | 1 | FunctionInvocation 1 | Bag 1 |
| refused | the input isn't read: the refinement of the result of same$N has `N` | 1 | FunctionInvocation 1 | Ref 1 |
| no answer | Inox rejects the input: functions can't be compared under --function-equality=none | 86 | Equals 52, Let 3, IfExpr 3, Assume 3, ... | Pi 26, Fn 20, Bag 15, Map 11, ... |
| no answer | Inox answers unknown (maps with function keys) | 72 | Let 7, IfExpr 7, Assume 7, Error 7, ... | Map 72 |
| rejected by the parser | Inox's parser does not read the script: rem, to_fp_unsigned | 2 | Remainder 1, FPCast 1 | Int 1, BVu 1 |
| not the pair | Inox reads it as other operations or types | 2 | BVToInt 1, IntToBV 1 | BVs 1, BVu 1 |

## Limits

- The operations are the expression classes of `Expressions.scala`, and the script fails when one has no input. The types are the constructors of `Types.scala` applied once to the base types, to `Int -> Int` and to `Set[Int]`. Deeper nestings are not generated.
- Coverage of the 293 is read from their queries, as Inox parses them, not from their certificates. Terms that only the simplifier or the lowering produces are not listed.
- `BVToInt` at signed and `IntToBV` at unsigned bit-vectors can't be written in SMT-LIB: the parser inserts a cast.
