# A model of the template generator

`Inox/Rules/Coverage/Generator.lean` is a model of `TemplateGenerator.mkExprClauses` of the Scala code
(`genClauses` for the templates of expressions, `genBody` for those of the bodies of functions). It
reads the source of a template as Logos reads it (`SmtTerm`), with the assumptions and the
variables of lets marked, and gives the clauses in the syntax of the certificates, so that they can
be compared with the printed ones as they are. It is one function over all terms: what it doesn't
model yet is kept as it is and listed (`Clauses.outside`). What it needs of the program (which terms
are calls, the definedness of partial operations, the fresh symbols) is a parameter (`Ops`).

## The test against the certificates

The driver (`template-generator/T.lean` in the project files, compiled with
`compiled-checker/build.sh`) runs the model on the source of each instance of the 234 regression
files (Inox with #814): the instantiated source expression of each `Instance` of an expression, and
the defining equation of the function of each `Unfold` at its call, with the instance's blocker. A
printed clause counts as reproduced where a generated clause is equal to it once the fresh symbols
of the model are named as the instance names them.

First run (January 1, 2027): 10,767 of the 19,431 clauses of these instances are reproduced.

| Tag | Reproduced |
|---|---|
| `let definition` | 1,984 / 1,994 |
| `function body` | 1,589 / 1,834 |
| `if-expr then-path`, `else-path` | 1,318, 1,324 / 1,369 |
| `if-expr then`, `else` | 1,206, 1,184 / 1,369 |
| `root holds` | 584 / 641 |
| `and short-circuit`, `path`, `last` | 362, 202, 224 / 459, 459, 332 |
| `or short-circuit`, `path`, `last` | 99, 91, 85 / 101, 101, 95 |
| `assume failure`, `failure-path` | 125, 157 / 167, 175 |
| `division failure` | 8 / 9 |
| `function rank` | 0 / 2,343 |
| `adtselector failure`, `definition` | 0, 0 / 377, 226 |
| `adt definition` | 0 / 359 |
| typings (`typing holds`, `type-*`) | 18 / 1,000 or so |
| instances whose template the driver doesn't find | 1,904 clauses |

The rest are the cases that the model doesn't cover yet: the guards of selectors and of
constructors with invariants, the ranks of calls, uninterpreted calls, typings, quantifiers and
merged calls.

## Positive blocks

`PositiveBlocks.lean` asks that the steps that depend on each other are positive (`BlocksPositive`).
Measured on the 508 certificates (`template-generator/P.lean`), 16 have blocks of several steps (52
blocks; 11 once the loops are cut), and all are positive but those of one certificate,
`tip/Instantiation.scala-0`, which the checker doesn't accept for another reason (its input isn't
linked). There, the literal of a quantifier is defined by its instance under a blocker, `(=> b (= q
(forall …)))`, and the blocker is the path on which an assumption whose condition mentions the
literal doesn't fail, `(= b (and s (not fail)))` with the failure `fail` meaning `(and s (not (and
(not q) …)))`: the literal occurs negatively in the definition of the blocker of its own
instance, and the guard of that instance is in the block.
