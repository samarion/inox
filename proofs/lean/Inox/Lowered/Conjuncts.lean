/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.Lower
import Inox.Lowered.Relation

/-!
# The conjuncts of the query

An input's constraints become one conjunct of the query: the first constraint, under the
assumption of the typings of the variables (`guards`, which hold of the values of their types)
and of the other constraints, which hold in a solution. `lowerC` gives that conjunct. An
assumption that is a conjunction of one expression is that expression, as Inox prints it, and
an assumption that is `true` is left out.
-/

namespace Inox.Lowered

open Inox.Semantics

/-- What an assumption `p'` is, as Inox prints it: a conjunction of one expression is that
expression, and `true` is no assumption. -/
def asmOf : Expr → Option Expr
  | .BooleanLiteral true => none
  | .And [.BooleanLiteral true] => none
  | .And [a] => some a
  | p => some p

/-- The assumptions `ps`, lowered, as Inox prints them. -/
def lowerAsms (S : LSig) (lc : List Param → Expr → Option Id) (n : Nat)
    (Γ : Id → Option (Expr × LK)) : List Expr → Option (List Expr)
  | [] => some []
  | p :: ps => do
    let p' ← atK (lower S lc n [] Γ p) .any
    let ps' ← lowerAsms S lc n Γ ps
    pure ((asmOf p').toList ++ ps')

/-- The quantifier `∀ ps. b` of the input, lowered with the names `xs` for its parameters: any
names do, since the lowering relates a parameter to any name (`forallsCtx`). -/
def lowerForall (S : LSig) (lc : List Param → Expr → Option Id) (n : Nat) (ρ : List Expr)
    (Γ : Id → Option (Expr × LK)) (ps : List Param) (b : Expr) (xs : List Id) : Option Expr :=
  if S.urefs.isEmpty then
    match primKs S.tenv ps (renameParams S.tenv ps xs) with
    | some ks =>
      (atK (lower S lc n (dropVars (param_ids ps) ρ) (forallsCtx Γ (param_ids ps) (param_ids (renameParams S.tenv ps xs)) ks) b)
        (propK b)).map (.Forall (renameParams S.tenv ps xs) ·)
    | none => none
  else none

/-- The type of the query whose values are those of the type `T` of the input, lowered, with their
kind, where `T` has no component: a type of `keptTy` is itself, a character is the bit-vector of
its code, the unit value is the empty tuple, and a signed bit-vector is that of its bits. Every
value of the type of the query is lowered from one of `T` (`leafTy_up`). -/
def leafTy : Ty → Option (Ty × LK)
  | .CharType => some (.BVType false 16, .char)
  | .UnitType => some (.TupleType [], .unit)
  | .BVType true w => if 0 < w then some (.BVType false w, .sbv w) else none
  | T => if keptTy T then some (T, primK T) else none

theorem leafTy_kept {T : Ty} (h : keptTy T = true) : leafTy T = some (T, primK T) := by
  unfold leafTy
  split <;> simp_all [keptTy]

/-- The parameters `ps` of a quantifier of the input, under the names `xs`, as the query has them,
with their kinds: the types of `leafTy` as it has them, an instance of a datatype as
the sort of Logos that `M` pairs with it, a type parameter as the datatype that `W` wraps its
integers in, and a type of functions that `F` gives a dispatcher as the integers, which stand for
its function values. -/
def dataParam (W : Id → Option (Id × Id)) (F : Ty → Option Id) (M : List (Id × List Ty × Id)) (x : Id) :
    Ty → Option (Param × LK)
  | .ADTType s Ts =>
    (M.find? fun (a, ts, _) => tyEq 100 (.ADTType a ts) (.ADTType s Ts)).map
      fun (_, _, s') => (.Param x (.ADTType s' []), .data s)
  | .TypeParameter a => (W a).map fun (c, s') => (.Param x (.ADTType s' []), .wrap (a, c))
  | T => ((leafTy T).map fun (T', k) => (.Param x T', k)).or
      ((F T).map fun g => (.Param x .IntegerType, .code g))

/-- `dataParam` of each parameter. -/
def dataParams (W : Id → Option (Id × Id)) (F : Ty → Option Id) (M : List (Id × List Ty × Id)) :
    List Param → List Id → Option (List Param × List LK)
  | [], [] => some ([], [])
  | .Param _ T :: ps, x :: xs => match dataParam W F M x T, dataParams W F M ps xs with
    | some (p, k), some (ps', ks) => some (p :: ps', k :: ks)
    | _, _ => none
  | _, _ => none

/-- A quantifier of the input over types of `leafTy`, instances of datatypes of `M`, type
parameters and the function values of types of `LSig.qfn`, lowered with the names `xs` for its
parameters, where the type parameters have no
instance. -/
def lowerForallD (S : LSig) (lc : List Param → Expr → Option Id) (M : List (Id × List Ty × Id))
    (n : Nat) (ρ : List Expr) (Γ : Id → Option (Expr × LK)) (ps : List Param) (b : Expr) (xs : List Id) :
    Option Expr :=
  if S.urefs.isEmpty && S.tenv.isEmpty then
    match dataParams S.wraps S.qfn M ps xs with
    | some (ps', ks) =>
      (atK (lower S lc n (dropVars (param_ids ps) ρ) (forallsCtx Γ (param_ids ps) (param_ids ps') ks) b) (propK b)).map
        (.Forall ps' ·)
    | none => none
  else none

/-- A Boolean of the input (`bl`), lowered. -/
def lowerBool (S : LSig) (lc : List Param → Expr → Option Id) (bl : Expr → Bool) (n : Nat) (ρ : List Expr)
    (Γ : Id → Option (Expr × LK)) (e : Expr) : Option Expr :=
  if bl e then atK (lower S lc n ρ Γ e) .any else none

/-- The body `b` of a quantifier `∀ ps. b` that fails, lowered where its parameters are the
variables of the query that witness them (`wx ps Γ`), under the negation of an implication from
`true`, as the query states it. -/
def lowerFails (S : LSig) (lc : List Param → Expr → Option Id)
    (wx : List Param → (Id → Option (Expr × LK)) → Id → Option (Expr × LK)) (n : Nat)
    (ρ : List Expr) (Γ : Id → Option (Expr × LK)) (ps : List Param) (b : Expr) : Option Expr :=
  (atK (lower S lc n (dropVars (param_ids ps) ρ) (wx ps Γ) b) .prim).map fun b' => .Not (.Implies (.BooleanLiteral true) b')

/-- What the query has for a quantifier that holds, lowered to `q`: its assumption,
`(passume q true)`, or, where `q` is a conjunction, as for a quantifier that the query splits at its
conjuncts (`splitRf`), the conjunction of their assumptions, `q` itself. -/
def assumeQ : Expr → Expr
  | .And qs => .And qs
  | q => .PropAssume q (.BooleanLiteral true)

/-- Flattens a lowered nested `.PropAnd` operand into the enclosing `.And` list while keeping
non-`.PropAnd` operands (such as Boolean `.And` expressions) unflattened. -/
def flatPropAnd : Expr → Expr → List Expr
  | .PropAnd _, .And es' => es'
  | _, e' => [e']

mutual
/-- Lowers positive propositions and constraints (quantifiers, inlined quantifiers, conjunctions
with flattened nested `.PropAnd`, `.Assume`/`.PropAssume` assumptions, and Booleans), without
negated quantifier witnesses (`lowerFails`). -/
def lowerPropPos (S : LSig) (lc : List Param → Expr → Option Id) (M : List (Id × List Ty × Id))
    (rf : (Id → Option (Expr × LK)) → List Param → Expr → List Id → Option Expr)
    (rc : LSig → (Id → Option (Expr × LK)) → Expr → List Param → Expr → List Id → Option Expr)
    (bn : Expr → Option (List Id)) (bl : Expr → Bool) (n : Nat) (ρ : List Expr)
    (Γ : Id → Option (Expr × LK)) (e : Expr) : Option Expr :=
  match e with
  | .Forall qs b => do
    let xs ← bn e
    let q ← ((lowerForall S lc n ρ Γ qs b xs).or (lowerForallD S lc M n ρ Γ qs b xs)).or (rf Γ qs b xs)
    pure (assumeQ q)
  | .FunctionInvocation f tps es => match S.inl f, S.inlT f with
    | some (ps, .Forall qs b), some tparams =>
      if tysAtB S.tenv tps tps && ps.length == es.length then do
        let xs ← bn e
        let q ← (lowerForall (S.at (tparams.zip tps)) lc n [] (inlineCtx Γ ps es) qs b xs).or
          (rc (S.at (tparams.zip tps)) (inlineCtx Γ ps es) e qs b xs)
        pure (assumeQ q)
      else none
    | _, _ => lowerBool S lc bl n ρ Γ e
  | .PropAnd es => (lowerPropPosList S lc M rf rc bn bl n ρ Γ es).map .And
  | .Assume g p => do
    let g' ← atK (lower S lc n ρ Γ g) .any
    let p' ← lowerPropPos S lc M rf rc bn bl n (g :: ρ) Γ p
    pure (.Assume g' p')
  | .PropAssume g p => do
    let g' ← lowerPropPos S lc M rf rc bn bl n ρ Γ g
    let p' ← lowerPropPos S lc M rf rc bn bl n ρ Γ p
    pure (.Assume g' p')
  | _ => lowerBool S lc bl n ρ Γ e

/-- Lowers the operands of a positive `.PropAnd`, flattening nested `.PropAnd` operands into the
enclosing `.And` argument list. -/
def lowerPropPosList (S : LSig) (lc : List Param → Expr → Option Id) (M : List (Id × List Ty × Id))
    (rf : (Id → Option (Expr × LK)) → List Param → Expr → List Id → Option Expr)
    (rc : LSig → (Id → Option (Expr × LK)) → Expr → List Param → Expr → List Id → Option Expr)
    (bn : Expr → Option (List Id)) (bl : Expr → Bool) (n : Nat) (ρ : List Expr)
    (Γ : Id → Option (Expr × LK)) : List Expr → Option (List Expr)
  | [] => some []
  | e :: es => do
    let e' ← lowerPropPos S lc M rf rc bn bl n ρ Γ e
    let es' ← lowerPropPosList S lc M rf rc bn bl n ρ Γ es
    pure (flatPropAnd e e' ++ es')
end

/-- What the query has for an operand `e` of a constraint of the input, which holds there: for a
quantifier, or a call of a function whose body is a quantifier, the assumption of the quantifier,
lowered (for a call at its arguments and at the instance of its type arguments) with the names
`bn e` for its parameters, which is `true` where it holds (`passume (forall …) true`), or as `rf`
lowers it (for a call, `rc`, at the instance and in the environment of the call); for the
negation of a quantifier, or of a call of a function whose body is a quantifier over integers or
Booleans at the instance of its type arguments, its body at the witnesses of its parameters
(`lowerFails`); for a nested conjunction (`PropAnd`) or assumption (`Assume`, `PropAssume`), its
positive lowering (`lowerPropPos`); for a Boolean (`bl`), its lowering. -/
def lowerHolds (S : LSig) (lc : List Param → Expr → Option Id) (M : List (Id × List Ty × Id))
    (rf : (Id → Option (Expr × LK)) → List Param → Expr → List Id → Option Expr)
    (rc : LSig → (Id → Option (Expr × LK)) → Expr → List Param → Expr → List Id → Option Expr)
    (bn : Expr → Option (List Id)) (bl : Expr → Bool) (wx : List Param → (Id → Option (Expr × LK)) → Id → Option (Expr × LK))
    (n : Nat) (ρ : List Expr) (Γ : Id → Option (Expr × LK)) (e : Expr) : Option Expr :=
  match e with
  | .Forall qs b => do
    let xs ← bn e
    let q ← ((lowerForall S lc n ρ Γ qs b xs).or (lowerForallD S lc M n ρ Γ qs b xs)).or (rf Γ qs b xs)
    pure (assumeQ q)
  | .FunctionInvocation f tps es => match S.inl f, S.inlT f with
    | some (ps, .Forall qs b), some tparams =>
      if tysAtB S.tenv tps tps && ps.length == es.length then do
        let xs ← bn e
        let q ← (lowerForall (S.at (tparams.zip tps)) lc n [] (inlineCtx Γ ps es) qs b xs).or
          (rc (S.at (tparams.zip tps)) (inlineCtx Γ ps es) e qs b xs)
        pure (assumeQ q)
      else none
    | _, _ => lowerBool S lc bl n ρ Γ e
  | .PropNot (.Forall qs b) => lowerFails S lc wx n ρ Γ qs b
  | .PropNot (.FunctionInvocation f tps es) => match S.inl f, S.inlT f with
    | some (ps, .Forall qs b), some tparams =>
      if tysAtB S.tenv tps tps && ps.length == es.length &&
          (primKs (tparams.zip tps) qs (instParams (tparams.zip tps) qs)).isSome then
        lowerFails (S.at (tparams.zip tps)) lc wx n [] (inlineCtx Γ ps es)
          (instParams (tparams.zip tps) qs) b
      else none
    | _, _ => lowerBool S lc bl n ρ Γ e
  | .PropAnd es => lowerPropPos S lc M rf rc bn bl n ρ Γ (.PropAnd es)
  | .Assume g p => lowerPropPos S lc M rf rc bn bl n ρ Γ (.Assume g p)
  | .PropAssume g p => lowerPropPos S lc M rf rc bn bl n ρ Γ (.PropAssume g p)
  | _ => lowerBool S lc bl n ρ Γ e

/-- Lowers the elements of a top-level `.PropAnd` using `lowerHolds`, flattening nested `.PropAnd`
operands into the enclosing `.And` argument list while preserving 1-level operands verbatim. -/
def lowerPropHoldsList (S : LSig) (lc : List Param → Expr → Option Id) (M : List (Id × List Ty × Id))
    (rf : (Id → Option (Expr × LK)) → List Param → Expr → List Id → Option Expr)
    (rc : LSig → (Id → Option (Expr × LK)) → Expr → List Param → Expr → List Id → Option Expr)
    (bn : Expr → Option (List Id)) (bl : Expr → Bool) (wx : List Param → (Id → Option (Expr × LK)) → Id → Option (Expr × LK))
    (n : Nat) (ρ : List Expr) (Γ : Id → Option (Expr × LK)) : List Expr → Option (List Expr)
  | [] => some []
  | e :: es => do
    let e' ← lowerHolds S lc M rf rc bn bl wx n ρ Γ e
    let es' ← lowerPropHoldsList S lc M rf rc bn bl wx n ρ Γ es
    pure (flatPropAnd e e' ++ es')

/-- What the query has for a constraint of the input, which holds there: a conjunction of
propositions is the conjunction of what it has for each (`lowerHolds`), flattening nested
`.PropAnd` operands into `.And`. -/
def lowerProp (S : LSig) (lc : List Param → Expr → Option Id) (M : List (Id × List Ty × Id))
    (rf : (Id → Option (Expr × LK)) → List Param → Expr → List Id → Option Expr)
    (rc : LSig → (Id → Option (Expr × LK)) → Expr → List Param → Expr → List Id → Option Expr)
    (bn : Expr → Option (List Id)) (bl : Expr → Bool) (wx : List Param → (Id → Option (Expr × LK)) → Id → Option (Expr × LK))
    (n : Nat) (ρ : List Expr) (Γ : Id → Option (Expr × LK)) : Expr → Option Expr
  | .PropAnd es => (lowerPropHoldsList S lc M rf rc bn bl wx n ρ Γ es).map .And
  | e => lowerHolds S lc M rf rc bn bl wx n ρ Γ e

/-- The conjunct of the query that the constraints `cs` of the input are lowered to, under the
typings `guards`: the first constraint (`lowerProp`) under the assumptions of the typings and of
the other constraints. -/
def lowerC (S : LSig) (lc : List Param → Expr → Option Id) (M : List (Id × List Ty × Id))
    (rf : (Id → Option (Expr × LK)) → List Param → Expr → List Id → Option Expr)
    (rc : LSig → (Id → Option (Expr × LK)) → Expr → List Param → Expr → List Id → Option Expr)
    (bn : Expr → Option (List Id))
    (bl : Expr → Bool) (wx : List Param → (Id → Option (Expr × LK)) → Id → Option (Expr × LK))
    (n : Nat) (Γ : Id → Option (Expr × LK)) (guards : List Expr) : List Expr → Option Expr
  | [] => none
  | c :: cs => do
    let c' ← lowerProp S lc M rf rc bn bl wx n [] Γ c
    let as ← lowerAsms S lc n Γ (guards ++ cs)
    pure (as.foldr .Assume c')

mutual
/-- Recursive generalization of `lowerHolds` allowing negated quantifiers (`lowerFails`) inside
arbitrarily nested `.PropAnd`, `.Assume`, and `.PropAssume` expressions. -/
def lowerHoldsEx (S : LSig) (lc : List Param → Expr → Option Id) (M : List (Id × List Ty × Id))
    (rf : (Id → Option (Expr × LK)) → List Param → Expr → List Id → Option Expr)
    (rc : LSig → (Id → Option (Expr × LK)) → Expr → List Param → Expr → List Id → Option Expr)
    (bn : Expr → Option (List Id)) (bl : Expr → Bool) (wx : List Param → (Id → Option (Expr × LK)) → Id → Option (Expr × LK))
    (n : Nat) (ρ : List Expr) (Γ : Id → Option (Expr × LK)) (e : Expr) : Option Expr :=
  match e with
  | .Forall qs b => do
    let xs ← bn e
    let q ← ((lowerForall S lc n ρ Γ qs b xs).or (lowerForallD S lc M n ρ Γ qs b xs)).or (rf Γ qs b xs)
    pure (assumeQ q)
  | .FunctionInvocation f tps es => match S.inl f, S.inlT f with
    | some (ps, .Forall qs b), some tparams =>
      if tysAtB S.tenv tps tps && ps.length == es.length then do
        let xs ← bn e
        let q ← (lowerForall (S.at (tparams.zip tps)) lc n [] (inlineCtx Γ ps es) qs b xs).or
          (rc (S.at (tparams.zip tps)) (inlineCtx Γ ps es) e qs b xs)
        pure (assumeQ q)
      else none
    | _, _ => lowerBool S lc bl n ρ Γ e
  | .PropNot (.Forall qs b) => lowerFails S lc wx n ρ Γ qs b
  | .PropNot (.FunctionInvocation f tps es) => match S.inl f, S.inlT f with
    | some (ps, .Forall qs b), some tparams =>
      if tysAtB S.tenv tps tps && ps.length == es.length &&
          (primKs (tparams.zip tps) qs (instParams (tparams.zip tps) qs)).isSome then
        lowerFails (S.at (tparams.zip tps)) lc wx n [] (inlineCtx Γ ps es)
          (instParams (tparams.zip tps) qs) b
      else none
    | _, _ => lowerBool S lc bl n ρ Γ e
  | .PropAnd es => (lowerPropExList S lc M rf rc bn bl wx n ρ Γ es).map .And
  | .Assume g p => do
    let g' ← atK (lower S lc n ρ Γ g) .any
    let p' ← lowerHoldsEx S lc M rf rc bn bl wx n (g :: ρ) Γ p
    pure (.Assume g' p')
  | .PropAssume g p => do
    let g' ← lowerHoldsEx S lc M rf rc bn bl wx n ρ Γ g
    let p' ← lowerHoldsEx S lc M rf rc bn bl wx n ρ Γ p
    pure (.Assume g' p')
  | _ => lowerBool S lc bl n ρ Γ e

/-- Lowers the operands of `.PropAnd` under `lowerHoldsEx`, flattening nested `.PropAnd` lists. -/
def lowerPropExList (S : LSig) (lc : List Param → Expr → Option Id) (M : List (Id × List Ty × Id))
    (rf : (Id → Option (Expr × LK)) → List Param → Expr → List Id → Option Expr)
    (rc : LSig → (Id → Option (Expr × LK)) → Expr → List Param → Expr → List Id → Option Expr)
    (bn : Expr → Option (List Id)) (bl : Expr → Bool) (wx : List Param → (Id → Option (Expr × LK)) → Id → Option (Expr × LK))
    (n : Nat) (ρ : List Expr) (Γ : Id → Option (Expr × LK)) : List Expr → Option (List Expr)
  | [] => some []
  | e :: es => do
    let e' ← lowerHoldsEx S lc M rf rc bn bl wx n ρ Γ e
    let es' ← lowerPropExList S lc M rf rc bn bl wx n ρ Γ es
    pure (flatPropAnd e e' ++ es')
end

/-- Constraint lowering using `lowerHoldsEx` recursively across nested `.PropAnd`, `.Assume`, and
`.PropAssume`. -/
abbrev lowerPropEx := lowerHoldsEx

/-- Full conjunct lowering using `lowerPropEx` for the first constraint. -/
def lowerCEx (S : LSig) (lc : List Param → Expr → Option Id) (M : List (Id × List Ty × Id))
    (rf : (Id → Option (Expr × LK)) → List Param → Expr → List Id → Option Expr)
    (rc : LSig → (Id → Option (Expr × LK)) → Expr → List Param → Expr → List Id → Option Expr)
    (bn : Expr → Option (List Id))
    (bl : Expr → Bool) (wx : List Param → (Id → Option (Expr × LK)) → Id → Option (Expr × LK))
    (n : Nat) (Γ : Id → Option (Expr × LK)) (guards : List Expr) : List Expr → Option Expr
  | [] => none
  | c :: cs => do
    let c' ← lowerPropEx S lc M rf rc bn bl wx n [] Γ c
    let as ← lowerAsms S lc n Γ (guards ++ cs)
    pure (as.foldr .Assume c')

end Inox.Lowered
