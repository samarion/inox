/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Sexp
public import Inox.ExprEq
public import Inox.CallPred
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# Reading the terms and the definitions of a certificate

`readExpr` reads a term of a certificate as an expression of the semantics, `readSortTy` a sort as a
type, and `sortsOf` and `funsOf` the datatypes and the functions of the input.
-/

namespace Inox.Input

open Inox.Semantics Inox.Typing Logos

/-- Whether an expression is a predicate on `x` of `PureExpr`. -/
def pureExprCheck (x : Id) : Expr → Bool
  | .Variable y => y == x
  | .IntegerLiteral _ | .BooleanLiteral _ => true
  | .Plus a b | .Minus a b | .LessThan a b | .GreaterThan a b | .LessEquals a b
  | .GreaterEquals a b => pureExprCheck x a && pureExprCheck x b
  | .Not a => pureExprCheck x a
  | .Times a b | .Implies a b | .Assume a b => pureExprCheck x a && pureExprCheck x b
  | .Equals a b => pureExprCheck x a && pureExprCheck x b &&
      (Inox.Typing.scalarOut a || Inox.Typing.scalarOut b)
  | _ => false

theorem pureExprCheck_sound {x : Id} : ∀ {e : Expr}, pureExprCheck x e = true → PureExpr x e
  | .Variable y, h => by simp only [pureExprCheck, beq_iff_eq] at h; subst h; exact .var
  | .IntegerLiteral _, _ => .int _
  | .BooleanLiteral _, _ => .bool _
  | .Plus a b, h => by
    simp only [pureExprCheck, Bool.and_eq_true] at h
    exact .plus (pureExprCheck_sound h.1) (pureExprCheck_sound h.2)
  | .Minus a b, h => by
    simp only [pureExprCheck, Bool.and_eq_true] at h
    exact .minus (pureExprCheck_sound h.1) (pureExprCheck_sound h.2)
  | .LessThan a b, h => by
    simp only [pureExprCheck, Bool.and_eq_true] at h
    exact .lt (pureExprCheck_sound h.1) (pureExprCheck_sound h.2)
  | .GreaterThan a b, h => by
    simp only [pureExprCheck, Bool.and_eq_true] at h
    exact .gt (pureExprCheck_sound h.1) (pureExprCheck_sound h.2)
  | .LessEquals a b, h => by
    simp only [pureExprCheck, Bool.and_eq_true] at h
    exact .le (pureExprCheck_sound h.1) (pureExprCheck_sound h.2)
  | .GreaterEquals a b, h => by
    simp only [pureExprCheck, Bool.and_eq_true] at h
    exact .ge (pureExprCheck_sound h.1) (pureExprCheck_sound h.2)
  | .Not a, h => by
    simp only [pureExprCheck] at h
    exact .not (pureExprCheck_sound h)
  | .Times a b, h => by
    simp only [pureExprCheck, Bool.and_eq_true] at h
    exact .times (pureExprCheck_sound h.1) (pureExprCheck_sound h.2)
  | .Implies a b, h => by
    simp only [pureExprCheck, Bool.and_eq_true] at h
    exact .implies (pureExprCheck_sound h.1) (pureExprCheck_sound h.2)
  | .Assume a b, h => by
    simp only [pureExprCheck, Bool.and_eq_true] at h
    exact .assume (pureExprCheck_sound h.1) (pureExprCheck_sound h.2)
  | .Equals a b, h => by
    simp only [pureExprCheck, Bool.and_eq_true, Bool.or_eq_true] at h
    exact .eq (pureExprCheck_sound h.1.1) (pureExprCheck_sound h.1.2) h.2

/-! ## Propositions of the input

The semantics has terms of their own for the propositions, which evaluation doesn't decide: the
quantifiers, and the connectives, conditions, equalities and assumptions of propositions. The
reader makes them as the embedding of Inox in the semantics does (`Embedding.isProposition`). -/

/-- Whether an expression that is read is a proposition, where the functions of `props` are
those whose bodies are propositions, so that their calls are too, and the variables of `vars` are
bound to propositions. -/
def isProp (e : Expr) (props : List Id := []) (vars : List Id := []) : Bool := match e with
  | .Forall _ _ | .PropAnd _ | .PropOr _ | .PropImplies _ _ | .PropNot _ | .PropEquals _ _
  | .ExtEquals _ _ | .ExtElementOfSet _ _ | .ExtSubsetOf _ _ => true
  | .Variable x => vars.contains x
  | .FunctionInvocation f _ _ => props.contains f
  | .IfExpr _ t f | .PropIf _ t f => isProp t props vars || isProp f props vars
  | .Assume _ b | .PropAssume _ b => isProp b props vars
  | .Let x v b => isProp b props (letVars x (isProp v props vars) vars)
  | _ => false
where
  /-- The variables bound to propositions under a `let` of `x`, to one where `p`. -/
  letVars (x : Id) (p : Bool) (vars : List Id) : List Id :=
    if p then x :: vars else vars.filter (· != x)

def mkNot (a : Expr) (props vars : List Id := []) : Expr :=
  if isProp a props vars then .PropNot a else .Not a
def mkAnd (es : List Expr) (props vars : List Id := []) : Expr :=
  if es.any (isProp · props vars) then .PropAnd es else .And es
def mkOr (es : List Expr) (props vars : List Id := []) : Expr :=
  if es.any (isProp · props vars) then .PropOr es else .Or es
def mkImplies (a b : Expr) (props vars : List Id := []) : Expr :=
  if isProp a props vars || isProp b props vars then .PropImplies a b else .Implies a b
def mkEquals (a b : Expr) (props vars : List Id := []) : Expr :=
  if isProp a props vars || isProp b props vars then .PropEquals a b else .Equals a b
def mkIte (c a b : Expr) (props vars : List Id := []) : Expr :=
  if isProp c props vars then .PropIf c a b else .IfExpr c a b
def mkAssume (p b : Expr) (props vars : List Id := []) : Expr :=
  if isProp p props vars then .PropAssume p b else .Assume p b

/-! ## Reading the input -/

/-- The text of a string literal, up to a `[`. -/
def described (d : String) : String :=
  String.ofList (((d.toList.drop 1).dropLast).takeWhile (· != '['))

/-- A table of symbols: each symbol with its kind and what it is described with, and the sort
of each variable. -/
structure Table where
  rows : List (String × String × List String)
  sorts : List (String × Sexp) := []

def Table.of (symbols : List Sexp) : Table :=
  ⟨symbols.filterMap fun
    | .expr (.atom a :: .atom kind :: rest) =>
      some (a, kind, rest.filterMap fun | .atom d => some (described d) | _ => none)
    | _ => none,
  symbols.filterMap fun
    | .expr (.atom a :: .atom "variable" :: rest) => rest.getLast?.map (a, ·)
    | _ => none⟩

def Table.kind (t : Table) (a : String) : String := ((t.rows.lookup a).map (·.1)).getD ""

/-- The identifier of a constructor, a sort or a function, and the symbol itself otherwise. -/
def Table.id (t : Table) (a : String) : Id :=
  match t.rows.lookup a with
  | some (kind, d :: _) => if kind == "variable" then a else d
  | _ => a

/-- The name of the field of a selector: its constructor and its index. -/
def Table.field (t : Table) (a : String) : Id :=
  match t.rows.lookup a with
  | some (_, c :: rest) => c ++ "." ++ rest.getLast!
  | _ => a

/-- A sort without its refinement. -/
def baseSort : Sexp → Sexp
  | .expr (.atom "!" :: s :: _) => baseSort s
  | s => s

/-- A sort without its refinements and those of its parts. -/
partial def eraseSort : Sexp → Sexp
  | .expr [.atom "!", s, .atom ":unsigned"] => .expr [.atom "!", s, .atom ":unsigned"]
  | .expr (.atom "!" :: s :: _) => eraseSort s
  | .expr xs => .expr (xs.map eraseSort)
  | s => s

/-- What an expression is read with: the table of its symbols, the type parameters in scope, and the
type of the element of a bag of one element, which Inox prints without its sort, where it is known. -/
structure Ctx where
  table : Table
  params : List String := []
  elem : Option Ty := none
  /-- How the predicates of refinements are read that `readPure` doesn't read, such as those with
  operations of bags. -/
  pred : Sexp → Option Expr := fun _ => none

/-- The type of a floating-point sort, `(_ FloatingPoint e s)` or one of its abbreviations, or of
`RoundingMode`. -/
def fpSortTy : Sexp → Option Ty
  | .expr [.atom "_", .atom "FloatingPoint", .atom e, .atom s] =>
    if !e.isEmpty && e.all Char.isDigit && !s.isEmpty && s.all Char.isDigit then
      some (.FPType e.toNat! s.toNat!)
    else none
  | .atom "Float16" => some (.FPType 5 11)
  | .atom "Float32" => some (.FPType 8 24)
  | .atom "Float64" => some (.FPType 11 53)
  | .atom "Float128" => some (.FPType 15 113)
  | .atom "RoundingMode" => some .RoundingModeType
  | _ => none

/-- The type that a sort is read as, where the checks compare types: `Int` and the atoms. -/
def readTy : Sexp → Ty
  | .atom "Int" => .IntegerType
  | .atom "Bool" => .BooleanType
  | .atom a => .TypeParameter a
  | _ => .UnitType

/-- The characters of a string literal of printable characters without quotes or escapes. -/
def strChars (a : String) : Option (List Int) :=
  let body := (a.toList.drop 1).dropLast
  if a.length ≥ 2 && a.startsWith "\"" && a.endsWith "\"" &&
      body.all (fun ch => ch != '"' && ch != '\\' && ' ' ≤ ch && ch ≤ '~') then
    some (body.map fun ch => (ch.toNat : Int))
  else none

/-- The value of a numeral. -/
def numeral (a : String) : Option Int :=
  if !a.isEmpty && a.all Char.isDigit then some a.toNat! else none

/-- The bits of a binary literal `#b...`, with their number. -/
def binLit (a : String) : Option (Nat × Int) :=
  if a.startsWith "#b" then
    let bits := a.toList.drop 2
    some (bits.length, bits.foldl (fun n b => 2 * n + if b == '1' then 1 else 0) 0)
  else none

/-- The rounding modes, as Inox prints them. -/
def roundingMode : String → Option Expr
  | "roundNearestTiesToEven" | "RNE" => some .RoundNearestTiesToEven
  | "roundNearestTiesToAway" | "RNA" => some .RoundNearestTiesToAway
  | "roundTowardPositive" | "RTP" => some .RoundTowardPositive
  | "roundTowardNegative" | "RTN" => some .RoundTowardNegative
  | "roundTowardZero" | "RTZ" => some .RoundTowardZero
  | _ => none

/-- The value of the hexadecimal digits of a literal. -/
def hexValue (ds : List Char) : Int :=
  ds.foldl (fun n d => 16 * n +
    if '0' ≤ d && d ≤ '9' then (d.toNat - '0'.toNat : Nat)
    else if 'a' ≤ d && d ≤ 'f' then (d.toNat - 'a'.toNat + 10 : Nat)
    else if 'A' ≤ d && d ≤ 'F' then (d.toNat - 'A'.toNat + 10 : Nat) else 0) 0

/-- The literal of a scalar type other than the integers and the Booleans that `s` reads as. -/
def scalarLit : Sexp → Option Expr
  | .atom a =>
    if a == "tuple.unit" then some .UnitLiteral
    else if let some cs := strChars a then some (.StringLiteral cs)
    else if let some rm := roundingMode a then some rm
    else if let some (w, v) := binLit a then some (.BVLiteral true w v)
    else if a.startsWith "#x" then
      let ds := a.toList.drop 2
      some (.BVLiteral true (4 * ds.length) (hexValue ds))
    else none
  | .expr [.atom "!", .atom a, .atom ":char"] =>
    if a.startsWith "#x" && a.length == 6 then some (.CharLiteral (hexValue (a.toList.drop 2)))
    else none
  | .expr [.atom "/", .expr [.atom "-", .atom a], .atom b] => do
    pure (.FractionLiteral (-(← numeral a)) (← numeral b))
  | .expr [.atom "/", .atom a, .atom b] => do pure (.FractionLiteral (← numeral a) (← numeral b))
  -- the sign, the exponent and the significand, whose hidden bit is in its width
  | .expr [.atom "fp", .atom sg, .atom ex, .atom sig] =>
    match binLit sg, binLit ex, binLit sig with
    | some (1, b), some (e, x), some (m, y) =>
      some (.FPLiteral e (m + 1) ((b * 2 ^ e + x) * 2 ^ m + y))
    | _, _, _ => none
  | _ => none

/-- The operations of one operand on values of scalar types. -/
def scalarOp1 : String → Option (Expr → Expr)
  | "str.len" => some .StringLength
  | "bvneg" => some .UMinus
  | "bvnot" => some .BVNot
  | "bv2nat" => some .BVToInt
  | "fp.isZero" => some .FPIsZero
  | "fp.isInfinite" => some .FPIsInfinite
  | "fp.isNaN" => some .FPIsNaN
  | "fp.isNegative" => some .FPIsNegative
  | "fp.isPositive" => some .FPIsPositive
  | "fp.isNormal" => some .FPIsNormal
  | "fp.isSubnormal" => some .FPIsSubnormal
  | "fp.neg" => some .FPUMinus
  | "fp.abs" => some .FPAbs
  | "fp.to_real" => some .FPToReal
  | _ => none

/-- The operations of two operands on values of scalar types, sets, bags and maps. -/
def scalarOp2 : String → Option (Expr → Expr → Expr)
  | "div" | "/" | "bvudiv" | "bvsdiv" => some .Division
  | "mod" | "bvsmod" => some .Modulo
  | "bvurem" | "bvsrem" => some .Remainder
  | "str.++" => some .StringConcat
  | "bvadd" => some .Plus
  | "bvsub" => some .Minus
  | "bvmul" => some .Times
  | "bvand" => some .BVAnd
  | "bvor" => some .BVOr
  | "bvxor" => some .BVXor
  | "bvshl" => some .BVShiftLeft
  | "bvashr" => some .BVAShiftRight
  | "bvlshr" => some .BVLShiftRight
  | "bvult" | "bvslt" => some .LessThan
  | "bvule" | "bvsle" => some .LessEquals
  | "bvugt" | "bvsgt" => some .GreaterThan
  | "bvuge" | "bvsge" => some .GreaterEquals
  | "fp.eq" => some .FPEquals
  | "fp.lt" => some .FPLessThan
  | "fp.gt" => some .FPGreaterThan
  | "fp.leq" => some .FPLessEquals
  | "fp.geq" => some .FPGreaterEquals
  | "fp.max" => some .FPMax
  | "fp.min" => some .FPMin
  | "fp.sqrt" => some .Sqrt
  | "fp.roundToIntegral" => some .FPRound
  | "select" => some .MapApply
  | "insert" => some .SetAdd
  | "member" => some .ElementOfSet
  | "subset" => some .SubsetOf
  | "union" => some .SetUnion
  | "intersection" => some .SetIntersection
  | "setminus" => some .SetDifference
  | "bag.insert" => some .BagAdd
  | "bag.union" => some .BagUnion
  | "bag.difference" => some .BagDifference
  | "bag.intersection" => some .BagIntersection
  | "bag.multiplicity" => some .MultiplicityInBag
  | _ => none

/-- The operations of three operands on values of scalar types and maps. -/
def scalarOp3 : String → Option (Expr → Expr → Expr → Expr)
  | "str.substr" => some .SubString
  | "fp.add" => some .FPAdd
  | "fp.sub" => some .FPSub
  | "fp.mul" => some .FPMul
  | "fp.div" => some .FPDiv
  | "store" => some .MapUpdated
  | "map.merge" => some .MapMerge
  | _ => none

/-- The literal of a scalar type, or the operation on values of scalar types, that `s` reads as,
as `readExpr` reads it, where `rd` reads the operands. -/
def readScalar (rd : Sexp → Option Expr) (s : Sexp) : Option Expr :=
  match scalarLit s with
  | some e => some e
  | none => match s with
    | .expr [.atom "!", a, .atom ":unsigned"] => do pure (.BVSignedToUnsigned (← rd a))
    | .expr [.atom "!", a, .atom ":signed"] => do pure (.BVUnsignedToSigned (← rd a))
    | .expr [.atom op, a] => do pure ((← scalarOp1 op) (← rd a))
    | .expr [.atom op, a, b] => do pure ((← scalarOp2 op) (← rd a) (← rd b))
    | .expr [.atom op, a, b, d] => do pure ((← scalarOp3 op) (← rd a) (← rd b) (← rd d))
    | _ => none

/-- Whether the atom `a` occurs in `s`. -/
partial def sexpMentions (a : String) : Sexp → Bool
  | .atom b => b == a
  | .expr xs => xs.any (sexpMentions a)

/-- The predicate of a refinement: one of `PureExpr`, or with equalities, connectives,
assumptions, calls, constructions, applications and selections, as the refinements of parameters
have, or of the literals and the operations of the scalar types, sets, bags and maps. `ty` reads the
types that it mentions. -/
def readPure (c : Ctx) (ty : Sexp → Option Ty) : Nat → Sexp → Option Expr
  | 0, _ => none
  | n + 1, s =>
    match s with
    | .atom a =>
      if !a.isEmpty && a.all Char.isDigit then some (.IntegerLiteral a.toNat!)
      else if a == "true" then some (.BooleanLiteral true)
      else if a == "false" then some (.BooleanLiteral false)
      -- the variables of the input, and those of the refinements of the types of typing symbols,
      -- which their names name by their depth (`Inox.alphaType`)
      else if c.table.kind a == "constructor" then some (.ADT (c.table.id a) [] [])
      else if a.contains '!' || a.startsWith "_r" then some (.Variable a)
      else readScalar (readPure c ty n) s
    | .expr [.atom "not", a] => do pure (.Not (← readPure c ty n a))
    | .expr [.atom "+", a, b] => do pure (.Plus (← readPure c ty n a) (← readPure c ty n b))
    | .expr [.atom "-", a, b] => do pure (.Minus (← readPure c ty n a) (← readPure c ty n b))
    | .expr [.atom "-", a] => do pure (.UMinus (← readPure c ty n a))
    | .expr [.atom "*", a, b] => do pure (.Times (← readPure c ty n a) (← readPure c ty n b))
    | .expr [.atom "ite", a, b, d] => do
      pure (.IfExpr (← readPure c ty n a) (← readPure c ty n b) (← readPure c ty n d))
    | .expr [.atom "<", a, b] => do pure (.LessThan (← readPure c ty n a) (← readPure c ty n b))
    | .expr [.atom ">", a, b] => do pure (.GreaterThan (← readPure c ty n a) (← readPure c ty n b))
    | .expr [.atom "<=", a, b] => do pure (.LessEquals (← readPure c ty n a) (← readPure c ty n b))
    | .expr [.atom ">=", a, b] => do pure (.GreaterEquals (← readPure c ty n a) (← readPure c ty n b))
    | .expr [.atom "=", a, b] => do pure (.Equals (← readPure c ty n a) (← readPure c ty n b))
    | .expr (.atom "and" :: as) => do pure (.And (← as.mapM (readPure c ty n)))
    | .expr (.atom "or" :: as) => do pure (.Or (← as.mapM (readPure c ty n)))
    | .expr [.atom "=>", a, b] => do pure (.Implies (← readPure c ty n a) (← readPure c ty n b))
    | .expr [.atom "assume", a, b] => do pure (.Assume (← readPure c ty n a) (← readPure c ty n b))
    | .expr [.atom "as", .atom "emptyset", t] => do pure (.FiniteSet [] (← ty t))
    | .expr [.atom "as", .atom "bag.empty", t] => do pure (.FiniteBag [] (← ty t))
    | .expr [.atom "as", .atom k, .expr (.atom t :: ts)] =>
      if c.table.kind k == "constructor" then do
        pure (.ADT (c.table.id k) (← ts.mapM ty) [])
      else if c.table.kind k == "function" then do
        pure (.FunctionInvocation (c.table.id k) (← (Sexp.atom t :: ts).mapM ty) [])
      else none
    | .expr (.atom f :: args@(_ :: _)) =>
      if c.table.kind f == "function" then do
        pure (.FunctionInvocation (c.table.id f) [] (← args.mapM (readPure c ty n)))
      else if c.table.kind f == "uninterpreted" then do
        pure (.UninterpretedCall (c.table.id f) [] (← args.mapM (readPure c ty n)))
      else if c.table.kind f == "selector" then
        match c.table.rows.lookup f, args with
        -- a selector of the lowering of tuples, described by the tuple type and its index, as
        -- the meanings of the symbols of a template that a type mentions are lowered
        | some (_, [d, i]), [e] =>
          if d.startsWith "(" && !i.isEmpty && i.all Char.isDigit then do
            pure (.TupleSelect (← readPure c ty n e) (i.toNat! + 1))
          else do pure (.ADTSelector (← readPure c ty n e) (c.table.field f))
        | _, [e] => do pure (.ADTSelector (← readPure c ty n e) (c.table.field f))
        | _, _ => none
      else if c.table.kind f == "constructor" then do
        pure (.ADT (c.table.id f) [] (← args.mapM (readPure c ty n)))
      else if let ("insert", a :: e :: e' :: es) := (f, args) then do
        (e' :: es).foldlM (fun acc x => do pure (.SetAdd acc (← readPure c ty n x)))
          (.SetAdd (← readPure c ty n a) (← readPure c ty n e))
      else readScalar (readPure c ty n) s
    | .expr [.expr [.atom "as", .atom "const", .expr [.atom "Array", k, v]], d] => do
      pure (.FiniteMap [] (← readPure c ty n d) (← ty k) (← ty v))
    | .expr (.expr [.atom "as", .atom "tuple", _] :: args) => do
      pure (.Tuple (← args.mapM (readPure c ty n)))
    | .expr [.expr [.atom "as", .expr [.atom "_", .atom "is", .atom k], _], e] => do
      pure (.IsConstructor (← readPure c ty n e) (c.table.id k))
    | .expr [.expr [.atom "_", .atom "is", .atom k], e] => do
      pure (.IsConstructor (← readPure c ty n e) (c.table.id k))
    | .expr [.expr [.atom "as", .atom k, T], e] =>
      if c.table.kind k == "selector" then do
        pure (.ADTSelector (← readPure c ty n e) (c.table.field k))
      else if k == "@" then do pure (.Application (← readPure c ty n e) [])
      else if let .expr ts := T then
        if c.table.kind k == "constructor" then do
          pure (.ADT (c.table.id k) (← (ts.drop 1).mapM ty) [← readPure c ty n e])
        else if c.table.kind k == "function" then do
          pure (.FunctionInvocation (c.table.id k) (← ts.mapM ty) [← readPure c ty n e])
        else none
      else none
    | .expr (.expr [.atom "as", .atom "@", _] :: f :: args) => do
      pure (.Application (← readPure c ty n f) (← args.mapM (readPure c ty n)))
    | .expr (.expr [.atom "as", .atom k, .expr ts] :: args) =>
      if c.table.kind k == "constructor" then do
        pure (.ADT (c.table.id k) (← (ts.drop 1).mapM ty) (← args.mapM (readPure c ty n)))
      else if c.table.kind k == "function" then do
        pure (.FunctionInvocation (c.table.id k) (← ts.mapM ty) (← args.mapM (readPure c ty n)))
      else none
    | .expr [.expr [.atom "as", .expr [.atom "_", .atom "tuple.select", .atom i], _], e] => do
      pure (.TupleSelect (← readPure c ty n e) (i.toNat! + 1))
    | _ => none

/-- The predicate of a refinement: that of `readPure`, or what `c` reads it as. -/
def readPred (c : Ctx) (ty : Sexp → Option Ty) (p : Sexp) : Option Expr :=
  (readPure c ty 100 p).orElse fun _ => c.pred p

/-- No component of a tuple sort before the last is only named, and no later one mentions its name:
the names are those of the refinements of the components, on their own. -/
def ownRefinements (xs : List Sexp) : Bool :=
  !xs.dropLast.zipIdx.any fun
    | (.expr [.atom "!", _, .atom ":var", .atom _], _) => true
    | (.expr [.atom "!", _, .atom ":var", .atom y, .atom ":restrict", _], i) =>
      (xs.drop (i + 1)).any (sexpMentions y)
    | _ => false

mutual
/-- The type that a sort reads as, of integers, booleans, the type parameters `B` and those in scope,
sorts and refinements, where it is one of these. -/
def readSortTy (c : Ctx) (B : List String) : Nat → Sexp → Option Ty
  | 0, _ => none
  | n + 1, s =>
    match s with
    | .atom "Int" => some .IntegerType
    | .atom "Bool" => some .BooleanType
    | .atom "Real" => some .RealType
    | .atom "String" => some .StringType
    | .atom "Char" => some .CharType
    | .atom "UnitTuple" => some .UnitType
    | .expr [.atom "_", .atom "BitVec", .atom w] =>
      if !w.isEmpty && w.all Char.isDigit then some (.BVType true w.toNat!) else none
    | .expr [.atom "!", .expr [.atom "_", .atom "BitVec", .atom w], .atom ":unsigned"] =>
      if !w.isEmpty && w.all Char.isDigit then some (.BVType false w.toNat!) else none
    | .atom a =>
      if let some t := fpSortTy (.atom a) then some t else
      if B.contains a || c.params.contains a then some (.TypeParameter a)
      else if c.table.kind a == "sort" then some (.ADTType (c.table.id a) [])
      else if c.table.kind a == "usort" then some (.TypeParameter a)
      else none
    | .expr [.atom "!", base, .atom ":var", .atom y, .atom ":restrict", p] => do
      pure (.RefinementType y (← readSortTy c B n base) (← readPred c (readSortTy c B n) p))
    | .expr [.atom "_", .atom "FloatingPoint", e, s] =>
      fpSortTy (.expr [.atom "_", .atom "FloatingPoint", e, s])
    | .expr [.atom "Array", k, v] => do
      pure (.MapType (← readSortTy c B n k) (← readSortTy c B n v))
    | .expr [.atom "Set", a] => do pure (.SetType (← readSortTy c B n a))
    | .expr [.atom "Bag", a] => do pure (.BagType (← readElemTy c B n a))
    | .expr (.atom "Tuple" :: xs) => do
      -- a component that is named may be refined, and the components after it may depend on it
      let cs ← xs.mapM fun
        | .expr [.atom "!", base, .atom ":var", .atom y] => do
          pure (some y, ← readSortTy c B n base)
        | .expr [.atom "!", base, .atom ":var", .atom y, .atom ":restrict", p] => do
          pure (some y, .RefinementType y (← readSortTy c B n base) (← readPred c (readSortTy c B n) p))
        | s => do pure (none, ← readSortTy c B n s)
      match cs.reverse with
      | (_, U) :: rest =>
        -- as Inox reads it, the tuple is dependent where a component before the last is named
        if rest.all (·.1.isNone) then pure (.TupleType (cs.map (·.2)))
        else do
          let ps ← rest.reverse.mapM fun
            | (some y, T) => some (Param.Param y T)
            | (none, _) => none
          pure (.SigmaType ps U)
      | [] => pure (.TupleType [])
    | .expr (.atom "->" :: xs) =>
      -- a function sort with a parameter that is only named, or whose name a later sort mentions,
      -- is dependent: its parameters are all named, and the sorts after one may depend on it
      let named := fun (i : Nat) (p : Sexp) => match p with
        | .expr [.atom "!", _, .atom ":var", .atom _] => true
        | .expr [.atom "!", _, .atom ":var", .atom y, .atom ":restrict", _] =>
          (xs.drop (i + 1)).any (sexpMentions y)
        | _ => false
      if xs.dropLast.zipIdx.any (fun (p, i) => named i p)
      then do
        let ps ← xs.dropLast.mapM fun
          | .expr [.atom "!", base, .atom ":var", .atom y] => do
            pure (Param.Param y (← readSortTy c B n base))
          | .expr [.atom "!", base, .atom ":var", .atom y, .atom ":restrict", p] => do
            pure (Param.Param y (.RefinementType y (← readSortTy c B n base) (← readPred c (readSortTy c B n) p)))
          | _ => none
        pure (.PiType ps (← readSortTy c B n (← xs.getLast?)))
      else do
        let Ts ← xs.mapM (readSortTy c B n)
        match Ts.reverse with
        | U :: rest => pure (.FunctionType rest.reverse U)
        | [] => none
    | .expr (.atom a :: args) =>
      if c.table.kind a == "sort" then do
        -- the encoder's sorts of bags and of their trees have the sort of the elements
        let arg := if ["Bag", "BagTree"].contains (c.table.id a |>.takeWhile (· != '$')).toString
          then readElemTy c B n else readSortTy c B n
        pure (.ADTType (c.table.id a) (← args.mapM arg))
      else none
    | _ => none

/-- The type that a sort of the elements of bags reads as. Inox prints a tuple of refined types and a
dependent tuple alike, which have the same values: where no component depends on another, it is read as
the former, which `Inox.Encoded.Refines` relates to the type of the elements. -/
def readElemTy (c : Ctx) (B : List String) : Nat → Sexp → Option Ty
  | 0, _ => none
  | n + 1, s =>
    match s with
    | .expr (.atom "Tuple" :: xs) =>
      if ownRefinements xs then do pure (.TupleType (← xs.mapM (readElemTy c B n)))
      else readSortTy c B n s
    | .expr [.atom "!", base, .atom ":var", .atom y, .atom ":restrict", p] => do
      pure (.RefinementType y (← readElemTy c B n base) (← readPred c (readSortTy c B n) p))
    | s => readSortTy c B n s
end

/-- The type that a type argument of a call reads as. -/
def tyOf (c : Ctx) (s : Sexp) : Ty := (readSortTy c [] 100 s).getD (readTy s)

/-- The type that a sort reads as without its refinements. -/
def erasedTy (c : Ctx) (s : Sexp) : Option Ty := (readSortTy c [] 100 (eraseSort s)).map erase

/-- The type parameters in the sorts `s`, without refinements, that the table doesn't have. -/
partial def openAtoms (t : Table) : Sexp → List String
  | .atom a => if a.contains '!' && t.kind a == "" then [a] else []
  | .expr xs => xs.foldl (fun l x => (openAtoms t x).foldl (fun l a => l.insert a) l) []

/-- The type of a parameter of a lambda or of a quantifier. -/
def paramTyOf (c : Ctx) (sort : Sexp) : Option Ty :=
  (readSortTy c [] 100 sort).orElse fun _ =>
    readSortTy { c with params := c.params ++ openAtoms c.table (eraseSort sort) } [] 100 sort

/-- The width of the bit-vectors of a sort. -/
def sortWidth : Sexp → Option Int
  | .expr [.atom "_", .atom "BitVec", .atom w] =>
    if !w.isEmpty && w.all Char.isDigit then some w.toNat! else none
  | .expr (.atom "!" :: s :: _) => sortWidth s
  | _ => none

/-- The bits of `v` at the width `w`, as a binary literal. -/
def binOf (w : Nat) (v : Int) : String :=
  "#b" ++ String.ofList ((List.range w).reverse.map fun i =>
    if (v % (2 ^ w : Int)).toNat.testBit i then '1' else '0')

/-- Whether `l` is the literal of `v` at the width `w`, signed where `sg`, as Inox prints it. -/
def bvLitOf (sg : Bool) (w : Nat) (v : Int) : Sexp → Bool
  | .atom a => sg && a == binOf w v
  | .expr [.atom "!", .atom a, .atom ":unsigned"] => !sg && a == binOf w v
  | _ => false

/-- The width, the signedness and the rounding mode of a conversion of the floating-point number
`x` to a bit-vector, of which `b` is the term, as Inox prints it:
SMT-LIB leaves the conversion of NaN, of infinities and of the numbers out of range unspecified,
so Inox prints them as its semantics has them, NaN as `0` and the others saturated, around the
conversion of SMT-LIB. -/
def fpToBVOf (x : Sexp) : Sexp → Option (Int × Bool × Sexp)
  | .expr [.atom "ite", .expr [.atom "fp.isNaN", x1], z,
      .expr [.atom "ite", .expr [.atom "fp.geq", r1,
          .expr [.expr [.atom "_", .atom "to_fp", .atom ne1, .atom ns1], .atom "roundTowardPositive",
            hiB]], hiV,
        .expr [.atom "ite", .expr [.atom "fp.lt", r2,
            .expr [.expr [.atom "_", .atom "to_fp", .atom ne2, .atom ns2],
              .atom "roundTowardNegative", loB]], loV,
          .expr [.expr [.atom "_", .atom op, .atom ws], m, x2]]]] =>
    match numeral ws with
    | some w =>
      let sg := op == "fp.to_sbv"
      let wn := w.toNat
      let lo : Int := if sg then -(2 ^ (wn - 1) : Int) else 0
      let hi : Int := if sg then (2 ^ (wn - 1) : Int) else 2 ^ wn
      let r := Sexp.expr [.atom "fp.roundToIntegral", m, x]
      if (op == "fp.to_sbv" || op == "fp.to_ubv") && 0 < w && x1 == x && x2 == x && r1 == r &&
          r2 == r && ne1 == ne2 && ns1 == ns2 && bvLitOf sg wn 0 z && bvLitOf sg wn (hi - 1) hiV &&
          bvLitOf sg wn lo loV && bvLitOf true (wn + 2) hi hiB && bvLitOf true (wn + 2) lo loB then
        some (w, sg, m)
      else none
    | none => none
  | _ => none
/-- The operations on bit-vectors whose result has the width of their first operand. -/
def bvSameWidth : List String :=
  ["bvadd", "bvsub", "bvmul", "bvneg", "bvnot", "bvand", "bvor", "bvxor", "bvshl", "bvashr",
    "bvlshr", "bvudiv", "bvsdiv", "bvurem", "bvsrem", "bvsmod"]

/-- The width of the bit-vectors that a term of the input is, where the term tells it: the
sort of a variable, the digits of a literal, and the operations on bit-vectors. -/
def widthOf (c : Ctx) : Nat → Sexp → Option Int
  | 0, _ => none
  | n + 1, s =>
    match s with
    | .atom a =>
      if a.startsWith "#b" then some (a.length - 2)
      else if a.startsWith "#x" then some (4 * (a.length - 2))
      else (c.table.sorts.lookup a).bind sortWidth
    | .expr [.atom "!", e, .atom ":signed"] | .expr [.atom "!", e, .atom ":unsigned"] =>
      widthOf c n e
    | .expr [.expr [.atom "_", .atom "extract", .atom i, .atom "0"], _] => (numeral i).map (· + 1)
    | .expr [.expr [.atom "_", .atom "int2bv", .atom w], _] => numeral w
    | .expr [.expr [.atom "_", .atom "zero_extend", .atom k], e]
    | .expr [.expr [.atom "_", .atom "sign_extend", .atom k], e] => do
      pure ((← numeral k) + (← widthOf c n e))
    | .expr [.atom "ite", _, a, _] => widthOf c n a
    | .expr (.atom op :: a :: _) => if bvSameWidth.contains op then widthOf c n a else none
    | _ => none

/-- The expression that `s` reads as, or what it has that isn't read. A sum or a product of more
than two operands, which the printer and the lowering make of nested ones, is read nested to the
right, which is the same where they are integers. -/
def readExpr (c : Ctx) : Nat → Sexp → Except String Expr
  | 0, _ => .error "a term too deep"
  | n + 1, s =>
    match s with
    | .atom a =>
      if !a.isEmpty && a.all Char.isDigit then .ok (.IntegerLiteral a.toNat!)
      else if a == "true" then .ok (.BooleanLiteral true)
      else if a == "false" then .ok (.BooleanLiteral false)
      -- the value of the unit type, which the certificate writes `tuple.unit`
      else if a == "tuple.unit" then .ok .UnitLiteral
      else if let some cs := strChars a then .ok (.StringLiteral cs)
      else if a.startsWith "#b" then
        let bits := a.toList.drop 2
        .ok (.BVLiteral true bits.length
          (bits.foldl (fun n b => 2 * n + if b == '1' then 1 else 0) 0))
      else if let some rm := roundingMode a then .ok rm
      else if a.startsWith "#x" then
        let ds := a.toList.drop 2
        .ok (.BVLiteral true (4 * ds.length) (hexValue ds))
      else if c.table.kind a == "uninterpreted" then .ok (.UninterpretedCall (c.table.id a) [] [])
      else if c.table.kind a == "function" then .ok (.FunctionInvocation (c.table.id a) [] [])
      else if c.table.kind a == "constructor" then .ok (.ADT (c.table.id a) [] [])
      else if a.contains '!' then .ok (.Variable a)
      else .error a
    | .expr [.atom "not", a] => do pure (mkNot (← readExpr c n a))
    | .expr [.atom "+", a, b] => do pure (.Plus (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "-", a, b] => do pure (.Minus (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "-", a] => do pure (.UMinus (← readExpr c n a))
    | .expr [.atom "*", a, b] => do pure (.Times (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvadd", a, b] => do pure (.Plus (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "str.++", a, b] => do
      pure (.StringConcat (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "str.len", a] => do pure (.StringLength (← readExpr c n a))
    | .expr [.atom "str.substr", a, b, d] => do
      pure (.SubString (← readExpr c n a) (← readExpr c n b) (← readExpr c n d))
    | .expr (.atom "+" :: a :: b :: d :: es) => do
      pure (.Plus (← readExpr c n a) (← readExpr c n (.expr (.atom "+" :: b :: d :: es))))
    | .expr (.atom "*" :: a :: b :: d :: es) => do
      pure (.Times (← readExpr c n a) (← readExpr c n (.expr (.atom "*" :: b :: d :: es))))
    | .expr [.atom "div", a, b] => do pure (.Division (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "mod", a, b] => do pure (.Modulo (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "<", a, b] => do pure (.LessThan (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom ">", a, b] => do pure (.GreaterThan (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "<=", a, b] => do pure (.LessEquals (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom ">=", a, b] => do
      pure (.GreaterEquals (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "=", a, b] => do pure (mkEquals (← readExpr c n a) (← readExpr c n b))
    | .expr (.atom "and" :: as) => do pure (mkAnd (← as.mapM (readExpr c n)))
    | .expr (.atom "or" :: as) => do pure (mkOr (← as.mapM (readExpr c n)))
    | .expr [.atom "=>", a, b] => do pure (mkImplies (← readExpr c n a) (← readExpr c n b))
    | e@(.expr [.atom "ite", i, a, b]) =>
      -- the conversion of a floating-point number to a bit-vector repeats the number
      match i with
      | .expr [.atom "fp.isNaN", x] =>
        match fpToBVOf x e with
        | some (w, sg, m) => do pure (.FPToBV w sg (← readExpr c n m) (← readExpr c n x))
        | none => do pure (mkIte (← readExpr c n i) (← readExpr c n a) (← readExpr c n b))
      | _ => do pure (mkIte (← readExpr c n i) (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "let", .expr [.expr [.atom x, a]], b] =>
      -- as Inox printed the conversion before it repeated the number
      match fpToBVOf (.atom x) b with
      | some (w, sg, m) => do pure (.FPToBV w sg (← readExpr c n m) (← readExpr c n a))
      | none => do pure (.Let x (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "let", .expr (bs@(_ :: _)), b] => do
      let ps ← bs.mapM fun
        | .expr [.atom x, a] => .ok (x, a)
        | _ => .error "a let binding"
      -- SMT-LIB `let` binds in parallel; nesting `Let` matches it when no later value mentions
      -- an earlier bound name
      if ps.zipIdx.any fun ((x, _), i) =>
          (ps.drop (i + 1)).any fun (_, a) => sexpMentions x a then
        .error "a parallel let binding"
      else
        ps.foldrM (fun (x, a) acc => do pure (.Let x (← readExpr c n a) acc)) (← readExpr c n b)
    | .expr [.atom "assume", p, b] => do pure (mkAssume (← readExpr c n p) (← readExpr c n b))
    | .expr [.atom "as", .atom "bag.empty", t] => pure (.FiniteBag [] (tyOf c t))
    -- a bag of one element, which Inox prints without its sort (`annotate`)
    | .expr [.atom "bag.singleton", e, k] => do
      match c.elem with
      | some t => pure (.FiniteBag [.ExprPair (← readExpr c n e) (← readExpr c n k)] t)
      | none => .error "a bag of one element of an unknown sort"
    | .expr [.atom "bag.singletonOf", t, e, k] => do
      pure (.FiniteBag [.ExprPair (← readExpr c n e) (← readExpr c n k)] (tyOf c t))
    | .expr [.atom "as", .atom "emptyset", t] => pure (.FiniteSet [] (tyOf c t))
    | .expr [.atom "/", .expr [.atom "-", .atom a], .atom b] =>
      if !a.isEmpty && a.all Char.isDigit && !b.isEmpty && b.all Char.isDigit then
        pure (.FractionLiteral (-(a.toNat! : Int)) b.toNat!)
      else do
        pure (.Division (.UMinus (← readExpr c n (.atom a))) (← readExpr c n (.atom b)))
    | .expr [.atom "/", .atom a, .atom b] =>
      if !a.isEmpty && a.all Char.isDigit && !b.isEmpty && b.all Char.isDigit then
        pure (.FractionLiteral a.toNat! b.toNat!)
      else do pure (.Division (← readExpr c n (.atom a)) (← readExpr c n (.atom b)))
    | .expr [.atom "/", a, b] => do pure (.Division (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvudiv", a, b] | .expr [.atom "bvsdiv", a, b] => do
      pure (.Division (← readExpr c n a) (← readExpr c n b))
    -- floating point: a literal of its sign, exponent and significand, whose integer is that of
    -- their bits in this order, with the hidden bit in the width of the significand
    | .expr [.atom "fp", .atom sg, .atom ex, .atom sig] =>
      match binLit sg, binLit ex, binLit sig with
      | some (1, b), some (e, x), some (m, y) =>
        pure (.FPLiteral e (m + 1) ((b * 2 ^ e + x) * 2 ^ m + y))
      | _, _, _ => .error "fp"
    | .expr [.atom "fp.eq", a, b] => do pure (.FPEquals (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "fp.lt", a, b] => do pure (.FPLessThan (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "fp.gt", a, b] => do
      pure (.FPGreaterThan (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "fp.leq", a, b] => do
      pure (.FPLessEquals (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "fp.geq", a, b] => do
      pure (.FPGreaterEquals (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "fp.isZero", a] => do pure (.FPIsZero (← readExpr c n a))
    | .expr [.atom "fp.isInfinite", a] => do pure (.FPIsInfinite (← readExpr c n a))
    | .expr [.atom "fp.isNaN", a] => do pure (.FPIsNaN (← readExpr c n a))
    | .expr [.atom "fp.isNegative", a] => do pure (.FPIsNegative (← readExpr c n a))
    | .expr [.atom "fp.isPositive", a] => do pure (.FPIsPositive (← readExpr c n a))
    | .expr [.atom "fp.isNormal", a] => do pure (.FPIsNormal (← readExpr c n a))
    | .expr [.atom "fp.isSubnormal", a] => do pure (.FPIsSubnormal (← readExpr c n a))
    | .expr [.atom "fp.add", m, a, b] => do
      pure (.FPAdd (← readExpr c n m) (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "fp.sub", m, a, b] => do
      pure (.FPSub (← readExpr c n m) (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "fp.mul", m, a, b] => do
      pure (.FPMul (← readExpr c n m) (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "fp.div", m, a, b] => do
      pure (.FPDiv (← readExpr c n m) (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "fp.fma", m, a, b, d] => do
      pure (.FPFMA (← readExpr c n m) (← readExpr c n a) (← readExpr c n b) (← readExpr c n d))
    | .expr [.atom "fp.neg", a] => do pure (.FPUMinus (← readExpr c n a))
    | .expr [.atom "fp.abs", a] => do pure (.FPAbs (← readExpr c n a))
    | .expr [.atom "fp.max", a, b] => do pure (.FPMax (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "fp.min", a, b] => do pure (.FPMin (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "fp.sqrt", m, a] => do pure (.Sqrt (← readExpr c n m) (← readExpr c n a))
    | .expr [.atom "fp.roundToIntegral", m, a] => do
      pure (.FPRound (← readExpr c n m) (← readExpr c n a))
    | .expr [.atom "fp.to_real", a] => do pure (.FPToReal (← readExpr c n a))
    -- a conversion from another format, or from a bit-vector, and the bits of a bit-vector
    | .expr [.expr [.atom "_", .atom "to_fp", .atom e, .atom s], m, a] =>
      match numeral e, numeral s with
      | some e, some s => do pure (.FPCast e s (← readExpr c n m) (← readExpr c n a))
      | _, _ => .error "to_fp"
    | .expr [.expr [.atom "_", .atom "to_fp_unsigned", .atom e, .atom s], m, a] =>
      match numeral e, numeral s with
      | some e, some s => do pure (.FPCast e s (← readExpr c n m) (← readExpr c n a))
      | _, _ => .error "to_fp_unsigned"
    | .expr [.expr [.atom "_", .atom "to_fp", .atom e, .atom s], a] =>
      match numeral e, numeral s with
      | some e, some s => do pure (.FPFromBinary e s (← readExpr c n a))
      | _, _ => .error "to_fp"
    -- the operations on bit-vectors, of operands of the signedness of the operation, as Inox
    -- prints them
    | .expr [.atom "bvsub", a, b] => do pure (.Minus (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvmul", a, b] => do pure (.Times (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvneg", a] => do pure (.UMinus (← readExpr c n a))
    | .expr [.atom "bvurem", a, b] | .expr [.atom "bvsrem", a, b] => do
      pure (.Remainder (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvsmod", a, b] => do pure (.Modulo (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvult", a, b] | .expr [.atom "bvslt", a, b] => do
      pure (.LessThan (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvule", a, b] | .expr [.atom "bvsle", a, b] => do
      pure (.LessEquals (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvugt", a, b] | .expr [.atom "bvsgt", a, b] => do
      pure (.GreaterThan (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvuge", a, b] | .expr [.atom "bvsge", a, b] => do
      pure (.GreaterEquals (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvnot", a] => do pure (.BVNot (← readExpr c n a))
    | .expr [.atom "bvand", a, b] => do pure (.BVAnd (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvor", a, b] => do pure (.BVOr (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvxor", a, b] => do pure (.BVXor (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvshl", a, b] => do
      pure (.BVShiftLeft (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvashr", a, b] => do
      pure (.BVAShiftRight (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bvlshr", a, b] => do
      pure (.BVLShiftRight (← readExpr c n a) (← readExpr c n b))
    -- the conversions between bit-vectors and integers
    | .expr [.atom "bv2nat", a] => do pure (.BVToInt (← readExpr c n a))
    | .expr [.expr [.atom "_", .atom "int2bv", .atom w], a] =>
      match numeral w with
      | some w => do pure (.IntToBV w true (← readExpr c n a))
      | none => .error "int2bv"
    -- a narrowing, which Inox prints as the extraction of the low bits
    | .expr [.expr [.atom "_", .atom "extract", .atom i, .atom "0"], e] =>
      match numeral i with
      | some i => do pure (.BVNarrowingCast (← readExpr c n e) (i + 1))
      | none => .error "extract"
    -- a widening, by the sign of a signed bit-vector and by zeros of an unsigned one, to the
    -- width of the operand and the extension
    | .expr [.expr [.atom "_", .atom "zero_extend", .atom k], e]
    | .expr [.expr [.atom "_", .atom "sign_extend", .atom k], e] =>
      match numeral k, widthOf c 100 e with
      | some k, some w => do pure (.BVWideningCast (← readExpr c n e) (k + w))
      | _, _ => .error "an extension of a bit-vector of unknown width"
    | .expr [.atom "!", .atom a, .atom ":char"] =>
      if a.startsWith "#x" && a.length == 6 then .ok (.CharLiteral (hexValue (a.toList.drop 2)))
      else .error "a character"
    | .expr [.atom "!", e, .atom ":unsigned"] => do pure (.BVSignedToUnsigned (← readExpr c n e))
    | .expr [.atom "!", e, .atom ":signed"] => do pure (.BVUnsignedToSigned (← readExpr c n e))
    | .expr [.expr [.atom "as", .atom "const", .expr [.atom "Array", k, v]], d] => do
      pure (.FiniteMap [] (← readExpr c n d) (tyOf c k) (tyOf c v))
    | .expr [.atom "select", m, k] => do pure (.MapApply (← readExpr c n m) (← readExpr c n k))
    | .expr [.atom "store", m, k, w] => do
      pure (.MapUpdated (← readExpr c n m) (← readExpr c n k) (← readExpr c n w))
    | .expr [.atom "insert", a, e] => do pure (.SetAdd (← readExpr c n a) (← readExpr c n e))
    | .expr (.atom "insert" :: a :: e :: e' :: es) => do
      (e' :: es).foldlM (fun acc x => do pure (.SetAdd acc (← readExpr c n x)))
        (.SetAdd (← readExpr c n a) (← readExpr c n e))
    | .expr [.atom "member", e, a] => do
      pure (.ElementOfSet (← readExpr c n e) (← readExpr c n a))
    | .expr [.atom "subset", a, b] => do pure (.SubsetOf (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "union", a, b] => do pure (.SetUnion (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "intersection", a, b] => do
      pure (.SetIntersection (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "setminus", a, b] => do
      pure (.SetDifference (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bag.insert", b, e] => do
      pure (.BagAdd (← readExpr c n b) (← readExpr c n e))
    | .expr [.atom "bag.union", a, b] => do
      pure (.BagUnion (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bag.difference", a, b] => do
      pure (.BagDifference (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bag.intersection", a, b] => do
      pure (.BagIntersection (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "map.merge", m, a, b] => do
      pure (.MapMerge (← readExpr c n m) (← readExpr c n a) (← readExpr c n b))
    | .expr [.atom "bag.multiplicity", e, b] => do
      pure (.MultiplicityInBag (← readExpr c n e) (← readExpr c n b))
    | .expr [.expr [.atom "as", .expr [.atom "_", .atom "is", .atom k], _], e] => do
      pure (.IsConstructor (← readExpr c n e) (c.table.id k))
    | .expr [.expr [.atom "_", .atom "is", .atom k], e] => do
      pure (.IsConstructor (← readExpr c n e) (c.table.id k))
    | .expr [.expr [.atom "as", .expr [.atom "_", .atom "tuple.select", .atom i], _], e] => do
      pure (.TupleSelect (← readExpr c n e) (i.toNat! + 1))
    | .expr (.expr [.atom "as", .atom "tuple", _] :: args) => do
      pure (.Tuple (← args.mapM (readExpr c n)))
    | .expr [.atom "lambda", .expr ps, b] => do
      let ps ← ps.mapM fun
        | .expr [.atom x, sort] =>
          -- a sort with refinements is read with them: without, the lambda would take more values
          match paramTyOf c sort with
          | some t => pure (Param.Param x t)
          | none => .error s!"the sort of the parameter {x}"
        | _ => .error "a parameter"
      pure (.Lambda ps (← readExpr c n b))
    | .expr [.atom "forall", .expr ps, b] | .expr [.atom "exists", .expr ps, b] => do
      let q := match s with
        | .expr (.atom q :: _) => q
        | _ => ""
      let ps ← ps.mapM fun
        | .expr [.atom x, sort] =>
          -- the values of a sort without its refinements aren't all those that the quantifier is of
          match paramTyOf { c with pred := fun p => (readExpr c n p).toOption } sort with
          | some t => pure (Param.Param x t)
          | none => .error s!"the sort of the parameter {x}"
        | _ => .error "a parameter"
      let b ← readExpr c n b
      -- an existential quantifier is the negation of the universal one of the negation
      pure (if q == "forall" then .Forall ps b else .PropNot (.Forall ps (mkNot b)))
    | .expr (.expr [.atom "as", .atom "@", _] :: f :: args) => do
      pure (.Application (← readExpr c n f) (← args.mapM (readExpr c n)))
    | .expr [.atom "as", .atom k, .expr (.atom t :: ts)] =>
      if c.table.kind k == "constructor" then pure (.ADT (c.table.id k) (ts.map (tyOf c)) [])
      else if c.table.kind k == "function" then
        pure (.FunctionInvocation (c.table.id k) ((Sexp.atom t :: ts).map (tyOf c)) [])
      else if c.table.kind k == "uninterpreted" then
        pure (.UninterpretedCall (c.table.id k) ((Sexp.atom t :: ts).map (tyOf c)) [])
      else .error (c.table.kind k ++ " " ++ k)
    | .expr (.expr [.atom "as", .atom k, .expr ts] :: args) => do
      let args ← args.mapM (readExpr c n)
      match c.table.kind k, args with
      | "constructor", _ => pure (.ADT (c.table.id k) ((ts.drop 1).map (tyOf c)) args)
      | "selector", [e] => pure (.ADTSelector e (c.table.field k))
      | "function", _ => pure (.FunctionInvocation (c.table.id k) (ts.map (tyOf c)) args)
      | "uninterpreted", _ => pure (.UninterpretedCall (c.table.id k) (ts.map (tyOf c)) args)
      | kind, _ => .error (kind ++ " " ++ k)
    | .expr [.atom "error", _, _] => pure .Error
    | .expr (.atom k :: args) =>
      if c.table.kind k == "function" then do
        pure (.FunctionInvocation (c.table.id k) [] (← args.mapM (readExpr c n)))
      else if c.table.kind k == "uninterpreted" then do
        pure (.UninterpretedCall (c.table.id k) [] (← args.mapM (readExpr c n)))
      else if c.table.kind k == "constructor" then do
        pure (.ADT (c.table.id k) [] (← args.mapM (readExpr c n)))
      else if c.table.kind k == "selector" then do
        match ← args.mapM (readExpr c n) with
        | [e] => pure (.ADTSelector e (c.table.field k))
        | _ => .error k
      else .error k
    | .expr (.expr [.atom "as", .atom a, _] :: _) => .error a
    | .expr (.expr [.atom "as", .expr (.atom "_" :: .atom a :: _), _] :: _) => .error a
    | _ => .error s!"the term {String.ofList (s.serialize.toList.take 60)}"

/-- The types of the parameters of the quantifiers of a term, as `readExpr` reads them, in order. -/
partial def quantTysIn (c : Ctx) : Sexp → List (Option Ty)
  | .expr [.atom q, .expr ps, b] =>
    (if q == "forall" || q == "exists" then ps.filterMap fun
        | .expr [.atom _, sort] =>
          some (paramTyOf { c with pred := fun p => (readExpr c 1000 p).toOption } sort)
        | _ => none
      else ps.flatMap (quantTysIn c)) ++ quantTysIn c b
  | .expr xs => xs.flatMap (quantTysIn c)
  | .atom _ => []

/-! ## The definitions of the input -/

/-- The sections of a certificate of the given name. -/
def sectionOf (certificate : Sexp) (name : String) : List Sexp :=
  match certificate with
  | .expr sections => sections.flatMap fun
    | .expr (.atom a :: rest) => if a == name then rest else []
    | _ => []
  | _ => []

/-- The sorts of the input whose fields are read as types, with their type parameters and
their constructors. -/
def sortsOf (c : Ctx) (definitions : List Sexp) :
    List (Id × List Id × List (Id × List Param)) :=
  definitions.filterMap fun
    | .expr [.atom "declare-datatypes", .expr [.expr [.atom sort, _]], .expr [decl]] =>
      let (tps, ctors) : List String × List Sexp := match decl with
        | .expr [.atom "par", .expr tps, .expr ctors] =>
          (tps.filterMap fun | .atom a => some a | _ => none, ctors)
        | .expr ctors => ([], ctors)
        | _ => ([], [])
      let c := { c with params := tps ++ c.params }
      let c := { c with pred := fun p => (readExpr c 1000 p).toOption }
      let ctors := ctors.mapM fun (ctor : Sexp) => match ctor with
        | .expr (.atom k :: fields) => do
          let ps ← fields.mapM fun (field : Sexp) => match field with
            | .expr [.atom f, s] => (readSortTy c tps 100 s).map (Param.Param (c.table.field f))
            | _ => none
          pure (c.table.id k, ps)
        | _ => none
      ctors.map fun ctors => (c.table.id sort, tps, ctors)
    | _ => none

/-- A function of the input as it is read: its name, its type parameters, its parameters and its
body. -/
structure Fun where
  name : Id
  tparams : List Id
  params : List Id
  body : Sexp
  ctx : Ctx
  /-- The sorts of its parameters and its result, as the definition gives them. -/
  sorts : List Sexp
  ret : Sexp

/-- The functions that the definitions of the input give. -/
def funsOf (c : Ctx) (definitions : List Sexp) : List Fun :=
  definitions.filterMap fun d =>
    let read (tparams : List String) (f : String) (params : List Sexp) (ret body : Sexp) :
        Option Fun :=
      -- the sorts of the parameters, which give the widths of the bit-vectors (`widthOf`)
      do
        let ss : List (String × Sexp) ← params.mapM fun
          | .expr [.atom p, sort] => some (p, sort)
          | _ => none
        let elem := match tparams with
          | [] => c.elem
          | [a] => some (.TypeParameter a)
          | _ => none
        let table := { c.table with sorts := ss ++ c.table.sorts }
        pure ⟨c.table.id f, tparams, ss.map (·.1), body,
          { c with table := table, params := tparams ++ c.params, elem := elem }, ss.map (·.2), ret⟩
    match d with
    | .expr [.atom def_, .expr [.atom "par", .expr tps,
        .expr [.atom f, .expr params, ret, body]]] =>
      if def_ == "define-fun" || def_ == "define-fun-rec" then
        read (tps.filterMap fun | .atom a => some a | _ => none) f params ret body
      else none
    | .expr [.atom def_, .atom f, .expr params, ret, body] =>
      if def_ == "define-fun" || def_ == "define-fun-rec" then read [] f params ret body
      else none
    | _ => none

/-- The invariants that the definitions give, by the symbols of their sorts, as functions with the names
of the sorts. -/
def invsOf (c : Ctx) (definitions : List Sexp) : List (String × Fun) :=
  definitions.filterMap fun d =>
    let read (tparams : List Sexp) (x sort body : Sexp) : Option (String × Fun) := do
      let s ← match sort with
        | .atom s | .expr (.atom s :: _) => some s
        | _ => none
      let head : Sexp := .expr [.atom s, .expr [.expr [x, sort]], .atom "Bool", body]
      let f ← (funsOf c [.expr [.atom "define-fun", .expr [.atom "par", .expr tparams, head]]]).head?
      pure (s, f)
    match d with
    | .expr [.atom "datatype-invariant", .expr [.atom "par", .expr tps, x, sort, body]] =>
      read tps x sort body
    | .expr [.atom "datatype-invariant", x, sort, body] => read [] x sort body
    | _ => none

/-- The body of each function after the encoders, as the `function` lines of the input give
it, by the symbol of the function. -/
def encodedBodies (input : List Sexp) : List (String × Sexp) :=
  input.filterMap fun
    | .expr (.atom "function" :: head :: .expr [.atom "encoded", body] :: _) =>
      let name := match head with
        | .expr (.expr [.atom "as", .atom f, _] :: _) => some f
        | .expr [.atom "as", .atom f, _] => some f
        | .expr (.atom f :: _) => some f
        | .atom f => some f
        | _ => none
      name.map fun f => (f, body)
    | _ => none

/-- The symbols that the certificate says the encoders made. -/
def encoderSymbols (certificate : Sexp) : List String :=
  (sectionOf certificate "lowering").flatMap fun
    | .expr (.atom "encoders" :: rows) => rows.flatMap fun
      | .expr (_ :: symbols) => symbols.filterMap fun | .atom a => some a | _ => none
      | _ => []
    | _ => []

end Inox.Input
