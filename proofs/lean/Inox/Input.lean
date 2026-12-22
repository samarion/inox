/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Sexp
import Inox.EncodesCheck

/-!
# The input of a certificate in the semantics

The `input` section of a certificate holds the definitions of the program that the solver was
given and each constraint with the term that the encoders make of it, and the body of each
function after the encoders. This module reads them as expressions of the semantics
(`readExpr`), for the expressions that the theorem on the encoder of bags covers
(`Inox.Encoded.Encodes`), decides whether an encoded expression is what the encoder makes of
its expression (`encodesCheck`), and states what that gives for a certificate
(`covers_encoded`): where its constraints all evaluate to `true` in a program that has the
functions of the input, so do their encoded terms in a program that has their bodies after the
encoders and that defines the datatype of the encoder as the encoder does, on values of the
free variables that relate.

`covers` says of a certificate which of its constraints the theorem covers, and what the first
of the others has that isn't read.
-/

namespace Inox.Input

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Typing Logos

/-! ## Propositions of the input

The semantics has terms of their own for the propositions, which evaluation doesn't decide: the
quantifiers, and the connectives, conditions, equalities and assumptions of propositions. The
reader makes them as the embedding of Inox in the semantics does (`Embedding.isProposition`). -/

/-- Whether an expression that is read is a proposition, where the functions of `props` are
those whose bodies are propositions, so that their calls are too. -/
def isProp (e : Expr) (props : List Id := []) : Bool := match e with
  | .Forall _ _ | .PropAnd _ | .PropOr _ | .PropImplies _ _ | .PropNot _ | .PropEquals _ _
  | .ExtEquals _ _ | .ExtElementOfSet _ _ | .ExtSubsetOf _ _ => true
  | .FunctionInvocation f _ _ => props.contains f
  | .IfExpr _ t f | .PropIf _ t f => isProp t props || isProp f props
  | .Assume _ b | .PropAssume _ b | .Let _ _ b => isProp b props
  | _ => false

def mkNot (a : Expr) (props : List Id := []) : Expr :=
  if isProp a props then .PropNot a else .Not a
def mkAnd (es : List Expr) (props : List Id := []) : Expr :=
  if es.any (isProp · props) then .PropAnd es else .And es
def mkOr (es : List Expr) (props : List Id := []) : Expr :=
  if es.any (isProp · props) then .PropOr es else .Or es
def mkImplies (a b : Expr) (props : List Id := []) : Expr :=
  if isProp a props || isProp b props then .PropImplies a b else .Implies a b
def mkEquals (a b : Expr) (props : List Id := []) : Expr :=
  if isProp a props || isProp b props then .PropEquals a b else .Equals a b
def mkIte (c a b : Expr) (props : List Id := []) : Expr :=
  if isProp c props then .PropIf c a b else .IfExpr c a b
def mkAssume (p b : Expr) (props : List Id := []) : Expr :=
  if isProp p props then .PropAssume p b else .Assume p b

/-! ## Reading the input -/

instance : Inhabited Kind := ⟨.int⟩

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

/-- The predicate of a refinement: one of `PureExpr`, or with equalities, connectives,
assumptions, calls, applications and selections, as the refinements of parameters have. -/
def readPure (c : Ctx) : Nat → Sexp → Option Expr
  | 0, _ => none
  | n + 1, s =>
    match s with
    | .atom a =>
      if !a.isEmpty && a.all Char.isDigit then some (.IntegerLiteral a.toNat!)
      else if a == "true" then some (.BooleanLiteral true)
      else if a == "false" then some (.BooleanLiteral false)
      -- the variables of the input, and those of the refinements of the types of typing symbols,
      -- which their names name by their depth (`Inox.alphaType`)
      else if a.contains '!' || a.startsWith "_r" then some (.Variable a)
      else none
    | .expr [.atom "not", a] => do pure (.Not (← readPure c n a))
    | .expr [.atom "+", a, b] => do pure (.Plus (← readPure c n a) (← readPure c n b))
    | .expr [.atom "-", a, b] => do pure (.Minus (← readPure c n a) (← readPure c n b))
    | .expr [.atom "-", a] => do pure (.UMinus (← readPure c n a))
    | .expr [.atom "*", a, b] => do pure (.Times (← readPure c n a) (← readPure c n b))
    | .expr [.atom "ite", a, b, d] => do
      pure (.IfExpr (← readPure c n a) (← readPure c n b) (← readPure c n d))
    | .expr [.atom "<", a, b] => do pure (.LessThan (← readPure c n a) (← readPure c n b))
    | .expr [.atom ">", a, b] => do pure (.GreaterThan (← readPure c n a) (← readPure c n b))
    | .expr [.atom "<=", a, b] => do pure (.LessEquals (← readPure c n a) (← readPure c n b))
    | .expr [.atom ">=", a, b] => do pure (.GreaterEquals (← readPure c n a) (← readPure c n b))
    | .expr [.atom "=", a, b] => do pure (.Equals (← readPure c n a) (← readPure c n b))
    | .expr (.atom "and" :: as) => do pure (.And (← as.mapM (readPure c n)))
    | .expr (.atom "or" :: as) => do pure (.Or (← as.mapM (readPure c n)))
    | .expr [.atom "=>", a, b] => do pure (.Implies (← readPure c n a) (← readPure c n b))
    | .expr [.atom "assume", a, b] => do pure (.Assume (← readPure c n a) (← readPure c n b))
    | .expr (.atom f :: args@(_ :: _)) =>
      if c.table.kind f == "function" then do
        pure (.FunctionInvocation (c.table.id f) [] (← args.mapM (readPure c n)))
      else if c.table.kind f == "uninterpreted" then do
        pure (.UninterpretedCall (c.table.id f) [] (← args.mapM (readPure c n)))
      else if c.table.kind f == "selector" then
        match args with
        | [e] => do pure (.ADTSelector (← readPure c n e) (c.table.field f))
        | _ => none
      else none
    | .expr [.expr [.atom "as", .expr [.atom "_", .atom "is", .atom k], _], e] => do
      pure (.IsConstructor (← readPure c n e) (c.table.id k))
    | .expr [.expr [.atom "_", .atom "is", .atom k], e] => do
      pure (.IsConstructor (← readPure c n e) (c.table.id k))
    | .expr [.expr [.atom "as", .atom k, _], e] =>
      if c.table.kind k == "selector" then do
        pure (.ADTSelector (← readPure c n e) (c.table.field k))
      else if k == "@" then do pure (.Application (← readPure c n e) [])
      else none
    | .expr (.expr [.atom "as", .atom "@", _] :: f :: args) => do
      pure (.Application (← readPure c n f) (← args.mapM (readPure c n)))
    | .expr [.expr [.atom "as", .expr [.atom "_", .atom "tuple.select", .atom i], _], e] => do
      pure (.TupleSelect (← readPure c n e) (i.toNat! + 1))
    | _ => none

/-- Whether the atom `a` occurs in `s`. -/
partial def sexpMentions (a : String) : Sexp → Bool
  | .atom b => b == a
  | .expr xs => xs.any (sexpMentions a)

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
      pure (.RefinementType y (← readSortTy c B n base) (← readPure c 100 p))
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
          pure (some y, .RefinementType y (← readSortTy c B n base) (← readPure c 100 p))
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
            pure (Param.Param y (.RefinementType y (← readSortTy c B n base) (← readPure c 100 p)))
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
      pure (.RefinementType y (← readElemTy c B n base) (← readPure c 100 p))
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

/-- The characters of a string literal of printable characters without quotes or escapes. -/
def strChars (a : String) : Option (List Int) :=
  let body := (a.toList.drop 1).dropLast
  if a.length ≥ 2 && a.startsWith "\"" && a.endsWith "\"" &&
      body.all (fun ch => ch != '"' && ch != '\\' && ' ' ≤ ch && ch ≤ '~') then
    some (body.map fun ch => (ch.toNat : Int))
  else none

/-- The width of the bit-vectors of a sort. -/
def sortWidth : Sexp → Option Int
  | .expr [.atom "_", .atom "BitVec", .atom w] =>
    if !w.isEmpty && w.all Char.isDigit then some w.toNat! else none
  | .expr (.atom "!" :: s :: _) => sortWidth s
  | _ => none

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
/-- The value of the hexadecimal digits of a literal. -/
def hexValue (ds : List Char) : Int :=
  ds.foldl (fun n d => 16 * n +
    if '0' ≤ d && d ≤ '9' then (d.toNat - '0'.toNat : Nat)
    else if 'a' ≤ d && d ≤ 'f' then (d.toNat - 'a'.toNat + 10 : Nat)
    else if 'A' ≤ d && d ≤ 'F' then (d.toNat - 'A'.toNat + 10 : Nat) else 0) 0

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
          match paramTyOf c sort with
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

/-! ## Kinds of types -/

/-- The type `T` where the type parameters are the types that `σ` gives. -/
partial def substTy (σ : List (Id × Ty)) : Ty → Ty
  | .TypeParameter a => (σ.lookup a).getD (.TypeParameter a)
  | .TupleType ts => .TupleType (ts.map (substTy σ))
  | .SetType t => .SetType (substTy σ t)
  | .BagType t => .BagType (substTy σ t)
  | .MapType k v => .MapType (substTy σ k) (substTy σ v)
  | .FunctionType ts t => .FunctionType (ts.map (substTy σ)) (substTy σ t)
  | .ADTType s ts => .ADTType s (ts.map (substTy σ))
  | t => t

/-- The parts of a type without refinements that are types: its own, and those of its parts. -/
partial def partsTy (T : Ty) : List Ty :=
  T :: match T with
    | .TupleType ts | .ADTType _ ts => ts.flatMap partsTy
    | .SetType t | .BagType t => partsTy t
    | .MapType k v => partsTy k ++ partsTy v
    | .FunctionType ts t => ts.flatMap partsTy ++ partsTy t
    | _ => []

/-- The types `l` with those of `ts` that are not among them. -/
def addTys (l ts : List Ty) : List Ty :=
  ts.foldl (fun l t => if l.any (tyEq t) then l else l ++ [t]) l

/-- A datatype of the input: its type parameters, and its constructors with the names of their
fields and the types of these without refinements. -/
structure Data where
  name : Id
  tparams : List Id
  ctors : List (Id × List (Id × Ty))

/-- The datatypes that the definitions of the input declare. A constructor with a field of a sort
that isn't read is left out. -/
def datasOf (c : Ctx) (definitions : List Sexp) : List Data :=
  definitions.flatMap fun
    | .expr [.atom "declare-datatypes", .expr sorts, .expr decls] =>
      (sorts.zip decls).filterMap fun
      | (.expr [.atom sort, _], decl) =>
        let (tps, ctors) : List String × List Sexp := match decl with
          | .expr [.atom "par", .expr tps, .expr ctors] =>
            (tps.filterMap fun | .atom a => some a | _ => none, ctors)
          | .expr ctors => ([], ctors)
          | _ => ([], [])
        let c := { c with params := c.params ++ tps }
        some ⟨c.table.id sort, tps, ctors.filterMap fun (ctor : Sexp) => match ctor with
          | .expr (.atom k :: fields) => (fields.mapM fun (field : Sexp) => match field with
              | .expr [.atom f, s] => (erasedTy c s).map (c.table.field f, ·)
              | _ => none).map (c.table.id k, ·)
          | _ => none⟩
      | _ => none
    | _ => []

/-- Of each datatype with type parameters, these and the types of bags in the fields of its values
that depend on them, whose kinds the type arguments don't determine by their own. -/
abbrev Inner := List (Id × List Id × List Ty)

/-- The types of bags in the values of a type without refinements. -/
def bagsOf (I : Inner) (T : Ty) : List Ty :=
  (partsTy T).flatMap fun
    | .BagType t => [.BagType t]
    | .ADTType s args => match I.lookup s with
      | some (tps, bs) => bs.map (substTy (tps.zip args))
      | none => []
    | _ => []

/-- Whether a type has one of the type parameters `tps`. -/
def mentions (tps : List Id) (T : Ty) : Bool :=
  (partsTy T).any fun | .TypeParameter a => tps.contains a | _ => false

/-- The types of bags in the fields of the datatypes, adding those of the datatypes of the fields until
there are no more. -/
def innerOf (ds : List Data) : Inner :=
  go 20 ((ds.filter fun d => !d.tparams.isEmpty).map fun d => (d.name, d.tparams, []))
where
  go : Nat → Inner → Inner
    | 0, I => I
    | n + 1, I =>
      let I' := I.map fun (s, tps, bs) =>
        (s, tps, (ds.filter (·.name == s)).foldl (fun bs d => d.ctors.foldl (fun bs (_, fs) =>
          fs.foldl (fun bs (_, T) => addTys bs ((bagsOf I T).filter (mentions tps))) bs) bs) bs)
      if (I'.map (·.2.2.length)).sum == (I.map (·.2.2.length)).sum || (I'.map (·.2.2.length)).sum > 200
      then I' else go n I'

/-- The types of the elements of the bags in the values of the types `Ts`. -/
def elemsOf (I : Inner) (Ts : List Ty) : List Ty :=
  Ts.foldl (fun l T => addTys l ((bagsOf I T).filterMap fun | .BagType t => some t | _ => none)) []

/-- The types that expressions of a context are of: those of the elements of bags, and the kinds of the
values of other types, which are type parameters. -/
structure Scope where
  types : Types
  vars : List (Ty × Kind) := []

/-- What the kinds of types depend on: the types of bags in datatypes, the kinds of the elements of
bags, and the kinds of the arguments of a datatype at the type arguments that `Sig.paramKind` is of. -/
structure Kinds where
  inner : Inner := []
  elems : List Kind := []
  tops : List (Id × List Kind) := []

/-- The kind of the values of a type, where its bags are of elements of the scope. The values of a
datatype are of the kinds of its type arguments and of the bags in them that depend on these. -/
partial def Kinds.of (E : Kinds) (C : Scope) (T : Ty) : Option Kind :=
  match C.vars.find? (tyEq ·.1 T) with
  | some p => some p.2
  | none => match T with
    | .RefinementType _ t _ => E.of C t
    | .TypeParameter a => match C.types.find? (tyEq ·.2 T) with
      | some (i, _) => some ((E.elems[i]?).getD (.elem i))
      | none => some (.other a)
    | .BagType t =>
      let t := erase t
      (C.types.find? (tyEq ·.2 t)).map (.bag ·.1)
    | .ADTType s args => do
      let ks ← match E.inner.lookup s with
        | some (tps, bs) => (args ++ bs.map (substTy (tps.zip (args.map erase)))).mapM (E.of C)
        | none => args.mapM (E.of C)
      if args.isEmpty || (E.tops.lookup s).any (fun ls => kindEq (.tuple ls) (.tuple ks)) then pure (.adt s)
      else pure (.app s ks)
    | .TupleType ts => do pure (.tuple (← ts.mapM (E.of C)))
    | .SigmaType _ _ | .PiType _ _ => E.of C (erase T)
    | .FunctionType ts t => do pure (.fn (← ts.mapM (E.of C)) (← E.of C t))
    | .SetType t => do pure (.set (← E.of C t))
    | .MapType k v => do pure (.map (← E.of C k) (← E.of C v))
    | .IntegerType => some .int
    | .BooleanType => some .bool
    | .UnitType => some (.prim .unit)
    | .CharType => some (.prim .char)
    | .RealType => some (.prim .real)
    | .StringType => some (.prim .string)
    | .BVType _ _ => some (.prim .bv)
    | .FPType _ _ => some (.prim .fp)
    | .RoundingModeType => some (.prim .rm)
    | .PropType => some .prop

/-- The kind of a field of some constructor of the sort `s`. -/
def fieldOf (S : CSig) (s sel : Id) : Option Kind :=
  S.ctors.findSome? fun (_, s2, fs) => if s2 == s then fieldKind fs sel else none

/-- `fieldOf` for a sort with type parameters, whose fields refer to them by position. -/
def fieldOfP (S : CSig) (s sel : Id) : Option Kind :=
  S.pctors.findSome? fun (_, s2, fs) => if s2 == s then fieldKind fs sel else none

/-- The kind that an expression of the input has, where it is of the fragment. -/
partial def kindOf (E : Kinds) (S : CSig) (C : Scope) (Γ : List (Id × Kind)) : Expr → Kind
  | .Variable x => (Γ.lookup x).getD .int
  | .BooleanLiteral _ | .LessThan _ _ | .GreaterThan _ _ | .LessEquals _ _
  | .GreaterEquals _ _ | .Equals _ _ | .Not _ | .And _ | .Or _ | .Implies _ _
  | .IsConstructor _ _ | .ElementOfSet _ _ | .SubsetOf _ _ | .FPEquals _ _ | .FPLessThan _ _
  | .FPGreaterThan _ _ | .FPLessEquals _ _ | .FPGreaterEquals _ _ | .FPIsZero _ | .FPIsInfinite _
  | .FPIsNaN _ | .FPIsNegative _ | .FPIsPositive _ | .FPIsNormal _ | .FPIsSubnormal _ => .bool
  | .Forall _ _ | .PropNot _ | .PropAnd _ | .PropOr _ | .PropImplies _ _ | .PropEquals _ _ => .prop
  | .FiniteSet _ t => .set ((E.of C t).getD .int)
  | .FractionLiteral _ _ | .FPToReal _ => .prim .real
  | .StringLiteral _ | .StringConcat _ _ | .SubString _ _ _ => .prim .string
  | .CharLiteral _ => .prim .char
  | .UnitLiteral => .prim .unit
  | .RoundNearestTiesToEven | .RoundNearestTiesToAway | .RoundTowardPositive
  | .RoundTowardNegative | .RoundTowardZero => .prim .rm
  | .BVLiteral _ _ _ | .BVUnsignedToSigned _ | .BVSignedToUnsigned _ | .BVNot _ | .BVAnd _ _
  | .BVOr _ _ | .BVXor _ _ | .BVShiftLeft _ _ | .BVAShiftRight _ _ | .BVLShiftRight _ _
  | .BVNarrowingCast _ _ | .BVWideningCast _ _ | .IntToBV _ _ _ | .FPToBV _ _ _ _ => .prim .bv
  | .FPLiteral _ _ _ | .FPAdd _ _ _ | .FPSub _ _ _ | .FPMul _ _ _ | .FPDiv _ _ _
  | .FPFMA _ _ _ _ | .FPUMinus _ | .FPAbs _ | .FPMax _ _ | .FPMin _ _ | .FPRound _ _ | .Sqrt _ _
  | .FPCast _ _ _ _ | .FPFromBinary _ _ _ => .prim .fp
  | .StringLength _ | .BVToInt _ => .int
  | .Division a _ | .Plus a _ | .Minus a _ | .Times a _ | .Remainder a _ | .Modulo a _
  | .UMinus a => kindOf E S C Γ a
  | .FiniteMap _ _ kt vt => .map ((E.of C kt).getD .int) ((E.of C vt).getD .int)
  | .MapApply m _ => match kindOf E S C Γ m with | .map _ v => v | _ => .int
  | .MapUpdated m _ _ => kindOf E S C Γ m
  | .MapMerge _ a _ => kindOf E S C Γ a
  | .SetAdd a _ | .SetUnion a _ | .SetIntersection a _ | .SetDifference a _ => kindOf E S C Γ a
  | .FiniteBag _ t => (E.of C (.BagType t)).getD .int
  | .BagAdd a _ | .BagUnion a _ | .BagDifference a _ | .BagIntersection a _ => kindOf E S C Γ a
  | .IfExpr _ a b => match a with | .Error => kindOf E S C Γ b | _ => kindOf E S C Γ a
  | .Let x a b => kindOf E S C ((x, kindOf E S C Γ a) :: Γ) b
  | .Assume _ b | .PropAssume _ b => kindOf E S C Γ b
  | .Tuple es => .tuple (es.map (kindOf E S C Γ))
  | .TupleSelect t i =>
    match kindOf E S C Γ t with
    | .tuple ks => (nthKind ks i).getD .int
    | _ => .int
  | .ADT c tps _ =>
    match S.allCtors.lookup c with
    | some (s, _) => (E.of C (.ADTType s tps)).getD (.adt s)
    | none => .adt ""
  | .ADTSelector e sel =>
    match kindOf E S C Γ e with
    | .adt s => (fieldOf S s sel).getD .int
    | .app s ks => ((fieldOfP S s sel).map (substKind ks)).getD .int
    | _ => .int
  | .FunctionInvocation f tps _ =>
    match S.entry S.funs C.types f tps false with
    | some (_, k) => k
    | none => ((entryOf S.funsAt f tps).map (·.2)).getD .int
  | .UninterpretedCall f tps _ => ((S.entry S.unint C.types f tps false).map (·.2)).getD .int
  | .Lambda ps b =>
    let ks := ps.map fun | .Param _ t => (E.of C t).getD .int
    .fn ks (kindOf E S C ((param_ids ps).zip ks ++ Γ) b)
  | .Application f _ =>
    match kindOf E S C Γ f with
    | .fn _ k => k
    | _ => .int
  | _ => .int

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

/-- The row of the table of the kind `kind` that Inox names `name`: among the symbols `made`,
which the encoders made, if one of them is such a row, as the input may use the same name. -/
def Table.named (t : Table) (made : List String) (kind name : String) :
    Option (String × String × List String) :=
  let rows := t.rows.filter fun (_, k, ds) => k == kind &&
    (ds.head?.map fun d => String.ofList (d.toList.takeWhile (· != '$'))) == some name
  (rows.find? fun (a, _, _) => made.contains a).or rows.head?

/-- The names of the encoder: the identifiers of its sorts, of their constructors, of the field
`tree` of its bags and of `treeGet` in the table of the encoded program, where the encoders made
the symbols `made`. The other names are not in the terms that are checked. -/
def namesOf (t : Table) (made : List String := []) : Names :=
  let find (kind name : String) := ((t.named made kind name).map fun (a, _, _) => t.id a).getD name
  let bag := find "sort" "BagTree"
  let wbag := find "sort" "Bag"
  -- the constructor of the sort `sort` that Inox names `name`
  let ctor (sort name : String) :=
    ((t.rows.find? fun (_, k, ds) => k == "constructor" && ds.getLast? == some sort &&
      (ds.head?.map fun d => String.ofList (d.toList.takeWhile (· != '$'))) == some name).map
        fun (a, _, _) => t.id a).getD name
  let wrap := ctor wbag "Bag"
  let tree := ((t.rows.find? fun (_, k, ds) => k == "selector" && ds.head? == some wrap).map
    fun (a, _, _) => t.field a).getD "tree"
  { bag, wbag, wrap, tree,
    node := ctor bag "Node", elem := ctor bag "Elem", leaf := ctor bag "Leaf", op := "op", left := "left", right := "right",
    key := "key", value := "value", get := find "function" "treeGet", T := "T", b := "b",
    x := "x", v1 := "v1", v2 := "v2" }

/-! ## The sorts of bags of one element

Inox prints a bag of one element without its sort, which its encoded term has. -/

/-- The first part of a term, from the left, that `f` gives a result of. -/
partial def findIn {α : Type} (f : Sexp → Option α) (s : Sexp) : Option α :=
  (f s).orElse fun _ => match s with
    | .expr xs => xs.findSome? (findIn f)
    | _ => none

/-- The arguments of the first call of the constructor `k` of the encoder in a term. -/
def argsOf (t : Table) (k : Id) : Sexp → Option (List Sexp) := findIn fun (s : Sexp) => match s with
  | .expr (.expr [.atom "as", .atom a, _] :: args) =>
    if t.kind a == "constructor" && t.id a == k then some args else none
  | _ => none

/-- The sort of the input that a sort after the encoders is of. -/
partial def sortBack (N : Names) (tin tout : Table) : Sexp → Sexp
  | .atom a =>
    if tout.kind a != "sort" then .atom a
    else if tout.id a == N.wbag then .atom "Bag"
    else match tin.rows.find? fun (b, k, _) => k == "sort" && tin.id b == tout.id a with
      | some (b, _, _) => .atom b
      | none => .atom a
  | .expr xs => .expr (xs.map (sortBack N tin tout))

/-- A term of the input where its bags of one element are `(bag.singletonOf s x n)`, with the sort `s`
of the element, which the encoded term `e` has. -/
partial def annotate (N : Names) (tin tout : Table) (i e : Sexp) : Sexp :=
  let go := annotate N tin tout
  match i with
  | .expr [.atom "bag.singleton", x, k] =>
    -- `(ite false leaf (node 0 leaf x'))`, where `x'` is that of the element and its number
    let sort := findIn (fun
      | .expr [.atom "as", .atom a, .expr [.atom _, s]] =>
        if tout.kind a == "constructor" && [N.wrap, N.leaf, N.node].contains (tout.id a) then some s
        else none
      | _ => none) e
    let (x, k) := match argsOf tout N.elem e with
      | some [x', k'] => (go x x', go k k')
      | _ => (x, k)
    match sort with
    | some s => .expr [.atom "bag.singletonOf", sortBack N tin tout s, x, k]
    | none => .expr [.atom "bag.singleton", x, k]
  | .expr [.atom "bag.insert", b, x] =>
    match argsOf tout N.node e with
    | some [_, b', x'] => match argsOf tout N.elem x' with
      | some (x' :: _) => .expr [.atom "bag.insert", go b b', go x x']
      | _ => i
    | _ => i
  | .expr [.atom "bag.multiplicity", x, b] => match e with
    | .expr [_, b', x'] => .expr [.atom "bag.multiplicity", go x x', go b b']
    | _ => i
  | .expr [.atom op, a, b] =>
    if ["bag.union", "bag.difference", "bag.intersection"].contains op then
      match argsOf tout N.node e with
      | some [_, a', b'] => .expr [.atom op, go a a', go b b']
      | _ => i
    else match e with
      | .expr [_, a', b'] => .expr [.atom op, go a a', go b b']
      | _ => i
  | .expr xs => match e with
    | .expr ys => if xs.length == ys.length then .expr ((xs.zip ys).map fun (x, y) => go x y) else i
    | _ => i
  | i => i

/-! ## The coverage of a certificate -/

/-- What `covers_encoded` is about for a certificate: the names of the encoder, the signature
of the input, its functions with their type parameters, their parameters and their bodies in the
input and after the encoders, the types of the elements of bags in these bodies where the functions are
at the elements or at the types of the signature, the types of the elements and the kinds of the free
variables of the constraints, and the constraints that are read and that the check accepts, with
their encoded terms. It also gives the number of constraints, and what the first that isn't covered
has that isn't read. -/
structure Coverage where
  names : Names
  sig : CSig
  kinds : Kinds
  defs : List (Id × List Id × List Id × Expr × Expr)
  scopes : List (Id × List Nat × Scope)
  scopesAt : List (Id × List Ty × Scope)
  elems : Types
  vars : List (Id × Kind)
  covered : List (Expr × Expr)
  constraints : Nat
  first : Option String

/-- Whether each function that predicates may call is a function of the signature without
type parameters, whose body is of `CallExpr` and the same before and after the encoders. -/
def callsCheck (S : CSig) (defs : List (Id × List Id × List Id × Expr × Expr)) : Bool :=
  S.calls.all fun (f, ps, body) =>
    Inox.CallPred.callCheck S.sig.calls ps body body && (entryAt S.funs f []).isSome &&
    match defs.lookup f with
    | some ([], ps', b, b') =>
      ps' == ps && Inox.CallPred.callCheck S.sig.calls ps body b &&
        Inox.CallPred.callCheck S.sig.calls ps body b'
    | _ => false

/-- Whether the body after the encoders of each function of the signature is what the
encoder makes of its body in the input, and the functions that predicates may call are checked (`callsCheck`). -/
def defsCheck (N : Names) (S : CSig) (E : Kinds) (defs : List (Id × List Id × List Id × Expr × Expr))
    (scopes : List (Id × List Nat × Scope)) (scopesAt : List (Id × List Ty × Scope)) : Bool :=
  ((S.funs.all fun (f, is, ks, k) =>
    match defs.lookup f, entryAt scopes f is with
    | some (_, params, body, body'), some C =>
      encodesCheck N S C.types (kindOf E S C) (params.zip ks) body body' k (S.flat.contains (f, is))
    | _, _ => false) &&
  S.funsAt.all fun (f, tps, ks, k) =>
    match defs.lookup f, entryOf scopesAt f tps with
    | some (_, params, body, body'), some C =>
      encodesCheck N S C.types (kindOf E S C) (params.zip ks) body body' k false
    | _, _ => false) &&
  callsCheck S defs

/-- The signature without anything. -/
def CSig.empty : CSig :=
  { ctors := [], funs := [], unint := [], flat := [], sorts := [], elems := [], paramKind := .int
    extEq := true }

def Coverage.none (n : Nat) (why : String) : Coverage :=
  { names := namesOf ⟨[], []⟩, sig := .empty, kinds := {}, defs := [], scopes := [], scopesAt := [],
    elems := [], vars := [], covered := [], constraints := n, first := some why }

/-- What the checks give of a coverage. -/
def Coverage.Ok (C : Coverage) : Prop :=
  sigOk C.sig = true ∧ defsCheck C.names C.sig C.kinds C.defs C.scopes C.scopesAt = true ∧
    ∀ p ∈ C.covered, encodesCheck C.names C.sig C.elems (kindOf C.kinds C.sig ⟨C.elems, []⟩) C.vars
      p.1 p.2 (propKind p.1) false = true

/-- The coverage `C` with the constraints among `C.covered` that the check accepts, where the
functions are checked. -/
def gate (C : Coverage) : Coverage :=
  if sigOk C.sig && defsCheck C.names C.sig C.kinds C.defs C.scopes C.scopesAt then
    let covered := C.covered.filter fun p =>
      encodesCheck C.names C.sig C.elems (kindOf C.kinds C.sig ⟨C.elems, []⟩) C.vars p.1 p.2
        (propKind p.1) false
    { C with covered := covered, first := if covered.length == C.constraints then none else C.first }
  else Coverage.none C.constraints "its functions are not checked"

theorem gate_ok (C : Coverage) : (gate C).Ok := by
  unfold gate
  split
  · next h =>
    simp only [Bool.and_eq_true] at h
    exact ⟨h.1, h.2, fun p hp => (List.mem_filter.1 hp).2⟩
  · exact ⟨by simp [Coverage.none, CSig.empty, sigOk],
      by simp [Coverage.none, CSig.empty, defsCheck, callsCheck],
      fun p hp => by simp [Coverage.none] at hp⟩

/-- A function that is read on both sides of the encoders, with the types of elements of bags in its
sorts and its body, and with its calls, each with its type arguments. -/
structure ReadFun where
  name : Id
  tparams : List Id
  params : List Id
  sorts : List Ty
  ret : Ty
  body : Expr
  body' : Expr
  elems : List Ty
  calls : List (Id × List Ty)

/-- What is read of a certificate. -/
structure Read where
  names : Names
  datas : List Data
  inner : Inner
  sorts : List (Id × List Id × List (Id × List Param))
  /-- The functions, and those of the invariants of the datatypes. -/
  funs : List ReadFun
  /-- The uninterpreted functions: their type parameters and the types of their parameters and of
  their results. -/
  unints : List (Id × List Id × List Ty × Ty)
  invs : List (Id × Id)
  merge : Option (Id × Id)
  extEq : Bool
  vars : List (Id × Ty)
  constraints : List (Except String (Expr × Expr))
  /-- The types of elements of bags in the constraints and in the variables, and the type parameters. -/
  elems : List Ty
  calls : List (Id × List Ty)

/-- The types of elements of bags and the calls of functions at type arguments in a term. -/
partial def usesIn (c : Ctx) (I : Inner) (s : Sexp) (acc : List Ty × List (Id × List Ty)) :
    List Ty × List (Id × List Ty) :=
  let addTy (T : Option Ty) := (addTys acc.1 (elemsOf I T.toList), acc.2)
  let callOf (k : String) (tps : List Ty) (acc : List Ty × List (Id × List Ty)) :=
    let f := c.table.id k
    if ["function", "uninterpreted"].contains (c.table.kind k) &&
      !acc.2.any (fun e => e.1 == f && tysEq e.2 tps) then (acc.1, acc.2 ++ [(f, tps)]) else acc
  match s with
  | .atom a => callOf a [] acc
  | .expr [.atom "Bag", _] => addTy (erasedTy c s)
  | .expr [.atom "as", .atom "bag.empty", t] => addTy (erasedTy c (.expr [.atom "Bag", t]))
  | .expr [.atom "bag.singletonOf", t, x, k] =>
    usesIn c I k (usesIn c I x (addTy (erasedTy c (.expr [.atom "Bag", t]))))
  | .expr [.atom "as", .atom k, .expr ts] =>
    if ["function", "uninterpreted"].contains (c.table.kind k) then
      let acc := ts.foldl (fun acc t => usesIn c I t acc) acc
      callOf k (ts.map (tyOf c)) acc
    else usesIn c I (.expr ts) acc
  | .expr (.atom a :: args) =>
    if c.table.kind a == "sort" then addTy (erasedTy c s)
    else args.foldl (fun acc t => usesIn c I t acc) (callOf a [] acc)
  | .expr xs => xs.foldl (fun acc t => usesIn c I t acc) acc

/-- The sorts in a term: those of its symbols and of its variables. -/
partial def sortsIn : Sexp → List Sexp
  | .expr [.atom "as", _, s] => [s]
  | .expr [.atom q, .expr ps, b] =>
    (if ["forall", "exists", "lambda"].contains q then
      ps.filterMap fun | .expr [_, s] => some s | _ => none
    else ps.flatMap sortsIn) ++ sortsIn b
  | .expr xs => xs.flatMap sortsIn
  | _ => []

/-- A term where the calls of the uninterpreted functions of `us` have the type parameters of their
declarations as type arguments. Inox declares such a function for each of the type arguments that it
is called at, with the type parameters in these, and prints a call with the sort of its result, or with
its type arguments. -/
partial def unintArgs (us : List (String × List Sexp)) : Sexp → Sexp
  | .expr [.atom "as", .atom f, s] => match us.lookup f with
    | some [] => .atom f
    | some tps => .expr [.atom "as", .atom f, if isArgs s then s else .expr tps]
    | none => .expr [.atom "as", .atom f, s]
  | .expr (.expr [.atom "as", .atom f, s] :: args) =>
    .expr (unintArgs us (.expr [.atom "as", .atom f, s]) :: args.map (unintArgs us))
  | .expr xs => .expr (xs.map (unintArgs us))
  | s => s
where
  /-- Whether this is a list of sorts, and not the application of one. -/
  isArgs : Sexp → Bool
    | .expr [_] => true
    | .expr (.atom a :: _) => ["Int", "Bool", "Real", "String", "Char"].contains a
    | .expr _ => true
    | _ => false

/-- The uninterpreted functions of a table that others have the names of. -/
def Table.sameUnints (t : Table) : List String :=
  let us := t.rows.filter (·.2.1 == "uninterpreted")
  (us.filter fun (a, _, ds) => us.any fun (b, _, es) => b != a && es.head? == ds.head?).map (·.1)

/-- The table where the uninterpreted functions `us` are named by their symbols. -/
def Table.unints (t : Table) (us : List String) : Table :=
  { t with rows := t.rows.map fun (a, k, ds) =>
      if k == "uninterpreted" && us.contains a then (a, k, [a]) else (a, k, ds) }

/-- The input of a certificate as it is read, with the names `names` of the encoder where they are
given, and otherwise those that `namesOf` finds by the names Inox gives them. -/
def readInput (certificate : Sexp) (names : Option Names := none) : Read :=
  let input := sectionOf certificate "input"
  let symbols := input.flatMap fun | .expr (.atom "symbols" :: rows) => rows | _ => []
  let definitions := input.flatMap fun | .expr (.atom "definitions" :: ds) => ds | _ => []
  let us : List (String × List Sexp) := definitions.filterMap fun
    | .expr [.atom "declare-fun", .atom f, _, _] => some (f, [])
    | .expr [.atom "declare-fun", .expr [.atom "par", .expr tps, .expr (.atom f :: _)]] =>
      some (f, tps)
    | _ => none
  -- whether the input may compare functions: unless the certificate says that it doesn't
  let extEq := !(sectionOf certificate "simplifications").contains
    (.expr [.atom "function-equality", .atom "none"])
  let constraints := input.filterMap fun
    | .expr (.atom "constraint" :: i :: .expr [.atom "encoded", e] :: _) =>
      some (unintArgs us i, unintArgs us e)
    | _ => none
  let tin := Table.of symbols
  let same := tin.sameUnints
  let tin := tin.unints same
  let tout := Table.of (sectionOf certificate "source-symbols")
  let made := encoderSymbols certificate
  let N := names.getD (namesOf tout made)
  let bound := definitions.flatMap fun
    | .expr [_, .expr (.atom "par" :: .expr tps :: _)] => tps
    | _ => []
  let sorts := symbols.filterMap fun
    | .expr [.atom x, .atom "variable", _, _, sort] => some (x, sort)
    | _ => none
  -- the type parameters of the input: the symbols of its sorts that it doesn't declare, where
  -- the definitions don't bind them
  let used := openAtoms tin (eraseSort (.expr (sorts.map (·.2) ++ constraints.flatMap (sortsIn ·.1))))
  let used := (openAtoms tin (eraseSort (.expr (definitions.flatMap sortsIn)))).foldl
    (fun l a => if bound.contains (.atom a) then l else l.insert a) used
  let cin : Ctx := ⟨tin, used, none⟩
  let cout : Ctx := ⟨tout.unints same, used, none⟩
  let datas := datasOf cin definitions
  let I := innerOf datas
  let ann := annotate N tin tout
  -- the function that the encoder of merges of maps calls, and the function that it calls
  let merge : Option (Id × Id) :=
    let find := tout.named made
    match find "function" "mapMerge", find "uninterpreted" "merged" with
    | some (f, _, _), some (g, _, _) => some (tout.id f, tout.id g)
    | _, _ => none
  let bodies := encodedBodies input
  let unints := definitions.filterMap fun d =>
    let read (tps : List String) (f : String) (params : List Sexp) (ret : Sexp) :=
      let c := { cin with params := tps ++ used }
      do pure (tin.id f, tps, ← params.mapM (fun p => (erasedTy c p).orElse fun _ => match p with
        | .expr [.atom _, sort] => erasedTy c sort
        | _ => none), ← erasedTy c ret)
    match d with
    | .expr [.atom "declare-fun", .atom f, .expr params, ret] => read [] f params ret
    | .expr [.atom "declare-fun", .expr [.atom "par", .expr tps,
        .expr [.atom f, .expr params, ret]]] =>
      read (tps.filterMap fun | .atom a => some a | _ => none) f params ret
    | _ => none
  -- a function read on both sides, where its body after the encoders is `body'`
  let readFun (f : Fun) (body' : Sexp) : Option ReadFun := do
    let body' := unintArgs us body'
    let body := ann (unintArgs us f.body) body'
    let sorts ← f.sorts.mapM (erasedTy f.ctx)
    let ret ← erasedTy f.ctx f.ret
    let e ← (readExpr f.ctx 1000 body).toOption
    let e' ← (readExpr { cout with table := { cout.table with sorts := f.ctx.table.sorts }
                                   params := f.ctx.params } 1000 body').toOption
    let (elems, calls) := usesIn f.ctx I body (elemsOf I (ret :: sorts), [])
    pure ⟨f.name, f.tparams, f.params, sorts, ret, e, e', elems, calls⟩
  -- the invariants of the datatypes, by the names of their functions after the encoders
  let invNames : List (String × String) := (sectionOf certificate "lowering").flatMap fun
    | .expr (.atom "invariants" :: rows) => rows.filterMap fun
      | .expr [.atom sort, .atom g] => some (sort, g)
      | _ => none
    | _ => []
  -- their functions, of one parameter of the sort, read on both sides
  let invFuns := definitions.filterMap fun
    | .expr [.atom "datatype-invariant", .atom p, .atom sort, body] => do
      let g ← invNames.lookup sort
      let c : Ctx := { cin with table := { tin with sorts := (p, .atom sort) :: tin.sorts } }
      readFun ⟨tout.id g, [], [p], body, c, [.atom sort], .atom "Bool"⟩ (← bodies.lookup g)
    | _ => none
  let funs := invFuns ++ (funsOf cin definitions).filterMap fun f => do
    let (a, _, _) ← tin.rows.find? fun (_, k, ds) => k == "function" && ds.head? == some f.name
    readFun f (← bodies.lookup a)
  let vars := sorts.filterMap fun (x, s) => (erasedTy cin s).map (x, ·)
  let pairs := constraints.map fun (i, e) => (ann i e, e)
  let (elems, calls) := pairs.foldl (fun acc (i, _) => usesIn cin I i acc)
    (addTys (used.map .TypeParameter) (elemsOf I (vars.map (·.2))), [])
  { names := N, datas := datas, inner := I, sorts := sortsOf cin definitions, funs := funs
    unints := unints, invs := invNames.map fun (s, g) => (tin.id s, tout.id g)
    merge := merge, extEq := extEq, vars := vars
    constraints := pairs.map fun (i, e) =>
      match readExpr cin 1000 i, readExpr cout 1000 e with
      | .error what, _ => Except.error s!"`{what}` is not read"
      | _, .error what => Except.error s!"`{what}` is not read in its encoded term"
      | .ok i, .ok e => .ok (i, e)
    elems := elems, calls := calls }
/-- A function at type arguments: at elements of bags where these are types of them. -/
structure Inst where
  fn : ReadFun
  tps : List Ty
  atElems : Bool

/-- A function at type arguments with its kinds, and with the elements that these are of. -/
structure Entry extends Inst where
  is : List Nat
  scope : Scope
  kinds : List Kind
  kind : Kind

/-- The functions of the input at the type arguments at which the constraints and the functions
without type parameters call them, and those at which these functions do in turn, with the types of
elements of bags there. The type arguments are types of elements too where `ok` holds of them. -/
def instsOf (R : Read) (ok : Ty → Bool) : List Inst × List Ty × List (Id × List Ty) :=
  let start := (R.funs.filter (·.tparams.isEmpty)).map fun f => (f, ([] : List Ty))
  let closed := R.datas.foldl (fun l d => d.ctors.foldl (fun l (_, fs) => fs.foldl (fun l (_, T) =>
    addTys l ((elemsOf R.inner [T]).filter (!mentions d.tparams ·))) l) l) R.elems
  go 400 (start ++ R.calls.flatMap at_) [] (closed.filter ok) (R.calls.filter uninterpreted)
where
  uninterpreted (c : Id × List Ty) : Bool := R.unints.any (·.1 == c.1)
  at_ (c : Id × List Ty) : List (ReadFun × List Ty) :=
    if c.2.isEmpty then [] else (R.funs.filter (·.name == c.1)).map fun f => (f, c.2)
  go : Nat → List (ReadFun × List Ty) → List Inst → List Ty → List (Id × List Ty) →
      List Inst × List Ty × List (Id × List Ty)
    | 0, _, done, elems, us => (done, elems, us)
    | _, [], done, elems, us => (done, elems, us)
    | n + 1, (f, tps) :: rest, done, elems, us =>
      if f.tparams.length != tps.length ||
          done.any (fun i => i.fn.name == f.name && tysEq i.tps tps) then go n rest done elems us
      else
        let σ := f.tparams.zip tps
        let atElems := tps.all fun t => tyEq (erase t) t && ok t
        let calls := f.calls.map fun (g, us) => (g, us.map (substTy σ))
        let own := (f.elems.map fun T => erase (substTy σ T)).filter ok
        -- the parts of the types of elements that are bags have elements too
        go n (rest ++ calls.flatMap at_) (done ++ [⟨f, tps, atElems⟩])
          (addTys (addTys elems (if atElems then tps else [])) (addTys own (elemsOf R.inner own)))
          (us ++ calls.filter fun c => uninterpreted c && !us.any fun d => d.1 == c.1 && tysEq d.2 c.2)

/-- The coverage of an input, where the type parameters of the sorts of quantifiers are of the kind of
the type `top`. -/
def coversAt (R : Read) (top : Ty) : Coverage :=
  let N := R.names
  -- the datatypes that have functions in their values, which aren't elements of bags
  let withFns := fnDatas (R.datas.length + 1) []
  let ok (T : Ty) : Bool := (partsTy T).all fun
    | .FunctionType _ _ | .PropType => false
    | .ADTType s _ => !withFns.contains s
    | _ => true
  let (insts, elems, calls) := instsOf R ok
  let Te : Types := elems.zipIdx.map fun (T, i) => (i, T)
  let closed : Scope := ⟨Te, []⟩
  -- the kinds of the type arguments of the datatypes, at `top` and in general
  let E : Kinds := { inner := R.inner }
  let E := { E with tops := R.inner.filterMap fun ((s, tps, bs) : Id × List Id × List Ty) =>
    let σ := tps.map (·, top)
    ((tps.map (fun _ => top) ++ bs.map (substTy σ)).mapM (E.of closed)).map (s, ·) }
  let own (T : Ty) (i : Nat) : Kind := match T with
    | .TypeParameter _ => .elem i
    | _ => (E.of closed T).getD (.elem i)
  let E := { E with elems := elems.zipIdx.map fun (T, i) => own T i }
  let paramKind := (E.of closed top).getD (.other "")
  let ctors := R.datas.flatMap fun d => d.ctors.filterMap fun (c, fs) =>
    (fs.mapM fun ((f, T) : Id × Ty) =>
      (E.of closed (substTy (d.tparams.map (·, top)) T)).map (f, ·)).map (c, d.name, ·)
  let pctors := R.datas.flatMap fun d => match R.inner.lookup d.name with
    | some (tps, bs) =>
      let vars := (tps.map Ty.TypeParameter ++ bs).zipIdx.map fun (T, i) => (T, Kind.param i)
      d.ctors.filterMap fun (c, fs) =>
        (fs.mapM fun ((f, T) : Id × Ty) => (E.of ⟨Te, vars⟩ T).map (f, ·)).map (c, d.name, ·)
    | none => []
  let S : CSig :=
    { ctors := ctors, pctors := pctors, funs := [], unint := [], flat := [], sorts := []
      elems := E.elems.map (·, true, false), paramKind := paramKind, extEq := R.extEq
      merge := R.merge }
  -- the elements without bags, and those that quantifiers may range over
  let nb := (nbSorts S).contains
  let flatElem (T : Ty) (k : Kind) : Bool := match T with
    | .TypeParameter _ => true
    | _ => nbKind (fun i => match elems[i]? with | some (.TypeParameter _) => true | _ => false) nb k
  -- the sorts that are checked, removing the others until none is removed
  let rec okSorts : Nat → List (Id × List Id × List (Id × List Param)) →
      List (Id × List Id × List (Id × List Param))
    | 0, ss => ss
    | n + 1, ss =>
      let kept := ss.filter (sortOk { S with sorts := ss })
      if kept.length == ss.length then ss else okSorts n kept
  let S := { S with sorts := okSorts (R.sorts.length + 1) R.sorts }
  let S := { S with elems := (elems.zip E.elems).map fun (T, k) => (k, flatElem T k, match T with
    | .TypeParameter _ => true
    | _ => pureCheck S [] T && noBag N T) }
  let index (T : Ty) : Option Nat := elems.findIdx? (tyEq T)
  -- the functions at their type arguments, with the types of elements in their bodies
  let entries : List Entry := insts.filterMap fun i => do
    let f := i.fn
    let σ := f.tparams.zip i.tps
    let is ← if i.atElems then i.tps.mapM index else some []
    let types := addTys (if i.atElems then f.tparams.map .TypeParameter else []) f.elems
    let scope : Scope := ⟨types.filterMap fun T => (index (substTy σ T)).map (·, T),
      if i.atElems then [] else
        (f.tparams.zip i.tps).filterMap fun (a, T) => (E.of closed T).map (.TypeParameter a, ·)⟩
    pure { i with is := is, scope := scope, kinds := ← f.sorts.mapM (E.of scope)
                  kind := ← E.of scope f.ret }
  let unints := (R.unints.flatMap fun (f, tps, ts, t) =>
    (if tps.isEmpty then [[]] else (calls.filter (·.1 == f)).map (·.2)).filterMap fun args => do
      if args.length != tps.length then none
      let σ := tps.zip args
      pure (f, ← args.mapM index, ← ts.mapM (fun T => E.of closed (substTy σ T)),
        ← E.of closed (substTy σ t)))
  let S := { S with unint := unints }
  -- the signature of the functions `es`
  let sigOf (es : List Entry) (flat : List (Id × List Nat)) : CSig :=
    { S with funs := (es.filter (·.atElems)).map fun e => (e.fn.name, e.is, e.kinds, e.kind)
             funsAt := (es.filter (!·.atElems)).map fun e => (e.fn.name, e.tps, e.kinds, e.kind)
             flat := unints.map (fun u => (u.1, u.2.1)) ++ flat }
  -- those whose encoded bodies are what the encoder makes of them, given the others, and
  -- among them those whose bodies have no operations of bags (`flat`)
  let rec keep : Nat → List Entry → List (Id × List Nat) → List Entry × List (Id × List Nat)
    | 0, es, flat => (es, flat)
    | n + 1, es, flat =>
      let S := sigOf es flat
      let check (u : Bool) (e : Entry) : Bool :=
        encodesCheck N S e.scope.types (kindOf E S e.scope) (e.fn.params.zip e.kinds)
          e.fn.body e.fn.body' e.kind u
      let flat' := (es.filter fun e => e.atElems && check true e).map fun e => (e.fn.name, e.is)
      let kept := es.filter fun e => (e.atElems && flat'.contains (e.fn.name, e.is)) || check false e
      if kept.length == es.length && flat'.length == flat.length then (es, flat)
      else keep n kept flat'
  let (es, flat) := keep (2 * entries.length + 2) entries
    ((entries.filter (·.atElems)).map fun e => (e.fn.name, e.is))
  let S := sigOf es flat
  -- the functions that predicates may call: those without type parameters whose bodies are the
  -- same on both sides and call only such functions, removing the others until none is removed
  let rec keepCalls : Nat → List (Id × List Id × Expr) → List (Id × List Id × Expr)
    | 0, cs => cs
    | n + 1, cs =>
      let kept := cs.filter fun (_, ps, body) =>
        Inox.CallPred.callCheck (fun f => cs.lookup f) ps body body
      if kept.length == cs.length then cs else keepCalls n kept
  let calls := keepCalls (es.length + 1) (es.filterMap fun e =>
    if e.fn.tparams.isEmpty &&
        Inox.CallPred.callCheck (fun _ => some ([], e.fn.body)) e.fn.params e.fn.body e.fn.body'
    then some (e.fn.name, e.fn.params, e.fn.body) else none)
  let S := { S with calls := calls, invs := R.invs.filter fun (_, g) => calls.any (·.1 == g) }
  gate
    { names := N, sig := S, kinds := E
      defs := es.map fun e => (e.fn.name, e.fn.tparams, e.fn.params, e.fn.body, e.fn.body')
      scopes := (es.filter (·.atElems)).map fun e => (e.fn.name, e.is, e.scope)
      scopesAt := (es.filter (!·.atElems)).map fun e => (e.fn.name, e.tps, e.scope)
      elems := Te, vars := R.vars.filterMap fun (x, T) => (E.of closed T).map (x, ·)
      covered := R.constraints.filterMap (·.toOption), constraints := R.constraints.length
      first := (R.constraints.findSome? fun | .error why => some why | .ok _ => none).or
        (some "it is read, and its encoded term is not what the theorem expects") }
where
  fnDatas : Nat → List Id → List Id
    | 0, l => l
    | n + 1, l =>
      let l' := (R.datas.filter fun d => d.ctors.any fun (_, fs) => fs.any fun (_, T) =>
        (partsTy T).any fun
          | .FunctionType _ _ | .PropType => true
          | .ADTType s _ => l.contains s
          | _ => false).map (·.name)
      if l'.length == l.length then l else fnDatas n l'

theorem coversAt_ok (R : Read) (top : Ty) : (coversAt R top).Ok := by
  unfold coversAt
  exact gate_ok _

/-- The coverage that covers the most constraints among `C` and those at the types `tops`. -/
def bestAt (R : Read) (C : Coverage) (tops : List Ty) : Coverage :=
  tops.foldl (fun C T =>
    if C.covered.length == C.constraints then C else
    let C' := coversAt R T
    if C.covered.length < C'.covered.length then C' else C) C

theorem bestAt_ok (R : Read) : ∀ (tops : List Ty) {C : Coverage}, C.Ok → (bestAt R C tops).Ok
  | [], _, h => h
  | a :: tops, C, h => by
    unfold bestAt
    simp only [List.foldl_cons]
    apply bestAt_ok R tops
    split
    · exact h
    · split
      · exact coversAt_ok _ _
      · exact h

/-- The coverage of the input that covers the most constraints, where the type parameters of the sorts
of quantifiers are of the kind of one of the type arguments of these sorts, or of no type. -/
def coversRead (R : Read) : Coverage :=
  let args := R.vars.foldl (fun l (_, T) => addTys l ((partsTy T).flatMap fun
    | .ADTType _ ts => ts
    | _ => [])) []
  let tops := addTys (addTys args [.IntegerType]) R.elems
  bestAt R (coversAt R (tops.headD .IntegerType)) (tops.drop 1 ++ [.TypeParameter ""])

theorem coversRead_ok (R : Read) : (coversRead R).Ok := bestAt_ok _ _ (coversAt_ok _ _)

/-- The coverage of a certificate. -/
def covers (certificate : Sexp) : Coverage := coversRead (readInput certificate)

theorem covers_ok (certificate : Sexp) : (covers certificate).Ok := coversRead_ok _

/-- What `Coverage.encoded` assumes of the functions of the input and of the encoded program: both have
each function that is read, with its body in the input and after the encoders, and the types of
the elements of bags in these bodies are of the elements that the check takes them for. -/
def Coverage.FunsIn (C : Coverage) (O : Oracle) (Ps P : Program) (T0 : Nat → Ty) : Prop :=
  (∀ f is ks k tparams params body body' c, C.sig.sig.funs f is = some (ks, k) →
    C.defs.lookup f = some (tparams, params, body, body') → entryAt C.scopes f is = some c →
      FunIn f tparams params body Ps ∧ FunIn f tparams params body' P ∧
        ∀ tys tps, O.resolve_all tys tps = is.map T0 →
          ∀ i T, (i, T) ∈ c.types → O.resolve (bind_types tparams tps tys) T = T0 i) ∧
  (∀ f is ks k, C.sig.sig.unint f is = some (ks, k) →
    ∃ Tu params body body', InterpIn f (is.map T0) params body Ps ∧
      InterpIn f (is.map fun i => encTy C.names (T0 i)) params body' P ∧
      Encodes C.names C.sig.sig Tu (fun x => (params.zip ks).lookup x) body body' k
        (C.sig.sig.flat f is) ∧ ∀ i T, Tu i T → O.resolve [] T = T0 i) ∧
  ∀ f tps ks k tparams params body body' c, C.sig.sig.funsAt f tps = some (ks, k) →
    C.defs.lookup f = some (tparams, params, body, body') → entryOf C.scopesAt f tps = some c →
      FunIn f tparams params body Ps ∧ FunIn f tparams params body' P ∧
        ∀ tys i T, (i, T) ∈ c.types → O.resolve (bind_types tparams tps tys) T = T0 i

/-- The functions of a coverage are what the theorems assume of them. -/
theorem Coverage.funs {C : Coverage} (hC : C.Ok) {O : Oracle} {Ps P : Program} {T0 : Nat → Ty}
    (h : C.FunsIn O Ps P T0) : Funs O Ps P C.names T0 C.sig.sig := by
  have hD := hC.2.1
  simp only [defsCheck, Bool.and_eq_true] at hD
  obtain ⟨hdefs, hints, hinsts⟩ := h
  have hfun : ∀ f is ks k, C.sig.sig.funs f is = some (ks, k) → ∃ tparams params body body' c,
      C.defs.lookup f = some (tparams, params, body, body') ∧ entryAt C.scopes f is = some c ∧
        encodesCheck C.names C.sig c.types (kindOf C.kinds C.sig c) (params.zip ks) body body' k
          (C.sig.flat.contains (f, is)) = true := by
    intro f is ks k hf
    have hall := List.all_eq_true.1 hD.1.1 _ (entryAt_mem hf)
    dsimp only at hall
    split at hall
    · next tparams params body body' c hd hc => exact ⟨tparams, params, body, body', c, hd, hc, hall⟩
    · cases hall
  refine ⟨fun f is ks k hf => ?_, hints, fun f tps ks k hf => ?_, ?_⟩
  rotate_left 2
  · have hc : ∀ f ps body, C.sig.sig.calls f = some (ps, body) →
        Inox.CallPred.CallExpr C.sig.sig.calls ps body ∧ FunIn f [] ps body Ps ∧
          FunIn f [] ps body P := by
      intro f ps body hf
      have hall := List.all_eq_true.1 hD.2 _ (mem_of_lookup hf)
      simp only [Bool.and_eq_true] at hall
      obtain ⟨⟨hb, hfun'⟩, hdef⟩ := hall
      have hcall := (Inox.CallPred.callCheck_sound hb).2
      split at hdef
      · next ps' b b' hd =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hdef
        obtain ⟨⟨rfl, h1⟩, h2⟩ := hdef
        obtain ⟨rfl, -⟩ := Inox.CallPred.callCheck_sound h1
        obtain ⟨rfl, -⟩ := Inox.CallPred.callCheck_sound h2
        obtain ⟨⟨ks, k⟩, hl⟩ := Option.isSome_iff_exists.1 hfun'
        obtain ⟨_, _, _, _, c, hd', he, -⟩ := hfun f [] ks k hl
        obtain ⟨g1, g2, -⟩ := hdefs f [] ks k _ _ _ _ c hl hd he
        exact ⟨hcall, g1, g2⟩
      · cases hdef
    refine ⟨fun f ps body hf => ⟨(hc f ps body hf).1, ?_⟩,
      fun f ps body hf => ⟨(hc f ps body hf).1, ?_⟩⟩
    · have := (hc f ps body hf).2.1
      cases Ps; exact this
    · have := (hc f ps body hf).2.2
      cases P; exact this
  · obtain ⟨tparams, params, body, body', c, hd, he, hall⟩ := hfun f is ks k hf
    obtain ⟨h1, h2, h3⟩ := hdefs f is ks k tparams params body body' c hf hd he
    exact ⟨_, tparams, params, body, body', h1, h2, encodesCheck_sound hall, h3⟩
  · have hall := List.all_eq_true.1 hD.1.2 _ (entryOf_mem hf)
    dsimp only at hall
    split at hall
    · next tparams params body body' c hd he =>
      obtain ⟨h1, h2, h3⟩ := hinsts f tps ks k tparams params body body' c hf hd he
      exact ⟨_, tparams, params, body, body', h1, h2, encodesCheck_sound hall, h3⟩
    · cases hall

/-- Where the constraints of the input that are covered all evaluate to `true` in the program
`Ps` of the input, so do their encoded terms in the encoded program `P`: `P` defines the
datatype of the encoder as the encoder does, both programs have the constructors that are
read and each function that is read, with its body in the input for `Ps` and its body after
the encoders for `P` (`hF`), and the values of the free variables relate (`hΓ`). -/
theorem Coverage.encoded {C : Coverage} (hC : C.Ok) {O : Oracle} {Ps P : Program}
    {R : Nat → Value → Value → Prop} {E : Nat → Value → Value → Bool} {T0 : Nat → Ty}
    {Ko : Value → Prop} {inv bi eq b1 b2 : Id}
    (hB : Base O Ps P C.names R E T0 Ko C.sig.sig inv bi eq b1 b2)
    (hF : C.FunsIn O Ps P T0) {env env' : Env}
    (hT : TysAt O C.names (TeOf C.elems) T0 (env_types env) (env_types env'))
    (hΓ : ∀ x k, C.vars.lookup x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
      lookup_var (env_vars env') x = .Ok v' ∧ Rel O P C.names R E T0 Ko C.sig.sig k v v')
    (hsol : ∀ p ∈ C.covered, ∃ n, ftruth noGraph O Ps n env p.1 = .Ok true) :
    ∀ p ∈ C.covered, ∃ n, ftruth noGraph O P n env' p.2 = .Ok true := by
  intro p hp
  obtain ⟨n, hn⟩ := hsol p hp
  obtain ⟨m, hm⟩ := encodes_truth hB (sigOk_sound hC.1) (C.funs hC hF)
    (encodesCheck_sound (hC.2.2 p hp)) (propKind_ok _) hT hΓ hn
  exact ⟨m, hm m (Int.le_refl m)⟩

/-- `Coverage.encoded` for the constraints of a certificate that `covers` gives. -/
theorem covers_encoded (certificate : Sexp) {O : Oracle} {Ps P : Program}
    {R : Nat → Value → Value → Prop} {E : Nat → Value → Value → Bool} {T0 : Nat → Ty}
    {Ko : Value → Prop} {inv bi eq b1 b2 : Id}
    (hB : Base O Ps P (covers certificate).names R E T0 Ko (covers certificate).sig.sig
      inv bi eq b1 b2)
    (hF : (covers certificate).FunsIn O Ps P T0) {env env' : Env}
    (hT : TysAt O (covers certificate).names (TeOf (covers certificate).elems) T0 (env_types env)
      (env_types env'))
    (hΓ : ∀ x k, (covers certificate).vars.lookup x = some k → ∃ v v',
      lookup_var (env_vars env) x = .Ok v ∧ lookup_var (env_vars env') x = .Ok v' ∧
        Rel O P (covers certificate).names R E T0 Ko (covers certificate).sig.sig k v v')
    (hsol : ∀ p ∈ (covers certificate).covered,
      ∃ n, ftruth noGraph O Ps n env p.1 = .Ok true) :
    ∀ p ∈ (covers certificate).covered, ∃ n, ftruth noGraph O P n env' p.2 = .Ok true :=
  Coverage.encoded (covers_ok certificate) hB hF hT hΓ hsol

end Inox.Input
