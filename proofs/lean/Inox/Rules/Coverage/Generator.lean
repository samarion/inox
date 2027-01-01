/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Terms

@[expose] public section

/-!
# A model of Inox's template generator

`genClauses` is what `TemplateGenerator.mkExprClauses` of the Scala code makes of an expression: the
clauses of its template, with the definitions of the blockers of its paths and the meanings of its
local symbols. It reads the source expression as Logos reads it (`SmtTerm`), where the assumptions
are marked (`markAssumes` of `Inox/Terms.lean`) and the variables of lets too (`markVar`,
`markBody`), so that its clauses are terms of the same syntax as those that the certificate prints,
and are compared with them as they are.

It is one function over all terms. The constructs that it doesn't model yet (lambdas, quantifiers,
the calls that are encoded by the truth of their results, uninterpreted calls, the values of
quotients, and whatever `Ops.special` says) are kept as they are and recorded in `Clauses.outside`:
where that is empty, the clauses are those of the model.

What the generator needs of the program is a parameter (`Ops`): which terms are calls, the
definedness condition of the partial operations, and the symbols that it creates. The blocker of
the path and the supply of fresh symbols are given, as the steps of a script give them in their
own order.

Each case follows the case of the same name of `mkExprClauses`; the clauses are tagged with the
case and the role that the Scala code tags them with (`ClauseTag`).
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm

/-! ## The arguments of a term -/

/-- `t` with the arguments `as` in place of its own (`Inox.Fresh.argsOf`), where they are as many. -/
def withArgsOf : SmtTerm → List SmtTerm → SmtTerm
  | .ite _ _ _, [x0, x1, x2] => .ite x0 x1 x2
  | .not _, [x0] => .not x0
  | .or _ _, [x0, x1] => .or x0 x1
  | .and _ _, [x0, x1] => .and x0 x1
  | .imp _ _, [x0, x1] => .imp x0 x1
  | .xor _ _, [x0, x1] => .xor x0 x1
  | .eq _ _, [x0, x1] => .eq x0 x1
  | ._at_purify _, [x0] => ._at_purify x0
  | .plus _ _, [x0, x1] => .plus x0 x1
  | .neg _ _, [x0, x1] => .neg x0 x1
  | .mult _ _, [x0, x1] => .mult x0 x1
  | .lt _ _, [x0, x1] => .lt x0 x1
  | .leq _ _, [x0, x1] => .leq x0 x1
  | .gt _ _, [x0, x1] => .gt x0 x1
  | .geq _ _, [x0, x1] => .geq x0 x1
  | .to_real _, [x0] => .to_real x0
  | .to_int _, [x0] => .to_int x0
  | .is_int _, [x0] => .is_int x0
  | .abs _, [x0] => .abs x0
  | .uneg _, [x0] => .uneg x0
  | .div _ _, [x0, x1] => .div x0 x1
  | .mod _ _, [x0, x1] => .mod x0 x1
  | .divisible _ _, [x0, x1] => .divisible x0 x1
  | .int_pow2 _, [x0] => .int_pow2 x0
  | .int_log2 _, [x0] => .int_log2 x0
  | .div_total _ _, [x0, x1] => .div_total x0 x1
  | .mod_total _ _, [x0, x1] => .mod_total x0 x1
  | .select _ _, [x0, x1] => .select x0 x1
  | .store _ _ _, [x0, x1, x2] => .store x0 x1 x2
  | .map_diff _ _, [x0, x1] => .map_diff x0 x1
  | .concat _ _, [x0, x1] => .concat x0 x1
  | .extract _ _ _, [x0, x1, x2] => .extract x0 x1 x2
  | .repeat _ _, [x0, x1] => .repeat x0 x1
  | .bvnot _, [x0] => .bvnot x0
  | .bvand _ _, [x0, x1] => .bvand x0 x1
  | .bvor _ _, [x0, x1] => .bvor x0 x1
  | .bvnand _ _, [x0, x1] => .bvnand x0 x1
  | .bvnor _ _, [x0, x1] => .bvnor x0 x1
  | .bvxor _ _, [x0, x1] => .bvxor x0 x1
  | .bvxnor _ _, [x0, x1] => .bvxnor x0 x1
  | .bvcomp _ _, [x0, x1] => .bvcomp x0 x1
  | .bvneg _, [x0] => .bvneg x0
  | .bvadd _ _, [x0, x1] => .bvadd x0 x1
  | .bvmul _ _, [x0, x1] => .bvmul x0 x1
  | .bvudiv _ _, [x0, x1] => .bvudiv x0 x1
  | .bvurem _ _, [x0, x1] => .bvurem x0 x1
  | .bvsub _ _, [x0, x1] => .bvsub x0 x1
  | .bvsdiv _ _, [x0, x1] => .bvsdiv x0 x1
  | .bvsrem _ _, [x0, x1] => .bvsrem x0 x1
  | .bvsmod _ _, [x0, x1] => .bvsmod x0 x1
  | .bvult _ _, [x0, x1] => .bvult x0 x1
  | .bvule _ _, [x0, x1] => .bvule x0 x1
  | .bvugt _ _, [x0, x1] => .bvugt x0 x1
  | .bvuge _ _, [x0, x1] => .bvuge x0 x1
  | .bvslt _ _, [x0, x1] => .bvslt x0 x1
  | .bvsle _ _, [x0, x1] => .bvsle x0 x1
  | .bvsgt _ _, [x0, x1] => .bvsgt x0 x1
  | .bvsge _ _, [x0, x1] => .bvsge x0 x1
  | .bvshl _ _, [x0, x1] => .bvshl x0 x1
  | .bvlshr _ _, [x0, x1] => .bvlshr x0 x1
  | .bvashr _ _, [x0, x1] => .bvashr x0 x1
  | .zero_extend _ _, [x0, x1] => .zero_extend x0 x1
  | .sign_extend _ _, [x0, x1] => .sign_extend x0 x1
  | .str_len _, [x0] => .str_len x0
  | .str_concat _ _, [x0, x1] => .str_concat x0 x1
  | .str_substr _ _ _, [x0, x1, x2] => .str_substr x0 x1 x2
  | .str_contains _ _, [x0, x1] => .str_contains x0 x1
  | .str_replace _ _ _, [x0, x1, x2] => .str_replace x0 x1 x2
  | .str_indexof _ _ _, [x0, x1, x2] => .str_indexof x0 x1 x2
  | .str_at _ _, [x0, x1] => .str_at x0 x1
  | .str_prefixof _ _, [x0, x1] => .str_prefixof x0 x1
  | .str_suffixof _ _, [x0, x1] => .str_suffixof x0 x1
  | .str_rev _, [x0] => .str_rev x0
  | .str_update _ _ _, [x0, x1, x2] => .str_update x0 x1 x2
  | .str_lt _ _, [x0, x1] => .str_lt x0 x1
  | .str_leq _ _, [x0, x1] => .str_leq x0 x1
  | .seq_nth _ _, [x0, x1] => .seq_nth x0 x1
  | .set_singleton _, [x0] => .set_singleton x0
  | .set_union _ _, [x0, x1] => .set_union x0 x1
  | .set_inter _ _, [x0, x1] => .set_inter x0 x1
  | .set_minus _ _, [x0, x1] => .set_minus x0 x1
  | .set_member _ _, [x0, x1] => .set_member x0 x1
  | .set_subset _ _, [x0, x1] => .set_subset x0 x1
  | .qdiv _ _, [x0, x1] => .qdiv x0 x1
  | .qdiv_total _ _, [x0, x1] => .qdiv_total x0 x1
  | .int_to_bv _ _, [x0, x1] => .int_to_bv x0 x1
  | .ubv_to_int _, [x0] => .ubv_to_int x0
  | .sbv_to_int _, [x0] => .sbv_to_int x0
  | t, _ => t

/-- `t` with `f` applied to its arguments, in order. -/
def mapArgsM {m : Type → Type} [Monad m] (f : SmtTerm → m SmtTerm) (t : SmtTerm) : m SmtTerm := do
  pure (withArgsOf t (← (Inox.Fresh.argsOf t).mapM f))

/-- `t` with the subterm `a` replaced by `b`, to the depth `n`. -/
def replaceT (a b : SmtTerm) : Nat → SmtTerm → SmtTerm
  | 0, t => t
  | n + 1, t => if t = a then b else Id.run (mapArgsM (fun s => pure (replaceT a b n s)) t)

/-! ## The constructors of Inox, as Logos reads what they make

Logos reads `(and a b)` as `(and a (and b true))` and `(or a b)` as `(or a (or b false))`. -/

/-- The operands of a conjunction as Logos reads it, `(and a (and b … true))`. -/
def andParts : SmtTerm → List SmtTerm
  | .and x y => x :: andParts y
  | .Boolean true => []
  | t => [t]

/-- The operands of a disjunction as Logos reads it, `(or a (or b … false))`. -/
def orParts : SmtTerm → List SmtTerm
  | .or x y => x :: orParts y
  | .Boolean false => []
  | t => [t]

/-- The conjunction of `es` as Logos reads it. -/
def andOf : List SmtTerm → SmtTerm
  | [] => .Boolean true
  | es => es.foldr .and (.Boolean true)

/-- The disjunction of `es` as Logos reads it. -/
def orOf : List SmtTerm → SmtTerm
  | [] => .Boolean false
  | es => es.foldr .or (.Boolean false)

/-- `es` up to the first `stop` (included), without `unit` and without repetitions. -/
def simpler (unit stop : SmtTerm) (es : List SmtTerm) : List SmtTerm :=
  let kept := (es.filter (· != unit))
  let upTo := match kept.findIdx? (· == stop) with
    | some i => kept.take (i + 1)
    | none => kept
  upTo.eraseDups

/-- `and(es*)` of `Constructors.scala`: the flattened conjunction of `es`, simplified. -/
def andC (es : List SmtTerm) : SmtTerm :=
  match simpler (.Boolean true) (.Boolean false) (es.flatMap fun e => match e with
    | .and _ _ => andParts e
    | e => [e]) with
  | [] => .Boolean true
  | [x] => x
  | xs => andOf xs

/-- `or(es*)` of `Constructors.scala`. -/
def orC (es : List SmtTerm) : SmtTerm :=
  match simpler (.Boolean false) (.Boolean true) (es.flatMap fun e => match e with
    | .or _ _ => orParts e
    | e => [e]) with
  | [] => .Boolean false
  | [x] => x
  | xs => orOf xs

/-- `negate` of `ExprOps.scala`, which `not` of `Constructors.scala` is, to the depth `n`. -/
def negate : Nat → SmtTerm → SmtTerm
  | 0, e => .not e
  | n + 1, e => match e with
    | .not e => e
    | .imp a b => andC [a, negate n b]
    | .or _ _ => andC ((orParts e).map (negate n))
    | .and _ _ => orC ((andParts e).map (negate n))
    | .lt a b => .geq a b
    | .leq a b => .gt a b
    | .gt a b => .leq a b
    | .geq a b => .lt a b
    | .ite c a b => .ite c (negate n a) (negate n b)
    | .Boolean b => .Boolean !b
    | e => .not e

/-- `not` of `Constructors.scala`. -/
def notC (e : SmtTerm) : SmtTerm := negate 1000 e

/-- `implies` of `Constructors.scala`, to the depth `n`. -/
def impliesC : Nat → SmtTerm → SmtTerm → SmtTerm
  | 0, l, r => .imp l r
  | n + 1, l, r => match l, r with
    | .Boolean false, _ => .Boolean true
    | _, .Boolean true => .Boolean true
    | .Boolean true, r => r
    | l, .Boolean false => .not l
    | l1, .imp l2 r2 => impliesC n (andC [l1, l2]) r2
    | l, r => .imp l r

/-! ## The marks of the assumptions and of the lets -/

/-- The assumption `(assume c b)`, as `markAssumes` marks it: `(ite (xor c false) b b)`. -/
def assumeOf : SmtTerm → Option (SmtTerm × SmtTerm)
  | .ite (.xor c (.Boolean false)) b _ => some (c, b)
  | _ => none

/-- The value `v` of the variable `x` of a let, as `markVar` marks it. -/
def letVarOf : SmtTerm → Option (native_String × SmtTerm)
  | .ite (.xor (.eq (.String x) (.String _)) (.Boolean true)) v _ => some (x, v)
  | _ => none

/-- The body of a let, as `markBody` marks it, with the marked values of its variables. -/
def letOf : SmtTerm → Option (List SmtTerm × SmtTerm)
  | .ite (.xor c (.Boolean true)) b _ =>
    if (letVarOf c).isSome then none else
    let marks := match c with
      | .eq m _ => [m]
      | c => (andParts c).filterMap fun e => match e with
        | .eq m _ => some m
        | _ => none
    if marks.isEmpty || !marks.all (fun m => (letVarOf m).isSome) then none else some (marks, b)
  | _ => none

/-! ## What the generator is given -/

/-- The tag of a clause, `ClauseTag(case, role)` of the Scala code. -/
abbrev Tag := String × String

/-- What the generator is given of the program. -/
structure Ops where
  /-- the terms that aren't simple by themselves (`exprOps.isSimple`): the applications of
  functions, of function values and of uninterpreted functions -/
  call : SmtTerm → Bool
  /-- the condition under which a partial operation has a value (`definedness`) -/
  guard : SmtTerm → Option SmtTerm
  /-- the terms that the model doesn't cover yet: binders, the calls that are encoded by the truth
  of their result (`typingByTruth`), uninterpreted calls, the values of quotients -/
  special : SmtTerm → Bool
  /-- the `n`-th fresh symbol, of the sort `T`, named after `prefix` (`Variable.fresh`) -/
  fresh : Nat → String → SmtType → SmtTerm
  /-- the sort of a term -/
  sortOf : SmtTerm → SmtType := fun t => __smtx_typeof t
  /-- whether evaluation may fail (`modes.partialFunctions`) -/
  partialFns : Bool := true

/-- The clauses of a template, as `Builder` of `mkExprClauses` keeps them. -/
structure Clauses where
  /-- `storeGuarded`: the clause `(=> b e)` -/
  guarded : List (SmtTerm × SmtTerm × Tag) := []
  /-- `define`: the blocker `b` of the path `g` on which `c` holds, `(= b (and g c))` -/
  paths : List (SmtTerm × SmtTerm × SmtTerm × Tag) := []
  /-- `iff` and the other equations -/
  defs : List (SmtTerm × Tag) := []
  /-- the failure literals (`failureSymbols`) -/
  failures : List SmtTerm := []
  /-- `storeMeaning` -/
  meanings : List (SmtTerm × SmtTerm) := []
  /-- the subterms that the model doesn't cover -/
  outside : List SmtTerm := []
  deriving Inhabited

/-- The state of the generator: the number of fresh symbols made, and the clauses. -/
structure St where
  next : Nat := 0
  clauses : Clauses := {}
  deriving Inhabited

abbrev G := StateM St

/-- All the clauses, in the syntax of the certificates: those of `guarded`, the definitions of the
paths, and the equations. -/
def Clauses.all (c : Clauses) : List (SmtTerm × Tag) :=
  c.guarded.map (fun (b, e, t) => (.imp b e, t)) ++ c.paths.map (fun (b, g, e, t) => (.eq b (andC [g, e]), t)) ++
    c.defs

namespace G

def fresh (o : Ops) (pfx : String) (T : SmtType) : G SmtTerm := do
  let s ← get
  set { s with next := s.next + 1 }
  pure (o.fresh s.next pfx T)

def modifyC (f : Clauses → Clauses) : G Unit :=
  modify fun s => { s with clauses := f s.clauses }

def guarded (b e : SmtTerm) (t : Tag) : G Unit :=
  modifyC fun c => { c with guarded := c.guarded ++ [(b, e, t)] }

def defn (e : SmtTerm) (t : Tag) : G Unit :=
  modifyC fun c => { c with defs := c.defs ++ [(e, t)] }

def meaning (l r : SmtTerm) : G Unit :=
  if l == r then pure () else modifyC fun c => { c with meanings := c.meanings ++ [(l, r)] }

def outside (e : SmtTerm) : G Unit :=
  modifyC fun c => { c with outside := c.outside ++ [e] }

/-- `define`: the blocker `id` of the path `g` on which `cond` holds. -/
def define (g id cond : SmtTerm) (cs : String) (role : String := "path") : G Unit := do
  modifyC fun c => { c with paths := c.paths ++ [(id, g, cond, (cs, role))] }
  meaning id (andC [g, cond])

/-- `storeFailure`: evaluation fails on the path `g` where `cond` doesn't hold. -/
def failure (o : Ops) (g cond : SmtTerm) (cs : String) : G Unit := do
  if !o.partialFns then guarded g cond (cs, "holds") else
  let f ← fresh o "fail" .Bool
  modifyC fun c => { c with failures := c.failures ++ [f] }
  guarded g (.eq f (.not cond)) (cs, "failure")
  meaning f (andC [g, .not cond])
  defn (.imp f g) (cs, "failure-path")

end G

/-! ## Simple terms -/

mutual
/-- The facts that hold where `c` holds (`conjuncts`), to the depth `n`. -/
def conjuncts : Nat → SmtTerm → List SmtTerm
  | 0, c => [c]
  | n + 1, c => match c with
    | .and _ _ => (andParts c).flatMap (conjuncts n)
    | .not (.or x y) => (orParts (.or x y)).flatMap (negated n)
    | .not (.not e) => conjuncts n e
    | .Boolean true => []
    | c => [c]
/-- The facts that hold where `c` doesn't (`negated`), to the depth `n`. -/
def negated : Nat → SmtTerm → List SmtTerm
  | 0, c => [.not c]
  | n + 1, c => match c with
    | .or _ _ => (orParts c).flatMap (negated n)
    | .not e => conjuncts n e
    | .imp l r => conjuncts n l ++ negated n r
    | c => [.not c]
end

def negatedF (c : SmtTerm) : List SmtTerm := negated 1000 c
def conjunctsF (c : SmtTerm) : List SmtTerm := conjuncts 1000 c

/-- Whether a term is a call, an assumption or a construct that the model doesn't cover, at the
depth `n`: what makes `exprOps.isSimple` false. -/
def hasCall (o : Ops) : Nat → SmtTerm → Bool
  | 0, _ => true
  | n + 1, t => o.call t || o.special t || (assumeOf t).isSome ||
      (Inox.Fresh.argsOf t).attach.any fun ⟨a, _⟩ => hasCall o n a

/-- Whether a subterm of `t` is one that `q` says, to the depth `n`. -/
def mentions (q : SmtTerm → Bool) : Nat → SmtTerm → Bool
  | 0, _ => true
  | n + 1, t => q t || (Inox.Fresh.argsOf t).attach.any fun ⟨a, _⟩ => mentions q n a

/-- `hasUnguardedOperation`: a partial operation whose definedness the facts don't give. -/
def unguarded (o : Ops) : Nat → List SmtTerm → SmtTerm → Bool
  | 0, _, _ => true
  | n + 1, fs, e => match e with
    | .ite c t el => unguarded o n fs c || unguarded o n (fs ++ conjunctsF c) t ||
        unguarded o n (fs ++ negatedF c) el
    | .and _ _ => ((andParts e).foldl (fun (r, fs) x => (r || unguarded o n fs x, fs ++ conjunctsF x))
        (false, fs)).1
    | .or _ _ => ((orParts e).foldl (fun (r, fs) x => (r || unguarded o n fs x, fs ++ negatedF x))
        (false, fs)).1
    | .imp l r => unguarded o n fs l || unguarded o n (fs ++ conjunctsF l) r
    | e => (match o.guard e with
        | some g => !fs.contains g
        | none => false) || (Inox.Fresh.argsOf e).any (unguarded o n fs)

/-- `isSimple`: no call, assumption or uncovered construct, and no partial operation that the
facts `fs` don't guard. -/
def isSimple (o : Ops) (fs : List SmtTerm) (e : SmtTerm) : Bool :=
  !hasCall o 1000 e && !(o.partialFns && unguarded o 1000 fs e)

/-- `simpleGroups`: the consecutive ps that are simple, each with the facts that the ps
before it give (`next`), grouped. -/
def simpleGroups (o : Ops) (fs : List SmtTerm) (ps : List SmtTerm)
    (next : SmtTerm → List SmtTerm) : List (List SmtTerm) :=
  let rec facts : List SmtTerm → List SmtTerm → List (SmtTerm × List SmtTerm)
    | _, [] => []
    | fs, e :: es => (e, fs) :: facts (fs ++ next e) es
  let rec group : List (SmtTerm × List SmtTerm) → List (List SmtTerm)
    | [] => []
    | (e, f) :: rest =>
      if isSimple o f e then
        let span := ((e, f) :: rest).takeWhile fun (e, f) => isSimple o f e
        span.map (·.1) :: group (rest.drop (span.length - 1))
      else [e] :: group rest
  termination_by l => l.length
  decreasing_by all_goals simp_wf; all_goals omega
  group (facts fs ps)

/-! ## The generator -/

mutual
/-- `rec` of `mkExprClauses`: what the expression `e` on the path `p`, where the facts `fs` hold,
is in the clauses, at the polarity `pol`, to the depth `n`. -/
def rec (o : Ops) : Nat → SmtTerm → List SmtTerm → SmtTerm → Option Bool → G SmtTerm
  | 0, _, _, e, _ => do G.outside e; pure e
  | n + 1, p, fs, e, pol =>
    if o.special e then do G.outside e; pure e else
    match assumeOf e with
    | some (c, b) =>
      if mentions o.special 1000 c then do G.outside e; pure e else do
      -- `!polarized(cond)`: the failure literal is the negation of the condition
      let c' ← rec o n p fs c (if o.partialFns then none else some true)
      G.failure o p c' "assume"
      rec o n p fs b pol
    | none =>
    match letOf e with
    | some (marks, b) => recLets o n p fs marks b pol
    | none =>
    match e with
    | .not x => do pure (.not (← rec o n p fs x (pol.map (!·))))
    | .imp l r =>
      if !isSimple o fs e then recOr o n p fs [.not l, r] pol
      else do pure (impliesC 1000 (← rec o n p fs l none) (← rec o n p fs r none))
    | .and _ _ => recAnd o n p fs (andParts e) pol
    | .or _ _ => recOr o n p fs (orParts e) pol
    | .ite c t el =>
      if isSimple o fs e then pure e else do
      let b1 ← G.fresh o "b" .Bool
      let b2 ← G.fresh o "b" .Bool
      let r ← G.fresh o "e" (o.sortOf e)
      let c' ← rec o n p fs c none
      G.define p b1 c' "if-expr" "then-path"
      G.define p b2 (notC c') "if-expr" "else-path"
      let t' ← rec o n b1 (fs ++ conjunctsF c) t pol
      G.guarded b1 (.eq r t') ("if-expr", "then")
      let el' ← rec o n b2 (fs ++ negatedF c) el pol
      G.guarded b2 (.eq r el') ("if-expr", "else")
      G.meaning r (.ite c' t' el')
      pure r
    | e => do
      let res ← mapArgsM (fun a => rec o n p fs a none) e
      match o.guard e with
      | some g =>
        if !o.partialFns || fs.contains g then pure res else do
        if let some g' := o.guard res then G.failure o p g' "guard"
        pure res
      | none => pure res

/-- The `Let` case: the variables of `marks` in turn, each bound to what its value is, or to a
symbol defined as that, in `b`. -/
def recLets (o : Ops) : Nat → SmtTerm → List SmtTerm → List SmtTerm → SmtTerm → Option Bool → G SmtTerm
  | 0, _, _, _, b, _ => do G.outside b; pure b
  | n + 1, p, fs, [], b, pol => rec o n p fs b pol
  | n + 1, p, fs, m :: ms, b, pol =>
    match letVarOf m with
    | none => recLets o n p fs ms b pol
    | some (_, v) => do
      let re ← rec o n p fs v none
      let bound ← match re with
        | .UConst _ _ => pure re
        | _ => do
          let lt ← G.fresh o "lt" (o.sortOf re)
          G.guarded p (.eq lt re) ("let", "definition")
          G.meaning lt re
          pure lt
      recLets o n p fs ms (replaceT m bound 1000 b) pol

/-- The `And` case: the simple groups of the ps joined, or a symbol for the conjunction with
the clauses of its short circuits. -/
def recAnd (o : Ops) : Nat → SmtTerm → List SmtTerm → List SmtTerm → Option Bool → G SmtTerm
  | 0, _, _, es, _ => do G.outside (andOf es); pure (andOf es)
  | n + 1, p, fs, ps, pol =>
    match (simpleGroups o fs ps conjunctsF).map andC with
    | [x] => pure x
    | groups => do
      let r ← G.fresh o "e" .Bool
      let m ← andChain o n r p fs groups pol
      G.meaning r m
      pure r

/-- `recAnd` of the Scala code: the conjunction `r` of `xs` on the path `p`. -/
def andChain (o : Ops) : Nat → SmtTerm → SmtTerm → List SmtTerm → List SmtTerm → Option Bool →
    G SmtTerm
  | 0, _, _, _, xs, _ => pure (andOf xs)
  | _ + 1, _, _, _, [], _ => pure (.Boolean true)
  | n + 1, r, p, fs, [x], pol => do
    let x' ← rec o n p fs x pol
    G.guarded p (.eq r x') ("and", "last")
    pure x'
  | n + 1, r, p, fs, x :: xs, pol => do
    let x' ← rec o n p fs x (pol.filter id)
    let b ← G.fresh o "b" .Bool
    G.define p b x' "and"
    G.guarded p (impliesC 1000 (notC b) (notC r)) ("and", "short-circuit")
    let rest ← andChain o n r b (fs ++ conjunctsF x) xs pol
    pure (.and x' rest)

/-- The `Or` case. -/
def recOr (o : Ops) : Nat → SmtTerm → List SmtTerm → List SmtTerm → Option Bool → G SmtTerm
  | 0, _, _, es, _ => do G.outside (orOf es); pure (orOf es)
  | n + 1, p, fs, ps, pol =>
    match (simpleGroups o fs ps negatedF).map orC with
    | [x] => pure x
    | groups => do
      let r ← G.fresh o "e" .Bool
      let m ← orChain o n r p fs groups pol
      G.meaning r m
      pure r

/-- `recOr` of the Scala code. -/
def orChain (o : Ops) : Nat → SmtTerm → SmtTerm → List SmtTerm → List SmtTerm → Option Bool →
    G SmtTerm
  | 0, _, _, _, xs, _ => pure (orOf xs)
  | _ + 1, _, _, _, [], _ => pure (.Boolean false)
  | n + 1, r, p, fs, [x], pol => do
    let x' ← rec o n p fs x pol
    G.guarded p (.eq r x') ("or", "last")
    pure x'
  | n + 1, r, p, fs, x :: xs, pol => do
    let x' ← rec o n p fs x none
    let b ← G.fresh o "b" .Bool
    G.define p b (notC x') "or"
    G.guarded p (impliesC 1000 (notC b) r) ("or", "short-circuit")
    let rest ← orChain o n r b (fs ++ negatedF x) xs pol
    pure (.or x' rest)
end

/-- The clauses of the template of the expression `e` under the blocker `start`, as
`mkClauses0` makes them (`(=> start p)`, the root), with the failures asserted not to hold, as the
templates of formulas do (`Template.encode`), and the number of fresh symbols that they make. -/
def genClauses (o : Ops) (start e : SmtTerm) (pol : Option Bool := some true) (next : Nat := 0) :
    Clauses × Nat :=
  let (p, s) := (rec o 1000 start [] e pol).run { next }
  let c := s.clauses
  ({ c with guarded := c.guarded ++ [(start, p, ("root", "holds"))],
            defs := c.defs ++ c.failures.map fun f => (.not f, ("root", "no-failure")) }, s.next)

/-- The clauses of the template of the body `e` of a function under the blocker `start`, of its
call `call`: `(=> start (= call p))`, or where the function may fail (`failing`), `(=> start (=> (not
fails) (= call p)))` with the literal `fails` of its failure (`FunctionTemplates.scala`). Its failures
are not asserted not to hold: they define whether the call fails. -/
def genBody (o : Ops) (start call e : SmtTerm) (failing : Bool) (next : Nat := 0) : Clauses × Nat :=
  let (p, s) := (rec o 1000 start [] e none).run { next }
  let c := s.clauses
  let fails := o.fresh s.next "fails" .Bool
  let result := if failing then SmtTerm.imp (.not fails) (.eq call p) else .eq call p
  ({ c with guarded := c.guarded ++ [(start, result, ("function", "body"))] }, s.next + 1)

end Inox.Rules.Coverage.Gen
