/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Census
public import Inox.Certify.Sound
public import Inox.Certify.Once
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
`inox-solution <file>...` says, for each certificate of each file, whether its input has no
solution: where `Inox.Certify.certify` holds of it, the input that `Inox.Joined.readInput` reads has
no solution, given the soundness of Logos and an oracle of the semantics only
(`Inox.Certify.certify_sound`). It exits with 1 unless this holds of every certificate.

Elsewhere it says what fails, which is a diagnostic that nothing relies on: the checker refuses the
certificate, its terms or its input aren't read, its input isn't linked with its query, the intended
model of its steps isn't shown to exist, or some of its facts aren't covered. It makes the choices of
the readings of the script and of the input that `certify` makes, and reports the one that goes the
furthest, or that leaves the fewest facts. With `--remaining` it prints the clauses of these facts,
and with `--links` where the lowering of the input to the query stops (`census`).

With `--total` it goes by `Inox.Certify.certifyTotal` (`Inox.Certify.certifyTotal_sound`), whose
classes of function values are of those with the same results, in inputs where functions are total.

It is an executable of the verification package, since these checks are defined over the
semantics of Inox: `lake build inox-solution` in `proofs/lean/verification`.
-/

open Inox Inox.Bridge Inox.Certify

/-- The shape of the type `T`: its constructors, without the names of datatypes. -/
partial def tyShape : Inox.Semantics.Ty → String
  | .IntegerType => "Int" | .BooleanType => "Bool" | .UnitType => "Unit" | .CharType => "Char"
  | .RealType => "Real" | .StringType => "String" | .BVType _ _ => "BV" | .FPType _ _ => "FP"
  | .RoundingModeType => "RoundingMode" | .TypeParameter _ => "TypeParameter"
  | .TupleType Ts => s!"Tuple({",".intercalate (Ts.map tyShape)})"
  | .SetType A => s!"Set({tyShape A})" | .BagType A => s!"Bag({tyShape A})"
  | .MapType A B => s!"Map({tyShape A},{tyShape B})"
  | .FunctionType As B => s!"Function({",".intercalate (As.map tyShape)};{tyShape B})"
  | .ADTType _ [] => "ADT" | .ADTType _ As => s!"ADT({",".intercalate (As.map tyShape)})"
  | .RefinementType _ B _ => s!"Refinement({tyShape B})" | .PropType => "Prop"
  | .PiType _ B => s!"Pi({tyShape B})" | .SigmaType _ B => s!"Sigma({tyShape B})"

/-- Why `sourceCheck r` fails: its first part that does. -/
def whySource (r : TermSteps) : String :=
  let D := dataOf r
  let S := sigsR r
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) S r.query
  if !dataCheck D then "the datatypes it declares are not of the fragment"
  else if !sigCheck D S then
    let bad := (S.flatMap fun s => s.ret :: s.params.map (·.2)).filter (kind D · |>.isNone)
    let names := S.map Sig.name
    let dups := (names.filter fun n => names.countP (· == n) > 1).eraseDups
    let clash := (S.flatMap fun s => s.params.map (·.1)).filter (names.contains ·)
    let pdup := S.filter fun s => !decide (s.params.map Prod.fst).Nodup
    "the signatures of its functions are not of the fragment [" ++
      ", ".intercalate ((bad.map tyShape).eraseDups) ++ "]" ++
      -- a dispatcher of function values has one defining equation for each closure
      (if dups.isEmpty then "" else s!" defined by several equations: {dups.map fun n =>
        (n, (sigsOf r.equations).countP (·.name == n))}") ++
      (if clash.isEmpty then "" else s!" parameters named as functions: {clash.eraseDups}") ++
      (if pdup.isEmpty then "" else s!" repeated parameters: {pdup.map Sig.name}")
  else if !r.equations.all (eqCheckP D S) then
    let bad := r.equations.filter fun e => !eqCheckP D S e
    let why (e : Equation) :=
      let s := sigOf e
      let loose := (S.filter fun s => !s.safe).map (·.name)
      if !s.prop then (if eqCheck D S e then "may get stuck" else "is not the translation of its body")
      else if !e.refs.isEmpty then "is a predicate that checks its result"
      else if !pinfer D S false s.params (bodyOf e) then
        s!"is a predicate of another body, or of quantifiers whose bodies may get stuck (as {loose} may)"
      else "is not the translation of its proposition"
    s!"{bad.length} of {r.equations.length} defining equations are not the translations of bodies " ++
      s!"of the fragment: {bad.map fun e => s!"{(sigOf e).name} {why e}"}"
  else if !varsCheck D S Γ then "the free variables of its query are not of the fragment"
  else
    let al := appIds r
    let qs := r.query.map fun s => back r.tuples al (__eo_to_smt s)
    match qs.find? fun q => (inferQ D S Γ q).isNone && !pinfer D S true Γ q with
    | some q => s!"an expression of its query is not typed: {ppE 12 q}"
    | none => "its base clauses are not the translations of expressions of the fragment"

/-- How far a reading of a certificate goes: `stage` is the first check that fails, in the order of
`diagnose`, `left` the facts that nothing covers, where the checks before the coverage hold, and
`why` says what fails. -/
structure Report where
  stage : Nat
  left : Nat := 0
  why : String
  /-- where the input isn't linked: what the census says of its reading and of the steps that it is of -/
  census : List String := []

/-- Whether `a` goes further than `b`, or as far leaving fewer facts. -/
def Report.better (a b : Report) : Bool :=
  a.stage > b.stage || (a.stage == b.stage && a.left < b.left)

def Report.best : List Report → Option Report
  | [] => none
  | a :: as => some (as.foldl (fun best b => if b.better best then b else best) a)

/-- The first of the named checks that fails. -/
def firstFailing (checks : List (String × (Unit → Bool))) : Option String :=
  (checks.find? fun (_, b) => !b ()).map (·.1)

/-- The facts of `r` that `cov`, `mid` and `last` don't cover and that don't follow from the clauses `X` and the facts
before them (`follows`), with their kinds, the tags of their clauses and these clauses. The facts
after them may follow from them, so that these are the ones to cover. -/
def factsLeft (r : TermSteps) (X : List Smtm.SmtTerm) (cov mid last : Eo.Term → Bool) :
    List (String × Logos.Sexp) :=
  let tags := r.tags ++ List.replicate (r.facts.length - r.tags.length) none
  let (_, left) := (r.facts.zip (r.kinds.zip tags)).foldl (fun (c, left) (t, (k, clause), tag) =>
      let ok := cov t || entailedQuick (Thunk.mk fun _ => c) t || mid t ||
        follows r true (Thunk.mk fun _ => c) t || last t
      let kind := match tag with
        | some (x, role) => s!"{k} ({x} {role})"
        | none => k
      (Inox.Justified.addFact c t, if ok then left else (kind, clause) :: left))
    (clauseCache r X, [])
  left.reverse

/-- What fails of `rulesCheck R r L`, where the input `R` is linked with the query of `r`. -/
def diagnoseRules [Inox.Joined.ByResults] (R : Inox.Joined.InputRead) (r : TermSteps) (L : Inox.Joined.Link)
    (remaining : Bool) : Report :=
  let clash := r.fresh.filter fun st =>
    !apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      { r with fresh := [st] }
  match firstFailing [
      ("the input is not linked with the query once the steps are arranged", fun _ => linkedCheck R r L),
      ("the assumptions of the proof are not those of its steps", fun _ => Inox.Rules.closedCheck r),
      ("a fresh symbol is a function of the program or a variable of the query: " ++
        ", ".intercalate (clash.filterMap fun st => (asConst (__eo_to_smt st.const)).map fun c => String.ofList (c.1.map Char.ofNat)), fun _ => clash.isEmpty),
      ("the intended model of the steps is not shown to exist", fun _ => Inox.Rules.intendedCheckAny r)] with
  | some why => { stage := 4, why }
  | none =>
    let left := withCovered R r L (factsLeft r)
    let kinds := left.map (·.1)
    let counts := kinds.eraseDups.map fun k => s!"{k} {kinds.count k}"
    { stage := 5, left := left.length
      why := s!"{left.length} of {r.facts.length} facts are not covered " ++
        s!"[{", ".intercalate counts}]" ++
        (if remaining then "".intercalate (left.map fun (k, clause) => s!"\n  {k}: {text clause}") else "") }

/-- The functions of the query that no equation defines whose calls may get stuck, and what fails of
`safeFree` for each. -/
def whyLoose [Inox.Joined.ByResults] (R : Inox.Joined.InputRead) (r : TermSteps) (L : Inox.Joined.Link) : List String :=
  let D := dataOf r
  let S := sigsR r
  ((freeSigs r).zip (Inox.Joined.freeBodies R r L)).filterMap fun (s, b) =>
    if s.safe || s.app || s.fail then none else
    let (refs, b) := splitRefs b
    some (s!"{s.name}: " ++ ", ".intercalate ([("has several meanings", !L.answers s.name),
      ("checks its result", refs.isEmpty), ("has a result of no kind", (kind D s.ret).isSome),
      (s!"is no expression of its kind: {ppE 8 b}", infer D S s.params b == kind D s.ret),
      (s!"may get stuck: {ppE 8 b}", safeB D S s.params b)].filterMap fun (w, ok) => if ok then none else some w))

partial def dbgK : Inox.Lowered.LK → String
  | .int => "int" | .prim => "prim" | .any => "any" | .bool => "bool" | .unit => "unit"
  | .data s => s!"data {s}" | .code g => s!"code {g}" | .fn g n => s!"fn {g} {n}"
  | .tuple ks => s!"tuple [{",".intercalate (ks.map dbgK)}]" | .mset _ e => s!"mset {dbgK e}" | .mmap _ _ a b => s!"mmap {dbgK a} {dbgK b}"
  | .wrap w => s!"wrap {w}" | .tupd c _ => s!"tupd {c}" | _ => "?"

/-- where `lowersCheck` stops -/
partial def dbgLow (S : Inox.Lowered.LSig) (Γ : Inox.Semantics.Id → Option (Inox.Semantics.Expr × Inox.Lowered.LK)) (d : Nat)
    (e e' : Inox.Semantics.Expr) (is : List Inox.Semantics.Id := []) : List String :=
  if d > 12 then [] else
  let ks : List Inox.Lowered.LK := [.prim, .int, .bool, .any] ++ is.map .data
  let oks := (ks.filter (Inox.Lowered.lowersCheck S 1000 Γ e e' ·)).map dbgK
  let pre := String.ofList (List.replicate (2*d) ' ')
  let low := match Inox.Lowered.lower S (fun _ _ => none) 1000 Γ e with
    | some (x, k) => s!"lower {ppE 6 x} : {dbgK k}" | none => "lower none"
  let head := s!"{pre}{oks} {ppE 6 e} ~> {ppE 7 e'} | {low}"
  if !oks.isEmpty then [head] else head :: match e, e' with
    | .And es, .And es' => (es.zip es').flatMap fun (a, b) => dbgLow S Γ (d+1) a b is
    | .Not a, .Not b => dbgLow S Γ (d+1) a b is
    | .Equals a b, .Equals a' b' => dbgLow S Γ (d+1) a a' is ++ dbgLow S Γ (d+1) b b' is
    | .LessEquals a b, .LessEquals a' b' => dbgLow S Γ (d+1) a a' is ++ dbgLow S Γ (d+1) b b' is
    | .LessThan a b, .LessThan a' b' => dbgLow S Γ (d+1) a a' is ++ dbgLow S Γ (d+1) b b' is
    | .Plus a b, .Plus a' (.Plus b' _) => dbgLow S Γ (d+1) a a' is ++ dbgLow S Γ (d+1) b b' is
    | .Minus a b, .Minus a' b' => dbgLow S Γ (d+1) a a' is ++ dbgLow S Γ (d+1) b b' is
    | .FunctionInvocation f Ts es, .FunctionInvocation f' _ es' => [s!"{pre}CALL {f} {Ts.map tyShape} {(S.funs f Ts).map fun (g, ks, k) => (g, ks.map dbgK, dbgK k)}"] ++ (es.zip es').flatMap fun (a, b) => dbgLow S Γ (d+1) a b is
    | .ADT c tps es, .ADT c' _ _ => match S.invs c with
      | some (p, fields, B) => [s!"{pre}INV {c} partial {S.isPartial} strict {S.strict} invFn {S.invFn c} sep {S.invSep} plain {S.plainFields fields} ctorAt {S.ctorAtB c tps c'} : {(Inox.Lowered.instInv c p fields es 1000 B).map fun I => (ppE 12 I, Inox.Lowered.lowersCheck S 1000 Γ I (.BooleanLiteral true) .prim)}"]
      | none => [s!"{pre}INV none"]
    | .UninterpretedCall f tps es, .FunctionInvocation g _ (c' :: es') =>
      match S.unintOf f tps, S.apps g with
      | some (_, c, g'), some (ks, k0) => [s!"{pre}UCALL {f} {c} {g'} vs {g} {Inox.Lowered.nullaryOf c'} ctx {es.map fun a => match a with | .Variable x => ((Γ x).map fun (p : Inox.Semantics.Expr × Inox.Lowered.LK) => (ppE 4 p.1, dbgK p.2)) | _ => none} args {(es.zip (es'.zip ks)).map fun (a, b, k) => (dbgK k, Inox.Lowered.lowersCheck S 1000 Γ a b k)} {dbgK k0}"]
      | a, b => [s!"{pre}UCALL {f} unintOf {a.isSome} apps {b.isSome}"]
    | .UninterpretedCall f tps es, .Assume p' (.FunctionInvocation g tps' (c' :: es')) =>
      (match S.unintOf f tps, S.apps g with
      | some (θ, _, _), some (ks, k0) => [s!"{pre}UREF {f} uref {(S.uref f θ).map fun (xs, r, p) => (xs, r, ppE 8 p)} rtyp {S.rtyp f θ} guard {(Inox.Lowered.underGuard (S.uguard f θ) es' p').map (ppE 8)} pred {(S.uref f θ).map fun (xs, r, p) => match p' with | .And [_, q] => (Inox.Lowered.lowersCheck S.base 1000 (Inox.Lowered.refCtx xs ks es' r k0 (.FunctionInvocation g tps' (c' :: es'))) p q .any, ppE 9 q) | _ => (false, "")}"]
      | _, _ => [s!"{pre}UREF none"]) ++ dbgLow S Γ (d+1) e (.FunctionInvocation g tps' (c' :: es')) is
    | .UninterpretedCall f tps es, .Let .. => 
      let u := Inox.Lowered.unlets e'
      match u.2.2, u.1.reverse, u.2.1.reverse with
      | .Assume p' (.Variable r1), r' :: rys, .FunctionInvocation g _ (c' :: vs) :: res =>
        match S.unintOf f tps, S.apps g with
        | some (θ, c, g'), some (ks, k0) => (match S.uref f θ with
          | some (xs, r, pred) =>
            let ys := rys.reverse.map Inox.Semantics.Expr.Variable
            [s!"{pre}LETARM {g' == g} null {Inox.Lowered.nullaryOf c' == some c} r {r1 == r'} vs {Inox.Lowered.varsEq vs rys.reverse} notin {decide (r' ∉ rys)} letsOk {Inox.Lowered.letsOk rys.reverse res.reverse} args {(es.zip (res.reverse.zip ks)).map fun (a, b, k) => Inox.Lowered.lowersCheck S 1000 Γ a b k} prop {Inox.FMono.propForm pred} pred {ppE 9 pred} p' {ppE 9 p'} ug {(Inox.Lowered.underGuard (S.uguard f θ) ys p').map (ppE 9)} rtyp {S.rtyp f θ} base {match p' with | .And (_ :: ps) => ps.map (fun q => Inox.Lowered.lowersCheck S.base 1000 (Inox.Lowered.refCtx xs ks ys r k0 (.Variable r')) pred q .any) | _ => []} low {(Inox.Lowered.lower S.base (fun _ _ => none) 1000 (Inox.Lowered.refCtx xs ks ys r k0 (.Variable r')) pred).map fun (a, k) => (ppE 9 a, dbgK k)}"]
          | none => [s!"{pre}LETARM no uref"])
        | _, _ => [s!"{pre}LETARM no unintOf"]
      | _, _, _ => [s!"{pre}LETARM shape"]
    | e, .Assume _ b' => dbgLow S Γ (d+1) e b' is
    | .Application f es, .FunctionInvocation ga _ (f' :: es') => [s!"{pre}APP {ga} apps {(S.apps ga).map fun (ks, k) => (ks.map dbgK, dbgK k)} dataKinds {(S.apps ga).map fun (ks, _) => (es.zip (es'.zip ks)).map fun (a, b, k) => Inox.Lowered.lowersCheck S 1000 Γ a b k}"] ++ dbgLow S Γ (d+1) f f' is ++ (es.zip es').flatMap fun (a, b) => dbgLow S Γ (d+1) a b is
    | _, _ => []

partial def dbgTy : Inox.Semantics.Ty → String
  | .ADTType s Ts => s!"{s}[{",".intercalate (Ts.map dbgTy)}]"
  | .FunctionType As B => s!"({",".intercalate (As.map dbgTy)})=>{dbgTy B}"
  | .TypeParameter a => a
  | .SetType A => s!"Set({dbgTy A})" | .MapType A B => s!"Map({dbgTy A},{dbgTy B})"
  | .RefinementType _ B p => "{" ++ dbgTy B ++ " | " ++ ppE 4 p ++ "}"
  | .TupleType Ts => s!"Tuple({",".intercalate (Ts.map dbgTy)})"
  | T => tyShape T

partial def allU (e : Inox.Semantics.Expr) : List String :=
  (match e with | .UninterpretedCall f tps _ => [s!"{f} at {tps.map dbgTy}"] | .Application _ _ => ["app"] | _ => []) ++
   (match Inox.Lowered.kids e with | some (_, es) => es.flatMap allU | none => ["?"])

open Inox.Joined Inox.Semantics Inox.Certify in
def itemLink [Inox.Joined.ByResults] (Γq : List (Id × Ty)) (qOk : Expr → Bool) (R : InputRead) (r : TermSteps) (L : Link)
    (nf : Id → Bool := fun _ => false) : List (Nat × Bool) :=
  let S := L.sig R
  let Γ := L.ctx R
  let Γt := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let Qt := queryOf r.tuples (appIds r) r.query
  let D := dataOf r
  let W := L.wkeys R
  let M := keptPairs R L (linkProgram R r L) L.sortPairs
  [(0, (dataLinkCheck R L (linkProgram R r L) M)),
   (1, (((freeSigs r).zip (freeBodies R r L)).all (fun (s, b) => (!s.safe || safeFree r L s b nf) &&
    if s.fail then failSigOk r L s else
    if s.app then appSigOk r L s else
    (S.apps s.name).isSome ||
    L.υ.any (·.2 == s.name) || L.mg.any (fun m => m.h == s.name || m.c == s.name) ||
      L.cs.any (·.1 == s.name) || L.fps.any (·.1 == s.name) || L.lf.any (·.1 == s.name) ||
      (kind D s.ret).isSome && infer D (sigsR r) s.params (splitRefs b).2 == kind D s.ret))),
   (2, (R.vars.all (fun p => (isPrimTy p.2 || isDataTy p.2 || isFunArrow p.2 ||
      (smKind L.τ (L.ds R) p.2).isSome || isTupTy p.2 || isConvTy p.2 || (L.fk R p.2).isSome) &&
      ((L.fk R p.2).isNone || Inox.Lowered.tyEq 1000 (erase (R.tyOf p.1 p.2)) (erase p.2) &&
        L.innerTy R (R.tyOf p.1 p.2) p.2)))),
   (3, (Qt.all qOk)),
   (4, (L.φ.all (fun (f, _) => match S.funs (L.fn f) (L.θs.lookup f) with
      | some (g, ks, k) => funCheck S R
          (r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)) (L.fn f)
          (L.θs.lookup f) g ks k
      | none => true))),
   (5, (Γq.all (fun (y, T) => match L.pre y with
      | some x =>
        (match R.vars.lookup x with
          | some T' => match L.td.lookup y with
            | some (c, _) => L.tdOk R D c T' T || L.tdFnOk R D c T' T
            | none => primEq T' T || fieldTyOk L.μ T' T ||
              (isFunArrow T' && (T matches .IntegerType &&
                (L.ψ.lookup x).all (fun g => (L.fnT.lookup g).isNone) || L.typedVar R r x T)) ||
              (match wrapTy L.τ T', T with
                | some w, .ADTType s [] => wrapOk D w.2 s
                | _, _ => false) ||
              smTyOk D L.τ L.τs (L.ds R) L.μ T' T || tupTyOk D L.μ T' T ||
              convEq D L.μ T' T || fnTyOk D L.τ L.τs (L.fk R) L.μ T' T
          | none => false) &&
        (match Γ x with
          | some (e, _) => ctxVar e == some y
          | _ => false)
      | none => match W.lookup y with
        | some T' => witTyOk D R L y T' T
        | none => if (L.lm.lookup y).isSome then L.lamVar R r y T else (match Γt.lookup y with
          | some .IntegerType => (T matches .IntegerType)
          | some (.SetType .IntegerType) => L.sd.any (·.2.2 == y) && (T matches .SetType .IntegerType)
          | _ => (T matches .BooleanType))))),
   (6, (L.ρ.all (fun (x, _) => match Γ x with
      | some (e, _) => match ctxVar e with
        | some y => L.pre y == some x && Γq.any (·.1 == y)
        | none => true
      | _ => true))),
   (7, (L.κ.all (fun ((c, i), _) => match L.κ.lookup (c, i) with
      | some c' => ctorCheck S R.ctors R.sorts ((dataOf r).flatMap (ctorsOfDataR (L.refinements R)))
          ((dataOf r).map fun d => .Sort d.name [] none none) i c c'
      | none => true))),
   (8, (L.κ.all (fun (p, _) => L.κ.all fun (q, _) =>
      (!(L.κ.lookup p == L.κ.lookup q) || p.1 == q.1) &&
        (p.1 != q.1 || ctorsApart (dataOf r) (L.κ.lookup p) (L.κ.lookup q))))),
   (9, (L.σ.all (fun ((i, f), _) => L.σ.all fun ((j, g), _) =>
      !(i == j && S.fields i f == S.fields i g) || f == g))),
   (10, (L.κ.all (fun ((c, i), _) => match lookup_ctor R.ctors c with
      | .Ok (.Constructor _ _ fs) =>
        (L.instFields R i fs).all (fieldKindOk (S.fieldKinds i) (L.fieldKind R i))
      | _ => true))),
   (11, (dataMapOk R.ctors R.sorts S.ctors (dataOf r) L.μ)),
   (12, ((richMapOk R.ctors R.sorts S.ctors (dataOf r) L.τ L.τs L.μ L.kd &&
      richMapOk R.ctors R.sorts S.ctors (dataOf r) L.τ L.τs L.μ L.kf))),
   (13, (L.ψ.all (fun (x, g) => appCheckL R r L x g))),
   (14, (L.ψr.all (fun (x, g) => rappCheck R r L x g))),
   (15, (unintsCheck R r L)),
   (16, (decide (W.map Prod.fst).Nodup)),
   (17, (W.all (fun (y, _) => L.pre y == none && Γq.any (·.1 == y)))),
   (18, (wrapLinkCheck L (linkProgram R r L))),
   (19, (L.φ.all (fun (f, _) => match S.rfuns (L.fn f) (L.θs.lookup f) with
      | some (g, ks, k) => funCheck S.base R
          (r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)) (L.fn f)
          (L.θs.lookup f) g ks k
      | none => true))),
   (20, (L.mg.all (mergeCheck R r L))),
   (21, (L.cs.all (constCheck R r L))),
   (22, (L.fps.all (fpCheck R r L))),
   (23, (L.lm.all (fun p => lamFree R r L p.1))),
   (24, (L.gt.all (gtCheck R r L))),
   (25, (L.wa.all (waCheck R r L))),
   (26, (((L.quots.isNone || heldOk R.funs R.ctors R.sorts && readInvsOk R.funs R.ctors R.sorts) && typFnsCheck R r L))),
   (27, ((decide ((L.wkeys R ++ L.gkeys R).map Prod.fst).Nodup &&
      (L.gkeys R).all (fun (y, T) => (T matches .IntegerType) && !Γt.any (·.1 == y)) &&
      L.td.all fun (_, c, fs) => tdCtorCheck ((dataOf r).flatMap (ctorsOfDataR (L.refinements R)))
        ((dataOf r).map fun d => .Sort d.name [] none none) c fs &&
          (L.refinements R).all (·.1 != c))))]

def dbgL [Inox.Joined.ByResults] (R : Inox.Joined.InputRead) (r : TermSteps) (L : Inox.Joined.Link) : List String :=
  let L := if (L.refsOf R).isEmpty then L else L.withRefs R r
  let S := L.sig R
  let D := dataOf r
  let fr : List (Sig × Inox.Semantics.Expr) := ((freeSigs r).zip (Inox.Joined.freeBodies R r L))
  [s!"ITEMS lems {Inox.Joined.lemsCheck R r L} quots {L.quots.isNone} {(itemLink (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Inox.Joined.qArms R r L) R r L).filterMap fun (p : Nat × Bool) => if p.2 then none else some p.1}", s!"UINFO total {R.total} {L.υ.map fun (f, _) => (f, match L.unintTyOf R f with | some (.PiType ps (.RefinementType r _ pred)) => (r, (Inox.Semantics.param_types ps).map (L.refPar R), Inox.Joined.boolExpr R.funs pred, ppE 9 pred, Inox.Joined.growN R.funs (R.funs.length + 1) (Inox.Joined.resCalls pred), Inox.Joined.boolRes [] pred) | _ => ("", [], false, "", [], false))}", s!"UCALLS {(R.query ++ R.final).flatMap allU} rich {(L.instIds R).map L.rich} apps {L.ψ.map fun (x,g) => (x, g, (L.appTy R g).map dbgTy, ((L.sig R).apps g).map fun (p : List Inox.Lowered.LK × Inox.Lowered.LK) => (p.1.map dbgK, dbgK p.2))} vark {R.vars.map fun p => (p.1, dbgK (Inox.Joined.paramKind L.τ (L.ds R) L.fg (L.cg R) p.2))}",
   s!"vars {R.vars.map fun p => (p.1, dbgTy p.2)}", s!"tys {L.tys.map fun (g, k, T) => (g, dbgK k, dbgTy T)} tot {L.υ.map fun (f, _) => (L.unintTyOf R f).map fun T => (Inox.Joined.totalFnTy R.detTy T, Inox.Joined.isFnTy T, dbgTy (Inox.Semantics.erase T))}",
   s!"free {fr.map fun (s, _) => (s.name, s.params.map fun (p : Inox.Semantics.Id × Inox.Semantics.Ty) => dbgTy p.2, dbgTy s.ret)}",
   s!"phi {L.φ.map fun (f, g) => (f, L.fn f, ((L.θs.lookup f).getD []).map dbgTy, g)}",
   s!"unints {(L.υ.map (·.1)).map fun (f : Inox.Semantics.Id) => (f, (L.unintTyOf R f).map dbgTy, L.utypOf R f, (L.tys.map (·.1)).map fun (t : Inox.Semantics.Id) => (t, L.restypOf R f t),
      match L.unintTyOf R f, L.ψ.lookup f with
      | some T, some g => match Inox.Joined.unintSigTys T, (L.appTy R g).bind (Inox.Joined.funKinds L.τ (L.ds R) L.fg (L.cg R) (L.resData R)) with
        | some (Ts, U), kk => (Ts.map (Inox.Joined.argAsIs (L.argTyped R) R.ctors R.sorts), Ts.map (Inox.Joined.argTyOk R.ctors R.sorts), dbgTy U, kk.isSome)
        | _, _ => ([], [], "none", false)
      | _, _ => ([], [], "nolookup", false))}",
   s!"mu {L.μ.map fun (T, s) => (dbgTy T, s)} kd {L.kd.map fun (s, Ts) => (s, Ts.map dbgTy)} kf {L.kf.map fun (s, Ts) => (s, Ts.map dbgTy)} kappa {L.κ} tau {L.τ}",
   s!"sorts {R.sorts.map fun | .Sort s tps inv eq => (s, tps, inv, eq)} quots {L.quots.isSome} props {R.props} instIds {(L.instIds R)} propSort {(L.instIds R).map (L.propSort R)} fields {(L.instIds R).map fun s => L.fieldsAll R (Inox.Lowered.elK (fun i => (L.instIds R).contains i)) (· == s)} eqList {L.eqList R}",
   s!"inst {(L.instIds R).map fun (i : Inox.Semantics.Id) => (i, L.dataKind R i, L.rich i, (L.dataSorts R).contains i, (L.plainSorts R).contains i, L.eqS R i)} kdOk {L.kdOk R} kfOk {L.kfOk R} kdom {L.kd.map fun (s, Ts) => (s, Ts.map dbgTy, L.kdom s Ts, L.nmE s Ts, L.richAt R s Ts)}",
   s!"bad free {(fr.filter fun (s, b) => !(if s.fail then Inox.Joined.failSigOk r L s else
      if s.app then Inox.Joined.appSigOk r L s else
      (S.apps s.name).isSome ||
      L.υ.any (·.2 == s.name) || L.mg.any (fun m => m.h == s.name || m.c == s.name) ||
        L.cs.any (·.1 == s.name) || L.fps.any (·.1 == s.name) ||
        (kind D s.ret).isSome && infer D (sigsR r) s.params (splitRefs b).2 == kind D s.ret)).map fun (s, b) => (s.name, ppE 6 b)}"] ++
  L.φ.filterMap fun (f, _) =>
      match S.funs (L.fn f) (L.θs.lookup f) with
      | some (g, ks, k) => if Inox.Joined.funCheck S R
          (r.equations.map funOf ++ freeDefs (freeSigs r) (Inox.Joined.freeBodies R r L)) (L.fn f)
          (L.θs.lookup f) g ks k then none else some s!"bad fun {f} ~> {g}: {match (R.funs.find? fun d => match d with | .FunDef h _ _ _ _ _ => h == L.fn f) with
            | some (.FunDef _ _ ps Ts _ b) => s!"{ps.zip (Ts.map dbgTy)} {ppE 8 b}" | none => "?"} ~> {match r.equations.find? (fun e => (sigOf e).name == g) with
            | some e => s!"{(sigOf e).params.map fun (p : Inox.Semantics.Id × Inox.Semantics.Ty) => (p.1, dbgTy p.2)} {ppE 8 (bodyOf e)}" | none => "?"}"
      | none => none

/-- debug: the guards of the query -/
partial def dbgGuard [Inox.Joined.ByResults] (R : Inox.Joined.InputRead) (r : TermSteps) (L : Inox.Joined.Link) (d : Nat) (g : Inox.Semantics.Expr) : List String :=
  let Γt := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let P := Inox.Joined.linkProgram R r L
  let ok := Inox.Joined.guardOk R r L g
  let pre := String.ofList (List.replicate (2*d) ' ')
  let head := s!"{pre}{ok} typedAsm={Inox.Joined.typedAsm R L Γt g} refl={Inox.Joined.reflGuard P Γt g} : {ppE 6 g}"
  let head := match g with
    | .Equals (.Variable x) (.Variable _) => match Γt.lookup x with
      | some T => head ++ s!" foTy={Inox.Joined.foTy (Inox.Joined.pSs P) (Inox.Joined.foSorts (Inox.Joined.pCs P) (Inox.Joined.pSs P)) (Inox.Semantics.erase T)} foKeys={Inox.Joined.foKeys (Inox.Joined.pCs P) (Inox.Joined.pSs P) (Inox.Semantics.erase T)} tcv={Inox.Joined.tcvTy (Inox.Joined.pSs P) (Inox.Joined.tcvSorts (Inox.Joined.pCs P) (Inox.Joined.pSs P)) (Inox.Semantics.erase T)}"
      | none => head ++ " no type"
    | _ => head
  if ok then [head] else head :: match g with
    | .And gs => gs.flatMap (dbgGuard R r L (d+1))
    | .IfExpr c a b => dbgGuard R r L (d+1) c ++ dbgGuard R r L (d+1) a ++ dbgGuard R r L (d+1) b
    | _ => []

partial def dbgQ [Inox.Joined.ByResults] (R : Inox.Joined.InputRead) (r : TermSteps) (L : Inox.Joined.Link) (q : Inox.Semantics.Expr) : List String :=
  let S := L.sig R
  let M := Inox.Joined.keptPairs R L (Inox.Joined.linkProgram R r L) L.sortPairs
  let ok := Inox.Joined.qArms R r L q
  s!"q {ok} lowerOkW={Inox.Joined.lowerOkW R r L (Inox.Joined.lowM R r L) q} : {ppE 5 q}" :: if ok then [] else match q with
    | .Assume a b => dbgGuard R r L 1 a ++ dbgQ R r L b
    | _ => [s!"BODY {ppE 25 q}"] ++ R.final.map (fun f => s!"FINAL {ppE 25 f}") ++ [s!"valKinds {(L.tys.map (·.1)).map fun (t : Inox.Semantics.Id) => (t, (L.valKindsOf R t).map dbgK)}"] ++
        R.final.flatMap (fun f => dbgLow S (L.ctx R) 0 f (Inox.Joined.lamSub L q) (L.instIds R))

/-- What fails of the arm of the input `R` with the steps `r` (`linkedWhy`), with constants of the query for the
variables that only lambdas mention where `owned` says so. -/
def diagnoseLinkedAt [Inox.Joined.ByResults] (owned : Bool) (n : Nat) (certificate : Logos.Sexp) (checked : Checked)
    (r : TermSteps) (remaining : Bool) (R : Inox.Joined.InputRead)
    (own0 : List (Inox.Semantics.Id × Inox.Semantics.Id) := [])
    (lets : List (Inox.Semantics.Id × Inox.Semantics.Expr) := [])
    (made : List (Eo.Term × Inox.Semantics.Expr) := []) : Option Report :=
  let tys := Inox.Joined.solverVarTys certificate checked R
  let named := ((Inox.Joined.readLowering certificate checked).map (·.vars)).getD []
  let lams := Inox.Joined.madeLams certificate checked { r with query := r.query.filter (!(letLamClauses made).contains ·) }
  let late := (Inox.Joined.splitMade tys lams).2
  let R := R.addMade (letLamConstraints made ++ Inox.Joined.lateMade certificate checked r R own0 [] (Inox.Joined.splitMade tys lams).1)
  let us := Inox.Joined.solverVars tys late
  let late := Inox.Joined.lateMade certificate checked r R own0 us late
  let choose (r : TermSteps) (own : List (Inox.Semantics.Id × Inox.Semantics.Id)) : Inox.Joined.Link :=
    Inox.Joined.Link.choose certificate checked
      ((R.addVars (us.map (·.1)) (us.map (·.2))).addMade late) r (own0 ++ own ++ us.map fun (w, _) => (w, w))
  let L0 := choose r []
  let own := if owned then ownConsts R r L0 named else []
  if owned && own.isEmpty then none else
  let r := if owned then withOwn r own else r
  let L0 := if owned then choose r (ownNames own) else L0
  let ps := Inox.Joined.chooseParts R r L0
  let R := R.addParts ps
  let L0 := { L0.addParts ps with outer := n, lets := lets }
  let ws := Inox.Joined.witDiffs R r L0 tys (comparedLams R r tys late)
  let R := (R.addVarsL ws).addMade late
  let L := L0.addWits ws
  let r0 := r
  let r := markSafe R r L
  if !sourceCheck r then some { stage := 1, left := (whyLoose R r L).length, why := s!"outside the fragment: {whySource r}{
    match whyLoose R r L with | [] => "" | ws => "\n  " ++ "\n  ".intercalate ws}" } else
  (match firstFailing [
      ("the bodies of functions with lambdas don't type check generically", fun _ =>
        Inox.Joined.genericB R),
      ("the types of its function variables are not read", fun _ => R.funTysOk),
      ("a predicate quantifies over refined values, or a proposition of the query is not read",
        fun _ => predsCheckP (Inox.Joined.linkQuants R r L) r),
      ("the input is not linked with the query" ++ (if Inox.Joined.linkCheck R r L then "" else
        "\n".intercalate ("" :: dbgL R r L ++ ((queryOf r.tuples (appIds r) r.query).flatMap (dbgQ R r (if (L.refsOf R).isEmpty then L else L.withRefs R r))))), fun _ => Inox.Joined.linkCheck R r L),
      ("the refinements of the fields of Logos are not those of the input", fun _ =>
        Inox.Joined.typedCheck R r L),
      ("results of functions applied to function values have refinements", fun _ =>
        Inox.Joined.fnTCheck R r L),
      ("the relation of results doesn't speak of the types of its function values", fun _ =>
        Inox.Joined.perLinkOk R L)] with
    | some why =>
      -- of the readings that aren't linked, the report is on the one that types the most variables of the query
      some { stage := 3, left := varsLeft R r L, why
             census := s!"result checks: {checked.resultChecks.map fun (f, _, cs) => (f, cs.length)}, read for {
               (r.equations.filter (!·.refs.isEmpty)).length} equations" ::
               census certificate checked R r (own0 ++ ownNames own) lets }
    | none => Report.best ((choicesOf R r0 L).map fun r' => diagnoseRules R r' L remaining))

/-- What fails of the arm of the input `R` with the steps `r` (`linkedWhy`), of the link that goes further. -/
def diagnoseLinked [Inox.Joined.ByResults] (n : Nat) (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (remaining : Bool)
    (R : Inox.Joined.InputRead) (own : List (Inox.Semantics.Id × Inox.Semantics.Id) := [])
    (lets : List (Inox.Semantics.Id × Inox.Semantics.Expr) := [])
    (made : List (Eo.Term × Inox.Semantics.Expr) := []) : Option Report :=
  Report.best ([false, true].filterMap fun owned =>
    diagnoseLinkedAt owned n certificate checked r remaining R own lets made)

/-- What fails of the arm of the input `R` where variables name some of its lambdas (`namedWhy`). -/
def diagnoseNamed [Inox.Joined.ByResults] (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (remaining : Bool)
    (R : Inox.Joined.InputRead) : Option Report :=
  match Inox.Joined.chooseNamed R (Inox.Joined.Link.choose certificate checked R r) with
  | [] => none
  | ds => if Inox.Joined.namedsCheck R ds then
      diagnoseLinked R.vars.length certificate checked r remaining (R.nameLams ds)
    else none

/-- What fails of the arm of the input `R` where variables stand for the lets that its lambdas capture (`letsWhy`). -/
def diagnoseLets [Inox.Joined.ByResults] (certificate : Logos.Sexp) (checked : Checked) (r : TermSteps) (remaining : Bool)
    (R : Inox.Joined.InputRead) : Option Report :=
  match letsOf R with
  | [] => none
  | lets =>
    let r := withVars r (varConsts certificate checked)
    let ds := chooseLets (fun R r own => Inox.Joined.Link.choose certificate checked R r own) R r lets
    let ls := ds.lets.map (·.d)
    if !ls.isEmpty && Inox.Joined.nameLetsCheck R ls then
      diagnoseLinked R.vars.length certificate checked (withLets r ds) remaining (R.nameLets ls) ds.own
        (Inox.Joined.fnLets ls) ds.lams
    else none

/-- What fails of the arms of the terms `t` that Logos reads from the certificate (`termsWhy`). -/
def diagnoseTerms [Inox.Joined.ByResults] (certificate : Logos.Sexp) (checked : Checked) (remaining : Bool)
    (t : Except String TermSteps) : Report :=
  match t with
  | .error why => { stage := 0, why := s!"on terms: {why}" }
  | .ok r =>
    let r' := withoutRefl r
    let r := if r'.query.length == r.query.length then r else withVars r' (varConsts certificate checked)
    match Inox.Joined.readInputKinds certificate with
    | .error why => { stage := 2, why := s!"the input isn't read: {why}" }
    | .ok (R0, sigsAt, plain) =>
      let encoded := Inox.Joined.encodedInput certificate
      let bags := (encodedReadings certificate).flatMap fun Re => if Inox.BagInput.check certificate R0 Re then
          (diagnoseLinked 0 encoded checked r remaining Re).toList
        else
          let Re := { Re with contracts := Inox.BagInput.varsContracts certificate R0 Re }
          match Inox.BagInput.varsOf certificate R0 Re with
          | some (L, C) =>
            match ((Inox.BagInput.admChecks L C R0 Re).filter (!·.2)).map (·.1) with
            | [] => (diagnoseLinked 0 encoded checked r remaining Re).toList
            | why => [{ stage := 2, why := s!"the input isn't encoded as the checker covers: {"; ".intercalate why}" }]
          | none => []
      let trusts := if r.trusted.isEmpty then "" else
        s!", trusting {r.trusted.length} steps of the proof"
      let Rs := withTermLets (opReadings certificate (inputReadings R0 sigsAt plain))
      match Report.best ((Rs.filterMap fun R => diagnoseLinked R.vars.length certificate checked r remaining R) ++
          Rs.filterMap (diagnoseLets certificate checked r remaining) ++
          Rs.filterMap (diagnoseNamed certificate checked r remaining) ++ bags) with
      | some d => { d with why := d.why ++ trusts }
      | none => { stage := 2, why := "the input isn't read" }

/-- What fails of `certify certificate`, of the reading that goes the furthest. -/
def diagnose [Inox.Joined.ByResults] (certificate : Logos.Sexp) (acc : Except String (Checked × List Steps))
    (remaining : Bool) : Report :=
  let refused := match acc with
    | .ok _ => ""
    | .error why => s!"the checker doesn't accept it: {(why.splitOn "\n").headD why}"
  let acc := match acc with
    | .ok a => some a
    | .error _ => match acceptTrusting true certificate with
      | .ok checked => some (checked, tableOf certificate checked (parsed checked))
      | .error _ => none
  match acc with
  | none => { stage := 0, why := refused }
  | some (checked, ss) =>
    let terms := ss.flatMap fun s =>
      let of (b f : Reading) := match b.steps.get with
        | .ok r => if r.foldable then [b, f] else [b]
        | .error _ => [b]
      of s.base s.fold ++ match s.base.steps.get with
        | .ok r => if r.negs == 0 then [] else of s.nbase s.nfold
        | .error _ => []
    match Report.best (terms.map fun t => diagnoseTerms certificate checked remaining t.steps.get) with
    | some d => { d with why := if refused.isEmpty then d.why else s!"{refused}; {d.why}" }
    | none => { stage := 0, why := refused }

def main (args : List String) : IO UInt32 := do
  let remaining := args.contains "--remaining"
  let links := args.contains "--links"
  let byResults := args.contains "--total"
  let files := args.filter fun a => a != "--remaining" && a != "--links" && a != "--total"
  if files.isEmpty then
    IO.eprintln "usage: inox-solution [--remaining] [--links] [--total] <file>..."
    return 2
  let mut total := 0
  let mut proved := 0
  for file in files do
    let mut n := 0
    for parsed in certificates (← IO.FS.readFile file) do
      n := n + 1
      total := total + 1
      match parsed with
      | .error e => IO.println s!"not shown {file} {n}: the certificate doesn't parse: {e}"
      | .ok certificate =>
        -- `certifyWhy certificate` (`Inox.Certify.certifyWhy_eq_P`), or `certifyWhyTotal certificate`
        -- (`Inox.Certify.certifyWhyTotal_eq_P`), whose readings of the script the report is on
        let certificates := (certificatesOf certificate).map fun certificate =>
          (certificate, Thunk.mk fun _ => acceptTable certificate)
        match certificates.findSome? fun (certificate, acc) => solutionWhyWithW byResults certificate acc with
        | some why =>
          proved := proved + 1
          IO.println s!"no solution {file} {n}: {why}"
        | none =>
          -- the last one has the script as it is, which may be the only one that the checker accepts
          for (certificate, acc) in ((certificates.filter fun (_, acc) => acc.get matches .ok _) ++ certificates).take 1 do
            let _ : Inox.Joined.ByResults := ⟨byResults, fullsOf byResults certificate, loosesOf byResults certificate⟩
            let d := diagnose certificate acc.get remaining
            IO.println s!"not shown {file} {n}: {d.why}"
            if links then
              for line in d.census do IO.println s!"  census: {line}"
      (← IO.getStdout).flush
  IO.println (s!"certify holds of {proved} of {total} certificates " ++
    (if byResults then "(Inox.Certify.certifyTotal_sound)" else
      "(Inox.Certify.certify_sound, certify_sound_sem, certify_sound_intended, certify_sound_intended_sem)"))
  return if proved == total && total > 0 then 0 else 1
