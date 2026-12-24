/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.WitDiffs
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section

/-!
# Inputs extended by the lambdas that the solver makes

Where the program compares functions by their values, the solver takes lambdas of its own, such as one
that tells two functions that take functions apart, and compares their applications. The query names such a
lambda in a clause `true ∨ l = l` (`madeClauses`), and the input is extended by a constraint with the lambda,
`true ∨ λ = λ` (`InputRead.addMade`), that the link reads the name of the lambda from. A solution of the
input is one of the extended input (`inputSolution_addMade`), whatever the constraint has beside `true`.
-/

namespace Inox.Joined

open Logos (Sexp)
open Inox.Semantics Inox.Bridge Inox.FMono

/-- The input with the constraints of `es` that are of `trueFirst` beside those of `R`. -/
def InputRead.addMade (R : InputRead) (es : List Expr) : InputRead :=
  { R with query := R.query ++ es.filter trueFirst }

theorem trueFirst_holds {O : Oracle} {P : Program} {env : Env} {e : Expr} (h : trueFirst e = true) :
    ftruth noGraph O P 1 env e = .Ok true := by
  have hl : fevalA (asmC noGraph O P) noGraph O P 1 env (.BooleanLiteral true) = .Ok (.BoolV true) := by
    rw [fevalA]
  have hb : feval_boolA (asmC noGraph O P) noGraph O P 1 env (.BooleanLiteral true) = .Ok true := by
    rw [feval_boolA, hl]
  unfold trueFirst at h
  split at h
  · rw [ftruthA_leaf _ _ _ _ _ _ (by simp [propForm]), fevalA, feval_orA]
    simp [hb, leafT]
  · rw [ftruthA, ftruth_anyA, ftruthA_leaf _ _ _ _ _ _ (by simp [propForm])]
    simp [hl, leafT]
  · cases h

/-- A solution of an input is one of the input extended by constraints of `trueFirst`. -/
theorem inputSolution_addMade {O : Oracle} {R : InputRead} {vs : List Value} (es : List Expr)
    (h : InputSolution O R vs) : InputSolution O (R.addMade es) vs := by
  obtain ⟨hty, bs, hbs, hq⟩ := h
  refine ⟨hty, bs, hbs, fun q hq' => ?_⟩
  rcases List.mem_append.mp hq' with hq' | hq'
  · exact hq q hq'
  · exact ⟨1, trueFirst_holds (List.mem_filter.mp hq').2⟩

/-- The expression `s` with the expressions of `θ` in the place of their atoms, `n` deep in
those. -/
def inlineAtoms (θ : List (String × Sexp)) : Nat → Sexp → Sexp
  | 0, s => s
  | n + 1, .atom a => match θ.lookup a with
    | some e => inlineAtoms θ n e
    | none => .atom a
  | n + 1, .expr es => .expr (es.map (inlineAtoms θ n))

/-- The lambdas of the templates of the certificate, each with the symbol that names it: the source of the
template of a lambda gives its application to its parameters, with the sorts of these, and its body. -/
def templateLams (certificate : Sexp) : List (String × Sexp) :=
  (Inox.Input.sectionOf certificate "templates").filterMap fun
    | .expr (.atom _ :: .expr (.atom "params" :: _) ::
        .expr (.atom "function" ::
          .expr (.expr [.atom "as", .atom "@", .expr (.atom "->" :: ss)] :: .atom l :: xs) :: b :: _) :: _) =>
      if ss.length == xs.length + 1 then
        some (l, .expr [.atom "lambda", .expr ((xs.zip ss).map fun (x, s) => .expr [x, s]), b])
      else none
    | _ => none

/-- The lambdas of the source expression `s` where the expression `t` of a template has symbols, each with the
symbol, if the two are the same otherwise, up to the names `ρ` of the variables of `t` in `s`. -/
partial def pairedLams (ρ : List (String × String)) (t s : Sexp) : Option (List (String × Sexp)) :=
  let all (ρ : List (String × String)) (ts ss : List Sexp) : Option (List (String × Sexp)) :=
    if ts.length != ss.length then none else
      ((ts.zip ss).mapM fun (t, s) => pairedLams ρ t s).map List.flatten
  match t, s with
  | .atom a, .expr (.atom "lambda" :: _) => some [(a, s)]
  | .atom a, .atom b => if (ρ.lookup a).getD a == b then some [] else none
  | .expr [.atom q, .expr bs, b], .expr [.atom q', .expr bs', b'] =>
    if q != q' then none
    else if ["let", "lambda", "forall", "exists"].contains q then
      let name : Sexp → Option String := fun | .expr [.atom x, _] => some x | _ => none
      let rest : Sexp → List Sexp := fun | .expr (_ :: es) => es | e => [e]
      do
        let ls ← all ρ (bs.flatMap rest) (bs'.flatMap rest)
        let ls' ← pairedLams ((bs.filterMap name).zip (bs'.filterMap name) ++ ρ) b b'
        some (ls ++ ls')
    else do some ((← all ρ bs bs') ++ (← pairedLams ρ b b'))
  | .expr ts, .expr ss => all ρ ts ss
  | _, _ => none

/-- The lambdas in the expression `s`, those around others first. -/
partial def sexpLams : Sexp → List Sexp
  | s@(.expr (.atom "lambda" :: es)) => s :: es.flatMap sexpLams
  | .expr es => es.flatMap sexpLams
  | .atom _ => []

/-- The lambdas in the bodies of the lambdas of the constraints that the certificate has no templates of,
each with the symbol that names it: nothing applies such a lambda, which another passes on, and it is
where the body of a template has the symbol. A lambda that captures a parameter of a lambda around it is
none of these: each value of the parameter gives another function value. -/
def innerTemplateLams (certificate : Sexp) : List (String × Sexp) :=
  let lams := templateLams certificate
  if lams.isEmpty then [] else
  let sources := ((Inox.Input.sectionOf certificate "input").flatMap fun
    | .expr (.atom "constraint" :: es) => es.flatMap sexpLams
    | _ => []).eraseDups
  let vars (ps : List Sexp) : List (String × Sexp) := ps.filterMap fun
    | .expr [.atom x, S] => some (x, S)
    | _ => none
  let captures (s : Sexp) : Bool := sources.any fun l => match l with
    | .expr [_, .expr ps, b] => (vars ps).any (fun p => Inox.Input.sexpMentions p.1 s) && (sexpLams b).contains s
    | _ => false
  let inner := lams.flatMap fun
    | (_, .expr [_, .expr ps, b]) => sources.flatMap fun
      | .expr [_, .expr ps', b'] =>
        if (vars ps).map (·.2) != (vars ps').map (·.2) then [] else
          (pairedLams (((vars ps).map (·.1)).zip ((vars ps').map (·.1))) b b').getD []
      | _ => []
    | _ => []
  inner.foldl (fun acc p => if (lams ++ acc).any (·.1 == p.1) || captures p.2 then acc else acc ++ [p]) []

/-- The points where the templates of the certificate compare the applications of two functions `f` and `g`,
in equalities `f xs = g xs`, by the symbols of the functions. -/
partial def comparedAt : Sexp → List (String × List Sexp)
  | .expr [.atom "=", .expr (.expr [.atom "as", .atom "@", s] :: .atom f :: xs),
      .expr (.expr [.atom "as", .atom "@", s'] :: .atom g :: ys)] =>
    if s == s' && xs == ys then [(f, xs), (g, xs)] else []
  | .expr es => es.flatMap comparedAt
  | _ => []

/-- The expression `s` where an equality of a variable of `xs` with a lambda of `lams` is that of their
applications at the arguments of `pts` for the lambda, and true if it has none. The variables of `xs` are those of
functions, by their sorts. The body of a lambda can't compare functions by their values, and the solver makes
such a lambda to tell its arguments apart where their applications at these arguments differ. -/
partial def comparePoints (lams : List (String × Sexp)) (pts : List (String × List Sexp))
    (xs : List (String × Sexp)) (s : Sexp) : Sexp :=
  let at? (x l : String) : Option Sexp := do
    let S ← xs.lookup x
    if (xs.lookup l).isSome then none else
    let (names, b) : List String × Sexp := match lams.lookup l with
      | some (.expr [_, .expr ps, b]) => (ps.filterMap fun | .expr [.atom y, _] => some y | _ => none, b)
      | _ => ([], .atom l)
    let es := (pts.filter fun (m, as) => m == l && !as.isEmpty && as.length == names.length).map fun (_, as) =>
      Sexp.expr [.atom "=", .expr (.expr [.atom "as", .atom "@", S] :: .atom x :: as),
        inlineAtoms (names.zip as) 1000 b]
    match es with
    | [] => some (.atom "true")
    | [e] => some e
    | es => some (.expr (.atom "and" :: es))
  match s with
  | .expr [.atom "=", .atom a, .atom b] => ((at? a b).orElse fun _ => at? b a).getD s
  | .expr es => .expr (es.map (comparePoints lams pts xs))
  | s => s

/-- The lambda `e`, with the lambdas of `lams` and `inner` inlined, where those that compare their parameters
with lambdas of `lams` compare them at the points `pts`. -/
def madeLam (lams inner : List (String × Sexp)) (pts : List (String × List Sexp)) (e : Sexp) : Sexp :=
  match e with
  | .expr [.atom "lambda", .expr ps, b] =>
    let fs := ps.filterMap fun
      | .expr [.atom x, .expr (.atom "->" :: ss)] => some (x, .expr (.atom "->" :: ss))
      | _ => none
    .expr [.atom "lambda", .expr ps, inlineAtoms (lams ++ inner) 1000 (comparePoints lams pts fs b)]
  | e => inlineAtoms (lams ++ inner) 1000 e

/-- The constraints `true ∨ λ = λ` of the lambdas `λ` that the query of `r` names in its clauses
`true ∨ l = l`, as the reader of the input reads them. The certificate has the lambdas in its templates
(`templateLams`), which may mention one another, or in the bodies of lambdas of the input
(`innerTemplateLams`), and names each by its symbol or by the constant that a step defines the symbol as
(`constDefs`). Where they compare their parameters with lambdas, they do so
at the values without variables at which the certificate compares these lambdas (`comparePoints`): the solver
takes such a value from a model where they differ. -/
def madeLams (certificate : Sexp) (checked : Checked) (r : TermSteps) : List Expr :=
  let named := (queryOf r.tuples (appIds r) r.query).filterMap fun
    | .Or (.BooleanLiteral true :: .Equals (.Variable l) (.Variable l') :: _) =>
      if l == l' then some l else none
    | _ => none
  if named.isEmpty then [] else
  let lams := templateLams certificate
  let inner := innerTemplateLams certificate
  let names := logosNames checked ((lams ++ inner).map (·.1))
  let defs := (constDefs r.fresh).filterMap fun (l, c) =>
    match queryOf r.tuples (appIds r) [l, c] with
    | [.Variable l, .Variable c] => some (l, c)
    | _ => none
  let vars := (Inox.Input.sectionOf certificate "source-symbols").filterMap fun
    | .expr (.atom x :: .atom "variable" :: _) => some x
    | _ => none
  let pts := ((Inox.Input.sectionOf certificate "templates").flatMap comparedAt).eraseDups.filter
    fun (_, xs) => !vars.any fun w => xs.any (Inox.Input.sexpMentions w)
  named.flatMap fun v => match (lams ++ inner).find? fun (l, _) => match names.lookup l with
      | some l => l == v || defs.contains (l, v)
      | none => false
    with
  | none => []
  | some (_, e) =>
    let e := madeLam lams inner pts e
    let c : Sexp := .expr [.atom "or", .atom "true", .expr [.atom "=", e, e]]
    let certificate := match certificate with
      | .expr ss => Sexp.expr (ss.map fun
        | .expr (.atom "input" :: items) => .expr (.atom "input" :: items.filter (fun
            | .expr (.atom "constraint" :: _) => false
            | _ => true) ++ [.expr [.atom "constraint", c, .expr [.atom "encoded", c]]])
        | s => s)
      | s => s
    match readInput certificate with
    | .ok R => R.query
    | .error _ => []

end Inox.Joined
