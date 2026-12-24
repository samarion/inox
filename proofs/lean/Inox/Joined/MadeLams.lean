/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.DiffCheck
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

/-- The constraints `true ∨ λ = λ` of the lambdas `λ` that the query of `r` names in its clauses
`true ∨ l = l`, as the reader of the input reads them. The certificate has the lambdas in its templates
(`templateLams`), which may mention one another. -/
def madeLams (certificate : Sexp) (checked : Checked) (r : TermSteps) : List Expr :=
  let named := (queryOf r.tuples (appIds r) r.query).filterMap fun
    | .Or (.BooleanLiteral true :: .Equals (.Variable l) (.Variable l') :: _) =>
      if l == l' then some l else none
    | _ => none
  if named.isEmpty then [] else
  let lams := templateLams certificate
  let names := logosNames checked (lams.map (·.1))
  named.flatMap fun v => match lams.find? fun (l, _) => names.lookup l == some v with
  | none => []
  | some (_, e) =>
    let e := inlineAtoms lams 1000 e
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
