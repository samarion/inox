/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.Share
import all Inox.Certify.Share
import all Logos.Sexp

@[expose] public section

/-!
# Functions of the script that the certificate doesn't define

The solver compares two lambdas by the terms that they capture, and these may call functions that the solver has
no reason to unfold, as nothing applies the lambdas. The certificate has the definitions of the functions that it unfolds
only, as templates, so the other ones are symbols of the script that mean nothing, and the terms that call
them can't be those of the input.

`withDefs` adds the templates of these functions, which are read of their definitions in the sources
(`source-definitions`): the applications of function values are those of the dispatch functions of their types.
It has no template for a function whose body has lambdas or quantifiers, as these are symbols that
the sources of the certificate don't name. It also adds those of the lambdas that Inox makes of operations of the bodies of
lambdas, such as `fun v => h v c` in `fun x => h (x c) c + 1`, where the certificate has none as the solver never needs their
values: it finds the operation in the lambda of the input. As with `shareTuples`, the certificate is only a witness: the input is the same
(`readInput_withDefs`), and the templates are checked as those of the certificate are.
-/

namespace Inox.Certify

open Inox Logos Inox.Joined
open Inox.Input (sectionOf)

/-- A function of the sources: its parameters, with their sorts, its result and its body. -/
structure SourceDef where
  name : String
  params : List (String × Sexp)
  ret : Sexp
  body : Sexp

/-- The functions of `source-definitions` without type parameters. -/
def sourceDefs (certificate : Sexp) : List SourceDef :=
  (sectionOf certificate "source-definitions").flatMap fun
    | .expr [.atom "define-fun", .atom f, .expr ps, T, b] | .expr [.atom "define-fun-rec", .atom f, .expr ps, T, b] =>
      match ps.mapM fun | .expr [.atom x, S] => some (x, S) | _ => none with
      | some ps => [⟨f, ps, T, b⟩]
      | none => []
    | _ => []

/-- The dispatch functions that apply the function values, with their types. -/
def dispatchTypes (certificate : Sexp) : List (Sexp × String) :=
  (sectionOf certificate "solver-symbols").filterMap fun
    | .expr [.atom d, .atom "application", _, T] => some (T, d)
    | _ => none

/-- The sort that the script has for a sort of the sources: function values are their codes. -/
def scriptSort (types : List String) : Nat → Sexp → Option Sexp
  | 0, _ => none
  | n + 1, T => match T with
    | .atom a => if ["Int", "Bool", "Real", "String"].contains a || types.contains a then some T else none
    | .expr (.atom "->" :: _) => some (.atom "Int")
    | .expr [.atom "Array", K, V] => do some (.expr [.atom "Array", ← scriptSort types n K, ← scriptSort types n V])
    | .expr (.atom "_" :: _) => some T
    | _ => none

/-- The term of the script for a term of the sources, where `θ` has those of the variables of lets, if it has
no lambdas and no binders. The applications of function values of a type that the script applies none of are those
of `Lowering.applyName`. -/
def scriptTerm (dispatch : List (Sexp × String)) : Nat → List (String × Sexp) → Sexp → Option Sexp
  | 0, _, _ => none
  | n + 1, θ, t => match t with
    | .atom a => some ((θ.lookup a).getD t)
    | .expr (.expr [.atom "as", .atom "@", T] :: args) => do
      let d := ((dispatch.find? (·.1 == T)).map (·.2)).getD (Inox.Lowering.applyName T)
      some (.expr (.atom d :: (← args.mapM (scriptTerm dispatch n θ))))
    | .expr [.atom "let", .expr bs, b] => do
      let bs ← bs.mapM fun
        | .expr [.atom x, e] => (scriptTerm dispatch n θ e).map (x, ·)
        | _ => none
      scriptTerm dispatch n (bs ++ θ) b
    | .expr (.atom f :: args) =>
      if ["lambda", "forall", "exists", "choice", "assume", "as", "match", "!"].contains f then none else do
        some (.expr (.atom f :: (← args.mapM (scriptTerm dispatch n θ))))
    | _ => none

/-- The atoms of a term, `n` deep. -/
def atomsOf : Nat → Sexp → List String
  | 0, _ => []
  | n + 1, t => match t with
    | .atom a => [a]
    | .expr ts => ts.flatMap (atomsOf n)

/-- The names that the commands declare functions or constants as, with the sorts of their arguments. -/
def declared (commands : List Sexp) : List (String × List Sexp × Sexp) :=
  commands.filterMap fun
    | .expr [.atom "declare-fun", .atom f, .expr Ts, U] => some (f, Ts, U)
    | _ => none

/-- The functions of `ds` that `fs` and their bodies call, other than those of `seen`. -/
def calledDefs (ds : List SourceDef) : Nat → List String → List String → List SourceDef
  | 0, _, _ => []
  | n + 1, seen, fs => match (fs.filterMap fun f => ds.find? (·.name == f)).find? fun d => !seen.contains d.name with
    | none => []
    | some d => d :: calledDefs ds n (d.name :: seen) (fs ++ atomsOf 1000 d.body)

/-- The functions of the sources that the script declares, or that their bodies call, without templates. -/
def missingDefs (certificate : Sexp) : List SourceDef :=
  let have_ := (sectionOf certificate "templates").filterMap fun
    | .expr (_ :: _ :: .expr (.atom "definition" :: .expr (.atom f :: _) :: _) :: _) => some f
    | _ => none
  let ds := sourceDefs certificate
  calledDefs ds ds.length have_ ((declared (sectionOf certificate "script")).map (·.1))

/-- A template to add to a certificate: the declarations and the clause of the script, what the template has after its
number, and what it is the body of. -/
structure NewTemplate where
  decls : List Sexp
  clause : Sexp
  params : List Sexp
  content : Sexp
  tag : String
  /-- The rows of the parameters that the certificate doesn't have, in the tables of symbols. -/
  symbols : List Sexp := []

/-- The datatypes that the commands declare. -/
def datatypesOf (commands : List Sexp) : List String :=
  commands.flatMap fun
    | .expr [.atom "declare-datatypes", .expr heads, _] => heads.filterMap fun
      | .expr [.atom a, .atom "0"] => some a
      | _ => none
    | _ => []

/-- The templates of the functions `ds`, where the script and the templates have the commands `cmds`, or none if a definition
can't be read. -/
def defTemplates (certificate : Sexp) (ds : List SourceDef) (cmds : List Sexp) : Option (List NewTemplate) := do
  let types := datatypesOf cmds
  let known := declared cmds
  let dispatch := dispatchTypes certificate
  ds.zipIdx.mapM fun (d, i) => do
    let start := "start!def" ++ toString i
    let decl ← match known.find? (·.1 == d.name) with
      | some (_, Ts, _) => some (Ts, [])
      | none => do
        let Ts ← d.params.mapM fun p => scriptSort types 100 p.2
        some (Ts, [Sexp.expr [.atom "declare-fun", .atom d.name, .expr Ts, ← scriptSort types 100 d.ret]])
    if decl.1.length != d.params.length then none else
    let call := if d.params.isEmpty then Sexp.atom d.name else .expr (.atom d.name :: d.params.map fun p => .atom p.1)
    let body ← scriptTerm dispatch 1000 [] d.body
    some {
      decls := decl.2 ++ .expr [.atom "declare-fun", .atom start, .expr [], .atom "Bool"] ::
        ((d.params.zip decl.1).filter fun p => !known.any (·.1 == p.1.1)).map fun p =>
          .expr [.atom "declare-fun", .atom p.1.1, .expr [], p.2]
      clause := .expr [.atom "=>", .atom start, .expr [.atom "=", call, body]]
      params := .atom start :: d.params.map fun p => .atom p.1
      content := .expr [.atom "definition", call]
      tag := "function" }

/-- The operands of an operation that Inox makes a lambda of its own, the function first for an application, and the operation
on others (`Inox.Joined.opArgs`). -/
def opKids : Sexp → Option (List Sexp × (List Sexp → Sexp))
  | .expr (.expr [.atom "as", .atom "@", T] :: es) => some (es, fun es => .expr (.expr [.atom "as", .atom "@", T] :: es))
  | .expr [.atom f, a, b] => if ["div", "mod", "rem"].contains f then some ([a, b], fun es => .expr (.atom f :: es)) else none
  | _ => none

/-- The applications in the body `e` of a lambda of the script of the lambdas that `lams` has, with their types and
the operations that they stand for in the body `b` of the lambda of the input of the parameters `ys`: Inox makes the operands
that mention these the arguments of such a lambda. -/
def opsOf (lams : String → Bool) (ys : List String) : Nat → Sexp → Sexp → List (String × Sexp × Sexp)
  | 0, _, _ => []
  | n + 1, e, b =>
    let under (es bs : List Sexp) : List (String × Sexp × Sexp) :=
      if es.length != bs.length then [] else (es.zip bs).flatMap fun (e, b) => opsOf lams ys n e b
    match e with
    | .expr (.expr [.atom "as", .atom "@", T] :: .atom l :: args) =>
      if lams l then
        let own := ((opKids b).map (·.1)).getD [] |>.filter fun k => (atomsOf 1000 k).any ys.contains
        if own.length != args.length || args.isEmpty then [] else (l, T, b) :: under args own
      else match b with
        | .expr (_ :: bs) => under (.atom l :: args) bs
        | _ => []
    | .expr es => match b with
      | .expr bs => under es bs
      | _ => []
    | _ => []

/-- The lambdas of a term of the input, `n` deep, with the names of their parameters. -/
def inputLams : Nat → Sexp → List (List String × Sexp)
  | 0, _ => []
  | n + 1, t => match t with
    | .expr [.atom "lambda", .expr ps, b] =>
      (ps.filterMap fun | .expr [.atom x, _] => some x | _ => none, b) :: inputLams n b
    | .expr ts => ts.flatMap (inputLams n)
    | _ => []

/-- The lambdas that the script names without a template of their applications, which are of operations of the lambdas of
the input that have templates (`opsOf`): each with its type, the variable that starts the lambda and the operation, and the
variables of the lambda around it. -/
def missingLams (certificate : Sexp) : List (String × Sexp × String × List String × Sexp) :=
  let have_ := (sectionOf certificate "templates").filterMap fun
    | .expr (_ :: _ :: .expr [.atom "function", .expr (.expr [.atom "as", .atom "@", _] :: .atom l :: _), e] :: _) => some (l, e)
    | _ => none
  let starts := (sectionOf certificate "rules").filterMap fun
    | .expr (.atom "SameLambda" :: .expr (.atom "args" :: .expr [.atom "start", .atom s] ::
        .expr [.atom "lambda", .atom l] :: _) :: _) => some (l, s)
    | _ => none
  let lams := fun l => (starts.lookup l).isSome && (have_.lookup l).isNone
  if starts.all fun p => (have_.lookup p.1).isSome then [] else
  let inputs := (sectionOf certificate "input").flatMap fun
    | .expr (.atom "constraint" :: t :: _) => inputLams 1000 t
    | _ => []
  let all := have_.flatMap fun (_, e) => inputs.flatMap fun (ys, b) =>
    (opsOf lams ys 1000 e b).filterMap fun (l, T, t) => (starts.lookup l).map fun s => (l, T, s, ys, t)
  all.foldl (fun acc q => if acc.any (·.1 == q.1) then acc else acc ++ [q]) []

/-- The templates of the lambdas of `missingLams` whose operations can be read. -/
def lamTemplates (certificate : Sexp) (cmds : List Sexp) : List NewTemplate :=
  let types := datatypesOf cmds
  let dispatch := dispatchTypes certificate
  (missingLams certificate).zipIdx.filterMap fun ((l, T, start, ys, t), i) => do
    let (es, op) ← opKids t
    let d ← (dispatch.find? (·.1 == T)).map (·.2)
    let Ts ← match T with
      | .expr (.atom "->" :: Ts) => Ts.dropLast.mapM (scriptSort types 100)
      | _ => none
    let (own, es) := es.foldl (init := (0, [])) fun (k, acc) e =>
      if (atomsOf 1000 e).any ys.contains then (k + 1, acc ++ [Sexp.atom ("v!op" ++ toString i ++ "!" ++ toString k)])
      else (k, acc ++ [e])
    if own != Ts.length then none else
    let xs := (List.range own).map fun k => Sexp.atom ("v!op" ++ toString i ++ "!" ++ toString k)
    let body := op es
    some {
      decls := (xs.zip Ts).map fun (x, S) => .expr [.atom "declare-fun", x, .expr [], S]
      clause := .expr [.atom "=>", .atom start,
        .expr [.atom "=", .expr (.atom d :: .atom l :: xs), ← scriptTerm dispatch 1000 [] body]]
      params := .atom start :: xs
      content := .expr [.atom "function", .expr (.expr [.atom "as", .atom "@", T] :: .atom l :: xs), body]
      tag := "lambda"
      symbols := (xs.zip (match T with | .expr (.atom "->" :: Ts) => Ts | _ => [])).map fun (x, S) =>
        .expr [x, .atom "variable", .atom "\"v\"", .atom "\"\"", S] }

/-- The templates `ts` of the certificate, whose script is `cmds`, with the ones `new`. -/
def addTemplates (new : List NewTemplate) (cmds ts : List Sexp) : List Sexp :=
  let asserts := (cmds.filter fun | .expr (.atom "assert" :: _) => true | _ => false).length
  .expr (.atom "script" :: (cmds ++ new.flatMap (·.decls) ++ new.map fun t => .expr [.atom "assert", t.clause])) :: ts ++
    new.zipIdx.map fun (t, i) => .expr [.atom (toString (ts.length + i)), .expr (.atom "params" :: t.params), t.content,
      .atom (toString (asserts + i)), .expr [.atom "tags", .expr [.atom t.tag, .atom "body"]]]

/-- `certificate` with templates, whose parameters the table of the solver's symbols has (`template-symbols`), for the functions of its script that have none (`missingDefs`), where their definitions can
be read, and for its lambdas of operations that have none (`missingLams`), if there are some. -/
def withDefs (certificate : Sexp) : Option Sexp :=
  match sectionOf certificate "templates" with
  | .expr (.atom "script" :: cmds) :: ts =>
    let all := sectionOf certificate "script" ++ cmds
    let new := ((defTemplates certificate (missingDefs certificate) all).getD []) ++ lamTemplates certificate all
    if new.isEmpty then none else
    some (mapSections (fun
      | .expr (.atom "script" :: _) :: _ => addTemplates new cmds ts
      | items => if items.any fun | .expr [_, .atom "application", _, _] => true | _ => false then
          items ++ [.expr (.atom "template-symbols" :: new.flatMap (·.symbols))] else items) certificate)
  | _ => none

/-- The input that a certificate reads is that of `withDefs` of it. -/
theorem readInputKinds_withDefs {certificate c : Sexp} (h : withDefs certificate = some c) :
    readInputKinds c = readInputKinds certificate := by
  unfold withDefs at h
  dsimp only at h
  split at h
  · split at h
    · cases h
    · cases h
      exact readInputKinds_mapSections _ certificate
  · cases h

theorem readInput_withDefs {certificate c : Sexp} (h : withDefs certificate = some c) (sk gd ps : Bool) :
    readInput c sk gd ps = readInput certificate sk gd ps := by
  unfold readInput
  rw [readInputKinds_withDefs h]

/-- The certificates to read for `certificate`, which have its input: with templates for the functions that have none
(`withDefs`), if there are such functions, and without. The types of tuples whose components the script gives the same sorts
share a datatype in them (`shareTuples`). -/
def certificatesOf (certificate : Sexp) : List Sexp :=
  (withDefs (shareTuples certificate)).toList ++ [shareTuples certificate]

theorem readInput_certificatesOf {certificate c : Sexp} (h : c ∈ certificatesOf certificate) (sk gd ps : Bool) :
    readInput c sk gd ps = readInput certificate sk gd ps := by
  rcases List.mem_append.mp h with h | h
  · exact (readInput_withDefs (Option.mem_toList.mp h) _ _ _).trans (readInput_shareTuples _ _ _ _)
  · cases List.mem_singleton.mp h
    exact readInput_shareTuples _ _ _ _

end Inox.Certify
