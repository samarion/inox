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

/-- A function of the sources, or an instance of one: its name and that of its instance in the script, its
type parameters or the type arguments of the instance, its parameters, with their sorts, its result and its body. -/
structure SourceDef where
  name : String
  types : List Sexp
  params : List (String × Sexp)
  ret : Sexp
  body : Sexp

/-- The term `t` with the terms that `θ` has for its atoms, `n` deep. -/
def substAtoms (θ : List (String × Sexp)) : Nat → Sexp → Sexp
  | 0, t => t
  | n + 1, t => match t with
    | .atom a => (θ.lookup a).getD t
    | .expr ts => .expr (ts.map (substAtoms θ n))

/-- The functions of `source-definitions`. -/
def sourceDefs (certificate : Sexp) : List SourceDef :=
  let def_ (types : List Sexp) (f : String) (ps : List Sexp) (T b : Sexp) : List SourceDef :=
    match ps.mapM fun | .expr [.atom x, S] => some (x, S) | _ => none with
    | some ps => [⟨f, types, ps, T, b⟩]
    | none => []
  (sectionOf certificate "source-definitions").flatMap fun
    | .expr [.atom "define-fun", .atom f, .expr ps, T, b] | .expr [.atom "define-fun-rec", .atom f, .expr ps, T, b] =>
      def_ [] f ps T b
    | .expr [.atom "define-fun", .expr [.atom "par", .expr Xs, .expr [.atom f, .expr ps, T, b]]]
    | .expr [.atom "define-fun-rec", .expr [.atom "par", .expr Xs, .expr [.atom f, .expr ps, T, b]]] => def_ Xs f ps T b
    | .expr [.atom "define-funs-rec", .expr heads, .expr bodies] => (heads.zip bodies).flatMap fun
      | (.expr [.atom "par", .expr Xs, .expr [.atom f, .expr ps, T]], b) => def_ Xs f ps T b
      | (.expr [.atom f, .expr ps, T], b) => def_ [] f ps T b
      | _ => []
    | _ => []

/-- A function of the sources at type arguments. -/
abbrev Inst := String × List Sexp

/-- The instance of the function `d` at the type arguments `Ts`. -/
def SourceDef.at (d : SourceDef) (Ts : List Sexp) : Option SourceDef :=
  if d.types.length != Ts.length then none else if Ts.isEmpty then some d else
  let θ := (d.types.zip Ts).filterMap fun
    | (.atom X, T) => some (X, T)
    | _ => none
  let on := substAtoms θ 1000
  some ⟨d.name, Ts, d.params.map fun (x, S) => (x, on S), on d.ret, on d.body⟩

/-- The dispatch functions that apply the function values, with their types. -/
def dispatchTypes (certificate : Sexp) : List (Sexp × String) :=
  (sectionOf certificate "solver-symbols").filterMap fun
    | .expr [.atom d, .atom "application", _, T] => some (T, d)
    | _ => none

/-- The names that the script has for the symbols of the sources that depend on types, from the tables of symbols, where the
two of a definition have one description. -/
structure ScriptNames where
  /-- the instances of functions -/
  insts : List (Inst × String)
  /-- the constructors and the selectors of the datatypes with type parameters, at a type -/
  heads : List ((String × Sexp) × String)
  sorts : List (Sexp × String)
  /-- the dispatch functions that apply the function values of a type -/
  dispatch : List (Sexp × String)

def scriptNames (certificate : Sexp) : ScriptNames :=
  let solver := sectionOf certificate "solver-symbols"
  let sources := (sectionOf certificate "source-symbols").filterMap fun
    | .expr (.atom f :: .atom "function" :: d :: _) => some ([.atom "function", d], f)
    | .expr (.atom c :: .atom "constructor" :: d :: _) => some ([.atom "constructor", d], c)
    | .expr (.atom g :: .atom "selector" :: d :: _ :: i :: _) => some ([.atom "selector", d, i], g)
    | _ => none
  { insts := solver.filterMap fun
      | .expr [.atom g, .atom "function", d] => (sources.lookup [.atom "function", d]).map fun f => ((f, []), g)
      | .expr [.atom g, .atom "function", d, _, .expr Ts] =>
        (sources.lookup [.atom "function", d]).map fun f => ((f, Ts.map Lowering.erase), g)
      | _ => none
    heads := solver.filterMap fun
      | .expr [.atom g, .atom "constructor", d, _, T] =>
        (sources.lookup [.atom "constructor", d]).map fun c => ((c, Lowering.erase T), g)
      | .expr [.atom g, .atom "selector", d, _, i, T] =>
        (sources.lookup [.atom "selector", d, i]).map fun c => ((c, Lowering.erase T), g)
      | _ => none
    sorts := solver.filterMap fun
      | .expr [.atom g, .atom "sort", _, T] => some (Lowering.erase T, g)
      | _ => none
    dispatch := dispatchTypes certificate }

/-- The name in the script of an instance, which is its own where the tables have none. -/
def ScriptNames.inst (N : ScriptNames) (i : Inst) : String :=
  (N.insts.lookup (i.1, i.2.map Lowering.erase)).getD
    (if i.2.isEmpty then i.1 else "inox.instance." ++ i.1 ++ "." ++ hexOf (text (.expr i.2)))

/-- The sort that the script has for a sort of the sources: function values are their codes. -/
def scriptSort (N : ScriptNames) (types : List String) : Nat → Sexp → Option Sexp
  | 0, _ => none
  | n + 1, T => match N.sorts.lookup (Lowering.erase T) with
    | some S => some (.atom S)
    | none => match Lowering.erase T with
      | .atom a => if ["Int", "Bool", "Real", "String"].contains a || types.contains a then some (.atom a) else none
      | .expr (.atom "->" :: _) => some (.atom "Int")
      | .expr [.atom "Array", K, V] =>
        do some (.expr [.atom "Array", ← scriptSort N types n K, ← scriptSort N types n V])
      | .expr (.atom "_" :: is) => some (.expr (.atom "_" :: is))
      | _ => none

/-- The term of the script for a term of the sources, where `θ` has those of the variables of lets, if it has
no lambdas and no binders. The applications of function values of a type that the script applies none of are those
of `Lowering.applyName`. -/
def scriptTerm (N : ScriptNames) : Nat → List (String × Sexp) → Sexp → Option Sexp
  | 0, _, _ => none
  | n + 1, θ, t =>
    let head (f : String) (T : Sexp) : Option String :=
      if f == "@" then some (((N.dispatch.find? (·.1 == T)).map (·.2)).getD (Inox.Lowering.applyName T)) else
      match N.heads.lookup (f, Lowering.erase T) with
      | some g => some g
      | none => match T with
        | .expr Ts => if N.sorts.any (·.1 == Lowering.erase T) then none else some (N.inst (f, Ts))
        | _ => none
    match t with
    | .atom a => some ((θ.lookup a).getD t)
    | .expr [.atom "as", .atom f, T] => (head f T).map .atom
    | .expr (.expr [.atom "as", .atom f, T] :: args) => do
      some (.expr (.atom (← head f T) :: (← args.mapM (scriptTerm N n θ))))
    | .expr [.expr [.atom "as", .expr [.atom "_", .atom "is", .atom c], T], e] => do
      some (.expr [.expr [.atom "_", .atom "is", .atom (← N.heads.lookup (c, Lowering.erase T))], ← scriptTerm N n θ e])
    | .expr [.expr [.atom "_", .atom "is", .atom c], e] => do
      some (.expr [.expr [.atom "_", .atom "is", .atom c], ← scriptTerm N n θ e])
    | .expr [.atom "let", .expr bs, b] => do
      let bs ← bs.mapM fun
        | .expr [.atom x, e] => (scriptTerm N n θ e).map (x, ·)
        | _ => none
      scriptTerm N n (bs ++ θ) b
    | .expr (.atom f :: args) =>
      if ["lambda", "forall", "exists", "choice", "assume", "as", "match", "!"].contains f then none else do
        some (.expr (.atom f :: (← args.mapM (scriptTerm N n θ))))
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

/-- The functions that a term may call, `n` deep, with their type arguments. -/
def calledInsts : Nat → Sexp → List Inst
  | 0, _ => []
  | n + 1, t => match t with
    | .atom a => [(a, [])]
    | .expr (.expr [.atom "as", .atom f, .expr Ts] :: args) => (f, Ts) :: args.flatMap (calledInsts n)
    | .expr ts => ts.flatMap (calledInsts n)

/-- The functions of `ds` that `fs` and their bodies call, other than those of `seen`, `n` at most. -/
def calledDefs (ds : List SourceDef) : Nat → List Inst → List Inst → List SourceDef
  | 0, _, _ => []
  | n + 1, seen, fs =>
    let next := (fs.filter (!seen.contains ·)).findSome? fun (f, Ts) => (ds.find? (·.name == f)).bind (·.at Ts)
    match next with
    | none => []
    | some d => d :: calledDefs ds n ((d.name, d.types) :: seen) (calledInsts 1000 d.body ++ fs)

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
  /-- The rows of the functions that the certificate doesn't have, in the table of the symbols of the solver. -/
  functions : List Sexp := []

/-- Two rows of a table of symbols are of the same symbol. -/
def headIs : Sexp → Sexp → Bool
  | .expr (.atom f :: _), .expr (.atom g :: _) => f == g
  | _, _ => false

/-- The datatypes that the commands declare. -/
def datatypesOf (commands : List Sexp) : List String :=
  commands.flatMap fun
    | .expr [.atom "declare-datatypes", .expr heads, _] => heads.filterMap fun
      | .expr [.atom a, .atom "0"] => some a
      | _ => none
    | _ => []

/-- The template of the function `d`, the `i`th, where the script and the templates declare `known` and the datatypes `types`,
if its definition can be read. -/
def defTemplate (N : ScriptNames) (types : List String) (known : List (String × List Sexp × Sexp)) (d : SourceDef)
    (i : Nat) (row : List Sexp) : Option NewTemplate := do
  let start := "start!def" ++ toString i
  let g := N.inst (d.name, d.types)
  let decl ← match known.find? (·.1 == g) with
    | some (_, Ts, _) => some (Ts, [])
    | none => do
      let Ts ← d.params.mapM fun p => scriptSort N types 100 p.2
      some (Ts, [Sexp.expr [.atom "declare-fun", .atom g, .expr Ts, ← scriptSort N types 100 d.ret]])
  if decl.1.length != d.params.length then none else
  let xs := if d.types.isEmpty then d.params.map (·.1)
    else (List.range d.params.length).map fun k => "v!def" ++ toString i ++ "!" ++ toString k
  let vars := xs.map Sexp.atom
  let call (f : Sexp) : Sexp := if vars.isEmpty then f else .expr (f :: vars)
  let body ← scriptTerm N 1000 ((d.params.map (·.1)).zip vars) d.body
  some {
    decls := decl.2 ++ .expr [.atom "declare-fun", .atom start, .expr [], .atom "Bool"] ::
      ((xs.zip decl.1).filter fun p => !known.any (·.1 == p.1)).map fun p =>
        .expr [.atom "declare-fun", .atom p.1, .expr [], p.2]
    clause := .expr [.atom "=>", .atom start, .expr [.atom "=", call (.atom g), body]]
    params := .atom start :: vars
    content := .expr [.atom "definition",
      call (if d.types.isEmpty then .atom d.name else .expr [.atom "as", .atom d.name, .expr d.types])]
    tag := "function"
    symbols := if d.types.isEmpty then [] else
      (xs.zip d.params).map fun (x, p) => .expr [.atom x, .atom "variable", .atom "\"v\"", .atom "\"\"", p.2]
    functions := if N.insts.any (·.2 == g) then [] else row }

/-- The lambdas of a term of the input, `n` deep, with the names of their parameters. -/
def inputLams : Nat → Sexp → List (List String × Sexp)
  | 0, _ => []
  | n + 1, t => match t with
    | .expr [.atom "lambda", .expr ps, b] =>
      (ps.filterMap fun | .expr [.atom x, _] => some x | _ => none, b) :: inputLams n b
    | .expr ts => ts.flatMap (inputLams n)
    | _ => []

/-- The templates of the functions of the sources that have none and that the script declares, or that the lambdas of the
constraint call, and of those that their bodies call. The script and the templates have the commands `cmds`. A function has
one only if those that it calls can be read. -/
def defTemplates (certificate : Sexp) (cmds : List Sexp) : List NewTemplate :=
  let N := scriptNames certificate
  let ds := sourceDefs certificate
  let types := datatypesOf cmds
  let known := declared cmds
  let have_ := (sectionOf certificate "templates").flatMap fun
    | .expr (_ :: _ :: .expr (.atom "definition" :: .expr (.atom f :: _) :: _) :: _) => [(f, [])]
    | .expr (_ :: _ :: .expr (.atom "definition" :: .expr (.expr [.atom "as", .atom f, .expr Ts] :: _) :: _) :: _) =>
      [(f, Ts)]
    | _ => []
  let script := (declared (sectionOf certificate "script")).map (·.1)
  let lams := (sectionOf certificate "input").flatMap fun
    | .expr (.atom "constraint" :: t :: _) => (inputLams 1000 t).flatMap fun p => calledInsts 1000 p.2
    | _ => []
  let roots := N.insts.filterMap (fun (i, g) => if script.contains g then some i else none) ++
    (script.map fun f => (f, [])) ++ lams
  let rows := (sectionOf certificate "source-symbols").filterMap fun
    | .expr (.atom f :: .atom "function" :: d :: _) => some (f, d)
    | _ => none
  let (_, out) := roots.eraseDups.foldl (init := (have_, ([] : List NewTemplate))) fun (seen, out) i =>
    let new := calledDefs ds 200 seen [i]
    let made := new.zipIdx.mapM fun (d, k) => defTemplate N types known d (out.length + k)
      (((rows.lookup d.name).map fun desc => Sexp.expr <|
        [Sexp.atom (N.inst (d.name, d.types)), Sexp.atom "function", desc] ++
          (if d.types.isEmpty then [] else [Sexp.atom "\"\"", Sexp.expr d.types])).toList)
    match made with
    | some ts => (seen ++ new.map fun d => (d.name, d.types), out ++ ts)
    | none => (seen, out)
  out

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
  let N := scriptNames certificate
  (missingLams certificate).zipIdx.filterMap fun ((l, T, start, ys, t), i) => do
    let (es, op) ← opKids t
    let d ← (N.dispatch.find? (·.1 == T)).map (·.2)
    let Ts ← match T with
      | .expr (.atom "->" :: Ts) => Ts.dropLast.mapM (scriptSort N types 100)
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
        .expr [.atom "=", .expr (.atom d :: .atom l :: xs), ← scriptTerm N 1000 [] body]]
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

/-- `certificate` with templates, whose parameters the table of the solver's symbols has (`template-symbols`), for the functions of its script that have none (`defTemplates`), where their definitions can
be read, and for its lambdas of operations that have none (`missingLams`), if there are some. -/
def withDefs (certificate : Sexp) : Option Sexp :=
  match sectionOf certificate "templates" with
  | .expr (.atom "script" :: cmds) :: ts =>
    let all := sectionOf certificate "script" ++ cmds
    let new := defTemplates certificate all ++ lamTemplates certificate all
    if new.isEmpty then none else
    some (mapSections (fun
      | .expr (.atom "script" :: _) :: _ => addTemplates new cmds ts
      | items => if items.any fun | .expr [_, .atom "application", _, _] => true | _ => false then
          items ++ ((new.flatMap (·.functions)).filter fun r => !items.any (headIs r)) ++ [.expr (.atom "template-symbols" :: new.flatMap (·.symbols))] else items) certificate)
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

/-- `certificate` with the declarations in its script of the variables of the input that only its templates declare, as those that
nothing but a lambda captures: Logos names a constant by the place of its declaration, which the functions that lift the lambdas
come before for a template's. -/
def withVarDecls (certificate : Sexp) : Sexp :=
  let script := sectionOf certificate "script"
  match sectionOf certificate "templates" with
  | .expr (.atom "script" :: cmds) :: _ =>
    let vars := (sectionOf certificate "lowering").flatMap fun
      | .expr (.atom "names" :: ps) => ps.filterMap fun
        | .expr [.atom _, .atom b] => some b
        | _ => none
      | _ => []
    let new := cmds.filter fun
      | c@(.expr [.atom "declare-fun", .atom x, .expr [], _]) | c@(.expr [.atom "declare-const", .atom x, _]) =>
        vars.contains x && !script.contains c
      | _ => false
    if new.isEmpty then certificate else
    let data := cmds.filter fun
      | c@(.expr (.atom "declare-datatypes" :: _)) => !script.contains c
      | _ => false
    mapSections (fun
      | items@(.expr (.atom "script" :: _) :: _) => items
      | items => if items.any fun | .expr [.atom "assert", _] => true | _ => false then items ++ data ++ new else items) certificate
  | _ => certificate

theorem readInput_withVarDecls (certificate : Sexp) (sk gd ps : Bool) :
    readInput (withVarDecls certificate) sk gd ps = readInput certificate sk gd ps := by
  unfold readInput
  have : readInputKinds (withVarDecls certificate) = readInputKinds certificate := by
    unfold withVarDecls
    dsimp only
    split
    · split
      · rfl
      · exact readInputKinds_mapSections _ certificate
    · rfl
  rw [this]

/-- The certificates to read for `certificate`, which have its input: with templates for the functions that have none
(`withDefs`), if there are such functions, and without. The script declares the variables of the input (`withVarDecls`), and the types of tuples whose components the script gives the same sorts
share a datatype in them (`shareTuples`). -/
def certificatesOf (certificate : Sexp) : List Sexp :=
  let c := withVarDecls (shareTuples certificate)
  (withDefs c).toList ++ [c]

theorem readInput_certificatesOf {certificate c : Sexp} (h : c ∈ certificatesOf certificate) (sk gd ps : Bool) :
    readInput c sk gd ps = readInput certificate sk gd ps := by
  have hc : readInput (withVarDecls (shareTuples certificate)) sk gd ps = readInput certificate sk gd ps :=
    (readInput_withVarDecls _ _ _ _).trans (readInput_shareTuples _ _ _ _)
  rcases List.mem_append.mp h with h | h
  · exact (readInput_withDefs (Option.mem_toList.mp h) _ _ _).trans hc
  · cases List.mem_singleton.mp h
    exact hc

end Inox.Certify
