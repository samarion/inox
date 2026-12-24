/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.SideTyping
public import Inox.Joined.Inhabited
public import Inox.Joined.WitVals
public import Inox.Joined.Link
public import Inox.Joined.WitLink
import all Inox.FEval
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
# Checking the extensions of an input by arguments where function values differ

`diffsCheckP R ds` checks of each definition of `ds` that it is that of two expressions of the
input, variables or lambdas, of one type of function values (`sideFnTy`) of parameters of `inTy` and
results of `extIn`, that are variables that the input says differ (`neqIn`) or whose parameters are
of types that have values, and that its variables are fresh: then the solutions of `R` extend to
solutions of `R.addVarsL ds` (`diffsOkP_of_check`), whose values of the arguments are where the two
function values differ if they do (`diffsHold_at`), so that `R` has no solution where the extension
has none (`no_solution_withWits`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes Inox.Lowered

/-- The definition `d` extends `R` by arguments where two expressions of the input differ: `f` and
`g` have function values of parameters `Ts`, of `inTy`, and results `U`, of `extIn` (`sideTy`), which
have values at every argument where functions are total (`sideTotal`, or since the classes go by
results); the variables `ws` are distinct, one for each parameter, and fresh. The function values exist
under the condition of `DiffDef.guard`. -/
def diffTyCheck [ByResults] (R : InputRead) (d : DiffDef) : Bool :=
  let c := d.guard R.ctors
  sideTy R c d.f (.FunctionType d.Ts d.U) && sideTy R c d.g (.FunctionType d.Ts d.U) &&
  (!R.total || ByResults.on || sideTotal R c d.f d.Ts d.U && sideTotal R c d.g d.Ts d.U) &&
  d.Ts.all (inTy R.program) &&
  extIn R.program d.U &&
  tyEq 100 (erase (.FunctionType d.Ts d.U)) (.FunctionType d.Ts d.U) &&
  decide d.ws.Nodup && d.ws.length == d.Ts.length &&
  d.ws.all fun w => !(R.vars.map Prod.fst).contains w && (R.funTys.lookup w).isNone &&
    R.query.all (fun q => !occurs_free w q) &&
    R.vars.all fun p => !occurs_free_type w (R.tyOf p.1 p.2)

/-- The input says that the function values of `d` differ. -/
def diffNeq (R : InputRead) (d : DiffDef) : Bool :=
  neqIn R d.f d.g

/-- `inhabited` at some depth up to 100, from the smallest: the check of a datatype takes time
exponential in the depth where it has a constructor with several fields of the datatype. -/
def hasValue (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  (List.range 100).any fun n => inhabited false cs ss n T

theorem hasValue_typed {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) (T : Ty)
    (h : hasValue (pCs P) (pSs P) T = true) : ∃ v, Inhab O P T v :=
  let ⟨n, _, hn⟩ := List.any_eq_true.mp h
  inhabited_typed hO hTW.toAnswered hTW.admitsConsts (pt := false) (by simp) n T hn

/-- The condition under which the function values of `d` exist has a value, and the types of the
parameters have values unless it always holds. -/
def diffGuardCheck [ByResults] (R : InputRead) (d : DiffDef) : Bool :=
  sideTy R noCond (d.guard R.ctors) .BooleanType &&
    ((match d.guard R.ctors with | .And [] => true | _ => false) || d.Ts.all (hasValue R.ctors R.sorts))

/-- Values of types of `hasValue`. -/
theorem hasValues_typed {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {Ts : List Ty}
    (h : Ts.all (hasValue (pCs P) (pSs P)) = true) :
    ∃ ys, O.have_types P (.Env [] []) ys Ts = true ∧ TCVL O P (erase_all Ts) ys := by
  obtain ⟨ys, hys, hd, -⟩ := inhab_list (r := false) hTW.toAnswered
    (fun T h => let ⟨n, _, hn⟩ := List.any_eq_true.mp h
      inhabitedR_typed hO hTW.toAnswered hTW.admitsConsts (pt := false) (by simp) n [] false T hn) Ts h
  exact ⟨ys, hTW.detC _ _ (hd []), hys⟩

/-- The condition of `diffGuardCheck` has a value in every solution, and the parameters have values
of their types where it doesn't hold. -/
theorem diffGuard_of_check [ByResults] {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) {R : InputRead}
    [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    (hR : ByResults.on → ResultsOk O R.program) {d : DiffDef}
    (h : diffGuardCheck R d = true) {vs : List Value} (hsol : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) :
    ∃ k b, feval noGraph O R.program k (.Env [] bs) (d.guard R.ctors) = .Ok (.BoolV b) ∧
      (b = false → ∃ ys, O.have_types R.program (.Env [] []) ys d.Ts = true) := by
  simp only [diffGuardCheck, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨hg, h⟩ := h
  obtain ⟨v, m, hm, hv⟩ := side_value hO hRsp hTW hsol hbs noCond_holds hR hg
  replace hv := hv.1
  cases hv
  rename_i hv
  cases v <;> simp [baseV] at hv
  rename_i b
  refine ⟨m, b, hm, fun hb => ?_⟩
  subst hb
  rcases h with h | h
  · split at h
    · next he =>
      rw [he, fevalA, feval_andA] at hm
      cases hm
    · cases h
  · obtain ⟨ys, hys, -⟩ := hasValues_typed hO hTW h
    exact ⟨ys, hys⟩

/-- The definition `d` is of `diffTyCheck`, of function values that the input says differ, or of those of a type of `extTy` whose parameters are of types that have values. -/
def diffStepCheckP [ByResults] (R : InputRead) (d : DiffDef) : Bool :=
  diffGuardCheck R d && diffTyCheck R d && (diffNeq R d ||
    extTy R.program (.FunctionType d.Ts d.U) && d.Ts.all (hasValue R.ctors R.sorts))

/-- What `diffTyCheck` gives of a definition in every solution of `R` where its condition holds: as `DiffStepP`, where the
values of `f` and `g` aren't extensionally equal if the input says that they differ. -/
theorem diffTy_of_check [ByResults] {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) (hEC : O.ExtCoherent) {R : InputRead}
    [KeepsAdmitted O R.program]
    (hTW : O.TypingWF R.program) (hR : ByResults.on → ResultsOk O R.program)
    (hE : IsExt R.program) {d : DiffDef}
    (h : diffTyCheck R d = true) :
    (∀ T ∈ d.Ts, inTy R.program T = true) ∧ extIn R.program d.U = true ∧ d.ws.Nodup ∧ d.ws.length = d.Ts.length ∧
    FreshFor R d.ws ∧
    ∀ vs, InputSolution O R vs → ∀ bs, bind_all (R.vars.map Prod.fst) vs = .Ok bs →
      (∃ k, feval noGraph O R.program k (.Env [] bs) (d.guard R.ctors) = .Ok (.BoolV true)) → ∃ n fv gv,
      feval noGraph O R.program n (.Env [] bs) d.f = .Ok fv ∧
      feval noGraph O R.program n (.Env [] bs) d.g = .Ok gv ∧
      CVal O R.program (.FunctionType d.Ts d.U) fv ∧ CVal O R.program (.FunctionType d.Ts d.U) gv ∧
      (diffNeq R d = true → O.ext_equal R.program fv gv = false) ∧
      (R.total = true → ∀ ys, O.have_types R.program (.Env [] []) ys d.Ts = true →
        (∃ a, Has O R.program fv ys a) ∧ ∃ c, Has O R.program gv ys c) := by
  simp only [diffTyCheck, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    Option.isNone_iff_eq_none, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hsf, hsg⟩, htot⟩, hTs⟩, hU⟩, herase⟩, hnd⟩, hlen⟩, hfr⟩ := h
  refine ⟨hTs, hU, hnd, hlen, fun w hw => ?_, fun vs hsol bs hbs hc => ?_⟩
  · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hfr w hw
    exact ⟨by simpa using h1, h2, h3, h4⟩
  obtain ⟨fv, mf, hf, hfT⟩ := side_value hO hRsp hTW hsol hbs hc hR hsf
  obtain ⟨gv, mg, hg, hgT⟩ := side_value hO hRsp hTW hsol hbs hc hR hsg
  replace hf := Inox.Bridge.val_le hO (le_max_left mf mg) hf
  replace hg := Inox.Bridge.val_le hO (le_max_right mf mg) hg
  -- the values with any fuel are those
  have huniq : ∀ {e : Expr} {k m : Int} {x y : Value}, feval noGraph O R.program k (.Env [] bs) e = .Ok x →
      feval noGraph O R.program m (.Env [] bs) e = .Ok y → x = y := by
    intro e k m x y hx hy
    have h1 := Inox.Bridge.val_le hO (le_max_left k m) hx
    rw [Inox.Bridge.val_le hO (le_max_right k m) hy] at h1
    cases h1; rfl
  refine ⟨max mf mg, fv, gv, hf, hg, hfT, hgT,
    fun hne => ?_, fun ht ys hys => ?_⟩
  · -- they differ, as the input says
    simp only [diffNeq, neqIn, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true] at hne
    obtain ⟨q, hqm, p, hp, hpe⟩ := hne
    obtain ⟨-, bs', hbs', hq⟩ := hsol
    rw [hbs] at hbs'
    cases hbs'
    obtain ⟨n, hn⟩ := hq q hqm
    obtain ⟨x, y, hx, hy, hxy⟩ := neqT_ok q hn p hp
    rcases hpe with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [exprBeq_eq _ _ h1] at hx
      rw [exprBeq_eq _ _ h2] at hy
      obtain rfl := huniq hf hx
      obtain rfl := huniq hg hy
      exact hxy
    · rw [exprBeq_eq _ _ h1] at hx
      rw [exprBeq_eq _ _ h2] at hy
      obtain rfl := huniq hg hx
      obtain rfl := huniq hf hy
      cases he : O.ext_equal R.program fv gv
      · rfl
      · rw [ext_symm hO hTW hEC hE (.fn (argsIn_of hO hTW (fun on => (hR on).told) hTs)
          (extIn_of hO hTW (fun on => (hR on).told) hU)) hfT hgT he] at hxy; cases hxy
  · have hyt := vals_of_inTy hO hTW (fun on => (hR on).told) hTs hys
    by_cases on : ByResults.on
    · have hP : TotalFns R.program := by simp [InputRead.program, ht, TotalFns]
      exact ⟨val_total on hP hfT hyt, val_total on hP hgT hyt⟩
    simp only [ht, on, Bool.not_true, Bool.or_false, Bool.false_or, Bool.and_eq_true] at htot
    have hyb := (Inox.Lowered.have_types_iff hO hTW).2 (have_types_inTy hO hTW hTs [] bs hys)
    exact ⟨side_total hO hTW ht hsol hbs hc (sideTy_vars hsf) htot.1 hf hyt.1 hyb,
      side_total hO hTW ht hsol hbs hc (sideTy_vars hsg) htot.2 hg hyt.1 hyb⟩

/-! ## The definitions of the witnesses, and the theorem through them

The extension of the input is that by the arguments alone (`addVarsL`), whose values are, if the
two variables differ, where their applications do (`DiffAt`): one of them has no value and the other
has one, or both have values that differ, which is the only case where functions are total. -/

/-- `diffStepCheckP` of each definition, in the input extended by the arguments of those before
it. -/
def diffsCheckP [ByResults] (R : InputRead) : List DiffDef → Bool
  | [] => true
  | d :: ds => diffStepCheckP R d && diffsCheckP (R.addVars d.ws d.Ts) ds

/-- The expressions and the variables of the definition `d`, as `Link.dw` has them. -/
def DiffDef.dw (d : DiffDef) : Expr × Expr × List Id × Ty :=
  (d.f, d.g, d.ws, .FunctionType d.Ts d.U)

/-- The expression of the input that the link `L` lowers to the variable `y` of the query: a variable or a
lambda. -/
def Link.sideOf (L : Link) (y : Id) : Option Expr :=
  match L.pre y with
  | some x => some (.Variable x)
  | none => ((L.lm ++ L.lc).lookup y <|> L.lc.lookup y).map fun (ps, b, _) => .Lambda ps b

/-- The expression of the input that the link `L` lowers to an expression of the query, `n` deep: with
the functions, constructors and fields of the input for those of the query, applications of function
values for the calls of the functions that apply them or their codes, and the lambdas that functions without
parameters lift (`Link.lf`) for the calls of these. The variables `ws` are arguments
of witnesses, which name themselves. What has no name in the input stays. -/
def Link.sideE (L : Link) (ws : List Id) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e =>
    let r := L.sideE ws n
    let θ := fun f => (L.θs.lookup f).getD []
    let call := fun g es => match L.φ.find? (·.2 == g), es with
      | some (f, _), _ => .FunctionInvocation (L.fn f) (θ f) (es.map r)
      | none, f :: es => .Application (r f) (es.map r)
      | none, [] => ((L.lf.lookup g).map fun (ps, b, _) => .Lambda ps b).getD e
    match e with
    | .Variable y => if ws.contains y then e else (L.sideOf y).getD e
    | .FunctionInvocation g [] (.FunctionInvocation c [] [] :: es) =>
      match L.υ.find? (·.2 == c) with
      | some (f, _) => .UninterpretedCall (L.fn f) (θ f) (es.map r)
      | none => call g (.FunctionInvocation c [] [] :: es)
    | .FunctionInvocation g [] es => call g es
    | .ADTSelector a f => .ADTSelector (r a) (((L.σ.find? (·.2 == f)).map (·.1.2)).getD f)
    | .ADT c [] es => match L.κ.find? (·.2 == c) with
      | some ((c', i), _) => .ADT c' (((L.insts.lookup i).map (·.2)).getD []) (es.map r)
      | none => e
    | e => mapParts r e

/-- The subexpressions of `e` that no variable is bound around, `n` deep. -/
def openSubs : Nat → Expr → List Expr
  | 0, _ => []
  | n + 1, e => e :: match e with
    | .PropAnd es => es.flatMap (openSubs n)
    | .PropNot a | .IsConstructor a _ | .ADTSelector a _ | .TupleSelect a _ => openSubs n a
    | .ExtEquals a b | .ExtElementOfSet a b | .ExtSubsetOf a b => openSubs n a ++ openSubs n b
    | .Let _ a _ => openSubs n a
    | .FunctionInvocation _ _ es | .ADT _ _ es | .UninterpretedCall _ _ es => es.flatMap (openSubs n)
    | .Application f es => openSubs n f ++ es.flatMap (openSubs n)
    | e => match collKids e with
      | some (_, es) => es.flatMap (openSubs n)
      | none => []

/-- The type of the function values of the expression `e` of the input, erased, if it is one of these. -/
def sideFnTy (R : InputRead) (e : Expr) : Option (List Ty × Ty) :=
  match (tcE R.ctors R.sorts (instL (lamGt R e)) [] (sideCtx R e) e).map erase with
  | some (.FunctionType Ts U) => some (Ts, U)
  | _ => none

/-- The expressions of function values that the constraints of the input are about. -/
def sideCands (R : InputRead) : List Expr :=
  (R.query.flatMap (openSubs 1000)).filter fun e => (sideFnTy R e).isSome

/-- An expression of the input that is lowered to the expression `a` of the query, one of the function
values that `t` applies: that of `Link.sideE` or one of `cs`, if it has function values. The variables
`ws` are not among those of the link, so that expressions of these are not checked here. -/
def sideFrom [ByResults] (R : InputRead) (r : Inox.TermSteps) (L : Link) (ws : List Id) (cs : List Expr) (t : Sig)
    (a : Expr) : Option Expr :=
  let e := L.sideE ws 100 a
  let es := if (sideFnTy R e).isSome then [e] else []
  ((L.sideApp t a).bind fun h =>
    (es ++ cs).find? fun e => sideLowE R r L h (sideKind t.app h (t.params.length - 1)) e a) <|> es.head?

/-- What a witness of the query compares: the function that applies the function values, the expressions
of the query of these, and the variables of the arguments. -/
abbrev WitQ := Sig × Expr × Expr × List Id

/-- The definition of the arguments of a witness `w` that the function values of two expressions of the
query differ, at the link `L` of the input `R`: where these are those of expressions of the input
(`sideFrom`), of a type of function values. The variables `ws` are arguments of witnesses before it, and
`cs` are expressions of the input. -/
def witDiff [ByResults] (R : InputRead) (r : Inox.TermSteps) (L : Link) (ws : List Id) (cs : List Expr)
    (w : WitQ) : Option DiffDef :=
  match sideFrom R r L ws cs w.1 w.2.1, sideFrom R r L ws cs w.1 w.2.2.1 with
  | some f, some g => (sideFnTy R f).map fun (Ts, U) => ⟨f, g, w.2.2.2, Ts, U⟩
  | _, _ => none

/-- The applications of the function values of the definition `d` to its arguments: function values that
later witnesses may compare. -/
def DiffDef.apps (d : DiffDef) : List Expr :=
  let as := d.ws.map Expr.Variable
  [.Application d.f as, .Application d.g as]

/-- The definitions of the witnesses `ps` that are steps, each in the input extended by those before
it, and those that are none of them yet, whose function values may be arguments of later ones: in one
pass. The variables `ws` are the arguments of those before them, and `cs` expressions of the input. -/
def diffPass [ByResults] (r : Inox.TermSteps) (L : Link) :
    InputRead → List Id → List Expr → List WitQ → List DiffDef × List WitQ
  | _, _, _, [] => ([], [])
  | R, ws, cs, w :: ps => match witDiff R r L ws cs w with
    | some d => if diffStepCheckP R d then
        let q := diffPass r L (R.addVars d.ws d.Ts) (d.ws ++ ws) (d.apps ++ cs) ps
        (d :: q.1, q.2)
      else
        let q := diffPass r L R ws cs ps
        (q.1, w :: q.2)
    | none =>
      let q := diffPass r L R ws cs ps
      (q.1, w :: q.2)

/-- The definitions of `n` passes over the witnesses `ps`, until one takes none. -/
def diffPasses [ByResults] (r : Inox.TermSteps) (L : Link) :
    Nat → InputRead → List Id → List Expr → List WitQ → List DiffDef
  | 0, _, _, _, _ => []
  | n + 1, R, ws, cs, ps =>
    let q := diffPass r L R ws cs ps
    if q.1.isEmpty then [] else
      q.1 ++ diffPasses r L n (R.addVarsL q.1) (q.1.flatMap (·.ws) ++ ws)
        (q.1.flatMap DiffDef.apps ++ cs) q.2

/-- `L` where the arguments of the definitions `ds` are the variables of the query of the same
names, and are where the function values of the definitions differ if they do. Those that are
function values are applied through the graph of their type. -/
def Link.addWits (L : Link) (ds : List DiffDef) : Link :=
  { L with
    ρ := L.ρ ++ ds.flatMap fun d => d.ws.map fun w => (w, w)
    ψ := L.ψ ++ ds.flatMap fun d => (d.ws.zip d.Ts).filterMap fun (w, T) =>
      if isFunArrow T then (fnTyGraph L.fg T).map (w, ·) else none
    dw := ds.map DiffDef.dw }

/-- The types of the arguments of the function values of the type `T`, and of those that these take
or return, to the depth `n`. -/
def argTysOf : Nat → Ty → List Ty
  | 0, _ => []
  | n + 1, T => match T with
    | .FunctionType As B => As ++ (As ++ [B]).flatMap (argTysOf n)
    | .TupleType Ts | .ADTType _ Ts => Ts.flatMap (argTysOf n)
    | .SetType A | .BagType A => argTysOf n A
    | .MapType A B => argTysOf n A ++ argTysOf n B
    | _ => []

/-- The definition of the variable `y` as any value of the type `T`: as an argument where a function
value differs from itself. -/
def anyDef (y : Id) (T : Ty) : DiffDef :=
  let f := Expr.Lambda [.Param (y ++ "'") T] (.BooleanLiteral true)
  ⟨f, f, [y], [T], .BooleanType⟩

/-- The definition of a variable of the query, matched with none of the input `R`, that the expression
`q` of the query only says to be typed, `(assume (typing y) true)`: the solver compares the bodies of
two lambdas at such values of the types of their parameters. It is a value of the first type of `Ts`
for which the assumption holds (`typedAsm`). -/
def anyDefOf [ByResults] (Γs : List (Id × Ty)) (Ts : List Ty) (R : InputRead) (L : Link)
    (q : Expr) : Option DiffDef :=
  match q with
  | .Assume a (.BooleanLiteral true) =>
    ((fvE a).filter fun y => (L.pre y).isNone && (Γs.lookup y).isSome).findSome? fun y =>
      (Ts.map (anyDef y)).find? fun d => diffStepCheckP R d &&
        typedAsm (R.addVarsL [d]) (L.addWits [d]) Γs a
  | _ => none

/-- `anyDefOf` of the expressions of the query, each in the input extended by those before it. -/
def anyDefs [ByResults] (Γs : List (Id × Ty)) (Ts : List Ty) :
    InputRead → Link → List Expr → List DiffDef
  | _, _, [] => []
  | R, L, q :: qs => match anyDefOf Γs Ts R L q with
    | some d => d :: anyDefs Γs Ts (R.addVars d.ws d.Ts) (L.addWits [d]) qs
    | none => anyDefs Γs Ts R L qs

/-- The variables of the query of `r` that the link `L` of `R` names nothing of the input by, and that
the script applies codes of function values to whose failures it says (`Link.nf`), at parameters that
are function values, with the types of these: the solver names such an argument also where it neither
compares function values there nor types it, as those of the bodies of two lambdas. -/
def codeArgWits (R : InputRead) (r : Inox.TermSteps) (L : Link) (Γ : List (Id × Ty)) :
    List (Id × Ty) :=
  if L.nf.isEmpty then [] else
  let ys := Γ.filter fun (y, _) => !(R.vars.map Prod.fst).contains y && (L.pre y).isNone &&
    (L.sideOf y).isNone
  if ys.isEmpty then [] else r.fresh.flatMap fun
    | .define _ rhs =>
      let t := __eo_to_smt rhs
      match smtHead t with
      | .UConst s _ => match (L.nf.find? fun p => nm p.1 == s).bind fun p => L.appTy R p.2 with
        | some (.FunctionType Ts _) => ((smtArgs t).tail.zip Ts).filterMap fun
          | (.UConst s' _, T) => if isFnTy (erase T) then
              (ys.find? fun y => nm y.1 == s').map fun y => (y.1, erase T) else none
          | _ => none
        | _ => []
      | _ => []
    | _ => []

/-- The definitions `anyDef` of the variables `ps`, with their types, that are steps, each in the
input extended by those before it. -/
def anyPass [ByResults] : InputRead → List (Id × Ty) → List DiffDef
  | _, [] => []
  | R, p :: ps =>
    let d := anyDef p.1 p.2
    if diffStepCheckP R d then d :: anyPass (R.addVars d.ws d.Ts) ps else anyPass R ps

theorem anyPass_ok [ByResults] : ∀ (ps : List (Id × Ty)) (R : InputRead),
    diffsCheckP R (anyPass R ps) = true
  | [], _ => rfl
  | p :: ps, R => by
    unfold anyPass
    dsimp only
    split
    · next h => simp only [diffsCheckP, h, anyPass_ok ps, Bool.and_self]
    · exact anyPass_ok ps R

/-- The definition of a function value that one of the witnesses `ps` compares with one of an expression
of the input (`sideFrom`), where it is itself none and no argument of a witness, and is a variable of
`Γs`: the solver compares the arguments of witnesses with any others at which it compares the bodies of
lambdas. It is any value of the type of the other. -/
def freeSide [ByResults] (R : InputRead) (r : Inox.TermSteps) (L : Link) (Γs : List (Id × Ty))
    (cs : List Expr) (ds : List DiffDef) (ps : List WitQ) : Option DiffDef :=
  let free (y : Id) : Bool := (Γs.lookup y).isSome && (L.sideOf y).isNone &&
    !ds.any (·.ws.contains y) && !ps.any (·.2.2.2.contains y)
  let R' := R.addVarsL ds
  let any (t : Sig) (a b : Expr) : Option DiffDef := match a with
    | .Variable y => if !free y then none else
      (((sideFrom R' r L (ds.flatMap (·.ws)) (ds.flatMap DiffDef.apps ++ cs) t b).bind
        (sideFnTy R')).map fun p => anyDef y (.FunctionType p.1 p.2)).filter (diffStepCheckP R' ·)
    | _ => none
  ps.findSome? fun w => (any w.1 w.2.1 w.2.2.1).or (any w.1 w.2.2.1 w.2.1)

/-- The definitions `ds`, with those of the witnesses `ps` that are steps after them (`diffPasses`),
and, `n` times, of the other function values that these compare (`freeSide`). -/
def allPasses [ByResults] (R : InputRead) (r : Inox.TermSteps) (L : Link) (Γs : List (Id × Ty))
    (cs : List Expr) (ps : List WitQ) : Nat → List DiffDef → List DiffDef
  | 0, ds => ds
  | n + 1, ds =>
    let left := ps.filter fun p => !ds.any (·.ws == p.2.2.2)
    let ds := ds ++ diffPasses r L left.length (R.addVarsL ds) (ds.flatMap (·.ws))
      (ds.flatMap DiffDef.apps ++ cs) left
    match freeSide R r L Γs cs ds (ps.filter fun p => !ds.any (·.ws == p.2.2.2)) with
    | some d => allPasses R r L Γs cs ps n (ds ++ [d])
    | none => ds

/-- The variables that the certificate gives a sort of the sources (its `source-symbols`), with their
types, as Logos reads their names (`logosNames`). A variable whose type isn't read is left out. -/
def solverVarTys (certificate : Logos.Sexp) (checked : Checked) (R : InputRead) : List (Id × Ty) :=
  let vars := (Inox.Input.sectionOf certificate "source-symbols").filterMap fun
    | .expr [.atom x, .atom "variable", _, _, ty] => (R.sortTy ty).map (x, ·)
    | _ => none
  let names := logosNames checked (vars.map (·.1)).eraseDups
  vars.filterMap fun (x, T) => (names.lookup x).map (·, T)

/-- The variables that the query of `r` assumes `true` of the typings of, or of those of their parts, or that
it only compares with themselves, and that the link `L` matches with none of the input, with their types,
which `tys` gives: values that the solver only names. -/
def freeArgs (r : Inox.TermSteps) (L : Link) (tys : List (Id × Ty)) : List (Id × Ty) :=
  let asms := (queryOf r.tuples (appIds r) r.query).filterMap fun
    | .Assume a (.BooleanLiteral true) => some a
    | .Equals (.Variable w) (.Variable w') => if w == w' then some (.Variable w) else none
    | _ => none
  if asms.isEmpty then [] else
  tys.filter fun (w, _) => (L.pre w).isNone && asms.any (occurs_free w ·)

/-- The definitions of the arguments of the witnesses of `r` whose definitions are steps, at the
link `L`: of each witness whose function values are those of expressions of the input (`sideFrom`),
arguments of other witnesses or applications at these, of a type of function values, after those of the
values that the query only types (`anyDefs`, `freeArgs`), which a witness may be about, with those of the
values that the witnesses compare them with (`allPasses`), and before those of any values of the types of
their parameters (`codeArgWits`), and of the arguments of witnesses that no definition of these gives. The
types of the variables of the query are `tys`. -/
def witDiffs [ByResults] (R : InputRead) (r : Inox.TermSteps) (L : Link) (tys : List (Id × Ty)) :
    List DiffDef :=
  if !R.extEq then [] else
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let ps : List WitQ := ((witFsC r (dataOf r) (sigsR r) Γ).map fun w =>
      (w.2.1, Expr.Variable w.2.2.1.1, Expr.Variable w.2.2.2.1.1, w.2.2.2.2.map Prod.fst)) ++
    (witTsOf r (dataOf r) (sigsR r) Γ).map fun w => (w.app, w.a, w.b, w.ws.map Prod.fst)
  let Ts := (R.final ++ R.query).flatMap fun q => (lamsIn 1000 q).flatMap fun (qs, _) =>
    (param_types qs).flatMap fun T => T :: argTysOf 100 T
  let Ts := Ts ++ L.tys.map (·.2.2) ++ tys.map (·.2)
  let vs := anyDefs Γ ((Ts.map erase).foldl (init := []) fun acc T =>
    if acc.any (tyEq 100 T) then acc else acc ++ [T]) R L
    (queryOf r.tuples (appIds r) r.query)
  let fs := freeArgs r L tys
  let vs := vs ++ anyPass (R.addVarsL vs) (fs.filter fun f => !ps.any (·.2.2.2.contains f.1))
  let ds := if ps.isEmpty then vs else allPasses R r L Γ (sideCands R) ps (2 * ps.length + 1) vs
  ds ++ anyPass (R.addVarsL ds) (codeArgWits R r L Γ ++ fs)

theorem diffPass_ok [ByResults] (r : Inox.TermSteps) (L : Link) : ∀ (ps : List WitQ) (R : InputRead)
    (ws : List Id) (cs : List Expr), diffsCheckP R (diffPass r L R ws cs ps).1 = true
  | [], _, _, _ => rfl
  | w :: ps, R, ws, cs => by
    unfold diffPass
    split
    · split
      · next h => simp only [diffsCheckP, h, diffPass_ok r L ps, Bool.and_self]
      · exact diffPass_ok r L ps R ws cs
    · exact diffPass_ok r L ps R ws cs

theorem diffsCheckP_append [ByResults] : ∀ (ds es : List DiffDef) (R : InputRead),
    diffsCheckP R ds = true → diffsCheckP (R.addVarsL ds) es = true → diffsCheckP R (ds ++ es) = true
  | [], _, _, _, h => h
  | d :: ds, es, R, h, h' => by
    simp only [diffsCheckP, Bool.and_eq_true, List.cons_append] at h ⊢
    exact ⟨h.1, diffsCheckP_append ds es _ h.2 h'⟩

theorem diffPasses_ok [ByResults] (r : Inox.TermSteps) (L : Link) : ∀ (n : Nat) (R : InputRead)
    (ws : List Id) (cs : List Expr) (ps : List WitQ), diffsCheckP R (diffPasses r L n R ws cs ps) = true
  | 0, _, _, _, _ => rfl
  | n + 1, R, ws, cs, ps => by
    unfold diffPasses
    dsimp only
    split
    · rfl
    · exact diffsCheckP_append _ _ _ (diffPass_ok r L ps R ws cs) (diffPasses_ok r L n _ _ _ _)

theorem anyDefOf_ok [ByResults] {Γs : List (Id × Ty)} {Ts : List Ty} {R : InputRead} {L : Link}
    {q : Expr} {d : DiffDef} (h : anyDefOf Γs Ts R L q = some d) : diffStepCheckP R d = true := by
  unfold anyDefOf at h
  split at h
  · obtain ⟨y, -, hy⟩ := List.exists_of_findSome?_eq_some h
    have h' := List.find?_some hy
    rw [Bool.and_eq_true] at h'
    exact h'.1
  · cases h

theorem anyDefs_ok [ByResults] (Γs : List (Id × Ty)) (Ts : List Ty) :
    ∀ (qs : List Expr) (R : InputRead) (L : Link), diffsCheckP R (anyDefs Γs Ts R L qs) = true
  | [], _, _ => rfl
  | q :: qs, R, L => by
    unfold anyDefs
    split
    · next d hd =>
      rw [diffsCheckP, anyDefOf_ok hd, Bool.true_and]
      exact anyDefs_ok Γs Ts qs _ _
    · exact anyDefs_ok Γs Ts qs _ _

theorem freeSide_ok [ByResults] {R : InputRead} {r : Inox.TermSteps} {L : Link} {Γs : List (Id × Ty)}
    {cs : List Expr} {ds : List DiffDef} {ps : List WitQ} {d : DiffDef}
    (h : freeSide R r L Γs cs ds ps = some d) : diffStepCheckP (R.addVarsL ds) d = true := by
  obtain ⟨w, -, hw⟩ := List.exists_of_findSome?_eq_some h
  rcases Option.or_eq_some_iff.mp hw with hw | ⟨-, hw⟩ <;>
  · dsimp only at hw
    split at hw
    · split at hw
      · cases hw
      · exact (Option.filter_eq_some_iff.mp hw).2
    · cases hw

theorem allPasses_ok [ByResults] (R : InputRead) (r : Inox.TermSteps) (L : Link) (Γs : List (Id × Ty))
    (cs : List Expr) (ps : List WitQ) : ∀ (n : Nat) (ds : List DiffDef), diffsCheckP R ds = true →
      diffsCheckP R (allPasses R r L Γs cs ps n ds) = true
  | 0, _, h => h
  | n + 1, ds, h => by
    unfold allPasses
    dsimp only
    have h' := diffsCheckP_append _ _ _ h (diffPasses_ok r L (ps.filter fun p =>
      !ds.any (·.ws == p.2.2.2)).length (R.addVarsL ds) (ds.flatMap (·.ws))
      (ds.flatMap DiffDef.apps ++ cs) (ps.filter fun p => !ds.any (·.ws == p.2.2.2)))
    split
    · next d hd =>
      exact allPasses_ok R r L Γs cs ps n _ (diffsCheckP_append _ _ _ h' (by
        rw [diffsCheckP, freeSide_ok hd, Bool.true_and]
        rfl))
    · exact h'

theorem witDiffs_ok [ByResults] (R : InputRead) (r : Inox.TermSteps) (L : Link) (tys : List (Id × Ty)) :
    diffsCheckP R (witDiffs R r L tys) = true ∧ (witDiffs R r L tys = [] ∨ R.extEq = true) := by
  unfold witDiffs
  split
  · exact ⟨rfl, .inl rfl⟩
  · next h =>
    have hv := fun Ts ws => diffsCheckP_append _ _ _ (anyDefs_ok (varsOf r.tuples (fnVars r.tuples r.fns)
      (sigsR r) r.query) Ts (queryOf r.tuples (appIds r) r.query) R L) (anyPass_ok ws _)
    refine ⟨diffsCheckP_append _ _ _ ?_ (anyPass_ok _ _), .inr (by simpa using h)⟩
    split
    · exact hv _ _
    · exact allPasses_ok _ _ _ _ _ _ _ _ (hv _ _)

theorem diffsOkP_of_check [ByResults] {O : Oracle} (hO : O.Sound) (hRsp : O.Respects)
    (hEC : O.ExtCoherent) :
    ∀ (ds : List DiffDef) {R : InputRead} [KeepsAdmitted O R.program], O.TypingWF R.program →
      IsExt R.program → (ByResults.on → ResultsOk O R.program) → diffsCheckP R ds = true →
      DiffsOkP O R ds
  | [], _, _, _, _, _, _ => trivial
  | d :: ds, R, _, hTW, hE, hR, h => by
    simp only [diffsCheckP, Bool.and_eq_true] at h
    have h1 := h.1
    simp only [diffStepCheckP, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h1
    obtain ⟨hTs, hU, -, hlen, hfr, hfg⟩ := diffTy_of_check hO hRsp hEC hTW hR hE h1.1.2
    have : KeepsAdmitted O (R.addVars d.ws d.Ts).program := ‹KeepsAdmitted O R.program›
    refine ⟨⟨hTs, hU, hlen, hfr, fun vs hs bs hbs => ?_⟩,
      diffsOkP_of_check hO hRsp hEC ds (R := R.addVars d.ws d.Ts) hTW hE hR h.2⟩
    · obtain ⟨hg1, hin⟩ := h1
      obtain ⟨k, b, hk, hb⟩ := diffGuard_of_check hO hRsp hTW hR hg1.1 hs hbs
      refine ⟨k, b, hk, hb, fun hb1 => ?_⟩
      subst hb1
      obtain ⟨n, fv, gv, h1, h2, h3, h4, h5, h6⟩ := hfg vs hs bs hbs ⟨k, hk⟩
      refine ⟨n, fv, gv, h1, h2, h3, h4, hin.imp h5 fun ⟨hto, hi⟩ => ?_, h6⟩
      refine ⟨hto, ?_⟩
      obtain ⟨ys, hys, -⟩ := hasValues_typed hO hTW (List.all_eq_true.mpr hi)
      exact ⟨ys, vals_of_inTy hO hTW (fun on => (hR on).told) hTs hys⟩

theorem addVars_ids {R : InputRead} {ws : List Id} {Ts : List Ty} (h : ws.length = Ts.length) :
    (R.addVars ws Ts).vars.map Prod.fst = R.vars.map Prod.fst ++ ws := by
  simp only [InputRead.addVars, List.map_append]
  rw [List.map_fst_zip (by omega)]

theorem forall₂_zipBinds {ws : List Id} {ys : List Value} (hnd : ws.Nodup)
    (hl : ws.length = ys.length) :
    List.Forall₂ (fun w y => w ∈ ws ∧ lookup_var (zipBinds ws ys) w = .Ok y) ws ys := by
  rw [List.forall₂_iff_zip]
  exact ⟨hl, fun {w y} h => ⟨(List.of_mem_zip h).1, lookup_zipBinds hnd hl w y h⟩⟩

/-- The values of the variables of the extended input are where the function variables of each
definition differ (`DiffAt`). -/
theorem diffsHold_at [ByResults] {O : Oracle} : ∀ (ds : List DiffDef) {R : InputRead} {vs xs : List Value}
    {bs : List Binding}, diffsCheckP R ds = true → bind_all (R.vars.map Prod.fst) vs = .Ok bs →
    DiffsHold O R ds bs xs → ∃ cs, bind_all ((R.addVarsL ds).vars.map Prod.fst) (vs ++ xs) =
      .Ok (bs ++ cs) ∧ ∀ p ∈ ds.map DiffDef.dw, DiffAt O R.program R.total (bs ++ cs) p
  | [], _, _, _, _, _, hbs, h => by
    obtain rfl : _ = [] := h
    exact ⟨[], by simpa [InputRead.addVarsL] using hbs, fun p hp => by simp at hp⟩
  | d :: ds, R, vs, xs, bs, hc, hbs, h => by
    simp only [diffsCheckP, Bool.and_eq_true] at hc
    obtain ⟨ys, zs, rfl, hyl, ⟨k, b, hk, hd⟩, hh⟩ := h
    have hc1 := hc.1
    simp only [diffStepCheckP, Bool.and_eq_true] at hc1
    have hgc := hc1.1.1
    simp only [diffGuardCheck, Bool.and_eq_true] at hgc
    replace hc1 := hc1.1.2
    simp only [diffTyCheck, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, beq_iff_eq] at hc1
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hsf, hsg⟩, -⟩, -⟩, -⟩, her⟩, hnd⟩, hlen⟩, hfr⟩ := hc1
    replace her := Inox.Lowered.tyEq_eq _ _ _ her
    have hb1 : bind_all ((R.addVars d.ws d.Ts).vars.map Prod.fst) (vs ++ ys) =
        .Ok (bs ++ zipBinds d.ws ys) := by
      rw [addVars_ids hlen]
      exact bind_all_append hbs (bind_all_zip hyl.symm)
    obtain ⟨cs, hcs, hds⟩ := diffsHold_at ds hc.2 hb1 hh
    refine ⟨zipBinds d.ws ys ++ cs, by simpa [InputRead.addVarsL, List.append_assoc] using hcs,
      fun p hp => ?_⟩
    simp only [List.map_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · have hext : ∀ {n c e T v}, sideTy R c e T = true →
          feval noGraph O R.program n (.Env [] bs) e = .Ok v →
          feval noGraph O R.program n (.Env [] (bs ++ (zipBinds d.ws ys ++ cs))) e = .Ok v := by
        intro n c e T v hs hv
        rw [← (Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).1 e (Nat.lt_succ_self _) n [] _ _
          (side_agree hbs (sideTy_vars hs) _)]
        exact hv
      refine ⟨k, b, hext hgc.1 hk, fun hb => ?_⟩
      obtain ⟨n, fv, gv, hf, hg, hd⟩ := hd hb
      refine ⟨n, fv, gv, ys, hext hsf hf, hext hsg hg, ?_, ?_⟩
      rotate_left
      · simp only [DiffDef.dw]; rw [her]; exact hd.imp_left fun h => ⟨_, _, rfl, h⟩
      refine (forall₂_zipBinds hnd hyl.symm).imp fun w y ⟨hw, hl⟩ => ?_
      have hw' : w ∉ R.vars.map Prod.fst := by
        have := (hfr w hw).1.1.1
        simpa using this
      have hk := keys_bind_all hbs w hw'
      rw [lookup_append_of_ne hk]
      exact lookup_append_of_ok hl
    · rw [← List.append_assoc]
      exact hds p hp

theorem addVarsL_interps (is : List Interpretation) : ∀ (ds : List DiffDef) (R : InputRead),
    ({ R with interps := is }).addVarsL ds = { R.addVarsL ds with interps := is }
  | [], _ => rfl
  | d :: ds, R => addVarsL_interps is ds (R.addVars d.ws d.Ts)

theorem addVarsL_program : ∀ (ds : List DiffDef) (R : InputRead),
    (R.addVarsL ds).program = R.program
  | [], _ => rfl
  | d :: ds, R => addVarsL_program ds (R.addVars d.ws d.Ts)

theorem addVarsL_ctors : ∀ (ds : List DiffDef) (R : InputRead),
    (R.addVarsL ds).ctors = R.ctors ∧ (R.addVarsL ds).sorts = R.sorts
  | [], _ => ⟨rfl, rfl⟩
  | d :: ds, R => addVarsL_ctors ds (R.addVars d.ws d.Ts)

theorem addVarsL_total : ∀ (ds : List DiffDef) (R : InputRead), (R.addVarsL ds).total = R.total
  | [], _ => rfl
  | d :: ds, R => addVarsL_total ds (R.addVars d.ws d.Ts)

theorem addVarsL_fields : ∀ (ds : List DiffDef) (R : InputRead),
    (R.addVarsL ds).unintTys = R.unintTys ∧ (R.addVarsL ds).interps = R.interps ∧
      (R.addVarsL ds).funTys = R.funTys
  | [], _ => ⟨rfl, rfl, rfl⟩
  | d :: ds, R => addVarsL_fields ds (R.addVars d.ws d.Ts)

theorem addVarsL_take {n : Nat} : ∀ (ds : List DiffDef) (R : InputRead), n ≤ R.vars.length →
    (R.addVarsL ds).vars.take n = R.vars.take n
  | [], _, _ => rfl
  | d :: ds, R, h => (addVarsL_take ds (R.addVars d.ws d.Ts) (by
      simp only [InputRead.addVars, List.length_append]; omega)).trans (by
      simp only [InputRead.addVars]; exact List.take_append_of_le_length h)

theorem interpsTyped_addVarsL {O : Oracle} : ∀ (ds : List DiffDef) {R : InputRead},
    InputRead.InterpsTyped O R → InputRead.InterpsTyped O (R.addVarsL ds)
  | [], _, h => h
  | d :: ds, R, h => interpsTyped_addVarsL ds (R := R.addVars d.ws d.Ts) h

theorem diffStepCheckP_interps [ByResults] (R : InputRead) (is : List Interpretation) (d : DiffDef) :
    diffStepCheckP { R with interps := is } d = diffStepCheckP R d := by
  have hU : extIn ({ R with interps := is } : InputRead).program d.U = extIn R.program d.U :=
    extIn_interps d.U
  simp only [diffStepCheckP, diffGuardCheck, diffTyCheck, hU]
  rfl

theorem diffsCheckP_interps [ByResults] (is : List Interpretation) : ∀ (ds : List DiffDef) (R : InputRead),
    diffsCheckP { R with interps := is } ds = diffsCheckP R ds
  | [], _ => rfl
  | d :: ds, R => by
    have h := diffsCheckP_interps is ds (R.addVars d.ws d.Ts)
    simp only [diffsCheckP, diffStepCheckP_interps]
    rw [← h]
    rfl

/-- An input has no solution, whatever the interpretations of its uninterpreted functions, where
its extension by the arguments of definitions of `diffsCheckP` has none whose values are where the
function values of the definitions differ if they do, in a program that compares functions by their
values. The variables of the input have the parts of the sets and maps that the link says, whatever
other variables are bound, and its function values are of `CallsTyped`. -/
theorem no_solution_withWits [ByResults] {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) (hEC : O.ExtCoherent)
    {R : InputRead} {L : Link} {ds : List DiffDef} (hok : diffsCheckP R ds = true)
    (hE : ds = [] ∨ R.extEq = true) (hn : L.outer ≤ R.vars.length)
    (hR : ByResults.on → ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      O.TypingWF { R with interps := is }.program → KeepsAdmitted O { R with interps := is }.program →
        ResultsOk O { R with interps := is }.program)
    (h : ∀ (is : List Interpretation), InputRead.InterpsTyped O { R.addVarsL ds with interps := is } →
      O.TypingWF { R.addVarsL ds with interps := is }.program →
      KeepsAdmitted O { R.addVarsL ds with interps := is }.program →
      ∀ vs, WitFIn O { R.addVarsL ds with interps := is } (L.addWits ds) vs →
        ¬ InputSolution O { R.addVarsL ds with interps := is } vs) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      O.TypingWF { R with interps := is }.program →
      KeepsAdmitted O { R with interps := is }.program →
      ∀ vs, (∀ bs, bind_all (R.vars.map Prod.fst) vs = .Ok bs → ∀ cs, ∀ d ∈ L.parts,
          PartAt O { R with interps := is } (bs ++ cs) d) →
        InputRead.CallsTyped O { R with interps := is } L.outer
          (InputRead.bindsOf { R with interps := is } vs) →
        ¬ InputSolution O { R with interps := is } vs := by
  intro is hit hTW hKA vs hparts hcalls
  have h' := h is (by rw [← addVarsL_interps]; exact interpsTyped_addVarsL ds hit)
    (by rw [← addVarsL_interps, addVarsL_program]; exact hTW)
    (by rw [← addVarsL_interps, addVarsL_program]; exact hKA)
  rcases hE with rfl | hx
  · refine h' vs fun bs hbs => ⟨fun p hp => by simp [Link.addWits] at hp, fun d hd => ?_, ?_⟩
    · have := hparts bs hbs [] d hd
      rwa [List.append_nil] at this
    · rw [show InputRead.bindsOf { R with interps := is } vs = bs from bindsOf_eq hbs] at hcalls
      exact hcalls
  rw [← addVarsL_interps] at h'
  have hc : diffsCheckP { R with interps := is } ds = true := by rw [diffsCheckP_interps]; exact hok
  have hx' : IsExt ({ R with interps := is } : InputRead).program := by
    simp [IsExt, InputRead.program, hx]
  intro hsol
  obtain ⟨-, bs, hbs, -⟩ := id hsol
  have hR' := fun on => hR on is hit hTW hKA
  obtain ⟨xs, hsx, hh⟩ := inputSolution_addVarsL hO hEC ds hTW hx' (fun on => (hR' on).told)
    (diffsOkP_of_check hO hRsp hEC ds hTW hx' hR' hc) hsol hbs
  refine h' _ (fun bs' hbs' => ?_) hsx
  obtain ⟨cs, hcs, hd⟩ := diffsHold_at ds hc hbs hh
  rw [hcs] at hbs'
  cases hbs'
  refine ⟨fun p hp => ?_, fun d hd' => ?_, ?_⟩
  rotate_left 2
  · rw [show InputRead.bindsOf { R with interps := is } vs = bs from bindsOf_eq hbs] at hcalls
    obtain ⟨h1, h2, h3⟩ := addVarsL_fields ds { R with interps := is }
    exact callsTyped_vars (addVarsL_program ds _) (addVarsL_total ds _) h1 h2 h3
      (addVarsL_take ds { R with interps := is } hn) hbs hcalls
  · rw [addVarsL_program, addVarsL_total]
    exact hd p hp
  · exact partAt_vars (addVarsL_program ds _) (addVarsL_ctors ds _).1 (addVarsL_ctors ds _).2
      (hparts bs hbs cs d hd')

end Inox.Joined
