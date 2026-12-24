/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.SideTyping
public import Inox.Joined.Inhabited
public import Inox.Joined.WitVals
public import Inox.Joined.Link
public import Inox.Joined.WitLink
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics
import all Inox.FEval

@[expose] public section


/-!
# Checking the extensions of an input by arguments where function values differ

`diffsCheckP R ds` checks of each definition of `ds` that it is that of two expressions of the input
of one type of function values (`sideTy`), of parameters of `inTy` and results of `extIn`, functions
included, that the input says differ (`neqIn`) or that are of a type of `extTy` whose parameters have
values, and that its variables are fresh. The function values may exist only where the constructor
tests of `DiffDef.guard` hold (`diffGuardCheck`). Then the solutions of `R` extend to solutions of
`R.addVarsL ds` (`diffsOkP_of_check`), whose values of the arguments are where the two function values
differ if they do (`diffsHold_at`), so that `R` has no solution where the extension has none
(`no_solution_withWits`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes Inox.Lowered

/-- The definition `d` extends `R` by arguments where two expressions of the input differ: `f` and
`g` have function values of parameters `Ts`, of `inTy`, and results `U`, of `extIn` (`sideTy`), which
have values at every argument where functions are total (`sideTotal`); the variables `ws` are distinct, one for
each parameter, and fresh. The function values exist under the condition of `DiffDef.guard`. -/
def diffTyCheck (R : InputRead) (d : DiffDef) : Bool :=
  let c := d.guard R.ctors
  sideTy R c d.f (.FunctionType d.Ts d.U) && sideTy R c d.g (.FunctionType d.Ts d.U) &&
  (!R.total || sideTotal R c d.f d.Ts d.U && sideTotal R c d.g d.Ts d.U) &&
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
  (List.range 100).any fun n => inhabited cs ss n T

theorem hasValue_typed {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) (T : Ty)
    (h : hasValue (pCs P) (pSs P) T = true) : ∃ v, Inhab O P T v :=
  let ⟨n, _, hn⟩ := List.any_eq_true.mp h
  inhabited_typed hO hTW hTW.admitsConsts n T hn

/-- The condition under which the function values of `d` exist has a value, and the types of the
parameters have values unless it always holds. -/
def diffGuardCheck (R : InputRead) (d : DiffDef) : Bool :=
  sideTy R noCond (d.guard R.ctors) .BooleanType &&
    ((match d.guard R.ctors with | .And [] => true | _ => false) || d.Ts.all (hasValue R.ctors R.sorts))

/-- Values of types of `hasValue`. -/
theorem hasValues_typed {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {Ts : List Ty}
    (h : Ts.all (hasValue (pCs P) (pSs P)) = true) :
    ∃ ys, O.have_types P (.Env [] []) ys Ts = true ∧ TCVL O P (erase_all Ts) ys := by
  obtain ⟨ys, hys, hd, -⟩ := inhab_list (r := false) hTW.toAnswered
    (fun T h => (hasValue_typed hO hTW T h).imp fun _ h => ⟨h, by simp⟩) Ts h
  exact ⟨ys, hTW.detC _ _ (hd []), hys⟩

theorem noCond_holds {O : Oracle} {P : Program} {bs : List Binding} :
    ∃ k, feval noGraph O P k (.Env [] bs) noCond = .Ok (.BoolV true) :=
  ⟨0, by rw [noCond, fevalA, feval_andA]⟩

/-- The condition of `diffGuardCheck` has a value in every solution, and the parameters have values
of their types where it doesn't hold. -/
theorem diffGuard_of_check {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) {R : InputRead}
    [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) {d : DiffDef}
    (h : diffGuardCheck R d = true) {vs : List Value} (hsol : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) :
    ∃ k b, feval noGraph O R.program k (.Env [] bs) (d.guard R.ctors) = .Ok (.BoolV b) ∧
      (b = false → ∃ ys, O.have_types R.program (.Env [] []) ys d.Ts = true) := by
  simp only [diffGuardCheck, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨hg, h⟩ := h
  obtain ⟨v, m, hm, hv⟩ := side_value hO hRsp hTW hsol hbs noCond_holds hg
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
def diffStepCheckP (R : InputRead) (d : DiffDef) : Bool :=
  diffGuardCheck R d && diffTyCheck R d && (diffNeq R d ||
    extTy R.program (.FunctionType d.Ts d.U) && d.Ts.all (hasValue R.ctors R.sorts))

/-- What `diffTyCheck` gives of a definition in every solution of `R` where its condition holds: as `DiffStepP`, where the
values of `f` and `g` aren't extensionally equal if the input says that they differ. -/
theorem diffTy_of_check {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) (hEC : O.ExtCoherent) {R : InputRead}
    [KeepsAdmitted O R.program]
    (hTW : O.TypingWF R.program) (hE : IsExt R.program) {d : DiffDef}
    (h : diffTyCheck R d = true) :
    (∀ T ∈ d.Ts, inTy R.program T = true) ∧ extIn R.program d.U = true ∧ d.ws.Nodup ∧ d.ws.length = d.Ts.length ∧
    FreshFor R d.ws ∧
    ∀ vs, InputSolution O R vs → ∀ bs, bind_all (R.vars.map Prod.fst) vs = .Ok bs →
      (∃ k, feval noGraph O R.program k (.Env [] bs) (d.guard R.ctors) = .Ok (.BoolV true)) → ∃ n fv gv,
      feval noGraph O R.program n (.Env [] bs) d.f = .Ok fv ∧
      feval noGraph O R.program n (.Env [] bs) d.g = .Ok gv ∧
      TCV O R.program (.FunctionType d.Ts d.U) fv ∧ TCV O R.program (.FunctionType d.Ts d.U) gv ∧
      (diffNeq R d = true → O.ext_equal R.program fv gv = false) ∧
      (R.total = true → ∀ ys, O.have_types R.program (.Env [] []) ys d.Ts = true →
        (∃ a, Has O R.program fv ys a) ∧ ∃ c, Has O R.program gv ys c) := by
  simp only [diffTyCheck, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    Option.isNone_iff_eq_none, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hsf, hsg⟩, htot⟩, hTs⟩, hU⟩, herase⟩, hnd⟩, hlen⟩, hfr⟩ := h
  refine ⟨hTs, hU, hnd, hlen, fun w hw => ?_, fun vs hsol bs hbs hc => ?_⟩
  · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hfr w hw
    exact ⟨by simpa using h1, h2, h3, h4⟩
  obtain ⟨fv, mf, hf, hfT⟩ := side_value hO hRsp hTW hsol hbs hc hsf
  obtain ⟨gv, mg, hg, hgT⟩ := side_value hO hRsp hTW hsol hbs hc hsg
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
      · rw [ext_symm hO hTW hEC hE (.fn (argsIn_of hO hTW hTs) (extIn_of hO hTW hU)) hfT hgT he] at hxy; cases hxy
  · simp only [ht, Bool.not_true, Bool.false_or, Bool.and_eq_true] at htot
    have hyt := tcvl_of_inTy hO hTW hTs hys
    have hyb := (Inox.Lowered.have_types_iff hO hTW).2 (have_types_inTy hO hTW hTs [] bs hys)
    exact ⟨side_total hO hTW ht hsol hbs hc (sideTy_vars hsf) htot.1 hf hyt hyb,
      side_total hO hTW ht hsol hbs hc (sideTy_vars hsg) htot.2 hg hyt hyb⟩

/-! ## The definitions of the witnesses, and the theorem through them

The extension of the input is that by the arguments alone (`addVarsL`), whose values are, if the
two variables differ, where their applications do (`DiffAt`): one of them has no value and the other
has one, or both have values that differ, which is the only case where functions are total. -/

/-- `diffStepCheckP` of each definition, in the input extended by the arguments of those before
it. -/
def diffsCheckP (R : InputRead) : List DiffDef → Bool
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
  | none => (L.lm.lookup y <|> L.lc.lookup y).map fun (ps, b, _) => .Lambda ps b

/-- The expression of the input that the link `L` lowers to an expression of the query, `n` deep: with
the functions, constructors and fields of the input for those of the query, and applications of function
values for the calls of the functions that apply them or their codes. The variables `ws` are arguments
of witnesses, which name themselves. What has no name in the input stays. -/
def Link.sideE (L : Link) (ws : List Id) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e =>
    let r := L.sideE ws n
    let θ := fun f => (L.θs.lookup f).getD []
    let call := fun g es => match L.φ.find? (·.2 == g), es with
      | some (f, _), _ => .FunctionInvocation (L.fn f) (θ f) (es.map r)
      | none, f :: es => .Application (r f) (es.map r)
      | none, [] => e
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
def sideFrom (R : InputRead) (r : Inox.TermSteps) (L : Link) (ws : List Id) (cs : List Expr) (t : Sig)
    (a : Expr) : Option Expr :=
  let e := L.sideE ws 100 a
  let es := if (sideFnTy R e).isSome then [e] else []
  ((L.sideApp t a).bind fun h =>
    (es ++ cs).find? fun e => sideLowE R r L h (sideKind t.app h (t.params.length - 1)) e a) <|> es.head?

/-- The definition of the arguments `vs` of a witness that the function values of the expressions `a` and
`b` of the query differ, which `t` applies, at the link `L` of the input `R`: where these are those of
expressions of the input (`sideFrom`), of a type of function values. The variables `ws` are arguments of
witnesses before it, and `cs` are expressions of the input. -/
def witDiff (R : InputRead) (r : Inox.TermSteps) (L : Link) (ws : List Id) (cs : List Expr) (t : Sig)
    (a b : Expr) (vs : List Id) : Option DiffDef :=
  match sideFrom R r L ws cs t a, sideFrom R r L ws cs t b with
  | some f, some g => (sideFnTy R f).map fun (Ts, U) => ⟨f, g, vs, Ts, U⟩
  | _, _ => none

/-- The definitions (`witDiff`) of the witnesses that `diffStepCheckP` takes, each in the input
extended by the arguments of those before it, which its function values may be. Those of the results of
the function values of a witness at its arguments are among the expressions of the later ones. -/
def takeDiffs (r : Inox.TermSteps) (L : Link) : InputRead → List Id → List Expr →
    List (Sig × Expr × Expr × List Id) → List DiffDef
  | _, _, _, [] => []
  | R, ws, cs, (t, a, b, vs) :: Ws => match witDiff R r L ws cs t a b vs with
    | some d => if diffStepCheckP R d then
        let as := d.ws.map Expr.Variable
        d :: takeDiffs r L (R.addVars d.ws d.Ts) (d.ws ++ ws)
          (.Application d.f as :: .Application d.g as :: cs) Ws
      else takeDiffs r L R ws cs Ws
    | none => takeDiffs r L R ws cs Ws

theorem takeDiffs_ok (r : Inox.TermSteps) (L : Link) :
    ∀ (Ws : List (Sig × Expr × Expr × List Id)) (R : InputRead) (ws : List Id) (cs : List Expr),
      diffsCheckP R (takeDiffs r L R ws cs Ws) = true
  | [], _, _, _ => rfl
  | (_, _, _, _) :: Ws, R, ws, cs => by
    unfold takeDiffs
    split
    · split
      · next h => simp only [diffsCheckP, h, takeDiffs_ok r L Ws, Bool.and_self]
      · exact takeDiffs_ok r L Ws R ws cs
    · exact takeDiffs_ok r L Ws R ws cs

theorem diffsCheckP_append : ∀ (ds es : List DiffDef) (R : InputRead),
    diffsCheckP R (ds ++ es) = (diffsCheckP R ds && diffsCheckP (R.addVarsL ds) es)
  | [], _, _ => by simp [diffsCheckP, InputRead.addVarsL]
  | d :: ds, es, R => by
    simp [diffsCheckP, InputRead.addVarsL, diffsCheckP_append ds es, Bool.and_assoc]

/-- The definition of the variable `w`, which names a value of the type `T` that no function value of the
input is applied to: an argument where a constant function of this type and itself differ if they do, so
any value of the type. -/
def freeDiff (w : Id) (T : Ty) : DiffDef :=
  let f := .Lambda [.Param w T] (.IntegerLiteral 0)
  ⟨f, f, [w], [T], .IntegerType⟩

/-- The definitions (`freeDiff`) of the variables that `diffStepCheckP` takes, each in the input extended
by those before it. -/
def takeFree : InputRead → List (Id × Ty) → List DiffDef
  | _, [] => []
  | R, (w, T) :: ws =>
    if diffStepCheckP R (freeDiff w T) then freeDiff w T :: takeFree (R.addVars [w] [T]) ws
    else takeFree R ws

theorem takeFree_ok : ∀ (ws : List (Id × Ty)) (R : InputRead), diffsCheckP R (takeFree R ws) = true
  | [], _ => rfl
  | (w, T) :: ws, R => by
    unfold takeFree
    split
    · next h =>
      simp only [diffsCheckP, h, Bool.true_and]
      exact takeFree_ok ws _
    · exact takeFree_ok ws R

/-- The variables that the certificate gives a sort of the sources (its `source-symbols`), with their
types, as Logos reads their names (`logosNames`). A variable whose type isn't read is left out. -/
def solverVarTys (certificate : Logos.Sexp) (checked : Checked) (R : InputRead) : List (Id × Ty) :=
  let vars := (Inox.Input.sectionOf certificate "source-symbols").filterMap fun
    | .expr [.atom x, .atom "variable", _, _, ty] => (R.sortTy ty).map (x, ·)
    | _ => none
  let names := logosNames checked (vars.map (·.1)).eraseDups
  vars.filterMap fun (x, T) => (names.lookup x).map (·, T)

/-- The variables that the query of `r` assumes `true` of the typings of, or of those of their parts, and
that the link `L` matches with none of the input, with their types, which `tys` gives: values that
the solver only names. -/
def freeArgs (r : Inox.TermSteps) (L : Link) (tys : List (Id × Ty)) : List (Id × Ty) :=
  let asms := (queryOf r.tuples (appIds r) r.query).filterMap fun
    | .Assume a (.BooleanLiteral true) => some a
    | _ => none
  if asms.isEmpty then [] else
  tys.filter fun (w, _) => (L.pre w).isNone && asms.any (occurs_free w ·)

/-- The definitions of the arguments of the witnesses of `r` whose definitions are steps, at the
link `L`, and those of the values that the solver only names (`freeArgs`), where `tys` are the types of
variables of the query. -/
def witDiffs (R : InputRead) (r : Inox.TermSteps) (L : Link) (tys : List (Id × Ty)) : List DiffDef :=
  if !R.extEq then [] else
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  let Ws := (((witFsOf r (dataOf r) (sigsR r) Γ).filter (·.1.fail)).map fun w =>
      (w.2.1, Expr.Variable w.2.2.1.1, Expr.Variable w.2.2.2.1.1, w.2.2.2.2.map Prod.fst)) ++
    (witTsOf r (dataOf r) (sigsR r) Γ).map fun w => (w.app, w.a, w.b, w.ws.map Prod.fst)
  let ds := if Ws.isEmpty then [] else takeDiffs r L R [] (sideCands R) Ws
  ds ++ takeFree (R.addVarsL ds) (freeArgs r L tys)

theorem witDiffs_ok (R : InputRead) (r : Inox.TermSteps) (L : Link) (tys : List (Id × Ty)) :
    diffsCheckP R (witDiffs R r L tys) = true ∧ (witDiffs R r L tys = [] ∨ R.extEq = true) := by
  unfold witDiffs
  split
  · exact ⟨rfl, .inl rfl⟩
  next h =>
  refine ⟨?_, .inr (by simpa using h)⟩
  dsimp only
  rw [diffsCheckP_append, Bool.and_eq_true]
  refine ⟨?_, takeFree_ok _ _⟩
  split
  · rfl
  · exact takeDiffs_ok _ _ _ _ _ _

/-- `L` where the arguments of the definitions `ds` are the variables of the query of the same
names, and are where the function values of the definitions differ if they do. Those that are
function values are applied through the graph of their type. -/
def Link.addWits (L : Link) (ds : List DiffDef) : Link :=
  { L with
    ρ := L.ρ ++ ds.flatMap fun d => d.ws.map fun w => (w, w)
    ψ := L.ψ ++ ds.flatMap fun d => (d.ws.zip d.Ts).filterMap fun (w, T) =>
      if isFunArrow T then (fnTyGraph L.fg T).map (w, ·) else none
    dw := ds.map DiffDef.dw }

theorem diffsOkP_of_check {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) (hEC : O.ExtCoherent) :
    ∀ (ds : List DiffDef) {R : InputRead} [KeepsAdmitted O R.program], O.TypingWF R.program →
      IsExt R.program → diffsCheckP R ds = true → DiffsOkP O R ds
  | [], _, _, _, _, _ => trivial
  | d :: ds, R, _, hTW, hE, h => by
    simp only [diffsCheckP, Bool.and_eq_true] at h
    have h1 := h.1
    simp only [diffStepCheckP, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h1
    obtain ⟨hTs, hU, -, hlen, hfr, hfg⟩ := diffTy_of_check hO hRsp hEC hTW hE h1.1.2
    have : KeepsAdmitted O (R.addVars d.ws d.Ts).program := ‹KeepsAdmitted O R.program›
    refine ⟨⟨hTs, hU, hlen, hfr, fun vs hs bs hbs => ?_⟩,
      diffsOkP_of_check hO hRsp hEC ds (R := R.addVars d.ws d.Ts) hTW hE h.2⟩
    · obtain ⟨hg1, hin⟩ := h1
      obtain ⟨k, b, hk, hb⟩ := diffGuard_of_check hO hRsp hTW hg1.1 hs hbs
      refine ⟨k, b, hk, hb, fun hb1 => ?_⟩
      subst hb1
      obtain ⟨n, fv, gv, h1, h2, h3, h4, h5, h6⟩ := hfg vs hs bs hbs ⟨k, hk⟩
      refine ⟨n, fv, gv, h1, h2, h3, h4, hin.imp h5 fun ⟨hto, hi⟩ => ?_, h6⟩
      refine ⟨hto, ?_⟩
      obtain ⟨ys, -, hys⟩ := hasValues_typed hO hTW (List.all_eq_true.mpr hi)
      rw [erase_all_id fun T hT => inTy_erase (hTs T hT)] at hys
      exact ⟨ys, hys⟩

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
theorem diffsHold_at {O : Oracle} : ∀ (ds : List DiffDef) {R : InputRead} {vs xs : List Value}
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
      · simp only [DiffDef.dw]; rw [her]; exact hd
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

theorem interpsTyped_addVarsL {O : Oracle} : ∀ (ds : List DiffDef) {R : InputRead},
    InputRead.InterpsTyped O R → InputRead.InterpsTyped O (R.addVarsL ds)
  | [], _, h => h
  | d :: ds, R, h => interpsTyped_addVarsL ds (R := R.addVars d.ws d.Ts) h

theorem diffStepCheckP_interps (R : InputRead) (is : List Interpretation) (d : DiffDef) :
    diffStepCheckP { R with interps := is } d = diffStepCheckP R d := by
  have hU : extIn ({ R with interps := is } : InputRead).program d.U = extIn R.program d.U :=
    extIn_interps d.U
  simp only [diffStepCheckP, diffGuardCheck, diffTyCheck, hU]
  rfl

theorem diffsCheckP_interps (is : List Interpretation) : ∀ (ds : List DiffDef) (R : InputRead),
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
other variables are bound. -/
theorem no_solution_withWits {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) (hEC : O.ExtCoherent)
    {R : InputRead} {L : Link} {ds : List DiffDef} (hok : diffsCheckP R ds = true)
    (hE : ds = [] ∨ R.extEq = true)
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
        ¬ InputSolution O { R with interps := is } vs := by
  intro is hit hTW hKA vs hparts
  have h' := h is (by rw [← addVarsL_interps]; exact interpsTyped_addVarsL ds hit)
    (by rw [← addVarsL_interps, addVarsL_program]; exact hTW)
    (by rw [← addVarsL_interps, addVarsL_program]; exact hKA)
  rcases hE with rfl | hx
  · refine h' vs fun bs hbs => ⟨fun p hp => by simp [Link.addWits] at hp, fun d hd => ?_⟩
    have := hparts bs hbs [] d hd
    rwa [List.append_nil] at this
  rw [← addVarsL_interps] at h'
  have hc : diffsCheckP { R with interps := is } ds = true := by rw [diffsCheckP_interps]; exact hok
  have hx' : IsExt ({ R with interps := is } : InputRead).program := by
    simp [IsExt, InputRead.program, hx]
  intro hsol
  obtain ⟨-, bs, hbs, -⟩ := id hsol
  obtain ⟨xs, hsx, hh⟩ := inputSolution_addVarsL hO hEC ds hTW hx'
    (diffsOkP_of_check hO hRsp hEC ds hTW hx' hc) hsol hbs
  refine h' _ (fun bs' hbs' => ?_) hsx
  obtain ⟨cs, hcs, hd⟩ := diffsHold_at ds hc hbs hh
  rw [hcs] at hbs'
  cases hbs'
  refine ⟨fun p hp => ?_, fun d hd' => ?_⟩
  · rw [addVarsL_program, addVarsL_total]
    exact hd p hp
  · exact partAt_vars (addVarsL_program ds _) (addVarsL_ctors ds _).1 (addVarsL_ctors ds _).2
      (hparts bs hbs cs d hd')

end Inox.Joined
