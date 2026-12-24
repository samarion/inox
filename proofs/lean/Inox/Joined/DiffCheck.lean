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

`diffsCheckP R ds` checks of each definition of `ds` that it is that of two expressions of the
input, variables or lambdas, of one type of function values (`sideTy`) of parameters of `inTy` and
results of `extIn`, functions included, that are variables that the input says differ (`neqIn`) or are
of a type of `extTy` whose parameters have values, and that its variables are fresh: then the solutions of `R` extend to solutions of `R.addVarsL ds` (`diffsOkP_of_check`), whose values of
the arguments are where the two function values differ if they do (`diffsHold_at`), so that `R` has
no solution where the extension has none (`no_solution_withWits`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes Inox.Lowered

/-- The definition `d` extends `R` by arguments where two expressions of the input differ: `f` and
`g` have function values of parameters `Ts`, of `inTy`, and results `U`, of `extIn` (`sideTy`), which
have values at every argument where functions are total (`sideTotal`); the variables `ws` are distinct, one for
each parameter, and fresh. -/
def diffTyCheck (R : InputRead) (d : DiffDef) : Bool :=
  sideTy R d.f (.FunctionType d.Ts d.U) && sideTy R d.g (.FunctionType d.Ts d.U) &&
  (!R.total || sideTotal R d.f d.Ts d.U && sideTotal R d.g d.Ts d.U) &&
  d.Ts.all (inTy R.program) &&
  extIn R.program d.U &&
  tyEq 100 (erase (.FunctionType d.Ts d.U)) (.FunctionType d.Ts d.U) &&
  decide d.ws.Nodup && d.ws.length == d.Ts.length &&
  d.ws.all fun w => !(R.vars.map Prod.fst).contains w && (R.funTys.lookup w).isNone &&
    R.query.all (fun q => !occurs_free w q) &&
    R.vars.all fun p => !occurs_free_type w (R.tyOf p.1 p.2)

/-- The input says that the function variables of `d` differ. -/
def diffNeq (R : InputRead) (d : DiffDef) : Bool :=
  match d.f, d.g with
  | .Variable f, .Variable g => neqIn R f g
  | _, _ => false

/-- `inhabited` at some depth up to 100, from the smallest: the check of a datatype takes time
exponential in the depth where it has a constructor with several fields of the datatype. -/
def hasValue (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  (List.range 100).any fun n => inhabited cs ss n T

theorem hasValue_typed {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) (T : Ty)
    (h : hasValue (pCs P) (pSs P) T = true) : ∃ v, Inhab O P T v :=
  let ⟨n, _, hn⟩ := List.any_eq_true.mp h
  inhabited_typed hO hTW hTW.admitsConsts n T hn

/-- The definition `d` is of `diffTyCheck`, of variables that the input says differ, or of function
values of a type of `extTy` whose parameters are of types that have values. -/
def diffStepCheckP (R : InputRead) (d : DiffDef) : Bool :=
  diffTyCheck R d && (diffNeq R d ||
    extTy R.program (.FunctionType d.Ts d.U) && d.Ts.all (hasValue R.ctors R.sorts))

/-- What `diffTyCheck` gives of a definition in every solution of `R`: as `DiffStepP`, where the
values of `f` and `g` aren't extensionally equal if the input says that they differ. -/
theorem diffTy_of_check {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) {R : InputRead}
    [KeepsAdmitted O R.program]
    (hTW : O.TypingWF R.program) (hE : IsExt R.program) {d : DiffDef}
    (h : diffTyCheck R d = true) :
    (∀ T ∈ d.Ts, inTy R.program T = true) ∧ extIn R.program d.U = true ∧ d.ws.Nodup ∧ d.ws.length = d.Ts.length ∧
    FreshFor R d.ws ∧
    ∀ vs, InputSolution O R vs → ∀ bs, bind_all (R.vars.map Prod.fst) vs = .Ok bs → ∃ n fv gv,
      feval noGraph O R.program n (.Env [] bs) d.f = .Ok fv ∧
      feval noGraph O R.program n (.Env [] bs) d.g = .Ok gv ∧
      TCV O R.program (.FunctionType d.Ts d.U) fv ∧ TCV O R.program (.FunctionType d.Ts d.U) gv ∧
      (diffNeq R d = true → O.ext_equal R.program fv gv = false) ∧
      (R.total = true → ∀ ys, O.have_types R.program (.Env [] []) ys d.Ts = true →
        (∃ a, Has O R.program fv ys a) ∧ ∃ c, Has O R.program gv ys c) := by
  simp only [diffTyCheck, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    Option.isNone_iff_eq_none, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hsf, hsg⟩, htot⟩, hTs⟩, hU⟩, herase⟩, hnd⟩, hlen⟩, hfr⟩ := h
  refine ⟨hTs, hU, hnd, hlen, fun w hw => ?_, fun vs hsol bs hbs => ?_⟩
  · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hfr w hw
    exact ⟨by simpa using h1, h2, h3, h4⟩
  obtain ⟨fv, hf, hfT⟩ := side_value hO hTW hsol hbs hsf
  obtain ⟨gv, hg, hgT⟩ := side_value hO hTW hsol hbs hsg
  refine ⟨0, fv, gv, hf 0, hg 0, hfT, hgT,
    fun hne => ?_, fun ht ys hys => ?_⟩
  · -- they differ, as the input says
    unfold diffNeq at hne
    split at hne
    rotate_left
    · cases hne
    next f' g' hf' hg' =>
    have hfl := hf 0
    have hgl := hg 0
    rw [hf'] at hfl
    rw [hg'] at hgl
    simp only [fevalA, env_vars] at hfl hgl
    simp only [neqIn, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at hne
    obtain ⟨q, hqm, p, hp, hpe⟩ := hne
    obtain ⟨-, bs', hbs', hq⟩ := hsol
    rw [hbs] at hbs'
    cases hbs'
    obtain ⟨n, hn⟩ := hq q hqm
    obtain ⟨x, y, hx, hy, hxy⟩ := neqT_ok q hn p hp
    simp only [env_vars] at hx hy
    rcases hpe with rfl | rfl
    · rw [hfl] at hx; rw [hgl] at hy
      cases hx; cases hy
      exact hxy
    · rw [hgl] at hx; rw [hfl] at hy
      cases hx; cases hy
      cases he : O.ext_equal R.program fv gv
      · rfl
      · rw [ext_symm hO hTW hEC hE (.fn (argsIn_of hO hTW hTs) (extIn_of hO hTW hU)) hfT hgT he] at hxy; cases hxy
  · simp only [ht, Bool.not_true, Bool.false_or, Bool.and_eq_true] at htot
    have hyt := tcvl_of_inTy hO hTW hTs hys
    have hyb := (Inox.Lowered.have_types_iff hO hTW).2 (have_types_inTy hO hTW hTs [] bs hys)
    exact ⟨side_total hO hTW ht hsol hbs (sideTy_vars hsf) htot.1 (hf 0) hyt hyb,
      side_total hO hTW ht hsol hbs (sideTy_vars hsg) htot.2 (hg 0) hyt hyb⟩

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

/-- The expression of the input that the link `L` lowers to the variable `y` of the query, of a
function value: a variable or a lambda. -/
def Link.sideOf (L : Link) (y : Id) : Option Expr :=
  match L.pre y with
  | some x => some (.Variable x)
  | none => (L.lm.lookup y).map fun (ps, b, _) => .Lambda ps b

/-- The definition of the arguments of the witness `w`, at the link `L` of the input `R`: where its
function values are those of expressions of the input (`Link.sideOf`), of a type of function values.
The variables `ws` are arguments of witnesses before it, which name themselves. -/
def witDiff (R : InputRead) (L : Link) (ws : List Id) (w : WitF) : Option DiffDef :=
  let side y := if ws.contains y then some (.Variable y) else L.sideOf y
  match side w.2.2.1.1, side w.2.2.2.1.1 with
  | some f, some g =>
    match (tcE R.ctors R.sorts (instL (lamGt R f)) [] (sideCtx R f) f).map erase with
    | some (.FunctionType Ts U) => some ⟨f, g, w.2.2.2.2.map Prod.fst, Ts, U⟩
    | _ => none
  | _, _ => none

/-- The definitions (`witDiff`) of the witnesses that `diffStepCheckP` takes, each in the input
extended by the arguments of those before it, which its function values may be. -/
def takeDiffs (L : Link) : InputRead → List Id → List WitF → List DiffDef
  | _, _, [] => []
  | R, ws, w :: Ws => match witDiff R L ws w with
    | some d => if diffStepCheckP R d then d :: takeDiffs L (R.addVars d.ws d.Ts) (d.ws ++ ws) Ws
      else takeDiffs L R ws Ws
    | none => takeDiffs L R ws Ws

theorem takeDiffs_ok (L : Link) : ∀ (Ws : List WitF) (R : InputRead) (ws : List Id),
    diffsCheckP R (takeDiffs L R ws Ws) = true
  | [], _, _ => rfl
  | w :: Ws, R, ws => by
    unfold takeDiffs
    split
    · split
      · next h => simp only [diffsCheckP, h, takeDiffs_ok L Ws, Bool.and_self]
      · exact takeDiffs_ok L Ws R ws
    · exact takeDiffs_ok L Ws R ws

/-- The definitions of the arguments of the witnesses of `r` whose definitions are steps, at the
link `L`. -/
def witDiffs (R : InputRead) (r : Inox.TermSteps) (L : Link) : List DiffDef :=
  if !R.extEq then [] else
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  takeDiffs L R [] ((witFsOf r (dataOf r) (sigsR r) Γ).filter (·.1.fail) ++
    witTsOf r (dataOf r) (sigsR r) Γ)

theorem witDiffs_ok (R : InputRead) (r : Inox.TermSteps) (L : Link) :
    diffsCheckP R (witDiffs R r L) = true ∧ (witDiffs R r L = [] ∨ R.extEq = true) := by
  unfold witDiffs
  split
  · exact ⟨rfl, .inl rfl⟩
  · next h => exact ⟨takeDiffs_ok _ _ _ _, .inr (by simpa using h)⟩

/-- `L` where the arguments of the definitions `ds` are the variables of the query of the same
names, and are where the function values of the definitions differ if they do. Those that are
function values are applied through the graph of their type. -/
def Link.addWits (L : Link) (ds : List DiffDef) : Link :=
  { L with
    ρ := L.ρ ++ ds.flatMap fun d => d.ws.map fun w => (w, w)
    ψ := L.ψ ++ ds.flatMap fun d => (d.ws.zip d.Ts).filterMap fun (w, T) =>
      if isFunArrow T then (fnTyGraph L.fg T).map (w, ·) else none
    dw := ds.map DiffDef.dw }

theorem diffsOkP_of_check {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) :
    ∀ (ds : List DiffDef) {R : InputRead} [KeepsAdmitted O R.program], O.TypingWF R.program →
      IsExt R.program → diffsCheckP R ds = true → DiffsOkP O R ds
  | [], _, _, _, _, _ => trivial
  | d :: ds, R, _, hTW, hE, h => by
    simp only [diffsCheckP, Bool.and_eq_true] at h
    have h1 := h.1
    simp only [diffStepCheckP, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h1
    obtain ⟨hTs, hU, -, hlen, hfr, hfg⟩ := diffTy_of_check hO hEC hTW hE h1.1
    have : KeepsAdmitted O (R.addVars d.ws d.Ts).program := ‹KeepsAdmitted O R.program›
    refine ⟨⟨hTs, hU, hlen, hfr, fun vs hs bs hbs => ?_⟩,
      diffsOkP_of_check hO hEC ds (R := R.addVars d.ws d.Ts) hTW hE h.2⟩
    · obtain ⟨-, hin⟩ := h1
      obtain ⟨n, fv, gv, h1, h2, h3, h4, h5, h6⟩ := hfg vs hs bs hbs
      refine ⟨n, fv, gv, h1, h2, h3, h4, hin.imp h5 fun ⟨hto, hi⟩ => ?_, h6⟩
      refine ⟨hto, ?_⟩
      obtain ⟨ys, hys, -⟩ := inhab_list (r := false) hTW
        (fun T h => (hasValue_typed hO hTW T h).imp fun _ h => ⟨h, by simp⟩) d.Ts
        (List.all_eq_true.mpr hi)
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
    obtain ⟨ys, zs, rfl, hyl, ⟨n, fv, gv, hf, hg, hd⟩, hh⟩ := h
    have hc1 := hc.1
    simp only [diffStepCheckP, Bool.and_eq_true] at hc1
    replace hc1 := hc1.1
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
    · have hext : ∀ {e v}, sideTy R e (.FunctionType d.Ts d.U) = true →
          feval noGraph O R.program n (.Env [] bs) e = .Ok v →
          feval noGraph O R.program n (.Env [] (bs ++ (zipBinds d.ws ys ++ cs))) e = .Ok v := by
        intro e v hs hv
        rw [← (Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).1 e (Nat.lt_succ_self _) n [] _ _
          (side_agree hbs (sideTy_vars hs) _)]
        exact hv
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
  simp only [diffStepCheckP, diffTyCheck, hU]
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
theorem no_solution_withWits {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent)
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
    (diffsOkP_of_check hO hEC ds hTW hx' hc) hsol hbs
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
