/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.DiffInput
import Inox.Joined.Inhabited
import Inox.Joined.WitVals
import Inox.Joined.Link
import Inox.Joined.WitLink

/-!
# Checking the extensions of an input by arguments where function values differ

`diffsCheck R ds` checks of each definition of `ds` that it is that of two variables of the input
of one type of function values of parameters and results of `Sh`, that the input says differ
(`neqIn`), and that its variables are fresh: then the solutions of `R` extend to solutions of
`R.addDiffs ds` (`diffsOk_of_check`), so that `R` has no solution where the extension has none
(`no_solution_of_diffsCheck`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes Inox.Lowered

/-- `Sh`, as a check. -/
def shB (P : Program) (T : Ty) : Bool := shTy (pSs P) (shSorts (pCs P) (pSs P)) (fun _ => true) T

/-- The definition `d` extends `R` by arguments where two variables of the input differ: `f` and
`g` are variables of the input of the type of function values of parameters `Ts` and results `U`,
of `Sh`, without refinements of their results; the variables `ws` are distinct, one for each
parameter, and fresh. -/
def diffTyCheck (R : InputRead) (d : DiffDef) : Bool :=
  match d.f, d.g with
  | .Variable f, .Variable g =>
    (match R.vars.lookup f, R.vars.lookup g with
      | some T, some T' => tyEq 100 T (.FunctionType d.Ts d.U) && tyEq 100 T' (.FunctionType d.Ts d.U)
      | _, _ => false) &&
    (R.funTys.lookup f).isNone && (R.funTys.lookup g).isNone &&
    d.Ts.all (shB R.program) && shB R.program d.U &&
    tyEq 100 (erase (.FunctionType d.Ts d.U)) (.FunctionType d.Ts d.U) &&
    decide d.ws.Nodup && d.ws.length == d.Ts.length &&
    d.ws.all fun w => !(R.vars.map Prod.fst).contains w && (R.funTys.lookup w).isNone &&
      R.query.all (fun q => !occurs_free w q) &&
      R.vars.all (fun p => !occurs_free_type w (R.tyOf p.1 p.2)) && w != f && w != g
  | _, _ => false

/-- The input says that the function variables of `d` differ. -/
def diffNeq (R : InputRead) (d : DiffDef) : Bool :=
  match d.f, d.g with
  | .Variable f, .Variable g => neqIn R f g
  | _, _ => false

/-- The definition `d` is of `diffTyCheck`, of variables that the input says differ. -/
def diffStepCheck (R : InputRead) (d : DiffDef) : Bool := diffTyCheck R d && diffNeq R d

/-- `inhabited` at some depth up to 100, from the smallest: the check of a datatype takes time
exponential in the depth where it has a constructor with several fields of the datatype. -/
def hasValue (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  (List.range 100).any fun n => inhabited cs ss n T

theorem hasValue_typed {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) (T : Ty)
    (h : hasValue (pCs P) (pSs P) T = true) : ∃ v, Inhab O P T v :=
  let ⟨n, _, hn⟩ := List.any_eq_true.mp h
  inhabited_typed hO hTW n T hn

/-- The definition `d` is of `diffTyCheck`, of variables that the input says differ or whose
parameters are of types that have values. -/
def diffStepCheckP (R : InputRead) (d : DiffDef) : Bool :=
  diffTyCheck R d && (diffNeq R d || d.Ts.all (hasValue R.ctors R.sorts))

/-- `diffStepCheck` of each definition, in the input extended by those before it. -/
def diffsCheck (R : InputRead) : List DiffDef → Bool
  | [] => true
  | d :: ds => diffStepCheck R d && diffsCheck (R.addDiff d.f d.g d.ws d.Ts) ds

theorem extTyOf_sh {cs : List Constructor} {ss : List ADTSort} {U : Ty}
    (h : shTy ss (shSorts cs ss) (fun _ => true) U = true) : extTyOf cs ss U = true := by
  cases U <;> first | exact h | simp [shTy, shPrim] at h

theorem lookup_map_tyOf {f : Id → Ty → Ty} :
    ∀ (l : List (Id × Ty)) (x : Id),
      (l.map fun p => (p.1, f p.1 p.2)).lookup x = (l.lookup x).map (f x)
  | [], _ => rfl
  | (y, T) :: l, x => by
    by_cases h : x = y
    · subst h; simp
    · have hb : (x == y) = false := beq_false_of_ne h
      simp only [List.map_cons, List.lookup, hb]
      exact lookup_map_tyOf l x

/-- What `diffTyCheck` gives of a definition in every solution of `R`: as `DiffStep`, where the
values of `f` and `g` aren't extensionally equal if the input says that they differ. -/
theorem diffTy_of_check {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) {R : InputRead}
    (hTW : O.TypingWF R.program) (hE : IsExt R.program) {d : DiffDef}
    (h : diffTyCheck R d = true) :
    (∀ T ∈ d.Ts, Sh R.program T) ∧ Sh R.program d.U ∧ d.ws.Nodup ∧ d.ws.length = d.Ts.length ∧
    (∀ w ∈ d.ws, w ∉ R.vars.map Prod.fst ∧ R.funTys.lookup w = none ∧
      (∀ q ∈ R.query, occurs_free w q = false) ∧
      (∀ p ∈ R.vars, occurs_free_type w (R.tyOf p.1 p.2) = false) ∧
      occurs_free w d.f = false ∧ occurs_free w d.g = false) ∧
    ∀ vs, InputSolution O R vs → ∀ bs, bind_all (R.vars.map Prod.fst) vs = .Ok bs → ∃ n fv gv,
      eval O R.program true n (.Env [] bs) d.f = .Ok fv ∧
      eval O R.program true n (.Env [] bs) d.g = .Ok gv ∧
      ExtV O R.program (.FunctionType d.Ts d.U) fv ∧ ExtV O R.program (.FunctionType d.Ts d.U) gv ∧
      (diffNeq R d = true → O.ext_equal R.program fv gv = false) ∧
      O.has_type R.program (.Env [] bs) fv (.FunctionType d.Ts d.U) = true ∧
      O.has_type R.program (.Env [] bs) gv (.FunctionType d.Ts d.U) = true := by
  obtain ⟨f, g, ws, Ts, U⟩ := d
  unfold diffTyCheck at h
  split at h
  rotate_left
  · cases h
  next f' g' hf hg =>
  simp only at hf hg
  subst hf hg
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
    decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hty, hff⟩, hfg⟩, hTs⟩, hU⟩, herase⟩, hnd⟩, hlen⟩, hfr⟩ := h
  have hTs' : ∀ T ∈ Ts, Sh R.program T := hTs
  obtain ⟨Tf, Tg, hlf, hlg, hTf, hTg⟩ : ∃ Tf Tg, R.vars.lookup f' = some Tf ∧
      R.vars.lookup g' = some Tg ∧ Tf = .FunctionType Ts U ∧ Tg = .FunctionType Ts U := by
    split at hty
    · next Tf Tg h1 h2 =>
      simp only [Bool.and_eq_true] at hty
      exact ⟨Tf, Tg, h1, h2, Inox.Lowered.tyEq_eq _ _ _ hty.1, Inox.Lowered.tyEq_eq _ _ _ hty.2⟩
    · cases hty
  subst hTf hTg
  have herase' := Inox.Lowered.tyEq_eq _ _ _ herase
  have hext : extTy R.program (.FunctionType Ts U) = true := by
    simp only [extTy, extTyOf, Bool.and_eq_true, shTys_iff]
    exact ⟨hTs', extTyOf_sh hU⟩
  refine ⟨hTs', hU, hnd, hlen, fun w hw => ?_, ?_⟩
  · obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hfr w hw
    refine ⟨by simpa using h1, h2, h3, h4, ?_, ?_⟩
    · simp only [occurs_free]; simpa [eq_comm] using h5
    · simp only [occurs_free]; simpa [eq_comm] using h6
  intro vs hsol bs hbs
  obtain ⟨hvs, bs', hbs', hq⟩ := hsol
  rw [hbs] at hbs'
  cases hbs'
  rw [bindsOf_eq hbs] at hvs
  -- the values of the two variables, of their types
  have key : ∀ x, R.vars.lookup x = some (.FunctionType Ts U) → R.funTys.lookup x = none →
      ∃ v, lookup_var bs x = .Ok v ∧
        O.has_type R.program (.Env [] bs) v (.FunctionType Ts U) = true ∧
        ExtV O R.program (.FunctionType Ts U) v := by
    intro x hx hfx
    have hvs' : List.Forall₂ (fun v T => O.has_type R.program (.Env [] bs) v T = true) vs
        ((R.vars.map fun p => (p.1, R.tyOf p.1 p.2)).map Prod.snd) := by
      rw [List.map_map]
      exact hvs.imp fun {_ _} h => h.elim (fun h => h.2.1) (fun h => h.1)
    have hbs2 : bind_all ((R.vars.map fun p => (p.1, R.tyOf p.1 p.2)).map Prod.fst) vs = .Ok bs := by
      rw [List.map_map]; exact hbs
    obtain ⟨v, hv, hvT⟩ := bind_lookup_typed _ vs bs hbs2 hvs' x (.FunctionType Ts U)
      (by rw [lookup_map_tyOf, hx]; simp [InputRead.tyOf, hfx])
    have hp := funPlain_of_has_type hO hTW rfl hvT
    rw [FunPlain, herase'] at hp
    exact ⟨v, hv, hvT, extV_of_tcv hO hTW hext hp.2⟩
  obtain ⟨fv, hfl, hfT, hfE⟩ := key f' hlf hff
  obtain ⟨gv, hgl, hgT, hgE⟩ := key g' hlg hfg
  refine ⟨1, fv, gv, by simp [eval, env_vars, hfl], by simp [eval, env_vars, hgl], hfE, hgE, fun hne => ?_,
    hfT, hgT⟩
  -- they differ, as the input says
  simp only [diffNeq, neqIn, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at hne
  obtain ⟨q, hqm, p, hp, hpe⟩ := hne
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
    · rw [ext_symm hO hTW hEC hE (extT_of_extTy hO hTW hEC hext) hfE hgE he] at hxy
      cases hxy

theorem diffStep_of_check {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) {R : InputRead}
    (hTW : O.TypingWF R.program) (hE : IsExt R.program) {d : DiffDef}
    (h : diffStepCheck R d = true) : DiffStep O R d := by
  simp only [diffStepCheck, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := diffTy_of_check hO hEC hTW hE h.1
  refine ⟨h1, h2, h3, h4, h5, fun vs hs bs hbs => ?_⟩
  obtain ⟨n, fv, gv, k1, k2, k3, k4, k5, k6⟩ := h6 vs hs bs hbs
  exact ⟨n, fv, gv, k1, k2, k3, k4, k5 h.2, k6⟩

theorem addDiff_program (R : InputRead) (f g : Expr) (ws : List Id) (Ts : List Ty) :
    (R.addDiff f g ws Ts).program = R.program := rfl

theorem addDiff_total (R : InputRead) (f g : Expr) (ws : List Id) (Ts : List Ty) :
    (R.addDiff f g ws Ts).total = R.total := rfl

/-- `diffsCheck` gives `DiffsOk`. -/
theorem diffsOk_of_check {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) :
    ∀ (ds : List DiffDef) {R : InputRead}, O.TypingWF R.program → IsExt R.program →
      diffsCheck R ds = true → DiffsOk O R ds
  | [], _, _, _, _ => trivial
  | d :: ds, R, hTW, hE, h => by
    simp only [diffsCheck, Bool.and_eq_true] at h
    exact ⟨diffStep_of_check hO hEC hTW hE h.1,
      diffsOk_of_check hO hEC ds (R := R.addDiff d.f d.g d.ws d.Ts) hTW hE h.2⟩

/-- An input has no solution where its extension by definitions of `diffsCheck` has none, in a
program whose functions are total and that compares functions by their values. -/
theorem no_solution_of_diffsCheck {O : Oracle} (hO : O.Sound) (hR : O.Respects) (hEC : O.ExtCoherent)
    {R : InputRead} (hTW : O.TypingWF R.program) (hE : IsExt R.program) (htot : R.total = true)
    {ds : List DiffDef} (hok : diffsCheck R ds = true)
    (h : ∀ vs, ¬ InputSolution O (R.addDiffs ds) vs) : ∀ vs, ¬ InputSolution O R vs :=
  no_solution_of_addDiffs hO hR hEC hTW hE htot (diffsOk_of_check hO hEC ds hTW hE hok) h

/-! ## The definitions that the query has, and the theorem through them -/

/-- The definitions of where two function variables of the input differ that the query has, at the
link `L`: for each definition `d = ¬(a(ws) = b(ws))` of the query where `a` and `b` are linked with
variables `f` and `g` of the input of a type of function values, whose arguments are neither
variables of the input nor those of an earlier one. -/
def diffCands (R : InputRead) (L : Link) (Qt : List Expr) : List DiffDef :=
  Qt.foldl (fun (acc : List DiffDef) q => match witDefParts q with
    | some (_, a, b, ws) => match L.pre a, L.pre b with
      | some f, some g => match R.vars.lookup f with
        | some (.FunctionType Ts U) =>
          if ws.any (fun w => (R.vars.lookup w).isSome || acc.any (·.ws.contains w)) then acc
          else acc ++ [⟨.Variable f, .Variable g, ws, Ts, U⟩]
        | _ => acc
      | _, _ => acc
    | none => acc) []

/-- The definitions that the input is extended by (`diffCands`), where `diffsCheck` holds of them
and the input compares functions by their values and its functions are total; none otherwise. -/
def diffDefsOf (R : InputRead) (r : Inox.TermSteps) (L : Link) : List DiffDef :=
  let ds := diffCands R L (queryOf r.tuples (appIds r) r.query)
  if R.extEq && R.total && diffsCheck R ds then ds else []

theorem diffDefsOf_ok (R : InputRead) (r : Inox.TermSteps) (L : Link) :
    diffsCheck R (diffDefsOf R r L) = true ∧
      (diffDefsOf R r L = [] ∨ R.extEq = true ∧ R.total = true) := by
  unfold diffDefsOf
  dsimp only
  split
  · next h =>
    simp only [Bool.and_eq_true] at h
    exact ⟨h.2, .inr h.1⟩
  · exact ⟨rfl, .inl rfl⟩

/-- `L` where the arguments of the definitions `ds` are the variables of the query of the same
names. -/
def Link.addDiffs (L : Link) : List DiffDef → Link
  | [] => L
  | ds => { L with ρ := L.ρ ++ ds.flatMap fun d => d.ws.map fun w => (w, w) }

theorem addDiff_interps (R : InputRead) (is : List Interpretation) (f g : Expr) (ws : List Id)
    (Ts : List Ty) : ({ R with interps := is }).addDiff f g ws Ts =
      { R.addDiff f g ws Ts with interps := is } := rfl

theorem addDiffs_interps (is : List Interpretation) : ∀ (ds : List DiffDef) (R : InputRead),
    ({ R with interps := is }).addDiffs ds = { R.addDiffs ds with interps := is }
  | [], _ => rfl
  | d :: ds, R => addDiffs_interps is ds (R.addDiff d.f d.g d.ws d.Ts)

theorem addDiffs_program : ∀ (ds : List DiffDef) (R : InputRead),
    (R.addDiffs ds).program = R.program
  | [], _ => rfl
  | d :: ds, R => addDiffs_program ds (R.addDiff d.f d.g d.ws d.Ts)

theorem interpsTyped_addDiffs {O : Oracle} : ∀ (ds : List DiffDef) {R : InputRead},
    InputRead.InterpsTyped O R → InputRead.InterpsTyped O (R.addDiffs ds)
  | [], _, h => h
  | d :: ds, R, h => interpsTyped_addDiffs ds (R := R.addDiff d.f d.g d.ws d.Ts) h

theorem diffStepCheck_interps (R : InputRead) (is : List Interpretation) (d : DiffDef) :
    diffStepCheck { R with interps := is } d = diffStepCheck R d := rfl

theorem diffsCheck_interps (is : List Interpretation) : ∀ (ds : List DiffDef) (R : InputRead),
    diffsCheck { R with interps := is } ds = diffsCheck R ds
  | [], _ => rfl
  | d :: ds, R => by
    simp only [diffsCheck, diffStepCheck_interps, addDiff_interps, diffsCheck_interps is ds]

/-- An input has no solution, whatever the interpretations of its uninterpreted functions, where
its extension by definitions of `diffsCheck` has none, in a program whose functions are total and
that compares functions by their values. -/
theorem no_solution_withDiffs {O : Oracle} (hO : O.Sound) (hR : O.Respects) (hEC : O.ExtCoherent)
    {R : InputRead} {ds : List DiffDef} (hok : diffsCheck R ds = true)
    (hE : ds = [] ∨ R.extEq = true ∧ R.total = true)
    (h : ∀ (is : List Interpretation), InputRead.InterpsTyped O { R.addDiffs ds with interps := is } →
      O.TypingWF { R.addDiffs ds with interps := is }.program →
      ∀ vs, ¬ InputSolution O { R.addDiffs ds with interps := is } vs) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      O.TypingWF { R with interps := is }.program →
      ∀ vs, ¬ InputSolution O { R with interps := is } vs := by
  intro is hit hTW
  rcases hE with rfl | ⟨hx, ht⟩
  · exact h is hit hTW
  have h' := h is (by rw [← addDiffs_interps]; exact interpsTyped_addDiffs ds hit)
    (by rw [← addDiffs_interps, addDiffs_program]; exact hTW)
  rw [← addDiffs_interps] at h'
  exact no_solution_of_diffsCheck hO hR hEC hTW (by simp [IsExt, InputRead.program, hx]) ht
    (by rw [diffsCheck_interps]; exact hok) h'

/-! ## Partial functions

Where functions may have no value, the extension of the input is that by the arguments alone
(`addVarsL`), whose values are, if the two variables differ, where their applications do (`DiffAt`): one of
them has no value and the other has one, or both have values that differ. -/

/-- `diffStepCheckP` of each definition, in the input extended by the arguments of those before
it. -/
def diffsCheckP (R : InputRead) : List DiffDef → Bool
  | [] => true
  | d :: ds => diffStepCheckP R d && diffsCheckP (R.addVars d.ws d.Ts) ds

/-- The variables of the definition `d`, as `Link.dw` has them. -/
def DiffDef.dw (d : DiffDef) : Option (Id × Id × List Id × Ty) :=
  match d.f, d.g with
  | .Variable f, .Variable g => some (f, g, d.ws, .FunctionType d.Ts d.U)
  | _, _ => none

/-- The definitions of `ds` that `diffStepCheckP` takes, in the input extended by the arguments of
those before them. -/
def takeDiffs (R : InputRead) : List DiffDef → List DiffDef
  | [] => []
  | d :: ds => if diffStepCheckP R d then d :: takeDiffs (R.addVars d.ws d.Ts) ds else takeDiffs R ds

theorem takeDiffs_ok : ∀ (ds : List DiffDef) (R : InputRead), diffsCheckP R (takeDiffs R ds) = true
  | [], _ => rfl
  | d :: ds, R => by
    unfold takeDiffs
    split
    · next h => simp only [diffsCheckP, h, takeDiffs_ok ds, Bool.and_self]
    · exact takeDiffs_ok ds R

/-- The definitions of the arguments of the witnesses of `r` whose definitions are steps, at the
link `L`: of each witness whose function variables are linked with variables of the input of a type of function
values. -/
def witDiffs (R : InputRead) (r : Inox.TermSteps) (L : Link) : List DiffDef :=
  if !R.extEq then [] else
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  takeDiffs R <| ((witFsOf r (dataOf r) (sigsR r) Γ).filter (·.1.fail) ++
      witTsOf r (dataOf r) (sigsR r) Γ).filterMap fun w =>
    match L.pre w.2.2.1.1, L.pre w.2.2.2.1.1 with
    | some f, some g => match R.vars.lookup f with
      | some (.FunctionType Ts U) =>
        some ⟨.Variable f, .Variable g, w.2.2.2.2.map Prod.fst, Ts, U⟩
      | _ => none
    | _, _ => none

theorem witDiffs_ok (R : InputRead) (r : Inox.TermSteps) (L : Link) :
    diffsCheckP R (witDiffs R r L) = true ∧ (witDiffs R r L = [] ∨ R.extEq = true) := by
  unfold witDiffs
  split
  · exact ⟨rfl, .inl rfl⟩
  · next h => exact ⟨takeDiffs_ok _ _, .inr (by simpa using h)⟩

/-- `L` where the arguments of the definitions `ds` are the variables of the query of the same
names, and are where the function variables of the definitions differ if they do. -/
def Link.addWits (L : Link) (ds : List DiffDef) : Link :=
  { L with
    ρ := L.ρ ++ ds.flatMap fun d => d.ws.map fun w => (w, w)
    dw := ds.filterMap DiffDef.dw }

theorem diffsOkP_of_check {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) :
    ∀ (ds : List DiffDef) {R : InputRead}, O.TypingWF R.program → IsExt R.program →
      diffsCheckP R ds = true → DiffsOkP O R ds
  | [], _, _, _, _ => trivial
  | d :: ds, R, hTW, hE, h => by
    simp only [diffsCheckP, Bool.and_eq_true] at h
    have h1 := h.1
    simp only [diffStepCheckP, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h1
    obtain ⟨hTs, hU, -, hlen, hfr, hfg⟩ := diffTy_of_check hO hEC hTW hE h1.1
    refine ⟨⟨hTs, hU, hlen, fun w hw => ?_, fun vs hs bs hbs => ?_⟩,
      diffsOkP_of_check hO hEC ds (R := R.addVars d.ws d.Ts) hTW hE h.2⟩
    · obtain ⟨h1, h2, h3, h4, -⟩ := hfr w hw
      exact ⟨h1, h2, h3, h4⟩
    · obtain ⟨-, hin⟩ := h1
      obtain ⟨n, fv, gv, h1, h2, h3, h4, h5, h6⟩ := hfg vs hs bs hbs
      refine ⟨n, fv, gv, h1, h2, h3, h4, hin.imp h5 fun hi => ?_, h6⟩
      obtain ⟨ys, hys, -⟩ := inhab_list hTW (hasValue_typed hO hTW) d.Ts
        (List.all_eq_true.mpr hi)
      rw [erase_all_id fun T hT => sh_erase (hTs T hT)] at hys
      exact ⟨ys, tcvl_tr hys⟩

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
      .Ok (bs ++ cs) ∧ ∀ p ∈ ds.filterMap DiffDef.dw, DiffAt O R.program R.total (bs ++ cs) p
  | [], _, _, _, _, _, hbs, h => by
    obtain rfl : _ = [] := h
    exact ⟨[], by simpa [InputRead.addVarsL] using hbs, fun p hp => by simp at hp⟩
  | d :: ds, R, vs, xs, bs, hc, hbs, h => by
    simp only [diffsCheckP, Bool.and_eq_true] at hc
    obtain ⟨ys, zs, rfl, hyl, ⟨n, fv, gv, hf, hg, hd⟩, hh⟩ := h
    have hc1 := hc.1
    simp only [diffStepCheckP, Bool.and_eq_true] at hc1
    replace hc1 := hc1.1
    unfold diffTyCheck at hc1
    split at hc1
    rotate_left
    · cases hc1
    next f g ef eg =>
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      beq_iff_eq] at hc1
    obtain ⟨⟨⟨⟨-, her⟩, hnd⟩, hlen⟩, hfr⟩ := hc1
    replace her := Inox.Lowered.tyEq_eq _ _ _ her
    have hb1 : bind_all ((R.addVars d.ws d.Ts).vars.map Prod.fst) (vs ++ ys) =
        .Ok (bs ++ zipBinds d.ws ys) := by
      rw [addVars_ids hlen]
      exact bind_all_append hbs (bind_all_zip hyl.symm)
    obtain ⟨cs, hcs, hds⟩ := diffsHold_at ds hc.2 hb1 hh
    refine ⟨zipBinds d.ws ys ++ cs, by simpa [InputRead.addVarsL, List.append_assoc] using hcs,
      fun p hp => ?_⟩
    simp only [List.filterMap_cons, DiffDef.dw, ef, eg, List.mem_cons] at hp
    rcases hp with rfl | hp
    · rw [ef] at hf
      rw [eg] at hg
      simp only [eval, env_vars] at hf hg
      refine ⟨fv, gv, ys, lookup_append_of_ok hf, lookup_append_of_ok hg, ?_, hd.imp_right fun h => ?_⟩
      rotate_left
      · rw [her]; exact h
      refine (forall₂_zipBinds hnd hyl.symm).imp fun w y ⟨hw, hl⟩ => ?_
      have hw' : w ∉ R.vars.map Prod.fst := by
        have := (hfr w hw).1.1.1.1.1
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

theorem addVarsL_total : ∀ (ds : List DiffDef) (R : InputRead), (R.addVarsL ds).total = R.total
  | [], _ => rfl
  | d :: ds, R => addVarsL_total ds (R.addVars d.ws d.Ts)

theorem interpsTyped_addVarsL {O : Oracle} : ∀ (ds : List DiffDef) {R : InputRead},
    InputRead.InterpsTyped O R → InputRead.InterpsTyped O (R.addVarsL ds)
  | [], _, h => h
  | d :: ds, R, h => interpsTyped_addVarsL ds (R := R.addVars d.ws d.Ts) h

theorem diffStepCheckP_interps (R : InputRead) (is : List Interpretation) (d : DiffDef) :
    diffStepCheckP { R with interps := is } d = diffStepCheckP R d := rfl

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
function variables of the definitions differ if they do, in a program that compares functions by their
values. -/
theorem no_solution_withWits {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent)
    {R : InputRead} {L : Link} {ds : List DiffDef} (hok : diffsCheckP R ds = true)
    (hE : ds = [] ∨ R.extEq = true)
    (h : ∀ (is : List Interpretation), InputRead.InterpsTyped O { R.addVarsL ds with interps := is } →
      O.TypingWF { R.addVarsL ds with interps := is }.program →
      ∀ vs, WitFIn O { R.addVarsL ds with interps := is } (L.addWits ds) vs →
        ¬ InputSolution O { R.addVarsL ds with interps := is } vs) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      O.TypingWF { R with interps := is }.program →
      ∀ vs, ¬ InputSolution O { R with interps := is } vs := by
  intro is hit hTW
  have h' := h is (by rw [← addVarsL_interps]; exact interpsTyped_addVarsL ds hit)
    (by rw [← addVarsL_interps, addVarsL_program]; exact hTW)
  rcases hE with rfl | hx
  · exact fun vs => h' vs fun bs _ p hp => by simp [Link.addWits] at hp
  rw [← addVarsL_interps] at h'
  have hc : diffsCheckP { R with interps := is } ds = true := by rw [diffsCheckP_interps]; exact hok
  have hx' : IsExt ({ R with interps := is } : InputRead).program := by
    simp [IsExt, InputRead.program, hx]
  refine no_solution_of_addVarsL hO hEC hTW hx' (diffsOkP_of_check hO hEC ds hTW hx' hc)
    fun vs xs bs hbs hh => h' _ fun bs' hbs' p hp => ?_
  obtain ⟨cs, hcs, hd⟩ := diffsHold_at ds hc hbs hh
  rw [hcs] at hbs'
  cases hbs'
  rw [addVarsL_program, addVarsL_total]
  exact hd p hp

end Inox.Joined
