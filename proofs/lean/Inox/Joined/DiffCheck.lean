/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.DiffInput
import Inox.Joined.WitVals
import Inox.Joined.Link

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
of `Sh`, without refinements of their results, that the input says differ; the variables `ws`
are distinct, one for each parameter, and fresh. -/
def diffStepCheck (R : InputRead) (d : DiffDef) : Bool :=
  match d.f, d.g with
  | .Variable f, .Variable g =>
    (match R.vars.lookup f, R.vars.lookup g with
      | some T, some T' => tyEq 100 T (.FunctionType d.Ts d.U) && tyEq 100 T' (.FunctionType d.Ts d.U)
      | _, _ => false) &&
    (R.funTys.lookup f).isNone && (R.funTys.lookup g).isNone && neqIn R f g &&
    d.Ts.all (shB R.program) && shB R.program d.U &&
    tyEq 100 (erase (.FunctionType d.Ts d.U)) (.FunctionType d.Ts d.U) &&
    decide d.ws.Nodup && d.ws.length == d.Ts.length &&
    d.ws.all fun w => !(R.vars.map Prod.fst).contains w && (R.funTys.lookup w).isNone &&
      R.query.all (fun q => !occurs_free w q) &&
      R.vars.all (fun p => !occurs_free_type w (R.tyOf p.1 p.2)) && w != f && w != g
  | _, _ => false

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

theorem diffStep_of_check {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) {R : InputRead}
    (hTW : O.TypingWF R.program) (hE : IsExt R.program) {d : DiffDef}
    (h : diffStepCheck R d = true) : DiffStep O R d := by
  obtain ⟨f, g, ws, Ts, U⟩ := d
  unfold diffStepCheck at h
  split at h
  rotate_left
  · cases h
  next f' g' hf hg =>
  simp only at hf hg
  subst hf hg
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
    decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hty, hff⟩, hfg⟩, hne⟩, hTs⟩, hU⟩, herase⟩, hnd⟩, hlen⟩, hfr⟩ := h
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
  refine ⟨1, fv, gv, by simp [eval, env_vars, hfl], by simp [eval, env_vars, hgl], hfE, hgE, ?_,
    hfT, hgT⟩
  -- they differ, as the input says
  simp only [neqIn, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at hne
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

end Inox.Joined
