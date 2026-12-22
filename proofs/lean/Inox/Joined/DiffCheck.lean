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

end Inox.Joined
