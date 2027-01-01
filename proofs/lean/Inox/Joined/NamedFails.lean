/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.NamedExists
public import Inox.Joined.UnfoldProp
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Variables for the counterexamples of quantifiers

The query may have a variable for the truth of a quantifier of a constraint, as for that of `∀ n. k(x => x + n) != k(x => n + x)` in
`(∀ n. …) ∨ c < 0`. It then has a constant at which the body fails where the quantifier doesn't hold, which the lambdas of
that instance capture, and its steps may compare these lambdas. The input is then read with this constant as a
variable (`InputRead.failed`), and with a constraint more: the quantifier holds, or its body fails at the variable
(`failOf`). A solution of the input gives one of this input (`inputSolution_failed`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered

variable [ByResults]

/-- The quantifier `e` with the names that `failName` gives its parameters. -/
def failsAt : Expr → Expr
  | .Forall ps b => .Forall (ps.map fun | .Param x T => .Param (failName x) T)
      (renVars 1000 (fun z => if (param_ids ps).contains z then failName z else z) b)
  | e => e

/-- Whether the quantifier `e` holds or fails where the constraints hold, as these do (`dets`), or anyway (`decided`). -/
def InputRead.answers (R : InputRead) (e : Expr) : Bool :=
  (R.query.flatMap (Inox.Joined.dets 1000 (some true))).any (exprEq 1000 e) || R.decided e

omit [ByResults] in
theorem answers_ok {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) {R : InputRead}
    [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) {vs : List Value} (hsol : InputSolution O R vs)
    {bs : List Binding} (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {e : Expr} (h : R.answers e = true) :
    ∃ c m, ftruth noGraph O R.program m (.Env [] bs) e = .Ok c := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · obtain ⟨e0, he0, hee⟩ := List.any_eq_true.mp h
    cases exprEq_eq _ _ _ hee
    obtain ⟨q, hq, hd⟩ := List.mem_flatMap.mp he0
    obtain ⟨-, bs', hbs', hqs⟩ := hsol
    cases hbs.symm.trans hbs'
    obtain ⟨f1, hf1⟩ := hqs q hq
    obtain ⟨c, hc⟩ := dets_spec hO Inox.FLocal.asmC_local 1000 (some true) q true (fun c hc => by cases hc; rfl) hf1 e hd
    exact ⟨c, f1, hc⟩
  · exact decided_ok hO hRsp hTW hsol hbs h

/-- The quantifiers of the constraints whose bodies have lambdas. -/
def InputRead.failQuants (R : InputRead) : List Expr :=
  ((R.query.flatMap (propQs 1000)).filter fun
    | .Forall _ b => !(lamsIn 1000 b).isEmpty
    | _ => false).foldl (fun acc e => if acc.any (exprEq 1000 · e) then acc else acc ++ [e]) []

/-- The input `R` with variables for where the body of the quantifier `e` fails, if it does, and with the constraint that says so,
if they can be ones of the input (`posOk`). -/
def InputRead.addFail (R : InputRead) (e : Expr) : InputRead :=
  match failsAt e with
  | .Forall ps b =>
    if posOk R ps b && R.answers e && sameBound e (.Forall ps b) &&
        (param_ids ps).all (fun w => !occurs_free w e) then
      { R.addVars (param_ids ps) (param_types ps) with
        query := R.query ++ [.PropOr [e, .PropNot b, .BooleanLiteral false]] }
    else R
  | _ => R

/-- `InputRead.addFail` of each of `es`. -/
def InputRead.addFails (R : InputRead) (es : List Expr) : InputRead := es.foldl InputRead.addFail R

/-- A solution of the input extends to one of the input with the variables for where the body of a quantifier fails. -/
theorem inputSolution_addFail {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) {R : InputRead}
    [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) (hR : ByResults.on → ResTold O R.program)
    (e : Expr) {vs : List Value} (hsol : InputSolution O R vs) :
    (R.addFail e).program = R.program ∧ ∃ xs, InputSolution O (R.addFail e) (vs ++ xs) := by
  unfold InputRead.addFail
  split
  swap
  · exact ⟨rfl, [], by simpa using hsol⟩
  next ps b _ =>
  split
  swap
  · exact ⟨rfl, [], by simpa using hsol⟩
  next hok =>
  refine ⟨rfl, ?_⟩
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hok, hdet⟩, hsame⟩, hne⟩ := hok
  simp only [posOk, Bool.and_eq_true] at hok
  obtain ⟨⟨hok, hval⟩, -⟩ := hok
  simp only [negOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hok hne
  obtain ⟨⟨-, hTs⟩, hfr⟩ := hok
  have hfr : FreshFor R (param_ids ps) := fun w hw =>
    ⟨by simpa using (hfr w hw).1.1.1, (hfr w hw).1.1.2, (hfr w hw).1.2, (hfr w hw).2⟩
  obtain ⟨-, bs, hbs, hqs⟩ := id hsol
  have he : ∀ T ∈ param_types ps, erase T = T := fun T hT => inTy_erase (hTs T hT).1
  have hc : capture (.Env [] bs) (.Forall ps (.BooleanLiteral true)) =
      .Env [] (env_vars (capture (.Env [] bs) (.Forall ps (.BooleanLiteral true)))) := by
    simp [capture, env_vars]
  have hlen : (param_ids ps).length = (param_types ps).length := by
    clear * -
    induction ps with
    | nil => rfl
    | cons p ps ih => cases p; simp [param_ids, param_types, ih]
  -- the quantifier holds or fails
  obtain ⟨c, f1, hc0⟩ := answers_ok hO hRsp hTW hsol hbs hdet
  -- the values, at which the body fails if the quantifier does
  obtain ⟨xs, hxs, m1, hm1⟩ : ∃ xs, O.have_types R.program (.Env [] []) xs (param_types ps) = true ∧ ∃ m1,
      c = true ∨ ftruth noGraph O R.program m1 (extEnv (.Env [] bs) ps xs) b = .Ok false := by
    cases c
    · obtain ⟨m, hf⟩ := matchCheck_truth (t := e) (t' := .Forall ps b) (n := f1) hO hRsp hTW
        (by
          have h0 : alphaLets [] e (.Forall ps b) = true := by unfold alphaLets; exact Bool.or_eq_true_iff.mpr (.inl hsame)
          simp only [matchCheck, h0, Bool.true_or])
        hc0
      obtain ⟨xs, hxs, m1, hm1⟩ := forall_false hO hf
      rw [hc] at hxs
      exact ⟨xs, params_closed hO hTW he hxs, m1, .inr (finst_ok hm1).1⟩
    · obtain ⟨xs, hxs⟩ := typeHasValue_typed hO hTW (fun h => InterpsOk.noOpaque (O := O) (R := R) h) (List.all_eq_true.mp hval)
      exact ⟨xs, hxs, 0, .inl rfl⟩
  have hxl : (param_ids ps).length = xs.length :=
    hlen.trans ((Inox.Lowered.have_types_iff hO hTW).1 hxs).length_eq.symm
  obtain ⟨⟨h1, bs', hbs', hq'⟩, hb'⟩ :=
    inputSolution_addVars hO hTW hR hsol (fun T hT => (hTs T hT).1) hlen hxs hfr hbs
  cases hbs'.symm.trans hb'
  have hbf : ∀ m, ftruth noGraph O R.program m (.Env [] (bs ++ zipBinds (param_ids ps) xs)) b =
      ftruth noGraph O R.program m (extEnv (.Env [] bs) ps xs) b := fun m => by
    rw [show extEnv (.Env [] bs) ps xs = .Env [] (append_env (zipBinds (param_ids ps) xs) bs) by
      simp [extEnv, bind_all_zip hxl]]
    refine ((Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).2 b (Nat.lt_succ_self _) m [] _ _ fun z _ => ?_).symm
    rw [append_env_eq]
    by_cases hz : z ∈ param_ids ps
    · obtain ⟨v, hv⟩ := lookup_bind_all_mem (bind_all_zip hxl) z hz
      have hn : z ∉ R.vars.map Prod.fst := (hfr z hz).1
      rw [lookup_append_of_ok hv, lookup_append_of_ne (keys_bind_all hbs z hn), hv]
    · rw [lookup_append_fresh hbs (lookup_zipBinds_not hz), lookup_append_of_ne (keys_bind_all (bind_all_zip hxl) z hz)]
  have htf : ∀ m, ftruth noGraph O R.program m (.Env [] (bs ++ zipBinds (param_ids ps) xs)) e =
      ftruth noGraph O R.program m (.Env [] bs) e := fun m => by
    refine (Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).2 _ (Nat.lt_succ_self _) m [] _ _ fun z hz => ?_
    exact lookup_append_fresh hbs (lookup_zipBinds_not fun hm => by rw [hne z hm] at hz; cases hz)
  refine ⟨xs, h1, _, hb', fun q hqm => ?_⟩
  rcases List.mem_append.mp hqm with hqm | hqm
  · exact hq' q hqm
  · cases List.mem_singleton.mp hqm
    have up := fun {r n} (hn : n ≤ max f1 m1) {e : Expr} {E : Env} (h : ftruth noGraph O R.program n E e = .Ok r) =>
      (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) hn _ _).ok h
    have h2 := up (le_max_left f1 m1) ((htf f1).trans hc0)
    refine ⟨max f1 m1, ?_⟩
    show ftruth noGraph O R.program (max f1 m1) (.Env [] (bs ++ zipBinds (param_ids ps) xs)) _ = .Ok true
    rw [ftruthA, ftruth_anyA, h2]
    cases c
    · have h3 := up (le_max_right f1 m1) ((hbf m1).trans (hm1.resolve_left (by simp)))
      simp only [Bool.false_eq_true, dite_false]
      rw [ftruth_anyA, propNot_ok h3]
      rfl
    · rfl

theorem addFail_vars (R : InputRead) (e : Expr) :
    ∃ qs ws, R.addFail e = { R with query := qs, vars := R.vars ++ ws } := by
  unfold InputRead.addFail
  split
  · split
    · exact ⟨_, _, rfl⟩
    · exact ⟨R.query, [], by simp⟩
  · exact ⟨R.query, [], by simp⟩

theorem addFails_vars : ∀ (es : List Expr) (R : InputRead),
    ∃ qs ws, R.addFails es = { R with query := qs, vars := R.vars ++ ws }
  | [], R => ⟨R.query, [], by simp [InputRead.addFails]⟩
  | e :: es, R => by
    obtain ⟨qs, ws, h⟩ := addFail_vars R e
    obtain ⟨qs', ws', h'⟩ := addFails_vars es (R.addFail e)
    exact ⟨qs', ws ++ ws', by
      show (R.addFail e).addFails es = _
      rw [h', h]; simp⟩

theorem addFail_interps (is : List Interpretation) (R : InputRead) (e : Expr) :
    ({ R with interps := is } : InputRead).addFail e = { R.addFail e with interps := is } := by
  unfold InputRead.addFail
  split
  · next ps b _ =>
    have h : posOk { R with interps := is } ps b = posOk R ps b := rfl
    have h' : ({ R with interps := is } : InputRead).answers e = R.answers e := by
      unfold InputRead.answers; rw [decided_interps]
    simp only [h, h']
    split <;> rfl
  · rfl

theorem addFails_interps (is : List Interpretation) : ∀ (es : List Expr) (R : InputRead),
    ({ R with interps := is } : InputRead).addFails es = { R.addFails es with interps := is }
  | [], _ => rfl
  | e :: es, R => by
    show (({ R with interps := is } : InputRead).addFail e).addFails es = _
    rw [addFail_interps]
    exact addFails_interps is es (R.addFail e)

theorem inputSolution_addFails {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) : ∀ (es : List Expr) {R : InputRead}
    [KeepsAdmitted O R.program] [InterpsOk O R], O.TypingWF R.program → (ByResults.on → ResTold O R.program) →
    ∀ {vs : List Value}, InputSolution O R vs → ∃ xs, InputSolution O (R.addFails es) (vs ++ xs)
  | [], _, _, _, _, _, _, h => ⟨[], by simpa [InputRead.addFails] using h⟩
  | e :: es, R, hK, hI, hTW, hR, vs, h => by
    obtain ⟨hP, xs, hx⟩ := inputSolution_addFail hO hRsp hTW hR e h
    have : KeepsAdmitted O (R.addFail e).program := hP ▸ hK
    have : InterpsOk O (R.addFail e) := by
      obtain ⟨qs, ws, h⟩ := addFail_vars R e
      rw [h]
      exact ⟨hI.typed, hI.fit, hI.noOpaque, hI.lams⟩
    obtain ⟨ys, hy⟩ := inputSolution_addFails hO hRsp es (hP ▸ hTW) (hP ▸ hR) hx
    exact ⟨xs ++ ys, by rw [← List.append_assoc]; exact hy⟩

/-- The input `R` with the variables of `InputRead.opened`, and those for where the bodies of its quantifiers fail. -/
def InputRead.failed (R : InputRead) : InputRead := R.opened.addFails R.opened.failQuants

/-- The variables of `InputRead.failed` change only the variables, at their end, and the constraints. -/
theorem failed_shape (R : InputRead) : ∃ qs ws, R.failed = { R with query := qs, vars := R.vars ++ ws } := by
  obtain ⟨qs, ws, h⟩ := opened_shape R
  obtain ⟨qs', ws', h'⟩ := addFails_vars R.opened.failQuants R.opened
  exact ⟨qs', ws ++ ws', by unfold InputRead.failed; rw [h', h]; simp⟩

theorem failed_interps (R : InputRead) (is : List Interpretation) :
    ({ R with interps := is } : InputRead).failed = { R.failed with interps := is } := by
  unfold InputRead.failed
  rw [opened_interps]
  exact addFails_interps is R.opened.failQuants R.opened

/-- A solution of the input extends to one of the input that has variables for where its quantifiers fail. -/
theorem inputSolution_failed {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) {R : InputRead}
    [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) (hR : ByResults.on → ResTold O R.program)
    {vs : List Value} (h : InputSolution O R vs) : ∃ xs, InputSolution O R.failed (vs ++ xs) := by
  obtain ⟨xs, hx⟩ := inputSolution_opened hO hEC hRsp hTW hR h
  obtain ⟨qs, ws, hsh⟩ := opened_shape R
  have hP : R.opened.program = R.program := by rw [hsh]; rfl
  have : KeepsAdmitted O R.opened.program := hP ▸ ‹KeepsAdmitted O R.program›
  have : InterpsOk O R.opened := by
    rw [hsh]
    exact ⟨InterpsOk.typed (O := O) (R := R), InterpsOk.fit O (R := R), InterpsOk.noOpaque (R := R),
      InterpsOk.lams (R := R)⟩
  obtain ⟨ys, hy⟩ := inputSolution_addFails hO hRsp R.opened.failQuants (hP ▸ hTW) (hP ▸ hR) hx
  exact ⟨xs ++ ys, by rw [← List.append_assoc]; exact hy⟩

end Inox.Joined
