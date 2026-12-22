/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.TotalCalls
import Inox.Rules.StepCalls

/-!
# The calls that have values under total functions, and their equations

Where the functions of the input are total, the applications of function values at arguments of the
types of their parameters have values (`totalApps`), and with them the calls of the functions of the
query whose bodies these are the calls of (`defCalls`), such as those that only forward to an
uninterpreted function. `totalK` alternates the two, for the calls that the script and the bodies of
the functions name (`totalCands`), and `defClauses` has the equations of the calls of functions that
it finds, under their guards.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Eo SmtEval Smtm Inox.Fresh Inox.Extend
open Inox.TypedTerms
open Inox.Rules (guardOf guardOf_sound defConds called_of_defConds clauseCalls)

/-- The equation of the function that `c` calls, to all its arguments. -/
def defEq (r : TermSteps) (c : SmtTerm) : Option Equation :=
  (funEqs r).find? fun e =>
    decide (smtHead c = .UConst (nm (sigOf e).name) ((sigOf e).toDef (dataOf r)).ty) &&
      decide ((smtArgs c).length = (sigOf e).params.length)

/-- The body of the function that `c` calls, at the arguments of `c`. -/
def defBody (r : TermSteps) (c : SmtTerm) : Option SmtTerm :=
  (defEq r c).bind fun e => match __eo_to_smt e.term with
    | .eq _ rhs => some (substSmt (bindParams e.params (smtArgs c)) rhs)
    | _ => none

/-- The calls among the terms `C` of functions of equations, each with a guard where the calls of the
function's body have values, given that those of `J` have some where their guards hold, and where the
assumptions of the body and the checks of the refinements of its result hold (`defConds`). -/
def defCalls (r : TermSteps) (J : List (SmtTerm × SmtTerm)) (C : List SmtTerm) :
    List (SmtTerm × SmtTerm) :=
  if realFreeB (dataOf r) then C.filterMap fun c => match defEq r c with
    | some e =>
      if decide (spine (smtHead c) (smtArgs c) = c) && paramsB e.params (smtArgs c) &&
          argsTyped (dataOf r) (smtArgs c) ((sigOf e).params.map Prod.snd) then
        let G := defConds (dataOf r) (sigsR r) J e (smtArgs c)
        if G.contains (.Boolean true) then none else some (guardOf G, c)
      else none
    | none => none
  else []

/-- The terms `C`, and the calls that `keep` accepts of the bodies of the functions that they call,
`n` times over. -/
def bodyCands (r : TermSteps) (keep : SmtTerm → Bool) : Nat → List SmtTerm → List SmtTerm
  | 0, C => C
  | n + 1, C => bodyCands r keep n
    (C ++ (C.filterMap (defBody r)).flatMap fun b => (appTerms b).filter keep).eraseDups

/-- The calls whose values `totalK` looks for: those of the clauses of the steps and of the facts,
and of the bodies of the functions that they call. -/
def totalCands (R : InputRead) (r : TermSteps) (L : Link) : List SmtTerm :=
  let keep := fun c => appCall R r L c || (defEq r c).isSome
  bodyCands r keep 2 ((clauseCalls r keep).map Prod.snd).eraseDups

/-- The calls among `C` that have values under total functions, given that those of `J` and `K` have
some, after `K`: the applications of function values, and the calls of the functions whose bodies have
values with them, `n` times over. -/
def totalIter (R : InputRead) (r : TermSteps) (L : Link) (Ca Cd : List SmtTerm)
    (J : List (SmtTerm × SmtTerm)) :
    Nat → List (SmtTerm × SmtTerm) → List (SmtTerm × SmtTerm)
  | 0, K => K
  | n + 1, K =>
    let A := (totalApps R r L Ca (J ++ K)).filter fun q => !(J ++ K).contains q
    if A.isEmpty then K else
      let K1 := K ++ A
      let B := (defCalls r (J ++ K1) Cd).filter fun q => !(J ++ K1).contains q
      totalIter R r L Ca Cd J n (K1 ++ B)

/-- The calls that have values under total functions, each with a guard, other than those of `J`. -/
def totalK (R : InputRead) (r : TermSteps) (L : Link) (J : List (SmtTerm × SmtTerm)) :
    List (SmtTerm × SmtTerm) :=
  if R.total then
    let C := totalCands R r L
    totalIter R r L (C.filter (appCall R r L)) (C.filter fun c => (defEq r c).isSome) J 3 []
  else []

/-- The equations of the calls of functions of `K`, under their guards, where the calls of `J` have
values under theirs. -/
def defClauses (r : TermSteps) (J K : List (SmtTerm × SmtTerm)) : List SmtTerm :=
  K.filterMap fun (g, c) => (defBody r c).bind fun b =>
    if guardedEq0 (Inox.Rules.pathsI r).eqs J g c b then some (.imp g (.eq c b)) else none

theorem totalIter_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (Ca Cd : List SmtTerm) (J : List (SmtTerm × SmtTerm)) : ∀ (n : Nat) (K : _),
    totalIter { R with interps := is } r L Ca Cd J n K = totalIter R r L Ca Cd J n K
  | 0, _ => rfl
  | n + 1, K => by simp only [totalIter, totalApps_interps, totalIter_interps R is r L Ca Cd J n]

theorem totalK_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (J : List (SmtTerm × SmtTerm)) :
    totalK { R with interps := is } r L J = totalK R r L J := by
  simp only [totalK, totalIter_interps, totalCands, appCall_interps]

section Sound
variable [FunTyping]
variable {G : Graph} {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {P : Program}

/-- The calls of `defCalls` have values where their guards hold. -/
theorem inv_defCalls (hO : O.Sound) (hty : LogosTyping) (hF : FoData (dataOf r))
    (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) P)
    (hE : ∀ e ∈ funEqs r, EqBody G P (dataOf r) (sigsR r) e) {M : SmtModel} (hw : model_wf M)
    (hC : ∀ n, CallsOk G O P (dataOf r) (sigsR r) n M) {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O P (dataOf r) (sigsR r) M J) (C : List SmtTerm) :
    Inv G O P (dataOf r) (sigsR r) M (defCalls r J C) := by
  rintro ⟨g, c⟩ hq hg
  unfold defCalls at hq
  split at hq
  swap
  · cases hq
  next hrf =>
  obtain ⟨c', -, hq⟩ := List.mem_filterMap.mp hq
  split at hq
  swap
  · cases hq
  next e he =>
  split at hq
  swap
  · cases hq
  next hc =>
  simp only at hq
  split at hq
  · cases hq
  cases hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hsp, hpar⟩, hat⟩ := hc
  have hh := List.find?_some he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  have heb := hE e (List.mem_of_find?_eq_some he)
  obtain ⟨vs, hus, hvs⟩ := argsTyped_ok hty hS.data hrf hw hat (hS.params _ heb.1)
  rcases called_of_defConds hO hty hF hS hP hw hC hJ heb hpar hvs hus with ⟨x, hx, h⟩ | h
  · exact absurd h (guardOf_sound hg x hx)
  · rwa [← hh.1, hsp] at h

/-- The equations of `defClauses` hold. -/
theorem defClauses_hold (hO : O.Sound) (hty : LogosTyping)
    (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) P)
    {Γ : List (Id × Ty)} {env : Env} {M : SmtModel}
    (hC : Ctx G O P (dataOf r) (sigsR r) Γ env (Inox.Rules.pathsI r) M)
    {J : List (SmtTerm × SmtTerm)} (hJ : Inv G O P (dataOf r) (sigsR r) M J)
    (K : List (SmtTerm × SmtTerm)) :
    ∀ c ∈ defClauses r J K, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  obtain ⟨⟨g, c'⟩, -, h⟩ := List.mem_filterMap.mp hc
  obtain ⟨b, -, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · next hg => cases h; exact guardedEq0_sound hO hty hS hP hC hJ hg
  · cases h

/-- The calls of `totalK` have values where their guards hold. -/
theorem inv_totalK (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF R.program)
    (hty : LogosTyping) (hsrc : sourceCheck r = true)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    (hE : ∀ e ∈ funEqs r, EqBody G (linkProgram R r L) (dataOf r) (sigsR r) e)
    {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph G (dataOf r) O R.program (L.sig R).ctors
      (codesT O R.program (linkCd O R.program)) L.tys)
    (hL : LinkTruth O R r L G)
    (hV : QueryTyped (dataOf r) O R.program (L.sig R).ctors
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env
      (qVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)) R.query)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    (hsat : Inox.Satisfies M (Inox.Extend.extend r.base r.fresh))
    {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M J) :
    Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M (J ++ totalK R r L J) := by
  have hFo := foData_of_source hsrc
  have hsrc' := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc'
  have hS := sigOk_of_check (dataOk_of_check hsrc'.1.1.1.1) hFo hsrc'.1.1.1.2
  have hf : ∀ {K : List (SmtTerm × SmtTerm)} (p : _ → Bool),
      Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M K →
        Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M (K.filter p) :=
    fun p h q hq => h q (List.mem_filter.mp hq).1
  have hiter : ∀ (Ca Cd : List SmtTerm) (n : Nat) (K : List (SmtTerm × SmtTerm)),
      Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M (J ++ K) →
        Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M (J ++ totalIter R r L Ca Cd J n K) := by
    intro Ca Cd n
    induction n with
    | zero => exact fun _ h => h
    | succ n ih =>
      intro K hK
      simp only [totalIter]
      split
      · exact hK
      refine ih _ ?_
      have hA := inv_append hK
        (hf (fun q => !(J ++ K).contains q) (inv_totalApps hO hRsp hTW hty hsrc hP hG hL hV hM hsat hK Ca))
      rw [List.append_assoc] at hA
      rw [← List.append_assoc]
      exact inv_append hA (hf _ (inv_defCalls hO hty hFo hS hP hE hsat.1 hM.1 hA Cd))
  unfold totalK
  split
  · exact hiter _ _ _ _ (by rwa [List.append_nil])
  · rwa [List.append_nil]

end Sound

end Inox.Joined
