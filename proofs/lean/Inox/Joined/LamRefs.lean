/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Applications
import Inox.Joined.LiftLams

/-!
# The typing of the lambdas that the query names

The constant of the query that names a lambda of the input has the code of a closure of the lambda,
or the closure that applies the code (`lamVar_of_info`). Where Inox types the function values of the
function that applies the lambda, the constant is a term of the type of these (`lamRefs`), as an
argument of a function value or an element of a value.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Eo SmtEval Smtm Inox.Fresh Inox.Extend
open Inox.TypedTerms

/-- The lambda of the input that the variable `c` of the query names, with the function that its
applications call, and whether `c` is a closure that applies the code of the lambda rather than
this code. -/
def lamInfo (L : Link) (c : Id) : Option (Bool × List Param × Expr × Id) :=
  match L.lc.lookup c with
  | some (ps, b, h) => some (false, ps, b, h)
  | none => (L.lm.lookup c).map fun (ps, b, h) => (true, ps, b, h)

/-- The variables that the lambda of `c` captures are free in it and those that the query passes. -/
def lamCapsOk (R : InputRead) (L : Link) (c : Id) (ps : List Param) (b : Expr) : Bool :=
  (lamCaps L c).all fun p => occurs_free p.1 (.Lambda ps b) && !L.ωg.any (·.2 == p.2) &&
    L.capOk R p.1

/-- The constants of the query that name lambdas, at the types of the function values that their
applications are of. -/
def lamRefs (R : InputRead) (r : TermSteps) (L : Link) : List TRef :=
  ((L.lc ++ L.lm).map (·.1)).eraseDups.filterMap fun c =>
    match lamInfo L c, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup c with
    | some (clo, ps, b, h), some A => match L.appTy R h with
      | some T => if lamCapsOk R L c ps b && L.clTyped R h then
          some ⟨[], [], .UConst (nm c) (trT (dataOf r) A), if clo then .fn h ps.length else .code h,
            erase T, A⟩
        else none
      | none => none
    | _, _ => none

theorem capData_congr {L L' : Link} {R R' : InputRead}
    (h1 : ∀ s, L'.dataKind R' s = L.dataKind R s)
    (h3 : ∀ s, L'.instTargs R' s = L.instTargs R s) (T : Ty) :
    L'.capData R' T = L.capData R T := by
  cases T with
  | RefinementType x B p => simp only [Link.capData]; exact capData_congr h1 h3 B
  | ADTType s Us => simp only [Link.capData, h1, h3]
  | _ => rfl

theorem lamCapsOk_interps (R : InputRead) (is : List Interpretation) (L : Link) (c : Id)
    (ps : List Param) (b : Expr) :
    lamCapsOk { R with interps := is } L c ps b = lamCapsOk R L c ps b := by
  have h : L.capData { R with interps := is } = L.capData R :=
    funext (capData_congr (fun _ => rfl) (fun _ => rfl))
  simp only [lamCapsOk, Link.capOk, h]
  rfl

theorem lamRefs_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    lamRefs { R with interps := is } r L = lamRefs R r L := by
  simp only [lamRefs, lamCapsOk_interps]
  rfl

section Sound
variable [FunTyping]
variable {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link} {G : Graph}

omit [FunTyping] in
/-- What the link gives of the lambda that the variable `c` of the query names: `c` has the code
of a closure of it, or the closure that applies the code, at the values that the query reads the
captured variables from. -/
theorem lamVar_of_info
    {vs : List Value} (hL : LamsLinked O R r L0 L G vs) {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs =
      .Ok bs) {c : Id} {clo : Bool} {ps : List Param} {b : Expr} {h : Id}
    (hi : lamInfo L c = some (clo, ps, b, h)) (hf : lamCapsOk R L c ps b = true) :
    LamVar (L.sig R) (codesT O R.program (linkCd O R.program)) (CodeTy O R L)
      (linkCT O (linkCd O R.program) R L) ((L.sig R).lamKind c)
      (if clo then mkClo h (Inox.Lowered.fnParams ps.length) else .IntV)
      (L.lcCode O (linkCd O R.program) R ps b h ((lamCaps L c).map Prod.fst)) bs c ps b h
      (lamCaps L c) := by
  have hf' := List.all_eq_true.mp hf
  simp only [Bool.and_eq_true, Bool.not_eq_true', and_assoc] at hf'
  unfold lamInfo at hi
  split at hi
  · next ps' b' h' hlc =>
    cases hi
    exact hL.vars bs hbs c ps b h hlc hf'
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at hi
    obtain ⟨ps', b', h', hlm, rfl, rfl, rfl, rfl⟩ := hi
    exact hL.varsFn bs hbs c _ _ _ hlm hf'

/-- The constants that name lambdas hold function values of their types. -/
theorem lamRefs_ok
    {vs : List Value} (hL : LamsLinked O R r L0 L G vs) {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs =
      .Ok bs)
    (hE : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (.Env [] bs))
    {M : SmtModel}
    (hM : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (.Env [] bs) M) :
    RefsHold (dataOf r) O R.program (L0.sig R).ctors (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L0) M (lamRefs R r L0) := by
  intro t ht
  obtain ⟨c, -, ht⟩ := List.mem_filterMap.mp ht
  split at ht
  swap
  · cases ht
  next clo ps b h A hi hA =>
  split at ht
  swap
  · cases ht
  next T hT =>
  split at ht
  swap
  · cases ht
  next hc =>
  cases ht
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hc1, hty0⟩ := hc
  obtain ⟨hcap, hi', hT', hcl, hCT⟩ : lamCapsOk R L c ps b = true ∧
      lamInfo L c = some (clo, ps, b, h) ∧ L.appTy R h = some T ∧ L.clTyped R h = true ∧
      linkCT O (linkCd O R.program) R L = linkCT O (linkCd O R.program) R L0 := by
    have key : ∀ {L' : Link}, L'.capData R = L0.capData R → lamCaps L' c = lamCaps L0 c →
        L'.ωg = L0.ωg → L'.ψ = L0.ψ → (L'.sig R).eqSorts = (L0.sig R).eqSorts → L'.τ = L0.τ →
        L'.elemData R = L0.elemData R → L'.lt = L0.lt →
        lamCapsOk R L' c ps b = lamCapsOk R L0 c ps b := by
      intro L' h1 h2 h3 h4 h5 h6 h7 h8
      simp only [lamCapsOk, Link.capOk, Link.ltTy, h1, h2, h3, h4, h5, h6, h7, h8]
    obtain ⟨Bs, rfl | rfl⟩ := hL.link
    all_goals
      refine ⟨(key ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans hc1, hi, hT, hty0, rfl⟩ <;>
        first
        | exact funext (capData_congr (fun _ => rfl) (fun _ => rfl))
        | rfl
  obtain ⟨vs, ws, B, hx, hj, hB, ⟨T', hT2, -, hty⟩, -⟩ := lamVar_of_info hL hbs hi' hcap
  rw [hT'] at hT2
  cases hT2
  rw [hCT] at hj
  have hvk : VK (L0.sig R).ctors (codesT O R.program (linkCd O R.program))
      (if clo then .fn h ps.length else .code h) (.ClosureV ps b (.Env [] vs))
      ((if clo then mkClo h (Inox.Lowered.fnParams ps.length) else .IntV)
        (L.lcCode O (linkCd O R.program) R ps b h ((lamCaps L c).map Prod.fst) ws))
      (linkCT O (linkCd O R.program) R L0) := by
    cases clo
    · exact vk_code_of hj hB
    · exact ⟨_, _, .code hj hB, rfl, Inox.Lowered.fnParams_nodup _,
        Inox.Lowered.fnParams_length _⟩
  exact ⟨[], trivial, _, _, hM _ _ hA _ hx, hE _ _ hA _ hx, ⟨hty hcl [], vk_all hvk⟩, hvk⟩

end Sound

end Inox.Joined
