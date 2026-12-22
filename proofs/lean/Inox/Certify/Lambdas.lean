/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.LamFails
import Inox.Rules.LamRule

/-!
# The lambdas of the query of a certificate

The query names the lambdas of the input by constants, and states the applications of each by an
equation (`lamEqs`). The link reads such a constant as the code of the closures of a lambda of the
input (`Link.lc`), or as the closure that applies this code (`Link.lm`). `lamCodesOf` are those of
these equations whose body is the lowering of the body of the lambda, as the check of the link
decides it. In the graph of the link their applications run the body of the equation
(`lamCodes_run`), and two that come from one lambda of the input and capture the same variables have
one code (`lamCodes_same`), so the rules about lambdas hold of them (`Inox.Rules.lamRule`).

The parameters, the results and the captured variables are of any types that the link reads.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Logos
open Inox Inox.Bridge Inox.Joined Inox.Lowered Inox.Rules Inox.Model Inox.Semantics
open Inox.Extend

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-- The lambda of the input that the variable `c` of the query names, with the function that its
applications call, and whether `c` is a closure that applies the code of the lambda rather than
this code. -/
def lamInfo (L : Link) (c : Id) : Option (Bool × List Param × Expr × Id) :=
  match L.lc.lookup c with
  | some (ps, b, h) => some (false, ps, b, h)
  | none => (L.lm.lookup c).map fun (ps, b, h) => (true, ps, b, h)

/-- The variables of the input that the lambda that `c` names captures, with those of the query. -/
def lamCaps (L : Link) (c : Id) : List (Id × Id) := (L.la.lookup c).getD []

/-- The kinds of the variables that the lambda that `c` names captures, as the query passes their
values: integers where `c` is a closure, and otherwise those of the link (`LSig.lamKind`). -/
def lamCapKind (S : LSig) (clo : Bool) (c : Id) : Id → LK :=
  if clo then fun _ => .int else S.lamKind c

/-- The variables that a lambda captures, with their kinds `kd`. -/
def lamCapCtx (kd : Id → LK) (as : List (Id × Id)) : Id → Option (Expr × LK) := fun z =>
  (as.lookup z).map fun y => (.Variable y, kd z)

/-- The lambda of the equation `e`, whose code is the variable `c` of the query of type `C`. -/
def lamCodeOf (D : List Data) (Γ : List (Id × Ty)) (e : Equation) (c : Id) (C : Ty) : LamCode where
  guard := .Boolean true
  ctx := Γ
  caps := []
  code := .UConst (nm c) (trT D C)
  eq := e

/-- Whether the body `b` of the lambda of the parameters `ps`, whose applications `h` calls, is
lowered to that of the equation `e`, whose parameters after the code are `xs` (`LamLow`). -/
def lamLowB (R : InputRead) (L : Link) (D : List Data) (e : Equation) (kd : Id → LK) (h : Id)
    (ps : List Param) (b : Expr) (as : List (Id × Id)) (xs : List (Id × Ty)) : Bool :=
  match L.appTy R h, (L.sig R).apps h with
  | some (.FunctionType _ U), some (ks, k) =>
    argKindsB (plainDatas D) ks (xs.map Prod.snd) &&
    (plainDatas D).all (plainData D (plainDatas D)) && decide (xs.map Prod.fst).Nodup &&
    as.all (fun p => decide (p.2 ∉ xs.map Prod.fst)) &&
    lowersCheck (L.sig R) 1000 (lamBodyCtx (lamCapCtx kd as) (param_ids ps) (xs.map Prod.fst) ks)
      b (Inox.Bridge.bodyOf e) k &&
    detK (L.sig R).eqSorts k &&
    ((k matches .code _) || foTy (pSs R.program) (foSorts (pCs R.program) (pSs R.program)) (erase U) &&
      eqTyCheck D (sigOf e).ret)
  | _, _ => false

/-- Whether the lambda of the equation `e` is one of the input that the link `L` relates to it. -/
def lamOkB (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (e : Equation) : Bool :=
  match (sigOf e).params with
  | (c, C) :: xs => match lamInfo L c with
    | some (clo, ps, b, h) =>
      (match Γ.lookup c with | some C' => tyBeq C' C | none => false) &&
      (lamCaps L c).all (fun p => occurs_free p.1 (.Lambda ps b) && !L.ωg.any (·.2 == p.2) &&
        (if clo then (L.lt.lookup p.1).isNone else L.capOk R p.1)) &&
      lamLowB R L D e (lamCapKind (L.sig R) clo c) h ps b (lamCaps L c) xs &&
      (if clo then
        (match C with | .FunctionType As _ => tysBeq (xs.map Prod.snd) As | _ => false) &&
          S.all fun s => !decide (s.name = (sigOf e).name) || s.app
      else (C matches .IntegerType) && decide ((sigOf e).name = h))
    | none => false
  | [] => false

/-- The lambda of the equation `e`, whose code is its first parameter. -/
def lamCode? (D : List Data) (Γ : List (Id × Ty)) (e : Equation) : Option LamCode :=
  match (sigOf e).params with
  | (c, C) :: _ => some (lamCodeOf D Γ e c C)
  | [] => none

/-- The equations of the applications of the lambdas of the certificate, whose bodies read the
variables of the query as variables, and not as calls of functions of no parameters
(`globalsOf`). -/
def lamEqs (r : TermSteps) : List Equation :=
  r.lambdas.map fun e => { e with locals :=
    (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst }

/-- The lambdas of the query that come from lambdas of the input, whether the link lowers the
refinements of the results of uninterpreted functions or not. -/
def lamCodesOf (R : InputRead) (r : TermSteps) (L0 : Link) : List LamCode :=
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  ((lamEqs r).filter fun e => lamOkB R { L0 with ur := [] } (dataOf r) (sigsR r) Γ e &&
    lamOkB R (L0.withRefs R r) (dataOf r) (sigsR r) Γ e).filterMap (lamCode? (dataOf r) Γ)

/-- The functions of the input without type parameters, with their parameters and bodies. -/
def srcFun (R : InputRead) (f : Id) : Option (List Id × Expr) :=
  match lookup_fun R.funs f with
  | .Ok (.FunDef _ [] ps _ _ b) => some (ps, b)
  | _ => none

/-- The functions of the query, with their parameters and bodies, which check the refinements of
their results. -/
def qryFun (r : TermSteps) (g : Id) : Option (List Id × Expr) :=
  ((funEqs r).find? fun e => decide ((sigOf e).name = g)).map fun e =>
    ((sigOf e).params.map Prod.fst,
      Inox.Bridge.wrapRefs (Inox.Bridge.refsOf e) (Inox.Bridge.bodyOf e))

/-- Whether the applications of the lambda of the equation `e`, whose code is a closure, fail
exactly where its body does (`failsAs_of_clo`): the body has a value only where that of the lambda
of the input has one. -/
def lamFailOkB (R : InputRead) (r : TermSteps) (L : Link) (e : Equation) : Bool :=
  match (sigOf e).params with
  | (c, _) :: xs => match lamInfo L c with
    | some (true, ps, b, h) => match (L.sig R).apps h with
      | some (ks, _) => appReflB R L h &&
        lamArgsB (dataOf r) (L.sig R).ctors (L.sig R).kinds (L.κ.map Prod.fst) ks
          (xs.map Prod.snd) &&
        decide (ps.length = xs.length) &&
        reflB (L.sig R) (appReflB R L) (srcFun R) (qryFun r) 1000
          (lamBodyCtx (lamCapCtx (lamCapKind (L.sig R) true c) (lamCaps L c)) (param_ids ps) (xs.map Prod.fst) ks) b
          (Inox.Bridge.bodyOf e)
      | none => false
    | _ => false
  | [] => false

/-- The lambdas of `lamCodesOf` whose applications fail exactly where their bodies do. -/
def lamFailsOf (R : InputRead) (r : TermSteps) (L0 : Link) : List LamCode :=
  (lamCodesOf R r L0).filter fun q =>
    lamFailOkB R r { L0 with ur := [] } q.eq && lamFailOkB R r (L0.withRefs R r) q.eq

/-- The variable of the query that is the code of the lambda of `q`. -/
def LamCode.codeVar (q : LamCode) : Id := (((sigOf q.eq).params.map Prod.fst).head?).getD ""

/-- Whether the lambdas of `q1` and `q2` come from one lambda of the input, whose captured variables
the query reads from the same variables. -/
def lamPairB (L : Link) (q1 q2 : LamCode) : Bool :=
  (match lamInfo L (LamCode.codeVar q1), lamInfo L (LamCode.codeVar q2) with
    | some (c1, ps1, b1, h1), some (c2, ps2, b2, h2) => c1 == c2 && h1 == h2 &&
      exprBeq (.Lambda ps1 b1) (.Lambda ps2 b2)
    | _, _ => false) &&
  decide (lamCaps L (LamCode.codeVar q1) = lamCaps L (LamCode.codeVar q2))

section
variable [inst : Inox.Bridge.FunTyping]

theorem lamLow_of_B {R : InputRead} {L : Link} {D : List Data} (hD : DataOk D) {q : LamCode} {kd : Id → LK} {h : Id}
    {ps : List Param} {b : Expr} {as : List (Id × Id)} {c : Id × Ty} {xs : List (Id × Ty)}
    (hpar : (sigOf q.eq).params = c :: xs)
    (hb : lamLowB R L D q.eq kd h ps b as xs = true) :
    ∃ Ts U ks k, LamLow R L D q h ps b (lamCapCtx kd as) xs Ts U ks k := by
  unfold lamLowB at hb
  split at hb
  swap
  · cases hb
  next Ts U ks k hT hA =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hb
  obtain ⟨⟨⟨⟨⟨⟨h1, hp⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hb
  refine ⟨Ts, U, ks, k, by rw [hpar]; rfl, hT, hA, h1, List.all_eq_true.mpr hp, h2, ?_, (lowers_sound _ _).1 _ _ _ _ h4, h5, ?_⟩
  · intro z e k' _ hz
    simp only [lamCapCtx, Option.map_eq_some_iff, Prod.mk.injEq] at hz
    obtain ⟨y, hy, rfl, -⟩ := hz
    exact ⟨y, rfl, h3 _ (Inox.Lowered.mem_of_lookup hy)⟩
  · rcases Bool.or_eq_true_iff.mp h6 with h6 | h6
    · left
      cases k <;> simp at h6
      exact ⟨_, rfl⟩
    · rw [Bool.and_eq_true] at h6
      exact .inr ⟨h6.1, eqTy_of_check hD h6.2⟩

/-- The variables that a closure of a lambda captures have their values in the query. -/
theorem envOk_caps {G : Graph} {O : Oracle} {P : Program} {S : LSig} {C : Inox.Lowered.Codes}
    {Cd : Id → Value → Prop} {CT : DCodes} {kd : Id → LK} {as : List (Id × Id)}
    {vs bs : List Binding} {ws : List Value}
    (h : List.Forall₂ (fun p v => ∃ w, lookup_var vs p.1 = .Ok w ∧ lookup_var bs p.2 = .Ok v ∧
      CapVal S C Cd CT kd p.1 w v) as ws) :
    EnvOk G O P S.ctors C S.kinds Cd 1 (lamCapCtx kd as) (.Env [] vs) (.Env [] bs) CT := by
  intro z e k hz
  simp only [lamCapCtx, Option.map_eq_some_iff, Prod.mk.injEq] at hz
  obtain ⟨y, hy, rfl, rfl⟩ := hz
  obtain ⟨v, -, w, h1, h2, h3⟩ : ∃ v, v ∈ ws ∧ ∃ w, lookup_var vs z = .Ok w ∧
      lookup_var bs y = .Ok v ∧
      CapVal S C Cd CT kd z w v := by
    have hm := Inox.Lowered.mem_of_lookup hy
    clear hy
    induction h with
    | nil => cases hm
    | cons h _ ih =>
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨_, List.mem_cons_self, h⟩
      · obtain ⟨v, hv, h⟩ := ih hm
        exact ⟨v, List.mem_cons_of_mem _ hv, h⟩
  exact ⟨w, h1, h3.1, v, h3.2, fun f hf => by rw [fevalA]; exact h2⟩

/-- What the link gives of the lambda that the variable `c` of the query names: `c` has the code
of a closure of it, or the closure that applies the code, at the values that the query reads the
captured variables from. -/
theorem lamVar_of_info {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link} {G : Graph}
    {vs : List Value} (hL : LamsLinked O R r L0 L G vs) {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs =
      .Ok bs) {c : Id} {clo : Bool} {ps : List Param} {b : Expr} {h : Id}
    (hi : lamInfo L c = some (clo, ps, b, h))
    (hf : (lamCaps L c).all (fun p => occurs_free p.1 (.Lambda ps b) && !L.ωg.any (·.2 == p.2) &&
        (if clo then (L.lt.lookup p.1).isNone else L.capOk R p.1)) = true) :
    LamVar (L.sig R) (codesT (linkCd O R.program)) (CodeTy O R L) (linkCT (linkCd O R.program) R L)
      (lamCapKind (L.sig R) clo c)
      (if clo then mkClo h (Inox.Lowered.fnParams ps.length) else .IntV)
      (if clo then L.lmCode (linkCd O R.program) R ps b h ((lamCaps L c).map Prod.fst)
        else L.lcCode (linkCd O R.program) R ps b h ((lamCaps L c).map Prod.fst)) bs c ps b h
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
    exact hL.varsFn bs hbs c _ _ _ hlm fun p hp => by
      simpa only [↓reduceIte, Option.isNone_iff_eq_none] using hf' p hp

/-- **The applications of the lambdas of the query run their bodies**, in the graph of the link. -/
theorem lamCode_runs {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L0 L : Link}
    {G : Graph} {vs : List Value} (hD : Decides O R.program) (hTW : O.TypingWF R.program)
    (hG : G = appGraph (linkCd O R.program) O R L (codesT (linkCd O R.program)) (dataOf r))
    (hL : LamsLinked O R r L0 L G vs) {Hs : List Ty → Ty → Id → Prop} (hinst : inst = mkTyping Hs)
    (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L0)) {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs =
      .Ok bs)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs)) {M : SmtModel}
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs) M) {e : Equation}
    (he : lamOkB R L (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) e = true) {q : LamCode}
    (hq : lamCode? (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) e =
      some q) :
    q.Runs G O (linkProgram R r L0) (dataOf r) (sigsR r) M := by
  unfold lamOkB at he
  unfold lamCode? at hq
  split at he
  swap
  · cases he
  next c C xs hpar =>
  rw [hpar] at hq
  cases hq
  split at he
  swap
  · cases he
  next clo ps b h hi =>
  simp only [Bool.and_eq_true] at he
  obtain ⟨⟨⟨hc, hf⟩, hlow⟩, hC⟩ := he
  have hc : (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup c = some C := by
    split at hc
    · next C' hC' => rw [hC', tyBeq_eq _ _ hc]
    · cases hc
  obtain ⟨Ts, U, ks, k, hl⟩ :=
    lamLow_of_B hS.data (q := lamCodeOf (dataOf r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) e c C) hpar hlow
  obtain ⟨ws0, ws, B, hcv, hj, hB, hcd, hcap⟩ := lamVar_of_info hL hbs hi hf
  have hcode := hV c C hc _ hcv
  intro _
  refine ⟨[], bs, ⟨hEnv, fun z T hz => ?_⟩, ?_⟩
  · obtain ⟨v, hv⟩ := bind_all_mem hbs (List.mem_map_of_mem (Inox.Lowered.mem_of_lookup hz))
    exact ⟨v, hv, by simpa only [LamCode.term, lamCodeOf, List.lookup_nil] using hV z T hz v hv⟩
  · cases clo with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hC
      obtain ⟨hCi, hname⟩ := hC
      obtain rfl : C = .IntegerType := by cases C <;> simp_all
      exact runsIn_of_code hO hD hTW classCd_link hG hL.sim hty hS hP hl hpar hname hj hB hcd
        (envOk_caps hcap) hEnv hcode
    | true =>
      simp only [↓reduceIte, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not] at hC
      obtain ⟨hCf, happ⟩ := hC
      split at hCf
      swap
      · cases hCf
      next As B' =>
      exact runsIn_of_clo hinst hO hD hTW classCd_link hG hL.sim hty hS hP hl hpar (tysBeq_eq _ _ hCf)
        (fun s hs hn => (happ s hs).resolve_left fun h => h hn) hj hB hcd (envOk_caps hcap) hEnv
        hcode

theorem defines_srcFun (R : InputRead) : Defines noGraph R.program (srcFun R) := by
  intro f ps b h
  unfold srcFun at h
  split at h
  · next f0 ps' Ts U b' hl => cases h; exact ⟨rfl, f0, Ts, U, hl⟩
  · cases h

theorem defines_qryFun {G : Graph} {P : Program} {D : List Data} {S : List Sig} {r : TermSteps}
    (hEB : ∀ e ∈ funEqs r, EqBody G P D S e) : Defines G P (qryFun r) := by
  intro g ps b h
  simp only [qryFun, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨e, he, rfl, rfl⟩ := h
  have hn := List.find?_some he
  simp only [decide_eq_true_eq] at hn
  obtain ⟨hG, hl⟩ := (hEB e (List.mem_of_find?_eq_some he)).2.1
  subst hn
  refine ⟨hG, ?_⟩
  cases P with
  | Program fs _ _ _ _ _ => exact ⟨_, _, _, hl⟩

/-- **The applications of the lambdas of the query fail exactly where their bodies do**, in the
graph of the link, where `lamFailOkB` accepts them. -/
theorem lamCode_failsAs {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L0 L : Link}
    {G : Graph} {vs : List Value} (hD : Decides O R.program) (hTW : O.TypingWF R.program)
    (hG : G = appGraph (linkCd O R.program) O R L (codesT (linkCd O R.program)) (dataOf r))
    (hL : LamsLinked O R r L0 L G vs) {Hs : List Ty → Ty → Id → Prop} (hinst : inst = mkTyping Hs)
    (hS : SigOk (dataOf r) (sigsR r))
    (hEB : ∀ e ∈ funEqs r, EqBody G (linkProgram R r L0) (dataOf r) (sigsR r) e)
    {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs =
      .Ok bs)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs)) {M : SmtModel}
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs) M) {e : Equation}
    (he : lamOkB R L (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) e = true)
    (hfe : lamFailOkB R r L e = true) {q : LamCode}
    (hq : lamCode? (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) e =
      some q) :
    q.FailsAs G O (linkProgram R r L0) (dataOf r) (sigsR r) M := by
  unfold lamOkB at he
  unfold lamFailOkB at hfe
  unfold lamCode? at hq
  split at he
  swap
  · cases he
  next c C xs hpar =>
  rw [hpar] at hq
  simp only [hpar] at hfe
  cases hq
  split at he
  swap
  · cases he
  next clo ps b h hi =>
  simp only [hi] at hfe
  cases clo with
  | false => cases hfe
  | true =>
  simp only [Bool.and_eq_true] at he
  obtain ⟨⟨⟨hc, hf⟩, hlow⟩, hC⟩ := he
  have hc : (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup c = some C := by
    split at hc
    · next C' hC' => rw [hC', tyBeq_eq _ _ hc]
    · cases hc
  obtain ⟨Ts, U, ks, k, hl⟩ :=
    lamLow_of_B hS.data (q := lamCodeOf (dataOf r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) e c C) hpar hlow
  simp only [hl.kinds, Bool.and_eq_true, decide_eq_true_eq] at hfe
  obtain ⟨⟨⟨hA, hargs⟩, hlen⟩, hr⟩ := hfe
  obtain ⟨ws0, ws, B, hcv, hj, hB, hcd, hcap⟩ := lamVar_of_info hL hbs hi hf
  have hcode := hV c C hc _ hcv
  have hfT := hEnv c C hc _ hcv
  simp only [↓reduceIte, Bool.and_eq_true] at hC
  obtain ⟨hCf, -⟩ := hC
  split at hCf
  swap
  · cases hCf
  next As B' =>
  refine failsAs_of_clo hinst hO hD hTW classCd_link.1 hG hL.sim (defines_srcFun R)
    (defines_qryFun hEB) hl hpar (tysBeq_eq _ _ hCf) hA hargs hr hlen hj hB hcd (envOk_caps hcap)
    ⟨hEnv, fun z T hz => ?_⟩ ⟨_, hfT, hcode.symm⟩ hcode
  obtain ⟨v, hv⟩ := bind_all_mem hbs (List.mem_map_of_mem (Inox.Lowered.mem_of_lookup hz))
  exact ⟨v, hv, by simpa only [LamCode.term, lamCodeOf, List.lookup_nil] using hV z T hz v hv⟩

/-- **Lambdas of the query that come from one lambda of the input, whose captured variables it
reads from the same variables, have one code.** -/
theorem lamCodes_same {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link} {G : Graph}
    {vs : List Value} (hL : LamsLinked O R r L0 L G vs) {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs =
      .Ok bs) {M : SmtModel}
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs) M) {qs : List LamCode}
    (hqs : ∀ q ∈ qs, ∃ e, lamOkB R L (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) e = true ∧
      lamCode? (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) e = some q) :
    LamsSame (dataOf r) (sigsR r) qs (lamPairB L) M := by
  -- the value of the code of a lambda
  have hcode : ∀ q ∈ qs, ∃ clo ps b h, lamInfo L (LamCode.codeVar q) = some (clo, ps, b, h) ∧
      ∃ ws : List Value, List.Forall₂ (fun p v => lookup_var bs p.2 = .Ok v)
        (lamCaps L (LamCode.codeVar q)) ws ∧
      __smtx_model_eval M q.code = trV (dataOf r)
        ((if clo then mkClo h (Inox.Lowered.fnParams ps.length) else .IntV)
          ((if clo then L.lmCode (linkCd O R.program) R ps b h
              ((lamCaps L (LamCode.codeVar q)).map Prod.fst)
            else L.lcCode (linkCd O R.program) R ps b h
              ((lamCaps L (LamCode.codeVar q)).map Prod.fst)) ws)) := by
    intro q hq
    obtain ⟨e, he, hqe⟩ := hqs q hq
    unfold lamOkB at he
    unfold lamCode? at hqe
    split at he
    swap
    · cases he
    next c C xs hpar =>
    rw [hpar] at hqe
    cases hqe
    split at he
    swap
    · cases he
    next clo ps b h hi =>
    simp only [Bool.and_eq_true] at he
    obtain ⟨⟨⟨hc, hf⟩, -⟩, -⟩ := he
    have hc : (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup c = some C := by
      split at hc
      · next C' hC' => rw [hC', tyBeq_eq _ _ hc]
      · cases hc
    obtain ⟨ws0, ws, B, hcv, -, -, -, hcap⟩ := lamVar_of_info hL hbs hi hf
    have hcV : LamCode.codeVar (lamCodeOf (dataOf r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) e c C) = c := by
      simp [LamCode.codeVar, lamCodeOf, hpar]
    rw [hcV]
    exact ⟨clo, ps, b, h, hi, ws, hcap.imp fun _ _ ⟨_, _, h, _⟩ => h, hV c C hc _ hcv⟩
  intro q1 hq1 q2 hq2 hE _ _ _ _ _
  obtain ⟨c1, ps1, b1, h1, hi1, ws1, hw1, he1⟩ := hcode q1 hq1
  obtain ⟨c2, ps2, b2, h2, hi2, ws2, hw2, he2⟩ := hcode q2 hq2
  simp only [lamPairB, hi1, hi2, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hE
  obtain ⟨⟨⟨rfl, rfl⟩, hpb⟩, hcaps⟩ := hE
  obtain ⟨rfl, rfl⟩ := Expr.Lambda.inj (exprBeq_eq _ _ hpb)
  rw [hcaps] at he1 hw1
  have hws : ws1 = ws2 := by
    clear he1 he2
    generalize lamCaps L (LamCode.codeVar q2) = as at hw1 hw2
    induction hw1 generalizing ws2 with
    | nil => cases hw2; rfl
    | cons h _ ih =>
      cases hw2 with
      | cons h' hr =>
        rw [h] at h'
        cases h'
        rw [ih _ hr]
  rw [he1, he2, hws]

end

/-- The lambdas that the rules know of the query, for a program of total functions: the evaluator
of the proofs decides what the oracle says of such a program (`decides_total`). -/
def lamTab (R : InputRead) (r : TermSteps) (L : Link) : LamTab :=
  if R.total then ⟨lamCodesOf R r L, lamFailsOf R r L, lamPairB L⟩ else ⟨[], [], fun _ _ => false⟩

theorem capData_congr {L L' : Link} {R R' : InputRead}
    (h1 : ∀ s, L'.dataKind R' s = L.dataKind R s)
    (h3 : ∀ s, L'.instTargs R' s = L.instTargs R s) (T : Ty) :
    L'.capData R' T = L.capData R T := by
  cases T with
  | RefinementType x B p => simp only [Link.capData]; exact capData_congr h1 h3 B
  | ADTType s Us => simp only [Link.capData, h1, h3]
  | _ => rfl

theorem lamOkB_inBs (R : InputRead) (L : Link) (bs : List Binding) :
    lamOkB R (L.withInBs bs) = lamOkB R L := by
  funext D S Γ e
  have h : (L.withInBs bs).capData R = L.capData R := funext fun T =>
    capData_congr (L := L) (L' := L.withInBs bs) (R := R) (R' := R) (fun _ => rfl) (fun _ => rfl) T
  simp only [lamOkB, lamLowB, Link.capOk, h, sig_inBs]
  rfl

theorem lamFailOkB_inBs (R : InputRead) (r : TermSteps) (L : Link) (bs : List Binding) :
    lamFailOkB R r (L.withInBs bs) = lamFailOkB R r L := by
  funext e
  simp only [lamFailOkB, sig_inBs]
  rfl

theorem lamTab_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    lamTab { R with interps := is } r L = lamTab R r L := by
  have h1 : ∀ L', lamOkB { R with interps := is } L' = lamOkB R L' := fun L' => by
    funext D S Γ e
    have h : L'.capData { R with interps := is } = L'.capData R := funext fun T =>
      capData_congr (L := L') (L' := L') (R := R) (R' := { R with interps := is }) (fun _ => rfl) (fun _ => rfl) T
    simp only [lamOkB, lamLowB, Link.capOk, h, sig_interps]
    rfl
  have h2 : ∀ L', lamFailOkB { R with interps := is } r L' = lamFailOkB R r L' := fun L' => by
    funext e
    simp only [lamFailOkB, sig_interps]
    rfl
  simp only [lamTab, lamCodesOf, lamFailsOf, h1, h2, withRefs_interps]

/-- **The codes of the lambdas of the query have their meaning** in the models that agree with the
graph of the link. -/
theorem lamTab_means [inst : Inox.Bridge.FunTyping] {O : Oracle} (hO : O.Sound) (hR : O.Respects)
    {R : InputRead} (hTW : O.TypingWF R.program) {r : TermSteps} {L0 L : Link}
    {G : Graph} {vs : List Value}
    (hG : G = appGraph (linkCd O R.program) O R L (codesT (linkCd O R.program)) (dataOf r))
    (hL : LamsLinked O R r L0 L G vs) {Hs : List Ty → Ty → Id → Prop} (hinst : inst = mkTyping Hs)
    (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L0))
    (hEB : ∀ e ∈ funEqs r, EqBody G (linkProgram R r L0) (dataOf r) (sigsR r) e)
    {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs =
      .Ok bs)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs)) {M : SmtModel}
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs) M) :
    (lamTab R r L0).Means G O (linkProgram R r L0) (dataOf r) (sigsR r) M := by
  unfold lamTab
  split
  swap
  · exact ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim,
      fun _ h => (List.not_mem_nil h).elim⟩
  next hR' =>
  have hD : Decides O R.program := by
    have : R.program = .Program R.funs R.ctors R.sorts R.interps
      (if R.extEq then .ExtensionalEquality else .NoFunctionEquality) .TotalFunctions := by
      simp only [InputRead.program, hR', ↓reduceIte]
    rw [this]
    exact decides_total hO hR hTW
  -- the lambdas of the table are ones of the link of the graph
  have hok : ∀ q ∈ lamCodesOf R r L0, ∃ e, lamOkB R L (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) e = true ∧
      lamCode? (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) e = some q := by
    intro q hq
    obtain ⟨e, he, hqe⟩ := List.mem_filterMap.mp hq
    have he := (List.mem_filter.mp he).2
    simp only [Bool.and_eq_true] at he
    refine ⟨e, ?_, hqe⟩
    obtain ⟨_, rfl | rfl⟩ := hL.link
    · exact (congrFun (congrFun (congrFun (congrFun (lamOkB_inBs R _ _) _) _) _) e).trans he.1
    · exact (congrFun (congrFun (congrFun (congrFun (lamOkB_inBs R _ _) _) _) _) e).trans he.2
  have hpair : lamPairB L0 = lamPairB L := by
    obtain ⟨_, rfl | rfl⟩ := hL.link <;> rfl
  refine ⟨fun q hq => ?_, fun q hq => ?_, ?_⟩
  · obtain ⟨e, he, hqe⟩ := hok q hq
    exact lamCode_runs hO hD hTW hG hL hinst hty hS hP hbs hEnv hV he hqe
  · obtain ⟨hq, hf⟩ := List.mem_filter.mp hq
    obtain ⟨e, he, hqe⟩ := hok q hq
    have hqeq : q.eq = e := by
      unfold lamCode? at hqe
      split at hqe <;> cases hqe
      rfl
    simp only [Bool.and_eq_true, hqeq] at hf
    refine lamCode_failsAs hO hD hTW hG hL hinst hS hEB hbs hEnv hV he ?_ hqe
    obtain ⟨_, rfl | rfl⟩ := hL.link
    · exact (congrFun (lamFailOkB_inBs R r _ _) e).trans hf.1
    · exact (congrFun (lamFailOkB_inBs R r _ _) e).trans hf.2
  · simp only [hpair]
    exact lamCodes_same hL hbs hV hok

end Inox.Certify
