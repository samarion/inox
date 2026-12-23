/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Certify.CodeFails
import Inox.Certify.LamRefs
import Inox.Rules.Silent

/-!
# The lambdas of the query as typed terms, and the arguments where they aren't of their types

A constant of the query that names a lambda of the input holds the code of a closure of it, or the
closure that applies the code. Where Inox types the function values that its dispatcher applies
(`Link.clTyped`), it is a typed term of the query (`lamRefs`), like the variables of the input
(`typedRefs`).

`witsOf` are the arguments that the certificate names where a function value, of one of these terms,
isn't of a type of function values (`Inox.TypedTerms.ArgWit`). The model of the query takes them
(`wits_model`).
-/

namespace Inox.Certify

open Eo SmtEval Smtm Logos
open Inox Inox.Bridge Inox.Joined Inox.Lowered Inox.Rules Inox.Model Inox.Semantics
open Inox.Extend Inox.TypedTerms Inox.Fresh

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

variable [ByResults]

/-! ## The lambdas of the query -/

/-- Inox types the closures of the lambda that the variable `c` of the query names, and the link
reads the variables that it captures. -/
def lamRefB (R : InputRead) (L : Link) (c : Id) : Bool :=
  match lamInfo L c with
  | some (_, ps, b, h) => L.clTyped R h && (lamCaps L c).all fun p =>
      occurs_free p.1 (.Lambda ps b) && !L.ωg.any (·.2 == p.2) && L.capOk R p
  | none => false

/-- The variable `c` of the query, of the type `C`, as a term of the type of the function values that
its dispatcher applies. -/
def lamRef (R : InputRead) (L : Link) (D : List Data) (c : Id) (C : Ty) : Option TRef :=
  (lamInfo L c).map fun (clo, ps, _, h) =>
    ⟨[], [], .UConst (nm c) (trT D C), if clo then .fn h ps.length else .code h,
      erase (L.dTy R h), C⟩

/-- The variables of the query that name lambdas of the input whose closures Inox types whatever their
bodies are, at the types of the closures. -/
def clLamRefs (R : InputRead) (r : TermSteps) (L0 : Link) : List TRef :=
  (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).filterMap fun (c, _) =>
    match (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup c with
    | some C => if lamRefB R { L0 with ur := [] } c && lamRefB R (L0.withRefs R r) c then
        lamRef R L0 (dataOf r) c C else none
    | none => none

/-- The variables of the query that name lambdas of the input, at the types of their closures. Under
total functions Inox types a closure where its applications have values (`valLamRefs`). -/
def lamRefs (R : InputRead) (r : TermSteps) (L0 : Link) : List TRef :=
  clLamRefs R r L0 ++ if R.total then valLamRefs R r L0 else []

theorem lamRefB_inBs (R : InputRead) (L : Link) (bs : List Binding) :
    lamRefB R (L.withInBs bs) = lamRefB R L := by
  funext c
  have h : (L.withInBs bs).capData R = L.capData R := funext fun T =>
    capData_congr (L := L) (L' := L.withInBs bs) (R := R) (R' := R) (fun _ => rfl) (fun _ _ => rfl)
      (fun _ _ _ => rfl) T
  simp only [lamRefB, Link.capOk, h]
  rfl

/-- The variables of the query that name lambdas hold function values of the types of `clLamRefs`. -/
theorem clLamRefs_hold [Inox.Bridge.FunTyping] {O : Oracle} {R : InputRead} {r : TermSteps}
    {L0 L : Link} {G : Graph} {vs : List Value} (hL : LamsLinked O R r L0 L G vs)
    {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs =
      .Ok bs)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs)) {M : SmtModel}
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs) M) :
    RefsHold (dataOf r) O R.program (L0.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L0) M (clLamRefs R r L0) := by
  intro t ht
  obtain ⟨⟨c, C0⟩, -, ht⟩ := List.mem_filterMap.mp ht
  simp only at ht
  split at ht
  swap
  · cases ht
  next C hc =>
  split at ht
  swap
  · cases ht
  next hok =>
  simp only [Bool.and_eq_true] at hok
  -- the link of the graph reads the lambda as `L0` does
  obtain ⟨hB, hct, hcs, ht⟩ : lamRefB R L c = true ∧
      linkCT O (linkCd O R.program) R L0 = linkCT O (linkCd O R.program) R L ∧
      (L0.sig R).cmap = (L.sig R).cmap ∧ lamRef R L (dataOf r) c C = some t := by
    obtain ⟨_, rfl | rfl⟩ := hL.link
    · exact ⟨(congrFun (lamRefB_inBs R _ _) c).trans hok.1, rfl, rfl, ht⟩
    · exact ⟨(congrFun (lamRefB_inBs R _ _) c).trans hok.2, rfl, rfl, ht⟩
  rw [hct, hcs]
  unfold lamRefB at hB
  unfold lamRef at ht
  split at hB
  swap
  · cases hB
  next clo ps b h hi =>
  simp only [Bool.and_eq_true] at hB
  rw [hi] at ht
  cases ht
  obtain ⟨ws0, ws, B, hcv, hj, hB', ⟨T, hT, -, hty⟩, -⟩ := lamVar_of_info hL hbs hi hB.2
  obtain ⟨⟨B1, hB1, hb1⟩, -⟩ := codesAt_inv hj hB'
  have hA := hEnv c C hc _ hcv
  have hval := hV c C hc _ hcv
  have htyE : O.has_type R.program (.Env [] []) (.ClosureV ps b (.Env [] ws0))
      (erase (L.dTy R h)) = true := by
    rw [Link.dTy, hT]; exact hty.1 hB.1 []
  refine ⟨[], trivial, .ClosureV ps b (.Env [] ws0), _, hval, hA, ⟨htyE, ?_⟩, ?_⟩ <;>
    cases clo <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact vk_code_of (codesAt_some hB1) ⟨hb1, rfl⟩
  · exact ⟨_, _, .mk (codesAt_some hB1) ⟨hb1, rfl⟩, rfl,
      Inox.Lowered.fnParams_nodup _, Inox.Lowered.fnParams_length _⟩
  · exact vk_code_of hj hB'
  · exact ⟨_, _, .mk hj hB', rfl, Inox.Lowered.fnParams_nodup _,
      Inox.Lowered.fnParams_length _⟩

/-- The variables of the query that name lambdas hold function values of the types of `lamRefs`. -/
theorem lamRefs_hold [Inox.Bridge.FunTyping] {O : Oracle} (hO : O.Sound) {R : InputRead}
    {r : TermSteps} (hTW : O.TypingWF R.program) {L0 L : Link} {G : Graph} {vs : List Value}
    (hL : LamsLinked O R r L0 L G vs) {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs =
      .Ok bs)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs)) {M : SmtModel}
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs) M) :
    RefsHold (dataOf r) O R.program (L0.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L0) M (lamRefs R r L0) := by
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · exact clLamRefs_hold hL hbs hEnv hV t ht
  · split at ht
    · exact valLamRefs_hold hO hTW (env := .Env [] bs) (lamVars_of_linked hL hbs) hV t ht
    · cases ht

/-! ## The arguments where function values aren't of their types -/

/-- No assumption of the query and no function or variable of it mentions the constants of `w`, and
the constants of the steps of `r` are apart from those of `w`. -/
def witApart (r : TermSteps) (names : Std.HashSet native_String) (w : ArgWit) : Bool :=
  (w.consts (dataOf r)).all (fun p => !names.contains p.1 &&
    ((sigsR r).all fun g => !decide (nm g.name = p.1 ∧ (g.toDef (dataOf r)).ty = p.2)) &&
    (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).all fun q =>
      !decide (nm q.1 = p.1 ∧ trT (dataOf r) q.2 = p.2)) &&
  r.fresh.all fun st => match asConst (__eo_to_smt st.const) with
    | some (s, T) => w.free (dataOf r) s T
    | none => true

/-- Those of `ws` that a model can take the arguments of, one after the other: each is of constants
that nothing else reads. -/
def takeWits (R : InputRead) (r : TermSteps) (L : Link) (names : Std.HashSet native_String) :
    List ArgWit → List ArgWit
  | [] => []
  | w :: ws =>
    let ws' := takeWits R r L names ws
    if w.ok (dataOf r) (L.lowTy R (dataOf r)) && witApart r names w &&
        ws'.all fun w' => (w.consts (dataOf r)).all fun p => w'.free (dataOf r) p.1 p.2
    then w :: ws' else ws'

section
variable {R : InputRead} {r : TermSteps} {L : Link} {names : Std.HashSet native_String}

theorem takeWits_spec : ∀ {ws : List ArgWit},
    (∀ w ∈ takeWits R r L names ws, w ∈ ws ∧
      w.ok (dataOf r) (L.lowTy R (dataOf r)) = true ∧ witApart r names w = true) ∧
    (takeWits R r L names ws).Pairwise (fun w w' =>
      (w.consts (dataOf r)).all (fun p => w'.free (dataOf r) p.1 p.2) = true)
  | [] => ⟨fun _ h => absurd h List.not_mem_nil, .nil⟩
  | w :: ws => by
    obtain ⟨h1, h2⟩ := takeWits_spec (ws := ws)
    simp only [takeWits]
    split
    · next hc =>
      simp only [Bool.and_eq_true, List.all_eq_true (p := fun w' : ArgWit => _)] at hc
      refine ⟨fun w' hw' => ?_, List.pairwise_cons.mpr ⟨hc.2, h2⟩⟩
      rcases List.mem_cons.mp hw' with rfl | hw'
      · exact ⟨List.mem_cons_self, hc.1⟩
      · exact ⟨List.mem_cons_of_mem _ (h1 w' hw').1, (h1 w' hw').2⟩
    · exact ⟨fun w' hw' => ⟨List.mem_cons_of_mem _ (h1 w' hw').1, (h1 w' hw').2⟩, h2⟩

end

/-- The Boolean constants of the instances of `r` that `t` occurs in, other than those that a step
defines and those of `names`: such as one that says that a function value isn't of a type. -/
def choiceConsts (r : TermSteps) (names : Std.HashSet native_String) (t : SmtTerm) :
    List native_String :=
  let steps := addClauseNames {} (r.fresh.map (·.const))
  ((r.instances.map fun (ds, cs) => ((ds ++ cs).map __eo_to_smt).flatMap subtermsSmt).filter
      (·.contains t)).flatten.filterMap (fun
    | .UConst n .Bool => if names.contains n || steps.contains n then none else some n
    | _ => none) |>.eraseDups

/-- The constants of the arguments `us` of an application, of the kinds `ks` and of the types `As`
that its function reads. -/
def argConsts : List SmtTerm → List LK → List Ty → Option (List ArgConst)
  | [], [], [] => some []
  | .UConst n _ :: us, k :: ks, A :: As => (argConsts us ks As).map ((n, k, A) :: ·)
  | _, _, _ => none

/-- The types of function values in the type `T`, `n` deep: `T`, and those of the parameters and of the
results of a type of function values. -/
def fnTysIn : Nat → Ty → List Ty
  | 0, _ => []
  | n + 1, T => match T with
    | .RefinementType _ U _ => fnTysIn n U
    | .FunctionType Ts U => T :: ((Ts ++ [U]).flatMap (fnTysIn n))
    | .PiType ps U => T :: ((param_types ps ++ [U]).flatMap (fnTysIn n))
    | _ => []

/-- The types that the steps of `r` may say that a function value isn't of: those of the typing symbols,
and those in the types of the terms `ts` and in these, such as the types of the parameters of a
function value that the query applies; each with the context of its variables, if it has some. -/
def witTys (L : Link) (ts : List TRef) : List (List CVar × Ty) :=
  let all := (L.tys.map fun q => ([], q.2.2)) ++
    (ts.filter fun t => t.tenv.isEmpty).map fun t => (t.ctx, t.T)
  let tys := (all.flatMap fun (ctx, T) => (fnTysIn 8 T).map fun T =>
      (if sameClosed [] T T then [] else ctx, T)).filter
    fun (_, T) => (fnParts T).isSome && !tyBeq T (erase T)
  tys.foldl (fun Ts (ctx, T) =>
    if Ts.any (fun (ctx', T') => decide (ctx.map CVar.t = ctx'.map CVar.t) && tyBeq T T') then Ts
    else Ts ++ [(ctx, T)]) []

/-- The contexts of `witTys` are empty or those of terms of `ts`. -/
theorem witTys_ctx {L : Link} {ts : List TRef} : ∀ p ∈ witTys L ts,
    p.1 = [] ∨ ∃ t ∈ ts, t.tenv = [] ∧ p.1 = t.ctx := by
  have hfold : ∀ (l Ts : List (List CVar × Ty)), ∀ p ∈ l.foldl (fun Ts (ctx, T) =>
      if Ts.any (fun (ctx', T') => decide (ctx.map CVar.t = ctx'.map CVar.t) && tyBeq T T') then Ts
      else Ts ++ [(ctx, T)]) Ts, p ∈ Ts ∨ p ∈ l := by
    intro l
    induction l with
    | nil => intro Ts p hp; exact .inl hp
    | cons q l ih =>
      intro Ts p hp
      rcases ih _ p hp with hp | hp
      · simp only at hp
        split at hp
        · exact .inl hp
        · rcases List.mem_append.mp hp with hp | hp
          · exact .inl hp
          · exact .inr (List.mem_singleton.mp hp ▸ List.mem_cons_self)
      · exact .inr (List.mem_cons_of_mem _ hp)
  intro p hp
  rcases hfold _ _ p hp with hp | hp
  · cases hp
  obtain ⟨⟨ctx, T⟩, hq, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hp).1
  obtain ⟨T', -, rfl⟩ := List.mem_map.mp hp
  simp only
  split
  · exact .inl rfl
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨q, -, he⟩ := List.mem_map.mp hq
    cases he
    exact .inl rfl
  · obtain ⟨t, ht, he⟩ := List.mem_map.mp hq
    cases he
    obtain ⟨ht, hte⟩ := List.mem_filter.mp ht
    exact .inr ⟨t, ht, List.isEmpty_iff.mp hte, rfl⟩

/-- The arguments that the steps of `r` name where a function value of one of the terms `ts` isn't of
a type of `witTys`: those of the applications of the term, with the constants that may say
that it isn't of the type. -/
def witCands (R : InputRead) (r : TermSteps) (L : Link) (names : Std.HashSet native_String)
    (ts : List TRef) : List ArgWit :=
  let D := dataOf r
  let tys := witTys L ts
  if tys.isEmpty then [] else
  let A := appTermsOf D (sigsR r) (callsI r) ++ codeFailTerms r L (linkVals R r L (callsI r)) []
  ts.flatMap fun t => tys.flatMap fun (ctx, T) =>
    if t.tenv.isEmpty && sameClosed t.tenv t.T (erase T) then A.flatMap fun a =>
      if a.z = t.z then
        match (appHead D a.s a.us.length t.k).bind (L.sig R).apps with
        | some (ks, _) => match argConsts a.us ks ((a.s.params.map Prod.snd).drop 1) with
          | some xs => (choiceConsts r names a.c).map fun c => ⟨c, t, ctx, T, xs⟩
          | none => []
        | none => []
      else []
    else []

theorem witCands_mem {R : InputRead} {r : TermSteps} {L : Link} {names : Std.HashSet native_String}
    {ts : List TRef} : ∀ w ∈ witCands R r L names ts, w.t ∈ ts ∧
      (w.ctx = [] ∨ ∃ t ∈ ts, t.tenv = [] ∧ w.ctx = t.ctx) := by
  intro w hw
  unfold witCands at hw
  simp only at hw
  split at hw
  · cases hw
  obtain ⟨t, ht, hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨⟨ctx, T⟩, hT, hw⟩ := List.mem_flatMap.mp hw
  simp only at hw
  split at hw
  swap
  · cases hw
  obtain ⟨a, -, hw⟩ := List.mem_flatMap.mp hw
  split at hw
  swap
  · cases hw
  split at hw
  swap
  · cases hw
  split at hw
  swap
  · cases hw
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp hw
  exact ⟨ht, witTys_ctx _ hT⟩

/-- The names that the constants of the arguments of `witsOf` don't have: those of the query, and those
of the symbols that its model reads as false (`silents`). -/
def witNames (r : TermSteps) : Std.HashSet native_String :=
  (silents (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r).foldl
    (fun names q => names.insert q.1) (addClauseNames {} r.base)

theorem mem_witNames {r : TermSteps} {n : native_String} :
    (witNames r).contains n = true ↔ (addClauseNames {} r.base).contains n = true ∨
      ∃ q ∈ silents (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r, q.1 = n := by
  unfold witNames
  generalize silents _ _ _ _ = Q
  generalize addClauseNames {} r.base = names
  induction Q generalizing names with
  | nil => simp
  | cons q Q ih =>
    rw [List.foldl_cons, ih, Std.HashSet.contains_insert]
    simp only [Bool.or_eq_true, beq_iff_eq, List.mem_cons, exists_eq_or_imp]
    tauto

/-- The arguments that the model of the query takes, where function values of its typed terms aren't
of their types. -/
def witsOf (R : InputRead) (r : TermSteps) (L : Link) : List ArgWit :=
  let names := witNames r
  takeWits R r L names (witCands R r L names (typedRefs R r L ++ lamRefs R r L))

/-- What a model that takes the arguments of `ws` says of them. -/
def WitsOk [Inox.Bridge.FunTyping] (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link)
    (ws : List ArgWit) (M : SmtModel) : Prop :=
  ∀ w ∈ ws, WitOk (dataOf r) O R.program (L.sig R).cmap
    (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M w

/-- The constants of the steps keep the arguments that a model takes. -/
theorem witsOk_keeps [Inox.Bridge.FunTyping] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}
    {names : Std.HashSet native_String} {ws : List ArgWit} :
    ∀ st ∈ r.fresh, KeepsConst (WitsOk O R r L (takeWits R r L names ws)) st.const := by
  intro st hst s T hc M v h w hw
  have ha := (takeWits_spec.1 w hw).2.2
  simp only [witApart, Bool.and_eq_true] at ha
  have := List.all_eq_true.mp ha.2 st hst
  simp only [hc, asConst] at this
  exact WitOk.keeps this M v (h w hw)

/-- **A model of the query takes the arguments** where the function values of the terms `ts` aren't
of their types: from a model that agrees with the graph of the link and satisfies the query and
reads the symbols of `silents` as false, one that does too and takes them. -/
theorem wits_model [Inox.Bridge.FunTyping] {G : Graph} {O : Oracle} (hO : O.Sound) {R : InputRead}
    {r : TermSteps} (hTW : O.TypingWF R.program) {L : Link} (hD : DataOk (dataOf r))
    (hT : LinkTyped O R r L) {env : Env} {P : Program} {ws : List ArgWit}
    (hts : ∀ w ∈ ws, ∀ M, Agrees G O P (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M → model_wf M →
      RefHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
        (linkCT O (linkCd O R.program) R L) M w.t ∧
      ∃ E, CtxOk (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
        (linkCT O (linkCd O R.program) R L) M [] w.ctx E)
    {M : SmtModel} (hM : Agrees G O P (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    (hsat : Satisfies M r.base)
    (hQ : Silent (silents (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r) M) :
    ∃ M', Agrees G O P (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M' ∧
      WitsOk O R r L (takeWits R r L (witNames r) ws) M' ∧ Satisfies M' r.base ∧
      Silent (silents (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r) M' := by
  obtain ⟨h1, h2⟩ := takeWits_spec (R := R) (r := r) (L := L) (names := witNames r)
    (ws := ws)
  obtain ⟨M', ⟨h3, h4, h7⟩, h5, h6⟩ := choose_witnesses hO hTW hD hT.low
    (Good := fun M => Agrees G O P (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M ∧
      (∀ a ∈ r.base, __smtx_model_eval M (__eo_to_smt a) = SmtValue.Boolean true) ∧
      Silent (silents (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r) M)
    (fun w hw => (h1 w hw).2.1) h2
    (fun w hw p hp M v ⟨hA, hb, hq⟩ => by
      obtain ⟨-, hok, ha⟩ := h1 w hw
      simp only [witApart, Bool.and_eq_true] at ha
      have hp' := List.all_eq_true.mp ha.1 p hp
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at hp'
      have hu : Unreserved p.1 := by
        simp only [ArgWit.ok, Bool.and_eq_true, List.all_eq_true (l := w.consts _),
          decide_eq_true_eq (p := Unreserved _)] at hok
        exact (hok.1.2 p hp).1
      have hno : ¬ (witNames r).contains p.1 = true := by rw [hp'.1.1]; decide
      rw [mem_witNames, not_or] at hno
      refine ⟨agrees_keeps hp'.1.2 hp'.2 M v hA, fun a haB => ?_, fun q hq' => ?_⟩
      swap
      · rw [eval_uconst_setConst M v fun ⟨h1, _⟩ => hno.2 ⟨q, hq', h1⟩]
        exact hq q hq'
      rw [eval_setConst hu M v _ (by
        cases hm : mentions p.1 p.2 (__eo_to_smt a) with
        | false => rfl
        | true =>
          have := namesCover_base r.base a haB _ _ hm
          exact absurd this hno.1)]
      exact hb a haB)
    (fun w hw M hg hwf => hts w (h1 w hw).1 M hg.1 hwf) hsat.1 ⟨hM, hsat.2, hQ⟩
  exact ⟨M', h3, h6, ⟨h5, h4⟩, h7⟩

theorem lamRefs_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    lamRefs { R with interps := is } r L = lamRefs R r L := by
  have h1 : ∀ L', lamRefB { R with interps := is } L' = lamRefB R L' := fun L' => by
    funext c
    have h : L'.capData { R with interps := is } = L'.capData R := funext fun T =>
      capData_congr (L := L') (L' := L') (R := R) (R' := { R with interps := is }) (fun _ => rfl)
        (fun _ _ => rfl) (fun _ _ _ => rfl) T
    simp only [lamRefB, Link.capOk, h]
    rfl
  simp only [lamRefs, clLamRefs, h1, withRefs_interps, valLamRefs_interps]
  rfl

theorem witsOf_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    witsOf { R with interps := is } r L = witsOf R r L := by
  have h : ∀ names ws, takeWits { R with interps := is } r L names ws = takeWits R r L names ws := by
    intro names ws
    induction ws with
    | nil => rfl
    | cons w ws ih => simp only [takeWits, ih]; rfl
  simp only [witsOf, lamRefs_interps, h]
  rfl

end Inox.Certify
