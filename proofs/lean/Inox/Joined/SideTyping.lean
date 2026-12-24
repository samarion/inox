/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.DiffInput
public import Inox.Joined.FreeVarsComplete
public import Inox.Joined.HasTypeTcv
public import Inox.Joined.LamInstances
public import Inox.Joined.PerCheck
public import Inox.Joined.TotalFun
public import Inox.Joined.QueryKnown
public import Inox.Joined.LamsPure
import all Inox.FEval
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

/-- The variables of the input with the types that Inox gives them. -/
def inTys (R : InputRead) : List (Id × Ty) := R.vars.map fun p => (p.1, R.tyOf p.1 p.2)

/-- The types of the free variables of `e`, erased. -/
def sideCtx (R : InputRead) (e : Expr) : List (Id × Ty) :=
  (fvE e).filterMap fun x => ((inTys R).lookup x).map fun T => (x, erase T)

/-- The free variables of `e` are variables of the input whose values are those of type-checked
closures: of types of functions, or of `HasTyOk` whose data types have the typing of their
equalities (`eqCovB`). -/
def sideVars (R : InputRead) (e : Expr) : Bool :=
  (fvE e).all fun x => match (inTys R).lookup x with
    | some T => isArrow T || (hasTyFieldsB R.program && HasTyOk R.sorts T && eqCovB R.program (erase T))
    | none => false

/-- `Sh`, as a check. -/
def shB (P : Program) (T : Ty) : Bool := shTy (pSs P) (shSorts (pCs P) (pSs P)) true (fun _ => true) T

/-- The variables of `e` of function values that the input types as such, with the types of their
parameters: where functions are total, they have values at every argument. -/
def sideFuns (R : InputRead) (e : Expr) : List (Id × List Ty) :=
  (fvE e).filterMap fun x => match (inTys R).lookup x with
    | some (.FunctionType Ts _) => if Ts.all (shB R.program) then some (x, Ts) else none
    | _ => none

/-- The variables of `e` that the input types as such, of types of `inTy`. -/
def sideTys [ByResults] (R : InputRead) (e : Expr) : List (Id × Ty) :=
  (fvE e).filterMap fun x => match (inTys R).lookup x with
    | some T => if inTy R.program T then some (x, T) else none
    | none => none

/-- What the input says of the values of the variables of `e`: that its constraints hold, and which
function values have values at every argument, where functions are total, and that the condition `c`
holds. -/
def sideKnown (R : InputRead) (c e : Expr) : Known :=
  Known.assume { queryKnown R.query with funs := if R.total then sideFuns R e else [] } true c

/-- The expression has a value wherever its variables have values of their types, which the semantics
takes too where functions are total, and the constraints of the input and the condition `c` hold (`valuedS`). -/
def hasVal [ByResults] (R : InputRead) (c e : Expr) : Bool :=
  valuedS R.funs R.ctors R.sorts (instL (lamGt R e)) 1000 [] (if R.total then sideTys R e else [])
    (sideKnown R c e) (sideCtx R e) e

/-- The variables of `e` have values of one class each, and `e` has the same results in environments
of values of one class (`sameB`), as where the classes go by results. -/
def sideSame (R : InputRead) (e : Expr) : Bool :=
  (fvE e).all (fun x => match (inTys R).lookup x with
    | some T => foTy R.sorts (foSorts R.ctors R.sorts) (erase T) || toldTy true true R.ctors R.sorts T
    | none => false) &&
  lamClosedIn (fvE (.Lambda [] e)) [] e && sameB (defsProg R.funs R.ctors R.sorts) (instL (lamGt R e)) (sideCtx R e) e

/-- The expression `e` of the variables of the input has a value of the type `T`, that the classes
of the codes speak of, where the condition `c` holds. -/
def sideTy [ByResults] (R : InputRead) (c e : Expr) (T : Ty) : Bool :=
  sideVars R e && (!ByResults.on || sideSame R e) && hasVal R c e &&
    match tcE R.ctors R.sorts (instL (lamGt R e)) [] (sideCtx R e) e with
    | some U => Inox.Lowered.tyEq 100 (erase U) T &&
      lamsPure R.ctors R.sorts (instL (lamGt R e)) [] (sideCtx R e) e
    | none => false

theorem ibVarTy_sideCtx {R : InputRead} : ∀ {xs : List Id} {x : Id} {T : Ty},
    ibVarTy (xs.filterMap fun x => ((inTys R).lookup x).map fun T => (x, erase T)) x = some T →
    x ∈ xs ∧ ∃ T0, (inTys R).lookup x = some T0 ∧ T = erase T0
  | [], _, _, h => by simp [ibVarTy] at h
  | y :: ys, x, T, h => by
    cases hy : (inTys R).lookup y with
    | none =>
      simp only [List.filterMap_cons, hy, Option.map_none] at h
      obtain ⟨h1, h2⟩ := ibVarTy_sideCtx h
      exact ⟨.tail _ h1, h2⟩
    | some T0 =>
      simp only [List.filterMap_cons, hy, Option.map_some, ibVarTy] at h
      split at h
      · next he => subst he; cases h; exact ⟨.head _, T0, hy, rfl⟩
      · obtain ⟨h1, h2⟩ := ibVarTy_sideCtx h
        exact ⟨.tail _ h1, h2⟩

theorem ibVarTy_sideCtx_of {R : InputRead} : ∀ {xs : List Id} {x : Id} {T0 : Ty}, x ∈ xs →
    (inTys R).lookup x = some T0 →
    ibVarTy (xs.filterMap fun x => ((inTys R).lookup x).map fun T => (x, erase T)) x =
      some (erase T0)
  | y :: ys, x, T0, hx, h => by
    by_cases hxy : x = y
    · subst hxy
      simp only [List.filterMap_cons, h, Option.map_some, ibVarTy, ite_true]
    · have ih := ibVarTy_sideCtx_of (R := R) ((List.mem_cons.mp hx).resolve_left hxy) h
      cases hy : (inTys R).lookup y with
      | none => simpa only [List.filterMap_cons, hy, Option.map_none] using ih
      | some T1 => simpa only [List.filterMap_cons, hy, Option.map_some, ibVarTy, ite_eq_right hxy] using ih

variable {O : Oracle}

/-- The values of the variables of the input, in a solution, as Inox types them. -/
theorem inTys_typed {R : InputRead} {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {x : Id} {T : Ty}
    (hx : (inTys R).lookup x = some T) :
    ∃ v, lookup_var bs x = .Ok v ∧ O.has_type R.program (.Env [] bs) v T = true := by
  obtain ⟨w, hw, hQ⟩ := bind_lookup_typed (Q := fun v T =>
      O.has_type R.program (Env.Env [] (R.bindsOf vs)) v T = true)
    (inTys R) vs bs (by rw [inTys, List.map_map]; exact hbs)
    (by
      rw [inTys, List.map_map]
      exact h.1.imp fun _ _ hv => by rcases hv with hv | hv; exacts [hv.2.1, hv.1])
    x T hx
  rw [bindsOf_eq hbs] at hQ
  exact ⟨w, hw, hQ⟩

/-- The values of the free variables of an expression of `sideVars`, in a solution. -/
theorem sideVars_typed (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {e : Expr} (hv : sideVars R e = true)
    {x : Id} (hx : x ∈ fvE e) :
    ∃ T v, (inTys R).lookup x = some T ∧ lookup_var bs x = .Ok v ∧
      TCV O R.program (erase T) v := by
  have h1 := List.all_eq_true.mp hv x hx
  split at h1
  · next T hT =>
    obtain ⟨v, hl, ht⟩ := inTys_typed h hbs hT
    refine ⟨T, v, hT, hl, ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h1
    rcases h1 with ha | ⟨⟨hf, hk⟩, hq⟩
    · exact (funPlain_of_has_type hO hTW ha ht).2
    · exact tcv_of_has_type_nil hO hTW (hasTyFieldsB_ok hf) hk (eqCovB_ok hq) ht
  · cases h1

/-- The bindings of a solution are of the types of `sideCtx`, and bind the free variables that it
has. -/
theorem sideCtx_ok (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {e : Expr} (hv : sideVars R e = true) :
    CtxV O R.program (sideCtx R e) bs ∧ CtxBound (sideCtx R e) bs e := by
  have hvars := fun {x} => sideVars_typed (x := x) hO hTW h hbs hv
  refine ⟨fun x T a hx ha => ?_, fun x hx => ?_⟩
  · obtain ⟨hm, T0, hT0, rfl⟩ := ibVarTy_sideCtx hx
    obtain ⟨T1, v1, hT1, hl, hv1⟩ := hvars hm
    rw [hT0] at hT1; cases hT1
    rw [ha] at hl; cases hl
    rwa [erase_erase]
  · have hm := fvE_sound _ hx
    obtain ⟨T1, v1, hT1, hl, -⟩ := hvars hm
    exact ⟨fun _ => ⟨v1, hl⟩, fun _ => by rw [sideCtx, ibVarTy_sideCtx_of hm hT1]; rfl⟩

/-- The bindings of a solution have values of one class each for the variables of `sideSame`. -/
theorem sideCtx_same [ByResults] (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    (hR : ResTold O R.program) {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {e : Expr} (hv : sideVars R e = true)
    (hs : sideSame R e = true) : EnvSame O R.program (sideCtx R e) bs bs := by
  intro x T hx
  obtain ⟨hm, T0, hT0, rfl⟩ := ibVarTy_sideCtx hx
  obtain ⟨T1, v, hT1, hl, hv1⟩ := sideVars_typed hO hTW h hbs hv hm
  rw [hT0] at hT1; cases hT1
  refine .inl ⟨v, v, hl, hl, .step (cstep_self ?_)⟩
  rw [erase_erase]
  simp only [sideSame, Bool.and_eq_true] at hs
  have h1 := List.all_eq_true.mp hs.1.1 x hm
  rw [hT0] at h1
  simp only [Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · exact (val_fo (P := R.program) (T := erase T0) h1 hv1).selfT
  · obtain ⟨w, hw, ht⟩ := inTys_typed h hbs hT0
    rw [hl] at hw; cases hw
    have he : erase T0 = T0 := toldTy_erase (P := R.program) h1
    rw [he]
    exact ((hR _ h1 _ _).1 ht).selfT

/-- A variable that the input types as a function value has a value at every argument of the types
of its parameters, where functions are total. -/
theorem inTys_total (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    (htot : R.total = true) {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {x : Id} {Ts : List Ty} {U : Ty}
    (hx : (inTys R).lookup x = some (.FunctionType Ts U))
    {w : Value} (hw : lookup_var bs x = .Ok w) {ys : List Value}
    (hh : O.have_types R.program (.Env [] bs) ys Ts = true) :
    ∃ a, Has O R.program w ys a := by
  obtain ⟨w', hw', ht⟩ := inTys_typed h hbs hx
  rw [hw] at hw'; cases hw'
  have hP : R.program = .Program R.funs R.ctors R.sorts R.interps
      (if R.extEq then .ExtensionalEquality else .NoFunctionEquality) .TotalFunctions := by
    simp [InputRead.program, htot]
  rw [hP] at ht hh hTW ⊢
  exact has_of_total hO hTW ht hh

/-- The semantics gives types of `Sh` exactly the values of type-checked closures, position by
position. -/
theorem have_types_sh (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {Ts : List Ty}
    (hT : ∀ T ∈ Ts, Sh P T) (E : List Binding) (xs : List Value) :
    O.have_types P (.Env [] E) xs Ts = true ↔ TCVL O P Ts xs := by
  rw [Inox.Lowered.have_types_iff hO hTW, tcvl_iff_forall₂]
  exact forall₂_congr_mem fun v _ T hm => has_type_sh_tcv hO hTW (hT T hm) E v

/-- The function values of `sideFuns` have values at every argument, where functions are total. -/
theorem sideFuns_ok (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    (htot : R.total = true) {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) (e : Expr) :
    FunsV (.none O) O R.program (sideFuns R e) bs := by
  intro f As w hf hw xs hx
  obtain ⟨y, -, hy⟩ := List.mem_filterMap.mp (Inox.Lowered.mem_of_lookup hf)
  split at hy
  rotate_left
  · cases hy
  next As' U' hT =>
  split at hy
  rotate_left
  · cases hy
  next hsh =>
  cases hy
  replace hsh : ∀ T ∈ As, Sh R.program T := List.all_eq_true.mp hsh
  exact inTys_total hO hTW htot h hbs hT hw
    ((have_types_sh hO hTW hsh bs xs).2 (tcvl_sh hO hsh hx))

/-- What `sideKnown` says holds in every solution of the input where the condition does. -/
theorem sideKnown_ok (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {c : Expr}
    (hc : ∃ k, feval noGraph O R.program k (.Env [] bs) c = .Ok (.BoolV true)) (e : Expr) :
    KnownV (.none O) O R.program [] (sideKnown R c e) bs := by
  obtain ⟨k, hc⟩ := hc
  refine knownV_assume ?_ (Inox.Truth.feval_sound_guarded hO hTW hc)
  have hq : KnownV (.none O) O R.program [] (queryKnown R.query) bs := by
    obtain ⟨-, bs', hbs', hq⟩ := h
    rw [hbs] at hbs'
    cases hbs'
    exact queryKnown_ok hO hTW.toAnswered hq
  refine ⟨?_, hq.vals, hq.trues⟩
  dsimp only
  split
  · next ht => exact sideFuns_ok hO hTW ht h hbs e
  · exact fun _ _ _ hf => by simp at hf

/-- The variables of `sideTys` have values of their types for the semantics, where functions are
total. -/
theorem sideTys_ok [ByResults] (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (htot : R.total = true) {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) (e : Expr) :
    TysV O R.program (sideTys R e) bs := by
  refine ⟨fun _ => ⟨hO, hTW, by simp [InputRead.program, TotalFns, htot]⟩, fun x T hx => ?_⟩
  obtain ⟨y, hy, he⟩ := List.mem_filterMap.mp (Inox.Lowered.mem_of_lookup hx)
  split at he
  rotate_left
  · cases he
  next T' hT =>
  split at he
  rotate_left
  · cases he
  next hin =>
  cases he
  obtain ⟨w, hw, ht⟩ := inTys_typed h hbs hT
  have ht := (have_types_inTy hO hTW (Ts := [T]) (xs := [w]) (by simpa using hin) bs []
    (by simp [(Inox.Lowered.have_types_iff hO hTW), ht]))
  cases ht with | cons ht _ => exact ⟨w, hw, ht⟩

/-- An expression of `sideTy` has a value, of the type, in every solution of the input where the
condition holds. -/
theorem side_value [ByResults] (hO : O.Sound) (hRsp : O.Respects) {R : InputRead} [KeepsAdmitted O R.program]
    (hTW : O.TypingWF R.program)
    {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {c : Expr}
    (hc : ∃ k, feval noGraph O R.program k (.Env [] bs) c = .Ok (.BoolV true)) {e : Expr} {T : Ty}
    (hR : ByResults.on → ResultsOk O R.program) (he : sideTy R c e T = true) :
    ∃ v m, feval noGraph O R.program m (.Env [] bs) e = .Ok v ∧ CVal O R.program T v := by
  simp only [sideTy, Bool.and_eq_true] at he
  obtain ⟨⟨⟨hv, hon⟩, hval⟩, ht⟩ := he
  split at ht
  rotate_left
  · cases ht
  next U hU =>
  simp only [Bool.and_eq_true] at ht
  obtain ⟨ht, hp⟩ := ht
  rw [← Inox.Lowered.tyEq_eq _ _ _ ht]
  obtain ⟨hV, hB⟩ := sideCtx_ok hO hTW h hbs hv
  have hGT := gtOk_of_instances_ok (lamGt_ok R e)
  obtain ⟨v, ⟨m, hm⟩, -⟩ := valuedS_sound (A := .none O) (evalOk_of_sound hO) hGT _ tyAgree_nil (.inl fun _ _ => trivial) _ _ _ e bs hval
    ((lamsOk_none (O := O)).root (.inl fun _ _ => trivial)) rooted_self (fun x T a hx ha => (hV x T a hx ha).weak) hB
    (sideKnown_ok hO hTW h hbs hc e)
    (by split
        · next ht => exact sideTys_ok hO hTW ht h hbs e
        · exact tysV_nil)
  have : CollsOk (.admitted O R.program) (O.withAnswers O.answer) R.program :=
    KeepsAdmitted.collsWith hTW.consistentC
  refine ⟨v, m, Inox.Complete.feval_of_eval hO hRsp hTW hm,
    eval_with_tcva hO O.answer hGT hU (KeepsAdmitted.lamsOk hO hGT hp) hV hB
      tyAgree_nil (.inr tysOk_nil) (n := m) (tys := []) (by rw [eval_with_answer]; exact hm), fun on => ?_⟩
  -- where the classes go by results, it is of one class with itself
  have hs : sideSame R e = true := by simpa [on] using hon
  have hB' : CtxBound (sideCtx R e) bs (.Lambda [] e) := fun x hx =>
    hB x (by simpa [occurs_free, occurs_free_params, mem_id, param_ids] using hx)
  have hE := sideCtx_same hO hTW (hR on).told h hbs hv hs
  simp only [sideSame, Bool.and_eq_true] at hs
  replace hs := (⟨hs.1, (sameB_defs _ _).trans hs.2⟩ : _ ∧ sameB R.program _ _ _ = true)
  obtain ⟨_, _, _, hc⟩ := (evalSame_of_check on hO hTW hGT hU (KeepsAdmitted.lamsOk hO hGT hp) hs.2).nil hGT hU
    hB' hB' hE hm
  exact (csame_val hc).1.2 on

/-- The condition that holds. -/
def noCond : Expr := .And []

theorem noCond_holds {O : Oracle} {P : Program} {bs : List Binding} :
    ∃ k, feval noGraph O P k (.Env [] bs) noCond = .Ok (.BoolV true) :=
  ⟨0, by rw [noCond, fevalA, feval_andA]⟩

/-- The function value of `e`, of `sideTy` at `FunctionType Ts U`, has a value at every argument,
where functions are total and the classes don't go by results: `e` is a variable of the type, or an expression of `totS`, where the
semantics types the parameters, of `inTy`, and the variables of the input. -/
def sideTotal [ByResults] (R : InputRead) (c e : Expr) (Ts : List Ty) (U : Ty) : Bool :=
  (match e with
  | .Variable x => ((inTys R).lookup x).any fun T => Inox.Lowered.tyEq 100 T (.FunctionType Ts U)
  | _ => false) ||
  Ts.all (inTy R.program) &&
    totS R.funs R.ctors R.sorts (instL (lamGt R e)) 1000 [] (sideTys R e) (sideKnown R c e) (sideCtx R e)
      e Ts

/-- Where the classes go by results, a function value that they speak of has a value at every such
argument, where functions are total. -/
theorem val_total [ByResults] (on : ByResults.on) {P : Program} (htot : TotalFns P) {Ts : List Ty}
    {U : Ty} {v : Value} (hv : CVal O P (.FunctionType Ts U) v) {ys : List Value} (hy : CVals O P Ts ys) :
    ∃ a, Has O P v ys a := by
  have h := perT_fn (hv.2 on)
  obtain ⟨n, r, hr⟩ := (h.2.2 ys ys (hy.2 on)).1 htot
  exact ⟨r, n, hr⟩

/-- A function value of `sideTotal` has a value at arguments of the types of its parameters, where
functions are total. -/
theorem side_total [ByResults] (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program)
    (htot : R.total = true)
    {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {c : Expr}
    (hc : ∃ k, feval noGraph O R.program k (.Env [] bs) c = .Ok (.BoolV true)) {e : Expr}
    {Ts : List Ty} {U : Ty}
    (hs : sideVars R e = true) (he : sideTotal R c e Ts U = true) {v : Value}
    {m : Int}
    (hev : feval noGraph O R.program m (.Env [] bs) e = .Ok v)
    {ys : List Value} (hyt : TCVL O R.program Ts ys)
    (hyh : O.have_types R.program (.Env [] bs) ys Ts = true) :
    ∃ a, Has O R.program v ys a := by
  simp only [sideTotal, Bool.or_eq_true, Bool.and_eq_true] at he
  rcases he with he | ⟨hTs, he⟩
  · split at he
    · next x =>
      obtain ⟨T, hT, he⟩ := (Option.any_eq_true _ _).mp he
      rw [Inox.Lowered.tyEq_eq _ _ _ he] at hT
      simp only [fevalA, env_vars] at hev
      exact inTys_total hO hTW htot h hbs hT hev hyh
    · cases he
  · replace hTs : ∀ T ∈ Ts, inTy R.program T = true := List.all_eq_true.mp hTs
    obtain ⟨hV, hB⟩ := sideCtx_ok hO hTW h hbs hs
    exact totS_sound (evalOk_of_sound hO) hO hTW (by simp [InputRead.program, TotalFns, htot])
      (gtOk_of_instances_ok (lamGt_ok R e)) (fun T hT => inTy_erase (hTs T hT)) _ tyAgree_nil _ _ _ e bs he
      (fun x T a hx ha => (hV x T a hx ha).weak) hB (sideKnown_ok hO hTW h hbs hc e)
      (sideTys_ok hO hTW htot h hbs e) (Inox.Truth.feval_sound_guarded hO hTW hev) ys hyt.weak
      ((Inox.Lowered.have_types_iff hO hTW).2 (have_types_inTy hO hTW hTs bs [] hyh))

/-- An expression of `sideVars` has the same value in bindings that extend those of a solution. -/
theorem side_agree {R : InputRead} {vs : List Value} {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {e : Expr} (hs : sideVars R e = true)
    (cs : List Binding) : Inox.Local.Agree e bs (bs ++ cs) := fun z hz => by
  have h1 := List.all_eq_true.mp hs z (fvE_sound _ hz)
  split at h1
  · next T hT =>
    have hm : z ∈ R.vars.map Prod.fst := by
      obtain ⟨p, hp, he⟩ := List.mem_map.mp (Inox.Lowered.mem_of_lookup hT)
      cases he
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
    obtain ⟨v, hv⟩ := lookup_bind_all_mem hbs z hm
    rw [hv, lookup_append_of_ok hv]
  · cases h1

theorem sideTy_vars [ByResults] {R : InputRead} {c e : Expr} {T : Ty} (h : sideTy R c e T = true) :
    sideVars R e = true := by
  simp only [sideTy, Bool.and_eq_true] at h
  exact h.1.1.1

end Inox.Joined
