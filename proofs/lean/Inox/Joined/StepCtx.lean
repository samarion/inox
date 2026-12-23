/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Closures
import Inox.Joined.AlwaysValued
import Inox.Joined.FreeVarsComplete
import Inox.Joined.GtOf
import Inox.Joined.StepIn
import Inox.LamBodies

/-!
# Steps inside of the arguments of calls, in the constraints

`stepIn` takes a step at any position of a term whose variables have values of type-checked
closures. Here this is a step of a simplification (`stepC`): on the way to the term, through the
connectives, the quantifiers and the lets around it, the types of the variables are kept (`parCtx`,
`stepLetCtx`), and in the term the step is one of those that hold in both directions (`twoWays`).

The evaluator of the proofs answers the assumptions of propositions by what it finds itself. It is
the evaluation of the oracle of these answers (`mixAns`), so the congruence of closures is asked of
this oracle (`Congr`). Its answers to other questions are free, as evaluation doesn't ask them: the
values of a type are, to it, those of type-checked closures.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Closures
open Inox.Simplified (Fact Step ruleCheck revCheck revCheck_equiv ruleCheck_refines OfTy primValue)

open Classical in
/-- The answers of the evaluator of the proofs to the assumptions of propositions, those of the
types of type-checked closures to whether values are of types, and those of the oracle to the other
questions. Evaluation only asks for the assumptions. -/
noncomputable def mixAns (O : Oracle) (P : Program) : Question → Bool
  | .have_types _ _ vs Ts => decide (TCVL O P Ts vs)
  | .assumption_holds P' env p => Inox.FMono.qaOf (asmC noGraph O P) (.assumption_holds P' env p)
  | .assumption_fails P' env p => Inox.FMono.qaOf (asmC noGraph O P) (.assumption_fails P' env p)
  | q => O.answer q

theorem feval_mix {O : Oracle} {P : Program} (n : Int) (env : Env) (e : Expr) :
    feval noGraph O P n env e = eval (O.withAnswers (mixAns O P)) P true n env e := by
  rw [Inox.FMono.feval_eq_asmC, ← Inox.QEquiv.eval_with_eq]
  exact eval_with_congr (qa := Inox.FMono.qaOf (asmC noGraph O P)) (qa' := mixAns O P) (fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩) n env e

/-! ## The types of the variables -/

/-- The variables of `Γ` have values of type-checked closures of their types, and no type argument
binds a type parameter. -/
def CtxH (O : Oracle) (P : Program) (Γ : List (Id × Ty)) (env : Env) : Prop :=
  ∃ vars, env = .Env [] vars ∧ ∀ x T, ibVarTy Γ x = some T →
    ∃ v, lookup_var vars x = .Ok v ∧ TCV O P (erase T) v

/-- Type-checked closures between types of `gk` take arguments that are the same to results that
are, where the arguments are values of type-checked closures. -/
def Congr (O : Oracle) (P : Program) (gk : Ty → Bool) : Prop :=
  ∀ {Ts : List Ty} {U : Ty} {ps : List Param} {b : Expr} {e : Env},
    (∀ T ∈ Ts, gk T = true) → gk U = true → TCV O P (.FunctionType Ts U) (.ClosureV ps b e) →
    TakesSame (O.withAnswers (mixAns O P)) P ps b e

theorem have_mix {O : Oracle} {P : Program} {Ts : List Ty} {vs : List Value} :
    (O.withAnswers (mixAns O P)).have_types P (.Env [] []) vs Ts = true ↔
      TCVL (O.withAnswers (mixAns O P)) P Ts vs := by
  have hq : (O.withAnswers (mixAns O P)).have_types P (.Env [] []) vs Ts =
      mixAns O P (.have_types P (.Env [] []) vs Ts) :=
    congrFun (Oracle.answer_withAnswers (O := O) (mixAns O P)) (.have_types P (.Env [] []) vs Ts)
  rw [hq]
  unfold mixAns
  exact (@decide_eq_true_iff _ (_)).trans ⟨tcvl_oracle, tcvl_oracle⟩

theorem Congr.known {O : Oracle} {P : Program} {gk : Ty → Bool} (h : Congr O P gk) :
    Known (O.withAnswers (mixAns O P)) P gk where
  typed _ _ := have_mix
  takes hT hU hv := h hT hU (tcv_oracle hv)

/-- Whether the values of the type are of type-checked closures. -/
def ctxTy (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  tcvTy ss (tcvSorts cs ss) (erase T)

/-- `Γ` without the variables `xs`. -/
def dropCtx (xs : List Id) (Γ : List (Id × Ty)) : List (Id × Ty) :=
  Γ.filter fun p => !xs.contains p.1

/-- The types of the parameters `ps`, where their values are of type-checked closures. -/
def parTys (ok : Ty → Bool) : List Param → List (Id × Ty)
  | [] => []
  | .Param x T :: ps => (if ok T then [(x, T)] else []) ++ dropCtx [x] (parTys ok ps)

/-- The types of the variables in the body of a quantifier over `ps`. -/
def parCtx (ok : Ty → Bool) (Γ : List (Id × Ty)) (ps : List Param) : List (Id × Ty) :=
  parTys ok ps ++ dropCtx (param_ids ps) Γ

/-- Whether the free variables of `e` are in `Γ`. -/
def inCtx (Γ : List (Id × Ty)) (e : Expr) : Bool :=
  (fvE e).all fun x => (ibVarTy Γ x).isSome

/-- The types of the variables in the body of a let of `v` for `x`. -/
def stepLetCtx (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef) (Γ : List (Id × Ty))
    (x : Id) (v : Expr) : List (Id × Ty) :=
  match if inCtx Γ v then tcE cs ss (gtOf fns cs ss v) [] Γ v else none with
  | some T => (x, T) :: dropCtx [x] Γ
  | none => dropCtx [x] Γ

theorem ibVarTy_or {Γ Δ : List (Id × Ty)} {x : Id} :
    ibVarTy (Γ ++ Δ) x = (ibVarTy Γ x).or (ibVarTy Δ x) := by
  induction Γ with
  | nil => simp [ibVarTy]
  | cons p Γ ih =>
    obtain ⟨y, T⟩ := p
    simp only [List.cons_append, ibVarTy]
    split
    · simp
    · exact ih

theorem ibVarTy_pair {x : Id} {T : Ty} : ∀ {Γ : List (Id × Ty)}, ibVarTy Γ x = some T → (x, T) ∈ Γ
  | [], h => by simp [ibVarTy] at h
  | (y, U) :: Γ, h => by
    simp only [ibVarTy] at h
    split at h
    · next e => cases h; subst e; exact .head _
    · exact .tail _ (ibVarTy_pair h)

theorem ibVarTy_drop {xs : List Id} {Γ : List (Id × Ty)} {x : Id} {T : Ty}
    (h : ibVarTy (dropCtx xs Γ) x = some T) : x ∉ xs ∧ ibVarTy Γ x = some T := by
  induction Γ with
  | nil => simp [dropCtx, ibVarTy] at h
  | cons p Γ ih =>
    obtain ⟨y, U⟩ := p
    by_cases hy : y ∈ xs
    · have h := ih (by simpa [dropCtx, List.filter_cons, hy] using h)
      refine ⟨h.1, ?_⟩
      simp only [ibVarTy]
      rw [ite_eq_right fun e : x = y => h.1 (e ▸ hy)]
      exact h.2
    · replace h : ibVarTy ((y, U) :: dropCtx xs Γ) x = some T := by
        simpa [dropCtx, List.filter_cons, hy] using h
      simp only [ibVarTy] at h ⊢
      split at h
      · next e => subst e; exact ⟨hy, by simpa using h⟩
      · next e => rw [ite_eq_right e]; exact ih h

section
variable {O : Oracle} {P : Program} (hO : O.Sound) (hTW : O.TypingWF P)

theorem ctxH_drop {Γ : List (Id × Ty)} {xs : List Id} {vars vars' : List Binding}
    (h : CtxH O P Γ (.Env [] vars)) (hv : ∀ y, y ∉ xs → lookup_var vars' y = lookup_var vars y) :
    CtxH O P (dropCtx xs Γ) (.Env [] vars') := by
  obtain ⟨_, e, h⟩ := h
  cases e
  refine ⟨_, rfl, fun x T hx => ?_⟩
  obtain ⟨hx, hT⟩ := ibVarTy_drop hx
  rw [hv x hx]
  exact h x T hT

include hO hTW in
theorem tcv_of_ctxTy {T : Ty} (hT : ctxTy (pCs P) (pSs P) T = true) {E : List Binding} {v : Value}
    (h : openAns O (.has_type P (.Env [] E) v T) = true) : TCV O P (erase T) v := by
  obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
  have := tcv_of_typed hO hTW v [] T E (by rw [QEquiv.resolveT_nil]; exact hT) (open_type hTW h)
  rwa [QEquiv.resolveT_nil] at this

include hO hTW in
theorem parTys_hold {vars : List Binding} :
    ∀ {ps : List Param} {vs : List Value} {vars' bs : List Binding},
      openAns O (.params_have_types P (.Env [] vars') vs ps) = true →
      bind_all (param_ids ps) vs = .Ok bs →
      CtxH O P (parTys (ctxTy (pCs P) (pSs P)) ps) (.Env [] (append_env bs vars))
  | [], _, _, _, _, _ => ⟨_, rfl, fun x T h => by simp [parTys, ibVarTy] at h⟩
  | .Param x T :: ps, [], _, _, _, hb => by simp [param_ids, bind_all] at hb
  | .Param x T :: ps, v :: vs, vars', bs, hp, hb => by
    have hp := open_params hTW hp
    simp only [Oracle.rhsWith, Bool.and_eq_true, env_bind] at hp
    simp only [param_ids, bind_all] at hb
    split at hb
    · next bs' hbs =>
      cases hb
      have ih := ctxH_drop (xs := [x]) (vars' := .Binding x v :: append_env bs' vars)
        (parTys_hold (vars := vars) hp.2 hbs) fun y hy => by
          simp only [List.mem_singleton] at hy
          simp only [lookup_var, hy, dite_false]
      obtain ⟨_, e, ih⟩ := ih
      cases e
      refine ⟨_, rfl, fun y U hy => ?_⟩
      simp only [append_env]
      rw [parTys, ibVarTy_or] at hy
      rcases Option.or_eq_some_iff.1 hy with hy | ⟨_, hy⟩
      · split at hy
        · next hT =>
          simp only [ibVarTy] at hy
          split at hy
          · next e =>
            cases hy; subst e
            exact ⟨v, by simp [lookup_var], tcv_of_ctxTy hO hTW hT hp.1⟩
          · cases hy
        · simp [ibVarTy] at hy
      · exact ih y U hy
    · cases hb
    · cases hb

include hO hTW in
theorem parCtx_hold (Γ : List (Id × Ty)) (ps : List Param) :
    BodyCtx O P (CtxH O P Γ) (CtxH O P (parCtx (ctxTy (pCs P) (pSs P)) Γ ps)) ps := by
  intro tys vars vars' vs bs hH hvs hb
  obtain ⟨_, e, hv⟩ := id hH
  cases e
  have h1 : openAns O (.params_have_types P (.Env [] vars') vs ps) = true := by
    simp only [openAns, decide_eq_true_eq]
    intro hd
    exact absurd ((hTW.detC _ _ hd).symm.trans (hvs ⟨_, hd⟩)) (by simp)
  obtain ⟨_, e, h1⟩ := parTys_hold hO hTW (vars := vars) h1 hb
  cases e
  obtain ⟨_, e, h2⟩ := ctxH_drop (vars' := append_env bs vars) hH
    fun y hy => Inox.Bridge.lookup_bind_not vars hb hy
  cases e
  refine ⟨_, rfl, fun x T hx => ?_⟩
  rw [parCtx, ibVarTy_or] at hx
  rcases Option.or_eq_some_iff.1 hx with hx | ⟨_, hx⟩
  · exact h1 x T hx
  · exact h2 x T hx

theorem inCtx_free {Γ : List (Id × Ty)} {e : Expr} (h : inCtx Γ e = true) {x : Id}
    (hx : occurs_free x e = true) : (ibVarTy Γ x).isSome = true :=
  List.all_eq_true.1 h x (fvE_sound e hx)

theorem ctxH_bound {Γ : List (Id × Ty)} {vars : List Binding} (h : CtxH O P Γ (.Env [] vars))
    {e : Expr} (hi : inCtx Γ e = true) : CtxBound Γ vars e ∧ CtxV O P Γ vars := by
  obtain ⟨_, e, h⟩ := h
  cases e
  refine ⟨fun x hx => ⟨fun hs => ?_, fun _ => inCtx_free hi hx⟩, fun x T a hx ha => ?_⟩
  · obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨v, hv, _⟩ := h x T hT
    exact ⟨v, hv⟩
  · obtain ⟨v, hv, hT⟩ := h x T hx
    rw [ha] at hv
    cases hv
    exact hT

include hO in
theorem stepLetCtx_hold (Γ : List (Id × Ty)) (x : Id) (v : Expr) (n : Int) (env : Env) (w : Value)
    (hH : CtxH O P Γ env) (hw : feval noGraph O P n env v = .Ok w) :
    CtxH O P (stepLetCtx (pCs P) (pSs P) (progFuns P) Γ x v) (env_bind env x w) := by
  obtain ⟨vars, rfl, hv⟩ := id hH
  have hd : CtxH O P (dropCtx [x] Γ) (.Env [] (.Binding x w :: vars)) :=
    ctxH_drop hH fun y hy => by
      simp only [List.mem_singleton] at hy
      simp only [lookup_var, hy, dite_false]
  simp only [env_bind, stepLetCtx]
  split
  · next T hT =>
    simp only [Option.ite_none_right_eq_some] at hT
    obtain ⟨hB, hV⟩ := ctxH_bound hH hT.1
    rw [feval_mix] at hw
    have hE := evalOk_withAnswers (P := P) hO (mixAns O P)
    have := tcv_eval hE.rest hE.call n _ (gtOf_ok P v) [] Γ v T [] vars hT.2
      (fun x T a hx ha => tcv_oracle (hV x T a hx ha)) hB tyAgree_nil w hw
    obtain ⟨_, e, hd⟩ := hd
    cases e
    refine ⟨_, rfl, fun y U hy => ?_⟩
    simp only [ibVarTy] at hy
    split at hy
    · next e => subst e; cases hy; exact ⟨w, by simp [lookup_var], tcv_oracle this⟩
    · exact hd y U hy
  · exact hd

/-! ## The step in the term -/

/-- The bindings of the variables of `Γ`. -/
def keepVars (Γ : List (Id × Ty)) : List Binding → List Binding
  | [] => []
  | .Binding x v :: vs =>
    if (ibVarTy Γ x).isSome then .Binding x v :: keepVars Γ vs else keepVars Γ vs

theorem lookup_keep {Γ : List (Id × Ty)} {x : Id} : ∀ {vs : List Binding},
    ((ibVarTy Γ x).isSome = true → lookup_var (keepVars Γ vs) x = lookup_var vs x) ∧
      ((ibVarTy Γ x).isSome = false → ∀ a, lookup_var (keepVars Γ vs) x ≠ .Ok a)
  | [] => by simp [keepVars, lookup_var]
  | .Binding y v :: vs => by
    have ih := lookup_keep (Γ := Γ) (x := x) (vs := vs)
    constructor <;> intro hx <;> simp only [keepVars] <;> by_cases hxy : x = y
    · subst hxy; simp [hx, lookup_var]
    · split <;> simp only [lookup_var, hxy, dite_false] <;> exact ih.1 hx
    · subst hxy; simpa [hx] using ih.2 hx
    · split
      · simp only [lookup_var, hxy, dite_false]; exact ih.2 hx
      · exact ih.2 hx

/-- The facts of the variables of `Γ`. -/
def ctxFacts (Γ : List (Id × Ty)) : List Fact :=
  Γ.flatMap fun p => match ibVarTy Γ p.1 with
    | some T => .typed p.1 T :: if primOf T then [.prim p.1] else []
    | none => []

theorem ctxFacts_hold {Γ : List (Id × Ty)} {tys : List TypeBinding} {vs : List Binding}
    (hB : Bnd Γ vs) (hV : CtxV O P Γ vs) {n : Int} :
    ∀ f ∈ ctxFacts Γ, f.Holds O P n (.Env tys vs) := by
  intro f hf
  obtain ⟨⟨x, U⟩, _, hf⟩ := List.mem_flatMap.1 hf
  split at hf
  · next T hT =>
    obtain ⟨v, hv⟩ := (hB x).1 (by rw [hT]; rfl)
    have ho := ofTy_of_tcv (hV x T v hT hv)
    rcases List.mem_cons.1 hf with rfl | hf
    · exact ⟨v, hv, by cases P; exact ho⟩
    · split at hf
      · next hp =>
        obtain rfl := List.mem_singleton.1 hf
        exact ⟨v, hv, primOf_value hp ho⟩
      · simp at hf
  · simp at hf

/-- Whether the fact is one of a path (`PathHolds`). -/
def isPath : Fact → Bool
  | .holds _ | .outer _ | .binds _ _ => true
  | _ => false

/-- Whether the fact is one of a path that mentions only variables of `Γ`. -/
def inPath (Γ : List (Id × Ty)) : Fact → Bool
  | .holds e | .outer e => inCtx Γ e
  | .binds x v => (ibVarTy Γ x).isSome && inCtx Γ v
  | _ => false

theorem PathHolds.fact {env : Env} {f : Fact} (hE : EvalOk (O.withAnswers (mixAns O P)) P)
    (hp : isPath f = true) (h : PathHolds (O.withAnswers (mixAns O P)) P env f) :
    ∃ k, ∀ n, k ≤ n → f.Holds O P n env := by
  cases f <;> simp only [isPath, Bool.false_eq_true] at hp
  case binds x v =>
    obtain ⟨m, w, h1, h2⟩ := h
    exact ⟨m, fun n hn => ⟨w, h1, by rw [← h2]; exact (feval_mix n env v).trans (by
      rw [h2]; exact (hE.eval hn v env).ok h2)⟩⟩
  all_goals
    obtain ⟨m, h⟩ := h
    exact ⟨m, fun n hn => (feval_mix n env _).trans ((hE.eval hn _ env).ok h)⟩

/-- The facts of a path hold together with enough fuel. -/
theorem pathH_facts {env : Env} (hE : EvalOk (O.withAnswers (mixAns O P)) P) : ∀ {Fs : List Fact},
    PathH (O.withAnswers (mixAns O P)) P Fs env →
      ∃ k, ∀ n, k ≤ n → ∀ f ∈ Fs.filter isPath, f.Holds O P n env
  | [], _ => ⟨0, fun _ _ f hf => by simp at hf⟩
  | g :: Fs, h => by
    obtain ⟨k, hk⟩ := pathH_facts hE (Fs := Fs) fun f hf => h f (.tail _ hf)
    by_cases hg : isPath g = true
    · obtain ⟨k', hk'⟩ := (h g (.head _)).fact hE hg
      refine ⟨max k k', fun n hn f hf => ?_⟩
      rw [List.filter_cons_of_pos hg] at hf
      rcases List.mem_cons.1 hf with rfl | hf
      · exact hk' n (Int.le_trans (Int.le_max_right _ _) hn)
      · exact hk n (Int.le_trans (Int.le_max_left _ _) hn) f hf
    · exact ⟨k, fun n hn f hf => hk n hn f (by rwa [List.filter_cons_of_neg hg] at hf)⟩

/-- Facts are ones of a path. -/
theorem Fact.Holds.path {env : Env} {f : Fact} {n : Int} (h : f.Holds O P n env) :
    PathHolds (O.withAnswers (mixAns O P)) P env f := by
  cases f <;> try trivial
  case holds e => exact ⟨n, (feval_mix n env e).symm.trans h⟩
  case outer e => exact ⟨n, (feval_mix n env e).symm.trans h⟩
  case binds x v =>
    obtain ⟨w, h1, h2⟩ := h
    exact ⟨n, w, h1, (feval_mix n env v).symm.trans h2⟩

section
variable (cs : List Constructor) (ss : List ADTSort) (GT : List (Id × List Ty × List Ty × Ty))
  (gk : Ty → Bool)

/-- Whether a step of the rule from `t` to `t'` keeps the value of `t`. -/
def oneWay (rule : String) (Fs : List Fact) (t t' : Expr) : Bool :=
  ruleCheck cs ss rule Fs t t' || Inox.Steps.stepCheck rule Fs t t'

/-- The result of the step `s` where it holds in both directions, for variables of the types `Γ` and
under the facts `Gs` of the path: the result has the value of the term, and has none where the term has none, because the rule says so
(`revCheck`), because the step back holds too, or because the term always has a value (`valued`). -/
def twoWays (fns : List FunDef) (s : Step) (Γ : List (Id × Ty)) (Gs : List Fact) (t : Expr) :
    Option Expr :=
  let Fs := ctxFacts Γ ++ Gs.filter isPath
  if oneWay cs ss s.rule Fs t s.result && (revCheck cs ss s.rule Fs t s.result ||
      oneWay cs ss s.rule Fs s.result t || valued fns cs ss GT 200 [] [] Γ t) &&
      selfOk cs ss GT [] gk Γ t then some s.result else none

/-- Whether `e` type checks as a Boolean. -/
def isBoolE (Γ : List (Id × Ty)) (e : Expr) : Bool :=
  match tcE cs ss GT [] Γ e with
  | some .BooleanType => true
  | _ => false

end

section
variable (cs : List Constructor) (ss : List ADTSort) (gk : Ty → Bool)

/-- The Boolean term `e` after the step `s` at the position `p` of it, inside of the arguments of calls, of lambdas
and of all other terms (`stepIn`), where the facts `Fs` hold. -/
def stepArg (fns : List FunDef) (s : Step) (Γ : List (Id × Ty)) (Fs : List Fact)
    (p : List Nat) (e : Expr) : Option Expr :=
  if Inox.FMono.propForm e then none
  else
    let GT := gtOf fns cs ss (.Tuple [e, s.result])
    (stepIn cs ss GT [] gk (twoWays cs ss GT gk fns s) Γ (Fs.filter (inPath Γ)) p e).bind fun e' =>
    if !Inox.FMono.propForm e' && inCtx Γ e && inCtx Γ e' && isBoolE cs ss GT Γ e then some e' else none

/-- Whether the body `e` of a quantifier over the variables `B` has no instances that get stuck: it
is of a form that never does (`noStuck`), or it always has a value (`valued`). -/
def unstuck (fns : List FunDef) (Γ : List (Id × Ty)) (B : List Id) (e : Expr) : Bool :=
  noStuck fns cs (noInvCtor cs ss) B 1000 e ||
    inCtx Γ e && valued fns cs ss (gtOf fns cs ss e) 200 [] [] Γ e

/-- `e` after the step `s0`, inside of the arguments of calls (`stepArg`) of a term under the
connectives, the quantifiers and the lets of `e`. Where the instances of quantifiers that get stuck
don't count, the body of a quantifier that isn't a proposition must be one that doesn't. -/
def stepC (fns : List FunDef) (tot : Bool) (Γ : List (Id × Ty)) (Fs : List Fact) (e : Expr)
    (s0 : Step) : Option Expr :=
  let s := renameStep e s0
  rewriteH (bodyFacts cs ss) (parCtx (ctxTy cs ss)) (stepLetCtx cs ss fns) (fun _ _ => none)
    (fun Γ Fs p e => stepArg cs ss gk fns s Γ Fs p e)
    (fun Γ Fs B p e => if tot || unstuck cs ss fns Γ B e then
      stepArg cs ss gk fns s Γ Fs p e else none) Γ Fs s.pos e

end

include hO in
theorem oneWay_ok {rule : String} {Fs : List Fact} {t t' : Expr}
    (h : oneWay (pCs P) (pSs P) rule Fs t t' = true) :
    Inox.Simplified.Refines (A := asmC noGraph O P) O P Fs t t' := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact ruleCheck_refines hO (by cases P; exact ⟨_, _, _, _, rfl⟩) h
  · exact Inox.Steps.stepCheck_refines hO Inox.FLocal.asmC_local h

include hO in
theorem twoWays_same {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {gk : Ty → Bool}
    (hK : Congr O P gk) (s : Step) (Γ : List (Id × Ty)) (Gs : List Fact) (e e' : Expr)
    (h : twoWays (pCs P) (pSs P) GT gk (progFuns P) s Γ Gs e = some e') :
    SameAt (O.withAnswers (mixAns O P)) P [] Γ Gs e e' := by
  simp only [twoWays, Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true,
    Bool.or_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, rfl⟩ := h
  intro tys vs hσ hB hV hF
  have hE := evalOk_withAnswers (P := P) hO (mixAns O P)
  have hV' : CtxV O P Γ vs := fun x T a hx ha => tcv_oracle (hV x T a hx ha)
  have hs := sameAt_self hE hK.known hGT h3 (Fs := Gs) tys vs hσ hB hV hF
  -- the facts hold with enough fuel, and so does the step
  obtain ⟨k, hk⟩ := pathH_facts hE hF
  have hFs : ∀ n, k ≤ n → ∀ f ∈ ctxFacts Γ ++ Gs.filter isPath, f.Holds O P n (.Env tys vs) :=
    fun n hn f hf => (List.mem_append.1 hf).elim (ctxFacts_hold hB hV' f) (hk n hn f)
  have up : ∀ {m : Int} {t : Expr} {v : Value},
      eval (O.withAnswers (mixAns O P)) P true m (.Env tys vs) t = .Ok v →
      eval (O.withAnswers (mixAns O P)) P true (max m k) (.Env tys vs) t = .Ok v :=
    fun h => (hE.eval (Int.le_max_left _ k) _ _).ok h
  have step : ∀ {t t' : Expr}, oneWay (pCs P) (pSs P) s.rule (ctxFacts Γ ++ Gs.filter isPath) t t' = true →
      ∀ {m : Int} {v : Value}, eval (O.withAnswers (mixAns O P)) P true m (.Env tys vs) t = .Ok v →
      eval (O.withAnswers (mixAns O P)) P true (max m k) (.Env tys vs) t' = .Ok v := by
    intro t t' h m v hv
    have hv := up hv
    rw [← feval_mix] at hv ⊢
    exact oneWay_ok hO h _ _ v (hFs _ (Int.le_max_right _ _)) hv
  refine SameVal.congr (up_eval hE _ _) (up_eval hE _ _) (fun _ => Iff.rfl) (fun x => ⟨fun ⟨m, hm⟩ =>
    ⟨_, step h1 hm⟩, fun ⟨m, hm⟩ => ?_⟩) hs
  rcases h2 with (h2 | h2) | h2
  · refine ⟨max m k, ?_⟩
    have hm := up hm
    rw [← feval_mix] at hm ⊢
    have he : feval noGraph O P (max m k) (.Env tys vs) e =
        feval noGraph O P (max m k) (.Env tys vs) s.result := by
      have hr := oneWay_ok hO h1
      cases P; exact revCheck_equiv rfl hr h2 _ _ (hFs _ (Int.le_max_right _ _))
    rw [he, hm]
  · exact ⟨_, step h2 hm⟩
  · rw [show progFuns P = pFs P by cases P; rfl] at h2
    obtain ⟨v, ⟨j, hj⟩, -⟩ := valued_sound hE hGT 200 hσ [] Γ e vs h2 hV (fun x _ => hB x)
      fun f Ts w hf => by simp at hf
    rw [Up.unique (up_eval hE _ _) hm (step h1 hj)]
    exact ⟨j, hj⟩

/-- `e` is a term whose values are Booleans, and `e'` has the ones that it has. -/
def SameBool (O : Oracle) (P : Program) (env : Env) (e e' : Expr) : Prop :=
  (Inox.FMono.propForm e = false ∧ Inox.FMono.propForm e' = false) ∧
    (∀ m v, feval noGraph O P m env e = .Ok v → ∃ b, v = .BoolV b) ∧
    ∀ m b, feval noGraph O P m env e = .Ok (.BoolV b) →
      ∃ m, feval noGraph O P m env e' = .Ok (.BoolV b)

include hO in
theorem stepArg_same {gk : Ty → Bool}
    (hK : Congr O P gk) {s : Step} {Γ : List (Id × Ty)} {Fs : List Fact} {p : List Nat} {e e' : Expr}
    (h : stepArg (pCs P) (pSs P) gk (progFuns P) s Γ Fs p e = some e') {env : Env}
    (hH : CtxH O P Γ env) {fuel : Int} (hF : ∀ f ∈ Fs, f.Holds O P fuel env) :
    SameBool O P env e e' := by
  simp only [stepArg, Option.ite_none_left_eq_some, Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true, Bool.not_eq_true',
    Bool.not_eq_true] at h
  obtain ⟨hp, e1, h1, ⟨⟨⟨hp', hi⟩, hi'⟩, hT⟩, rfl⟩ := h
  have hGT := gtOf_ok P (.Tuple [e, s.result])
  obtain ⟨vars, rfl, hv⟩ := id hH
  have hE := evalOk_withAnswers (P := P) hO (mixAns O P)
  have hB : Bnd Γ (keepVars Γ vars) := fun x => by
    cases hx : (ibVarTy Γ x).isSome with
    | true =>
      rw [lookup_keep.1 hx]
      obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 hx
      obtain ⟨v, hv, _⟩ := hv x T hT
      simp [hv]
    | false => simpa using lookup_keep.2 hx
  have hV : CtxV (O.withAnswers (mixAns O P)) P Γ (keepVars Γ vars) := fun x T a hx ha => by
    rw [lookup_keep.1 (by rw [hx]; rfl)] at ha
    obtain ⟨v, hv, hT⟩ := hv x T hx
    rw [ha] at hv
    cases hv
    exact tcv_oracle hT
  have ha : ∀ a, inCtx Γ a = true → ∀ m, feval noGraph O P m (.Env [] vars) a =
      eval (O.withAnswers (mixAns O P)) P true m (.Env [] (keepVars Γ vars)) a := fun a ha m => by
    rw [feval_mix]
    exact Inox.Local.eval_local (fun z hz => (lookup_keep.1 (inCtx_free ha hz)).symm) m
  -- the facts hold in the environment of the variables of `Γ`
  have hP : PathH (O.withAnswers (mixAns O P)) P (Fs.filter (inPath Γ)) (.Env [] (keepVars Γ vars)) := by
    intro f hf
    obtain ⟨hm, hi⟩ := List.mem_filter.1 hf
    have hf := hF f hm
    clear hm
    match f, hf, hi with
    | .holds d, hf, hi => exact ⟨fuel, by rw [← ha d hi]; exact hf⟩
    | .outer d, hf, hi => exact ⟨fuel, by rw [← ha d hi]; exact hf⟩
    | .binds x v, ⟨w, h1, h2⟩, hi =>
      simp only [inPath, Bool.and_eq_true] at hi
      exact ⟨fuel, w, (lookup_keep.1 hi.1).trans h1, by rw [← ha v hi.2]; exact h2⟩
  have hs := stepIn_same hE hK.known hGT (twoWays_same hO hGT hK s) p Γ _ e e1 h1 [] _ tyAgree_nil hB hV hP
  refine ⟨⟨hp, hp'⟩, fun m v hv => ?_, fun m b hb => ?_⟩
  · rw [ha e hi] at hv
    unfold isBoolE at hT
    split at hT
    · next ht =>
      have := tcv_eval hE.rest hE.call m _ hGT [] Γ e _ [] _ ht hV (fun x _ => hB x) tyAgree_nil v hv
      have := tcv_valTy this
      simp only [erase] at this
      cases v <;> first | exact ⟨_, rfl⟩ | simp [valTy, baseV] at this
    · cases hT
  · simp only [ha e hi, ha e1 hi'] at hb ⊢
    exact (sameVal_bool hE (up_eval hE _ _) (up_eval hE _ _) hs b).1 ⟨m, hb⟩

/-- Terms that have the same Boolean values hold and fail alike. -/
theorem refinesH_of_bool {H : Env → Prop} {Fs : List Fact} {e e' : Expr}
    (h : ∀ fuel env, H env → (∀ f ∈ Fs, f.Holds O P fuel env) → SameBool O P env e e') :
    RefinesH O P H Fs e e' := by
  intro fuel env r hF hH ht
  obtain ⟨⟨hp, hp'⟩, hb, h⟩ := h fuel env hH hF
  obtain ⟨m, hm⟩ := h fuel r (Inox.FMono.ftruth_bool ht (hb fuel))
  exact ⟨m, by rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hp', hm]; rfl⟩

theorem sameBool_not {env : Env} {e e' : Expr} (h : SameBool O P env e e') :
    SameBool O P env (.Not e) (.Not e') := by
  refine ⟨⟨rfl, rfl⟩, fun m v hv => ?_, fun m b hb => ?_⟩
  · simp only [fevalA] at hv
    split at hv <;> cases hv
    exact ⟨_, rfl⟩
  · simp only [fevalA] at hb
    split at hb <;> cases hb
    next c hc =>
    obtain ⟨k, hk⟩ := h.2.2 m c (Inox.Simplified.eval_bool_ok.1 hc)
    exact ⟨k, by simp only [fevalA, Inox.Simplified.eval_bool_ok.2 hk]⟩

include hO in
theorem unstuck_never {Γ : List (Id × Ty)} {B : List Id} {e : Expr}
    (h : unstuck (pCs P) (pSs P) (progFuns P) Γ B e = true) {env : Env} (hH : CtxH O P Γ env)
    (hB : BoundIn B env) (n : Int) : feval noGraph O P n env e ≠ .Stuck := by
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
    exact noStuck_never rfl (fun _ _ h => h) (fun c hc tps => construct_noinv' hO rfl hc) 1000 B e n
      env h hB
  · rw [Bool.and_eq_true] at h
    obtain ⟨vars, rfl, -⟩ := id hH
    obtain ⟨hb, hv⟩ := ctxH_bound hH h.1
    have hE := evalOk_withAnswers (P := P) hO (mixAns O P)
    have h2 := h.2
    rw [show progFuns P = pFs P by cases P; rfl] at h2
    have hG := gtOf_ok P e
    rw [show progFuns P = pFs P by cases P; rfl] at hG
    obtain ⟨v, ⟨k, hk⟩, -⟩ := valued_sound hE hG 200 tyAgree_nil [] Γ e vars h2
      (fun x T a hx ha => tcv_oracle (hv x T a hx ha)) hb fun f Ts w hf => by simp at hf
    intro hst
    rw [feval_mix] at hst
    have h1 := (hE.eval (Int.le_max_left n k) e (.Env [] vars)).stuck hst
    have h3 := (hE.eval (Int.le_max_right n k) e (.Env [] vars)).ok hk
    rw [h1] at h3
    cases h3

include hO hTW in
/-- The step holds and fails where the constraint does. -/
theorem stepC_refines {gk : Ty → Bool}
    (hK : Congr O P gk) {tot : Bool} (ht : tot = true → partialFns P = false)
    (Γ : List (Id × Ty)) (Fs : List Fact) (e : Expr) (s0 : Step) (e' : Expr)
    (h : stepC (pCs P) (pSs P) gk (progFuns P) tot Γ Fs e s0 = some e') :
    RefinesH O P (CtxH O P Γ) Fs e e' := by
  refine rewriteH_refines (H := CtxH O P) hO (bodyFacts_hold hO hTW) (parCtx_hold hO hTW)
    (stepLetCtx_hold hO) (fun _ _ _ h => by cases h)
    (fun Γ Fs p t t' h => refinesH_of_bool fun _ env hH => stepArg_same hO hK h hH)
    (fun Γ Fs B p t t' h => ?_) Γ Fs _ e e' h
  simp only [Option.ite_none_right_eq_some, Bool.or_eq_true] at h
  obtain ⟨hs, h⟩ := h
  have hb := fun fuel env hH => stepArg_same hO hK h (env := env) hH (fuel := fuel)
  have hn : partialFns P = true → ∀ fuel env, CtxH O P Γ env → BoundIn B env →
      feval noGraph O P fuel env t ≠ .Stuck := by
    intro hp fuel env hH hB
    rcases hs with hs | hs
    · rw [ht hs] at hp; cases hp
    · exact unstuck_never hO hs hH hB fuel
  refine ⟨⟨refinesH_of_bool hb, fun hp fuel env _ hH hB hst => absurd hst (hn hp fuel env hH hB)⟩,
    refinesH_of_bool fun fuel env hH hF => sameBool_not (hb fuel env hH hF),
    fun hp fuel env hF hH hB hst => ?_⟩
  simp only [fevalA, feval_boolA] at hst
  cases hv : feval noGraph O P fuel env t with
  | Ok v => obtain ⟨b, rfl⟩ := (hb fuel env hH hF).2.1 fuel v hv; rw [hv] at hst; cases hst
  | Stuck => exact absurd hv (hn hp fuel env hH hB)
  | OutOfFuel => rw [hv] at hst; cases hst

theorem refinesH_trans (hO : O.Sound) {H : Env → Prop} {Fs : List Fact} {a b c : Expr}
    (h1 : RefinesH O P H Fs a b) (h2 : RefinesH O P H Fs b c) : RefinesH O P H Fs a c := by
  intro fuel env r hF hH ht
  obtain ⟨m, hm⟩ := h1 fuel env r hF hH ht
  exact h2 ((fuel.toNat + m.toNat : Nat) : Int) env r
    (facts_mono hO (show fuel ≤ ((fuel.toNat + m.toNat : Nat) : Int) by omega) hF) hH
    (truth_up hO (show m ≤ ((fuel.toNat + m.toNat : Nat) : Int) by omega) hm)

end

/-! ## The steps of a constraint -/

/-- `e` after the step `s0`, if it holds, by `LamBodies.stepXL` or inside of the arguments of calls
(`stepC`), where the variables of `Γ` have values of their types and the facts `Fs` hold. -/
def stepXC (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef) (fe tot : Bool)
    (gk : Ty → Bool) (Γ : List (Id × Ty)) (Fs : List Fact) (e : Expr) (s0 : Step) : Option Expr :=
  (Inox.LamBodies.stepXL cs ss fns fe Fs e s0).or
    (stepC cs ss gk fns tot Γ Fs e s0)

/-- `e` after the steps, if each of them holds (`stepXC`). -/
def stepsApplyXC (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef) (fe tot : Bool)
    (gk : Ty → Bool) (Γ : List (Id × Ty)) (Fs : List Fact) : List Step → Expr → Option Expr
  | [], e => some e
  | s0 :: steps, e =>
    (stepXC cs ss fns fe tot gk Γ Fs e s0).bind (stepsApplyXC cs ss fns fe tot gk Γ Fs steps)

/-- `e` after the steps that hold (`stepXC`), each where those before it that hold have been
taken. -/
def stepsPartialXC (cs : List Constructor) (ss : List ADTSort) (fns : List FunDef) (fe tot : Bool)
    (gk : Ty → Bool) (Γ : List (Id × Ty)) (Fs : List Fact) : List Step → Expr → Expr
  | [], e => e
  | s0 :: steps, e => stepsPartialXC cs ss fns fe tot gk Γ Fs steps
      ((stepXC cs ss fns fe tot gk Γ Fs e s0).getD e)

section
variable {O : Oracle} {P : Program} (hO : O.Sound) (hTW : O.TypingWF P) {fns : List FunDef}
  {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality}
  {ft : FunctionTypes} (hP : P = .Program fns cs ss is eqm ft) {fe tot : Bool}
  (hfe : fe = false → funEq P = false) (hfe' : fe = true → funEq P = true)
  (ht : tot = true → partialFns P = false) {gk : Ty → Bool} (hK : Congr O P gk)
  (Γ : List (Id × Ty)) (Fs : List Fact)
include hO hTW hP hfe hfe' ht hK

theorem stepXC_refines (e : Expr) (s0 : Step) (e1 : Expr)
    (h : stepXC cs ss fns fe tot gk Γ Fs e s0 = some e1) : RefinesH O P (CtxH O P Γ) Fs e e1 := by
  rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
  · exact refinesH_of (Inox.LamBodies.stepXL_refines hO hTW hP hfe hfe' Fs s0 e e1 h)
  · subst hP
    exact stepC_refines hO hTW hK ht Γ Fs e s0 e1 h

theorem stepsApplyXC_refines : ∀ (steps : List Step) (e e' : Expr),
    stepsApplyXC cs ss fns fe tot gk Γ Fs steps e = some e' → RefinesH O P (CtxH O P Γ) Fs e e'
  | [], e, e', h => by
    simp only [stepsApplyXC, Option.some.injEq] at h; subst h; exact refinesH_of refinesT_refl
  | s0 :: steps, e, e', h => by
    simp only [stepsApplyXC] at h
    obtain ⟨e1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact refinesH_trans hO (stepXC_refines hO hTW hP hfe hfe' ht hK Γ Fs e s0 e1 h1)
      (stepsApplyXC_refines steps e1 e' h2)

theorem stepsPartialXC_refines : ∀ (steps : List Step) (e : Expr),
    RefinesH O P (CtxH O P Γ) Fs e (stepsPartialXC cs ss fns fe tot gk Γ Fs steps e)
  | [], _ => refinesH_of refinesT_refl
  | s0 :: steps, e => by
    simp only [stepsPartialXC]
    refine refinesH_trans hO ?_ (stepsPartialXC_refines steps _)
    cases h : stepXC cs ss fns fe tot gk Γ Fs e s0 with
    | none => exact refinesH_of refinesT_refl
    | some e1 => exact stepXC_refines hO hTW hP hfe hfe' ht hK Γ Fs e s0 e1 h

end

end Inox.Joined
