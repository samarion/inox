/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.PiTypings
public import Inox.Joined.RefHolds
public import Inox.Joined.Held
public import Inox.SameAlike
import all Inox.Semantics
import all Inox.FEval

@[expose] public section

/-!
# The refinements of the results of the function values of the input, at their applications

Where a variable of the input is of a type of functions whose result is refined, the predicate of the
refinement holds of the result of each application of its value to arguments of the types of the parameters,
where the functions of the program are total: the application has a result in the semantics, which is of the
refined type (`fnRef_holds_on`). This holds on any graph `Gs` that answers the applications of the value by
their results in the semantics (`AnswersApps`), as the graph of the input with quotients does for the function
values that the solver answers (`answersApps_classGraph`), and that gives the predicate its value in the
semantics (`RefsOn`). The same holds of a dependent type of functions of one parameter, whose refinement reads
the argument (`piRef_holds_on`).

The arguments are the values of expressions of the input on `Gs`, of the types of the parameters
(`appArgTy_eval`): variables of the input, of any type, literals and tuples of these.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge

/-- The graph `G` answers the applications of the function value `v` by results that they have in the
semantics, where they have one. -/
def AnswersApps (G : Graph) (O : Oracle) (P : Program) (v : Value) : Prop :=
  ∃ g, G.app v = some g ∧ ∀ vs n w, fapply noGraph O P n v vs = .Ok w →
    ∃ w' n', g vs = .Ok w' ∧ fapply noGraph O P n' v vs = .Ok w'

open Classical in
/-- The graph of the input with quotients answers the function values of `F` by their results. -/
theorem answersApps_classGraph {O : Oracle} {P : Program} {ch : Value → Value} {A : Id → Option (List Ty)}
    {F : Value → Prop} {v : Value} (hF : F v) : AnswersApps (Inox.Quotient.classGraph O P ch A F) O P v := by
  refine ⟨_, Inox.Quotient.resultApps_some hF, fun vs n w hw => ?_⟩
  have h : ∃ v' n, fapply noGraph O P n v vs = .Ok v' := ⟨w, n, hw⟩
  obtain ⟨n', hn'⟩ := h.choose_spec
  exact ⟨h.choose, n', by simp only [h, dite_true], hn'⟩

section
variable {O : Oracle} {Ps : Program}

/-- The parts of the typing of a value at a type of functions, in any environment. -/
theorem appRef_typedFn (hO : O.Sound) (hT : O.Answered) {env : Env} {v : Value} {ts : List Ty} {u : Ty}
    (h : O.has_type Ps env v (.FunctionType ts u) = true) :
    O.function_has_type Ps env v ts u = true ∧ O.function_terminates Ps env v ts = true := by
  rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type ..) h)] at h
  cases v <;> simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
  exact ⟨h.1.2, h.2.1.1⟩

/-- The parts of the typing of a value at a dependent type of functions, in any environment. -/
theorem appRef_typedPi (hO : O.Sound) (hT : O.Answered) {env : Env} {v : Value} {ps : List Param} {u : Ty}
    (h : O.has_type Ps env v (.PiType ps u) = true) :
    O.pi_has_type Ps env v ps u = true ∧ O.pi_terminates Ps env v ps = true := by
  rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type ..) h)] at h
  cases v <;> simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
  exact ⟨h.1.2, h.2.1.1⟩

/-- A function value of a program with total functions has a result in the semantics on arguments of the
types of its parameters. -/
theorem appRef_fnResult (hO : O.Sound) (hT : O.Answered) (hft : Inox.AsmConverse.ftOf Ps = .TotalFunctions)
    {vars : List Binding} {v : Value} {ts : List Ty} {vs : List Value}
    (h : O.function_terminates Ps (.Env [] vars) v ts = true) (hvs : O.have_types Ps (.Env [] vars) vs ts = true) :
    ∃ n w, apply O Ps true n v vs = .Ok w := by
  obtain ⟨n, w, h⟩ := Inox.Encoded.terminates_at hO hT hft h ((Inox.Encoded.tupleV_iff hO hT).2 hvs)
  exact ⟨n, w, by rw [← apply_with_answer']; exact h⟩

/-- A function value of a program with total functions, of a dependent type, has a result in the semantics on
arguments of the types of its parameters. -/
theorem appRef_piResult (hO : O.Sound) (hT : O.Answered) (hft : Inox.AsmConverse.ftOf Ps = .TotalFunctions)
    {env : Env} {v : Value} {ps : List Param} {vs : List Value}
    (h : O.pi_terminates Ps env v ps = true) (hvs : O.params_have_types Ps env vs ps = true) :
    ∃ n w, apply O Ps true n v vs = .Ok w := by
  have c := (hT.det hO (q := .pi_terminates Ps env v ps) h).rhs hT.consistentC
  obtain ⟨_, _, _, _, _, ft⟩ := Ps
  simp only [Inox.AsmConverse.ftOf] at hft
  subst hft
  simp only [Oracle.rhsWith, decide_eq_true_eq] at c
  have c := c vs
  have av : O.answer (.params_have_types _ env vs ps) = true := hvs
  rw [av] at c
  obtain ⟨n, w, hw⟩ : ∃ n w, apply_with O O.answer _ true n v vs = .Ok w := by simpa using c
  exact ⟨n, w, by rw [← apply_with_answer']; exact hw⟩

/-- The result of a function value of a type of functions of a refined result, on arguments of the types of the
parameters, satisfies the predicate of the refinement. -/
theorem fn_ref_holds_list (hO : O.Sound) (hTW : O.Answered) {env : Env} {f res : Value} {As : List Ty}
    {U : Ty} {r : Id} {p : Expr} {fuel : Int} {vs : List Value}
    (hT : O.has_type Ps env f (.FunctionType As (.RefinementType r U p)) = true)
    (hA : O.have_types Ps env vs As = true) (ha : apply O Ps true fuel f vs = .Ok res) :
    O.holds Ps (env_bind env r res) p = true := by
  have hf := (appRef_typedFn hO hTW hT).1
  (rw [(hTW.so hO).function_has_type] at hf <;> try twf)
  simp only [decide_eq_true_eq] at hf
  have := hf vs fuel res
  simp only [ha, hA, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
  have h2 := this.2
  (rw [(hTW.so hO).has_type] at h2 <;> try twf)
  simp only [Bool.and_eq_true] at h2
  exact h2.2

variable {Gs : Graph}

/-- `p` holds in the environment `env'` on `Gs` where it holds there in the semantics and `Gs` gives it its value. -/
theorem holds_on {ok : Expr → Bool} {fn : Bool} (hR : RefsOn Gs O Ps ok fn) (hTW : O.TypingWF Ps) (hO : O.Sound)
    {env' : Env} {p : Expr} (hok : ok p = true) (hb : boolValued p = true)
    (h : O.holds Ps env' p = true) : ∃ m, fevalA (asmC Gs O Ps) Gs O Ps m env' p = .Ok (.BoolV true) := by
  (rw [(hTW.so hO).holds _ _ _ (hTW.wf h)] at h)
  simp only [decide_eq_true_eq, Bool.and_eq_true] at h
  obtain ⟨f0, w0, hf0, hw0⟩ := h
  obtain ⟨m, hm⟩ := hR.value _ p hok f0 w0 hf0
  obtain ⟨b, rfl⟩ := fevalA_boolValued hb hm
  simp only [value_holds] at hw0
  subst hw0
  exact ⟨m, hm⟩

/-- **The refinement of the result of a function value of the input holds of its application**, on a graph
that answers its applications by their results in the semantics and gives the predicate its value: the
application of the variable `x` of the value `v`, of a type of functions of a refined result, to the expressions
`es`, whose values are of the types of the parameters, where the functions of the program are total. -/
theorem fnRef_holds_on (hO : O.Sound) (hTW : O.TypingWF Ps) (hD : Decides O Ps)
    (hft : Inox.AsmConverse.ftOf Ps = .TotalFunctions) {ok : Expr → Bool} {fn : Bool} (hR : RefsOn Gs O Ps ok fn)
    {bs : List Binding} {x : Id} {v : Value} {As : List Ty} {z : Id} {U : Ty} {p : Expr} {es : List Expr}
    {us : List Value} (hx : lookup_var bs x = .Ok v)
    (hT : O.has_type Ps (.Env [] bs) v (.FunctionType As (.RefinementType z U p)) = true)
    (hG : AnswersApps Gs O Ps v) (hus : O.have_types Ps (.Env [] bs) us As = true)
    (hes : ∃ M : Int, ∀ m, M ≤ m → feval_list Gs O Ps m (.Env [] bs) es = .Ok us)
    (hok : ok p = true) (hb : boolValued p = true) :
    ∃ m, ftruth Gs O Ps m (.Env [] bs) (.Let z (.Application (.Variable x) es) p) = .Ok true := by
  have hA := hTW.toAnswered
  obtain ⟨n, w, hw⟩ := appRef_fnResult hO hA hft (appRef_typedFn hO hA hT).2 hus
  obtain ⟨g, hg, hgw⟩ := hG
  obtain ⟨w', n', hgw', hw'⟩ := hgw us n w (fapply_of_apply hO hD hw)
  have happ := Inox.Truth.fapply_sound_guarded hO hA hw'
  obtain ⟨m0, hm0⟩ := holds_on hR hTW hO hok hb (fn_ref_holds_list hO hA hT hus happ)
  obtain ⟨M, hM⟩ := hes
  let m := max (max M 1) m0
  refine ⟨m, ?_⟩
  have hpf : Inox.FMono.propForm (.Let z (.Application (.Variable x) es) p) = false := rfl
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hpf]
  have hbody := (Inox.FMono.feval_mono_all (G := Gs) (P := Ps) hO (show m0 ≤ m by omega) p
    (env_bind (.Env [] bs) z w')).ok hm0
  have hl := hM m (by omega)
  have h1 : fevalA (asmC Gs O Ps) Gs O Ps m (.Env [] bs) (.Let z (.Application (.Variable x) es) p) =
      .Ok (.BoolV true) := by
    rw [fevalA]
    rw [fevalA]
    simp only [show fevalA (asmC Gs O Ps) Gs O Ps m (.Env [] bs) (.Variable x) = .Ok v by
      rw [fevalA]; simpa [env_vars] using hx]
    rw [hl]
    dsimp only
    unfold fapplyA
    simp only [hg, show ¬ (m ≤ 0) by omega, ite_false, hgw']
    exact hbody
  rw [h1]
  rfl

/-- **The refinement of the result of a function value of a dependent type holds of its application** to the
expression `e`, bound to the parameter `a` as the refinement reads it, whose value is of the type of the
parameter: `fnRef_holds_on` for a dependent type of one parameter. -/
theorem piRef_holds_on (hO : O.Sound) (hTW : O.TypingWF Ps) (hD : Decides O Ps)
    (hft : Inox.AsmConverse.ftOf Ps = .TotalFunctions) {ok : Expr → Bool} {fn : Bool} (hR : RefsOn Gs O Ps ok fn)
    {bs : List Binding} {x a : Id} {v : Value} {A : Ty} {z : Id} {U : Ty} {p : Expr} {e : Expr}
    {u : Value} (hx : lookup_var bs x = .Ok v) (hax : a ≠ x)
    (hT : O.has_type Ps (.Env [] bs) v (.PiType [.Param a A] (.RefinementType z U p)) = true)
    (hG : AnswersApps Gs O Ps v) (hu : O.has_type Ps (.Env [] bs) u A = true)
    (he : ∃ M : Int, ∀ m, M ≤ m → feval Gs O Ps m (.Env [] bs) e = .Ok u)
    (hok : ok p = true) (hb : boolValued p = true) :
    ∃ m, ftruth Gs O Ps m (.Env [] bs)
      (.Let a e (.Let z (.Application (.Variable x) [.Variable a]) p)) = .Ok true := by
  have hA := hTW.toAnswered
  have hus : O.params_have_types Ps (.Env [] bs) [u] [.Param a A] = true :=
    hA.params_cons_up hO hu (hO.params_of_det Oracle.Det.params_nil)
  obtain ⟨n, w, hw⟩ := appRef_piResult hO hA hft (appRef_typedPi hO hA hT).2 hus
  obtain ⟨g, hg, hgw⟩ := hG
  obtain ⟨w', n', hgw', hw'⟩ := hgw [u] n w (fapply_of_apply hO hD hw)
  have happ := Inox.Truth.fapply_sound_guarded hO hA hw'
  have hh := pi_ref_holds hO hA hT hu happ
  obtain ⟨m0, hm0⟩ := holds_on hR hTW hO hok hb hh
  obtain ⟨M, hM⟩ := he
  let m := max (max M 1) m0
  refine ⟨m, ?_⟩
  have hpf : Inox.FMono.propForm (.Let a e (.Let z (.Application (.Variable x) [.Variable a]) p)) = false := rfl
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hpf]
  have hbody := (Inox.FMono.feval_mono_all (G := Gs) (P := Ps) hO (show m0 ≤ m by omega) p
    (.Env [] (.Binding z w' :: .Binding a u :: bs))).ok hm0
  have hx2 : lookup_var (env_vars (env_bind (.Env [] bs) a u)) x = .Ok v := by
    simp [env_bind, env_vars, lookup_var, Ne.symm hax, hx]
  have h1 : fevalA (asmC Gs O Ps) Gs O Ps m (.Env [] bs)
      (.Let a e (.Let z (.Application (.Variable x) [.Variable a]) p)) = .Ok (.BoolV true) := by
    rw [fevalA, hM m (by omega)]
    dsimp only
    rw [fevalA]
    have hav : fevalA (asmC Gs O Ps) Gs O Ps m (env_bind (.Env [] bs) a u) (.Variable a) = .Ok u := by
      rw [fevalA]; simp [env_bind, env_vars, lookup_var]
    rw [app_eval hx2 hav]
    unfold fapplyA
    simp only [hg, show ¬ (m ≤ 0) by omega, ite_false, hgw']
    simpa [env_bind] using hbody
  rw [h1]
  rfl

end

/-! ## The arguments -/

mutual
/-- The type of the value of the argument `e` of an application, where it is a variable that `Γ` types, a
literal or a tuple of such expressions. -/
def appArgTy (Γ : Id → Option Ty) : Expr → Option Ty
  | .Variable y => Γ y
  | .IntegerLiteral _ => some .IntegerType
  | .BooleanLiteral _ => some .BooleanType
  | .Tuple es => (appArgTys Γ es).map .TupleType
  | _ => none
/-- `appArgTy` of each argument. -/
def appArgTys (Γ : Id → Option Ty) : List Expr → Option (List Ty)
  | [] => some []
  | e :: es => match appArgTy Γ e, appArgTys Γ es with
    | some A, some As => some (A :: As)
    | _, _ => none
end

section
variable {O : Oracle} {Ps : Program} {Gs : Graph} {Γ : Id → Option Ty} {bs : List Binding}

mutual
/-- **The arguments of `appArgTy` have values of their types** on any graph, where the variables of the input have
values of their types. -/
theorem appArgTy_eval (hO : O.Sound) (hT : O.Answered)
    (hvs : ∀ y T, Γ y = some T → ∃ v, lookup_var bs y = .Ok v ∧ O.has_type Ps (.Env [] bs) v T = true) :
    ∀ (e : Expr) {A : Ty}, appArgTy Γ e = some A → ∃ u, (∀ m, feval Gs O Ps m (.Env [] bs) e = .Ok u) ∧
      O.has_type Ps (.Env [] bs) u A = true
  | e, A, h => by
    cases e with
    | Variable y =>
      simp only [appArgTy] at h
      obtain ⟨v, hv, hvT⟩ := hvs y A h
      exact ⟨v, fun m => by rw [fevalA]; simpa [env_vars] using hv, hvT⟩
    | IntegerLiteral n =>
      simp only [appArgTy, Option.some.injEq] at h
      subst h
      exact ⟨.IntV n, fun m => by rw [fevalA], (Inox.Lowered.has_type_prim hO hT (Or.inl rfl)).2 rfl⟩
    | BooleanLiteral b =>
      simp only [appArgTy, Option.some.injEq] at h
      subst h
      exact ⟨.BoolV b, fun m => by rw [fevalA], (Inox.Lowered.has_type_prim hO hT (Or.inr (Or.inl rfl))).2 rfl⟩
    | Tuple es =>
      simp only [appArgTy, Option.map_eq_some_iff] at h
      obtain ⟨As, hAs, rfl⟩ := h
      obtain ⟨us, hus, hT'⟩ := appArgTys_eval hO hT hvs es hAs
      exact ⟨.TupleV us, fun m => by rw [fevalA, hus m], (Inox.Encoded.tupleV_iff hO hT).2 hT'⟩
    | _ => simp [appArgTy] at h
/-- `appArgTy_eval` of each argument. -/
theorem appArgTys_eval (hO : O.Sound) (hT : O.Answered)
    (hvs : ∀ y T, Γ y = some T → ∃ v, lookup_var bs y = .Ok v ∧ O.has_type Ps (.Env [] bs) v T = true) :
    ∀ (es : List Expr) {As : List Ty}, appArgTys Γ es = some As → ∃ us,
      (∀ m, feval_list Gs O Ps m (.Env [] bs) es = .Ok us) ∧ O.have_types Ps (.Env [] bs) us As = true
  | [], As, h => by
    simp only [appArgTys, Option.some.injEq] at h
    subst h
    exact ⟨[], fun m => by rw [feval_listA], hO.have_types_of_det Oracle.Det.have_types_nil⟩
  | e :: es, As, h => by
    simp only [appArgTys] at h
    split at h
    · next A As' h1 h2 =>
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨u, hu, huT⟩ := appArgTy_eval hO hT hvs e h1
      obtain ⟨us, hus, husT⟩ := appArgTys_eval hO hT hvs es h2
      exact ⟨u :: us, fun m => by rw [feval_listA, hu m]; dsimp only; rw [hus m],
        hT.have_types_cons_up hO huT husT⟩
    · cases h
end

end

/-! ## The refinements of the applications of the variables of the input -/

/-- The arguments of the applications of the variable `x` in `e`, at any depth. -/
def appsOf (x : Id) (e : Expr) : List (List Expr) :=
  (Inox.Lowered.subExprs 1000 e).filterMap fun
    | .Application (.Variable x') es => if x' == x then some es else none
    | _ => none

/-- The refinement of the result of the application of the variable `x` of the type `T` to the arguments `es`,
as an expression of the input: that of a type of functions, at arguments of the types of its parameters
(`appArgTys`), or that of a dependent type of one parameter, with the parameter bound to the argument. Its
predicate is one whose value `S` gives (`truthOk`), of a Boolean. -/
def appRef (R : InputRead) (S : Inox.Lowered.LSig) (x : Id) (T : Ty) (es : List Expr) : Option Expr :=
  match T with
  | .FunctionType As (.RefinementType z _ p) =>
    if (appArgTys (fun y => (R.vars.lookup y).map (R.tyOf y)) es).any (Inox.tysBeq · As) && truthOk S p && boolValued p then
      some (.Let z (.Application (.Variable x) es) p)
    else none
  | .PiType [.Param a A] (.RefinementType z _ p) => match es with
    | [e] =>
      if (appArgTy (fun y => (R.vars.lookup y).map (R.tyOf y)) e).any (Inox.tyBeq · A) && a != x && truthOk S p && boolValued p then
        some (.Let a e (.Let z (.Application (.Variable x) [.Variable a]) p))
      else none
    | _ => none
  | _ => none

/-- The refinements of the results of the applications of the variables of the input `R` of types of functions
of refined results that its constraints make (`appRef`), of the variables that `okv` selects, where the
functions are total: these hold of every solution (`appRefs_hold`). -/
def appRefs (R : InputRead) (S : Inox.Lowered.LSig) (okv : Id → Bool) : List Expr :=
  if R.total then
    R.vars.flatMap fun (x, _) => if okv x then match R.vars.lookup x with
      | some T => (R.final.flatMap (appsOf x)).filterMap (appRef R S x (R.tyOf x T))
      | none => [] else []
  else []

/-- **The refinements of the applications of the variables of the input hold** (`appRefs`), on a graph that
answers the applications of the function values of the variables by their results in the semantics and gives
the predicates that `S` says it does their values, where the variables have values of their types. -/
theorem appRefs_hold {O : Oracle} {R : InputRead} {S : Inox.Lowered.LSig} {okv : Id → Bool} {Gs : Graph} {fn : Bool}
    (hO : O.Sound) (hTW : O.TypingWF R.program) (hD : Decides O R.program)
    (hR : RefsOn Gs O R.program (truthOk S) fn) {bs : List Binding}
    (hvs : ∀ y T, R.vars.lookup y = some T → ∃ v, lookup_var bs y = .Ok v ∧
      O.has_type R.program (.Env [] bs) v (R.tyOf y T) = true)
    (hG : ∀ y T v, R.vars.lookup y = some T → okv y = true → lookup_var bs y = .Ok v →
      AnswersApps Gs O R.program v) :
    ∀ e ∈ appRefs R S okv, ∃ m, ftruth Gs O R.program m (.Env [] bs) e = .Ok true := by
  have hvs' : ∀ y A, (R.vars.lookup y).map (R.tyOf y) = some A → ∃ v, lookup_var bs y = .Ok v ∧
      O.has_type R.program (.Env [] bs) v A = true := fun y A h => by
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨T, hT, rfl⟩ := h
    exact hvs y T hT
  intro e he
  unfold appRefs at he
  split at he
  swap
  · cases he
  next htot =>
  have hft : Inox.AsmConverse.ftOf R.program = .TotalFunctions := by
    simp [InputRead.program, Inox.AsmConverse.ftOf, htot]
  obtain ⟨⟨x, T0⟩, -, he⟩ := List.mem_flatMap.mp he
  dsimp only at he
  split at he
  swap
  · cases he
  next hokv =>
  split at he
  swap
  · cases he
  next T hxT =>
  obtain ⟨es, -, he⟩ := List.mem_filterMap.mp he
  obtain ⟨v, hv, hvT⟩ := hvs x T hxT
  unfold appRef at he
  split at he
  · next As z U p hT =>
    split at he
    swap
    · cases he
    next hc =>
    cases he
    simp only [Bool.and_eq_true, Option.any_eq_true] at hc
    obtain ⟨⟨⟨As', hAs', hb'⟩, hok⟩, hb⟩ := hc
    cases Inox.tysBeq_eq _ _ hb'
    obtain ⟨us, hus, husT⟩ := appArgTys_eval (Gs := Gs) hO hTW.toAnswered hvs' es hAs'
    rw [hT] at hvT
    exact fnRef_holds_on hO hTW hD hft hR hv hvT (hG x T v hxT hokv hv) husT
      ⟨0, fun m _ => hus m⟩ hok hb
  · next a A z U p hT =>
    split at he
    · next e' =>
      split at he
      swap
      · cases he
      next hc =>
      cases he
      simp only [Bool.and_eq_true, Option.any_eq_true, bne_iff_ne, ne_eq] at hc
      obtain ⟨⟨⟨⟨A', hA', hb'⟩, hax⟩, hok⟩, hb⟩ := hc
      cases Inox.tyBeq_eq _ _ hb'
      obtain ⟨u, hu, huT⟩ := appArgTy_eval (Gs := Gs) hO hTW.toAnswered hvs' e' hA'
      rw [hT] at hvT
      exact piRef_holds_on hO hTW hD hft hR hv hax hvT (hG x T v hxT hokv hv) huT
        ⟨0, fun m _ => hu m⟩ hok hb
    · cases he
  · cases he
