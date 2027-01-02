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
semantics (`RefsOn`). The same holds of a dependent type of functions, whose refinement reads the arguments
(`piRefs_holds_on`).

The arguments are the values of expressions of the input on `Gs`, of the types of the parameters
(`appArgTy_evalB`): variables of the input, of any type, literals, tuples of these, and constructions of
datatypes without type parameters or invariants whose fields are of closed types (`appAdtOf`). The parameters of a dependent
type are bound to the arguments (`piLets`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge

/-- The graph `G` answers the applications of the function value `v` by results that they have in the
semantics, where they have one. -/
def AnswersApps (G : Graph) (O : Oracle) (P : Program) (v : Value) : Prop :=
  ∃ g, G.app v = some g ∧ (∀ vs n w, fapply noGraph O P n v vs = .Ok w →
    ∃ w' n', g vs = .Ok w' ∧ fapply noGraph O P n' v vs = .Ok w') ∧
    ∀ vs w, g vs = .Ok w → ∃ n, fapply noGraph O P n v vs = .Ok w

open Classical in
/-- The graph of the input with quotients answers the function values of `F` by their results. -/
theorem answersApps_classGraph {O : Oracle} {P : Program} {ch : Value → Value} {A : Id → Option (List Ty)}
    {F : Value → Prop} {v : Value} (hF : F v) : AnswersApps (Inox.Quotient.classGraph O P ch A F) O P v := by
  refine ⟨_, Inox.Quotient.resultApps_some hF, fun vs n w hw => ?_, fun vs w hw => ?_⟩
  · have h : ∃ v' n, fapply noGraph O P n v vs = .Ok v' := ⟨w, n, hw⟩
    obtain ⟨n', hn'⟩ := h.choose_spec
    exact ⟨h.choose, n', by simp only [h, dite_true], hn'⟩
  · split at hw
    · next h =>
      cases hw
      exact h.choose_spec
    · cases hw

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
theorem fnRef_core (hO : O.Sound) (hTW : O.TypingWF Ps) {ok : Expr → Bool} {fn : Bool} (hR : RefsOn Gs O Ps ok fn)
    {bs : List Binding} {x : Id} {v : Value} {As : List Ty} {z : Id} {U : Ty} {p : Expr} {es : List Expr}
    {us : List Value} (hx : lookup_var bs x = .Ok v)
    (hT : O.has_type Ps (.Env [] bs) v (.FunctionType As (.RefinementType z U p)) = true)
    (hus : O.have_types Ps (.Env [] bs) us As = true)
    (hsem : ∃ g w' n', Gs.app v = some g ∧ g us = .Ok w' ∧ fapply noGraph O Ps n' v us = .Ok w')
    (hes : ∃ M : Int, ∀ m, M ≤ m → feval_list Gs O Ps m (.Env [] bs) es = .Ok us)
    (hok : ok p = true) (hb : boolValued p = true) :
    ∃ m, ftruth Gs O Ps m (.Env [] bs) (.Let z (.Application (.Variable x) es) p) = .Ok true := by
  have hA := hTW.toAnswered
  obtain ⟨g, w', n', hg, hgw', hw'⟩ := hsem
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
  obtain ⟨g, hg, hgw, -⟩ := hG
  obtain ⟨w', n', hgw', hw'⟩ := hgw us n w (fapply_of_apply hO hD hw)
  exact fnRef_core hO hTW hR hx hT hus ⟨g, w', n', hg, hgw', hw'⟩ hes hok hb
end

/-! ## The arguments -/

mutual
/-- The type of the value of the argument `e` of an application, where it is a variable that `Γ` types, a
literal, a tuple of such expressions or a construction, without type arguments, of a constructor that `C` gives
the sort and the fields of, with arguments of the types of the fields. -/
def appArgTy (Γ : Id → Option Ty) (C : Id → Option (Id × List Param)) : Expr → Option Ty
  | .Variable y => Γ y
  | .IntegerLiteral _ => some .IntegerType
  | .BooleanLiteral _ => some .BooleanType
  | .Tuple es => (appArgTys Γ C es).map .TupleType
  | .ADT c [] es => match C c with
    | some (s, fs) => if (appArgTys Γ C es).any (Inox.tysBeq · (param_types fs)) then some (.ADTType s []) else none
    | none => none
  | _ => none
/-- `appArgTy` of each argument. -/
def appArgTys (Γ : Id → Option Ty) (C : Id → Option (Id × List Param)) : List Expr → Option (List Ty)
  | [] => some []
  | e :: es => match appArgTy Γ C e, appArgTys Γ C es with
    | some A, some As => some (A :: As)
    | _, _ => none
end

/-- The sort and the fields of the constructor `c` of the input, where the sort has neither type parameters nor an
invariant and the types of the fields mention no variable. -/
def appAdtOf (R : InputRead) (c : Id) : Option (Id × List Param) :=
  match lookup_ctor R.ctors c with
  | .Ok (.Constructor _ s fs) => match lookup_sort R.sorts s with
    | .Ok (.Sort _ [] none _) => if (param_types fs).all (closedIn 100 []) then some (s, fs) else none
    | _ => none
  | _ => none

/-! ## Dependent types of several parameters -/

/-- The expression `b` where the parameters `as` are bound to the arguments `es`, the first one innermost: its
variables are bound as `bind_all` binds the parameters of a function to its arguments. -/
def piLets : List Id → List Expr → Expr → Expr
  | a :: as, e :: es, b => piLets as es (.Let a e b)
  | _, _, b => b

/-- No identifier occurs twice. -/
def distinctB : List Id → Bool
  | [] => true
  | a :: as => !as.contains a && distinctB as

/-- `bs'` has the values of `bs` at the variables that `Γ` types. -/
def ArgsAgree (Γ : Id → Option Ty) (bs' bs : List Binding) : Prop :=
  ∀ y, (Γ y).isSome = true → lookup_var bs' y = lookup_var bs y

section
variable {O : Oracle} {Ps : Program} {Gs : Graph} {Γ : Id → Option Ty} {bs : List Binding}

theorem haveTypes_of (hO : O.Sound) (hT : O.Answered) {env : Env} : ∀ {us : List Value} {As : List Ty},
    List.Forall₂ (fun u A => O.has_type Ps env u A = true) us As → O.have_types Ps env us As = true
  | _, _, .nil => hO.have_types_of_det Oracle.Det.have_types_nil
  | _, _, .cons h hs => hT.have_types_cons_up hO h (haveTypes_of hO hT hs)

theorem evalList_of {bs' : List Binding} (hag : ArgsAgree Γ bs' bs) (m : Int) : ∀ {es : List Expr} {us : List Value},
    List.Forall₂ (fun e u => ∀ bs', ArgsAgree Γ bs' bs → ∀ m, feval Gs O Ps m (.Env [] bs') e = .Ok u) es us →
    feval_list Gs O Ps m (.Env [] bs') es = .Ok us
  | _, _, .nil => by rw [feval_listA]
  | _, _, .cons h hs => by rw [feval_listA, h _ hag m]; dsimp only; rw [evalList_of hag m hs]

mutual
/-- **The arguments of `appArgTy` have values of their types**, the same wherever the variables that `Γ` types have
their values in `bs`. -/
theorem appArgTy_evalB (hO : O.Sound) (hT : O.Answered)
    (hvs : ∀ y T, Γ y = some T → ∃ v, lookup_var bs y = .Ok v ∧ O.has_type Ps (.Env [] bs) v T = true)
    (hC : ∀ c s fs, C c = some (s, fs) → ∀ vs, List.Forall₂ (fun u A => O.has_type Ps (.Env [] bs) u A = true) vs
      (param_types fs) → (∀ m env, fconstructA (asmC Gs O Ps) Gs O Ps m env c [] vs = .Ok (.ADTV c [] vs)) ∧
        O.has_type Ps (.Env [] bs) (.ADTV c [] vs) (.ADTType s []) = true) :
    ∀ (e : Expr) {A : Ty}, appArgTy Γ C e = some A → ∃ u, O.has_type Ps (.Env [] bs) u A = true ∧
      ∀ bs', ArgsAgree Γ bs' bs → ∀ m, feval Gs O Ps m (.Env [] bs') e = .Ok u
  | e, A, h => by
    cases e with
    | Variable y =>
      simp only [appArgTy] at h
      obtain ⟨v, hv, hvT⟩ := hvs y A h
      exact ⟨v, hvT, fun bs' hag m => by
        rw [fevalA]; simpa [env_vars, hag y (by simp [h])] using hv⟩
    | IntegerLiteral n =>
      simp only [appArgTy, Option.some.injEq] at h
      subst h
      exact ⟨.IntV n, (Inox.Lowered.has_type_prim hO hT (Or.inl rfl)).2 rfl, fun _ _ m => by rw [fevalA]⟩
    | BooleanLiteral b =>
      simp only [appArgTy, Option.some.injEq] at h
      subst h
      exact ⟨.BoolV b, (Inox.Lowered.has_type_prim hO hT (Or.inr (Or.inl rfl))).2 rfl, fun _ _ m => by rw [fevalA]⟩
    | Tuple es =>
      simp only [appArgTy, Option.map_eq_some_iff] at h
      obtain ⟨As, hAs, rfl⟩ := h
      obtain ⟨us, hT', hus⟩ := appArgTys_evalB hO hT hvs hC es hAs
      exact ⟨.TupleV us, (Inox.Encoded.tupleV_iff hO hT).2 (haveTypes_of hO hT hT'), fun bs' hag m => by
        rw [fevalA, evalList_of hag m hus]⟩
    | ADT c tps es =>
      cases tps with
      | cons _ _ => simp [appArgTy] at h
      | nil =>
      simp only [appArgTy] at h
      split at h
      · next s fs hc =>
        split at h
        · next hb =>
          cases h
          simp only [Option.any_eq_true] at hb
          obtain ⟨As, hAs, hb⟩ := hb
          cases Inox.tysBeq_eq _ _ hb
          obtain ⟨us, husT, hus⟩ := appArgTys_evalB hO hT hvs hC es hAs
          obtain ⟨hcon, hty⟩ := hC c s fs hc us husT
          exact ⟨_, hty, fun bs' hag m => by rw [fevalA, evalList_of hag m hus]; exact hcon m _⟩
        · cases h
      · cases h
    | _ => simp [appArgTy] at h
/-- `appArgTy_evalB` of each argument. -/
theorem appArgTys_evalB (hO : O.Sound) (hT : O.Answered)
    (hvs : ∀ y T, Γ y = some T → ∃ v, lookup_var bs y = .Ok v ∧ O.has_type Ps (.Env [] bs) v T = true)
    (hC : ∀ c s fs, C c = some (s, fs) → ∀ vs, List.Forall₂ (fun u A => O.has_type Ps (.Env [] bs) u A = true) vs
      (param_types fs) → (∀ m env, fconstructA (asmC Gs O Ps) Gs O Ps m env c [] vs = .Ok (.ADTV c [] vs)) ∧
        O.has_type Ps (.Env [] bs) (.ADTV c [] vs) (.ADTType s []) = true) :
    ∀ (es : List Expr) {As : List Ty}, appArgTys Γ C es = some As → ∃ us,
      List.Forall₂ (fun u A => O.has_type Ps (.Env [] bs) u A = true) us As ∧
      List.Forall₂ (fun e u => ∀ bs', ArgsAgree Γ bs' bs → ∀ m, feval Gs O Ps m (.Env [] bs') e = .Ok u) es us
  | [], As, h => by
    simp only [appArgTys, Option.some.injEq] at h
    subst h
    exact ⟨[], .nil, .nil⟩
  | e :: es, As, h => by
    simp only [appArgTys] at h
    split at h
    · next A As' h1 h2 =>
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨u, huT, hu⟩ := appArgTy_evalB hO hT hvs hC e h1
      obtain ⟨us, husT, hus⟩ := appArgTys_evalB hO hT hvs hC es h2
      exact ⟨u :: us, .cons huT husT, .cons hu hus⟩
    · cases h
end

end

section
variable {O : Oracle} {Ps : Program} {Gs : Graph} {Γ : Id → Option Ty} {bs : List Binding}

theorem piLets_propForm : ∀ (as : List Id) (es : List Expr) (a : Id) (e b : Expr),
    Inox.FMono.propForm (piLets as es (.Let a e b)) = false
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | a' :: as, e' :: es, a, e, b => piLets_propForm as es a' e' (.Let a e b)

theorem piIds_length : ∀ ps : List Param, (param_ids ps).length = ps.length
  | [] => rfl
  | .Param _ _ :: ps => by simp [param_ids, piIds_length ps]

theorem piTypes_length : ∀ ps : List Param, (param_types ps).length = ps.length
  | [] => rfl
  | .Param _ _ :: ps => by simp [param_types, piTypes_length ps]

/-- The variables that `as` doesn't bind have their values past the bindings of `as`. -/
theorem lookup_zipWith_ne : ∀ (as : List Id) (us : List Value) (rest : List Binding) (y : Id), y ∉ as →
    lookup_var (List.zipWith Binding.Binding as us ++ rest) y = lookup_var rest y
  | [], _, _, _, _ => by simp
  | _ :: _, [], _, _, _ => by simp
  | a :: as, u :: us, rest, y, hy => by
    have hne : y ≠ a := fun h => hy (h ▸ List.mem_cons_self ..)
    simp only [List.zipWith_cons_cons, List.cons_append, lookup_var, hne, dite_false]
    exact lookup_zipWith_ne as us rest y fun h => hy (List.mem_cons_of_mem _ h)

theorem bind_all_zipWith : ∀ (as : List Id) (us : List Value), as.length = us.length →
    bind_all as us = .Ok (List.zipWith Binding.Binding as us)
  | [], [], _ => rfl
  | a :: as, u :: us, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp [bind_all, bind_all_zipWith as us h]

/-- The parameters `as` evaluate to their arguments `us` past bindings `pre` of other variables. -/
theorem piVars_evalList {m : Int} : ∀ (as : List Id) (us : List Value) (pre rest : List Binding),
    as.length = us.length → distinctB as = true →
    (∀ a ∈ as, ∀ rest', lookup_var (pre ++ rest') a = lookup_var rest' a) →
    feval_list Gs O Ps m (.Env [] (pre ++ List.zipWith Binding.Binding as us ++ rest)) (as.map .Variable) = .Ok us
  | [], [], _, _, _, _, _ => by rw [List.map_nil, feval_listA]
  | a :: as, u :: us, pre, rest, hl, hd, hpre => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [distinctB, Bool.and_eq_true, Bool.not_eq_true'] at hd
    have hna : a ∉ as := fun h => by rw [List.contains_iff_mem.mpr h] at hd; cases hd.1
    have h1 : lookup_var (pre ++ (Binding.Binding a u :: (List.zipWith Binding.Binding as us ++ rest))) a = .Ok u := by
      rw [hpre a (List.mem_cons_self ..)]
      simp [lookup_var]
    have h2 := piVars_evalList (m := m) as us (pre ++ [.Binding a u]) rest hl hd.2 fun a' ha' rest' => by
      have hne : a' ≠ a := fun h => hna (h ▸ ha')
      rw [List.append_assoc, List.singleton_append, hpre a' (List.mem_cons_of_mem _ ha')]
      simp [lookup_var, hne]
    have e : pre ++ List.zipWith Binding.Binding (a :: as) (u :: us) ++ rest =
        pre ++ [.Binding a u] ++ List.zipWith Binding.Binding as us ++ rest := by simp
    simp only [List.map_cons]
    rw [e, feval_listA, fevalA]
    have h1' : lookup_var (env_vars (.Env [] (pre ++ [.Binding a u] ++ List.zipWith Binding.Binding as us ++ rest))) a =
        .Ok u := by simpa [env_vars] using h1
    rw [h1']
    dsimp only
    rw [h2]

/-- The arguments bound by `piLets`, each of the same value wherever the variables that `Γ` types have those of
`bs`, give the body the environment of `bind_all`. -/
theorem piLets_eval {m : Int} : ∀ (as : List Id) (es : List Expr) (us : List Value),
    as.length = es.length → (∀ a ∈ as, Γ a = none) →
    List.Forall₂ (fun e u => ∀ bs', ArgsAgree Γ bs' bs → ∀ m, feval Gs O Ps m (.Env [] bs') e = .Ok u) es us →
    ∀ b, feval Gs O Ps m (.Env [] bs) (piLets as es b) =
      feval Gs O Ps m (.Env [] (List.zipWith Binding.Binding as us ++ bs)) b
  | [], [], [], _, _, _, b => by simp [piLets]
  | a :: as, e :: es, u :: us, hl, hΓ, .cons hu hus, b => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [piLets]
    rw [piLets_eval as es us hl (fun a' h => hΓ a' (List.mem_cons_of_mem _ h)) hus, fevalA]
    have hag : ArgsAgree Γ (List.zipWith Binding.Binding as us ++ bs) bs := fun y hy =>
      lookup_zipWith_ne as us bs y fun h => by rw [hΓ y (List.mem_cons_of_mem _ h)] at hy; cases hy
    rw [hu _ hag m]
    rfl

/-- The parameters of a dependent type whose types mention none of them have arguments of their types where the
arguments are of the types of the parameters, past any bindings `ext` of the parameters. -/
theorem params_shift (hO : O.Sound) (hT : O.Answered) {N : List Id} :
    ∀ (ps : List Param) (us : List Value) (ext : List Binding),
    (∀ a ∈ param_ids ps, a ∈ N) → (∀ a ∈ N, ∀ A ∈ param_types ps, occurs_free_type a A = false) →
    (∀ b ∈ ext, ∃ a w, b = .Binding a w ∧ a ∈ N) →
    List.Forall₂ (fun u A => O.has_type Ps (.Env [] bs) u A = true) us (param_types ps) →
    O.params_have_types Ps (.Env [] (ext ++ bs)) us ps = true
  | [], [], _, _, _, _, _ => hO.params_of_det Oracle.Det.params_nil
  | .Param a A :: ps, u :: us, ext, hN, hfree, hext, .cons hu hus => by
    have hA : ∀ ext' : List Binding, (∀ b ∈ ext', ∃ a w, b = .Binding a w ∧ a ∈ N) →
        O.has_type Ps (.Env [] (ext' ++ bs)) u A = true := by
      intro ext' h'
      induction ext' with
      | nil => simpa using hu
      | cons b ext' ih =>
        obtain ⟨a', w, rfl, ha'⟩ := h' b (List.mem_cons_self ..)
        rw [List.cons_append, Inox.TypedTerms.has_type_bind hT (hfree a' ha' A (by simp [param_types]))]
        exact ih fun b hb => h' b (List.mem_cons_of_mem _ hb)
    refine hT.params_cons_up hO (hA ext hext) ?_
    have := params_shift hO hT ps us (.Binding a u :: ext)
      (fun a' h => hN a' (by simp [param_ids, h]))
      (fun a' h A' hA' => hfree a' h A' (by simp [param_types, hA']))
      (fun b hb => by
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨a, u, rfl, hN a (by simp [param_ids])⟩
        · exact hext b hb) hus
    simpa [env_bind] using this

/-- The result of a function value of a dependent type of functions of a refined result, on arguments of the
types of the parameters, satisfies the predicate of the refinement where the parameters are bound to the
arguments. -/
theorem pi_ref_holds_list (hO : O.Sound) (hTW : O.Answered) {tys : List TypeBinding} {vars : List Binding}
    {f res : Value} {ps : List Param} {U : Ty} {r : Id} {p : Expr} {fuel : Int} {us : List Value}
    {bsb : List Binding} (hT : O.has_type Ps (.Env tys vars) f (.PiType ps (.RefinementType r U p)) = true)
    (hA : O.params_have_types Ps (.Env tys vars) us ps = true) (hbs : bind_all (param_ids ps) us = .Ok bsb)
    (ha : apply O Ps true fuel f us = .Ok res) :
    O.holds Ps (.Env tys (.Binding r res :: append_env bsb vars)) p = true := by
  (rw [(hTW.so hO).has_type] at hT <;> try twf)
  cases f with
  | ClosureV cps b e =>
    simp only [Bool.and_eq_true] at hT
    obtain ⟨⟨-, hf⟩, -⟩ := hT
    (rw [(hTW.so hO).pi_has_type] at hf <;> try twf)
    simp only [decide_eq_true_eq] at hf
    have := hf us fuel res bsb
    simp only [ha, hA, hbs, decide_true, Bool.not_true, Bool.false_or,
      Bool.and_true, Bool.and_eq_true] at this
    have h2 := this.2
    (rw [(hTW.so hO).has_type] at h2 <;> try twf)
    simp only [Bool.and_eq_true] at h2
    simpa [env_bind, env_types, env_vars] using h2.2
  | _ => simp at hT

/-- **The refinement of the result of a function value of a dependent type holds of its application**, on a graph
that answers its applications by their results in the semantics and gives the predicate its value: the application
of the variable `x` of the value `v` to its parameters, bound to the expressions `es` by `piLets`, whose values are
of the types of the parameters wherever the variables that `Γ` types have their values in `bs`. The parameters are
distinct, not `x`, not typed by `Γ` and mentioned by no type of a parameter. -/
theorem piRefs_core (hO : O.Sound) (hTW : O.TypingWF Ps) {ok : Expr → Bool} {fn : Bool} (hR : RefsOn Gs O Ps ok fn)
    {x : Id} {v : Value} {ps : List Param} {z : Id} {U : Ty} {p : Expr} {es : List Expr} {us : List Value}
    (hx : lookup_var bs x = .Ok v) (hxa : x ∉ param_ids ps) (hd : distinctB (param_ids ps) = true)
    (hΓ : ∀ a ∈ param_ids ps, Γ a = none)
    (hfree : ∀ a ∈ param_ids ps, ∀ A ∈ param_types ps, occurs_free_type a A = false)
    (hT : O.has_type Ps (.Env [] bs) v (.PiType ps (.RefinementType z U p)) = true)
    (hsem : O.params_have_types Ps (.Env [] bs) us ps = true →
      ∃ g w' n', Gs.app v = some g ∧ g us = .Ok w' ∧ fapply noGraph O Ps n' v us = .Ok w')
    (husT : List.Forall₂ (fun u A => O.has_type Ps (.Env [] bs) u A = true) us (param_types ps))
    (hes : List.Forall₂ (fun e u => ∀ bs', ArgsAgree Γ bs' bs → ∀ m, feval Gs O Ps m (.Env [] bs') e = .Ok u) es us)
    (hok : ok p = true) (hb : boolValued p = true) :
    ∃ m, ftruth Gs O Ps m (.Env [] bs) (piLets (param_ids ps) es
      (.Let z (.Application (.Variable x) ((param_ids ps).map .Variable)) p)) = .Ok true := by
  have hA := hTW.toAnswered
  have hlu : us.length = ps.length := by rw [husT.length_eq, piTypes_length]
  have hle : (param_ids ps).length = es.length := by rw [piIds_length, hes.length_eq, hlu]
  have hlu' : (param_ids ps).length = us.length := by rw [piIds_length, hlu]
  have hus : O.params_have_types Ps (.Env [] bs) us ps = true := by
    simpa using params_shift (N := param_ids ps) hO hA ps us [] (fun _ h => h) hfree (by simp) husT
  obtain ⟨g, w', n', hg, hgw', hw'⟩ := hsem hus
  have happ := Inox.Truth.fapply_sound_guarded hO hA hw'
  have hh := pi_ref_holds_list hO hA hT hus (bind_all_zipWith _ _ hlu') happ
  rw [Inox.FLocal.append_env_eq] at hh
  obtain ⟨m0, hm0⟩ := holds_on hR hTW hO hok hb hh
  let m := max m0 1
  refine ⟨m, ?_⟩
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (by
    cases hps : param_ids ps with
    | nil => rfl
    | cons a as => cases es with
      | nil => rfl
      | cons e es => exact piLets_propForm as es a e _)]
  have hbody := (Inox.FMono.feval_mono_all (G := Gs) (P := Ps) hO (show m0 ≤ m by omega) p
    (.Env [] (.Binding z w' :: List.zipWith Binding.Binding (param_ids ps) us ++ bs))).ok hm0
  have hx2 : lookup_var (env_vars (.Env [] (List.zipWith Binding.Binding (param_ids ps) us ++ bs))) x = .Ok v := by
    simp only [env_vars]
    rw [lookup_zipWith_ne _ _ _ _ hxa, hx]
  have h1 : fevalA (asmC Gs O Ps) Gs O Ps m (.Env [] bs) (piLets (param_ids ps) es
      (.Let z (.Application (.Variable x) ((param_ids ps).map .Variable)) p)) = .Ok (.BoolV true) := by
    have := piLets_eval (Gs := Gs) (O := O) (Ps := Ps) (m := m) (param_ids ps) es us hle hΓ hes
      (.Let z (.Application (.Variable x) ((param_ids ps).map .Variable)) p)
    refine this.trans ?_
    have hl := piVars_evalList (Gs := Gs) (O := O) (Ps := Ps) (m := m) (param_ids ps) us [] bs hlu' hd
      (fun _ _ _ => rfl)
    simp only [List.nil_append] at hl
    have happ : fevalA (asmC Gs O Ps) Gs O Ps m (.Env [] (List.zipWith Binding.Binding (param_ids ps) us ++ bs))
        (.Application (.Variable x) ((param_ids ps).map .Variable)) = fapplyA (asmC Gs O Ps) Gs O Ps m v us := by
      rw [fevalA]
      simp only [show fevalA (asmC Gs O Ps) Gs O Ps m (.Env [] (List.zipWith Binding.Binding (param_ids ps) us ++ bs))
        (.Variable x) = .Ok v by rw [fevalA]; exact hx2]
      rw [hl]
    rw [fevalA, happ]
    unfold fapplyA
    simp only [hg, show ¬ (m ≤ 0) by omega, ite_false, hgw']
    simpa [env_bind] using hbody
  rw [h1]
  rfl


/-- `piRefs_core` where the functions of the program are total, on a graph that answers the applications of `v`
by their results. -/
theorem piRefs_holds_on (hO : O.Sound) (hTW : O.TypingWF Ps) (hD : Decides O Ps)
    (hft : Inox.AsmConverse.ftOf Ps = .TotalFunctions) {ok : Expr → Bool} {fn : Bool} (hR : RefsOn Gs O Ps ok fn)
    {x : Id} {v : Value} {ps : List Param} {z : Id} {U : Ty} {p : Expr} {es : List Expr} {us : List Value}
    (hx : lookup_var bs x = .Ok v) (hxa : x ∉ param_ids ps) (hd : distinctB (param_ids ps) = true)
    (hΓ : ∀ a ∈ param_ids ps, Γ a = none)
    (hfree : ∀ a ∈ param_ids ps, ∀ A ∈ param_types ps, occurs_free_type a A = false)
    (hT : O.has_type Ps (.Env [] bs) v (.PiType ps (.RefinementType z U p)) = true)
    (hG : AnswersApps Gs O Ps v)
    (husT : List.Forall₂ (fun u A => O.has_type Ps (.Env [] bs) u A = true) us (param_types ps))
    (hes : List.Forall₂ (fun e u => ∀ bs', ArgsAgree Γ bs' bs → ∀ m, feval Gs O Ps m (.Env [] bs') e = .Ok u) es us)
    (hok : ok p = true) (hb : boolValued p = true) :
    ∃ m, ftruth Gs O Ps m (.Env [] bs) (piLets (param_ids ps) es
      (.Let z (.Application (.Variable x) ((param_ids ps).map .Variable)) p)) = .Ok true := by
  have hA := hTW.toAnswered
  refine piRefs_core hO hTW hR hx hxa hd hΓ hfree hT (fun hus => ?_) husT hes hok hb
  obtain ⟨n, w, hw⟩ := appRef_piResult hO hA hft (appRef_typedPi hO hA hT).2 hus
  obtain ⟨g, hg, hgw, -⟩ := hG
  obtain ⟨w', n', hgw', hw'⟩ := hgw us n w (fapply_of_apply hO hD hw)
  exact ⟨g, w', n', hg, hgw', hw'⟩
end

/-- Arguments of closed types of parameters are of them in any environment. -/
theorem appRef_paramsClosed {O : Oracle} {Ps : Program} (hO : O.Sound) (hT : O.Answered) {bs : List Binding} :
    ∀ (fs : List Param) (vs : List Value) (E : List Binding), (∀ A ∈ param_types fs, closedIn 100 [] A = true) →
    List.Forall₂ (fun u A => O.has_type Ps (.Env [] bs) u A = true) vs (param_types fs) →
    O.params_have_types Ps (.Env [] E) vs fs = true
  | [], [], _, _, _ => hO.params_of_det Oracle.Det.params_nil
  | .Param a A :: fs, v :: vs, E, hc, .cons h hs => by
    refine hT.params_cons_up hO (has_type_closed_any hT (hc A (by simp [param_types])) h) ?_
    simpa [env_bind] using appRef_paramsClosed hO hT fs vs (.Binding a v :: E)
      (fun A' hA' => hc A' (by simp [param_types, hA'])) hs

/-- A construction of a constructor of `appAdtOf` is the data of its fields, on any graph, of its sort where its
fields are of their types. -/
theorem appAdtOf_typed {O : Oracle} {R : InputRead} {Gs : Graph} (hO : O.Sound) (hT : O.Answered)
    {bs : List Binding} {c s : Id} {fs : List Param} (h : appAdtOf R c = some (s, fs)) (vs : List Value)
    (hvs : List.Forall₂ (fun u A => O.has_type R.program (.Env [] bs) u A = true) vs (param_types fs)) :
    (∀ m env, fconstructA (asmC Gs O R.program) Gs O R.program m env c [] vs = .Ok (.ADTV c [] vs)) ∧
      O.has_type R.program (.Env [] bs) (.ADTV c [] vs) (.ADTType s []) = true := by
  unfold appAdtOf at h
  split at h
  · rename_i c' s' fs' hlc
    split at h
    · rename_i k eqf hls
      split at h
      · rename_i hcl
        cases h
        have hcl' : ∀ A ∈ param_types fs, closedIn 100 [] A = true := by
          simpa only [List.all_eq_true] using hcl
        refine ⟨fun m env => ?_, ?_⟩
        · simp [fconstructA, InputRead.program, hlc, hls, Inox.Scoped.resolve_all_nil hO]
        · have hp := appRef_paramsClosed (Ps := R.program) hO hT fs vs [] hcl' hvs
          apply hT.has_type_up hO
          simp [Oracle.rhsWith, InputRead.program, hlc, hls, Inox.Scoped.resolve_all_nil hO,
            bind_types, env_types, Oracle.answer] at hp ⊢
          exact hp
      · cases h
    · cases h
  · cases h

/-! ## Applications that the constraints evaluate -/

/-- The arguments of the applications of the variable `x` that `e` evaluates wherever it has a value: itself,
and those of the operands of negations and equalities. -/
def strictApps (x : Id) : Expr → List (List Expr)
  | .Application (.Variable x') es => if x' == x then [es] else []
  | .Not a => strictApps x a
  | .Equals l r => strictApps x l ++ strictApps x r
  | _ => []

/-- `strictApps` of a constraint, and of each conjunct of a conjunction. -/
def strictTop (x : Id) : Expr → List (List Expr)
  | .And es => es.flatMap (strictApps x)
  | e => strictApps x e

section
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env} {x : Id}

theorem strictApps_eval : ∀ (e : Expr) {w : Value}, fevalA A G O P m env e = .Ok w →
    ∀ es ∈ strictApps x e, ∃ w', fevalA A G O P m env (.Application (.Variable x) es) = .Ok w'
  | e, w, h, es, hm => by
    cases e with
    | Application f args =>
      cases f with
      | Variable x' =>
        simp only [strictApps, beq_iff_eq] at hm
        split at hm
        · next hx =>
          simp only [List.mem_singleton] at hm
          subst hm hx
          exact ⟨w, h⟩
        · cases hm
      | _ => simp [strictApps] at hm
    | Not a =>
      simp only [strictApps] at hm
      rw [fevalA] at h
      unfold feval_boolA at h
      cases ha : fevalA A G O P m env a with
      | Ok u => exact strictApps_eval a ha es hm
      | Stuck => simp [ha] at h
      | OutOfFuel => simp [ha] at h
    | Equals l r =>
      simp only [strictApps, List.mem_append] at hm
      rw [fevalA] at h
      cases hl : fevalA A G O P m env l with
      | Ok a =>
        cases hr : fevalA A G O P m env r with
        | Ok b =>
          rcases hm with hm | hm
          · exact strictApps_eval l hl es hm
          · exact strictApps_eval r hr es hm
        | Stuck => simp [hl, hr] at h
        | OutOfFuel => simp [hl, hr] at h
      | Stuck => simp [hl] at h
      | OutOfFuel => simp [hl] at h
    | _ => simp [strictApps] at hm

theorem strictApps_leaf {q : Expr} (hpf : Inox.FMono.propForm q = false) (hq : ftruthA A G O P m env q = .Ok true)
    {es : List Expr} (hm : es ∈ strictApps x q) :
    ∃ w', fevalA A G O P m env (.Application (.Variable x) es) = .Ok w' := by
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hpf] at hq
  cases he : fevalA A G O P m env q with
  | Ok w => exact strictApps_eval q he es hm
  | Stuck => rw [he] at hq; simp [Inox.FMono.leafT] at hq
  | OutOfFuel => rw [he] at hq; simp [Inox.FMono.leafT] at hq

/-- **The applications of `strictTop` of a constraint that holds have values.** -/
theorem strictTop_eval {q : Expr} (hq : ftruthA A G O P m env q = .Ok true) :
    ∀ es ∈ strictTop x q, ∃ w', fevalA A G O P m env (.Application (.Variable x) es) = .Ok w' := by
  intro es hm
  cases q with
  | And ps =>
    simp only [strictTop, List.mem_flatMap] at hm
    obtain ⟨p, hp, hm⟩ := hm
    exact strictApps_eval p (ftruth_and_conjs hq p hp) es hm
  | Application f a => exact strictApps_leaf rfl hq hm
  | Not a => exact strictApps_leaf rfl hq hm
  | Equals l r => exact strictApps_leaf rfl hq hm
  | _ => simp [strictTop, strictApps] at hm

end

section
variable {O : Oracle} {Ps : Program} {Gs : Graph}

/-- An application of `x` that has a value on `Gs` is answered by the graph, where it answers `x`'s value. -/
theorem app_graph {env : Env} {x : Id} {v : Value} {es : List Expr} {us : List Value} {g : List Value → Result Value}
    {m : Int} {w : Value} (hx : lookup_var (env_vars env) x = .Ok v)
    (hes : feval_list Gs O Ps m env es = .Ok us) (hg : Gs.app v = some g)
    (h : fevalA (asmC Gs O Ps) Gs O Ps m env (.Application (.Variable x) es) = .Ok w) : g us = .Ok w := by
  rw [fevalA] at h
  simp only [show fevalA (asmC Gs O Ps) Gs O Ps m env (.Variable x) = .Ok v by rw [fevalA]; exact hx] at h
  have hes' : feval_listA (asmC Gs O Ps) Gs O Ps m env es = .Ok us := hes
  rw [hes'] at h
  dsimp only at h
  unfold fapplyA at h
  simp only [hg] at h
  split at h
  · cases h
  · exact h

end

/-! ## The refinements of the applications of the variables of the input -/

/-- The arguments of the applications of the variable `x` in `e`, at any depth. -/
def appsOf (x : Id) (e : Expr) : List (List Expr) :=
  (Inox.Lowered.subExprs 1000 e).filterMap fun
    | .Application (.Variable x') es => if x' == x then some es else none
    | _ => none

/-- The refinement of the result of the application of the variable `x` of the type `T` to the arguments `es`,
as an expression of the input: that of a type of functions, at arguments of the types of its parameters
(`appArgTys`), or that of a dependent type, with the parameters bound to the arguments (`piLets`). Its
predicate is one whose value `S` gives (`truthOk`), of a Boolean. -/
def appRef (R : InputRead) (S : Inox.Lowered.LSig) (x : Id) (T : Ty) (es : List Expr) : Option Expr :=
  match T with
  | .FunctionType As (.RefinementType z _ p) =>
    if (appArgTys (fun y => (R.vars.lookup y).map (R.tyOf y)) (appAdtOf R) es).any (Inox.tysBeq · As) && truthOk S p && boolValued p then
      some (.Let z (.Application (.Variable x) es) p)
    else none
  | .PiType ps (.RefinementType z _ p) =>
    if (appArgTys (fun y => (R.vars.lookup y).map (R.tyOf y)) (appAdtOf R) es).any (Inox.tysBeq · (param_types ps)) &&
        !(param_ids ps).contains x && distinctB (param_ids ps) &&
        (param_ids ps).all (fun a => (R.vars.lookup a).isNone) &&
        (param_ids ps).all (fun a => (param_types ps).all fun A => !occurs_free_type a A) &&
        truthOk S p && boolValued p then
      some (piLets (param_ids ps) es (.Let z (.Application (.Variable x) ((param_ids ps).map .Variable)) p))
    else none
  | _ => none

/-- The arguments of the applications of the variable `x` that the constraints of the input make: all of them where
the functions are total, and otherwise those that the constraints evaluate (`strictTop`), which have results
where the constraints hold. -/
def appsIn (R : InputRead) (x : Id) : List (List Expr) :=
  if R.total then R.final.flatMap (appsOf x) else R.final.flatMap (strictTop x)

/-- The refinements of the results of the applications of the variables of the input `R` of types of functions
of refined results that its constraints make (`appsIn`, `appRef`), of the variables that `okv` selects: these hold
of every solution (`appRefs_hold`). -/
def appRefs (R : InputRead) (S : Inox.Lowered.LSig) (okv : Id → Bool) : List Expr :=
  R.vars.flatMap fun (x, _) => if okv x then match R.vars.lookup x with
    | some T => (appsIn R x).filterMap (appRef R S x (R.tyOf x T))
    | none => [] else []

/-- **The refinements of the applications of the variables of the input hold** (`appRefs`), on a graph that
answers the applications of the function values of the variables by their results in the semantics and gives
the predicates that `S` says it does their values, where the variables have values of their types. -/
theorem appRefs_hold {O : Oracle} {R : InputRead} {S : Inox.Lowered.LSig} {okv : Id → Bool} {Gs : Graph} {fn : Bool}
    (hO : O.Sound) (hTW : O.TypingWF R.program) (hD : Decides O R.program)
    (hR : RefsOn Gs O R.program (truthOk S) fn) {bs : List Binding}
    (hvs : ∀ y T, R.vars.lookup y = some T → ∃ v, lookup_var bs y = .Ok v ∧
      O.has_type R.program (.Env [] bs) v (R.tyOf y T) = true)
    (hG : ∀ y T v, R.vars.lookup y = some T → okv y = true → lookup_var bs y = .Ok v →
      AnswersApps Gs O R.program v)
    (hsol : ∀ q ∈ R.final, ∃ n, ftruth Gs O R.program n (.Env [] bs) q = .Ok true) :
    ∀ e ∈ appRefs R S okv, ∃ m, ftruth Gs O R.program m (.Env [] bs) e = .Ok true := by
  have hvs' : ∀ y A, (R.vars.lookup y).map (R.tyOf y) = some A → ∃ v, lookup_var bs y = .Ok v ∧
      O.has_type R.program (.Env [] bs) v A = true := fun y A h => by
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨T, hT, rfl⟩ := h
    exact hvs y T hT
  have hC := fun c s fs (h : appAdtOf R c = some (s, fs)) vs hvs =>
    appAdtOf_typed (Gs := Gs) (bs := bs) hO hTW.toAnswered h vs hvs
  intro e he
  unfold appRefs at he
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
  obtain ⟨es, hesm, he⟩ := List.mem_filterMap.mp he
  have hmode : Inox.AsmConverse.ftOf R.program = .TotalFunctions ∨ ∃ m w',
      fevalA (asmC Gs O R.program) Gs O R.program m (.Env [] bs) (.Application (.Variable x) es) = .Ok w' := by
    unfold appsIn at hesm
    split at hesm
    · next htot => exact .inl (by simp [InputRead.program, Inox.AsmConverse.ftOf, htot])
    · obtain ⟨q, hq, hm⟩ := List.mem_flatMap.mp hesm
      obtain ⟨n, hn⟩ := hsol q hq
      obtain ⟨w', h⟩ := strictTop_eval hn es hm
      exact .inr ⟨n, w', h⟩
  obtain ⟨v, hv, hvT⟩ := hvs x T hxT
  have hvx : lookup_var (env_vars (.Env [] bs)) x = .Ok v := by simpa [env_vars] using hv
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
    obtain ⟨us, husT, hus⟩ := appArgTys_evalB (Gs := Gs) hO hTW.toAnswered hvs' hC es hAs'
    rw [hT] at hvT
    have hesl : ∀ m, feval_list Gs O R.program m (.Env [] bs) es = .Ok us := fun m => evalList_of (fun _ _ => rfl) m hus
    rcases hmode with hft | ⟨m1, w1, h1⟩
    · exact fnRef_holds_on hO hTW hD hft hR hv hvT (hG x T v hxT hokv hv) (haveTypes_of hO hTW.toAnswered husT)
        ⟨0, fun m _ => hesl m⟩ hok hb
    · obtain ⟨g, hg, -, hconv⟩ := hG x T v hxT hokv hv
      have hgw := app_graph hvx (hesl m1) hg h1
      obtain ⟨n', hn'⟩ := hconv us w1 hgw
      exact fnRef_core hO hTW hR hv hvT (haveTypes_of hO hTW.toAnswered husT) ⟨g, w1, n', hg, hgw, hn'⟩
        ⟨0, fun m _ => hesl m⟩ hok hb
  · next ps z U p hT =>
    split at he
    swap
    · cases he
    next hc =>
    cases he
    simp only [Bool.and_eq_true, Option.any_eq_true, Bool.not_eq_true',
      List.all_eq_true, Option.isNone_iff_eq_none] at hc
    rcases hc with ⟨⟨⟨⟨⟨⟨⟨As', hAs', hb'⟩, hxa⟩, hd⟩, hGam⟩, hfr⟩, hok⟩, hb⟩
    cases Inox.tysBeq_eq _ _ hb'
    obtain ⟨us, husT, hus⟩ := appArgTys_evalB (Gs := Gs) hO hTW.toAnswered hvs' hC es hAs'
    rw [hT] at hvT
    have hxa' : x ∉ param_ids ps := fun h => by rw [List.contains_iff_mem.mpr h] at hxa; cases hxa
    have hΓ' : ∀ a ∈ param_ids ps, (R.vars.lookup a).map (R.tyOf a) = none := fun a ha => by simp [hGam a ha]
    have hfr' : ∀ a ∈ param_ids ps, ∀ A ∈ param_types ps, occurs_free_type a A = false := fun a ha A hA => by
      simpa using hfr a ha A hA
    rcases hmode with hft | ⟨m1, w1, h1⟩
    · exact piRefs_holds_on hO hTW hD hft hR hv hxa' hd hΓ' hfr' hvT (hG x T v hxT hokv hv) husT hus hok hb
    · obtain ⟨g, hg, -, hconv⟩ := hG x T v hxT hokv hv
      have hgw := app_graph hvx (evalList_of (fun _ _ => rfl) m1 hus) hg h1
      obtain ⟨n', hn'⟩ := hconv us w1 hgw
      exact piRefs_core hO hTW hR hv hxa' hd hΓ' hfr' hvT (fun _ => ⟨g, w1, n', hg, hgw, hn'⟩) husT hus hok hb
  · cases he
