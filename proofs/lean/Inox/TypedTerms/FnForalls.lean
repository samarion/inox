/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.TypedTerms.FnRefined
import Inox.TypedTerms.AppNegs
import Inox.Joined.LamTyped

/-!
# The negations of the types of function values with refinements

A function value of a type of function values of integers and Booleans is of a type with refinements
of its parameters and of its result, such as `Int => {r | r > 0}`, dependent or not, unless its results
at some arguments of the types of the parameters are not as refined. So one of the negations of the
propositions `∀ params. p[f(params)]`, for each refinement `p` of the result, holds, unless the value is
of the type (`refinedNegs`, `refinedNegs_ok`), under total functions.
-/

namespace Inox.TypedTerms

open Inox.Bridge Inox.Semantics Inox.Lowered Inox.Joined

/-- The predicates of the refinements of a type, each with its variable. -/
def resPreds : Ty → List (Id × Expr)
  | .RefinementType x U p => (x, p) :: resPreds U
  | _ => []

/-- `p` is a predicate of the fragment of `tk`. -/
def tkBool (fk : GFK) (Γ : List (Id × SK)) (p : Expr) : Bool :=
  match tk false fk Γ p with
  | some (.bool, _) => true
  | _ => false

/-- The refinements of the integers and the Booleans of the type `T` are predicates of the fragment
of `tk`. -/
def refK (fk : GFK) (Γ : List (Id × SK)) (T : Ty) : Bool :=
  match skB T with
  | some k => (resPreds T).all fun q => tkBool fk ((q.1, k) :: Γ) q.2
  | none => false

/-- `refK` of the types of parameters, each where those before it are bound. -/
def paramsK (fk : GFK) : List (Id × SK) → List Param → Bool
  | _, [] => true
  | Γ, .Param x T :: ps => refK fk Γ T && (match skB T with
      | some k => paramsK fk ((x, k) :: Γ) ps
      | none => false)

/-- The parameters of a type of function values that are not named, by names that no expression of the
input has. -/
def argParams (i : Nat) : List Ty → List Param
  | [] => []
  | T :: Ts => .Param ("$arg" ++ toString i) T :: argParams (i + 1) Ts

/-- The kinds of the parameters `ps` and of the result `U` of a type of function values of integers
and Booleans, refined or not. -/
def refinedKinds (ps : List Param) (U : Ty) : Option (List SK × SK) :=
  match (param_types ps).mapM skB, skB U with
  | some ks, some k => some (ks, k)
  | _, _ => none

/-- Propositions of which one holds, unless the function value of `y` is of the type of those of the
parameters `ps` and of the result `U`, of the kinds `ks` and `k`. -/
def refinedNegs (fk : GFK) (tenv : List TypeBinding) (Γ : List (Id × SK)) (y : Id) (ps : List Param)
    (U : Ty) (ks : List SK) (k : SK) : Option (List Expr) :=
  let xs := param_ids ps
  let as := xs.map Expr.Variable
  if decide xs.Nodup && !xs.contains y && !(fvT (.PiType ps .IntegerType)).contains y &&
      paramsK fk Γ ps && (tkL false fk (xs.zip ks) as).any (fun r => decide (r.1 = ks)) &&
      decide (appK tenv (.FunctionType (ks.map skTy) (skTy k)) ks = some k) then
    (resPreds U).mapM fun (x, p) =>
      if !(fvE p).contains y && tkBool fk ((x, k) :: (xs.zip ks ++ Γ)) p then
        (Inox.Simplified.subst x (.Application (.Variable y) as) 1000 p).map fun b =>
          .PropNot (.Forall ps b)
      else none
  else none

section Sound
variable {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)

theorem mapM_skB : ∀ {Ts : List Ty} {ks : List SK}, Ts.mapM skB = some ks →
    Ts.map skB = ks.map some
  | [], _, h => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | T :: Ts, _, h => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨k, hk, ks, hks, rfl⟩ := h
    simp only [List.map_cons, hk, mapM_skB hks]

theorem tkBool_spec {fk : GFK} {Γ : List (Id × SK)} {p : Expr} (h : tkBool fk Γ p = true) :
    ∃ n, tk false fk Γ p = some (.bool, n) := by
  unfold tkBool at h
  split at h
  · next n hn => exact ⟨n, hn⟩
  · cases h

include hO in
theorem tkBool_ev {fk : GFK} (hfk : fkOk false P fk = true) {Γ : List (Id × SK)} {env : Env}
    (hE : EnvK Γ env) {p : Expr} (h : tkBool fk Γ p = true) : ∃ b, Evs O P env p (.BoolV b) := by
  obtain ⟨n, hn⟩ := tkBool_spec h
  obtain ⟨v, hv, b, rfl⟩ := tk_total hO hfk hn hE
  exact ⟨b, n, hv⟩

include hO hTW in
/-- A value is of a refinement of the integers or of the Booleans where it is one and the predicates
hold of it. -/
theorem has_type_resPreds {env : Env} {v : Value} : ∀ {T : Ty} {k : SK}, skB T = some k →
    (O.has_type P env v T = true ↔ O.has_type P env v (skTy k) = true ∧
      ∀ q ∈ resPreds T, O.holds P (env_bind env q.1 v) q.2 = true) := by
  intro T
  induction T using skB.induct with
  | case1 => intro k h; cases h; simp [resPreds, skTy]
  | case2 => intro k h; cases h; simp [resPreds, skTy]
  | case3 x U p ih =>
    intro k h
    rw [skB] at h
    rw [has_type_ref hO hTW, ih h, resPreds]
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h3, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  | case4 T => intro k h; simp_all [skB]

theorem has_of_skTy (hO : O.Sound) (hTW : O.TypingWF P) {env : Env} {v : Value} {k : SK}
    (h : O.has_type P env v (skTy k) = true) : k.has v := by
  cases k
  · have := (has_type_prim hO hTW (.inl rfl)).mp h
    cases v <;> simp [prim_has_type] at this
    exact ⟨_, rfl⟩
  · have := (has_type_prim hO hTW (.inr (.inl rfl))).mp h
    cases v <;> simp [prim_has_type] at this
    exact ⟨_, rfl⟩

include hTW in
theorem wfc_skTy {env : Env} {v : Value} (k : SK) : O.WFC (.has_type P env v (skTy k)) := by
  cases k
  · exact ⟨prim_has_type v .IntegerType, hTW.step fun _ _ => by simp only [skTy, Oracle.rhsWith]⟩
  · exact ⟨prim_has_type v .BooleanType, hTW.step fun _ _ => by simp only [skTy, Oracle.rhsWith]⟩

include hO hTW in
/-- Whether a value is of a refinement of the integers or of the Booleans with predicates of the
fragment is determined. -/
theorem wfc_refK {fk : GFK} (hfk : fkOk false P fk = true) {Γ : List (Id × SK)} {env : Env}
    (hE : EnvK Γ env) (v : Value) : ∀ {T : Ty}, refK fk Γ T = true →
      O.WFC (.has_type P env v T) := by
  intro T
  induction T using skB.induct with
  | case1 => intro _; exact wfc_skTy hTW .int
  | case2 => intro _; exact wfc_skTy hTW .bool
  | case3 x U p ih =>
    intro h
    unfold refK at h
    split at h
    swap
    · cases h
    next k hk =>
    rw [skB] at hk
    simp only [resPreds, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨β, hβ⟩ := ih (by unfold refK; rw [hk]; exact h.2)
    cases β with
    | false => exact ⟨false, hTW.step fun qa hqa => by
        simp only [Oracle.rhsWith, hqa.2 _ _ hβ, Bool.false_and]⟩
    | true =>
      have hv := hTW.detC (.has_type P env v U) true hβ
      have hkv := has_of_skTy hO hTW (has_type_skB hO hTW hk hv env)
      obtain ⟨b, n, hb⟩ := tkBool_ev hO hfk (envK_bind hE (x := x) hkv) h.1
      obtain ⟨γ, hγ⟩ := (Inox.Truth.ftruth_holds hO hTW (Inox.FMono.ftruth_of_bool hb)).1
      exact ⟨γ, hTW.step fun qa hqa => by
        simp only [Oracle.rhsWith, hqa.2 _ _ hβ, hqa.2 _ _ hγ, Bool.true_and]⟩
  | case4 T h1 h2 h3 => intro h; unfold refK at h; rw [skB] at h <;> simp_all

include hO hTW in
/-- Whether values are of the types of parameters of `paramsK` is determined. -/
theorem wfc_paramsK {fk : GFK} (hfk : fkOk false P fk = true) : ∀ {ps : List Param}
    {Γ : List (Id × SK)} {env : Env}, EnvK Γ env → paramsK fk Γ ps = true →
      ∀ vs, O.WFC (.params_have_types P env vs ps)
  | [], _, env, _, _, vs => ⟨_, hTW.step (β := match vs with | [] => true | _ => false) fun _ _ => by
      cases vs <;> simp only [Oracle.rhsWith]⟩
  | .Param x T :: ps, _, env, _, _, [] => ⟨false, hTW.step fun _ _ => by simp only [Oracle.rhsWith]⟩
  | .Param x T :: ps, Γ, env, hE, h, v :: vs => by
    simp only [paramsK, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    split at h2
    swap
    · cases h2
    next k hk =>
    obtain ⟨β, hβ⟩ := wfc_refK hO hTW hfk hE v h1
    cases β with
    | false => exact ⟨false, hTW.step fun qa hqa => by
        simp only [Oracle.rhsWith, hqa.2 _ _ hβ, Bool.false_and]⟩
    | true =>
      have hv := hTW.detC (.has_type P env v T) true hβ
      have hkv := has_of_skTy hO hTW (has_type_skB hO hTW hk hv env)
      exact hTW.wfc_params_cons ⟨true, hβ⟩ (wfc_paramsK hfk (envK_bind hE hkv) h2 vs)

/-- The variables of parameters have the values that these are bound to. -/
theorem lookup_binds : ∀ {xs : List Id} {vs : List Value} {bs : List Binding} (E : List Binding),
    xs.Nodup → bind_all xs vs = .Ok bs →
      List.Forall₂ (fun x v => lookup_var (append_env bs E) x = .Ok v) xs vs
  | [], [], _, _, _, _ => .nil
  | [], _ :: _, _, _, _, h | _ :: _, [], _, _, _, h => by simp [bind_all] at h
  | x :: xs, v :: vs, bs, E, hn, h => by
    simp only [List.nodup_cons] at hn
    simp only [bind_all] at h
    split at h <;> cases h
    next bs0 hb0 =>
    refine .cons (by rw [append_env, lookup_var]; simp) ?_
    refine (forall₂_mem_left (lookup_binds E hn.2 hb0)).imp fun z w ⟨hz, hw⟩ => ?_
    rw [append_env, lookup_var]
    have : z ≠ x := fun he => hn.1 (he ▸ hz)
    simp [this, hw]
where
  forall₂_mem_left {R : Id → Value → Prop} : ∀ {xs : List Id} {vs : List Value},
      List.Forall₂ R xs vs → List.Forall₂ (fun x v => x ∈ xs ∧ R x v) xs vs
    | _, _, .nil => .nil
    | _, _, .cons h hs => .cons ⟨.head _, h⟩
        ((forall₂_mem_left hs).imp fun _ _ ⟨h1, h2⟩ => ⟨.tail _ h1, h2⟩)

theorem feval_vars {A : Asm} {G : Graph} {n : Int} {tys : List TypeBinding} {E : List Binding} :
    ∀ {xs : List Id} {vs : List Value}, List.Forall₂ (fun x v => lookup_var E x = .Ok v) xs vs →
      feval_listA A G O P n (.Env tys E) (xs.map Expr.Variable) = .Ok vs
  | _, _, .nil => by rw [List.map_nil, feval_listA]
  | _, _, .cons h hs => by
    rw [List.map_cons, feval_listA, fevalA]
    simp only [env_vars, h, feval_vars hs]

include hO hTW in
/-- The application of the function value of `y` to the variables of parameters has a value of the
kind of the result, that of the application of the function value to their values. -/
theorem app_params (htot : ∃ fs cs ss is eq, P = .Program fs cs ss is eq .TotalFunctions)
    (hHE : HoldsEval O P) {fk : GFK} (hfk : fkOk false P fk = true) {tenv : List TypeBinding}
    {T : Ty} {xs : List Id} {ks : List SK} {k : SK} {vs : List Value} {bs bs' E : List Binding}
    {f : Value} {y : Id} (hf : O.has_type P (.Env tenv bs) f T = true) (hn : xs.Nodup)
    (hb : bind_all xs vs = .Ok bs') (hE : EnvK (xs.zip ks) (.Env tenv (append_env bs' E)))
    (hy : lookup_var (append_env bs' E) y = .Ok f) {n : Nat}
    (has : tkL false fk (xs.zip ks) (xs.map Expr.Variable) = some (ks, n))
    (hk : appK tenv T ks = some k) :
    ∃ a, k.has a ∧ AppVal O P f vs a ∧ Evs O P (.Env tenv (append_env bs' E))
      (.Application (.Variable y) (xs.map Expr.Variable)) a := by
  obtain ⟨a, ⟨m, hm⟩, hka⟩ := app_evs hO hTW htot hHE hfk hE hy hf has hk
  refine ⟨a, hka, fun qa hqa => ⟨m, ?_⟩, m, hm⟩
  rw [fevalA, fevalA] at hm
  simp only [env_vars, hy, feval_vars (lookup_binds E hn hb)] at hm
  exact Inox.Truth.fapply_sound_guarded_with hO hTW hqa hm

theorem mapM_mem {α β : Type} {g : α → Option β} : ∀ {l : List α} {l' : List β},
    l.mapM g = some l' → ∀ a ∈ l, ∃ b ∈ l', g a = some b
  | [], _, _, _, h => by cases h
  | x :: l, _, h, a, ha => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨b, hb, l', hl, rfl⟩ := h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨b, .head _, hb⟩
    · obtain ⟨c, hc, h⟩ := mapM_mem hl a ha
      exact ⟨c, .tail _ hc, h⟩

include hTW in
theorem params_agree {tenv : List TypeBinding} {v1 v2 : List Binding} {vs : List Value}
    {ps : List Param} (h : ∀ z ∈ fvT (.PiType ps .IntegerType), lookup_var v1 z = lookup_var v2 z) :
    O.params_have_types P (.Env tenv v1) vs ps = O.params_have_types P (.Env tenv v2) vs ps := by
  have := hTW.respecting _ _ (Inox.Local.sq_pht_agree (P := P) (vs := vs) (ps := ps) (tys := tenv)
    (v1 := v1) (v2 := v2) fun z hz => h z (fvT_sound (.PiType ps .IntegerType) (by
      simp only [occurs_free_type, hz, Bool.true_or])))
  simpa only [Oracle.answer] using this

/-- One of the propositions of `refinedNegs` holds, or the results of the function value at arguments
of the types of the parameters are of the type of the result. -/
theorem refinedNegs_ok (hO : O.Sound) (hTW : O.TypingWF P)
    (htot : ∃ fs cs ss is eq, P = .Program fs cs ss is eq .TotalFunctions)
    (hHE : HoldsEval O P) {fk : GFK} (hfk : fkOk false P fk = true) {tenv : List TypeBinding}
    {bs : List Binding} {Γ : List (Id × SK)} {y : Id} {ps : List Param} {U : Ty} {ks : List SK}
    {k : SK} (hks : (param_types ps).map skB = ks.map some) (hU : skB U = some k) {f : Value}
    (hE : EnvK Γ (.Env tenv (.Binding y f :: bs)))
    (hf : O.has_type P (.Env tenv bs) f (.FunctionType (ks.map skTy) (skTy k)) = true)
    {l : List Expr} (h : refinedNegs fk tenv Γ y ps U ks k = some l) :
    (∃ q ∈ l, ∃ m, ftruth noGraph O P m (.Env tenv (.Binding y f :: bs)) q = .Ok true) ∨
      (∀ vs, O.WFC (.params_have_types P (.Env tenv bs) vs ps)) ∧
      ∀ vs, O.params_have_types P (.Env tenv bs) vs ps = true → ∃ a, AppVal O P f vs a ∧
        ∀ bs', bind_all (param_ids ps) vs = .Ok bs' →
          O.has_type P (.Env tenv (append_env bs' bs)) a U = true := by
  unfold refinedNegs at h
  simp only at h
  split at h
  swap
  · cases h
  next hc =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not, Option.any_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨hn, hy⟩, hyT⟩, hpk⟩, ⟨ks', n⟩, has, hr⟩, hk⟩ := hc
  simp only at hr
  subst hr
  have hag : ∀ z ∈ fvT (.PiType ps .IntegerType),
      lookup_var (.Binding y f :: bs) z = lookup_var bs z := fun z hz => by
    have : z ≠ y := fun he => hyT (he ▸ hz)
    simp [lookup_var, this]
  refine Classical.byContradiction fun hcon => ?_
  simp only [not_or, not_exists, not_and] at hcon
  obtain ⟨hno, hcon⟩ := hcon
  have hw1 := wfc_paramsK hO hTW hfk hE hpk
  have hw : ∀ vs, O.WFC (.params_have_types P (.Env tenv bs) vs ps) := fun vs => by
    obtain ⟨β, hβ⟩ := hw1 vs
    exact ⟨β, hβ.inv hTW.rhs_sq (Inox.Local.sq_pht_agree (P := P) (vs := vs) (ps := ps)
      (tys := tenv) (v1 := .Binding y f :: bs) (v2 := bs) fun z hz =>
        hag z (fvT_sound (.PiType ps .IntegerType) (by
          simp only [occurs_free_type, hz, Bool.true_or])))⟩
  refine hcon hw fun vs hvs => ?_
  have hvs1 := (params_agree hTW (vs := vs) hag).trans hvs
  -- the arguments are integers and Booleans
  have hkvs : SK.hasL ks' vs := by
    have := (have_types_iff hO hTW).mp (prims_of_params hO hTW (env' := .Env tenv bs) hks hvs)
    clear hks has hk hf h hvs hvs1
    induction ks' generalizing vs with
    | nil => cases this; trivial
    | cons k ks ih => cases this with | cons h hs => exact ⟨has_of_skTy hO hTW h, ih _ hs⟩
  have hlen : (param_ids ps).length = ks'.length := by
    have := congrArg List.length hks
    simpa only [List.length_map, param_types_len, ← Inox.Simplified.param_ids_length] using this
  obtain ⟨bs', hb, hEk⟩ := envK_bind_all (params := param_ids ps) hkvs hlen
  have hyn : lookup_var (append_env bs' (.Binding y f :: bs)) y = .Ok f := by
    rw [envK_append.lookup_append_not hb hy, lookup_var]; simp
  have hF1 : EnvK ((param_ids ps).zip ks') (.Env tenv (append_env bs' (.Binding y f :: bs))) := by
    have h0 : EnvK [] (.Env tenv (.Binding y f :: bs)) := fun _ _ h => by simp at h
    simpa only [List.append_nil] using envK_append hb hlen (hEk tenv) h0
  obtain ⟨a, hka, hap, hev⟩ := app_params hO hTW htot hHE hfk hf hn hb
    hF1 hyn has hk
  refine ⟨a, hap, fun bs1 hb1 => ?_⟩
  rw [hb] at hb1
  cases hb1
  have hprim : O.has_type P (.Env tenv (append_env bs' bs)) a (skTy k) = true := by
    cases k <;> obtain ⟨_, rfl⟩ := hka
    · exact (has_type_prim hO hTW (.inl rfl)).mpr rfl
    · exact (has_type_prim hO hTW (.inr (.inl rfl))).mpr rfl
  refine (has_type_resPreds hO hTW hU).mpr ⟨hprim, fun ⟨x, p⟩ hq => ?_⟩
  obtain ⟨q, hql, hqe⟩ := mapM_mem h _ hq
  simp only at hqe
  split at hqe
  swap
  · cases hqe
  next hpc =>
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
    at hpc
  obtain ⟨b, hsb, rfl⟩ := Option.map_eq_some_iff.mp hqe
  -- the predicate at the result has the value of the body of the proposition at the arguments
  obtain ⟨β, m, hm⟩ := tkBool_ev hO hfk (envK_bind (x := x)
    (envK_append hb hlen (hEk tenv) hE) hka) hpc.2
  obtain ⟨m', hm'⟩ := hev
  have hbody : feval noGraph O P (max m m') (.Env tenv (append_env bs' (.Binding y f :: bs))) b =
      .Ok (.BoolV β) := by
    rw [← Inox.Simplified.subst_eval (evs_mono hO (Int.le_max_right m m') hm') 1000 p b hsb]
    exact evs_mono hO (Int.le_max_left m m') hm
  have hold : O.holds P (env_bind (.Env tenv (append_env bs' bs)) x a) p = β := by
    refine holds_of_feval hO hTW (fuel := m) (Eq.trans ?_ hm)
    refine Inox.FLocal.feval_local (fun z hz => ?_) m
    have hzy : z ≠ y := fun he => hpc.1 (he ▸ fvE_sound p hz)
    rw [lookup_var, lookup_var]
    split
    · rfl
    · rw [Inox.FLocal.append_env_eq, Inox.FLocal.append_env_eq]
      exact Inox.Local.lookup_append_of _ fun _ => by simp [lookup_var, hzy]
  simp only [hold]
  cases β with
  | true => rfl
  | false =>
    refine absurd ?_ (hno _ hql (max m m'))
    have hcp : O.params_have_types P (capture (.Env tenv (.Binding y f :: bs))
        (.Forall ps (.BooleanLiteral true))) vs ps = true :=
      (Inox.Local.pht_capture_iff hO hTW).mpr hvs1
    have hF : ftruth noGraph O P (max m m') (.Env tenv (.Binding y f :: bs)) (.Forall ps b) =
        .Ok false :=
      (Inox.FMono.ftruth_forall _ _ _ _ _ _ _ _).mpr ((Inox.FLocal.asmC_false_iff hO).mpr
        ⟨vs, hTW.wf (q := .params_have_types P _ vs ps) hcp, hcp, max m m', by
          simp only [ftinstanceA, hb]
          exact Inox.FMono.ftruth_of_bool hbody⟩)
    rw [ftruthA, hF]
    rfl

end Sound

/-! ## The parameters and the results of a type of function values -/

/-- The parameters and the result of a type of function values, whose parameters have names, those of
`argParams` where the type gives none. -/
def namedParts : Ty → Option (List Param × Ty)
  | .FunctionType Ts U =>
    let ps := argParams 0 Ts
    if (param_ids ps).all fun x => !(fvT U).contains x && Ts.all fun T => !(fvT T).contains x then
      some (ps, U) else none
  | .PiType ps U => some (ps, U)
  | _ => none

theorem argParams_types : ∀ (i : Nat) (Ts : List Ty), param_types (argParams i Ts) = Ts
  | _, [] => rfl
  | i, T :: Ts => by rw [argParams, param_types, argParams_types]

theorem argParams_env {T : Ty} {Ts : List Ty} {i : Nat} {E bs : List Binding} {v : Value}
    (hE : ∀ T' ∈ T :: Ts, ∀ z ∈ fvT T', lookup_var E z = lookup_var bs z)
    (hx : ∀ x ∈ param_ids (argParams i (T :: Ts)), ∀ T' ∈ T :: Ts, x ∉ fvT T') :
    ∀ T' ∈ Ts, ∀ z ∈ fvT T',
      lookup_var (.Binding ("$arg" ++ toString i) v :: E) z = lookup_var bs z := by
  intro T' hT' z hz
  have : z ≠ "$arg" ++ toString i := fun he =>
    hx _ (by rw [argParams, param_ids]; exact .head _) T' (.tail _ hT') (he ▸ hz)
  rw [lookup_var, dite_eq_right this]
  exact hE T' (.tail _ hT') z hz

/-- Values are of types whose parameters have names that these don't mention where they are of the
types. -/
theorem argParams_typed {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    {tenv : List TypeBinding} {bs : List Binding} : ∀ {Ts : List Ty} {i : Nat} {E : List Binding}
    {vs : List Value}, (∀ T ∈ Ts, ∀ z ∈ fvT T, lookup_var E z = lookup_var bs z) →
      (∀ x ∈ param_ids (argParams i Ts), ∀ T ∈ Ts, x ∉ fvT T) →
      O.params_have_types P (.Env tenv E) vs (argParams i Ts) =
        O.have_types P (.Env tenv bs) vs Ts := by
  intro Ts
  induction Ts with
  | nil =>
    intro i E vs _ _
    rw [Bool.eq_iff_iff, params_have_types_iff hO hTW, have_types_iff hO hTW]
    cases vs with
    | nil => simp [argParams, ParamsTyped]
    | cons v vs => simp [argParams, ParamsTyped]
  | cons T Ts ih =>
    intro i E vs hE hx
    cases vs with
    | nil =>
      rw [Bool.eq_iff_iff, params_have_types_iff hO hTW, have_types_iff hO hTW]
      simp [argParams, ParamsTyped]
    | cons v vs =>
      have h1 : O.has_type P (.Env tenv E) v T = O.has_type P (.Env tenv bs) v T :=
        has_type_agree hTW (hE T (.head _))
      have h2 := ih (i := i + 1) (E := .Binding ("$arg" ++ toString i) v :: E) (vs := vs)
        (argParams_env hE hx)
        fun x hx' T' hT' => hx x (by simp [argParams, param_ids, hx']) T' (.tail _ hT')
      rw [Bool.eq_iff_iff, params_have_types_iff hO hTW] at h2 ⊢
      rw [have_types_iff hO hTW] at h2 ⊢
      simp only [argParams, ParamsTyped, List.forall₂_cons, h1, env_bind, h2]

theorem argParams_false {O : Oracle} {P : Program} (hTW : O.TypingWF P)
    {tenv : List TypeBinding} {bs : List Binding} : ∀ {Ts : List Ty} {i : Nat} {E : List Binding}
    {vs : List Value}, (∀ T ∈ Ts, ∀ z ∈ fvT T, lookup_var E z = lookup_var bs z) →
      (∀ x ∈ param_ids (argParams i Ts), ∀ T ∈ Ts, x ∉ fvT T) →
      O.DetC QEquiv.SQ (.params_have_types P (.Env tenv E) vs (argParams i Ts)) false →
        O.DetC QEquiv.SQ (.have_types P (.Env tenv bs) vs Ts) false
  | [], i, E, [], _, _, h => by
    have := h.rhs hTW.consistentC
    simp [Oracle.rhsWith, argParams] at this
  | [], _, _, _ :: _, _, _, _ => hTW.step fun _ _ => by simp only [Oracle.rhsWith]
  | _ :: _, _, _, [], _, _, _ => hTW.step fun _ _ => by simp only [Oracle.rhsWith]
  | T :: Ts, i, E, v :: vs, hE, hx, h => by
    rcases hTW.params_cons_false_inv h with h | h
    · have h1 := h.inv hTW.rhs_sq (Inox.Local.sq_has_type_agree (v1 := E) (v2 := bs)
        fun z hz => hE T (.head _) z (fvT_sound T hz))
      exact hTW.step fun qa hqa => by simp only [Oracle.rhsWith, hqa.2 _ _ h1, Bool.false_and]
    · have h1 := argParams_false hTW (argParams_env hE hx)
        (fun x hx' T' hT' => hx x (by rw [argParams, param_ids]; exact .tail _ hx') T' (.tail _ hT'))
        h
      exact hTW.step fun qa hqa => by simp only [Oracle.rhsWith, hqa.2 _ _ h1, Bool.and_false]

/-- One of the propositions of `refinedNegs` holds, or the function value is of the type. -/
theorem refined_ok {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    (htot : ∃ fs cs ss is eq, P = .Program fs cs ss is eq .TotalFunctions)
    (hHE : HoldsEval O P) {fk : GFK} (hfk : fkOk false P fk = true) {tenv : List TypeBinding}
    {bs : List Binding} {Γ : List (Id × SK)} {y : Id} {T : Ty} {ps : List Param} {U : Ty}
    (hT : namedParts T = some (ps, U)) {ks : List SK} {k : SK}
    (hks : refinedKinds ps U = some (ks, k)) {f : Value}
    (hE : EnvK Γ (.Env tenv (.Binding y f :: bs)))
    (hf : O.has_type P (.Env tenv bs) f (.FunctionType (ks.map skTy) (skTy k)) = true)
    {l : List Expr} (h : refinedNegs fk tenv Γ y ps U ks k = some l) :
    (∃ q ∈ l, ∃ m, ftruth noGraph O P m (.Env tenv (.Binding y f :: bs)) q = .Ok true) ∨
      O.has_type P (.Env tenv bs) f T = true := by
  unfold refinedKinds at hks
  split at hks
  swap
  · cases hks
  next ks' k' hk1 hU =>
  cases hks
  have hk1 := mapM_skB hk1
  rcases refinedNegs_ok hO hTW htot hHE hfk hk1 hU hE hf h with h | ⟨hw, hr⟩
  · exact .inl h
  refine .inr ?_
  cases T <;> simp only [namedParts, reduceCtorEq] at hT
  · next Ts W =>
    split at hT
    swap
    · cases hT
    next hx =>
    cases hT
    simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at hx
    have heq := fun vs => argParams_typed hO hTW (tenv := tenv) (bs := bs) (E := bs) (vs := vs)
      (Ts := Ts) (i := 0) (fun _ _ _ _ => rfl) fun x h => (hx x h).2
    rw [argParams_types] at hk1
    refine has_type_refined_fun hO hTW hk1 hU hf (fun vs => ?_) fun vs hv => ?_
    · obtain ⟨β, hβ⟩ := hw vs
      cases β with
      | true => exact ⟨true, hTW.det hO (q := .have_types P (.Env tenv bs) vs Ts)
          ((heq vs).symm.trans (hTW.detC (.params_have_types P _ vs _) true hβ))⟩
      | false => exact ⟨false, argParams_false hTW (fun _ _ _ _ => rfl) (fun x h => (hx x h).2) hβ⟩
    · obtain ⟨a, ha, hT⟩ := hr vs ((heq vs).trans hv)
      refine ⟨a, ha, ?_⟩
      obtain ⟨bs', hb⟩ := Inox.Simplified.bind_of_length (param_ids (argParams 0 Ts)) vs (by
        rw [Inox.Simplified.param_ids_length]
        exact Inox.Typing.params_have_types_length hO _ _ ((heq vs).trans hv))
      refine (has_type_agree hTW fun z hz => ?_).trans (hT bs' hb)
      exact (envK_append.lookup_append_not hb fun hm => (hx z hm).1 hz).symm
  · cases hT
    exact has_type_refined_pi hO hTW hk1 hU hf hw hr

end Inox.TypedTerms
