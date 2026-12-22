/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Truth
import Inox.Joined.WitDefs
import Inox.Joined.Foralls

/-!
# The values of the variables of the definitions of whether two function values differ

Where the input says that two function values differ (`neqT`), the pairs of their values are not
extensionally equal (`neqT_ok`). The query gives the variable `d` of a definition
`d = ¬(a(ws) = b(ws))` (`witDefOk`) the value `true` (`witVal`).
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false

open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.FMono (ftruthA_leaf leafT propForm)

section Input

variable {A : Asm} {G : Graph} {O : Oracle} {P : Program}

theorem ftruth_all_mem {n : Int} {env : Env} : ∀ {es : List Expr},
    ftruth_allA A G O P n env es = .Ok true → ∀ e ∈ es, ftruthA A G O P n env e = .Ok true
  | [], _, e, he => by cases he
  | e :: es, h, e', he' => by
    rw [ftruth_allA] at h
    split at h
    · next b hb =>
      split at h
      · next hbt =>
        subst hbt
        rcases List.mem_cons.mp he' with rfl | he'
        · exact hb
        · exact ftruth_all_mem h e' he'
      · cases h
    · cases h
    · cases h

theorem feval_list_bools {n : Int} {env : Env} :
    ∀ cs : List Bool, feval_listA A G O P n env (cs.map .BooleanLiteral) = .Ok (cs.map .BoolV)
  | [] => by simp only [List.map_nil]; rw [feval_listA.eq_def]
  | c :: cs => by
    rw [List.map_cons, feval_listA.eq_def]
    simp only [fevalA, feval_list_bools cs, List.map_cons]

/-- The applications that `appsE` collects have values where the expression has one. -/
theorem appsE_ok {n : Int} {env : Env} (e : Expr) : ∀ (v : Value),
    fevalA A G O P n env e = .Ok v → ∀ p ∈ appsE e, ∃ f r,
      lookup_var (env_vars env) p.1 = .Ok f ∧ fapplyA A G O P n f (p.2.map .BoolV) = .Ok r := by
  induction e using appsE.induct with
  | case1 a b iha ihb =>
    intro v h p hp
    rw [fevalA] at h
    split at h
    · next x hx =>
      split at h
      · next y hy =>
        simp only [appsE, List.mem_append] at hp
        rcases hp with hp | hp
        · exact iha x hx p hp
        · exact ihb y hy p hp
      · cases h
      · cases h
    · cases h
    · cases h
  | case2 f es cs hcs =>
    intro v h p hp
    simp only [appsE, hcs, List.mem_singleton] at hp
    subst hp
    rw [boolLits_eq hcs] at h
    rw [fevalA] at h
    simp only [fevalA] at h
    split at h
    · next fv hfv =>
      rw [feval_list_bools] at h
      exact ⟨fv, v, hfv, h⟩
    · cases h
    · cases h
  | case3 f es hcs =>
    intro v h p hp
    simp [appsE, hcs] at hp
  | case4 e h1 h2 =>
    intro v h p hp
    rw [appsE] at hp
    · cases hp
    all_goals first | exact h1 | exact h2

theorem feval_and_inv {n : Int} {env : Env} : ∀ {es : List Expr},
    feval_andA A G O P n env es = .Ok (.BoolV true) → ∀ e ∈ es, fevalA A G O P n env e = .Ok (.BoolV true)
  | [], _, e, he => by cases he
  | e0 :: es, h, e, he => by
    rw [feval_andA] at h
    split at h
    · next b hb =>
      split at h
      · next hbt =>
        subst hbt
        rcases List.mem_cons.mp he with rfl | he
        · simp only [feval_boolA] at hb
          split at hb
          · next v hv =>
            split at hb
            · cases hb; exact hv
            · cases hb
          · cases hb
          · cases hb
        · exact feval_and_inv h e he
      · cases h
    · cases h
    · cases h

theorem mapM_lits_eq : ∀ es : List Expr, es.mapM Inox.Bridge.litB = boolLits es
  | [] => rfl
  | e :: es => by
    rw [List.mapM_cons, mapM_lits_eq es]
    cases e <;> simp only [Inox.Bridge.litB, boolLits] <;> try rfl
    cases boolLits es <;> rfl

theorem boolApps_eq (e : Expr) : Inox.Bridge.boolApps e = appsE e := by
  induction e using appsE.induct with
  | case1 a b iha ihb => simp only [Inox.Bridge.boolApps, appsE, iha, ihb]
  | case2 f es => simp only [Inox.Bridge.boolApps, appsE, mapM_lits_eq]; cases boolLits es <;> rfl
  | _ =>
    unfold Inox.Bridge.boolApps appsE
    first
    | (simp only [mapM_lits_eq]; done)
    | (simp only [mapM_lits_eq]; split <;> split <;> simp_all)

mutual
/-- The applications at Boolean literals of a constraint of the query that holds, in the reading
`QH` or in that of the evaluator, have values. -/
theorem qh_apps {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {n : Int} {env : Env} :
    ∀ {e : Expr}, QH G O P D S n Γ env e → ∀ p ∈ appsE e, ∃ f r,
      lookup_var (env_vars env) p.1 = .Ok f ∧ fapply G O P n f (p.2.map .BoolV) = .Ok r
  | _, .fnEq _ ha hb _, p, hp => by
    simp only [appsE, List.mem_append] at hp
    rcases hp with hp | hp
    · exact appsE_ok _ _ ha p hp
    · exact appsE_ok _ _ hb p hp
  | _, .eqT _ ha hb, p, hp => by
    simp only [appsE, List.mem_append] at hp
    rcases hp with hp | hp
    · exact qh_apps ha p hp
    · exact qh_apps hb p hp
  | _, .eqF _ ha hb, p, hp => by
    simp only [appsE, List.mem_append] at hp
    rcases hp with hp | hp
    · exact qf_apps ha p hp
    · exact qf_apps hb p hp
  | _, .bool h, p, hp => appsE_ok _ _ h p hp
  | _, .not _, p, hp | _, .and _, p, hp | _, .or _ _, p, hp | _, .impL _, p, hp
  | _, .impR _, p, hp | _, .assume _ _, p, hp | _, .assumeP _ _, p, hp
  | _, .iteT _ _, p, hp | _, .iteF _ _, p, hp => by
    simp [appsE] at hp
/-- The applications at Boolean literals of a constraint of the query that doesn't hold, in the
reading `QF`, have values. -/
theorem qf_apps {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {n : Int} {env : Env} :
    ∀ {e : Expr}, QF G O P D S n Γ env e → ∀ p ∈ appsE e, ∃ f r,
      lookup_var (env_vars env) p.1 = .Ok f ∧ fapply G O P n f (p.2.map .BoolV) = .Ok r
  | _, .fnEq _ ha hb _, p, hp => by
    simp only [appsE, List.mem_append] at hp
    rcases hp with hp | hp
    · exact appsE_ok _ _ ha p hp
    · exact appsE_ok _ _ hb p hp
  | _, .neTF _ ha hb, p, hp => by
    simp only [appsE, List.mem_append] at hp
    rcases hp with hp | hp
    · exact qh_apps ha p hp
    · exact qf_apps hb p hp
  | _, .neFT _ ha hb, p, hp => by
    simp only [appsE, List.mem_append] at hp
    rcases hp with hp | hp
    · exact qf_apps ha p hp
    · exact qh_apps hb p hp
  | _, .bool h, p, hp => appsE_ok _ _ h p hp
  | _, .not _, p, hp | _, .and _ _, p, hp | _, .or _, p, hp | _, .imp _ _, p, hp
  | _, .assume _ _, p, hp | _, .assumeP _ _, p, hp
  | _, .iteT _ _, p, hp | _, .iteF _ _, p, hp => by
    simp [appsE] at hp
end

theorem query_apps {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {n : Int} {env : Env}
    {q : Expr} (h : feval G O P n env q = .Ok (.BoolV true) ∨ QH G O P D S n Γ env q) :
    ∀ p ∈ Inox.Bridge.boolAppsT q, ∃ f r,
      lookup_var (env_vars env) p.1 = .Ok f ∧ fapply G O P n f (p.2.map .BoolV) = .Ok r := by
  intro p hp
  have hb : feval G O P n env q = .Ok (.BoolV true) →
      ∃ f r, lookup_var (env_vars env) p.1 = .Ok f ∧ fapply G O P n f (p.2.map .BoolV) = .Ok r := by
    intro hq
    cases q with
    | And es =>
      simp only [Inox.Bridge.boolAppsT, List.mem_flatMap] at hp
      obtain ⟨e, he, hp⟩ := hp
      rw [fevalA] at hq
      exact qh_apps (D := D) (S := S) (Γ := Γ) (.bool (feval_and_inv hq e he)) p (by rwa [boolApps_eq] at hp)
    | _ =>
      simp only [Inox.Bridge.boolAppsT] at hp
      exact qh_apps (D := D) (S := S) (Γ := Γ) (.bool hq) p (by rwa [boolApps_eq] at hp)
  rcases h with h | h
  · exact hb h
  · cases q with
    | And es =>
      cases h with
      | and h =>
        simp only [Inox.Bridge.boolAppsT, List.mem_flatMap] at hp
        obtain ⟨e, he, hp⟩ := hp
        exact qh_apps (h e he) p (by rwa [boolApps_eq] at hp)
      | bool h => exact hb h
    | _ =>
      simp only [Inox.Bridge.boolAppsT] at hp
      exact qh_apps h p (by rwa [boolApps_eq] at hp)

/-- The pairs that `neqT` collects are of function values that aren't extensionally equal, where
the expression holds. -/
theorem neqT_ok {n : Int} {env : Env} (e : Expr) :
    ftruthA A G O P n env e = .Ok true → ∀ p ∈ neqT e, ∃ f g,
      lookup_var (env_vars env) p.1 = .Ok f ∧ lookup_var (env_vars env) p.2 = .Ok g ∧
      O.ext_equal P f g = false := by
  induction e using neqT.induct with
  | case1 es ih =>
    intro h p hp
    rw [ftruthA] at h
    simp only [neqT, List.mem_flatMap] at hp
    obtain ⟨⟨e, he⟩, -, hp⟩ := hp
    exact ih e he (ftruth_all_mem h e he) p hp
  | case2 f g =>
    intro h p hp
    simp only [neqT, List.mem_singleton] at hp
    subst hp
    rw [ftruthA] at h
    split at h
    · next b hb =>
      simp only [Result.Ok.injEq, Bool.not_eq_true'] at h
      subst h
      rw [ftruthA] at hb
      simp only [fevalA] at hb
      split at hb
      · next x hx =>
        split at hb
        · next y hy =>
          split at hb
          · simp only [Result.Ok.injEq] at hb
            exact ⟨x, y, hx, hy, hb⟩
          · cases hb
        · cases hb
        · cases hb
      · cases hb
      · cases hb
    · cases h
    · cases h
  | case3 e h1 h2 =>
    intro _ p hp
    rw [neqT] at hp
    · cases hp
    all_goals first | exact h1 | exact h2

/-- The evaluation of `¬(a(ws) = b(ws))`. -/
theorem feval_witNe {m : Int} {env : Env} {a b : Id} {ws : List Id} {fa fb ra rb : Value}
    {vs : List Value} {c : Bool}
    (ha : lookup_var (env_vars env) a = .Ok fa) (hb : lookup_var (env_vars env) b = .Ok fb)
    (hws : feval_listA A G O P m env (ws.map .Variable) = .Ok vs)
    (hra : fapplyA A G O P m fa vs = .Ok ra) (hrb : fapplyA A G O P m fb vs = .Ok rb)
    (hv : O.value_eq P m ra rb = .Ok c) :
    fevalA A G O P m env (witNe a b ws) = .Ok (.BoolV (!c)) := by
  simp only [witNe, fevalA, feval_boolA, ha, hb, hws, hra, hrb, hv]

/-- Where `¬(a(ws) = b(ws))` has a value, the applications have values. -/
theorem feval_witNe_inv {m : Int} {env : Env} {a b : Id} {ws : List Id} {v : Value}
    (h : fevalA A G O P m env (witNe a b ws) = .Ok v) :
    ∃ fa fb vs ra rb, lookup_var (env_vars env) a = .Ok fa ∧
      lookup_var (env_vars env) b = .Ok fb ∧
      feval_listA A G O P m env (ws.map .Variable) = .Ok vs ∧
      fapplyA A G O P m fa vs = .Ok ra ∧ fapplyA A G O P m fb vs = .Ok rb := by
  simp only [witNe, fevalA, feval_boolA] at h
  split at h
  · next c hc =>
    split at hc
    · next x hx =>
      split at hx
      · next ea hea =>
        split at hx
        · next eb heb =>
          split at hea
          · next fa hfa =>
            split at hea
            · next vs hvs =>
              split at heb
              · next fb hfb =>
                split at heb
                · next vs' hvs' =>
                  rw [hvs] at hvs'
                  cases hvs'
                  exact ⟨fa, fb, vs, ea, eb, hfa, hfb, hvs, hea, heb⟩
                all_goals cases heb
              all_goals cases heb
            all_goals cases hea
          all_goals cases hea
        all_goals cases hx
      all_goals cases hx
    all_goals cases hc
  all_goals cases h

/-- The values of the variables `ws` in an environment are the Booleans `cs`: their list
evaluates to them. -/
theorem feval_list_vars {m : Int} {env : Env} : ∀ {ws : List Id} {cs : List Bool},
    List.Forall₂ (fun w c => lookup_var (env_vars env) w = .Ok (.BoolV c)) ws cs →
    feval_listA A G O P m env (ws.map .Variable) = .Ok (cs.map .BoolV)
  | [], [], .nil => by simp only [List.map_nil]; rw [feval_listA.eq_def]
  | w :: ws, c :: cs, .cons h hs => by
    rw [List.map_cons, feval_listA.eq_def]
    simp only [fevalA, h, feval_list_vars hs, List.map_cons]

theorem feval_equals_inv {m : Int} {env : Env} {a b : Expr} {v : Value}
    (h : fevalA A G O P m env (.Equals a b) = .Ok v) :
    ∃ x y, fevalA A G O P m env a = .Ok x ∧ fevalA A G O P m env b = .Ok y ∧
      O.value_eq P m x y = .Ok (match v with | .BoolV c => c | _ => false) ∧ ∃ c, v = .BoolV c := by
  rw [fevalA] at h
  split at h
  · next x hx =>
    split at h
    · next y hy =>
      split at h
      · next c hc =>
        cases h
        exact ⟨x, y, hx, hy, hc, c, rfl⟩
      all_goals cases h
    all_goals cases h
  all_goals cases h

theorem feval_list_vars_inv {m : Int} {env : Env} : ∀ {ws : List Id} {vs : List Value},
    feval_listA A G O P m env (ws.map .Variable) = .Ok vs →
    List.Forall₂ (fun w v => lookup_var (env_vars env) w = .Ok v) ws vs
  | [], vs, h => by
    simp only [List.map_nil] at h; rw [feval_listA.eq_def] at h; cases h; exact .nil
  | w :: ws, vs, h => by
    rw [List.map_cons, feval_listA.eq_def] at h
    simp only [fevalA] at h
    split at h
    · next v hv =>
      split at h
      · next vs' hvs' =>
        cases h
        exact .cons hv (feval_list_vars_inv hvs')
      all_goals cases h
    all_goals cases h

end Input

/-! ## The values of the variables of the definitions -/

/-- The value that the query gives a variable `y` of a definition of whether two function values
differ that the check takes: `true`. -/
def witVal (L : Link) (W Γt : List (Id × Ty)) (Qt : List Expr) (hold : Expr → Bool) (y : Id) :
    Option Bool :=
  if (Qt.filter (witDefOk L W Γt Qt hold)).any (fun q => match witDefParts q with
    | some (d, _, _, _) => d == y
    | none => false) then some true else none

theorem witDefParts_var (z : Id) : witDefParts (.Variable z) = none := rfl
theorem witDefParts_not (z : Id) : witDefParts (.Not (.Variable z)) = none := rfl

/-- What `witDefOk` says. -/
theorem witDefOk_spec {L : Link} {W Γt : List (Id × Ty)} {Qt : List Expr} {hold : Expr → Bool}
    {q' : Expr} (h : witDefOk L W Γt Qt hold q' = true) :
    ∃ d a b ws, witDefParts q' = some (d, a, b, ws) ∧ L.pre d = none ∧ W.lookup d = none ∧
      Γt.lookup d = some .BooleanType ∧
      (∀ q ∈ Qt, ∀ z, (q = .Variable z ∨ q = .Not (.Variable z)) → z ≠ d) ∧
      hold (witNe a b ws) = true := by
  unfold witDefOk at h
  split at h
  · next d a b ws hp =>
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    refine ⟨d, a, b, ws, hp, h1, h2, ?_, fun q hq z hz => ?_, h5⟩
    · revert h3
      cases Γt.lookup d with
      | none => simp
      | some T => cases T <;> simp
    · have := h4 q hq
      rcases hz with rfl | rfl <;> simpa using this
  · cases h

/-- The variables that the query asserts, or asserts the negation of, have no value of
`witVal`. -/
theorem witVal_lit {L : Link} {W Γt : List (Id × Ty)} {Qt : List Expr} {hold : Expr → Bool}
    {y : Id} (hy : .Variable y ∈ Qt ∨ .Not (.Variable y) ∈ Qt) :
    witVal L W Γt Qt hold y = none := by
  unfold witVal
  split
  · next h =>
    exfalso
    obtain ⟨q, hq, hd⟩ := List.any_eq_true.mp h
    obtain ⟨hqQ, hok⟩ := List.mem_filter.mp hq
    obtain ⟨d, a, b, ws, hp, -, -, -, hall, -⟩ := witDefOk_spec hok
    simp only [hp, beq_iff_eq] at hd
    subst hd
    rcases hy with hy | hy
    · exact hall _ hy d (.inl rfl) rfl
    · exact hall _ hy d (.inr rfl) rfl
  · rfl

/-- The value of `witVal` of the variable of a definition that the check takes is `true`. -/
theorem witVal_def {L : Link} {W Γt : List (Id × Ty)} {Qt : List Expr} {hold : Expr → Bool}
    {q' : Expr} (hq' : q' ∈ Qt) (hok : witDefOk L W Γt Qt hold q' = true) {d a b : Id}
    {ws : List Id} (hp : witDefParts q' = some (d, a, b, ws)) :
    witVal L W Γt Qt hold d = some true := by
  unfold witVal
  split
  · rfl
  · next h => exact absurd (List.any_eq_true.mpr ⟨q', List.mem_filter.mpr ⟨hq', hok⟩, by simp [hp]⟩) h

/-! ## The values of the variables for the truth of quantifiers -/

/-- What `Link.truth` says. -/
theorem truth_spec {R : InputRead} {r : TermSteps} {L : Link} {y : Id} {e : Expr}
    (h : L.truth R r y = some e) :
    L.pre y = none ∧ (L.wkeys R).lookup y = none ∧
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y = some .BooleanType ∧
      (∀ q ∈ queryOf r.tuples (appIds r) r.query, ∀ z,
        (q = .Variable z ∨ q = .Not (.Variable z)) → z ≠ y) ∧
      ∀ q ∈ queryOf r.tuples (appIds r) r.query, ∀ d a b ws,
        witDefParts q = some (d, a, b, ws) → d ≠ y := by
  unfold Link.truth at h
  obtain ⟨-, h⟩ := Option.filter_eq_some_iff.mp h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, ?_, fun q hq z hz => ?_, fun q hq d a b ws hd => ?_⟩
  · revert h3
    cases (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y with
    | none => simp
    | some T => cases T <;> simp
  · have := h4 q hq
    rcases hz with rfl | rfl <;> simpa using this
  · have := h4 q hq
    split at this
    · cases hd
    · cases hd
    · rw [hd] at this; simpa using this

/-- The variables that the query asserts, or asserts the negation of, stand for the truth of no
quantifier. -/
theorem truth_lit {R : InputRead} {r : TermSteps} {L : Link} {y : Id}
    (hy : .Variable y ∈ queryOf r.tuples (appIds r) r.query ∨
      .Not (.Variable y) ∈ queryOf r.tuples (appIds r) r.query) : L.truth R r y = none := by
  rcases h : L.truth R r y with _ | e
  · rfl
  · obtain ⟨-, -, -, h4, -⟩ := truth_spec h
    rcases hy with hy | hy
    · exact absurd rfl (h4 _ hy y (.inl rfl))
    · exact absurd rfl (h4 _ hy y (.inr rfl))

/-- The variables of `Link.truth` have no value of `witVal`. -/
theorem witVal_truth {R : InputRead} {r : TermSteps} {L : Link} {W Γt : List (Id × Ty)}
    {hold : Expr → Bool} {y : Id} {e : Expr} (h : L.truth R r y = some e) :
    witVal L W Γt (queryOf r.tuples (appIds r) r.query) hold y = none := by
  unfold witVal
  split
  · next hw =>
    exfalso
    obtain ⟨q, hq, hd⟩ := List.any_eq_true.mp hw
    obtain ⟨hqQ, hok⟩ := List.mem_filter.mp hq
    obtain ⟨d, a, b, ws, hp, -⟩ := witDefOk_spec hok
    simp only [hp, beq_iff_eq] at hd
    exact (truth_spec h).2.2.2.2 q hqQ d a b ws hp hd
  · rfl

open Classical in
/-- The value that the query gives a variable `y` for the truth of a quantifier of the input, in
the environment `env` of a solution: whether the quantifier doesn't fail. -/
noncomputable def truthVal (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link) (env : Env)
    (y : Id) : Option Bool :=
  (L.truth R r y).map fun e => decide (¬ ∃ n, ftruth noGraph O R.program n env e = .Ok false)

/-- An implication whose premise is false is true. -/
theorem feval_implies_false {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {g b : Expr} (hg : feval G O P fuel env g = .Ok (.BoolV false)) :
    feval G O P fuel env (.Implies g b) = .Ok (.BoolV true) := by
  rw [fevalA]
  simp only [feval_boolA, hg]
  simp

/-- The variable for the truth of a quantifier that holds is true. -/
theorem truthVal_true {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L : Link}
    {env : Env} {y : Id} {e : Expr} (h : L.truth R r y = some e)
    (he : ∃ n, ftruth noGraph O R.program n env e = .Ok true) :
    truthVal O R r L env y = some true := by
  obtain ⟨n, hn⟩ := he
  simp only [truthVal, h, Option.map_some, Option.some.injEq, decide_eq_true_eq]
  rintro ⟨m, hm⟩
  cases Inox.FMono.ftruth_detA hO hn hm

/-- The variable for the truth of a quantifier that fails is false. -/
theorem truthVal_false {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}
    {env : Env} {y : Id} {e : Expr} (h : L.truth R r y = some e)
    (he : ∃ n, ftruth noGraph O R.program n env e = .Ok false) :
    truthVal O R r L env y = some false := by
  simp only [truthVal, h, Option.map_some, Option.some.injEq, decide_eq_false_iff_not, not_not]
  exact he

end Inox.Joined
