/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Rules.Means
import Inox.Reached.Steps
import Inox.Rules.EnablesCheck

/-!
# The rule `Enables`, for calls

The target of an `Enables` rule is the activation literal of the calls that an instance of a
template unfolds. Its meaning is that each of these calls gives a value (`callMeans`), and the
rule holds where its blocker implies that: where the blocker holds, evaluation goes through the
call. `Inox/Rules/EnablesCheck.lean` checks that for each `Enables` step and for each of its blockers, as `reachedBy`
of `Inox/Reached/Check.lean` decides it, with the definitions of the steps before it and the calls
that the targets of those steps guard (`enablesSemB`), and proves that the step then meets the
obligation of `StepsSemOk` (`enables_sem_obligation`).

Unlike `Paths.guards`, the check reads no activation literal as holding only where one of its
blockers does (`Paths.under` with no `enab`): a target holds where its meaning does, and so may
hold where none of its first blockers does, as a cycle of calls makes it.

The meaning of a target is about the arguments of its calls, which have to be defined before the
target: `callMeans_keeps` gives `MeansKeeps` where the constants of these calls are among those of
the clauses before the step.
-/

namespace Inox.Rules

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Bridge
open Inox.Model
open Inox.Semantics

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

/-! ## The constants of a term -/

theorem mem_addConsts (acc : List (native_String × SmtType)) (s : native_String) (T : SmtType)
    (t : SmtTerm) : (s, T) ∈ addConsts acc t ↔ (s, T) ∈ acc ∨ mentions s T t = true := by
  cases t
  case UConst s' T' =>
    simp only [addConsts, mentions, List.mem_cons, Prod.mk.injEq, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro (⟨rfl, rfl⟩ | h)
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl h
    · rintro (h | ⟨rfl, rfl⟩)
      · exact Or.inr h
      · exact Or.inl ⟨rfl, rfl⟩
  all_goals
    simp only [addConsts, mentions, Bool.or_eq_true, Bool.false_eq_true, or_false, or_assoc,
      mem_addConsts]
termination_by structural t

theorem mem_addConsts_of_mentions {s : native_String} {T : SmtType} {t : SmtTerm}
    (h : mentions s T t = true) : (s, T) ∈ addConsts [] t :=
  (mem_addConsts [] s T t).mpr (Or.inr h)

theorem mentions_spine {s : native_String} {T : SmtType} :
    ∀ {f : SmtTerm} {us : List SmtTerm}, mentions s T (spine f us) = false →
      mentions s T f = false ∧ ∀ u ∈ us, mentions s T u = false
  | f, [], h => ⟨h, by simp⟩
  | f, a :: as, h => by
    obtain ⟨hfa, has⟩ := mentions_spine (f := .Apply f a) (us := as) h
    simp only [mentions, Bool.or_eq_false_iff] at hfa
    refine ⟨hfa.1, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hfa.2
    · exact has u hu

/-! ## The meaning of a target -/

section Enables
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- Reinterpreting a constant that a call doesn't mention doesn't change whether it gives a
value. -/
theorem called_setConst {M : SmtModel} {s : native_String} {T : SmtType} (v : SmtValue)
    (hs : Unreserved s) {c : SmtTerm} (hm : mentions s T c = false) :
    Called G O P D S (setConst s T M v) c ↔ Called G O P D S M c := by
  constructor
  · rintro ⟨s', hs', us, vs, rfl, hus, hvs, hres⟩
    have hu := (mentions_spine hm).2
    refine ⟨s', hs', us, vs, rfl, ?_, hvs, hres⟩
    rw [← hus]
    exact List.map_congr_left fun u h => (eval_setConst hs M v u (hu u h)).symm
  · rintro ⟨s', hs', us, vs, rfl, hus, hvs, hres⟩
    have hu := (mentions_spine hm).2
    refine ⟨s', hs', us, vs, rfl, ?_, hvs, hres⟩
    rw [← hus]
    exact List.map_congr_left fun u h => eval_setConst hs M v u (hu u h)

variable (G O P D S) in
/-- The meaning of the target `c` of an `Enables` step, among the pairs `cands` of an activation
literal and a call that it guards: each call that `c` guards gives a value. -/
def callMeans (cands : List (SmtTerm × SmtTerm)) (c : Term) (M : SmtModel) : Prop :=
  ∀ q ∈ cands, q.1 = __eo_to_smt c → Called G O P D S M q.2

theorem callMeans_keeps {cands : List (SmtTerm × SmtTerm)} {c : Term} {assums : List Term}
    (h : callsBefore cands c assums = true) :
    MeansKeeps (callMeans G O P D S cands) c assums := by
  intro M s T v hs hfresh
  simp only [callsBefore, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, List.any_eq_true] at h
  refine forall_congr' fun q => imp_congr_right fun hq => imp_congr_right fun hqc => ?_
  apply called_setConst v hs
  cases hm : mentions s T q.2
  · rfl
  · rcases h q hq with h | h
    · exact absurd hqc h
    · obtain ⟨a, ha, hma⟩ := h (s, T) (mem_addConsts_of_mentions hm)
      rw [hfresh a ha] at hma
      cases hma

/-! ## The paths of the steps before a target -/

/-- A model of the clauses of the steps `done` where the calls and the variables agree is one that
the check is about, with the paths of `done`. -/
theorem ctx_sem {Γ : List (Id × Ty)} {env : Env} {r : TermSteps} {done : List Step}
    {M : SmtModel} (hA : Agrees G O P D S Γ env M) {assums : List Term}
    (hsub : ∀ st ∈ done, ∀ t ∈ st.clauses, t ∈ assums) (hsat : Satisfies M assums)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true) :
    Ctx G O P D S Γ env (pathsSem r done) M where
  alls := halls
  wf := hsat.1
  calls := hA.1
  vars := hA.2.1
  base := hbase
  defs := by
    intro d hd
    simp only [pathsSem, doneDefs, List.mem_filterMap] at hd
    obtain ⟨st, hst, hd⟩ := hd
    cases st <;> simp only [Option.some.injEq, reduceCtorEq] at hd
    case define c rhs =>
      subst hd
      have h := hsat.2 (Extend.mkEq c rhs) (hsub _ hst _ (by simp [Step.clauses]))
      simpa only [Extend.eo_to_smt_mkEq] using h
  enab := by intro q hq; simp [pathsSem] at hq
  known := by intro p hp; simp [pathsSem] at hp
  eqs := hE

/-- The targets of `done` that hold where their meanings do imply that the calls they guard give
values. -/
theorem inv_sem {cands : List (SmtTerm × SmtTerm)} {done : List Step} {M : SmtModel}
    (hdone : ∀ st ∈ done, SemOnly (callMeans G O P D S cands) st M) :
    Inv G O P D S M (candsOf cands done) := by
  intro q hq hv
  simp only [candsOf, List.mem_filter, doneTargets, List.contains_iff_mem,
    List.mem_filterMap] at hq
  obtain ⟨hq, st, hst, hc⟩ := hq
  cases st <;> simp only [Option.some.injEq, reduceCtorEq] at hc
  case enables c bs =>
    have h := hdone _ hst
    simp only [SemOnly] at h
    rw [← hc] at hv
    exact h.mp hv q hq hc.symm

/-! ## The check, and the obligation of a step -/

/-- The obligation of an `Enables` step that `enablesSemB` accepts: where a blocker holds, in a
model of the clauses before it where the calls and the variables agree and the targets before it
hold where their meanings do, each call that the target guards gives a value. -/
theorem enables_sem_obligation (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} {cands : List (SmtTerm × SmtTerm)} {done : List Step} {c : Term}
    {bs : List Term} (hchk : enablesSemB r cands done c bs = true)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    {M : SmtModel} (hA : Agrees G O P D S Γ env M) {assums : List Term}
    (hsub : ∀ st ∈ done, ∀ t ∈ st.clauses, t ∈ assums) (hsat : Satisfies M assums)
    (hdone : ∀ st ∈ done, SemOnly (callMeans G O P D S cands) st M) :
    ∀ b ∈ bs, __smtx_model_eval M (__eo_to_smt b) = SmtValue.Boolean true →
      callMeans G O P D S cands c M := by
  intro b hb hbv q hq hqc
  have hM := ctx_sem (r := r) hA hsub hsat hbase hE halls
  have hJ := inv_sem (G := G) (O := O) (P := P) (D := D) (S := S) hdone
  simp only [enablesSemB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at hchk
  rcases hchk q hq with h | h
  · exact absurd hqc h
  · exact called_of_reachedBy hO hty hS hP hEnv hM hJ
      (kSound_under hty hM.wf
        (kSound_append (kSound_closeK hM.close
          ((pathsSem r done).defs.length + (pathsSem r done).ones.length)
          (lits_sound _ true hbv)) hM.known)) (h b hb)

/-- A later `Enables` rule `(=> b c)` of a target that holds where its meaning does, whose blocker
`enablesSemB` accepts with all the steps before it, holds in the models of all the clauses of the
steps where the calls and the variables agree. -/
theorem enables_fact_sem (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} {cands : List (SmtTerm × SmtTerm)} {b c : Term} {bs : List Term}
    (hst : Step.enables c bs ∈ r.fresh)
    (hchk : enablesSemB r cands r.fresh c [b] = true)
    (hbool : __smtx_typeof (__eo_to_smt (mkImp b c)) = SmtType.Bool)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    {M : SmtModel} (hA : Agrees G O P D S Γ env M) {assums : List Term}
    (hsub : ∀ st ∈ r.fresh, ∀ t ∈ st.clauses, t ∈ assums) (hsat : Satisfies M assums)
    (hsem : ∀ st ∈ r.fresh, SemOnly (callMeans G O P D S cands) st M) :
    __smtx_model_eval M (__eo_to_smt (mkImp b c)) = SmtValue.Boolean true := by
  have h := hsem _ hst
  simp only [SemOnly] at h
  exact enables_fact_of_means hty hsat.1 hbool h fun hbv =>
    enables_sem_obligation hO hty hS hP hEnv hchk hbase hE halls hA hsub hsat hsem b
      List.mem_cons_self hbv

/-! ## All the steps -/

/-- The steps that `enablesSemAll` accepts, fresh, of constants that keep the models where the
calls and the variables agree, can follow the clauses before them with the meanings of their
targets (`StepsSemOk`). -/
theorem stepsSemOk_of_enablesSemAll (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} {cands : List (SmtTerm × SmtTerm)}
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true) :
    ∀ (sts : List Step) (assums : List Term) (done : List Step), StepsFresh assums sts →
      (∀ st ∈ sts, KeepsConst (Agrees G O P D S Γ env) st.const) →
      (∀ st ∈ done, ∀ t ∈ st.clauses, t ∈ assums) →
      enablesSemAll r cands done assums sts = true →
      StepsSemOk (Agrees G O P D S Γ env) (callMeans G O P D S cands) done assums sts
  | [], _, _, _, _, _, _ => trivial
  | st :: sts, assums, done, ⟨hf, hfs⟩, hk, hsub, hchk => by
    simp only [enablesSemAll, Bool.and_eq_true] at hchk
    obtain ⟨hst, hrest⟩ := hchk
    have hsub' : ∀ st0 ∈ done ++ [st], ∀ t ∈ st0.clauses, t ∈ assums ++ st.clauses := by
      intro st0 h0 t ht
      rcases List.mem_append.mp h0 with h0 | h0
      · exact List.mem_append_left _ (hsub st0 h0 t ht)
      · rw [List.mem_singleton.mp h0] at ht
        exact List.mem_append_right _ ht
    refine ⟨?_, stepsSemOk_of_enablesSemAll hO hty hS hP hEnv hbase hE halls sts _ _ hfs
      (fun st' h => hk st' (List.mem_cons_of_mem _ h)) hsub' hrest⟩
    have hk0 := hk st List.mem_cons_self
    cases st
    case fact => exact absurd hf.1 (by simp [Step.isFact])
    case enables c bs =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hst
      obtain ⟨⟨hne, hcb⟩, hen⟩ := hst
      exact ⟨hf, hk0, hne, callMeans_keeps hcb, fun M hA hsat hdone =>
        enables_sem_obligation hO hty hS hP hEnv hen hbase hE halls hA hsub hsat hdone⟩
    all_goals exact ⟨hf, hk0⟩

/-- The steps of an accepted certificate whose `Enables` steps `enablesSemAll` accepts can follow
the base clauses with the meanings of their targets, in the models where the calls and the
variables agree. -/
theorem stepsSemOk_of_check (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env} (hEnv : EnvTy D Γ env)
    {r : TermSteps} {cands : List (SmtTerm × SmtTerm)} (hcheck : r.check = true)
    (hapart : apart D S Γ r = true) (hen : enablesSemAll r cands [] r.base r.fresh = true)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true) :
    StepsSemOk (Agrees G O P D S Γ env) (callMeans G O P D S cands) [] r.base r.fresh := by
  simp only [TermSteps.check, Bool.and_eq_true, List.all_eq_true, Std.HashSet.contains_ofList,
    List.contains_iff_mem, derivedB, decide_eq_true_eq] at hcheck
  obtain ⟨⟨hfresh, -⟩, -⟩ := hcheck
  exact stepsSemOk_of_enablesSemAll hO hty hS hP hEnv hbase hE halls r.fresh r.base []
    (stepsFresh_of_stepsFreshB (namesCover_base r.base) hfresh) (keeps_of_apart hapart)
    (by simp) hen


/-- An accepted certificate whose `Enables` steps `enablesSemAll` accepts, with the calls that
the activation literals guard (`callCands`), has no model where the calls and the variables agree,
given that its facts hold in the models of the clauses before them where, too, each target holds
exactly where each call that it guards gives a value. -/
theorem no_agreeing_model_of_accept_calls (sound : LogosSound) (hO : O.Sound) (hty : LogosTyping)
    (hS : SigOk D S) (hP : ProgTy G O D S P) {Γ : List (Id × Ty)} {env : Env}
    (hEnv : EnvTy D Γ env) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r) (hcheck : r.check = true)
    (htrust : r.TrustedHold) (hapart : apart D S Γ r = true)
    (hen : enablesSemAll r (callCands r) [] r.base r.fresh = true)
    (hbase : ∀ t ∈ baseEv r, ∃ q, HasTy D S Γ q .BooleanType ∧ __eo_to_smt t = tr D S Γ q ∧
      ∃ n v, feval G O P n env q = .Ok v)
    (hE : ∀ e ∈ funEqs r, ∃ s ∈ S, EqFor G P D S s e)
    (halls : ∀ a ∈ (pathsOf r).alls, ∃ x T b, a = (nm x, trT D T, tr D S ((x, T) :: Γ) b) ∧
      (T = .IntegerType ∨ T = .BooleanType) ∧ QBinder D S x T ∧
      HasTy D S ((x, T) :: Γ) b .BooleanType ∧ asmC G O P env [.Param x T] b = some true)
    (hfacts : FactsHold (fun M => Agrees G O P D S Γ env M ∧
      ∀ st ∈ r.fresh, SemOnly (callMeans G O P D S (callCands r)) st M)
      (extend r.base r.fresh) r.facts) :
    ∀ M, Agrees G O P D S Γ env M → ¬ Satisfies M r.base :=
  no_good_model_of_accept_sem sound hty _ _ hAccept hr hcheck htrust
    (stepsSemOk_of_check hO hty hS hP hEnv hcheck hapart hen hbase hE halls) hfacts

end Enables

end Inox.Rules
