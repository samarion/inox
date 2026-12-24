/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Uniq
public import Inox.Rules.Kinds
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section


/-!
# The symbols that the query doesn't constrain

The solver also declares functions of its own that neither the query nor the program has, such as
`fails`, that says where the application of a function value fails, in `(= fails!2 (fails!3 f x))`,
and Boolean constants that no step defines, such as the failure literal of a call that the unrolling
never reaches, in `(= fails!2 (and b!5 fails!3))`, where the call of `fails!3` is in the body of the
last unfolding of a recursive function. Nothing that the model of a solution is to satisfy mentions
them, so the intended model can give them any value. It reads each of those with a Boolean result as
false everywhere (`Silent`), so that their applications, and the constants, are false in the clauses
of the steps and in the facts (`silentClauses`). For the failure literal of a call this is its
meaning where the call is reached: the start of the unfolding whose body has the call means that the
unfolded call gives a value, and so does each call that its body reaches.
The Booleans that say whether a value is of a type are not among them (`choiceNames`): the model
chooses what they are.
-/

namespace Inox.Rules

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Semantics

/-- The sort of a Boolean, or of a function that gives one at all its arguments. -/
def boolFn : SmtType → Bool
  | .FunType _ B => boolFn B
  | .Bool => true
  | _ => false

/-- The symbol `p` is a Boolean function that the base clauses don't mention, and that is no function
of the program, no variable of the query and no constant of the steps. -/
def silentOk (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (r : TermSteps)
    (p : native_String × SmtType) : Bool :=
  boolFn p.2 && decide (Unreserved p.1) &&
  r.base.all (fun t => !mentions p.1 p.2 (__eo_to_smt t)) &&
  S.all (fun g => !decide (nm g.name = p.1 ∧ (g.toDef D).ty = p.2)) &&
  Γ.all (fun q => !decide (nm q.1 = p.1 ∧ trT D q.2 = p.2)) &&
  r.fresh.all fun st => !decide (__eo_to_smt st.const = .UConst p.1 p.2)

/-- The applications of `t` and its constants. -/
def appsAndConsts (t : SmtTerm) : List SmtTerm :=
  appTerms t ++ (subterms t).filter fun | .UConst _ _ => true | _ => false

/-- The applications of Boolean functions and the Boolean constants in the clauses of the steps and in
the facts of `r`, each with the symbol that it applies or is. -/
def boolApps (r : TermSteps) : List ((native_String × SmtType) × SmtTerm) :=
  (((extend r.base r.fresh ++ r.facts).map __eo_to_smt).flatMap appsAndConsts).filterMap fun c =>
    match smtHead c with
    | .UConst s T => if boolFn T && decide (__smtx_typeof c = .Bool) then some ((s, T), c) else none
    | _ => none

/-- The Boolean constants that an instance makes with a constant of another sort that nothing defines
either, neither a step nor the base clauses: such a Boolean says whether a function value or a
collection isn't of a type, at that constant, its argument or its element. The model chooses both
(`Inox.Certify.witsOf`, `Inox.Certify.collsOf`), so that such a Boolean isn't false everywhere. -/
def choiceNames (r : TermSteps) : Std.HashSet native_String :=
  let steps := addClauseNames {} (r.fresh.map (·.const))
  let base := addClauseNames {} r.base
  let free (n : native_String) : Bool := !steps.contains n && !base.contains n
  r.instances.foldl (fun names (ds, cs) =>
    let us := (ds ++ cs).flatMap fun c => subterms (__eo_to_smt c)
    if us.any fun | .UConst _ .Bool | .UConst _ (.FunType _ _) => false
                  | .UConst n _ => free n
                  | _ => false
    then us.foldl (fun names u => match u with
      | .UConst n .Bool => if free n then names.insert n else names
      | _ => names) names
    else names) {}

/-- The symbols that `silentOk` accepts among those of `boolApps`, but those of `choiceNames`. -/
def silents (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (r : TermSteps) :
    List (native_String × SmtType) :=
  let choices := choiceNames r
  (((boolApps r).map Prod.fst).eraseDups.filter fun p => !choices.contains p.1).filter
    (silentOk D S Γ r)

/-- The applications of the symbols of `silents` are false. -/
def silentClauses (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (r : TermSteps) :
    List SmtTerm :=
  let Q := silents D S Γ r
  (((boolApps r).filter fun q => Q.contains q.1).map fun q => SmtTerm.not q.2).uniqT

/-- The symbols of `Q` have the default values of their sorts: functions that are false everywhere. -/
def Silent (Q : List (native_String × SmtType)) (M : SmtModel) : Prop :=
  ∀ p ∈ Q, __smtx_model_eval M (.UConst p.1 p.2) = __smtx_type_default p.2

section Sound

theorem typeof_default_boolFn {T : SmtType} (h : boolFn T = true) :
    __smtx_typeof_value (__smtx_type_default T) = T := by
  cases T <;> simp_all [boolFn, __smtx_type_default, __smtx_typeof_value]

theorem canonical_default_boolFn (uc : SmtUSortDom) {T : SmtType} (h : boolFn T = true) :
    __smtx_value_canonical uc (__smtx_type_default T) = true := by
  cases T <;> simp_all [boolFn, __smtx_type_default, __smtx_value_canonical]

/-- An application of a symbol that has the default value of its sort has that of its own sort. -/
theorem eval_silent (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {s : native_String}
    {T : SmtType} (hT : boolFn T = true)
    (hs : __smtx_model_eval M (.UConst s T) = __smtx_type_default T) :
    ∀ {t : SmtTerm}, smtHead t = .UConst s T → __smtx_typeof t ≠ .None →
      boolFn (__smtx_typeof t) = true ∧
        __smtx_model_eval M t = __smtx_type_default (__smtx_typeof t)
  | .Apply f x, hh, ht => by
    have hh' : smtHead f = .UConst s T := hh
    have hap : __smtx_typeof (.Apply f x) =
          __smtx_typeof_apply (__smtx_typeof f) (__smtx_typeof x) ∧
        __smtx_model_eval M (.Apply f x) =
          __smtx_model_eval_apply M (__smtx_model_eval M f) (__smtx_model_eval M x) := by
      cases f <;> simp only [smtHead, reduceCtorEq] at hh' <;>
        exact ⟨by simp only [__smtx_typeof], by simp only [__smtx_model_eval]⟩
    rw [hap.1] at ht ⊢
    rw [hap.2]
    have hf : __smtx_typeof f ≠ .None := fun h => ht (by rw [h]; rfl)
    obtain ⟨hb, he⟩ := eval_silent hty hwf hT hs hh' hf
    rw [he]
    generalize __smtx_typeof f = F at hb ht
    cases F <;> simp only [boolFn, Bool.false_eq_true] at hb
    · simp [__smtx_typeof_apply] at ht
    · rename_i A B
      have hx : __smtx_typeof x ≠ .None := by
        intro h
        simp [__smtx_typeof_apply, __smtx_typeof_guard, native_ite, native_Teq, h] at ht
        exact ht.1 ht.2.1
      have hv : __smtx_model_eval M x ≠ .NotValue := fun h => hx (by
        rw [← (hty.1 M x hwf hx).1, h]; rfl)
      have hB : __smtx_typeof_apply (.FunType A B) (__smtx_typeof x) = B := by
        by_cases h1 : A = .None <;> by_cases h2 : A = __smtx_typeof x <;>
          simp_all [__smtx_typeof_apply, __smtx_typeof_guard, native_ite, native_Teq]
      rw [hB]
      refine ⟨hb, ?_⟩
      rw [__smtx_type_default]
      cases hx' : __smtx_model_eval M x <;>
        first | exact absurd hx' hv | simp [__smtx_model_eval_apply, native_eval_fun_apply]
  | .UConst a A, hh, ht => by
    simp only [smtHead, SmtTerm.UConst.injEq] at hh
    obtain ⟨rfl, rfl⟩ := hh
    rw [typeof_uconst ht]
    exact ⟨hT, hs⟩

/-- The clauses of `silentClauses` hold where the symbols are read as `Silent` says. -/
theorem silentClauses_hold (hty : LogosTyping) {D : List Data} {S : List Sig} {Γ : List (Id × Ty)}
    {r : TermSteps} {M : SmtModel} (hwf : model_wf M) (h : Silent (silents D S Γ r) M) :
    ∀ c ∈ silentClauses D S Γ r, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  simp only [silentClauses, List.mem_eraseDups, List.mem_map, List.mem_filter,
    List.contains_iff_mem] at hc
  obtain ⟨⟨p, t⟩, ⟨hq, hp⟩, rfl⟩ := hc
  obtain ⟨u, -, hu⟩ := List.mem_filterMap.mp hq
  split at hu
  swap
  · cases hu
  rename_i s T hh
  split at hu
  swap
  · cases hu
  rename_i hb
  cases hu
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  have he := (eval_silent hty hwf hb.1 (h _ hp) hh (by rw [hb.2]; simp)).2
  rw [hb.2, __smtx_type_default] at he
  simp only [__smtx_model_eval, he]
  rfl

variable [FunTyping] [FunCodes] {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- The constants of the steps keep the symbols of `silents` as they are. -/
theorem silent_keeps {Γ : List (Id × Ty)} {r : TermSteps} :
    ∀ st ∈ r.fresh, KeepsConst (Silent (silents D S Γ r)) st.const := by
  intro st hst s T hc M v h p hp
  have hok := (List.mem_filter.mp hp).2
  simp only [silentOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at hok
  rw [eval_uconst_setConst M v fun ⟨h1, h2⟩ => hok.2 st hst (by rw [hc, h1, h2])]
  exact h p hp

/-- Reinterpreting a constant that is no function of `S` and no variable of `Γ` keeps the models where
the calls and the variables agree. -/
theorem agrees_setConst {Γ : List (Id × Ty)} {env : Env} {M : SmtModel} {s : native_String}
    {T : SmtType} (hS : ∀ g ∈ S, ¬ (nm g.name = s ∧ (g.toDef D).ty = T))
    (hΓ : ∀ p ∈ Γ, ¬ (nm p.1 = s ∧ trT D p.2 = T)) (v : SmtValue)
    (h : Agrees G O P D S Γ env M) : Agrees G O P D S Γ env (setConst s T M v) := by
  obtain ⟨hcalls, hvars, hpcalls⟩ := h
  refine ⟨fun m => (hcalls m).of_same fun s' hs' ws => ?_, fun x T' hx w hw => ?_,
    fun m s' hs' hpr tenv vs b hvs hp => ?_⟩
  · rw [applyAll_setConst, eval_uconst_setConst M v (hS s' hs')]
  · have hmem : (x, T') ∈ Γ := by
      obtain ⟨l₁, l₂, rfl, _⟩ := List.lookup_eq_some_iff.mp hx
      simp
    rw [eval_uconst_setConst M v (hΓ (x, T') hmem)]
    exact hvars x T' hx w hw
  · rw [applyAll_setConst, eval_uconst_setConst M v (hS s' hs')]
    exact hpcalls m s' hs' hpr tenv vs b hvs hp

/-- A model of the base clauses where the calls and the variables agree gives one that also reads the
symbols of `Q` as `Silent` says, where `silentOk` accepts them. -/
theorem exists_silent {Γ : List (Id × Ty)} {env : Env} {r : TermSteps} {M : SmtModel}
    (hA : Agrees G O P D S Γ env M) (hsat : Satisfies M r.base) {Kp : SmtModel → Prop}
    (hKp : ∀ s T, (∀ s' ∈ S, ¬(nm s'.name = s ∧ (s'.toDef D).ty = T)) → Keeps Kp s T) (hK : Kp M) :
    ∀ {Q : List (native_String × SmtType)}, (∀ p ∈ Q, silentOk D S Γ r p = true) →
      ∃ M', Agrees G O P D S Γ env M' ∧ Satisfies M' r.base ∧ Silent Q M' ∧ Kp M'
  | [], _ => ⟨M, hA, hsat, fun _ h => absurd h List.not_mem_nil, hK⟩
  | p :: Q, hQ => by
    obtain ⟨M', hA', hsat', hq, hK'⟩ := exists_silent hA hsat hKp hK fun q h => hQ q (List.mem_cons_of_mem _ h)
    have hok := hQ p List.mem_cons_self
    simp only [silentOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨hb, hun⟩, hbase⟩, hS⟩, hΓ⟩, -⟩ := hok
    refine ⟨setConst p.1 p.2 M' (__smtx_type_default p.2), agrees_setConst hS hΓ _ hA', ?_, ?_, hKp _ _ hS M' _ hK'⟩
    · simpa using satisfies_setConst hsat' hun hbase (typeof_default_boolFn hb)
        (canonical_default_boolFn _ hb) (new := []) (fun _ h => absurd h List.not_mem_nil)
    · intro q hmem
      by_cases h : q.1 = p.1 ∧ q.2 = p.2
      · rw [h.1, h.2, eval_setConst_self]
      · rw [eval_uconst_setConst M' _ h]
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact absurd ⟨rfl, rfl⟩ h
        · exact hq q hmem

end Sound

end Inox.Rules
