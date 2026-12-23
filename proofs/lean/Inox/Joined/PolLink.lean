/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.PredLink
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# The lowering of propositions by polarity

`PredLow` lowers a proposition of the input to one of the query of the same truth, both ways.
Where the query is simplified, it often only keeps the truth one way: an expression that holds where
the input's does (positive), or that fails where it does (negative). `PolLow.low n γ b e e'` checks
that the proposition `e` of the input, where it holds (`b = true`) or fails (`b = false`), is lowered
to a proposition `e'` of the query that does the same, in the context `γ`. The connectives take the
polarities of their operands (a negation swaps them, the premise of an implication is read both
ways); an assumption only needs its condition to hold; an assumption of `true` in the query holds
where its condition does (positive). Bindings (`Let`) of the input, of the query, or of both change
the context (`extI`, `extQ`, `extB`), and a binding of the input whose body is its variable, or
assumes it, is read as its value. The leaves are left to `L`, by polarity, and the calls of
predicates to `Lc`, whose bodies are lowered at the polarity of the call. `PolLow.sound`: where the
proposition of the input holds or fails with some fuel, the one of the query does so from some fuel
on. The proof goes as for `PredLow`: by the depths of the assumptions of the input, and the fuel of
the calls at each depth.
-/

namespace Inox.Joined

open Inox.Semantics Inox.FMono Inox.Bridge
open Inox.Encoded (FunIn)

set_option linter.unusedSectionVars false

/-- The body of a binding of `x` that is its value: `x`, or `x` under the assumption that `x` holds. -/
def aliasBody (x : Id) : Expr → Bool
  | .Variable y => y == x
  | .PropAssume (.Variable y) (.Variable z) => y == x && z == x
  | _ => false

/-- The literal `true`. -/
def isTrueLit : Expr → Bool
  | .BooleanLiteral true => true
  | _ => false

section Truth
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program}

theorem fevalA_let_inv {n : Int} {env : Env} {x : Id} {v c : Expr} {u : Value}
    (h : fevalA A G O P n env (.Let x v c) = .Ok u) :
    ∃ w, fevalA A G O P n env v = .Ok w ∧ fevalA A G O P n (env_bind env x w) c = .Ok u := by
  rw [fevalA] at h
  split at h
  · next w hw => exact ⟨w, hw, h⟩
  · cases h
  · cases h

/-- A binding that holds or fails binds its variable to a value, and its body holds or fails so
with the same fuel. -/
theorem ftruthA_let_inv (hO : O.Sound) (hAL : Inox.FLocal.ALocal A) {n : Int} {env : Env} {x : Id}
    {v c : Expr} {r : Bool} (h : ftruthA A G O P n env (.Let x v c) = .Ok r) :
    ∃ w, fevalA A G O P n env v = .Ok w ∧ ftruthA A G O P n (env_bind env x w) c = .Ok r := by
  rw [ftruthA_leaf _ _ _ _ _ _ rfl] at h
  cases hv : fevalA A G O P n env (.Let x v c) with
  | Stuck => rw [hv] at h; cases h
  | OutOfFuel => rw [hv] at h; cases h
  | Ok u =>
    rw [hv] at h
    obtain ⟨w, hw, hc⟩ := fevalA_let_inv hv
    refine ⟨w, hw, ?_⟩
    cases hf : propForm c
    · rw [ftruthA_leaf _ _ _ _ _ _ hf, hc]; exact h
    · rw [feval_propForm hf] at hc
      cases hc
      simp only [leafT] at h
      by_cases hn : n ≤ 0
      · simp only [hn, ↓reduceIte] at h; cases h
      simp only [hn, hf, ↓reduceIte] at h
      rw [Inox.FLocal.ftruth_capture hAL] at h
      exact (ftruth_mono_allA hO (Asm.Le.refl _) (by omega : n - 1 ≤ n) c _).ok h

/-- A binding whose body is its variable, or assumes it, holds or fails as its value does, with
the same fuel or less. -/
theorem ftruthA_alias_inv (hO : O.Sound) (hAL : Inox.FLocal.ALocal A) {n : Int} {env : Env}
    {x : Id} {v c : Expr} (hc : aliasBody x c = true) {r : Bool}
    (h : ftruthA A G O P n env (.Let x v c) = .Ok r) :
    ∃ n', n' ≤ n ∧ ftruthA A G O P n' env v = .Ok r := by
  obtain ⟨w, hw, hb⟩ := ftruthA_let_inv hO hAL h
  have hvar : ftruthA A G O P n (env_bind env x w) (.Variable x) = .Ok r := by
    cases c with
    | Variable y =>
      simp only [aliasBody, beq_iff_eq] at hc; subst hc; exact hb
    | PropAssume p z =>
      cases p with
      | Variable y =>
        cases z with
        | Variable z =>
          simp only [aliasBody, Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨rfl, rfl⟩ := hc
          exact (ftruthA_propAssume_inv hO hAL hb).2
        | _ => simp [aliasBody] at hc
      | _ => simp [aliasBody] at hc
    | _ => simp [aliasBody] at hc
  have hl : fevalA A G O P n (env_bind env x w) (.Variable x) = .Ok w := by
    rw [fevalA]; cases env; simp [env_bind, env_vars, lookup_var]
  rw [ftruthA_leaf _ _ _ _ _ _ rfl, hl] at hvar
  cases hf : propForm v
  · exact ⟨n, le_refl n, by rw [ftruthA_leaf _ _ _ _ _ _ hf, hw]; exact hvar⟩
  · rw [feval_propForm hf] at hw
    cases hw
    simp only [leafT] at hvar
    by_cases hn : n ≤ 0
    · simp only [hn, ↓reduceIte] at hvar; cases hvar
    simp only [hn, hf, ↓reduceIte] at hvar
    rw [Inox.FLocal.ftruth_capture hAL] at hvar
    exact ⟨n - 1, by omega, hvar⟩

/-- A binding of the query holds or fails as its body does, where its value is that of the
variable. -/
theorem ftruth_let_intro (hO : O.Sound) {m : Int} (hm : 0 < m) {env : Env} {x : Id} {v c : Expr}
    {w : Value} {r : Bool} (hv : feval G O P m env v = .Ok w)
    (h : ftruth G O P (m - 1) (env_bind env x w) c = .Ok r) :
    ftruth G O P m env (.Let x v c) = .Ok r := by
  have hr := ftruthA_read hO Inox.FLocal.asmC_local h
  rw [ftruthA_leaf _ _ _ _ _ _ rfl]
  have hfe : fevalA (asmC G O P) G O P m env (.Let x v c) =
      fevalA (asmC G O P) G O P m (env_bind env x w) c := by
    rw [fevalA, hv]
  rw [hfe]
  cases hc : fevalA (asmC G O P) G O P (m - 1) (env_bind env x w) c with
  | Stuck => rw [hc] at hr; cases hr
  | OutOfFuel => rw [hc] at hr; cases hr
  | Ok u =>
    rw [hc] at hr
    rw [(feval_mono_all hO (by omega : m - 1 ≤ m) c _).ok hc]
    simpa only [show ¬ m ≤ 0 by omega, ↓reduceIte] using hr

theorem ftruth_true_lit {m : Int} {env : Env} :
    ftruth G O P m env (.BooleanLiteral true) = .Ok true := by
  rw [ftruthA_leaf _ _ _ _ _ _ rfl, fevalA]; rfl

end Truth

/-- The lowering of propositions by polarity, in contexts of type `C` that relate the environments
of the input and of the query (`Inv`): leaves of each polarity (`L`), calls of predicates (`Lc`),
conditions of assumptions of the query that hold (`Gq`), and the contexts under bindings of the
input (`extI`), of the query (`extQ`) and of both (`extB`). -/
structure PolLow (C : Type) where
  Inv : C → Env → Env → Prop
  L : C → Bool → Expr → Expr → Bool
  Lc : C → Bool → Expr → Expr → Bool
  Gq : C → Expr → Bool
  extI : C → Id → Expr → Option C
  extQ : C → Id → Expr → Option C
  extB : C → Id → Expr → Id → Expr → Option C

namespace PolLow
variable {C : Type}

mutual
/-- Whether the proposition `e` of the input, where it holds (`b`) or fails (`!b`), is lowered to
the proposition `e'` of the query, which does so too, in the context `γ`. -/
def low (K : PolLow C) : Nat → C → Bool → Expr → Expr → Bool
  | 0, _, _, _, _ => false
  | n + 1, γ, b, e, e' => K.L γ b e e' || K.Lc γ b e e' ||
    (match e, e' with
      | .PropNot a, .PropNot a' => low K n γ (!b) a a'
      | .PropAnd ps, .PropAnd ps' =>
        lows K n γ true ps ps' && (b || lows K n γ false ps ps')
      | .PropOr ps, .PropOr ps' =>
        lows K n γ false ps ps' && (!b || lows K n γ true ps ps')
      | .PropImplies a c, .PropImplies a' c' =>
        low K n γ true a a' && low K n γ b c c' && (!b || low K n γ false a a')
      | .PropEquals a c, .PropEquals a' c' =>
        low K n γ true a a' && low K n γ false a a' && low K n γ true c c' &&
          low K n γ false c c'
      | .PropIf c a d, .PropIf c' a' d' =>
        low K n γ true c c' && low K n γ false c c' && low K n γ b a a' && low K n γ b d d'
      | .PropAssume p c, .PropAssume p' c' =>
        (low K n γ true p p' || K.Gq γ p') && low K n γ b c c'
      | .Let x v c, .Let x' v' c' => match K.extB γ x v x' v' with
        | some γ' => low K n γ' b c c'
        | none => false
      | _, _ => false) ||
    (match e with
      | .PropAssume _ c => low K n γ b c e'
      | .Let x v c => (aliasBody x c && low K n γ b v e') || (match K.extI γ x v with
          | some γ' => low K n γ' b c e'
          | none => false)
      | _ => false) ||
    (match e' with
      | .PropAssume p' c' => (K.Gq γ p' && low K n γ b e c') ||
          (b && isTrueLit c' && low K n γ true e p')
      | .Let x' v' c' => match K.extQ γ x' v' with
        | some γ' => low K n γ' b e c'
        | none => false
      | _ => false)
/-- `low` of each proposition, at the same polarity. -/
def lows (K : PolLow C) : Nat → C → Bool → List Expr → List Expr → Bool
  | n, γ, b, e :: es, e' :: es' => low K n γ b e e' && lows K n γ b es es'
  | _, _, _, [], [] => true
  | _, _, _, _, _ => false
end

variable (K : PolLow C)

/-- What makes the lowering sound: the leaves of `L` hold or fail as the propositions of the input
do, at their polarity, and the conditions of `Gq` hold, in the environments that the context
relates; the contexts of bindings relate the environments that bind the variables to the values of
the bindings, where the binding of the query has a value from some fuel on; and a call of a
predicate that `Lc` accepts at a polarity calls a function of the input whose body, a proposition
under assumptions, is lowered at that polarity to an expression whose truth, in an environment that
the context relates to those of the body, gives that of the call of the query. -/
structure Ok (Gs G : Graph) (O : Oracle) (P Pq : Program) : Prop where
  leafOk : ∀ γ env env', K.Inv γ env env' → ∀ b e e', K.L γ b e e' = true → ∀ f,
    ftruth Gs O P f env e = .Ok b → EvAt (fun m => ftruth G O Pq m env' e') b
  condOk : ∀ γ env env', K.Inv γ env env' → ∀ p', K.Gq γ p' = true →
    EvAt (fun m => ftruth G O Pq m env' p') true
  extIOk : ∀ γ env env', K.Inv γ env env' → ∀ x v γ', K.extI γ x v = some γ' → ∀ f w,
    feval Gs O P f env v = .Ok w → K.Inv γ' (env_bind env x w) env'
  extQOk : ∀ γ env env', K.Inv γ env env' → ∀ x' v' γ', K.extQ γ x' v' = some γ' →
    ∃ w' N, (∀ m, N ≤ m → feval G O Pq m env' v' = .Ok w') ∧ K.Inv γ' env (env_bind env' x' w')
  extBOk : ∀ γ env env', K.Inv γ env env' → ∀ x v x' v' γ', K.extB γ x v x' v' = some γ' →
    ∀ f w, feval Gs O P f env v = .Ok w →
      ∃ w' N, (∀ m, N ≤ m → feval G O Pq m env' v' = .Ok w') ∧
        K.Inv γ' (env_bind env x w) (env_bind env' x' w')
  callOk : ∀ γ env env', K.Inv γ env env' → ∀ b e e', K.Lc γ b e e' = true →
    ∃ f tps args, e = .FunctionInvocation f tps args ∧ Gs f = none ∧
      ∃ tparams params body, FunIn f tparams params body P ∧ pchain body = true ∧
      ∀ fuel vs, feval_list Gs O P fuel env args = .Ok vs →
        ∃ γb N b'' env'', (∀ tys bs, bind_all params vs = .Ok bs → K.Inv γb (.Env tys bs) env'') ∧
          K.low N γb b body b'' = true ∧
          (EvAt (fun m => ftruth G O Pq m env'' b'') b →
            EvAt (fun m => ftruth G O Pq m env' e') b)

/-- The lowering is sound with the assignment `A`, up to the fuel `k`. -/
def At (Gs G : Graph) (O : Oracle) (P Pq : Program) (A : Asm) (k : Int) : Prop :=
  ∀ n γ env env', K.Inv γ env env' → ∀ b e e' f, K.low n γ b e e' = true → f ≤ k →
    ftruthA A Gs O P f env e = .Ok b → EvAt (fun m => ftruth G O Pq m env' e') b

/-- The conditions of the assumptions of the input that `A` says hold are lowered, positively, to
ones that hold. -/
def AsOk (_Gs G : Graph) (O : Oracle) (_P Pq : Program) (A : Asm) : Prop :=
  ∀ n γ env env', K.Inv γ env env' → ∀ p p', K.low n γ true p p' = true →
    A.as env p = some true → EvAt (fun m => ftruth G O Pq m env' p') true

variable {K} {Gs G : Graph} {O : Oracle} {P Pq : Program}

/-- A proposition under the assumption of `true` in the query holds where its condition does. -/
theorem evAt_assume_true (hO : O.Sound) {env' : Env} {p' : Expr}
    (h : EvAt (fun m => ftruth G O Pq m env' p') true) :
    EvAt (fun m => ftruth G O Pq m env' (.PropAssume p' (.BooleanLiteral true))) true := by
  obtain ⟨N, hN⟩ := h
  refine ⟨1, fun m hm => ?_⟩
  beta_reduce
  have hm' : m = (m - 1) + 1 := by omega
  rw [hm']
  exact ftruth_propAssume_intro hO (by omega) ⟨N, hN N (le_refl _)⟩ ftruth_true_lit

/-- A proposition under the assumption of a proposition of the query that holds. -/
theorem evAt_assume (hO : O.Sound) {env' : Env} {p' c' : Expr} {b : Bool}
    (hp : EvAt (fun m => ftruth G O Pq m env' p') true)
    (h : EvAt (fun m => ftruth G O Pq m env' c') b) :
    EvAt (fun m => ftruth G O Pq m env' (.PropAssume p' c')) b := by
  obtain ⟨Np, hNp⟩ := hp
  obtain ⟨N, hN⟩ := h
  refine ⟨max N 0 + 1, fun m hm => ?_⟩
  have hm' : m = (m - 1) + 1 := by omega
  beta_reduce
  rw [hm']
  exact ftruth_propAssume_intro hO (by omega) ⟨Np, hNp Np (le_refl _)⟩ (hN _ (by omega))

/-- A binding of the query whose value is `w'` from some fuel on. -/
theorem evAt_let (hO : O.Sound) {env' : Env} {x' : Id} {v' c' : Expr} {w' : Value} {b : Bool}
    {Nv : Int} (hv : ∀ m, Nv ≤ m → feval G O Pq m env' v' = .Ok w')
    (h : EvAt (fun m => ftruth G O Pq m (env_bind env' x' w') c') b) :
    EvAt (fun m => ftruth G O Pq m env' (.Let x' v' c')) b := by
  obtain ⟨N, hN⟩ := h
  refine ⟨max (max N 0 + 1) Nv, fun m hm => ?_⟩
  beta_reduce
  exact ftruth_let_intro hO (by omega) (hv m (by omega)) (hN _ (by omega))

/-- The lowering of lists of propositions, given that of propositions. -/
theorem lows_sound {A : Asm} {k : Int} {n : Nat} {γ : C} {env env' : Env}
    (hE : ∀ b e e' f, K.low n γ b e e' = true → f ≤ k → ftruthA A Gs O P f env e = .Ok b →
      EvAt (fun m => ftruth G O Pq m env' e') b) :
    ∀ ps ps', ∀ f, f ≤ k →
      (K.lows n γ true ps ps' = true → ftruth_allA A Gs O P f env ps = .Ok true →
        EvAt (fun m => ftruth_allA (asmC G O Pq) G O Pq m env' ps') true) ∧
      (K.lows n γ true ps ps' = true → K.lows n γ false ps ps' = true →
        ftruth_allA A Gs O P f env ps = .Ok false →
        EvAt (fun m => ftruth_allA (asmC G O Pq) G O Pq m env' ps') false) ∧
      (K.lows n γ false ps ps' = true → K.lows n γ true ps ps' = true →
        ftruth_anyA A Gs O P f env ps = .Ok true →
        EvAt (fun m => ftruth_anyA (asmC G O Pq) G O Pq m env' ps') true) ∧
      (K.lows n γ false ps ps' = true → ftruth_anyA A Gs O P f env ps = .Ok false →
        EvAt (fun m => ftruth_anyA (asmC G O Pq) G O Pq m env' ps') false)
  | [], [], f, _ => by
    refine ⟨fun _ h => ?_, fun _ _ h => ?_, fun _ _ h => ?_, fun _ h => ?_⟩
    · exact ⟨0, fun m _ => by beta_reduce; rw [ftruth_allA]⟩
    · rw [ftruth_allA] at h; cases h
    · rw [ftruth_anyA] at h; cases h
    · exact ⟨0, fun m _ => by beta_reduce; rw [ftruth_anyA]⟩
  | [], _ :: _, f, _ => by refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [lows]
  | _ :: _, [], f, _ => by refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [lows]
  | e :: es, e' :: es', f, hf => by
    have ih := lows_sound hE es es' f hf
    have hcons : ∀ b, K.lows n γ b (e :: es) (e' :: es') = true →
        K.low n γ b e e' = true ∧ K.lows n γ b es es' = true := by
      intro b h; simpa only [lows, Bool.and_eq_true] using h
    refine ⟨fun hT hr => ?_, fun hT hF hr => ?_, fun hF hT hr => ?_, fun hF hr => ?_⟩
    · obtain ⟨c, hc, hcT, hcF⟩ := ftruthA_all_inv hr
      cases c
      · cases hcF rfl
      · obtain ⟨N, hN⟩ := (hE true e e' f (hcons true hT).1 hf hc).both
          (ih.1 (hcons true hT).2 (hcT rfl))
        exact ⟨N, fun m hm => by
          beta_reduce; rw [ftruth_allA, (hN m hm).1]; simpa using (hN m hm).2⟩
    · obtain ⟨c, hc, hcT, _⟩ := ftruthA_all_inv hr
      cases c
      · obtain ⟨N, hN⟩ := hE false e e' f (hcons false hF).1 hf hc
        beta_reduce at hN
        exact ⟨N, fun m hm => by beta_reduce; rw [ftruth_allA, hN m hm]; rfl⟩
      · obtain ⟨N, hN⟩ := (hE true e e' f (hcons true hT).1 hf hc).both
          (ih.2.1 (hcons true hT).2 (hcons false hF).2 (hcT rfl))
        exact ⟨N, fun m hm => by
          beta_reduce; rw [ftruth_allA, (hN m hm).1]; simpa using (hN m hm).2⟩
    · obtain ⟨c, hc, hcF, _⟩ := ftruthA_any_inv hr
      cases c
      · obtain ⟨N, hN⟩ := (hE false e e' f (hcons false hF).1 hf hc).both
          (ih.2.2.1 (hcons false hF).2 (hcons true hT).2 (hcF rfl))
        exact ⟨N, fun m hm => by
          beta_reduce; rw [ftruth_anyA, (hN m hm).1]; simpa using (hN m hm).2⟩
      · obtain ⟨N, hN⟩ := hE true e e' f (hcons true hT).1 hf hc
        beta_reduce at hN
        exact ⟨N, fun m hm => by beta_reduce; rw [ftruth_anyA, hN m hm]; rfl⟩
    · obtain ⟨c, hc, hcF, hcT⟩ := ftruthA_any_inv hr
      cases c
      · obtain ⟨N, hN⟩ := (hE false e e' f (hcons false hF).1 hf hc).both
          (ih.2.2.2 (hcons false hF).2 (hcF rfl))
        exact ⟨N, fun m hm => by
          beta_reduce; rw [ftruth_anyA, (hN m hm).1]; simpa using (hN m hm).2⟩
      · cases hcT rfl

/-- The lowering is sound with the assignment `A` up to the fuel `k`, given that the calls of
predicates are, and that the conditions of the assumptions that `A` says hold are lowered to ones
that hold. -/
theorem lowA_sound (hO : O.Sound) (hK : K.Ok Gs G O P Pq) {A : Asm}
    (hAle : A.Le (asmC Gs O P)) (hAL : Inox.FLocal.ALocal A) (hAs : K.AsOk Gs G O P Pq A)
    {k : Int}
    (hcall : ∀ γ env env', K.Inv γ env env' → ∀ b e e', K.Lc γ b e e' = true → ∀ f, f ≤ k →
      ftruthA A Gs O P f env e = .Ok b → EvAt (fun m => ftruth G O Pq m env' e') b) :
    K.At Gs G O P Pq A k := by
  intro n
  induction n with
  | zero => intro γ env env' _ b e e' f h; simp [low] at h
  | succ n ih =>
    intro γ env env' hI b e e' f hp hf hr
    have ihs := lows_sound (fun b e e' f h hf hr => ih γ env env' hI b e e' f h hf hr)
    have hup : ∀ {e : Expr} {f : Int} {r : Bool}, ftruthA A Gs O P f env e = .Ok r →
        ftruth Gs O P f env e = .Ok r :=
      fun {e f r} h => (ftruth_mono_allA hO hAle (le_refl f) e env).ok h
    unfold low at hp
    simp only [Bool.or_eq_true] at hp
    rcases hp with ((((hl | hlc) | hc) | hd) | ha)
    · exact hK.leafOk γ env env' hI b e e' hl f (hup hr)
    · exact hcall γ env env' hI b e e' hlc f hf hr
    · split at hc
      · -- a negation
        rename_i a a'
        obtain ⟨N, hN⟩ := ih γ env env' hI (!b) a a' f hc hf (ftruthA_not_inv hr)
        exact ⟨N, fun m hm => by
          beta_reduce; rw [ftruthA, show ftruth G O Pq m env' a' = _ from hN m hm]; simp⟩
      · -- a conjunction
        rename_i ps ps'
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
        rw [ftruthA] at hr
        cases b
        · obtain ⟨N, hN⟩ := (ihs ps ps' f hf).2.1 hc.1 (hc.2.resolve_left (by simp)) hr
          exact ⟨N, fun m hm => by beta_reduce; rw [ftruthA]; exact hN m hm⟩
        · obtain ⟨N, hN⟩ := (ihs ps ps' f hf).1 hc.1 hr
          exact ⟨N, fun m hm => by beta_reduce; rw [ftruthA]; exact hN m hm⟩
      · -- a disjunction
        rename_i ps ps'
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
        rw [ftruthA] at hr
        cases b
        · obtain ⟨N, hN⟩ := (ihs ps ps' f hf).2.2.2 hc.1 hr
          exact ⟨N, fun m hm => by beta_reduce; rw [ftruthA]; exact hN m hm⟩
        · obtain ⟨N, hN⟩ := (ihs ps ps' f hf).2.2.1 hc.1 (hc.2.resolve_left (by simp)) hr
          exact ⟨N, fun m hm => by beta_reduce; rw [ftruthA]; exact hN m hm⟩
      · -- an implication
        rename_i a c a' c'
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
        obtain ⟨⟨haT, hcb⟩, haF⟩ := hc
        obtain ⟨t, hta, hT, hF⟩ := ftruthA_implies_inv hr
        cases t
        · -- the premise fails: the implication holds
          have hb : b = true := hF rfl
          subst hb
          obtain ⟨N, hN⟩ := ih γ env env' hI false a a' f (haF.resolve_left (by simp)) hf hta
          exact ⟨N, fun m hm => by
            beta_reduce; rw [ftruthA, show ftruth G O Pq m env' a' = _ from hN m hm]; simp⟩
        · obtain ⟨N, hN⟩ := (ih γ env env' hI true a a' f haT hf hta).both
            (ih γ env env' hI b c c' f hcb hf (hT rfl))
          exact ⟨N, fun m hm => by
            beta_reduce; rw [ftruthA, show ftruth G O Pq m env' a' = _ from (hN m hm).1]
            simpa using (hN m hm).2⟩
      · -- an equivalence
        rename_i a c a' c'
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨⟨haT, haF⟩, hcT⟩, hcF⟩ := hc
        obtain ⟨s, t, hsa, htc, hst⟩ := ftruthA_equals_inv hr
        have ha : EvAt (fun m => ftruth G O Pq m env' a') s := by
          cases s
          · exact ih γ env env' hI false a a' f haF hf hsa
          · exact ih γ env env' hI true a a' f haT hf hsa
        have hc' : EvAt (fun m => ftruth G O Pq m env' c') t := by
          cases t
          · exact ih γ env env' hI false c c' f hcF hf htc
          · exact ih γ env env' hI true c c' f hcT hf htc
        obtain ⟨N, hN⟩ := ha.both hc'
        exact ⟨N, fun m hm => by
          beta_reduce
          rw [ftruthA, show ftruth G O Pq m env' a' = _ from (hN m hm).1,
            show ftruth G O Pq m env' c' = _ from (hN m hm).2, hst]⟩
      · -- a conditional
        rename_i c a d c' a' d'
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨⟨hcT, hcF⟩, ha⟩, hd⟩ := hc
        obtain ⟨t, hct, hbr⟩ := ftruthA_if_inv hr
        have hcq : EvAt (fun m => ftruth G O Pq m env' c') t := by
          cases t
          · exact ih γ env env' hI false c c' f hcF hf hct
          · exact ih γ env env' hI true c c' f hcT hf hct
        cases t
        · obtain ⟨N, hN⟩ := hcq.both (ih γ env env' hI b d d' f hd hf (by simpa using hbr))
          exact ⟨N, fun m hm => by
            beta_reduce; rw [ftruthA, show ftruth G O Pq m env' c' = _ from (hN m hm).1]
            simpa using (hN m hm).2⟩
        · obtain ⟨N, hN⟩ := hcq.both (ih γ env env' hI b a a' f ha hf (by simpa using hbr))
          exact ⟨N, fun m hm => by
            beta_reduce; rw [ftruthA, show ftruth G O Pq m env' c' = _ from (hN m hm).1]
            simpa using (hN m hm).2⟩
      · -- an assumption lowered to an assumption
        rename_i p c p' c'
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
        obtain ⟨has, hb⟩ := ftruthA_propAssume_inv hO hAL hr
        have hpq : EvAt (fun m => ftruth G O Pq m env' p') true :=
          hc.1.elim (fun h => hAs n γ env env' hI p p' h has) (hK.condOk γ env env' hI p')
        exact evAt_assume hO hpq (ih γ env env' hI b c c' f hc.2 hf hb)
      · -- bindings of both
        rename_i x v c x' v' c'
        split at hc
        · next γ' hγ =>
          obtain ⟨w, hw, hcb⟩ := ftruthA_let_inv hO hAL hr
          obtain ⟨w', Nv, hv', hI'⟩ := hK.extBOk γ env env' hI x v x' v' γ' hγ f w
            ((feval_mono_allA hO hAle (le_refl f) v env).ok hw)
          exact evAt_let hO hv' (ih γ' _ _ hI' b c c' f hc hf hcb)
        · cases hc
      · cases hc
    · split at hd
      · -- the body of an assumption of the input
        rename_i p c
        exact ih γ env env' hI b c e' f hd hf (ftruthA_propAssume_inv hO hAL hr).2
      · -- a binding of the input
        rename_i x v c
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hd
        rcases hd with ⟨hal, hv⟩ | hd
        · obtain ⟨f', hf', hr'⟩ := ftruthA_alias_inv hO hAL hal hr
          exact ih γ env env' hI b v e' f' hv (le_trans hf' hf) hr'
        · split at hd
          · next γ' hγ =>
            obtain ⟨w, hw, hcb⟩ := ftruthA_let_inv hO hAL hr
            have hI' := hK.extIOk γ env env' hI x v γ' hγ f w
              ((feval_mono_allA hO hAle (le_refl f) v env).ok hw)
            exact ih γ' _ _ hI' b c e' f hd hf hcb
          · cases hd
      · cases hd
    · split at ha
      · -- an assumption of the query
        rename_i p' c'
        simp only [Bool.or_eq_true, Bool.and_eq_true] at ha
        rcases ha with ⟨hg, hc⟩ | ⟨⟨hb, htl⟩, hp⟩
        · exact evAt_assume hO (hK.condOk γ env env' hI p' hg) (ih γ env env' hI b e c' f hc hf hr)
        · subst hb
          cases c' with
          | BooleanLiteral t =>
            cases t
            · simp [isTrueLit] at htl
            · exact evAt_assume_true hO (ih γ env env' hI true e p' f hp hf hr)
          | _ => simp [isTrueLit] at htl
      · -- a binding of the query
        rename_i x' v' c'
        split at ha
        · next γ' hγ =>
          obtain ⟨w', Nv, hv', hI'⟩ := hK.extQOk γ env env' hI x' v' γ' hγ
          exact evAt_let hO hv' (ih γ' _ _ hI' b e c' f ha hf hr)
        · cases ha
      · cases ha

/-- What `low` accepts of an assumption of the input. -/
theorem low_assume_inv {n : Nat} {γ : C} {b : Bool} {p c e' : Expr}
    (h : K.low (n + 1) γ b (.PropAssume p c) e' = true) :
    K.L γ b (.PropAssume p c) e' = true ∨ K.Lc γ b (.PropAssume p c) e' = true ∨
      (∃ p' c', e' = .PropAssume p' c' ∧ (K.low n γ true p p' = true ∨ K.Gq γ p' = true) ∧
        K.low n γ b c c' = true) ∨
      K.low n γ b c e' = true ∨
      (∃ p' c', e' = .PropAssume p' c' ∧
        ((K.Gq γ p' = true ∧ K.low n γ b (.PropAssume p c) c' = true) ∨
          (b = true ∧ c' = .BooleanLiteral true ∧ K.low n γ true (.PropAssume p c) p' = true))) ∨
      (∃ x' v' c' γ', e' = .Let x' v' c' ∧ K.extQ γ x' v' = some γ' ∧
        K.low n γ' b (.PropAssume p c) c' = true) := by
  unfold low at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((((hl | hlc) | hc) | hd) | ha)
  · exact .inl hl
  · exact .inr (.inl hlc)
  · cases e' with
    | PropAssume p' c' =>
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
      exact .inr (.inr (.inl ⟨p', c', rfl, hc.1, hc.2⟩))
    | _ => simp at hc
  · exact .inr (.inr (.inr (.inl hd)))
  · cases e' with
    | PropAssume p' c' =>
      simp only [Bool.or_eq_true, Bool.and_eq_true] at ha
      refine .inr (.inr (.inr (.inr (.inl ⟨p', c', rfl, ?_⟩))))
      rcases ha with ha | ⟨⟨hb, htl⟩, hp⟩
      · exact .inl ha
      · refine .inr ⟨hb, ?_, hp⟩
        cases c' with
        | BooleanLiteral t => cases t <;> simp_all [isTrueLit]
        | _ => simp [isTrueLit] at htl
    | Let x' v' c' =>
      simp only at ha
      split at ha
      · next γ' hγ => exact .inr (.inr (.inr (.inr (.inr ⟨x', v', c', γ', rfl, hγ, ha⟩))))
      · cases ha
    | _ => simp at ha

/-- The body of a predicate, a proposition under assumptions, whose value holds or fails when read
with the fuel `k`, is lowered at that polarity to an expression of the query that does so from some
fuel on, where the lowering is sound up to the fuel `k`. -/
theorem body_sound (hO : O.Sound) (hK : K.Ok Gs G O P Pq) {A : Asm}
    (hAle : A.Le (asmC Gs O P)) (hAL : Inox.FLocal.ALocal A) (hAs : K.AsOk Gs G O P Pq A)
    {k : Int} (hk : 0 ≤ k) (ih : K.At Gs G O P Pq A k) :
    ∀ (n : Nat) {γ : C} {env env' : Env}, K.Inv γ env env' → ∀ {b : Bool} {e e' : Expr},
      K.low n γ b e e' = true → pchain e = true → ∀ {v : Value},
      fevalA A Gs O P k env e = .Ok v →
      leafT (.Ok v) (fun t penv => if propForm t then ftruthA A Gs O P k penv t else .Stuck) =
        .Ok b →
      EvAt (fun m => ftruth G O Pq m env' e') b := by
  intro n
  induction n with
  | zero => intro γ env env' _ b e e' h; simp [low] at h
  | succ n ihn =>
    intro γ env env' hI b e e' hlow hch v hv hr
    rcases pchain_cases hch with hpf | ⟨p, c, rfl, hcc⟩
    · rw [feval_propForm hpf] at hv
      cases hv
      simp only [leafT, hpf, ↓reduceIte] at hr
      rw [Inox.FLocal.ftruth_capture hAL] at hr
      exact ih (n + 1) γ env env' hI b e e' k hlow (le_refl k) hr
    · obtain ⟨has, hvc⟩ := fevalA_propAssume_inv hv
      rcases low_assume_inv hlow with hl | hl | ⟨p', c', rfl, hpp, hc⟩ | hd |
          ⟨p', c', rfl, ⟨hg, ha⟩ | ⟨rfl, rfl, hp⟩⟩ | ⟨x', v', c', γ', rfl, hγ, hq⟩
      · exact hK.leafOk γ env env' hI _ _ _ hl (k + 1) (ftruthA_of_read hO hAle hk rfl hv hr)
      · obtain ⟨_, _, _, he, _⟩ := hK.callOk γ env env' hI _ _ _ hl
        cases he
      · have hpq : EvAt (fun m => ftruth G O Pq m env' p') true :=
          hpp.elim (fun h => hAs n γ env env' hI p p' h has) (hK.condOk γ env env' hI p')
        exact evAt_assume hO hpq (ihn hI hc hcc hvc hr)
      · exact ihn hI hd hcc hvc hr
      · exact evAt_assume hO (hK.condOk γ env env' hI p' hg) (ihn hI ha hch hv hr)
      · exact evAt_assume_true hO (ihn hI hp hch hv hr)
      · obtain ⟨w', Nv, hv', hI'⟩ := hK.extQOk γ env env' hI x' v' γ' hγ
        exact evAt_let hO hv' (ihn hI' hq hch hv hr)

/-- The calls of predicates that `Lc` accepts are sound with the assignment `A` up to the fuel `k`,
where the lowering is sound up to the fuel `k - 1`. -/
theorem call_at (hO : O.Sound) (hK : K.Ok Gs G O P Pq) {A : Asm}
    (hAle : A.Le (asmC Gs O P)) (hAL : Inox.FLocal.ALocal A) (hAs : K.AsOk Gs G O P Pq A)
    {k : Int} (ih : 0 < k → K.At Gs G O P Pq A (k - 1)) :
    ∀ γ env env', K.Inv γ env env' → ∀ b e e', K.Lc γ b e e' = true → ∀ f, f ≤ k →
      ftruthA A Gs O P f env e = .Ok b → EvAt (fun m => ftruth G O Pq m env' e') b := by
  intro γ env env' hI b e e' hc f hf hr
  obtain ⟨fn, tps, args, rfl, hGf, tparams, params, body, hFI, hch, hargs⟩ :=
    hK.callOk γ env env' hI b e e' hc
  rw [ftruthA_call] at hr
  split at hr
  · next vs hvs =>
    have hvs' : feval_list Gs O P f env args = .Ok vs :=
      (le_list (fun a _ => feval_mono_allA hO hAle (le_refl f) a env)).ok hvs
    obtain ⟨γb, N, b'', env'', hInv, hlow, hwrap⟩ := hargs f vs hvs'
    apply hwrap
    obtain ⟨hpos, bs, v, hbs, hbody, hread⟩ := PredLow.ctruthA_body hGf hFI hr
    have ihk : K.At Gs G O P Pq A (f - 1) := fun n' γ' e1 e2 hI' b' x y f' hl hf' hx =>
      ih (by omega) n' γ' e1 e2 hI' b' x y f' hl (by omega) hx
    exact body_sound hO hK hAle hAL hAs (by omega) ihk N (hInv _ bs hbs) hlow hch hbody hread
  · cases hr
  · cases hr

/-- The lowering is sound with the assignment `A` at each fuel, by induction on the fuel. -/
theorem fuel_at (hO : O.Sound) (hK : K.Ok Gs G O P Pq) {A : Asm}
    (hAle : A.Le (asmC Gs O P)) (hAL : Inox.FLocal.ALocal A) (hAs : K.AsOk Gs G O P Pq A) :
    ∀ k : Nat, K.At Gs G O P Pq A k := by
  have step : ∀ k : Int, (0 < k → K.At Gs G O P Pq A (k - 1)) → K.At Gs G O P Pq A k :=
    fun k ih => lowA_sound hO hK hAle hAL hAs (call_at hO hK hAle hAL hAs ih)
  intro k
  induction k with
  | zero => exact step 0 (fun h => absurd h (by omega))
  | succ k ih =>
    exact step _ (fun _ => by
      have : ((k + 1 : Nat) : Int) - 1 = (k : Int) := by omega
      rw [this]; exact ih)

theorem asOk_zero : K.AsOk Gs G O P Pq (asmD Gs O P .zero) := by
  intro n γ env env' _ p p' _ h
  simp [asmD] at h

theorem asOk_node {g : Env → List Param → Expr → List Value → Depth}
    (ih : ∀ a b c d, ∀ k : Nat, K.At Gs G O P Pq (asmD Gs O P (g a b c d)) k) :
    K.AsOk Gs G O P Pq (asmD Gs O P (.node g)) := by
  intro n γ env env' hI p p' hl h
  obtain ⟨m, hm⟩ := asmD_node_as_inv h
  rw [Inox.FLocal.ftruth_capture (Inox.FLocal.asmD_local _)] at hm
  exact ih _ _ _ _ m.toNat n γ env env' hI true p p' m hl (Int.self_le_toNat m) hm

/-- The lowering is sound at each depth of the assignments of the input, and at each fuel. -/
theorem at_depth (hO : O.Sound) (hK : K.Ok Gs G O P Pq) :
    ∀ d : Depth, ∀ k : Nat, K.At Gs G O P Pq (asmD Gs O P d) k := by
  intro d
  induction d with
  | zero => exact fuel_at hO hK (asmD_le_asmC hO _) (Inox.FLocal.asmD_local _) asOk_zero
  | node g ih =>
    exact fuel_at hO hK (asmD_le_asmC hO _) (Inox.FLocal.asmD_local _) (asOk_node ih)

theorem asOk_asmC (hO : O.Sound) (hK : K.Ok Gs G O P Pq) : K.AsOk Gs G O P Pq (asmC Gs O P) := by
  show K.AsOk Gs G O P Pq (asmD Gs O P (dstar Gs O P))
  unfold dstar
  exact asOk_node (fun _ _ _ _ k => at_depth hO hK _ k)

/-- The lowering by polarity is sound: where a proposition of the input holds (`b`) or fails
(`!b`) with some fuel, the one of the query that it is lowered to at that polarity does so from
some fuel on. -/
theorem sound (hO : O.Sound) (hK : K.Ok Gs G O P Pq) {γ : C} {env env' : Env}
    (hI : K.Inv γ env env') {n : Nat} {b : Bool} {e e' : Expr} (hl : K.low n γ b e e' = true)
    {f : Int} (h : ftruth Gs O P f env e = .Ok b) :
    EvAt (fun m => ftruth G O Pq m env' e') b :=
  at_depth hO hK (dstar Gs O P) f.toNat n γ env env' hI b e e' f hl (Int.self_le_toNat f) h

/-- The two-way lowering: where a proposition of the input holds or fails, the one of the query
that it is lowered to at both polarities does so too. -/
theorem sound2 (hO : O.Sound) (hK : K.Ok Gs G O P Pq) {γ : C} {env env' : Env}
    (hI : K.Inv γ env env') {n : Nat} {e e' : Expr} (hT : K.low n γ true e e' = true)
    (hF : K.low n γ false e e' = true) {f : Int} {r : Bool} (h : ftruth Gs O P f env e = .Ok r) :
    EvAt (fun m => ftruth G O Pq m env' e') r := by
  cases r
  · exact sound hO hK hI hF h
  · exact sound hO hK hI hT h

/-- A call of a predicate of the input, at any values, holds or fails as the expression of the
query that its body is lowered to at that polarity does, in an environment that the context relates
to those of the body. -/
theorem ctruth_sound (hO : O.Sound) (hK : K.Ok Gs G O P Pq) {f : Id} {tparams params : List Id}
    {body : Expr} (hGf : Gs f = none) (hFI : FunIn f tparams params body P)
    (hch : pchain body = true) {vs : List Value} {γb : C} {N : Nat} {b : Bool} {b'' : Expr}
    {env'' : Env} (hInv : ∀ tys bs, bind_all params vs = .Ok bs → K.Inv γb (.Env tys bs) env'')
    (hlow : K.low N γb b body b'' = true) {n : Int} {tps : List Ty} {tenv : List TypeBinding}
    (h : ctruthA (asmC Gs O P) Gs O P n f tps tenv vs = .Ok b) :
    EvAt (fun m => ftruth G O Pq m env'' b'') b := by
  obtain ⟨hpos, bs, v, hbs, hbody, hread⟩ := PredLow.ctruthA_body hGf hFI h
  have ihk : K.At Gs G O P Pq (asmC Gs O P) (n - 1) := fun n' γ' e1 e2 hI' b' x y f' hl hf' hx =>
    at_depth hO hK (dstar Gs O P) (n - 1).toNat n' γ' e1 e2 hI' b' x y f' hl (by omega) hx
  exact body_sound hO hK (Asm.Le.refl _) Inox.FLocal.asmC_local (asOk_asmC hO hK) (by omega) ihk
    N (hInv _ bs hbs) hlow hch hbody hread

end PolLow

end Inox.Joined
