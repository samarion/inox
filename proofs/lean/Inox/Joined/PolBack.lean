/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LemmaLink
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# The converse of the lowering by polarity

`PolLow.sound` says that where a proposition of the input holds (or fails), the proposition of the
query that it is lowered to does too. `PolLow.back` is the converse: where the proposition of the
query holds (or fails), with any fuel, the one of the input halts and holds (or fails), with some
fuel. The input may have partial functions, so the converse needs what makes the input halt:
the leaves (`OkBack.leafBack`), the calls of predicates (`callBack`) and of unfolded functions
(`unfBack`) have converses, the assumptions of the input that the lowering drops hold
(`dropBack`), the values of the bindings of the input halt (`extIBack`, `extBBack`), the
conditions of conditionals, which are leaves, evaluate to Booleans (`condBool`), and no condition
of an assumption of the query is taken to hold in place of the input's (`noGq`).

The proof goes by the depth of the assumptions of the query (`asmD`), by the fuel with which the
query reads propositions at each depth, by the fuel with which it evaluates the other expressions
(`TrQ`: a call reads the value of the body of its function with its own fuel and evaluates the body
with less), and by the fuel of the lowering, which decreases along the unfolded calls. `PolLow.lemma_call_back`: where the lemma of the query returns, the call of the
lemma of the input holds.
-/

namespace Inox.Joined

open Inox.Semantics Inox.FMono Inox.Bridge
open Inox.Encoded (FunIn)

set_option linter.unusedSectionVars false

section Helpers
variable {G : Graph} {O : Oracle} {P : Program}

/-- The truth of a Boolean literal, with any assignment and fuel. -/
theorem ftruthA_lit {A : Asm} {m : Int} {env : Env} {l : Bool} :
    ftruthA A G O P m env (.BooleanLiteral l) = .Ok l := by
  rw [ftruthA_leaf _ _ _ _ _ _ rfl, fevalA]; rfl

/-- What holds or fails with some fuel does so from that fuel on. -/
theorem evAt_of (hO : O.Sound) {n : Int} {env : Env} {e : Expr} {b : Bool}
    (h : ftruth G O P n env e = .Ok b) : EvAt (fun m => ftruth G O P m env e) b :=
  ⟨n, fun _ hm => (ftruth_mono_allA hO (Asm.Le.refl _) hm e env).ok h⟩

theorem evAt_lit {env : Env} {l : Bool} : EvAt (fun m => ftruth G O P m env (.BooleanLiteral l)) l :=
  ⟨0, fun _ _ => ftruthA_lit⟩

theorem evAt_unique {g : Int → Result Bool} {b c : Bool} (h : EvAt g b) (h' : EvAt g c) : b = c := by
  obtain ⟨N, hN⟩ := h.both h'
  have := (hN N (le_refl _))
  rw [this.1] at this
  cases this.2
  rfl

theorem evAt_not {env : Env} {a : Expr} {b : Bool}
    (h : EvAt (fun m => ftruth G O P m env a) b) :
    EvAt (fun m => ftruth G O P m env (.PropNot a)) (!b) := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun m hm => by beta_reduce; rw [ftruthA, show ftruth G O P m env a = _ from hN m hm]⟩

theorem evAt_implies {env : Env} {a c : Expr} {t b : Bool}
    (ha : EvAt (fun m => ftruth G O P m env a) t)
    (hc : t = true → EvAt (fun m => ftruth G O P m env c) b) (hf : t = false → b = true) :
    EvAt (fun m => ftruth G O P m env (.PropImplies a c)) b := by
  cases t
  · obtain ⟨N, hN⟩ := ha
    rw [hf rfl]
    exact ⟨N, fun m hm => by
      beta_reduce; rw [ftruthA, show ftruth G O P m env a = _ from hN m hm]; rfl⟩
  · obtain ⟨N, hN⟩ := ha.both (hc rfl)
    exact ⟨N, fun m hm => by
      beta_reduce; rw [ftruthA, show ftruth G O P m env a = _ from (hN m hm).1]
      simpa using (hN m hm).2⟩

theorem evAt_equals {env : Env} {a c : Expr} {s t : Bool}
    (ha : EvAt (fun m => ftruth G O P m env a) s) (hc : EvAt (fun m => ftruth G O P m env c) t) :
    EvAt (fun m => ftruth G O P m env (.PropEquals a c)) (s == t) := by
  obtain ⟨N, hN⟩ := ha.both hc
  exact ⟨N, fun m hm => by
    beta_reduce
    rw [ftruthA, show ftruth G O P m env a = _ from (hN m hm).1,
      show ftruth G O P m env c = _ from (hN m hm).2]⟩

theorem evAt_if {env : Env} {c a d : Expr} {t b : Bool}
    (hc : EvAt (fun m => ftruth G O P m env c) t)
    (hb : EvAt (fun m => ftruth G O P m env (if t then a else d)) b) :
    EvAt (fun m => ftruth G O P m env (.PropIf c a d)) b := by
  obtain ⟨N, hN⟩ := hc.both hb
  exact ⟨N, fun m hm => by
    beta_reduce; rw [ftruthA, show ftruth G O P m env c = _ from (hN m hm).1]
    cases t <;> simpa using (hN m hm).2⟩

/-- An expression that holds or fails with some fuel has a value, which holds or fails so when read
with the same fuel, from some fuel on. -/
theorem vAt_of_evAt (hO : O.Sound) {env : Env} {e : Expr} {b : Bool}
    (h : EvAt (fun m => ftruth G O P m env e) b) :
    ∃ N v, ∀ j, N ≤ j → feval G O P j env e = .Ok v ∧
      leafT (.Ok v) (fun t penv => if propForm t then ftruth G O P j penv t else .Stuck) = .Ok b := by
  obtain ⟨N, hN⟩ := h
  cases hf : propForm e
  · have h1 := hN (max N 1) (le_max_left _ _)
    beta_reduce at h1
    rw [ftruthA_leaf _ _ _ _ _ _ hf] at h1
    cases hv : fevalA (asmC G O P) G O P (max N 1) env e with
    | Stuck => rw [hv] at h1; cases h1
    | OutOfFuel => rw [hv] at h1; cases h1
    | Ok v =>
      refine ⟨max N 1, v, fun j hj => ⟨(feval_mono_all hO hj e env).ok hv, ?_⟩⟩
      have h2 := hN (j + 1) (by omega)
      beta_reduce at h2
      rw [ftruthA_leaf _ _ _ _ _ _ hf,
        (feval_mono_all hO (by omega : max N 1 ≤ j + 1) e env).ok hv] at h2
      simpa only [show ¬ (j + 1 ≤ 0) by omega, ↓reduceIte, Int.add_sub_cancel] using h2
  · refine ⟨N, .PropV e (capture env e), fun j hj => ⟨feval_propForm hf, ?_⟩⟩
    simp only [leafT, hf, ↓reduceIte]
    rw [Inox.FLocal.ftruth_capture Inox.FLocal.asmC_local]
    exact hN j hj

/-- The values of an expression from some fuel on are one value. -/
theorem feval_det (hO : O.Sound) {A : Asm} (hA : A.Le (asmC G O P)) {m : Int} {env : Env}
    {e : Expr} {u w : Value} (hu : fevalA A G O P m env e = .Ok u) {N : Int}
    (hw : ∀ m', N ≤ m' → feval G O P m' env e = .Ok w) : u = w := by
  have h1 := (feval_mono_allA hO hA (le_max_left m N) e env).ok hu
  rw [hw _ (le_max_right _ _)] at h1
  cases h1; rfl

/-- A value read with the fuel `j`. -/
noncomputable abbrev rdT (G : Graph) (O : Oracle) (P : Program) (j : Int) : Expr → Env → Result Bool :=
  fun t penv => if propForm t then ftruth G O P j penv t else .Stuck

/-- An expression that isn't a proposition whose value holds or fails when read from some fuel on
holds or fails so. -/
theorem evAt_of_vAt {env : Env} {e : Expr} (hf : propForm e = false) {N : Int} {v : Value}
    {b : Bool} (h : ∀ j, N ≤ j → feval G O P j env e = .Ok v ∧ leafT (.Ok v) (rdT G O P j) = .Ok b) :
    EvAt (fun m => ftruth G O P m env e) b := by
  refine ⟨max N 0 + 1, fun m hm => ?_⟩
  beta_reduce
  rw [ftruthA_leaf _ _ _ _ _ _ hf, (h m (by omega)).1]
  simpa only [show ¬ m ≤ 0 by omega, ↓reduceIte] using (h (m - 1) (by omega)).2

/-- An assumption of a proposition that holds has the value of its body. -/
theorem vAt_assume (hO : O.Sound) {env : Env} {p c : Expr}
    (hp : EvAt (fun m => ftruth G O P m env p) true) {N : Int} {v : Value} {b : Bool}
    (h : ∀ j, N ≤ j → feval G O P j env c = .Ok v ∧ leafT (.Ok v) (rdT G O P j) = .Ok b) :
    ∀ j, N ≤ j → feval G O P j env (.PropAssume p c) = .Ok v ∧
      leafT (.Ok v) (rdT G O P j) = .Ok b := by
  obtain ⟨Np, hNp⟩ := hp
  have has := (asmC_as_iff hO).2 ⟨Np, hNp Np (le_refl _)⟩
  intro j hj
  rw [fevalA, has]
  exact h j hj

/-- A conditional whose condition evaluates to a Boolean has the value of the branch that it
chooses. -/
theorem vAt_if (hO : O.Sound) {env : Env} {c a d : Expr} {t : Bool} {n0 : Int}
    (hc : feval G O P n0 env c = .Ok (.BoolV t)) {N : Int} {v : Value} {b : Bool}
    (h : ∀ j, N ≤ j → feval G O P j env (if t then a else d) = .Ok v ∧
      leafT (.Ok v) (rdT G O P j) = .Ok b) :
    ∀ j, max N n0 ≤ j → feval G O P j env (.IfExpr c a d) = .Ok v ∧
      leafT (.Ok v) (rdT G O P j) = .Ok b := by
  intro j hj
  have hcj := (feval_mono_all hO (le_trans (le_max_right _ _) hj) c env).ok hc
  have hb := h j (le_trans (le_max_left _ _) hj)
  rw [fevalA]
  simp only [feval_boolA, hcj]
  cases t <;> simpa using hb

/-- A call of a function not answered by the graph, whose arguments evaluate to values bound to
its parameters, has the value of its body. -/
theorem vAt_call (hO : O.Sound) {env : Env} {f : Id} {tps : List Ty} {args : List Expr}
    {tparams params : List Id} {body : Expr} (hGf : G f = none)
    (hFI : FunIn f tparams params body P) {n0 : Int} {vs : List Value}
    (hvs : feval_list G O P n0 env args = .Ok vs) {bs : List Binding}
    (hbs : bind_all params vs = .Ok bs) {N : Int} {v : Value} {b : Bool}
    (h : ∀ j, N ≤ j → feval G O P j (.Env (bind_types tparams tps (env_types env)) bs) body =
      .Ok v ∧ leafT (.Ok v) (rdT G O P j) = .Ok b) :
    ∀ j, max n0 (max N 0 + 1) ≤ j → feval G O P j env (.FunctionInvocation f tps args) = .Ok v ∧
      leafT (.Ok v) (rdT G O P j) = .Ok b := by
  intro j hj
  have hvj : feval_list G O P j env args = .Ok vs :=
    (le_list (fun a _ => feval_mono_allA hO (Asm.Le.refl _) (le_trans (le_max_left _ _) hj) a
      env)).ok hvs
  refine ⟨?_, (h j (by omega)).2⟩
  rw [fevalA, hvj]
  simp only
  rw [fcallA_fun' hGf hFI (by omega) tps (env_types env) hbs]
  exact (h (j - 1) (by omega)).1

/-- A binding whose body is its variable, or assumes it where it holds, has the value of the
binding, which holds or fails as the binding does. -/
theorem evAt_alias (hO : O.Sound) {env : Env} {x : Id} {v c : Expr} {b : Bool}
    (hc : c = .Variable x ∨ (c = .PropAssume (.Variable x) (.Variable x) ∧ b = true))
    (h : EvAt (fun m => ftruth G O P m env v) b) :
    EvAt (fun m => ftruth G O P m env (.Let x v c)) b := by
  obtain ⟨N0, w, hN0⟩ := vAt_of_evAt hO h
  obtain ⟨N, hNn, hN⟩ : ∃ N : Int, 0 ≤ N ∧ ∀ j, N ≤ j → feval G O P j env v = .Ok w ∧
      leafT (.Ok w) (rdT G O P j) = .Ok b :=
    ⟨max N0 0, le_max_right _ _, fun j hj => hN0 j (le_trans (le_max_left _ _) hj)⟩
  have hx : ∀ j, feval G O P j (env_bind env x w) (.Variable x) = .Ok w := by
    intro j; rw [fevalA]; cases env; simp [env_bind, env_vars, lookup_var]
  have hval : ∀ j, N ≤ j → feval G O P j (env_bind env x w) c = .Ok w := by
    intro j hj
    rcases hc with rfl | ⟨rfl, rfl⟩
    · exact hx j
    · have hxt : ftruth G O P (N + 1) (env_bind env x w) (.Variable x) = .Ok true := by
        rw [ftruthA_leaf _ _ _ _ _ _ rfl, hx]
        simpa only [show ¬ (N + 1 ≤ 0) by omega, ↓reduceIte, Int.add_sub_cancel]
          using (hN N (le_refl _)).2
      rw [fevalA, (asmC_as_iff hO).2 ⟨_, hxt⟩]
      exact hx j
  refine evAt_of_vAt rfl (N := N) (v := w) fun j hj => ⟨?_, (hN j hj).2⟩
  rw [fevalA, (hN j hj).1]
  exact hval j hj

end Helpers

section QIf
variable {G : Graph} {O : Oracle} {P : Program}

/-- The operand of a Boolean negation that holds or fails fails or holds. -/
theorem ftruthA_boolNot_inv {A : Asm} {m : Int} {env : Env} {a : Expr} {b : Bool}
    (h : ftruthA A G O P m env (.Not a) = .Ok b) : ftruthA A G O P m env a = .Ok (!b) := by
  have hv := Inox.FMono.ftruth_bool h fun v hv => by
    rw [fevalA] at hv
    split at hv <;> first | (cases hv; exact ⟨_, rfl⟩) | cases hv
  rw [fevalA] at hv
  split at hv
  · next c hc =>
    cases hv; rw [Bool.not_not]
    unfold feval_boolA at hc
    split at hc
    · next v hv' => cases v <;> cases hc; exact Inox.FMono.ftruth_of_bool hv'
    · cases hc
    · cases hc
  · cases hv
  · cases hv

/-- A form of the query read as a conditional that holds or fails, with an assignment and some
fuel: its condition holds or fails, and the branch that it chooses holds or fails as it does. -/
theorem qIf_inv {A : Asm} {e' c' a' d' : Expr} (h : qIf e' = some (c', a', d')) {m : Int}
    {env : Env} {b : Bool} (hq : ftruthA A G O P m env e' = .Ok b) :
    ∃ t, ftruthA A G O P m env c' = .Ok t ∧
      ftruthA A G O P m env (if t then a' else d') = .Ok b := by
  unfold qIf at h
  split at h <;> (try split at h) <;> cases h
  · exact ftruthA_if_inv hq
  · obtain ⟨t, ht, hT, hF⟩ := ftruthA_implies_inv hq
    refine ⟨t, ht, ?_⟩
    cases t
    · rw [hF rfl]; exact ftruthA_lit
    · simpa using hT rfl
  · rw [ftruthA] at hq
    obtain ⟨s, hs, hF, hT⟩ := ftruthA_any_inv hq
    have hc := ftruthA_not_inv hs
    cases s
    · refine ⟨true, hc, ?_⟩
      obtain ⟨u, hu, hF', hT'⟩ := ftruthA_any_inv (hF rfl)
      cases u
      · have := hF' rfl; rw [ftruth_anyA] at this; cases this; simpa using hu
      · rw [hT' rfl]; simpa using hu
    · refine ⟨false, hc, ?_⟩
      rw [hT rfl]; exact ftruthA_lit
  · -- PropOr [Not c', a'], where c' is of Boolean shape
    rw [ftruthA] at hq
    obtain ⟨s, hs, hF, hT⟩ := ftruthA_any_inv hq
    have hc := ftruthA_boolNot_inv hs
    cases s
    · refine ⟨true, hc, ?_⟩
      obtain ⟨u, hu, hF', hT'⟩ := ftruthA_any_inv (hF rfl)
      cases u
      · have := hF' rfl; rw [ftruth_anyA] at this; cases this; simpa using hu
      · rw [hT' rfl]; simpa using hu
    · refine ⟨false, hc, ?_⟩
      rw [hT rfl]; exact ftruthA_lit
  · -- PropOr [Not c', a'], otherwise
    rw [ftruthA] at hq
    obtain ⟨s, hs, hF, hT⟩ := ftruthA_any_inv hq
    refine ⟨s, hs, ?_⟩
    cases s
    · obtain ⟨u, hu, hF', hT'⟩ := ftruthA_any_inv (hF rfl)
      cases u
      · have := hF' rfl; rw [ftruth_anyA] at this; cases this; simpa using hu
      · rw [hT' rfl]; simpa using hu
    · rw [hT rfl]; exact ftruthA_lit
  · rw [ftruthA] at hq
    obtain ⟨s, hs, hT, hF⟩ := ftruthA_all_inv hq
    refine ⟨s, hs, ?_⟩
    cases s
    · rw [hF rfl]; exact ftruthA_lit
    · obtain ⟨u, hu, hT', hF'⟩ := ftruthA_all_inv (hT rfl)
      cases u
      · rw [hF' rfl]; simpa using hu
      · have := hT' rfl; rw [ftruth_allA] at this; cases this; simpa using hu
  · rw [ftruthA] at hq
    obtain ⟨s, hs, hF, hT⟩ := ftruthA_any_inv hq
    refine ⟨s, hs, ?_⟩
    cases s
    · obtain ⟨u, hu, hF', hT'⟩ := ftruthA_any_inv (hF rfl)
      cases u
      · have := hF' rfl; rw [ftruth_anyA] at this; cases this; simpa using hu
      · rw [hT' rfl]; simpa using hu
    · rw [hT rfl]; exact ftruthA_lit

end QIf

section TrQ
variable {G : Graph} {O : Oracle} {P : Program}

/-- A value of the query read with the fuel `r`. -/
noncomputable abbrev rdA (A : Asm) (G : Graph) (O : Oracle) (P : Program) (r : Int) :
    Expr → Env → Result Bool :=
  fun t penv => if r ≤ 0 then .OutOfFuel else if propForm t then ftruthA A G O P (r - 1) penv t
    else .Stuck

/-- An expression of the query holds or fails (`b`) with the fuel `r`: a proposition does so with
that fuel; another expression has a value with the fuel `j` that holds or fails so when read with
the fuel `r`. A call reads the value of the body of its function with its own fuel, while it
evaluates the body with less fuel: the two fuels let the converse go down along calls. -/
def TrQ (A : Asm) (G : Graph) (O : Oracle) (P : Program) (r j : Int) (env : Env) (e : Expr)
    (b : Bool) : Prop :=
  (propForm e = true ∧ ftruthA A G O P r env e = .Ok b) ∨
  (propForm e = false ∧ ∃ v, fevalA A G O P j env e = .Ok v ∧ leafT (.Ok v) (rdA A G O P r) = .Ok b)

theorem trQ_of_ftruth {A : Asm} {r : Int} {env : Env} {e : Expr} {b : Bool}
    (h : ftruthA A G O P r env e = .Ok b) : TrQ A G O P r r env e b := by
  cases hp : propForm e
  · rw [ftruthA_leaf _ _ _ _ _ _ hp] at h
    cases hv : fevalA A G O P r env e with
    | Ok v => rw [hv] at h; exact .inr ⟨hp, v, hv, h⟩
    | Stuck => rw [hv] at h; cases h
    | OutOfFuel => rw [hv] at h; cases h
  · exact .inl ⟨hp, h⟩

theorem trQ_prop {A : Asm} {r j : Int} {env : Env} {e : Expr} {b : Bool}
    (h : TrQ A G O P r j env e b) (hp : propForm e = true) : ftruthA A G O P r env e = .Ok b := by
  rcases h with ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · rw [hp] at h; cases h

theorem trQ_np {A : Asm} {r j : Int} {env : Env} {e : Expr} {b : Bool}
    (h : TrQ A G O P r j env e b) (hp : propForm e = false) :
    ∃ v, fevalA A G O P j env e = .Ok v ∧ leafT (.Ok v) (rdA A G O P r) = .Ok b := by
  rcases h with ⟨h, -⟩ | ⟨-, h⟩
  · rw [hp] at h; cases h
  · exact h

theorem leafT_ok_inv {v : Value} {k : Expr → Env → Result Bool} {b : Bool}
    (h : leafT (.Ok v) k = .Ok b) : v = .BoolV b ∨ ∃ t penv, v = .PropV t penv ∧ k t penv = .Ok b := by
  cases v <;> simp_all [leafT]

theorem leafT_rdA_mono (hO : O.Sound) {A A2 : Asm} (hA : A.Le A2) {r r' : Int} (hr : r ≤ r')
    {v : Value} {b : Bool} (h : leafT (.Ok v) (rdA A G O P r) = .Ok b) :
    leafT (.Ok v) (rdA A2 G O P r') = .Ok b := by
  rcases leafT_ok_inv h with rfl | ⟨t, penv, rfl, ht⟩
  · rfl
  · show rdA A2 G O P r' t penv = .Ok b
    simp only [rdA] at ht ⊢
    by_cases hr0 : r ≤ 0
    · simp [hr0] at ht
    · by_cases hpt : propForm t = true
      · simp only [hr0, hpt, ↓reduceIte] at ht
        simp only [show ¬ r' ≤ 0 by omega, hpt, ↓reduceIte]
        exact (ftruth_mono_allA hO hA (by omega) t penv).ok ht
      · simp [hr0, hpt] at ht

/-- An expression of the query that holds or fails holds or fails so with some fuel. -/
theorem trQ_ftruth (hO : O.Sound) {A A2 : Asm} (hA : A.Le A2) {r j : Int} {env : Env} {e : Expr}
    {b : Bool} (h : TrQ A G O P r j env e b) : ∃ m, ftruthA A2 G O P m env e = .Ok b := by
  rcases h with ⟨-, h⟩ | ⟨hp, v, hv, hr⟩
  · exact ⟨r, (ftruth_mono_allA hO hA (le_refl r) e env).ok h⟩
  · refine ⟨max r j, ?_⟩
    rw [ftruthA_leaf _ _ _ _ _ _ hp, (feval_mono_allA hO hA (le_max_right r j) e env).ok hv]
    exact leafT_rdA_mono hO hA (le_max_left r j) hr

/-- An expression of the query whose value holds or fails when read with the fuel `r`: a
proposition holds or fails so with less fuel, another expression is read so. -/
theorem val_sub {A : Asm} (hAL : Inox.FLocal.ALocal A) {r j : Int} {env : Env} {e : Expr}
    {v : Value} {b : Bool} (hv : fevalA A G O P j env e = .Ok v)
    (hr : leafT (.Ok v) (rdA A G O P r) = .Ok b) :
    (propForm e = true ∧ 0 < r ∧ ftruthA A G O P (r - 1) env e = .Ok b) ∨
      (propForm e = false ∧ TrQ A G O P r j env e b) := by
  cases hp : propForm e
  · exact .inr ⟨rfl, .inr ⟨hp, v, hv, hr⟩⟩
  · rw [feval_propForm hp] at hv
    cases hv
    refine .inl ⟨rfl, ?_⟩
    simp only [leafT, rdA, hp, ↓reduceIte] at hr
    split at hr
    · cases hr
    · exact ⟨by omega, by rwa [Inox.FLocal.ftruth_capture hAL] at hr⟩

end TrQ

theorem qIf_propForm {e' : Expr} {q : Expr × Expr × Expr} (h : qIf e' = some q) :
    propForm e' = true := by
  unfold qIf at h
  split at h <;> first | rfl | cases h

/-- The body of a binding that is its value (`aliasBody`) is its variable, or assumes it. -/
theorem aliasBody_cases {x : Id} {c : Expr} (h : aliasBody x c = true) :
    c = .Variable x ∨ c = .PropAssume (.Variable x) (.Variable x) := by
  cases c with
  | Variable y => simp only [aliasBody, beq_iff_eq] at h; subst h; exact .inl rfl
  | PropAssume p z =>
    cases p with
    | Variable y =>
      cases z with
      | Variable z =>
        simp only [aliasBody, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .inr rfl
      | _ => simp [aliasBody] at h
    | _ => simp [aliasBody] at h
  | _ => simp [aliasBody] at h

namespace PolLow
variable {C : Type}
variable (K : PolLow C)

/-- What makes the converse of the lowering sound, in the environments that the contexts relate:
the leaves of the query that hold or fail have leaves of the input that do (`leafBack`); no
condition of an assumption of the query is taken to hold in place of one of the input (`noGq`);
the assumptions of the input that the lowering may drop hold (`dropBack`); the values of the
bindings of the input halt (`extIBack`, and `extBBack` where those of the query do); a call of
`Lc` is lowered to an expression that isn't a proposition and, where that has a value with the
fuel `j` (with any assignment below that of the query), calls a function of the input at arguments
that halt, whose body is lowered (`blow`) to an expression that has the value with less fuel, in
an environment that the context relates to that of the body (`callBack`); the
arguments of the calls that `U` unfolds halt, at as many values as parameters (`unfBack`); and a
leaf of the input that isn't a proposition and holds or fails evaluates to that Boolean, as the
condition of a conditional must (`condBool`). -/
structure OkBack (Gs G : Graph) (O : Oracle) (P Pq : Program) : Prop where
  leafBack : ∀ γ env env', K.Inv γ env env' → ∀ b e e', K.L γ b e e' = true → ∀ m,
    ftruth G O Pq m env' e' = .Ok b → ∃ n, ftruth Gs O P n env e = .Ok b
  noGq : ∀ γ env env', K.Inv γ env env' → ∀ p', K.Gq γ p' = false
  dropBack : ∀ γ env env', K.Inv γ env env' → ∀ p, K.Di γ p = true →
    ∃ n, ftruth Gs O P n env p = .Ok true
  extIBack : ∀ γ env env', K.Inv γ env env' → ∀ x v γ', K.extI γ x v = some γ' →
    ∃ n w, feval Gs O P n env v = .Ok w
  extBBack : ∀ γ env env', K.Inv γ env env' → ∀ x v x' v' γ', K.extB γ x v x' v' = some γ' →
    ∀ m w', feval G O Pq m env' v' = .Ok w' → ∃ n w, feval Gs O P n env v = .Ok w
  callBack : ∀ γ env env', K.Inv γ env env' → ∀ b e e', K.Lc γ b e e' = true →
    propForm e' = false ∧ ∀ A' : Asm, A'.Le (asmC G O Pq) → ∀ j v,
    fevalA A' G O Pq j env' e' = .Ok v →
    ∃ f tps args, e = .FunctionInvocation f tps args ∧ Gs f = none ∧
      ∃ tparams params body, FunIn f tparams params body P ∧
      ∃ n vs bs, feval_list Gs O P n env args = .Ok vs ∧ bind_all params vs = .Ok bs ∧
      ∃ γb N b'' env'' j', 0 ≤ j' ∧ j' < j ∧
        K.Inv γb (.Env (bind_types tparams tps (env_types env)) bs) env'' ∧
        K.blow N γb b body b'' = true ∧ fevalA A' G O Pq j' env'' b'' = .Ok v
  unfBack : ∀ γ env env', K.Inv γ env env' → ∀ e γb body, K.U γ e = some (γb, body) →
    ∀ f tps args, e = .FunctionInvocation f tps args → ∀ tparams params,
      FunIn f tparams params body P →
      ∃ n vs bs, feval_list Gs O P n env args = .Ok vs ∧ bind_all params vs = .Ok bs
  condBool : ∀ γ env env', K.Inv γ env env' → ∀ c c' n t, propForm c = false →
    K.L γ true c c' = true → ftruth Gs O P n env c = .Ok t → ∃ n', feval Gs O P n' env c = .Ok (.BoolV t)

/-- The converse of the lowering with the fuel `n`, where the query holds or fails (`TrQ`) with the
assignment `A'`, a read fuel `r` of `k` or less, and, for an expression that isn't a proposition,
an evaluation fuel of `i` or less (a proposition needs `k ≤ i`, as its operands are evaluated with
the read fuel). -/
def BkAt (Gs G : Graph) (O : Oracle) (P Pq : Program) (A' : Asm) (k i : Int) (n : Nat) : Prop :=
  ∀ γ env env', K.Inv γ env env' → ∀ b e e' r j, r ≤ k → (propForm e' = true → k ≤ i) →
    (propForm e' = false → j ≤ i) → TrQ A' G O Pq r j env' e' b →
    (K.low n γ b e e' = true → EvAt (fun j => ftruth Gs O P j env e) b) ∧
    (K.blow n γ b e e' = true → ∃ N v, ∀ j, N ≤ j → feval Gs O P j env e = .Ok v ∧
      leafT (.Ok v) (rdT Gs O P j) = .Ok b)

/-- The converse of the lowering up to the read fuel `k`, at each evaluation fuel and each fuel
of the lowering. -/
def BackAt (Gs G : Graph) (O : Oracle) (P Pq : Program) (A' : Asm) (k : Int) : Prop :=
  ∀ (i : Nat) n, K.BkAt Gs G O P Pq A' k i n

/-- The conditions of the assumptions of the query that `A'` says hold are lowered from
propositions of the input that hold. -/
def AsBack (Gs : Graph) (O : Oracle) (P : Program) (A' : Asm) : Prop :=
  ∀ n γ env env', K.Inv γ env env' → ∀ e p', K.low n γ true e p' = true →
    A'.as env' p' = some true → EvAt (fun j => ftruth Gs O P j env e) true

variable {K} {Gs G : Graph} {O : Oracle} {P Pq : Program}

/-- The converse of the lowering of lists of propositions. -/
theorem lows_back {A' : Asm} {k : Int} {n : Nat} {γ : C} {env env' : Env}
    (hE : ∀ b e e', K.low n γ b e e' = true → ∀ m, m ≤ k →
      ftruthA A' G O Pq m env' e' = .Ok b → EvAt (fun j => ftruth Gs O P j env e) b) :
    ∀ ps ps', ∀ m, m ≤ k →
      (K.lows n γ true ps ps' = true → ftruth_allA A' G O Pq m env' ps' = .Ok true →
        EvAt (fun j => ftruth_allA (asmC Gs O P) Gs O P j env ps) true) ∧
      (K.lows n γ true ps ps' = true → K.lows n γ false ps ps' = true →
        ftruth_allA A' G O Pq m env' ps' = .Ok false →
        EvAt (fun j => ftruth_allA (asmC Gs O P) Gs O P j env ps) false) ∧
      (K.lows n γ false ps ps' = true → K.lows n γ true ps ps' = true →
        ftruth_anyA A' G O Pq m env' ps' = .Ok true →
        EvAt (fun j => ftruth_anyA (asmC Gs O P) Gs O P j env ps) true) ∧
      (K.lows n γ false ps ps' = true → ftruth_anyA A' G O Pq m env' ps' = .Ok false →
        EvAt (fun j => ftruth_anyA (asmC Gs O P) Gs O P j env ps) false)
  | [], [], m, _ => by
    refine ⟨fun _ _ => ?_, fun _ _ h => ?_, fun _ _ h => ?_, fun _ _ => ?_⟩
    · exact ⟨0, fun j _ => by beta_reduce; rw [ftruth_allA]⟩
    · rw [ftruth_allA] at h; cases h
    · rw [ftruth_anyA] at h; cases h
    · exact ⟨0, fun j _ => by beta_reduce; rw [ftruth_anyA]⟩
  | [], _ :: _, m, _ => by refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [lows]
  | _ :: _, [], m, _ => by refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [lows]
  | e :: es, e' :: es', m, hm => by
    have ih := lows_back hE es es' m hm
    have hcons : ∀ b, K.lows n γ b (e :: es) (e' :: es') = true →
        K.low n γ b e e' = true ∧ K.lows n γ b es es' = true := by
      intro b h; simpa only [lows, Bool.and_eq_true] using h
    refine ⟨fun hT hr => ?_, fun hT hF hr => ?_, fun hF hT hr => ?_, fun hF hr => ?_⟩
    · obtain ⟨c, hc, hcT, hcF⟩ := ftruthA_all_inv hr
      cases c
      · cases hcF rfl
      · obtain ⟨N, hN⟩ := (hE true e e' (hcons true hT).1 m hm hc).both
          (ih.1 (hcons true hT).2 (hcT rfl))
        exact ⟨N, fun j hj => by
          have h := hN j hj; beta_reduce at h ⊢
          rw [ftruth_allA, h.1]; simpa using h.2⟩
    · obtain ⟨c, hc, hcT, _⟩ := ftruthA_all_inv hr
      cases c
      · obtain ⟨N, hN⟩ := hE false e e' (hcons false hF).1 m hm hc
        exact ⟨N, fun j hj => by
          have h := hN j hj; beta_reduce at h ⊢
          rw [ftruth_allA, h]; rfl⟩
      · obtain ⟨N, hN⟩ := (hE true e e' (hcons true hT).1 m hm hc).both
          (ih.2.1 (hcons true hT).2 (hcons false hF).2 (hcT rfl))
        exact ⟨N, fun j hj => by
          have h := hN j hj; beta_reduce at h ⊢
          rw [ftruth_allA, h.1]; simpa using h.2⟩
    · obtain ⟨c, hc, hcF, _⟩ := ftruthA_any_inv hr
      cases c
      · obtain ⟨N, hN⟩ := (hE false e e' (hcons false hF).1 m hm hc).both
          (ih.2.2.1 (hcons false hF).2 (hcons true hT).2 (hcF rfl))
        exact ⟨N, fun j hj => by
          have h := hN j hj; beta_reduce at h ⊢
          rw [ftruth_anyA, h.1]; simpa using h.2⟩
      · obtain ⟨N, hN⟩ := hE true e e' (hcons true hT).1 m hm hc
        exact ⟨N, fun j hj => by
          have h := hN j hj; beta_reduce at h ⊢
          rw [ftruth_anyA, h]; rfl⟩
    · obtain ⟨c, hc, hcF, hcT⟩ := ftruthA_any_inv hr
      cases c
      · obtain ⟨N, hN⟩ := (hE false e e' (hcons false hF).1 m hm hc).both
          (ih.2.2.2 (hcons false hF).2 (hcF rfl))
        exact ⟨N, fun j hj => by
          have h := hN j hj; beta_reduce at h ⊢
          rw [ftruth_anyA, h.1]; simpa using h.2⟩
      · cases hcT rfl

/-- The converse of the calls that the lowering accepts: the input calls a function at arguments
that halt, and has the value of its body. -/
theorem call_back (hO : O.Sound) (hK : K.Ok Gs G O P Pq) (hB : K.OkBack Gs G O P Pq) {A' : Asm}
    (hA : A'.Le (asmC G O Pq)) (hAL : Inox.FLocal.ALocal A') {k : Int} {i : Nat}
    (ihk : 0 < k → K.BackAt Gs G O P Pq A' (k - 1))
    (ihi : ∀ i' : Nat, i' < i → ∀ n, K.BkAt Gs G O P Pq A' k i' n)
    {n : Nat} (ihn : K.BkAt Gs G O P Pq A' k i n) {γ : C} {env env' : Env} (hI : K.Inv γ env env')
    {b : Bool} {e e' : Expr} (h : K.callB n γ b e e' = true) {r j : Int} (hr : r ≤ k)
    (hki : propForm e' = true → k ≤ i) (hji : propForm e' = false → j ≤ i)
    (hq : TrQ A' G O Pq r j env' e' b) :
    propForm e = false ∧ ∃ N v, ∀ j, N ≤ j → feval Gs O P j env e = .Ok v ∧
      leafT (.Ok v) (rdT Gs O P j) = .Ok b := by
  unfold callB at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨hnp, hcb⟩ := hB.callBack γ env env' hI b e e' h
    obtain ⟨v, hv, hrd⟩ := trQ_np hq hnp
    obtain ⟨f, tps, args, rfl, hGf, tparams, params, body, hFI, n0, vs, bs, hvs, hbs, γb, N, b'',
      env'', j', hj'0, hj'j, hInv, hbl, hb''⟩ := hcb A' hA j v hv
    refine ⟨rfl, ?_⟩
    rcases val_sub hAL hb'' hrd with ⟨hpb, hr0, hft⟩ | ⟨hpb, hq'⟩
    · obtain ⟨N1, w, hV⟩ := (ihk (by omega) (k - 1).toNat N γb _ env'' hInv b body b'' (r - 1)
        (r - 1) (by omega) (fun _ => Int.self_le_toNat _) (fun h => by rw [hpb] at h; cases h)
        (trQ_of_ftruth hft)).2 hbl
      exact ⟨_, w, vAt_call hO hGf hFI hvs hbs hV⟩
    · have hji' := hji hnp
      obtain ⟨N1, w, hV⟩ := (ihi j'.toNat (by omega) N γb _ env'' hInv b body b'' r j' hr
        (fun h => by rw [hpb] at h; cases h) (fun _ => Int.self_le_toNat _) hq').2 hbl
      exact ⟨_, w, vAt_call hO hGf hFI hvs hbs hV⟩
  · split at h
    · next q hq0 =>
      rcases q with ⟨γb, body⟩
      obtain ⟨f, tps, args, rfl, hGf, tparams, params, hFI, hInvf⟩ :=
        hK.unfOk γ env env' hI e γb body hq0
      obtain ⟨n0, vs, bs, hvs, hbs⟩ :=
        hB.unfBack γ env env' hI _ γb body hq0 f tps args rfl tparams params hFI
      have hInv := hInvf n0 vs hvs (bind_types tparams tps (env_types env)) bs hbs
      obtain ⟨N1, v, hV⟩ := (ihn γb _ env' hInv b body e' r j hr hki hji hq).2 h
      exact ⟨rfl, _, v, vAt_call hO hGf hFI hvs hbs hV⟩
    · cases h

/-- One step of the converse: at the read fuel `k` and the evaluation fuel `i` of the query, given
it below `k`, below `i` at `k`, and the assumptions of the query. -/
theorem back_step (hO : O.Sound) (hK : K.Ok Gs G O P Pq) (hB : K.OkBack Gs G O P Pq) {A' : Asm}
    (hA : A'.Le (asmC G O Pq)) (hAL : Inox.FLocal.ALocal A') (hAs : K.AsBack Gs O P A')
    {k : Int} {i : Nat} (ihk : 0 < k → K.BackAt Gs G O P Pq A' (k - 1))
    (ihi : ∀ i' : Nat, i' < i → ∀ n, K.BkAt Gs G O P Pq A' k i' n) :
    ∀ n, K.BkAt Gs G O P Pq A' k i n := by
  intro n
  induction n with
  | zero =>
    intro γ env env' _ b e e' r j _ _ _ _
    exact ⟨fun h => by simp [low] at h, fun h => by simp [blow] at h⟩
  | succ n ihn =>
    have hmono : ∀ {env : Env} {v : Expr} {n0 : Int} {w : Value},
        feval Gs O P n0 env v = .Ok w → ∀ j, n0 ≤ j → feval Gs O P j env v = .Ok w :=
      fun h j hj => (feval_mono_all hO hj _ _).ok h
    -- the converse at a proposition of the query, read with its fuel
    have ihF : ∀ γ env env', K.Inv γ env env' → ∀ b e e', K.low n γ b e e' = true → ∀ m, m ≤ k →
        k ≤ (i : Int) → ftruthA A' G O Pq m env' e' = .Ok b →
        EvAt (fun j => ftruth Gs O P j env e) b :=
      fun γ env env' hI b e e' h m hm hki hq =>
        (ihn γ env env' hI b e e' m m hm (fun _ => hki) (fun _ => by omega)
          (trQ_of_ftruth hq)).1 h
    -- the converse at an expression of the query whose value is read with the fuel `r`
    have ihV : ∀ γ env env', K.Inv γ env env' → ∀ b e c' r j v, r ≤ k → j ≤ (i : Int) →
        fevalA A' G O Pq j env' c' = .Ok v → leafT (.Ok v) (rdA A' G O Pq r) = .Ok b →
        (K.low n γ b e c' = true → EvAt (fun j => ftruth Gs O P j env e) b) ∧
        (K.blow n γ b e c' = true → ∃ N v, ∀ j, N ≤ j → feval Gs O P j env e = .Ok v ∧
          leafT (.Ok v) (rdT Gs O P j) = .Ok b) := by
      intro γ env env' hI b e c' r j v hr hj hv hrd
      rcases val_sub hAL hv hrd with ⟨hpc, hr0, hft⟩ | ⟨hpc, hq'⟩
      · exact ihk (by omega) (k - 1).toNat n γ env env' hI b e c' (r - 1) (r - 1) (by omega)
          (fun _ => Int.self_le_toNat _) (fun h => by rw [hpc] at h; cases h) (trQ_of_ftruth hft)
      · exact ihn γ env env' hI b e c' r j hr (fun h => by rw [hpc] at h; cases h) (fun _ => hj) hq'
    intro γ env env' hI b e e' r j hr hki hji hq
    refine ⟨fun hl => ?_, fun hl => ?_⟩
    · -- the converse of `low`
      unfold low at hl
      simp only [Bool.or_eq_true] at hl
      rcases hl with ((((hL | hcb) | hc) | hd) | ha)
      · obtain ⟨m, hm⟩ := trQ_ftruth hO hA hq
        obtain ⟨n0, h0⟩ := hB.leafBack γ env env' hI b e e' hL m hm
        exact evAt_of hO h0
      · have hcb' : K.callB n γ b e e' = true := by
          unfold callB; rcases hcb with h | h <;> simp [h]
        obtain ⟨hpf, N, v, hV⟩ := call_back hO hK hB hA hAL ihk ihi ihn hI hcb' hr hki hji hq
        exact evAt_of_vAt hpf hV
      · split at hc
        · -- a negation
          rename_i a a'
          have hq' := trQ_prop hq rfl
          simpa using evAt_not (ihF γ env env' hI (!b) a a' hc r hr (hki rfl)
            (ftruthA_not_inv hq'))
        · -- a conjunction
          rename_i ps ps'
          have hq' := trQ_prop hq rfl
          have ihs := lows_back (fun b e e' h m hm hq => ihF γ env env' hI b e e' h m hm (hki rfl) hq)
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
          rw [ftruthA] at hq'
          cases b
          · obtain ⟨N, hN⟩ := (ihs ps ps' r hr).2.1 hc.1 (hc.2.resolve_left (by simp)) hq'
            exact ⟨N, fun j hj => by beta_reduce; rw [ftruthA]; exact hN j hj⟩
          · obtain ⟨N, hN⟩ := (ihs ps ps' r hr).1 hc.1 hq'
            exact ⟨N, fun j hj => by beta_reduce; rw [ftruthA]; exact hN j hj⟩
        · -- a disjunction
          rename_i ps ps'
          have hq' := trQ_prop hq rfl
          have ihs := lows_back (fun b e e' h m hm hq => ihF γ env env' hI b e e' h m hm (hki rfl) hq)
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
          rw [ftruthA] at hq'
          cases b
          · obtain ⟨N, hN⟩ := (ihs ps ps' r hr).2.2.2 hc.1 hq'
            exact ⟨N, fun j hj => by beta_reduce; rw [ftruthA]; exact hN j hj⟩
          · obtain ⟨N, hN⟩ := (ihs ps ps' r hr).2.2.1 hc.1 (hc.2.resolve_left (by simp)) hq'
            exact ⟨N, fun j hj => by beta_reduce; rw [ftruthA]; exact hN j hj⟩
        · -- an implication
          rename_i a c a' c'
          have hq' := trQ_prop hq rfl
          have hk' := hki rfl
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
          obtain ⟨⟨haT, hcb⟩, haF⟩ := hc
          obtain ⟨t, hta, hT, hF⟩ := ftruthA_implies_inv hq'
          cases t
          · have hb : b = true := hF rfl
            subst hb
            exact evAt_implies
              (ihF γ env env' hI false a a' (haF.resolve_left (by simp)) r hr hk' hta)
              (fun h => by cases h) (fun _ => rfl)
          · exact evAt_implies (ihF γ env env' hI true a a' haT r hr hk' hta)
              (fun _ => ihF γ env env' hI b c c' hcb r hr hk' (hT rfl)) (fun h => by cases h)
        · -- an equivalence
          rename_i a c a' c'
          have hq' := trQ_prop hq rfl
          have hk' := hki rfl
          simp only [Bool.and_eq_true] at hc
          obtain ⟨⟨⟨haT, haF⟩, hcT⟩, hcF⟩ := hc
          obtain ⟨s, t, hsa, htc, hst⟩ := ftruthA_equals_inv hq'
          have ha : EvAt (fun j => ftruth Gs O P j env a) s := by
            cases s
            · exact ihF γ env env' hI false a a' haF r hr hk' hsa
            · exact ihF γ env env' hI true a a' haT r hr hk' hsa
          have hc' : EvAt (fun j => ftruth Gs O P j env c) t := by
            cases t
            · exact ihF γ env env' hI false c c' hcF r hr hk' htc
            · exact ihF γ env env' hI true c c' hcT r hr hk' htc
          rw [hst]
          exact evAt_equals ha hc'
        · -- a conditional
          rename_i c a d c' a' d'
          have hq' := trQ_prop hq rfl
          have hk' := hki rfl
          simp only [Bool.and_eq_true] at hc
          obtain ⟨⟨⟨hcT, hcF⟩, ha⟩, hd⟩ := hc
          obtain ⟨t, hct, hbr⟩ := ftruthA_if_inv hq'
          have hce : EvAt (fun j => ftruth Gs O P j env c) t := by
            cases t
            · exact ihF γ env env' hI false c c' hcF r hr hk' hct
            · exact ihF γ env env' hI true c c' hcT r hr hk' hct
          cases t
          · exact evAt_if hce
              (by simpa using ihF γ env env' hI b d d' hd r hr hk' (by simpa using hbr))
          · exact evAt_if hce
              (by simpa using ihF γ env env' hI b a a' ha r hr hk' (by simpa using hbr))
        · -- an assumption lowered to an assumption
          rename_i p c p' c'
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
          obtain ⟨u, hu, hrd⟩ := trQ_np hq rfl
          obtain ⟨has, hc'⟩ := fevalA_propAssume_inv hu
          have hp : EvAt (fun j => ftruth Gs O P j env p) true :=
            hc.1.elim (fun h => hAs n γ env env' hI p p' h has)
              (fun h => by rw [hB.noGq γ env env' hI p'] at h; cases h)
          exact evAt_assume hO hp ((ihV γ env env' hI b c c' r j u hr (hji rfl) hc' hrd).1 hc.2)
        · -- bindings of both
          rename_i x v c x' v' c'
          split at hc
          · next γ' hγ =>
            obtain ⟨u, hu, hrd⟩ := trQ_np hq rfl
            obtain ⟨w'', hw'', hc'⟩ := fevalA_let_inv hu
            obtain ⟨n0, w, hw⟩ := hB.extBBack γ env env' hI x v x' v' γ' hγ j w''
              ((feval_mono_allA hO hA (le_refl j) v' env').ok hw'')
            obtain ⟨w', Nv, hv', hI'⟩ := hK.extBOk γ env env' hI x v x' v' γ' hγ n0 w hw
            have := feval_det hO hA hw'' hv'
            subst this
            exact evAt_let hO (hmono hw)
              ((ihV γ' _ _ hI' b c c' r j u hr (hji rfl) hc' hrd).1 hc)
          · cases hc
        · cases hc
      · split at hd
        · -- an assumption of the input that the lowering drops
          rename_i p c
          simp only [Bool.and_eq_true] at hd
          obtain ⟨n0, hp⟩ := hB.dropBack γ env env' hI p hd.1
          exact evAt_assume hO (evAt_of hO hp) ((ihn γ env env' hI b c e' r j hr hki hji hq).1 hd.2)
        · -- a binding of the input
          rename_i x v c
          simp only [Bool.or_eq_true, Bool.and_eq_true] at hd
          rcases hd with ⟨⟨hal, hg⟩, hv⟩ | hd
          · have hvE := (ihn γ env env' hI b v e' r j hr hki hji hq).1 hv
            rcases aliasBody_cases hal with rfl | rfl
            · exact evAt_alias hO (.inl rfl) hvE
            · cases b
              · have hDi : K.Di γ v = true := by
                  simpa [varBody] using hg
                obtain ⟨n0, hvt⟩ := hB.dropBack γ env env' hI v hDi
                cases evAt_unique hvE (evAt_of hO hvt)
              · exact evAt_alias hO (.inr ⟨rfl, rfl⟩) hvE
          · split at hd
            · next γ' hγ =>
              obtain ⟨n0, w, hw⟩ := hB.extIBack γ env env' hI x v γ' hγ
              have hI' := hK.extIOk γ env env' hI x v γ' hγ n0 w hw
              exact evAt_let hO (hmono hw) ((ihn γ' _ env' hI' b c e' r j hr hki hji hq).1 hd)
            · cases hd
        · cases hd
      · split at ha
        · -- an assumption of the query
          rename_i p' c'
          simp only [Bool.or_eq_true, Bool.and_eq_true] at ha
          obtain ⟨u, hu, hrd⟩ := trQ_np hq rfl
          obtain ⟨has, hc'⟩ := fevalA_propAssume_inv hu
          rcases ha with ⟨_, h⟩ | ⟨⟨hb, _⟩, hp⟩
          · exact (ihV γ env env' hI b e c' r j u hr (hji rfl) hc' hrd).1 h
          · subst hb
            exact hAs n γ env env' hI e p' hp has
        · -- a binding of the query
          rename_i x' v' c'
          split at ha
          · next γ' hγ =>
            obtain ⟨w', Nv, hv', hI'⟩ := hK.extQOk γ env env' hI x' v' γ' hγ
            obtain ⟨u, hu, hrd⟩ := trQ_np hq rfl
            obtain ⟨w'', hw'', hc'⟩ := fevalA_let_inv hu
            have := feval_det hO hA hw'' hv'
            subst this
            exact (ihV γ' env _ hI' b e c' r j u hr (hji rfl) hc' hrd).1 ha
          · cases ha
        · cases ha
    · -- the converse of `blow`
      unfold blow at hl
      simp only [Bool.or_eq_true] at hl
      rcases hl with (((hpl | hL) | hm') | hq')
      · simp only [Bool.and_eq_true] at hpl
        exact vAt_of_evAt hO ((ihn γ env env' hI b e e' r j hr hki hji hq).1 hpl.2)
      · obtain ⟨m, hm⟩ := trQ_ftruth hO hA hq
        obtain ⟨n0, h0⟩ := hB.leafBack γ env env' hI b e e' hL m hm
        exact vAt_of_evAt hO (evAt_of hO h0)
      · split at hm'
        · -- a call
          exact (call_back hO hK hB hA hAL ihk ihi ihn hI hm' hr hki hji hq).2
        · -- a Boolean literal
          split at hm'
          · simp only [beq_iff_eq] at hm'
            subst hm'
            obtain ⟨u, hu, hrd⟩ := trQ_np hq rfl
            rw [fevalA] at hu
            cases hu
            rcases leafT_ok_inv hrd with hb | ⟨_, _, hb, _⟩ <;> cases hb
            exact ⟨0, _, fun j _ => ⟨by rw [fevalA], rfl⟩⟩
          · cases hm'
        · -- an assumption of the input
          rename_i p c
          simp only [Bool.or_eq_true] at hm'
          rcases hm' with hm' | hm'
          · split at hm'
            · rename_i p' c'
              simp only [Bool.and_eq_true, Bool.or_eq_true] at hm'
              obtain ⟨u, hu, hrd⟩ := trQ_np hq rfl
              obtain ⟨has, hc'⟩ := fevalA_propAssume_inv hu
              have hp : EvAt (fun j => ftruth Gs O P j env p) true :=
                hm'.1.elim (fun h => hAs n γ env env' hI p p' h has)
                  (fun h => by rw [hB.noGq γ env env' hI p'] at h; cases h)
              obtain ⟨N, v, hV⟩ := (ihV γ env env' hI b c c' r j u hr (hji rfl) hc' hrd).2 hm'.2
              exact ⟨N, v, vAt_assume hO hp hV⟩
            · cases hm'
          · simp only [Bool.and_eq_true] at hm'
            obtain ⟨n0, hp⟩ := hB.dropBack γ env env' hI p hm'.1
            obtain ⟨N, v, hV⟩ := (ihn γ env env' hI b c e' r j hr hki hji hq).2 hm'.2
            exact ⟨N, v, vAt_assume hO (evAt_of hO hp) hV⟩
        · -- a conditional
          rename_i c a d
          split at hm'
          · next q hq0 =>
            rcases q with ⟨c', a', d'⟩
            simp only [Bool.and_eq_true] at hm'
            obtain ⟨⟨⟨⟨⟨hpf, hcL⟩, hcT⟩, hcF⟩, ha⟩, hd⟩ := hm'
            have hpf' : propForm c = false := by simpa using hpf
            have hpe := qIf_propForm hq0
            have hk' := hki hpe
            obtain ⟨t, hct, hbr⟩ := qIf_inv hq0 (trQ_prop hq hpe)
            have hce : EvAt (fun j => ftruth Gs O P j env c) t := by
              cases t
              · exact ihF γ env env' hI false c c' hcF r hr hk' hct
              · exact ihF γ env env' hI true c c' hcT r hr hk' hct
            obtain ⟨Nc, hNc⟩ := hce
            obtain ⟨n1, hcv⟩ := hB.condBool γ env env' hI c c' Nc t hpf' hcL (hNc Nc (le_refl _))
            cases t
            · obtain ⟨N, v, hV⟩ := (ihn γ env env' hI b d d' r r hr (fun _ => hk') (fun _ => by omega)
                (trQ_of_ftruth (by simpa using hbr))).2 hd
              exact ⟨_, v, vAt_if hO hcv (by simpa using hV)⟩
            · obtain ⟨N, v, hV⟩ := (ihn γ env env' hI b a a' r r hr (fun _ => hk') (fun _ => by omega)
                (trQ_of_ftruth (by simpa using hbr))).2 ha
              exact ⟨_, v, vAt_if hO hcv (by simpa using hV)⟩
          · cases hm'
        · cases hm'
      · split at hq'
        · -- an assumption of the query
          rename_i p' c'
          simp only [Bool.and_eq_true] at hq'
          obtain ⟨u, hu, hrd⟩ := trQ_np hq rfl
          obtain ⟨_, hc'⟩ := fevalA_propAssume_inv hu
          exact (ihV γ env env' hI b e c' r j u hr (hji rfl) hc' hrd).2 hq'.2
        · -- a binding of the query
          rename_i x' v' c'
          split at hq'
          · next γ' hγ =>
            obtain ⟨w', Nv, hv', hI'⟩ := hK.extQOk γ env env' hI x' v' γ' hγ
            obtain ⟨u, hu, hrd⟩ := trQ_np hq rfl
            obtain ⟨w'', hw'', hc'⟩ := fevalA_let_inv hu
            have := feval_det hO hA hw'' hv'
            subst this
            exact (ihV γ' env _ hI' b e c' r j u hr (hji rfl) hc' hrd).2 hq'
          · cases hq'
        · cases hq'

/-- The converse at each read fuel of the query, by induction on it and, at each, on the
evaluation fuel. -/
theorem back_fuel (hO : O.Sound) (hK : K.Ok Gs G O P Pq) (hB : K.OkBack Gs G O P Pq) {A' : Asm}
    (hA : A'.Le (asmC G O Pq)) (hAL : Inox.FLocal.ALocal A') (hAs : K.AsBack Gs O P A') :
    ∀ k : Nat, K.BackAt Gs G O P Pq A' k := by
  intro k
  induction k with
  | zero =>
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
    exact back_step hO hK hB hA hAL hAs (fun h => absurd h (by omega)) ih
  | succ k ihk =>
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
    exact back_step hO hK hB hA hAL hAs (fun _ => by
      have : ((k + 1 : Nat) : Int) - 1 = (k : Int) := by omega
      rw [this]; exact ihk) ih

theorem asBack_zero : K.AsBack Gs O P (asmD G O Pq .zero) := by
  intro n γ env env' _ e p' _ h
  simp [asmD] at h

theorem asBack_node {g : Env → List Param → Expr → List Value → Depth}
    (ih : ∀ a b c d, ∀ k : Nat, K.BackAt Gs G O P Pq (asmD G O Pq (g a b c d)) k) :
    K.AsBack Gs O P (asmD G O Pq (.node g)) := by
  intro n γ env env' hI e p' hl h
  obtain ⟨m, hm⟩ := asmD_node_as_inv h
  rw [Inox.FLocal.ftruth_capture (Inox.FLocal.asmD_local _)] at hm
  exact ((ih _ _ _ _ m.toNat m.toNat n) γ env env' hI true e p' m m (Int.self_le_toNat m)
    (fun _ => le_refl _) (fun _ => Int.self_le_toNat m) (trQ_of_ftruth hm)).1 hl

/-- The converse at each depth of the assumptions of the query, and at each fuel. -/
theorem back_depth (hO : O.Sound) (hK : K.Ok Gs G O P Pq) (hB : K.OkBack Gs G O P Pq) :
    ∀ d : Depth, ∀ k : Nat, K.BackAt Gs G O P Pq (asmD G O Pq d) k := by
  intro d
  induction d with
  | zero => exact back_fuel hO hK hB (asmD_le_asmC hO _) (Inox.FLocal.asmD_local _) asBack_zero
  | node g ih =>
    exact back_fuel hO hK hB (asmD_le_asmC hO _) (Inox.FLocal.asmD_local _) (asBack_node ih)

/-- The converse of the lowering by polarity: where the proposition of the query that a
proposition of the input is lowered to holds (`b`) or fails (`!b`) with some fuel, the one of the
input halts and does so too. -/
theorem back (hO : O.Sound) (hK : K.Ok Gs G O P Pq) (hB : K.OkBack Gs G O P Pq) {γ : C}
    {env env' : Env} (hI : K.Inv γ env env') {n : Nat} {b : Bool} {e e' : Expr}
    (hl : K.low n γ b e e' = true) {m : Int} (h : ftruth G O Pq m env' e' = .Ok b) :
    ∃ k, ftruth Gs O P k env e = .Ok b := by
  obtain ⟨N, hN⟩ := ((back_depth hO hK hB (dstar G O Pq) m.toNat m.toNat n) γ env env' hI b e e'
    m m (Int.self_le_toNat m) (fun _ => le_refl _) (fun _ => Int.self_le_toNat m)
    (trQ_of_ftruth h)).1 hl
  exact ⟨N, hN N (le_refl _)⟩

/-- The converse of the lowering of bodies: where the expression of the query that the body of a
predicate is lowered to holds or fails, the body has a value that holds or fails so when read, from
some fuel on. -/
theorem body_back (hO : O.Sound) (hK : K.Ok Gs G O P Pq) (hB : K.OkBack Gs G O P Pq) {γ : C}
    {env env' : Env} (hI : K.Inv γ env env') {n : Nat} {b : Bool} {e e' : Expr}
    (hl : K.blow n γ b e e' = true) {m : Int} (h : ftruth G O Pq m env' e' = .Ok b) :
    ∃ N v, ∀ j, N ≤ j → feval Gs O P j env e = .Ok v ∧ leafT (.Ok v) (rdT Gs O P j) = .Ok b :=
  ((back_depth hO hK hB (dstar G O Pq) m.toNat m.toNat n) γ env env' hI b e e' m m
    (Int.self_le_toNat m) (fun _ => le_refl _) (fun _ => Int.self_le_toNat m)
    (trQ_of_ftruth h)).2 hl

/-- Where the lemma of the query returns, the call of the lemma of the input holds: the lemma of
the query assumes `q'`, which its body is lowered to where it holds, so `q'` holds at the values of
the call, and so does the body of the lemma of the input, by the converse of the lowering. -/
theorem lemma_call_back (hO : O.Sound) (hK : K.Ok Gs G O P Pq) (hKb : K.OkBack Gs G O P Pq)
    {f g : Id} {tparams params tq pq : List Id} {body q' : Expr} (hGf : Gs f = none)
    (hFI : FunIn f tparams params body P) (hGg : G g = none)
    (hFQ : FunIn g tq pq (.PropAssume q' (.BooleanLiteral true)) Pq)
    {vs vs' : List Value} {tps tps' : List Ty} {tenv tenv' : List TypeBinding} {bs' : List Binding}
    (hbs' : bind_all pq vs' = .Ok bs') {bs : List Binding} (hbs : bind_all params vs = .Ok bs)
    {γ : C} {N : Nat}
    (hInv : ∀ bs, bind_all params vs = .Ok bs →
      K.Inv γ (.Env (bind_types tparams tps tenv) bs) (.Env (bind_types tq tps' tenv') bs'))
    (hlow : K.low N γ true body q' = true) {m : Int} {q : Value}
    (h : fcall G O Pq m g tps' tenv' vs' = .Ok q) :
    ∃ n, ctruthA (asmC Gs O P) Gs O P n f tps tenv vs = .Ok true := by
  obtain ⟨_, bs0, hbs0, hbody⟩ := fcallA_inv' hGg hFQ h
  rw [hbs'] at hbs0
  cases hbs0
  obtain ⟨has, _⟩ := fevalA_propAssume_inv hbody
  obtain ⟨m1, hm1⟩ := (asmC_as_iff hO).1 has
  obtain ⟨k, hk⟩ := back hO hK hKb (hInv bs hbs) hlow hm1
  obtain ⟨N1, v, hV⟩ := vAt_of_evAt hO (evAt_of hO hk)
  refine ⟨max N1 0 + 1, ?_⟩
  unfold ctruthA
  rw [fcallA_fun' hGf hFI (by omega) tps tenv hbs, (hV _ (by omega)).1]
  simpa only [show ¬ (max N1 0 + 1 ≤ 0) by omega, ↓reduceIte] using (hV _ (by omega)).2

end PolLow

end Inox.Joined
