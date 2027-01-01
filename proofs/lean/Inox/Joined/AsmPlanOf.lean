/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AsmSelf
public import Inox.Joined.NoAsmFo
public import Inox.Joined.NoAsmEval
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

/-!
# The ranks of a program that passes the check

A program of `rankedBy` has the ranks that `asmsAlike_of_plan` asks for (`asmPlan_of_ranked`), where what it assumes type checks
(`AsmsTyped`).
-/

set_option linter.unusedSectionVars false

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.QEquiv Inox.AsmConverse Inox.TypeSubst Inox.Classes

/-! ## Parts of an expression, from those of two checks -/

section
variable {Q1 Q2 Q3 : Parts} {tc : List (Id × Ty) → Expr → Option Ty}
  (hc : ∀ g, Q1.call g = true → Q3.call g = true) (hct : ∀ c, Q1.ctor c = true → Q3.ctor c = true)
  (hl : ∀ Δ Γ ps b, Q1.lam Δ ps b = true → Q2.lam Γ ps b = true → Q3.lam Γ ps b = true)
  (ha : ∀ Δ Γ p, Q1.asm Δ p = true → Q2.asm Γ p = true → Q3.asm Γ p = true)
  (hp : Q1.prop = false) (hu : Q3.unint = true)
include hc hct hl ha hp hu

/-- An expression of the parts `Q1`, without types, and of the parts `Q2` is of the parts `Q3` that both give. -/
theorem partsOk_conv : ∀ (s : Nat) (e : Expr), sizeOf e < s → ∀ Δ Γ, partsOk Q1 (fun _ _ => some .UnitType) Δ e = true →
    partsOk Q2 tc Γ e = true → partsOk Q3 tc Γ e = true
  | 0, _, h, _, _ => by omega
  | s + 1, e, hs, Δ, Γ => by
    have ih : ∀ a : Expr, sizeOf a < s → ∀ Δ Γ, partsOk Q1 (fun _ _ => some .UnitType) Δ a = true →
        partsOk Q2 tc Γ a = true → partsOk Q3 tc Γ a = true := partsOk_conv s
    have ihL : ∀ es : List Expr, sizeOf es < s → ∀ Δ Γ, partsOkL Q1 (fun _ _ => some .UnitType) Δ es = true →
        partsOkL Q2 tc Γ es = true → partsOkL Q3 tc Γ es = true := fun es hs Δ Γ h h' =>
      partsOkL_iff.2 fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) Δ Γ
        (partsOkL_iff.1 h a ha) (partsOkL_iff.1 h' a ha)
    have ihE : ∀ es : List ExprPair, sizeOf es < s → ∀ Δ Γ, partsOkE Q1 (fun _ _ => some .UnitType) Δ es = true →
        partsOkE Q2 tc Γ es = true → partsOkE Q3 tc Γ es = true := by
      intro es
      induction es with
      | nil => intros; rfl
      | cons a es h =>
        intro hs Δ Γ h1 h2
        obtain ⟨c, d⟩ := a
        simp only [List.cons.sizeOf_spec, ExprPair.ExprPair.sizeOf_spec] at hs
        simp only [partsOkE, Bool.and_eq_true] at h1 h2 ⊢
        exact ⟨⟨ih c (by omega) Δ Γ h1.1.1 h2.1.1, ih d (by omega) Δ Γ h1.1.2 h2.1.2⟩,
          h (by omega) Δ Γ h1.2 h2.2⟩
    intro h1 h2
    cases e
    case Let y v b =>
      simp only [Expr.Let.sizeOf_spec] at hs
      simp only [partsOk, Bool.and_eq_true] at h1 h2 ⊢
      refine ⟨ih v (by omega) _ Γ h1.1 h2.1, ?_⟩
      replace h2 := h2.2
      split at h2
      · exact ih b (by omega) _ _ h1.2 h2
      · simp only [hu, Bool.true_or]
    all_goals first
      | rfl
      | (simp only [partsOk, hp, Bool.false_eq_true] at h1; done)
      | (simp only [partsOk] at h1 h2 ⊢; first | exact hl _ _ _ _ h1 h2)
      | (simp at hs
         simp only [partsOk, Bool.and_eq_true] at h1 h2 ⊢
         and_intros <;> first
           | exact ih _ (by omega) Δ Γ (by simp only [h1]) (by simp only [h2])
           | exact ihL _ (by omega) Δ Γ (by simp only [h1]) (by simp only [h2])
           | exact ihE _ (by omega) Δ Γ (by simp only [h1]) (by simp only [h2])
           | exact hc _ (by simp only [h1])
           | exact hct _ (by simp only [h1])
           | exact ha Δ Γ _ (by simp only [h1]) (by simp only [h2])
           | exact hu)
end

/-! ## Assumptions that type check -/

section
variable (P : Program) (GT : List (Callee × List Ty × List Ty × Ty)) (σ : List (Id × Ty))

mutual
/-- The operand `e` of an assumed proposition type checks, and `ok` takes it. -/
def operT (ok : List (Id × Ty) → Expr → Bool) (Γ : List (Id × Ty)) : Expr → Bool
  | .Forall ps b => operT ok (paramCtx σ ps ++ Γ) b
  | .PropAnd es | .PropOr es => opersT ok Γ es
  | .PropNot a => operT ok Γ a
  | .PropImplies a b | .PropEquals a b => operT ok Γ a && operT ok Γ b
  | .PropIf c a b => operT ok Γ c && operT ok Γ a && operT ok Γ b
  | e => isTy .BooleanType (tcE (pCs P) (pSs P) GT σ Γ e) && ok Γ e
/-- `operT` of each expression. -/
def opersT (ok : List (Id × Ty) → Expr → Bool) (Γ : List (Id × Ty)) : List Expr → Bool
  | [] => true
  | e :: es => operT ok Γ e && opersT ok Γ es
end

/-- The parts of the expressions in which what is assumed type checks, up to the depth `k` of lambdas and assumptions. -/
def typedParts : Nat → Parts
  | 0 => { Parts.all with lam := fun _ _ _ => false, asm := fun _ _ => false }
  | k + 1 =>
    { Parts.all with
      lam := fun Γ ps b => partsOk (typedParts k) (tcE (pCs P) (pSs P) GT σ) (paramCtx σ ps ++ Γ) b
      asm := fun Γ p => operT P GT σ (partsOk (typedParts k) (tcE (pCs P) (pSs P) GT σ)) Γ p }

open Classical in
/-- `rankParts` of the expressions in which what is assumed type checks. -/
noncomputable def planParts (O : Oracle) (silent : Id → Bool) (r : Id → Nat) : Nat → Parts
  | 0 =>
    { call := callLow silent r 0, ctor := makeLow silent r P 0, lam := fun _ _ _ => false, prop := false, unint := true }
  | k + 1 =>
    { call := callLow silent r (k + 1), ctor := makeLow silent r P (k + 1), prop := false, unint := true
      lam := fun Γ ps b => partsOk (planParts O silent r k) (tcE (pCs P) (pSs P) GT σ) (paramCtx σ ps ++ Γ) b
      asm := fun Γ p => decide (PropR O P (planParts O silent r k) GT σ Γ p) }
end

section
variable {P : Program}

/-- Types without functions, type parameters and refinements are their own instances. -/
theorem fc_subst {ss : List ADTSort} {S : List Id} (σ : Id → Option Ty) {T : Ty}
    (h : fcTy ss S (fun _ => false) T = true) : erase (esubst σ T) = T := by
  have hs : ∀ {Ts : List Ty}, (∀ T ∈ Ts, erase (Inox.Local.tsubst σ T) = T) → erase_all (Inox.Local.tsubsts σ Ts) = Ts := by
    intro Ts
    induction Ts with
    | nil => intro _; rfl
    | cons T Ts ih =>
      intro h
      simp only [Inox.Local.tsubsts, erase_all, h T (.head _), ih fun U hU => h U (.tail _ hU)]
  rw [esubst, fc_erase h]
  refine fcTy_rec (motive := fun T => erase (Inox.Local.tsubst σ T) = T) ?_ ?_ ?_ ?_ ?_ ?_ _ T (Nat.lt_succ_self _) h
  · intro T h; cases T <;> simp_all [shPrim, erase, Inox.Local.tsubst]
  · intro x hx; cases hx
  · intro Ts h; simp only [Inox.Local.tsubst, erase, hs h]
  · intro T h; simp only [Inox.Local.tsubst, erase, h]
  · intro K V hK hV; simp only [Inox.Local.tsubst, erase, hK, hV]
  · intro s Ts _ _ h; simp only [Inox.Local.tsubst, erase, hs h]

theorem quantTy_ok {T : Ty} (h : quantTy (pCs P) (pSs P) T = true) : QuantOk P T := ⟨h, fun σ => fc_subst σ h⟩

variable {GT : List (Callee × List Ty × List Ty × Ty)} {σ : List (Id × Ty)} {O : Oracle}

section
variable {Q R : Parts} {ok : List (Id × Ty) → Expr → Bool}
  (hok : ∀ Δ Γ e, partsOk Q (fun _ _ => some .UnitType) Δ e = true → ok Γ e = true →
    partsOk R (tcE (pCs P) (pSs P) GT σ) Γ e = true ∧ (∀ Θ ps b, ¬LamIn P GT σ Γ e Θ ps b) ∧ ∀ Θ p, ¬AsmOf P GT σ Γ e Θ p)
include hok

theorem operR_bool {e : Expr} {Γ : List (Id × Ty)} (h : partsOk Q (fun _ _ => some .UnitType) [] e = true)
    (h' : (isTy .BooleanType (tcE (pCs P) (pSs P) GT σ Γ e) && ok Γ e) = true) :
    OperR O P R GT σ Γ e ∧ (Inox.FMono.propForm e = true → PropR O P R GT σ Γ e) := by
  rw [Bool.and_eq_true] at h'
  have ht := isTy_some h'.1
  obtain ⟨hq, hl⟩ := hok _ _ _ h h'.2
  refine ⟨.bool ht rfl hq fun _ _ => .inl hl, fun hf => ?_⟩
  exfalso
  cases e <;> first
    | (cases hf; done)
    | (simp only [tcE] at ht; split at ht <;> cases ht)

/-- An operand that both checks take is of `OperR`, and a proposition of `PropR`. -/
theorem operR_of : ∀ (s : Nat) (e : Expr), sizeOf e < s → ∀ Γ : List (Id × Ty),
    operB (quantTy (pCs P) (pSs P)) (partsOk Q (fun _ _ => some .UnitType) []) e = true → operT P GT σ ok Γ e = true →
      OperR O P R GT σ Γ e ∧ (Inox.FMono.propForm e = true → PropR O P R GT σ Γ e)
  | 0, _, h => by omega
  | s + 1, e, hs => by
    intro Γ h h'
    have ih : ∀ a : Expr, sizeOf a < s → ∀ {Γ : List (Id × Ty)},
        operB (quantTy (pCs P) (pSs P)) (partsOk Q (fun _ _ => some .UnitType) []) a = true → operT P GT σ ok Γ a = true →
          OperR O P R GT σ Γ a := fun a ha _ h h' => (operR_of s a ha _ h h').1
    have ihL : ∀ es : List Expr, sizeOf es < s →
        opersB (quantTy (pCs P) (pSs P)) (partsOk Q (fun _ _ => some .UnitType) []) es = true → opersT P GT σ ok Γ es = true →
          ∀ a ∈ es, OperR O P R GT σ Γ a := by
      intro es
      induction es with
      | nil => intro _ _ _ _ hm; cases hm
      | cons b es ihe =>
        intro hs h h' a hm
        simp only [List.cons.sizeOf_spec] at hs
        simp only [opersB, opersT, Bool.and_eq_true] at h h'
        rcases List.mem_cons.1 hm with rfl | hm
        · exact ih _ (by omega) h.1 h'.1
        · exact ihe (by omega) h.2 h'.2 a hm
    have mk : ∀ {p}, PropR O P R GT σ Γ p → OperR O P R GT σ Γ p ∧ (Inox.FMono.propForm p = true → PropR O P R GT σ Γ p) :=
      fun h => ⟨.prop h, fun _ => h⟩
    cases e
    case Forall ps b =>
      simp only [operB, operT, Bool.and_eq_true, List.all_eq_true] at h h'
      simp at hs
      exact mk (.all (fun T hT => quantTy_ok (h.1 T hT)) (ih b (by omega) h.2 h'))
    case PropAnd es =>
      simp only [operB, operT] at h h'
      simp at hs
      exact mk (.and (ihL es (by omega) h h'))
    case PropOr es =>
      simp only [operB, operT] at h h'
      simp at hs
      exact mk (.or (ihL es (by omega) h h'))
    case PropNot a =>
      simp only [operB, operT] at h h'
      simp at hs
      exact mk (.not (ih a (by omega) h h'))
    case PropImplies a b =>
      simp only [operB, operT, Bool.and_eq_true] at h h'
      simp at hs
      exact mk (.implies (ih a (by omega) h.1 h'.1) (ih b (by omega) h.2 h'.2))
    case PropEquals a b =>
      simp only [operB, operT, Bool.and_eq_true] at h h'
      simp at hs
      exact mk (.equals (ih a (by omega) h.1 h'.1) (ih b (by omega) h.2 h'.2))
    case PropIf c a b =>
      simp only [operB, operT, Bool.and_eq_true] at h h'
      simp at hs
      exact mk (.ite (ih c (by omega) h.1.1 h'.1.1) (ih a (by omega) h.1.2 h'.1.2) (ih b (by omega) h.2 h'.2))
    all_goals exact operR_bool hok (by simpa only [operB] using h) (by simpa only [operT] using h')
end

/-- An expression without lambdas and assumptions has none where the types of its parts are taken into account. -/
theorem noNested_typed {Q R : Parts} (hp : Q.prop = false) {Δ Γ : List (Id × Ty)} {e : Expr}
    (h : partsOk (noNested Q) (fun _ _ => some .UnitType) Δ e = true)
    (h' : partsOk R (tcE (pCs P) (pSs P) GT σ) Γ e = true) :
    partsOk { Parts.all with lam := fun _ _ _ => false, asm := fun _ _ => false } (tcE (pCs P) (pSs P) GT σ) Γ e = true :=
  partsOk_conv (Q1 := noNested Q) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ h => by cases h)
    (fun _ _ _ h => by cases h) hp rfl _ e (Nat.lt_succ_self _) Δ Γ h h'

/-- An expression of the rank `k` in which what is assumed type checks is of `planParts`. -/
theorem planParts_of {silent : Id → Bool} {r : Id → Nat} : ∀ (k m : Nat) (e : Expr) (Δ Γ : List (Id × Ty)),
    partsOk (rankParts silent r P k) (fun _ _ => some .UnitType) Δ e = true →
      partsOk (typedParts P GT σ m) (tcE (pCs P) (pSs P) GT σ) Γ e = true →
        partsOk (planParts P GT σ O silent r k) (tcE (pCs P) (pSs P) GT σ) Γ e = true
  | 0, m, e, Δ, Γ, h, h' => partsOk_conv (Q1 := rankParts silent r P 0) (Q3 := planParts P GT σ O silent r 0) (fun _ h => h)
      (fun _ h => h) (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) rfl rfl _ e (Nat.lt_succ_self _) Δ Γ h h'
  | k + 1, 0, e, Δ, Γ, h, h' => partsOk_conv (Q1 := rankParts silent r P (k + 1)) (Q2 := typedParts P GT σ 0)
      (Q3 := planParts P GT σ O silent r (k + 1)) (fun _ h => h)
      (fun _ h => h) (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) rfl rfl _ e (Nat.lt_succ_self _) Δ Γ h h'
  | k + 1, m + 1, e, Δ, Γ, h, h' => partsOk_conv (Q1 := rankParts silent r P (k + 1)) (Q2 := typedParts P GT σ (m + 1))
      (Q3 := planParts P GT σ O silent r (k + 1)) (fun _ h => h)
      (fun _ h => h) (fun _ Γ ps b h h' => planParts_of k m b [] (paramCtx σ ps ++ Γ) h h')
      (fun _ Γ p h h' => by
        simp only [rankParts, Bool.and_eq_true] at h
        simp only [typedParts] at h'
        simp only [planParts, decide_eq_true_eq]
        refine (operR_of (Q := noNested (rankParts silent r P k)) (fun Δ Γ e h h' => ⟨?_, ?_, ?_⟩) _ p
          (Nat.lt_succ_self _) _ h.2 h').2 h.1
        · refine planParts_of k m e Δ Γ ?_ h'
          exact partsOk_conv (Q1 := noNested (rankParts silent r P k)) (Q2 := .all)
            (Q3 := rankParts silent r P k) (tc := fun _ _ => some .UnitType) (fun _ h => h) (fun _ h => h)
            (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) (by cases k <;> rfl) (by cases k <;> rfl) _ e
            (Nat.lt_succ_self _) Δ Δ h (partsOk_all _ _)
        · intro Θ ps b hm
          exact absurd (partsOk_lam hm (noNested_typed (by cases k <;> rfl) h h')) (by simp)
        · intro Θ q hq
          rcases partsOk_asm hq (noNested_typed (by cases k <;> rfl) h h') with h | ⟨_, _, _, h, _⟩ <;> cases h) rfl rfl _ e (Nat.lt_succ_self _) Δ Γ h h'
end

/-! ## Evaluation that comes to no assumption -/

section
variable {O : Oracle} {P : Program} {S : Safe} {X : List Ty → Ty → Value → Value → Prop}
  {GT : List (Callee × List Ty × List Ty × Ty)}

/-- The evaluation of a body without assumptions, whose variables and results hold no functions, keeps the typed relation
whatever the answers. -/
theorem silent_eval (hO : O.Sound) (hS : SafeIn S P) (hGT : GTOk P GT) {σ Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    {tys : List TypeBinding} {vs1 vs2 : List Binding} (hok : tcE (pCs P) (pSs P) GT σ Γ e = some T)
    (hΓ : ∀ x U, ibVarTy Γ x = some U → foI P (erase U)) (hT : foI P (erase T)) (hna : noAsm S e = true)
    (hE : TEnvs P X Γ vs1 vs2) (hag : TyAgree σ tys) (hb1 : CtxBound Γ vs1 e) (hb2 : CtxBound Γ vs2 e)
    (qs qt : Question → Bool) (n : Int) :
    ER (TRs P X (erase T)) (eval (O.withAnswers qs) P true n (.Env tys vs1) e)
      (fun m => eval (O.withAnswers qt) P true m (.Env tys vs2) e) := by
  intro v hv
  have rel : ∀ x, occurs_free x e = true → ∀ a, (lookup_var vs1 x = .Ok a ∨ lookup_var vs2 x = .Ok a) → noAsmV S a = true := by
    intro x hx a ha
    have hU : ∃ U, ibVarTy Γ x = some U := Option.isSome_iff_exists.1 (ha.elim (fun h => (hb1 x hx).2 ⟨a, h⟩)
        fun h => (hb2 x hx).2 ⟨a, h⟩)
    obtain ⟨U, hU⟩ := hU
    obtain ⟨a1, h1⟩ := (hb1 x hx).1 (by simp [hU])
    obtain ⟨a2, h2⟩ := (hb2 x hx).1 (by simp [hU])
    have hr := hE.2.1 x U a1 a2 hU h1 h2
    rcases ha with h | h
    · cases h1.symm.trans h; exact noAsmV_of_fo (hΓ x U hU).1 (tr_valTy hr)
    · cases h2.symm.trans h; exact noAsmV_of_fo (hΓ x U hU).1 (tr_valTy_r hr)
  have hv1 : eval (O.withAnswers O.unguarded.answer) P true n (.Env tys vs1) e = .Ok v := by
    rw [← eval_with_eq] at hv ⊢
    exact (le_eval_k hO hS _ n n (Nat.le_refl _) (Int.le_refl _) e (.Env tys vs1) hna fun x a hx ha => rel x hx a (.inl ha)).ok hv
  have hE' : TEnvq (· = O.unguarded) P none Γ vs1 vs2 :=
    ⟨hE.1, fun x U a a' hU h h' => trq_foI (hΓ x U hU) (hE.2.1 x U a a' hU h h'), hE.2.2⟩
  obtain ⟨N, w, hw, hN⟩ := tr_congr_unguarded hO.toSoundRest (callMono_of_sound hO) _ n (Nat.le_refl _) GT hGT σ Γ e T tys vs1 vs2
    hok hE' hag leafTys_none inferInstance v hv1
  refine ⟨N, w, trq_foI hT hw, fun m hm => ?_⟩
  have h2 : eval (O.withAnswers O.unguarded.answer) P true N (.Env tys vs2) e = .Ok w := hN N (Int.le_refl _)
  dsimp only
  rw [← eval_with_eq] at h2 ⊢
  exact (le_eval_k hO hS _ N m (Nat.le_refl _) hm e (.Env tys vs2) hna fun x a hx ha => rel x hx a (.inr ha)).ok h2

theorem valuesFo_ok {T : Ty} (h : valuesFo (pCs P) (pSs P) T = true) : foI P (erase T) := by
  simp only [valuesFo, Bool.and_eq_true] at h
  exact ⟨h.1, FoKeys.of_foKeys h.2⟩

theorem mem_erase_all : ∀ {Ts : List Ty} {T : Ty}, T ∈ Ts → erase T ∈ erase_all Ts
  | U :: Ts, T, h => by
    simp only [erase_all]
    rcases List.mem_cons.1 h with rfl | h
    · exact .head _
    · exact .tail _ (mem_erase_all h)

theorem of_mem_erase_all : ∀ {Ts : List Ty} {T : Ty}, T ∈ erase_all Ts → ∃ U ∈ Ts, T = erase U
  | [], _, h => by cases h
  | U :: Ts, T, h => by
    simp only [erase_all] at h
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨U, .head _, rfl⟩
    · obtain ⟨V, hV, e⟩ := of_mem_erase_all h; exact ⟨V, .tail _ hV, e⟩

theorem silentCall_of (hO : O.Sound) (hS : SafeIn S P) (hGT : GTOk P GT) {g : Id}
    (h : silentName (pCs P) (pSs P) (progFuns P) S (pIs P) g = true) : SilentCall O P GT g := by
  intro X tps Ts U hf qs qt n tps0 tenv xs ys hxy hag
  simp only [silentName, Bool.and_eq_true, List.all_eq_true] at h
  refine tr_call_body hGT.fns tps0 tenv (fun hn q hq hqg _ nm tparams ids pts r body hl vs1 vs2 hok hE hag hB _ => ?_) hf hxy
    (soleLeaf_asksL hxy).1 (soleLeaf_asksL hxy).2 hag
  obtain ⟨rfl, hm⟩ := lookup_fun_mem_na hl
  have h1 := h.1 _ hm
  simp only [bne_self_eq_false, Bool.false_or, silentFn, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at h1
  obtain ⟨⟨⟨hsf, rfl⟩, hpts⟩, hr⟩ := h1
  obtain ⟨_, _, _, _, _, _, hl', hlen, ⟨h2, h3, -⟩, -⟩ := hGT.fn hq hqg
  cases hl.symm.trans hl'
  have hna : noAsm S body = true := by
    cases P; exact fun_noAsm hS hsf hl
  simp only [List.zip_nil_left] at hok hE hag h2 h3 ⊢
  refine silent_eval hO hS hGT hok (fun x V hV => ?_) ?_ hna hE hag (hB.out _ rfl).1 (hB.out _ rfl).2 qs qt (n - 1)
  · rcases ibVarTy_zip (Γ := []) (by simpa using hlen) (by simpa using hV) with hV | ⟨_, hV⟩
    · have := mem_erase_all hV
      rw [h2] at this
      obtain ⟨V', hV', e⟩ := of_mem_erase_all this
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hV'
      rw [e, esubst_nil0, erase_erase]; exact valuesFo_ok (hpts p hp)
    · cases hV
  · rw [erase_erase, h3, esubst_nil0, erase_erase]; exact valuesFo_ok hr

theorem silentInterp_of (hO : O.Sound) (hS : SafeIn S P) (hGT : GTOk P GT) {g : Id}
    (h : silentName (pCs P) (pSs P) (progFuns P) S (pIs P) g = true) : SilentInterp O P GT g := by
  intro X tps Ts U hf qs qt n tps0 tenv xs ys hxy htps
  simp only [silentName, Bool.and_eq_true, List.all_eq_true] at h
  refine tr_interp_body hGT (fun hn q hq hqg f' us ps pts r body hl vs1 vs2 hok hE hB _ => ?_) hf tps0 tenv hxy
    (soleLeaf_asksL hxy).1 (soleLeaf_asksL hxy).2 htps rfl
  obtain ⟨rfl, rfl, hm⟩ := lookup_interpretation_spec hl
  have h1 := h.2 _ hm
  simp only [bne_self_eq_false, Bool.false_or, silentIt, Bool.and_eq_true, List.all_eq_true] at h1
  obtain ⟨⟨hsf, hpts⟩, hr⟩ := h1
  obtain ⟨-, _, _, _, _, _, _, hl', hlen, ⟨h2, h3⟩, -⟩ := hGT.unint hq hqg
  cases hl.symm.trans hl'
  have hna : noAsm S body = true := by
    cases P; exact interp_noAsm hS hsf hl
  refine silent_eval hO hS hGT hok (fun x V hV => ?_) ?_ hna hE tyAgree_nil (hB.out _ rfl).1 (hB.out _ rfl).2 qs qt (n - 1)
  · rcases ibVarTy_zip (Γ := []) hlen (by simpa using hV) with hV | ⟨_, hV⟩
    · have := mem_erase_all hV
      rw [h2] at this
      obtain ⟨V', hV', e⟩ := of_mem_erase_all this
      rw [e]; exact valuesFo_ok (hpts V' hV')
    · cases hV
  · rw [erase_erase, h3]; exact valuesFo_ok hr
end

/-! ## The levels of the fields of sorts, and propositions in them -/

section
variable (C : Id → Nat)

theorem lvlTys_append : ∀ Ts Us : List Ty, lvlTys C (append_types Ts Us) = max (lvlTys C Ts) (lvlTys C Us)
  | [], Us => by simp [append_types, lvlTys]
  | T :: Ts, Us => by simp only [append_types, lvlTys, lvlTys_append Ts Us]; omega

theorem noPropsIn_append : ∀ Ts Us : List Ty, noPropsIn (append_types Ts Us) = (noPropsIn Ts && noPropsIn Us)
  | [], Us => by simp [append_types, noPropsIn]
  | T :: Ts, Us => by simp only [append_types, noPropsIn, noPropsIn_append Ts Us, Bool.and_assoc]

theorem erase_all_append : ∀ Ts Us : List Ty, erase_all (append_types Ts Us) = append_types (erase_all Ts) (erase_all Us)
  | [], Us => by simp [append_types, erase_all]
  | T :: Ts, Us => by simp only [append_types, erase_all, erase_all_append Ts Us]

variable {σ : Id → Option Ty} {m : Nat} (hσ : ∀ x U, σ x = some U → lvlTy C (erase U) ≤ m)
include hσ
mutual
/-- The instance of a type has no more levels of functions than it and what its type parameters stand for. -/
theorem lvl_esubst : ∀ T : Ty, lvlTy C (erase (esubst σ T)) ≤ lvlTy C T + m
  | .TupleType Ts => by simp only [esubst, erase, Inox.Local.tsubst, lvlTy]; exact lvls_esubst Ts
  | .SetType T | .BagType T => by simp only [esubst, erase, Inox.Local.tsubst, lvlTy]; exact lvl_esubst T
  | .RefinementType _ T _ => by simp only [esubst, erase, lvlTy]; exact lvl_esubst T
  | .MapType K V => by
    simp only [esubst, erase, Inox.Local.tsubst, lvlTy]
    have h1 := lvl_esubst K; have h2 := lvl_esubst V; simp only [esubst] at h1 h2; omega
  | .FunctionType Ts U => by
    simp only [esubst, erase, Inox.Local.tsubst, lvlTy]
    have h1 := lvls_esubst Ts; have h2 := lvl_esubst U; simp only [esubst] at h2; omega
  | .ADTType s Ts => by simp only [esubst, erase, Inox.Local.tsubst, lvlTy]; have := lvls_esubst Ts; omega
  | .PiType ps U => by
    simp only [esubst, erase, Inox.Local.tsubst, lvlTy]
    have h1 := lvlps_esubst ps; have h2 := lvl_esubst U; simp only [esubst] at h2; omega
  | .SigmaType ps U => by
    simp only [esubst, erase, Inox.Local.tsubst, lvlTy, tsubsts_append, erase_all_append, lvlTys_append, Inox.Local.tsubsts,
      erase_all, lvlTys]
    have h1 := lvlps_esubst ps; have h2 := lvl_esubst U; simp only [esubst] at h2; omega
  | .TypeParameter x => by
    simp only [esubst, erase, Inox.Local.tsubst]
    cases h : σ x with
    | none => simp [erase, lvlTy]
    | some U => simp only [lvlTy]; have := hσ x U h; omega
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .RoundingModeType | .PropType
  | .BVType _ _ | .FPType _ _ => by simp [esubst, erase, Inox.Local.tsubst, lvlTy]
theorem lvls_esubst : ∀ Ts : List Ty, lvlTys C (erase_all (Inox.Local.tsubsts σ (erase_all Ts))) ≤ lvlTys C Ts + m
  | [] => by simp [erase_all, Inox.Local.tsubsts, lvlTys]
  | T :: Ts => by
    simp only [erase_all, Inox.Local.tsubsts, lvlTys]
    have h1 := lvl_esubst T; have h2 := lvls_esubst Ts; simp only [esubst] at h1; omega
theorem lvlps_esubst : ∀ ps : List Param, lvlTys C (erase_all (Inox.Local.tsubsts σ (erase_params ps))) ≤ lvlPs C ps + m
  | [] => by simp [erase_params, Inox.Local.tsubsts, lvlTys]
  | .Param _ T :: ps => by
    simp only [erase_params, erase_all, Inox.Local.tsubsts, lvlTys, lvlPs]
    have h1 := lvl_esubst T; have h2 := lvlps_esubst ps; simp only [esubst] at h1; omega
end
end

section
variable {σ : Id → Option Ty} (hσ : ∀ x U, σ x = some U → noPropIn (erase U) = true)
include hσ
mutual
/-- The instance of a type without propositions has none, if what its type parameters stand for has none. -/
theorem noProp_esubst : ∀ T : Ty, noPropIn T = true → noPropIn (erase (esubst σ T)) = true
  | .TupleType Ts, h | .ADTType _ Ts, h => by
    simp only [esubst, erase, Inox.Local.tsubst, noPropIn] at h ⊢; exact noProps_esubst Ts h
  | .SetType T, h | .BagType T, h => by simp only [esubst, erase, Inox.Local.tsubst, noPropIn] at h ⊢; exact noProp_esubst T h
  | .RefinementType _ T _, h => by simp only [esubst, erase, noPropIn] at h ⊢; exact noProp_esubst T h
  | .MapType K V, h => by
    simp only [esubst, erase, Inox.Local.tsubst, noPropIn, Bool.and_eq_true] at h ⊢
    exact ⟨noProp_esubst K h.1, noProp_esubst V h.2⟩
  | .FunctionType Ts U, h | .PiType Ts U, h => by simp only [esubst, erase, Inox.Local.tsubst, noPropIn]
  | .SigmaType ps U, h => by
    simp only [noPropIn, Bool.and_eq_true] at h
    simp only [esubst, erase, Inox.Local.tsubst, noPropIn, tsubsts_append, erase_all_append, noPropsIn_append, Inox.Local.tsubsts,
      erase_all, noPropsIn, Bool.and_true, Bool.and_eq_true]
    exact ⟨noPropp_esubst ps h.1, noProp_esubst U h.2⟩
  | .TypeParameter x, _ => by
    simp only [esubst, erase, Inox.Local.tsubst]
    cases h : σ x with
    | none => simp [erase, noPropIn]
    | some U => exact hσ x U h
  | .PropType, h => by simp [noPropIn] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _ | .RoundingModeType, _
  | .BVType _ _, _ | .FPType _ _, _ => by simp [esubst, erase, Inox.Local.tsubst, noPropIn]
theorem noProps_esubst : ∀ Ts : List Ty, noPropsIn Ts = true →
    noPropsIn (erase_all (Inox.Local.tsubsts σ (erase_all Ts))) = true
  | [], _ => by simp [erase_all, Inox.Local.tsubsts, noPropsIn]
  | T :: Ts, h => by
    simp only [erase_all, Inox.Local.tsubsts, noPropsIn, Bool.and_eq_true] at h ⊢
    exact ⟨noProp_esubst T h.1, noProps_esubst Ts h.2⟩
theorem noPropp_esubst : ∀ ps : List Param, noPropInP ps = true →
    noPropsIn (erase_all (Inox.Local.tsubsts σ (erase_params ps))) = true
  | [], _ => by simp [erase_params, Inox.Local.tsubsts, noPropsIn]
  | .Param _ T :: ps, h => by
    simp only [erase_params, erase_all, Inox.Local.tsubsts, noPropsIn, noPropInP, Bool.and_eq_true] at h ⊢
    exact ⟨noProp_esubst T h.1, noPropp_esubst ps h.2⟩
end
end

theorem noPropIn_erase {T : Ty} (h : noPropIn T = true) : noPropIn (erase T) = true := by
  have := noProp_esubst (σ := fun _ => none) (fun _ _ h => by cases h) T h
  rwa [esubst_none, erase_erase] at this

theorem noPropsIn_iff : ∀ {Ts : List Ty}, noPropsIn Ts = true ↔ ∀ T ∈ Ts, noPropIn T = true
  | [] => by simp [noPropsIn]
  | T :: Ts => by simp [noPropsIn, noPropsIn_iff (Ts := Ts)]

theorem noProp_fc {ss : List ADTSort} {S : List Id} {T : Ty} (h : fcTy ss S (fun _ => false) T = true) : noPropIn T = true := by
  refine fcTy_rec (motive := fun T => noPropIn T = true) ?_ ?_ ?_ ?_ ?_ ?_ _ T (Nat.lt_succ_self _) h
  · intro T h; cases T <;> simp_all [shPrim, noPropIn]
  · intro x _; rfl
  · intro Ts h; simpa only [noPropIn] using noPropsIn_iff.2 h
  · intro T h; simpa only [noPropIn] using h
  · intro K V hK hV; simp only [noPropIn, hK, hV, Bool.and_self]
  · intro s Ts _ _ h; simpa only [noPropIn] using noPropsIn_iff.2 h

theorem lookup_zip_mem : ∀ {xs : List Id} {Ts : List Ty} {x : Id} {T : Ty}, (xs.zip Ts).lookup x = some T → T ∈ Ts
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | y :: xs, U :: Ts, x, T, h => by
    simp only [List.zip_cons_cons, List.lookup_cons] at h
    split at h
    · cases h; exact .head _
    · exact .tail _ (lookup_zip_mem h)

section
variable {P : Program} {C : Id → Nat} (h : ∀ c ∈ pCs P, fieldsLow C c = true)
include h

/-- The fields of a constructor of `fieldsLow` at type arguments. -/
theorem ctor_low {s : Id} {tps : List Ty} {c : Id} {Fs : List Ty} (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) :
    ∃ tparams : List Id, ∀ T ∈ erase_all Fs, ∃ T0, noPropIn T0 = true ∧ lvlTy C T0 ≤ C s ∧
      T = erase (esubst (fun x => (tparams.zip tps).lookup x) T0) := by
  unfold ctorTys at hF
  split at hF
  · next c' s' fs s'' tparams inv eq hc hs =>
    split at hF
    · next hh =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hh
      have hF := Option.some.inj hF
      subst hF
      refine ⟨tparams, fun T hT => ?_⟩
      obtain ⟨U, hU, rfl⟩ := of_mem_erase_all hT
      obtain ⟨T0, hT0, rfl⟩ := List.mem_map.1 hU
      have := h _ (lookup_ctor_mem_na hc).2
      simp only [fieldsLow, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
      exact ⟨T0, (this T0 hT0).1, hh.1 ▸ (this T0 hT0).2, rfl⟩
    · cases hF
  · cases hF

theorem fieldLvls_of : FieldLvls C P := by
  intro s tps c Fs hF T hT
  obtain ⟨tparams, hh⟩ := ctor_low h hF
  obtain ⟨T0, -, hl, rfl⟩ := hh T hT
  have := lvl_esubst C (σ := fun x => (tparams.zip tps).lookup x) (m := lvlTys C tps) (fun x U hU => by
    have h1 := lvlTys_mem (C := C) (lookup_zip_mem hU)
    have h2 := lvl_esubst C (σ := fun _ => none) (m := 0) (fun _ _ h => by cases h) U
    rw [esubst_none, erase_erase] at h2; omega) T0
  simp only [lvlTy]; omega

theorem selfTys_noProp : SelfTys P fun T => noPropIn T = true where
  prop := by simp [noPropIn]
  tuple h T hT := noPropsIn_iff.1 (by simpa only [noPropIn] using h) T hT
  set h := by simpa only [noPropIn] using h
  bag h := by simpa only [noPropIn] using h
  map h := by simpa only [noPropIn, Bool.and_eq_true] using h
  adt {s tps c Fs} h' hF T hT := by
    obtain ⟨tparams, hh⟩ := ctor_low h hF
    obtain ⟨T0, hn, -, rfl⟩ := hh T hT
    exact noProp_esubst (fun x U hU => noPropIn_erase (noPropsIn_iff.1 (by simpa only [noPropIn] using h') U (lookup_zip_mem hU))) T0 hn
  refine h := by simpa only [noPropIn] using h
end

/-! ## The ranks -/

/-- What the bodies of the functions and of the interpretations of `GT` assume type checks. -/
structure AsmsTc (P : Program) (GT : List (Callee × List Ty × List Ty × Ty)) : Prop where
  gt : GTOk P GT
  fn : ∀ q ∈ GT, ∀ g, q.1 = .DefinedFun g → ∀ {nm : Id} {tparams ids : List Id} {pts : List Ty} {r : Ty} {body : Expr},
    lookup_fun (progFuns P) g = .Ok (.FunDef nm tparams ids pts r body) →
    ∃ m, partsOk (typedParts P GT (tparams.zip q.2.1) m) (tcE (pCs P) (pSs P) GT (tparams.zip q.2.1)) (ids.zip q.2.2.1) body = true
  it : ∀ q ∈ GT, ∀ f, q.1 = .UninterpretedFun f → ∀ {f' : Id} {us : List Ty}
      {ps : List Id} {pts : List Ty} {r : Ty} {body : Expr},
    lookup_interpretation (pIs P) f (erase_all q.2.1) = .Ok (.Interpretation f' us ps pts r body) →
    ∃ m, partsOk (typedParts P GT [] m) (tcE (pCs P) (pSs P) GT []) (ps.zip q.2.2.1) body = true

/-- What type-checked closures that the semantics admits assume type checks, and is of some rank, with more type instances: what they
assume, and what is assumed of function values. -/
structure AsmsTyped (O : Oracle) (P : Program) (silent : Id → Bool) (r : Id → Nat) : Prop where
  clo : ∀ {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {ps : List Param} {b : Expr} {U : Ty}
    {tys : List TypeBinding} {vs : List Binding}, GTOk P GT → tcE (pCs P) (pSs P) GT σ (paramCtx σ ps ++ Γ) b = some U →
    CtxBound Γ vs (.Lambda ps b) → CtxVA (.admitted O P) P Γ vs → TyAgree σ tys →
    CloAsk (.admitted O P) (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) (erase U)
      (.ClosureV ps b (.Env tys vs)) →
    ∃ GT' k m, AsmsTc P GT' ∧ tcE (pCs P) (pSs P) GT' σ (paramCtx σ ps ++ Γ) b = some U ∧ rankedE silent r P k b = true ∧
      partsOk (typedParts P GT' σ m) (tcE (pCs P) (pSs P) GT' σ) (paramCtx σ ps ++ Γ) b = true ∧
      ∀ x T, ibVarTy Γ x = some T → occurs_free x (.Lambda ps b) = true → noPropIn (erase T) = true
  asms : ∀ {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {p : Expr}, GTOk P GT →
    assumedAt GT σ Γ p = true → ∃ GT' k m, AsmsTc P GT' ∧ (rankParts silent r P k).asm [] p = true ∧
      (typedParts P GT' σ m).asm Γ p = true ∧ ∀ x T, ibVarTy Γ x = some T → occurs_free x p = true → noPropIn (erase T) = true

/-- **A program that passes the check has ranks**, if what it assumes type checks. -/
theorem asmPlan_of_ranked {O : Oracle} {P : Program} (hO : O.Sound) {S : Safe} {r sr : Id → Nat} (h : rankedBy S r sr P = true)
    (hT : AsmsTyped O P (silentName (pCs P) (pSs P) (progFuns P) S (pIs P)) r) :
    AsmPlan O P (AsmsTc P) (fun k GT σ => planParts P GT σ O (silentName (pCs P) (pSs P) (progFuns P) S (pIs P)) r k)
      fun T => noPropIn T = true := by
  simp only [rankedBy, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hS, hf⟩, hi⟩, hc⟩ := h
  rw [List.all_eq_true] at hf hi hc
  exact {
    gt := fun h => h.gt
    prop := fun k _ _ => by cases k <;> rfl
    ctor := fun {k _ _ c g} h hg => by
      have : makeLow (silentName (pCs P) (pSs P) (progFuns P) S (pIs P)) r P k c = true := by cases k <;> exact h
      simp only [makeLow, hg] at this
      cases k <;> exact this
    call := fun {k GT _ g} hGT h => by
      have h : callLow (silentName (pCs P) (pSs P) (progFuns P) S (pIs P)) r k g = true := by cases k <;> exact h
      by_cases hs : silentName (pCs P) (pSs P) (progFuns P) S (pIs P) g = true
      · exact .inl (silentCall_of hO hS hGT.gt hs)
      · simp only [callLow, hs, Bool.false_or, decide_eq_true_eq] at h
        refine .inr ⟨r g, h, fun q hq hqg nm tparams ids pts rt body hl => ?_⟩
        obtain ⟨m, hm⟩ := hGT.fn q hq g hqg hl
        obtain ⟨rfl, hmem⟩ := lookup_fun_mem_na hl
        have := hf _ hmem
        simp only [hs, Bool.false_or] at this
        exact planParts_of (r nm) m body [] _ this hm
    interp := fun {k GT _ g} hGT h => by
      have h : callLow (silentName (pCs P) (pSs P) (progFuns P) S (pIs P)) r k g = true := by cases k <;> exact h
      by_cases hs : silentName (pCs P) (pSs P) (progFuns P) S (pIs P) g = true
      · exact .inl (silentInterp_of hO hS hGT.gt hs)
      · simp only [callLow, hs, Bool.false_or, decide_eq_true_eq] at h
        refine .inr ⟨r g, h, fun q hq hqg f' us ps pts rt body hl => ?_⟩
        obtain ⟨m, hm⟩ := hGT.it q hq g hqg hl
        obtain ⟨rfl, -, hmem⟩ := lookup_interpretation_spec hl
        have := hi _ hmem
        simp only [hs, Bool.false_or] at this
        exact planParts_of (r f') m body [] _ this hm
    lam := fun {k _ _ _ _ _} _ h => by
      cases k with
      | zero => cases h
      | succ k => exact ⟨k, Nat.lt_succ_self k, h⟩
    asm := fun {k _ _ _ _} _ h => by
      cases k with
      | zero => cases h
      | succ k => exact ⟨k, Nat.lt_succ_self k, by simpa only [planParts, decide_eq_true_eq] using h⟩
    self := selfTys_noProp hc
    fo := fun h => noProp_fc h
    clo := fun hGT hU hb hv hag hA => by
      obtain ⟨GT', k, m, hg, hU', hr, hm, hfv⟩ := hT.clo hGT hU hb hv hag hA
      exact ⟨GT', k, hg, hU', planParts_of k m _ [] _ hr hm, hfv⟩
    asms := fun {_ σ Γ p} hGT hp => by
      obtain ⟨GT', k, m, hg, hr, hm, hfv⟩ := hT.asms hGT hp
      refine ⟨GT', k - 1, hg, ?_, hfv⟩
      have := planParts_of (O := O) (P := P) (silent := silentName (pCs P) (pSs P) (progFuns P) S (pIs P))
          (r := r) (GT := GT') (σ := σ) k m (.PropAssume p .UnitLiteral) [] Γ
        (by simp only [partsOk, hr, Bool.and_self]) (by simp only [partsOk, hm, Bool.and_self])
      simp only [partsOk, Bool.and_true] at this
      cases k with
      | zero => cases this
      | succ k => simpa only [planParts, decide_eq_true_eq, Nat.add_sub_cancel] using this }

/-- **What a program that passes the check assumes about function values holds alike of values that give the same results**, if
it type checks. -/
theorem asmsAlike_of_ranked {O : Oracle} {P : Program} (hO : O.Sound) (hR : O.Respects) (hT : O.Answered) (hpp : progPartial P = false)
    {S : Safe} {r sr : Id → Nat} (h : rankedBy S r sr P = true)
    (hA : AsmsTyped O P (silentName (pCs P) (pSs P) (progFuns P) S (pIs P)) r) : AsmsAlike O P := by
  have hc := h
  simp only [rankedBy, Bool.and_eq_true] at hc
  exact asmsAlike_of_plan hO hR hT hpp (fieldLvls_of (List.all_eq_true.1 hc.2)) (asmPlan_of_ranked hO h hA)

end Inox.Joined
