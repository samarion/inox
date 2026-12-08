/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.NoSolution
import Inox.Bridge.Props

/-!
# Solutions of the query where it compares functions by their values

`SolutionQ` is `Solution` where the expressions of the query hold in the reading `QH` of
`Inox/Bridge/Props.lean`, whose equalities of function values compare the integers of the model.
Its expressions are those of the base clauses with the assumptions of the source expressions
marked (`QTy`), so `QH` carries over to the expressions without the marks (`qh_of_q`), and the
assumptions hold (`qh_conds`): the base clauses are then true in the models that agree with a
solution (`base_true_of_solutionQ`).
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Extend
open Inox.Semantics

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

section PropQuery
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- The values `vs` of the free variables `Γ` are a solution of the query `qs` in the reading
`QH`. -/
def SolutionQ (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (qs : List Expr) (vs : List Value) : Prop :=
  List.Forall₂ (HasV D) vs (Γ.map Prod.snd) ∧
    ∃ bs, bind_all (Γ.map Prod.fst) vs = .Ok bs ∧
      ∀ q ∈ qs, ∃ n, QH G O P D S n Γ (Env.Env [] bs) q

/-- A solution is one in the reading `QH`. -/
theorem solutionQ_of {Γ : List (Id × Ty)} {qs : List Expr} {vs : List Value}
    (h : Solution G O P D Γ qs vs) : SolutionQ G O P D S Γ qs vs := by
  obtain ⟨hv, bs, hbs, hq⟩ := h
  exact ⟨hv, bs, hbs, fun q hq' => let ⟨n, hn⟩ := hq q hq'; ⟨n, .bool hn⟩⟩

/-- `QH` and `QF` carry over to the expressions without the marks of the assumptions. -/
theorem qh_of_q {n : Int} {Γ : List (Id × Ty)} {env : Env} {e e' : Expr}
    (h : QTy D S Γ e e') :
    (QH G O P D S n Γ env e → QH G O P D S n Γ env e') ∧
      (QF G O P D S n Γ env e → QF G O P D S n Γ env e') := by
  induction h with
  | leaf => exact ⟨id, id⟩
  | assume _ hq ih =>
    refine ⟨fun hh => ?_, fun hf => ?_⟩
    · cases hh with
      | assume _ h => exact ih.1 h
      | bool h => exact .bool (eval_of_q (.assume ‹_› hq) _ _ h)
    · cases hf with
      | assume _ h => exact ih.2 h
      | bool h => exact .bool (eval_of_q (.assume ‹_› hq) _ _ h)
  | ite hc ha hb _ _ =>
    refine ⟨fun hh => ?_, fun hf => ?_⟩
    · cases hh with
      | bool h => exact .bool (eval_of_q (.ite hc ha hb) _ _ h)
    · cases hf with
      | bool h => exact .bool (eval_of_q (.ite hc ha hb) _ _ h)
  | @and es es' hl hz ih =>
    refine ⟨fun hh => ?_, fun hf => ?_⟩
    · cases hh with
      | and h =>
        refine .and fun e' he' => ?_
        obtain ⟨a, ha⟩ := exists_zip_right hl he'
        exact (ih _ ha).1 (h a (List.of_mem_zip ha).1)
      | bool h => exact .bool (eval_of_q (.and hl hz) _ _ h)
    · cases hf with
      | and he h =>
        obtain ⟨b, hb⟩ := exists_zip_left hl he
        exact .and (List.of_mem_zip hb).2 ((ih _ hb).2 h)
      | bool h => exact .bool (eval_of_q (.and hl hz) _ _ h)
  | @or es es' hl hz ih =>
    refine ⟨fun hh => ?_, fun hf => ?_⟩
    · cases hh with
      | or he h =>
        obtain ⟨b, hb⟩ := exists_zip_left hl he
        exact .or (List.of_mem_zip hb).2 ((ih _ hb).1 h)
      | bool h => exact .bool (eval_of_q (.or hl hz) _ _ h)
    · cases hf with
      | or h =>
        refine .or fun e' he' => ?_
        obtain ⟨a, ha⟩ := exists_zip_right hl he'
        exact (ih _ ha).2 (h a (List.of_mem_zip ha).1)
      | bool h => exact .bool (eval_of_q (.or hl hz) _ _ h)
  | not ha ih =>
    refine ⟨fun hh => ?_, fun hf => ?_⟩
    · cases hh with
      | not h => exact .not (ih.2 h)
      | bool h => exact .bool (eval_of_q (.not ha) _ _ h)
    · cases hf with
      | not h => exact .not (ih.1 h)
      | bool h => exact .bool (eval_of_q (.not ha) _ _ h)

/-- The assumptions of an expression that holds in the reading `QH` are true. -/
theorem qh_conds_lt {n : Int} {Γ : List (Id × Ty)} {env : Env} :
    ∀ (k : Nat) (q : Expr), sizeOf q < k → QH G O P D S n Γ env q →
      ∀ p ∈ condsE q, feval G O P n env p = .Ok (.BoolV true)
  | 0, _, hk, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, q, hk, h, p, hp => by
    cases h with
    | bool h => exact cond_eval q h p hp
    | assume hp0 h =>
      simp only [condsE, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hp0
      · exact qh_conds_lt k _ (by simp at hk; omega) h p hp
    | and h =>
      rename_i es
      simp only [condsE, List.mem_flatMap] at hp
      obtain ⟨⟨e, he⟩, -, hp⟩ := hp
      have : sizeOf e < sizeOf es := List.sizeOf_lt_of_mem he
      exact qh_conds_lt k e (by simp at hk; omega) (h e he) p hp
    | fnEq _ _ _ _ => simp [condsE] at hp
    | not _ => simp [condsE] at hp
    | or _ _ => simp [condsE] at hp
    | impL _ => simp [condsE] at hp
    | impR _ => simp [condsE] at hp

theorem qh_conds {n : Int} {Γ : List (Id × Ty)} {env : Env} {q : Expr}
    (h : QH G O P D S n Γ env q) : ∀ p ∈ condsE q, feval G O P n env p = .Ok (.BoolV true) :=
  qh_conds_lt _ q (Nat.lt_succ_self _) h

/-- The base clauses are true in the models that agree with the calls and with a solution of the
query in the reading `QH`. -/
theorem base_true_of_solutionQ (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hPD : ProgData D P) (hct : ∀ n, CallTy G O P D S n) {Γ : List (Id × Ty)} {qs : List Expr}
    {base : List Term} (hB : BaseFor D S Γ qs base) {bs : List Binding}
    (hE : EnvTy D Γ (Env.Env [] bs))
    (hsol : ∀ q ∈ qs, ∃ n, QH G O P D S n Γ (Env.Env [] bs) q) {M : SmtModel}
    (hw : model_wf M) (hc : ∀ n, CallsOk G O P D S n M) (hV : VarsOk D Γ (Env.Env [] bs) M) :
    ∀ t ∈ base, __smtx_model_eval M (__eo_to_smt t) = .Boolean true := by
  intro t ht
  obtain ⟨q, hq, h⟩ := hB t ht
  obtain ⟨n, hn⟩ := hsol q hq
  rcases h with ⟨q', hqq, htr⟩ | ⟨p, hp, hpt, htr⟩
  · rw [htr, tr_of_q hqq]
    exact qh_sound hO hty hS hPD (hct n) hE hw (hc n) hV ((qh_of_q hqq).1 hn) (hasTy_of_q hqq)
  · rw [htr]
    exact bool_sound hO hty hS hPD (hct n) hE hw (hc n) hV hpt (qh_conds hn p hp)

end PropQuery

end Inox.Bridge
