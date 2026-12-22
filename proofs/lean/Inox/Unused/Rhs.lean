/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Unused.Questions

/-!
# The definition of a question is the same in both programs
-/

namespace Inox.Unused
open Inox.Semantics

variable {C : Reach} {O : Oracle} {P Q : Program} {qa qa' : Question → Bool}

theorem EnvT.of {t u : Ty} {env : Env} (h : EnvT C t env) (hu : RD C (TyOk C (env_types env)) u)
    (hs : ∀ x, occurs_free_type x u = true → occurs_free_type x t = true) : EnvT C u env :=
  ⟨hu, h.2.mono hs⟩

theorem env_vars_bind {env : Env} {x : Id} {v : Value} :
    env_vars (env_bind env x v) = .Binding x v :: env_vars env := by cases env; rfl

theorem EnvTps.tail {x : Id} {t : Ty} {ps : List Param} {env : Env} {v : Value}
    (h : EnvTps C (.Param x t :: ps) env) (hv : RV C v) : EnvTps C ps (env_bind env x v) := by
  have := h.1
  simp only [RDps] at this
  refine ⟨by simpa using this.2, ?_⟩
  rw [env_vars_bind]
  exact h.2.cons hv fun y hy hne => by simp [occurs_free_params, hy, hne]

theorem EnvTps.head {x : Id} {t : Ty} {ps : List Param} {env : Env}
    (h : EnvTps C (.Param x t :: ps) env) : EnvT C t env := by
  have := h.1
  simp only [RDps] at this
  exact ⟨this.1, h.2.mono fun y hy => by simp [occurs_free_params, hy]⟩

theorem EnvTs.head {t : Ty} {ts : List Ty} {env : Env} (h : EnvTs C (t :: ts) env) :
    EnvT C t env := by
  have := h.1
  simp only [RDs] at this
  exact ⟨this.1, h.2.mono fun y hy => by simp [occurs_free_types, hy]⟩

theorem EnvTs.tail {t : Ty} {ts : List Ty} {env : Env} (h : EnvTs C (t :: ts) env) :
    EnvTs C ts env := by
  have := h.1
  simp only [RDs] at this
  exact ⟨this.2, h.2.mono fun y hy => by simp [occurs_free_types, hy]⟩

theorem EnvT.sigma_tail {x : Id} {t to : Ty} {ps : List Param} {env : Env} {v : Value}
    (h : EnvT C (.SigmaType (.Param x t :: ps) to) env) (hv : RV C v) :
    EnvT C (.SigmaType ps to) (env_bind env x v) := by
  have := h.1
  simp only [RD, RDps] at this
  refine ⟨by simpa [RD] using ⟨this.1.2, this.2⟩, ?_⟩
  rw [env_vars_bind]
  refine h.2.cons hv fun y hy hne => ?_
  simp only [occurs_free_type, occurs_free_params, param_ids, mem_id, Bool.or_eq_true,
    Bool.and_eq_true] at hy ⊢
  rcases hy with hy | hy
  · exact .inl (.inr ⟨by simpa using hne, hy⟩)
  · exact .inr ⟨by simpa [hne] using hy.1, hy.2⟩

theorem EnvT.sigma_head {x : Id} {t to : Ty} {ps : List Param} {env : Env}
    (h : EnvT C (.SigmaType (.Param x t :: ps) to) env) : EnvT C t env := by
  have := h.1
  simp only [RD, RDps] at this
  exact h.of this.1.1 fun y hy => by simp [occurs_free_type, occurs_free_params, hy]

theorem RDs_param_types {δ : Id → Prop} : ∀ {ps : List Param}, RDps C δ ps → RDs C δ (param_types ps)
  | [], _ => by rw [param_types, RDs]; trivial
  | .Param _ _ :: _, h => by
    simp only [param_types, RDs, RDps] at h ⊢; exact ⟨h.1, RDs_param_types h.2⟩

section
variable (hO : O.SoundRest) (hA : C.Agree P Q) (hq : SameAnswers C P Q qa qa')
include hO hA hq

open Classical in
theorem rhs_has_type_same_k : ∀ (n : Nat) {env : Env} {v : Value} {t : Ty},
    sizeOf (env_types env) < n → EnvT C t env → RV C v →
    O.rhsWith qa (.has_type P env v t) = O.rhsWith qa' (.has_type Q env v t)
  | 0, _, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, env, v, t, hn, ht, hv => by
    have hd : ∀ {xs : List Value}, (∀ x ∈ xs, RV C x) →
        ((∃ n : Int, decide (distinct_values O P n xs = .Ok true) = true) ↔
          ∃ n : Int, decide (distinct_values O Q n xs = .Ok true) = true) := fun h =>
      exists_congr fun n => by rw [distinct_values_same hO hA h]
    have ht1 := ht.1
    cases t <;> simp only [RD] at ht1
    case TypeParameter x =>
      cases hl : lookup_type (env_types env) x with
      | none =>
        simp only [Oracle.rhsWith]
        split <;> first | rfl | (next h => rw [hl] at h; cases h)
      | some b =>
        obtain ⟨a, u, uenv⟩ := b
        have := lookup_type_sizeOf hl
        have ih := rhs_has_type_same_k n (env := .Env uenv []) (v := v) (t := u)
          (by simp only [env_types]; omega) ⟨(tyOk_some hl).1 ht1, Vars.nil⟩ hv
        have e : ∀ (qa : Question → Bool) (P : Program),
            O.rhsWith qa (.has_type P env v (.TypeParameter x)) =
              O.rhsWith qa (.has_type P (.Env uenv []) v u) := fun qa P => by
          refine Eq.trans ?_ (Oracle.rhs_has_type_eq O qa P (.Env uenv []) v u)
          simp only [Oracle.rhsWith]
          split
          · next h => rw [hl] at h; cases h; rfl
          · next h => rw [hl] at h; cases h
        rw [e, e, ih]
    case TupleType ts =>
      simp only [Oracle.rhsWith]
      split
      · next vs => exact hq.same (.have_types P env vs ts) ⟨rfl, ht1, ht.2⟩
      · rfl
    case SetType t =>
      simp only [Oracle.rhsWith]
      split
      · next vs =>
        rw [hq.same (.all_have_type P env vs t) ⟨rfl, ht1, ht.2⟩]
        exact congrArg (and _) (congrArg (and _) (decide_eq_decide.2 (hd (RV_set.1 hv))))
      · rfl
    case BagType t =>
      simp only [Oracle.rhsWith]
      split
      · next xs =>
        rw [hq.same (.bag_has_type P env xs t) ⟨rfl, ht1, ht.2⟩]
        exact congrArg (and _) (congrArg (and _) (decide_eq_decide.2 (hd (bag_elems_RV (RV_bag.1 hv)))))
      · rfl
    case MapType t u =>
      simp only [Oracle.rhsWith]
      have h1 : EnvT C t env := ht.of ht1.1 fun y hy => by simp [occurs_free_type, hy]
      have h2 : EnvT C u env := ht.of ht1.2 fun y hy => by simp [occurs_free_type, hy]
      split
      · next xs d =>
        rw [hq.same (.map_has_type P env xs t u) ⟨rfl, h1, h2⟩, hq.same (.has_type P env d u) ⟨rfl, h2⟩]
        exact congrArg (and _) (congrArg (and _) (congrArg (and _)
          (decide_eq_decide.2 (hd (map_keys_RV (RV_map.1 hv).1)))))
      · rfl
    case ADTType s args =>
      simp only [Oracle.rhsWith]
      split
      · next c tps vs =>
        obtain ⟨hc, -, hvs⟩ := RV_adt.1 hv
        obtain ⟨e1, h1⟩ := hA.sort s ht1.1
        obtain ⟨e2, h2⟩ := hA.ctor c hc
        have hp : ∀ fs env, EnvTps C fs env → qa (.params_have_types P env vs fs) =
          qa' (.params_have_types Q env vs fs) := fun fs env h =>
            hq.same (.params_have_types P env vs fs) ⟨rfl, h⟩
        have hi : ∀ f, C.fn f ∧ (∀ i, C.fnDom f i → C.ctorDom c i) → (∀ i, C.ctorDom c i → C.sortDom s i) →
            qa (.invariant_holds P f args (env_types env) (.ADTV c tps vs)) =
            qa' (.invariant_holds Q f args (env_types env) (.ADTV c tps vs)) := fun f h h' =>
          hq.same (.invariant_holds P f args _ _)
            ⟨rfl, h.1, ht1.2.dom fun i hi => h' i (h.2 i hi), hv⟩
        obtain ⟨_, cs, ss, _, _, _⟩ := P
        obtain ⟨_, cs', ss', _, _, _⟩ := Q
        simp only [ctors, sorts] at e1 e2 h1 h2
        dsimp only
        rw [← e1, ← e2]
        split
        · next d s2 fields hc' =>
          split
          · next s' tparams inv eq hs' =>
            by_cases hss : s = s2
            · subst hss
              obtain ⟨-, h3, h4⟩ := h1 c d fields (.inl hc')
              rw [hp fields (.Env _ []) ⟨RDps_mono (tyOk_bind ht1.2) fields (h4 _ _ _ _ hs'), Vars.nil⟩]
              cases inv with
              | none => rfl
              | some f => dsimp only; rw [hi f (((h2 _ _ _ hc').2 _ _ _ _ hs').1 f rfl) h3]
            · simp [hss]
          · rfl
        · rfl
      · rfl
    case RefinementType x u p =>
      simp only [Oracle.rhsWith]
      rw [hq.same (.has_type P env v u) ⟨rfl, ht.of ht1.1 fun y hy => by simp [occurs_free_type, hy]⟩,
        hq.same (.holds P (env_bind env x v) p) ⟨rfl, by simpa using ht1.2, by
          rw [env_vars_bind]
          exact ht.2.cons hv fun y hy hne => by simp [occurs_free_type, hy, hne]⟩]
      rfl
    case SigmaType ps to =>
      simp only [Oracle.rhsWith]
      split
      · next vs => exact hq.same (.sigma_has_type P env vs ps to) ⟨rfl, ht⟩
      · rfl
    all_goals simp only [Oracle.rhsWith]

theorem exists_eval_same {e : Expr} {env : Env} (h : EnvR C e env) (n : Int) :
    eval_with O qa P true n env e = eval_with O qa' Q true n env e ∧
      ∀ v, eval_with O qa P true n env e = .Ok v → RV C v :=
  eval_with_same hO hA (fun _ => hq.assumptions) n e env h

omit hO hA hq in
theorem ex2 {α β : Sort _} {p q : α → β → Prop} (h : ∀ a b, p a b ↔ q a b) :
    (∃ a b, p a b) ↔ ∃ a b, q a b := exists_congr fun a => exists_congr fun b => h a b

theorem rhs_holds_same {e : Expr} {env : Env} (h : EnvR C e env) :
    O.rhsWith qa (.holds P env e) = O.rhsWith qa' (.holds Q env e) ∧
    O.rhsWith qa (.fails P env e) = O.rhsWith qa' (.fails Q env e) := by
  simp only [Oracle.rhsWith, decide_eq_decide, Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> refine ex2 fun n v => ?_ <;>
    rw [← (exists_eval_same hO hA hq h n).1] <;> refine and_congr_right fun hv => ?_
  · rw [value_holds_same hq ((exists_eval_same hO hA hq h n).2 v hv)]
  · rw [value_fails_same hq ((exists_eval_same hO hA hq h n).2 v hv)]

omit hO hA hq in
theorem chain_RV {w : Value} : ∀ {vs : List Value} {v : Value}, equiv_chain v vs w = true →
    RV C v → RV C w
  | [], v, h, hv => by
    simp only [equiv_chain, Bool.or_eq_true] at h
    exact h.elim (RV_equiv · hv) fun h => RV_equiv (Inox.Equivalent.eqv_symm h) hv
  | u :: vs, v, h, hv => by
    simp only [equiv_chain, Bool.or_eq_true, Bool.and_eq_true] at h
    exact chain_RV h.2 (h.1.elim (RV_equiv · hv) fun h => RV_equiv (Inox.Equivalent.eqv_symm h) hv)

theorem rhs_assumption_same {e : Expr} {env : Env} (h : EnvR C e env) :
    O.rhsWith qa (.assumption_holds P env e) = O.rhsWith qa' (.assumption_holds Q env e) ∧
    O.rhsWith qa (.assumption_fails P env e) = O.rhsWith qa' (.assumption_fails Q env e) := by
  simp only [Oracle.rhsWith, decide_eq_decide, Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> refine exists_congr fun vs => exists_congr fun env2 => exists_congr fun q =>
      ex2 fun n v => and_congr_right fun hc => ?_ <;>
    have h' := RV_prop'.1 (chain_RV hc (RV_prop'.2 h)) <;>
    rw [← (exists_eval_same hO hA hq h' n).1] <;> refine and_congr_right fun hv => ?_
  · rw [value_holds_same hq ((exists_eval_same hO hA hq h' n).2 v hv)]
  · rw [value_fails_same hq ((exists_eval_same hO hA hq h' n).2 v hv)]

theorem rhs_invariant_same {f : Id} {args : List Ty} {tenv : List TypeBinding} {v : Value}
    (hf : C.fn f) (ht : RDat C (TyOk C tenv) (C.fnDom f) args) (hv : RV C v) :
    O.rhsWith qa (.invariant_holds P f args tenv v) =
      O.rhsWith qa' (.invariant_holds Q f args tenv v) := by
  simp only [Oracle.rhsWith, decide_eq_decide, Bool.and_eq_true, decide_eq_true_eq]
  refine ex2 fun n r => ?_
  have h := call_with_same (g := true) (n := n) (vs := [v]) hO hA (fun _ => hq.assumptions) hf ht
    (by simpa using hv)
  rw [← h.1]
  exact and_congr_right fun hr => by rw [value_holds_same hq (h.2 r hr)]

open Classical in
theorem rhs_ext_equal_same {a b : Value} (ha : RV C a) (hb : RV C b) (hx : C.ext ∨ C.noFunEq) :
    O.rhsWith qa (.ext_equal P a b) = O.rhsWith qa' (.ext_equal Q a b) := by
  have hve : (decide (∃ n : Int, O.value_eq P n a b = .Ok true)) =
      decide (∃ n : Int, O.value_eq Q n a b = .Ok true) :=
    decide_eq_decide.2 (exists_congr fun n => by rw [value_eq_same' hO hA n a b ha hb])
  cases a
  case ClosureV ps body cenv =>
    cases b <;> simp only [Oracle.rhsWith]
    case ClosureV qs body' cenv' =>
      have he := hA.sameEq
      have happ := fun (f : Value) (hf : RV C f) (vs : List Value) (hvs : ∀ v ∈ vs, RV C v) (n : Int) =>
        apply_with_same (g := true) (n := n) hO hA (fun _ => hq.assumptions) hf hvs
      have hty : C.ext → EnvTs C (erase_all (O.resolve_all (env_types cenv) (param_types ps)))
          (.Env [] []) := fun hx => by
        obtain ⟨tys, vars⟩ := cenv
        have h1 := (RV_closure.1 ha).1
        simp only [RE] at h1
        exact ⟨RDs_mono (fun x _ => tyOk_nil x) _ (RDs_erase _ ((RD_resolve hO _ tys).2.1 _
          (Nat.lt_succ_self _) (RDs_param_types (h1.2 hx)))), Vars.nil⟩
      have hn := hA.noFunEq
      have hs := hq.same
      have hun := @SameAnswers.values _ _ _ _ _ hq
      have hext := hq.same
      generalize hP : P = P1 at *
      generalize hQ : Q = Q1 at *
      obtain ⟨p1, p2, p3, p4, eq, p5⟩ := P1
      obtain ⟨q1, q2, q3, q4, eq', q5⟩ := Q1
      simp only [feq] at he hn
      subst he
      cases eq with
      | NoFunctionEquality => rfl
      | ExtensionalEquality =>
        have hx : C.ext := hx.resolve_right fun h => by cases hn h
        dsimp only
        refine decide_eq_decide.2 (forall_congr' fun vs => ?_)
        have h0 : qa (.have_types (.Program p1 p2 p3 p4 .ExtensionalEquality p5) (.Env [] []) vs
              (erase_all (O.resolve_all (env_types cenv) (param_types ps)))) =
            qa' (.have_types (.Program q1 q2 q3 q4 .ExtensionalEquality q5) (.Env [] []) vs
              (erase_all (O.resolve_all (env_types cenv) (param_types ps)))) :=
          hs (.have_types _ _ vs _) ⟨rfl, hty hx⟩
        rw [← h0]
        by_cases hh : qa (.have_types (.Program p1 p2 p3 p4 .ExtensionalEquality p5) (.Env [] []) vs
            (erase_all (O.resolve_all (env_types cenv) (param_types ps)))) = true
        · have hvs : ∀ v ∈ vs, RV C v := hun (r := .have_types _ _ vs _) ⟨rfl, hty hx⟩ hh
          simp only [← fun n => (happ _ ha vs hvs n).1, ← fun n => (happ _ hb vs hvs n).1]
          simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]
          refine or_congr Iff.rfl (or_congr Iff.rfl (exists_congr fun n => exists_congr fun x =>
            exists_congr fun y => and_congr_right fun h => ?_))
          rw [hs (.ext_equal _ x y) ⟨rfl, (happ _ ha vs hvs n).2 x h.1, (happ _ hb vs hvs n).2 y h.2,
            .inl hx⟩]
          rfl
        · simp only [hh, Bool.not_false, Bool.true_or]
  case TupleV xs =>
    cases b <;> simp only [Oracle.rhsWith]
    exact all_ext_equal_same hq hx (RV_tuple.1 ha) (RV_tuple.1 hb)
  case SetV t xs =>
    cases b <;> simp only [Oracle.rhsWith]
    rw [ext_subset_same hq hx (RV_set.1 hb) (RV_set.1 ha),
      ext_subset_same hq hx (RV_set.1 ha) (RV_set.1 hb)]
  case ADTV c tps xs =>
    have h := RV_adt.1 ha
    simp only [Oracle.rhsWith, (sort_equality_same hA h.1).1, decide_eq_true_eq]
    split
    · exact hve
    · split
      · rw [all_ext_equal_same hq hx h.2.2 (RV_adt.1 hb).2.2]
      · rfl
  all_goals
    simp only [Oracle.rhsWith, decide_eq_true_eq]
    exact hve

omit hO hA hq in
/-- The part of an expression in the environment that the expression captures. -/
theorem EnvR.sub {e a : Expr} {env : Env} (h : EnvR C e (Semantics.capture env e))
    (ha : RE C (TyOk C (env_types (Semantics.capture env e))) e → RE C (TyOk C (env_types (Semantics.capture env e))) a)
    (hs : ∀ x, occurs_free x a = true → occurs_free x e = true) : EnvR C a (Semantics.capture env e) :=
  ⟨ha h.1, h.2.mono hs⟩

omit hO hA hq in
theorem forall_params {ps : List Param} {b : Expr} {env : Env} (h : EnvR C (.Forall ps b) env) :
    EnvTps C ps (capture env (.Forall ps (.BooleanLiteral true))) := by
  have h1 := h.1
  simp only [RE] at h1
  have := h.capture (a := .Forall ps (.BooleanLiteral true)) (by simp only [RE]; exact ⟨trivial, h1.2⟩)
    fun x hx => by
      simp only [occurs_free, Bool.and_false, Bool.or_false] at hx
      simp [occurs_free, hx]
  have h2 := this.1
  simp only [RE] at h2
  exact ⟨h2.2, this.2.mono fun x hx => by simp [occurs_free, hx]⟩

omit hO hA hq in
theorem forall_body {ps : List Param} {b : Expr} {tys : List TypeBinding} {vars bs : List Binding}
    {vs : List Value} (h : EnvR C (.Forall ps b) (.Env tys vars))
    (hb : bind_all (param_ids ps) vs = .Ok bs) (hv : ∀ v ∈ vs, RV C v) :
    EnvR C b (.Env tys (append_env bs vars)) := by
  have h1 := h.1
  simp only [RE] at h1
  exact ⟨h1.1, Vars.bind hb hv h.2 fun y hy hm => by simp [occurs_free, hy, hm]⟩

set_option maxHeartbeats 1000000 in
open Classical in
theorem rhs_prop_same {e : Expr} {env : Env} (h : EnvR C e env) :
    O.rhsWith qa (.prop_holds P env e) = O.rhsWith qa' (.prop_holds Q env e) ∧
    O.rhsWith qa (.prop_fails P env e) = O.rhsWith qa' (.prop_fails Q env e) := by
  have hc : EnvR C e (capture env e) := h.capture h.1 fun _ => id
  have hh : ∀ a, EnvR C a (capture env e) →
      qa (.holds P (capture env e) a) = qa' (.holds Q (capture env e) a) ∧
      qa (.fails P (capture env e) a) = qa' (.fails Q (capture env e) a) := fun a ha =>
    ⟨hq.same (.holds P _ a) ⟨rfl, ha⟩, hq.same (.fails P _ a) ⟨rfl, ha⟩⟩
  have hev := fun a (ha : EnvR C a (capture env e)) => exists_eval_same hO hA hq ha
  cases e <;> try exact ⟨rfl, rfl⟩
  case Forall ps b =>
    have hp : ∀ vs, qa (.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps) =
        qa' (.params_have_types Q (capture env (.Forall ps (.BooleanLiteral true))) vs ps) :=
      fun vs => hq.same (.params_have_types P _ vs ps) ⟨rfl, forall_params h⟩
    have hv : ∀ vs, qa (.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps) =
        true → ∀ v ∈ vs, RV C v := fun vs =>
      hq.values (r := .params_have_types P _ vs ps) ⟨rfl, forall_params h⟩
    simp only [Oracle.rhsWith, ← hp]
    clear hh hev hp
    revert hc
    generalize capture env (.Forall ps b) = cenv
    intro hc
    obtain ⟨tys, vars⟩ := cenv
    constructor
    · refine decide_eq_decide.2 (forall_congr' fun vs => forall_congr' fun n => forall_congr' fun r => ?_)
      by_cases ht : qa (.params_have_types P (capture env (.Forall ps (.BooleanLiteral true))) vs ps) = true
      · rw [ht]
        dsimp only
        split
        · next bs hb =>
          have hb' := forall_body hc hb (hv vs ht)
          have hev := exists_eval_same hO hA hq hb'
          have hho : qa (.holds P (.Env tys (append_env bs vars)) b) =
            qa' (.holds Q (.Env tys (append_env bs vars)) b) := hq.same (.holds P _ b) ⟨rfl, hb'⟩
          have hf := hA.sameTypes
          simp only [← (hev _).1, ← hho]
          have h1 : (!decide (eval_with O qa P true n (.Env tys (append_env bs vars)) b = .Ok r) ||
                value_holds_with O qa P r) =
              (!decide (eval_with O qa P true n (.Env tys (append_env bs vars)) b = .Ok r) ||
                value_holds_with O qa' Q r) := by
            by_cases he : eval_with O qa P true n (.Env tys (append_env bs vars)) b = .Ok r
            · rw [value_holds_same hq ((hev n).2 r he)]
            · simp only [he, decide_false, Bool.not_false, Bool.true_or]
          rw [h1]
          generalize eval_with O qa P true = ev
          generalize qa (.holds P (.Env tys (append_env bs vars)) b) = ho
          clear h1 hho hev hq hA hv ht
          obtain ⟨_, _, _, _, _, ft⟩ := P
          obtain ⟨_, _, _, _, _, ft'⟩ := Q
          simp only [ftypes] at hf
          subst hf
          cases ft <;> rfl
        · rfl
      · simp only [ht, Bool.not_false, Bool.true_or]
    · refine decide_eq_decide.2 (exists_congr fun vs => ?_)
      simp only [Bool.and_eq_true]
      refine and_congr_right fun ht => ?_
      split
      · next bs hb =>
        rw [hq.same (.fails P (.Env tys (append_env bs vars)) b) ⟨rfl, forall_body hc hb (hv vs ht)⟩]
        rfl
      · rfl
  case PropAnd es =>
    have := prop_lists_same (O := O) hq (es := es) fun a ha => hc.sub (fun h => by
      simp only [RE] at h; exact REs_iff.1 h a ha) fun x hx => Local.occurs_exprs_mem ha hx
    simp only [Oracle.rhsWith]
    exact ⟨this.1, this.2.2.1⟩
  case PropOr es =>
    have := prop_lists_same (O := O) hq (es := es) fun a ha => hc.sub (fun h => by
      simp only [RE] at h; exact REs_iff.1 h a ha) fun x hx => Local.occurs_exprs_mem ha hx
    simp only [Oracle.rhsWith]
    exact ⟨this.2.1, this.2.2.2⟩
  case PropNot a =>
    have ha := hh a (hc.sub (fun h => by simpa only [RE] using h) fun x hx => hx)
    simp only [Oracle.rhsWith]
    exact ⟨ha.2, ha.1⟩
  case PropImplies a b =>
    have ha := hh a (hc.sub (fun h => by simp only [RE] at h; exact h.1)
      fun x hx => by simp [occurs_free, hx])
    have hb := hh b (hc.sub (fun h => by simp only [RE] at h; exact h.2)
      fun x hx => by simp [occurs_free, hx])
    simp only [Oracle.rhsWith, ha, hb, and_self]
  case PropEquals a b =>
    have ha := hh a (hc.sub (fun h => by simp only [RE] at h; exact h.1)
      fun x hx => by simp [occurs_free, hx])
    have hb := hh b (hc.sub (fun h => by simp only [RE] at h; exact h.2)
      fun x hx => by simp [occurs_free, hx])
    simp only [Oracle.rhsWith, ha, hb, and_self]
  case PropIf c a b =>
    have h1 := hh c (hc.sub (fun h => by simp only [RE] at h; exact h.1)
      fun x hx => by simp [occurs_free, hx])
    have ha := hh a (hc.sub (fun h => by simp only [RE] at h; exact h.2.1)
      fun x hx => by simp [occurs_free, hx])
    have hb := hh b (hc.sub (fun h => by simp only [RE] at h; exact h.2.2)
      fun x hx => by simp [occurs_free, hx])
    simp only [Oracle.rhsWith, h1, ha, hb, and_self]
  all_goals
    rename_i a b
    have hx := hc.1
    simp only [RE] at hx
    have ha := hev a (hc.sub (fun h => by simp only [RE] at h; exact h.1)
      fun x hx => by simp [occurs_free, hx])
    have hb := hev b (hc.sub (fun h => by simp only [RE] at h; exact h.2.1)
      fun x hx => by simp [occurs_free, hx])
    simp only [Oracle.rhsWith, ← (ha _).1, ← (hb _).1, Bool.and_eq_true, decide_eq_true_eq]
  case ExtEquals =>
    have key : ∀ n v w, eval_with O qa P true n (capture env (.ExtEquals a b)) a = .Ok v ∧
        eval_with O qa P true n (capture env (.ExtEquals a b)) b = .Ok w →
        qa (.ext_equal P v w) = qa' (.ext_equal Q v w) := fun n v w h =>
      hq.same (.ext_equal P v w) ⟨rfl, (ha n).2 v h.1, (hb n).2 w h.2, hx.2.2⟩
    constructor <;> refine decide_eq_decide.2 (exists_congr fun n => exists_congr fun v =>
      exists_congr fun w => and_congr_right fun h => ?_) <;> rw [key n v w h]
  case ExtElementOfSet =>
    have key : ∀ n v t xs, eval_with O qa P true n (capture env (.ExtElementOfSet a b)) a = .Ok v ∧
        eval_with O qa P true n (capture env (.ExtElementOfSet a b)) b = .Ok (.SetV t xs) →
        ext_member_with O qa P xs v = ext_member_with O qa' Q xs v := fun n v t xs h =>
      ext_member_same hq hx.2.2 ((ha n).2 v h.1) (RV_set.1 ((hb n).2 _ h.2))
    constructor <;> refine decide_eq_decide.2 (exists_congr fun n => exists_congr fun v =>
      exists_congr fun t => exists_congr fun xs => and_congr_right fun h => ?_) <;>
      rw [key n v t xs h]
  case ExtSubsetOf =>
    have key : ∀ n t xs u ys,
        eval_with O qa P true n (capture env (.ExtSubsetOf a b)) a = .Ok (.SetV t xs) ∧
        eval_with O qa P true n (capture env (.ExtSubsetOf a b)) b = .Ok (.SetV u ys) →
        ext_subset_with O qa P xs ys = ext_subset_with O qa' Q xs ys := fun n t xs u ys h =>
      ext_subset_same hq hx.2.2 (RV_set.1 ((hb n).2 _ h.2)) (RV_set.1 ((ha n).2 _ h.1))
    constructor <;> refine decide_eq_decide.2 (exists_congr fun n => exists_congr fun t =>
      exists_congr fun xs => exists_congr fun u => exists_congr fun ys =>
        and_congr_right fun h => ?_) <;> rw [key n t xs u ys h]

/-- **The definition of a question is the same in both programs**, if it and the values whose type
it asks only reach shared definitions, and the answers that it consults are the same. -/
theorem rhs_same {q : Question} (h : Reached C P q) (hv : ValuesR C q) :
    O.rhsWith qa q = O.rhsWith qa' (onProg Q q) := by
  cases q <;> simp only [Reached, ValuesR] at h hv <;> obtain ⟨rfl, h⟩ := h <;> simp only [onProg]
  case has_type => exact rhs_has_type_same_k hO hA hq _ (Nat.lt_succ_self _) h hv
  case holds => exact (rhs_holds_same hO hA hq h).1
  case fails => exact (rhs_holds_same hO hA hq h).2
  case invariant_holds => exact rhs_invariant_same hO hA hq h.1 h.2.1 h.2.2
  case assumption_holds => exact (rhs_assumption_same hO hA hq h).1
  case assumption_fails => exact (rhs_assumption_same hO hA hq h).2
  case prop_holds => exact (rhs_prop_same hO hA hq h).1
  case prop_fails => exact (rhs_prop_same hO hA hq h).2
  case ext_equal => exact rhs_ext_equal_same hO hA hq h.1 h.2.1 h.2.2
  case sigma_has_type P env vs ps to =>
    cases ps with
    | nil =>
      simp only [Oracle.rhsWith]
      split
      · next v =>
        refine hq.same (.has_type P env v to) ⟨rfl, h.of ?_ fun y hy => ?_⟩
        · have := h.1; simp only [RD] at this; exact this.2
        · simp [occurs_free_type, occurs_free_params, param_ids, mem_id, hy]
      · rfl
    | cons p ps =>
      obtain ⟨x, t⟩ := p
      simp only [Oracle.rhsWith]
      split
      · next v vs =>
        rw [hq.same (.has_type P env v t) ⟨rfl, h.sigma_head⟩,
          hq.same (.sigma_has_type P _ vs ps to) ⟨rfl, h.sigma_tail (hv v List.mem_cons_self)⟩]
        rfl
      · rfl
  case have_types P env vs ts =>
    cases vs <;> cases ts <;> simp only [Oracle.rhsWith]
    next v vs t ts =>
    rw [hq.same (.has_type P env v t) ⟨rfl, h.head⟩, hq.same (.have_types P env vs ts) ⟨rfl, h.tail⟩]
    rfl
  case params_have_types P env vs ps =>
    cases vs <;> cases ps <;> simp only [Oracle.rhsWith]
    next v vs p ps =>
    obtain ⟨x, t⟩ := p
    dsimp only
    rw [hq.same (.has_type P env v t) ⟨rfl, h.head⟩,
      hq.same (.params_have_types P _ vs ps) ⟨rfl, h.tail (hv v List.mem_cons_self)⟩]
    rfl
  case all_have_type P env vs t =>
    cases vs <;> simp only [Oracle.rhsWith]
    next v vs =>
    rw [hq.same (.has_type P env v t) ⟨rfl, h⟩, hq.same (.all_have_type P env vs t) ⟨rfl, h⟩]
    rfl
  case bag_has_type P env xs t =>
    cases xs <;> simp only [Oracle.rhsWith]
    next x xs =>
    obtain ⟨v, n⟩ := x
    dsimp only
    rw [hq.same (.has_type P env v t) ⟨rfl, h⟩, hq.same (.bag_has_type P env xs t) ⟨rfl, h⟩]
    rfl
  case map_has_type P env xs t u =>
    cases xs <;> simp only [Oracle.rhsWith]
    next x xs =>
    obtain ⟨k, v⟩ := x
    dsimp only
    rw [hq.same (.has_type P env k t) ⟨rfl, h.1⟩, hq.same (.has_type P env v u) ⟨rfl, h.2⟩,
      hq.same (.map_has_type P env xs t u) ⟨rfl, h⟩]
    rfl

end

end Inox.Unused
