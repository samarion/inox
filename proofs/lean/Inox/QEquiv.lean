/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.DetClass
import Inox.Classes
import Inox.Guarded

/-!
# Equivalent questions have the same definitions

Two questions are equivalent (`QE`) where they ask the same of equivalent values, in environments
that give equivalent values to the variables that their expressions and types read, as the
equivalence of values (`equiv_value`) relates closures and propositions. Under answers that
answer equivalent questions alike, their definitions give the same answer (`rhs_respects`), so
determination never answers two equivalent questions differently (`Oracle.Det.agree_qe`).
-/

namespace Inox.QEquiv

open Inox.Semantics Inox.Equivalent Inox.Classes

variable {O : Oracle}

/-! ## Evaluation with answers is evaluation with an oracle -/

set_option smartUnfolding false in
theorem eval_with_withAnswers (qa : Question → Bool) :
    eval_with (O.withAnswers qa) = eval_with O := by
  with_unfolding_all rfl

set_option smartUnfolding false in
theorem apply_with_withAnswers (qa : Question → Bool) :
    apply_with (O.withAnswers qa) = apply_with O := by
  with_unfolding_all rfl

set_option smartUnfolding false in
theorem call_with_withAnswers (qa : Question → Bool) :
    call_with (O.withAnswers qa) = call_with O := by
  with_unfolding_all rfl

/-- Evaluation with the answers `qa` is evaluation with the oracle of these answers. -/
theorem eval_with_eq (qa : Question → Bool) : eval_with O qa = eval (O.withAnswers qa) := by
  rw [← eval_with_withAnswers qa, ← eval_with_answer_eq, Oracle.answer_withAnswers]

theorem apply_with_eq (qa : Question → Bool) : apply_with O qa = apply (O.withAnswers qa) := by
  rw [← apply_with_withAnswers qa, ← apply_with_answer_eq, Oracle.answer_withAnswers]

theorem call_with_eq (qa : Question → Bool) : call_with O qa = call (O.withAnswers qa) := by
  rw [← call_with_withAnswers qa, ← call_with_answer_eq, Oracle.answer_withAnswers]

/-- The oracle of answers that decide the assumptions of equivalent propositions alike answers alike
on equivalent values, where the oracle does. -/
theorem respects_withAnswers (hR : O.Respects) {qa : Question → Bool}
    (hq : ∀ P env p env2 q, equiv_value (.PropV p env) (.PropV q env2) = true →
      qa (.assumption_holds P env p) = qa (.assumption_holds P env2 q) ∧
        qa (.assumption_fails P env p) = qa (.assumption_fails P env2 q)) :
    (O.withAnswers qa).Respects := by
  refine ⟨hR.value_eq, hR.set_contains, hR.subset, hR.bag_get, hR.map_get, fun P env p env2 q => ?_⟩
  simp only [respects_assumption, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
    decide_eq_true_eq]
  by_cases h : equiv_value (.PropV p env) (.PropV q env2) = true
  · exact .inr (hq P env p env2 q h)
  · exact .inl (by simpa using h)

/-! ## Matching types erase alike -/

section
variable (hO : O.SoundRest) (tys : List TypeBinding)

/-- Two types erase alike, before and after resolution. -/
def EP (O : Oracle) (tys : List TypeBinding) (t u : Ty) : Prop := erase t = erase u ∧ erase (O.resolve tys t) = erase (O.resolve tys u)

include hO

theorem ep_types : ∀ (ts us : List Ty) (rho ps : List IdPair),
    (∀ t ∈ ts, ∀ rho u ps, pair_type rho t u = some ps → EP O tys t u) →
    pair_types rho ts us = some ps →
    erase_all ts = erase_all us ∧
      erase_all (O.resolve_all tys ts) = erase_all (O.resolve_all tys us)
  | [], [], _, _, _, _ => ⟨rfl, rfl⟩
  | [], _ :: _, _, _, _, h => by simp [pair_types] at h
  | _ :: _, [], _, _, _, h => by simp [pair_types] at h
  | t :: ts, u :: us, rho, ps, ih, h => by
    simp only [pair_types] at h
    obtain ⟨xs, ys, h1, h2, -⟩ := join_some h
    have e1 := ih t List.mem_cons_self rho u xs h1
    have e2 := ep_types ts us rho ys (fun a ha => ih a (List.mem_cons_of_mem _ ha)) h2
    rw [hO.resolve_all tys (t :: ts), hO.resolve_all tys (u :: us)]
    simp only [erase_all]
    exact ⟨by rw [e1.1, e2.1], by rw [e1.2, e2.2]⟩

theorem ep_params : ∀ (ps qs : List Param) (rho xs : List IdPair),
    (∀ x t, Param.Param x t ∈ ps → ∀ rho u ps, pair_type rho t u = some ps → EP O tys t u) →
    pair_params rho ps qs = some xs →
    erase_params ps = erase_params qs ∧
      erase_params (O.resolve_params tys ps) = erase_params (O.resolve_params tys qs)
  | [], [], _, _, _, _ => ⟨rfl, rfl⟩
  | [], _ :: _, _, _, _, h => by simp [pair_params] at h
  | .Param _ _ :: _, [], _, _, _, h => by simp [pair_params] at h
  | .Param x t :: ps, .Param y u :: qs, rho, xs, ih, h => by
    simp only [pair_params] at h
    obtain ⟨as, bs, h1, h2, -⟩ := join_some h
    have e1 := ih x t List.mem_cons_self rho u as h1
    have e2 := ep_params ps qs _ bs (fun a b ha => ih a b (List.mem_cons_of_mem _ ha)) h2
    rw [hO.resolve_params tys (.Param x t :: ps), hO.resolve_params tys (.Param y u :: qs)]
    simp only [erase_params]
    exact ⟨by rw [e1.1, e2.1], by rw [e1.2, e2.2]⟩

theorem ep_all : ∀ s : Nat, ∀ t : Ty, sizeOf t < s →
    ∀ rho u ps, pair_type rho t u = some ps → EP O tys t u := by
  intro s
  induction s with
  | zero => intro t hs; omega
  | succ s ih =>
    intro t hs rho u ps h
    have ihl : ∀ ts : List Ty, sizeOf ts < s + 1 → ∀ t ∈ ts, ∀ rho u ps,
        pair_type rho t u = some ps → EP O tys t u :=
      fun ts hts a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega)
    have ihp : ∀ qs : List Param, sizeOf qs < s + 1 → ∀ x t, Param.Param x t ∈ qs →
        ∀ rho u ps, pair_type rho t u = some ps → EP O tys t u :=
      fun qs hqs x a ha => ih a (by have := param_size ha; omega)
    have hs' := hs
    cases t <;> cases u <;> simp only [pair_type, reduceCtorEq] at h
    all_goals simp only [EP]
    all_goals first
      | exact ⟨rfl, rfl⟩
      | exact ⟨trivial, trivial⟩
      | skip
    case TypeParameter.TypeParameter a b =>
      obtain ⟨hab, -⟩ := pairs_if_some h; simp only [decide_eq_true_eq] at hab; subst hab
      exact ⟨rfl, rfl⟩
    case BVType.BVType a b c d =>
      obtain ⟨_, _, h1, h2, -⟩ := join_some h
      obtain ⟨e1, -⟩ := pairs_if_some h1; obtain ⟨e2, -⟩ := pairs_if_some h2
      simp only [decide_eq_true_eq] at e1 e2; subst e1; subst e2; exact ⟨rfl, rfl⟩
    case FPType.FPType a b c d =>
      obtain ⟨_, _, h1, h2, -⟩ := join_some h
      obtain ⟨e1, -⟩ := pairs_if_some h1; obtain ⟨e2, -⟩ := pairs_if_some h2
      simp only [decide_eq_true_eq] at e1 e2; subst e1; subst e2; exact ⟨rfl, rfl⟩
    case ADTType.ADTType a ts b us =>
      obtain ⟨_, _, h1, h2, -⟩ := join_some h
      obtain ⟨_, _, h3, -, -⟩ := join_some h2
      obtain ⟨e1, -⟩ := pairs_if_some h1; obtain ⟨e2, -⟩ := pairs_if_some h3
      simp only [decide_eq_true_eq] at e1 e2; subst e1; subst e2; exact ⟨rfl, rfl⟩
    case TupleType.TupleType ts us =>
      have e := ep_types hO tys ts us rho ps (ihl ts (by simp at hs'; omega)) h
      simp only [hO.resolve tys (.TupleType ts), hO.resolve tys (.TupleType us), erase]
      exact ⟨by rw [e.1], by rw [e.2]⟩
    case SetType a b =>
      have e := ih a (by simp at hs'; omega) rho b ps h
      simp only [hO.resolve tys (.SetType a), hO.resolve tys (.SetType b), erase]
      exact ⟨by rw [e.1], by rw [e.2]⟩
    case BagType a b =>
      have e := ih a (by simp at hs'; omega) rho b ps h
      simp only [hO.resolve tys (.BagType a), hO.resolve tys (.BagType b), erase]
      exact ⟨by rw [e.1], by rw [e.2]⟩
    case MapType.MapType a c b d =>
      obtain ⟨_, _, h1, h2, -⟩ := join_some h
      have e1 := ih a (by simp at hs'; omega) rho b _ h1
      have e2 := ih c (by simp at hs'; omega) rho d _ h2
      simp only [hO.resolve tys (.MapType a c), hO.resolve tys (.MapType b d), erase]
      exact ⟨by rw [e1.1, e2.1], by rw [e1.2, e2.2]⟩
    case FunctionType.FunctionType ts a us b =>
      obtain ⟨_, _, h1, h2, -⟩ := join_some h
      have e1 := ep_types hO tys ts us rho _ (ihl ts (by simp at hs'; omega)) h1
      have e2 := ih a (by simp at hs'; omega) rho b _ h2
      simp only [hO.resolve tys (.FunctionType ts a), hO.resolve tys (.FunctionType us b), erase]
      exact ⟨by rw [e1.1, e2.1], by rw [e1.2, e2.2]⟩
    case RefinementType.RefinementType x a p y b q =>
      obtain ⟨_, _, h1, -, -⟩ := join_some h
      have e := ih a (by simp at hs'; omega) rho b _ h1
      simp only [hO.resolve tys (.RefinementType x a p), hO.resolve tys (.RefinementType y b q),
        erase]
      exact e
    case PiType.PiType ps1 a ps2 b =>
      obtain ⟨_, _, h1, h2, -⟩ := join_some h
      have e1 := ep_params hO tys ps1 ps2 rho _ (ihp ps1 (by simp at hs'; omega)) h1
      have e2 := ih a (by simp at hs'; omega) _ b _ h2
      simp only [hO.resolve tys (.PiType ps1 a), hO.resolve tys (.PiType ps2 b), erase]
      exact ⟨by rw [e1.1, e2.1], by rw [e1.2, e2.2]⟩
    case SigmaType.SigmaType ps1 a ps2 b =>
      obtain ⟨_, _, h1, h2, -⟩ := join_some h
      have e1 := ep_params hO tys ps1 ps2 rho _ (ihp ps1 (by simp at hs'; omega)) h1
      have e2 := ih a (by simp at hs'; omega) _ b _ h2
      simp only [hO.resolve tys (.SigmaType ps1 a), hO.resolve tys (.SigmaType ps2 b), erase]
      exact ⟨by rw [e1.1, e2.1], by rw [e1.2, e2.2]⟩

theorem ep_type {rho ps : List IdPair} {t u : Ty} (h : pair_type rho t u = some ps) :
    EP O tys t u :=
  ep_all hO tys _ t (Nat.lt_succ_self _) rho u ps h

theorem ep_types' {rho ps : List IdPair} {ts us : List Ty} (h : pair_types rho ts us = some ps) :
    erase_all ts = erase_all us ∧
      erase_all (O.resolve_all tys ts) = erase_all (O.resolve_all tys us) :=
  ep_types hO tys ts us rho ps (fun _ _ _ _ _ h => ep_type hO tys h) h

theorem ep_params' {rho xs : List IdPair} {ps qs : List Param}
    (h : pair_params rho ps qs = some xs) :
    erase_params ps = erase_params qs ∧
      erase_params (O.resolve_params tys ps) = erase_params (O.resolve_params tys qs) :=
  ep_params hO tys ps qs rho xs (fun _ _ _ _ _ _ h => ep_type hO tys h) h
end

/-! ## Erased types read no variable -/

/-- A type that matches itself under any pairing, pairing no free variable. -/
def Closed (t : Ty) : Prop := ∀ rho, pair_type rho t t = some []

theorem closed_list : ∀ (ts : List Ty), (∀ t ∈ ts, Closed t) →
    ∀ rho, pair_types rho ts ts = some []
  | [], _, _ => by simp [pair_types]
  | t :: ts, h, rho => by
    simp only [pair_types, h t List.mem_cons_self rho,
      closed_list ts (fun a ha => h a (List.mem_cons_of_mem _ ha)) rho, join_some_some,
      List.append_nil]

theorem mem_erase_all : ∀ {ts : List Ty} {t : Ty}, t ∈ erase_all ts → ∃ a ∈ ts, t = erase a
  | [], _, h => by simp [erase_all] at h
  | a :: ts, t, h => by
    simp only [erase_all, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a, List.mem_cons_self, rfl⟩
    · obtain ⟨b, hb, rfl⟩ := mem_erase_all h; exact ⟨b, List.mem_cons_of_mem _ hb, rfl⟩

theorem mem_erase_params : ∀ {ps : List Param} {t : Ty}, t ∈ erase_params ps →
    ∃ x a, Param.Param x a ∈ ps ∧ t = erase a
  | [], _, h => by simp [erase_params] at h
  | .Param x a :: ps, t, h => by
    simp only [erase_params, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨x, a, List.mem_cons_self, rfl⟩
    · obtain ⟨y, b, hb, rfl⟩ := mem_erase_params h
      exact ⟨y, b, List.mem_cons_of_mem _ hb, rfl⟩

theorem mem_append_types : ∀ {xs ys : List Ty} {t : Ty}, t ∈ append_types xs ys → t ∈ xs ∨ t ∈ ys
  | [], ys, t, h => by simp only [append_types] at h; exact .inr h
  | a :: xs, ys, t, h => by
    simp only [append_types, List.mem_cons] at h
    rcases h with rfl | h
    · exact .inl List.mem_cons_self
    · rcases mem_append_types h with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · exact .inr h

theorem closed_erase_k : ∀ s : Nat, ∀ t : Ty, sizeOf t < s → Closed (erase t) := by
  intro s
  induction s with
  | zero => intro t hs; omega
  | succ s ih =>
    intro t hs
    have hall : ∀ ts : List Ty, sizeOf ts < s + 1 → ∀ t ∈ erase_all ts, Closed t :=
      fun ts hts t ht => by
        obtain ⟨a, ha, rfl⟩ := mem_erase_all ht
        exact ih a (by have := List.sizeOf_lt_of_mem ha; omega)
    have hpar : ∀ ps : List Param, sizeOf ps < s + 1 → ∀ t ∈ erase_params ps, Closed t :=
      fun ps hps t ht => by
        obtain ⟨x, a, ha, rfl⟩ := mem_erase_params ht
        exact ih a (by have := param_size ha; omega)
    intro rho
    cases t <;> simp only [erase] <;> (try simp at hs)
    all_goals first
      | (simp [pair_type, pairs_if]; done)
      | skip
    case TupleType ts => simp only [pair_type]; exact closed_list _ (hall ts (by omega)) rho
    case SetType a => simp only [pair_type]; exact ih a (by omega) rho
    case BagType a => simp only [pair_type]; exact ih a (by omega) rho
    case MapType a b =>
      simp only [pair_type, ih a (by omega) rho, ih b (by omega) rho, join_some_some,
        List.append_nil]
    case FunctionType ts a =>
      simp only [pair_type, closed_list _ (hall ts (by omega)) rho, ih a (by omega) rho,
        join_some_some, List.append_nil]
    case ADTType n ts =>
      simp only [pair_type, closed_list _ (hall ts (by omega)) rho, pairs_if, decide_true,
        dite_true, join_some_some, List.append_nil]
    case RefinementType x a p => exact ih a (by omega) rho
    case PiType ps a =>
      simp only [pair_type, closed_list _ (hpar ps (by omega)) rho, ih a (by omega) rho,
        join_some_some, List.append_nil]
    case SigmaType ps a =>
      simp only [pair_type]
      refine closed_list _ (fun t ht => ?_) rho
      rcases mem_append_types ht with h | h
      · exact hpar ps (by omega) t h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        subst h; exact ih a (by omega)

theorem closed_erase (t : Ty) : Closed (erase t) := closed_erase_k _ t (Nat.lt_succ_self _)

theorem closed_erase_all (ts : List Ty) (rho : List IdPair) :
    pair_types rho (erase_all ts) (erase_all ts) = some [] :=
  closed_list _ (fun t ht => by obtain ⟨a, -, rfl⟩ := mem_erase_all ht; exact closed_erase a) rho

theorem closed_erase_params (ps : List Param) (rho : List IdPair) :
    pair_types rho (erase_params ps) (erase_params ps) = some [] :=
  closed_list _ (fun t ht => by
    obtain ⟨_, a, -, rfl⟩ := mem_erase_params ht; exact closed_erase a) rho

/-! ## Equivalent questions -/

/-- Environments of the same types whose variables have equivalent values where the match `m` of
expressions or types pairs them, under some pairing `rho` of their bound variables. -/
def EnvM (m : List IdPair → Option (List IdPair)) (e1 e2 : Env) : Prop :=
  ∃ tys v1 v2 rho, e1 = .Env tys v1 ∧ e2 = .Env tys v2 ∧ G rho v1 v2 (m rho)

/-- Environments of the same types, where the match `m` of types succeeds under some pairing of
their bound variables: the shape of a value at a type reads no variable. -/
def SEnv (m : List IdPair → Option (List IdPair)) (e1 e2 : Env) : Prop :=
  ∃ tys v1 v2 rho ps, e1 = .Env tys v1 ∧ e2 = .Env tys v2 ∧ m rho = some ps

/-- Two questions that ask the same of equivalent values, in environments that give equivalent
values to the variables that their types and expressions read. -/
inductive QE : Question → Question → Prop where
  | has_type {P e1 e2 v w t u} : EV v w → EnvM (fun rho => pair_type rho t u) e1 e2 →
      QE (.has_type P e1 v t) (.has_type P e2 w u)
  | holds {P e1 e2 p q} : EnvM (fun rho => pair_expr rho p q) e1 e2 →
      QE (.holds P e1 p) (.holds P e2 q)
  | fails {P e1 e2 p q} : EnvM (fun rho => pair_expr rho p q) e1 e2 →
      QE (.fails P e1 p) (.fails P e2 q)
  | invariant_holds {P f args tenv v w} : EV v w →
      QE (.invariant_holds P f args tenv v) (.invariant_holds P f args tenv w)
  | function_has_type {P e1 e2 f g ts us t u} : EV f g →
      EnvM (fun rho => pair_type rho (.FunctionType ts t) (.FunctionType us u)) e1 e2 →
      QE (.function_has_type P e1 f ts t) (.function_has_type P e2 g us u)
  | pi_has_type {P e1 e2 f g ps qs t u} : EV f g →
      EnvM (fun rho => pair_type rho (.PiType ps t) (.PiType qs u)) e1 e2 →
      QE (.pi_has_type P e1 f ps t) (.pi_has_type P e2 g qs u)
  | function_terminates {P e1 e2 f g ts us} : EV f g →
      EnvM (fun rho => pair_types rho ts us) e1 e2 →
      QE (.function_terminates P e1 f ts) (.function_terminates P e2 g us)
  | pi_terminates {P e1 e2 f g ps qs} : EV f g → EnvM (fun rho => pair_params rho ps qs) e1 e2 →
      QE (.pi_terminates P e1 f ps) (.pi_terminates P e2 g qs)
  | sigma_has_type {P e1 e2 vs ws ps qs t u} : EVs vs ws →
      EnvM (fun rho => pair_type rho (.SigmaType ps t) (.SigmaType qs u)) e1 e2 →
      QE (.sigma_has_type P e1 vs ps t) (.sigma_has_type P e2 ws qs u)
  | have_types {P e1 e2 vs ws ts us} : EVs vs ws → EnvM (fun rho => pair_types rho ts us) e1 e2 →
      QE (.have_types P e1 vs ts) (.have_types P e2 ws us)
  | params_have_types {P e1 e2 vs ws ps qs} : EVs vs ws →
      EnvM (fun rho => pair_params rho ps qs) e1 e2 →
      QE (.params_have_types P e1 vs ps) (.params_have_types P e2 ws qs)
  | all_have_type {P e1 e2 vs ws t u} : EVs vs ws → EnvM (fun rho => pair_type rho t u) e1 e2 →
      QE (.all_have_type P e1 vs t) (.all_have_type P e2 ws u)
  | bag_has_type {P e1 e2 xs ys t u} : EB xs ys → EnvM (fun rho => pair_type rho t u) e1 e2 →
      QE (.bag_has_type P e1 xs t) (.bag_has_type P e2 ys u)
  | map_has_type {P e1 e2 xs ys t u t' u'} : EM xs ys →
      EnvM (fun rho => pair_type rho (.MapType t u) (.MapType t' u')) e1 e2 →
      QE (.map_has_type P e1 xs t u) (.map_has_type P e2 ys t' u')
  | has_shape {P e1 e2 v w t u} : EV v w → SEnv (fun rho => pair_type rho t u) e1 e2 →
      QE (.has_shape P e1 v t) (.has_shape P e2 w u)
  | function_has_shape {P e1 e2 f g ts us t u} : EV f g →
      SEnv (fun rho => pair_type rho (.FunctionType ts t) (.FunctionType us u)) e1 e2 →
      QE (.function_has_shape P e1 f ts t) (.function_has_shape P e2 g us u)
  | have_shapes {P e1 e2 vs ws ts us} : EVs vs ws → SEnv (fun rho => pair_types rho ts us) e1 e2 →
      QE (.have_shapes P e1 vs ts) (.have_shapes P e2 ws us)
  | all_have_shape {P e1 e2 vs ws t u} : EVs vs ws → SEnv (fun rho => pair_type rho t u) e1 e2 →
      QE (.all_have_shape P e1 vs t) (.all_have_shape P e2 ws u)
  | bag_has_shape {P e1 e2 xs ys t u} : EB xs ys → SEnv (fun rho => pair_type rho t u) e1 e2 →
      QE (.bag_has_shape P e1 xs t) (.bag_has_shape P e2 ys u)
  | map_has_shape {P e1 e2 xs ys t u t' u'} : EM xs ys →
      SEnv (fun rho => pair_type rho (.MapType t u) (.MapType t' u')) e1 e2 →
      QE (.map_has_shape P e1 xs t u) (.map_has_shape P e2 ys t' u')
  | assumption_holds {P e1 e2 p q} : EV (.PropV p e1) (.PropV q e2) →
      QE (.assumption_holds P e1 p) (.assumption_holds P e2 q)
  | assumption_fails {P e1 e2 p q} : EV (.PropV p e1) (.PropV q e2) →
      QE (.assumption_fails P e1 p) (.assumption_fails P e2 q)
  | prop_holds {P e1 e2 p q} : EV (.PropV p e1) (.PropV q e2) →
      QE (.prop_holds P e1 p) (.prop_holds P e2 q)
  | prop_fails {P e1 e2 p q} : EV (.PropV p e1) (.PropV q e2) →
      QE (.prop_fails P e1 p) (.prop_fails P e2 q)
  | ext_equal {P a a' b b'} : EV a a' → EV b b' → QE (.ext_equal P a b) (.ext_equal P a' b')

/-- The equivalence of questions: the least that holds of equivalent questions. -/
def SQ (q q' : Question) : Prop := q = q' ∨ Gen QE q q'

theorem sq_equivalence : Equivalence SQ where
  refl _ := .inl rfl
  symm
    | .inl h => .inl h.symm
    | .inr h => .inr (.symm h)
  trans
    | .inl h, h' => h ▸ h'
    | .inr h, .inl h' => h' ▸ .inr h
    | .inr h, .inr h' => .inr (.trans h h')

/-! ## Shapes of equivalent values -/

theorem ev_bool_right {b : Bool} {w : Value} (h : EV (.BoolV b) w) : w = .BoolV b := by
  have hi := (eqv_iff _ _).1 h
  simpa [Equivalent.Inv] using hi

theorem ev_prop_right {t : Expr} {e : Env} {w : Value} (h : EV (.PropV t e) w) :
    ∃ u e', w = .PropV u e' := by
  obtain ⟨tys, vars⟩ := e
  obtain ⟨u, vars2, -, rfl, -⟩ := (eqv_iff _ _).1 h
  exact ⟨_, _, rfl⟩

theorem ev_bool_left {b : Bool} {v : Value} (h : EV v (.BoolV b)) : v = .BoolV b := by
  have hi := (eqv_iff _ _).1 h
  cases v
  case ClosureV ps c env => cases env; simp [Equivalent.Inv] at hi
  case PropV t env => cases env; simp [Equivalent.Inv] at hi
  all_goals simp [Equivalent.Inv] at hi
  all_goals first | exact hi.symm | (subst hi; rfl) | skip

theorem ev_prop_left {u : Expr} {e : Env} {v : Value} (h : EV v (.PropV u e)) :
    ∃ t e', v = .PropV t e' := by
  have hi := (eqv_iff _ _).1 h
  cases v
  case PropV t env => exact ⟨_, _, rfl⟩
  case ClosureV ps c env => cases env; simp [Equivalent.Inv] at hi
  all_goals simp [Equivalent.Inv] at hi

/-! ## Helpers for the definitions of typing questions -/

theorem distinct_eq (hR : O.Respects) {P : Program} {n : Int} :
    ∀ {xs ys : List Value}, EVs xs ys → distinct_values O P n xs = distinct_values O P n ys
  | [], [], _ => rfl
  | [], _ :: _, h => by change equiv_values _ _ = true at h; simp at h
  | _ :: _, [], h => by change equiv_values _ _ = true at h; simp at h
  | x :: xs, y :: ys, h => by
    change equiv_values _ _ = true at h
    simp only [values_cons, Bool.and_eq_true] at h
    simp only [distinct_values]
    rw [set_contains_eq hR h.2 h.1, distinct_eq hR h.2]

theorem distinct_eq' (hR : O.Respects) (P : Program) {xs ys : List Value} (h : EVs xs ys) :
    ∀ n, distinct_values O P n xs = distinct_values O P n ys := fun _ => distinct_eq hR h

theorem bag_elems_ev : ∀ {xs ys : List BagEntry}, EB xs ys → EVs (bag_elems xs) (bag_elems ys)
  | [], [], _ => by show equiv_values (bag_elems []) (bag_elems []) = true; simp [bag_elems]
  | [], _ :: _, h => by change equiv_bag _ _ = true at h; simp at h
  | .BagEntry _ _ :: _, [], h => by change equiv_bag _ _ = true at h; simp at h
  | .BagEntry x n :: xs, .BagEntry y m :: ys, h => by
    change equiv_bag _ _ = true at h
    simp only [bag_cons, Bool.and_eq_true] at h
    show equiv_values _ _ = true
    simp only [bag_elems, values_cons, Bool.and_eq_true]
    exact ⟨h.1.2, bag_elems_ev h.2⟩

theorem map_keys_ev : ∀ {xs ys : List MapEntry}, EM xs ys → EVs (map_keys xs) (map_keys ys)
  | [], [], _ => by show equiv_values (map_keys []) (map_keys []) = true; simp [map_keys]
  | [], _ :: _, h => by change equiv_map _ _ = true at h; simp at h
  | .MapEntry _ _ :: _, [], h => by change equiv_map _ _ = true at h; simp at h
  | .MapEntry k v :: xs, .MapEntry l w :: ys, h => by
    change equiv_map _ _ = true at h
    simp only [map_cons, Bool.and_eq_true] at h
    show equiv_values _ _ = true
    simp only [map_keys, values_cons, Bool.and_eq_true]
    exact ⟨h.1.1, map_keys_ev h.2⟩

theorem erase_param_types (hO : O.SoundRest) (tys : List TypeBinding) : ∀ ps : List Param,
    erase_all (O.resolve_all tys (param_types ps)) = erase_params (O.resolve_params tys ps)
  | [] => by rw [hO.resolve_all, hO.resolve_params]; simp [param_types, erase_all, erase_params]
  | .Param x t :: ps => by
    rw [hO.resolve_all, hO.resolve_params]
    simp only [param_types, erase_all, erase_params, erase_param_types hO tys ps]

/-- The parameters of equivalent closures erase alike once resolved. -/
theorem closure_params (hO : O.SoundRest) (tys : List TypeBinding) {ps qs : List Param}
    {b c : Expr} {pairs : List IdPair}
    (h : join_pairs (pair_params [] ps qs) (pair_expr (bind_pairs ps qs []) b c) = some pairs) :
    erase_all (O.resolve_all tys (param_types ps)) =
      erase_all (O.resolve_all tys (param_types qs)) := by
  obtain ⟨xs, -, h1, -, -⟩ := join_some h
  rw [erase_param_types hO, erase_param_types hO]
  exact (ep_params' hO tys h1).2

theorem rel_nil (ps : List IdPair) (hd : Diag ps) : Rel [] ps [] [] :=
  Rel.same hd fun x => lookup_refl [] x fun v h => by simp [lookup_var] at h

/-- A type reads no variable of an empty environment. -/
theorem envm_refl_type (tys : List TypeBinding) (t : Ty) :
    EnvM (fun rho => pair_type rho t t) (.Env tys []) (.Env tys []) := by
  obtain ⟨ps, h, hd⟩ := refl_type Diag.nil t
  exact ⟨tys, [], [], [], rfl, rfl, ps, h, rel_nil ps hd⟩

theorem envm_refl_params (tys : List TypeBinding) (ps : List Param) :
    EnvM (fun rho => pair_params rho ps ps) (.Env tys []) (.Env tys []) := by
  obtain ⟨xs, h, hd⟩ := refl_params ps [] Diag.nil fun _ t _ rho hd => refl_type hd t
  exact ⟨tys, [], [], [], rfl, rfl, xs, h, rel_nil xs hd⟩

theorem senv_refl_types (tys : List TypeBinding) (v1 v2 : List Binding) (ts : List Ty) :
    SEnv (fun rho => pair_types rho ts ts) (.Env tys v1) (.Env tys v2) := by
  obtain ⟨ps, h, -⟩ := refl_types ts [] Diag.nil fun t _ rho hd => refl_type hd t
  exact ⟨tys, v1, v2, [], ps, rfl, rfl, h⟩

theorem senv_refl_type (tys : List TypeBinding) (v1 v2 : List Binding) (t : Ty) :
    SEnv (fun rho => pair_type rho t t) (.Env tys v1) (.Env tys v2) := by
  obtain ⟨ps, h, -⟩ := refl_type Diag.nil t
  exact ⟨tys, v1, v2, [], ps, rfl, rfl, h⟩

/-- Matches that pair no variable hold of any environments related by some match. -/
theorem envm_closed {m m' : List IdPair → Option (List IdPair)} {e1 e2 : Env} (h : EnvM m e1 e2)
    (hc : ∀ rho, m' rho = some []) : EnvM m' e1 e2 := by
  obtain ⟨tys, v1, v2, rho, rfl, rfl, xs, -, hrel⟩ := h
  exact ⟨tys, v1, v2, rho, rfl, rfl, [], hc rho, hrel.mono fun _ h => by cases h⟩

theorem senv_of_envm {m : List IdPair → Option (List IdPair)} {e1 e2 : Env} (h : EnvM m e1 e2) :
    SEnv m e1 e2 := by
  obtain ⟨tys, v1, v2, rho, rfl, rfl, xs, hx, -⟩ := h
  exact ⟨tys, v1, v2, rho, xs, rfl, rfl, hx⟩

set_option hygiene false in
/-- A scalar value is the same on both sides and of no compound shape. -/
macro "scalar_tac" : tactic => `(tactic| (rename_i v0 hsc; cases v0 <;> (try simp [scalar] at hsc) <;> rfl))

/-! ## Facts the definitions read -/

section
variable {qa : Question → Bool} (hqa : Respecting SQ qa)
include hqa

theorem qe_eq {q q' : Question} (h : QE q q') : qa q = qa q' :=
  hqa q q' (.inr (.step h))

end

/-- Results related at each fuel are both values that satisfy related properties, or neither. -/
theorem ok_exists_iff {α : Type} {r s : α → Result Value} (h : ∀ n, RR EV (r n) (s n))
    {p p' : Value → Prop} (hp : ∀ v w, EV v w → (p v ↔ p' w)) :
    (∃ n v, r n = .Ok v ∧ p v) ↔ (∃ n w, s n = .Ok w ∧ p' w) := by
  constructor
  · rintro ⟨n, v, hv, hp1⟩
    obtain ⟨w, hw, hvw⟩ := (h n).ok hv
    exact ⟨n, w, hw, (hp v w hvw).1 hp1⟩
  · rintro ⟨n, w, hw, hp1⟩
    have hn := h n
    cases hr : r n with
    | Ok v => rw [hr, hw] at hn; exact ⟨n, v, hr, (hp v w hn).2 hp1⟩
    | Stuck => rw [hr, hw] at hn; cases hn
    | OutOfFuel => rw [hr, hw] at hn; cases hn

theorem ok_forall_iff {α : Type} {r s : α → Result Value} (h : ∀ n, RR EV (r n) (s n))
    {p p' : Value → Prop} (hp : ∀ v w, EV v w → (p v ↔ p' w)) :
    (∀ n v, r n = .Ok v → p v) ↔ (∀ n w, s n = .Ok w → p' w) := by
  constructor
  · intro H n w hw
    have hn := h n
    cases hr : r n with
    | Ok v => rw [hr, hw] at hn; exact (hp v w hn).1 (H n v hr)
    | Stuck => rw [hr, hw] at hn; cases hn
    | OutOfFuel => rw [hr, hw] at hn; cases hn
  · intro H n v hv
    obtain ⟨w, hw, hvw⟩ := (h n).ok hv
    exact (hp v w hvw).2 (H n w hw)

theorem not_or_iff_imp {a b : Prop} : (¬a ∨ b) ↔ (a → b) :=
  ⟨fun h ha => h.resolve_left (not_not_intro ha),
    fun h => (Classical.em a).elim (fun ha => .inr (h ha)) .inl⟩

theorem bind_forall {B : Result (List Binding)} {bs0 : List Binding} (hB : B = .Ok bs0)
    {X : Prop} {Y : List Binding → Prop} :
    (∀ bs, ¬(B = .Ok bs ∧ X) ∨ Y bs) ↔ (¬X ∨ Y bs0) := by
  subst hB
  constructor
  · intro h; rcases h bs0 with h | h
    · exact .inl fun hx => h ⟨rfl, hx⟩
    · exact .inr h
  · rintro h bs
    by_cases e : bs = bs0
    · subst e; rcases h with h | h
      · exact .inl fun ⟨_, hx⟩ => h hx
      · exact .inr h
    · exact .inl fun ⟨hb, _⟩ => e (Result.Ok.inj hb).symm

theorem bind_forall' {B : Result (List Binding)} {bs0 : List Binding} (hB : B = .Ok bs0)
    {X : Prop} {d1 : Decidable X} {d2 : ∀ bs, Decidable (B = .Ok bs)} {Y : List Binding → Prop} :
    (∀ bs, (@decide (B = .Ok bs) (d2 bs) && @decide X d1) = false ∨ Y bs) ↔ (¬X ∨ Y bs0) := by
  rw [← bind_forall hB]
  refine forall_congr' fun bs => or_congr ?_ Iff.rfl
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  exact ⟨fun h ⟨a, b⟩ => h.elim (· a) (· b),
    fun h => (Classical.em (B = .Ok bs)).elim (fun a => .inr fun b => h ⟨a, b⟩) .inl⟩

/-- Some value is the result at some fuel. -/
theorem ok_some_iff {α : Type} {r s : α → Result Value} (h : ∀ n, RR EV (r n) (s n)) :
    (∃ n v, r n = .Ok v) ↔ (∃ n w, s n = .Ok w) := by
  have := ok_exists_iff h (p := fun _ => True) (p' := fun _ => True) (fun _ _ _ => Iff.rfl)
  simpa using this

/-- The proposition of matching expressions in environments related under `rho`. -/
theorem prop_ev' {rho : List IdPair} {v1 v2 : List Binding} {t u : Expr} (tys : List TypeBinding)
    (h : G rho v1 v2 (pair_expr rho t u)) : EV (.PropV t (.Env tys v1)) (.PropV u (.Env tys v2)) := by
  obtain ⟨xs, hx, hrel⟩ := h
  have hr : Restr rho (pair_expr ([] ++ rho) t u) (pair_expr [] t u) := restr_expr rho [] t u
  simp only [List.nil_append] at hr
  obtain ⟨xs0, h0, hcov⟩ := hr xs hx
  exact ev_prop h0 (hrel.captures hcov)

/-- The environments of equivalent propositions are related by the match of the propositions. -/
theorem prop_env {t u : Expr} {e1 e2 : Env} (h : EV (.PropV t e1) (.PropV u e2)) :
    EnvM (fun rho => pair_expr rho t u) e1 e2 := by
  obtain ⟨tys, v1⟩ := e1
  obtain ⟨_, v2⟩ := e2
  obtain ⟨u', vars2, pairs, he, hm, hc⟩ := (eqv_iff _ _).1 h
  cases he
  exact ⟨tys, _, _, [], rfl, rfl, pairs, hm, Rel.of_captures hc⟩

/-- The environments of equivalent propositions, trimmed to what the propositions read. -/
theorem capture_env {t u : Expr} {e1 e2 : Env} (h : EV (.PropV t e1) (.PropV u e2)) :
    EnvM (fun rho => pair_expr rho t u) (capture e1 t) (capture e2 u) := by
  obtain ⟨tys, v1⟩ := e1
  obtain ⟨_, v2⟩ := e2
  obtain ⟨u', vars2, pairs, he, hm, hc⟩ := (eqv_iff _ _).1 h
  cases he
  exact ⟨tys, _, _, [], rfl, rfl, pairs, hm, Rel.of_captures (captures_trim hm hc)⟩

section
variable {qa : Question → Bool} (hR : O.Respects) (hqa : Respecting SQ qa)
include hR hqa

theorem respects_qa : (O.withAnswers qa).Respects :=
  respects_withAnswers hR fun _ _ _ _ _ h =>
    ⟨qe_eq hqa (.assumption_holds h), qe_eq hqa (.assumption_fails h)⟩

/-- Evaluation with the answers gives equivalent results to matching expressions in related
environments. -/
theorem eval_rr {P : Program} {gd : Bool} {p q : Expr} {e1 e2 : Env}
    (h : EnvM (fun rho => pair_expr rho p q) e1 e2) (n : Int) :
    RR EV (eval_with O qa P gd n e1 p) (eval_with O qa P gd n e2 q) := by
  obtain ⟨tys, v1, v2, rho, rfl, rfl, xs, hm, hrel⟩ := h
  rw [eval_with_eq]
  exact (eqr_iff _ _).1 (eval_respects (respects_qa hR hqa) n tys hm hrel)

theorem apply_rr' {P : Program} {gd : Bool} {f g : Value} {vs ws : List Value} (hf : EV f g)
    (hv : EVs vs ws) (n : Int) :
    RR EV (apply_with O qa P gd n f vs) (apply_with O qa P gd n g ws) := by
  rw [apply_with_eq]
  exact (eqr_iff _ _).1 (apply_respects (respects_qa hR hqa) n hf hv)

theorem call_rr' {P : Program} {gd : Bool} (f : Id) (tps : List Ty) (tenv : List TypeBinding)
    {vs ws : List Value} (hv : EVs vs ws) (n : Int) :
    RR EV (call_with O qa P gd n f tps tenv vs) (call_with O qa P gd n f tps tenv ws) := by
  rw [call_with_eq]
  exact (eqr_iff _ _).1 (call_respects (respects_qa hR hqa) n f tps tenv hv)

omit hR in
theorem value_holds_ev {P : Program} {v w : Value} (h : EV v w) :
    value_holds_with O qa P v = value_holds_with O qa P w := by
  cases v with
  | BoolV b => rw [ev_bool_right h]
  | PropV t e => obtain ⟨u, e', rfl⟩ := ev_prop_right h; exact qe_eq hqa (.prop_holds h)
  | _ =>
    cases w with
    | BoolV b => cases ev_bool_left h
    | PropV u e => obtain ⟨t, e', he⟩ := ev_prop_left h; cases he
    | _ => rfl

omit hR in
theorem value_fails_ev {P : Program} {v w : Value} (h : EV v w) :
    value_fails_with O qa P v = value_fails_with O qa P w := by
  cases v with
  | BoolV b => rw [ev_bool_right h]
  | PropV t e => obtain ⟨u, e', rfl⟩ := ev_prop_right h; exact qe_eq hqa (.prop_fails h)
  | _ =>
    cases w with
    | BoolV b => cases ev_bool_left h
    | PropV u e => obtain ⟨t, e', he⟩ := ev_prop_left h; cases he
    | _ => rfl

/-! ## Each kind of question -/

theorem rhs_holds {P : Program} {e1 e2 : Env} {p q : Expr}
    (h : EnvM (fun rho => pair_expr rho p q) e1 e2) :
    O.rhsWith qa (.holds P e1 p) = O.rhsWith qa (.holds P e2 q) := by
  simp only [Oracle.rhsWith, decide_eq_decide, Bool.and_eq_true, decide_eq_true_eq]
  exact ok_exists_iff (eval_rr hR hqa h) fun v w hvw => by rw [value_holds_ev hqa hvw]

theorem rhs_fails {P : Program} {e1 e2 : Env} {p q : Expr}
    (h : EnvM (fun rho => pair_expr rho p q) e1 e2) :
    O.rhsWith qa (.fails P e1 p) = O.rhsWith qa (.fails P e2 q) := by
  simp only [Oracle.rhsWith, decide_eq_decide, Bool.and_eq_true, decide_eq_true_eq]
  exact ok_exists_iff (eval_rr hR hqa h) fun v w hvw => by rw [value_fails_ev hqa hvw]

theorem rhs_invariant_holds {P : Program} {f : Id} {args : List Ty} {tenv : List TypeBinding}
    {v w : Value} (h : EV v w) :
    O.rhsWith qa (.invariant_holds P f args tenv v) =
      O.rhsWith qa (.invariant_holds P f args tenv w) := by
  simp only [Oracle.rhsWith, decide_eq_decide, Bool.and_eq_true, decide_eq_true_eq]
  exact ok_exists_iff (call_rr' hR hqa f args tenv (by show equiv_values [v] [w] = true; rw [values_cons, values_nil, h]; rfl)) fun v w hvw => by
    rw [value_holds_ev hqa hvw]

theorem rhs_has_type (hO : O.SoundRest) {P : Program} {e1 e2 : Env} {v w : Value} {t u : Ty}
    (hv : EV v w) (h : EnvM (fun rho => pair_type rho t u) e1 e2) :
    O.rhsWith qa (.has_type P e1 v t) = O.rhsWith qa (.has_type P e2 w u) := by
  obtain ⟨tys, v1, v2, rho, rfl, rfl, hG⟩ := h
  have hG0 := hG
  cases t <;> cases u <;> simp only [pair_type] at hG <;> (try exact absurd hG G.not_none)
  case TypeParameter.TypeParameter a b =>
    obtain ⟨hab, -⟩ := G.pairs_if.1 hG
    simp only [decide_eq_true_eq] at hab; subst hab
    simp only [Oracle.rhsWith, env_types]
    split
    · exact qe_eq hqa (.has_type hv (envm_refl_type _ _))
    · apply eqv_elim _ _ hv <;> intros <;> rfl
  case RefinementType.RefinementType x a p y b q =>
    obtain ⟨h1, h2⟩ := G.join_iff.1 hG
    simp only [Oracle.rhsWith, env_bind]
    rw [qe_eq hqa (.has_type hv ⟨tys, v1, v2, rho, rfl, rfl, h1⟩),
      qe_eq hqa (.holds ⟨tys, _, _, _, rfl, rfl, h2.cons x y hv⟩)]
  case BVType.BVType a b c d =>
    obtain ⟨h1, h2⟩ := G.join_iff.1 hG
    obtain ⟨e1, -⟩ := G.pairs_if.1 h1; obtain ⟨e2, -⟩ := G.pairs_if.1 h2
    simp only [decide_eq_true_eq] at e1 e2; subst e1; subst e2
    apply eqv_elim _ _ hv <;> intros <;> rfl
  case FPType.FPType a b c d =>
    obtain ⟨h1, h2⟩ := G.join_iff.1 hG
    obtain ⟨e1, -⟩ := G.pairs_if.1 h1; obtain ⟨e2, -⟩ := G.pairs_if.1 h2
    simp only [decide_eq_true_eq] at e1 e2; subst e1; subst e2
    apply eqv_elim _ _ hv <;> intros <;> rfl
  case TupleType.TupleType ts us =>
    apply eqv_elim _ _ hv <;> intros <;> simp only [Oracle.rhsWith] <;> (try rfl)
    case scalar => scalar_tac
    case tuple vs ws hvs => exact qe_eq hqa (.have_types hvs ⟨tys, v1, v2, rho, rfl, rfl, hG⟩)
  case SetType.SetType a b =>
    obtain ⟨ps, hps, -⟩ := id hG
    have e : erase (O.resolve (env_types (.Env tys v1)) a) =
        erase (O.resolve (env_types (.Env tys v2)) b) := (ep_type hO tys hps).2
    apply eqv_elim _ _ hv <;> intros <;> simp only [Oracle.rhsWith] <;> (try rfl)
    case scalar => scalar_tac
    case set bt bu xs ys hb hxs =>
      rw [e, qe_eq hqa (.all_have_type hxs ⟨tys, v1, v2, rho, rfl, rfl, hG⟩)]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, distinct_eq' hR P hxs, hb]
  case BagType.BagType a b =>
    obtain ⟨ps, hps, -⟩ := id hG
    have e : erase (O.resolve (env_types (.Env tys v1)) a) =
        erase (O.resolve (env_types (.Env tys v2)) b) := (ep_type hO tys hps).2
    apply eqv_elim _ _ hv <;> intros <;> simp only [Oracle.rhsWith] <;> (try rfl)
    case scalar => scalar_tac
    case bag bt bu xs ys hb hxs =>
      rw [e, qe_eq hqa (.bag_has_type hxs ⟨tys, v1, v2, rho, rfl, rfl, hG⟩)]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, distinct_eq' hR P (bag_elems_ev hxs), hb]
  case MapType.MapType a c b d =>
    obtain ⟨h1, h2⟩ := G.join_iff.1 hG
    obtain ⟨_, hp1, -⟩ := id h1
    obtain ⟨_, hp2, -⟩ := id h2
    have e1 : erase (O.resolve (env_types (.Env tys v1)) a) =
        erase (O.resolve (env_types (.Env tys v2)) b) := (ep_type hO tys hp1).2
    have e2 : erase (O.resolve (env_types (.Env tys v1)) c) =
        erase (O.resolve (env_types (.Env tys v2)) d) := (ep_type hO tys hp2).2
    apply eqv_elim _ _ hv <;> intros <;> simp only [Oracle.rhsWith] <;> (try rfl)
    case scalar => scalar_tac
    case map kt vt kt2 vt2 xs ys dd de hk hvt hxs hd =>
      rw [e1, e2, qe_eq hqa (.has_type hd ⟨tys, v1, v2, rho, rfl, rfl, h2⟩),
        qe_eq hqa (.map_has_type hxs ⟨tys, v1, v2, rho, rfl, rfl, hG0⟩)]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, distinct_eq' hR P (map_keys_ev hxs), hk, hvt]
  case FunctionType.FunctionType ts a us b =>
    obtain ⟨h1, -⟩ := G.join_iff.1 hG
    obtain ⟨_, hp1, -⟩ := id h1
    have e1 : erase_all (O.resolve_all (env_types (.Env tys v1)) ts) =
        erase_all (O.resolve_all (env_types (.Env tys v2)) us) := (ep_types' hO tys hp1).2
    apply eqv_elim _ _ hv <;> intros <;> simp only [Oracle.rhsWith] <;> (try rfl)
    case scalar => scalar_tac
    case closure ps1 b1 ctys vars ps2 b2 vars2 pairs hj hc =>
      have hv' := ev_closure (tys := ctys) hj hc
      have ec : erase_all (O.resolve_all (env_types (.Env ctys vars)) (param_types ps1)) =
          erase_all (O.resolve_all (env_types (.Env ctys vars2)) (param_types ps2)) :=
        closure_params hO ctys hj
      rw [ec, e1,
        qe_eq hqa (.function_has_type hv' ⟨tys, v1, v2, rho, rfl, rfl, hG0⟩),
        qe_eq hqa (.function_terminates hv' ⟨tys, v1, v2, rho, rfl, rfl, h1⟩)]
  case PiType.PiType ps1 a ps2 b =>
    obtain ⟨h1, -⟩ := G.join_iff.1 hG
    obtain ⟨_, hp1, -⟩ := id h1
    have e1 : erase_params (O.resolve_params (env_types (.Env tys v1)) ps1) =
        erase_params (O.resolve_params (env_types (.Env tys v2)) ps2) := (ep_params' hO tys hp1).2
    apply eqv_elim _ _ hv <;> intros <;> simp only [Oracle.rhsWith] <;> (try rfl)
    case scalar => scalar_tac
    case closure qs1 b1 ctys vars qs2 b2 vars2 pairs hj hc =>
      have hv' := ev_closure (tys := ctys) hj hc
      have ec : erase_all (O.resolve_all (env_types (.Env ctys vars)) (param_types qs1)) =
          erase_all (O.resolve_all (env_types (.Env ctys vars2)) (param_types qs2)) :=
        closure_params hO ctys hj
      rw [ec, e1,
        qe_eq hqa (.pi_has_type hv' ⟨tys, v1, v2, rho, rfl, rfl, hG0⟩),
        qe_eq hqa (.pi_terminates hv' ⟨tys, v1, v2, rho, rfl, rfl, h1⟩)]
  case SigmaType.SigmaType ps1 a ps2 b =>
    apply eqv_elim _ _ hv <;> intros <;> simp only [Oracle.rhsWith] <;> (try rfl)
    case scalar => scalar_tac
    case tuple vs ws hvs =>
      exact qe_eq hqa (.sigma_has_type hvs ⟨tys, v1, v2, rho, rfl, rfl, hG0⟩)
  case ADTType.ADTType a ts b us =>
    obtain ⟨h1, h2⟩ := G.join_iff.1 hG
    obtain ⟨e1, -⟩ := G.pairs_if.1 h1
    obtain ⟨e2, -⟩ := G.pairs_if.1 (G.join_iff.1 h2).1
    simp only [decide_eq_true_eq] at e1 e2; subst e1; subst e2
    apply eqv_elim _ _ hv <;> intros <;> simp only [Oracle.rhsWith] <;> (try rfl)
    case adt c tps vs ws hvs =>
      obtain ⟨n, cs, ss, fs, eq, ft⟩ := P
      have et : erase_all (O.resolve_all (env_types (.Env tys v1)) ts) =
          erase_all (O.resolve_all (env_types (.Env tys v2)) ts) := rfl
      have hpar : ∀ tparams fields,
          qa (.params_have_types (.Program n cs ss fs eq ft)
            (.Env (bind_types tparams ts (env_types (.Env tys v1))) []) vs fields) =
          qa (.params_have_types (.Program n cs ss fs eq ft)
            (.Env (bind_types tparams ts (env_types (.Env tys v2))) []) ws fields) :=
        fun _ _ => qe_eq hqa (.params_have_types hvs (envm_refl_params _ _))
      have hinv : ∀ f, qa (.invariant_holds (.Program n cs ss fs eq ft) f ts
          (env_types (.Env tys v1)) (.ADTV c tps vs)) = qa (.invariant_holds
          (.Program n cs ss fs eq ft) f ts (env_types (.Env tys v2)) (.ADTV c tps ws)) :=
        fun f => qe_eq hqa (.invariant_holds (ev_adt hvs))
      rw [et]
      simp only [hpar, hinv]
  all_goals (apply eqv_elim _ _ hv <;> intros <;> simp only [Oracle.rhsWith])
  all_goals (try rfl)
  done

omit hR in
theorem rhs_have_types {P : Program} {e1 e2 : Env} {vs ws : List Value} {ts us : List Ty}
    (hv : EVs vs ws) (h : EnvM (fun rho => pair_types rho ts us) e1 e2) :
    O.rhsWith qa (.have_types P e1 vs ts) = O.rhsWith qa (.have_types P e2 ws us) := by
  obtain ⟨tys, v1, v2, rho, rfl, rfl, hG⟩ := h
  change equiv_values _ _ = true at hv
  cases ts <;> cases us <;> simp only [pair_types] at hG <;> (try exact absurd hG G.not_none) <;>
    cases vs <;> cases ws <;> (try simp only [values_nil_cons, values_cons_nil, Bool.false_eq_true] at hv) <;>
    simp only [Oracle.rhsWith] <;> (try rfl)
  obtain ⟨h1, h2⟩ := G.join_iff.1 hG
  simp only [values_cons, Bool.and_eq_true] at hv
  rw [qe_eq hqa (.has_type hv.1 ⟨tys, v1, v2, rho, rfl, rfl, h1⟩),
    qe_eq hqa (.have_types hv.2 ⟨tys, v1, v2, rho, rfl, rfl, h2⟩)]

omit hR in
theorem rhs_params_have_types {P : Program} {e1 e2 : Env} {vs ws : List Value}
    {ps qs : List Param} (hv : EVs vs ws) (h : EnvM (fun rho => pair_params rho ps qs) e1 e2) :
    O.rhsWith qa (.params_have_types P e1 vs ps) = O.rhsWith qa (.params_have_types P e2 ws qs) := by
  obtain ⟨tys, v1, v2, rho, rfl, rfl, hG⟩ := h
  change equiv_values _ _ = true at hv
  cases ps <;> cases qs <;> simp only [pair_params] at hG <;> (try exact absurd hG G.not_none)
  all_goals (try (rename_i p _ _; cases p; simp only [pair_params] at hG; exact absurd hG G.not_none))
  all_goals (try (rename_i p _; cases p; simp only [pair_params] at hG; exact absurd hG G.not_none))
  all_goals (cases vs <;> cases ws <;> (try simp only [values_nil_cons, values_cons_nil, Bool.false_eq_true] at hv) <;>
    simp only [Oracle.rhsWith] <;> (try rfl))
  rename_i p ps q qs v vs w ws
  obtain ⟨x, t⟩ := p
  obtain ⟨y, u⟩ := q
  simp only [pair_params] at hG
  obtain ⟨h1, h2⟩ := G.join_iff.1 hG
  simp only [values_cons, Bool.and_eq_true] at hv
  simp only [env_bind]
  rw [qe_eq hqa (.has_type hv.1 ⟨tys, v1, v2, rho, rfl, rfl, h1⟩),
    qe_eq hqa (.params_have_types hv.2 ⟨tys, _, _, _, rfl, rfl, h2.cons x y hv.1⟩)]

omit hR in
theorem rhs_all_have_type {P : Program} {e1 e2 : Env} {vs ws : List Value} {t u : Ty}
    (hv : EVs vs ws) (h : EnvM (fun rho => pair_type rho t u) e1 e2) :
    O.rhsWith qa (.all_have_type P e1 vs t) = O.rhsWith qa (.all_have_type P e2 ws u) := by
  obtain ⟨tys, v1, v2, rho, rfl, rfl, hG⟩ := h
  change equiv_values _ _ = true at hv
  cases vs <;> cases ws <;> (try simp only [values_nil_cons, values_cons_nil, Bool.false_eq_true] at hv) <;>
    simp only [Oracle.rhsWith] <;> (try rfl)
  simp only [values_cons, Bool.and_eq_true] at hv
  rw [qe_eq hqa (.has_type hv.1 ⟨tys, v1, v2, rho, rfl, rfl, hG⟩),
    qe_eq hqa (.all_have_type hv.2 ⟨tys, v1, v2, rho, rfl, rfl, hG⟩)]

omit hR in
theorem rhs_bag_has_type {P : Program} {e1 e2 : Env} {xs ys : List BagEntry} {t u : Ty}
    (hv : EB xs ys) (h : EnvM (fun rho => pair_type rho t u) e1 e2) :
    O.rhsWith qa (.bag_has_type P e1 xs t) = O.rhsWith qa (.bag_has_type P e2 ys u) := by
  obtain ⟨tys, v1, v2, rho, rfl, rfl, hG⟩ := h
  change equiv_bag _ _ = true at hv
  cases xs with
  | nil => cases ys with
    | nil => rfl
    | cons y ys => simp at hv
  | cons x xs =>
    cases ys with
    | nil => simp at hv
    | cons y ys =>
      obtain ⟨a, n⟩ := x
      obtain ⟨b, m⟩ := y
      simp only [bag_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨rfl, hab⟩, hrest⟩ := hv
      simp only [Oracle.rhsWith]
      rw [qe_eq hqa (.has_type hab ⟨tys, v1, v2, rho, rfl, rfl, hG⟩),
        qe_eq hqa (.bag_has_type hrest ⟨tys, v1, v2, rho, rfl, rfl, hG⟩)]

omit hR in
theorem rhs_map_has_type {P : Program} {e1 e2 : Env} {xs ys : List MapEntry} {t u t' u' : Ty}
    (hv : EM xs ys) (h : EnvM (fun rho => pair_type rho (.MapType t u) (.MapType t' u')) e1 e2) :
    O.rhsWith qa (.map_has_type P e1 xs t u) = O.rhsWith qa (.map_has_type P e2 ys t' u') := by
  obtain ⟨tys, v1, v2, rho, rfl, rfl, hG⟩ := h
  have hG0 := hG
  simp only [pair_type] at hG
  obtain ⟨h1, h2⟩ := G.join_iff.1 hG
  change equiv_map _ _ = true at hv
  cases xs with
  | nil => cases ys with
    | nil => rfl
    | cons y ys => simp at hv
  | cons x xs =>
    cases ys with
    | nil => simp at hv
    | cons y ys =>
      obtain ⟨k, a⟩ := x
      obtain ⟨l, b⟩ := y
      simp only [map_cons, Bool.and_eq_true] at hv
      obtain ⟨⟨hk, hab⟩, hrest⟩ := hv
      simp only [Oracle.rhsWith]
      rw [qe_eq hqa (.has_type hk ⟨tys, v1, v2, rho, rfl, rfl, h1⟩),
        qe_eq hqa (.has_type hab ⟨tys, v1, v2, rho, rfl, rfl, h2⟩),
        qe_eq hqa (.map_has_type hrest ⟨tys, v1, v2, rho, rfl, rfl, hG0⟩)]

omit hR in
theorem rhs_sigma_has_type {P : Program} {e1 e2 : Env} {vs ws : List Value} {ps qs : List Param}
    {a b : Ty} (hv : EVs vs ws)
    (h : EnvM (fun rho => pair_type rho (.SigmaType ps a) (.SigmaType qs b)) e1 e2) :
    O.rhsWith qa (.sigma_has_type P e1 vs ps a) = O.rhsWith qa (.sigma_has_type P e2 ws qs b) := by
  obtain ⟨tys, v1, v2, rho, rfl, rfl, hG⟩ := h
  change equiv_values _ _ = true at hv
  simp only [pair_type] at hG
  obtain ⟨hp, hb⟩ := G.join_iff.1 hG
  cases ps <;> cases qs <;> (try simp only [pair_params] at hp) <;> (try exact absurd hp G.not_none)
  · simp only [bind_pairs_seq] at hb
    cases vs <;> cases ws <;>
      (try simp only [values_nil_cons, values_cons_nil, Bool.false_eq_true] at hv) <;>
      simp only [Oracle.rhsWith] <;> (try rfl)
    rename_i v vs w ws
    simp only [values_cons, Bool.and_eq_true] at hv
    cases vs <;> cases ws <;>
      (try simp only [values_nil_cons, values_cons_nil, Bool.false_eq_true] at hv) <;> (try rfl)
    · exact qe_eq hqa (.has_type hv.1 ⟨tys, v1, v2, rho, rfl, rfl, hb⟩)
    · exact absurd hv.2 (by simp)
    · exact absurd hv.2 (by simp)
  all_goals (try (rename_i p _ _; cases p; simp only [pair_params] at hp; exact absurd hp G.not_none))
  all_goals (try (rename_i p _; cases p; simp only [pair_params] at hp; exact absurd hp G.not_none))
  rename_i p ps q qs
  obtain ⟨x, t⟩ := p
  obtain ⟨y, u⟩ := q
  simp only [pair_params] at hp
  simp only [bind_pairs_seq] at hb
  obtain ⟨h1, h2⟩ := G.join_iff.1 hp
  cases vs <;> cases ws <;>
    (try simp only [values_nil_cons, values_cons_nil, Bool.false_eq_true] at hv) <;>
    simp only [Oracle.rhsWith] <;> (try rfl)
  rename_i v vs w ws
  simp only [values_cons, Bool.and_eq_true] at hv
  simp only [env_bind]
  rw [qe_eq hqa (.has_type hv.1 ⟨tys, v1, v2, rho, rfl, rfl, h1⟩),
    qe_eq hqa (.sigma_has_type hv.2 ⟨tys, _, _, _, rfl, rfl, by
      simp only [pair_type]; exact G.join_iff.2 ⟨h2.cons x y hv.1, hb.cons x y hv.1⟩⟩)]

theorem rhs_has_shape (hO : O.SoundRest) {P : Program} {e1 e2 : Env} {v w : Value} {t u : Ty}
    (hv : EV v w) (h : SEnv (fun rho => pair_type rho t u) e1 e2) :
    O.rhsWith qa (.has_shape P e1 v t) = O.rhsWith qa (.has_shape P e2 w u) := by
  obtain ⟨tys, v1, v2, rho, ps, rfl, rfl, hm⟩ := h
  have hm0 := hm
  cases t <;> cases u <;> simp only [pair_type] at hm <;> (try (exfalso; simp at hm; done))
  case TypeParameter.TypeParameter a b =>
    obtain ⟨hab, -⟩ := pairs_if_some hm
    simp only [decide_eq_true_eq] at hab; subst hab
    simp only [Oracle.rhsWith, env_types]
    split
    · exact qe_eq hqa (.has_shape hv (senv_refl_type _ _ _ _))
    · apply eqv_elim _ _ hv <;> intros <;> rfl
  case RefinementType.RefinementType x a p y b q =>
    obtain ⟨_, _, h1, -, -⟩ := join_some hm
    exact qe_eq hqa (.has_shape hv ⟨tys, v1, v2, rho, _, rfl, rfl, h1⟩)
  case BVType.BVType a b c d =>
    obtain ⟨_, _, h1, h2, -⟩ := join_some hm
    obtain ⟨e1, -⟩ := pairs_if_some h1; obtain ⟨e2, -⟩ := pairs_if_some h2
    simp only [decide_eq_true_eq] at e1 e2; subst e1; subst e2
    apply eqv_elim _ _ hv <;> intros <;> rfl
  case FPType.FPType a b c d =>
    obtain ⟨_, _, h1, h2, -⟩ := join_some hm
    obtain ⟨e1, -⟩ := pairs_if_some h1; obtain ⟨e2, -⟩ := pairs_if_some h2
    simp only [decide_eq_true_eq] at e1 e2; subst e1; subst e2
    apply eqv_elim _ _ hv <;> intros <;> rfl
  case TupleType.TupleType ts us =>
    apply eqv_elim _ _ hv <;> intros <;> simp only [Oracle.rhsWith] <;> (try rfl)
    case scalar => scalar_tac
    case tuple vs ws hvs => exact qe_eq hqa (.have_shapes hvs ⟨tys, v1, v2, rho, _, rfl, rfl, hm⟩)
  case SetType.SetType a b =>
    apply eqv_elim _ _ hv <;> intros <;> simp only [Oracle.rhsWith] <;> (try rfl)
    case scalar => scalar_tac
    case set bt bu xs ys hb hxs =>
      rw [qe_eq hqa (.all_have_shape hxs ⟨tys, v1, v2, rho, _, rfl, rfl, hm⟩)]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, distinct_eq' hR P hxs]
  case BagType.BagType a b =>
    apply eqv_elim _ _ hv <;> intros <;> simp only [Oracle.rhsWith] <;> (try rfl)
    case scalar => scalar_tac
    case bag bt bu xs ys hb hxs =>
      rw [qe_eq hqa (.bag_has_shape hxs ⟨tys, v1, v2, rho, _, rfl, rfl, hm⟩)]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, distinct_eq' hR P (bag_elems_ev hxs)]
  case MapType.MapType a c b d =>
    obtain ⟨_, _, h1, h2, -⟩ := join_some hm
    apply eqv_elim _ _ hv <;> intros <;> simp only [Oracle.rhsWith] <;> (try rfl)
    case scalar => scalar_tac
    case map kt vt kt2 vt2 xs ys dd de hk hvt hxs hd =>
      rw [qe_eq hqa (.has_shape hd ⟨tys, v1, v2, rho, _, rfl, rfl, h2⟩),
        qe_eq hqa (.map_has_shape hxs ⟨tys, v1, v2, rho, _, rfl, rfl, hm0⟩)]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, distinct_eq' hR P (map_keys_ev hxs)]
  case FunctionType.FunctionType ts a us b =>
    obtain ⟨_, _, h1, -, -⟩ := join_some hm
    have e1 : erase_all (O.resolve_all (env_types (.Env tys v1)) ts) =
        erase_all (O.resolve_all (env_types (.Env tys v2)) us) := (ep_types' hO tys h1).2
    apply eqv_elim _ _ hv <;> intros <;> simp only [Oracle.rhsWith] <;> (try rfl)
    case scalar => scalar_tac
    case closure ps1 b1 ctys vars ps2 b2 vars2 pairs hj hc =>
      have hv' := ev_closure (tys := ctys) hj hc
      have ec : erase_all (O.resolve_all (env_types (.Env ctys vars)) (param_types ps1)) =
          erase_all (O.resolve_all (env_types (.Env ctys vars2)) (param_types ps2)) :=
        closure_params hO ctys hj
      rw [ec, e1, qe_eq hqa (.function_has_shape hv' ⟨tys, v1, v2, rho, _, rfl, rfl, hm0⟩)]
  case PiType.PiType ps1 a ps2 b =>
    obtain ⟨_, _, h1, h2, -⟩ := join_some hm
    have e1 : erase_params (O.resolve_params (env_types (.Env tys v1)) ps1) =
        erase_params (O.resolve_params (env_types (.Env tys v2)) ps2) := (ep_params' hO tys h1).2
    have ep := (ep_params' hO tys h1).1
    have et := (ep_type hO tys h2).1
    apply eqv_elim _ _ hv <;> intros <;> simp only [Oracle.rhsWith] <;> (try rfl)
    case scalar => scalar_tac
    case closure qs1 b1 ctys vars qs2 b2 vars2 pairs hj hc =>
      have hv' := ev_closure (tys := ctys) hj hc
      have ec : erase_all (O.resolve_all (env_types (.Env ctys vars)) (param_types qs1)) =
          erase_all (O.resolve_all (env_types (.Env ctys vars2)) (param_types qs2)) :=
        closure_params hO ctys hj
      rw [ec, e1, ep, et,
        qe_eq hqa (.function_has_shape hv' (senv_refl_type tys v1 v2 _))]
  case SigmaType.SigmaType ps1 a ps2 b =>
    obtain ⟨_, _, h1, h2, -⟩ := join_some hm
    have ep := (ep_params' hO tys h1).1
    have et := (ep_type hO tys h2).1
    apply eqv_elim _ _ hv <;> intros <;> simp only [Oracle.rhsWith] <;> (try rfl)
    case scalar => scalar_tac
    case tuple vs ws hvs =>
      rw [ep, et]
      exact qe_eq hqa (.have_shapes hvs (senv_refl_types tys v1 v2 _))
  case ADTType.ADTType a ts b us =>
    obtain ⟨_, _, h1, h2, -⟩ := join_some hm
    obtain ⟨_, _, h3, -, -⟩ := join_some h2
    obtain ⟨e1, -⟩ := pairs_if_some h1; obtain ⟨e2, -⟩ := pairs_if_some h3
    simp only [decide_eq_true_eq] at e1 e2; subst e1; subst e2
    apply eqv_elim _ _ hv <;> intros <;> simp only [Oracle.rhsWith] <;> (try rfl)
    case adt c tps vs ws hvs =>
      obtain ⟨n, cs, ss, fs, eq, ft⟩ := P
      have et : erase_all (O.resolve_all (env_types (.Env tys v1)) ts) =
          erase_all (O.resolve_all (env_types (.Env tys v2)) ts) := rfl
      have hpar : ∀ tparams fields,
          qa (.have_shapes (.Program n cs ss fs eq ft)
            (.Env (bind_types tparams ts (env_types (.Env tys v1))) []) vs fields) =
          qa (.have_shapes (.Program n cs ss fs eq ft)
            (.Env (bind_types tparams ts (env_types (.Env tys v2))) []) ws fields) :=
        fun _ _ => qe_eq hqa (.have_shapes hvs (senv_refl_types _ _ _ _))
      rw [et]
      simp only [hpar]
  all_goals (apply eqv_elim _ _ hv <;> intros <;> simp only [Oracle.rhsWith])
  all_goals (try rfl)

omit hR in
theorem rhs_have_shapes {P : Program} {e1 e2 : Env} {vs ws : List Value} {ts us : List Ty}
    (hv : EVs vs ws) (h : SEnv (fun rho => pair_types rho ts us) e1 e2) :
    O.rhsWith qa (.have_shapes P e1 vs ts) = O.rhsWith qa (.have_shapes P e2 ws us) := by
  obtain ⟨tys, v1, v2, rho, ps, rfl, rfl, hm⟩ := h
  change equiv_values _ _ = true at hv
  cases ts <;> cases us <;> simp only [pair_types] at hm <;> (try (exfalso; simp at hm; done)) <;>
    cases vs <;> cases ws <;>
    (try simp only [values_nil_cons, values_cons_nil, Bool.false_eq_true] at hv) <;>
    simp only [Oracle.rhsWith] <;> (try rfl)
  obtain ⟨_, _, h1, h2, -⟩ := join_some hm
  simp only [values_cons, Bool.and_eq_true] at hv
  rw [qe_eq hqa (.has_shape hv.1 ⟨tys, v1, v2, rho, _, rfl, rfl, h1⟩),
    qe_eq hqa (.have_shapes hv.2 ⟨tys, v1, v2, rho, _, rfl, rfl, h2⟩)]

omit hR in
theorem rhs_all_have_shape {P : Program} {e1 e2 : Env} {vs ws : List Value} {t u : Ty}
    (hv : EVs vs ws) (h : SEnv (fun rho => pair_type rho t u) e1 e2) :
    O.rhsWith qa (.all_have_shape P e1 vs t) = O.rhsWith qa (.all_have_shape P e2 ws u) := by
  obtain ⟨tys, v1, v2, rho, ps, rfl, rfl, hm⟩ := h
  change equiv_values _ _ = true at hv
  cases vs <;> cases ws <;>
    (try simp only [values_nil_cons, values_cons_nil, Bool.false_eq_true] at hv) <;>
    simp only [Oracle.rhsWith] <;> (try rfl)
  simp only [values_cons, Bool.and_eq_true] at hv
  rw [qe_eq hqa (.has_shape hv.1 ⟨tys, v1, v2, rho, _, rfl, rfl, hm⟩),
    qe_eq hqa (.all_have_shape hv.2 ⟨tys, v1, v2, rho, _, rfl, rfl, hm⟩)]

omit hR in
theorem rhs_bag_has_shape {P : Program} {e1 e2 : Env} {xs ys : List BagEntry} {t u : Ty}
    (hv : EB xs ys) (h : SEnv (fun rho => pair_type rho t u) e1 e2) :
    O.rhsWith qa (.bag_has_shape P e1 xs t) = O.rhsWith qa (.bag_has_shape P e2 ys u) := by
  obtain ⟨tys, v1, v2, rho, ps, rfl, rfl, hm⟩ := h
  change equiv_bag _ _ = true at hv
  cases xs with
  | nil => cases ys with
    | nil => rfl
    | cons y ys => simp at hv
  | cons x xs =>
    cases ys with
    | nil => simp at hv
    | cons y ys =>
      obtain ⟨a, n⟩ := x
      obtain ⟨b, m⟩ := y
      simp only [bag_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨rfl, hab⟩, hrest⟩ := hv
      simp only [Oracle.rhsWith]
      rw [qe_eq hqa (.has_shape hab ⟨tys, v1, v2, rho, _, rfl, rfl, hm⟩),
        qe_eq hqa (.bag_has_shape hrest ⟨tys, v1, v2, rho, _, rfl, rfl, hm⟩)]

omit hR in
theorem rhs_map_has_shape {P : Program} {e1 e2 : Env} {xs ys : List MapEntry} {t u t' u' : Ty}
    (hv : EM xs ys) (h : SEnv (fun rho => pair_type rho (.MapType t u) (.MapType t' u')) e1 e2) :
    O.rhsWith qa (.map_has_shape P e1 xs t u) = O.rhsWith qa (.map_has_shape P e2 ys t' u') := by
  obtain ⟨tys, v1, v2, rho, ps, rfl, rfl, hm⟩ := h
  have hm0 := hm
  simp only [pair_type] at hm
  obtain ⟨_, _, h1, h2, -⟩ := join_some hm
  change equiv_map _ _ = true at hv
  cases xs with
  | nil => cases ys with
    | nil => rfl
    | cons y ys => simp at hv
  | cons x xs =>
    cases ys with
    | nil => simp at hv
    | cons y ys =>
      obtain ⟨k, a⟩ := x
      obtain ⟨l, b⟩ := y
      simp only [map_cons, Bool.and_eq_true] at hv
      obtain ⟨⟨hk, hab⟩, hrest⟩ := hv
      simp only [Oracle.rhsWith]
      rw [qe_eq hqa (.has_shape hk ⟨tys, v1, v2, rho, _, rfl, rfl, h1⟩),
        qe_eq hqa (.has_shape hab ⟨tys, v1, v2, rho, _, rfl, rfl, h2⟩),
        qe_eq hqa (.map_has_shape hrest ⟨tys, v1, v2, rho, _, rfl, rfl, hm0⟩)]

theorem rhs_function_has_shape {P : Program} {e1 e2 : Env} {f g : Value} {ts us : List Ty}
    {a b : Ty} (hf : EV f g)
    (h : SEnv (fun rho => pair_type rho (.FunctionType ts a) (.FunctionType us b)) e1 e2) :
    O.rhsWith qa (.function_has_shape P e1 f ts a) =
      O.rhsWith qa (.function_has_shape P e2 g us b) := by
  obtain ⟨tys, v1, v2, rho, ps, rfl, rfl, hm⟩ := h
  simp only [pair_type] at hm
  obtain ⟨_, _, h1, h2, -⟩ := join_some hm
  simp only [Oracle.rhsWith, decide_eq_decide, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not]
  refine forall_congr' fun vs => ?_
  have hs := qe_eq hqa (.have_shapes (P := P) (values_refl' vs) ⟨tys, v1, v2, rho, _, rfl, rfl, h1⟩)
  rw [hs]
  have := ok_forall_iff (p := fun r => qa (.have_shapes P (.Env tys v2) vs us) = false ∨
      qa (.has_shape P (.Env tys v1) r a) = true)
    (p' := fun r => qa (.have_shapes P (.Env tys v2) vs us) = false ∨
      qa (.has_shape P (.Env tys v2) r b) = true)
    (fun n => apply_rr' hR hqa (P := P) (gd := true) hf (values_refl' vs) n)
    (fun r r' hr => by rw [qe_eq hqa (.has_shape hr ⟨tys, v1, v2, rho, _, rfl, rfl, h2⟩)])
  simpa only [not_or_iff_imp] using this

theorem rhs_function_has_type (hO : O.SoundRest) {P : Program} {e1 e2 : Env} {f g : Value}
    {ts us : List Ty} {a b : Ty} (hf : EV f g)
    (h : EnvM (fun rho => pair_type rho (.FunctionType ts a) (.FunctionType us b)) e1 e2) :
    O.rhsWith qa (.function_has_type P e1 f ts a) =
      O.rhsWith qa (.function_has_type P e2 g us b) := by
  have h0 := h
  obtain ⟨tys, v1, v2, rho, rfl, rfl, hG⟩ := h
  simp only [pair_type] at hG
  obtain ⟨h1, h2⟩ := G.join_iff.1 hG
  obtain ⟨_, hp1, -⟩ := id h1
  obtain ⟨_, hp2, -⟩ := id h2
  have ets := (ep_types' hO tys hp1).1
  have eab := (ep_type hO tys hp2).1
  simp only [Oracle.rhsWith, decide_eq_decide, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true, decide_eq_false_iff_not]
  refine forall_congr' fun vs => ?_
  rw [ets, eab,
    qe_eq hqa (.have_shapes (P := P) (values_refl' vs) (senv_refl_types tys v1 v2 _)),
    qe_eq hqa (.have_types (P := P) (values_refl' vs)
      (envm_closed h0 fun rho => closed_erase_all us rho)),
    qe_eq hqa (.have_types (P := P) (values_refl' vs) ⟨tys, v1, v2, rho, rfl, rfl, h1⟩)]
  simp only [not_or_iff_imp]
  refine ok_forall_iff (fun n => apply_rr' hR hqa hf (values_refl' vs) n) fun r r' hr => ?_
  rw [qe_eq hqa (.has_shape (P := P) hr (senv_refl_type tys v1 v2 _)),
    qe_eq hqa (.has_type (P := P) hr (envm_closed h0 fun rho => closed_erase b rho)),
    qe_eq hqa (.has_type (P := P) hr ⟨tys, v1, v2, rho, rfl, rfl, h2⟩)]

theorem rhs_pi_has_type (hO : O.SoundRest) {P : Program} {e1 e2 : Env} {f g : Value}
    {ps1 ps2 : List Param} {a b : Ty} (hf : EV f g)
    (h : EnvM (fun rho => pair_type rho (.PiType ps1 a) (.PiType ps2 b)) e1 e2) :
    O.rhsWith qa (.pi_has_type P e1 f ps1 a) = O.rhsWith qa (.pi_has_type P e2 g ps2 b) := by
  have h0 := h
  obtain ⟨tys, v1, v2, rho, rfl, rfl, hG⟩ := h
  simp only [pair_type] at hG
  obtain ⟨h1, h2⟩ := G.join_iff.1 hG
  obtain ⟨_, hp1, -⟩ := id h1
  obtain ⟨xs, hp2, hrel⟩ := id h2
  have eps := (ep_params' hO tys hp1).1
  have eab := (ep_type hO tys hp2).1
  have hlen := params_length hp1
  simp only [Oracle.rhsWith, decide_eq_decide]
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_false_iff_not,
    decide_eq_true_eq, env_types, env_vars]
  refine forall_congr' fun vs => ?_
  rw [eps, eab,
    qe_eq hqa (.have_shapes (P := P) (values_refl' vs) (senv_refl_types tys v1 v2 _)),
    qe_eq hqa (.have_types (P := P) (values_refl' vs)
      (envm_closed h0 fun rho => closed_erase_params ps2 rho)),
    qe_eq hqa (.params_have_types (P := P) (values_refl' vs) ⟨tys, v1, v2, rho, rfl, rfl, h1⟩)]
  rcases bind_cases (param_ids ps1) vs with ⟨bs1, hb1, hl1⟩ | ⟨hb1, hl1⟩ <;>
    rcases bind_cases (param_ids ps2) vs with ⟨bs2, hb2, hl2⟩ | ⟨hb2, hl2⟩
  · simp only [bind_forall' hb1, bind_forall' hb2, not_or_iff_imp]
    refine ok_forall_iff (fun n => apply_rr' hR hqa hf (values_refl' vs) n) fun r r' hr => ?_
    have hrel' := hrel.binds ps1 ps2 vs vs bs1 bs2 hb1 hb2 (values_refl' vs)
    rw [qe_eq hqa (.has_shape (P := P) hr (senv_refl_type tys v1 v2 _)),
      qe_eq hqa (.has_type (P := P) hr (envm_closed h0 fun rho => closed_erase b rho)),
      qe_eq hqa (.has_type (P := P) hr ⟨tys, _, _, _, rfl, rfl, xs, hp2, hrel'⟩)]
  · omega
  · omega
  · simp [hb1, hb2]

theorem rhs_function_terminates {P : Program} {e1 e2 : Env} {f g : Value} {ts us : List Ty}
    (hf : EV f g) (h : EnvM (fun rho => pair_types rho ts us) e1 e2) :
    O.rhsWith qa (.function_terminates P e1 f ts) =
      O.rhsWith qa (.function_terminates P e2 g us) := by
  obtain ⟨n, cs, ss, fs, eq, ft⟩ := P
  cases ft
  · rfl
  · simp only [Oracle.rhsWith, decide_eq_decide, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq]
    refine forall_congr' fun vs => ?_
    rw [qe_eq hqa (.have_types (values_refl' vs) h)]
    exact or_congr Iff.rfl (ok_some_iff fun n => apply_rr' hR hqa hf (values_refl' vs) n)

theorem rhs_pi_terminates {P : Program} {e1 e2 : Env} {f g : Value} {ps qs : List Param}
    (hf : EV f g) (h : EnvM (fun rho => pair_params rho ps qs) e1 e2) :
    O.rhsWith qa (.pi_terminates P e1 f ps) = O.rhsWith qa (.pi_terminates P e2 g qs) := by
  obtain ⟨n, cs, ss, fs, eq, ft⟩ := P
  cases ft
  · rfl
  · simp only [Oracle.rhsWith, decide_eq_decide, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq]
    refine forall_congr' fun vs => ?_
    rw [qe_eq hqa (.params_have_types (values_refl' vs) h)]
    exact or_congr Iff.rfl (ok_some_iff fun n => apply_rr' hR hqa hf (values_refl' vs) n)

end

end Inox.QEquiv
