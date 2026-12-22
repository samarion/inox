/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Unused.Calls

/-!
# Matching expressions reach the same definitions

A match of two expressions (`pair_expr`) pairs their variables and unfolds the type parameters that
the environments bind, so it keeps `RE`, and that of two types keeps `RD`.
-/

namespace Inox.Unused
open Inox.Semantics Inox.Equivalent Inox.QEquiv

variable {C : Reach} {tys1 tys2 : List TypeBinding}

theorem REs_pair : ∀ {es fs : List Expr} {rho ps : List IdPair},
    pair_exprs tys1 tys2 rho es fs = some ps →
    (∀ e ∈ es, ∀ f rho ps, pair_expr tys1 tys2 rho e f = some ps → RE C (TyOk C tys1) e →
      RE C (TyOk C tys2) f) → REs C (TyOk C tys1) es → REs C (TyOk C tys2) fs
  | [], [], _, _, _, _, _ => by simp only [REs]
  | [], _ :: _, _, _, h, _, _ => by simp [pair_exprs] at h
  | _ :: _, [], _, _, h, _, _ => by simp [pair_exprs] at h
  | e :: es, f :: fs, rho, ps, h, hE, hr => by
    simp only [pair_exprs, join_iff] at h
    obtain ⟨xs, ys, h1, h2, -⟩ := h
    simp only [REs] at hr ⊢
    exact ⟨hE e List.mem_cons_self f rho xs h1 hr.1,
      REs_pair h2 (fun a ha => hE a (List.mem_cons_of_mem _ ha)) hr.2⟩

theorem REp_pair : ∀ {es fs : List ExprPair} {rho ps : List IdPair},
    pair_entries tys1 tys2 rho es fs = some ps →
    (∀ a b, ExprPair.ExprPair a b ∈ es →
      (∀ f rho ps, pair_expr tys1 tys2 rho a f = some ps → RE C (TyOk C tys1) a →
        RE C (TyOk C tys2) f) ∧
      (∀ f rho ps, pair_expr tys1 tys2 rho b f = some ps → RE C (TyOk C tys1) b →
        RE C (TyOk C tys2) f)) → REp C (TyOk C tys1) es → REp C (TyOk C tys2) fs
  | [], [], _, _, _, _, _ => by rw [REp]; trivial
  | [], _ :: _, _, _, h, _, _ => by simp [pair_entries] at h
  | .ExprPair _ _ :: _, [], _, _, h, _, _ => by simp [pair_entries] at h
  | .ExprPair a b :: es, .ExprPair c d :: fs, rho, ps, h, hE, hr => by
    simp only [pair_entries, join_iff] at h
    obtain ⟨xs, ys, ⟨x1, x2, h1, h2, -⟩, h3, -⟩ := h
    simp only [REp] at hr ⊢
    have hab := hE a b List.mem_cons_self
    exact ⟨hab.1 c rho x1 h1 hr.1, hab.2 d rho x2 h2 hr.2.1,
      REp_pair h3 (fun a b ha => hE a b (List.mem_cons_of_mem _ ha)) hr.2.2⟩

theorem RDat_pair : ∀ {ts us : List Ty} {rho ps : List IdPair} {dom : Nat → Prop},
    pair_types tys1 tys2 rho ts us = some ps →
    (∀ t ∈ ts, ∀ u rho ps, pair_type tys1 tys2 rho t u = some ps → RD C (TyOk C tys1) t →
      RD C (TyOk C tys2) u) → RDat C (TyOk C tys1) dom ts → RDat C (TyOk C tys2) dom us
  | [], [], _, _, _, _, _, _ => by simp only [RDat]
  | [], _ :: _, _, _, _, h, _, _ => by simp [pair_types] at h
  | _ :: _, [], _, _, _, h, _, _ => by simp [pair_types] at h
  | t :: ts, u :: us, rho, ps, _, h, hE, hr => by
    simp only [pair_types, join_iff] at h
    obtain ⟨xs, ys, h1, h2, -⟩ := h
    simp only [RDat] at hr ⊢
    exact ⟨fun h0 => hE t List.mem_cons_self u rho xs h1 (hr.1 h0),
      RDat_pair h2 (fun a ha => hE a (List.mem_cons_of_mem _ ha)) hr.2⟩

theorem RDs_RDat {δ : Id → Prop} : ∀ {ts : List Ty}, RDs C δ ts ↔ RDat C δ (fun _ => True) ts
  | [] => by simp only [RDs, RDat]
  | t :: ts => by simp only [RDs, RDat, RDs_RDat (ts := ts), true_implies]

theorem RDps_pair : ∀ {ps qs : List Param} {rho xs : List IdPair},
    pair_params tys1 tys2 rho ps qs = some xs →
    (∀ x t, Param.Param x t ∈ ps → ∀ u rho ps, pair_type tys1 tys2 rho t u = some ps →
      RD C (TyOk C tys1) t → RD C (TyOk C tys2) u) →
    RDps C (TyOk C tys1) ps → RDps C (TyOk C tys2) qs
  | [], [], _, _, _, _, _ => by rw [RDps]; trivial
  | [], _ :: _, _, _, h, _, _ => by simp [pair_params] at h
  | .Param _ _ :: _, [], _, _, h, _, _ => by simp [pair_params] at h
  | .Param x t :: ps, .Param y u :: qs, rho, ps', h, hE, hr => by
    simp only [pair_params, join_iff] at h
    obtain ⟨xs, ys, h1, h2, -⟩ := h
    simp only [RDps] at hr ⊢
    exact ⟨hE x t List.mem_cons_self u rho xs h1 hr.1,
      RDps_pair h2 (fun x a ha => hE x a (List.mem_cons_of_mem _ ha)) hr.2⟩

theorem closed_some {p : Option (List IdPair)} {xs : List IdPair} (h : closed_pairs p = some xs) :
    ∃ ys, p = some ys := by
  cases p with
  | none => cases h
  | some ys => exact ⟨ys, rfl⟩

theorem forget_some' {p : Option (List IdPair)} {xs : List IdPair} (h : forget_pairs p = some xs) :
    ∃ ys, p = some ys := by
  cases p with
  | none => cases h
  | some ys => exact ⟨ys, rfl⟩

theorem not_bound_none {tys : List TypeBinding} {x : Id} (h : ¬bound tys (.TypeParameter x) = true) :
    lookup_type tys x = none := by
  cases hl : lookup_type tys x with
  | none => rfl
  | some b => obtain ⟨b, c, d⟩ := b; exact absurd (bound_iff.2 ⟨_, _, _, hl⟩) h

set_option hygiene false in
/-- A part of the expression, with what the match says of it. -/
macro "pair_part" : tactic => `(tactic| first
  | assumption
  | (refine hE _ ?_ _ _ _ (by assumption) ?_ <;> first | assumption | omega)
  | (refine hT _ ?_ _ _ _ (by assumption) ?_ <;> first | assumption | omega)
  | (refine hEs (by assumption) ?_ ?_ <;> first | assumption | omega)
  | (refine hEp (by assumption) ?_ ?_ <;> first | assumption | omega)
  | (refine hTs (by assumption) ?_ ?_ <;> first | assumption | omega)
  | (refine hTps (by assumption) ?_ ?_ <;> first | assumption | omega))

set_option maxHeartbeats 4000000 in
theorem RE_pair_k : ∀ (n : Nat) (tys1 tys2 : List TypeBinding), sizeOf tys1 + sizeOf tys2 < n →
    ∀ s : Nat,
    (∀ e : Expr, sizeOf e < s → ∀ f rho ps, pair_expr tys1 tys2 rho e f = some ps →
      RE C (TyOk C tys1) e → RE C (TyOk C tys2) f) ∧
    (∀ t : Ty, sizeOf t < s → ∀ u rho ps, pair_type tys1 tys2 rho t u = some ps →
      RD C (TyOk C tys1) t → RD C (TyOk C tys2) u)
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, tys1, tys2, hn, s => by
    have ihO : ∀ a b, sizeOf a + sizeOf b < n → ∀ t u rho ps, pair_type a b rho t u = some ps →
        RD C (TyOk C a) t → RD C (TyOk C b) u := fun a b h t =>
      (RE_pair_k n a b h (sizeOf t + 1)).2 t (Nat.lt_succ_self _)
    induction s with
    | zero => exact ⟨fun e hs => by omega, fun t hs => by omega⟩
    | succ s ih =>
      obtain ⟨hE, hT⟩ := ih
      have hEs : ∀ {es fs rho ps}, pair_exprs tys1 tys2 rho es fs = some ps → sizeOf es < s + 1 →
          REs C (TyOk C tys1) es → REs C (TyOk C tys2) fs := fun h hs =>
        REs_pair h fun e he => hE e (by have := List.sizeOf_lt_of_mem he; omega)
      have hEp : ∀ {es fs rho ps}, pair_entries tys1 tys2 rho es fs = some ps → sizeOf es < s + 1 →
          REp C (TyOk C tys1) es → REp C (TyOk C tys2) fs := fun h hs =>
        REp_pair h fun a b he => by
          have := List.sizeOf_lt_of_mem he
          simp only [ExprPair.ExprPair.sizeOf_spec] at this
          exact ⟨hE a (by omega), hE b (by omega)⟩
      have hTs : ∀ {ts us rho ps dom}, pair_types tys1 tys2 rho ts us = some ps → sizeOf ts < s + 1 →
          RDat C (TyOk C tys1) dom ts → RDat C (TyOk C tys2) dom us := fun h hs =>
        RDat_pair h fun t ht => hT t (by have := List.sizeOf_lt_of_mem ht; omega)
      have hTps : ∀ {ps qs rho xs}, pair_params tys1 tys2 rho ps qs = some xs → sizeOf ps < s + 1 →
          RDps C (TyOk C tys1) ps → RDps C (TyOk C tys2) qs := fun h hs =>
        RDps_pair h fun x t ht => hT t (by have := param_size ht; omega)
      constructor
      · intro e hs f rho ps h hr
        cases e <;> (simp at hs) <;> unfold pair_expr at h <;> (split at h) <;>
          (try (cases h; done))
        all_goals (try simp only [join_iff, pairs_if_iff, decide_eq_true_eq, Option.some.injEq] at h)
        all_goals (try casesm* ∃ _, _, _ ∧ _)
        all_goals (subst_vars)
        all_goals simp only [RE] at hr ⊢
        all_goals (try casesm* _ ∧ _)
        all_goals (try refine And.intro ?_ ?_)
        all_goals (try refine And.intro ?_ ?_)
        all_goals (try refine And.intro ?_ ?_)
        all_goals first
          | pair_part
          | (intro hx
             refine hTps (by assumption) ?_ (‹C.ext → RDps C _ _› hx)
             omega)
      · intro t hs u rho ps h hr
        rw [pair_type_unfold] at h
        by_cases h1 : bound tys1 t = true
        · obtain ⟨x, rfl⟩ := bound_tp h1
          obtain ⟨a, t1, tenv, hl1⟩ := bound_iff.1 h1
          have s1 := Inox.Equivalent.lookup_type_size hl1
          simp only [RD] at hr
          have hr' := (tyOk_some hl1).1 hr
          rw [ite_eq_left h1] at h
          by_cases h2 : bound tys2 u = true
          · obtain ⟨y, rfl⟩ := bound_tp h2
            obtain ⟨b, u1, uenv, hl2⟩ := bound_iff.1 h2
            have s2 := Inox.Equivalent.lookup_type_size hl2
            rw [ite_eq_left h2, bound_left_eq, hl1] at h
            dsimp only at h
            rw [bound_right_eq, hl2] at h
            obtain ⟨ys, h⟩ := forget_some' h
            rw [RD]
            exact (tyOk_some hl2).2 (ihO tenv uenv (by omega) t1 u1 _ _ h hr')
          · rw [ite_eq_right h2, unfold_left_eq, hl1] at h
            obtain ⟨ys, h⟩ := closed_some h
            exact ihO tenv tys2 (by omega) t1 u _ _ h hr'
        · rw [ite_eq_right h1] at h
          by_cases h2 : bound tys2 u = true
          · obtain ⟨y, rfl⟩ := bound_tp h2
            obtain ⟨b, u1, uenv, hl2⟩ := bound_iff.1 h2
            have s2 := Inox.Equivalent.lookup_type_size hl2
            rw [ite_eq_left h2, unfold_right_eq, hl2] at h
            obtain ⟨ys, h⟩ := closed_some h
            rw [RD]
            exact (tyOk_some hl2).2 (ihO tys1 uenv (by omega) t u1 _ _ h hr)
          · rw [ite_eq_right h2] at h
            cases t <;> (simp at hs) <;> unfold pair_shape at h <;> (split at h) <;>
              (try (cases h; done))
            all_goals (try simp only [join_iff, pairs_if_iff, decide_eq_true_eq, Option.some.injEq] at h)
            all_goals (try casesm* ∃ _, _, _ ∧ _)
            all_goals (subst_vars)
            all_goals simp only [RD, RDs_RDat] at hr ⊢
            all_goals (try casesm* _ ∧ _)
            all_goals (try refine And.intro ?_ ?_)
            all_goals first
              | pair_part
              | exact tyOk_none (not_bound_none h2)

theorem RE_pair {e f : Expr} {rho ps : List IdPair} (h : pair_expr tys1 tys2 rho e f = some ps)
    (hr : RE C (TyOk C tys1) e) : RE C (TyOk C tys2) f :=
  (RE_pair_k _ tys1 tys2 (Nat.lt_succ_self _) _).1 e (Nat.lt_succ_self _) f rho ps h hr

theorem RD_pair {t u : Ty} {rho ps : List IdPair} (h : pair_type tys1 tys2 rho t u = some ps)
    (hr : RD C (TyOk C tys1) t) : RD C (TyOk C tys2) u :=
  (RE_pair_k _ tys1 tys2 (Nat.lt_succ_self _) _).2 t (Nat.lt_succ_self _) u rho ps h hr

theorem RDat_pair' {ts us : List Ty} {rho ps : List IdPair} {dom : Nat → Prop}
    (h : pair_types tys1 tys2 rho ts us = some ps) (hr : RDat C (TyOk C tys1) dom ts) :
    RDat C (TyOk C tys2) dom us := RDat_pair h (fun _ _ _ _ _ => RD_pair) hr

theorem RDps_pair' {ps qs : List Param} {rho xs : List IdPair}
    (h : pair_params tys1 tys2 rho ps qs = some xs) (hr : RDps C (TyOk C tys1) ps) :
    RDps C (TyOk C tys2) qs := RDps_pair h (fun _ _ _ _ _ _ => RD_pair) hr

end Inox.Unused
