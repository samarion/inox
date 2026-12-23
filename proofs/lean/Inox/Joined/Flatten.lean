/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.LocalTyping
import Inox.TypingClass
import Inox.FLocal
import Inox.Joined.Never
import Inox.Steps.Quant

/-!
# Nested quantifiers

A quantifier over `ps` of a quantifier over `qs` of `b` that holds is one over `ps ++ qs` of `b`
that holds (`forall_flatten`), whatever the types of the parameters are, those of `qs` that read the
values of `ps` among them, where the names of the parameters are distinct. A quantifier always has a
truth value or none, but never gets stuck, so no instance of the outer one is skipped.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Local
open Inox.Steps.Quant (append_env_append param_ids_append bind_all_append lookup_append_comm)
open Inox.Simplified (bind_of_length param_ids_length)

section
variable {G : Graph} {O : Oracle} {P PW : Program}

/-- The typing of values of parameters is determined `false` where that of the first ones is. -/
theorem pht_false_left (hO : O.Sound) (hTW : O.TypingWF PW) {ws : List Value} {qs : List Param} :
    ∀ {ps : List Param} {us : List Value} {env : Env}, us.length = ps.length →
      O.DetC QEquiv.SQ (.params_have_types P env us ps) false →
      O.DetC QEquiv.SQ (.params_have_types P env (us ++ ws) (ps ++ qs)) false
  | [], [], env, _, h => by
    have h1 := hTW.detC _ _ h
    simp only [Oracle.answer, Inox.Steps.Quant.pht_nil hO env] at h1
    cases h1
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl
  | .Param x T :: ps, u :: us, env, hl, h => by
    rcases hTW.params_cons_false_inv h with h | h
    · exact hTW.step fun qa hqa => by
        simp only [List.cons_append, Oracle.rhsWith, hqa.2 _ _ h, Bool.false_and]
    · exact hTW.params_cons_false_tail (pht_false_left hO hTW (by simpa using hl) h)

/-- The typing of values of parameters is determined `false` where that of the last ones is, where
the first ones have their values. -/
theorem pht_false_right (hTW : O.TypingWF PW) {ws : List Value} {qs : List Param}
    {tys : List TypeBinding} :
    ∀ {ps : List Param} {us : List Value} {bs V : List Binding}, (param_ids ps).Nodup →
      bind_all (param_ids ps) us = .Ok bs →
      O.DetC QEquiv.SQ (.params_have_types P (.Env tys (append_env bs V)) ws qs) false →
      O.DetC QEquiv.SQ (.params_have_types P (.Env tys V) (us ++ ws) (ps ++ qs)) false
  | [], [], bs, V, _, hb, h => by
    simp only [param_ids, bind_all, Result.Ok.injEq] at hb
    subst hb
    exact h
  | [], _ :: _, _, _, _, hb, _ => by simp [param_ids, bind_all] at hb
  | .Param _ _ :: _, [], _, _, _, hb, _ => by simp [param_ids, bind_all] at hb
  | .Param x T :: ps, u :: us, bs, V, hn, hb, h => by
    simp only [param_ids, List.nodup_cons] at hn
    simp only [param_ids, bind_all] at hb
    split at hb
    · next bs' hb' =>
      cases hb
      refine hTW.params_cons_false_tail (x := x) (t := T) (v := u)
        (pht_false_right hTW (V := .Binding x u :: V) hn.2 hb' (h.inv hTW.rhs_sq ?_))
      refine sq_pht_agree fun z _ => ?_
      refine lookup_append_comm V [.Binding x u] bs' (fun y hy => ?_) z
      rw [Inox.Scoped.bind_all_keys hb']
      simp only [Inox.Scoped.bkeys, List.mem_singleton] at hy
      rw [hy]
      exact hn.1
    all_goals cases hb

/-- Values are open for parameters in what a quantifier over them captures of an environment where
they are in the environment. -/
theorem sq_pht_capture {tys : List TypeBinding} {vars : List Binding} {vs : List Value}
    {ps : List Param} :
    QEquiv.SQ (.params_have_types P (capture (.Env tys vars) (.Forall ps (.BooleanLiteral true))) vs ps)
      (.params_have_types P (.Env tys vars) vs ps) := by
  have hc : capture (.Env tys vars) (.Forall ps (.BooleanLiteral true)) =
      .Env tys (env_vars (capture (.Env tys vars) (.Forall ps (.BooleanLiteral true)))) := by
    simp [capture, env_vars]
  rw [hc]
  exact sq_pht_agree fun z hz => agree_capture _ tys vars z (by simp [occurs_free, hz])

/-- Values that the typing of parameters doesn't rule out: it isn't determined `false`. -/
theorem openVals_iff (hTW : O.TypingWF PW) {tys : List TypeBinding} {vars : List Binding}
    {vs : List Value} {ps : List Param} :
    (O.WFC (.params_have_types P (capture (.Env tys vars) (.Forall ps (.BooleanLiteral true))) vs ps) →
      O.params_have_types P (capture (.Env tys vars) (.Forall ps (.BooleanLiteral true))) vs ps = true) ↔
      ¬O.DetC QEquiv.SQ (.params_have_types P (.Env tys vars) vs ps) false := by
  constructor
  · intro h hf
    have hf := hf.inv hTW.rhs_sq (QEquiv.sq_equivalence.symm sq_pht_capture)
    have h1 := h ⟨_, hf⟩
    have h2 := hTW.detC _ _ hf
    simp only [Oracle.answer] at h2
    rw [h1] at h2
    cases h2
  · rintro h ⟨β, hβ⟩
    cases β with
    | true => exact hTW.detC _ _ hβ
    | false => exact absurd (hβ.inv hTW.rhs_sq sq_pht_capture) h

/-- A quantifier of a quantifier that holds is one over the parameters of both that holds. -/
theorem forall_flatten (hO : O.Sound) (hTW : O.TypingWF PW) {ps qs : List Param} {b : Expr}
    (hn : (param_ids (ps ++ qs)).Nodup) {f : Int} {env : Env}
    (h : ftruth G O P f env (.Forall ps (.Forall qs b)) = .Ok true) :
    ftruth G O P f env (.Forall (ps ++ qs) b) = .Ok true := by
  obtain ⟨tys, vars⟩ := env
  rw [param_ids_append, List.nodup_append] at hn
  obtain ⟨hnp, -, hd⟩ := hn
  rw [Inox.FMono.ftruth_forall] at h ⊢
  have ht := (Inox.FLocal.asmC_true_iff hO).1 h
  refine (Inox.FLocal.asmC_true_iff hO).2 fun vs hvs hns => ?_
  have hl := hTW.length_of_open hvs
  rw [openVals_iff hTW] at hvs
  rw [List.length_append] at hl
  obtain ⟨us, ws, rfl, hlu⟩ : ∃ us ws, vs = us ++ ws ∧ us.length = ps.length :=
    ⟨vs.take ps.length, vs.drop ps.length, (List.take_append_drop _ _).symm, by
      rw [List.length_take]; omega⟩
  have hlw : ws.length = qs.length := by rw [List.length_append] at hl; omega
  obtain ⟨bs, hbs⟩ := bind_of_length (param_ids ps) us (by rw [param_ids_length]; exact hlu)
  obtain ⟨cs, hcs⟩ := bind_of_length (param_ids qs) ws (by rw [param_ids_length]; exact hlw)
  have hb : bind_all (param_ids (ps ++ qs)) (us ++ ws) = .Ok (bs ++ cs) := by
    rw [param_ids_append]; exact bind_all_append hbs hcs
  have hag : ∀ y, lookup_var (append_env bs (append_env cs vars)) y =
      lookup_var (append_env cs (append_env bs vars)) y :=
    lookup_append_comm vars bs cs fun y hy hy' => by
      rw [Inox.Scoped.bind_all_keys hbs] at hy
      rw [Inox.Scoped.bind_all_keys hcs] at hy'
      exact hd y hy y hy' rfl
  obtain ⟨m, hm⟩ := ht us ((openVals_iff hTW).2 fun hf => hvs (pht_false_left hO hTW hlu hf))
    fun _ _ ⟨m, hm⟩ => by
      simp only [finstanceA, hbs] at hm
      rw [Inox.FMono.feval_forall] at hm
      cases hm
  simp only [ftinstanceA, hbs] at hm
  rw [Inox.FMono.ftruth_forall] at hm
  obtain ⟨m', hm'⟩ := (Inox.FLocal.asmC_true_iff hO).1 hm ws
    ((openVals_iff hTW).2 fun hf => hvs (pht_false_right hTW hnp hbs hf))
    fun hp _ ⟨m, hm⟩ => hns hp ⟨_, hb⟩ ⟨m, by
      simp only [finstanceA, hcs] at hm
      simp only [finstanceA, hb]
      rw [append_env_append, ← hm]
      exact (Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).1 b (Nat.lt_succ_self _) m tys _ _
        (fun y _ => hag y)⟩
  refine ⟨m', ?_⟩
  simp only [ftinstanceA, hcs] at hm'
  simp only [ftinstanceA, hb]
  rw [append_env_append, ← hm']
  exact (Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).2 b (Nat.lt_succ_self _) m' tys _ _
    (fun y _ => hag y)

/-- A quantifier of a conjunction of propositions that holds is one of each of them that holds: a
proposition doesn't get stuck, so no instance is skipped. -/
theorem forall_propAnd_mem (hO : O.Sound) {ps : List Param} {bs : List Expr} {b : Expr}
    (hb : b ∈ bs) {f : Int} {env : Env}
    (h : ftruth G O P f env (.Forall ps (.PropAnd bs)) = .Ok true) :
    ftruth G O P f env (.Forall ps b) = .Ok true := by
  obtain ⟨tys, vars⟩ := env
  rw [Inox.FMono.ftruth_forall] at h ⊢
  refine (Inox.FLocal.asmC_true_iff hO).2 fun vs hvs _ => ?_
  obtain ⟨m, hm⟩ := (Inox.FLocal.asmC_true_iff hO).1 h vs hvs fun _ _ ⟨m, hm⟩ => by
    simp only [finstanceA] at hm
    split at hm <;> simp_all [fevalA]
  refine ⟨m, ?_⟩
  simp only [ftinstanceA] at hm ⊢
  split at hm
  · next hbs =>
    rw [ftruthA] at hm
    exact ftruth_allA_parts hm b hb
  · cases hm
  · cases hm

end

end Inox.Joined
