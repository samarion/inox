/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.FreeVarsComplete
public import Inox.FLocal
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Lets of the parameters of a call

A body under lets of the parameters of a function to the arguments of a call (`letArgs`), where
no parameter is free in the arguments after its own (`argsApart`), evaluates as the body in the
bindings of the parameters to the values of the arguments (`letArgs_eval`, `unfold_env`).
-/

namespace Inox.Joined

open Inox.Semantics

/-- `b` under lets of `ids` for the terms of `args`. -/
def letArgs : List Id → List Expr → Expr → Expr
  | x :: ids, a :: args, b => .Let x a (letArgs ids args b)
  | _, _, b => b

/-- Whether the parameters `ids` are different, and none is free in the arguments after its own. -/
def argsApart : List Id → List Expr → Bool
  | [], [] => true
  | x :: ids, _ :: args => !ids.contains x && args.all (fun a => !occurs_free x a) && argsApart ids args
  | _, _ => false

section
variable {O : Oracle} {P : Program}

/-- A variable that isn't a parameter has its value outside of the bindings of the parameters. -/
theorem lookup_bind_out : ∀ {ids : List Id} {us : List Value} {bs : List Binding}
    (vars : List Binding) {x : Id}, bind_all ids us = .Ok bs → x ∉ ids →
    lookup_var (append_env bs vars) x = lookup_var vars x
  | [], [], bs, vars, x, h, _ => by simp [bind_all] at h; subst h; simp [append_env]
  | [], _ :: _, _, _, _, h, _ => by simp [bind_all] at h
  | _ :: _, [], _, _, _, h, _ => by simp [bind_all] at h
  | y :: ids, v :: us, bs, vars, x, h, hx => by
    simp only [List.mem_cons, not_or] at hx
    simp only [bind_all] at h
    cases hr : bind_all ids us with
    | Ok rest =>
      rw [hr] at h
      cases h
      simp only [append_env, lookup_var, hx.1, dite_false]
      exact lookup_bind_out vars hr hx.2
    | _ => rw [hr] at h; cases h

theorem append_env_eq : ∀ bs vars : List Binding, append_env bs vars = bs ++ vars
  | [], _ => by rw [append_env]; rfl
  | b :: bs, vars => by rw [append_env, append_env_eq bs vars]; rfl

/-- Bound variables have the same values whatever is bound outside of them. -/
theorem lookup_bind_in {ids : List Id} {us : List Value} {bs : List Binding} (vs vs' : List Binding)
    {x : Id} (h : bind_all ids us = .Ok bs) (hx : x ∈ ids) :
    lookup_var (append_env bs vs) x = lookup_var (append_env bs vs') x := by
  induction ids generalizing us bs with
  | nil => cases hx
  | cons y ids ih =>
    cases us with
    | nil => simp [bind_all] at h
    | cons u us =>
      simp only [bind_all] at h
      split at h
      · next bs' hb =>
        cases h
        simp only [append_env, lookup_var]
        split
        · rfl
        · next hxy => exact ih hb ((List.mem_cons.1 hx).resolve_left hxy)
      all_goals cases h

/-- Lets of parameters for arguments evaluate the arguments from left to right, and then the body
where the parameters have their values. -/
theorem letArgs_eval {k : Int} {tys : List TypeBinding} {vs : List Binding} {b : Expr} :
    ∀ {ids : List Id} {args : List Expr} {vs' : List Binding}, argsApart ids args = true →
      (∀ a ∈ args, Inox.Local.Agree a vs vs') →
      match feval_list noGraph O P k (.Env tys vs) args with
      | .Ok xs => ∃ bs vs'', bind_all ids xs = .Ok bs ∧
          (∀ z, lookup_var vs'' z = lookup_var (append_env bs vs') z) ∧
          feval noGraph O P k (.Env tys vs') (letArgs ids args b) =
            feval noGraph O P k (.Env tys vs'') b
      | .Stuck => feval noGraph O P k (.Env tys vs') (letArgs ids args b) = .Stuck
      | .OutOfFuel => feval noGraph O P k (.Env tys vs') (letArgs ids args b) = .OutOfFuel
  | [], [], vs', _, _ => by
    simp only [feval_listA]
    exact ⟨[], vs', rfl, fun _ => rfl, rfl⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp [argsApart] at h
  | x :: ids, a :: args, vs', h, ha => by
    simp only [argsApart, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
    obtain ⟨⟨hx, hfree⟩, h⟩ := h
    simp only [feval_listA, letArgs, fevalA]
    rw [Inox.FLocal.feval_local (ha a (.head _)) k]
    cases hv : feval noGraph O P k (.Env tys vs') a with
    | Stuck => rfl
    | OutOfFuel => rfl
    | Ok v =>
      have ih := letArgs_eval (k := k) (tys := tys) (vs := vs) (b := b) (vs' := .Binding x v :: vs') h
        fun c hc z hz => by
          have hzx : z ≠ x := fun e => by subst e; rw [hfree c hc] at hz; cases hz
          simp only [lookup_var, hzx, dite_false]
          exact ha c (.tail _ hc) z hz
      simp only [env_bind]
      revert ih
      cases feval_list noGraph O P k (.Env tys vs) args with
      | Stuck => exact id
      | OutOfFuel => exact id
      | Ok xs =>
        rintro ⟨bs, vs'', hb, hz, he⟩
        refine ⟨.Binding x v :: bs, vs'', by simp only [bind_all, hb], fun z => ?_, he⟩
        rw [hz z]
        simp only [append_env, lookup_var]
        by_cases hzx : z = x
        · subst hzx
          rw [lookup_bind_out _ hb (by simpa using hx)]
          simp [lookup_var]
        · by_cases hzi : z ∈ ids
          · simp only [hzx, dite_false]
            exact lookup_bind_in _ _ hb hzi
          · simp only [hzx, dite_false]
            rw [lookup_bind_out _ hb hzi, lookup_bind_out _ hb hzi]
            simp only [lookup_var, hzx, dite_false]

/-- The body of a function reads only its parameters. -/
theorem unfold_env {ids : List Id} {xs : List Value} {bs vs vs'' : List Binding} {body : Expr}
    {tys : List TypeBinding} {m : Int} (hbs : bind_all ids xs = .Ok bs)
    (hz : ∀ z, lookup_var vs'' z = lookup_var (append_env bs vs) z)
    (hb : ((fvE body).all fun x => ids.contains x) = true) :
    feval noGraph O P m (.Env tys vs'') body = feval noGraph O P m (.Env tys bs) body :=
  Inox.FLocal.feval_local (v1 := vs'') (v2 := bs) (fun z hz' => by
    rw [hz z]
    have hi : z ∈ ids := by
      have := List.all_eq_true.1 hb z (fvE_sound body hz')
      simpa using this
    have := lookup_bind_in (x := z) vs [] hbs hi
    simpa [append_env_eq] using this) m

end

end Inox.Joined
