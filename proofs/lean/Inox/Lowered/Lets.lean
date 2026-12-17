/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.Eval
import Inox.FLocal

namespace Inox.Lowered

open Inox.Semantics

/-! ## Lowered lets of arguments

The lowered expressions of the constructions with invariants and of the calls with refinements
bind their arguments first, in order (`lets`), and then check the invariant or the refinement
of the variables: they evaluate the arguments where the input does, before what reads them. The
variables are not free in the arguments, which evaluate alike under the lets before them. -/

variable {G : Graph} {O : Oracle} {P : Program}

/-- The bindings of the variables `xs` to the values `vs` in order, the last first, before `l`. -/
def letEnv : List Id → List Value → List Binding → List Binding
  | x :: xs, v :: vs, l => letEnv xs vs (.Binding x v :: l)
  | _, _, l => l

theorem feval_bind_off {z : Id} {e : Expr} (h : occurs_free z e = false) (tys : List TypeBinding)
    (l : List Binding) (w : Value) (n : Int) :
    feval G O P n (.Env tys (.Binding z w :: l)) e = feval G O P n (.Env tys l) e := by
  refine (Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).1 e (Nat.lt_succ_self _) n tys _ _ ?_
  refine Inox.Local.Agree.of_trim ?_
  rw [Inox.Local.trim_eq, Inox.Local.trim_eq]
  simp only [Inox.Local.tr, h, Bool.false_eq_true, false_and, if_false]
  refine Inox.Local.tr_seen l fun y hy => ?_
  have hne : y ≠ z := by intro e; subst e; rw [h] at hy; cases hy
  simp [Inox.Local.mem_id_cons, hne, mem_id]

theorem feval_list_bind_off {z : Id} (tys : List TypeBinding) (l : List Binding) (w : Value)
    (n : Int) : ∀ {es : List Expr}, occurs_free_exprs z es = false →
      feval_listA (asmC G O P) G O P n (.Env tys (.Binding z w :: l)) es =
        feval_listA (asmC G O P) G O P n (.Env tys l) es
  | [], _ => by simp only [feval_listA]
  | e :: es, h => by
    simp only [occurs_free_exprs, Bool.or_eq_false_iff] at h
    simp only [feval_listA]
    rw [feval_bind_off h.1, feval_list_bind_off tys l w n h.2]

/-- The lowered lets of arguments that have values: the expression in them, where the variables
have these values. -/
theorem lets_ok {b : Expr} {n : Int} {tys : List TypeBinding} :
    ∀ {xs : List Id} {es : List Expr} {vs : List Value} {l : List Binding},
      (∀ x ∈ xs, occurs_free_exprs x es = false) → xs.length = es.length →
      feval_listA (asmC G O P) G O P n (.Env tys l) es = .Ok vs →
      feval G O P n (.Env tys l) (lets xs es b) = feval G O P n (.Env tys (letEnv xs vs l)) b
  | [], [], vs, l, _, _, h => by
    simp only [feval_listA, Result.Ok.injEq] at h
    subst h; rfl
  | x :: xs, e :: es, vs, l, hf, hl, h => by
    simp only [feval_listA] at h
    split at h
    · next v hv =>
      split at h
      · next ws hws =>
        cases h
        have hfx := hf x (.head _)
        simp only [occurs_free_exprs, Bool.or_eq_false_iff] at hfx
        have hf' : ∀ y ∈ xs, occurs_free_exprs y es = false := fun y hy => by
          have := hf y (.tail _ hy)
          simp only [occurs_free_exprs, Bool.or_eq_false_iff] at this
          exact this.2
        simp only [lets, fevalA, hv, env_bind, letEnv]
        exact lets_ok hf' (by simpa using hl)
          (by rw [feval_list_bind_off tys l v n hfx.2]; exact hws)
      all_goals cases h
    all_goals cases h
  | [], _ :: _, _, _, _, hl, _ | _ :: _, [], _, _, _, hl, _ => by simp at hl

/-- The lowered lets of arguments of which one gets stuck get stuck. -/
theorem lets_stuck {b : Expr} {n : Int} {tys : List TypeBinding} :
    ∀ {xs : List Id} {es : List Expr} {l : List Binding},
      (∀ x ∈ xs, occurs_free_exprs x es = false) → xs.length = es.length →
      feval_listA (asmC G O P) G O P n (.Env tys l) es = .Stuck →
      feval G O P n (.Env tys l) (lets xs es b) = .Stuck
  | [], [], l, _, _, h => by simp [feval_listA] at h
  | x :: xs, e :: es, l, hf, hl, h => by
    simp only [feval_listA] at h
    have hfx := hf x (.head _)
    simp only [occurs_free_exprs, Bool.or_eq_false_iff] at hfx
    have hf' : ∀ y ∈ xs, occurs_free_exprs y es = false := fun y hy => by
      have := hf y (.tail _ hy)
      simp only [occurs_free_exprs, Bool.or_eq_false_iff] at this
      exact this.2
    split at h
    · next v hv =>
      simp only [lets, fevalA, hv, env_bind]
      split at h
      · cases h
      · next hws =>
        exact lets_stuck hf' (by simpa using hl)
          (by rw [feval_list_bind_off tys l v n hfx.2]; exact hws)
      · cases h
    · next hv => simp only [lets, fevalA, hv]
    · cases h
  | [], _ :: _, _, _, hl, _ | _ :: _, [], _, _, hl, _ => by simp at hl

theorem letEnv_off {z : Id} : ∀ {xs : List Id} {vs : List Value} {l : List Binding}, z ∉ xs →
    lookup_var (letEnv xs vs l) z = lookup_var l z
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | x :: xs, v :: vs, l, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [letEnv]
    rw [letEnv_off h.2, lookup_var, dif_neg h.1]

/-- The variables of distinct names that lets bind to the arguments of the kinds `ks`, which
have values of these kinds that are lowered to the values that the lowered variables have. -/
theorem envOk_vars {K : Id → Option Id} {C : Codes} {T : Id → Option (Id × List Ty × List LK)}
    {Cd : Id → Value → Prop} {B : Int} {tys tys' : List TypeBinding} :
    ∀ {xs : List Id} {ks : List LK} {vs vs' : List Value} {l l' : List Binding},
      xs.Nodup → xs.length = ks.length → Has T Cd (.tuple ks) (.TupleV vs) → VKs K C ks vs vs' →
      EnvOk G O P K C T Cd B (varsCtx xs ks) (.Env tys (letEnv xs vs l))
        (.Env tys' (letEnv xs vs' l'))
  | [], _, _, _, _, _, _, _, _, _ => fun z y k h => by simp [varsCtx] at h
  | x :: xs, k :: ks, v :: vs, v' :: vs', l, l', hn, hl, .tupleCons hv hr, ⟨h1, h2⟩ => by
    intro z y kz hz
    simp only [List.nodup_cons] at hn
    by_cases hzx : z = x
    · subst hzx
      simp only [varsCtx, List.zip_cons_cons, List.lookup_cons, beq_self_eq_true,
        Option.map_some, Option.some.injEq, Prod.mk.injEq] at hz
      obtain ⟨rfl, rfl⟩ := hz
      refine ⟨v, ?_, hv, v', h1, fun _ _ => ?_⟩
      · simp only [env_vars, letEnv]; rw [letEnv_off hn.1, lookup_var, dif_pos rfl]
      · simp only [fevalA, env_vars, letEnv]; rw [letEnv_off hn.1, lookup_var, dif_pos rfl]
    · have hz' : varsCtx xs ks z = some (y, kz) := by
        have hb : (z == x) = false := by simpa using hzx
        simpa [varsCtx, List.lookup_cons, hb] using hz
      exact envOk_vars (l := .Binding x v :: l) (l' := .Binding x v' :: l') hn.2
        (by simpa using hl) hr h2 z y kz hz'
  | _ :: _, [], _, _, _, _, _, hl, _, _ => by simp at hl
  | _ :: _, _ :: _, [], _, _, _, _, _, h, _ => by cases h
  | _ :: _, _ :: _, _ :: _, [], _, _, _, _, _, h => by simp [VKs] at h

/-- The variables that the lets bind have the values that they bind them to. -/
theorem letEnv_lookups : ∀ {xs : List Id} {vs : List Value} {l : List Binding}, xs.Nodup →
    xs.length = vs.length → List.Forall₂ (fun x v => lookup_var (letEnv xs vs l) x = .Ok v) xs vs
  | [], [], _, _, _ => .nil
  | x :: xs, v :: vs, l, hn, hl => by
    simp only [List.nodup_cons] at hn
    refine .cons ?_ (letEnv_lookups (l := .Binding x v :: l) hn.2 (by simpa using hl))
    simp only [letEnv]; rw [letEnv_off hn.1, lookup_var, dif_pos rfl]
  | [], _ :: _, _, _, hl | _ :: _, [], _, _, hl => by simp at hl

/-- The variables of values `vs` evaluate to them. -/
theorem vars_eval {A : Asm} {n : Int} {tys : List TypeBinding} {V : List Binding} :
    ∀ {xs : List Id} {vs : List Value}, List.Forall₂ (fun x v => lookup_var V x = .Ok v) xs vs →
      feval_listA A G O P n (.Env tys V) (xs.map .Variable) = .Ok vs
  | [], [], .nil => by simp only [List.map_nil, feval_listA]
  | _ :: _, _ :: _, .cons h hr => by
    simp only [List.map_cons, feval_listA, fevalA, env_vars, h, vars_eval hr]

/-- A binding of a variable that isn't one of `xs` keeps their values. -/
theorem lookups_bind {V : List Binding} {z : Id} {w : Value} :
    ∀ {xs : List Id} {vs : List Value}, z ∉ xs →
      List.Forall₂ (fun x v => lookup_var V x = .Ok v) xs vs →
      List.Forall₂ (fun x v => lookup_var (.Binding z w :: V) x = .Ok v) xs vs
  | [], [], _, .nil => .nil
  | x :: xs, _ :: _, hz, .cons h hr => by
    simp only [List.mem_cons, not_or] at hz
    refine .cons ?_ (lookups_bind hz.2 hr)
    rw [lookup_var, dif_neg (fun e => hz.1 e.symm)]; exact h

theorem list_length {A : Asm} {fuel : Int} {env : Env} :
    ∀ {es : List Expr} {vs : List Value}, feval_listA A G O P fuel env es = .Ok vs →
      vs.length = es.length
  | [], vs, h => by rw [feval_listA] at h; cases h; rfl
  | e :: es, vs, h => by
    rw [feval_listA] at h
    split at h
    · split at h
      · next ws hws => cases h; simp [list_length hws]
      · cases h
      · cases h
    · cases h
    · cases h

end Inox.Lowered
