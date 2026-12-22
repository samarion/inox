/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Unused.Types
import Inox.Local
import Inox.Founded

/-!
# Calls

If two programs agree on what they share (`Reach.Agree`), an expression only reaches that
(`RE`), and so do the values of its free variables, then it has the same result in both programs,
which only reaches shared definitions (`eval_same`). Guarded evaluation also reads the answers for
the assumptions of propositions, which have to be the same for the propositions that only reach
shared definitions.
-/

namespace Inox.Unused
open Inox.Semantics

variable {C : Reach} {O : Oracle} {P Q : Program} {qa qa' : Question → Bool} {g : Bool} {n : Int}

/-- The expression and the values of its free variables only reach shared definitions. -/
def EnvR (C : Reach) (e : Expr) (env : Env) : Prop :=
  RE C (TyOk C (env_types env)) e ∧ Vars C (fun x => occurs_free x e) (env_vars env)

theorem RV_prop' {e : Expr} {env : Env} : RV C (.PropV e env) ↔ EnvR C e env := by
  obtain ⟨tys, vars⟩ := env; exact RV_prop

theorem EnvR.capture {e a : Expr} {env : Env} (h : EnvR C e env) (ha : RE C (TyOk C (env_types env)) a)
    (hs : ∀ x, occurs_free x a = true → occurs_free x e = true) : EnvR C a (capture env a) := by
  obtain ⟨tys, vars⟩ := env
  obtain ⟨v, h1, h2⟩ := Vars.capture (e := a) (tys := tys) (h.2.mono hs)
  exact (show Semantics.capture (.Env tys vars) a = .Env tys v from h1) ▸ ⟨ha, h2⟩

theorem Same.mono {α : Type} {R S : α → Prop} {r r' : Result α} (h : Same R r r')
    (hs : ∀ v, R v → S v) : Same S r r' := ⟨h.1, fun v hv => hs v (h.2 v hv)⟩

/-- The answers for the assumptions of propositions that only reach shared definitions agree. -/
def SameAssumptions (C : Reach) (P Q : Program) (qa qa' : Question → Bool) : Prop :=
  ∀ env p, EnvR C p env → qa (.assumption_holds P env p) = qa' (.assumption_holds Q env p) ∧
    qa (.assumption_fails P env p) = qa' (.assumption_fails Q env p)

/-- Evaluation is the same in both programs. -/
def EvalSame (C : Reach) (O : Oracle) (P Q : Program) (qa qa' : Question → Bool) (g : Bool)
    (n : Int) : Prop :=
  ∀ e env, EnvR C e env → Same (RV C) (eval_with O qa P g n env e) (eval_with O qa' Q g n env e)

/-! ## Calls -/

theorem call_same (hA : C.Agree P Q) (hpred : 0 < n → EvalSame C O P Q qa qa' g (n - 1)) {f : Id}
    {tps : List Ty} {tenv : List TypeBinding} {vs : List Value} (hf : C.fn f)
    (ht : RDat C (TyOk C tenv) (C.fnDom f) tps) (hv : ∀ v ∈ vs, RV C v) :
    Same (RV C) (call_with O qa P g n f tps tenv vs) (call_with O qa' Q g n f tps tenv vs) := by
  obtain ⟨h1, h2⟩ := hA.fn f hf
  obtain ⟨fs, _, _, _, _, _⟩ := P
  obtain ⟨fs', _, _, _, _, _⟩ := Q
  simp only [funs] at h1 h2
  rw [call_with, call_with]
  split
  · exact Same.oof
  · next hn =>
    dsimp only
    rw [← h1]
    split
    · next fd hfd =>
      obtain ⟨g, tparams, ps, pts, r, b⟩ := fd
      dsimp only
      split
      · next bs hbs =>
        exact hpred (by omega) b _ ⟨RE_mono (tyOk_bind ht) b (h2 _ _ _ _ _ _ hfd), Vars.bind' hbs hv⟩
      · exact Same.stuck
      · exact Same.oof
    · exact Same.stuck
    · exact Same.oof

theorem apply_same (hpred : 0 < n → EvalSame C O P Q qa qa' g (n - 1)) {f : Value} {vs : List Value}
    (hf : RV C f) (hv : ∀ v ∈ vs, RV C v) :
    Same (RV C) (apply_with O qa P g n f vs) (apply_with O qa' Q g n f vs) := by
  rw [apply_with.eq_def, apply_with.eq_def]
  split
  · next ps b tys vars =>
    split
    · exact Same.oof
    · next hn =>
      split
      · next bs hbs =>
        obtain ⟨h1, h2⟩ := RV_closure.1 hf
        rw [RE] at h1
        exact hpred (by omega) b _ ⟨h1.1, Vars.bind hbs hv h2 fun y hy hm => by
          simp [occurs_free, hy, hm]⟩
      · exact Same.stuck
      · exact Same.oof
  · exact Same.stuck

theorem construct_same (hO : O.SoundRest) (hA : C.Agree P Q)
    (hpred : 0 < n → EvalSame C O P Q qa qa' g (n - 1)) {c : Id}
    {tps : List Ty} {env : Env} {vs : List Value} (hc : C.ctor c)
    (ht : RDat C (TyOk C (env_types env)) (C.ctorDom c) tps) (hv : ∀ v ∈ vs, RV C v) :
    Same (RV C) (construct_with O qa P g n env c tps vs) (construct_with O qa' Q g n env c tps vs) := by
  obtain ⟨h1, h2⟩ := hA.ctor c hc
  have hcall := fun f vs => call_same (O := O) (P := P) (Q := Q) (f := f) (tps := tps)
    (tenv := env_types env) (vs := vs) hA hpred
  have hr : RV C (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs) :=
    RV_adt.2 ⟨hc, RDat_stored hO ht, hv⟩
  obtain ⟨fs, cs, ss, _, _, _⟩ := P
  obtain ⟨fs', cs', ss', _, _, _⟩ := Q
  simp only [ctors, sorts] at h1 h2
  rw [construct_with, construct_with]
  dsimp only
  rw [← h1]
  split
  · next k hk =>
    obtain ⟨d, s, fields⟩ := k
    obtain ⟨h3, h4⟩ := h2 d s fields hk
    dsimp only
    rw [← h3]
    split
    · next srt hsrt =>
      obtain ⟨s', tparams, inv, eq⟩ := srt
      cases inv with
      | none => exact Same.ok hr
      | some f =>
        obtain ⟨hf, hd⟩ := (h4 _ _ _ _ hsrt).1 f rfl
        dsimp only
        same_step hcall f [.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs] hf
          (ht.dom hd) (fun v hm => by rw [List.mem_singleton.1 hm]; exact hr) with v hv
        split
        · exact Same.ok hr
        · exact Same.ok hr
        · exact Same.stuck
    · exact Same.stuck
    · exact Same.oof
  · exact Same.stuck
  · exact Same.oof

/-! ## Values -/

theorem set_elems_RV {v : Value} (h : RV C v) : ∀ x ∈ set_elems v, RV C x := by
  cases v <;> simp only [set_elems, List.not_mem_nil, false_implies, implies_true]
  exact RV_set.1 h

theorem set_with_RV {v : Value} {xs : List Value} (h : RV C v) (hx : ∀ x ∈ xs, RV C x) :
    RV C (set_with v xs) := by
  cases v <;> simp only [set_with] <;> first | exact h | exact RV_set.2 hx

theorem bag_entries_RV {v : Value} (h : RV C v) : BagR C (bag_entries v) := by
  cases v <;> simp only [bag_entries, BagR, List.not_mem_nil, false_implies, implies_true]
  exact RV_bag.1 h

theorem bag_with_RV {v : Value} {xs : List BagEntry} (h : RV C v) (hx : BagR C xs) :
    RV C (bag_with v xs) := by
  cases v <;> simp only [bag_with] <;> first | exact h | exact RV_bag.2 hx

theorem nth_RV {v : Value} : ∀ {vs : List Value} {i : Int}, (∀ x ∈ vs, RV C x) → nth vs i = .Ok v →
    RV C v
  | [], _, _, h => by simp [nth] at h
  | x :: vs, i, hv, h => by
    rw [nth] at h
    split at h
    · cases h; exact hv _ List.mem_cons_self
    · exact nth_RV (fun y hy => hv y (List.mem_cons_of_mem _ hy)) h

theorem select_field_RV {v : Value} {sel : Id} : ∀ {ps : List Param} {vs : List Value},
    (∀ x ∈ vs, RV C x) → select_field ps vs sel = .Ok v → RV C v
  | [], _, _, h => by simp [select_field] at h
  | .Param _ _ :: _, [], _, h => by simp [select_field] at h
  | .Param _ _ :: ps, x :: vs, hv, h => by
    rw [select_field] at h
    split at h
    · cases h; exact hv _ List.mem_cons_self
    · exact select_field_RV (fun y hy => hv y (List.mem_cons_of_mem _ hy)) h

theorem Same.dite {α : Type} {R : α → Prop} {p : Prop} [Decidable p] {a a' : p → Result α}
    {b b' : ¬p → Result α} (ha : ∀ h, Same R (a h) (a' h)) (hb : ∀ h, Same R (b h) (b' h)) :
    Same R (if h : p then a h else b h) (if h : p then a' h else b' h) := by
  by_cases h : p <;> simp only [h, ↓reduceDIte]
  · exact ha h
  · exact hb h

/-- Splits the result of an operation on scalars, which is a scalar. -/
macro "scalar_result" : tactic => `(tactic| (
  repeat' first | refine Same.dite (fun _ => ?_) fun _ => ?_ | split
  all_goals first | exact Same.stuck | exact Same.ok (RV_scalar rfl)))

theorem real_same {a b : Int} : Same (RV C) (real a b) (real a b) := by
  unfold real; scalar_result
theorem arith_plus_same {a b : Value} : Same (RV C) (arith_plus a b) (arith_plus a b) := by
  unfold arith_plus real; scalar_result
theorem arith_minus_same {a b : Value} : Same (RV C) (arith_minus a b) (arith_minus a b) := by
  unfold arith_minus real; scalar_result
theorem arith_times_same {a b : Value} : Same (RV C) (arith_times a b) (arith_times a b) := by
  unfold arith_times real; scalar_result
theorem arith_neg_same {a : Value} : Same (RV C) (arith_neg a) (arith_neg a) := by
  unfold arith_neg; scalar_result
theorem arith_div_same {a b : Value} : Same (RV C) (arith_div a b) (arith_div a b) := by
  unfold arith_div real; scalar_result
theorem arith_rem_same {a b : Value} : Same (RV C) (arith_rem a b) (arith_rem a b) := by
  unfold arith_rem; scalar_result
theorem arith_mod_same {a b : Value} : Same (RV C) (arith_mod a b) (arith_mod a b) := by
  unfold arith_mod; scalar_result
theorem bv_binary_same {op : BitOp} {a b : Value} :
    Same (RV C) (bv_binary op a b) (bv_binary op a b) := by
  unfold bv_binary bit_op bv; scalar_result
theorem bv_cast_same {a : Value} {w : Int} : Same (RV C) (bv_cast a w) (bv_cast a w) := by
  unfold bv_cast bv; scalar_result
theorem fp_rel_same {r : FPRel} {a b : Value} : Same (RV C) (fp_rel r a b) (fp_rel r a b) := by
  unfold fp_rel; scalar_result
theorem fp_binary_same {op : FPOp} {m : RoundingMode} {a b : Value} :
    Same (RV C) (fp_binary op m a b) (fp_binary op m a b) := by
  unfold fp_binary; scalar_result
theorem fp_class_same {k : FPClass} {a : Value} : Same (RV C) (fp_class k a) (fp_class k a) := by
  unfold fp_class; scalar_result

/-! ## Expressions -/

/-- `EnvR` of a list of expressions. -/
def EnvRs (C : Reach) (es : List Expr) (env : Env) : Prop :=
  REs C (TyOk C (env_types env)) es ∧ Vars C (fun x => occurs_free_exprs x es) (env_vars env)
/-- `EnvR` of a list of pairs of expressions. -/
def EnvRp (C : Reach) (es : List ExprPair) (env : Env) : Prop :=
  REp C (TyOk C (env_types env)) es ∧ Vars C (fun x => occurs_free_entries x es) (env_vars env)

theorem EnvRs.mem {es : List Expr} {env : Env} (h : EnvRs C es env) {e : Expr} (he : e ∈ es) :
    EnvR C e env := ⟨REs_iff.1 h.1 e he, h.2.mono fun _ hx => Local.occurs_exprs_mem he hx⟩
theorem EnvRp.mem {es : List ExprPair} {env : Env} (h : EnvRp C es env) {a b : Expr}
    (he : ExprPair.ExprPair a b ∈ es) : EnvR C a env ∧ EnvR C b env :=
  ⟨⟨(REp_iff.1 h.1 a b he).1, h.2.mono fun _ hx => (Local.occurs_entries_mem he).1 hx⟩,
    ⟨(REp_iff.1 h.1 a b he).2, h.2.mono fun _ hx => (Local.occurs_entries_mem he).2 hx⟩⟩

section
variable {env : Env}

/-- The results of an evaluation that expects some kind of value. -/
macro "kind_same " h:ident : tactic => `(tactic| (
  same_step $h with v hv
  split <;> first | exact Same.ok trivial | exact Same.ok hv | exact Same.stuck))

theorem eval_bool_same {e : Expr}
    (h : Same (RV C) (eval_with O qa P g n env e) (eval_with O qa' Q g n env e)) :
    Same (fun _ => True) (eval_bool_with O qa P g n env e) (eval_bool_with O qa' Q g n env e) := by
  rw [eval_bool_with, eval_bool_with]; kind_same h
theorem eval_int_same {e : Expr}
    (h : Same (RV C) (eval_with O qa P g n env e) (eval_with O qa' Q g n env e)) :
    Same (fun _ => True) (eval_int_with O qa P g n env e) (eval_int_with O qa' Q g n env e) := by
  rw [eval_int_with, eval_int_with]; kind_same h
theorem eval_rm_same {e : Expr}
    (h : Same (RV C) (eval_with O qa P g n env e) (eval_with O qa' Q g n env e)) :
    Same (fun _ => True) (eval_rm_with O qa P g n env e) (eval_rm_with O qa' Q g n env e) := by
  rw [eval_rm_with, eval_rm_with]; kind_same h
theorem eval_string_same {e : Expr}
    (h : Same (RV C) (eval_with O qa P g n env e) (eval_with O qa' Q g n env e)) :
    Same (fun _ => True) (eval_string_with O qa P g n env e)
      (eval_string_with O qa' Q g n env e) := by
  rw [eval_string_with, eval_string_with]; kind_same h
theorem eval_set_same {e : Expr}
    (h : Same (RV C) (eval_with O qa P g n env e) (eval_with O qa' Q g n env e)) :
    Same (RV C) (eval_set_with O qa P g n env e) (eval_set_with O qa' Q g n env e) := by
  rw [eval_set_with, eval_set_with]; kind_same h
theorem eval_bag_same {e : Expr}
    (h : Same (RV C) (eval_with O qa P g n env e) (eval_with O qa' Q g n env e)) :
    Same (RV C) (eval_bag_with O qa P g n env e) (eval_bag_with O qa' Q g n env e) := by
  rw [eval_bag_with, eval_bag_with]; kind_same h

theorem eval_list_same : ∀ {es : List Expr},
    (∀ e ∈ es, Same (RV C) (eval_with O qa P g n env e) (eval_with O qa' Q g n env e)) →
    Same (fun vs => ∀ v ∈ vs, RV C v) (eval_list_with O qa P g n env es)
      (eval_list_with O qa' Q g n env es)
  | [], _ => by rw [eval_list_with, eval_list_with]; exact Same.ok (by simp)
  | e :: es, h => by
    rw [eval_list_with, eval_list_with]
    same_step h e List.mem_cons_self with v hv
    same_step eval_list_same fun a ha => h a (List.mem_cons_of_mem _ ha) with vs hvs
    exact Same.ok (by simpa using ⟨hv, hvs⟩)

theorem eval_and_same : ∀ {es : List Expr},
    (∀ e ∈ es, Same (RV C) (eval_with O qa P g n env e) (eval_with O qa' Q g n env e)) →
    Same (RV C) (eval_and_with O qa P g n env es) (eval_and_with O qa' Q g n env es)
  | [], _ => by rw [eval_and_with, eval_and_with]; exact Same.ok RV_bool
  | e :: es, h => by
    rw [eval_and_with, eval_and_with]
    same_step eval_bool_same (h e List.mem_cons_self) with b hb
    split
    · exact eval_and_same fun a ha => h a (List.mem_cons_of_mem _ ha)
    · exact Same.ok RV_bool

theorem eval_or_same : ∀ {es : List Expr},
    (∀ e ∈ es, Same (RV C) (eval_with O qa P g n env e) (eval_with O qa' Q g n env e)) →
    Same (RV C) (eval_or_with O qa P g n env es) (eval_or_with O qa' Q g n env es)
  | [], _ => by rw [eval_or_with, eval_or_with]; exact Same.ok RV_bool
  | e :: es, h => by
    rw [eval_or_with, eval_or_with]
    same_step eval_bool_same (h e List.mem_cons_self) with b hb
    split
    · exact Same.ok RV_bool
    · exact eval_or_same fun a ha => h a (List.mem_cons_of_mem _ ha)

theorem eval_bag_entries_same (hve : ∀ a b, RV C a → RV C b → VE O P Q n a b) (hO : O.SoundRest) :
    ∀ {es : List ExprPair} {acc : List BagEntry},
    (∀ a b, ExprPair.ExprPair a b ∈ es →
      Same (RV C) (eval_with O qa P g n env a) (eval_with O qa' Q g n env a) ∧
      Same (RV C) (eval_with O qa P g n env b) (eval_with O qa' Q g n env b)) → BagR C acc →
    Same (BagR C) (eval_bag_entries_with O qa P g n env acc es)
      (eval_bag_entries_with O qa' Q g n env acc es)
  | [], _, _, ha => by rw [eval_bag_entries_with, eval_bag_entries_with]; exact Same.ok ha
  | .ExprPair a b :: es, acc, h, ha => by
    rw [eval_bag_entries_with, eval_bag_entries_with]
    obtain ⟨h1, h2⟩ := h a b List.mem_cons_self
    same_step h1 with v hv
    same_step eval_int_same h2 with k hk
    same_step bag_set_same hve hO (m := k) hv ha with acc2 ha2
    exact eval_bag_entries_same hve hO (fun c d hm => h c d (List.mem_cons_of_mem _ hm)) ha2

theorem eval_map_entries_same (hve : ∀ a b, RV C a → RV C b → VE O P Q n a b) (hO : O.SoundRest) :
    ∀ {es : List ExprPair} {acc : List MapEntry},
    (∀ a b, ExprPair.ExprPair a b ∈ es →
      Same (RV C) (eval_with O qa P g n env a) (eval_with O qa' Q g n env a) ∧
      Same (RV C) (eval_with O qa P g n env b) (eval_with O qa' Q g n env b)) → MapR C acc →
    Same (MapR C) (eval_map_entries_with O qa P g n env acc es)
      (eval_map_entries_with O qa' Q g n env acc es)
  | [], _, _, ha => by rw [eval_map_entries_with, eval_map_entries_with]; exact Same.ok ha
  | .ExprPair a b :: es, acc, h, ha => by
    rw [eval_map_entries_with, eval_map_entries_with]
    obtain ⟨h1, h2⟩ := h a b List.mem_cons_self
    same_step h1 with v hv
    same_step h2 with w hw
    same_step map_put_same hve hO hv hw ha with acc2 ha2
    exact eval_map_entries_same hve hO (fun c d hm => h c d (List.mem_cons_of_mem _ hm)) ha2

end

end Inox.Unused
