/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Unused.Transfer
import Inox.FLocal

/-!
# The evaluator of the certificates only depends on the definitions that are reached

`fevalA` evaluates as `eval` does, but takes the results of some functions from a graph, and the
truth of the propositions that it assumes from an assignment. It is the same in two programs that
agree, for assignments that do on the propositions that only reach shared definitions (`AsmSame`).
-/

namespace Inox.Unused
open Inox.Semantics

variable {C : Reach} {O : Oracle} {P Q : Program} {A A' : Asm} {G : Graph} {n : Int}

/-- The assignments give quantifiers and assumptions that only reach shared definitions the same
truth. -/
def AsmSame (C : Reach) (A A' : Asm) : Prop :=
  (∀ env ps b, EnvR C (.Forall ps b) env → A env ps b = A' env ps b) ∧
    ∀ env p, EnvR C p env → A.as env p = A'.as env p

/-- The results of the functions of the graph only reach shared definitions. -/
def GraphR (C : Reach) (G : Graph) : Prop :=
  ∀ f g vs v, G f = some g → (∀ v ∈ vs, RV C v) → g vs = .Ok v → RV C v

/-- Evaluation is the same in both programs. -/
def FEvalSame (C : Reach) (A A' : Asm) (G : Graph) (O : Oracle) (P Q : Program) (n : Int) : Prop :=
  ∀ e env, EnvR C e env → Same (RV C) (fevalA A G O P n env e) (fevalA A' G O Q n env e)

theorem fcall_same (hA : C.Agree P Q) (hG : GraphR C G) (hpred : 0 < n → FEvalSame C A A' G O P Q (n - 1)) {f : Id}
    {tps : List Ty} {tenv : List TypeBinding} {vs : List Value} (hf : C.fn f)
    (ht : RDat C (TyOk C tenv) (C.fnDom f) tps) (hv : ∀ v ∈ vs, RV C v) :
    Same (RV C) (fcallA A G O P n f tps tenv vs) (fcallA A' G O Q n f tps tenv vs) := by
  obtain ⟨h1, h2⟩ := hA.fn f hf
  obtain ⟨fs, _, _, _, _, _⟩ := P
  obtain ⟨fs', _, _, _, _, _⟩ := Q
  simp only [funs] at h1 h2
  rw [fcallA, fcallA]
  split
  · exact Same.oof
  · next hn =>
    split
    · next r hr => exact Same.refl fun v h => hG f r vs v hr hv h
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

theorem fapply_same (hpred : 0 < n → FEvalSame C A A' G O P Q (n - 1)) {f : Value} {vs : List Value}
    (hf : RV C f) (hv : ∀ v ∈ vs, RV C v) :
    Same (RV C) (fapplyA A G O P n f vs) (fapplyA A' G O Q n f vs) := by
  rw [fapplyA.eq_def, fapplyA.eq_def]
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

theorem fconstruct_same (hO : O.SoundRest) (hA : C.Agree P Q) (hG : GraphR C G)
    (hpred : 0 < n → FEvalSame C A A' G O P Q (n - 1)) {c : Id}
    {tps : List Ty} {env : Env} {vs : List Value} (hc : C.ctor c)
    (ht : RDat C (TyOk C (env_types env)) (C.ctorDom c) tps) (hv : ∀ v ∈ vs, RV C v) :
    Same (RV C) (fconstructA A G O P n env c tps vs) (fconstructA A' G O Q n env c tps vs) := by
  obtain ⟨h1, h2⟩ := hA.ctor c hc
  have hcall := fun f vs => fcall_same (O := O) (P := P) (Q := Q) (f := f) (tps := tps)
    (tenv := env_types env) (vs := vs) hA hG hpred
  have hr : RV C (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs) :=
    RV_adt.2 ⟨hc, RDat_stored hO ht, hv⟩
  obtain ⟨fs, cs, ss, _, _, _⟩ := P
  obtain ⟨fs', cs', ss', _, _, _⟩ := Q
  simp only [ctors, sorts] at h1 h2
  rw [fconstructA, fconstructA]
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

section
variable {env : Env}

theorem feval_bool_same {e : Expr}
    (h : Same (RV C) (fevalA A G O P n env e) (fevalA A' G O Q n env e)) :
    Same (fun _ => True) (feval_boolA A G O P n env e) (feval_boolA A' G O Q n env e) := by
  rw [feval_boolA, feval_boolA]; kind_same h
theorem feval_int_same {e : Expr}
    (h : Same (RV C) (fevalA A G O P n env e) (fevalA A' G O Q n env e)) :
    Same (fun _ => True) (feval_intA A G O P n env e) (feval_intA A' G O Q n env e) := by
  rw [feval_intA, feval_intA]; kind_same h
theorem feval_rm_same {e : Expr}
    (h : Same (RV C) (fevalA A G O P n env e) (fevalA A' G O Q n env e)) :
    Same (fun _ => True) (feval_rmA A G O P n env e) (feval_rmA A' G O Q n env e) := by
  rw [feval_rmA, feval_rmA]; kind_same h
theorem feval_string_same {e : Expr}
    (h : Same (RV C) (fevalA A G O P n env e) (fevalA A' G O Q n env e)) :
    Same (fun _ => True) (feval_stringA A G O P n env e)
      (feval_stringA A' G O Q n env e) := by
  rw [feval_stringA, feval_stringA]; kind_same h
theorem feval_set_same {e : Expr}
    (h : Same (RV C) (fevalA A G O P n env e) (fevalA A' G O Q n env e)) :
    Same (RV C) (feval_setA A G O P n env e) (feval_setA A' G O Q n env e) := by
  rw [feval_setA, feval_setA]; kind_same h
theorem feval_bag_same {e : Expr}
    (h : Same (RV C) (fevalA A G O P n env e) (fevalA A' G O Q n env e)) :
    Same (RV C) (feval_bagA A G O P n env e) (feval_bagA A' G O Q n env e) := by
  rw [feval_bagA, feval_bagA]; kind_same h

theorem feval_list_same : ∀ {es : List Expr},
    (∀ e ∈ es, Same (RV C) (fevalA A G O P n env e) (fevalA A' G O Q n env e)) →
    Same (fun vs => ∀ v ∈ vs, RV C v) (feval_listA A G O P n env es)
      (feval_listA A' G O Q n env es)
  | [], _ => by rw [feval_listA, feval_listA]; exact Same.ok (by simp)
  | e :: es, h => by
    rw [feval_listA, feval_listA]
    same_step h e List.mem_cons_self with v hv
    same_step feval_list_same fun a ha => h a (List.mem_cons_of_mem _ ha) with vs hvs
    exact Same.ok (by simpa using ⟨hv, hvs⟩)

theorem feval_and_same : ∀ {es : List Expr},
    (∀ e ∈ es, Same (RV C) (fevalA A G O P n env e) (fevalA A' G O Q n env e)) →
    Same (RV C) (feval_andA A G O P n env es) (feval_andA A' G O Q n env es)
  | [], _ => by rw [feval_andA, feval_andA]; exact Same.ok RV_bool
  | e :: es, h => by
    rw [feval_andA, feval_andA]
    same_step feval_bool_same (h e List.mem_cons_self) with b hb
    split
    · exact feval_and_same fun a ha => h a (List.mem_cons_of_mem _ ha)
    · exact Same.ok RV_bool

theorem feval_or_same : ∀ {es : List Expr},
    (∀ e ∈ es, Same (RV C) (fevalA A G O P n env e) (fevalA A' G O Q n env e)) →
    Same (RV C) (feval_orA A G O P n env es) (feval_orA A' G O Q n env es)
  | [], _ => by rw [feval_orA, feval_orA]; exact Same.ok RV_bool
  | e :: es, h => by
    rw [feval_orA, feval_orA]
    same_step feval_bool_same (h e List.mem_cons_self) with b hb
    split
    · exact Same.ok RV_bool
    · exact feval_or_same fun a ha => h a (List.mem_cons_of_mem _ ha)

theorem feval_bag_entries_same (hve : ∀ a b, RV C a → RV C b → VE O P Q n a b) (hO : O.SoundRest) :
    ∀ {es : List ExprPair} {acc : List BagEntry},
    (∀ a b, ExprPair.ExprPair a b ∈ es →
      Same (RV C) (fevalA A G O P n env a) (fevalA A' G O Q n env a) ∧
      Same (RV C) (fevalA A G O P n env b) (fevalA A' G O Q n env b)) → BagR C acc →
    Same (BagR C) (feval_bag_entriesA A G O P n env acc es)
      (feval_bag_entriesA A' G O Q n env acc es)
  | [], _, _, ha => by rw [feval_bag_entriesA, feval_bag_entriesA]; exact Same.ok ha
  | .ExprPair a b :: es, acc, h, ha => by
    rw [feval_bag_entriesA, feval_bag_entriesA]
    obtain ⟨h1, h2⟩ := h a b List.mem_cons_self
    same_step h1 with v hv
    same_step feval_int_same h2 with k hk
    same_step bag_set_same hve hO (m := k) hv ha with acc2 ha2
    exact feval_bag_entries_same hve hO (fun c d hm => h c d (List.mem_cons_of_mem _ hm)) ha2

theorem feval_map_entries_same (hve : ∀ a b, RV C a → RV C b → VE O P Q n a b) (hO : O.SoundRest) :
    ∀ {es : List ExprPair} {acc : List MapEntry},
    (∀ a b, ExprPair.ExprPair a b ∈ es →
      Same (RV C) (fevalA A G O P n env a) (fevalA A' G O Q n env a) ∧
      Same (RV C) (fevalA A G O P n env b) (fevalA A' G O Q n env b)) → MapR C acc →
    Same (MapR C) (feval_map_entriesA A G O P n env acc es)
      (feval_map_entriesA A' G O Q n env acc es)
  | [], _, _, ha => by rw [feval_map_entriesA, feval_map_entriesA]; exact Same.ok ha
  | .ExprPair a b :: es, acc, h, ha => by
    rw [feval_map_entriesA, feval_map_entriesA]
    obtain ⟨h1, h2⟩ := h a b List.mem_cons_self
    same_step h1 with v hv
    same_step h2 with w hw
    same_step map_put_same hve hO hv hw ha with acc2 ha2
    exact feval_map_entries_same hve hO (fun c d hm => h c d (List.mem_cons_of_mem _ hm)) ha2

end

set_option maxHeartbeats 4000000 in
/-- Evaluation is the same if it is so for less fuel, and equality is so for this fuel. -/
theorem feval_same_step (hO : O.SoundRest) (hA : C.Agree P Q) 
    (hG : GraphR C G) (hAs : AsmSame C A A')
    (hve : ∀ a b, RV C a → RV C b → VE O P Q n a b)
    (hpred : 0 < n → FEvalSame C A A' G O P Q (n - 1)) : FEvalSame C A A' G O P Q n := by
  suffices H : ∀ s, ∀ (e : Expr) (env : Env), sizeOf e < s → EnvR C e env →
      Same (RV C) (fevalA A G O P n env e) (fevalA A' G O Q n env e) from
    fun e env h => H _ e env (Nat.lt_succ_self _) h
  intro s
  induction s with
  | zero => intro e env hs; omega
  | succ s he =>
    intro e env hs hr
    have hb := fun e env hs hr => feval_bool_same (he e env hs hr)
    have hi := fun e env hs hr => feval_int_same (he e env hs hr)
    have hm := fun e env hs hr => feval_rm_same (he e env hs hr)
    have ht := fun e env hs hr => feval_string_same (he e env hs hr)
    have hse := fun e env hs hr => feval_set_same (he e env hs hr)
    have hbg := fun e env hs hr => feval_bag_same (he e env hs hr)
    have hlist : ∀ (es : List Expr) (env : Env), sizeOf es < s → EnvRs C es env → ∀ e ∈ es,
        Same (RV C) (fevalA A G O P n env e) (fevalA A' G O Q n env e) :=
      fun es env hs hr e hm => he e env (by have := List.sizeOf_lt_of_mem hm; omega) (hr.mem hm)
    have hl := fun es env hs hr => feval_list_same (hlist es env hs hr)
    have hpair : ∀ (es : List ExprPair) (env : Env), sizeOf es < s → EnvRp C es env →
        ∀ a b, ExprPair.ExprPair a b ∈ es →
        Same (RV C) (fevalA A G O P n env a) (fevalA A' G O Q n env a) ∧
        Same (RV C) (fevalA A G O P n env b) (fevalA A' G O Q n env b) :=
      fun es env hs hr a b hm => by
        have := List.sizeOf_lt_of_mem hm
        simp only [ExprPair.ExprPair.sizeOf_spec] at this
        exact ⟨he a env (by omega) (hr.mem hm).1, he b env (by omega) (hr.mem hm).2⟩
    have hbe := fun es env hs hr => feval_bag_entries_same (acc := []) hve hO (hpair es env hs hr)
      (fun _ _ h => nomatch h)
    have hme := fun es env hs hr => feval_map_entries_same (acc := []) hve hO (hpair es env hs hr)
      (fun _ _ h => nomatch h)
    have hr' := hr
    obtain ⟨hre, hvs⟩ := hr
    cases e <;> simp at hs <;> simp only [RE] at hre <;> rw [fevalA, fevalA]
    case Assume a b => parts; split; exact he _ _ (by omega) (by sub_reach); exact Same.stuck
    case Variable x => exact Same.refl fun v h => hvs x v (by simp [occurs_free]) h
    case Let x a b =>
      parts
      rename_i v hv
      obtain ⟨tys, vars⟩ := env
      exact he _ _ (by omega) ⟨hre.2, hvs.cons hv fun y hy hne => by simp [occurs_free, hy, hne]⟩
    case Application f es => parts; rename_i hf vs hv; exact fapply_same hpred hf hv
    case Lambda ps b =>
      obtain ⟨tys, vars⟩ := env
      obtain ⟨v, h1, h2⟩ := Vars.capture (tys := tys) hvs
      exact Same.ok (by
        rw [show capture (.Env tys vars) (.Lambda ps b) = .Env tys v from h1]
        exact RV_closure.2 ⟨by rw [RE]; exact hre, h2⟩)
    case UninterpretedCall f tps es =>
      parts
      rename_i vs hv
      split
      · exact Same.oof
      · next hn =>
        obtain ⟨h1, h2⟩ := hA.interp f hre.1 (erase_all (O.resolve_all (env_types env) tps))
        obtain ⟨_, _, _, is, _, _⟩ := P
        obtain ⟨_, _, _, is', _, _⟩ := Q
        simp only [interps] at h1 h2
        dsimp only
        rw [← h1]
        split
        · next i hi =>
          obtain ⟨g, ts, ps, b⟩ := i
          dsimp only
          split
          · next bs hbs =>
            exact hpred (by omega) b _ ⟨RE_mono (fun x _ => tyOk_nil x) b (h2 _ _ _ _ hi),
              Vars.bind' hbs hv⟩
          · exact Same.stuck
          · exact Same.oof
        · exact Same.stuck
        · exact Same.oof
    case FunctionInvocation f tps es => parts; rename_i vs hv; exact fcall_same hA hG hpred hre.1 hre.2.1 hv
    case IfExpr a b c => parts; split <;> exact he _ _ (by omega) (by sub_reach)
    case ADT c tps es => parts; rename_i vs hv; exact fconstruct_same hO hA hG hpred hre.1 hre.2.1 hv
    case ADTSelector a sel =>
      parts
      rename_i v hv
      split
      · next c tps vs =>
        obtain ⟨hc, -, hv⟩ := RV_adt.1 hv
        have h1 := (hA.ctor c hc).1
        obtain ⟨_, cs, _, _, _, _⟩ := P
        obtain ⟨_, cs', _, _, _, _⟩ := Q
        simp only [ctors] at h1
        dsimp only
        rw [← h1]
        split
        · exact Same.refl fun v h => select_field_RV hv h
        · exact Same.stuck
        · exact Same.oof
      · exact Same.stuck
    case Equals a b =>
      parts
      rename_i v hv w hw
      same_step Same.of_eq (hve v w hv hw) with r hr
      exact Same.ok RV_bool
    case And es => exact feval_and_same (hlist es env (by omega) (by sub_reach))
    case Or es => exact feval_or_same (hlist es env (by omega) (by sub_reach))
    case Implies a b =>
      parts
      split
      · part hb; exact Same.ok RV_bool
      · exact Same.ok RV_bool
    case Tuple es => parts; rename_i vs hv; exact Same.ok (RV_tuple.2 hv)
    case TupleSelect a i =>
      parts
      split
      · next hv => exact Same.refl fun v h => nth_RV (RV_tuple.1 hv) h
      · exact Same.stuck
    case FiniteSet es t =>
      parts
      rename_i vs hv
      same_step set_insert_all_same hve hO (xs := []) (by simp) hv with ys hy
      exact Same.ok (RV_set.2 hy)
    case SetAdd a b =>
      parts
      rename_i s hs v hv
      same_step set_insert_same hve hO (set_elems_RV hs) hv with ys hy
      exact Same.ok (set_with_RV hs hy)
    case ElementOfSet a b =>
      parts
      rename_i v hv s hs
      same_step Same.of_eq (set_contains_same hO fun x hx => hve x v (set_elems_RV hs x hx) hv) with r hr
      exact Same.ok RV_bool
    case SubsetOf a b =>
      parts
      rename_i s hs u hu
      same_step Same.of_eq (subset_same hO fun x hx y hy =>
        hve y x (set_elems_RV hu y hy) (set_elems_RV hs x hx)) with r hr
      exact Same.ok RV_bool
    case SetIntersection a b =>
      parts
      rename_i s hs u hu
      same_step set_filter_same hve hO (keep := true) (set_elems_RV hu) (set_elems_RV hs) with ys hy
      exact Same.ok (set_with_RV hs hy)
    case SetUnion a b =>
      parts
      rename_i s hs u hu
      same_step set_insert_all_same hve hO (set_elems_RV hs) (set_elems_RV hu) with ys hy
      exact Same.ok (set_with_RV hs hy)
    case SetDifference a b =>
      parts
      rename_i s hs u hu
      same_step set_filter_same hve hO (keep := false) (set_elems_RV hu) (set_elems_RV hs) with ys hy
      exact Same.ok (set_with_RV hs hy)
    case FiniteBag es t => parts; rename_i ys hy; exact Same.ok (RV_bag.2 hy)
    case BagAdd a b =>
      parts
      rename_i s hs v hv
      same_step Same.of_eq (bag_get_same' hve hO hv (bag_entries_RV hs)) with k hk
      same_step bag_set_same hve hO (m := k + 1) hv (bag_entries_RV hs) with ys hy
      exact Same.ok (bag_with_RV hs hy)
    case MultiplicityInBag a b =>
      parts
      rename_i v hv s hs
      same_step Same.of_eq (bag_get_same' hve hO hv (bag_entries_RV hs)) with k hk
      exact Same.ok RV_int
    case BagIntersection a b =>
      parts
      rename_i s hs u hu
      same_step bag_merge_same hve hO (op := .IntersectionOp) (acc := []) (bag_entries_RV hu)
        (fun _ _ h => nomatch h) (bag_entries_RV hs) with ys hy
      exact Same.ok (bag_with_RV hs hy)
    case BagUnion a b =>
      parts
      rename_i s hs u hu
      same_step bag_add_all_same hve hO (bag_entries_RV hs) (bag_entries_RV hu) with ys hy
      exact Same.ok (bag_with_RV hs hy)
    case BagDifference a b =>
      parts
      rename_i s hs u hu
      same_step bag_merge_same hve hO (op := .DifferenceOp) (acc := []) (bag_entries_RV hu)
        (fun _ _ h => nomatch h) (bag_entries_RV hs) with ys hy
      exact Same.ok (bag_with_RV hs hy)
    case FiniteMap es d t u => parts; rename_i ys hy v hv; exact Same.ok (RV_map.2 ⟨hy, hv⟩)
    case MapApply a b =>
      parts
      rename_i m hm k hk
      split
      · obtain ⟨h1, h2⟩ := RV_map.1 hm; exact map_get_same' hve hO h1 hk h2
      · exact Same.stuck
    case MapUpdated a b c =>
      parts
      rename_i m hm k hk v hv
      split
      · obtain ⟨h1, h2⟩ := RV_map.1 hm
        same_step map_put_same hve hO hk hv h1 with ys hy
        exact Same.ok (RV_map.2 ⟨hy, h2⟩)
      · exact Same.stuck
    case MapMerge a b c =>
      parts
      rename_i s hs m1 h1 m2 h2
      split
      · split
        · obtain ⟨h1, h3⟩ := RV_map.1 h1
          obtain ⟨h2, h4⟩ := RV_map.1 h2
          same_step map_without_same hve hO (set_elems_RV hs) h2 with ys hy
          same_step map_take_same hve hO h1 h3 hy (set_elems_RV hs) with zs hz
          exact Same.ok (RV_map.2 ⟨hz, h4⟩)
        · exact Same.stuck
      · exact Same.stuck
    case PropAssume p b =>
      rw [← hAs.2 env p (by sub_reach)]
      split
      · exact he _ _ (by omega) (by sub_reach)
      · exact Same.stuck
      · exact Same.oof
    -- the operations on scalars, and propositions
    all_goals try first
      | exact Same.ok (RV_scalar rfl)
      | exact Same.ok (RV_prop'.2 (hr'.capture hr'.1 fun _ h => h))
    all_goals parts
    all_goals try first
      | exact Same.stuck
      | exact Same.ok (RV_scalar rfl)
      | with_reducible exact real_same
      | with_reducible exact arith_plus_same
      | with_reducible exact arith_minus_same
      | with_reducible exact arith_times_same
      | with_reducible exact arith_neg_same
      | with_reducible exact arith_div_same
      | with_reducible exact arith_rem_same
      | with_reducible exact arith_mod_same
      | with_reducible exact bv_binary_same
      | with_reducible exact bv_cast_same
      | with_reducible exact fp_rel_same
      | with_reducible exact fp_binary_same
      | with_reducible exact fp_class_same
    all_goals
      repeat' first | exact Same.stuck | exact Same.oof | exact Same.ok (RV_scalar rfl) | split
    exact real_same


theorem feval_same_k (hO : O.SoundRest) (hA : C.Agree P Q) (hG : GraphR C G) (hAs : AsmSame C A A') :
    ∀ (k : Nat) (n : Int), n.toNat ≤ k → FEvalSame C A A' G O P Q n
  | 0, _, hk => feval_same_step hO hA hG hAs (value_eq_same' hO hA _) fun h => absurd hk (by omega)
  | k + 1, n, hk => feval_same_step hO hA hG hAs (value_eq_same' hO hA _) fun _ =>
      feval_same_k hO hA hG hAs k (n - 1) (by omega)

/-- **The evaluator of the certificates gives an expression the same result in both programs**, if
it only reaches definitions that they share, and the assignments agree on such propositions. -/
theorem feval_same (hO : O.SoundRest) (hA : C.Agree P Q) (hG : GraphR C G) (hAs : AsmSame C A A')
    (n : Int) : FEvalSame C A A' G O P Q n := feval_same_k hO hA hG hAs _ n (Nat.le_refl _)

end Inox.Unused
