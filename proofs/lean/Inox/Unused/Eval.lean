/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Unused.Calls

/-!
# Evaluation only depends on the definitions that are reached
-/

namespace Inox.Unused
open Inox.Semantics

variable {C : Reach} {O : Oracle} {P Q : Program} {qa qa' : Question → Bool} {g : Bool} {n : Int}

set_option hygiene false in
/-- What a part of the expression reaches, the expression does. -/
macro "sub_reach" : tactic => `(tactic| exact
  ⟨by simp only [hre], hvs.mono fun x hx => by simp [occurs_free, hx]⟩)

/-- Goes through the results of the evaluation of a part, which `h` gives. -/
macro "part " h:ident : tactic => `(tactic| (
  rw [← ($h _ _ ?_ ?_).1]
  rotate_left
  · omega
  · sub_reach
  split
  rotate_left
  · exact Same.stuck
  · exact Same.oof
  rename_i r v heq
  have hv := ($h _ _ (by omega) (by sub_reach)).2 _ heq
  clear heq r))

set_option hygiene false in
/-- `part`, as often as possible. -/
macro "parts" : tactic => `(tactic| repeat (first
  | part he | part hb | part hi | part hm | part ht | part hse | part hbg | part hl | part hbe
  | part hme))

set_option maxHeartbeats 4000000 in
/-- Evaluation is the same if it is so for less fuel, and equality is so for this fuel. -/
theorem eval_same_step (hO : O.SoundRest) (hA : C.Agree P Q)
    (hg : g = true → SameAssumptions C P Q qa qa')
    (hve : ∀ a b, RV C a → RV C b → VE O P Q n a b)
    (hpred : 0 < n → EvalSame C O P Q qa qa' g (n - 1)) : EvalSame C O P Q qa qa' g n := by
  suffices H : ∀ s, ∀ (e : Expr) (env : Env), sizeOf e < s → EnvR C e env →
      Same (RV C) (eval_with O qa P g n env e) (eval_with O qa' Q g n env e) from
    fun e env h => H _ e env (Nat.lt_succ_self _) h
  intro s
  induction s with
  | zero => intro e env hs; omega
  | succ s he =>
    intro e env hs hr
    have hb := fun e env hs hr => eval_bool_same (he e env hs hr)
    have hi := fun e env hs hr => eval_int_same (he e env hs hr)
    have hm := fun e env hs hr => eval_rm_same (he e env hs hr)
    have ht := fun e env hs hr => eval_string_same (he e env hs hr)
    have hse := fun e env hs hr => eval_set_same (he e env hs hr)
    have hbg := fun e env hs hr => eval_bag_same (he e env hs hr)
    have hlist : ∀ (es : List Expr) (env : Env), sizeOf es < s → EnvRs C es env → ∀ e ∈ es,
        Same (RV C) (eval_with O qa P g n env e) (eval_with O qa' Q g n env e) :=
      fun es env hs hr e hm => he e env (by have := List.sizeOf_lt_of_mem hm; omega) (hr.mem hm)
    have hl := fun es env hs hr => eval_list_same (hlist es env hs hr)
    have hpair : ∀ (es : List ExprPair) (env : Env), sizeOf es < s → EnvRp C es env →
        ∀ a b, ExprPair.ExprPair a b ∈ es →
        Same (RV C) (eval_with O qa P g n env a) (eval_with O qa' Q g n env a) ∧
        Same (RV C) (eval_with O qa P g n env b) (eval_with O qa' Q g n env b) :=
      fun es env hs hr a b hm => by
        have := List.sizeOf_lt_of_mem hm
        simp only [ExprPair.ExprPair.sizeOf_spec] at this
        exact ⟨he a env (by omega) (hr.mem hm).1, he b env (by omega) (hr.mem hm).2⟩
    have hbe := fun es env hs hr => eval_bag_entries_same (acc := []) hve hO (hpair es env hs hr)
      (fun _ _ h => nomatch h)
    have hme := fun es env hs hr => eval_map_entries_same (acc := []) hve hO (hpair es env hs hr)
      (fun _ _ h => nomatch h)
    have hr' := hr
    obtain ⟨hre, hvs⟩ := hr
    cases e <;> simp at hs <;> simp only [RE] at hre <;> rw [eval_with, eval_with]
    case Assume a b => parts; split; exact he _ _ (by omega) (by sub_reach); exact Same.stuck
    case Variable x => exact Same.refl fun v h => hvs x v (by simp [occurs_free]) h
    case Let x a b =>
      parts
      rename_i v hv
      obtain ⟨tys, vars⟩ := env
      exact he _ _ (by omega) ⟨hre.2, hvs.cons hv fun y hy hne => by simp [occurs_free, hy, hne]⟩
    case Application f es => parts; rename_i hf vs hv; exact apply_same hpred hf hv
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
    case FunctionInvocation f tps es => parts; rename_i vs hv; exact call_same hA hpred hre.1 hre.2.1 hv
    case IfExpr a b c => parts; split <;> exact he _ _ (by omega) (by sub_reach)
    case ADT c tps es => parts; rename_i vs hv; exact construct_same hO hA hpred hre.1 hre.2.1 hv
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
    case And es => exact eval_and_same (hlist es env (by omega) (by sub_reach))
    case Or es => exact eval_or_same (hlist es env (by omega) (by sub_reach))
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
      have h2 : Same (RV C) (eval_with O qa P g n env b) (eval_with O qa' Q g n env b) :=
        he _ _ (by omega) (by sub_reach)
      split
      · next h =>
        obtain ⟨h3, h4⟩ := hg h _ p (hr'.capture hre.1 fun x hx => by simp [occurs_free, hx])
        rw [← h3, ← h4]
        split
        · exact h2
        · split
          · exact Same.stuck
          · exact Same.oof
      · exact h2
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

/-! ## Equality -/

/-- Constructors of the same sort have the same equality, which is shared. -/
theorem sort_equality_same (hA : C.Agree P Q) {c : Id} (hc : C.ctor c) :
    sort_equality P c = sort_equality Q c ∧
      ∀ f, sort_equality P c = some f → C.fn f ∧ ∀ i, C.fnDom f i → C.ctorDom c i := by
  obtain ⟨h1, h2⟩ := hA.ctor c hc
  obtain ⟨_, cs, ss, _, _, _⟩ := P
  obtain ⟨_, cs', ss', _, _, _⟩ := Q
  simp only [ctors, sorts] at h1 h2
  simp only [sort_equality, ← h1]
  split
  · next d s fields hk =>
    obtain ⟨h3, h4⟩ := h2 d s fields hk
    rw [← h3]
    refine ⟨rfl, fun f hf => ?_⟩
    split at hf
    · next hs => exact (h4 _ _ _ _ hs).2 f hf
    · cases hf
  · exact ⟨rfl, fun f hf => nomatch hf⟩

/-- Values that only reach shared definitions compare alike, if the equalities of sorts are the
same in both programs. -/
theorem value_eq_same (hO : O.SoundRest) (hA : C.Agree P Q)
    (hcall : ∀ {f : Id} {tps : List Ty} {vs : List Value}, C.fn f →
      RDat C (TyOk C []) (C.fnDom f) tps → (∀ v ∈ vs, RV C v) →
      call O P false n f tps [] vs = call O Q false n f tps [] vs) :
    ∀ a b, RV C a → RV C b → VE O P Q n a b := by
  suffices H : ∀ s, ∀ a b : Value, sizeOf a < s → sizeOf b < s → RV C a → RV C b →
      VE O P Q n a b from fun a b => H (sizeOf a + sizeOf b + 1) a b (by omega) (by omega)
  intro s
  induction s with
  | zero => intro a b hs; omega
  | succ s ih =>
    intro a b ha hb hra hrb
    have hsub : ∀ {xs ys : List Value}, (∀ x ∈ xs, sizeOf x < s ∧ RV C x) →
        (∀ y ∈ ys, sizeOf y < s ∧ RV C y) → O.subset P n xs ys = O.subset Q n xs ys :=
      fun hx hy => subset_same hO fun x hxm y hym =>
        ih y x (hy y hym).1 (hx x hxm).1 (hy y hym).2 (hx x hxm).2
    have hbag : ∀ {xs ys : List BagEntry},
        (∀ x m, BagEntry.BagEntry x m ∈ xs → sizeOf x < s ∧ RV C x) →
        (∀ y m, BagEntry.BagEntry y m ∈ ys → sizeOf y < s ∧ RV C y) →
        O.sub_bag P n xs ys = O.sub_bag Q n xs ys :=
      fun hx hy => sub_bag_same hO fun x m hxm y k hym =>
        ih y x (hy y k hym).1 (hx x m hxm).1 (hy y k hym).2 (hx x m hxm).2
    have hmem : ∀ {t : Nat} {xs : List Value}, sizeOf xs < t + 1 → t ≤ s → (∀ x ∈ xs, RV C x) →
        ∀ x ∈ xs, sizeOf x < s ∧ RV C x := fun h ht hr x hx =>
      ⟨by have := List.sizeOf_lt_of_mem hx; omega, hr x hx⟩
    have hbmem : ∀ {xs : List BagEntry}, sizeOf xs < s + 1 → BagR C xs →
        ∀ x m, BagEntry.BagEntry x m ∈ xs → sizeOf x < s ∧ RV C x := fun h hr x m hx =>
      ⟨by have := List.sizeOf_lt_of_mem hx; simp at this; omega, hr x m hx⟩
    unfold VE
    rw [hO.value_eq, hO.value_eq Q]
    cases a <;> dsimp only
    case TupleV xs =>
      split
      · simp at ha hb
        exact values_eq_same hO fun x hx y hy =>
          have h1 := hmem (Nat.lt_succ_of_lt (by omega)) (Nat.le_refl s) (RV_tuple.1 hra) x hx
          have h2 := hmem (Nat.lt_succ_of_lt (by omega)) (Nat.le_refl s) (RV_tuple.1 hrb) y hy
          ih x y h1.1 h2.1 h1.2 h2.2
      · rfl
    case SetV t xs =>
      split
      · simp at ha hb
        have h1 := hmem (Nat.lt_succ_of_lt (by omega)) (Nat.le_refl s) (RV_set.1 hra)
        have h2 := hmem (Nat.lt_succ_of_lt (by omega)) (Nat.le_refl s) (RV_set.1 hrb)
        rw [hsub h1 h2, hsub h2 h1]
      · rfl
    case BagV t xs =>
      split
      · simp at ha hb
        have h1 := hbmem (by omega) (RV_bag.1 hra)
        have h2 := hbmem (by omega) (RV_bag.1 hrb)
        rw [hbag h1 h2, hbag h2 h1]
      · rfl
    case MapV t u xs d =>
      split
      · next t' u' ys e =>
        simp at ha hb
        obtain ⟨h1, h2⟩ := RV_map.1 hra
        obtain ⟨h3, h4⟩ := RV_map.1 hrb
        have hx : ∀ k v, MapEntry.MapEntry k v ∈ xs → sizeOf k < s ∧ sizeOf v < s :=
          fun k v h => by have := List.sizeOf_lt_of_mem h; simp at this; omega
        have hy : ∀ k v, MapEntry.MapEntry k v ∈ ys → sizeOf k < s ∧ sizeOf v < s :=
          fun k v h => by have := List.sizeOf_lt_of_mem h; simp at this; omega
        have hv : ∀ a b, (a = d ∨ ∃ x, MapEntry.MapEntry x a ∈ xs) →
            (b = e ∨ ∃ x, MapEntry.MapEntry x b ∈ ys) → VE O P Q n a b := by
          rintro a b (rfl | ⟨x, h⟩) (rfl | ⟨y, h'⟩)
          · exact ih _ _ (by omega) (by omega) h2 h4
          · exact ih _ _ (by omega) (hy _ _ h').2 h2 (h3 _ _ h').2
          · exact ih _ _ (hx _ _ h).2 (by omega) (h1 _ _ h).2 h4
          · exact ih _ _ (hx _ _ h).2 (hy _ _ h').2 (h1 _ _ h).2 (h3 _ _ h').2
        have hkeys : ∀ k w, MapEntry.MapEntry k w ∈ xs ∨ MapEntry.MapEntry k w ∈ ys →
            (∀ x w, MapEntry.MapEntry x w ∈ xs → VE O P Q n x k) ∧
            (∀ x w, MapEntry.MapEntry x w ∈ ys → VE O P Q n x k) := by
          intro k w hk
          have hks : sizeOf k < s ∧ RV C k := by
            rcases hk with h | h
            · exact ⟨(hx _ _ h).1, (h1 _ _ h).1⟩
            · exact ⟨(hy _ _ h).1, (h3 _ _ h).1⟩
          exact ⟨fun x v h => ih _ _ (hx _ _ h).1 hks.1 (h1 _ _ h).1 hks.2,
            fun x v h => ih _ _ (hy _ _ h).1 hks.1 (h3 _ _ h).1 hks.2⟩
        rw [show O.value_eq P n d e = O.value_eq Q n d e from hv d e (.inl rfl) (.inl rfl),
          same_entries_same hO (fun k w h => hkeys k w (.inl h)) hv,
          same_entries_same hO (fun k w h => hkeys k w (.inr h)) hv]
      · rfl
    case ADTV c tps xs =>
      split
      · next d tps' ys =>
        simp at ha hb
        obtain ⟨hc, ht, hx⟩ := RV_adt.1 hra
        obtain ⟨-, -, hy⟩ := RV_adt.1 hrb
        obtain ⟨h1, h2⟩ := sort_equality_same hA hc
        rw [← h1]
        split
        · next f hf =>
          split
          · split
            · obtain ⟨hf, hd⟩ := h2 f hf
              rw [hcall hf ((RDat_mono (fun x _ => tyOk_nil x) _ ht).dom hd) (by
                simp at hx hy ⊢; exact ⟨hx, hy⟩)]
            · rfl
          · rfl
        · split
          · exact values_eq_same hO fun x hx' y hy' =>
              have h1 := hmem (Nat.lt_succ_of_lt (by omega)) (Nat.le_refl s) hx x hx'
              have h2 := hmem (Nat.lt_succ_of_lt (by omega)) (Nat.le_refl s) hy y hy'
              ih x y h1.1 h2.1 h1.2 h2.2
          · rfl
      · rfl

end Inox.Unused
