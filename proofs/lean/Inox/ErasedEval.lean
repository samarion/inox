/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FEquivalent
public import Inox.ErasedCalls
import all Inox.Semantics
import all Inox.FEval

@[expose] public section

/-!
# Evaluation at type arguments that differ only in their refinements

An expression that builds no lambda and no quantifier (`tyFree`), of the evaluator of the proofs (`fevalA`), gives
equivalent results (`equiv_value`) in two environments whose type parameters are the same without their refinements
(`ErasedAlike`) and whose variables have equivalent values (`VarsEV`): `feval_erased`. Its type arguments go to the
calls of functions, whose bodies are such expressions again (`CallsEV`), to the constructors, whose values keep
their erasure, to the uninterpreted functions, whose interpretations are looked up at their erasure, and to the
types of the literal sets, bags and maps that it builds, which the values keep, refinements included, and which the
equivalence of values compares erased. The closures that it applies are equivalent, and so give equivalent results
(`fapply_rl`).

So a function whose body, and those of the functions that it calls, are such expressions gives equivalent results at
type arguments that are the same without their refinements (`calls_ev`), and at their erasure in particular
(`fcall_erase`, `feval_call_erase`), in both directions. Equivalent values are compared alike (`value_eq_eq`) and
admitted alike (`Oracle.Respects.admits`).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Inox.TypeFree

open Inox.Semantics Inox.Equivalent Inox.FEquivalent

/-! ## Variables with equivalent values -/

/-- The variables have equivalent values in both lists, or are unbound in both. -/
def VarsEV (v1 v2 : List Binding) : Prop := ∀ x, equiv_lookup x v1 x v2 = true

theorem VarsEV.refl (v : List Binding) : VarsEV v v := fun x => by
  rw [lookup_eq]
  cases h : lookup_var v x with
  | Ok w => simp [lk, eqv_refl]
  | Stuck => simp [lk]
  | OutOfFuel => exact absurd h (lookup_not_oof v x)

theorem VarsEV.lookup {v1 v2 : List Binding} (h : VarsEV v1 v2) (x : Id) :
    RL EV (lookup_var v1 x) (lookup_var v2 x) := by
  have := h x
  rw [lookup_eq] at this
  have h1 := lookup_not_oof v1 x
  have h2 := lookup_not_oof v2 x
  refine Or.inr ?_
  revert this h1 h2
  cases lookup_var v1 x <;> cases lookup_var v2 x <;> simp [lk, RR, EV]

theorem VarsEV.cons {v1 v2 : List Binding} (h : VarsEV v1 v2) (x : Id) {v w : Value} (hv : EV v w) :
    VarsEV (.Binding x v :: v1) (.Binding x w :: v2) := fun y => by
  rw [lookup_eq]
  simp only [lookup_var]
  split
  · simpa [lk] using hv
  · rw [← lookup_eq]; exact h y

theorem VarsEV.binds {ids : List Id} {vs ws : List Value} {bs bs' : List Binding}
    (h1 : bind_all ids vs = .Ok bs) (h2 : bind_all ids ws = .Ok bs') (hv : EVs vs ws) : VarsEV bs bs' :=
  same_binds ids vs ws bs bs' h1 h2 hv

/-! ## Parts of expressions of `tyFree` -/

theorem tyFrees_mem {lit : Ty → Bool} {F C : Id → Bool} :
    ∀ {es : List Expr}, tyFrees lit F C es = true → ∀ {e}, e ∈ es → tyFree lit F C e = true
  | [], _, _, he => by cases he
  | e :: es, h, a, ha => by
    simp only [tyFrees, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h.1
    · exact tyFrees_mem h.2 ha

theorem tyFreePairs_mem {lit : Ty → Bool} {F C : Id → Bool} :
    ∀ {es : List ExprPair}, tyFreePairs lit F C es = true → ∀ {a b}, ExprPair.ExprPair a b ∈ es →
      tyFree lit F C a = true ∧ tyFree lit F C b = true
  | [], _, _, _, he => by cases he
  | .ExprPair c d :: es, h, a, b, ha => by
    simp only [tyFreePairs, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ha with ha | ha
    · cases ha; exact h.1
    · exact tyFreePairs_mem h.2 ha

/-! ## Lists of expressions -/

section
variable {A : Asm} {Gr : Graph} {O : Oracle} {P : Program} {n : Int} {E E' : Env}

theorem el_list : ∀ (es : List Expr), (∀ e ∈ es, RL EV (fevalA A Gr O P n E e) (fevalA A Gr O P n E' e)) →
    RL EVs (feval_listA A Gr O P n E es) (feval_listA A Gr O P n E' es)
  | [], _ => by rw [feval_listA, feval_listA]; simp [RL, RR, EVs]
  | e :: es, ih => by
    rw [feval_listA, feval_listA]
    rl_step (ih e List.mem_cons_self) with w hw
    rl_step (el_list es (fun a ha => ih a (List.mem_cons_of_mem _ ha))) with ws hws
    simp [RL, RR, EVs, show equiv_value _ w = true from hw, show equiv_values _ ws = true from hws]

theorem el_and : ∀ (es : List Expr), (∀ e ∈ es, RL EV (fevalA A Gr O P n E e) (fevalA A Gr O P n E' e)) →
    RL EV (feval_andA A Gr O P n E es) (feval_andA A Gr O P n E' es)
  | [], _ => by rw [feval_andA, feval_andA]; exact RL.refl_ev _
  | e :: es, ih => by
    rw [feval_andA, feval_andA]
    rl_step (rl_bool (ih e List.mem_cons_self)) with b' hb
    subst hb
    split
    · exact el_and es (fun a ha => ih a (List.mem_cons_of_mem _ ha))
    · exact RL.refl_ev _

theorem el_or : ∀ (es : List Expr), (∀ e ∈ es, RL EV (fevalA A Gr O P n E e) (fevalA A Gr O P n E' e)) →
    RL EV (feval_orA A Gr O P n E es) (feval_orA A Gr O P n E' es)
  | [], _ => by rw [feval_orA, feval_orA]; exact RL.refl_ev _
  | e :: es, ih => by
    rw [feval_orA, feval_orA]
    rl_step (rl_bool (ih e List.mem_cons_self)) with b' hb
    subst hb
    split
    · exact RL.refl_ev _
    · exact el_or es (fun a ha => ih a (List.mem_cons_of_mem _ ha))

theorem el_bag_entries (hR : O.Respects) : ∀ (es : List ExprPair) (acc acc' : List BagEntry),
    (∀ a b, ExprPair.ExprPair a b ∈ es →
      RL EV (fevalA A Gr O P n E a) (fevalA A Gr O P n E' a) ∧
      RL EV (fevalA A Gr O P n E b) (fevalA A Gr O P n E' b)) → EB acc acc' →
    RL EB (feval_bag_entriesA A Gr O P n E acc es) (feval_bag_entriesA A Gr O P n E' acc' es)
  | [], _, _, _, ha => by rw [feval_bag_entriesA, feval_bag_entriesA]; exact Or.inr ha
  | .ExprPair k c :: es, acc, acc', ih, ha => by
    rw [feval_bag_entriesA, feval_bag_entriesA]
    have h1 := ih k c List.mem_cons_self
    rl_step h1.1 with w hw
    rl_step (rl_int h1.2) with m hm
    subst hm
    rl_step (Or.inr (bag_set_rr hR _ ha hw)) with acc2 h2
    exact el_bag_entries hR es _ _ (fun a b hm => ih a b (List.mem_cons_of_mem _ hm)) h2

theorem el_map_entries (hR : O.Respects) : ∀ (es : List ExprPair) (acc acc' : List MapEntry),
    (∀ a b, ExprPair.ExprPair a b ∈ es →
      RL EV (fevalA A Gr O P n E a) (fevalA A Gr O P n E' a) ∧
      RL EV (fevalA A Gr O P n E b) (fevalA A Gr O P n E' b)) → EM acc acc' →
    RL EM (feval_map_entriesA A Gr O P n E acc es) (feval_map_entriesA A Gr O P n E' acc' es)
  | [], _, _, _, ha => by rw [feval_map_entriesA, feval_map_entriesA]; exact Or.inr ha
  | .ExprPair k c :: es, acc, acc', ih, ha => by
    rw [feval_map_entriesA, feval_map_entriesA]
    have h1 := ih k c List.mem_cons_self
    rl_step h1.1 with w hw
    rl_step h1.2 with w' hw'
    rl_step (Or.inr (map_put_rr hR ha hw hw')) with acc2 h2
    exact el_map_entries hR es _ _ (fun a b hm => ih a b (List.mem_cons_of_mem _ hm)) h2

end

/-! ## Evaluation -/

/-- The functions of `F` give equivalent results to equivalent arguments at type arguments that are the same without
their refinements, at the fuel `n`, or the first is out of fuel. -/
def CallsEV (A : Asm) (Gr : Graph) (O : Oracle) (P : Program) (F : Id → Bool) (n : Int) : Prop :=
  ∀ f, F f = true → ∀ (ts1 ts2 : List Ty) (t1 t2 : List TypeBinding),
    erase_all (O.resolve_all t1 ts1) = erase_all (O.resolve_all t2 ts2) → ∀ vs ws, EVs vs ws →
      RL EV (fcallA A Gr O P n f ts1 t1 vs) (fcallA A Gr O P n f ts2 t2 ws)

section
variable {A : Asm} {Gr : Graph} {O : Oracle} {P : Program} {n : Int} (hO : O.Sound) (hR : O.Respects)
  {lit : Ty → Bool} {F C : Id → Bool} (hC : InvsOf F C P) (hF : CallsEV A Gr O P F n)
  (hpred : 0 < n → ∀ (e f : Expr) (rho : List IdPair) (v1 v2 : List Binding)
    (ta tb : List TypeBinding), G rho v1 v2 (pair_expr ta tb rho e f) →
    RL EV (fevalA A Gr O P (n - 1) (.Env ta v1) e) (fevalA A Gr O P (n - 1) (.Env tb v2) f))
  {ta tb : List TypeBinding} (hT : ErasedAlike O ta tb)

theorem fconstruct_erased (hc : C c = true) (tps : List Ty) (v1 v2 : List Binding) {vs ws : List Value}
    (hv : EVs vs ws) (hC : InvsOf F C P) (hF : CallsEV A Gr O P F n) (hO : O.Sound) (hT : ErasedAlike O ta tb) :
    RL EV (fconstructA A Gr O P n (.Env ta v1) c tps vs) (fconstructA A Gr O P n (.Env tb v2) c tps ws) := by
  have hres := hT.resolve_all hO tps
  unfold fconstructA
  cases P with
  | Program fs cs ss is eq _ =>
    simp only [env_types, hres]
    split
    · rename_i k hk
      cases k with
      | Constructor a s b =>
        dsimp only
        split
        · rename_i srt hs
          split
          · exact Or.inr (ev_adt hv)
          · rename_i inv
            rl_step (hF _ (hC c hc _ _ _ _ _ _ _ hk hs) tps tps ta tb hres _ _ (show EVs [_] [_] by
              simpa [EVs] using ev_adt hv)) with holds hh
            apply eqv_elim _ _ hh
            case scalar =>
              intro v _; split <;> first | exact Or.inr (ev_adt hv) | exact Or.inr trivial
            case prop => intros; exact Or.inr (ev_adt hv)
            all_goals (intros; exact Or.inr trivial)
        · exact Or.inr trivial
        · exact Or.inr trivial
    · exact Or.inr trivial
    · exact Or.inr trivial

set_option hygiene false in
/-- The induction hypothesis of `feval_erased` for a subexpression. -/
macro "eih_sub" : term => `(ih _ (by omega) _ _ (by assumption) (by assumption))

set_option hygiene false in
/-- The induction hypothesis of `feval_erased` for the expressions of a list. -/
macro "eih_list" : term => `(fun a ha =>
  ih a (by have := List.sizeOf_lt_of_mem ha; omega) _ _ hv (tyFrees_mem (by assumption) ha))

set_option hygiene false in
/-- The induction hypothesis of `feval_erased` for the expressions of a list of pairs. -/
macro "eih_pairs" : term => `(fun a b hm =>
  And.intro (ih a (by have := pair_size_left hm; omega) _ _ hv (tyFreePairs_mem (by assumption) hm).1)
    (ih b (by have := pair_size_left hm; omega) _ _ hv (tyFreePairs_mem (by assumption) hm).2))

set_option hygiene false in
/-- The start of a case of `feval_erased`. -/
macro "ee_pre" : tactic => `(tactic| (
  simp only [tyFree, Bool.and_eq_true] at hf
  try casesm* _ ∧ _
  rw [fevalA, fevalA]
  try simp only [env_bind, env_vars, env_types]))

set_option hygiene false in
/-- One step of `feval_erased`. -/
macro "ee_auto" : tactic => `(tactic| repeat' (first
  | exact RL.refl_ev _
  | exact Or.inr trivial
  | exact Or.inl rfl
  | exact eih_sub
  | rl_step eih_sub with w hw
  | (rl_step (rl_bool eih_sub) with b' hb; subst hb)
  | (rl_step (rl_int eih_sub) with b' hb; subst hb)
  | (rl_step (rl_rm eih_sub) with b' hb; subst hb)
  | (rl_step (rl_string eih_sub) with b' hb; subst hb)
  | rl_step (rl_set eih_sub) with w hw
  | rl_step (rl_bag eih_sub) with w hw
  | rl_step (el_list _ eih_list) with ws hws
  | exact el_and _ eih_list
  | exact el_or _ eih_list
  | exact Or.inr (plus_rr (by assumption) (by assumption))
  | exact Or.inr (minus_rr (by assumption) (by assumption))
  | exact Or.inr (times_rr (by assumption) (by assumption))
  | exact Or.inr (div_rr (by assumption) (by assumption))
  | exact Or.inr (rem_rr (by assumption) (by assumption))
  | exact Or.inr (mod_rr (by assumption) (by assumption))
  | exact Or.inr (neg_rr (by assumption))
  | (rl_step (Or.inr (lt_rr (by assumption) (by assumption))) with b' hb; subst hb)
  | (rl_step (Or.inr (le_rr (by assumption) (by assumption))) with b' hb; subst hb)
  | exact Or.inr (bv_binary_rr _ (by assumption) (by assumption))
  | exact Or.inr (bv_cast_rr _ (by assumption))
  | exact Or.inr (fp_rel_rr _ (by assumption) (by assumption))
  | exact Or.inr (fp_binary_rr _ _ (by assumption) (by assumption))
  | exact Or.inr (fp_class_rr _ (by assumption))
  | (rl_step (Or.inr (fp_cast_rr _ _ _ (by assumption))) with b' hb; subst hb)
  | (apply eqv_elim _ _ hw <;> clear hw
     case tuple => intros; repeat' (first | exact Or.inr trivial | split)
     case closure => intros; repeat' (first | exact Or.inr trivial | split)
     case set => intros; repeat' (first | exact Or.inr trivial | split)
     case bag => intros; repeat' (first | exact Or.inr trivial | split)
     case map => intros; repeat' (first | exact Or.inr trivial | split)
     case adt => intros; repeat' (first | exact Or.inr trivial | split)
     case prop => intros; repeat' (first | exact Or.inr trivial | split)
     intro _ _)
  | split))

include hO hR hC hF hpred hT in
set_option maxHeartbeats 8000000 in
/-- An expression of `tyFree` gives equivalent results in environments whose type parameters are the same
without their refinements and whose variables have equivalent values, or the first is out of fuel. -/
theorem feval_erased : ∀ (e : Expr) (v1 v2 : List Binding), VarsEV v1 v2 → tyFree lit F C e = true →
    RL EV (fevalA A Gr O P n (.Env ta v1) e) (fevalA A Gr O P n (.Env tb v2) e) := by
  suffices h : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ (v1 v2 : List Binding), VarsEV v1 v2 →
      tyFree lit F C e = true →
      RL EV (fevalA A Gr O P n (.Env ta v1) e) (fevalA A Gr O P n (.Env tb v2) e) from
    fun e => h _ e (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs v1 v2 hv hf
    cases e <;> (simp at hs)
    case Variable x =>
      rw [fevalA, fevalA]
      exact hv.lookup x
    case Let x value body =>
      ee_pre
      rl_step eih_sub with w hw
      exact ih _ (by omega) _ _ (hv.cons x hw) (by assumption)
    case Application callee args =>
      ee_pre
      rl_step eih_sub with g hg
      rl_step (el_list _ eih_list) with ws hws
      exact fapply_rl hpred hg hws
    case Lambda ps b => simp [tyFree] at hf
    case Forall ps b => simp [tyFree] at hf
    case PropAnd es => simp [tyFree] at hf
    case PropOr es => simp [tyFree] at hf
    case PropImplies a b => simp [tyFree] at hf
    case PropNot a => simp [tyFree] at hf
    case PropEquals a b => simp [tyFree] at hf
    case PropIf a b c => simp [tyFree] at hf
    case PropAssume a b => simp [tyFree] at hf
    case ExtEquals a b => simp [tyFree] at hf
    case ExtElementOfSet a b => simp [tyFree] at hf
    case ExtSubsetOf a b => simp [tyFree] at hf
    case UninterpretedCall g tps args =>
      simp only [tyFree] at hf
      rw [fevalA, fevalA]
      simp only [env_types]
      rl_step' (el_list _ (fun a ha =>
        ih a (by have := List.sizeOf_lt_of_mem ha; omega) _ _ hv (tyFrees_mem hf ha))) with vs ws hws
      simp only [hT.resolve_all hO tps]
      split
      · exact Or.inl rfl
      · cases P with
        | Program fs cs ss is eq _ =>
          dsimp only
          split
          · rename_i i _
            cases i with
            | Interpretation nm us params _ _ body =>
              dsimp only
              have hvl := values_length hws
              rcases bind_cases params vs with ⟨bs, hb, hl⟩ | ⟨hb, hl⟩ <;>
                rcases bind_cases params ws with ⟨bs', hb', hl'⟩ | ⟨hb', hl'⟩
              · rw [hb, hb']
                obtain ⟨ps, hps, hd⟩ := refl_expr (TEq.self []) Diag.nil body
                exact hpred (by omega) body body [] _ _ _ _
                  ⟨ps, hps, Rel.same hd (same_binds params vs ws bs bs' hb hb' hws)⟩
              · omega
              · omega
              · rw [hb, hb']; exact Or.inr trivial
          · exact Or.inr trivial
          · exact Or.inr trivial
    case FunctionInvocation g tps args =>
      ee_pre
      rl_step (el_list _ eih_list) with ws hws
      exact hF g (by assumption) tps tps ta tb (hT.resolve_all hO tps) _ _ hws
    case ADT c tps args =>
      ee_pre
      rl_step (el_list _ eih_list) with ws hws
      exact fconstruct_erased (by assumption) tps v1 v2 hws hC hF hO hT
    case IsConstructor a c =>
      ee_pre
      rl_step eih_sub with w hw
      apply eqv_elim _ _ hw <;> intros <;> exact RL.refl_ev _
    case ADTSelector a sel =>
      ee_pre
      rl_step eih_sub with w hw
      apply eqv_elim _ _ hw
      case adt =>
        intro c tps vs ws hvs
        cases P with
        | Program fs cs ss is eq _ =>
          dsimp only
          split
          · rename_i k _
            cases k
            exact Or.inr (select_field_rr _ _ _ _ hvs)
          · exact Or.inr trivial
          · exact Or.inr trivial
      all_goals (intros; exact RL.refl_ev _)
    case Equals a b =>
      ee_pre
      rl_step eih_sub with a' ha
      rl_step eih_sub with b' hb
      rw [value_eq_eq hR ha hb]
      exact RL.refl_ev _
    case Tuple es =>
      ee_pre
      rl_step (el_list _ eih_list) with ws hws
      exact Or.inr (ev_tuple hws)
    case TupleSelect t i =>
      ee_pre
      rl_step eih_sub with w hw
      apply eqv_elim _ _ hw
      case tuple => intro vs ws hvs; exact Or.inr (nth_rr _ _ _ hvs)
      all_goals (intros; exact RL.refl_ev _)
    case FiniteSet es base =>
      ee_pre
      rl_step (el_list _ eih_list) with ws hws
      rl_step (Or.inr (set_insert_all_rr hR _ _ _ _ (show EVs [] [] from values_nil) hws))
        with zs hz
      exact Or.inr (ev_set' (hT.resolve hO base) hz)
    case SetAdd a b =>
      ee_pre
      rl_step (rl_set eih_sub) with s' hs'
      rl_step eih_sub with w hw
      rl_step (Or.inr (set_insert_rr hR (set_elems_ev hs') hw)) with zs hz
      exact Or.inr (set_with_ev hs' hz)
    case ElementOfSet a b =>
      ee_pre
      rl_step eih_sub with w hw
      rl_step (rl_set eih_sub) with s' hs'
      rw [set_contains_eq hR (set_elems_ev hs') hw]
      exact RL.refl_ev _
    case SubsetOf a b =>
      ee_pre
      rl_step (rl_set eih_sub) with s1 h1
      rl_step (rl_set eih_sub) with s2 h2
      rw [subset_eq hR (set_elems_ev h1) (set_elems_ev h2)]
      exact RL.refl_ev _
    case SetIntersection a b =>
      ee_pre
      rl_step (rl_set eih_sub) with s1 h1
      rl_step (rl_set eih_sub) with s2 h2
      rl_step (Or.inr (set_filter_rr hR _ (set_elems_ev h2) _ _ (set_elems_ev h1))) with zs hz
      exact Or.inr (set_with_ev h1 hz)
    case SetDifference a b =>
      ee_pre
      rl_step (rl_set eih_sub) with s1 h1
      rl_step (rl_set eih_sub) with s2 h2
      rl_step (Or.inr (set_filter_rr hR _ (set_elems_ev h2) _ _ (set_elems_ev h1))) with zs hz
      exact Or.inr (set_with_ev h1 hz)
    case SetUnion a b =>
      ee_pre
      rl_step (rl_set eih_sub) with s1 h1
      rl_step (rl_set eih_sub) with s2 h2
      rl_step (Or.inr (set_insert_all_rr hR _ _ _ _ (set_elems_ev h1) (set_elems_ev h2)))
        with zs hz
      exact Or.inr (set_with_ev h1 hz)
    case FiniteBag es base =>
      ee_pre
      rl_step (el_bag_entries hR _ _ _ eih_pairs
        (show EB [] [] from bag_nil)) with zs hz
      exact Or.inr (ev_bag' (hT.resolve hO base) hz)
    case BagAdd a b =>
      ee_pre
      rl_step (rl_bag eih_sub) with s' hs'
      rl_step eih_sub with w hw
      rw [bag_get_eq hR (bag_entries_eb hs') hw]
      split
      rotate_left
      · exact Or.inr trivial
      · exact Or.inr trivial
      rl_step (Or.inr (bag_set_rr hR _ (bag_entries_eb hs') hw)) with zs hz
      exact Or.inr (bag_with_ev hs' hz)
    case MultiplicityInBag a b =>
      ee_pre
      rl_step eih_sub with w hw
      rl_step (rl_bag eih_sub) with s' hs'
      rw [bag_get_eq hR (bag_entries_eb hs') hw]
      exact RL.refl_ev _
    case BagIntersection a b =>
      ee_pre
      rl_step (rl_bag eih_sub) with s1 h1
      rl_step (rl_bag eih_sub) with s2 h2
      rl_step (Or.inr (bag_merge_rr hR _ (bag_entries_eb h2) _ _ _ _
        (show EB [] [] from bag_nil) (bag_entries_eb h1))) with zs hz
      exact Or.inr (bag_with_ev h1 hz)
    case BagDifference a b =>
      ee_pre
      rl_step (rl_bag eih_sub) with s1 h1
      rl_step (rl_bag eih_sub) with s2 h2
      rl_step (Or.inr (bag_merge_rr hR _ (bag_entries_eb h2) _ _ _ _
        (show EB [] [] from bag_nil) (bag_entries_eb h1))) with zs hz
      exact Or.inr (bag_with_ev h1 hz)
    case BagUnion a b =>
      ee_pre
      rl_step (rl_bag eih_sub) with s1 h1
      rl_step (rl_bag eih_sub) with s2 h2
      rl_step (Or.inr (bag_add_all_rr hR _ _ _ _ (bag_entries_eb h1) (bag_entries_eb h2)))
        with zs hz
      exact Or.inr (bag_with_ev h1 hz)
    case FiniteMap es d kt vt =>
      ee_pre
      rl_step (el_map_entries hR _ _ _ eih_pairs
        (show EM [] [] from map_nil)) with zs hz
      rl_step eih_sub with d' hd
      exact Or.inr (ev_map' (hT.resolve hO kt) (hT.resolve hO vt) hz hd)
    case MapApply m k =>
      ee_pre
      rl_step eih_sub with m' hm
      rl_step eih_sub with k' hk
      apply eqv_elim _ _ hm
      case scalar => rl_scalar_stuck
      case map => intro kt vt kt2 vt2 xs ys d e _ _ hxs hde; exact Or.inr (map_get_rr hR hxs hk hde)
      all_goals (intros; exact Or.inr trivial)
    case MapUpdated m k v =>
      ee_pre
      rl_step eih_sub with m' hm
      rl_step eih_sub with k' hk
      rl_step eih_sub with v' hv
      apply eqv_elim _ _ hm
      case scalar => rl_scalar_stuck
      case map =>
        intro kt vt kt2 vt2 xs ys d e hkt hvt hxs hde
        dsimp only
        rl_step (Or.inr (map_put_rr hR hxs hk hv)) with zs hz
        exact Or.inr (ev_map' hkt hvt hz hde)
      all_goals (intros; exact Or.inr trivial)
    case MapMerge mask m1 m2 =>
      ee_pre
      rl_step (rl_set eih_sub) with ks' hks
      rl_step eih_sub with m1' hm1
      rl_step eih_sub with m2' hm2
      apply eqv_elim _ _ hm1
      case scalar => rl_scalar_stuck
      case map =>
        intro kt vt kt' vt' xs ys d e _ _ hxs hde
        apply eqv_elim _ _ hm2
        case scalar => rl_scalar_stuck
        case map =>
          intro kt2 vt2 kt2' vt2' xs2 ys2 d2 e2 hkt2 hvt2 hxs2 hde2
          dsimp only
          rl_step (Or.inr (map_without_rr hR (set_elems_ev hks) _ _ hxs2)) with rest hrest
          rl_step (Or.inr (map_take_rr hR hxs hde _ _ _ _ hrest (set_elems_ev hks))) with zs hz
          exact Or.inr (ev_map' hkt2 hvt2 hz hde2)
        all_goals (intros; exact Or.inr trivial)
      all_goals (intros; exact Or.inr trivial)
    case FPFMA rm e1 e2 e3 =>
      ee_pre
      rl_step (rl_rm eih_sub) with m' hm
      subst hm
      rl_step' eih_sub with a a' ha
      rl_step' eih_sub with b b' hb
      rl_step' eih_sub with c c' hc
      rl_scalar ha a a'
      rl_scalar hb b b'
      rl_scalar hc c c'
      exact RL.refl_ev _
    all_goals (ee_pre; ee_auto)

end

/-! ## Calls -/

section
variable {A : Asm} {Gr : Graph} {O : Oracle} {P : Program} (hO : O.Sound) (hR : O.Respects)
  (hG : GraphRespects Gr) {lit : Ty → Bool} {F C : Id → Bool} (hC : InvsOf F C P) (hB : BodiesFree lit F C P)
  (hresp : ∀ (m : Int) (e f : Expr) (rho : List IdPair) (v1 v2 : List Binding)
    (ta tb : List TypeBinding), G rho v1 v2 (pair_expr ta tb rho e f) →
    RL EV (fevalA A Gr O P m (.Env ta v1) e) (fevalA A Gr O P m (.Env tb v2) f))
include hO hR hG hC hB hresp

/-- A step of `calls_ev`: the calls at the fuel `n` give equivalent results where those at `n - 1` do. -/
theorem calls_step {n : Int} (ih : CallsEV A Gr O P F (n - 1)) : CallsEV A Gr O P F n := by
  intro f hf ts1 ts2 t1 t2 ht vs ws hv
  unfold fcallA
  split
  · exact Or.inl rfl
  · rename_i hn
    split
    · rename_i g hg
      exact hG f g hg vs ws hv
    · cases P with
      | Program fs cs ss is eq _ =>
        dsimp only
        split
        · rename_i fd hfd
          cases fd with
          | FunDef nm tparams params _ _ body =>
            dsimp only
            have hvl := values_length hv
            rcases bind_cases params vs with ⟨bs, hb, hl⟩ | ⟨hb, hl⟩ <;>
              rcases bind_cases params ws with ⟨bs', hb', hl'⟩ | ⟨hb', hl'⟩
            · rw [hb, hb']
              exact feval_erased hO hR hC ih (fun _ => hresp (n - 1 - 1))
                (erasedAlike_bind hO tparams ts1 ts2 ht) body bs bs' (VarsEV.binds hb hb' hv)
                (hB f hf _ _ _ _ _ _ hfd)
            · omega
            · omega
            · rw [hb, hb']; exact Or.inr trivial
        · exact Or.inr trivial
        · exact Or.inr trivial

/-- The functions of `F`, whose bodies are of `tyFree`, give equivalent results to equivalent arguments at type
arguments that are the same without their refinements, or the first is out of fuel. -/
theorem calls_ev : ∀ (k : Nat) (n : Int), n.toNat ≤ k → CallsEV A Gr O P F n
  | 0, n, hk => calls_step hO hR hG hC hB hresp fun f _ _ _ _ _ _ _ _ _ => by
    unfold fcallA; rw [dite_eq_left_of_eq_true (eq_true (by omega))]; exact Or.inl rfl
  | k + 1, n, hk => calls_step hO hR hG hC hB hresp (calls_ev k (n - 1) (by omega))

/-- A call of a function of `F` gives equivalent results at its type arguments and at their erasure, in both
directions, or the first is out of fuel. -/
theorem fcall_erase {f : Id} (hf : F f = true) (n : Int) (ts : List Ty) (t : List TypeBinding) (vs : List Value) :
    RL EV (fcallA A Gr O P n f ts t vs) (fcallA A Gr O P n f (erase_all ts) t vs) ∧
      RL EV (fcallA A Gr O P n f (erase_all ts) t vs) (fcallA A Gr O P n f ts t vs) :=
  ⟨calls_ev hO hR hG hC hB hresp _ n (Nat.le_refl _) f hf _ _ _ _
      (Inox.Encoded.erase_resolve_erase_all hO t ts).symm _ _ (values_refl' vs),
    calls_ev hO hR hG hC hB hresp _ n (Nat.le_refl _) f hf _ _ _ _
      (Inox.Encoded.erase_resolve_erase_all hO t ts) _ _ (values_refl' vs)⟩

/-- An invocation of a function of `F` evaluates to equivalent results at its type arguments and at their erasure,
in both directions, or the first is out of fuel. -/
theorem feval_call_erase {f : Id} (hf : F f = true) (n : Int) (env : Env) (ts : List Ty) (es : List Expr) :
    RL EV (fevalA A Gr O P n env (.FunctionInvocation f ts es))
        (fevalA A Gr O P n env (.FunctionInvocation f (erase_all ts) es)) ∧
      RL EV (fevalA A Gr O P n env (.FunctionInvocation f (erase_all ts) es))
        (fevalA A Gr O P n env (.FunctionInvocation f ts es)) := by
  simp only [fevalA]
  refine ⟨?_, ?_⟩ <;> split
  · exact (fcall_erase hO hR hG hC hB hresp hf n ts _ _).1
  · exact Or.inr trivial
  · exact Or.inl rfl
  · exact (fcall_erase hO hR hG hC hB hresp hf n ts _ _).2
  · exact Or.inr trivial
  · exact Or.inl rfl

end

/-- The functions of `freeFuns` give equivalent results at type arguments and at their erasure, in both
directions, where the graph and the assignment respect the equivalence of values. -/
theorem freeFuns_fcall_erase {A : Asm} {Gr : Graph} {O : Oracle} {P : Program} (hO : O.Sound)
    (hR : O.Respects) (hG : GraphRespects Gr) (hA : AsmRespects A A) (hX : ExtRespects O P) {lit : Ty → Bool}
    (m : Nat) (L : List Id) {g : Id} (hg : (freeFuns lit P m L).contains g = true) (n : Int) (ts : List Ty)
    (t : List TypeBinding) (vs : List Value) :
    RL EV (fcallA A Gr O P n g ts t vs) (fcallA A Gr O P n g (erase_all ts) t vs) ∧
      RL EV (fcallA A Gr O P n g (erase_all ts) t vs) (fcallA A Gr O P n g ts t vs) := by
  have hF := freeFuns_free (Q := P) lit m L
  have hresp : ∀ (m : Int) (e f : Expr) (rho : List IdPair) (v1 v2 : List Binding)
      (ta tb : List TypeBinding), G rho v1 v2 (pair_expr ta tb rho e f) →
      RL EV (fevalA A Gr O P m (.Env ta v1) e) (fevalA A Gr O P m (.Env tb v2) f) :=
    fun m e f rho v1 v2 ta tb h => (feval_respects_k hR hG hA hX _ m (Nat.le_refl _) e f rho v1 v2 ta tb h).1
  cases P
  exact fcall_erase hO hR hG hF.1 hF.2 hresp hg n ts t vs

end Inox.TypeFree
