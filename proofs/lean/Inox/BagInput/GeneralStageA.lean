import Inox.BagInput.GeneralOps
import Inox.MonoWith

namespace Inox.BagInput.General

open Inox.Semantics Inox.Bags Inox.Joined Inox.Simplified

/-! ### Section 3.2B: Unguarded Bag Bridges & `FiniteBag` Simulation -/

section Bridges

lemma call_get_unguarded {O : Oracle} (hO : O.Sound) {P : Program} {N : BagNames}
    (hN : Names.Distinct N) (hP : HasBags N P) {t x : Value} {d : ℕ} {m : ℤ}
    (h : Mult O P N t x d m) (fuel : ℤ) (tps : List Ty) (tenv : List TypeBinding)
    (hfuel : (d : ℤ) < fuel) :
    call O P false fuel N.get tps tenv [t, x] = .Ok (.IntV m) :=
  Inox.FMono.fcall_sound (Inox.Bags.get_eval hO hN hP h fuel tps tenv hfuel)

lemma call_eq_unguarded_of_valRel {O : Oracle} (hO : O.Sound) {N : BagNames}
    {inv bi eq b1 b2 : Semantics.Id} {R0 Re : InputRead} {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {τ0 : Ty} {a0 a1 b0 b1_v : Value}
    (ha : ValRel O hG τ0.BagType a0 a1) (hb : ValRel O hG τ0.BagType b0 b1_v) :
    ∃ r : Bool,
      (∀ fuel : ℤ, O.value_eq R0.program fuel a0 b0 = .Ok r) ∧
      (∃ m : ℤ, ∀ fuel : ℤ, m ≤ fuel →
        call O Re.program false fuel eq [τ0] [] [a1, b1_v] = .Ok (.BoolV r)) := by
  obtain ⟨r, hve, _, m, hm⟩ := valRel_bag_value_eq hO hG ha hb
  exact ⟨r, hve, m, fun fuel hmf => Inox.FMono.fcall_sound (hm fuel hmf)⟩

lemma call_eq_unguarded_bwd {O : Oracle} (hO : O.Sound) {N : BagNames}
    {inv bi eq b1 b2 : Semantics.Id} {R0 Re : InputRead} {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {τ0 : Ty} {a0 a1 b0 b1_v : Value}
    (ha : ValRel O hG τ0.BagType a0 a1) (hb : ValRel O hG τ0.BagType b0 b1_v)
    {fuel : ℤ} {r1 : Bool}
    (hcall : call O Re.program false fuel eq [τ0] [] [a1, b1_v] = .Ok (.BoolV r1)) :
    ∀ fuel0 : ℤ, O.value_eq R0.program fuel0 a0 b0 = .Ok r1 := by
  obtain ⟨r, hve, m, hm⟩ := call_eq_unguarded_of_valRel hO ha hb
  have hm' := hm (max fuel m) (le_max_right fuel m)
  have hc1 : call_with O (fun _ => false) Re.program false fuel eq [τ0] [] [a1, b1_v] = .Ok (.BoolV r1) := by
    rw [call_with_false_eq]; exact hcall
  have hc2 : call_with O (fun _ => false) Re.program false (max fuel m) eq [τ0] [] [a1, b1_v] = .Ok (.BoolV r) := by
    rw [call_with_false_eq]; exact hm'
  have hle := Inox.BridgeWith.call_mono_all (O := O) (qa := fun _ => false) (P := Re.program)
    (g := false) hO (le_max_left fuel m) eq [τ0] [] [a1, b1_v]
  have hok := hle.ok hc1
  rw [hc2] at hok
  cases hok
  exact hve

lemma inv_leaf_unguarded {O : Oracle} {N : BagNames} {inv bi eq : Semantics.Id}
    {P : Program} (hN : Names.Distinct N) (hB : HasBags N P) (hS : HasSort N inv bi eq P)
    {fuel : ℤ} (hfuel : 0 < fuel) (tps tpv : List Ty) (tenv : List TypeBinding) :
    call O P false fuel inv tps tenv [.ADTV N.leaf tpv []] = .Ok (.BoolV true) := by
  cases P with
  | Program fs cs ss interps eqs ftys =>
    rcases hS with ⟨hinv, _, _⟩
    rw [call, dite_eq_right (by omega), hinv]
    dsimp only [bind_all]
    rw [invBody, eval, eval_or, Semantics.eval_bool, eval, Semantics.eval_bool, eval, eval]
    rw [env_vars, lookup_var]
    simp [hN.elem_leaf]

lemma inv_node_unguarded {O : Oracle} {N : BagNames} {inv bi eq : Semantics.Id}
    {P : Program} (hN : Names.Distinct N) (hB : HasBags N P) (hS : HasSort N inv bi eq P)
    {fuel : ℤ} (hfuel : 0 < fuel) (tps tpv : List Ty) (tenv : List TypeBinding)
    (op l r : Value) :
    call O P false fuel inv tps tenv [.ADTV N.node tpv [op, l, r]] = .Ok (.BoolV true) := by
  cases P with
  | Program fs cs ss interps eqs ftys =>
    rcases hS with ⟨hinv, _, _⟩
    rw [call, dite_eq_right (by omega), hinv]
    dsimp only [bind_all]
    rw [invBody, eval, eval_or, Semantics.eval_bool, eval, Semantics.eval_bool, eval, eval]
    rw [env_vars, lookup_var]
    simp [hN.node_elem.symm]

lemma inv_elem_unguarded {O : Oracle} {N : BagNames} {inv bi eq : Semantics.Id}
    {P : Program} (hN : Names.Distinct N) (hB : HasBags N P) (hS : HasSort N inv bi eq P)
    {fuel : ℤ} (hfuel : 0 < fuel) (tps tpv : List Ty) (tenv : List TypeBinding)
    (k : Value) {n : ℤ} (hn : 0 ≤ n) :
    call O P false fuel inv tps tenv [.ADTV N.elem tpv [k, .IntV n]] = .Ok (.BoolV true) := by
  cases P with
  | Program fs cs ss interps eqs ftys =>
    rcases hB with ⟨_, _, helem⟩
    rcases hS with ⟨hinv, _, _⟩
    rw [call, dite_eq_right (by omega), hinv]
    dsimp only [bind_all]
    rw [invBody, eval, eval_or, Semantics.eval_bool, eval, Semantics.eval_bool, eval, eval]
    rw [env_vars, lookup_var, dite_eq_left rfl]
    simp only [decide_true, Bool.not_true]
    rw [dite_eq_right Bool.false_ne_true]
    rw [eval_or, Semantics.eval_bool, eval, eval, eval, eval]
    rw [env_vars, lookup_var, dite_eq_left rfl]
    simp only [helem, select_field]
    rw [dite_eq_right hN.key_value, dite_eq_left trivial]
    simp [arith_le, arith_lt, hn]

private lemma resolve_all_singleton {O : Oracle} (hO : O.Sound) (tenv : List TypeBinding) (t : Ty) :
    erase_all (O.resolve_all tenv [t]) = [erase (O.resolve tenv t)] := by
  have h1 := hO.resolve_all tenv [t]
  have h0 := hO.resolve_all tenv []
  dsimp only at h1 h0
  rw [h1, h0]
  rfl

lemma construct_leaf_unguarded {O : Oracle} (hO : O.Sound) {N : BagNames} {inv bi eq : Semantics.Id}
    {P : Program} (hN : Names.Distinct N) (hB : HasBags N P) (hS : HasSort N inv bi eq P)
    {fuel : ℤ} (hfuel : 0 < fuel) (env : Env) (t' : Ty) :
    eval O P false fuel env (.ADT N.leaf [t'] []) =
      .Ok (.ADTV N.leaf [erase (O.resolve (env_types env) t')] []) := by
  have hi := inv_leaf_unguarded (O := O) hN hB hS hfuel [t'] [erase (O.resolve (env_types env) t')] (env_types env)
  cases P with
  | Program fs cs ss interps eqs ftys =>
    rcases hS with ⟨hinv, hbag, hleaf⟩
    rw [eval, eval_list]
    dsimp only
    rw [construct]
    simp only [hleaf, hbag, resolve_all_singleton hO]
    rw [hi]

lemma construct_elem_unguarded {O : Oracle} (hO : O.Sound) {N : BagNames} {inv bi eq : Semantics.Id}
    {P : Program} (hN : Names.Distinct N) (hB : HasBags N P) (hS : HasSort N inv bi eq P)
    {fuel : ℤ} (hfuel : 0 < fuel) (env : Env) (t' : Ty) (ke ve : Expr) (k : Value) {n : ℤ}
    (hk : eval O P false fuel env ke = .Ok k)
    (hv : eval O P false fuel env ve = .Ok (.IntV n)) (hn : 0 ≤ n) :
    eval O P false fuel env (.ADT N.elem [t'] [ke, ve]) =
      .Ok (.ADTV N.elem [erase (O.resolve (env_types env) t')] [k, .IntV n]) := by
  have hi := inv_elem_unguarded (O := O) hN hB hS hfuel [t'] [erase (O.resolve (env_types env) t')] (env_types env) k hn
  cases P with
  | Program fs cs ss interps eqs ftys =>
    rcases hB with ⟨_, _, helem⟩
    rcases hS with ⟨hinv, hbag, _⟩
    rw [eval, eval_list, hk, eval_list, hv, eval_list]
    dsimp only
    rw [construct]
    simp only [helem, hbag, resolve_all_singleton hO]
    rw [hi]

lemma construct_node_unguarded {O : Oracle} (hO : O.Sound) {N : BagNames} {inv bi eq : Semantics.Id}
    {P : Program} (hN : Names.Distinct N) (hB : HasBags N P) (hS : HasSort N inv bi eq P)
    {fuel : ℤ} (hfuel : 0 < fuel) (env : Env) (t' : Ty) (ope le re : Expr) (op : ℤ) (l r : Value)
    (ho : eval O P false fuel env ope = .Ok (.IntV op))
    (hl : eval O P false fuel env le = .Ok l)
    (hr : eval O P false fuel env re = .Ok r) :
    eval O P false fuel env (.ADT N.node [t'] [ope, le, re]) =
      .Ok (.ADTV N.node [erase (O.resolve (env_types env) t')] [.IntV op, l, r]) := by
  have hi := inv_node_unguarded (O := O) hN hB hS hfuel [t'] [erase (O.resolve (env_types env) t')] (env_types env) (.IntV op) l r
  cases P with
  | Program fs cs ss interps eqs ftys =>
    rcases hB with ⟨_, hnode, _⟩
    rcases hS with ⟨hinv, hbag, _⟩
    rw [eval, eval_list, ho, eval_list, hl, eval_list, hr, eval_list]
    dsimp only
    rw [construct]
    simp only [hnode, hbag, resolve_all_singleton hO]
    rw [hi]

lemma canon_nil {O : Oracle} {P : Program} {N : BagNames} {K : Value → Prop}
    (hE : KeyEq O P K valEq) {k : Value} (hk : K k) :
    Canon valEq K [] := by
  have hc := (enc_elem_val (N := N) hE hk (le_refl (0 : ℤ)) []).1
  simpa using hc

lemma enc_elem_ite {O : Oracle} {P : Program} {N : BagNames} {K : Value → Prop}
    (hE : KeyEq O P K valEq) {k : Value} (hk : K k) (n : ℤ) (tps tps' : List Ty) :
    Canon valEq K (if 0 < n then [BagEntry.BagEntry k n] else []) ∧
      Enc O P N K valEq (if 0 < n then [BagEntry.BagEntry k n] else [])
        (if 0 < n then .ADTV N.elem tps [k, .IntV n] else .ADTV N.leaf tps' []) := by
  by_cases hn : 0 < n
  · simp only [hn, ↓reduceIte]
    have h := enc_elem_val (N := N) hE hk (by omega : (0 : ℤ) ≤ n) tps
    simpa [hn] using h
  · simp only [hn, ↓reduceIte]
    exact ⟨canon_nil (N := N) hE hk, enc_empty tps'⟩

end Bridges

section FiniteBagHelpers

def pairs_fold (E : Value → Value → Bool) : List (Value × ℤ) → List BagEntry → List BagEntry
  | [], acc => acc
  | (k, c) :: rest, acc => pairs_fold E rest (Bags.set E acc k c)

lemma pairs_fold_canon {O : Oracle} {P : Program} {K : Value → Prop}
    (hE : KeyEq O P K valEq) :
    ∀ (ps : List (Value × ℤ)) (acc : List BagEntry),
      Canon valEq K acc → (∀ p ∈ ps, K p.1) → Canon valEq K (pairs_fold valEq ps acc)
  | [], acc, hacc, _ => hacc
  | (k, c) :: rest, acc, hacc, hps => by
    have hk : K k := hps (k, c) List.mem_cons_self
    exact pairs_fold_canon hE rest (Bags.set valEq acc k c) (canon_set hE hacc hk c)
      fun p hp => hps p (List.mem_cons_of_mem _ hp)

lemma eval_bag_entries_eq_fold {O : Oracle} (hO : O.Sound) {P : Program} {K : Value → Prop}
    (hE : KeyEq O P K valEq) {fuel : ℤ} {env : Env} :
    ∀ (es : List ExprPair) (vs : List (Value × ℤ)) (acc : List BagEntry),
      es.length = vs.length →
      Canon valEq K acc →
      (∀ p ∈ es.zip vs,
        eval O P false fuel env p.1.1 = .Ok p.2.1 ∧
        eval O P false fuel env p.1.2 = .Ok (.IntV p.2.2) ∧
        K p.2.1) →
      eval_bag_entries O P false fuel env acc es = .Ok (pairs_fold valEq vs acc)
  | [], [], acc, _, _, _ => by rw [eval_bag_entries]; rfl
  | .ExprPair k0 c0 :: rest, (kv, cv) :: vs, acc, hlen, hacc, hps => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have h0 := hps ((.ExprPair k0 c0), (kv, cv)) List.mem_cons_self
    dsimp only at h0
    have hk0 : eval O P false fuel env k0 = .Ok kv := h0.1
    have hc0 : Semantics.eval_int O P false fuel env c0 = .Ok cv := by
      rw [Semantics.eval_int, h0.2.1]
    have hset : bag_set O P fuel acc kv cv = .Ok (Bags.set valEq acc kv cv) :=
      bag_set_eq hE hacc h0.2.2 cv
    rw [eval_bag_entries, hk0, hc0]
    dsimp only
    rw [hset]
    exact eval_bag_entries_eq_fold hO hE rest vs (Bags.set valEq acc kv cv) hlen
      (canon_set hE hacc h0.2.2 cv) fun p hp => hps p (List.mem_cons_of_mem _ hp)

lemma pairs_fold_congr_mult {O : Oracle} {P : Program} {K : Value → Prop}
    (hE : KeyEq O P K valEq) :
    ∀ (ps : List (Value × ℤ)) (acc1 acc2 : List BagEntry),
      Canon valEq K acc1 → Canon valEq K acc2 →
      (∀ w, K w → mult valEq acc1 w = mult valEq acc2 w) →
      (∀ p ∈ ps, K p.1) →
      ∀ w, K w → mult valEq (pairs_fold valEq ps acc1) w = mult valEq (pairs_fold valEq ps acc2) w
  | [], acc1, acc2, _, _, hagree, _, w, hw => hagree w hw
  | (k, c) :: rest, acc1, acc2, h1, h2, hagree, hps, w, hw => by
    have hk : K k := hps (k, c) List.mem_cons_self
    refine pairs_fold_congr_mult hE rest (Bags.set valEq acc1 k c) (Bags.set valEq acc2 k c)
      (canon_set hE h1 hk c) (canon_set hE h2 hk c) ?_
      (fun p hp => hps p (List.mem_cons_of_mem _ hp)) w hw
    intro u hu
    rw [mult_set hE h1 hk hu c, mult_set hE h2 hk hu c]
    by_cases hku : valEq k u = true
    · simp [hku]
    · simp [hku, hagree u hu]

lemma pairs_fold_congr_mult_except {O : Oracle} {P : Program} {K : Value → Prop}
    (hE : KeyEq O P K valEq) {k0 : Value} (hk0 : K k0) :
    ∀ (ps : List (Value × ℤ)) (acc1 acc2 : List BagEntry),
      Canon valEq K acc1 → Canon valEq K acc2 →
      (∀ w, K w → valEq k0 w = false → mult valEq acc1 w = mult valEq acc2 w) →
      (∀ p ∈ ps, K p.1) →
      (∃ p ∈ ps, valEq k0 p.1 = true) →
      ∀ w, K w → mult valEq (pairs_fold valEq ps acc1) w = mult valEq (pairs_fold valEq ps acc2) w
  | [], _, _, _, _, _, _, ⟨_, hmem, _⟩, _, _ => by cases hmem
  | (k', c') :: rest, acc1, acc2, h1, h2, hagree, hps, hsh, w, hw => by
    have hk' : K k' := hps (k', c') List.mem_cons_self
    have hrest : ∀ p ∈ rest, K p.1 := fun p hp => hps p (List.mem_cons_of_mem _ hp)
    by_cases hek : valEq k0 k' = true
    · refine pairs_fold_congr_mult hE rest (Bags.set valEq acc1 k' c') (Bags.set valEq acc2 k' c')
        (canon_set hE h1 hk' c') (canon_set hE h2 hk' c') ?_ hrest w hw
      intro u hu
      rw [mult_set hE h1 hk' hu c', mult_set hE h2 hk' hu c']
      by_cases hku : valEq k' u = true
      · simp [hku]
      · have hk0u : valEq k0 u = false := by
          by_contra h
          have htrue : valEq k0 u = true := by cases hv : valEq k0 u <;> simp_all
          have hkk' : valEq k' k0 = true := hE.symm k0 k' hk0 hk' hek
          exact absurd (hE.trans k' k0 u hk' hk0 hu hkk' htrue) hku
        simp [hku, hagree u hu hk0u]
    · have hsh_rest : ∃ p ∈ rest, valEq k0 p.1 = true := by
        rcases hsh with ⟨p, hpm, hpeq⟩
        rcases List.mem_cons.mp hpm with rfl | hpr
        · exact absurd hpeq hek
        · exact ⟨p, hpr, hpeq⟩
      refine pairs_fold_congr_mult_except hE hk0 rest (Bags.set valEq acc1 k' c') (Bags.set valEq acc2 k' c')
        (canon_set hE h1 hk' c') (canon_set hE h2 hk' c') ?_ hrest hsh_rest w hw
      intro u hu hk0u
      rw [mult_set hE h1 hk' hu c', mult_set hE h2 hk' hu c']
      by_cases hku : valEq k' u = true
      · simp [hku]
      · simp [hku, hagree u hu hk0u]

lemma pairs_fold_shadow {O : Oracle} {P : Program} {K : Value → Prop}
    (hE : KeyEq O P K valEq) {k0 : Value} (hk0 : K k0) (c0 : ℤ)
    (ps : List (Value × ℤ)) (acc : List BagEntry)
    (hacc : Canon valEq K acc) (hps : ∀ p ∈ ps, K p.1)
    (hsh : ∃ p ∈ ps, valEq k0 p.1 = true) :
    ∀ w, K w → mult valEq (pairs_fold valEq ps (Bags.set valEq acc k0 c0)) w =
      mult valEq (pairs_fold valEq ps acc) w := by
  refine pairs_fold_congr_mult_except hE hk0 ps (Bags.set valEq acc k0 c0) acc
    (canon_set hE hacc hk0 c0) hacc ?_ hps hsh
  intro u hu hk0u
  rw [mult_set hE hacc hk0 hu c0]
  simp [hk0u]

lemma pairs_fold_fresh_zero {O : Oracle} {P : Program} {K : Value → Prop}
    (hE : KeyEq O P K valEq) {w : Value} (hw : K w) :
    ∀ (ps : List (Value × ℤ)) (acc : List BagEntry),
      Canon valEq K acc →
      mult valEq acc w = 0 →
      (∀ p ∈ ps, K p.1) →
      (∀ p ∈ ps, valEq p.1 w = false) →
      mult valEq (pairs_fold valEq ps acc) w = 0
  | [], acc, _, h0, _, _ => h0
  | (k, c) :: rest, acc, hacc, h0, hps, hfresh => by
    have hk : K k := hps (k, c) List.mem_cons_self
    have hkw : valEq k w = false := hfresh (k, c) List.mem_cons_self
    refine pairs_fold_fresh_zero hE hw rest (Bags.set valEq acc k c) (canon_set hE hacc hk c) ?_
      (fun p hp => hps p (List.mem_cons_of_mem _ hp))
      (fun p hp => hfresh p (List.mem_cons_of_mem _ hp))
    rw [mult_set hE hacc hk hw c]
    simp [hkw, h0]

lemma pairs_fold_fresh {O : Oracle} {P : Program} {K : Value → Prop}
    (hE : KeyEq O P K valEq) {k0 : Value} (hk0 : K k0) (c0 : ℤ) :
    ∀ (ps : List (Value × ℤ)) (acc : List BagEntry),
      Canon valEq K acc →
      (∀ p ∈ ps, K p.1) →
      (∀ p ∈ ps, valEq p.1 k0 = false) →
      ∀ w, K w →
        mult valEq (pairs_fold valEq ps (Bags.set valEq acc k0 c0)) w =
          if valEq k0 w = true then (if 0 < c0 then c0 else 0) else mult valEq (pairs_fold valEq ps acc) w
  | [], acc, hacc, _, _, w, hw => by
    rw [pairs_fold, pairs_fold, mult_set hE hacc hk0 hw c0]
  | (k', c') :: rest, acc, hacc, hps, hfresh, w, hw => by
    have hk' : K k' := hps (k', c') List.mem_cons_self
    have hk'k0 : valEq k' k0 = false := hfresh (k', c') List.mem_cons_self
    have hk0k' : valEq k0 k' = false := by
      by_contra h
      have ht : valEq k0 k' = true := by cases hv : valEq k0 k' <;> simp_all
      exact absurd (hE.symm k0 k' hk0 hk' ht) (by simp [hk'k0])
    have hcomm : ∀ u, K u →
        mult valEq (Bags.set valEq (Bags.set valEq acc k0 c0) k' c') u =
          mult valEq (Bags.set valEq (Bags.set valEq acc k' c') k0 c0) u := by
      intro u hu
      rw [mult_set hE (canon_set hE hacc hk0 c0) hk' hu c',
        mult_set hE hacc hk0 hu c0,
        mult_set hE (canon_set hE hacc hk' c') hk0 hu c0,
        mult_set hE hacc hk' hu c']
      by_cases hku : valEq k' u = true
      · by_cases hk0u : valEq k0 u = true
        · have := hE.trans k' u k0 hk' hu hk0 hku (hE.symm k0 u hk0 hu hk0u)
          simp [this] at hk'k0
        · simp [hku, hk0u]
      · simp [hku]
    have hrest_k : ∀ p ∈ rest, K p.1 := fun p hp => hps p (List.mem_cons_of_mem _ hp)
    have hcongr := pairs_fold_congr_mult hE rest
      (Bags.set valEq (Bags.set valEq acc k0 c0) k' c')
      (Bags.set valEq (Bags.set valEq acc k' c') k0 c0)
      (canon_set hE (canon_set hE hacc hk0 c0) hk' c')
      (canon_set hE (canon_set hE hacc hk' c') hk0 c0)
      hcomm hrest_k w hw
    rw [pairs_fold, hcongr, ← pairs_fold]
    exact pairs_fold_fresh hE hk0 c0 rest (Bags.set valEq acc k' c')
      (canon_set hE hacc hk' c') hrest_k
      (fun p hp => hfresh p (List.mem_cons_of_mem _ hp)) w hw

end FiniteBagHelpers

section EvalAny

lemma eval_list_mem_ok {O : Oracle} {P : Program} {g : Bool} {fuel : ℤ} {env : Env} :
    ∀ {es : List Expr} {vs : List Value},
      eval_list O P g fuel env es = .Ok vs →
      ∀ e ∈ es, ∃ v, eval O P g fuel env e = .Ok v
  | [], _, _, _, hmem => by cases hmem
  | e :: es, vs, hev, a, ha => by
    rw [eval_list] at hev
    cases h1 : eval O P g fuel env e with
    | Stuck => rw [h1] at hev; cases hev
    | OutOfFuel => rw [h1] at hev; cases hev
    | Ok v =>
      rw [h1] at hev; dsimp only at hev
      cases h2 : eval_list O P g fuel env es with
      | Stuck => rw [h2] at hev; cases hev
      | OutOfFuel => rw [h2] at hev; cases hev
      | Ok vs' =>
        rcases List.mem_cons.mp ha with rfl | har
        · exact ⟨v, h1⟩
        · exact eval_list_mem_ok h2 a har

lemma eval_bag_entries_mem_ok {O : Oracle} {P : Program} {g : Bool} {fuel : ℤ} {env : Env} :
    ∀ {es : List ExprPair} {acc xs : List BagEntry},
      eval_bag_entries O P g fuel env acc es = .Ok xs →
      ∀ p ∈ es, ∃ kv cv, eval O P g fuel env p.1 = .Ok kv ∧ eval O P g fuel env p.2 = .Ok (.IntV cv)
  | [], _, _, _, _, hmem => by cases hmem
  | .ExprPair k c :: rest, acc, xs, hev, p, hp => by
    rw [eval_bag_entries] at hev
    cases hk : eval O P g fuel env k with
    | Stuck => rw [hk] at hev; cases hev
    | OutOfFuel => rw [hk] at hev; cases hev
    | Ok kv =>
      rw [hk] at hev; dsimp only at hev
      cases hc : Semantics.eval_int O P g fuel env c with
      | Stuck => rw [hc] at hev; cases hev
      | OutOfFuel => rw [hc] at hev; cases hev
      | Ok cv =>
        rw [hc] at hev; dsimp only at hev
        cases hs : bag_set O P fuel acc kv cv with
        | Stuck => rw [hs] at hev; cases hev
        | OutOfFuel => rw [hs] at hev; cases hev
        | Ok acc' =>
          rw [hs] at hev
          rcases List.mem_cons.mp hp with rfl | hpr
          · rw [Semantics.eval_int] at hc
            cases hc0 : eval O P g fuel env c with
            | Stuck => rw [hc0] at hc; cases hc
            | OutOfFuel => rw [hc0] at hc; cases hc
            | Ok vc =>
              rw [hc0] at hc
              cases vc with
              | IntV i =>
                cases hc
                exact ⟨kv, cv, hk, rfl⟩
              | _ => cases hc
          · exact eval_bag_entries_mem_ok hev p hpr

lemma eval_map_entries_mem_ok {O : Oracle} {P : Program} {g : Bool} {fuel : ℤ} {env : Env} :
    ∀ {es : List ExprPair} {acc xs : List MapEntry},
      eval_map_entries O P g fuel env acc es = .Ok xs →
      ∀ p ∈ es, ∃ kv vv, eval O P g fuel env p.1 = .Ok kv ∧ eval O P g fuel env p.2 = .Ok vv
  | [], _, _, _, _, hmem => by cases hmem
  | .ExprPair k v :: rest, acc, xs, hev, p, hp => by
    rw [eval_map_entries] at hev
    cases hk : eval O P g fuel env k with
    | Stuck => rw [hk] at hev; cases hev
    | OutOfFuel => rw [hk] at hev; cases hev
    | Ok kv =>
      rw [hk] at hev; dsimp only at hev
      cases hv : eval O P g fuel env v with
      | Stuck => rw [hv] at hev; cases hev
      | OutOfFuel => rw [hv] at hev; cases hev
      | Ok vv =>
        rw [hv] at hev; dsimp only at hev
        cases hs : map_put O P fuel acc kv vv with
        | Stuck => rw [hs] at hev; cases hev
        | OutOfFuel => rw [hs] at hev; cases hev
        | Ok acc' =>
          rw [hs] at hev
          rcases List.mem_cons.mp hp with rfl | hpr
          · exact ⟨kv, vv, hk, hv⟩
          · exact eval_map_entries_mem_ok hev p hpr

end EvalAny

section GenRel

private lemma sizeOf_lt_of_mem_list {α : Type} [SizeOf α] {x : α} :
    ∀ {xs : List α}, x ∈ xs → sizeOf x < sizeOf xs
  | _ :: xs, .head _ => by simp +arith
  | y :: xs, .tail _ h => by
    have hlt := sizeOf_lt_of_mem_list h
    exact Nat.lt_trans hlt (by simp +arith)

private lemma sizeOf_lt_of_lookup_var {x : Semantics.Id} {v : Value} :
    ∀ {vars : List Binding}, lookup_var vars x = .Ok v → sizeOf v < sizeOf vars
  | [], h => by simp [lookup_var] at h
  | .Binding y u :: rest, h => by
    rw [lookup_var] at h
    split at h
    · cases h; simp +arith
    · have hlt := sizeOf_lt_of_lookup_var h
      exact Nat.lt_trans hlt (by simp +arith)

private lemma sizeOf_env_vars_lt_closure {ps : List Param} {b : Expr} {cenv : Env} :
    sizeOf (env_vars cenv) < sizeOf (Value.ClosureV ps b cenv) := by
  cases cenv; simp [env_vars]; omega

private lemma sizeOf_env_vars_lt_prop {t : Expr} {penv : Env} :
    sizeOf (env_vars penv) < sizeOf (Value.PropV t penv) := by
  cases penv; simp [env_vars]; omega

private lemma sizeOf_lt_of_lookup_closure {x : Semantics.Id} {v : Value}
    {ps : List Param} {b : Expr} {cenv : Env}
    (h : lookup_var (env_vars cenv) x = .Ok v) :
    sizeOf v < sizeOf (Value.ClosureV ps b cenv) :=
  Nat.lt_trans (sizeOf_lt_of_lookup_var h) sizeOf_env_vars_lt_closure

private lemma sizeOf_lt_of_lookup_prop {x : Semantics.Id} {v : Value}
    {t : Expr} {penv : Env}
    (h : lookup_var (env_vars penv) x = .Ok v) :
    sizeOf v < sizeOf (Value.PropV t penv) :=
  Nat.lt_trans (sizeOf_lt_of_lookup_var h) sizeOf_env_vars_lt_prop

private lemma sizeOf_mapEntryK_lt (e : MapEntry) : sizeOf (mapEntryK e) < sizeOf e := by
  cases e; simp [mapEntryK]; omega

private lemma sizeOf_mapEntryV_lt (e : MapEntry) : sizeOf (mapEntryV e) < sizeOf e := by
  cases e; simp [mapEntryV]

def ctxWith {N : BagNames} {inv bi eq b1 b2 : Semantics.Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re) (ck cfo : List Semantics.Id) : MatchCtx :=
  { hG.ctx with reqK := ck, reqFo := cfo }

@[simp] lemma ctxWith_nil {N : BagNames} {inv bi eq b1 b2 : Semantics.Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re) :
    ctxWith hG [] [] = hG.ctx := by
  have hk : hG.ctx.reqK = [] := by rw [hG.hctx]
  have hfo : hG.ctx.reqFo = [] := by rw [hG.hctx]
  rw [ctxWith]
  cases h_eq : hG.ctx
  rw [h_eq] at hk hfo
  dsimp only at hk hfo
  subst hk; subst hfo; rfl

def GenValRel (O : Oracle) {N : BagNames} {inv bi eq b1 b2 : Semantics.Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re) (T : Ty) (v0 v1 : Value) : Prop :=
  match T, v0, v1 with
  | .IntegerType, .IntV i0, .IntV i1 => i0 = i1
  | .BooleanType, .BoolV b0, .BoolV b1 => b0 = b1
  | .UnitType, .UnitV, .UnitV => True
  | .CharType, .CharV c0, .CharV c1 => (0 ≤ c0 ∧ c0 < 65536) ∧ c0 = c1
  | .RealType, .RealV n0 d0, .RealV n1 d1 =>
    (0 < d0 ∧ gcd (Semantics.abs n0) d0 = 1) ∧ n0 = n1 ∧ d0 = d1
  | .StringType, .StringV cs0, .StringV cs1 => valid_chars cs0 = true ∧ cs0 = cs1
  | .BVType s0 w0, .BVV sv0 wv0 x0, .BVV sv1 wv1 x1 =>
    s0 = sv0 ∧ w0 = wv0 ∧ s0 = sv1 ∧ w0 = wv1 ∧ (0 < w0 ∧ 0 ≤ x0 ∧ x0 < pow2 w0) ∧ x0 = x1
  | .FPType e0 s0, .FPV ev0 sv0 x0, .FPV ev1 sv1 x1 =>
    e0 = ev0 ∧ s0 = sv0 ∧ e0 = ev1 ∧ s0 = sv1 ∧
      (0 ≤ e0 + s0 ∧ 0 ≤ x0 ∧ x0 < pow2 (e0 + s0) ∧ x0 = fp_canonical e0 s0 x0) ∧ x0 = x1
  | .RoundingModeType, .RoundingModeV m0, .RoundingModeV m1 => m0 = m1
  | .TypeParameter _, .IntV i0, .IntV i1 => i0 = i1
  | .BagType u0, v0, v1 => ValRel O hG u0.BagType v0 v1
  | .TupleType ts0, .TupleV vs0, .TupleV vs1 =>
    ts0.length = vs0.length ∧ vs0.length = vs1.length ∧
      ∀ (i : Nat) (h0 : i < vs0.length) (h1 : i < vs1.length) (ht : i < ts0.length),
        GenValRel O hG ts0[i] vs0[i] vs1[i]
  | .SetType u0, .SetV b0 xs0, .SetV b1 xs1 =>
    erase b0 = u0 ∧ erase b1 = encTy N u0 ∧ xs0.length = xs1.length ∧
      ∀ (i : Nat) (h0 : i < xs0.length) (h1 : i < xs1.length), GenValRel O hG u0 xs0[i] xs1[i]
  | .MapType k0 v0_ty, .MapV kt0 vt0 es0 d0, .MapV kt1 vt1 es1 d1 =>
    erase kt0 = k0 ∧ erase vt0 = v0_ty ∧ erase kt1 = encTy N k0 ∧ erase vt1 = encTy N v0_ty ∧
      GenValRel O hG v0_ty d0 d1 ∧ es0.length = es1.length ∧
      ∀ (i : Nat) (h0 : i < es0.length) (h1 : i < es1.length),
        GenValRel O hG k0 (mapEntryK es0[i]) (mapEntryK es1[i]) ∧
        GenValRel O hG v0_ty (mapEntryV es0[i]) (mapEntryV es1[i])
  | .ADTType s args0, .ADTV c0 vtps0 vs0, .ADTV c1 vtps1 vs1 =>
    c0 = c1 ∧ vtps0 = args0 ∧ vtps1 = encTys N args0 ∧
      ∃ stps si0 se0 fs0,
        lookup_sort R0.sorts s = .Ok (.Sort s stps si0 se0) ∧
        lookup_ctor R0.ctors c0 = .Ok (.Constructor c0 s fs0) ∧
        stps.length = args0.length ∧ vs0.length = fs0.length ∧ vs1.length = fs0.length ∧
        ∀ (i : Nat) (h0 : i < vs0.length) (h1 : i < vs1.length) (hf : i < fs0.length),
          let F := match fs0[i] with | .Param _ F => F
          GenValRel O hG (erase (O.resolve (bind_types stps args0 []) F)) vs0[i] vs1[i]
  | .FunctionType ts0 u0, .ClosureV ps0 b0 cenv0, .ClosureV ps1 b1 cenv1 =>
    ps0.length = ps1.length ∧ (param_ids ps0).Nodup ∧
      erase_params (O.resolve_params (env_types cenv0) ps0) = ts0 ∧
      erase_params (O.resolve_params (env_types cenv1) ps1) = encTys N ts0 ∧
      ∃ tparamsOpt rk rfo ck cfo n env env',
        (∀ a ∈ ck, a ∈ rk) ∧ (∀ a ∈ cfo, a ∈ rfo) ∧
        EraseTenvRel O N (env_types cenv0) (env_types cenv1) ∧
        TenvBound O hG tparamsOpt rk rfo (env_types cenv0) ∧
        TenvMatchRel O hG tparamsOpt rk rfo (env_types cenv0) (env_types cenv1) ∧
        TenvBoundAll tparamsOpt (env_types cenv0) ∧
        TenvTySafe O hG (env_types cenv0) ∧
        (∀ p ∈ env, TySafe hG (erase (O.resolve (env_types cenv0) p.2))) ∧
        checkMatchParams (ctxWith hG ck cfo) tparamsOpt n env ps0 ps1 = some env' ∧
        (match checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env' b0 b1 false with
         | .ok U => erase (O.resolve (env_types cenv0) U) = u0
         | .any => True
         | .err => False) ∧
        (hG.noExt0 = true ∨
          checkParamsBackwardSafe hG.backwardSafeFuns n env ps0 = true ∧
          exprBackwardSafe hG.backwardSafeFuns env' b0 = true) ∧
        (∀ x T0, List.lookup x env = some T0 →
          (occurs_free x (.Lambda ps0 b0) = true → ∃ v0', lookup_var (env_vars cenv0) x = .Ok v0' ∧
            (occurs_free x (.Lambda ps1 b1) = true → ∃ v1', lookup_var (env_vars cenv1) x = .Ok v1' ∧
              (lookup_var (env_vars cenv0) x = .Ok v0' →
                GenValRel O hG (erase (O.resolve (env_types cenv0) T0)) v0' v1'))) ∧
          (occurs_free x (.Lambda ps1 b1) = true → ∃ v1', lookup_var (env_vars cenv1) x = .Ok v1' ∧
            (occurs_free x (.Lambda ps0 b0) = true → ∃ v0', lookup_var (env_vars cenv0) x = .Ok v0' ∧
              (lookup_var (env_vars cenv0) x = .Ok v0' →
                GenValRel O hG (erase (O.resolve (env_types cenv0) T0)) v0' v1'))))
  | .PropType, .BoolV b0, .BoolV b1 => b0 = b1
  | .PropType, .PropV t0 penv0, .PropV t1 penv1 =>
    ∃ tparamsOpt rk rfo ck cfo n env,
      (∀ a ∈ ck, a ∈ rk) ∧ (∀ a ∈ cfo, a ∈ rfo) ∧
      EraseTenvRel O N (env_types penv0) (env_types penv1) ∧
      TenvBound O hG tparamsOpt rk rfo (env_types penv0) ∧
      TenvMatchRel O hG tparamsOpt rk rfo (env_types penv0) (env_types penv1) ∧
      TenvBoundAll tparamsOpt (env_types penv0) ∧
      TenvTySafe O hG (env_types penv0) ∧
      (∀ p ∈ env, TySafe hG (erase (O.resolve (env_types penv0) p.2))) ∧
      propResOk (checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env t0 t1 true) = true ∧
      (∀ x T0, List.lookup x env = some T0 →
        (occurs_free x t0 = true → ∃ v0', lookup_var (env_vars penv0) x = .Ok v0' ∧
          (occurs_free x t1 = true → ∃ v1', lookup_var (env_vars penv1) x = .Ok v1' ∧
            (lookup_var (env_vars penv0) x = .Ok v0' →
              GenValRel O hG (erase (O.resolve (env_types penv0) T0)) v0' v1'))) ∧
        (occurs_free x t1 = true → ∃ v1', lookup_var (env_vars penv1) x = .Ok v1' ∧
          (occurs_free x t0 = true → ∃ v0', lookup_var (env_vars penv0) x = .Ok v0' ∧
            (lookup_var (env_vars penv0) x = .Ok v0' →
              GenValRel O hG (erase (O.resolve (env_types penv0) T0)) v0' v1'))))
  | _, _, _ => False
termination_by sizeOf v0
decreasing_by
  all_goals
    first
    | (refine Nat.lt_trans (sizeOf_lt_of_mem_list (List.getElem_mem ?_)) (by simp +arith); assumption)
    | (refine Nat.lt_trans (sizeOf_mapEntryK_lt _) (Nat.lt_trans (sizeOf_lt_of_mem_list (List.getElem_mem ?_)) (by simp +arith)); assumption)
    | (refine Nat.lt_trans (sizeOf_mapEntryV_lt _) (Nat.lt_trans (sizeOf_lt_of_mem_list (List.getElem_mem ?_)) (by simp +arith)); assumption)
    | (apply sizeOf_lt_of_lookup_closure; assumption)
    | (apply sizeOf_lt_of_lookup_prop; assumption)
    | (simp +arith)

lemma genValRel_bool_of {hG : CheckedGen N inv bi eq b1 b2 R0 Re} {v0 v1 : Value}
    (h : GenValRel O hG .BooleanType v0 v1) : ∃ b, v0 = .BoolV b ∧ v1 = .BoolV b := by
  unfold GenValRel at h
  cases v0 <;> cases v1 <;> simp at h
  subst h; exact ⟨_, rfl, rfl⟩

lemma genValRel_int_of {hG : CheckedGen N inv bi eq b1 b2 R0 Re} {v0 v1 : Value}
    (h : GenValRel O hG .IntegerType v0 v1) : ∃ i, v0 = .IntV i ∧ v1 = .IntV i := by
  unfold GenValRel at h
  cases v0 <;> cases v1 <;> simp at h
  subst h; exact ⟨_, rfl, rfl⟩

lemma genValRel_string_of {hG : CheckedGen N inv bi eq b1 b2 R0 Re} {v0 v1 : Value}
    (h : GenValRel O hG .StringType v0 v1) : ∃ cs, v0 = .StringV cs ∧ v1 = .StringV cs ∧ valid_chars cs = true := by
  unfold GenValRel at h
  cases v0 <;> cases v1 <;> simp at h
  rcases h with ⟨hv, rfl⟩; exact ⟨_, rfl, rfl, hv⟩

lemma genValRel_rm_of {hG : CheckedGen N inv bi eq b1 b2 R0 Re} {v0 v1 : Value}
    (h : GenValRel O hG .RoundingModeType v0 v1) : ∃ m, v0 = .RoundingModeV m ∧ v1 = .RoundingModeV m := by
  unfold GenValRel at h
  cases v0 <;> cases v1 <;> simp at h
  subst h; exact ⟨_, rfl, rfl⟩

lemma genValRel_char_of {hG : CheckedGen N inv bi eq b1 b2 R0 Re} {v0 v1 : Value}
    (h : GenValRel O hG .CharType v0 v1) : ∃ c, (0 ≤ c ∧ c < 65536) ∧ v0 = .CharV c ∧ v1 = .CharV c := by
  unfold GenValRel at h
  cases v0 <;> cases v1 <;> simp at h
  rcases h with ⟨hc, rfl⟩; exact ⟨_, hc, rfl, rfl⟩

lemma genValRel_real_of {hG : CheckedGen N inv bi eq b1 b2 R0 Re} {v0 v1 : Value}
    (h : GenValRel O hG .RealType v0 v1) :
    ∃ n d, (0 < d ∧ gcd (Semantics.abs n) d = 1) ∧ v0 = .RealV n d ∧ v1 = .RealV n d := by
  unfold GenValRel at h
  cases v0 <;> cases v1 <;> simp at h
  rcases h with ⟨hr, rfl, rfl⟩; exact ⟨_, _, hr, rfl, rfl⟩

lemma genValRel_bv_of {hG : CheckedGen N inv bi eq b1 b2 R0 Re} {s0 : Bool} {w0 : Int} {v0 v1 : Value}
    (h : GenValRel O hG (.BVType s0 w0) v0 v1) :
    ∃ x, (0 < w0 ∧ 0 ≤ x ∧ x < pow2 w0) ∧ v0 = .BVV s0 w0 x ∧ v1 = .BVV s0 w0 x := by
  unfold GenValRel at h
  cases v0 <;> cases v1 <;> simp at h
  rcases h with ⟨rfl, rfl, rfl, rfl, hok, rfl⟩; exact ⟨_, hok, rfl, rfl⟩

lemma genValRel_fp_of {hG : CheckedGen N inv bi eq b1 b2 R0 Re} {e0 s0 : Int} {v0 v1 : Value}
    (h : GenValRel O hG (.FPType e0 s0) v0 v1) :
    ∃ x, (0 ≤ e0 + s0 ∧ 0 ≤ x ∧ x < pow2 (e0 + s0) ∧ x = fp_canonical e0 s0 x) ∧
      v0 = .FPV e0 s0 x ∧ v1 = .FPV e0 s0 x := by
  unfold GenValRel at h
  cases v0 <;> cases v1 <;> simp at h
  rcases h with ⟨rfl, rfl, rfl, rfl, hok, rfl⟩; exact ⟨_, hok, rfl, rfl⟩

lemma genValRel_tparam_of {hG : CheckedGen N inv bi eq b1 b2 R0 Re} {a : Semantics.Id} {v0 v1 : Value}
    (h : GenValRel O hG (.TypeParameter a) v0 v1) : ∃ i, v0 = .IntV i ∧ v1 = .IntV i := by
  unfold GenValRel at h
  cases v0 <;> cases v1 <;> simp at h
  subst h; exact ⟨_, rfl, rfl⟩

lemma genValRel_bag_iff {hG : CheckedGen N inv bi eq b1 b2 R0 Re} {u0 : Ty} {v0 v1 : Value} :
    GenValRel O hG u0.BagType v0 v1 ↔ ValRel O hG u0.BagType v0 v1 := by
  conv => lhs; unfold GenValRel

lemma genValRel_tuple_of {hG : CheckedGen N inv bi eq b1 b2 R0 Re} {ts0 : List Ty} {v0 v1 : Value}
    (h : GenValRel O hG (.TupleType ts0) v0 v1) :
    ∃ vs0 vs1, v0 = .TupleV vs0 ∧ v1 = .TupleV vs1 ∧ ts0.length = vs0.length ∧ vs0.length = vs1.length ∧
      ∀ (i : Nat) (h0 : i < vs0.length) (h1 : i < vs1.length) (ht : i < ts0.length),
        GenValRel O hG ts0[i] vs0[i] vs1[i] := by
  unfold GenValRel at h
  cases v0 <;> cases v1 <;> simp at h
  exact ⟨_, _, rfl, rfl, h⟩

lemma genValRel_tuple_intro {hG : CheckedGen N inv bi eq b1 b2 R0 Re} {ts0 : List Ty} {vs0 vs1 : List Value}
    (hlen0 : ts0.length = vs0.length) (hlen1 : vs0.length = vs1.length)
    (helem : ∀ (i : Nat) (h0 : i < vs0.length) (h1 : i < vs1.length) (ht : i < ts0.length),
      GenValRel O hG ts0[i] vs0[i] vs1[i]) :
    GenValRel O hG (.TupleType ts0) (.TupleV vs0) (.TupleV vs1) := by
  unfold GenValRel
  exact ⟨hlen0, hlen1, helem⟩

lemma genValRel_set_of {hG : CheckedGen N inv bi eq b1 b2 R0 Re} {u0 : Ty} {v0 v1 : Value}
    (h : GenValRel O hG u0.SetType v0 v1) :
    ∃ b0 b1 xs0 xs1, v0 = .SetV b0 xs0 ∧ v1 = .SetV b1 xs1 ∧
      erase b0 = u0 ∧ erase b1 = encTy N u0 ∧ xs0.length = xs1.length ∧
      ∀ (i : Nat) (h0 : i < xs0.length) (h1 : i < xs1.length), GenValRel O hG u0 xs0[i] xs1[i] := by
  unfold GenValRel at h
  cases v0 <;> cases v1 <;> simp at h
  exact ⟨_, _, _, _, rfl, rfl, h⟩

lemma genValRel_set_intro {hG : CheckedGen N inv bi eq b1 b2 R0 Re} {u0 b0 b1 : Ty} {xs0 xs1 : List Value}
    (hb0 : erase b0 = u0) (hb1 : erase b1 = encTy N u0) (hlen : xs0.length = xs1.length)
    (helem : ∀ (i : Nat) (h0 : i < xs0.length) (h1 : i < xs1.length), GenValRel O hG u0 xs0[i] xs1[i]) :
    GenValRel O hG u0.SetType (.SetV b0 xs0) (.SetV b1 xs1) := by
  unfold GenValRel
  exact ⟨hb0, hb1, hlen, helem⟩

lemma genValRel_map_of {hG : CheckedGen N inv bi eq b1 b2 R0 Re} {k0 v0_ty : Ty} {v0 v1 : Value}
    (h : GenValRel O hG (k0.MapType v0_ty) v0 v1) :
    ∃ kt0 vt0 es0 d0 kt1 vt1 es1 d1, v0 = .MapV kt0 vt0 es0 d0 ∧ v1 = .MapV kt1 vt1 es1 d1 ∧
      erase kt0 = k0 ∧ erase vt0 = v0_ty ∧ erase kt1 = encTy N k0 ∧ erase vt1 = encTy N v0_ty ∧
      GenValRel O hG v0_ty d0 d1 ∧ es0.length = es1.length ∧
      ∀ (i : Nat) (h0 : i < es0.length) (h1 : i < es1.length),
        GenValRel O hG k0 (mapEntryK es0[i]) (mapEntryK es1[i]) ∧
        GenValRel O hG v0_ty (mapEntryV es0[i]) (mapEntryV es1[i]) := by
  unfold GenValRel at h
  cases v0 <;> cases v1 <;> simp at h
  exact ⟨_, _, _, _, _, _, _, _, rfl, rfl, h⟩

lemma genValRel_map_intro {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {k0 v0_ty kt0 vt0 kt1 vt1 : Ty} {es0 es1 : List MapEntry} {d0 d1 : Value}
    (hkt0 : erase kt0 = k0) (hvt0 : erase vt0 = v0_ty)
    (hkt1 : erase kt1 = encTy N k0) (hvt1 : erase vt1 = encTy N v0_ty)
    (hd : GenValRel O hG v0_ty d0 d1) (hlen : es0.length = es1.length)
    (hes : ∀ (i : Nat) (h0 : i < es0.length) (h1 : i < es1.length),
      GenValRel O hG k0 (mapEntryK es0[i]) (mapEntryK es1[i]) ∧
      GenValRel O hG v0_ty (mapEntryV es0[i]) (mapEntryV es1[i])) :
    GenValRel O hG (k0.MapType v0_ty) (.MapV kt0 vt0 es0 d0) (.MapV kt1 vt1 es1 d1) := by
  unfold GenValRel
  exact ⟨hkt0, hvt0, hkt1, hvt1, hd, hlen, hes⟩

lemma genValRel_adt_of {hG : CheckedGen N inv bi eq b1 b2 R0 Re} {s : Semantics.Id} {args0 : List Ty}
    {v0 v1 : Value} (h : GenValRel O hG (.ADTType s args0) v0 v1) :
    ∃ c vtps0 vs0 vtps1 vs1 stps si0 se0 fs0,
      v0 = .ADTV c vtps0 vs0 ∧ v1 = .ADTV c vtps1 vs1 ∧ vtps0 = args0 ∧ vtps1 = encTys N args0 ∧
      lookup_sort R0.sorts s = .Ok (.Sort s stps si0 se0) ∧
      lookup_ctor R0.ctors c = .Ok (.Constructor c s fs0) ∧
      stps.length = args0.length ∧ vs0.length = fs0.length ∧ vs1.length = fs0.length ∧
      ∀ (i : Nat) (h0 : i < vs0.length) (h1 : i < vs1.length) (hf : i < fs0.length),
        let F := match fs0[i] with | .Param _ F => F
        GenValRel O hG (erase (O.resolve (bind_types stps args0 []) F)) vs0[i] vs1[i] := by
  unfold GenValRel at h
  cases v0 <;> cases v1 <;> first
    | exact False.elim h
    | (dsimp only at h
       rcases h with ⟨hc_eq, hv0_eq, hv1_eq, stps, si0, se0, fs0, hs, hc, hl0, hl1, hl2, hfs⟩
       subst hc_eq
       exact ⟨_, _, _, _, _, stps, si0, se0, fs0, rfl, rfl, hv0_eq, hv1_eq, hs, hc, hl0, hl1, hl2, hfs⟩)

lemma genValRel_adt_intro {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {c s : Semantics.Id} {args0 : List Ty} {vs0 vs1 : List Value}
    {stps : List Semantics.Id} {si0 se0 : Option Semantics.Id} {fs0 : List Param}
    (hs : lookup_sort R0.sorts s = .Ok (.Sort s stps si0 se0))
    (hc : lookup_ctor R0.ctors c = .Ok (.Constructor c s fs0))
    (hlen_s : stps.length = args0.length) (hlen0 : vs0.length = fs0.length) (hlen1 : vs1.length = fs0.length)
    (hfs : ∀ (i : Nat) (h0 : i < vs0.length) (h1 : i < vs1.length) (hf : i < fs0.length),
      let F := match fs0[i] with | .Param _ F => F
      GenValRel O hG (erase (O.resolve (bind_types stps args0 []) F)) vs0[i] vs1[i]) :
    GenValRel O hG (.ADTType s args0) (.ADTV c args0 vs0) (.ADTV c (encTys N args0) vs1) := by
  unfold GenValRel
  exact ⟨rfl, rfl, rfl, stps, si0, se0, fs0, hs, hc, hlen_s, hlen0, hlen1, hfs⟩

def GenEnvRelFor (O : Oracle) {N : BagNames} {inv bi eq b1 b2 : Semantics.Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re) (tparamsOpt : Option (List Semantics.Id))
    (rk rfo : List Semantics.Id) (env : List (Semantics.Id × Ty))
    (e0 e1 : Expr) (env0 env1 : Env) : Prop :=
  EraseTenvRel O N (env_types env0) (env_types env1) ∧
  TenvBound O hG tparamsOpt rk rfo (env_types env0) ∧
  TenvMatchRel O hG tparamsOpt rk rfo (env_types env0) (env_types env1) ∧
  TenvBoundAll tparamsOpt (env_types env0) ∧
  TenvTySafe O hG (env_types env0) ∧
  (∀ p ∈ env, TySafe hG (erase (O.resolve (env_types env0) p.2))) ∧
  ∀ x T0, List.lookup x env = some T0 →
    (occurs_free x e0 = true → ∃ v0, lookup_var (env_vars env0) x = .Ok v0 ∧
      (occurs_free x e1 = true → ∃ v1, lookup_var (env_vars env1) x = .Ok v1 ∧
        GenValRel O hG (erase (O.resolve (env_types env0) T0)) v0 v1)) ∧
    (occurs_free x e1 = true → ∃ v1, lookup_var (env_vars env1) x = .Ok v1 ∧
      (occurs_free x e0 = true → ∃ v0, lookup_var (env_vars env0) x = .Ok v0 ∧
        GenValRel O hG (erase (O.resolve (env_types env0) T0)) v0 v1))

lemma genEnvRelFor_weaken {O : Oracle} {N : BagNames} {inv bi eq b1 b2 : Semantics.Id} {R0 Re : InputRead}
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re} {tparamsOpt : Option (List Semantics.Id)}
    {rk1 rk2 rfo1 rfo2 : List Semantics.Id} {env : List (Semantics.Id × Ty)} {e0 e1 e0' e1' : Expr}
    {env0 env1 : Env}
    (hk : ∀ a ∈ rk2, a ∈ rk1) (hfo : ∀ a ∈ rfo2, a ∈ rfo1)
    (he0 : ∀ x, occurs_free x e0' = true → occurs_free x e0 = true)
    (he1 : ∀ x, occurs_free x e1' = true → occurs_free x e1 = true)
    (h : GenEnvRelFor O hG tparamsOpt rk1 rfo1 env e0 e1 env0 env1) :
    GenEnvRelFor O hG tparamsOpt rk2 rfo2 env e0' e1' env0 env1 := by
  rcases h with ⟨her, ⟨hb0, hb1, hb2, hb3⟩, hmr, hba, hts, hpts, hvars⟩
  refine ⟨her, ⟨hb0, fun a ha => hb1 a (hk a ha), fun a ha => hb2 a (hfo a ha), hb3⟩,
    TenvMatchRel.weaken hk hfo hmr, hba, hts, hpts, ?_⟩
  intro x T0 hlk
  rcases hvars x T0 hlk with ⟨hf, hb⟩
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · obtain ⟨v0, hv0, hrest⟩ := hf (he0 x h0)
    exact ⟨v0, hv0, fun h1 => hrest (he1 x h1)⟩
  · obtain ⟨v1, hv1, hrest⟩ := hb (he1 x h1)
    exact ⟨v1, hv1, fun h0 => hrest (he0 x h0)⟩

lemma genEnvRelFor_capture {O : Oracle} {N : BagNames} {inv bi eq b1 b2 : Semantics.Id} {R0 Re : InputRead}
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re} {tparamsOpt : Option (List Semantics.Id)}
    {rk rfo : List Semantics.Id} {env : List (Semantics.Id × Ty)} {e0 e1 : Expr} {env0 env1 : Env}
    (h : GenEnvRelFor O hG tparamsOpt rk rfo env e0 e1 env0 env1) :
    GenEnvRelFor O hG tparamsOpt rk rfo env e0 e1 (capture env0 e0) (capture env1 e1) := by
  rcases h with ⟨her, htb, hmr, hba, hts, hpts, hvars⟩
  have ht0 : env_types (capture env0 e0) = env_types env0 := by cases env0; rfl
  have ht1 : env_types (capture env1 e1) = env_types env1 := by cases env1; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [ht0, ht1]
  · rwa [ht0]
  · rwa [ht0, ht1]
  · rwa [ht0]
  · rwa [ht0]
  · simpa [ht0] using hpts
  · intro x T0 hlk
    rw [ht0]
    rcases hvars x T0 hlk with ⟨hf, hb⟩
    refine ⟨fun hx0 => ?_, fun hx1 => ?_⟩
    · obtain ⟨v0, hv0, hrest⟩ := hf hx0
      have hv0' : lookup_var (env_vars (capture env0 e0)) x = .Ok v0 := by
        cases env0; simp only [capture, env_vars] at hv0 ⊢
        rw [Inox.Canon.lookup_sort_trim hx0]; exact hv0
      refine ⟨v0, hv0', fun hx1 => ?_⟩
      obtain ⟨v1, hv1, hvr⟩ := hrest hx1
      have hv1' : lookup_var (env_vars (capture env1 e1)) x = .Ok v1 := by
        cases env1; simp only [capture, env_vars] at hv1 ⊢
        rw [Inox.Canon.lookup_sort_trim hx1]; exact hv1
      exact ⟨v1, hv1', hvr⟩
    · obtain ⟨v1, hv1, hrest⟩ := hb hx1
      have hv1' : lookup_var (env_vars (capture env1 e1)) x = .Ok v1 := by
        cases env1; simp only [capture, env_vars] at hv1 ⊢
        rw [Inox.Canon.lookup_sort_trim hx1]; exact hv1
      refine ⟨v1, hv1', fun hx0 => ?_⟩
      obtain ⟨v0, hv0, hvr⟩ := hrest hx0
      have hv0' : lookup_var (env_vars (capture env0 e0)) x = .Ok v0 := by
        cases env0; simp only [capture, env_vars] at hv0 ⊢
        rw [Inox.Canon.lookup_sort_trim hx0]; exact hv0
      exact ⟨v0, hv0', hvr⟩

lemma genEnvRelFor_bind_exact {O : Oracle} (_hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Semantics.Id} {R0 Re : InputRead}
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re} {tparamsOpt : Option (List Semantics.Id)}
    {rk rfo : List Semantics.Id} {env : List (Semantics.Id × Ty)} {x : Semantics.Id} {T0 : Ty}
    {b0 b1_e e0 e1 : Expr} {env0 env1 : Env} {v0 v1 : Value}
    (hf0 : ∀ z, z ≠ x → occurs_free z b0 = true → occurs_free z e0 = true)
    (hf1 : ∀ z, z ≠ x → occurs_free z b1_e = true → occurs_free z e1 = true)
    (h : GenEnvRelFor O hG tparamsOpt rk rfo env e0 e1 env0 env1)
    (htsT : TySafe hG (erase (O.resolve (env_types env0) T0)))
    (hvr : GenValRel O hG (erase (O.resolve (env_types env0) T0)) v0 v1) :
    GenEnvRelFor O hG tparamsOpt rk rfo ((x, T0) :: env) b0 b1_e (env_bind env0 x v0) (env_bind env1 x v1) := by
  rcases h with ⟨her, htb, hmr, hba, hts, hpts, hvars⟩
  have ht0 : env_types (env_bind env0 x v0) = env_types env0 := by cases env0; rfl
  have ht1 : env_types (env_bind env1 x v1) = env_types env1 := by cases env1; rfl
  refine ⟨by rwa [ht0, ht1], by rwa [ht0], by rwa [ht0, ht1], by rwa [ht0], by rwa [ht0], ?_, ?_⟩
  · intro p hp
    rw [ht0]
    rcases List.mem_cons.mp hp with rfl | hpr
    · exact htsT
    · exact hpts p hpr
  · intro y U hy
    rw [ht0]
    simp only [List.lookup_cons] at hy
    by_cases hyx : y = x
    · subst hyx
      simp at hy; subst hy
      have hv0' : lookup_var (env_vars (env_bind env0 y v0)) y = .Ok v0 := by
        cases env0; simp [env_bind, env_vars, lookup_var]
      have hv1' : lookup_var (env_vars (env_bind env1 y v1)) y = .Ok v1 := by
        cases env1; simp [env_bind, env_vars, lookup_var]
      exact ⟨fun _ => ⟨v0, hv0', fun _ => ⟨v1, hv1', hvr⟩⟩,
        fun _ => ⟨v1, hv1', fun _ => ⟨v0, hv0', hvr⟩⟩⟩
    · have hyx' : (y == x) = false := beq_false_of_ne hyx
      rw [hyx'] at hy; dsimp only at hy
      have hlv0 : lookup_var (env_vars (env_bind env0 x v0)) y = lookup_var (env_vars env0) y := by
        cases env0; simp [env_bind, env_vars, lookup_var, hyx]
      have hlv1 : lookup_var (env_vars (env_bind env1 x v1)) y = lookup_var (env_vars env1) y := by
        cases env1; simp [env_bind, env_vars, lookup_var, hyx]
      rcases hvars y U hy with ⟨hf, hb⟩
      refine ⟨fun h0 => ?_, fun h1 => ?_⟩
      · obtain ⟨w0, hw0, hrest⟩ := hf (hf0 y hyx h0)
        refine ⟨w0, by rw [hlv0]; exact hw0, fun h1 => ?_⟩
        obtain ⟨w1, hw1, hrv⟩ := hrest (hf1 y hyx h1)
        exact ⟨w1, by rw [hlv1]; exact hw1, hrv⟩
      · obtain ⟨w1, hw1, hrest⟩ := hb (hf1 y hyx h1)
        refine ⟨w1, by rw [hlv1]; exact hw1, fun h0 => ?_⟩
        obtain ⟨w0, hw0, hrv⟩ := hrest (hf0 y hyx h0)
        exact ⟨w0, by rw [hlv0]; exact hw0, hrv⟩

lemma genEnvRelFor_bind_params {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Semantics.Id} {R0 Re : InputRead}
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re} {tparamsOpt : Option (List Semantics.Id)}
    {rk rfo ck cfo : List Semantics.Id} {n : Nat}
    {env env' : List (Semantics.Id × Ty)} {ps0 ps1 : List Param} {b0 b1_e e0 e1 : Expr}
    {env0 env1 : Env} {vs0 vs1 : List Value} {bs0 bs1 : List Binding}
    (hck : ∀ a ∈ ck, a ∈ rk) (hcfo : ∀ a ∈ cfo, a ∈ rfo)
    (hf0 : ∀ z ∉ param_ids ps0, occurs_free z b0 = true → occurs_free z e0 = true)
    (hf1 : ∀ z ∉ param_ids ps1, occurs_free z b1_e = true → occurs_free z e1 = true)
    (h : GenEnvRelFor O hG tparamsOpt rk rfo env e0 e1 env0 env1)
    (hmp : checkMatchParams (ctxWith hG ck cfo) tparamsOpt n env ps0 ps1 = some env')
    (hnd : (param_ids ps0).Nodup)
    (hbs0 : bind_all (param_ids ps0) vs0 = .Ok bs0)
    (hbs1 : bind_all (param_ids ps1) vs1 = .Ok bs1)
    (hvs : ∀ (i : Nat) (h0 : i < ps0.length) (h1 : i < vs0.length) (h2 : i < vs1.length),
      GenValRel O hG (erase (O.resolve (env_types env0) (match ps0[i] with | .Param _ T => T))) vs0[i] vs1[i]) :
    GenEnvRelFor O hG tparamsOpt rk rfo env' b0 b1_e
      (Env.Env (env_types env0) (append_env bs0 (env_vars env0)))
      (Env.Env (env_types env1) (append_env bs1 (env_vars env1))) := by
  rcases h with ⟨her, htb, hmr, hba, hts, hpts, hvars⟩
  obtain ⟨hlen_ps, hids⟩ := checkMatchParams_ids_and_len hmp
  obtain ⟨pfx, rfl, hpfx⟩ := checkMatchParams_append hmp
  obtain ⟨hln0, _, hmiss0, hhit0⟩ := bind_all_length_and_lookup ps0 vs0 bs0 hbs0
  obtain ⟨hln1, _, hmiss1, hhit1⟩ := bind_all_length_and_lookup ps1 vs1 bs1 hbs1
  have hnd1 : (param_ids ps1).Nodup := hids ▸ hnd
  have hmp_safe := tySafe_of_checkMatchParams hO htb hba hts hck hcfo n env _ ps0 ps1 hmp
  have hpts' : ∀ p ∈ pfx ++ env,
      TySafe hG (erase (O.resolve (env_types env0) p.2)) := by
    intro p hp
    subst hpfx
    rcases List.mem_append.mp hp with hp_pfx | hp_old
    · rw [List.mem_map] at hp_pfx
      rcases hp_pfx with ⟨⟨id, F⟩, hmem, rfl⟩
      rw [List.mem_reverse] at hmem
      simpa [erase_resolve_erase hO] using hmp_safe (.Param id F) hmem
    · exact hpts p hp_old
  refine ⟨her, htb, hmr, hba, hts, hpts', ?_⟩
  intro x T0 hlk
  subst hpfx
  rcases lookup_rev_params_nodup ps0 env hnd with ⟨hnot, hmem_lookup⟩
  by_cases hx : x ∈ param_ids ps0
  · obtain ⟨i, hi, hxi⟩ := param_mem_getElem ps0 x hx
    have hT0_eq : T0 = erase (match ps0[i] with | .Param _ T => T) := by
      have hk := hmem_lookup i hi
      erw [hxi] at hk
      erw [hk] at hlk; exact (Option.some.inj hlk).symm
    have hi1 : i < ps1.length := hlen_ps ▸ hi
    have hiv0 : i < vs0.length := hln0 ▸ hi
    have hiv1 : i < vs1.length := hln1 ▸ hi1
    have hpeq := param_ids_eq_getElem ps0 ps1 hids hlen_ps i hi hi1
    have hbs0_x : lookup_var bs0 x = .Ok vs0[i] := by
      have := hhit0 hnd i hi hiv0; rwa [hxi] at this
    have hbs1_x : lookup_var bs1 x = .Ok vs1[i] := by
      have := hhit1 hnd1 i hi1 hiv1
      erw [← hpeq, hxi] at this; exact this
    have hlv0 : lookup_var (env_vars (Env.Env (env_types env0) (append_env bs0 (env_vars env0)))) x = .Ok vs0[i] := by
      dsimp [env_vars]; rw [lookup_var_append_env, hbs0_x]
    have hlv1 : lookup_var (env_vars (Env.Env (env_types env1) (append_env bs1 (env_vars env1)))) x = .Ok vs1[i] := by
      dsimp [env_vars]; rw [lookup_var_append_env, hbs1_x]
    have hvr := hvs i hi hiv0 hiv1
    rw [hT0_eq, erase_resolve_erase hO]
    exact ⟨fun _ => ⟨vs0[i], hlv0, fun _ => ⟨vs1[i], hlv1, hvr⟩⟩,
      fun _ => ⟨vs1[i], hlv1, fun _ => ⟨vs0[i], hlv0, hvr⟩⟩⟩
  · have hx1 : x ∉ param_ids ps1 := hids ▸ hx
    have hlk' : List.lookup x env = some T0 := by erw [hnot x hx] at hlk; exact hlk
    have hlv0 : lookup_var (env_vars (Env.Env (env_types env0) (append_env bs0 (env_vars env0)))) x = lookup_var (env_vars env0) x := by
      dsimp [env_vars]; rw [lookup_var_append_env, hmiss0 x hx]
    have hlv1 : lookup_var (env_vars (Env.Env (env_types env1) (append_env bs1 (env_vars env1)))) x = lookup_var (env_vars env1) x := by
      dsimp [env_vars]; rw [lookup_var_append_env, hmiss1 x hx1]
    rcases hvars x T0 hlk' with ⟨hf, hb⟩
    refine ⟨fun h0 => ?_, fun h1 => ?_⟩
    · obtain ⟨v0, hv0, hrest⟩ := hf (hf0 x hx h0)
      refine ⟨v0, by rw [hlv0]; exact hv0, fun h1 => ?_⟩
      obtain ⟨v1, hv1, hvr⟩ := hrest (hf1 x hx1 h1)
      exact ⟨v1, by rw [hlv1]; exact hv1, hvr⟩
    · obtain ⟨v1, hv1, hrest⟩ := hb (hf1 x hx1 h1)
      refine ⟨v1, by rw [hlv1]; exact hv1, fun h0 => ?_⟩
      obtain ⟨v0, hv0, hvr⟩ := hrest (hf0 x hx h0)
      exact ⟨v0, by rw [hlv0]; exact hv0, hvr⟩

lemma genEnvRelFor_of_closureV {O : Oracle} {N : BagNames} {inv bi eq b1 b2 : Semantics.Id}
    {R0 Re : InputRead} {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {ts0 : List Ty} {u0 : Ty} {ps0 ps1 : List Param} {b0 b1_e : Expr} {cenv0 cenv1 : Env}
    (h : GenValRel O hG (.FunctionType ts0 u0) (.ClosureV ps0 b0 cenv0) (.ClosureV ps1 b1_e cenv1)) :
    ps0.length = ps1.length ∧ (param_ids ps0).Nodup ∧
      erase_params (O.resolve_params (env_types cenv0) ps0) = ts0 ∧
      erase_params (O.resolve_params (env_types cenv1) ps1) = encTys N ts0 ∧
      ∃ tparamsOpt rk rfo ck cfo n env env',
        (∀ a ∈ ck, a ∈ rk) ∧ (∀ a ∈ cfo, a ∈ rfo) ∧
        GenEnvRelFor O hG tparamsOpt rk rfo env (.Lambda ps0 b0) (.Lambda ps1 b1_e) cenv0 cenv1 ∧
        checkMatchParams (ctxWith hG ck cfo) tparamsOpt n env ps0 ps1 = some env' ∧
        (match checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env' b0 b1_e false with
         | .ok U => erase (O.resolve (env_types cenv0) U) = u0
         | .any => True
         | .err => False) ∧
        (hG.noExt0 = true ∨
          checkParamsBackwardSafe hG.backwardSafeFuns n env ps0 = true ∧
          exprBackwardSafe hG.backwardSafeFuns env' b0 = true) := by
  unfold GenValRel at h
  rcases h with ⟨hl, hnd, hps0, hps1, tparamsOpt, rk, rfo, ck, cfo, n, env, env',
    hck, hcfo, her, htb, hmr, hba, hts, hpts, hmp, hbody, hbwd, hvars⟩
  refine ⟨hl, hnd, hps0, hps1, tparamsOpt, rk, rfo, ck, cfo, n, env, env',
    hck, hcfo, ⟨her, htb, hmr, hba, hts, hpts, fun x T0 hlk => ?_⟩, hmp, hbody, hbwd⟩
  rcases hvars x T0 hlk with ⟨hf, hb⟩
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · obtain ⟨v0', hv0', hrest⟩ := hf h0
    exact ⟨v0', hv0', fun h1 => let ⟨v1', hv1', hvr⟩ := hrest h1; ⟨v1', hv1', hvr hv0'⟩⟩
  · obtain ⟨v1', hv1', hrest⟩ := hb h1
    exact ⟨v1', hv1', fun h0 => let ⟨v0', hv0', hvr⟩ := hrest h0; ⟨v0', hv0', hvr hv0'⟩⟩

lemma closureV_of_genEnvRelFor {O : Oracle} {N : BagNames} {inv bi eq b1 b2 : Semantics.Id}
    {R0 Re : InputRead} {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {ts0 : List Ty} {u0 : Ty} {ps0 ps1 : List Param} {b0 b1_e : Expr} {cenv0 cenv1 : Env}
    (hl : ps0.length = ps1.length) (hnd : (param_ids ps0).Nodup)
    (hps0 : erase_params (O.resolve_params (env_types cenv0) ps0) = ts0)
    (hps1 : erase_params (O.resolve_params (env_types cenv1) ps1) = encTys N ts0)
    {tparamsOpt : Option (List Semantics.Id)} {rk rfo ck cfo : List Semantics.Id} {n : Nat}
    {env env' : List (Semantics.Id × Ty)}
    (hck : ∀ a ∈ ck, a ∈ rk) (hcfo : ∀ a ∈ cfo, a ∈ rfo)
    (henv : GenEnvRelFor O hG tparamsOpt rk rfo env (.Lambda ps0 b0) (.Lambda ps1 b1_e) cenv0 cenv1)
    (hmp : checkMatchParams (ctxWith hG ck cfo) tparamsOpt n env ps0 ps1 = some env')
    (hbody : match checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env' b0 b1_e false with
      | .ok U => erase (O.resolve (env_types cenv0) U) = u0
      | .any => True
      | .err => False)
    (hbwd : hG.noExt0 = true ∨
      checkParamsBackwardSafe hG.backwardSafeFuns n env ps0 = true ∧
      exprBackwardSafe hG.backwardSafeFuns env' b0 = true) :
    GenValRel O hG (.FunctionType ts0 u0) (.ClosureV ps0 b0 cenv0) (.ClosureV ps1 b1_e cenv1) := by
  unfold GenValRel
  rcases henv with ⟨her, htb, hmr, hba, hts, hpts, hvars⟩
  refine ⟨hl, hnd, hps0, hps1, tparamsOpt, rk, rfo, ck, cfo, n, env, env',
    hck, hcfo, her, htb, hmr, hba, hts, hpts, hmp, hbody, hbwd, fun x T0 hlk => ?_⟩
  rcases hvars x T0 hlk with ⟨hf, hb⟩
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · obtain ⟨v0', hv0', hrest⟩ := hf h0
    exact ⟨v0', hv0', fun h1 => let ⟨v1', hv1', hvr⟩ := hrest h1; ⟨v1', hv1', fun _ => hvr⟩⟩
  · obtain ⟨v1', hv1', hrest⟩ := hb h1
    exact ⟨v1', hv1', fun h0 => let ⟨v0', hv0', hvr⟩ := hrest h0; ⟨v0', hv0', fun _ => hvr⟩⟩

lemma genEnvRelFor_of_propV {O : Oracle} {N : BagNames} {inv bi eq b1 b2 : Semantics.Id}
    {R0 Re : InputRead} {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {t0 t1 : Expr} {penv0 penv1 : Env}
    (h : GenValRel O hG .PropType (.PropV t0 penv0) (.PropV t1 penv1)) :
    ∃ tparamsOpt rk rfo ck cfo n env,
      (∀ a ∈ ck, a ∈ rk) ∧ (∀ a ∈ cfo, a ∈ rfo) ∧
      GenEnvRelFor O hG tparamsOpt rk rfo env t0 t1 penv0 penv1 ∧
      propResOk (checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env t0 t1 true) = true := by
  unfold GenValRel at h
  rcases h with ⟨tparamsOpt, rk, rfo, ck, cfo, n, env, hck, hcfo, her, htb, hmr, hba, hts, hpts, hprop, hvars⟩
  refine ⟨tparamsOpt, rk, rfo, ck, cfo, n, env, hck, hcfo,
    ⟨her, htb, hmr, hba, hts, hpts, fun x T0 hlk => ?_⟩, hprop⟩
  rcases hvars x T0 hlk with ⟨hf, hb⟩
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · obtain ⟨v0', hv0', hrest⟩ := hf h0
    exact ⟨v0', hv0', fun h1 => let ⟨v1', hv1', hvr⟩ := hrest h1; ⟨v1', hv1', hvr hv0'⟩⟩
  · obtain ⟨v1', hv1', hrest⟩ := hb h1
    exact ⟨v1', hv1', fun h0 => let ⟨v0', hv0', hvr⟩ := hrest h0; ⟨v0', hv0', hvr hv0'⟩⟩

lemma propV_of_genEnvRelFor {O : Oracle} {N : BagNames} {inv bi eq b1 b2 : Semantics.Id}
    {R0 Re : InputRead} {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {tparamsOpt : Option (List Semantics.Id)} {rk rfo ck cfo : List Semantics.Id}
    {n : Nat} {env : List (Semantics.Id × Ty)} {t0 t1 : Expr} {penv0 penv1 : Env}
    (hck : ∀ a ∈ ck, a ∈ rk) (hcfo : ∀ a ∈ cfo, a ∈ rfo)
    (henv : GenEnvRelFor O hG tparamsOpt rk rfo env t0 t1 penv0 penv1)
    (hprop : propResOk (checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env t0 t1 true) = true) :
    GenValRel O hG .PropType (.PropV t0 penv0) (.PropV t1 penv1) := by
  unfold GenValRel
  rcases henv with ⟨her, htb, hmr, hba, hts, hpts, hvars⟩
  refine ⟨tparamsOpt, rk, rfo, ck, cfo, n, env, hck, hcfo, her, htb, hmr, hba, hts, hpts, hprop, fun x T0 hlk => ?_⟩
  rcases hvars x T0 hlk with ⟨hf, hb⟩
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · obtain ⟨v0', hv0', hrest⟩ := hf h0
    exact ⟨v0', hv0', fun h1 => let ⟨v1', hv1', hvr⟩ := hrest h1; ⟨v1', hv1', fun _ => hvr⟩⟩
  · obtain ⟨v1', hv1', hrest⟩ := hb h1
    exact ⟨v1', hv1', fun h0 => let ⟨v0', hv0', hvr⟩ := hrest h0; ⟨v0', hv0', fun _ => hvr⟩⟩

private lemma lookup_ctor_mem_local {c s : Semantics.Id} {fs : List Param} :
    ∀ {cs : List Constructor}, lookup_ctor cs c = .Ok (.Constructor c s fs) → .Constructor c s fs ∈ cs
  | [], h => by simp [lookup_ctor] at h
  | .Constructor c' s' fs' :: rest, h => by
    rw [lookup_ctor] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_ctor_mem_local h)

private lemma list_lookup_mem_local {α β : Type} [BEq α] [LawfulBEq α] {k : α} {v : β} :
    ∀ {xs : List (α × β)}, List.lookup k xs = some v → (k, v) ∈ xs
  | [], h => by simp at h
  | (a, b) :: rest, h => by
    simp only [List.lookup_cons] at h
    split at h
    · next heq => cases h; simp at heq; subst heq; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (list_lookup_mem_local h)

private lemma noBagKeyTy_adt_args {isKeySort : Semantics.Id → Option (List Semantics.Id)}
    {s : Semantics.Id} {args : List Ty}
    (h : noBagKeyTy isKeySort (.ADTType s args) = true) :
    noBagKeyTys isKeySort args = true := by
  rw [noBagKeyTy] at h
  split at h
  · exact (Bool.and_eq_true_iff.mp h).2
  · cases h

private lemma noBagKeyTy_tuple_mem {isKeySort : Semantics.Id → Option (List Semantics.Id)}
    {ts : List Ty} (h : noBagKeyTy isKeySort (.TupleType ts) = true) :
    ∀ t ∈ ts, noBagKeyTy isKeySort t = true := by
  rw [noBagKeyTy] at h
  exact fun t ht => noBagKeyTys_mem h ht

private lemma noBagKeyTy_substTyG_adt_field {N : BagNames} {inv bi eq b1 b2 : Semantics.Id}
    {R0 Re : InputRead} (hG : CheckedGen N inv bi eq b1 b2 R0 Re) {O : Oracle} (hO : O.Sound)
    {s c : Semantics.Id} {stps : List Semantics.Id} {si0 se0 : Option Semantics.Id}
    {fs0 : List Param} {args0 : List Ty}
    (hs : lookup_sort R0.sorts s = .Ok (.Sort s stps si0 se0))
    (hc : lookup_ctor R0.ctors c = .Ok (.Constructor c s fs0))
    (hlen : stps.length = args0.length)
    (hnk : noBagKeyTy (lookupSortKey hG.keySorts) (.ADTType s args0) = true) :
    ∀ p ∈ fs0, noBagKeyTy (lookupSortKey hG.keySorts)
      (erase (O.resolve (bind_types stps args0 []) (match p with | .Param _ F => F))) = true := by
  have hkey := hG.hkey
  have hc_mem := lookup_ctor_mem_local hc
  have h_all := List.all_eq_true.mp hkey
  rw [noBagKeyTy] at hnk
  cases hlk : lookupSortKey hG.keySorts s with
  | none => rw [hlk] at hnk; cases hnk
  | some tps =>
    rw [hlk] at hnk; dsimp only at hnk
    simp only [Bool.and_eq_true, beq_iff_eq] at hnk
    have hsort_mem : (s, tps) ∈ hG.keySorts := list_lookup_mem_local hlk
    have hpair := h_all (s, tps) hsort_mem
    simp only [Bool.and_eq_true, bne_iff_ne] at hpair
    rcases hpair with ⟨⟨⟨⟨_, hnd_tps⟩, hsort_match⟩, hcs0⟩, _⟩
    rw [hs] at hsort_match
    cases h_sort : lookup_sort Re.sorts s <;> simp [h_sort] at hsort_match
    rename_i s1_def
    rcases s1_def with ⟨s1, tps1, inv1, eq1⟩
    cases si0 <;> cases se0 <;> cases inv1 <;> cases eq1 <;> simp at hsort_match
    rcases hsort_match with ⟨⟨⟨_, _⟩, htps_eq⟩, _⟩
    subst htps_eq
    have hnd_stps : stps.Nodup := decide_eq_true_iff.mp hnd_tps
    have hc_check := List.all_eq_true.mp hcs0 (.Constructor c s fs0) hc_mem
    simp only [bne_self_eq_false, Bool.false_or] at hc_check
    rw [hc] at hc_check
    cases hc1 : lookup_ctor Re.ctors c <;> simp [hc1] at hc_check
    rcases hc_check with ⟨_, hfs_check⟩
    have hargs_nk : ∀ a ∈ args0, noBagKeyTy (lookupSortKey hG.keySorts) a = true :=
      fun a ha => noBagKeyTys_mem hnk.2 ha
    have hargs_er : ∀ a ∈ args0, erase a = a :=
      fun a ha => noBagKeyTy_erase_self _ a (hargs_nk a ha)
    intro p hp
    have hp_ok := hfs_check p hp
    rcases p with ⟨fn, F⟩
    simp only [Bool.and_eq_true] at hp_ok
    rcases hp_ok with ⟨⟨hF_nk, hF_bnd⟩, _⟩
    have hσ_nk : ∀ q ∈ stps.zip args0, noBagKeyTy (lookupSortKey hG.keySorts) q.2 = true :=
      fun q hq => hargs_nk q.2 (List.of_mem_zip hq).2
    have hres_eq := substTyG_resolve_bind_key hO (lookupSortKey hG.keySorts) stps args0 hnd_stps hlen hargs_er F hF_nk hF_bnd
    rw [hres_eq]
    exact noBagKeyTy_substTyG _ _ hσ_nk _ hF_nk

private lemma noFnSyntaxTy_adt_args {foSorts : List Semantics.Id} {s : Semantics.Id} {args : List Ty}
    (h : firstOrderTy foSorts (.ADTType s args) = true) :
    s ∈ foSorts ∧ ∀ a ∈ args, firstOrderTy foSorts a = true := by
  have h0 : (decide (s ∈ foSorts) && noFnSyntaxTys foSorts args) = true := by
    simpa [firstOrderTy, noFnSyntaxTy, noFnSyntaxTys] using h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
  refine ⟨h0.1, fun a ha => ?_⟩
  have hmem : ∀ {ts : List Ty}, noFnSyntaxTys foSorts ts = true → ∀ t ∈ ts, noFnSyntaxTy foSorts t = true := by
    intro ts hts t ht
    induction ts with
    | nil => cases ht
    | cons x xs ih =>
      simp only [noFnSyntaxTys, Bool.and_eq_true] at hts
      rcases List.mem_cons.mp ht with rfl | hxt
      · exact hts.1
      · exact ih hts.2 hxt
  exact hmem h0.2 a ha

private lemma noFnSyntaxTy_tuple_mem {foSorts : List Semantics.Id} {ts : List Ty}
    (h : firstOrderTy foSorts (.TupleType ts) = true) :
    ∀ t ∈ ts, firstOrderTy foSorts t = true := by
  have h0 : noFnSyntaxTys foSorts ts = true := by simpa [firstOrderTy, noFnSyntaxTy, noFnSyntaxTys] using h
  have hmem : ∀ {ts : List Ty}, noFnSyntaxTys foSorts ts = true → ∀ t ∈ ts, noFnSyntaxTy foSorts t = true := by
    intro xs hxs t ht
    induction xs with
    | nil => cases ht
    | cons y ys ih =>
      simp only [noFnSyntaxTys, Bool.and_eq_true] at hxs
      rcases List.mem_cons.mp ht with rfl | hyt
      · exact hxs.1
      · exact ih hxs.2 hyt
  exact hmem h0

private lemma firstOrderTy_resolve_env_local {O : Oracle} (hO : O.Sound) (foSorts : List Semantics.Id) :
    ∀ (m : Nat) (T : Ty) (etys : List TypeBinding), sizeOf T < m →
      (∀ a x u uenv, lookup_type etys a = some (.TypeBinding x u uenv) → firstOrderTy foSorts (O.resolve uenv u) = true) →
      firstOrderTy foSorts T = true →
      firstOrderTy foSorts (O.resolve etys T) = true
  | 0, _, _, hm, _, _ => by omega
  | m + 1, T, etys, hm, he, hT => by
    cases T with
    | IntegerType | BooleanType | UnitType | CharType | RealType | StringType
    | BVType _ _ | FPType _ _ | RoundingModeType =>
      simpa [hO.resolve] using hT
    | TypeParameter a =>
      rw [hO.resolve]; dsimp only
      cases hlk : lookup_type etys a with
      | none => exact hT
      | some tb =>
        rcases tb with ⟨x, u, uenv⟩
        exact he a x u uenv hlk
    | TupleType ts =>
      rw [hO.resolve]; dsimp only
      have hsub := noFnSyntaxTy_tuple_mem hT
      have hts_sz : sizeOf ts < m + 1 := by simp at hm; omega
      have hres : noFnSyntaxTys foSorts (O.resolve_all etys ts) = true := by
        clear hT hm
        induction ts with
        | nil => simp [hO.resolve_all, noFnSyntaxTys]
        | cons t rest ih =>
          rw [hO.resolve_all]; dsimp only
          simp only [noFnSyntaxTys, Bool.and_eq_true]
          have hcs : sizeOf (t :: rest) = 1 + sizeOf t + sizeOf rest := by simp
          have ht_sz : sizeOf t < m := by omega
          have hrest_sz : sizeOf rest < m + 1 := by omega
          exact ⟨firstOrderTy_resolve_env_local hO foSorts m t etys ht_sz he (hsub t List.mem_cons_self),
            ih (fun u hu => hsub u (List.mem_cons_of_mem _ hu)) hrest_sz⟩
      simpa [firstOrderTy, noFnSyntaxTy] using hres
    | SetType u =>
      rw [hO.resolve]; dsimp only
      have hu : firstOrderTy foSorts u = true := by simpa [firstOrderTy, noFnSyntaxTy] using hT
      have hres := firstOrderTy_resolve_env_local hO foSorts m u etys (by simp at hm; omega) he hu
      simpa [firstOrderTy, noFnSyntaxTy] using hres
    | BagType u =>
      rw [hO.resolve]; dsimp only
      have hu : firstOrderTy foSorts u = true := by simpa [firstOrderTy, noFnSyntaxTy] using hT
      have hres := firstOrderTy_resolve_env_local hO foSorts m u etys (by simp at hm; omega) he hu
      simpa [firstOrderTy, noFnSyntaxTy] using hres
    | MapType k v =>
      rw [hO.resolve]; dsimp only
      have hkv : firstOrderTy foSorts k = true ∧ firstOrderTy foSorts v = true := by
        simpa [firstOrderTy, noFnSyntaxTy, Bool.and_eq_true] using hT
      have hk := firstOrderTy_resolve_env_local hO foSorts m k etys (by simp at hm; omega) he hkv.1
      have hv := firstOrderTy_resolve_env_local hO foSorts m v etys (by simp at hm; omega) he hkv.2
      simpa [firstOrderTy, noFnSyntaxTy, Bool.and_eq_true] using ⟨hk, hv⟩
    | ADTType s args =>
      rw [hO.resolve]; dsimp only
      rcases noFnSyntaxTy_adt_args hT with ⟨hs, hargs⟩
      have hargs_sz : sizeOf args < m + 1 := by simp at hm; omega
      have hres : noFnSyntaxTys foSorts (O.resolve_all etys args) = true := by
        clear hT hs hm
        induction args with
        | nil => simp [hO.resolve_all, noFnSyntaxTys]
        | cons a rest ih =>
          rw [hO.resolve_all]; dsimp only
          simp only [noFnSyntaxTys, Bool.and_eq_true]
          have hcs : sizeOf (a :: rest) = 1 + sizeOf a + sizeOf rest := by simp
          have ha_sz : sizeOf a < m := by omega
          have hrest_sz : sizeOf rest < m + 1 := by omega
          exact ⟨firstOrderTy_resolve_env_local hO foSorts m a etys ha_sz he (hargs a List.mem_cons_self),
            ih (fun b hb => hargs b (List.mem_cons_of_mem _ hb)) hrest_sz⟩
      simpa [firstOrderTy, noFnSyntaxTy, hs] using hres
    | RefinementType _ u _ =>
      rw [hO.resolve]; dsimp only
      have hu : firstOrderTy foSorts u = true := by simpa [firstOrderTy, noFnSyntaxTy] using hT
      have hres := firstOrderTy_resolve_env_local hO foSorts m u etys (by simp at hm; omega) he hu
      simpa [firstOrderTy, noFnSyntaxTy] using hres
    | FunctionType _ _ => simp [firstOrderTy, noFnSyntaxTy] at hT
    | PropType => simp [firstOrderTy, noFnSyntaxTy] at hT
    | «PiType» _ _ => simp [firstOrderTy, noFnSyntaxTy] at hT
    | SigmaType _ _ => simp [firstOrderTy, noFnSyntaxTy] at hT

private lemma firstOrderTy_bind_types_mem {O : Oracle} (hO : O.Sound) (foSorts : List Semantics.Id) :
    ∀ (stps : List Semantics.Id) (args : List Ty),
      (∀ t ∈ args, firstOrderTy foSorts t = true) →
      ∀ a x u uenv, lookup_type (bind_types stps args []) a = some (.TypeBinding x u uenv) →
        firstOrderTy foSorts (O.resolve uenv u) = true
  | [], _, _, a, x, u, uenv, h => by simp [bind_types, lookup_type] at h
  | _ :: _, [], _, a, x, u, uenv, h => by simp [bind_types, lookup_type] at h
  | b :: bs, t :: ts, hargs, a, x, u, uenv, h => by
    simp only [bind_types, lookup_type] at h
    split at h
    · cases h
      rw [resolve_nil_eq hO]
      exact hargs t List.mem_cons_self
    · exact firstOrderTy_bind_types_mem hO foSorts bs ts
        (fun y hy => hargs y (List.mem_cons_of_mem _ hy)) a x u uenv h

lemma genValRel_to_valRel_of_noBagKey {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Semantics.Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re) :
    ∀ (m : Nat) (T : Ty) (v0 v1 : Value), sizeOf v0 < m →
      noBagKeyTy (lookupSortKey hG.keySorts) T = true →
      GenValRel O hG T v0 v1 → ValRel O hG T v0 v1
  | 0, _, v0, _, hm, _, _ => by omega
  | m + 1, T, v0, v1, hm, hnk, hgv => by
    cases T with
    | IntegerType =>
      obtain ⟨i, rfl, rfl⟩ := genValRel_int_of hgv
      exact valRel_int_intro i
    | BooleanType =>
      obtain ⟨b, rfl, rfl⟩ := genValRel_bool_of hgv
      exact valRel_bool_intro b
    | UnitType =>
      unfold GenValRel at hgv
      cases v0 <;> cases v1 <;> simp at hgv
      exact valRel_unit_intro
    | CharType =>
      obtain ⟨c, hc, rfl, rfl⟩ := genValRel_char_of hgv
      exact valRel_char_intro hc
    | RealType =>
      obtain ⟨n, d, hr, rfl, rfl⟩ := genValRel_real_of hgv
      exact valRel_real_intro hr
    | StringType =>
      obtain ⟨cs, rfl, rfl, hcs⟩ := genValRel_string_of hgv
      exact valRel_string_intro hcs
    | BVType s w =>
      obtain ⟨x, hx, rfl, rfl⟩ := genValRel_bv_of hgv
      exact valRel_bv_intro hx
    | FPType e s =>
      obtain ⟨x, hx, rfl, rfl⟩ := genValRel_fp_of hgv
      exact valRel_fp_intro hx
    | RoundingModeType =>
      obtain ⟨rm, rfl, rfl⟩ := genValRel_rm_of hgv
      exact valRel_rm_intro rm
    | TypeParameter a =>
      obtain ⟨i, rfl, rfl⟩ := genValRel_tparam_of hgv
      exact valRel_tparam_intro a i
    | TupleType ts =>
      obtain ⟨vs0, vs1, rfl, rfl, hlen0, hlen1, helem⟩ := genValRel_tuple_of hgv
      have hts := noBagKeyTy_tuple_mem hnk
      refine valRel_tuple_intro hlen0 hlen1 fun i h0 h1 ht => ?_
      have hsz0 : sizeOf vs0[i] < sizeOf (Value.TupleV vs0) :=
        Nat.lt_trans (sizeOf_lt_of_mem_list (List.getElem_mem h0)) (by simp +arith)
      exact genValRel_to_valRel_of_noBagKey hO hG m ts[i] vs0[i] vs1[i] (by omega)
        (hts ts[i] (List.getElem_mem ht)) (helem i h0 h1 ht)
    | ADTType s args =>
      obtain ⟨c, vtps0, vs0, vtps1, vs1, stps, si0, se0, fs0, rfl, rfl, rfl, rfl, hs, hc, hlen_s, hlen0, hlen1, hfs⟩ := genValRel_adt_of hgv
      have hfnk := noBagKeyTy_substTyG_adt_field hG hO hs hc hlen_s hnk
      refine valRel_adt_intro hs hc hlen_s hlen0 hlen1 fun i h0 h1 hf => ?_
      have hsz0 : sizeOf vs0[i] < sizeOf (Value.ADTV c vtps0 vs0) :=
        Nat.lt_trans (sizeOf_lt_of_mem_list (List.getElem_mem h0)) (by simp +arith)
      exact genValRel_to_valRel_of_noBagKey hO hG m _ vs0[i] vs1[i] (by omega)
        (hfnk fs0[i] (List.getElem_mem hf)) (hfs i h0 h1 hf)
    | SetType _ => simp [noBagKeyTy] at hnk
    | BagType _ => simp [noBagKeyTy] at hnk
    | MapType _ _ => simp [noBagKeyTy] at hnk
    | FunctionType _ _ => simp [noBagKeyTy] at hnk
    | PropType => simp [noBagKeyTy] at hnk
    | RefinementType _ _ _ => simp [noBagKeyTy] at hnk
    | «PiType» _ _ => simp [noBagKeyTy] at hnk
    | SigmaType _ _ => simp [noBagKeyTy] at hnk

lemma genValRel_to_valRel_noBagKey {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Semantics.Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re) {T : Ty} {v0 v1 : Value}
    (hnk : noBagKeyTy (lookupSortKey hG.keySorts) T = true) (hgv : GenValRel O hG T v0 v1) :
    ValRel O hG T v0 v1 :=
  genValRel_to_valRel_of_noBagKey hO hG (sizeOf v0 + 1) T v0 v1 (Nat.lt_succ_self _) hnk hgv

lemma valRel_to_genValRel_of_firstOrder {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Semantics.Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re) :
    ∀ (m : Nat) (T : Ty) (v0 v1 : Value), sizeOf v0 < m →
      firstOrderTy hG.foSorts T = true →
      ValRel O hG T v0 v1 → GenValRel O hG T v0 v1
  | 0, _, v0, _, hm, _, _ => by omega
  | m + 1, T, v0, v1, hm, hfo, hvr => by
    cases T with
    | IntegerType =>
      obtain ⟨i, rfl, rfl⟩ := valRel_int_of hvr; unfold GenValRel; rfl
    | BooleanType =>
      obtain ⟨b, rfl, rfl⟩ := valRel_bool_of hvr; unfold GenValRel; rfl
    | UnitType =>
      obtain ⟨rfl, rfl⟩ := valRel_unit_of hvr; unfold GenValRel; trivial
    | CharType =>
      obtain ⟨c, rfl, rfl, hc0, hc1⟩ := valRel_char_of hvr; unfold GenValRel; exact ⟨⟨hc0, hc1⟩, rfl⟩
    | RealType =>
      obtain ⟨n, d, rfl, rfl, hd, hg⟩ := valRel_real_of hvr; unfold GenValRel; exact ⟨⟨hd, hg⟩, rfl, rfl⟩
    | StringType =>
      obtain ⟨cs, rfl, rfl, hcs⟩ := valRel_string_of hvr; unfold GenValRel; exact ⟨hcs, rfl⟩
    | BVType s w =>
      obtain ⟨x, rfl, rfl, hw, hx0, hxp⟩ := valRel_bv_of hvr; unfold GenValRel; exact ⟨rfl, rfl, rfl, rfl, ⟨hw, hx0, hxp⟩, rfl⟩
    | FPType e s =>
      obtain ⟨x, rfl, rfl, hes, hx0, hxp, hcan⟩ := valRel_fp_of hvr; unfold GenValRel; exact ⟨rfl, rfl, rfl, rfl, ⟨hes, hx0, hxp, hcan⟩, rfl⟩
    | RoundingModeType =>
      obtain ⟨rm, rfl, rfl⟩ := valRel_rm_of hvr; unfold GenValRel; rfl
    | TypeParameter a =>
      obtain ⟨i, rfl, rfl⟩ := valRel_tparam_of hvr; unfold GenValRel; rfl
    | BagType u =>
      exact genValRel_bag_iff.mpr hvr
    | TupleType ts =>
      obtain ⟨vs0, vs1, rfl, rfl, hlen0, hlen1, helem⟩ := valRel_tuple_of hvr
      have hts := noFnSyntaxTy_tuple_mem hfo
      refine genValRel_tuple_intro hlen0 hlen1 fun i h0 h1 ht => ?_
      have hsz0 : sizeOf vs0[i] < sizeOf (Value.TupleV vs0) :=
        Nat.lt_trans (sizeOf_lt_of_mem_list (List.getElem_mem h0)) (by simp +arith)
      exact valRel_to_genValRel_of_firstOrder hO hG m ts[i] vs0[i] vs1[i] (by omega)
        (hts ts[i] (List.getElem_mem ht)) (helem i h0 h1 ht)
    | SetType u =>
      obtain ⟨b0, b1, xs0, xs1, rfl, rfl, hb0, hb1, hlen, helem⟩ := valRel_set_of hvr
      have hu : firstOrderTy hG.foSorts u = true := by simpa [firstOrderTy, noFnSyntaxTy] using hfo
      refine genValRel_set_intro hb0 hb1 hlen fun i h0 h1 => ?_
      have hsz0 : sizeOf xs0[i] < sizeOf (Value.SetV b0 xs0) :=
        Nat.lt_trans (sizeOf_lt_of_mem_list (List.getElem_mem h0)) (by simp +arith)
      exact valRel_to_genValRel_of_firstOrder hO hG m u xs0[i] xs1[i] (by omega) hu (helem i h0 h1)
    | MapType k v =>
      obtain ⟨kt0, vt0, es0, d0, kt1, vt1, es1, d1, rfl, rfl, hkt0, hvt0, hkt1, hvt1, hd, hlen, hes⟩ := valRel_map_of hvr
      have hkv : firstOrderTy hG.foSorts k = true ∧ firstOrderTy hG.foSorts v = true := by
        simpa [firstOrderTy, noFnSyntaxTy, Bool.and_eq_true] using hfo
      have hdz : sizeOf d0 < m := by simp at hm; omega
      refine genValRel_map_intro hkt0 hvt0 hkt1 hvt1
        (valRel_to_genValRel_of_firstOrder hO hG m v d0 d1 hdz hkv.2 hd) hlen fun i h0 h1 => ?_
      have hkz0 : sizeOf (mapEntryK es0[i]) < sizeOf (Value.MapV kt0 vt0 es0 d0) :=
        Nat.lt_trans (sizeOf_mapEntryK_lt _) (Nat.lt_trans (sizeOf_lt_of_mem_list (List.getElem_mem h0)) (by simp +arith))
      have hvz0 : sizeOf (mapEntryV es0[i]) < sizeOf (Value.MapV kt0 vt0 es0 d0) :=
        Nat.lt_trans (sizeOf_mapEntryV_lt _) (Nat.lt_trans (sizeOf_lt_of_mem_list (List.getElem_mem h0)) (by simp +arith))
      exact ⟨valRel_to_genValRel_of_firstOrder hO hG m k (mapEntryK es0[i]) (mapEntryK es1[i]) (by omega) hkv.1 (hes i h0 h1).1,
        valRel_to_genValRel_of_firstOrder hO hG m v (mapEntryV es0[i]) (mapEntryV es1[i]) (by omega) hkv.2 (hes i h0 h1).2⟩
    | ADTType s args =>
      obtain ⟨c, vtps0, vs0, vtps1, vs1, stps, si0, se0, fs0, rfl, rfl, hvt0, hvt1, hs, hc, hlen_s, hlen0, hlen1, hfs⟩ := valRel_adt_of hvr
      subst hvt0; subst hvt1
      obtain ⟨hs_fo, hargs_fo⟩ := noFnSyntaxTy_adt_args hfo
      have hfo_ok := (hG.hFoOk s hs_fo).2 c s fs0 (lookup_ctor_mem_local hc) rfl
      refine genValRel_adt_intro hs hc hlen_s hlen0 hlen1 fun i h0 h1 hf => ?_
      have hsz0 : sizeOf vs0[i] < sizeOf (Value.ADTV c vtps0 vs0) :=
        Nat.lt_trans (sizeOf_lt_of_mem_list (List.getElem_mem h0)) (by simp +arith)
      cases hf_def : fs0[i] with
      | Param fn F =>
        have hmem_f : Param.Param fn F ∈ fs0 := hf_def ▸ List.getElem_mem hf
        have hF_fo : firstOrderTy hG.foSorts F = true := hfo_ok fn F hmem_f
        have hF_res : firstOrderTy hG.foSorts (erase (O.resolve (bind_types stps vtps0 []) F)) = true :=
          firstOrderTy_erase _ (firstOrderTy_resolve_env_local hO hG.foSorts (sizeOf F + 1) F (bind_types stps vtps0 [])
            (Nat.lt_succ_self _) (firstOrderTy_bind_types_mem hO hG.foSorts stps vtps0 hargs_fo) hF_fo)
        have hf' := hfs i h0 h1 hf
        simp only [hf_def] at hf' ⊢
        exact valRel_to_genValRel_of_firstOrder hO hG m _ vs0[i] vs1[i] (by omega) hF_res hf'
    | FunctionType _ _ => simp [firstOrderTy, noFnSyntaxTy] at hfo
    | PropType => simp [firstOrderTy, noFnSyntaxTy] at hfo
    | RefinementType _ _ _ =>
      rw [ValRel.eq_def] at hvr
      cases v0 <;> simp at hvr
    | «PiType» _ _ => simp [firstOrderTy, noFnSyntaxTy] at hfo
    | SigmaType _ _ => simp [firstOrderTy, noFnSyntaxTy] at hfo

lemma valRel_to_genValRel_firstOrder {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Semantics.Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re) {T : Ty} {v0 v1 : Value}
    (hfo : firstOrderTy hG.foSorts T = true) (hvr : ValRel O hG T v0 v1) :
    GenValRel O hG T v0 v1 :=
  valRel_to_genValRel_of_firstOrder hO hG (sizeOf v0 + 1) T v0 v1 (Nat.lt_succ_self _) hfo hvr

end GenRel

section PureLit

private lemma er_ok_bne_err (T : Ty) : (ERes.ok T != ERes.err) = true := rfl
private lemma er_err_bne_err : (ERes.err != ERes.err) = false := rfl

private lemma valid_chars_of_validCharsG : ∀ {cs : List Int}, validCharsG cs = true → valid_chars cs = true
  | [], _ => by rw [valid_chars]
  | c :: rest, h => by
    simp only [validCharsG, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [valid_chars]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨h.1.1, by omega⟩, valid_chars_of_validCharsG h.2⟩

private lemma real_norm_of_ne_zero {n d : Int} (hd : d ≠ 0) :
    ∃ n' d', real n d = .Ok (.RealV n' d') ∧ 0 < d' ∧ gcd (Semantics.abs n') d' = 1 := by
  have hr : ∃ v, real n d = .Ok v := by
    unfold real; rw [dite_eq_right hd]; exact ⟨_, rfl⟩
  obtain ⟨v, hv⟩ := hr
  have hhas := Inox.Lowered.real_rat (T := fun _ => none) (Cd := fun _ _ => True) hv
  cases hhas with
  | real hrat => exact ⟨_, _, hv, hrat.1, hrat.2⟩

private lemma checkMatchOps_var_err {ctx : MatchCtx} {n : Nat}
    {checkT : List (Semantics.Id × Ty) → Ty → Ty → Bool}
    {checkE checkEProp : List (Semantics.Id × Ty) → Expr → Expr → ERes}
    {tparamsOpt : Option (List Semantics.Id)} {env : List (Semantics.Id × Ty)}
    {x : Semantics.Id} {e1 : Expr} :
    checkMatchOps ctx n checkT checkE checkEProp tparamsOpt env (.Variable x) e1 = .err := by
  cases e1 <;> rfl

private lemma checkMatchOps_pureLit_err {ctx : MatchCtx} {n : Nat}
    {checkT : List (Semantics.Id × Ty) → Ty → Ty → Bool}
    {checkE checkEProp : List (Semantics.Id × Ty) → Expr → Expr → ERes}
    {tparamsOpt : Option (List Semantics.Id)} {env : List (Semantics.Id × Ty)}
    {k e1 : Expr} (hk : isPureLiteral k = true) :
    checkMatchOps ctx n checkT checkE checkEProp tparamsOpt env k e1 = .err := by
  cases k <;> simp [isPureLiteral] at hk <;> cases e1 <;> rfl

private lemma checkMatchBag_var_err {ctx : MatchCtx} {n : Nat}
    {checkT : List (Semantics.Id × Ty) → Ty → Ty → Bool}
    {checkE : List (Semantics.Id × Ty) → Expr → Expr → ERes}
    {tparamsOpt : Option (List Semantics.Id)} {env : List (Semantics.Id × Ty)}
    {x : Semantics.Id} {e1 : Expr} {canL : Bool} :
    checkMatchBag ctx n checkT checkE tparamsOpt env (.Variable x) e1 canL = .err := by
  simp [checkMatchBag]

private lemma checkMatchBag_pureLit_err {ctx : MatchCtx} {n : Nat}
    {checkT : List (Semantics.Id × Ty) → Ty → Ty → Bool}
    {checkE : List (Semantics.Id × Ty) → Expr → Expr → ERes}
    {tparamsOpt : Option (List Semantics.Id)} {env : List (Semantics.Id × Ty)}
    {k e1 : Expr} {canL : Bool} (hk : isPureLiteral k = true) :
    checkMatchBag ctx n checkT checkE tparamsOpt env k e1 canL = .err := by
  cases k <;> simp [isPureLiteral] at hk <;> simp [checkMatchBag]

def pureLiteralTy : Expr → Ty
  | .IntegerLiteral _ => .IntegerType
  | .BooleanLiteral _ => .BooleanType
  | .UnitLiteral => .UnitType
  | .RoundNearestTiesToEven | .RoundNearestTiesToAway | .RoundTowardPositive
  | .RoundTowardNegative | .RoundTowardZero => .RoundingModeType
  | .CharLiteral _ => .CharType
  | .FractionLiteral _ _ => .RealType
  | .BVLiteral s w _ => .BVType s w
  | .FPLiteral fe fs _ => .FPType fe fs
  | .StringLiteral _ => .StringType
  | _ => .UnitType

lemma isPureLiteral_syntax {N : BagNames} {inv bi eq b1 b2 : Semantics.Id}
    {R0 Re : InputRead} (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    {ctx : MatchCtx} {tparamsOpt : Option (List Semantics.Id)} {n : Nat}
    {env : List (Semantics.Id × Ty)} {k e1 : Expr} (hk : isPureLiteral k = true)
    (hks : ctx.keySorts = hG.keySorts := by rw [hG.hctx]) :
    erase (pureLiteralTy k) = pureLiteralTy k ∧
    TySafe hG (pureLiteralTy k) ∧
    noBagKeyTy (lookupSortKey ctx.keySorts) (pureLiteralTy k) = true ∧
    checkR0Expr ctx tparamsOpt (n + 1) env k = .ok (pureLiteralTy k) ∧
    (∀ r, checkMatchExprWith ctx tparamsOpt (n + 1) env k e1 false = r → r ≠ .err →
      e1 = k ∧ r = .ok (pureLiteralTy k)) := by
  have hbag := checkMatchBag_pureLit_err (ctx := ctx) (n := n)
    (checkT := checkMatchTy ctx tparamsOpt n)
    (checkE := fun env' a0 a1 => checkMatchExprWith ctx tparamsOpt n env' a0 a1 false)
    (tparamsOpt := tparamsOpt) (env := env) (e1 := e1) (canL := false) hk
  have hops := checkMatchOps_pureLit_err (ctx := ctx) (n := n)
    (checkT := checkMatchTy ctx tparamsOpt n)
    (checkE := fun env' a0 a1 => checkMatchExprWith ctx tparamsOpt n env' a0 a1 false)
    (checkEProp := fun env' a0 a1 => checkMatchExprWith ctx tparamsOpt n env' a0 a1 false)
    (tparamsOpt := tparamsOpt) (env := env) (e1 := e1) hk
  cases k with
  | IntegerLiteral i =>
    refine ⟨rfl, by unfold TySafe; trivial, by dsimp [pureLiteralTy]; rw [noBagKeyTy], ?_, ?_⟩
    · rw [checkR0Expr.eq_2]; simp [pureLiteralTy, checkR0Core, er_ok_bne_err]
    · intro r hr hne
      rw [checkMatchExprWith.eq_2, hbag] at hr
      simp only [er_err_bne_err, Bool.false_eq_true, ↓reduceIte] at hr
      cases e1 <;> simp only [checkMatchCore, hops, er_err_bne_err, Bool.false_eq_true, ↓reduceIte] at hr
      case IntegerLiteral j =>
        by_cases hij : i = j
        · subst hij; simp [pureLiteralTy, er_ok_bne_err] at hr ⊢; exact hr.symm
        · simp [hij, er_err_bne_err] at hr; exact absurd hr.symm hne
      all_goals exact absurd hr.symm hne
  | BooleanLiteral b =>
    refine ⟨rfl, by unfold TySafe; trivial, by dsimp [pureLiteralTy]; rw [noBagKeyTy], ?_, ?_⟩
    · rw [checkR0Expr.eq_2]; simp [pureLiteralTy, checkR0Core, er_ok_bne_err]
    · intro r hr hne
      rw [checkMatchExprWith.eq_2, hbag] at hr
      simp only [er_err_bne_err, Bool.false_eq_true, ↓reduceIte] at hr
      cases e1 <;> simp only [checkMatchCore, hops, er_err_bne_err, Bool.false_eq_true, ↓reduceIte] at hr
      case BooleanLiteral b' =>
        by_cases hbb : b = b'
        · subst hbb; simp [pureLiteralTy, er_ok_bne_err] at hr ⊢; exact hr.symm
        · simp [hbb, er_err_bne_err] at hr; exact absurd hr.symm hne
      all_goals exact absurd hr.symm hne
  | UnitLiteral =>
    refine ⟨rfl, by unfold TySafe; trivial, by dsimp [pureLiteralTy]; rw [noBagKeyTy], ?_, ?_⟩
    · rw [checkR0Expr.eq_2]; simp [pureLiteralTy, checkR0Core, er_ok_bne_err]
    · intro r hr hne
      rw [checkMatchExprWith.eq_2, hbag] at hr
      simp only [er_err_bne_err, Bool.false_eq_true, ↓reduceIte] at hr
      cases e1 <;> simp only [checkMatchCore, hops, er_ok_bne_err, er_err_bne_err, Bool.false_eq_true, ↓reduceIte] at hr
      case UnitLiteral => exact ⟨rfl, hr.symm⟩
      all_goals exact absurd hr.symm hne
  | RoundNearestTiesToEven =>
    refine ⟨rfl, by unfold TySafe; trivial, by dsimp [pureLiteralTy]; rw [noBagKeyTy], ?_, ?_⟩
    · rw [checkR0Expr.eq_2]; simp [pureLiteralTy, checkR0Core, er_ok_bne_err]
    · intro r hr hne
      rw [checkMatchExprWith.eq_2, hbag] at hr
      simp only [er_err_bne_err, Bool.false_eq_true, ↓reduceIte] at hr
      cases e1 <;> simp only [checkMatchCore, hops, er_ok_bne_err, er_err_bne_err, Bool.false_eq_true, ↓reduceIte] at hr
      case RoundNearestTiesToEven => exact ⟨rfl, hr.symm⟩
      all_goals exact absurd hr.symm hne
  | RoundNearestTiesToAway =>
    refine ⟨rfl, by unfold TySafe; trivial, by dsimp [pureLiteralTy]; rw [noBagKeyTy], ?_, ?_⟩
    · rw [checkR0Expr.eq_2]; simp [pureLiteralTy, checkR0Core, er_ok_bne_err]
    · intro r hr hne
      rw [checkMatchExprWith.eq_2, hbag] at hr
      simp only [er_err_bne_err, Bool.false_eq_true, ↓reduceIte] at hr
      cases e1 <;> simp only [checkMatchCore, hops, er_ok_bne_err, er_err_bne_err, Bool.false_eq_true, ↓reduceIte] at hr
      case RoundNearestTiesToAway => exact ⟨rfl, hr.symm⟩
      all_goals exact absurd hr.symm hne
  | RoundTowardPositive =>
    refine ⟨rfl, by unfold TySafe; trivial, by dsimp [pureLiteralTy]; rw [noBagKeyTy], ?_, ?_⟩
    · rw [checkR0Expr.eq_2]; simp [pureLiteralTy, checkR0Core, er_ok_bne_err]
    · intro r hr hne
      rw [checkMatchExprWith.eq_2, hbag] at hr
      simp only [er_err_bne_err, Bool.false_eq_true, ↓reduceIte] at hr
      cases e1 <;> simp only [checkMatchCore, hops, er_ok_bne_err, er_err_bne_err, Bool.false_eq_true, ↓reduceIte] at hr
      case RoundTowardPositive => exact ⟨rfl, hr.symm⟩
      all_goals exact absurd hr.symm hne
  | RoundTowardNegative =>
    refine ⟨rfl, by unfold TySafe; trivial, by dsimp [pureLiteralTy]; rw [noBagKeyTy], ?_, ?_⟩
    · rw [checkR0Expr.eq_2]; simp [pureLiteralTy, checkR0Core, er_ok_bne_err]
    · intro r hr hne
      rw [checkMatchExprWith.eq_2, hbag] at hr
      simp only [er_err_bne_err, Bool.false_eq_true, ↓reduceIte] at hr
      cases e1 <;> simp only [checkMatchCore, hops, er_ok_bne_err, er_err_bne_err, Bool.false_eq_true, ↓reduceIte] at hr
      case RoundTowardNegative => exact ⟨rfl, hr.symm⟩
      all_goals exact absurd hr.symm hne
  | RoundTowardZero =>
    refine ⟨rfl, by unfold TySafe; trivial, by dsimp [pureLiteralTy]; rw [noBagKeyTy], ?_, ?_⟩
    · rw [checkR0Expr.eq_2]; simp [pureLiteralTy, checkR0Core, er_ok_bne_err]
    · intro r hr hne
      rw [checkMatchExprWith.eq_2, hbag] at hr
      simp only [er_err_bne_err, Bool.false_eq_true, ↓reduceIte] at hr
      cases e1 <;> simp only [checkMatchCore, hops, er_ok_bne_err, er_err_bne_err, Bool.false_eq_true, ↓reduceIte] at hr
      case RoundTowardZero => exact ⟨rfl, hr.symm⟩
      all_goals exact absurd hr.symm hne
  | CharLiteral c =>
    simp only [isPureLiteral, decide_eq_true_eq] at hk
    refine ⟨rfl, by unfold TySafe; trivial, by dsimp [pureLiteralTy]; rw [noBagKeyTy], ?_, ?_⟩
    · rw [checkR0Expr.eq_2]; simp [pureLiteralTy, checkR0Core, hk, er_ok_bne_err]
    · intro r hr hne
      rw [checkMatchExprWith.eq_2, hbag] at hr
      simp only [er_err_bne_err, Bool.false_eq_true, ↓reduceIte] at hr
      cases e1 <;> simp only [checkMatchCore, hops, er_err_bne_err, Bool.false_eq_true, ↓reduceIte] at hr
      case CharLiteral c' =>
        by_cases hcc : c = c'
        · subst hcc; simp [pureLiteralTy, hk, er_ok_bne_err] at hr ⊢; exact hr.symm
        · simp [hcc, er_err_bne_err] at hr; exact absurd hr.symm hne
      all_goals exact absurd hr.symm hne
  | FractionLiteral num den =>
    refine ⟨rfl, by unfold TySafe; trivial, by dsimp [pureLiteralTy]; rw [noBagKeyTy], ?_, ?_⟩
    · rw [checkR0Expr.eq_2]; simp [pureLiteralTy, checkR0Core, er_ok_bne_err]
    · intro r hr hne
      rw [checkMatchExprWith.eq_2, hbag] at hr
      simp only [er_err_bne_err, Bool.false_eq_true, ↓reduceIte] at hr
      cases e1 <;> simp only [checkMatchCore, hops, er_err_bne_err, Bool.false_eq_true, ↓reduceIte] at hr
      case FractionLiteral num' den' =>
        by_cases heq : num = num' ∧ den = den'
        · rcases heq with ⟨rfl, rfl⟩; simp [pureLiteralTy, er_ok_bne_err] at hr ⊢; exact hr.symm
        · simp [heq, er_err_bne_err] at hr; exact absurd hr.symm hne
      all_goals exact absurd hr.symm hne
  | BVLiteral s w x =>
    simp only [isPureLiteral, decide_eq_true_eq] at hk
    refine ⟨rfl, by unfold TySafe; exact hk.1, by dsimp [pureLiteralTy]; rw [noBagKeyTy]; simp [hk.1], ?_, ?_⟩
    · rw [checkR0Expr.eq_2]; simp [pureLiteralTy, checkR0Core, hk, er_ok_bne_err]
    · intro r hr hne
      rw [checkMatchExprWith.eq_2, hbag] at hr
      simp only [er_err_bne_err, Bool.false_eq_true, ↓reduceIte] at hr
      cases e1 <;> simp only [checkMatchCore, hops, er_err_bne_err, Bool.false_eq_true, ↓reduceIte] at hr
      case BVLiteral s' w' x' =>
        by_cases heq : s = s' ∧ w = w' ∧ x = x'
        · rcases heq with ⟨rfl, rfl, rfl⟩; simp [pureLiteralTy, hk, er_ok_bne_err] at hr ⊢; exact hr.symm
        · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr
          have hneg : ¬((((s = s' ∧ w = w') ∧ x = x') ∧ 0 < w ∧ 0 ≤ x ∧ x < pow2 w)) := by
            intro hbad; exact heq ⟨hbad.1.1.1, hbad.1.1.2, hbad.1.2⟩
          simp only [hneg, er_err_bne_err, Bool.false_eq_true, ↓reduceIte] at hr
          exact absurd hr.symm hne
      all_goals exact absurd hr.symm hne
  | FPLiteral fe fs x =>
    simp only [isPureLiteral, Bool.and_eq_true, decide_eq_true_eq] at hk
    refine ⟨rfl, by unfold TySafe; exact hk.1, by dsimp [pureLiteralTy]; rw [noBagKeyTy]; simp only [decide_eq_true_eq]; omega, ?_, ?_⟩
    · rw [checkR0Expr.eq_2]
      simp only [pureLiteralTy, checkR0Core, Bool.and_eq_true, decide_eq_true_eq]
      have hcond : ((1 ≤ fe ∧ 2 ≤ fs) ∧ 0 ≤ fp_canonical fe fs x ∧
          fp_canonical fe fs x < pow2 (fe + fs) ∧
          fp_canonical fe fs x = fp_canonical fe fs (fp_canonical fe fs x)) = True := eq_true hk
      simp only [hcond, er_ok_bne_err, ↓reduceIte]
    · intro r hr hne
      rw [checkMatchExprWith.eq_2, hbag] at hr
      simp only [er_err_bne_err, Bool.false_eq_true, ↓reduceIte] at hr
      cases e1 <;> simp only [checkMatchCore, hops, er_err_bne_err, Bool.false_eq_true, ↓reduceIte] at hr
      case FPLiteral fe' fs' x' =>
        by_cases heq : fe = fe' ∧ fs = fs' ∧ x = x'
        · rcases heq with ⟨rfl, rfl, rfl⟩
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr
          have hcond : ((((True ∧ True) ∧ True) ∧ 1 ≤ fe ∧ 2 ≤ fs) ∧
              0 ≤ fp_canonical fe fs x ∧ fp_canonical fe fs x < pow2 (fe + fs) ∧
              fp_canonical fe fs x = fp_canonical fe fs (fp_canonical fe fs x)) = True :=
            eq_true ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, hk.1⟩, hk.2⟩
          simp only [hcond, er_ok_bne_err, ↓reduceIte] at hr
          exact ⟨rfl, hr.symm⟩
        · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr
          have hneg : ¬(((((fe = fe' ∧ fs = fs') ∧ x = x') ∧ 1 ≤ fe ∧ 2 ≤ fs) ∧
              0 ≤ fp_canonical fe fs x ∧ fp_canonical fe fs x < pow2 (fe + fs) ∧
              fp_canonical fe fs x = fp_canonical fe fs (fp_canonical fe fs x))) := by
            intro hbad; exact heq ⟨hbad.1.1.1.1, hbad.1.1.1.2, hbad.1.1.2⟩
          simp only [hneg, er_err_bne_err, Bool.false_eq_true, ↓reduceIte] at hr
          exact absurd hr.symm hne
      all_goals exact absurd hr.symm hne
  | StringLiteral cs =>
    simp only [isPureLiteral] at hk
    refine ⟨rfl, by unfold TySafe; trivial, by dsimp [pureLiteralTy]; rw [noBagKeyTy], ?_, ?_⟩
    · rw [checkR0Expr.eq_2]; simp [pureLiteralTy, checkR0Core, hk, er_ok_bne_err]
    · intro r hr hne
      rw [checkMatchExprWith.eq_2, hbag] at hr
      simp only [er_err_bne_err, Bool.false_eq_true, ↓reduceIte] at hr
      cases e1 <;> simp only [checkMatchCore, hops, er_err_bne_err, Bool.false_eq_true, ↓reduceIte] at hr
      case StringLiteral cs' =>
        by_cases hcs : cs = cs'
        · subst hcs; simp [pureLiteralTy, hk, er_ok_bne_err] at hr ⊢; exact hr.symm
        · simp [hcs, er_err_bne_err] at hr; exact absurd hr.symm hne
      all_goals exact absurd hr.symm hne
  | _ => simp [isPureLiteral] at hk

lemma isPureLiteral_eval {O : Oracle} {N : BagNames} {inv bi eq b1 b2 : Semantics.Id}
    {R0 Re : InputRead} (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    {ctx : MatchCtx} {tparamsOpt : Option (List Semantics.Id)} {n : Nat}
    {env : List (Semantics.Id × Ty)} {k e1 : Expr} (hk : isPureLiteral k = true)
    (hks : ctx.keySorts = hG.keySorts := by rw [hG.hctx]) :
    ∃ T v,
      (∀ P g fuel envS, eval O P g fuel envS k = .Ok v) ∧
      erase T = T ∧
      TySafe hG T ∧
      noBagKeyTy (lookupSortKey ctx.keySorts) T = true ∧
      checkR0Expr ctx tparamsOpt (n + 1) env k = .ok T ∧
      (∀ r, checkMatchExprWith ctx tparamsOpt (n + 1) env k e1 false = r → r ≠ .err → e1 = k ∧ r = .ok T) ∧
      GenValRel O hG T v v := by
  obtain ⟨hTer, hTs, hnk, hr0, hcm⟩ :=
    isPureLiteral_syntax hG (ctx := ctx) (tparamsOpt := tparamsOpt) (n := n) (env := env) (e1 := e1) hk hks
  cases k with
  | IntegerLiteral i => exact ⟨_, .IntV i, fun P g f envS => by rw [eval], hTer, hTs, hnk, hr0, hcm, by unfold GenValRel; rfl⟩
  | BooleanLiteral b => exact ⟨_, .BoolV b, fun P g f envS => by rw [eval], hTer, hTs, hnk, hr0, hcm, by unfold GenValRel; rfl⟩
  | UnitLiteral => exact ⟨_, .UnitV, fun P g f envS => by rw [eval], hTer, hTs, hnk, hr0, hcm, by unfold GenValRel; trivial⟩
  | RoundNearestTiesToEven => exact ⟨_, .RoundingModeV .RNE, fun P g f envS => by rw [eval], hTer, hTs, hnk, hr0, hcm, by unfold GenValRel; rfl⟩
  | RoundNearestTiesToAway => exact ⟨_, .RoundingModeV .RNA, fun P g f envS => by rw [eval], hTer, hTs, hnk, hr0, hcm, by unfold GenValRel; rfl⟩
  | RoundTowardPositive => exact ⟨_, .RoundingModeV .RTP, fun P g f envS => by rw [eval], hTer, hTs, hnk, hr0, hcm, by unfold GenValRel; rfl⟩
  | RoundTowardNegative => exact ⟨_, .RoundingModeV .RTN, fun P g f envS => by rw [eval], hTer, hTs, hnk, hr0, hcm, by unfold GenValRel; rfl⟩
  | RoundTowardZero => exact ⟨_, .RoundingModeV .RTZ, fun P g f envS => by rw [eval], hTer, hTs, hnk, hr0, hcm, by unfold GenValRel; rfl⟩
  | CharLiteral c =>
    simp only [isPureLiteral, decide_eq_true_eq] at hk
    exact ⟨_, .CharV c, fun P g f envS => by rw [eval], hTer, hTs, hnk, hr0, hcm, by unfold GenValRel; exact ⟨hk, rfl⟩⟩
  | FractionLiteral num den =>
    simp only [isPureLiteral, decide_eq_true_eq] at hk
    obtain ⟨n', d', hreal, hd', hg'⟩ := real_norm_of_ne_zero (n := num) (d := den) hk
    exact ⟨_, .RealV n' d', fun P g f envS => by rw [eval]; exact hreal, hTer, hTs, hnk, hr0, hcm, by unfold GenValRel; exact ⟨⟨hd', hg'⟩, rfl, rfl⟩⟩
  | BVLiteral s w x =>
    simp only [isPureLiteral, decide_eq_true_eq] at hk
    exact ⟨_, .BVV s w x, fun P g f envS => by rw [eval], hTer, hTs, hnk, hr0, hcm, by unfold GenValRel; exact ⟨rfl, rfl, rfl, rfl, hk, rfl⟩⟩
  | FPLiteral fe fs x =>
    simp only [isPureLiteral, Bool.and_eq_true, decide_eq_true_eq] at hk
    exact ⟨_, .FPV fe fs (fp_canonical fe fs x), fun P g f envS => by rw [eval], hTer, hTs, hnk, hr0, hcm,
      by unfold GenValRel; exact ⟨rfl, rfl, rfl, rfl, ⟨by omega, hk.2.1, hk.2.2.1, hk.2.2.2⟩, rfl⟩⟩
  | StringLiteral cs =>
    simp only [isPureLiteral] at hk
    exact ⟨_, .StringV cs, fun P g f envS => by rw [eval], hTer, hTs, hnk, hr0, hcm,
      by unfold GenValRel; exact ⟨valid_chars_of_validCharsG hk, rfl⟩⟩
  | _ => simp [isPureLiteral] at hk

lemma isVarOrPureLit_checkMatch_ne_err {N : BagNames} {inv bi eq b1 b2 : Semantics.Id}
    {R0 Re : InputRead} {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {ck cfo : List Semantics.Id} {tparamsOpt : Option (List Semantics.Id)}
    {n : Nat} {env : List (Semantics.Id × Ty)} {k k1 : Expr} {r : ERes}
    (hvp : isVarOrPureLit env k = true)
    (hcm : checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt (n + 1) env k k1 false = r)
    (hne : r ≠ .err) :
    k1 = k ∧ ∃ T, r = .ok T ∧
      (∀ x, k = .Variable x → List.lookup x env = some T) ∧
      (isPureLiteral k = true → erase T = T ∧ noBagKeyTy (lookupSortKey hG.keySorts) T = true) := by
  by_cases hv : ∃ x, k = .Variable x
  · rcases hv with ⟨x, rfl⟩
    simp only [isVarOrPureLit, Option.isSome_iff_exists] at hvp
    obtain ⟨T, hlk⟩ := hvp
    rw [checkMatchExprWith.eq_2, checkMatchBag_var_err] at hcm
    simp only [er_err_bne_err, Bool.false_eq_true, ↓reduceIte] at hcm
    cases k1 <;> simp only [checkMatchCore, checkMatchOps_var_err, er_err_bne_err, Bool.false_eq_true, ↓reduceIte] at hcm
    case Variable y =>
      by_cases hxy : x = y
      · subst hxy; simp [hlk, er_ok_bne_err] at hcm
        refine ⟨rfl, T, hcm.symm, fun z hz => by cases hz; exact hlk, fun hp => by simp [isPureLiteral] at hp⟩
      · simp [hxy, er_err_bne_err] at hcm; exact absurd hcm.symm hne
    all_goals exact absurd hcm.symm hne
  · have hk : isPureLiteral k = true := by
      cases k with
      | Variable x => exact False.elim (hv ⟨x, rfl⟩)
      | _ => simpa [isVarOrPureLit] using hvp
    have hks : (ctxWith hG ck cfo).keySorts = hG.keySorts := by simp [ctxWith]; rw [hG.hctx]
    obtain ⟨hTer, _, hnk, _, hcm_spec⟩ :=
      isPureLiteral_syntax hG (ctx := ctxWith hG ck cfo) (tparamsOpt := tparamsOpt) (n := n) (env := env) (e1 := k1) hk hks
    rw [hks] at hnk
    obtain ⟨hk1, hr⟩ := hcm_spec r hcm hne
    exact ⟨hk1, pureLiteralTy k, hr, fun x hx => by subst hx; simp [isPureLiteral] at hk, fun _ => ⟨hTer, hnk⟩⟩

lemma isVarOrPureLit_checkR0_ne_err {N : BagNames} {inv bi eq b1 b2 : Semantics.Id}
    {R0 Re : InputRead} {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {ck cfo : List Semantics.Id} {tparamsOpt : Option (List Semantics.Id)}
    {n : Nat} {env : List (Semantics.Id × Ty)} {k : Expr} {r : ERes}
    (hvp : isVarOrPureLit env k = true)
    (hr0 : checkR0Expr (ctxWith hG ck cfo) tparamsOpt (n + 1) env k = r)
    (_hne : r ≠ .err) :
    ∃ T, r = .ok T ∧
      (∀ x, k = .Variable x → List.lookup x env = some T) ∧
      (isPureLiteral k = true → erase T = T ∧ noBagKeyTy (lookupSortKey hG.keySorts) T = true) := by
  by_cases hv : ∃ x, k = .Variable x
  · rcases hv with ⟨x, rfl⟩
    simp only [isVarOrPureLit, Option.isSome_iff_exists] at hvp
    obtain ⟨T, hlk⟩ := hvp
    rw [checkR0Expr.eq_2] at hr0
    simp [checkR0Core, hlk, er_ok_bne_err] at hr0
    exact ⟨T, hr0.symm, fun z hz => by cases hz; exact hlk, fun hp => by simp [isPureLiteral] at hp⟩
  · have hk : isPureLiteral k = true := by
      cases k with
      | Variable x => exact False.elim (hv ⟨x, rfl⟩)
      | _ => simpa [isVarOrPureLit] using hvp
    have hks : (ctxWith hG ck cfo).keySorts = hG.keySorts := by simp [ctxWith]; rw [hG.hctx]
    obtain ⟨hTer, _, hnk, hr0_lit, _⟩ :=
      isPureLiteral_syntax hG (ctx := ctxWith hG ck cfo) (tparamsOpt := tparamsOpt) (n := n) (env := env) (e1 := k) hk hks
    rw [hks] at hnk
    rw [← hr0, hr0_lit]
    exact ⟨pureLiteralTy k, rfl, fun x hx => by subst hx; simp [isPureLiteral] at hk, fun _ => ⟨hTer, hnk⟩⟩

end PureLit

section FiniteBag

open Inox.Bags

private lemma bag_set_nil_eq (O : Oracle) (P : Program) (fuel : Int) (v : Value) (n : Int) :
    bag_set O P fuel [] v n = .Ok (if 0 < n then [.BagEntry v n] else []) := by
  rw [bag_set, bag_remove.eq_1]
  simp only
  split <;> rfl

private lemma finiteBagBackwardSafe_tail {vars : List (Id × Ty)} {p : ExprPair}
    {rest : List ExprPair} (h : finiteBagBackwardSafe vars (p :: rest) = true) :
    finiteBagBackwardSafe vars rest = true := by
  cases rest with
  | nil => rfl
  | cons p2 rest2 =>
    simp only [finiteBagBackwardSafe, List.all_cons, Bool.and_eq_true] at h
    rcases h with ⟨_, hp2, hrest2⟩
    cases rest2 with
    | nil =>
      rcases p2 with ⟨k2, c2⟩
      simp only at hp2
      cases c2 with
      | IntegerLiteral i => simp [finiteBagBackwardSafe, (Bool.and_eq_true_iff.mp hp2).1]
      | _ => simp [finiteBagBackwardSafe, hp2]
    | cons p3 rest3 =>
      simpa [finiteBagBackwardSafe, hp2] using hrest2

private lemma finiteBagBackwardSafe_all_varOrPureLit {vars : List (Id × Ty)}
    {p1 p2 : ExprPair} {rest : List ExprPair}
    (h : finiteBagBackwardSafe vars (p1 :: p2 :: rest) = true) :
    ∀ p ∈ (p1 :: p2 :: rest), isVarOrPureLit vars p.1 = true ∧ isVarOrPureLit vars p.2 = true := by
  simp only [finiteBagBackwardSafe, List.all_eq_true] at h
  intro ⟨k, c⟩ hm
  exact Bool.and_eq_true_iff.mp (h ⟨k, c⟩ hm)

private lemma occurs_free_pair_fst {x : Id} {p : ExprPair} {ps : List ExprPair} {base : Ty}
    (hm : p ∈ ps) (hf : occurs_free x p.1 = true) :
    occurs_free x (Expr.FiniteBag ps base) = true := by
  suffices h : occurs_free_entries x ps = true by
    rw [occurs_free.eq_def]
    simp [h]
  induction ps with
  | nil => cases hm
  | cons q qs ih =>
    rcases List.mem_cons.1 hm with rfl | hm'
    · cases p; rw [occurs_free_entries.eq_2]; simp [hf]
    · cases q; rw [occurs_free_entries.eq_2]; simp [ih hm']

private lemma occurs_free_pair_snd {x : Id} {p : ExprPair} {ps : List ExprPair} {base : Ty}
    (hm : p ∈ ps) (hf : occurs_free x p.2 = true) :
    occurs_free x (Expr.FiniteBag ps base) = true := by
  suffices h : occurs_free_entries x ps = true by
    rw [occurs_free.eq_def]
    simp [h]
  induction ps with
  | nil => cases hm
  | cons q qs ih =>
    rcases List.mem_cons.1 hm with rfl | hm'
    · cases p; rw [occurs_free_entries.eq_2]; simp [hf]
    · cases q; rw [occurs_free_entries.eq_2]; simp [ih hm']

private lemma occurs_free_extractOrBranch {x : Id} {cond br : Expr}
    (hm : br ∈ extractOrBranch cond) (hf : occurs_free x br = true) :
    occurs_free x cond = true := by
  cases cond with
  | Or bs =>
    simp only [extractOrBranch] at hm
    rw [occurs_free.eq_def]
    induction bs with
    | nil => cases hm
    | cons b bs' ih =>
      rcases List.mem_cons.1 hm with rfl | hm'
      · simp [occurs_free_exprs, hf]
      · simp [occurs_free_exprs, ih hm']
  | _ =>
    simp only [extractOrBranch, List.mem_singleton] at hm
    subst hm; exact hf

private lemma eval_or_true_iff {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int} {env : Env}
    (bs : List Expr) (hAll : ∀ b ∈ bs, ∃ r : Bool, eval O P false fuel env b = .Ok (.BoolV r)) :
    (∃ b ∈ bs, eval O P false fuel env b = .Ok (.BoolV true)) ↔
      eval_or O P false fuel env bs = .Ok (.BoolV true) := by
  induction bs with
  | nil =>
    simp [eval_or]
  | cons b rest ih =>
    obtain ⟨rb, hrb⟩ := hAll b (List.mem_cons_self)
    have hbool : eval_bool O P false fuel env b = .Ok rb := by simp [eval_bool, hrb]
    rw [eval_or, hbool]
    cases rb with
    | true =>
      simp
      exact .inl hrb
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have ih' := ih (fun x hx => hAll x (List.mem_cons_of_mem _ hx))
      constructor
      · rintro ⟨x, hx, hxt⟩
        rcases List.mem_cons.1 hx with rfl | hx'
        · rw [hrb] at hxt; cases hxt
        · exact ih'.1 ⟨x, hx', hxt⟩
      · intro hor
        obtain ⟨x, hx, hxt⟩ := ih'.2 hor
        exact ⟨x, List.mem_cons_of_mem _ hx, hxt⟩

private lemma eval_or_false_all {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    (bs : List Expr) (h : eval_or O P false fuel env bs = .Ok (.BoolV false)) :
    ∀ b ∈ bs, eval O P false fuel env b = .Ok (.BoolV false) := by
  induction bs with
  | nil => intro b hb; cases hb
  | cons b rest ih =>
    rw [eval_or] at h
    cases hb_res : eval_bool O P false fuel env b with
    | Ok rb =>
      rw [hb_res] at h
      cases rb with
      | true => simp at h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx'
        · rw [eval_bool] at hb_res
          cases hbe : eval O P false fuel env x with
          | Ok v =>
            rw [hbe] at hb_res
            cases v <;> simp at hb_res
            subst hb_res; rfl
          | Stuck => rw [hbe] at hb_res; cases hb_res
          | OutOfFuel => rw [hbe] at hb_res; cases hb_res
        · exact ih h x hx'
    | Stuck => rw [hb_res] at h; cases h
    | OutOfFuel => rw [hb_res] at h; cases h

private lemma eval_or_branch_true {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    (bs : List Expr) (h : eval_or O P false fuel env bs = .Ok (.BoolV true)) :
    ∃ b ∈ bs, eval O P false fuel env b = .Ok (.BoolV true) := by
  induction bs with
  | nil => rw [eval_or] at h; cases h
  | cons b rest ih =>
    rw [eval_or] at h
    cases hb_res : eval_bool O P false fuel env b with
    | Ok rb =>
      rw [hb_res] at h
      cases rb with
      | true =>
        refine ⟨b, List.mem_cons_self, ?_⟩
        rw [eval_bool] at hb_res
        cases hbe : eval O P false fuel env b with
        | Ok v =>
          rw [hbe] at hb_res
          cases v <;> simp at hb_res
          subst hb_res; rfl
        | Stuck => rw [hbe] at hb_res; cases hb_res
        | OutOfFuel => rw [hbe] at hb_res; cases hb_res
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨x, hx, hxt⟩ := ih h
        exact ⟨x, List.mem_cons_of_mem _ hx, hxt⟩
    | Stuck => rw [hb_res] at h; cases h
    | OutOfFuel => rw [hb_res] at h; cases h

private lemma eval_cond_branches_true_iff {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int}
    {env : Env} (cond : Expr)
    (hAll : ∀ b ∈ extractOrBranch cond, ∃ r : Bool, eval O P false fuel env b = .Ok (.BoolV r)) :
    (∃ b ∈ extractOrBranch cond, eval O P false fuel env b = .Ok (.BoolV true)) ↔
      eval O P false fuel env cond = .Ok (.BoolV true) := by
  cases cond with
  | Or bs =>
    simp only [extractOrBranch]
    rw [eval]
    exact eval_or_true_iff hO bs hAll
  | _ =>
    simp only [extractOrBranch, List.mem_singleton]
    constructor
    · rintro ⟨b, rfl, hb⟩; exact hb
    · intro h; exact ⟨_, rfl, h⟩

private lemma eval_cond_branches_false_all {O : Oracle} {P : Program} {fuel : Int}
    {env : Env} (cond : Expr) (h : eval O P false fuel env cond = .Ok (.BoolV false)) :
    ∀ b ∈ extractOrBranch cond, eval O P false fuel env b = .Ok (.BoolV false) := by
  cases cond with
  | Or bs =>
    simp only [extractOrBranch]
    rw [eval] at h
    exact eval_or_false_all bs h
  | _ =>
    simp only [extractOrBranch, List.mem_singleton]
    rintro b rfl; exact h

private lemma eval_cond_branch_true {O : Oracle} {P : Program} {fuel : Int}
    {env : Env} (cond : Expr) (h : eval O P false fuel env cond = .Ok (.BoolV true)) :
    ∃ b ∈ extractOrBranch cond, eval O P false fuel env b = .Ok (.BoolV true) := by
  cases cond with
  | Or bs =>
    simp only [extractOrBranch]
    rw [eval] at h
    exact eval_or_branch_true bs h
  | _ =>
    simp only [extractOrBranch, List.mem_singleton]
    exact ⟨_, rfl, h⟩

private lemma eval_varOrPureLit_R0 {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {tparamsOpt : Option (List Id)} {rk rfo ck cfo : List Id} {n : Nat}
    {env : List (Id × Ty)} {e0 e1 k0 : Expr} {env0 env1 : Env} {r : ERes}
    (hEnv : GenEnvRelFor O hG tparamsOpt rk rfo env e0 e1 env0 env1)
    (hk : isVarOrPureLit env k0 = true)
    (hof0 : ∀ x, k0 = .Variable x → occurs_free x e0 = true)
    (hr : checkR0Expr (ctxWith hG ck cfo) tparamsOpt n env k0 = r)
    (hne : r ≠ .err) :
    ∃ T v0, r = .ok T ∧ (∀ fuel : Int, eval O R0.program false fuel env0 k0 = .Ok v0) := by
  cases n with
  | zero => rw [checkR0Expr.eq_1] at hr; exact absurd hr.symm hne
  | succ m =>
    obtain ⟨T, rfl, hvar, hlit⟩ := isVarOrPureLit_checkR0_ne_err hk hr hne
    by_cases hvar_k : ∃ x, k0 = .Variable x
    · rcases hvar_k with ⟨x, rfl⟩
      have hx_lk := hvar x rfl
      have hfv0 := hof0 x rfl
      have hfree := hEnv.2.2.2.2.2.2 x T hx_lk
      obtain ⟨v0, hv0, _⟩ := hfree.1 hfv0
      exact ⟨T, v0, rfl, fun fuel => by rw [eval]; exact hv0⟩
    · have hkp : isPureLiteral k0 = true := by
        cases k0 with
        | Variable x => exact absurd ⟨x, rfl⟩ hvar_k
        | _ => simpa [isVarOrPureLit] using hk
      have hks : (ctxWith hG ck cfo).keySorts = hG.keySorts := by simp [ctxWith]; rw [hG.hctx]
      obtain ⟨Tp, vp, heval, _, _, _, hr0, _, _⟩ :=
        isPureLiteral_eval hG (ctx := ctxWith hG ck cfo) (tparamsOpt := tparamsOpt) (n := m) (env := env) (e1 := .UnitLiteral) hkp hks
      rw [hr0] at hr
      cases hr
      exact ⟨T, vp, rfl, fun fuel => heval R0.program false fuel env0⟩

private lemma eval_varOrPureLit {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {tparamsOpt : Option (List Id)} {rk rfo ck cfo : List Id} {n : Nat}
    {env : List (Id × Ty)} {e0 e1 k0 k1 : Expr} {env0 env1 : Env} {r : ERes}
    (hEnv : GenEnvRelFor O hG tparamsOpt rk rfo env e0 e1 env0 env1)
    (hk : isVarOrPureLit env k0 = true)
    (hof0 : ∀ x, k0 = .Variable x → occurs_free x e0 = true)
    (hof1 : ∀ x, k0 = .Variable x → occurs_free x e1 = true)
    (hm : checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env k0 k1 false = r)
    (hne : r ≠ .err) :
    ∃ T v0 v1, r = .ok T ∧ k1 = k0 ∧
      (∀ fuel : Int, eval O R0.program false fuel env0 k0 = .Ok v0) ∧
      (∀ fuel : Int, eval O Re.program false fuel env1 k1 = .Ok v1) ∧
      GenValRel O hG (erase (O.resolve (env_types env0) T)) v0 v1 := by
  cases n with
  | zero => rw [checkMatchExprWith.eq_1] at hm; exact absurd hm.symm hne
  | succ m =>
    obtain ⟨hk_eq, T, rfl, hvar, _⟩ := isVarOrPureLit_checkMatch_ne_err hk hm hne
    subst hk_eq
    by_cases hvar_k : ∃ x, k1 = .Variable x
    · rcases hvar_k with ⟨x, rfl⟩
      have hx_lk := hvar x rfl
      have hfree := hEnv.2.2.2.2.2.2 x T hx_lk
      obtain ⟨v0, hv0, hv1_fn⟩ := hfree.1 (hof0 x rfl)
      obtain ⟨v1, hv1, hrel⟩ := hv1_fn (hof1 x rfl)
      exact ⟨T, v0, v1, rfl, rfl, fun fuel => by rw [eval]; exact hv0,
        fun fuel => by rw [eval]; exact hv1, hrel⟩
    · have hkp : isPureLiteral k1 = true := by
        cases k1 with
        | Variable x => exact absurd ⟨x, rfl⟩ hvar_k
        | _ => simpa [isVarOrPureLit] using hk
      have hks : (ctxWith hG ck cfo).keySorts = hG.keySorts := by simp [ctxWith]; rw [hG.hctx]
      obtain ⟨_, _, _, hr0_syn, _⟩ :=
        isPureLiteral_syntax hG (ctx := ctxWith hG ck cfo) (tparamsOpt := tparamsOpt) (n := m) (env := env) (e1 := k1) hkp hks
      obtain ⟨Tp, vp, heval, _, _, _, hr0_ev, hm_lit, hrel⟩ :=
        isPureLiteral_eval hG (ctx := ctxWith hG ck cfo) (tparamsOpt := tparamsOpt) (n := m) (env := env) (e1 := k1) hkp hks
      obtain ⟨_, hreq⟩ := hm_lit _ hm hne
      cases hreq
      rw [hr0_syn] at hr0_ev
      cases hr0_ev
      have hres_eq : erase (O.resolve (env_types env0) (pureLiteralTy k1)) = pureLiteralTy k1 := by
        cases k1 <;> simp [isPureLiteral] at hkp <;> simp [pureLiteralTy, hO.resolve, erase]
      exact ⟨pureLiteralTy k1, vp, vp, rfl, rfl,
        fun fuel => heval R0.program false fuel env0,
        fun fuel => heval Re.program false fuel env1, by rw [hres_eq]; exact hrel⟩

private lemma eval_varOrPureLit_R0_of_checkMatch {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {tparamsOpt : Option (List Id)} {rk rfo ck cfo : List Id} {n : Nat}
    {env : List (Id × Ty)} {e0 e1 k0 k1 : Expr} {env0 env1 : Env} {r : ERes}
    (hEnv : GenEnvRelFor O hG tparamsOpt rk rfo env e0 e1 env0 env1)
    (hk : isVarOrPureLit env k0 = true)
    (hof0 : ∀ x, k0 = .Variable x → occurs_free x e0 = true)
    (hm : checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env k0 k1 false = r)
    (hne : r ≠ .err) :
    ∃ T v0, r = .ok T ∧ k1 = k0 ∧ (∀ fuel : Int, eval O R0.program false fuel env0 k0 = .Ok v0) := by
  cases n with
  | zero => rw [checkMatchExprWith.eq_1] at hm; exact absurd hm.symm hne
  | succ m =>
    obtain ⟨hk_eq, T, rfl, hvar, _⟩ := isVarOrPureLit_checkMatch_ne_err hk hm hne
    subst hk_eq
    by_cases hvar_k : ∃ x, k1 = .Variable x
    · rcases hvar_k with ⟨x, rfl⟩
      have hx_lk := hvar x rfl
      obtain ⟨v0, hv0, _⟩ := (hEnv.2.2.2.2.2.2 x T hx_lk).1 (hof0 x rfl)
      exact ⟨T, v0, rfl, rfl, fun fuel => by rw [eval]; exact hv0⟩
    · have hkp : isPureLiteral k1 = true := by
        cases k1 with
        | Variable x => exact absurd ⟨x, rfl⟩ hvar_k
        | _ => simpa [isVarOrPureLit] using hk
      have hks : (ctxWith hG ck cfo).keySorts = hG.keySorts := by simp [ctxWith]; rw [hG.hctx]
      obtain ⟨Tp, vp, heval, _, _, _, _, hm_lit, _⟩ :=
        isPureLiteral_eval hG (ctx := ctxWith hG ck cfo) (tparamsOpt := tparamsOpt) (n := m) (env := env) (e1 := k1) hkp hks
      obtain ⟨_, hreq⟩ := hm_lit _ hm hne
      cases hreq
      exact ⟨T, vp, rfl, rfl, fun fuel => heval R0.program false fuel env0⟩

private lemma checkElemBranch_not_int {n : Nat} {leafId elemId : Id}
    {checkE : Expr → Expr → ERes} {checkR0 : Expr → ERes} {t' elTy : Ty}
    {k0 c0 elemE : Expr} (hNotInt : ∀ i : Int, c0 ≠ .IntegerLiteral i) :
    checkElemBranch n leafId elemId checkE checkR0 t' elTy k0 c0 elemE =
      match elemE with
      | .IfExpr (.GreaterThan c1 (.IntegerLiteral 0)) (.ADT c [te] [k1, v1]) (.ADT cl [tl] []) =>
        if (c == elemId && cl == leafId && tyEqG (tySize te + tySize t' + 1) te t' &&
            tyEqG (tySize tl + tySize t' + 1) tl t') = true then
          match checkE k0 k1, checkE c0 v1 with
          | .ok kt, .ok .IntegerType =>
            if (tyEqG (tySize kt + tySize elTy + 1) kt elTy &&
                exprEqG (exprSize c1 + exprSize v1 + 1) c1 v1) = true
            then some (some k1) else none
          | .ok kt, .any =>
            if (tyEqG (tySize kt + tySize elTy + 1) kt elTy &&
                exprEqG (exprSize c1 + exprSize v1 + 1) c1 v1) = true
            then some (some k1) else none
          | .any, .ok .IntegerType =>
            if exprEqG (exprSize c1 + exprSize v1 + 1) c1 v1 = true then some (some k1) else none
          | .any, .any =>
            if exprEqG (exprSize c1 + exprSize v1 + 1) c1 v1 = true then some (some k1) else none
          | _, _ => none
        else none
      | _ => none := by
  cases c0 with
  | IntegerLiteral i => exact absurd rfl (hNotInt i)
  | _ => rfl

private lemma checkElemBranch_pos_gt_eval {O : Oracle} (hO : O.Sound)
    {P : Program} {fuel : Int} {env : Env} {v1 : Expr} {cv : Int}
    (hv1 : eval O P false fuel env v1 = .Ok (.IntV cv)) :
    eval O P false fuel env (v1.GreaterThan (.IntegerLiteral 0)) = .Ok (.BoolV (decide (0 < cv))) := by
  rw [eval, hv1, eval]
  simp only [Semantics.arith_lt]

private lemma checkElemBranch_fwd {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {tparamsOpt : Option (List Id)} {rk rfo ck cfo : List Id} {n : Nat}
    {env : List (Id × Ty)} {base0 t1 : Ty} {K0 : Ty} {k0 c0 elemE : Expr}
    {env0 env1 : Env} {mk1 : Option Expr}
    (hK_def : K0 = erase (O.resolve (env_types env0) base0))
    (hK_nb : noBagKeyTy (lookupSortKey hG.keySorts) K0 = true)
    (ht1_enc : erase (O.resolve (env_types env1) t1) = encTy N K0)
    (hcb : checkElemBranch n N.leaf N.elem
        (fun a0 a1 => checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env a0 a1 false)
        (fun a0 => checkR0Expr (ctxWith hG ck cfo) tparamsOpt (n + exprSize a0 + 20) env a0)
        t1 (erase base0) k0 c0 elemE = some mk1)
    {fuel0 : Int} {kv0 : Value} {cv0 : Int}
    (hk0 : eval O R0.program false fuel0 env0 k0 = .Ok kv0)
    (hc0 : eval O R0.program false fuel0 env0 c0 = .Ok (.IntV cv0))
    (hSub_fwd : ∀ (a0 a1 : Expr) (r : ERes), (a0 = k0 ∨ a0 = c0) → sizeOf a1 < sizeOf elemE →
        checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env a0 a1 false = r → r ≠ .err →
        ∀ {v0 : Value}, eval O R0.program false fuel0 env0 a0 = .Ok v0 →
        ∃ T fuel1 v1, r = .ok T ∧ eval O Re.program false fuel1 env1 a1 = .Ok v1 ∧
          GenValRel O hG (erase (O.resolve (env_types env0) T)) v0 v1) :
    ∃ fuel1 ve, 0 < fuel1 ∧ eval O Re.program false fuel1 env1 elemE = .Ok ve ∧
      (0 < cv0 → ∃ k1, mk1 = some k1 ∧ sizeOf k1 < sizeOf elemE ∧
        checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env k0 k1 false ≠ .err ∧
        KeyVal R0.ctors R0.sorts K0 kv0 ∧ KeyVal Re.ctors Re.sorts K0 kv0) ∧
      (∀ k1, mk1 = some k1 → sizeOf k1 < sizeOf elemE ∧
        checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env k0 k1 false ≠ .err ∧
        KeyVal R0.ctors R0.sorts K0 kv0 ∧ KeyVal Re.ctors Re.sorts K0 kv0) ∧
      Canon valEq (KeyVal Re.ctors Re.sorts K0) (if 0 < cv0 then [.BagEntry kv0 cv0] else []) ∧
      Enc O Re.program N (KeyVal Re.ctors Re.sorts K0) valEq
        (if 0 < cv0 then [.BagEntry kv0 cv0] else []) ve := by
  have hdist := (bagsCheck_sound hG.hbags).1
  have hbags := bags_hasBags hG
  have hsort := bags_hasSort hG
  have hKeyEq1 := keyVal_keyEq hO Re.program K0
  change KeyEq O Re.program (KeyVal Re.ctors Re.sorts K0) valEq at hKeyEq1
  have hK_er : erase (O.resolve (env_types env0) (erase base0)) = K0 := by
    rw [erase_resolve_erase hO, hK_def]
  by_cases hInt : ∃ i : Int, c0 = .IntegerLiteral i
  · rcases hInt with ⟨i, rfl⟩
    rw [eval] at hc0
    cases hc0
    by_cases hi : 0 < cv0
    · simp only [checkElemBranch, hi, ↓reduceIte] at hcb
      cases elemE with
      | ADT ce tps args =>
        cases tps with
        | nil => simp at hcb
        | cons te tps_rest =>
          cases tps_rest with
          | cons _ _ => simp at hcb
          | nil =>
            cases args with
            | nil => simp at hcb
            | cons k1 args1 =>
              cases args1 with
              | nil => simp at hcb
              | cons e_j args2 =>
                cases args2 with
                | cons _ _ => simp at hcb
                | nil =>
                  cases e_j with
                  | IntegerLiteral j =>
                    simp only [Bool.and_eq_true, beq_iff_eq] at hcb
                    split at hcb
                    · next hhead =>
                      rcases hhead with ⟨⟨hc_eq, hte⟩, hj⟩
                      subst hc_eq
                      have hte_eq : te = t1 := tyEqG_eq hte
                      subst hte_eq
                      have hne_k : checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env k0 k1 false ≠ .err := by
                        intro hbad; rw [hbad] at hcb; cases hcb
                      have hsz_k : sizeOf k1 < sizeOf (Expr.ADT N.elem [te] [k1, .IntegerLiteral j]) := by simp +arith
                      obtain ⟨Tk, fuelk, kv1, hrk, hvk1, hrelk⟩ := hSub_fwd k0 k1 _ (Or.inl rfl) hsz_k rfl hne_k hk0
                      rw [hrk] at hcb
                      simp only at hcb
                      split at hcb
                      · next hkt =>
                        cases hcb
                        have hTk : Tk = erase base0 := tyEqG_eq hkt
                        subst hTk
                        rw [hK_er] at hrelk
                        obtain ⟨rfl, hkv0_R0⟩ := valRel_noBagKey_eq_and_keyVal hO hG (sizeOf kv0 + 1) K0 kv0 kv1 (by omega) hK_nb (genValRel_to_valRel_noBagKey hO hG hK_nb hrelk)
                        have hkv0_Re : KeyVal Re.ctors Re.sorts K0 kv0 := (keyVal_R0_iff_Re hG hK_nb).1 hkv0_R0
                        have hve_eval : eval O Re.program false (max fuelk 1) env1 (Expr.ADT N.elem [te] [k1, .IntegerLiteral j]) =
                            .Ok (.ADTV N.elem [erase (O.resolve (env_types env1) te)] [kv0, .IntV cv0]) := by
                          rw [← hj]
                          apply construct_elem_unguarded hO hdist hbags hsort (by omega)
                          · exact (Inox.Bridge.eval_mono_all hO (le_max_left _ _) _ _).ok hvk1
                          · rw [eval]
                          · omega
                        rw [ht1_enc] at hve_eval
                        obtain ⟨hCan, hEnc⟩ := enc_elem_ite hKeyEq1 hkv0_Re cv0 [encTy N K0] [encTy N K0]
                        simp only [hi, ↓reduceIte] at hCan hEnc ⊢
                        refine ⟨max fuelk 1, _, by omega, hve_eval, fun _ => ⟨k1, rfl, hsz_k, hne_k, hkv0_R0, hkv0_Re⟩,
                          fun _ hk1 => by cases hk1; exact ⟨hsz_k, hne_k, hkv0_R0, hkv0_Re⟩, hCan, hEnc⟩
                      · cases hcb
                    · cases hcb
                  | _ => simp at hcb
      | IfExpr cond thenn elze =>
        cases cond with
        | GreaterThan c1 e0_lit =>
          cases e0_lit with
          | IntegerLiteral z =>
            cases z with
            | ofNat m =>
              cases m with
              | zero =>
                rw [show (Int.ofNat 0) = (0 : Int) from rfl] at hcb
                cases thenn with
                | ADT c te_tps args_t =>
                  cases te_tps with
                  | nil => simp at hcb
                  | cons te te_rest =>
                    cases te_rest with
                    | cons _ _ => simp at hcb
                    | nil =>
                      cases args_t with
                      | nil => simp at hcb
                      | cons k1 args_t1 =>
                        cases args_t1 with
                        | nil => simp at hcb
                        | cons v1 args_t2 =>
                          cases args_t2 with
                          | cons _ _ => simp at hcb
                          | nil =>
                            cases elze with
                            | ADT cl tl_tps args_l =>
                              cases tl_tps with
                              | nil => simp at hcb
                              | cons tl tl_rest =>
                                cases tl_rest with
                                | cons _ _ => simp at hcb
                                | nil =>
                                  cases args_l with
                                  | cons _ _ => simp at hcb
                                  | nil =>
                                    simp only [Bool.and_eq_true, beq_iff_eq] at hcb
                                    split at hcb
                                    · next hhead =>
                                      rcases hhead with ⟨⟨⟨hc_eq, hcl_eq⟩, hte⟩, htl⟩
                                      subst hc_eq; subst hcl_eq
                                      have hte_eq : te = t1 := tyEqG_eq hte
                                      have htl_eq : tl = t1 := tyEqG_eq htl
                                      subst te; subst tl
                                      have hne_k : checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env k0 k1 false ≠ .err := by
                                        intro hbad; simp [hbad] at hcb
                                      have hne_c : checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env (.IntegerLiteral cv0) v1 false ≠ .err := by
                                        intro hbad; revert hcb; cases checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env k0 k1 false <;> simp [hbad]
                                      have hsz_k : sizeOf k1 < sizeOf ((c1.GreaterThan (.IntegerLiteral 0)).IfExpr (.ADT N.elem [t1] [k1, v1]) (.ADT N.leaf [t1] [])) := by simp +arith
                                      have hsz_v : sizeOf v1 < sizeOf ((c1.GreaterThan (.IntegerLiteral 0)).IfExpr (.ADT N.elem [t1] [k1, v1]) (.ADT N.leaf [t1] [])) := by simp +arith
                                      obtain ⟨Tk, fuelk, kv1, hrk, hvk1, hrelk⟩ := hSub_fwd k0 k1 _ (Or.inl rfl) hsz_k rfl hne_k hk0
                                      obtain ⟨Tc, fuelv, cv1, hrc, hvv1, hrelc⟩ := hSub_fwd (.IntegerLiteral cv0) v1 _ (Or.inr rfl) hsz_v rfl hne_c (by rw [eval])
                                      rw [hrk, hrc] at hcb
                                      have hc1_v1 : Tc = .IntegerType ∧ Tk = erase base0 ∧ c1 = v1 := by
                                        cases Tc <;> simp only [Bool.and_eq_true] at hcb <;> try contradiction
                                        split at hcb
                                        · next hboth => exact ⟨rfl, tyEqG_eq hboth.1, exprEqG_eq hboth.2⟩
                                        · cases hcb
                                      rcases hc1_v1 with ⟨rfl, rfl, hcv_eq⟩
                                      have hvc : v1 = c1 := hcv_eq.symm
                                      cases hvc
                                      simp only [Bool.and_eq_true] at hcb
                                      split at hcb
                                      · cases hcb
                                        have hci_res : erase (O.resolve (env_types env0) .IntegerType) = .IntegerType := by
                                          rw [hO.resolve]; rfl
                                        rw [hci_res] at hrelc
                                        obtain ⟨j, hj1, hj2⟩ := genValRel_int_of hrelc
                                        have hji : j = cv0 := by cases hj1; rfl
                                        rw [hji] at hj2
                                        rw [hj2] at hvv1
                                        rw [hK_er] at hrelk
                                        obtain ⟨rfl, hkv0_R0⟩ := valRel_noBagKey_eq_and_keyVal hO hG (sizeOf kv0 + 1) K0 kv0 kv1 (by omega) hK_nb (genValRel_to_valRel_noBagKey hO hG hK_nb hrelk)
                                        have hkv0_Re : KeyVal Re.ctors Re.sorts K0 kv0 := (keyVal_R0_iff_Re hG hK_nb).1 hkv0_R0
                                        let fuel1 := max fuelk (max fuelv 1)
                                        have hf1 : 0 < fuel1 := by omega
                                        have hvk1' := (Inox.Bridge.eval_mono_all hO (le_max_left fuelk (max fuelv 1)) _ _).ok hvk1
                                        have hvv1' : eval O Re.program false fuel1 env1 c1 = .Ok (.IntV cv0) :=
                                          (Inox.Bridge.eval_mono_all hO (le_trans (le_max_left fuelv 1) (le_max_right fuelk (max fuelv 1))) _ _).ok hvv1
                                        have hgt_eval := checkElemBranch_pos_gt_eval hO hvv1'
                                        have hbool_eval : eval_bool O Re.program false fuel1 env1 (c1.GreaterThan (.IntegerLiteral 0)) = .Ok (decide (0 < cv0)) := by
                                          simp [eval_bool, hgt_eval]
                                        have hade_eval : eval O Re.program false fuel1 env1 (.ADT N.elem [t1] [k1, c1]) =
                                            .Ok (.ADTV N.elem [encTy N K0] [kv0, .IntV cv0]) := by
                                          rw [← ht1_enc]
                                          exact construct_elem_unguarded hO hdist hbags hsort hf1 env1 t1 k1 c1 kv0 hvk1' hvv1' (by omega)
                                        have hif_eval : eval O Re.program false fuel1 env1 ((c1.GreaterThan (.IntegerLiteral 0)).IfExpr (.ADT N.elem [t1] [k1, c1]) (.ADT N.leaf [t1] [])) =
                                            .Ok (.ADTV N.elem [encTy N K0] [kv0, .IntV cv0]) := by
                                          rw [eval, hbool_eval]
                                          simp [hi, hade_eval]
                                        obtain ⟨hCan, hEnc⟩ := enc_elem_ite hKeyEq1 hkv0_Re cv0 [encTy N K0] [encTy N K0]
                                        simp only [hi, ↓reduceIte] at hCan hEnc ⊢
                                        exact ⟨fuel1, _, hf1, hif_eval, fun _ => ⟨k1, rfl, hsz_k, hne_k, hkv0_R0, hkv0_Re⟩,
                                          fun _ hk1 => by cases hk1; exact ⟨hsz_k, hne_k, hkv0_R0, hkv0_Re⟩, hCan, hEnc⟩
                                      · cases hcb
                                    · cases hcb
                            | _ => simp at hcb
                | _ => simp at hcb
              | succ _ =>
                simp at hcb
                split at hcb <;> (try contradiction)
                · next heq => cases heq
            | negSucc _ => simp at hcb
          | _ => simp at hcb
        | _ => simp at hcb
      | _ => simp at hcb
    · simp only [checkElemBranch, hi, Bool.false_eq_true, ↓reduceIte] at hcb
      cases elemE with
      | ADT cl tl_tps args_l =>
        cases tl_tps with
        | nil => simp at hcb
        | cons tl tl_rest =>
          cases tl_rest with
          | cons _ _ => simp at hcb
          | nil =>
            cases args_l with
            | cons _ _ => simp at hcb
            | nil =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hcb
              split at hcb
              · next hhead =>
                rcases hhead with ⟨hcl_eq, htl⟩
                subst hcl_eq
                have htl_eq : tl = t1 := tyEqG_eq htl
                subst htl_eq
                have hmk1 : mk1 = none := by
                  revert hcb
                  cases checkR0Expr (ctxWith hG ck cfo) tparamsOpt (n + exprSize k0 + 20) env k0 <;> simp
                  · intro _ h; exact h.symm
                  · intro h; exact h.symm
                subst hmk1
                have hve_eval : eval O Re.program false 1 env1 (Expr.ADT N.leaf [tl] []) =
                    .Ok (.ADTV N.leaf [encTy N K0] []) := by
                  rw [← ht1_enc]
                  exact construct_leaf_unguarded hO hdist hbags hsort (by omega) env1 tl
                simp only [if_neg hi]
                exact ⟨1, _, by omega, hve_eval, fun hpos => absurd hpos hi,
                  fun _ hnone => (by cases hnone), trivial, enc_empty [encTy N K0]⟩
              · cases hcb
      | _ => simp at hcb
  · have hNotInt : ∀ i : Int, c0 ≠ .IntegerLiteral i := fun i heq => hInt ⟨i, heq⟩
    rw [checkElemBranch_not_int hNotInt] at hcb
    cases elemE with
    | IfExpr cond thenn elze =>
      cases cond with
      | GreaterThan c1 e0_lit =>
        cases e0_lit with
        | IntegerLiteral z =>
          cases z with
          | ofNat m =>
            cases m with
            | zero =>
              rw [show (Int.ofNat 0) = (0 : Int) from rfl] at hcb
              cases thenn with
              | ADT c te_tps args_t =>
                cases te_tps with
                | nil => simp at hcb
                | cons te te_rest =>
                  cases te_rest with
                  | cons _ _ => simp at hcb
                  | nil =>
                    cases args_t with
                    | nil => simp at hcb
                    | cons k1 args_t1 =>
                      cases args_t1 with
                      | nil => simp at hcb
                      | cons v1 args_t2 =>
                        cases args_t2 with
                        | cons _ _ => simp at hcb
                        | nil =>
                          cases elze with
                          | ADT cl tl_tps args_l =>
                            cases tl_tps with
                            | nil => simp at hcb
                            | cons tl tl_rest =>
                              cases tl_rest with
                              | cons _ _ => simp at hcb
                              | nil =>
                                cases args_l with
                                | cons _ _ => simp at hcb
                                | nil =>
                                  simp only [Bool.and_eq_true, beq_iff_eq] at hcb
                                  split at hcb
                                  · next hhead =>
                                    rcases hhead with ⟨⟨⟨hc_eq, hcl_eq⟩, hte⟩, htl⟩
                                    subst hc_eq; subst hcl_eq
                                    have hte_eq : te = t1 := tyEqG_eq hte
                                    have htl_eq : tl = t1 := tyEqG_eq htl
                                    subst te; subst tl
                                    have hne_k : checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env k0 k1 false ≠ .err := by
                                      intro hbad; simp [hbad] at hcb
                                    have hne_c : checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env c0 v1 false ≠ .err := by
                                      intro hbad; revert hcb; cases checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env k0 k1 false <;> simp [hbad]
                                    have hsz_k : sizeOf k1 < sizeOf ((c1.GreaterThan (.IntegerLiteral 0)).IfExpr (.ADT N.elem [t1] [k1, v1]) (.ADT N.leaf [t1] [])) := by simp +arith
                                    have hsz_v : sizeOf v1 < sizeOf ((c1.GreaterThan (.IntegerLiteral 0)).IfExpr (.ADT N.elem [t1] [k1, v1]) (.ADT N.leaf [t1] [])) := by simp +arith
                                    obtain ⟨Tk, fuelk, kv1, hrk, hvk1, hrelk⟩ := hSub_fwd k0 k1 _ (Or.inl rfl) hsz_k rfl hne_k hk0
                                    obtain ⟨Tc, fuelv, cv1, hrc, hvv1, hrelc⟩ := hSub_fwd c0 v1 _ (Or.inr rfl) hsz_v rfl hne_c hc0
                                    rw [hrk, hrc] at hcb
                                    have hc1_v1 : Tc = .IntegerType ∧ Tk = erase base0 ∧ c1 = v1 := by
                                      cases Tc <;> simp only [Bool.and_eq_true] at hcb <;> try contradiction
                                      split at hcb
                                      · next hboth => exact ⟨rfl, tyEqG_eq hboth.1, exprEqG_eq hboth.2⟩
                                      · cases hcb
                                    rcases hc1_v1 with ⟨rfl, rfl, hcv_eq⟩
                                    have hvc : v1 = c1 := hcv_eq.symm
                                    cases hvc
                                    simp only [Bool.and_eq_true] at hcb
                                    split at hcb
                                    · cases hcb
                                      have hci_res : erase (O.resolve (env_types env0) .IntegerType) = .IntegerType := by
                                        rw [hO.resolve]; rfl
                                      rw [hci_res] at hrelc
                                      obtain ⟨j, hj1, hj2⟩ := genValRel_int_of hrelc
                                      have hji : j = cv0 := by cases hj1; rfl
                                      rw [hji] at hj2
                                      rw [hj2] at hvv1
                                      rw [hK_er] at hrelk
                                      obtain ⟨rfl, hkv0_R0⟩ := valRel_noBagKey_eq_and_keyVal hO hG (sizeOf kv0 + 1) K0 kv0 kv1 (by omega) hK_nb (genValRel_to_valRel_noBagKey hO hG hK_nb hrelk)
                                      have hkv0_Re : KeyVal Re.ctors Re.sorts K0 kv0 := (keyVal_R0_iff_Re hG hK_nb).1 hkv0_R0
                                      let fuel1 := max fuelk (max fuelv 1)
                                      have hf1 : 0 < fuel1 := by omega
                                      have hvk1' := (Inox.Bridge.eval_mono_all hO (le_max_left fuelk (max fuelv 1)) _ _).ok hvk1
                                      have hvv1' : eval O Re.program false fuel1 env1 c1 = .Ok (.IntV cv0) :=
                                        (Inox.Bridge.eval_mono_all hO (le_trans (le_max_left fuelv 1) (le_max_right fuelk (max fuelv 1))) _ _).ok hvv1
                                      have hgt_eval := checkElemBranch_pos_gt_eval hO hvv1'
                                      have hbool_eval : eval_bool O Re.program false fuel1 env1 (c1.GreaterThan (.IntegerLiteral 0)) = .Ok (decide (0 < cv0)) := by
                                        simp [eval_bool, hgt_eval]
                                      have hif_eval : eval O Re.program false fuel1 env1 ((c1.GreaterThan (.IntegerLiteral 0)).IfExpr (.ADT N.elem [t1] [k1, c1]) (.ADT N.leaf [t1] [])) =
                                          .Ok (if 0 < cv0 then .ADTV N.elem [encTy N K0] [kv0, .IntV cv0] else .ADTV N.leaf [encTy N K0] []) := by
                                        rw [eval, hbool_eval]
                                        by_cases hpos : 0 < cv0
                                        · simp only [hpos, decide_true, ↓reduceIte]
                                          rw [← ht1_enc]
                                          exact construct_elem_unguarded hO hdist hbags hsort hf1 env1 t1 k1 c1 kv0 hvk1' hvv1' (by omega)
                                        · simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte]
                                          rw [← ht1_enc]
                                          exact construct_leaf_unguarded hO hdist hbags hsort hf1 env1 t1
                                      obtain ⟨hCan, hEnc⟩ := enc_elem_ite hKeyEq1 hkv0_Re cv0 [encTy N K0] [encTy N K0]
                                      exact ⟨fuel1, _, hf1, hif_eval, fun _ => ⟨k1, rfl, hsz_k, hne_k, hkv0_R0, hkv0_Re⟩,
                                        fun _ hk1 => by cases hk1; exact ⟨hsz_k, hne_k, hkv0_R0, hkv0_Re⟩, hCan, hEnc⟩
                                    · cases hcb
                                  · cases hcb
                          | _ => simp at hcb
              | _ => simp at hcb
            | succ _ =>
              simp at hcb
              split at hcb <;> (try contradiction)
              · next heq => cases heq
          | negSucc _ => simp at hcb
        | _ => simp at hcb
      | _ => simp at hcb
    | _ => simp at hcb

private lemma bag_construct_pos {O : Oracle}
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    (hG : CheckedGen N inv bi eq b1 b2 R0 Re)
    {fuel1 : Int} {env1 : Env} {c : Id} {tps : List Ty} {vs : List Value} {v : Value}
    (hcon : construct O Re.program false fuel1 env1 c tps vs = .Ok v)
    (hc : c = N.leaf ∨ c = N.elem ∨ c = N.node) : 0 < fuel1 := by
  have hbags := bags_hasBags hG
  have hsort := bags_hasSort hG
  rw [construct] at hcon
  cases hP : Re.program with
  | Program fs cs ss _ _ _ =>
    rw [hP] at hbags hsort hcon
    rcases hbags with ⟨_, hnode, helem_c⟩
    rcases hsort with ⟨hinv, hss, hleaf⟩
    rcases hc with rfl | rfl | rfl
    · simp [hleaf, hss] at hcon
      by_contra hle; have hle' : fuel1 ≤ 0 := by omega
      rw [call] at hcon; simp [hle'] at hcon
    · simp [helem_c, hss] at hcon
      by_contra hle; have hle' : fuel1 ≤ 0 := by omega
      rw [call] at hcon; simp [hle'] at hcon
    · simp [hnode, hss] at hcon
      by_contra hle; have hle' : fuel1 ≤ 0 := by omega
      rw [call] at hcon; simp [hle'] at hcon

private lemma checkElemBranch_bwd {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {tparamsOpt : Option (List Id)} {rk rfo ck cfo : List Id} {n : Nat}
    {env : List (Id × Ty)} {base0 t1 : Ty} {K0 : Ty} {e0_top e1_top k0 c0 elemE : Expr}
    {env0 env1 : Env} {mk1 : Option Expr}
    (hK_def : K0 = erase (O.resolve (env_types env0) base0))
    (hK_nb : noBagKeyTy (lookupSortKey hG.keySorts) K0 = true)
    (ht1_enc : erase (O.resolve (env_types env1) t1) = encTy N K0)
    (hEnv : GenEnvRelFor O hG tparamsOpt rk rfo env e0_top e1_top env0 env1)
    (hFree_k : ∀ x, k0 = .Variable x → occurs_free x e0_top = true)
    (hSafe_k : (∃ i : Int, c0 = .IntegerLiteral i ∧ 0 < i) ∨ isVarOrPureLit env k0 = true)
    (hcb : checkElemBranch n N.leaf N.elem
        (fun a0 a1 => checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env a0 a1 false)
        (fun a0 => checkR0Expr (ctxWith hG ck cfo) tparamsOpt (n + exprSize a0 + 20) env a0)
        t1 (erase base0) k0 c0 elemE = some mk1)
    {fuel1 : Int} {ve : Value}
    (helem : eval O Re.program false fuel1 env1 elemE = .Ok ve)
    (hSub_bwd : ∀ (a0 a1 : Expr) (r : ERes), (a0 = k0 ∨ a0 = c0) → sizeOf a1 < sizeOf elemE →
        checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env a0 a1 false = r → r ≠ .err →
        ∀ {v1 : Value}, eval O Re.program false fuel1 env1 a1 = .Ok v1 →
        ∃ T fuel0 v0, r = .ok T ∧ eval O R0.program false fuel0 env0 a0 = .Ok v0 ∧
          GenValRel O hG (erase (O.resolve (env_types env0) T)) v0 v1) :
    ∃ fuel0 kv0 cv0, 0 < fuel1 ∧
      eval O R0.program false fuel0 env0 k0 = .Ok kv0 ∧
      eval O R0.program false fuel0 env0 c0 = .Ok (.IntV cv0) ∧
      (0 < cv0 → KeyVal R0.ctors R0.sorts K0 kv0 ∧ KeyVal Re.ctors Re.sorts K0 kv0) ∧
      (∀ k1, mk1 = some k1 → sizeOf k1 < sizeOf elemE ∧
        checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env k0 k1 false ≠ .err) ∧
      Canon valEq (KeyVal Re.ctors Re.sorts K0) (if 0 < cv0 then [.BagEntry kv0 cv0] else []) ∧
      Enc O Re.program N (KeyVal Re.ctors Re.sorts K0) valEq
        (if 0 < cv0 then [.BagEntry kv0 cv0] else []) ve := by
  have hdist := (bagsCheck_sound hG.hbags).1
  have hbags := bags_hasBags hG
  have hsort := bags_hasSort hG
  have hKeyEq1 := keyVal_keyEq hO Re.program K0
  change KeyEq O Re.program (KeyVal Re.ctors Re.sorts K0) valEq at hKeyEq1
  have hK_er : erase (O.resolve (env_types env0) (erase base0)) = K0 := by
    rw [erase_resolve_erase hO, hK_def]
  have hconstruct_pos : ∀ c tps vs v, construct O Re.program false fuel1 env1 c tps vs = .Ok v →
      c = N.leaf ∨ c = N.elem ∨ c = N.node → 0 < fuel1 :=
    fun c tps vs v hcon hc => bag_construct_pos hG hcon hc
  by_cases hInt : ∃ i : Int, c0 = .IntegerLiteral i
  · rcases hInt with ⟨i, rfl⟩
    by_cases hi : 0 < i
    · simp only [checkElemBranch, hi, ↓reduceIte] at hcb
      cases elemE with
      | ADT ce tps args =>
        cases tps with
        | nil => simp at hcb
        | cons te tps_rest =>
          cases tps_rest with
          | cons _ _ => simp at hcb
          | nil =>
            cases args with
            | nil => simp at hcb
            | cons k1 args1 =>
              cases args1 with
              | nil => simp at hcb
              | cons e_j args2 =>
                cases args2 with
                | cons _ _ => simp at hcb
                | nil =>
                  cases e_j with
                  | IntegerLiteral j =>
                    simp only [Bool.and_eq_true, beq_iff_eq] at hcb
                    split at hcb
                    · next hhead =>
                      rcases hhead with ⟨⟨hc_eq, hte⟩, hj⟩
                      subst hc_eq; subst j
                      have hte_eq : te = t1 := tyEqG_eq hte
                      subst hte_eq
                      have hne_k : checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env k0 k1 false ≠ .err := by
                        intro hbad; rw [hbad] at hcb; cases hcb
                      have hsz_k : sizeOf k1 < sizeOf (Expr.ADT N.elem [te] [k1, .IntegerLiteral i]) := by simp +arith
                      rw [eval, eval_list] at helem
                      cases hk_res : eval O Re.program false fuel1 env1 k1 with
                      | Ok kv1 =>
                        rw [hk_res, eval_list, eval, eval_list] at helem
                        simp only at helem
                        have hf1 : 0 < fuel1 := hconstruct_pos N.elem [te] [kv1, .IntV i] ve helem (Or.inr (Or.inl rfl))
                        have hve_eq := construct_elem_unguarded hO hdist hbags hsort hf1 env1 te k1 (.IntegerLiteral i) kv1 hk_res (by rw [eval]) (by omega)
                        rw [eval, eval_list, hk_res, eval_list, eval, eval_list] at hve_eq
                        simp only at hve_eq
                        rw [hve_eq] at helem
                        cases helem
                        obtain ⟨Tk, fuel0, kv0, hrk, hvk0, hrelk⟩ := hSub_bwd k0 k1 _ (Or.inl rfl) hsz_k rfl hne_k hk_res
                        rw [hrk] at hcb
                        simp only at hcb
                        split at hcb
                        · next hkt =>
                          cases hcb
                          have hTk : Tk = erase base0 := tyEqG_eq hkt
                          subst hTk
                          rw [hK_er] at hrelk
                          obtain ⟨rfl, hkv0_R0⟩ := valRel_noBagKey_eq_and_keyVal hO hG (sizeOf kv0 + 1) K0 kv0 kv1 (by omega) hK_nb (genValRel_to_valRel_noBagKey hO hG hK_nb hrelk)
                          have hkv0_Re : KeyVal Re.ctors Re.sorts K0 kv0 := (keyVal_R0_iff_Re hG hK_nb).1 hkv0_R0
                          rw [ht1_enc]
                          obtain ⟨hCan, hEnc⟩ := enc_elem_ite hKeyEq1 hkv0_Re i [encTy N K0] [encTy N K0]
                          simp only [hi, ↓reduceIte] at hCan hEnc
                          refine ⟨fuel0, kv0, i, hf1, hvk0, by rw [eval], fun _ => ⟨hkv0_R0, hkv0_Re⟩,
                            fun _ hk1 => by cases hk1; exact ⟨hsz_k, hne_k⟩, ?_, ?_⟩ <;>
                            simp only [hi, ↓reduceIte]
                          · exact hCan
                          · exact hEnc
                        · cases hcb
                      | Stuck => rw [hk_res] at helem; cases helem
                      | OutOfFuel => rw [hk_res] at helem; cases helem
                    · cases hcb
                  | _ => simp at hcb
      | IfExpr cond thenn elze =>
        cases cond with
        | GreaterThan c1 e0_lit =>
          cases e0_lit with
          | IntegerLiteral z =>
            cases z with
            | ofNat m =>
              cases m with
              | zero =>
                rw [show (Int.ofNat 0) = (0 : Int) from rfl] at hcb helem
                cases thenn with
                | ADT c te_tps args_t =>
                  cases te_tps with
                  | nil => simp at hcb
                  | cons te te_rest =>
                    cases te_rest with
                    | cons _ _ => simp at hcb
                    | nil =>
                      cases args_t with
                      | nil => simp at hcb
                      | cons k1 args_t1 =>
                        cases args_t1 with
                        | nil => simp at hcb
                        | cons v1 args_t2 =>
                          cases args_t2 with
                          | cons _ _ => simp at hcb
                          | nil =>
                            cases elze with
                            | ADT cl tl_tps args_l =>
                              cases tl_tps with
                              | nil => simp at hcb
                              | cons tl tl_rest =>
                                cases tl_rest with
                                | cons _ _ => simp at hcb
                                | nil =>
                                  cases args_l with
                                  | cons _ _ => simp at hcb
                                  | nil =>
                                    simp only [Bool.and_eq_true, beq_iff_eq] at hcb
                                    split at hcb
                                    · next hhead =>
                                      rcases hhead with ⟨⟨⟨hc_eq, hcl_eq⟩, hte⟩, htl⟩
                                      subst hc_eq; subst hcl_eq
                                      have hte_eq : te = t1 := tyEqG_eq hte
                                      have htl_eq : tl = t1 := tyEqG_eq htl
                                      subst te; subst tl
                                      have hne_k : checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env k0 k1 false ≠ .err := by
                                        intro hbad; simp [hbad] at hcb
                                      have hne_c : checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env (.IntegerLiteral i) v1 false ≠ .err := by
                                        intro hbad; revert hcb; cases checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env k0 k1 false <;> simp [hbad]
                                      have hsz_k : sizeOf k1 < sizeOf ((c1.GreaterThan (.IntegerLiteral 0)).IfExpr (.ADT N.elem [t1] [k1, v1]) (.ADT N.leaf [t1] [])) := by simp +arith
                                      have hsz_v : sizeOf v1 < sizeOf ((c1.GreaterThan (.IntegerLiteral 0)).IfExpr (.ADT N.elem [t1] [k1, v1]) (.ADT N.leaf [t1] [])) := by simp +arith
                                      have hc1_v1 : c1 = v1 := by
                                        have hcb' := hcb
                                        cases hm1 : checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env k0 k1 false with
                                        | err => rw [hm1] at hcb'; dsimp only at hcb'; cases hcb'
                                        | ok kt =>
                                          cases hm2 : checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env (.IntegerLiteral i) v1 false with
                                          | err => rw [hm1, hm2] at hcb'; dsimp only at hcb'; cases hcb'
                                          | any =>
                                            rw [hm1, hm2] at hcb'; dsimp only at hcb'
                                            split at hcb'
                                            · next hboth => exact exprEqG_eq hboth.2
                                            · cases hcb'
                                          | ok tc =>
                                            cases tc <;> rw [hm1, hm2] at hcb' <;> dsimp only at hcb' <;> try cases hcb'
                                            split at hcb'
                                            · next hboth => exact exprEqG_eq hboth.2
                                            · cases hcb'
                                        | any =>
                                          cases hm2 : checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env (.IntegerLiteral i) v1 false with
                                          | err => rw [hm1, hm2] at hcb'; dsimp only at hcb'; cases hcb'
                                          | any =>
                                            rw [hm1, hm2] at hcb'; dsimp only at hcb'
                                            split at hcb'
                                            · next hboth => exact exprEqG_eq hboth
                                            · cases hcb'
                                          | ok tc =>
                                            cases tc <;> rw [hm1, hm2] at hcb' <;> dsimp only at hcb' <;> try cases hcb'
                                            split at hcb'
                                            · next hboth => exact exprEqG_eq hboth
                                            · cases hcb'
                                      have hvc : v1 = c1 := hc1_v1.symm
                                      cases hvc
                                      rw [eval] at helem
                                      cases hcond_eval : eval_bool O Re.program false fuel1 env1 (c1.GreaterThan (.IntegerLiteral 0)) with
                                      | Ok b =>
                                        rw [hcond_eval] at helem
                                        rw [eval_bool, eval] at hcond_eval
                                        cases hv_eval : eval O Re.program false fuel1 env1 c1 with
                                        | Ok vc =>
                                          rw [hv_eval] at hcond_eval
                                          cases vc with
                                          | IntV cv1 =>
                                            simp only [Semantics.eval_int, hv_eval, eval, Semantics.arith_lt] at hcond_eval
                                            obtain ⟨Tc, fuel_c, vc0, hrc, hvc0, hrelc⟩ := hSub_bwd (.IntegerLiteral i) c1 _ (Or.inr rfl) hsz_v rfl hne_c hv_eval
                                            rw [eval] at hvc0; cases hvc0
                                            rw [hrc] at hcb
                                            have hTc_int : Tc = .IntegerType := by
                                              cases Tc <;> revert hcb <;> cases checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env k0 k1 false <;> simp
                                            subst hTc_int
                                            have hci_res : erase (O.resolve (env_types env0) .IntegerType) = .IntegerType := by rw [hO.resolve]; rfl
                                            rw [hci_res] at hrelc
                                            obtain ⟨j, hj1, hj2⟩ := genValRel_int_of hrelc
                                            have hcv1 : cv1 = i := by cases hj1; cases hj2; rfl
                                            rw [hcv1] at hv_eval hcond_eval
                                            simp only [hi, decide_true, ↓reduceIte] at hcond_eval helem
                                            cases hcond_eval
                                            simp only [↓reduceIte] at helem
                                            rw [eval, eval_list] at helem
                                            cases hk_res : eval O Re.program false fuel1 env1 k1 with
                                            | Ok kv1 =>
                                              rw [hk_res, eval_list, hv_eval, eval_list] at helem
                                              simp only at helem
                                              have hf1 : 0 < fuel1 := hconstruct_pos N.elem [t1] [kv1, .IntV i] ve helem (Or.inr (Or.inl rfl))
                                              have hve_eq := construct_elem_unguarded hO hdist hbags hsort hf1 env1 t1 k1 c1 kv1 hk_res hv_eval (by omega)
                                              rw [eval, eval_list, hk_res, eval_list, hv_eval, eval_list] at hve_eq
                                              simp only at hve_eq
                                              rw [hve_eq] at helem; cases helem
                                              obtain ⟨Tk, fuel0, kv0, hrk, hvk0, hrelk⟩ := hSub_bwd k0 k1 _ (Or.inl rfl) hsz_k rfl hne_k hk_res
                                              rw [hrk] at hcb
                                              have hTk : Tk = erase base0 := by
                                                have hcb' := hcb
                                                dsimp only at hcb'
                                                split at hcb'
                                                · next hboth => exact tyEqG_eq hboth.1
                                                · cases hcb'
                                              subst hTk
                                              have hmk1_eq : mk1 = some k1 := by
                                                have hcb' := hcb
                                                dsimp only at hcb'
                                                split at hcb'
                                                · cases hcb'; rfl
                                                · cases hcb'
                                              subst hmk1_eq
                                              rw [hK_er] at hrelk
                                              obtain ⟨rfl, hkv0_R0⟩ := valRel_noBagKey_eq_and_keyVal hO hG (sizeOf kv0 + 1) K0 kv0 kv1 (by omega) hK_nb (genValRel_to_valRel_noBagKey hO hG hK_nb hrelk)
                                              have hkv0_Re : KeyVal Re.ctors Re.sorts K0 kv0 := (keyVal_R0_iff_Re hG hK_nb).1 hkv0_R0
                                              rw [ht1_enc]
                                              obtain ⟨hCan, hEnc⟩ := enc_elem_ite (N := N) hKeyEq1 hkv0_Re i [encTy N K0] [encTy N K0]
                                              refine ⟨fuel0, kv0, i, hf1, hvk0, by rw [eval], fun _ => ⟨hkv0_R0, hkv0_Re⟩,
                                                (fun _ hk1 => by cases hk1; exact ⟨hsz_k, hne_k⟩), ?_, ?_⟩
                                              · exact hCan
                                              · simpa [hi] using hEnc
                                            | Stuck => rw [hk_res] at helem; cases helem
                                            | OutOfFuel => rw [hk_res] at helem; cases helem
                                          | _ => simp [Semantics.eval_int, hv_eval, eval, Semantics.arith_lt] at hcond_eval
                                        | Stuck => simp [Semantics.eval_int, hv_eval] at hcond_eval
                                        | OutOfFuel => simp [Semantics.eval_int, hv_eval] at hcond_eval
                                      | Stuck => rw [hcond_eval] at helem; cases helem
                                      | OutOfFuel => rw [hcond_eval] at helem; cases helem
                                    · cases hcb
                            | _ => simp at hcb
                | _ => simp at hcb
              | succ _ =>
                simp at hcb
                split at hcb <;> (try contradiction)
                · next heq => cases heq
            | negSucc _ => simp at hcb
          | _ => simp at hcb
        | _ => simp at hcb
      | _ => simp at hcb
    · simp only [checkElemBranch, hi, Bool.false_eq_true, ↓reduceIte] at hcb
      cases elemE with
      | ADT cl tl_tps args_l =>
        cases tl_tps with
        | nil => simp at hcb
        | cons tl tl_rest =>
          cases tl_rest with
          | cons _ _ => simp at hcb
          | nil =>
            cases args_l with
            | cons _ _ => simp at hcb
            | nil =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hcb
              split at hcb
              · next hhead =>
                rcases hhead with ⟨hcl_eq, htl⟩
                subst hcl_eq
                have htl_eq : tl = t1 := tyEqG_eq htl
                subst htl_eq
                have hne_r0 : checkR0Expr (ctxWith hG ck cfo) tparamsOpt (n + exprSize k0 + 20) env k0 ≠ .err := by
                  intro hbad; rw [hbad] at hcb; cases hcb
                have hmk1 : mk1 = none := by
                  revert hcb
                  cases checkR0Expr (ctxWith hG ck cfo) tparamsOpt (n + exprSize k0 + 20) env k0 with
                  | ok t => simp; intro _ h; exact h.symm
                  | any => simp; intro h; exact h.symm
                  | err => simp
                subst hmk1
                have hsafe_k0 : isVarOrPureLit env k0 = true := by
                  rcases hSafe_k with ⟨j, hj, hpos⟩ | hs
                  · cases hj; exact absurd hpos hi
                  · exact hs
                obtain ⟨_, kv0, _, hvk0⟩ := eval_varOrPureLit_R0 hO hEnv hsafe_k0 hFree_k rfl hne_r0
                rw [eval, eval_list] at helem
                simp only at helem
                have hf1 : 0 < fuel1 := hconstruct_pos N.leaf [tl] [] ve helem (Or.inl rfl)
                have hve_eq := construct_leaf_unguarded hO hdist hbags hsort hf1 env1 tl
                rw [eval, eval_list] at hve_eq
                simp only at hve_eq
                rw [hve_eq] at helem; cases helem
                rw [ht1_enc]
                refine ⟨1, kv0, i, hf1, hvk0 1, by rw [eval], fun hpos => absurd hpos hi,
                  fun _ hnone => (by cases hnone), ?_, ?_⟩ <;> simp only [hi, ↓reduceIte]
                · trivial
                · exact enc_empty [encTy N K0]
              · cases hcb
      | _ => simp at hcb
  · have hNotInt : ∀ i : Int, c0 ≠ .IntegerLiteral i := fun i heq => hInt ⟨i, heq⟩
    have hsafe_k0 : isVarOrPureLit env k0 = true := by
      rcases hSafe_k with ⟨i, rfl, _⟩ | hs
      · exact absurd rfl (hNotInt i)
      · exact hs
    rw [checkElemBranch_not_int hNotInt] at hcb
    cases elemE with
    | IfExpr cond thenn elze =>
      cases cond with
      | GreaterThan c1 e0_lit =>
        cases e0_lit with
        | IntegerLiteral z =>
          cases z with
          | ofNat m =>
            cases m with
            | zero =>
              rw [show (Int.ofNat 0) = (0 : Int) from rfl] at hcb helem
              cases thenn with
              | ADT c te_tps args_t =>
                cases te_tps with
                | nil => simp at hcb
                | cons te te_rest =>
                  cases te_rest with
                  | cons _ _ => simp at hcb
                  | nil =>
                    cases args_t with
                    | nil => simp at hcb
                    | cons k1 args_t1 =>
                      cases args_t1 with
                      | nil => simp at hcb
                      | cons v1 args_t2 =>
                        cases args_t2 with
                        | cons _ _ => simp at hcb
                        | nil =>
                          cases elze with
                          | ADT cl tl_tps args_l =>
                            cases tl_tps with
                            | nil => simp at hcb
                            | cons tl tl_rest =>
                              cases tl_rest with
                              | cons _ _ => simp at hcb
                              | nil =>
                                cases args_l with
                                | cons _ _ => simp at hcb
                                | nil =>
                                  simp only [Bool.and_eq_true, beq_iff_eq] at hcb
                                  split at hcb
                                  · next hhead =>
                                    rcases hhead with ⟨⟨⟨hc_eq, hcl_eq⟩, hte⟩, htl⟩
                                    subst hc_eq; subst hcl_eq
                                    have hte_eq : te = t1 := tyEqG_eq hte
                                    have htl_eq : tl = t1 := tyEqG_eq htl
                                    subst te; subst tl
                                    have hne_k : checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env k0 k1 false ≠ .err := by
                                      intro hbad; simp [hbad] at hcb
                                    have hne_c : checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env c0 v1 false ≠ .err := by
                                      intro hbad; revert hcb; cases checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env k0 k1 false <;> simp [hbad]
                                    have hsz_k : sizeOf k1 < sizeOf ((c1.GreaterThan (.IntegerLiteral 0)).IfExpr (.ADT N.elem [t1] [k1, v1]) (.ADT N.leaf [t1] [])) := by simp +arith
                                    have hsz_v : sizeOf v1 < sizeOf ((c1.GreaterThan (.IntegerLiteral 0)).IfExpr (.ADT N.elem [t1] [k1, v1]) (.ADT N.leaf [t1] [])) := by simp +arith
                                    have hc1_v1 : c1 = v1 := by
                                      have hcb' := hcb
                                      cases hm1 : checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env k0 k1 false with
                                      | err => rw [hm1] at hcb'; dsimp only at hcb'; cases hcb'
                                      | ok kt =>
                                        cases hm2 : checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env c0 v1 false with
                                        | err => rw [hm1, hm2] at hcb'; dsimp only at hcb'; cases hcb'
                                        | any =>
                                          rw [hm1, hm2] at hcb'; dsimp only at hcb'
                                          split at hcb'
                                          · next hboth => exact exprEqG_eq hboth.2
                                          · cases hcb'
                                        | ok tc =>
                                          cases tc <;> rw [hm1, hm2] at hcb' <;> dsimp only at hcb' <;> try cases hcb'
                                          split at hcb'
                                          · next hboth => exact exprEqG_eq hboth.2
                                          · cases hcb'
                                      | any =>
                                        cases hm2 : checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env c0 v1 false with
                                        | err => rw [hm1, hm2] at hcb'; dsimp only at hcb'; cases hcb'
                                        | any =>
                                          rw [hm1, hm2] at hcb'; dsimp only at hcb'
                                          split at hcb'
                                          · next hboth => exact exprEqG_eq hboth
                                          · cases hcb'
                                        | ok tc =>
                                          cases tc <;> rw [hm1, hm2] at hcb' <;> dsimp only at hcb' <;> try cases hcb'
                                          split at hcb'
                                          · next hboth => exact exprEqG_eq hboth
                                          · cases hcb'
                                    have hvc : v1 = c1 := hc1_v1.symm
                                    cases hvc
                                    rw [eval] at helem
                                    cases hcond_eval : eval_bool O Re.program false fuel1 env1 (c1.GreaterThan (.IntegerLiteral 0)) with
                                    | Ok b =>
                                      rw [hcond_eval] at helem
                                      rw [eval_bool, eval] at hcond_eval
                                      cases hv_eval : eval O Re.program false fuel1 env1 c1 with
                                      | Ok vc =>
                                        rw [hv_eval] at hcond_eval
                                        cases vc with
                                        | IntV cv1 =>
                                          simp only [Semantics.eval_int, hv_eval, eval, Semantics.arith_lt] at hcond_eval
                                          obtain ⟨Tc, fuel_c, vc0, hrc, hvc0, hrelc⟩ := hSub_bwd c0 c1 _ (Or.inr rfl) hsz_v rfl hne_c hv_eval
                                          rw [hrc] at hcb
                                          have hTc_int : Tc = .IntegerType := by
                                            cases Tc <;> revert hcb <;> cases checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env k0 k1 false <;> simp
                                          subst hTc_int
                                          have hci_res : erase (O.resolve (env_types env0) .IntegerType) = .IntegerType := by rw [hO.resolve]; rfl
                                          rw [hci_res] at hrelc
                                          obtain ⟨j, hj1, hj2⟩ := genValRel_int_of hrelc
                                          have hcv1 : j = cv1 := by cases hj2; rfl
                                          rw [hcv1] at hj1
                                          rw [hj1] at hvc0
                                          have hmk1_eq : mk1 = some k1 := by
                                            have hcb' := hcb
                                            cases hm1 : checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env k0 k1 false with
                                            | err => rw [hm1] at hcb'; dsimp only at hcb'; cases hcb'
                                            | ok kt =>
                                              rw [hm1] at hcb'; dsimp only at hcb'; split at hcb'
                                              · cases hcb'; rfl
                                              · cases hcb'
                                            | any =>
                                              rw [hm1] at hcb'; dsimp only at hcb'; split at hcb'
                                              · cases hcb'; rfl
                                              · cases hcb'
                                          subst hmk1_eq
                                          by_cases hpos : 0 < cv1
                                          · simp only [hpos, decide_true, ↓reduceIte] at hcond_eval helem
                                            cases hcond_eval; simp only [↓reduceIte] at helem
                                            rw [eval, eval_list] at helem
                                            cases hk_res : eval O Re.program false fuel1 env1 k1 with
                                            | Ok kv1 =>
                                              rw [hk_res, eval_list, hv_eval, eval_list] at helem
                                              simp only at helem
                                              have hf1 : 0 < fuel1 := hconstruct_pos N.elem [t1] [kv1, .IntV cv1] ve helem (Or.inr (Or.inl rfl))
                                              have hve_eq := construct_elem_unguarded hO hdist hbags hsort hf1 env1 t1 k1 c1 kv1 hk_res hv_eval (by omega)
                                              rw [eval, eval_list, hk_res, eval_list, hv_eval, eval_list] at hve_eq
                                              simp only at hve_eq
                                              rw [hve_eq] at helem; cases helem
                                              obtain ⟨Tk, fuel0_k, kv0, hrk, hvk0, hrelk⟩ := hSub_bwd k0 k1 _ (Or.inl rfl) hsz_k rfl hne_k hk_res
                                              rw [hrk] at hcb
                                              have hTk : Tk = erase base0 := by
                                                have hcb' := hcb
                                                dsimp only at hcb'
                                                split at hcb'
                                                · next hboth => exact tyEqG_eq hboth.1
                                                · cases hcb'
                                              subst hTk
                                              rw [hK_er] at hrelk
                                              obtain ⟨rfl, hkv0_R0⟩ := valRel_noBagKey_eq_and_keyVal hO hG (sizeOf kv0 + 1) K0 kv0 kv1 (by omega) hK_nb (genValRel_to_valRel_noBagKey hO hG hK_nb hrelk)
                                              have hkv0_Re : KeyVal Re.ctors Re.sorts K0 kv0 := (keyVal_R0_iff_Re hG hK_nb).1 hkv0_R0
                                              let fuel0 := max fuel0_k fuel_c
                                              have hvk0' : eval O R0.program false fuel0 env0 k0 = .Ok kv0 :=
                                                (Inox.Bridge.eval_mono_all hO (le_max_left fuel0_k fuel_c) _ _).ok hvk0
                                              have hvc0' : eval O R0.program false fuel0 env0 c0 = .Ok (.IntV cv1) :=
                                                (Inox.Bridge.eval_mono_all hO (le_max_right fuel0_k fuel_c) _ _).ok hvc0
                                              rw [ht1_enc]
                                              obtain ⟨hCan, hEnc⟩ := enc_elem_ite (N := N) hKeyEq1 hkv0_Re cv1 [encTy N K0] [encTy N K0]
                                              refine ⟨fuel0, kv0, cv1, hf1, hvk0', hvc0', fun _ => ⟨hkv0_R0, hkv0_Re⟩,
                                                (fun _ hk1 => by cases hk1; exact ⟨hsz_k, hne_k⟩), ?_, ?_⟩
                                              · exact hCan
                                              · simpa [hpos] using hEnc
                                            | Stuck => rw [hk_res] at helem; cases helem
                                            | OutOfFuel => rw [hk_res] at helem; cases helem
                                          · simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceDIte] at hcond_eval helem
                                            cases hcond_eval; simp only [Bool.false_eq_true, ↓reduceDIte] at helem
                                            rw [eval, eval_list] at helem; simp only at helem
                                            have hf1 : 0 < fuel1 := hconstruct_pos N.leaf [t1] [] ve helem (Or.inl rfl)
                                            have hve_eq := construct_leaf_unguarded hO hdist hbags hsort hf1 env1 t1
                                            rw [eval, eval_list] at hve_eq; simp only at hve_eq
                                            rw [hve_eq] at helem; cases helem
                                            obtain ⟨_, kv0, _, _, hvk0⟩ := eval_varOrPureLit_R0_of_checkMatch hO hEnv hsafe_k0 hFree_k rfl hne_k
                                            rw [ht1_enc]
                                            refine ⟨fuel_c, kv0, cv1, hf1, hvk0 fuel_c, hvc0, (fun hp => absurd hp hpos),
                                              (fun _ hk1 => by cases hk1; exact ⟨hsz_k, hne_k⟩), ?_, ?_⟩
                                            · simp only [hpos, ↓reduceIte]; trivial
                                            · simpa [hpos] using enc_empty [encTy N K0]
                                        | _ => simp [Semantics.eval_int, hv_eval, eval, Semantics.arith_lt] at hcond_eval
                                      | Stuck => simp [Semantics.eval_int, hv_eval] at hcond_eval
                                      | OutOfFuel => simp [Semantics.eval_int, hv_eval] at hcond_eval
                                    | Stuck => rw [hcond_eval] at helem; cases helem
                                    | OutOfFuel => rw [hcond_eval] at helem; cases helem
                                  · cases hcb
                          | _ => simp at hcb
              | _ => simp at hcb
            | succ _ =>
              simp at hcb
              split at hcb <;> (try contradiction)
              · next heq => cases heq
          | negSucc _ => simp at hcb
        | _ => simp at hcb
      | _ => simp at hcb
    | _ => simp at hcb

local macro "fold_none" h:ident : tactic =>
  `(tactic| (
    first
    | (simp only [finiteBagFold] at $h:ident; cases $h:ident; done)
    | (rw [finiteBagFold.eq_6] at $h:ident; { cases $h:ident }; all_goals ((try clear $h:ident); intros; first | (simp only [Expr.ADT.injEq, Expr.IfExpr.injEq, ExprPair.ExprPair.injEq, List.cons.injEq, List.nil_ne_cons, List.cons_ne_nil, reduceCtorEq, false_and, and_false, forall_const, not_false_eq_true, implies_true] at *; contradiction) | (simp_all; done) | (simp_all; omega) | contradiction))))

private lemma finiteBagFold_elim_nil {n : Nat} {N : BagNames}
    {checkE : Expr → Expr → ERes} {checkR0 : Expr → ERes} {t1 elTy : Ty}
    {e1 : Expr} {seen : List (Expr × Option Expr)}
    (h : finiteBagFold n N checkE checkR0 t1 elTy [] e1 = some seen) :
    e1 = .ADT N.leaf [t1] [] ∧ seen = [] := by
  cases e1 with
  | ADT cl tps args =>
    cases tps with
    | cons tl tps_r =>
      cases tps_r with
      | nil =>
        cases args with
        | nil =>
          rw [finiteBagFold.eq_1] at h
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          split at h
          · next hok =>
            cases h
            rcases hok with ⟨rfl, htl⟩
            have := tyEqG_eq htl; subst this
            exact ⟨rfl, rfl⟩
          · cases h
        | cons _ _ => fold_none h
      | cons _ _ => fold_none h
    | nil => fold_none h
  | _ => fold_none h

private lemma checkOrJoin_forall {n : Nat} {checkE : Expr → Expr → ERes}
    {seen : List (Expr × Option Expr)} {k0 k1' cond : Expr}
    (h : checkOrJoin n checkE seen k0 k1' cond = true) (hne : seen ≠ []) :
    (extractOrBranch cond).length = seen.length ∧
    ∀ i (hi : i < seen.length) (hbi : i < (extractOrBranch cond).length),
      ∃ lhs, (extractOrBranch cond)[i] = lhs.Equals k1' ∧
        (match seen[i].2 with
        | some sk1 => lhs = sk1
        | none => checkE seen[i].1 lhs ≠ .err) := by
  cases seen with
  | nil => exact absurd rfl hne
  | cons s0 srest =>
    simp only [checkOrJoin, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    rcases h with ⟨hlen, hall⟩
    refine ⟨hlen, fun i hi hbi => ?_⟩
    have hmem : ((s0 :: srest)[i], (extractOrBranch cond)[i]) ∈ (s0 :: srest).zip (extractOrBranch cond) := by
      have hz := List.getElem_mem (l := (s0 :: srest).zip (extractOrBranch cond)) (n := i)
        (by rw [List.length_zip, hlen, Nat.min_self]; exact hi)
      simpa [List.getElem_zip] using hz
    have hpair := hall _ hmem
    cases hbr : (extractOrBranch cond)[i] with
    | Equals lhs rhs =>
      rw [hbr] at hpair
      simp only [Bool.and_eq_true] at hpair
      have hrhs : rhs = k1' := exprEqG_eq hpair.1
      subst hrhs
      refine ⟨lhs, rfl, ?_⟩
      cases hs2 : (s0 :: srest)[i].2 with
      | some sk1 =>
        rw [hs2] at hpair
        exact exprEqG_eq hpair.2
      | none =>
        rw [hs2] at hpair
        intro hbad
        simp [hbad] at hpair
    | _ => rw [hbr] at hpair; simp at hpair

private lemma checkElemBranch_seen_prop {n : Nat} {leafId elemId : Id}
    {checkE : Expr → Expr → ERes} {checkR0 : Expr → ERes} {t' elTy : Ty} {k0 c0 elemE : Expr}
    {mk1 : Option Expr}
    (h : checkElemBranch n leafId elemId checkE checkR0 t' elTy k0 c0 elemE = some mk1) :
    (∀ ok1, mk1 = some ok1 → sizeOf ok1 < sizeOf elemE ∧ checkE k0 ok1 ≠ .err ∧ (∀ kt, checkE k0 ok1 = .ok kt → kt = elTy)) ∧
    (mk1 = none → checkR0 k0 ≠ .err ∧ (∀ kt, checkR0 k0 = .ok kt → kt = elTy)) := by
  by_cases hInt : ∃ i : Int, c0 = .IntegerLiteral i
  · rcases hInt with ⟨i, rfl⟩
    by_cases hi : 0 < i
    · simp only [checkElemBranch, hi, ↓reduceIte] at h
      cases elemE with
      | ADT c tps args =>
        cases tps with
        | nil => simp only at h; cases h
        | cons te tps_r =>
          cases tps_r with
          | cons _ _ => simp only at h; cases h
          | nil =>
            cases args with
            | nil => simp only at h; cases h
            | cons k1 args_r =>
              cases args_r with
              | nil => simp only at h; cases h
              | cons e_j args_r2 =>
                cases args_r2 with
                | cons _ _ => simp only at h; cases h
                | nil =>
                  cases e_j with
                  | IntegerLiteral j =>
                    simp only at h
                    split at h
                    · cases hm : checkE k0 k1 with
                      | err => simp only [hm] at h; cases h
                      | any =>
                        simp only [hm] at h; cases h
                        exact ⟨(fun _ hok => by cases hok; exact ⟨by simp +arith, by simp [hm], (fun _ hc => by rw [hm] at hc; cases hc)⟩), (fun hn => by cases hn)⟩
                      | ok kt =>
                        simp only [hm] at h
                        split at h
                        · next hkt =>
                          cases h
                          exact ⟨(fun _ hok => by cases hok; exact ⟨by simp +arith, by simp [hm], (fun _ hc => by rw [hm] at hc; cases hc; exact tyEqG_eq hkt)⟩), (fun hn => by cases hn)⟩
                        · cases h
                    · cases h
                  | _ => simp only at h; cases h
      | IfExpr cond thenn elze =>
        cases cond with
        | GreaterThan c1 e0_lit =>
          cases e0_lit with
          | IntegerLiteral z =>
            by_cases hz : z = 0
            · subst hz
              cases thenn with
              | ADT c te_tps args_t =>
                cases te_tps with
                | nil => simp only at h; cases h
                | cons te te_r =>
                  cases te_r with
                  | cons _ _ => simp only at h; cases h
                  | nil =>
                    cases args_t with
                    | nil => simp only at h; cases h
                    | cons k1 args_t1 =>
                      cases args_t1 with
                      | nil => simp only at h; cases h
                      | cons v1 args_t2 =>
                        cases args_t2 with
                        | cons _ _ => simp only at h; cases h
                        | nil =>
                          cases elze with
                          | ADT cl tl_tps args_l =>
                            cases tl_tps with
                            | nil => simp only at h; cases h
                            | cons tl tl_r =>
                              cases tl_r with
                              | cons _ _ => simp only at h; cases h
                              | nil =>
                                cases args_l with
                                | cons _ _ => simp only at h; cases h
                                | nil =>
                                  simp only at h
                                  split at h
                                  · cases hm : checkE k0 k1 with
                                    | err => simp only [hm] at h; cases h
                                    | any =>
                                      cases hc : checkE (.IntegerLiteral i) v1 with
                                      | err => simp only [hm, hc] at h; cases h
                                      | any =>
                                        simp only [hm, hc] at h
                                        split at h
                                        · cases h; exact ⟨(fun _ hok => by cases hok; exact ⟨by simp +arith, by simp [hm], (fun _ hok2 => by rw [hm] at hok2; cases hok2)⟩), (fun hn => by cases hn)⟩
                                        · cases h
                                      | ok tc =>
                                        cases tc with
                                        | IntegerType =>
                                          simp only [hm, hc] at h
                                          split at h
                                          · cases h; exact ⟨(fun _ hok => by cases hok; exact ⟨by simp +arith, by simp [hm], (fun _ hok2 => by rw [hm] at hok2; cases hok2)⟩), (fun hn => by cases hn)⟩
                                          · cases h
                                        | _ => simp only [hm, hc] at h; cases h
                                    | ok kt =>
                                      cases hc : checkE (.IntegerLiteral i) v1 with
                                      | err => simp only [hm, hc] at h; cases h
                                      | any =>
                                        simp only [hm, hc] at h
                                        split at h
                                        · next hboth =>
                                          simp only [Bool.and_eq_true] at hboth
                                          cases h; exact ⟨(fun _ hok => by cases hok; exact ⟨by simp +arith, by simp [hm], (fun _ hok2 => by rw [hm] at hok2; cases hok2; exact tyEqG_eq hboth.1)⟩), (fun hn => by cases hn)⟩
                                        · cases h
                                      | ok tc =>
                                        cases tc with
                                        | IntegerType =>
                                          simp only [hm, hc] at h
                                          split at h
                                          · next hboth =>
                                            simp only [Bool.and_eq_true] at hboth
                                            cases h; exact ⟨(fun _ hok => by cases hok; exact ⟨by simp +arith, by simp [hm], (fun _ hok2 => by rw [hm] at hok2; cases hok2; exact tyEqG_eq hboth.1)⟩), (fun hn => by cases hn)⟩
                                          · cases h
                                        | _ => simp only [hm, hc] at h; cases h
                                  · cases h
                          | _ => simp only at h; cases h
              | _ => simp only at h; cases h
            · cases z with
              | ofNat m => cases m with | zero => exact absurd rfl hz | succ _ => simp only at h; cases h
              | negSucc _ => simp only at h; cases h
          | _ => simp only at h; cases h
        | _ => simp only at h; cases h
      | _ => simp only at h; cases h
    · simp only [checkElemBranch, hi, ↓reduceIte] at h
      cases elemE with
      | ADT cl tps args =>
        cases tps with
        | nil => simp only at h; cases h
        | cons tl tps_r =>
          cases tps_r with
          | cons _ _ => simp only at h; cases h
          | nil =>
            cases args with
            | cons _ _ => simp only at h; cases h
            | nil =>
              simp only at h
              split at h
              · cases hr0 : checkR0 k0 with
                | err => simp only [hr0] at h; cases h
                | any => simp only [hr0] at h; cases h; exact ⟨(fun _ hok => by cases hok), (fun _ => ⟨by simp [hr0], (fun _ hc => by cases hc)⟩)⟩
                | ok kt =>
                  simp only [hr0] at h; split at h
                  · next hkt => cases h; exact ⟨(fun _ hok => by cases hok), (fun _ => ⟨by simp [hr0], (fun _ hc => by cases hc; exact tyEqG_eq hkt)⟩)⟩
                  · cases h
              · cases h
      | _ => simp only at h; cases h
  · have hNotInt : ∀ i : Int, c0 ≠ .IntegerLiteral i := fun i heq => hInt ⟨i, heq⟩
    rw [checkElemBranch_not_int hNotInt] at h
    cases elemE with
    | IfExpr cond thenn elze =>
      cases cond with
      | GreaterThan c1 e0_lit =>
        cases e0_lit with
        | IntegerLiteral z =>
          by_cases hz : z = 0
          · subst hz
            cases thenn with
            | ADT c te_tps args_t =>
              cases te_tps with
              | nil => simp only at h; cases h
              | cons te te_r =>
                cases te_r with
                | cons _ _ => simp only at h; cases h
                | nil =>
                  cases args_t with
                  | nil => simp only at h; cases h
                  | cons k1 args_t1 =>
                    cases args_t1 with
                    | nil => simp only at h; cases h
                    | cons v1 args_t2 =>
                      cases args_t2 with
                      | cons _ _ => simp only at h; cases h
                      | nil =>
                        cases elze with
                        | ADT cl tl_tps args_l =>
                          cases tl_tps with
                          | nil => simp only at h; cases h
                          | cons tl tl_r =>
                            cases tl_r with
                            | cons _ _ => simp only at h; cases h
                            | nil =>
                              cases args_l with
                              | cons _ _ => simp only at h; cases h
                              | nil =>
                                simp only at h
                                split at h
                                · cases hm : checkE k0 k1 with
                                  | err => simp only [hm] at h; cases h
                                  | any =>
                                    cases hc : checkE c0 v1 with
                                    | err => simp only [hm, hc] at h; cases h
                                    | any =>
                                      simp only [hm, hc] at h
                                      split at h
                                      · cases h; exact ⟨(fun _ hok => by cases hok; exact ⟨by simp +arith, by simp [hm], (fun _ hok2 => by rw [hm] at hok2; cases hok2)⟩), (fun hn => by cases hn)⟩
                                      · cases h
                                    | ok tc =>
                                      cases tc with
                                      | IntegerType =>
                                        simp only [hm, hc] at h
                                        split at h
                                        · cases h; exact ⟨(fun _ hok => by cases hok; exact ⟨by simp +arith, by simp [hm], (fun _ hok2 => by rw [hm] at hok2; cases hok2)⟩), (fun hn => by cases hn)⟩
                                        · cases h
                                      | _ => simp only [hm, hc] at h; cases h
                                  | ok kt =>
                                    cases hc : checkE c0 v1 with
                                    | err => simp only [hm, hc] at h; cases h
                                    | any =>
                                      simp only [hm, hc] at h
                                      split at h
                                      · next hboth =>
                                        simp only [Bool.and_eq_true] at hboth
                                        cases h; exact ⟨(fun _ hok => by cases hok; exact ⟨by simp +arith, by simp [hm], (fun _ hok2 => by rw [hm] at hok2; cases hok2; exact tyEqG_eq hboth.1)⟩), (fun hn => by cases hn)⟩
                                      · cases h
                                    | ok tc =>
                                      cases tc with
                                      | IntegerType =>
                                        simp only [hm, hc] at h
                                        split at h
                                        · next hboth =>
                                          simp only [Bool.and_eq_true] at hboth
                                          cases h; exact ⟨(fun _ hok => by cases hok; exact ⟨by simp +arith, by simp [hm], (fun _ hok2 => by rw [hm] at hok2; cases hok2; exact tyEqG_eq hboth.1)⟩), (fun hn => by cases hn)⟩
                                        · cases h
                                      | _ => simp only [hm, hc] at h; cases h
                                · cases h
                        | _ => simp only at h; cases h
            | _ => simp only at h; cases h
          · cases z with
            | ofNat m => cases m with | zero => exact absurd rfl hz | succ _ => simp only at h; cases h
            | negSucc _ => simp only at h; cases h
        | _ => simp only at h; cases h
      | _ => simp only at h; cases h
    | _ => simp only at h; cases h

private lemma finiteBagFold_elim_single {n : Nat} {N : BagNames}
    {checkE : Expr → Expr → ERes} {checkR0 : Expr → ERes} {t1 elTy : Ty}
    {k0 c0 e1 : Expr} {seen : List (Expr × Option Expr)}
    (h : finiteBagFold n N checkE checkR0 t1 elTy [.ExprPair k0 c0] e1 = some seen) :
    (∃ i k1, c0 = .IntegerLiteral i ∧ 0 < i ∧ e1 = .ADT N.elem [t1] [k1, .IntegerLiteral i] ∧
      checkE k0 k1 ≠ .err ∧ (∀ kt, checkE k0 k1 = .ok kt → kt = elTy) ∧ seen = [(k0, some k1)]) ∨
    (∃ elemE mk1, e1 = .ADT N.node [t1] [.IntegerLiteral 0, .ADT N.leaf [t1] [], elemE] ∧
      checkElemBranch n N.leaf N.elem checkE checkR0 t1 elTy k0 c0 elemE = some mk1 ∧
      seen = [(k0, mk1)]) ∨
    (∃ elemE mk1, e1 = (Expr.BooleanLiteral false).IfExpr (.ADT N.leaf [t1] [])
        (.ADT N.node [t1] [.IntegerLiteral 0, .ADT N.leaf [t1] [], elemE]) ∧
      checkElemBranch n N.leaf N.elem checkE checkR0 t1 elTy k0 c0 elemE = some mk1 ∧
      seen = [(k0, mk1)]) := by
  cases e1 with
  | ADT c tps args =>
    cases tps with
    | cons t0 tps_r =>
      cases tps_r with
      | nil =>
        cases args with
        | cons a1 args1 =>
          cases args1 with
          | cons a2 args2 =>
            cases args2 with
            | nil =>
              cases c0 with
              | IntegerLiteral i =>
                cases a2 with
                | IntegerLiteral j =>
                  rw [finiteBagFold.eq_2] at h
                  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
                  split at h
                  · next hhead =>
                    rcases hhead with ⟨⟨⟨hi, rfl⟩, ht0⟩, rfl⟩
                    have := tyEqG_eq ht0; subst this
                    cases hm : checkE k0 a1 with
                    | err => simp only [hm] at h; cases h
                    | any =>
                      simp only [hm] at h; cases h
                      exact .inl ⟨i, a1, rfl, hi, rfl, by simp [hm], (fun _ hc => by rw [hm] at hc; cases hc), rfl⟩
                    | ok kt =>
                      simp only [hm] at h
                      split at h
                      · next hkt =>
                        cases h
                        exact .inl ⟨i, a1, rfl, hi, rfl, by simp [hm], (fun _ hc => by rw [hm] at hc; cases hc; exact tyEqG_eq hkt), rfl⟩
                      · cases h
                  · cases h
                | _ => fold_none h
              | _ => fold_none h
            | cons a3 args3 =>
              cases args3 with
              | nil =>
                cases a1 with
                | IntegerLiteral z =>
                  by_cases hz : z = 0
                  · subst hz
                    cases a2 with
                    | ADT cl tl_tps tl_args =>
                      cases tl_tps with
                      | cons tl tl_r =>
                        cases tl_r with
                        | nil =>
                          cases tl_args with
                          | nil =>
                            rw [finiteBagFold.eq_3] at h
                            simp only [Bool.and_eq_true, beq_iff_eq] at h
                            split at h
                            · next hhead =>
                              rcases hhead with ⟨⟨⟨rfl, rfl⟩, ht0⟩, htl⟩
                              have h1 := tyEqG_eq ht0; have h2 := tyEqG_eq htl
                              subst t0; subst tl
                              cases hcb : checkElemBranch n N.leaf N.elem checkE checkR0 t1 elTy k0 c0 a3 with
                              | none => rw [hcb] at h; cases h
                              | some mk1 => rw [hcb] at h; cases h; exact .inr (.inl ⟨a3, mk1, rfl, hcb, rfl⟩)
                            · cases h
                          | cons _ _ => fold_none h
                        | cons _ _ => fold_none h
                      | nil => fold_none h
                    | _ => fold_none h
                  · cases z with
                    | ofNat m =>
                      cases m with
                      | zero => exact absurd rfl hz
                      | succ _ => fold_none h
                    | negSucc _ => fold_none h
                | _ => fold_none h
              | cons _ _ => fold_none h
          | nil => fold_none h
        | nil => fold_none h
      | cons _ _ => fold_none h
    | nil => fold_none h
  | IfExpr cond acc rhs =>
    cases rhs with
    | ADT cn tps args =>
      cases tps with
      | cons tn tps_r =>
        cases tps_r with
        | nil =>
          cases args with
          | cons a1 args1 =>
            cases args1 with
            | cons acc2 args2 =>
              cases args2 with
              | cons elemE args3 =>
                cases args3 with
                | nil =>
                  cases a1 with
                  | IntegerLiteral z =>
                    by_cases hz : z = 0
                    · subst hz
                      by_cases hcf : cond = .BooleanLiteral false
                      · subst hcf
                        rw [finiteBagFold.eq_4] at h
                        simp only [Bool.and_eq_true, beq_iff_eq] at h
                        split at h
                        · next hhead =>
                          rcases hhead with ⟨⟨rfl, htn⟩, hacc⟩
                          have htn_eq := tyEqG_eq htn; have hacc_eq := exprEqG_eq hacc
                          subst tn; subst acc2
                          cases hacc_fold : finiteBagFold n N checkE checkR0 t1 elTy [] acc with
                          | none => rw [hacc_fold] at h; cases h
                          | some s_acc =>
                            rw [hacc_fold] at h
                            obtain ⟨rfl, rfl⟩ := finiteBagFold_elim_nil hacc_fold
                            cases hcb : checkElemBranch n N.leaf N.elem checkE checkR0 t1 elTy k0 c0 elemE with
                            | none => rw [hcb] at h; cases h
                            | some mk1 =>
                              rw [hcb] at h
                              simp only [↓reduceIte] at h
                              cases h
                              exact .inr (.inr ⟨elemE, mk1, rfl, hcb, rfl⟩)
                        · cases h
                      · rw [finiteBagFold.eq_5] at h; (try (swap; exact hcf))
                        split at h
                        · cases hacc_fold : finiteBagFold n N checkE checkR0 t1 elTy [] acc with
                          | none => rw [hacc_fold] at h; cases h
                          | some s_acc =>
                            rw [hacc_fold] at h
                            obtain ⟨_, rfl⟩ := finiteBagFold_elim_nil hacc_fold
                            cases hcb' : checkElemBranch n N.leaf N.elem checkE checkR0 t1 elTy k0 c0 elemE <;> simp only [hcb'] at h <;> cases h
                        · cases h
                    · cases z with
                      | ofNat m =>
                        cases m with
                        | zero => exact absurd rfl hz
                        | succ _ => fold_none h
                      | negSucc _ => fold_none h
                  | _ => fold_none h
                | cons _ _ => fold_none h
              | nil => fold_none h
            | nil => fold_none h
          | nil => fold_none h
        | cons _ _ => fold_none h
      | nil => fold_none h
    | _ => fold_none h
  | _ => fold_none h

private lemma ite_prop_some_eq {α : Type*} {c : Prop} [Decidable c] {x y : α}
    (h : (if c then some x else none) = some y) : c ∧ x = y := by
  by_cases hc : c <;> simp [hc] at h ⊢
  exact h

private lemma finiteBagFold_elim_cons {n : Nat} {N : BagNames}
    {checkE : Expr → Expr → ERes} {checkR0 : Expr → ERes} {t1 elTy : Ty}
    {k0 c0 : Expr} {p2 : ExprPair} {rest2 : List ExprPair} {e1 : Expr}
    {seen : List (Expr × Option Expr)}
    (h : finiteBagFold n N checkE checkR0 t1 elTy (.ExprPair k0 c0 :: p2 :: rest2) e1 = some seen) :
    ∃ cond acc elemE seen_rest mk1,
      e1 = cond.IfExpr acc (.ADT N.node [t1] [.IntegerLiteral 0, acc, elemE]) ∧
      finiteBagFold n N checkE checkR0 t1 elTy (p2 :: rest2) acc = some seen_rest ∧
      seen_rest ≠ [] ∧
      checkElemBranch n N.leaf N.elem checkE checkR0 t1 elTy k0 c0 elemE = some mk1 ∧
      seen = (k0, mk1) :: seen_rest ∧
      ∃ k1',
        checkE k0 k1' ≠ .err ∧ (∀ kt, checkE k0 k1' = .ok kt → kt = elTy) ∧
        checkOrJoin n checkE seen_rest k0 k1' cond = true := by
  have hrest_len : ∀ {ps_a : List ExprPair} {e_a s_a},
      finiteBagFold n N checkE checkR0 t1 elTy ps_a e_a = some s_a → ps_a ≠ [] → s_a ≠ [] := by
    intro ps_a e_a s_a hfa hne
    cases ps_a with
    | nil => exact absurd rfl hne
    | cons p_a r_a =>
      rcases p_a with ⟨ka, ca⟩
      cases r_a with
      | nil =>
        rcases finiteBagFold_elim_single hfa with ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> simp
      | cons pa2 ra2 =>
        by_cases hcf : ∃ (cond acc rhs : Expr), e_a = cond.IfExpr acc rhs
        · rcases hcf with ⟨cond, acc, rhs, rfl⟩
          cases rhs <;> try (fold_none hfa)
          next cn tn_tps args_n =>
          cases tn_tps <;> try (fold_none hfa)
          next tn tn_r =>
          cases tn_r <;> try (fold_none hfa)
          cases args_n <;> try (fold_none hfa)
          next a1 args_n1 =>
          cases args_n1 <;> try (fold_none hfa)
          next acc2 args_n2 =>
          cases args_n2 <;> try (fold_none hfa)
          next elE args_n3 =>
          cases args_n3 <;> try (fold_none hfa)
          cases a1 <;> try (fold_none hfa)
          next z =>
          by_cases hz : z = 0
          · subst hz
            by_cases hbf : cond = .BooleanLiteral false
            · subst hbf; rw [finiteBagFold.eq_4] at hfa
              split at hfa <;> try cases hfa
              cases hff : finiteBagFold n N checkE checkR0 t1 elTy (pa2 :: ra2) acc with
              | none => rw [hff] at hfa; cases hfa
              | some sr =>
                rw [hff] at hfa
                cases sr with
                | nil =>
                  cases hcb' : checkElemBranch n N.leaf N.elem checkE checkR0 t1 elTy ka ca elE with
                  | none => simp only [hcb'] at hfa; cases hfa
                  | some mk' =>
                    simp only [hcb'] at hfa
                    obtain ⟨_, h_eq⟩ := ite_prop_some_eq hfa
                    cases h_eq; simp
                | cons s0 sr' =>
                  cases hcb' : checkElemBranch n N.leaf N.elem checkE checkR0 t1 elTy ka ca elE with
                  | none => simp only [hcb'] at hfa; cases hfa
                  | some mk' =>
                    simp only [hcb'] at hfa
                    cases mk' with
                    | none => obtain ⟨_, h_eq⟩ := ite_prop_some_eq hfa; cases h_eq; simp
                    | some k' => obtain ⟨_, h_eq⟩ := ite_prop_some_eq hfa; cases h_eq; simp
            · rw [finiteBagFold.eq_5] at hfa; (try (swap; exact hbf))
              split at hfa <;> try cases hfa
              cases hff : finiteBagFold n N checkE checkR0 t1 elTy (pa2 :: ra2) acc with
              | none => rw [hff] at hfa; cases hfa
              | some sr =>
                rw [hff] at hfa
                cases sr with
                | nil =>
                  cases hcb' : checkElemBranch n N.leaf N.elem checkE checkR0 t1 elTy ka ca elE with
                  | none => simp only [hcb'] at hfa; cases hfa
                  | some mk' =>
                    simp only [hcb'] at hfa
                    obtain ⟨_, h_eq⟩ := ite_prop_some_eq hfa
                    cases h_eq; simp
                | cons s0 sr' =>
                  cases hcb' : checkElemBranch n N.leaf N.elem checkE checkR0 t1 elTy ka ca elE with
                  | none => simp only [hcb'] at hfa; cases hfa
                  | some mk' =>
                    simp only [hcb'] at hfa
                    cases mk' with
                    | none => obtain ⟨_, h_eq⟩ := ite_prop_some_eq hfa; cases h_eq; simp
                    | some k' => obtain ⟨_, h_eq⟩ := ite_prop_some_eq hfa; cases h_eq; simp
          · cases z with
            | ofNat m => cases m with | zero => exact absurd rfl hz | succ _ => fold_none hfa
            | negSucc _ => fold_none hfa
        · cases e_a with
          | IfExpr _ _ _ => exfalso; exact hcf ⟨_, _, _, rfl⟩
          | _ => fold_none hfa
  cases e1 with
  | IfExpr cond acc rhs =>
    cases rhs with
    | ADT cn tps args =>
      cases tps with
      | cons tn tps_r =>
        cases tps_r with
        | nil =>
          cases args with
          | cons a1 args1 =>
            cases args1 with
            | cons acc2 args2 =>
              cases args2 with
              | cons elemE args3 =>
                cases args3 with
                | nil =>
                  cases a1 with
                  | IntegerLiteral z =>
                    by_cases hz : z = 0
                    · subst hz
                      by_cases hcf : cond = .BooleanLiteral false
                      · subst hcf
                        rw [finiteBagFold.eq_4] at h
                        simp only [Bool.and_eq_true, beq_iff_eq] at h
                        split at h
                        · next hhead =>
                          rcases hhead with ⟨⟨rfl, htn⟩, hacc⟩
                          have htn_eq := tyEqG_eq htn; have hacc_eq := exprEqG_eq hacc
                          subst tn; subst acc2
                          cases hacc_fold : finiteBagFold n N checkE checkR0 t1 elTy (p2 :: rest2) acc with
                          | none => rw [hacc_fold] at h; cases h
                          | some seen_rest =>
                            rw [hacc_fold] at h
                            have hne_sr : seen_rest ≠ [] := hrest_len hacc_fold (by simp)
                            cases hcb : checkElemBranch n N.leaf N.elem checkE checkR0 t1 elTy k0 c0 elemE with
                            | none => rw [hcb] at h; cases h
                            | some mk1 =>
                              rw [hcb] at h
                              cases hsr : seen_rest with
                              | nil => exact absurd hsr hne_sr
                              | cons s0 sr =>
                                rw [hsr] at h
                                cases mk1 with
                                | some k1 =>
                                  simp only at h
                                  obtain ⟨hcj, h_eq⟩ := ite_prop_some_eq h
                                  cases h_eq
                                  have hsp := (checkElemBranch_seen_prop hcb).1 k1 rfl
                                  rw [← hsr] at hcj
                                  exact ⟨.BooleanLiteral false, acc, elemE, seen_rest, some k1, rfl, hacc_fold, hne_sr, hcb, by rw [hsr], k1, hsp.2.1, hsp.2.2, hcj⟩
                                | none =>
                                  exfalso
                                  simp [extractOrBranch] at h
                        · cases h
                      · rw [finiteBagFold.eq_5] at h; (try (swap; exact hcf))
                        simp only [Bool.and_eq_true, beq_iff_eq] at h
                        split at h
                        · next hhead =>
                          rcases hhead with ⟨⟨rfl, htn⟩, hacc⟩
                          have htn_eq := tyEqG_eq htn; have hacc_eq := exprEqG_eq hacc
                          subst tn; subst acc2
                          cases hacc_fold : finiteBagFold n N checkE checkR0 t1 elTy (p2 :: rest2) acc with
                          | none => rw [hacc_fold] at h; cases h
                          | some seen_rest =>
                            rw [hacc_fold] at h
                            have hne_sr : seen_rest ≠ [] := hrest_len hacc_fold (by simp)
                            cases hcb : checkElemBranch n N.leaf N.elem checkE checkR0 t1 elTy k0 c0 elemE with
                            | none => rw [hcb] at h; cases h
                            | some mk1 =>
                              rw [hcb] at h
                              cases hsr : seen_rest with
                              | nil => exact absurd hsr hne_sr
                              | cons s0 sr =>
                                rw [hsr] at h
                                cases mk1 with
                                | some k1 =>
                                  simp only at h
                                  obtain ⟨hcj, h_eq⟩ := ite_prop_some_eq h
                                  cases h_eq
                                  have hsp := (checkElemBranch_seen_prop hcb).1 k1 rfl
                                  rw [← hsr] at hcj
                                  exact ⟨cond, acc, elemE, seen_rest, some k1, rfl, hacc_fold, hne_sr, hcb, by rw [hsr], k1, hsp.2.1, hsp.2.2, hcj⟩
                                | none =>
                                  simp only at h
                                  obtain ⟨hcondOk, h_eq⟩ := ite_prop_some_eq h
                                  cases h_eq
                                  cases hbh : (extractOrBranch cond).head? with
                                  | none => simp [hbh] at hcondOk
                                  | some br0 =>
                                    cases br0 with
                                    | Equals lhs0 rhs0 =>
                                      simp only [hbh, Bool.and_eq_true] at hcondOk
                                      rw [← hsr] at hcondOk
                                      have hne_r : checkE k0 rhs0 ≠ .err := by
                                        intro hbad; simp [hbad] at hcondOk
                                      have hok_r : ∀ kt, checkE k0 rhs0 = .ok kt → kt = elTy := by
                                        intro kt hkt; revert hcondOk; simp [hkt]; intro _ hb _; exact tyEqG_eq hb
                                      exact ⟨cond, acc, elemE, seen_rest, none, rfl, hacc_fold, hne_sr, hcb, by rw [hsr], rhs0,
                                        hne_r, hok_r, hcondOk.2.2⟩
                                    | _ => simp only [hbh, Bool.and_false] at hcondOk; cases hcondOk
                        · cases h
                    · cases z with
                      | ofNat m =>
                        cases m with
                        | zero => exact absurd rfl hz
                        | succ _ => fold_none h
                      | negSucc _ => fold_none h
                  | _ => fold_none h
                | cons _ _ => fold_none h
              | nil => fold_none h
            | nil => fold_none h
          | nil => fold_none h
        | cons _ _ => fold_none h
      | nil => fold_none h
    | _ => fold_none h
  | _ => fold_none h

private lemma finiteBagFold_seen_props {n : Nat} {N : BagNames}
    {checkE : Expr → Expr → ERes} {checkR0 : Expr → ERes} {t1 elTy : Ty} :
    ∀ (ps : List ExprPair) (e1 : Expr) (seen : List (Expr × Option Expr)),
      finiteBagFold n N checkE checkR0 t1 elTy ps e1 = some seen →
      seen.length = ps.length ∧
      (∀ i (hi : i < ps.length) (hsi : i < seen.length),
        seen[i].1 = ps[i].1 ∧
        match seen[i].2 with
        | some ok1 => sizeOf ok1 < sizeOf e1 ∧ checkE ps[i].1 ok1 ≠ .err ∧ (∀ kt, checkE ps[i].1 ok1 = .ok kt → kt = elTy)
        | none => checkR0 ps[i].1 ≠ .err ∧ (∀ kt, checkR0 ps[i].1 = .ok kt → kt = elTy)) := by
  intro ps
  induction ps with
  | nil =>
    intro e1 seen h
    obtain ⟨rfl, rfl⟩ := finiteBagFold_elim_nil h
    exact ⟨rfl, fun i hi => by simp at hi⟩
  | cons p rest ih =>
    intro e1 seen h
    rcases p with ⟨k0, c0⟩
    cases rest with
    | nil =>
      rcases finiteBagFold_elim_single h with
        ⟨i, k1, _, _, rfl, hne, hkt, rfl⟩ | ⟨elemE, mk1, rfl, hcb, rfl⟩ | ⟨elemE, mk1, rfl, hcb, rfl⟩
      · refine ⟨rfl, fun idx hi hsi => ?_⟩
        have : idx = 0 := by simp at hi; omega
        subst this; exact ⟨rfl, by simp +arith, hne, hkt⟩
      · refine ⟨rfl, fun idx hi hsi => ?_⟩
        have : idx = 0 := by simp at hi; omega
        subst this; refine ⟨rfl, ?_⟩
        have hsp := checkElemBranch_seen_prop hcb
        cases mk1 with
        | some ok1 => have ho := hsp.1 ok1 rfl; exact ⟨by have := ho.1; simp +arith; omega, ho.2.1, ho.2.2⟩
        | none => exact hsp.2 rfl
      · refine ⟨rfl, fun idx hi hsi => ?_⟩
        have : idx = 0 := by simp at hi; omega
        subst this; refine ⟨rfl, ?_⟩
        have hsp := checkElemBranch_seen_prop hcb
        cases mk1 with
        | some ok1 => have ho := hsp.1 ok1 rfl; exact ⟨by have := ho.1; simp +arith; omega, ho.2.1, ho.2.2⟩
        | none => exact hsp.2 rfl
    | cons p2 rest2 =>
      obtain ⟨cond, acc, elemE, seen_rest, mk1, rfl, hacc_fold, _, hcb, rfl, _⟩ :=
        finiteBagFold_elim_cons h
      obtain ⟨hlen, hrest_p⟩ := ih acc seen_rest hacc_fold
      refine ⟨by simp [hlen], fun idx hi hsi => ?_⟩
      cases idx with
      | zero =>
        refine ⟨rfl, ?_⟩
        have hsp := checkElemBranch_seen_prop hcb
        cases mk1 with
        | some ok1 => have ho := hsp.1 ok1 rfl; exact ⟨by have := ho.1; simp +arith; omega, ho.2.1, ho.2.2⟩
        | none => exact hsp.2 rfl
      | succ j =>
        have hj_p : j < (p2 :: rest2).length := by simp only [List.length_cons] at hi ⊢; omega
        have hj_sr : j < seen_rest.length := by simp only [List.length_cons] at hsi ⊢; omega
        obtain ⟨h1, h2⟩ := hrest_p j hj_p hj_sr
        simp only [List.getElem_cons_succ]
        refine ⟨h1, ?_⟩
        cases h2_eq : seen_rest[j].2 with
        | some ok1 =>
          rw [h2_eq] at h2
          exact ⟨by have := h2.1; simp +arith; omega, h2.2.1, h2.2.2⟩
        | none =>
          rw [h2_eq] at h2
          exact h2

theorem finiteBagFold_fwd {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {tparamsOpt : Option (List Id)} {rk rfo ck cfo : List Id} {n : Nat}
    {env : List (Id × Ty)} {base0 t1 K0 : Ty} {e0_top e1_top : Expr}
    {env0 env1 : Env} :
    ∀ (ps : List ExprPair) (e1 : Expr) (seen : List (Expr × Option Expr)),
      K0 = erase (O.resolve (env_types env0) base0) →
      noBagKeyTy (lookupSortKey hG.keySorts) K0 = true →
      erase (O.resolve (env_types env1) t1) = encTy N K0 →
      GenEnvRelFor O hG tparamsOpt rk rfo env e0_top e1_top env0 env1 →
      (∀ p ∈ ps, (∀ x, p.1 = .Variable x → occurs_free x e0_top = true) ∧
                 (∀ x, p.2 = .Variable x → occurs_free x e0_top = true)) →
      (∀ x, occurs_free x e1 = true → occurs_free x e1_top = true) →
      finiteBagBackwardSafe env ps = true →
      finiteBagFold n N
        (fun a0 a1 => checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env a0 a1 false)
        (fun a0 => checkR0Expr (ctxWith hG ck cfo) tparamsOpt (n + exprSize a0 + 20) env a0)
        t1 (erase base0) ps e1 = some seen →
      ∀ {fuel0 : Int} {xs0 : List BagEntry},
      eval_bag_entries O R0.program false fuel0 env0 [] ps = .Ok xs0 →
      (∀ (a0 a1 : Expr) (r : ERes), (∃ p ∈ ps, a0 = p.1 ∨ a0 = p.2) → sizeOf a1 < sizeOf e1 →
        checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env a0 a1 false = r → r ≠ .err →
        ∀ {v0 : Value}, eval O R0.program false fuel0 env0 a0 = .Ok v0 →
        ∃ T fuel1 v1, r = .ok T ∧ eval O Re.program false fuel1 env1 a1 = .Ok v1 ∧
          GenValRel O hG (erase (O.resolve (env_types env0) T)) v0 v1) →
      ∃ fuel1 v1, 0 < fuel1 ∧ eval O Re.program false fuel1 env1 e1 = .Ok v1 ∧
        Canon valEq (KeyVal R0.ctors R0.sorts K0) xs0 ∧
        ∃ ys0, Canon valEq (KeyVal Re.ctors Re.sorts K0) ys0 ∧
          Enc O Re.program N (KeyVal Re.ctors Re.sorts K0) valEq ys0 v1 ∧
          ∀ w, KeyVal R0.ctors R0.sorts K0 w → mult valEq xs0 w = mult valEq ys0 w := by
  intro ps
  induction ps with
  | nil =>
    intro e1 seen hK_def hK_nb ht1_enc hEnv hFree_ps hFree_e1 hSafe hfold fuel0 xs0 hEnt hSub_fwd
    obtain ⟨rfl, rfl⟩ := finiteBagFold_elim_nil hfold
    rw [eval_bag_entries] at hEnt; cases hEnt
    have hdist := (bagsCheck_sound hG.hbags).1
    have hve : eval O Re.program false 1 env1 (.ADT N.leaf [t1] []) = .Ok (.ADTV N.leaf [encTy N K0] []) := by
      rw [← ht1_enc]
      exact construct_leaf_unguarded hO hdist (bags_hasBags hG) (bags_hasSort hG) (by omega) env1 t1
    exact ⟨1, _, by omega, hve, trivial, [], trivial, enc_empty [encTy N K0], fun _ _ => rfl⟩
  | cons p rest ih =>
    intro e1 seen hK_def hK_nb ht1_enc hEnv hFree_ps hFree_e1 hSafe hfold fuel0 xs0 hEnt hSub_fwd
    rcases p with ⟨k0, c0⟩
    have hdist := (bagsCheck_sound hG.hbags).1
    have hbags := bags_hasBags hG
    have hsort := bags_hasSort hG
    have hKeyEq0 := keyVal_keyEq hO R0.program K0
    have hKeyEq1 := keyVal_keyEq hO Re.program K0
    have hK_er : erase (O.resolve (env_types env0) (erase base0)) = K0 := by
      rw [erase_resolve_erase hO, hK_def]
    rw [eval_bag_entries] at hEnt
    cases hk0_ev : eval O R0.program false fuel0 env0 k0 with
    | Stuck => rw [hk0_ev] at hEnt; cases hEnt
    | OutOfFuel => rw [hk0_ev] at hEnt; cases hEnt
    | Ok kv0 =>
      rw [hk0_ev, Semantics.eval_int] at hEnt
      cases hc0_ev : eval O R0.program false fuel0 env0 c0 with
      | Stuck => rw [hc0_ev] at hEnt; cases hEnt
      | OutOfFuel => rw [hc0_ev] at hEnt; cases hEnt
      | Ok cv_val =>
        rw [hc0_ev] at hEnt
        cases cv_val with
        | IntV cv0 =>
          simp only at hEnt
          rw [bag_set_nil_eq] at hEnt
          simp only at hEnt
          cases rest with
          | nil =>
            rw [eval_bag_entries] at hEnt; cases hEnt
            rcases finiteBagFold_elim_single hfold with
              ⟨i, k1, rfl, hi, rfl, hne, hkt, rfl⟩ | ⟨elemE, mk1, rfl, hcb, rfl⟩ | ⟨elemE, mk1, rfl, hcb, rfl⟩
            · rw [eval] at hc0_ev; cases hc0_ev
              simp only [hi, ↓reduceIte]
              have hsz_k : sizeOf k1 < sizeOf (Expr.ADT N.elem [t1] [k1, .IntegerLiteral cv0]) := by simp +arith
              obtain ⟨Tk, fuelk, kv1, hrk, hvk1, hrelk⟩ :=
                hSub_fwd k0 k1 _ ⟨.ExprPair k0 (.IntegerLiteral cv0), List.mem_cons_self, Or.inl rfl⟩ hsz_k rfl hne hk0_ev
              have hTk : Tk = erase base0 := hkt Tk hrk
              subst hTk
              rw [hK_er] at hrelk
              obtain ⟨rfl, hkv0_R0⟩ := valRel_noBagKey_eq_and_keyVal hO hG (sizeOf kv0 + 1) K0 kv0 kv1 (by omega) hK_nb (genValRel_to_valRel_noBagKey hO hG hK_nb hrelk)
              have hkv0_Re : KeyVal Re.ctors Re.sorts K0 kv0 := (keyVal_R0_iff_Re hG hK_nb).1 hkv0_R0
              have hve : eval O Re.program false (max fuelk 1) env1 (.ADT N.elem [t1] [k1, .IntegerLiteral cv0]) =
                  .Ok (.ADTV N.elem [encTy N K0] [kv0, .IntV cv0]) := by
                rw [← ht1_enc]
                exact construct_elem_unguarded hO hdist hbags hsort (by omega) env1 t1 k1 (.IntegerLiteral cv0) kv0
                  ((Inox.Bridge.eval_mono_all hO (le_max_left _ _) _ _).ok hvk1) (by rw [eval]) (by omega)
              obtain ⟨hCan1, hEnc1⟩ := enc_elem_ite (N := N) hKeyEq1 hkv0_Re cv0 [encTy N K0] [encTy N K0]
              simp only [hi, ↓reduceIte] at hCan1 hEnc1
              exact ⟨max fuelk 1, _, by omega, hve, ⟨hkv0_R0, hi, rfl, trivial⟩, [.BagEntry kv0 cv0], hCan1, hEnc1, fun _ _ => rfl⟩
            · have hSub_cb : ∀ (a0 a1 : Expr) (r : ERes), (a0 = k0 ∨ a0 = c0) → sizeOf a1 < sizeOf elemE →
                  checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env a0 a1 false = r → r ≠ .err →
                  ∀ {v0 : Value}, eval O R0.program false fuel0 env0 a0 = .Ok v0 →
                  ∃ T fuel1 v1, r = .ok T ∧ eval O Re.program false fuel1 env1 a1 = .Ok v1 ∧
                    GenValRel O hG (erase (O.resolve (env_types env0) T)) v0 v1 := by
                intro a0 a1 r ha0 hsz
                exact hSub_fwd a0 a1 r ⟨.ExprPair k0 c0, List.mem_cons_self, ha0⟩ (by simp +arith; omega)
              obtain ⟨fuel_el, ve, hfel, helem_ev, _, _, hCan_el, hEnc_el⟩ :=
                checkElemBranch_fwd (rk := rk) (rfo := rfo) hO hK_def hK_nb ht1_enc hcb hk0_ev hc0_ev hSub_cb
              have hve : eval O Re.program false fuel_el env1 (.ADT N.node [t1] [.IntegerLiteral 0, .ADT N.leaf [t1] [], elemE]) =
                  .Ok (.ADTV N.node [encTy N K0] [.IntV 0, .ADTV N.leaf [encTy N K0] [], ve]) := by
                rw [← ht1_enc]
                apply construct_node_unguarded hO hdist hbags hsort hfel env1 t1 (.IntegerLiteral 0) (.ADT N.leaf [t1] []) elemE 0 _ ve (by rw [eval]) _ helem_ev
                rw [ht1_enc]; rw [← ht1_enc]; exact construct_leaf_unguarded hO hdist hbags hsort hfel env1 t1
              have hCan0 : Canon valEq (KeyVal R0.ctors R0.sorts K0) (if 0 < cv0 then [.BagEntry kv0 cv0] else []) := by
                by_cases hpos : 0 < cv0
                · simp only [hpos, ↓reduceIte]
                  have hkv0_Re := canon_key hCan_el (x := kv0) (n := cv0) (by simp [hpos])
                  exact ⟨(keyVal_R0_iff_Re hG hK_nb).2 hkv0_Re, hpos, rfl, trivial⟩
                · simp [hpos]; trivial
              have hEnc_u := enc_union hKeyEq1 (show Canon valEq (KeyVal Re.ctors Re.sorts K0) [] from trivial) hCan_el (enc_empty [encTy N K0]) hEnc_el [encTy N K0]
              have hCan_u := canon_addAll hKeyEq1 (acc := []) (by trivial) hCan_el
              have hmult_u : ∀ w, KeyVal R0.ctors R0.sorts K0 w →
                  mult valEq (if 0 < cv0 then [.BagEntry kv0 cv0] else []) w =
                  mult valEq (addAll valEq [] (if 0 < cv0 then [.BagEntry kv0 cv0] else [])) w := by
                intro w hw
                rw [mult_addAll hKeyEq1 (acc := []) (by trivial) hCan_el ((keyVal_R0_iff_Re hG hK_nb).1 hw)]
                simp [mult]
              exact ⟨fuel_el, _, hfel, hve, hCan0, _, hCan_u, hEnc_u, hmult_u⟩
            · have hSub_cb : ∀ (a0 a1 : Expr) (r : ERes), (a0 = k0 ∨ a0 = c0) → sizeOf a1 < sizeOf elemE →
                  checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env a0 a1 false = r → r ≠ .err →
                  ∀ {v0 : Value}, eval O R0.program false fuel0 env0 a0 = .Ok v0 →
                  ∃ T fuel1 v1, r = .ok T ∧ eval O Re.program false fuel1 env1 a1 = .Ok v1 ∧
                    GenValRel O hG (erase (O.resolve (env_types env0) T)) v0 v1 := by
                intro a0 a1 r ha0 hsz
                exact hSub_fwd a0 a1 r ⟨.ExprPair k0 c0, List.mem_cons_self, ha0⟩ (by simp +arith; omega)
              obtain ⟨fuel_el, ve, hfel, helem_ev, _, _, hCan_el, hEnc_el⟩ :=
                checkElemBranch_fwd (rk := rk) (rfo := rfo) hO hK_def hK_nb ht1_enc hcb hk0_ev hc0_ev hSub_cb
              have hve : eval O Re.program false fuel_el env1
                  ((Expr.BooleanLiteral false).IfExpr (.ADT N.leaf [t1] [])
                    (.ADT N.node [t1] [.IntegerLiteral 0, .ADT N.leaf [t1] [], elemE])) =
                  .Ok (.ADTV N.node [encTy N K0] [.IntV 0, .ADTV N.leaf [encTy N K0] [], ve]) := by
                rw [eval]
                have hbf : eval_bool O Re.program false fuel_el env1 (.BooleanLiteral false) = .Ok false := by
                  simp [eval_bool, eval]
                rw [hbf]
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [← ht1_enc]
                apply construct_node_unguarded hO hdist hbags hsort hfel env1 t1 (.IntegerLiteral 0) (.ADT N.leaf [t1] []) elemE 0 _ ve (by rw [eval]) _ helem_ev
                rw [ht1_enc]; rw [← ht1_enc]; exact construct_leaf_unguarded hO hdist hbags hsort hfel env1 t1
              have hCan0 : Canon valEq (KeyVal R0.ctors R0.sorts K0) (if 0 < cv0 then [.BagEntry kv0 cv0] else []) := by
                by_cases hpos : 0 < cv0
                · simp only [hpos, ↓reduceIte]
                  have hkv0_Re := canon_key hCan_el (x := kv0) (n := cv0) (by simp [hpos])
                  exact ⟨(keyVal_R0_iff_Re hG hK_nb).2 hkv0_Re, hpos, rfl, trivial⟩
                · simp [hpos]; trivial
              have hEnc_u := enc_union hKeyEq1 (show Canon valEq (KeyVal Re.ctors Re.sorts K0) [] from trivial) hCan_el (enc_empty [encTy N K0]) hEnc_el [encTy N K0]
              have hCan_u := canon_addAll hKeyEq1 (acc := []) (by trivial) hCan_el
              have hmult_u : ∀ w, KeyVal R0.ctors R0.sorts K0 w →
                  mult valEq (if 0 < cv0 then [.BagEntry kv0 cv0] else []) w =
                  mult valEq (addAll valEq [] (if 0 < cv0 then [.BagEntry kv0 cv0] else [])) w := by
                intro w hw
                rw [mult_addAll hKeyEq1 (acc := []) (by trivial) hCan_el ((keyVal_R0_iff_Re hG hK_nb).1 hw)]
                simp [mult]
              exact ⟨fuel_el, _, hfel, hve, hCan0, _, hCan_u, hEnc_u, hmult_u⟩
          | cons p2 rest2 =>
            obtain ⟨cond, acc, elemE, seen_rest, mk1, rfl, hacc_fold, hne_sr, hcb, rfl, k1', hne_k1', hok_k1', hcj⟩ :=
              finiteBagFold_elim_cons hfold
            have hAll_varOrLit := finiteBagBackwardSafe_all_varOrPureLit hSafe
            have hSafe_rest := finiteBagBackwardSafe_tail hSafe
            have hSeen_props := finiteBagFold_seen_props (p2 :: rest2) acc seen_rest hacc_fold
            have hCJ := checkOrJoin_forall hcj hne_sr
            have hMem_ok := eval_bag_entries_mem_ok hEnt
            have hlen_pos : 0 < (extractOrBranch cond).length := by rw [hCJ.1, hSeen_props.1]; simp
            have hbr0_ex := hCJ.2 0 (by rw [hSeen_props.1]; simp) hlen_pos
            rcases hbr0_ex with ⟨lhs0, hbr0_eq, _⟩
            have hk0_varLit : isVarOrPureLit env k0 = true := (hAll_varOrLit ⟨k0, c0⟩ List.mem_cons_self).1
            have hk1'_is_k0 : k1' = k0 := by
              cases n with
              | zero => rw [checkMatchExprWith.eq_1] at hne_k1'; exact absurd rfl hne_k1'
              | succ m => exact (isVarOrPureLit_checkMatch_ne_err hk0_varLit rfl hne_k1').1
            subst k1'
            have hbr0_mem : (lhs0.Equals k0) ∈ extractOrBranch cond := by
              rw [← hbr0_eq]; exact List.getElem_mem hlen_pos
            have hof_k1' : ∀ x, k0 = .Variable x → occurs_free x e1_top = true := by
              intro x hx
              have hof_br : occurs_free x (lhs0.Equals k0) = true := by
                rw [hx]; simp only [occurs_free, decide_true, Bool.or_true]
              have hof_cond := occurs_free_extractOrBranch hbr0_mem hof_br
              exact hFree_e1 x (by simp only [occurs_free, hof_cond, Bool.true_or])
            obtain ⟨Tk0, kv0_p, kv1_p, hr_k0, _, hk0_any, hk1'_any, hrel_k0⟩ :=
              eval_varOrPureLit hO hEnv hk0_varLit (hFree_ps ⟨k0, c0⟩ List.mem_cons_self).1 hof_k1' rfl hne_k1'
            have hk0_eq : kv0_p = kv0 := by
              have := hk0_any fuel0; rw [hk0_ev] at this; cases this; rfl
            subst kv0_p
            have hTk0_eq : Tk0 = erase base0 := hok_k1' Tk0 hr_k0
            subst hTk0_eq
            rw [hK_er] at hrel_k0
            obtain ⟨hkv_eq_f, hkv0_R0⟩ := valRel_noBagKey_eq_and_keyVal hO hG (sizeOf kv0 + 1) K0 kv0 kv1_p (by omega) hK_nb (genValRel_to_valRel_noBagKey hO hG hK_nb hrel_k0)
            subst kv1_p
            have hkv0_Re : KeyVal Re.ctors Re.sorts K0 kv0 := (keyVal_R0_iff_Re hG hK_nb).1 hkv0_R0
            have hRest_data : ∀ j (hj : j < (p2 :: rest2).length),
                ∃ (okv : Value) (ocv : Int) (lhs_j : Expr),
                  eval O R0.program false fuel0 env0 (p2 :: rest2)[j].1 = .Ok okv ∧
                  eval O R0.program false fuel0 env0 (p2 :: rest2)[j].2 = .Ok (.IntV ocv) ∧
                  KeyVal R0.ctors R0.sorts K0 okv ∧
                  KeyVal Re.ctors Re.sorts K0 okv ∧
                  (∃ hbi : j < (extractOrBranch cond).length, (extractOrBranch cond)[j] = lhs_j.Equals k0) ∧
                  (∀ f, eval O Re.program false f env1 lhs_j = .Ok okv) := by
              intro j hj
              have hmem_p : (p2 :: rest2)[j] ∈ p2 :: rest2 := List.getElem_mem hj
              obtain ⟨okv, ocv, hok_ev, hoc_ev⟩ := hMem_ok _ hmem_p
              have hsi : j < seen_rest.length := by rw [hSeen_props.1]; exact hj
              have hbi : j < (extractOrBranch cond).length := by rw [hCJ.1]; exact hsi
              obtain ⟨lhs_j, hbr_j, hlhs_info⟩ := hCJ.2 j hsi hbi
              have hsp_j := hSeen_props.2 j hj hsi
              have hne_j : checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env (p2 :: rest2)[j].1 lhs_j false ≠ .err := by
                cases hmk_j : seen_rest[j].2 with
                | some sk1 =>
                  rw [hmk_j] at hlhs_info hsp_j
                  subst hlhs_info
                  exact hsp_j.2.2.1
                | none =>
                  rw [hmk_j] at hlhs_info hsp_j
                  rw [← hsp_j.1]; exact hlhs_info
              have hvarLit_j : isVarOrPureLit env (p2 :: rest2)[j].1 = true :=
                (hAll_varOrLit _ (List.mem_cons_of_mem _ hmem_p)).1
              have hbrj_mem : (lhs_j.Equals k0) ∈ extractOrBranch cond := by
                rw [← hbr_j]; exact List.getElem_mem hbi
              have hlhs_is_k : lhs_j = (p2 :: rest2)[j].1 := by
                cases n with
                | zero => rw [checkMatchExprWith.eq_1] at hne_j; exact absurd rfl hne_j
                | succ m => exact (isVarOrPureLit_checkMatch_ne_err hvarLit_j rfl hne_j).1
              have hof_lhs_j : ∀ x, (p2 :: rest2)[j].1 = .Variable x → occurs_free x e1_top = true := by
                intro x hx
                have hof_br : occurs_free x (lhs_j.Equals k0) = true := by
                  rw [hlhs_is_k, hx]; simp only [occurs_free, decide_true, Bool.true_or]
                have hof_cond := occurs_free_extractOrBranch hbrj_mem hof_br
                exact hFree_e1 x (by simp only [occurs_free, hof_cond, Bool.true_or])
              obtain ⟨Tj, ov0, ov1, hr_j, hlhs_eq, hokj_any, hlhsj_any, hrel_j⟩ :=
                eval_varOrPureLit hO hEnv hvarLit_j (hFree_ps _ (List.mem_cons_of_mem _ hmem_p)).1 hof_lhs_j rfl hne_j
              have hov_eq : ov0 = okv := by have := hokj_any fuel0; rw [hok_ev] at this; cases this; rfl
              subst ov0
              have hTj_eq : Tj = erase base0 := by
                cases hmk_j : seen_rest[j].2 with
                | some sk1 =>
                  rw [hmk_j] at hlhs_info hsp_j
                  subst hlhs_info
                  exact hsp_j.2.2.2 _ hr_j
                | none =>
                  rw [hmk_j] at hsp_j
                  have hsp_r0 := hsp_j.2
                  rw [hlhs_eq] at hr_j hne_j
                  cases n with
                  | zero => rw [checkMatchExprWith.eq_1] at hr_j; cases hr_j
                  | succ m =>
                    obtain ⟨_, T_m, hrm_eq, hvm, _⟩ := isVarOrPureLit_checkMatch_ne_err hvarLit_j hr_j (by simp)
                    injection hrm_eq with hTj_m; subst T_m
                    obtain ⟨T_r, hr0_eq, hvr, _⟩ := isVarOrPureLit_checkR0_ne_err hvarLit_j rfl hsp_r0.1
                    have hTr_base : T_r = erase base0 := hsp_r0.2 _ hr0_eq
                    subst hTr_base
                    by_cases hvar_j : ∃ xv, (p2 :: rest2)[j].1 = .Variable xv
                    · rcases hvar_j with ⟨xv, hkey_c⟩
                      rw [hkey_c] at hvm hvr
                      have h1 := hvm xv rfl
                      have h2 := hvr xv rfl
                      rw [h1] at h2; cases h2; rfl
                    · have hkp : isPureLiteral (p2 :: rest2)[j].1 = true := by
                        cases hke : (p2 :: rest2)[j].1 with
                        | Variable xv => exact absurd ⟨xv, hke⟩ hvar_j
                        | _ => simp only [isVarOrPureLit, hke] at hvarLit_j; exact hvarLit_j
                      have hks : (ctxWith hG ck cfo).keySorts = hG.keySorts := by simp [ctxWith]; rw [hG.hctx]
                      have hs1 := (isPureLiteral_syntax hG (ctx := ctxWith hG ck cfo) (tparamsOpt := tparamsOpt) (n := m) (env := env) (e1 := (p2 :: rest2)[j].1) hkp hks).2.2.2.2 _ hr_j (by simp)
                      cases hsz_r0 : (m + 1) + exprSize (p2 :: rest2)[j].1 + 20 with
                      | zero => omega
                      | succ mr =>
                        have hs2' := (isPureLiteral_syntax hG (ctx := ctxWith hG ck cfo) (tparamsOpt := tparamsOpt) (n := mr) (env := env) (e1 := (p2 :: rest2)[j].1) hkp hks).2.2.2.1
                        rw [← hsz_r0] at hs2'
                        rw [hs2'] at hr0_eq; injection hr0_eq with hEq1
                        injection hs1.2 with hEq2
                        exact hEq2.trans hEq1
              subst hTj_eq
              rw [hK_er] at hrel_j
              obtain ⟨hov_eq_f, hokv_R0⟩ := valRel_noBagKey_eq_and_keyVal hO hG (sizeOf okv + 1) K0 okv ov1 (by omega) hK_nb (genValRel_to_valRel_noBagKey hO hG hK_nb hrel_j)
              subst ov1
              have hokv_Re : KeyVal Re.ctors Re.sorts K0 okv := (keyVal_R0_iff_Re hG hK_nb).1 hokv_R0
              exact ⟨okv, ocv, lhs_j, hok_ev, hoc_ev, hokv_R0, hokv_Re, ⟨hbi, hbr_j⟩, hlhsj_any⟩
            let rest_vs : List (Value × Int) := List.ofFn fun j : Fin (p2 :: rest2).length =>
              ((hRest_data j.1 j.2).choose, (hRest_data j.1 j.2).choose_spec.choose)
            have hlen_rvs : rest_vs.length = (p2 :: rest2).length := by simp [rest_vs]
            have hzip_rvs : ∀ q ∈ (p2 :: rest2).zip rest_vs,
                eval O R0.program false fuel0 env0 q.1.1 = .Ok q.2.1 ∧
                eval O R0.program false fuel0 env0 q.1.2 = .Ok (.IntV q.2.2) ∧
                KeyVal R0.ctors R0.sorts K0 q.2.1 := by
              intro q hq
              obtain ⟨j, hj, hqj⟩ := List.mem_iff_getElem.1 hq
              have hj1 : j < (p2 :: rest2).length := by simpa [hlen_rvs] using hj
              have hget := List.getElem_zip (i := j) (h := hj)
              rw [hqj] at hget
              have hrvs : rest_vs[j] = ((hRest_data j hj1).choose, (hRest_data j hj1).choose_spec.choose) := by
                simp only [rest_vs, List.getElem_ofFn]
              have hsp := (hRest_data j hj1).choose_spec.choose_spec.choose_spec
              rw [hget, hrvs]
              exact ⟨hsp.1, hsp.2.1, hsp.2.2.1⟩
            have hxs0_eq : xs0 = pairs_fold valEq rest_vs (Inox.Bags.set valEq [] kv0 cv0) := by
              have hev := eval_bag_entries_eq_fold hO hKeyEq0 (p2 :: rest2) rest_vs (if 0 < cv0 then [.BagEntry kv0 cv0] else [])
                hlen_rvs.symm (by by_cases hpos : 0 < cv0 <;> simp [hpos]; exact ⟨hkv0_R0, hpos, rfl, trivial⟩; trivial) hzip_rvs
              rw [hev] at hEnt; cases hEnt
              simp [Inox.Bags.set, Inox.Bags.remove]
            have hCan_xs0 : Canon valEq (KeyVal R0.ctors R0.sorts K0) xs0 := by
              rw [hxs0_eq]
              refine pairs_fold_canon hKeyEq0 _ _ (canon_set hKeyEq0 (show Canon valEq (KeyVal R0.ctors R0.sorts K0) [] from trivial) hkv0_R0 _) ?_
              intro pv hpv
              obtain ⟨j, hj, hqj⟩ := List.mem_iff_getElem.1 hpv
              have hj1 : j < (p2 :: rest2).length := by simpa [hlen_rvs] using hj
              have hz := List.getElem_mem (l := (p2 :: rest2).zip rest_vs) (n := j) (by simpa [hlen_rvs] using hj)
              rw [List.getElem_zip, hqj] at hz; exact (hzip_rvs _ hz).2.2
            have hRest_eval : eval_bag_entries O R0.program false fuel0 env0 [] (p2 :: rest2) = .Ok (pairs_fold valEq rest_vs []) :=
              eval_bag_entries_eq_fold hO hKeyEq0 (p2 :: rest2) rest_vs [] hlen_rvs.symm trivial hzip_rvs
            have hSub_acc : ∀ (a0 a1 : Expr) (r : ERes), (∃ p ∈ p2 :: rest2, a0 = p.1 ∨ a0 = p.2) → sizeOf a1 < sizeOf acc →
                checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env a0 a1 false = r → r ≠ .err →
                ∀ {v0 : Value}, eval O R0.program false fuel0 env0 a0 = .Ok v0 →
                ∃ T fuel1 v1, r = .ok T ∧ eval O Re.program false fuel1 env1 a1 = .Ok v1 ∧
                  GenValRel O hG (erase (O.resolve (env_types env0) T)) v0 v1 := by
              intro a0 a1 r ⟨pm, hpm, ha0⟩ hsz
              exact hSub_fwd a0 a1 r ⟨pm, List.mem_cons_of_mem _ hpm, ha0⟩ (by simp +arith; omega)
            obtain ⟨fuel_acc, v_acc, hf_acc, hacc_ev, hCan_rest0, ys_acc, hCan_acc, hEnc_acc, hmult_acc⟩ :=
              ih acc seen_rest hK_def hK_nb ht1_enc hEnv (fun pm hpm => hFree_ps pm (List.mem_cons_of_mem _ hpm))
                (fun x hx => hFree_e1 x (by simp only [occurs_free, hx, Bool.true_or, Bool.or_true])) hSafe_rest hacc_fold hRest_eval hSub_acc
            have hSub_cb : ∀ (a0 a1 : Expr) (r : ERes), (a0 = k0 ∨ a0 = c0) → sizeOf a1 < sizeOf elemE →
                checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env a0 a1 false = r → r ≠ .err →
                ∀ {v0 : Value}, eval O R0.program false fuel0 env0 a0 = .Ok v0 →
                ∃ T fuel1 v1, r = .ok T ∧ eval O Re.program false fuel1 env1 a1 = .Ok v1 ∧
                  GenValRel O hG (erase (O.resolve (env_types env0) T)) v0 v1 := by
              intro a0 a1 r ha0 hsz
              exact hSub_fwd a0 a1 r ⟨.ExprPair k0 c0, List.mem_cons_self, ha0⟩ (by simp +arith; omega)
            obtain ⟨fuel_el, ve, hf_el, helem_ev, _, _, hCan_el, hEnc_el⟩ :=
              checkElemBranch_fwd (rk := rk) (rfo := rfo) hO hK_def hK_nb ht1_enc hcb hk0_ev hc0_ev hSub_cb
            let M := max fuel_acc (max fuel_el 1)
            have hM : 0 < M := by omega
            have hacc_M := (Inox.Bridge.eval_mono_all hO (le_max_left fuel_acc (max fuel_el 1)) _ _).ok hacc_ev
            have helem_M := (Inox.Bridge.eval_mono_all hO (le_trans (le_max_left fuel_el 1) (le_max_right fuel_acc (max fuel_el 1))) _ _).ok helem_ev
            have hbr_eval : ∀ j (hj : j < (extractOrBranch cond).length),
                ∃ okv, j < (p2 :: rest2).length ∧
                  eval O Re.program false M env1 (extractOrBranch cond)[j] = .Ok (.BoolV (valEq okv kv0)) ∧
                  eval O R0.program false fuel0 env0 (p2 :: rest2)[j].1 = .Ok okv ∧
                  (rest_vs[j]'(by rw [hlen_rvs, ← hSeen_props.1, ← hCJ.1]; exact hj)).1 = okv := by
              intro j hbj
              have hj_len : j < (p2 :: rest2).length := by rw [← hSeen_props.1, ← hCJ.1]; exact hbj
              obtain ⟨okv, _, lhs_j, hok_R0, _, _, hok_Re_key, ⟨_, hbr_eq⟩, hok_Re_lhs⟩ := hRest_data j hj_len
              have hev_br : eval O Re.program false M env1 (extractOrBranch cond)[j] = .Ok (.BoolV (valEq okv kv0)) := by
                rw [hbr_eq, eval]
                simp only [hok_Re_lhs M, hk1'_any M, hKeyEq1.eq M okv kv0 hok_Re_key hkv0_Re]
              refine ⟨okv, hj_len, hev_br, hok_R0, ?_⟩
              simp only [rest_vs, List.getElem_ofFn]
              have h1 := (hRest_data j hj_len).choose_spec.choose_spec.choose_spec.1
              exact (Result.Ok.inj (hok_R0.symm.trans h1)).symm
            have hAll_br : ∀ b ∈ extractOrBranch cond, ∃ r : Bool, eval O Re.program false M env1 b = .Ok (.BoolV r) := by
              intro b hb
              obtain ⟨j, hj, hbj⟩ := List.mem_iff_getElem.1 hb
              obtain ⟨okv, _, hev_b, _, _⟩ := hbr_eval j hj
              rw [← hbj]; exact ⟨valEq okv kv0, hev_b⟩
            by_cases hShadow : ∃ p ∈ rest_vs, valEq kv0 p.1 = true
            · have hbr_true : ∃ b ∈ extractOrBranch cond, eval O Re.program false M env1 b = .Ok (.BoolV true) := by
                rcases hShadow with ⟨p, hp, hpeq⟩
                obtain ⟨j, hj, hjp⟩ := List.mem_iff_getElem.1 hp
                have hj1 : j < (p2 :: rest2).length := by simpa [hlen_rvs] using hj
                have hbj : j < (extractOrBranch cond).length := by rw [hCJ.1, hSeen_props.1]; exact hj1
                obtain ⟨okv, _, hev_b, hok_R0_b, hrv_j⟩ := hbr_eval j hbj
                have hok_eq : okv = p.1 := by rw [← hjp]; exact hrv_j.symm
                obtain ⟨okv2, _, _, hok_R0_2, _, _, hok_Re_2, _, _⟩ := hRest_data j hj1
                have hok_eq2 : okv = okv2 := by rw [hok_R0_b] at hok_R0_2; exact Result.Ok.inj hok_R0_2
                have hok_Re : KeyVal Re.ctors Re.sorts K0 okv := hok_eq2 ▸ hok_Re_2
                have hsym : valEq okv kv0 = true := hKeyEq1.symm kv0 okv hkv0_Re hok_Re (hok_eq ▸ hpeq)
                rw [hsym] at hev_b
                exact ⟨(extractOrBranch cond)[j], List.getElem_mem hbj, hev_b⟩
              have hcond_t := (eval_cond_branches_true_iff hO cond hAll_br).1 hbr_true
              have he1_eval : eval O Re.program false M env1 (cond.IfExpr acc (.ADT N.node [t1] [.IntegerLiteral 0, acc, elemE])) = .Ok v_acc := by
                rw [eval]; simp [eval_bool, hcond_t]; exact hacc_M
              have hmult_sh : ∀ w, KeyVal R0.ctors R0.sorts K0 w → mult valEq xs0 w = mult valEq ys_acc w := by
                intro w hw
                rw [hxs0_eq, pairs_fold_shadow hKeyEq0 hkv0_R0 cv0 rest_vs [] trivial
                  (fun q hq => by
                    obtain ⟨j, hj, hjq⟩ := List.mem_iff_getElem.1 hq
                    have hz := List.getElem_mem (l := (p2 :: rest2).zip rest_vs) (n := j) (by simpa [hlen_rvs] using hj)
                    rw [List.getElem_zip, hjq] at hz; exact (hzip_rvs _ hz).2.2)
                  hShadow w hw, hmult_acc w hw]
              exact ⟨M, v_acc, hM, he1_eval, hCan_xs0, ys_acc, hCan_acc, hEnc_acc, hmult_sh⟩
            · have hFresh : ∀ p ∈ rest_vs, valEq p.1 kv0 = false := by
                intro p hp
                cases hveq : valEq p.1 kv0 with
                | false => rfl
                | true =>
                  exfalso; apply hShadow
                  obtain ⟨j, hj, hjp⟩ := List.mem_iff_getElem.1 hp
                  have hkv_Re_p : KeyVal Re.ctors Re.sorts K0 p.1 := by
                    have hzp : KeyVal R0.ctors R0.sorts K0 p.1 := by
                      have hz := List.getElem_mem (l := (p2 :: rest2).zip rest_vs) (n := j) (by simpa [hlen_rvs] using hj)
                      rw [List.getElem_zip, hjp] at hz; exact (hzip_rvs _ hz).2.2
                    exact (keyVal_R0_iff_Re hG hK_nb).1 hzp
                  exact ⟨p, hp, hKeyEq1.symm p.1 kv0 hkv_Re_p hkv0_Re hveq⟩
              have hcond_f : eval O Re.program false M env1 cond = .Ok (.BoolV false) := by
                by_cases hOr : ∃ bs, cond = .Or bs
                · rcases hOr with ⟨bs, rfl⟩
                  have hAll_f : ∀ b ∈ bs, eval O Re.program false M env1 b = .Ok (.BoolV false) := by
                    intro b hb
                    obtain ⟨j, hj, hbj⟩ := List.mem_iff_getElem.1 (show b ∈ extractOrBranch (.Or bs) from hb)
                    obtain ⟨okv, _, hev_b, _, hrv_j⟩ := hbr_eval j hj
                    have hj1 : j < (p2 :: rest2).length := by rw [← hSeen_props.1, ← hCJ.1]; exact hj
                    have hmem_rv : rest_vs[j]'(by rw [hlen_rvs]; exact hj1) ∈ rest_vs := List.getElem_mem (by rw [hlen_rvs]; exact hj1)
                    have hf := hFresh _ hmem_rv
                    rw [hrv_j] at hf; rw [hf] at hev_b; rw [← hbj]; exact hev_b
                  have hor_lemma : ∀ l : List Expr,
                      (∀ b ∈ l, eval O Re.program false M env1 b = .Ok (.BoolV false)) →
                      eval_or O Re.program false M env1 l = .Ok (.BoolV false) := by
                    intro l hl
                    induction l with
                    | nil => simp [eval_or]
                    | cons bh bt ihb =>
                      rw [eval_or]; simp [eval_bool, hl bh List.mem_cons_self]
                      exact ihb (fun x hx => hl x (List.mem_cons_of_mem _ hx))
                  rw [eval]; exact hor_lemma bs hAll_f
                · have h0 : 0 < (extractOrBranch cond).length := by
                    cases cond with | Or bs => exact absurd ⟨bs, rfl⟩ hOr | _ => simp [extractOrBranch]
                  obtain ⟨okv, _, hev_b, _, hrv_0⟩ := hbr_eval 0 h0
                  have heqb : (extractOrBranch cond)[0] = cond := by
                    cases cond with | Or bs => exact absurd ⟨bs, rfl⟩ hOr | _ => rfl
                  have h0' : 0 < (p2 :: rest2).length := by simp
                  have hmem_rv : rest_vs[0]'(by rw [hlen_rvs]; exact h0') ∈ rest_vs := List.getElem_mem (by rw [hlen_rvs]; exact h0')
                  have hf := hFresh _ hmem_rv
                  rw [hrv_0] at hf; rw [hf] at hev_b; rw [heqb] at hev_b; exact hev_b
              have hnode_eval : eval O Re.program false M env1 (.ADT N.node [t1] [.IntegerLiteral 0, acc, elemE]) =
                  .Ok (.ADTV N.node [encTy N K0] [.IntV 0, v_acc, ve]) := by
                rw [← ht1_enc]
                exact construct_node_unguarded hO hdist hbags hsort hM env1 t1 (.IntegerLiteral 0) acc elemE 0 v_acc ve (by rw [eval]) hacc_M helem_M
              have he1_eval : eval O Re.program false M env1 (cond.IfExpr acc (.ADT N.node [t1] [.IntegerLiteral 0, acc, elemE])) =
                  .Ok (.ADTV N.node [encTy N K0] [.IntV 0, v_acc, ve]) := by
                rw [eval]; simp [eval_bool, hcond_f, hnode_eval]
              have hEnc_u := enc_union hKeyEq1 hCan_acc hCan_el hEnc_acc hEnc_el [encTy N K0]
              have hCan_u := canon_addAll hKeyEq1 hCan_acc hCan_el
              have hmult_u : ∀ w, KeyVal R0.ctors R0.sorts K0 w →
                  mult valEq xs0 w = mult valEq (addAll valEq ys_acc (if 0 < cv0 then [.BagEntry kv0 cv0] else [])) w := by
                intro w hw
                have hw1 := (keyVal_R0_iff_Re hG hK_nb).1 hw
                rw [mult_addAll hKeyEq1 hCan_acc hCan_el hw1]
                have hzip_mem : ∀ q ∈ rest_vs, KeyVal R0.ctors R0.sorts K0 q.1 := by
                  intro q hq
                  obtain ⟨j, hj, hjq⟩ := List.mem_iff_getElem.1 hq
                  have hj1 : j < (p2 :: rest2).length := by simpa [hlen_rvs] using hj
                  have hz := List.getElem_mem (l := (p2 :: rest2).zip rest_vs) (n := j) (by simpa [hlen_rvs] using hj)
                  rw [List.getElem_zip, hjq] at hz; exact (hzip_rvs _ hz).2.2
                rw [hxs0_eq, pairs_fold_fresh hKeyEq0 hkv0_R0 cv0 rest_vs [] trivial hzip_mem hFresh w hw]
                rw [← hmult_acc w hw]
                have hrest_zero : mult valEq (pairs_fold valEq rest_vs []) kv0 = 0 :=
                  pairs_fold_fresh_zero hKeyEq0 hkv0_R0 rest_vs [] trivial rfl hzip_mem hFresh
                by_cases hvw : valEq kv0 w = true
                · simp only [hvw, ↓reduceIte]
                  rw [mult_congr hKeyEq0 hCan_rest0 hkv0_R0 hw hvw] at hrest_zero
                  rw [hrest_zero]
                  by_cases hpos : 0 < cv0
                  · simp [hpos, mult, hKeyEq1.refl _ hkv0_Re, hvw]
                  · simp [hpos, mult]
                · simp only [hvw, ↓reduceIte]
                  by_cases hpos : 0 < cv0
                  · simp [hpos, mult, hvw]
                  · simp [hpos, mult]
              exact ⟨M, _, hM, he1_eval, hCan_xs0, _, hCan_u, hEnc_u, hmult_u⟩
        | _ => simp only at hEnt; cases hEnt

private lemma checkElemBranch_c0_R0_int {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {tparamsOpt : Option (List Id)} {rk rfo ck cfo : List Id} {n : Nat}
    {env : List (Id × Ty)} {t1 elTy : Ty} {e0_top e1_top k0 c0 elemE : Expr}
    {env0 env1 : Env} {mk1 : Option Expr}
    (hEnv : GenEnvRelFor O hG tparamsOpt rk rfo env e0_top e1_top env0 env1)
    (hFree_c : ∀ x, c0 = .Variable x → occurs_free x e0_top = true)
    (hFree_el : ∀ x, occurs_free x elemE = true → occurs_free x e1_top = true)
    (hSafe_c : (∃ i : Int, c0 = .IntegerLiteral i) ∨ isVarOrPureLit env c0 = true)
    (hcb : checkElemBranch n N.leaf N.elem
        (fun a0 a1 => checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env a0 a1 false)
        (fun a0 => checkR0Expr (ctxWith hG ck cfo) tparamsOpt (n + exprSize a0 + 20) env a0)
        t1 elTy k0 c0 elemE = some mk1) :
    ∃ cv0 : Int, ∀ fuel : Int, eval O R0.program false fuel env0 c0 = .Ok (.IntV cv0) := by
  by_cases hInt : ∃ i : Int, c0 = .IntegerLiteral i
  · rcases hInt with ⟨i, rfl⟩
    exact ⟨i, fun _ => by rw [eval]⟩
  · have hNotInt : ∀ i : Int, c0 ≠ .IntegerLiteral i := fun i h => hInt ⟨i, h⟩
    have hc_safe : isVarOrPureLit env c0 = true := by
      rcases hSafe_c with ⟨i, hi⟩ | hs
      · exact absurd hi (hNotInt i)
      · exact hs
    rw [checkElemBranch_not_int hNotInt] at hcb
    cases elemE with
    | IfExpr cond thenn elze =>
      cases cond with
      | GreaterThan c1 e0_lit =>
        cases e0_lit with
        | IntegerLiteral z =>
          by_cases hz : z = 0
          · subst hz
            cases thenn with
            | ADT c te_tps args_t =>
              cases elze with
              | ADT cl tl_tps args_l =>
                cases te_tps with
                | cons te te_r =>
                  cases te_r with
                  | nil =>
                    cases tl_tps with
                    | cons tl tl_r =>
                      cases tl_r with
                      | nil =>
                        cases args_t with
                        | cons k1 args_t1 =>
                          cases args_t1 with
                          | cons v1 args_t2 =>
                            cases args_t2 with
                            | nil =>
                              cases args_l with
                              | nil =>
                                simp only [Bool.and_eq_true] at hcb
                                split at hcb <;> try contradiction
                                have hne_c : checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env c0 v1 false ≠ .err := by
                                  intro hbad; revert hcb; cases checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env k0 k1 false <;> simp [hbad]
                                have hc_ok : ∀ Tc, checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env c0 v1 false = .ok Tc → Tc = .IntegerType := by
                                  intro Tc hTc; revert hcb
                                  cases checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env k0 k1 false <;> simp [hTc] <;> cases Tc <;> simp
                                have hof1_v1 : ∀ x, c0 = .Variable x → occurs_free x e1_top = true := by
                                  intro x hx
                                  cases n with
                                  | zero => rw [checkMatchExprWith.eq_1] at hne_c; exact absurd rfl hne_c
                                  | succ m' =>
                                    obtain ⟨rfl, _, _, _, _⟩ := isVarOrPureLit_checkMatch_ne_err hc_safe rfl hne_c
                                    apply hFree_el x
                                    rw [hx]
                                    simp only [occurs_free, occurs_free_exprs, decide_true, beq_self_eq_true, Bool.true_or, Bool.or_true]
                                obtain ⟨Tc, v0, v1_v, hr_c, _, hv0_any, _, hrel_c⟩ :=
                                  eval_varOrPureLit hO hEnv hc_safe hFree_c hof1_v1 rfl hne_c
                                have hTc_int : Tc = .IntegerType := hc_ok Tc hr_c
                                subst hTc_int
                                have hci_res : erase (O.resolve (env_types env0) .IntegerType) = .IntegerType := by rw [hO.resolve]; rfl
                                rw [hci_res] at hrel_c
                                obtain ⟨cv0, rfl, _⟩ := genValRel_int_of hrel_c
                                exact ⟨cv0, hv0_any⟩
                              | _ => simp only at hcb; cases hcb
                            | _ => simp only at hcb; cases hcb
                          | _ => simp only at hcb; cases hcb
                        | _ => simp only at hcb; cases hcb
                      | _ => simp only at hcb; cases hcb
                    | _ => simp only at hcb; cases hcb
                  | _ => simp only at hcb; cases hcb
                | _ => simp only at hcb; cases hcb
              | _ => simp only at hcb; cases hcb
            | _ => simp only at hcb; cases hcb
          · cases z with
            | ofNat m => cases m with | zero => exact absurd rfl hz | succ _ => simp only at hcb; cases hcb
            | negSucc _ => simp only at hcb; cases hcb
        | _ => simp only at hcb; cases hcb
      | _ => simp only at hcb; cases hcb
    | _ => simp only at hcb; cases hcb

theorem finiteBagFold_bwd {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {tparamsOpt : Option (List Id)} {rk rfo ck cfo : List Id} {n : Nat}
    {env : List (Id × Ty)} {base0 t1 K0 : Ty} {e0_top e1_top : Expr}
    {env0 env1 : Env} :
    ∀ (ps : List ExprPair) (e1 : Expr) (seen : List (Expr × Option Expr)),
      K0 = erase (O.resolve (env_types env0) base0) →
      noBagKeyTy (lookupSortKey hG.keySorts) K0 = true →
      erase (O.resolve (env_types env1) t1) = encTy N K0 →
      GenEnvRelFor O hG tparamsOpt rk rfo env e0_top e1_top env0 env1 →
      (∀ p ∈ ps, (∀ x, p.1 = .Variable x → occurs_free x e0_top = true) ∧
                 (∀ x, p.2 = .Variable x → occurs_free x e0_top = true)) →
      (∀ x, occurs_free x e1 = true → occurs_free x e1_top = true) →
      finiteBagBackwardSafe env ps = true →
      finiteBagFold n N
        (fun a0 a1 => checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env a0 a1 false)
        (fun a0 => checkR0Expr (ctxWith hG ck cfo) tparamsOpt (n + exprSize a0 + 20) env a0)
        t1 (erase base0) ps e1 = some seen →
      ∀ {fuel1 : Int} {v1 : Value},
      eval O Re.program false fuel1 env1 e1 = .Ok v1 →
      (∀ (a0 a1 : Expr) (r : ERes), (∃ p ∈ ps, a0 = p.1 ∨ a0 = p.2) → sizeOf a1 < sizeOf e1 →
        checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env a0 a1 false = r → r ≠ .err →
        ∀ {v1' : Value}, eval O Re.program false fuel1 env1 a1 = .Ok v1' →
        ∃ T fuel0 v0, r = .ok T ∧ eval O R0.program false fuel0 env0 a0 = .Ok v0 ∧
          GenValRel O hG (erase (O.resolve (env_types env0) T)) v0 v1') →
      ∃ fuel0 xs0, 0 < fuel1 ∧ eval_bag_entries O R0.program false fuel0 env0 [] ps = .Ok xs0 ∧
        Canon valEq (KeyVal R0.ctors R0.sorts K0) xs0 ∧
        ∃ ys0, Canon valEq (KeyVal Re.ctors Re.sorts K0) ys0 ∧
          Enc O Re.program N (KeyVal Re.ctors Re.sorts K0) valEq ys0 v1 ∧
          ∀ w, KeyVal R0.ctors R0.sorts K0 w → mult valEq xs0 w = mult valEq ys0 w := by
  intro ps
  induction ps with
  | nil =>
    intro e1 seen hK_def hK_nb ht1_enc hEnv hFree_ps hFree_e1 hSafe hfold fuel1 v1 hEv1 hSub_bwd
    obtain ⟨rfl, rfl⟩ := finiteBagFold_elim_nil hfold
    have hdist := (bagsCheck_sound hG.hbags).1
    have hbags := bags_hasBags hG
    have hsort := bags_hasSort hG
    rw [eval, eval_list] at hEv1; simp only at hEv1
    have hf1 : 0 < fuel1 := bag_construct_pos hG hEv1 (Or.inl rfl)
    have hve_eq := construct_leaf_unguarded hO hdist hbags hsort hf1 env1 t1
    rw [eval, eval_list] at hve_eq; simp only at hve_eq
    rw [hve_eq] at hEv1; cases hEv1
    rw [ht1_enc]
    exact ⟨1, [], hf1, by rw [eval_bag_entries], trivial, [], trivial, enc_empty [encTy N K0], fun _ _ => rfl⟩
  | cons p rest ih =>
    intro e1 seen hK_def hK_nb ht1_enc hEnv hFree_ps hFree_e1 hSafe hfold fuel1 v1 hEv1 hSub_bwd
    rcases p with ⟨k0, c0⟩
    have hdist := (bagsCheck_sound hG.hbags).1
    have hbags := bags_hasBags hG
    have hsort := bags_hasSort hG
    have hKeyEq0 := keyVal_keyEq hO R0.program K0
    have hKeyEq1 := keyVal_keyEq hO Re.program K0
    have hK_er : erase (O.resolve (env_types env0) (erase base0)) = K0 := by
      rw [erase_resolve_erase hO, hK_def]
    cases rest with
    | nil =>
      rcases finiteBagFold_elim_single hfold with
        ⟨i, k1, rfl, hi, rfl, hne, hkt, rfl⟩ | ⟨elemE, mk1, rfl, hcb, rfl⟩ | ⟨elemE, mk1, rfl, hcb, rfl⟩
      · rw [eval, eval_list] at hEv1
        cases hk1_ev : eval O Re.program false fuel1 env1 k1 with
        | Stuck => rw [hk1_ev] at hEv1; cases hEv1
        | OutOfFuel => rw [hk1_ev] at hEv1; cases hEv1
        | Ok kv1 =>
          rw [hk1_ev, eval_list, eval, eval_list] at hEv1; simp only at hEv1
          have hf1 : 0 < fuel1 := bag_construct_pos hG hEv1 (Or.inr (Or.inl rfl))
          have hve_eq := construct_elem_unguarded hO hdist hbags hsort hf1 env1 t1 k1 (.IntegerLiteral i) kv1 hk1_ev (by rw [eval]) (by omega)
          rw [eval, eval_list, hk1_ev, eval_list, eval, eval_list] at hve_eq; simp only at hve_eq
          rw [hve_eq] at hEv1; cases hEv1
          have hsz_k : sizeOf k1 < sizeOf (Expr.ADT N.elem [t1] [k1, .IntegerLiteral i]) := by simp +arith
          obtain ⟨Tk, fuel0, kv0, hrk, hvk0, hrelk⟩ :=
            hSub_bwd k0 k1 _ ⟨.ExprPair k0 (.IntegerLiteral i), List.mem_cons_self, Or.inl rfl⟩ hsz_k rfl hne hk1_ev
          have hTk : Tk = erase base0 := hkt Tk hrk
          subst hTk
          rw [hK_er] at hrelk
          obtain ⟨rfl, hkv0_R0⟩ := valRel_noBagKey_eq_and_keyVal hO hG (sizeOf kv0 + 1) K0 kv0 kv1 (by omega) hK_nb (genValRel_to_valRel_noBagKey hO hG hK_nb hrelk)
          have hkv0_Re : KeyVal Re.ctors Re.sorts K0 kv0 := (keyVal_R0_iff_Re hG hK_nb).1 hkv0_R0
          have hEnt0 : eval_bag_entries O R0.program false fuel0 env0 [] [.ExprPair k0 (.IntegerLiteral i)] = .Ok [.BagEntry kv0 i] := by
            rw [eval_bag_entries, hvk0]; simp [Semantics.eval_int, eval, bag_set_nil_eq, hi, eval_bag_entries]
          rw [ht1_enc]
          obtain ⟨hCan1, hEnc1⟩ := enc_elem_ite (N := N) hKeyEq1 hkv0_Re i [encTy N K0] [encTy N K0]
          simp only [hi, ↓reduceIte] at hCan1 hEnc1
          exact ⟨fuel0, [.BagEntry kv0 i], hf1, hEnt0, ⟨hkv0_R0, hi, rfl, trivial⟩, [.BagEntry kv0 i], hCan1, hEnc1, fun _ _ => rfl⟩
      · have hEv1_orig : eval O Re.program false fuel1 env1 (.ADT N.node [t1] [.IntegerLiteral 0, .ADT N.leaf [t1] [], elemE]) = .Ok v1 := hEv1
        rw [eval, eval_list, eval, eval_list] at hEv1; simp only at hEv1
        cases hleaf_ev : eval O Re.program false fuel1 env1 (.ADT N.leaf [t1] []) with
        | Stuck => rw [hleaf_ev] at hEv1; cases hEv1
        | OutOfFuel => rw [hleaf_ev] at hEv1; cases hEv1
        | Ok vleaf =>
          rw [hleaf_ev, eval_list] at hEv1
          cases helem_ev : eval O Re.program false fuel1 env1 elemE with
          | Stuck => rw [helem_ev] at hEv1; cases hEv1
          | OutOfFuel => rw [helem_ev] at hEv1; cases hEv1
          | Ok ve =>
            rw [helem_ev, eval_list] at hEv1; simp only at hEv1
            have hf1 : 0 < fuel1 := bag_construct_pos hG hEv1 (Or.inr (Or.inr rfl))
            have hleaf_eq := construct_leaf_unguarded hO hdist hbags hsort hf1 env1 t1
            rw [hleaf_eq] at hleaf_ev; cases hleaf_ev
            have hve_eq := construct_node_unguarded hO hdist hbags hsort hf1 env1 t1 (.IntegerLiteral 0) (.ADT N.leaf [t1] []) elemE 0 (.ADTV N.leaf [erase (O.resolve (env_types env1) t1)] []) ve (by rw [eval]) hleaf_eq helem_ev
            rw [hEv1_orig] at hve_eq; cases hve_eq
            have hSafe_k : (∃ i : Int, c0 = .IntegerLiteral i ∧ 0 < i) ∨ isVarOrPureLit env k0 = true := by
              by_cases hc_lit : ∃ i : Int, c0 = .IntegerLiteral i
              · rcases hc_lit with ⟨i, hi⟩
                subst hi
                simp only [finiteBagBackwardSafe, Bool.or_eq_true, decide_eq_true_eq] at hSafe
                rcases hSafe with hpos | hk_s
                · exact .inl ⟨i, rfl, hpos⟩
                · exact .inr hk_s
              · have hnt : ∀ i : Int, c0 ≠ .IntegerLiteral i := fun i hb => hc_lit ⟨i, hb⟩
                exact .inr (finiteBagBackwardSafe_singleton_not_int hnt hSafe).1
            have hSub_cb : ∀ (a0 a1 : Expr) (r : ERes), (a0 = k0 ∨ a0 = c0) → sizeOf a1 < sizeOf elemE →
                checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env a0 a1 false = r → r ≠ .err →
                ∀ {v1' : Value}, eval O Re.program false fuel1 env1 a1 = .Ok v1' →
                ∃ T fuel0 v0, r = .ok T ∧ eval O R0.program false fuel0 env0 a0 = .Ok v0 ∧
                  GenValRel O hG (erase (O.resolve (env_types env0) T)) v0 v1' := by
              intro a0 a1 r ha0 hsz
              exact hSub_bwd a0 a1 r ⟨.ExprPair k0 c0, List.mem_cons_self, ha0⟩ (by simp +arith; omega)
            obtain ⟨fuel0, kv0, cv0, _, hvk0, hvc0, hkv_R0_fn, _, hCan_el, hEnc_el⟩ :=
              checkElemBranch_bwd hO hK_def hK_nb ht1_enc hEnv (hFree_ps ⟨k0, c0⟩ List.mem_cons_self).1 hSafe_k hcb helem_ev hSub_cb
            have hEnt0 : eval_bag_entries O R0.program false fuel0 env0 [] [.ExprPair k0 c0] =
                .Ok (if 0 < cv0 then [.BagEntry kv0 cv0] else []) := by
              rw [eval_bag_entries, hvk0]; simp [Semantics.eval_int, hvc0, bag_set_nil_eq, eval_bag_entries]
            have hCan0 : Canon valEq (KeyVal R0.ctors R0.sorts K0) (if 0 < cv0 then [.BagEntry kv0 cv0] else []) := by
              by_cases hpos : 0 < cv0
              · simp only [hpos, ↓reduceIte]
                exact ⟨(hkv_R0_fn hpos).1, hpos, rfl, trivial⟩
              · simp [hpos]; trivial
            rw [ht1_enc]
            have hEnc_u := enc_union hKeyEq1 (show Canon valEq (KeyVal Re.ctors Re.sorts K0) [] from trivial) hCan_el (enc_empty [encTy N K0]) hEnc_el [encTy N K0]
            have hCan_u := canon_addAll hKeyEq1 (acc := []) (by trivial) hCan_el
            have hmult_u : ∀ w, KeyVal R0.ctors R0.sorts K0 w →
                mult valEq (if 0 < cv0 then [.BagEntry kv0 cv0] else []) w =
                mult valEq (addAll valEq [] (if 0 < cv0 then [.BagEntry kv0 cv0] else [])) w := by
              intro w hw
              rw [mult_addAll hKeyEq1 (acc := []) (by trivial) hCan_el ((keyVal_R0_iff_Re hG hK_nb).1 hw)]
              simp [mult]
            exact ⟨fuel0, _, hf1, hEnt0, hCan0, _, hCan_u, hEnc_u, hmult_u⟩
      · rw [eval] at hEv1
        have hbf : eval_bool O Re.program false fuel1 env1 (.BooleanLiteral false) = .Ok false := by simp [eval_bool, eval]
        rw [hbf] at hEv1
        replace hEv1 : eval O Re.program false fuel1 env1 (.ADT N.node [t1] [.IntegerLiteral 0, .ADT N.leaf [t1] [], elemE]) = .Ok v1 := by
          simpa [Bool.false_eq_true] using hEv1
        have hEv1_orig : eval O Re.program false fuel1 env1 (.ADT N.node [t1] [.IntegerLiteral 0, .ADT N.leaf [t1] [], elemE]) = .Ok v1 := hEv1
        rw [eval, eval_list, eval, eval_list] at hEv1; simp only at hEv1
        cases hleaf_ev : eval O Re.program false fuel1 env1 (.ADT N.leaf [t1] []) with
        | Stuck => rw [hleaf_ev] at hEv1; cases hEv1
        | OutOfFuel => rw [hleaf_ev] at hEv1; cases hEv1
        | Ok vleaf =>
          rw [hleaf_ev, eval_list] at hEv1
          cases helem_ev : eval O Re.program false fuel1 env1 elemE with
          | Stuck => rw [helem_ev] at hEv1; cases hEv1
          | OutOfFuel => rw [helem_ev] at hEv1; cases hEv1
          | Ok ve =>
            rw [helem_ev, eval_list] at hEv1; simp only at hEv1
            have hf1 : 0 < fuel1 := bag_construct_pos hG hEv1 (Or.inr (Or.inr rfl))
            have hleaf_eq := construct_leaf_unguarded hO hdist hbags hsort hf1 env1 t1
            rw [hleaf_eq] at hleaf_ev; cases hleaf_ev
            have hve_eq := construct_node_unguarded hO hdist hbags hsort hf1 env1 t1 (.IntegerLiteral 0) (.ADT N.leaf [t1] []) elemE 0 (.ADTV N.leaf [erase (O.resolve (env_types env1) t1)] []) ve (by rw [eval]) hleaf_eq helem_ev
            rw [hEv1_orig] at hve_eq; cases hve_eq
            have hSafe_k : (∃ i : Int, c0 = .IntegerLiteral i ∧ 0 < i) ∨ isVarOrPureLit env k0 = true := by
              by_cases hc_lit : ∃ i : Int, c0 = .IntegerLiteral i
              · rcases hc_lit with ⟨i, hi⟩
                subst hi
                simp only [finiteBagBackwardSafe, Bool.or_eq_true, decide_eq_true_eq] at hSafe
                rcases hSafe with hpos | hk_s
                · exact .inl ⟨i, rfl, hpos⟩
                · exact .inr hk_s
              · have hnt : ∀ i : Int, c0 ≠ .IntegerLiteral i := fun i hb => hc_lit ⟨i, hb⟩
                exact .inr (finiteBagBackwardSafe_singleton_not_int hnt hSafe).1
            have hSub_cb : ∀ (a0 a1 : Expr) (r : ERes), (a0 = k0 ∨ a0 = c0) → sizeOf a1 < sizeOf elemE →
                checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env a0 a1 false = r → r ≠ .err →
                ∀ {v1' : Value}, eval O Re.program false fuel1 env1 a1 = .Ok v1' →
                ∃ T fuel0 v0, r = .ok T ∧ eval O R0.program false fuel0 env0 a0 = .Ok v0 ∧
                  GenValRel O hG (erase (O.resolve (env_types env0) T)) v0 v1' := by
              intro a0 a1 r ha0 hsz
              exact hSub_bwd a0 a1 r ⟨.ExprPair k0 c0, List.mem_cons_self, ha0⟩ (by simp +arith; omega)
            obtain ⟨fuel0, kv0, cv0, _, hvk0, hvc0, hkv_R0_fn, _, hCan_el, hEnc_el⟩ :=
              checkElemBranch_bwd hO hK_def hK_nb ht1_enc hEnv (hFree_ps ⟨k0, c0⟩ List.mem_cons_self).1 hSafe_k hcb helem_ev hSub_cb
            have hEnt0 : eval_bag_entries O R0.program false fuel0 env0 [] [.ExprPair k0 c0] =
                .Ok (if 0 < cv0 then [.BagEntry kv0 cv0] else []) := by
              rw [eval_bag_entries, hvk0]; simp [Semantics.eval_int, hvc0, bag_set_nil_eq, eval_bag_entries]
            have hCan0 : Canon valEq (KeyVal R0.ctors R0.sorts K0) (if 0 < cv0 then [.BagEntry kv0 cv0] else []) := by
              by_cases hpos : 0 < cv0
              · simp only [hpos, ↓reduceIte]
                exact ⟨(hkv_R0_fn hpos).1, hpos, rfl, trivial⟩
              · simp [hpos]; trivial
            rw [ht1_enc]
            have hEnc_u := enc_union hKeyEq1 (show Canon valEq (KeyVal Re.ctors Re.sorts K0) [] from trivial) hCan_el (enc_empty [encTy N K0]) hEnc_el [encTy N K0]
            have hCan_u := canon_addAll hKeyEq1 (acc := []) (by trivial) hCan_el
            have hmult_u : ∀ w, KeyVal R0.ctors R0.sorts K0 w →
                mult valEq (if 0 < cv0 then [.BagEntry kv0 cv0] else []) w =
                mult valEq (addAll valEq [] (if 0 < cv0 then [.BagEntry kv0 cv0] else [])) w := by
              intro w hw
              rw [mult_addAll hKeyEq1 (acc := []) (by trivial) hCan_el ((keyVal_R0_iff_Re hG hK_nb).1 hw)]
              simp [mult]
            exact ⟨fuel0, _, hf1, hEnt0, hCan0, _, hCan_u, hEnc_u, hmult_u⟩
    | cons p2 rest2 =>
      obtain ⟨cond, acc, elemE, seen_rest, mk1, rfl, hacc_fold, hne_sr, hcb, rfl, k1', hne_k1', hok_k1', hcj⟩ :=
        finiteBagFold_elim_cons hfold
      have hAll_varOrLit := finiteBagBackwardSafe_all_varOrPureLit hSafe
      have hSafe_rest := finiteBagBackwardSafe_tail hSafe
      have hSeen_props := finiteBagFold_seen_props (p2 :: rest2) acc seen_rest hacc_fold
      have hCJ := checkOrJoin_forall hcj hne_sr
      have hlen_pos : 0 < (extractOrBranch cond).length := by rw [hCJ.1, hSeen_props.1]; simp
      have hbr0_ex := hCJ.2 0 (by rw [hSeen_props.1]; simp) hlen_pos
      rcases hbr0_ex with ⟨lhs0, hbr0_eq, _⟩
      have hk0_varLit : isVarOrPureLit env k0 = true := (hAll_varOrLit ⟨k0, c0⟩ List.mem_cons_self).1
      have hk1'_is_k0 : k1' = k0 := by
        cases n with
        | zero => rw [checkMatchExprWith.eq_1] at hne_k1'; exact absurd rfl hne_k1'
        | succ m => exact (isVarOrPureLit_checkMatch_ne_err hk0_varLit rfl hne_k1').1
      subst k1'
      have hbr0_mem : (lhs0.Equals k0) ∈ extractOrBranch cond := by
        rw [← hbr0_eq]; exact List.getElem_mem hlen_pos
      have hof_k1' : ∀ x, k0 = .Variable x → occurs_free x e1_top = true := by
        intro x hx
        have hof_br : occurs_free x (lhs0.Equals k0) = true := by
          rw [hx]; simp only [occurs_free, decide_true, Bool.or_true]
        have hof_cond := occurs_free_extractOrBranch hbr0_mem hof_br
        exact hFree_e1 x (by simp only [occurs_free, hof_cond, Bool.true_or])
      obtain ⟨Tk0, kv0, kv1_p, hr_k0, _, hk0_any, hk1'_any, hrel_k0⟩ :=
        eval_varOrPureLit hO hEnv hk0_varLit (hFree_ps ⟨k0, c0⟩ List.mem_cons_self).1 hof_k1' rfl hne_k1'
      have hTk0_eq : Tk0 = erase base0 := hok_k1' Tk0 hr_k0
      subst hTk0_eq
      rw [hK_er] at hrel_k0
      obtain ⟨hkv_eq_b, hkv0_R0⟩ := valRel_noBagKey_eq_and_keyVal hO hG (sizeOf kv0 + 1) K0 kv0 kv1_p (by omega) hK_nb (genValRel_to_valRel_noBagKey hO hG hK_nb hrel_k0)
      subst kv1_p
      have hkv0_Re : KeyVal Re.ctors Re.sorts K0 kv0 := (keyVal_R0_iff_Re hG hK_nb).1 hkv0_R0
      have hc0_varLit : isVarOrPureLit env c0 = true := (hAll_varOrLit ⟨k0, c0⟩ List.mem_cons_self).2
      obtain ⟨cv0, hc0_any⟩ := checkElemBranch_c0_R0_int hO hEnv (hFree_ps ⟨k0, c0⟩ List.mem_cons_self).2
        (fun x hx => hFree_e1 x (by simp only [occurs_free, occurs_free_exprs, hx, Bool.true_or, Bool.or_true]))
        (.inr hc0_varLit) hcb
      rw [eval] at hEv1
      cases hcb_res : eval_bool O Re.program false fuel1 env1 cond with
      | Stuck => rw [hcb_res] at hEv1; cases hEv1
      | OutOfFuel => rw [hcb_res] at hEv1; cases hEv1
      | Ok b =>
        rw [hcb_res] at hEv1
        have hSub_acc : ∀ (a0 a1 : Expr) (r : ERes), (∃ p ∈ p2 :: rest2, a0 = p.1 ∨ a0 = p.2) → sizeOf a1 < sizeOf acc →
            checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env a0 a1 false = r → r ≠ .err →
            ∀ {v1' : Value}, eval O Re.program false fuel1 env1 a1 = .Ok v1' →
            ∃ T fuel0 v0, r = .ok T ∧ eval O R0.program false fuel0 env0 a0 = .Ok v0 ∧
              GenValRel O hG (erase (O.resolve (env_types env0) T)) v0 v1' := by
          intro a0 a1 r ⟨pm, hpm, ha0⟩ hsz
          exact hSub_bwd a0 a1 r ⟨pm, List.mem_cons_of_mem _ hpm, ha0⟩ (by simp +arith; omega)
        -- Obtain `eval_bag_entries` for `rest` and `lhs_j` evaluations statically
        have hRest_lhs : ∀ j (hj : j < (p2 :: rest2).length),
            ∃ (ov : Value) (lhs_j : Expr),
              (∀ f, eval O R0.program false f env0 (p2 :: rest2)[j].1 = .Ok ov) ∧
              KeyVal R0.ctors R0.sorts K0 ov ∧
              KeyVal Re.ctors Re.sorts K0 ov ∧
              (∃ hbi : j < (extractOrBranch cond).length, (extractOrBranch cond)[j] = lhs_j.Equals k0) ∧
              (∀ f, eval O Re.program false f env1 lhs_j = .Ok ov) := by
          intro j hj
          have hmem_p : (p2 :: rest2)[j] ∈ p2 :: rest2 := List.getElem_mem hj
          have hsi : j < seen_rest.length := by rw [hSeen_props.1]; exact hj
          have hbi : j < (extractOrBranch cond).length := by rw [hCJ.1]; exact hsi
          obtain ⟨lhs_j, hbr_j, hlhs_info⟩ := hCJ.2 j hsi hbi
          have hsp_j := hSeen_props.2 j hj hsi
          have hne_j : checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env (p2 :: rest2)[j].1 lhs_j false ≠ .err := by
            cases hmk_j : seen_rest[j].2 with
            | some sk1 =>
              rw [hmk_j] at hlhs_info hsp_j
              subst hlhs_info
              exact hsp_j.2.2.1
            | none =>
              rw [hmk_j] at hlhs_info hsp_j
              rw [← hsp_j.1]; exact hlhs_info
          have hvarLit_j : isVarOrPureLit env (p2 :: rest2)[j].1 = true :=
            (hAll_varOrLit _ (List.mem_cons_of_mem _ hmem_p)).1
          have hbrj_mem : (lhs_j.Equals k0) ∈ extractOrBranch cond := by
            rw [← hbr_j]; exact List.getElem_mem hbi
          have hlhs_is_k : lhs_j = (p2 :: rest2)[j].1 := by
            cases n with
            | zero => rw [checkMatchExprWith.eq_1] at hne_j; exact absurd rfl hne_j
            | succ m => exact (isVarOrPureLit_checkMatch_ne_err hvarLit_j rfl hne_j).1
          have hof_lhs_j : ∀ x, (p2 :: rest2)[j].1 = .Variable x → occurs_free x e1_top = true := by
            intro x hx
            have hof_br : occurs_free x (lhs_j.Equals k0) = true := by
              rw [hlhs_is_k, hx]; simp only [occurs_free, decide_true, Bool.true_or]
            have hof_cond := occurs_free_extractOrBranch hbrj_mem hof_br
            exact hFree_e1 x (by simp only [occurs_free, hof_cond, Bool.true_or])
          obtain ⟨Tj, ov0, ov1, hr_j, hlhs_eq, hokj_any, hlhsj_any, hrel_j⟩ :=
            eval_varOrPureLit hO hEnv hvarLit_j (hFree_ps _ (List.mem_cons_of_mem _ hmem_p)).1 hof_lhs_j rfl hne_j
          have hTj_eq : Tj = erase base0 := by
            cases hmk_j : seen_rest[j].2 with
            | some sk1 =>
              rw [hmk_j] at hlhs_info hsp_j; subst hlhs_info; exact hsp_j.2.2.2 _ hr_j
            | none =>
              rw [hmk_j] at hsp_j; have hsp_r0 := hsp_j.2
              rw [hlhs_eq] at hr_j hne_j
              cases n with
              | zero => rw [checkMatchExprWith.eq_1] at hr_j; cases hr_j
              | succ m =>
                obtain ⟨_, T_m, hrm_eq, hvm, _⟩ := isVarOrPureLit_checkMatch_ne_err hvarLit_j hr_j (by simp)
                injection hrm_eq with hTj_m; subst T_m
                obtain ⟨T_r, hr0_eq, hvr, _⟩ := isVarOrPureLit_checkR0_ne_err hvarLit_j rfl hsp_r0.1
                have hTr_base : T_r = erase base0 := hsp_r0.2 _ hr0_eq
                subst hTr_base
                by_cases hvar_j : ∃ xv, (p2 :: rest2)[j].1 = .Variable xv
                · rcases hvar_j with ⟨xv, hkey_c⟩
                  rw [hkey_c] at hvm hvr
                  have h1 := hvm xv rfl; have h2 := hvr xv rfl; rw [h1] at h2; cases h2; rfl
                · have hkp : isPureLiteral (p2 :: rest2)[j].1 = true := by
                    cases hke : (p2 :: rest2)[j].1 with
                    | Variable xv => exact absurd ⟨xv, hke⟩ hvar_j
                    | _ => simp only [isVarOrPureLit, hke] at hvarLit_j; exact hvarLit_j
                  have hks : (ctxWith hG ck cfo).keySorts = hG.keySorts := by simp [ctxWith]; rw [hG.hctx]
                  have hs1 := (isPureLiteral_syntax hG (ctx := ctxWith hG ck cfo) (tparamsOpt := tparamsOpt) (n := m) (env := env) (e1 := (p2 :: rest2)[j].1) hkp hks).2.2.2.2 _ hr_j (by simp)
                  cases hsz_r0 : (m + 1) + exprSize (p2 :: rest2)[j].1 + 20 with
                  | zero => omega
                  | succ mr =>
                    have hs2' := (isPureLiteral_syntax hG (ctx := ctxWith hG ck cfo) (tparamsOpt := tparamsOpt) (n := mr) (env := env) (e1 := (p2 :: rest2)[j].1) hkp hks).2.2.2.1
                    rw [← hsz_r0] at hs2'; rw [hs2'] at hr0_eq; injection hr0_eq with hEq1
                    injection hs1.2 with hEq2
                    exact hEq2.trans hEq1
          subst hTj_eq
          rw [hK_er] at hrel_j
          obtain ⟨hov_eq_b, hov_R0⟩ := valRel_noBagKey_eq_and_keyVal hO hG (sizeOf ov0 + 1) K0 ov0 ov1 (by omega) hK_nb (genValRel_to_valRel_noBagKey hO hG hK_nb hrel_j)
          subst ov1
          have hov_Re : KeyVal Re.ctors Re.sorts K0 ov0 := (keyVal_R0_iff_Re hG hK_nb).1 hov_R0
          exact ⟨ov0, lhs_j, hokj_any, hov_R0, hov_Re, ⟨hbi, hbr_j⟩, hlhsj_any⟩
        have hcond_ev : eval O Re.program false fuel1 env1 cond = .Ok (.BoolV b) := by
          rw [eval_bool] at hcb_res
          cases hce : eval O Re.program false fuel1 env1 cond with
          | Ok v => rw [hce] at hcb_res; cases v <;> simp at hcb_res; subst hcb_res; rfl
          | Stuck => rw [hce] at hcb_res; cases hcb_res
          | OutOfFuel => rw [hce] at hcb_res; cases hcb_res
        cases b with
        | true =>
          simp only [↓reduceIte] at hEv1
          obtain ⟨fuel_acc, xs_rest, hf1, hEnt_rest, hCan_rest0, ys_acc, hCan_acc, hEnc_acc, hmult_acc⟩ :=
            ih acc seen_rest hK_def hK_nb ht1_enc hEnv (fun pm hpm => hFree_ps pm (List.mem_cons_of_mem _ hpm))
              (fun x hx => hFree_e1 x (by simp only [occurs_free, hx, Bool.true_or, Bool.or_true])) hSafe_rest hacc_fold hEv1 hSub_acc
          have hMem_rest := eval_bag_entries_mem_ok hEnt_rest
          let rest_vs : List (Value × Int) := List.ofFn fun j : Fin (p2 :: rest2).length =>
            ((hRest_lhs j.1 j.2).choose, (hMem_rest _ (List.getElem_mem j.2)).choose_spec.choose)
          have hlen_rvs : rest_vs.length = (p2 :: rest2).length := by simp [rest_vs]
          have hzip_rvs : ∀ q ∈ (p2 :: rest2).zip rest_vs,
              eval O R0.program false fuel_acc env0 q.1.1 = .Ok q.2.1 ∧
              eval O R0.program false fuel_acc env0 q.1.2 = .Ok (.IntV q.2.2) ∧
              KeyVal R0.ctors R0.sorts K0 q.2.1 := by
            intro q hq
            obtain ⟨j, hj, hqj⟩ := List.mem_iff_getElem.1 hq
            have hj1 : j < (p2 :: rest2).length := by simpa [hlen_rvs] using hj
            have hget := List.getElem_zip (i := j) (h := hj)
            rw [hqj] at hget
            have hrvs : rest_vs[j] = ((hRest_lhs j hj1).choose, (hMem_rest _ (List.getElem_mem hj1)).choose_spec.choose) := by
              simp only [rest_vs, List.getElem_ofFn]
            have hsp1 := (hRest_lhs j hj1).choose_spec.choose_spec
            have hsp2 := (hMem_rest _ (List.getElem_mem hj1)).choose_spec.choose_spec
            have heq_k : (hMem_rest _ (List.getElem_mem hj1)).choose = (hRest_lhs j hj1).choose := by
              have h1 := hsp1.1 fuel_acc; rw [hsp2.1] at h1; injection h1
            rw [hget, hrvs]
            exact ⟨hsp1.1 fuel_acc, heq_k ▸ hsp2.2, hsp1.2.1⟩
          have hxs_rest_eq : xs_rest = pairs_fold valEq rest_vs [] := by
            have hev := eval_bag_entries_eq_fold hO hKeyEq0 (p2 :: rest2) rest_vs [] hlen_rvs.symm trivial hzip_rvs
            rw [hev] at hEnt_rest; cases hEnt_rest; rfl
          have hEnt_full : eval_bag_entries O R0.program false fuel_acc env0 [] ((.ExprPair k0 c0) :: p2 :: rest2) =
              .Ok (pairs_fold valEq rest_vs (Inox.Bags.set valEq [] kv0 cv0)) := by
            rw [eval_bag_entries, hk0_any fuel_acc]; simp [Semantics.eval_int, hc0_any fuel_acc, bag_set_nil_eq]
            have hev := eval_bag_entries_eq_fold hO hKeyEq0 (p2 :: rest2) rest_vs (Inox.Bags.set valEq [] kv0 cv0)
              hlen_rvs.symm (canon_set hKeyEq0 (show Canon valEq (KeyVal R0.ctors R0.sorts K0) [] from trivial) hkv0_R0 _) hzip_rvs
            simpa [Inox.Bags.set, Inox.Bags.remove] using hev
          have hCan_full : Canon valEq (KeyVal R0.ctors R0.sorts K0) (pairs_fold valEq rest_vs (Inox.Bags.set valEq [] kv0 cv0)) := by
            refine pairs_fold_canon hKeyEq0 _ _ (canon_set hKeyEq0 (show Canon valEq (KeyVal R0.ctors R0.sorts K0) [] from trivial) hkv0_R0 _) ?_
            intro pv hpv
            obtain ⟨j, hj, hqj⟩ := List.mem_iff_getElem.1 hpv
            have hj1 : j < (p2 :: rest2).length := by simpa [hlen_rvs] using hj
            have hz := List.getElem_mem (l := (p2 :: rest2).zip rest_vs) (n := j) (by simpa [hlen_rvs] using hj)
            rw [List.getElem_zip, hqj] at hz; exact (hzip_rvs _ hz).2.2
          obtain ⟨br, hbr_mem, hbr_true⟩ := eval_cond_branch_true cond hcond_ev
          obtain ⟨j, hj, hbj⟩ := List.mem_iff_getElem.1 hbr_mem
          have hj1 : j < (p2 :: rest2).length := by rw [← hSeen_props.1, ← hCJ.1]; exact hj
          have hsp := (hRest_lhs j hj1).choose_spec.choose_spec
          have hbr_eq := hsp.2.2.2.1.2
          have hval_br : valEq (hRest_lhs j hj1).choose kv0 = true := by
            rw [← hbj, hbr_eq, eval] at hbr_true
            simp only [hsp.2.2.2.2 fuel1, hk1'_any fuel1, hKeyEq1.eq fuel1 _ kv0 hsp.2.2.1 hkv0_Re] at hbr_true
            exact Value.BoolV.inj (Result.Ok.inj hbr_true)
          have hShadow : ∃ q ∈ rest_vs, valEq kv0 q.1 = true := by
            refine ⟨rest_vs[j]'(by rw [hlen_rvs]; exact hj1), List.getElem_mem (by rw [hlen_rvs]; exact hj1), ?_⟩
            have hrvj : (rest_vs[j]'(by rw [hlen_rvs]; exact hj1)).1 = (hRest_lhs j hj1).choose := by simp only [rest_vs, List.getElem_ofFn]
            rw [hrvj]; exact hKeyEq1.symm _ _ hsp.2.2.1 hkv0_Re hval_br
          have hmult_sh : ∀ w, KeyVal R0.ctors R0.sorts K0 w →
              mult valEq (pairs_fold valEq rest_vs (Inox.Bags.set valEq [] kv0 cv0)) w = mult valEq ys_acc w := by
            intro w hw
            rw [pairs_fold_shadow hKeyEq0 hkv0_R0 cv0 rest_vs [] trivial
              (fun q hq => by
                obtain ⟨i, hi, hiq⟩ := List.mem_iff_getElem.1 hq
                have hi1 : i < (p2 :: rest2).length := by simpa [hlen_rvs] using hi
                have hz := List.getElem_mem (l := (p2 :: rest2).zip rest_vs) (n := i) (by simpa [hlen_rvs] using hi)
                rw [List.getElem_zip, hiq] at hz; exact (hzip_rvs _ hz).2.2)
              hShadow w hw, ← hxs_rest_eq, hmult_acc w hw]
          exact ⟨fuel_acc, _, hf1, hEnt_full, hCan_full, ys_acc, hCan_acc, hEnc_acc, hmult_sh⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hEv1
          rw [eval, eval_list, eval, eval_list] at hEv1; simp only at hEv1
          cases hacc_ev : eval O Re.program false fuel1 env1 acc with
          | Stuck => rw [hacc_ev] at hEv1; cases hEv1
          | OutOfFuel => rw [hacc_ev] at hEv1; cases hEv1
          | Ok v_acc =>
            rw [hacc_ev, eval_list] at hEv1
            cases helem_ev : eval O Re.program false fuel1 env1 elemE with
            | Stuck => rw [helem_ev] at hEv1; cases hEv1
            | OutOfFuel => rw [helem_ev] at hEv1; cases hEv1
            | Ok ve =>
              rw [helem_ev, eval_list] at hEv1; simp only at hEv1
              have hf1 : 0 < fuel1 := bag_construct_pos hG hEv1 (Or.inr (Or.inr rfl))
              have hve_eq := construct_node_unguarded hO hdist hbags hsort hf1 env1 t1 (.IntegerLiteral 0) acc elemE 0 v_acc ve (by rw [eval]) hacc_ev helem_ev
              rw [eval, eval_list, eval, eval_list, hacc_ev, eval_list, helem_ev, eval_list] at hve_eq
              simp only at hve_eq
              rw [hve_eq] at hEv1; cases hEv1
              obtain ⟨fuel_acc, xs_rest, _, hEnt_rest, hCan_rest0, ys_acc, hCan_acc, hEnc_acc, hmult_acc⟩ :=
                ih acc seen_rest hK_def hK_nb ht1_enc hEnv (fun pm hpm => hFree_ps pm (List.mem_cons_of_mem _ hpm))
                  (fun x hx => hFree_e1 x (by simp only [occurs_free, hx, Bool.true_or, Bool.or_true])) hSafe_rest hacc_fold hacc_ev hSub_acc
              have hSub_cb : ∀ (a0 a1 : Expr) (r : ERes), (a0 = k0 ∨ a0 = c0) → sizeOf a1 < sizeOf elemE →
                  checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env a0 a1 false = r → r ≠ .err →
                  ∀ {v1' : Value}, eval O Re.program false fuel1 env1 a1 = .Ok v1' →
                  ∃ T fuel0 v0, r = .ok T ∧ eval O R0.program false fuel0 env0 a0 = .Ok v0 ∧
                    GenValRel O hG (erase (O.resolve (env_types env0) T)) v0 v1' := by
                intro a0 a1 r ha0 hsz
                exact hSub_bwd a0 a1 r ⟨.ExprPair k0 c0, List.mem_cons_self, ha0⟩ (by simp +arith; omega)
              obtain ⟨fuel_el, kv0_el, cv0_el, _, hvk0_el, hvc0_el, hkv_R0_fn, _, hCan_el, hEnc_el⟩ :=
                checkElemBranch_bwd hO hK_def hK_nb ht1_enc hEnv (hFree_ps ⟨k0, c0⟩ List.mem_cons_self).1 (.inr hk0_varLit) hcb helem_ev hSub_cb
              have hk0_eq_el : kv0_el = kv0 := by
                have := hk0_any fuel_el; rw [hvk0_el] at this; cases this; rfl
              have hc0_eq_el : cv0_el = cv0 := by
                have := hc0_any fuel_el; rw [hvc0_el] at this; cases this; rfl
              subst kv0_el; subst cv0_el
              have hMem_rest := eval_bag_entries_mem_ok hEnt_rest
              let rest_vs : List (Value × Int) := List.ofFn fun j : Fin (p2 :: rest2).length =>
                ((hRest_lhs j.1 j.2).choose, (hMem_rest _ (List.getElem_mem j.2)).choose_spec.choose)
              have hlen_rvs : rest_vs.length = (p2 :: rest2).length := by simp [rest_vs]
              have hzip_rvs : ∀ q ∈ (p2 :: rest2).zip rest_vs,
                  eval O R0.program false fuel_acc env0 q.1.1 = .Ok q.2.1 ∧
                  eval O R0.program false fuel_acc env0 q.1.2 = .Ok (.IntV q.2.2) ∧
                  KeyVal R0.ctors R0.sorts K0 q.2.1 := by
                intro q hq
                obtain ⟨j, hj, hqj⟩ := List.mem_iff_getElem.1 hq
                have hj1 : j < (p2 :: rest2).length := by simpa [hlen_rvs] using hj
                have hget := List.getElem_zip (i := j) (h := hj)
                rw [hqj] at hget
                have hrvs : rest_vs[j] = ((hRest_lhs j hj1).choose, (hMem_rest _ (List.getElem_mem hj1)).choose_spec.choose) := by
                  simp only [rest_vs, List.getElem_ofFn]
                have hsp1 := (hRest_lhs j hj1).choose_spec.choose_spec
                have hsp2 := (hMem_rest _ (List.getElem_mem hj1)).choose_spec.choose_spec
                have heq_k : (hMem_rest _ (List.getElem_mem hj1)).choose = (hRest_lhs j hj1).choose := by
                  have h1 := hsp1.1 fuel_acc; rw [hsp2.1] at h1; injection h1
                rw [hget, hrvs]
                exact ⟨hsp1.1 fuel_acc, heq_k ▸ hsp2.2, hsp1.2.1⟩
              have hxs_rest_eq : xs_rest = pairs_fold valEq rest_vs [] := by
                have hev := eval_bag_entries_eq_fold hO hKeyEq0 (p2 :: rest2) rest_vs [] hlen_rvs.symm trivial hzip_rvs
                rw [hev] at hEnt_rest; cases hEnt_rest; rfl
              have hEnt_full : eval_bag_entries O R0.program false fuel_acc env0 [] ((.ExprPair k0 c0) :: p2 :: rest2) =
                  .Ok (pairs_fold valEq rest_vs (Inox.Bags.set valEq [] kv0 cv0)) := by
                rw [eval_bag_entries, hk0_any fuel_acc]; simp [Semantics.eval_int, hc0_any fuel_acc, bag_set_nil_eq]
                have hev := eval_bag_entries_eq_fold hO hKeyEq0 (p2 :: rest2) rest_vs (Inox.Bags.set valEq [] kv0 cv0)
                  hlen_rvs.symm (canon_set hKeyEq0 (show Canon valEq (KeyVal R0.ctors R0.sorts K0) [] from trivial) hkv0_R0 _) hzip_rvs
                simpa [Inox.Bags.set, Inox.Bags.remove] using hev
              have hCan_full : Canon valEq (KeyVal R0.ctors R0.sorts K0) (pairs_fold valEq rest_vs (Inox.Bags.set valEq [] kv0 cv0)) := by
                refine pairs_fold_canon hKeyEq0 _ _ (canon_set hKeyEq0 (show Canon valEq (KeyVal R0.ctors R0.sorts K0) [] from trivial) hkv0_R0 _) ?_
                intro pv hpv
                obtain ⟨j, hj, hqj⟩ := List.mem_iff_getElem.1 hpv
                have hj1 : j < (p2 :: rest2).length := by simpa [hlen_rvs] using hj
                have hz := List.getElem_mem (l := (p2 :: rest2).zip rest_vs) (n := j) (by simpa [hlen_rvs] using hj)
                rw [List.getElem_zip, hqj] at hz; exact (hzip_rvs _ hz).2.2
              have hbr_all_f := eval_cond_branches_false_all cond hcond_ev
              have hFresh : ∀ q ∈ rest_vs, valEq q.1 kv0 = false := by
                intro q hq
                obtain ⟨j, hj, hqj⟩ := List.mem_iff_getElem.1 hq
                have hj1 : j < (p2 :: rest2).length := by simpa [hlen_rvs] using hj
                have hbj : j < (extractOrBranch cond).length := by rw [hCJ.1, hSeen_props.1]; exact hj1
                have hsp := (hRest_lhs j hj1).choose_spec.choose_spec
                have hbf := hbr_all_f _ (List.getElem_mem hbj)
                rw [hsp.2.2.2.1.2, eval] at hbf
                simp only [hsp.2.2.2.2 fuel1, hk1'_any fuel1, hKeyEq1.eq fuel1 _ kv0 hsp.2.2.1 hkv0_Re] at hbf
                injection hbf with hb1; injection hb1 with hb2
                have hrvj : (rest_vs[j]'(by rw [hlen_rvs]; exact hj1)).1 = (hRest_lhs j hj1).choose := by simp only [rest_vs, List.getElem_ofFn]
                rw [← hqj, hrvj]; simpa [valEq] using hb2.symm
              rw [ht1_enc]
              have hEnc_u := enc_union hKeyEq1 hCan_acc hCan_el hEnc_acc hEnc_el [encTy N K0]
              have hCan_u := canon_addAll hKeyEq1 hCan_acc hCan_el
              have hmult_u : ∀ w, KeyVal R0.ctors R0.sorts K0 w →
                  mult valEq (pairs_fold valEq rest_vs (Inox.Bags.set valEq [] kv0 cv0)) w =
                  mult valEq (addAll valEq ys_acc (if 0 < cv0 then [.BagEntry kv0 cv0] else [])) w := by
                intro w hw
                have hw1 := (keyVal_R0_iff_Re hG hK_nb).1 hw
                rw [mult_addAll hKeyEq1 hCan_acc hCan_el hw1]
                have hzip_mem : ∀ q ∈ rest_vs, KeyVal R0.ctors R0.sorts K0 q.1 := by
                  intro q hq
                  obtain ⟨i, hi, hiq⟩ := List.mem_iff_getElem.1 hq
                  have hi1 : i < (p2 :: rest2).length := by simpa [hlen_rvs] using hi
                  have hz := List.getElem_mem (l := (p2 :: rest2).zip rest_vs) (n := i) (by simpa [hlen_rvs] using hi)
                  rw [List.getElem_zip, hiq] at hz; exact (hzip_rvs _ hz).2.2
                rw [pairs_fold_fresh hKeyEq0 hkv0_R0 cv0 rest_vs [] trivial hzip_mem hFresh w hw]
                rw [← hxs_rest_eq, ← hmult_acc w hw]
                have hrest_zero : mult valEq (pairs_fold valEq rest_vs []) kv0 = 0 :=
                  pairs_fold_fresh_zero hKeyEq0 hkv0_R0 rest_vs [] trivial rfl hzip_mem hFresh
                rw [← hxs_rest_eq] at hrest_zero
                by_cases hvw : valEq kv0 w = true
                · simp only [hvw, ↓reduceIte]
                  rw [mult_congr hKeyEq0 hCan_rest0 hkv0_R0 hw hvw] at hrest_zero
                  rw [hrest_zero]
                  by_cases hpos : 0 < cv0
                  · simp [hpos, mult, hKeyEq1.refl _ hkv0_Re, hvw]
                  · simp [hpos, mult]
                · simp only [hvw, ↓reduceIte]
                  by_cases hpos : 0 < cv0
                  · simp [hpos, mult, hvw]
                  · simp [hpos, mult]
              exact ⟨fuel_acc, _, hf1, hEnt_full, hCan_full, _, hCan_u, hEnc_u, hmult_u⟩

private lemma checkMatchBag_finiteBag_elim {ctx : MatchCtx} {n : Nat}
    {checkT : List (Id × Ty) → Ty → Ty → Bool}
    {checkE : List (Id × Ty) → Expr → Expr → ERes}
    {tparamsOpt : Option (List Id)} {env : List (Id × Ty)}
    {ps : List ExprPair} {base0 : Ty} {e1 : Expr} {canL : Bool} {r : ERes}
    (hm : checkMatchBag ctx n checkT checkE tparamsOpt env (.FiniteBag ps base0) e1 canL = r)
    (hne : r ≠ .err) :
    ∃ t1 seen,
      r = .ok (erase base0).BagType ∧
      checkT [] base0 t1 = true ∧
      noBagKeyTy (lookupSortKey ctx.keySorts) (erase base0) = true ∧
      tpsAllowed tparamsOpt ctx.reqK ctx.allBoundTps (erase base0) = true ∧
      finiteBagBackwardSafe env ps = true ∧
      finiteBagFold n ctx.N (checkE env)
        (fun k0 => checkR0Expr ctx tparamsOpt (n + exprSize k0 + 20) env k0)
        t1 (erase base0) ps e1 = some seen := by
  simp only [checkMatchBag] at hm
  split at hm <;> try (cases hm; exact absurd rfl hne)
  next t1 ht1 =>
  split_ifs at hm with hcond <;> try (cases hm; exact absurd rfl hne)
  split at hm <;> try (cases hm; exact absurd rfl hne)
  next seen hfold =>
  simp only [Bool.and_eq_true] at hcond
  rw [← hm]
  exact ⟨t1, seen, rfl, hcond.1.1.1, hcond.1.1.2, hcond.1.2, hcond.2, hfold⟩

theorem finiteBag_fwd {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {tparamsOpt : Option (List Id)} {rk rfo ck cfo : List Id} {n : Nat}
    {env : List (Id × Ty)} {ps : List ExprPair} {base0 : Ty} {e1 : Expr} {canL : Bool}
    {env0 env1 : Env} {r : ERes}
    (hEnv : GenEnvRelFor O hG tparamsOpt rk rfo env (.FiniteBag ps base0) e1 env0 env1)
    (hck : ∀ a ∈ ck, a ∈ rk)
    (hK_nb : noBagKeyTy (lookupSortKey hG.keySorts) (erase (O.resolve (env_types env0) base0)) = true)
    (hm : checkMatchBag (ctxWith hG ck cfo) n (checkMatchTy (ctxWith hG ck cfo) tparamsOpt n)
        (fun env' a0 a1 => checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env' a0 a1 false)
        tparamsOpt env (.FiniteBag ps base0) e1 canL = r)
    (hne : r ≠ .err)
    {fuel0 : Int} {v0 : Value}
    (heval0 : eval O R0.program false fuel0 env0 (.FiniteBag ps base0) = .Ok v0)
    (hSub_fwd : ∀ (a0 a1 : Expr) (r' : ERes), sizeOf a0 < sizeOf (Expr.FiniteBag ps base0) → sizeOf a1 < sizeOf e1 →
        checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env a0 a1 false = r' → r' ≠ .err →
        ∀ {v0' : Value}, eval O R0.program false fuel0 env0 a0 = .Ok v0' →
        ∃ T fuel1 v1', r' = .ok T ∧ eval O Re.program false fuel1 env1 a1 = .Ok v1' ∧
          GenValRel O hG (erase (O.resolve (env_types env0) T)) v0' v1') :
    ∃ T fuel1 v1, r = .ok T ∧ eval O Re.program false fuel1 env1 e1 = .Ok v1 ∧
      GenValRel O hG (erase (O.resolve (env_types env0) T)) v0 v1 := by
  obtain ⟨t1, seen, rfl, hct, _, _, hsafe, hfold⟩ := checkMatchBag_finiteBag_elim hm hne
  have ht1_enc : erase (O.resolve (env_types env1) t1) = encTy N (erase (O.resolve (env_types env0) base0)) :=
    erase_resolve_encTy_req_of_checkMatchTy hO hG hEnv.1 hct
  rw [eval] at heval0
  cases hent : eval_bag_entries O R0.program false fuel0 env0 [] ps with
  | Stuck => rw [hent] at heval0; cases heval0
  | OutOfFuel => rw [hent] at heval0; cases heval0
  | Ok xs0 =>
    rw [hent] at heval0; cases heval0
    have hFree_ps : ∀ p ∈ ps, (∀ x, p.1 = .Variable x → occurs_free x (.FiniteBag ps base0) = true) ∧
        (∀ x, p.2 = .Variable x → occurs_free x (.FiniteBag ps base0) = true) :=
      fun p hp => ⟨fun _ hx => occurs_free_pair_fst hp (by rw [hx, occurs_free.eq_def]; simp),
                   fun _ hx => occurs_free_pair_snd hp (by rw [hx, occurs_free.eq_def]; simp)⟩
    have hSub' : ∀ (a0 a1 : Expr) (r' : ERes), (∃ p ∈ ps, a0 = p.1 ∨ a0 = p.2) → sizeOf a1 < sizeOf e1 →
        checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env a0 a1 false = r' → r' ≠ .err →
        ∀ {v0' : Value}, eval O R0.program false fuel0 env0 a0 = .Ok v0' →
        ∃ T fuel1 v1', r' = .ok T ∧ eval O Re.program false fuel1 env1 a1 = .Ok v1' ∧
          GenValRel O hG (erase (O.resolve (env_types env0) T)) v0' v1' := by
      intro a0 a1 r' ⟨p, hp, ha0⟩ hsz
      have hsz0 : sizeOf a0 < sizeOf (Expr.FiniteBag ps base0) := by
        have hmp := sizeOf_lt_of_mem_list hp
        rcases p with ⟨kp, cp⟩
        rcases ha0 with rfl | rfl <;> (simp +arith at hmp ⊢; omega)
      exact hSub_fwd a0 a1 r' hsz0 hsz
    have hctx_n : (ctxWith hG ck cfo).N = N := by simp [ctxWith]; rw [hG.hctx]
    rw [hctx_n] at hfold
    obtain ⟨fuel1, v1, _, hev1, hCan0, ys0, hCan1, hEnc1, hmult⟩ :=
      finiteBagFold_fwd hO ps e1 seen rfl hK_nb ht1_enc hEnv hFree_ps (fun _ h => h) hsafe hfold hent hSub'
    have hK_er : erase (O.resolve (env_types env0) (erase base0).BagType) =
        (erase (O.resolve (env_types env0) base0)).BagType := by
      rw [hO.resolve, erase.eq_def]; dsimp only; rw [erase_resolve_erase hO]
    have hvr : ValRel O hG (erase (O.resolve (env_types env0) base0)).BagType
        (.BagV (O.resolve (env_types env0) base0) xs0) v1 :=
      valRel_bag_intro hK_nb rfl hCan0 ys0 hCan1 hEnc1 hmult
    exact ⟨(erase base0).BagType, fuel1, v1, rfl, hev1, by rw [hK_er]; exact genValRel_bag_iff.2 hvr⟩

theorem finiteBag_bwd {O : Oracle} (hO : O.Sound)
    {N : BagNames} {inv bi eq b1 b2 : Id} {R0 Re : InputRead}
    {hG : CheckedGen N inv bi eq b1 b2 R0 Re}
    {tparamsOpt : Option (List Id)} {rk rfo ck cfo : List Id} {n : Nat}
    {env : List (Id × Ty)} {ps : List ExprPair} {base0 : Ty} {e1 : Expr} {canL : Bool}
    {env0 env1 : Env} {r : ERes}
    (hEnv : GenEnvRelFor O hG tparamsOpt rk rfo env (.FiniteBag ps base0) e1 env0 env1)
    (hck : ∀ a ∈ ck, a ∈ rk)
    (hK_nb : noBagKeyTy (lookupSortKey hG.keySorts) (erase (O.resolve (env_types env0) base0)) = true)
    (hm : checkMatchBag (ctxWith hG ck cfo) n (checkMatchTy (ctxWith hG ck cfo) tparamsOpt n)
        (fun env' a0 a1 => checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env' a0 a1 false)
        tparamsOpt env (.FiniteBag ps base0) e1 canL = r)
    (hne : r ≠ .err)
    {fuel1 : Int} {v1 : Value}
    (heval1 : eval O Re.program false fuel1 env1 e1 = .Ok v1)
    (hSub_bwd : ∀ (a0 a1 : Expr) (r' : ERes), sizeOf a0 < sizeOf (Expr.FiniteBag ps base0) → sizeOf a1 < sizeOf e1 →
        checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env a0 a1 false = r' → r' ≠ .err →
        ∀ {v1' : Value}, eval O Re.program false fuel1 env1 a1 = .Ok v1' →
        ∃ T fuel0 v0', r' = .ok T ∧ eval O R0.program false fuel0 env0 a0 = .Ok v0' ∧
          GenValRel O hG (erase (O.resolve (env_types env0) T)) v0' v1') :
    ∃ T fuel0 v0, r = .ok T ∧ eval O R0.program false fuel0 env0 (.FiniteBag ps base0) = .Ok v0 ∧
      GenValRel O hG (erase (O.resolve (env_types env0) T)) v0 v1 := by
  obtain ⟨t1, seen, rfl, hct, _, _, hsafe, hfold⟩ := checkMatchBag_finiteBag_elim hm hne
  have ht1_enc : erase (O.resolve (env_types env1) t1) = encTy N (erase (O.resolve (env_types env0) base0)) :=
    erase_resolve_encTy_req_of_checkMatchTy hO hG hEnv.1 hct
  have hFree_ps : ∀ p ∈ ps, (∀ x, p.1 = .Variable x → occurs_free x (.FiniteBag ps base0) = true) ∧
      (∀ x, p.2 = .Variable x → occurs_free x (.FiniteBag ps base0) = true) :=
    fun p hp => ⟨fun _ hx => occurs_free_pair_fst hp (by rw [hx, occurs_free.eq_def]; simp),
                 fun _ hx => occurs_free_pair_snd hp (by rw [hx, occurs_free.eq_def]; simp)⟩
  have hSub' : ∀ (a0 a1 : Expr) (r' : ERes), (∃ p ∈ ps, a0 = p.1 ∨ a0 = p.2) → sizeOf a1 < sizeOf e1 →
      checkMatchExprWith (ctxWith hG ck cfo) tparamsOpt n env a0 a1 false = r' → r' ≠ .err →
      ∀ {v1' : Value}, eval O Re.program false fuel1 env1 a1 = .Ok v1' →
      ∃ T fuel0 v0', r' = .ok T ∧ eval O R0.program false fuel0 env0 a0 = .Ok v0' ∧
        GenValRel O hG (erase (O.resolve (env_types env0) T)) v0' v1' := by
    intro a0 a1 r' ⟨p, hp, ha0⟩ hsz
    have hsz0 : sizeOf a0 < sizeOf (Expr.FiniteBag ps base0) := by
      have hmp := sizeOf_lt_of_mem_list hp
      rcases p with ⟨kp, cp⟩
      rcases ha0 with rfl | rfl <;> (simp +arith at hmp ⊢; omega)
    exact hSub_bwd a0 a1 r' hsz0 hsz
  have hctx_n : (ctxWith hG ck cfo).N = N := by simp [ctxWith]; rw [hG.hctx]
  rw [hctx_n] at hfold
  obtain ⟨fuel0, xs0, _, hent0, hCan0, ys0, hCan1, hEnc1, hmult⟩ :=
    finiteBagFold_bwd hO ps e1 seen rfl hK_nb ht1_enc hEnv hFree_ps (fun _ h => h) hsafe hfold heval1 hSub'
  have hK_er : erase (O.resolve (env_types env0) (erase base0).BagType) =
      (erase (O.resolve (env_types env0) base0)).BagType := by
    rw [hO.resolve, erase.eq_def]; dsimp only; rw [erase_resolve_erase hO]
  have hvr : ValRel O hG (erase (O.resolve (env_types env0) base0)).BagType
      (.BagV (O.resolve (env_types env0) base0) xs0) v1 :=
    valRel_bag_intro hK_nb rfl hCan0 ys0 hCan1 hEnc1 hmult
  exact ⟨(erase base0).BagType, fuel0, _, rfl, by rw [eval, hent0], by rw [hK_er]; exact genValRel_bag_iff.2 hvr⟩

end FiniteBag

end Inox.BagInput.General



