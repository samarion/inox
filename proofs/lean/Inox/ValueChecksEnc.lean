import Inox.ValueEncodes
import Inox.EncPure
import Inox.EncTypeLaws

/-!
# The encodings of values that the input checks are checked in the encoded program

The hooks of `value_rel` (`QHooks`) for the predicate that the encoding of a value is checked by
`value_checks` in the encoded program, at the encoded type, under instances that `instances-ok`
accepts.
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags

section Shapes
variable {O : Oracle} {P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {Ko : Value → Prop} {S : Sig} {K : EncCfg}

/-- A base value is its own encoding, checked in any program. -/
theorem base_check (hKt : ∀ a, K.tparam a = .int) {P0 : Program} {gt0 : List Instance}
    {L0 : List LambdaEntry} {t : Ty} {v v' : Value} (hb : base_value t v = true)
    (hc : value_checks O P0 gt0 L0 t v = true) (hr : Rel O P N R E T0 Ko S (kindOf K t) v v')
    (P' : Program) (gt' : List Instance) (L' : List LambdaEntry) :
    value_checks O P' gt' L' (encTy N (erase t)) v' = true := by
  cases t <;> simp only [base_value, Bool.false_eq_true] at hb <;>
    simp only [kindOf, hKt] at hr <;> cases hr <;>
    simp_all [value_checks, erase, encTy, base_value, Inox.Prim.PrimC.has]

/-- Bindings whose values are checked at the types of the context are captured. -/
theorem captured_typed_of {P0 : Program} {gt0 : List Instance} {L0 : List LambdaEntry}
    {c : List Param} : ∀ {seen : List Id} {bs : List Binding},
    (∀ x v t, mem_id x seen = false → lookup_var bs x = .Ok v → ctx_type c x = some t →
      value_checks O P0 gt0 L0 (erase t) v = true) → captured_typed O P0 gt0 L0 c seen bs = true
  | _, [], _ => by simp [captured_typed]
  | seen, .Binding y w :: rest, h => by
    simp only [captured_typed]
    split
    · rename_i hy
      apply captured_typed_of
      intro x v t hx hl ht
      have hxy : x ≠ y := fun e => by subst e; simp [hx] at hy
      exact h x v t hx (by simp [lookup_var, hxy, hl]) ht
    · rename_i hy
      rw [Bool.and_eq_true]
      refine ⟨?_, captured_typed_of ?_⟩
      · split
        · rename_i t ht
          exact h y w t (by simpa using hy) (by simp [lookup_var]) ht
        · rfl
      · intro x v t hx hl ht
        have hxy : x ≠ y := fun e => by subst e; simp [mem_id] at hx
        simp only [mem_id, hxy, decide_false, Bool.false_or] at hx
        exact h x v t hx (by simp [lookup_var, hxy, hl]) ht

/-- A context whose variables are bound. -/
theorem ctx_bound_of {bs : List Binding} : ∀ {c : List Param},
    (∀ x t, Param.Param x t ∈ c → ∃ v, lookup_var bs x = .Ok v) → ctx_bound c bs = true
  | [], _ => by simp [ctx_bound]
  | .Param x t :: c, h => by
    obtain ⟨v, hv⟩ := h x t List.mem_cons_self
    simp only [ctx_bound, hv, Bool.true_and]
    exact ctx_bound_of fun y u hm => h y u (List.mem_cons_of_mem _ hm)

/-- An encoded closure without type bindings, of a pure body that has the encoded type of the
result in a context of the captured values, is checked at the encoded type. -/
theorem closure_check {P' : Program} {gt' : List Instance} {L' : List LambdaEntry}
    {ts : List Ty} {u : Ty} {ps : List Param} {b' : Expr} {vars' : List Binding} {c' : List Param}
    (hpts : erase_all (param_types ps) = erase_all ts) (hpure : pure_expr b' = true)
    (hbound : ctx_bound c' vars' = true) (hcap : captured_typed O P' gt' L' c' [] vars' = true)
    (hty : type_of P' gt' [] (append_params (zip_params (param_ids ps)
      (encTys N (erase_all (param_types ps)))) c') b' = some (encTy N (erase u))) :
    value_checks O P' gt' L' (encTy N (erase (.FunctionType ts u)))
      (.ClosureV (encParams N ps) b' (.Env [] vars')) = true := by
  have hp : erase_all (subst_types [] (param_types (encParams N ps))) =
      encTys N (erase_all (param_types ps)) := by
    rw [erase_substs_nil, param_types_encParams, erase_all_enc]
  simp only [erase, encTy]
  rw [value_checks]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  simp only [env_subst, hp, param_ids_encParams]
  refine ⟨by rw [hpts, erase_all_enc, erase_all_erase_all], .inl ⟨hpure, c', ?_⟩⟩
  simp only [hbound, hcap, hty, is_type, erase_enc, erase_erase, decide_true, and_self]

theorem rel_tuple_length : ∀ {ks : List Kind} {xs xs' : List Value},
    Rel O P N R E T0 Ko S (.tuple ks) (.TupleV xs) (.TupleV xs') → xs.length = ks.length ∧ xs'.length = ks.length
  | [], _, _, h => by cases h; simp
  | _ :: _, _, _, h => by
    cases h with
    | tupleCons _ hr => have := rel_tuple_length hr; simp [this.1, this.2]

theorem values_check_length {P0 : Program} {gt0 : List Instance} {L0 : List LambdaEntry} :
    ∀ {ts : List Ty} {xs : List Value}, values_check O P0 gt0 L0 ts xs = true → ts.length = xs.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [values_check] at h
  | _ :: _, [], h => by simp [values_check] at h
  | _ :: _, _ :: _, h => by
    rw [values_check, Bool.and_eq_true] at h
    simp [values_check_length h.2]

/-- Values each checked at the encoded type are checked together. -/
theorem values_check_enc {P' : Program} {gt' : List Instance} {L' : List LambdaEntry} :
    ∀ {ts : List Ty} {xs' : List Value}, ts.length = xs'.length →
    (∀ p ∈ ts.zip xs', value_checks O P' gt' L' (encTy N (erase p.1)) p.2 = true) →
    values_check O P' gt' L' (encTys N (erase_all ts)) xs' = true
  | [], [], _, _ => by simp [values_check, erase_all, encTys]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | t :: ts, x :: xs', hl, h => by
    simp only [erase_all, encTys]
    rw [values_check, Bool.and_eq_true]
    exact ⟨h (t, x) List.mem_cons_self,
      values_check_enc (by simpa using hl) fun p hp => h p (List.mem_cons_of_mem _ hp)⟩

/-- The encoding of a tuple whose encoded elements are checked. -/
theorem tuple_check {P0 : Program} {gt0 : List Instance} {L0 : List LambdaEntry}
    {P' : Program} {gt' : List Instance} {L' : List LambdaEntry} {ts : List Ty} {xs xs' : List Value}
    (hc : values_check O P0 gt0 L0 ts xs = true)
    (hr : Rel O P N R E T0 Ko S (.tuple (kindsOf K ts)) (.TupleV xs) (.TupleV xs'))
    (h : ∀ p ∈ ts.zip xs', value_checks O P' gt' L' (encTy N (erase p.1)) p.2 = true) :
    value_checks O P' gt' L' (encTy N (erase (.TupleType ts))) (.TupleV xs') = true := by
  have h1 := values_check_length hc
  have h2 := rel_tuple_length hr
  simp only [erase, encTy]
  rw [value_checks]
  exact values_check_enc (by rw [h1, h2.1, h2.2]) h

end Shapes

end Inox.Encoded
