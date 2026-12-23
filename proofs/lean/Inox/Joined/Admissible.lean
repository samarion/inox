/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.TypeOfBridge
import Inox.Joined.LamTREval
import Inox.Joined.TypedClosures
import Inox.Joined.InstOk

/-!
# Admissible values are type-checked values

A value that `semantics.md` admits at a type (`admissible`: it is equivalent to a value whose
closures, and the closures they capture, have bodies that its erased type check accepts, with
function instances whose bodies it accepts) is equivalent to a value of `TCV` at the erased type
(`tcv_of_admissible`), which the typed relation relates to itself (`tcv_tr`).
-/

namespace Inox.Joined

open Inox.Semantics

theorem base_value_eq (t : Ty) (v : Value) :
    (base_value t v && value_in_range v) = baseV t v := by
  cases t <;> cases v <;> simp [base_value, baseV, value_in_range] <;> rfl

theorem ids_fit_exactly_iff : ∀ (xs : List Id) (ts : List Ty),
    ids_fit_exactly xs ts = true → xs.length = ts.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [ids_fit_exactly] at h
  | _ :: _, [], h => by simp [ids_fit_exactly] at h
  | _ :: xs, _ :: ts, h => by
    simp only [ids_fit_exactly] at h
    simp [ids_fit_exactly_iff xs ts h]

/-- Instances that `semantics.md` accepts are instances whose bodies `tcE` accepts. -/
theorem gtOk_of_instances_ok {P : Program} {gt : List Instance} (h : instances_ok P gt gt = true) :
    GTOk P (instL gt) := by
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  obtain ⟨g, tps, ts, u⟩ := i
  have hc := instances_ok_mem h _ hi
  cases P with
  | Program fs cs ss is eqs x =>
    simp only [instances_ok, Bool.and_true] at hc
    split at hc
    rotate_left; · cases hc
    rename_i nm tparams ids pts r body hl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hlen, -⟩, hts, hu⟩, hty⟩ := hc
    refine ⟨nm, tparams, ids, pts, r, body, hl, ids_fit_exactly_iff _ _ hlen, ⟨?_, ?_⟩, ?_⟩
    · rw [subst_types_map, ctxL_zip] at hts; exact hts
    · rw [subst_type_eq, ctxL_zip] at hu; exact hu
    rw [is_type_eq (erase_erase u)] at hty
    have := isTy_inv hty
    rw [type_of_eq fs cs ss is eqs x gt _ body (Nat.lt_succ_self _), ctxL_zip, ctxL_zip] at this
    exact this

theorem lookup_var_size : ∀ {vars : List Binding} {x : Id} {a : Value},
    lookup_var vars x = .Ok a → sizeOf a < sizeOf vars
  | [], _, _, h => by simp [lookup_var] at h
  | .Binding y w :: rest, x, a, h => by
    simp only [lookup_var] at h
    split at h
    · cases h; simp; omega
    · have := lookup_var_size h; simp; omega

theorem bound_of_ctx_bound {vars : List Binding} {x : Id} : ∀ {ctx : List Param},
    ctx_bound ctx vars = true → (ctx_type ctx x).isSome = true → ∃ a, lookup_var vars x = .Ok a
  | [], _, h => by simp [ctx_type] at h
  | .Param y t :: rest, hb, h => by
    simp only [ctx_bound, Bool.and_eq_true] at hb
    simp only [ctx_type] at h
    by_cases hxy : x = y
    · subst hxy
      split at hb
      · rename_i a ha; exact ⟨a, ha⟩
      · simp at hb
    · simp only [hxy] at h
      exact bound_of_ctx_bound hb.2 h

theorem covers_of {ctx : List Param} {e : Expr} {x : Id} {a : Value} (hx : occurs_free x e = true) :
    ∀ {vars : List Binding}, ctx_covers ctx vars e = true → lookup_var vars x = .Ok a →
      (ctx_type ctx x).isSome = true
  | [], _, h => by simp [lookup_var] at h
  | .Binding y w :: rest, hc, h => by
    simp only [ctx_covers, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', is_some_type_eq] at hc
    simp only [lookup_var] at h
    by_cases hxy : x = y
    · subst hxy
      rcases hc.1 with h1 | h1
      · rw [hx] at h1; cases h1
      · exact h1
    · simp only [hxy, dite_false] at h
      exact covers_of hx hc.2 h

/-- A context of variables that the environment binds, that types those of them that `e` reads. -/
theorem ctxBound_of {ctx : List Param} {vars : List Binding} {e : Expr}
    (hb : ctx_bound ctx vars = true) (hc : ctx_covers ctx vars e = true) :
    CtxBound (ctxL ctx) vars e := by
  intro x hx
  rw [← ctx_type_eq]
  exact ⟨bound_of_ctx_bound hb, fun ⟨_, ha⟩ => covers_of hx hc ha⟩

open Classical in
/-- A context of variables that the environment binds, that types the free variables of `e`. -/
theorem ctxBound_of_vars {ctx : List Param} {vars : List Binding} {e : Expr}
    (hb : ctx_bound ctx vars = true) (hc : ctx_vars ctx e = true) :
    CtxBound (ctxL ctx) vars e := by
  intro x hx
  rw [← ctx_type_eq]
  refine ⟨bound_of_ctx_bound hb, fun _ => ?_⟩
  have h1 := of_decide_eq_true hc x
  simp only [hx, Bool.not_true, Bool.false_or, is_some_type_eq] at h1
  exact h1

/-- The values that a closure or a proposition captures and reads, and that are not hidden by an
earlier binding, are checked at the erased types of the context. -/
theorem captured_vals {O : Oracle} {P : Program} {gt : List Instance} {L : List LambdaEntry}
    {ctx : List Param} : ∀ {seen : List Id} {vars : List Binding},
    captured_typed O P gt L ctx seen vars = true → ∀ x T a, mem_id x seen = false →
    ibVarTy (ctxL ctx) x = some T → lookup_var vars x = .Ok a →
    value_checks O P gt L (erase T) a = true
  | _, [], _, x, T, a, _, _, ha => by simp [lookup_var] at ha
  | seen, .Binding y w :: rest, hk, x, T, a, hs, hx, ha => by
    simp only [captured_typed] at hk
    simp only [lookup_var] at ha
    by_cases hy : mem_id y seen = true
    · simp only [hy, ↓reduceDIte] at hk
      have hxy : x ≠ y := fun h => by subst h; simp [hs] at hy
      simp only [hxy, ↓reduceDIte] at ha
      exact captured_vals hk x T a hs hx ha
    · simp only [hy, ↓reduceDIte, Bool.false_eq_true, Bool.and_eq_true] at hk
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceDIte, Result.Ok.injEq] at ha
        subst ha
        have h1 := hk.1
        rw [ctx_type_eq, hx] at h1
        exact h1
      · simp only [hxy, ↓reduceDIte] at ha
        exact captured_vals hk.2 x T a (by simp [mem_id, hxy, hs]) hx ha

theorem tcvl_of_checks {O : Oracle} {P : Program} {gt : List Instance} {L : List LambdaEntry} :
    ∀ {ts : List Ty} {xs : List Value},
    (∀ a ∈ xs, ∀ t, value_checks O P gt L t a = true → TCV O P (erase t) a) →
    values_check O P gt L ts xs = true → TCVL O P (erase_all ts) xs
  | [], [], _, _ => .nil
  | [], _ :: _, _, h => by simp [values_check] at h
  | _ :: _, [], _, h => by simp [values_check] at h
  | t :: ts, a :: xs, ih, h => by
    simp only [values_check, Bool.and_eq_true] at h
    exact .cons (ih a (.head _) t h.1)
      (tcvl_of_checks (fun b hb => ih b (.tail _ hb)) h.2)

theorem tcve_of_checks {O : Oracle} {P : Program} {gt : List Instance} {L : List LambdaEntry} {t : Ty} :
    ∀ {xs : List Value},
    (∀ a ∈ xs, ∀ t, value_checks O P gt L t a = true → TCV O P (erase t) a) →
    all_check O P gt L t xs = true → TCVE O P (erase t) xs
  | [], _, _ => .nil
  | a :: xs, ih, h => by
    simp only [all_check, Bool.and_eq_true] at h
    exact .cons (ih a (.head _) t h.1) (tcve_of_checks (fun b hb => ih b (.tail _ hb)) h.2)

theorem tcvb_of_checks {O : Oracle} {P : Program} {gt : List Instance} {L : List LambdaEntry} {t : Ty} :
    ∀ {xs : List BagEntry},
    (∀ a k, BagEntry.BagEntry a k ∈ xs → ∀ t, value_checks O P gt L t a = true → TCV O P (erase t) a) →
    bag_check O P gt L t xs = true → TCVB O P (erase t) xs
  | [], _, _ => .nil
  | .BagEntry a k :: xs, ih, h => by
    simp only [bag_check, Bool.and_eq_true] at h
    exact .cons (ih a k (.head _) t h.1.2)
      (tcvb_of_checks (fun b j hb => ih b j (.tail _ hb)) h.2)

theorem tcvm_of_checks {O : Oracle} {P : Program} {gt : List Instance} {L : List LambdaEntry} {k w : Ty} :
    ∀ {xs : List MapEntry},
    (∀ a c, MapEntry.MapEntry a c ∈ xs → ∀ t, (value_checks O P gt L t a = true → TCV O P (erase t) a) ∧
      (value_checks O P gt L t c = true → TCV O P (erase t) c)) →
    map_check O P gt L k w xs = true → TCVM O P (erase k) (erase w) xs
  | [], _, _ => .nil
  | .MapEntry a c :: xs, ih, h => by
    simp only [map_check, Bool.and_eq_true] at h
    exact .cons ((ih a c (.head _) k).1 h.1.1) ((ih a c (.head _) w).2 h.1.2)
      (tcvm_of_checks (fun b d hb => ih b d (.tail _ hb)) h.2)

/-- The substitution that `value-type` types closures with agrees with their type environment. -/
theorem tyAgree_env_subst {O : Oracle} (hO : O.SoundRest) :
    ∀ tys : List TypeBinding, TyAgree (ctxL (env_subst O tys)) tys
  | [] => fun x => by
    rw [resolveT_tp_none (by simp [lookup_type]), esubst_tp]; simp [env_subst]
  | .TypeBinding y u uenv :: rest => fun x => by
    by_cases hx : x = y
    · subst hx
      rw [resolveT_tp_some (y := x) (u := u) (uenv := uenv) (by simp [lookup_type]), esubst_tp]
      simp [env_subst, ctxL, Intended.soundRest_resolve_eq hO]
    · have ih := tyAgree_env_subst hO rest x
      have hb : (x == y) = false := by simpa using hx
      have e1 : lookup_type (.TypeBinding y u uenv :: rest) x = lookup_type rest x := by
        simp [lookup_type, hx]
      have e2 : Intended.resolveT (.TypeBinding y u uenv :: rest) (.TypeParameter x) =
          Intended.resolveT rest (.TypeParameter x) := by
        cases hl : lookup_type rest x with
        | none => rw [resolveT_tp_none (e1.trans hl), resolveT_tp_none hl]
        | some b =>
          cases b with
          | TypeBinding z w wenv => rw [resolveT_tp_some (e1.trans hl), resolveT_tp_some hl]
      rw [e2, ih, esubst_tp, esubst_tp]
      simp [env_subst, ctxL, List.lookup_cons, hb]

set_option linter.unusedTactic false in
open Classical in
/-- A value that the semantics checks at `t`, with instances whose bodies type check, is a value of
`TCV` at the erased `t`. -/
theorem tcv_of_checks {O : Oracle} (hO : O.SoundRest) {P : Program} {gt : List Instance}
    {L : List LambdaEntry} (hGT : GTOk P (instL gt)) :
    ∀ n, ∀ v : Value, sizeOf v < n → ∀ t, value_checks O P gt L t v = true → TCV O P (erase t) v := by
  intro n
  induction n with
  | zero => intro v hv; omega
  | succ n ihn =>
    intro v hv
    have IHv : ∀ a, sizeOf a < sizeOf v → ∀ t, value_checks O P gt L t a = true → TCV O P (erase t) a :=
      fun a ha t h => ihn a (by omega) t h
    suffices H : ∀ m, ∀ t, sizeOf t < m → value_checks O P gt L t v = true → TCV O P (erase t) v from
      fun t => H _ t (Nat.lt_succ_self _)
    intro m
    induction m with
    | zero => intro t ht; omega
    | succ m ihm =>
      intro t ht h
      cases P with
      | Program fs cs ss is eqs x =>
      unfold value_checks at h
      cases t with
      | TupleType ts =>
        dsimp only at h
        split at h
        rotate_left; · cases h
        rename_i xs
        simp only [erase]
        exact .tuple (tcvl_of_checks (fun a ha t h => IHv a
          (by have := List.sizeOf_lt_of_mem ha; simp; omega) t h) h)
      | ADTType s tps =>
        dsimp only at h
        split at h
        rotate_left; · cases h
        rename_i c t' xs
        split at h
        · rename_i fs hfs
          rw [field_types_eq] at hfs
          obtain ⟨Fs', hF', he⟩ := ctorTys_erase hfs
          simp only [erase]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨rfl, -⟩, h⟩ := h
          have := tcvl_of_checks (fun a ha t h => IHv a
            (by have := List.sizeOf_lt_of_mem ha; simp; omega) t h) h
          rw [erase_all_erase_all, ← he] at this
          exact .adt hF' this rfl
        · cases h
      | PropType =>
        dsimp only at h
        split at h
        rotate_left; · cases h
        rename_i e tys vars
        obtain ⟨ctx, hctx⟩ := of_decide_eq_true h
        simp only [Bool.and_eq_true] at hctx
        obtain ⟨⟨hcv, hbd⟩, hk⟩ := hctx
        have hCB := ctxBound_of_vars hbd hcv
        rw [ctx_vars_eq] at hcv
        refine .prop (ctxL ctx) (fun z hz => List.all_eq_true.mp hcv z hz) hCB (fun y T a hy ha => ?_)
        have := IHv a (by have := lookup_var_size ha; simp; omega) _
          (captured_vals hk y T a rfl hy ha)
        rwa [erase_erase] at this
      | SetType u =>
        dsimp only at h
        split at h
        rotate_left; · cases h
        rename_i t' xs
        simp only [Bool.and_eq_true] at h
        simp only [erase]
        exact .set (tcve_of_checks (fun a ha t h => IHv a
          (by have := List.sizeOf_lt_of_mem ha; simp; omega) t h) h.2)
          (storedOk_iff.mpr ⟨by simpa [erase_erase] using h.1.1, h.1.2.1⟩)
      | BagType u =>
        dsimp only at h
        split at h
        rotate_left; · cases h
        rename_i t' xs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        simp only [erase]
        exact .bag (tcvb_of_checks (fun a k ha t h => IHv a
          (by have := List.sizeOf_lt_of_mem ha; simp at this ⊢; omega) t h) h.1.2)
          (by rw [erase_erase]; exact h.1.1.1)
      | MapType k w =>
        dsimp only at h
        split at h
        rotate_left; · cases h
        rename_i k' t' xs d
        simp only [Bool.and_eq_true] at h
        simp only [erase]
        exact .map (tcvm_of_checks (fun a c ha t => ⟨fun h => IHv a
          (by have := List.sizeOf_lt_of_mem ha; simp at this ⊢; omega) t h, fun h => IHv c
          (by have := List.sizeOf_lt_of_mem ha; simp at this ⊢; omega) t h⟩) h.2.1)
          (IHv d (by simp) w h.2.2)
          ⟨storedOk_iff.mpr ⟨by simpa [erase_erase] using h.1.1.1, h.1.2.1⟩,
            by simpa [erase_erase] using h.1.1.2⟩
      | RefinementType y u p =>
        dsimp only at h
        simp only [erase]
        exact ihm u (by simp at ht; omega) h
      | FunctionType ts u =>
        dsimp only at h
        split at h
        rotate_left; · cases h
        rename_i ps b tys vars
        simp only [Bool.and_eq_true, Bool.or_eq_true] at h
        obtain ⟨hpt, h⟩ := h
        have hpt' := of_decide_eq_true hpt
        rw [subst_types_map] at hpt'
        -- both rules type the body in a context whose captured values are checked
        have key : ∀ c : List Param, CtxBound (ctxL c) vars (.Lambda ps b) →
            captured_typed O (.Program fs cs ss is eqs x) gt L c [] vars = true →
            is_type (erase u) (type_of (.Program fs cs ss is eqs x) gt (env_subst O tys)
              (append_params (zip_params (param_ids ps)
                (erase_all (subst_types (env_subst O tys) (param_types ps)))) c) b) = true →
            TCV O (.Program fs cs ss is eqs x) (erase (.FunctionType ts u))
              (.ClosureV ps b (.Env tys vars)) := by
          intro c hbd hk hu
          simp only [is_type] at hu
          split at hu
          · rename_i U hU
            have hUu := of_decide_eq_true hu
            rw [type_of_eq fs cs ss is eqs x gt _ b (Nat.lt_succ_self _), ctxL_append, ctxL_zip,
              subst_types_map] at hU
            have hc := TCV.clo (O := O) (P := .Program fs cs ss is eqs x) (tys := tys) (vs := vars)
              (instL gt) hGT (ctxL (env_subst O tys)) (ctxL c) hU hbd (fun y T a hy ha => by
                have := IHv a (by have := lookup_var_size ha; simp; omega) _
                  (captured_vals hk y T a rfl hy ha)
                rwa [erase_erase] at this) (tyAgree_env_subst hO tys)
            subst hUu
            rw [erase_erase] at hc
            simp only [erase]
            rw [← hpt']
            exact hc
          · cases hu
        rcases h with h | h
        · obtain ⟨-, hc⟩ := h
          obtain ⟨c, hc⟩ := of_decide_eq_true hc
          try simp only [Bool.and_eq_true] at hc
          obtain ⟨⟨⟨⟨hb, hcv⟩, -⟩, hk⟩, hu⟩ := hc
          exact key c (ctxBound_of hb hcv) hk hu
        · obtain ⟨c, hc⟩ := of_decide_eq_true h
          try simp only [Bool.and_eq_true] at hc
          obtain ⟨⟨-, ⟨hb, hcv⟩, hk⟩, hu⟩ := hc
          exact key _ (ctxBound_of hb hcv) hk hu
      | _ =>
        dsimp only at h
        clear ihn ihm IHv hv ht hGT
        exact .base (by
          rw [← base_value_eq]
          cases v <;> simp_all [erase, base_value])

open Classical in
/-- A value that the semantics admits at `t` is equivalent to a value of `TCV` at the erased `t`,
with instances whose bodies type check. -/
theorem tcv_of_admissible {O : Oracle} (hO : O.SoundRest) {P : Program} {L : List LambdaEntry}
    {t : Ty} {v : Value} (h : admissible O P L t v = true) :
    ∃ w, equiv_value v w = true ∧ ∃ GT, GTOk P GT ∧ TCV O P (erase t) w := by
  unfold admissible at h
  obtain ⟨w, gt, hg⟩ := of_decide_eq_true h
  simp only [Bool.and_eq_true] at hg
  have hGT := gtOk_of_instances_ok hg.2.1
  have := tcv_of_checks hO hGT _ w (Nat.lt_succ_self _) _ hg.2.2
  rw [erase_erase] at this
  exact ⟨w, hg.1, _, hGT, this⟩

end Inox.Joined
