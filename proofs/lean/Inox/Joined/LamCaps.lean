module

public import Inox.Joined.LamTy
public import Inox.Joined.GTCombine
public import Inox.EquivTrans
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# Closures that capture function values

A closure of a lambda of integer and Boolean parameters that captures integers and function
values, each admissible under instances of its own, is admissible: the instances of the captured
values combine into one list (`combine_checks`), under which the body type checks too.
-/

namespace Inox.Joined

open Inox.Semantics

/-- The first type of `x` in a context of distinct variables is that of its entry. -/
theorem ctx_type_map_mem {f : Ty → Ty} {x : Id} {T : Ty} : ∀ {cs : List (Id × Ty)},
    (cs.map Prod.fst).Nodup → (x, T) ∈ cs →
    ctx_type (cs.map fun p => Param.Param p.1 (f p.2)) x = some (f T)
  | [], _, h => by cases h
  | (y, U) :: cs, hnd, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.map_cons, ctx_type]
    rcases List.mem_cons.mp h with h | h
    · cases h; simp
    · have hxy : x ≠ y := fun e => hnd.1 (by rw [← e]; exact List.mem_map.mpr ⟨(x, T), h, rfl⟩)
      simp only [hxy]
      exact ctx_type_map_mem hnd.2 h

/-- An integer checks at the integers, without instances. -/
theorem int_checks {O : Oracle} {P : Program} (i : Int) :
    ∃ gt, instances_ok P gt gt = true ∧ FunsOk P gt ∧
      value_checks O P gt (O.lambdas P) (erase .IntegerType) (.IntV i) = true :=
  ⟨[], by simp [instances_ok], fun _ _ _ _ h => by simp at h, by
    simp [erase, value_checks]⟩

/-- Consistent instances are of functions of the program. -/
theorem funsOk_of_ok {P : Program} {gt : List Inst} (h : instances_ok P gt gt = true) :
    FunsOk P gt := by
  intro g tps ts u hi
  have hc := instances_ok_mem h _ hi
  cases P with
  | Program fs cs ss is eqs x =>
  simp only [instances_ok, Bool.and_true] at hc
  simp only [instFuns]
  split at hc
  · exact ⟨_, ‹lookup_fun fs g = _›⟩
  · cases hc

/-- An admissible value is equivalent to one that checks under consistent instances of functions
of the program. -/
theorem checks_of_admissible {O : Oracle} {P : Program} {T : Ty} {v : Value}
    (h : admissible O P (O.lambdas P) T v = true) :
    ∃ w, equiv_value v w = true ∧ ∃ gt, instances_ok P gt gt = true ∧ FunsOk P gt ∧
      value_checks O P gt (O.lambdas P) (erase T) w = true := by
  unfold admissible at h
  simp only [decide_eq_true_eq, Bool.and_eq_true] at h
  obtain ⟨w, gt, hw, h1, h2⟩ := h
  exact ⟨w, hw, gt, h1, funsOk_of_ok h1, h2⟩

/-- A value equivalent to an admissible one is admissible. -/
theorem admissible_of_eqv {O : Oracle} {P : Program} {L : List LambdaEntry} {T : Ty} {v v' : Value}
    (he : equiv_value v v' = true) (h : admissible O P L T v' = true) :
    admissible O P L T v = true := by
  unfold admissible at h ⊢
  simp only [decide_eq_true_eq, Bool.and_eq_true] at h ⊢
  obtain ⟨w, gt, hw, h1⟩ := h
  exact ⟨w, gt, Inox.Equivalent.eqv_trans he hw, h1⟩

/-- Bindings with the value of each variable `x` replaced by `W x` of it. -/
def mapVals (W : Id → Value → Value) : List Binding → List Binding
  | [] => []
  | .Binding x v :: bs => .Binding x (W x v) :: mapVals W bs

theorem lookup_mapVals_ok (W : Id → Value → Value) (x : Id) {v : Value} : ∀ {bs : List Binding},
    lookup_var bs x = .Ok v → lookup_var (mapVals W bs) x = .Ok (W x v)
  | [], h => by simp [lookup_var] at h
  | .Binding y u :: bs, h => by
    simp only [mapVals, lookup_var] at h ⊢
    split
    · rename_i hxy; subst hxy; simp only [dite_true, Result.Ok.injEq] at h; rw [h]
    · rename_i hxy; simp only [hxy, dite_false] at h; exact lookup_mapVals_ok W x h

theorem lookup_mapVals_stuck (W : Id → Value → Value) (x : Id) : ∀ {bs : List Binding},
    lookup_var bs x = .Stuck → lookup_var (mapVals W bs) x = .Stuck
  | [], _ => by simp [mapVals, lookup_var]
  | .Binding y u :: bs, h => by
    simp only [mapVals, lookup_var] at h ⊢
    split
    · rename_i hxy; simp [hxy] at h
    · rename_i hxy; simp only [hxy, dite_false] at h; exact lookup_mapVals_stuck W x h

/-- A closure is equivalent to the one whose captured values are equivalent to its own. -/
theorem eqv_closure_vars {ps : List Param} {b : Expr} {tys : List TypeBinding}
    {vars vars' : List Binding} (h : ∀ x, equiv_lookup x vars x vars' = true) :
    equiv_value (.ClosureV ps b (.Env tys vars)) (.ClosureV ps b (.Env tys vars')) = true := by
  rw [Inox.Equivalent.eqv_iff]
  simp only [Inox.Equivalent.Inv]
  obtain ⟨xs, hx, dx⟩ := Inox.Equivalent.refl_params ps [] Inox.Equivalent.Diag.nil
    fun x t _ rho hd => Inox.Equivalent.refl_type (Inox.Equivalent.TEq.self tys) hd t
  obtain ⟨ys, hy, dy⟩ := Inox.Equivalent.refl_expr (Inox.Equivalent.TEq.self tys)
    (Inox.Equivalent.Diag.bind Inox.Equivalent.Diag.nil ps) b
  refine ⟨ps, b, tys, vars', xs ++ ys, rfl, by rw [hx, hy]; simp, ?_⟩
  rw [Inox.Equivalent.captures_iff]
  intro x y hm
  have hxy : x = y := by
    rcases List.mem_append.1 hm with hm | hm
    · exact dx x y hm
    · exact dy x y hm
  subst hxy
  exact h x

/-- Bindings whose values are replaced by equivalent ones are equivalent. -/
theorem lookup_mapVals_eqv (W : Id → Value → Value) (hW : ∀ x v, equiv_value v (W x v) = true)
    (vars : List Binding) (x : Id) : equiv_lookup x vars x (mapVals W vars) = true := by
  rw [Inox.Equivalent.lookup_eq]
  cases hl : lookup_var vars x with
  | Ok v => rw [lookup_mapVals_ok W x hl]; simp [Inox.Equivalent.lk, hW]
  | Stuck => rw [lookup_mapVals_stuck W x hl]; simp [Inox.Equivalent.lk]
  | OutOfFuel => exact absurd hl (Inox.Equivalent.lookup_not_oof _ _)

variable [Inox.Bridge.FunTyping]

/-- A closure of a lambda of integer and Boolean parameters, which captures the variables of
`cs`, bound in `vs` to integers or to values of function types equivalent to values that check
at their types under instances of their own, whose body is pure and type checks without
instances, in the context of the erased types of `cs`, of declared types, is admissible. -/
theorem admissible_lam_caps {O : Oracle} (hO : O.Sound) {P : Program} {ps : List Param}
    {b : Expr} {Ts : List Ty} {U : Ty} {vs : List Binding} {cs : List (Id × Ty)}
    (hpi : (param_types ps).all intOrBool = true)
    (hpe : erase_all (param_types ps) = erase_all Ts)
    (hpure : pure_expr (program_sorts P) b = true)
    (hdecl : declared_params (program_sorts P) (cs.map fun p => .Param p.1 (erase p.2)) = true)
    (hnd : (cs.map Prod.fst).Nodup)
    (hfree : ∀ x, x ∉ param_ids ps → occurs_free x b = true → x ∈ cs.map Prod.fst)
    (hcap : ∀ p ∈ cs, ∃ v, lookup_var vs p.1 = .Ok v ∧
      ((p.2 = .IntegerType ∧ ∃ i, v = .IntV i) ∨
       ((∃ As B, p.2 = .FunctionType As B) ∧ ∃ w, equiv_value v w = true ∧
        ∃ gt, instances_ok P gt gt = true ∧ FunsOk P gt ∧
          value_checks O P gt (O.lambdas P) (erase p.2) w = true)))
    {gt0 : List Inst}
    (hty : type_of P gt0 [] (append_params (zip_params (param_ids ps) (param_types ps))
      (cs.map fun p => .Param p.1 (erase p.2))) b = some (erase U))
    (hgt0 : instances_ok P gt0 gt0 = true := by simp [instances_ok]) :
    admissible O P (O.lambdas P) (.FunctionType Ts U) (.ClosureV ps b (.Env [] vs)) = true := by
  classical
  -- the witnesses: for a captured variable, a value equivalent to its own that checks
  let Good : Id → Value → Value → Prop := fun x v w => equiv_value v w = true ∧
    ∃ p ∈ cs, p.1 = x ∧ ∃ gt, instances_ok P gt gt = true ∧ FunsOk P gt ∧
      value_checks O P gt (O.lambdas P) (erase p.2) w = true
  let W : Id → Value → Value := fun x v => if h : ∃ w, Good x v w then Classical.choose h else v
  have hW : ∀ x v, equiv_value v (W x v) = true := by
    intro x v
    simp only [W]
    split
    · rename_i h; exact (Classical.choose_spec h).1
    · exact Inox.Equivalent.eqv_refl v
  have hgood : ∀ p ∈ cs, ∀ v, lookup_var vs p.1 = .Ok v → ∃ gt, instances_ok P gt gt = true ∧
      FunsOk P gt ∧ value_checks O P gt (O.lambdas P) (erase p.2) (W p.1 v) = true := by
    intro p hp v hl
    have hex : ∃ w, Good p.1 v w := by
      obtain ⟨v', hl', hv⟩ := hcap p hp
      rw [hl] at hl'; cases hl'
      rcases hv with ⟨hT, i, rfl⟩ | ⟨-, w, hw, h⟩
      · obtain ⟨gt, h1, h2, h3⟩ := int_checks (O := O) (P := P) i
        exact ⟨_, Inox.Equivalent.eqv_refl _, p, hp, rfl, gt, h1, h2, by rw [hT]; exact h3⟩
      · exact ⟨w, hw, p, hp, rfl, h⟩
    have hWv : W p.1 v = Classical.choose hex := by simp only [W, hex, dite_true]
    obtain ⟨-, p', hp', he, h⟩ := Classical.choose_spec hex
    have : p' = p := List.inj_on_of_nodup_map hnd hp' hp he
    subst this
    rw [hWv]; exact h
  let vs' := mapVals W vs
  refine admissible_of_eqv (eqv_closure_vars (lookup_mapVals_eqv W hW vs)) ?_
  let valOf : Id → Value := fun x => match lookup_var vs' x with
    | .Ok v => v
    | _ => .UnitV
  have hval : ∀ p ∈ cs, ∃ v, lookup_var vs' p.1 = .Ok v ∧ valOf p.1 = v ∧
      ∃ gt, instances_ok P gt gt = true ∧ FunsOk P gt ∧
        value_checks O P gt (O.lambdas P) (erase p.2) v = true := by
    intro p hp
    obtain ⟨v, hl, -⟩ := hcap p hp
    have hl' := lookup_mapVals_ok W p.1 hl
    exact ⟨_, hl', by simp only [valOf, vs', hl'], hgood p hp v hl⟩
  obtain ⟨G0, hG0, fG0, hcG0⟩ := combine_checks (O := O) (P := P) (L := O.lambdas P)
    (cs.map fun p => (p.2, valOf p.1)) (by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      obtain ⟨v, -, hv, h⟩ := hval p hp
      simp only [hv]; exact h)
  have hG : instances_ok P (G0 ++ gt0) (G0 ++ gt0) = true := instances_ok_append hG0 hgt0 fG0
  have hcG : ∀ q ∈ cs.map fun p => (p.2, valOf p.1),
      value_checks O P (G0 ++ gt0) (O.lambdas P) (erase q.1) q.2 = true := fun q hq =>
    value_checks_mono (by rw [instL_append]; exact instAgree_append _ _) _ _
      (Nat.lt_succ_self _) _ (hcG0 q hq)
  refine admissible_lam_gt hO hG hpi hpe hpure (Γ := cs.map fun p => .Param p.1 (erase p.2)) hdecl
    (fun x hxp hxb => ?_) (type_of_mono (instAgree_shadow hG0 hgt0 fG0) hty)
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hfree x hxp hxb)
  obtain ⟨v, hl, hv, -⟩ := hval p hp
  have hc := hcG (p.2, valOf p.1) (List.mem_map.mpr ⟨p, hp, rfl⟩)
  simp only [hv] at hc
  exact ⟨v, erase p.2, hl, ctx_type_map_mem hnd hp, by rw [erase_erase]; exact hc⟩

end Inox.Joined
