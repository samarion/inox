/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.DiffInput
import Inox.Joined.FreeVarsComplete
import Inox.Joined.HasTypeTcv
import Inox.Joined.LamInstances
import Inox.Lowered.GuardTotal

/-!
# Expressions of the input that have function values of a type

`sideTy R e T` checks that the expression `e` of the variables of the input has a value of the type
`T` in every solution of the input, a value of type-checked closures (`side_value`): it has a value
since it is a variable or a lambda (`hasVal`), and its type is that of the type checker of closures
(`tcE`) under the types of its variables. `sideTotal R e T` checks that where functions are total,
the function value has a value at every argument (`side_total`): it is that of a variable of the
type, or of a lambda whose body is of the fragment that always has a value (`tk`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

/-- The variables of the input with the types that Inox gives them. -/
def inTys (R : InputRead) : List (Id × Ty) := R.vars.map fun p => (p.1, R.tyOf p.1 p.2)

/-- The types of the free variables of `e`, erased. -/
def sideCtx (R : InputRead) (e : Expr) : List (Id × Ty) :=
  (fvE e).filterMap fun x => ((inTys R).lookup x).map fun T => (x, erase T)

/-- The free variables of `e` are variables of the input whose values are those of type-checked
closures: of types of functions, or of `HasTyOk`. -/
def sideVars (R : InputRead) (e : Expr) : Bool :=
  (fvE e).all fun x => match (inTys R).lookup x with
    | some T => isArrow T || (hasTyFieldsB R.program && HasTyOk R.sorts T)
    | none => false

/-- Expressions that have a value wherever their variables do. -/
def hasVal : Expr → Bool
  | .Variable _ | .Lambda _ _ => true
  | _ => false

/-- The expression `e` of the variables of the input has a value of the type `T`. -/
def sideTy (R : InputRead) (e : Expr) (T : Ty) : Bool :=
  sideVars R e && hasVal e &&
    match tcE R.ctors R.sorts (instL (lamGt R e)) [] (sideCtx R e) e with
    | some U => Inox.Lowered.tyEq 100 (erase U) T
    | none => false

theorem ibVarTy_sideCtx {R : InputRead} : ∀ {xs : List Id} {x : Id} {T : Ty},
    ibVarTy (xs.filterMap fun x => ((inTys R).lookup x).map fun T => (x, erase T)) x = some T →
    x ∈ xs ∧ ∃ T0, (inTys R).lookup x = some T0 ∧ T = erase T0
  | [], _, _, h => by simp [ibVarTy] at h
  | y :: ys, x, T, h => by
    cases hy : (inTys R).lookup y with
    | none =>
      simp only [List.filterMap_cons, hy, Option.map_none] at h
      obtain ⟨h1, h2⟩ := ibVarTy_sideCtx h
      exact ⟨.tail _ h1, h2⟩
    | some T0 =>
      simp only [List.filterMap_cons, hy, Option.map_some, ibVarTy] at h
      split at h
      · next he => subst he; cases h; exact ⟨.head _, T0, hy, rfl⟩
      · obtain ⟨h1, h2⟩ := ibVarTy_sideCtx h
        exact ⟨.tail _ h1, h2⟩

theorem ibVarTy_sideCtx_of {R : InputRead} : ∀ {xs : List Id} {x : Id} {T0 : Ty}, x ∈ xs →
    (inTys R).lookup x = some T0 →
    ibVarTy (xs.filterMap fun x => ((inTys R).lookup x).map fun T => (x, erase T)) x =
      some (erase T0)
  | y :: ys, x, T0, hx, h => by
    by_cases hxy : x = y
    · subst hxy
      simp only [List.filterMap_cons, h, Option.map_some, ibVarTy, ite_true]
    · have ih := ibVarTy_sideCtx_of (R := R) ((List.mem_cons.mp hx).resolve_left hxy) h
      cases hy : (inTys R).lookup y with
      | none => simpa only [List.filterMap_cons, hy, Option.map_none] using ih
      | some T1 => simpa only [List.filterMap_cons, hy, Option.map_some, ibVarTy, ite_eq_right hxy] using ih

variable {O : Oracle}

/-- The values of the variables of the input, in a solution, as Inox types them. -/
theorem inTys_typed {R : InputRead} {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {x : Id} {T : Ty}
    (hx : (inTys R).lookup x = some T) :
    ∃ v, lookup_var bs x = .Ok v ∧ O.has_type R.program (.Env [] bs) v T = true := by
  obtain ⟨w, hw, hQ⟩ := bind_lookup_typed (Q := fun v T =>
      O.has_type R.program (Env.Env [] (R.bindsOf vs)) v T = true)
    (inTys R) vs bs (by rw [inTys, List.map_map]; exact hbs)
    (by
      rw [inTys, List.map_map]
      exact h.1.imp fun _ _ hv => by rcases hv with hv | hv; exacts [hv.2.1, hv.1])
    x T hx
  rw [bindsOf_eq hbs] at hQ
  exact ⟨w, hw, hQ⟩

/-- The values of the free variables of an expression of `sideVars`, in a solution. -/
theorem sideVars_typed (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {e : Expr} (hv : sideVars R e = true)
    {x : Id} (hx : x ∈ fvE e) :
    ∃ T v, (inTys R).lookup x = some T ∧ lookup_var bs x = .Ok v ∧
      TCV O R.program (erase T) v := by
  have h1 := List.all_eq_true.mp hv x hx
  split at h1
  · next T hT =>
    obtain ⟨v, hl, ht⟩ := inTys_typed h hbs hT
    refine ⟨T, v, hT, hl, ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h1
    rcases h1 with ha | ⟨hf, hk⟩
    · exact (funPlain_of_has_type hO hTW ha ht).2
    · exact tcv_of_has_type_nil hO hTW (hasTyFieldsB_ok hf) hk ht
  · cases h1

/-- An expression of `sideTy` has a value, of the type, in every solution of the input. -/
theorem side_value (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {e : Expr} {T : Ty}
    (he : sideTy R e T = true) :
    ∃ v, (∀ n, feval noGraph O R.program n (.Env [] bs) e = .Ok v) ∧ TCV O R.program T v := by
  simp only [sideTy, Bool.and_eq_true] at he
  obtain ⟨⟨hv, hval⟩, ht⟩ := he
  split at ht
  rotate_left
  · cases ht
  next U hU =>
  rw [← Inox.Lowered.tyEq_eq _ _ _ ht]
  have hvars := fun {x} => sideVars_typed (x := x) hO hTW h hbs hv
  obtain ⟨v, hev⟩ : ∃ v, ∀ n, feval noGraph O R.program n (.Env [] bs) e = .Ok v := by
    cases e <;> simp only [hasVal, Bool.false_eq_true] at hval
    case Variable x =>
      obtain ⟨-, v, -, hl, -⟩ := hvars (x := x) (by simp [fvE])
      exact ⟨v, fun n => by simp [fevalA, env_vars, hl]⟩
    case Lambda ps b => exact ⟨_, fun n => by simp only [fevalA]; rfl⟩
  refine ⟨v, hev, eval_with_tcv (qa := O.answer) hO (gtOk_of_instances_ok (lamGt_ok R e)) hU
    (fun x T a hx ha => ?_) (fun x hx => ?_) (tyAgree_nil) (n := 0) (tys := []) (vs := bs)
    (by rw [eval_with_answer]; exact Inox.Truth.feval_sound_guarded hO hTW (hev 0))⟩
  · obtain ⟨hm, T0, hT0, rfl⟩ := ibVarTy_sideCtx hx
    obtain ⟨T1, v1, hT1, hl, hv1⟩ := hvars hm
    rw [hT0] at hT1; cases hT1
    rw [ha] at hl; cases hl
    rwa [erase_erase]
  · have hm := fvE_sound _ hx
    obtain ⟨T1, v1, hT1, hl, -⟩ := hvars hm
    exact ⟨fun _ => ⟨v1, hl⟩, fun _ => by rw [sideCtx, ibVarTy_sideCtx_of hm hT1]; rfl⟩

/-- The function value of `e`, of `sideTy` at `FunctionType Ts U`, has a value at every argument,
where functions are total: `e` is a variable of the type, or a lambda of the parameters and
variables of integers and Booleans whose body always has a value. -/
def sideTotal (R : InputRead) (e : Expr) (Ts : List Ty) (U : Ty) : Bool :=
  match e with
  | .Variable x => match (inTys R).lookup x with
    | some T => Inox.Lowered.tyEq 100 T (.FunctionType Ts U)
    | none => false
  | .Lambda ps b => match Ts.mapM Inox.Lowered.skOf with
    | some ks => (param_ids ps).length == ks.length &&
      (Inox.Lowered.tk false (Inox.Lowered.fkOf false R.program) ((param_ids ps).zip ks ++
        (fvE (.Lambda ps b)).filterMap fun x => (((inTys R).lookup x).bind Inox.Lowered.skOf).map
          (x, ·)) b).isSome
    | none => false
  | _ => false

theorem skOf_has {P : Program} {T : Ty} {k : Inox.Lowered.SK} (hk : Inox.Lowered.skOf T = some k)
    {v : Value} (h : TCV O P T v) : k.has v := by
  cases T <;> simp only [Inox.Lowered.skOf, Option.some.injEq, reduceCtorEq] at hk <;> subst hk <;>
    cases h <;> rename_i h <;> cases v <;> simp [baseV] at h
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem skOf_erase {T : Ty} {k : Inox.Lowered.SK} (hk : Inox.Lowered.skOf T = some k) :
    erase T = T := by
  cases T <;> simp_all [Inox.Lowered.skOf, erase]

theorem skOf_hasL {P : Program} : ∀ {Ts : List Ty} {ks : List Inox.Lowered.SK} {xs : List Value},
    Ts.mapM Inox.Lowered.skOf = some ks → TCVL O P Ts xs → Inox.Lowered.SK.hasL ks xs
  | [], ks, _, h, hx => by
    obtain rfl : ks = [] := by simpa using h.symm
    cases hx; trivial
  | T :: Ts, ks, _, h, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨k, hk, ks', hks, rfl⟩ := h
    cases hx with
    | cons hv hvs => exact ⟨skOf_has hk hv, skOf_hasL hks hvs⟩

/-- A function value of `sideTotal` has a value at arguments of the types of its parameters, where
functions are total. -/
theorem side_total (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (htot : R.total = true)
    {vs : List Value} (h : InputSolution O R vs) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {e : Expr} {Ts : List Ty} {U : Ty}
    (hs : sideVars R e = true) (he : sideTotal R e Ts U = true) {v : Value}
    {m : Int}
    (hev : feval noGraph O R.program m (.Env [] bs) e = .Ok v) (hTs : ∀ T ∈ Ts, Sh R.program T)
    {ys : List Value} (hys : TRL O R.program Ts ys ys) (hyt : TCVL O R.program Ts ys) :
    ∃ a, Has O R.program v ys a := by
  unfold sideTotal at he
  split at he
  · next x =>
    split at he
    · next T hT =>
      rw [Inox.Lowered.tyEq_eq _ _ _ he] at hT
      obtain ⟨w, hw, ht⟩ := inTys_typed h hbs hT
      simp only [fevalA, env_vars, hw, Result.Ok.injEq] at hev
      subst hev
      have hP : R.program = .Program R.funs R.ctors R.sorts R.interps
          (if R.extEq then .ExtensionalEquality else .NoFunctionEquality) .TotalFunctions := by
        simp [InputRead.program, htot]
      have hh := have_types_sh hO hTW (E := bs) hTs hys
      rw [hP] at ht hh hTW ⊢
      exact has_of_total hO hTW ht hh
    · cases he
  · next ps b =>
    split at he
    rotate_left
    · cases he
    next ks hks =>
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    obtain ⟨hl, hk⟩ := he
    obtain ⟨⟨k, n⟩, hk⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨cs, hcs, hE⟩ := Inox.Lowered.envK_bind_all (skOf_hasL hks hyt) hl
    simp only [fevalA, Result.Ok.injEq] at hev
    subst hev
    obtain ⟨a, ha, -⟩ := Inox.Lowered.tk_total hO (Inox.Lowered.fkOf_ok false R.program) hk
      (env := .Env [] (append_env cs (sort_bindings (trim_vars (.Lambda ps b) [] bs)))) (by
        intro x k' hx
        simp only [env_vars]
        rw [List.lookup_append] at hx
        cases hz : ((param_ids ps).zip ks).lookup x with
        | some k1 =>
          rw [hz] at hx
          obtain rfl : k1 = k' := by simpa using hx
          obtain ⟨w, hw, hkw⟩ := hE [] x k1 hz
          exact ⟨w, by rw [append_env_eq]; exact lookup_append_of_ok hw, hkw⟩
        | none =>
          rw [hz, Option.none_or] at hx
          have hxp : x ∉ param_ids ps := fun hm => by
            rw [List.lookup_eq_none_iff] at hz
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
            have := hz ((param_ids ps)[i], ks[i]'(hl ▸ hi)) (by
              rw [List.mem_iff_getElem]; exact ⟨i, by simpa [hl] using hl ▸ hi, by simp⟩)
            simp at this
          obtain ⟨y, hy, hyk⟩ := List.mem_filterMap.mp (Inox.Lowered.mem_of_lookup hx)
          obtain ⟨k2, hk2, he2⟩ := Option.map_eq_some_iff.mp hyk
          cases he2
          obtain ⟨T1, w, hT1, hw, hwt⟩ := sideVars_typed hO hTW h hbs hs hy
          rw [hT1, Option.bind_some] at hk2
          rw [skOf_erase hk2] at hwt
          refine ⟨w, ?_, skOf_has hk2 hwt⟩
          rw [append_env_eq, lookup_append_of_ne (keys_bind_all hcs x hxp),
            Inox.Canon.lookup_sort_trim (fvE_complete _ hy)]
          exact hw)
    refine ⟨a, (n : Int) + 1, ?_⟩
    have := Inox.Truth.feval_sound_guarded hO hTW ha
    have hn : ¬ ((n : Int) + 1 ≤ 0) := by omega
    simp only [apply, capture, hn, hcs, ↓reduceDIte, add_sub_cancel_right]
    exact this
  · cases he

/-- An expression of `sideVars` has the same value in bindings that extend those of a solution. -/
theorem side_agree {R : InputRead} {vs : List Value} {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {e : Expr} (hs : sideVars R e = true)
    (cs : List Binding) : Inox.Local.Agree e bs (bs ++ cs) := fun z hz => by
  have h1 := List.all_eq_true.mp hs z (fvE_sound _ hz)
  split at h1
  · next T hT =>
    have hm : z ∈ R.vars.map Prod.fst := by
      obtain ⟨p, hp, he⟩ := List.mem_map.mp (Inox.Lowered.mem_of_lookup hT)
      cases he
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
    obtain ⟨v, hv⟩ := lookup_bind_all_mem hbs z hm
    rw [hv, lookup_append_of_ok hv]
  · cases h1

theorem sideTy_vars {R : InputRead} {e : Expr} {T : Ty} (h : sideTy R e T = true) :
    sideVars R e = true := by
  simp only [sideTy, Bool.and_eq_true] at h
  exact h.1.1

end Inox.Joined
