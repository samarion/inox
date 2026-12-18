/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Read
import Inox.Lowered.TypingOf

/-!
# Witnesses of function values

A counterexample of a quantifier over function values is a value that Inox gives the type of the
parameter of the quantifier. Where the link applies the function values of a type with the same
erasure through a function `g` of the query (`Link.wa`), of parameters that `ArgOf` types as Inox
does and of a result that `OfTy` types as Inox does, the counterexample is a function value of
the type of `g` as `FunPlain` types it: Inox types the closure and its applications without
refinements alike.
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (OfTy)

theorem erase_all_length : ∀ Ts : List Ty, (erase_all Ts).length = Ts.length
  | [] => rfl
  | _ :: Ts => by simp only [erase_all, List.length_cons, erase_all_length Ts]

/-- A type whose base is of integers or Booleans is its base once without refinements. -/
theorem ground_baseTy_ib : ∀ U : Ty, intOrBool (baseTy U) = true → ground U = baseTy U
  | .RefinementType _ B _, h => by
    simp only [ground, baseTy] at h ⊢; exact ground_baseTy_ib B h
  | .IntegerType, _ | .BooleanType, _ => rfl
  | .TypeParameter _, h | .UnitType, h | .CharType, h | .RealType, h | .StringType, h
  | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .TupleType _, h | .SetType _, h
  | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .ADTType _ _, h | .PropType, h
  | .PiType _ _, h | .SigmaType _ _, h => by simp [baseTy, intOrBool] at h

theorem ground_all_ib : ∀ Ts : List Ty, (∀ T ∈ Ts, intOrBool T = true) → ground_all Ts = Ts
  | [], _ => by simp [ground_all]
  | T :: Ts, h => by
    have h1 := h T List.mem_cons_self
    simp only [ground_all, ground_all_ib Ts fun U hU => h U (List.mem_cons_of_mem _ hU)]
    cases T <;> simp_all [intOrBool, ground]

/-- `FunInner` only reads the types of integers and Booleans of a type of function values, which
are the same without refinements. -/
theorem funInner_ground {O : Oracle} {R : InputRead} {U : Ty} {r : Value}
    (h : FunInner O R (ground U) r) : FunInner O R U r := by
  cases U with
  | FunctionType Ts U' =>
    intro hTs hU
    have hg := ground_all_ib Ts hTs
    have hU' := ground_baseTy_ib U' hU
    simp only [ground, hg, hU'] at h
    have hb : baseTy (baseTy U') = baseTy U' := by
      generalize hB : baseTy U' = B at hU
      cases B <;> simp_all [intOrBool, baseTy]
    simp only [FunInner, hb] at h
    exact h hTs hU
  | _ => trivial

/-- A value that Inox gives, without variables of types, a type of function values `T` is a
function value of a type of function values with the same erasure, of parameters of `argFnOk`
and of a result of `resTyOk`, as `FunPlain` types it. -/
theorem funPlain_of_has_type {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) {vars : List Binding} {T : Ty} {Ts : List Ty} {U : Ty}
    {v : Value} (hT : (∃ As W, T = .FunctionType As W) ∨ ∃ qs W, T = .PiType qs W)
    (he : erase (.FunctionType Ts U) = erase T)
    (hTs : ∀ A ∈ Ts, argFnOk R.ctors R.sorts A = true) (hU : resTyOk U = true)
    (h : O.has_type R.program (.Env [] vars) v T = true) :
    FunPlain O R (.FunctionType Ts U) v := by
  rcases hT with ⟨As, W, rfl⟩ | ⟨qs, W, rfl⟩
  · simp only [erase, Ty.FunctionType.injEq] at he
    obtain ⟨hA, hW⟩ := he
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v with
    | ClosureV ps b e =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨-, ⟨hps, hf⟩, -⟩ := h
      rw [show env_types (.Env [] vars) = [] from rfl, resolve_all_empty hO] at hps
      refine ⟨⟨ps, b, e, rfl, by rw [hps, hA]⟩, fun xs hxs qa hqa n r ha => ?_⟩
      have hvs := have_types_argOf hO hTW (vars := vars) hxs hTs
      have F := fht_with hO hTW hf hqa ha
      simp only [env_types, resolve_all_empty hO, resolve_empty hO] at F
      have hr := F.2.1 (by
        rw [← Inox.Equivalent.ground_erase_all As, ← hA, Inox.Equivalent.ground_erase_all]; exact hvs)
      rw [← Inox.Equivalent.ground_erase W, ← hW, Inox.Equivalent.ground_erase] at hr
      exact ⟨ofTy_resG hO hTW hU hr, fun _ => funInner_ground (funInner_of hO hTW hr)⟩
    | _ => simp at h
  · simp only [erase, Ty.FunctionType.injEq] at he
    obtain ⟨hA, hW⟩ := he
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v with
    | ClosureV ps b e =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨-, ⟨hps, hf⟩, -⟩ := h
      rw [show env_types (.Env [] vars) = [] from rfl, resolve_params_empty hO] at hps
      refine ⟨⟨ps, b, e, rfl, by rw [hps, hA]⟩, fun xs hxs qa hqa n r ha => ?_⟩
      have hvs := have_types_argOf hO hTW (vars := vars) hxs hTs
      have hlen : xs.length = (param_ids qs).length := by
        have := congrArg List.length hA
        rw [erase_params_types] at this
        simp only [erase_all_length] at this
        rw [Inox.Simplified.param_ids_length, ← param_types_len, ← this]; exact hxs.length_eq
      obtain ⟨bs, hbs⟩ := Inox.Simplified.bind_of_length (param_ids qs) xs hlen
      have F := pht_with hO hTW hf hqa hbs ha
      simp only [env_types, resolve_params_empty hO, resolve_empty hO] at F
      have hr := F.1 (by
        rw [← Inox.Equivalent.ground_erase_params', ← hA, Inox.Equivalent.ground_erase_all]; exact hvs)
      rw [← Inox.Equivalent.ground_erase W, ← hW, Inox.Equivalent.ground_erase] at hr
      exact ⟨ofTy_resG hO hTW hU hr, fun _ => funInner_ground (funInner_of hO hTW hr)⟩
    | _ => simp at h

/-- The lookup of type parameters zipped with the erasures of types agrees, up to erasure, with
the substitution that binds them to the types. -/
theorem zip_erase_lookup (tparams : List Id) (Us : List Ty) (x : Id) :
    ((tparams.zip (erase_all Us)).lookup x).map erase =
      (Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types tparams Us []) x).map erase := by
  rw [Inox.TypeSubst.bindS_bind_types_lookup]
  induction tparams generalizing Us with
  | nil => simp
  | cons y ids ih =>
    cases Us with
    | nil => simp [erase_all]
    | cons U Us =>
      simp only [erase_all, List.zip_cons_cons, List.lookup_cons]
      split <;> simp_all [Inox.Semantics.erase_erase]

/-- A type that mentions no variable pairs with itself without pairing variables. -/
theorem pair_closed {n : Nat} {T : Ty} (h : closedIn n [] T = true) :
    pair_type [] [] [] T T = some [] := by
  obtain ⟨ps, hps, -⟩ :=
    Inox.Equivalent.refl_type (Inox.Equivalent.TEq.self []) Inox.Equivalent.Diag.nil T
  rw [hps]
  cases ps with
  | nil => rfl
  | cons p ps =>
    obtain ⟨x, y⟩ := p
    have hf := ((Inox.Equivalent.fr_all (tys1 := []) (tys2 := []) (sizeOf T + 1)).2 T
      (Nat.lt_succ_self _) [] T) _ hps x y List.mem_cons_self
    exact absurd (fv_closedIn n [] T h hf.2.2.1) (by simp)

/-- The type that `fnFieldTy` gives a type has its erasure. -/
theorem erase_fnFieldTy : ∀ T : Ty, erase (fnFieldTy T) = erase T
  | .PiType ps U => by
    simp only [fnFieldTy, plainTy, erase, erase_params_types, ← erase_baseTy U]
    split <;> simp [erase_all_map_baseTy]
  | .FunctionType _ _ | .TypeParameter _ | .TupleType _ | .SetType _ | .BagType _ | .MapType _ _
  | .ADTType _ _ | .RefinementType _ _ _ | .SigmaType _ _
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType => rfl

/-- A function value of a field of a value of a datatype, of the type of the field with the type
arguments of the datatype substituted (as Inox types the fields), is of the type that `FieldFns`
gives it where that type is of `fnFieldOk`. -/
theorem fieldFn_of_has_type {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) {tparams : List Id} {Us : List Ty} {T0 : Ty}
    {w' : List Binding} {v : Value} (hA : isArrow T0 = true)
    (hok : fnFieldOk R.ctors R.sorts (fnFieldTy (arrowAt (tparams.zip (erase_all Us)) T0)) = true)
    (h : O.has_type R.program (.Env [] w') v
      (Inox.TypeSubst.dsubst (Inox.TypeSubst.bindS Inox.TypeSubst.noS
        (bind_types tparams Us [])) T0) = true) :
    FunPlain O R (fnFieldTy (arrowAt (tparams.zip (erase_all Us)) T0)) v := by
  have he : erase (fnFieldTy (arrowAt (tparams.zip (erase_all Us)) T0)) =
      erase (Inox.TypeSubst.dsubst (Inox.TypeSubst.bindS Inox.TypeSubst.noS
        (bind_types tparams Us [])) T0) := by
    rw [erase_fnFieldTy, arrowAt]
    exact Inox.TypeSubst.erase_dsubst_congr (zip_erase_lookup tparams Us) T0
  generalize fnFieldTy (arrowAt (tparams.zip (erase_all Us)) T0) = F at hok he ⊢
  cases F with
  | FunctionType Ts U =>
    simp only [fnFieldOk, Bool.and_eq_true, List.all_eq_true] at hok
    refine funPlain_of_has_type hO hTW ?_ he hok.1 hok.2 h
    cases T0 <;> simp [isArrow] at hA <;> simp [Inox.TypeSubst.dsubst]
  | _ => simp [fnFieldOk] at hok

/-- The function values of the fields of a value of a datatype of closed type arguments, as Inox
types it, are of the types that `FieldFns` gives them. -/
theorem fieldFns_of_has_type {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) {E : List Binding} {s : Id} {Us : List Ty} {v : Value}
    (hU : ∀ U ∈ Us, pair_type [] [] [] U U = some [])
    (h : O.has_type R.program (.Env [] E) v (.ADTType s Us) = true) :
    FieldFns O R (.ADTType s Us) v := by
  cases v with
  | ADTV c tps vs =>
    unfold FieldFns
    intro fs tparams inv eq hc hs
    have hf := Inox.TypeSubst.adt_fields_dsubst hTW rfl hc hs hU h
    refine hf.imp fun {p w} hp => ?_
    cases p with
    | Param _ T0 =>
      obtain ⟨w', hw⟩ := hp
      exact fun hA hok => fieldFn_of_has_type hO hTW hA hok hw
  | _ => unfold FieldFns; trivial

mutual
/-- The function values of the components of a value of a type of tuples, at any nesting, as Inox
types them, are of the types that `CompFn` gives them. -/
theorem compFn_of_has_type {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) {B : List Binding} :
    ∀ (T : Ty) (v : Value), O.has_type R.program (.Env [] B) v T = true → CompFn O R T v
  | .TupleType Ts, v, h => by
    obtain ⟨vs, rfl, hvs⟩ := (Inox.Lowered.has_type_tuple hO hTW).mp h
    simp only [CompFn]
    exact compFns_of_has_type hO hTW Ts vs hvs
  | .FunctionType As W, v, h => by
    simp only [CompFn]
    exact fun Ts U he hA hU => funPlain_of_has_type hO hTW (.inl ⟨_, _, rfl⟩) he hA hU h
  | .PiType qs W, v, h => by
    simp only [CompFn]
    exact fun Ts U he hA hU => funPlain_of_has_type hO hTW (.inr ⟨_, _, rfl⟩) he hA hU h
  | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _
  | .RealType, _, _ | .StringType, _, _ | .BVType .., _, _ | .FPType .., _, _
  | .RoundingModeType, _, _ | .PropType, _, _ | .TypeParameter _, _, _ | .SetType _, _, _
  | .BagType _, _, _ | .MapType .., _, _ | .ADTType .., _, _ | .RefinementType .., _, _
  | .SigmaType .., _, _ => by simp [CompFn]
/-- `compFn_of_has_type` of each component. -/
theorem compFns_of_has_type {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) {B : List Binding} :
    ∀ (Ts : List Ty) (vs : List Value),
      List.Forall₂ (fun v t => O.has_type R.program (.Env [] B) v t = true) vs Ts →
      CompFns O R Ts vs
  | [], [], .nil => by simp [CompFns]
  | T :: Ts, v :: vs, .cons h hs => by
    simp only [CompFns]
    exact ⟨compFn_of_has_type hO hTW T v h, compFns_of_has_type hO hTW Ts vs hs⟩
end

/-- The type of function values of `plainTy` of a type of function values is of the erasures of
the types of `FnPlainAt` of the type. -/
theorem fnPlainAt_plainTy {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) {B : List Binding} {T : Ty} {v : Value} (hA : isArrow T = true)
    (h : O.has_type R.program (.Env [] B) v T = true) : CompFn O R (plainTy T) v := by
  match T, hA, h with
  | .FunctionType As W, _, h =>
    simp only [plainTy, CompFn]
    exact fun Ts U he hA' hU => funPlain_of_has_type hO hTW (.inl ⟨_, _, rfl⟩)
      (by rw [he, ← erase_plainTy (.FunctionType As W)]; rfl) hA' hU h
  | .PiType qs W, _, h =>
    simp only [plainTy, CompFn]
    exact fun Ts U he hA' hU => funPlain_of_has_type hO hTW (.inr ⟨_, _, rfl⟩)
      (by rw [he, ← erase_plainTy (.PiType qs W)]; rfl) hA' hU h

mutual
/-- The function values of the components of a value of a type, at any nesting of dependent
tuples and tuples, as Inox types them, are of the types that `CompFn` of its `sigComp` gives
them. -/
theorem compFn_sigComp {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) :
    ∀ (T : Ty) {B : List Binding} {v : Value}, O.has_type R.program (.Env [] B) v T = true →
      CompFn O R (sigComp T) v
  | .RefinementType _ T0 _, _, _, h => by
    simp only [sigComp]
    exact compFn_sigComp hO hTW T0 ((Inox.Lowered.has_type_ref hO hTW).1 h).1
  | .SigmaType ps U, _, _, h => by
    obtain ⟨vs, rfl, hs⟩ := (Inox.Lowered.has_type_sigma hO hTW).1 h
    simp only [sigComp, CompFn]
    exact compFns_sigComps hO hTW ps U hs
  | .TupleType Ts, _, _, h => by
    obtain ⟨vs, rfl, hs⟩ := (Inox.Lowered.has_type_tuple hO hTW).1 h
    simp only [sigComp, CompFn]
    exact compFns_sigCompAll hO hTW Ts hs
  | .FunctionType _ _, _, _, h | .PiType _ _, _, _, h => by
    simp only [sigComp]
    exact fnPlainAt_plainTy hO hTW rfl h
  | .IntegerType, _, _, _ | .BooleanType, _, _, _ | .UnitType, _, _, _ | .CharType, _, _, _
  | .RealType, _, _, _ | .StringType, _, _, _ | .BVType .., _, _, _ | .FPType .., _, _, _
  | .RoundingModeType, _, _, _ | .PropType, _, _, _ | .TypeParameter _, _, _, _
  | .SetType _, _, _, _ | .BagType _, _, _, _ | .MapType .., _, _, _ | .ADTType .., _, _, _ => by
    simp [sigComp, plainTy, CompFn]
termination_by T => sizeOf T
/-- `compFn_sigComp` of the components of a dependent tuple. -/
theorem compFns_sigComps {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) :
    ∀ (ps : List Param) (U : Ty) {B : List Binding} {vs : List Value},
      Inox.Lowered.SigmaTyped O R.program (.Env [] B) vs ps U →
      CompFns O R (sigComps ps ++ [sigComp U]) vs
  | [], U, _, [v], h => by
    simp only [sigComps, List.nil_append, CompFns, and_true]
    exact compFn_sigComp hO hTW U h
  | [], _, _, [], h | [], _, _, _ :: _ :: _, h | _ :: _, _, _, [], h => by
    simp [Inox.Lowered.SigmaTyped] at h
  | .Param _ t :: ps, U, _, v :: vs, h => by
    simp only [Inox.Lowered.SigmaTyped, env_bind] at h
    simp only [sigComps, List.cons_append, CompFns]
    exact ⟨compFn_sigComp hO hTW t h.1, compFns_sigComps hO hTW ps U h.2⟩
termination_by ps U => sizeOf ps + sizeOf U
/-- `compFn_sigComp` of the components of a tuple. -/
theorem compFns_sigCompAll {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) :
    ∀ (Ts : List Ty) {B : List Binding} {vs : List Value},
      List.Forall₂ (fun v t => O.has_type R.program (.Env [] B) v t = true) vs Ts →
      CompFns O R (sigCompAll Ts) vs
  | [], _, [], _ => by simp [sigCompAll, CompFns]
  | T :: Ts, _, v :: vs, .cons h hs =>
    ⟨compFn_sigComp hO hTW T h, compFns_sigCompAll hO hTW Ts hs⟩
termination_by Ts => sizeOf Ts
end

/-- The function values of the fields of the values of the variables of the input, typed as
`InputSolution` types them, are of the types that `FieldFns` gives them: the types of the values
other than function values mention no variable (`funTysOk`). -/
theorem fieldFns_vars {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hR : R.funTysOk = true) {B : List Binding} :
    ∀ (ps : List (Id × Ty)) (vs : List Value), (∀ p ∈ ps, p ∈ R.vars) →
    List.Forall₂ (fun v T => (OfTy R.ctors R.sorts (sigPlain T) v ∧
      O.has_type R.program (Env.Env [] B) v T = true ∧ isFnTy T = false) ∨
      (O.has_type R.program (Env.Env [] B) v T = true ∧ isFnTy T = true)) vs
      (ps.map fun p => R.tyOf p.1 p.2) →
    List.Forall₂ (fun v T => FieldFns O R T v) vs (ps.map Prod.snd)
  | [], _, _, h => by simpa using h
  | (x, T) :: ps, v :: vs, hm, .cons h hs => by
    refine .cons ?_ (fieldFns_vars hO hTW hR ps vs (fun p hp => hm p (by simp [hp])) hs)
    have hx := hm (x, T) (by simp)
    have hR' := hR
    unfold InputRead.funTysOk at hR'
    simp only [Bool.and_eq_true] at hR'
    have h1 := List.all_eq_true.mp hR'.1.1 (x, T) hx
    have h3 := List.all_eq_true.mp hR'.2 (x, T) hx
    have ht : O.has_type R.program (Env.Env [] B) v (R.tyOf x T) = true := by
      rcases h with ⟨-, ht, -⟩ | ⟨ht, -⟩ <;> exact ht
    cases T
    case ADTType s Us =>
      have hty : R.tyOf x (.ADTType s Us) = .ADTType s Us := by
        unfold InputRead.tyOf
        simp only at h1
        split at h1
        · next T' hl =>
          rw [hl]
          have he := Inox.Lowered.tyEq_eq 100 _ _ h1
          cases T' <;> simp [varTy, sigComp, plainTy] at he
          simp [he]
        · next hl => rw [hl]; rfl
      simp only [hty] at ht h3
      have hc : closedIn 100 [] (.ADTType s Us) = true := by simpa [isFnTy] using h3
      have hc : ∀ U ∈ Us, closedIn 99 [] U = true := List.all_eq_true.mp (by unfold closedIn at hc; exact hc)
      exact fieldFns_of_has_type hO hTW (fun U hU => pair_closed (hc U hU)) ht
    case TupleType Ts =>
      have hc : CompFn O R (.TupleType Ts) v := by
        unfold InputRead.tyOf at ht
        simp only at h1
        split at h1
        · next T' hl =>
          rw [hl, Option.getD_some] at ht
          have he := Inox.Lowered.tyEq_eq 100 _ _ h1
          by_cases hσ : ∃ qs W, T' = .SigmaType qs W
          · obtain ⟨qs, W, rfl⟩ := hσ
            rw [← he]
            exact compFn_sigComp hO hTW _ ht
          · rw [(varTy_of_not_sigma (fun qs W h => hσ ⟨qs, W, h⟩)).1] at he
            cases T' <;> simp [plainTy] at he
            subst he
            exact compFn_of_has_type hO hTW _ _ ht
        · next hl =>
          rw [hl, Option.getD_none] at ht
          exact compFn_of_has_type hO hTW _ _ ht
      cases v <;> simp only [FieldFns] <;> first | trivial | simpa only [CompFn] using hc
    all_goals (cases v <;> simp [FieldFns])

end Inox.Joined
