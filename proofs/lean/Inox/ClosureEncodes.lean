/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.TypedEncodes

/-!
# The closures of the input relate to closures of the encoded program

`closure_rel`: a closure of the input, of a function `.Lambda ps b` that type checks in a context
`ctx`, relates by `Rel`, at the kind of its type, to the closure of the encoded program with the
encoded parameters, what `enc` makes of the body, and environments whose type bindings relate by
`TysAt` and whose values of the variables of the context that the function captures relate at the
kinds of their types.
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags

/-- Values of the captured variables `Γ0` in two environments, related at their kinds, give the
tuples that `Rel.closure` asks for. -/
theorem caps_tuple {O : Oracle} {P : Program} {N : Names} {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {Ko : Value → Prop} {S : Sig}
    {vars vars' : List Binding} : ∀ (Γ0 : List (Id × Kind)),
    (∀ p ∈ Γ0, ∃ v v', lookup_var vars p.1 = .Ok v ∧ lookup_var vars' p.1 = .Ok v' ∧
      Rel O P N R E T0 Ko S p.2 v v') →
    ∃ vs vs', Rel O P N R E T0 Ko S (.tuple (Γ0.map Prod.snd)) (.TupleV vs) (.TupleV vs') ∧
      (Γ0.map Prod.fst).map (lookup_var vars) = vs.map Result.Ok ∧
      (Γ0.map Prod.fst).map (lookup_var vars') = vs'.map Result.Ok
  | [], _ => ⟨[], [], .tupleNil, rfl, rfl⟩
  | p :: Γ0, h => by
    obtain ⟨v, v', hv, hv', hr⟩ := h p (List.mem_cons_self ..)
    obtain ⟨vs, vs', hrs, hvs, hvs'⟩ := caps_tuple Γ0 fun q hq => h q (List.mem_cons_of_mem _ hq)
    exact ⟨v :: vs, v' :: vs', .tupleCons hr hrs, by simp [hv, hvs], by simp [hv', hvs']⟩

/-- A closure of a lambda that encodes to `.Lambda ps' body'` (an `Encodes` derivation at any `Te`,
`Γ`, `cl` and `u`) relates to the closure of the encoding, given related type bindings, the typing
of the arguments that `Rel.closure` asks, and values of the captured variables that relate at the
kinds that `Γ` gives them. -/
theorem lambda_closure_rel {O : Oracle} {P : Program} {N : Names} {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {Ko : Value → Prop} {S : Sig}
    {Te : Nat → Ty → Prop} {cl u : Bool} {Γ : Id → Option Kind} {ps ps' : List Param}
    {body body' : Expr} {ks : List Kind} {k : Kind}
    (he : Encodes N S Te cl Γ (.Lambda ps body) (.Lambda ps' body') (.fn ks k) u)
    {tys tys' : List TypeBinding} {vars vars' : List Binding} (hTy : TysAt O N Te T0 tys tys')
    (hArg : S.cmpArgs ks = true →
      ArgTy S N (fun i T => T = T0 i) (erase (O.resolve tys (.TupleType (param_types ps)))) (.tuple ks))
    (hcap : ∀ x kx, Γ x = some kx → occurs_free x (.Lambda ps body) = true →
      ∃ v v', lookup_var vars x = .Ok v ∧ lookup_var vars' x = .Ok v' ∧
        Rel O P N R E T0 Ko S kx v v') :
    Rel O P N R E T0 Ko S (.fn ks k) (.ClosureV ps body (.Env tys vars))
      (.ClosureV ps' body' (.Env tys' vars')) := by
  cases he with
  | primOp hp => cases hp
  | lambda hub hcb Γ0 hΓ hfree _ hp hbody hps hnb _ =>
    obtain ⟨vs, vs', hr, hv, hv'⟩ := caps_tuple (vars := vars) (vars' := vars') Γ0 fun p hp' =>
      hcap p.1 p.2 (hΓ p hp') (hfree p hp')
    exact .closure (fun h => hub (.inl h)) (fun h => hcb (.inl h)) Γ0 hp hTy hbody hr hv hv'
      hps hnb hArg

section Main
variable {N : Names} {S : Sig} {Te : Nat → Ty → Prop} {K : EncCfg} {fs : List FunDef}
  {cs : List Constructor} {ss : List ADTSort} {is' : List Interpretation} {eqv : FunctionEquality}
  {ft : FunctionTypes} {gt : List Instance} {sub : List Param}

/-- The context of the body of `.Lambda ps b` in the context `ctx`, as `type_of` and `enc` make
it. -/
abbrev bodyCtx (sub : List Param) (ctx ps : List Param) : List Param :=
  append_params (zip_params (param_ids ps) (erase_all (subst_types sub (param_types ps)))) ctx

/-- A closure of the input relates to the closure of the encoded program with what the encoder
makes of its function, given related type bindings and related values of the variables that the
function captures. -/
theorem closure_rel {O : Oracle} {P : Program} {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {Ko : Value → Prop}
    (hF : Fit N S Te K cs ss gt sub) {ctx ps : List Param} {b : Expr}
    {T : Ty} (hT : type_of (.Program fs cs ss is' eqv ft) gt sub ctx (.Lambda ps b) = some T)
    (hg : gapFree N K (.Lambda ps b) = true)
    (hbo : bagsOk K (.Program fs cs ss is' eqv ft) gt sub ctx (.Lambda ps b) = true)
    {tys tys' : List TypeBinding}
    {vars vars' : List Binding} (hTy : TysAt O N Te T0 tys tys')
    (hArg : S.cmpArgs (kindsOf K (erase_all (subst_types sub (param_types ps)))) = true →
      ArgTy S N (fun i T => T = T0 i) (erase (O.resolve tys (.TupleType (param_types ps))))
        (.tuple (kindsOf K (erase_all (subst_types sub (param_types ps))))))
    (hcap : ∀ x t, occurs_free x (.Lambda ps b) = true → ctx_type ctx x = some t →
      ∃ v v', lookup_var vars x = .Ok v ∧ lookup_var vars' x = .Ok v' ∧
        Rel O P N R E T0 Ko S (kindOf K t) v v') :
    Rel O P N R E T0 Ko S (kindOf K T) (.ClosureV ps b (.Env tys vars))
      (.ClosureV (encParams N ps)
        (enc N K (.Program fs cs ss is' eqv ft) gt sub (bodyCtx sub ctx ps) b)
        (.Env tys' vars')) := by
  have he := enc_encodes_ctx hF hT hg hbo
  have hlam : enc N K (.Program fs cs ss is' eqv ft) gt sub ctx (.Lambda ps b) = .Lambda (encParams N ps)
      (enc N K (.Program fs cs ss is' eqv ft) gt sub (bodyCtx sub ctx ps) b) := by simp only [enc]
  rw [hlam] at he
  simp only [type_of] at hT
  cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub (bodyCtx sub ctx ps) b with
  | none => simp [hb] at hT
  | some u =>
    simp only [hb, Option.some.injEq] at hT; subst hT
    simp only [kindOf] at he ⊢
    cases he with
    | primOp hp => cases hp
    | lambda hub hcb Γ0 hΓ hfree _ hp hbody hps hnb _ =>
      obtain ⟨vs, vs', hr, hv, hv'⟩ := caps_tuple (vars := vars) (vars' := vars') Γ0 fun p hp' => by
        have h1 := hΓ p hp'
        simp only [ctxKinds, Option.map_eq_some_iff] at h1
        obtain ⟨t, ht, hk⟩ := h1
        rw [← hk]; exact hcap _ t (hfree p hp') ht
      exact .closure (fun h => hub (.inl h)) (fun h => hcb (.inl h)) Γ0 hp hTy hbody hr hv hv'
        hps hnb hArg

/-- The values of a list of bindings, as `f` makes them. -/
def encVars (f : Value → Value) : List Binding → List Binding
  | [] => []
  | .Binding x v :: rest => .Binding x (f v) :: encVars f rest

theorem lookup_encVars (f : Value → Value) {x : Id} {v : Value} :
    ∀ {vars : List Binding}, lookup_var vars x = .Ok v → lookup_var (encVars f vars) x = .Ok (f v)
  | [], h => by simp [lookup_var] at h
  | .Binding y w :: rest, h => by
    simp only [lookup_var, encVars] at h ⊢
    by_cases hxy : x = y
    · simp only [hxy, ↓reduceDIte, Result.Ok.injEq] at h ⊢; rw [h]
    · simp only [hxy, ↓reduceDIte] at h ⊢; exact lookup_encVars f h

/-- The context of the variables that a value captures has the types of their values. -/
theorem captured_ctx_type {O : Oracle} {P : Program} {gt : List Instance} {e : Expr} :
    ∀ {seen : List Id} {bs : List Binding} {ctx : List Param},
    captured_ctx O P gt e seen bs = some ctx → ∀ x t, ctx_type ctx x = some t →
      mem_id x seen = false ∧ occurs_free x e = true ∧
      ∃ v, lookup_var bs x = .Ok v ∧ value_type O P gt v = some t
  | seen, [], ctx, h, x, t, ht => by
    simp only [captured_ctx, Option.some.injEq] at h; subst h; simp [ctx_type] at ht
  | seen, .Binding y w :: rest, ctx, h, x, t, ht => by
    simp only [captured_ctx] at h
    split at h
    · rename_i hc
      cases hw : value_type O P gt w with
      | none => simp [hw] at h
      | some u =>
        cases hr : captured_ctx O P gt e (y :: seen) rest with
        | none => simp [hw, hr] at h
        | some ctx' =>
          simp only [hw, hr, Option.some.injEq] at h; subst h
          simp only [ctx_type] at ht
          by_cases hxy : x = y
          · subst hxy
            simp only [↓reduceDIte, Option.some.injEq] at ht; subst ht
            refine ⟨Bool.eq_false_iff.2 hc.2, hc.1, w, by simp [lookup_var], hw⟩
          · simp only [hxy, ↓reduceDIte] at ht
            obtain ⟨hs, ho, v, hv, hvt⟩ := captured_ctx_type hr x t ht
            simp only [mem_id, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hs
            exact ⟨hs.2, ho, v, by simp [lookup_var, hxy, hv], hvt⟩
    · obtain ⟨hs, ho, v, hv, hvt⟩ := captured_ctx_type h x t ht
      simp only [mem_id, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hs
      exact ⟨hs.2, ho, v, by simp [lookup_var, hs.1, hv], hvt⟩

/-- A closure of the input that has a type relates, at the kind of the type, to the closure of
the encoded program with what the encoder makes of its function, in the context of the types of
the values that it captures, given related type bindings and values `f v` of the captured
variables that relate to `v` at the kinds of their types. -/
theorem closure_value_rel {O : Oracle} {P : Program} {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {Ko : Value → Prop}
    {ps : List Param} {b : Expr} {tys tys' : List TypeBinding} {vars : List Binding}
    (hF : Fit N S Te K cs ss gt (env_subst O tys)) {ctx : List Param}
    {T : Ty} (hc : captured_ctx O (.Program fs cs ss is' eqv ft) gt (.Lambda ps b) [] vars = some ctx)
    (hv : value_type O (.Program fs cs ss is' eqv ft) gt (.ClosureV ps b (.Env tys vars)) = some T)
    (hg : gapFree N K (.Lambda ps b) = true)
    (hbo : bagsOk K (.Program fs cs ss is' eqv ft) gt (env_subst O tys) ctx (.Lambda ps b) = true)
    (hTy : TysAt O N Te T0 tys tys')
    (hArg : S.cmpArgs (kindsOf K (erase_all (subst_types (env_subst O tys) (param_types ps)))) = true →
      ArgTy S N (fun i T => T = T0 i) (erase (O.resolve tys (.TupleType (param_types ps))))
        (.tuple (kindsOf K (erase_all (subst_types (env_subst O tys) (param_types ps)))))) (f : Value → Value)
    (hf : ∀ x v t, occurs_free x (.Lambda ps b) = true → lookup_var vars x = .Ok v →
      value_type O (.Program fs cs ss is' eqv ft) gt v = some t →
      Rel O P N R E T0 Ko S (kindOf K t) v (f v)) :
    Rel O P N R E T0 Ko S (kindOf K T) (.ClosureV ps b (.Env tys vars))
      (.ClosureV (encParams N ps)
        (enc N K (.Program fs cs ss is' eqv ft) gt (env_subst O tys) (bodyCtx (env_subst O tys) ctx ps) b)
        (.Env tys' (encVars f vars))) := by
  have hT : type_of (.Program fs cs ss is' eqv ft) gt (env_subst O tys) ctx (.Lambda ps b) = some T := by
    simp only [value_type, hc] at hv
    simpa only [type_of] using hv
  refine closure_rel hF hT hg hbo hTy hArg fun x t hx ht => ?_
  obtain ⟨-, -, v, hl, hvt⟩ := captured_ctx_type hc x t ht
  exact ⟨v, f v, hl, lookup_encVars f hl, hf x v t hx hl hvt⟩

end Main

end Inox.Encoded
