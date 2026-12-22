/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Applications
import Inox.Joined.ContractCheck

/-!
# The parameter types that the typing symbols of the arguments decide

The refinements of the result of an uninterpreted function hold where its arguments are of the
types of its parameters. The query guards them by the typing symbols of these types, at the
lowerings of the arguments. In the intended model such a symbol holds of a value where some value
of the same SMT value is the lowering of a value of the type (`typingGS`), which says that the
argument itself is of the type where its lowering determines its typing (`LowDecides`).

- `typingGS_iff`: the call of a typing symbol at the lowering of a value whose typing is so
  determined is the typing of that value.
- `lowDecides_unique`: the lowering determines the typing where it determines the value, and
  so it does at the kinds of primitive values with an encoding of their own
  (`lowDecides_encoded`).
- `has_type_of_csame`: values of one class at the erased type are of the same types with contracts
  at any depth (`CtOk`), so that the lowering determines the typing where it determines the class
  (`lowDecides_csame`).
- `lowDecides_fn`: with the codes of the link it does for function values, as codes and as the
  closures that apply them, and `typed_of_fn_symbol`: an argument that the typing symbol of a
  function type accepts is of that type, where a check accepts the type (`param_typed_fn`).
- `params_of_guards`: arguments that the typing symbols accept, each in the environment of those
  before it, are of the types of the parameters (`params_have_types`), the premise of
  `unint_typed_of_args`.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Inox.Simplified

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [FunTyping]
attribute [local instance] FunCodes.classes

/-- The lowering `v'` of `v` at the kind `k` determines that `v` is of the type `T` in `env`: where
a value of `T` has a lowering, at a kind like `k`, of the same SMT value, `v` is of `T`. -/
def LowDecides (D : List Data) (O : Oracle) (Ps : Program) (K : Id → Option Id) (C : Codes)
    (env : Env) (k : LK) (T : Ty) (v v' : Value) : Prop :=
  ∀ k' u u', k.like k' = true → LTyped O Ps K C env k' T u u' → trV D u' = trV D v' →
    O.has_type Ps env v T = true

/-- The lowering determines the typing of a value that it determines. -/
theorem lowDecides_unique {D : List Data} {O : Oracle} {Ps : Program} {K : Id → Option Id}
    {C : Codes} {env : Env} {k : LK} {T : Ty} {v v' : Value}
    (h : ∀ k' u u', k.like k' = true → LTyped O Ps K C env k' T u u' → trV D u' = trV D v' →
      u = v) :
    LowDecides D O Ps K C env k T v v' :=
  fun k' u u' hk hu he => h k' u u' hk hu he ▸ hu.1

/-- A typing symbol that is `true` at the lowering of a value whose typing it determines says that
the value is of the type. -/
theorem typed_of_typingGS {D : List Data} {O : Oracle} {Ps : Program} {K : Id → Option Id}
    {C : Codes} {env : Env} {k : LK} {T : Ty} {v v' : Value}
    (hd : LowDecides D O Ps K C env k T v v')
    (h : typingGS D O Ps K C env k T [v'] = .Ok (.BoolV true)) : O.has_type Ps env v T = true :=
  let ⟨u', he, k', hk, u, hu⟩ := typingGS_true h
  hd k' u u' hk hu he

/-- The call of a typing symbol at the lowering of a value whose typing it determines is `true`
exactly where the value is of the type. -/
theorem typingGS_iff {D : List Data} {O : Oracle} {Ps : Program} {K : Id → Option Id}
    {C : Codes} {env : Env} {k : LK} {T : Ty} {v v' : Value}
    (hd : LowDecides D O Ps K C env k T v v') (hv : VK K C k v v') :
    typingGS D O Ps K C env k T [v'] = .Ok (.BoolV true) ↔ O.has_type Ps env v T = true :=
  ⟨typed_of_typingGS hd, fun h => typingGS_of (typingAt_of ⟨_, h, hv⟩)⟩

/-- Values of one class at the erased type are of the same types with contracts at any depth, where
the program doesn't compare functions: `has_type_csame` for the classes of the codes, in one
environment. -/
theorem has_type_of_csame {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    (hX : ¬IsExt P) {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    {Γ : List (Id × Ty)} {vars : List Binding}
    (hE : ∀ x T a, ibVarTy Γ x = some T → lookup_var vars x = .Ok a → TCV O P (erase T) a) {T : Ty}
    (hT : CtOk P GT true true Γ T) {u v : Value} (h : CSame O P (erase T) u v)
    (hu : O.has_type P (.Env [] vars) u T = true)
    (hv : O.has_type P (.Env [] vars) v (erase T) = true) :
    O.has_type P (.Env [] vars) v T = true :=
  have env : ∀ O', CEnv O' P Γ vars vars := fun _ =>
    cenv_refl (tenv_of_tcv (O := O) hE)
  has_type_csame hO hTW hGT T hT (fun _ => rfl) (fun _ => rfl) (env _) (env _)
    (sameW_mono (fun _ hW => .inr ⟨hX, _, openAns_consistent hTW, hW⟩) h)
    (fun _ => sameW_mono (fun _ hW => .inl hW) h) hu hv

/-- The lowering of a value determines its typing at a type with contracts at any depth whose
predicates type check, where it determines the class of the value at the erased type. -/
theorem lowDecides_csame {D : List Data} {O : Oracle} (hO : O.Sound) {P : Program}
    (hTW : O.TypingWF P) (hX : ¬IsExt P) {K : Id → Option Id} {C : Codes}
    {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {Γ : List (Id × Ty)}
    {vars : List Binding}
    (hE : ∀ x T a, ibVarTy Γ x = some T → lookup_var vars x = .Ok a → TCV O P (erase T) a)
    {k : LK} {T : Ty} (hT : CtOk P GT true true Γ T) {v v' : Value}
    (hv : O.has_type P (.Env [] vars) v (erase T) = true)
    (h : ∀ k' u u', k.like k' = true → LTyped O P K C (.Env [] vars) k' T u u' →
      trV D u' = trV D v' → CSame O P (erase T) u v) :
    LowDecides D O P K C (.Env [] vars) k T v v' :=
  fun k' u u' hk hu he => has_type_of_csame hO hTW hX hGT hE hT (h k' u u' hk hu he) hu.1 hv

section Link
variable {O : Oracle} {cd : Ty → Value → Int} {R : InputRead} {L : Link}

/-- A code of the typing symbol of a type with a dispatcher stands for its function values. -/
theorem codeOf_fnCodes {K : Id → Option Id} {T : Ty} (hg : (fnTyGraph (L.cg R) T).isSome = true)
    {ps : List Param} {b : Expr} {e : Env} {j : Int}
    (h : VR K (L.fnCodes O cd R (codesT O R.program cd) T) (.ClosureV ps b e) (.IntV j)) :
    CodeOf O R.program cd T (.ClosureV ps b e) j := by
  unfold Link.fnCodes at h
  rw [ite_eq_left hg] at h
  cases h with
  | code hj hb => cases hj; exact hb.imp id And.right

/-- With the codes of the link, the lowering of a function value determines its typing at a
function type with contracts at any depth, as a code and as the closure that applies the code
through a dispatcher. -/
theorem lowDecides_fn {D : List Data} (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hX : ¬IsExt R.program) (hC : ClassCodes O R.program cd) {K : Id → Option Id}
    {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk R.program GT) {Γ : List (Id × Ty)}
    {vars : List Binding}
    (hE : ∀ x T a, ibVarTy Γ x = some T → lookup_var vars x = .Ok a →
      TCV O R.program (erase T) a) {k : LK} {T : Ty}
    (hT : CtOk R.program GT true true Γ T) (hg : (fnTyGraph (L.cg R) T).isSome = true)
    (hk : L.fnKindOk R T k = true) {v v' : Value}
    (hv : O.has_type R.program (.Env [] vars) v (erase T) = true)
    (hvk : VK K (codesT O R.program cd) k v v' (linkCT O cd R L)) :
    LowDecides D O R.program K (L.fnCodes O cd R (codesT O R.program cd) T) (.Env [] vars) k T
      v v' := by
  obtain ⟨g0, hg0⟩ := Option.isSome_iff_exists.mp hg
  have hfn := isFnTy_of_graph hg0
  have clo : ∀ {U : Ty} {w : Value}, isFnTy U = true → erase U = erase T →
      O.has_type R.program (.Env [] vars) w U = true →
      TCV O R.program (erase T) w ∧ ∃ ps b e, w = .ClosureV ps b e := fun {U w} hU he hw => by
    obtain ⟨h1, h2⟩ := has_type_fn_clo hO hTW hU hw
    have := h1.2
    rw [← erase_baseTy, he] at this
    exact ⟨this, h2⟩
  obtain ⟨tv, ps, b, e, rfl⟩ := clo (by
    obtain ⟨Ts, U, -, he, -⟩ := fnTyGraph_cg hg0
    rw [← he]; simp only [erase, isFnTy]) (erase_erase T) hv
  -- the dispatcher of the kind is one of the function values of `T`
  obtain ⟨g, hkg, hd⟩ : ∃ g, (k = .code g ∨ ∃ n, k = .fn g n) ∧ erase (L.dTy R g) = erase T := by
    simp only [Link.fnKindOk, hg0, Option.isNone_some, Bool.false_or] at hk
    split at hk
    case h_3 => cases hk
    all_goals
      rw [Option.any_eq_true] at hk
      obtain ⟨T', hT', he⟩ := hk
      refine ⟨_, by first | exact .inl rfl | exact .inr ⟨_, rfl⟩, ?_⟩
      rw [Link.dTy, hT', Option.getD_some]
      exact Inox.Lowered.tyEq_eq _ _ _ he
  obtain ⟨j, hj, hv'⟩ := vk_codeOf hkg hvk
  refine lowDecides_csame hO hTW hX hGT hE hT hv fun k' u u' hl hu he => ?_
  obtain ⟨tu, ps1, b1, e1, rfl⟩ := clo hfn rfl hu.1
  have hu := hu.2
  suffices h : VR K (L.fnCodes O cd R (codesT O R.program cd) T) (.ClosureV ps1 b1 e1) (.IntV j) from
    codeOf_csame hC (codeOf_fnCodes hg h) (codeOf_erase hd hj) tu tv
  rcases hkg with rfl | ⟨n, rfl⟩
  · obtain ⟨rfl, -⟩ | ⟨qs, rfl⟩ := hv'
    · obtain rfl := like_eq (k := .code g) rfl hl
      obtain ⟨j1, B, rfl, -, -⟩ := vk_code_clo hu
      simp only [trV, Smtm.SmtValue.Numeral.injEq] at he
      subst he
      exact vr_of_vk rfl hu
    · obtain ⟨j1, _, h1, -, -⟩ := vk_code_clo hvk
      cases h1
  · obtain ⟨-, h⟩ | ⟨qs, rfl⟩ := hv'
    · cases h
    cases k' <;> simp only [LK.like, LK.eqB, Bool.false_eq_true] at hl
    obtain ⟨j1, qs1, hr, rfl, -⟩ := hu
    have := Decidable.not_not.mp fun hne => trV_mkClo_ne (D := D) hne he
    obtain ⟨rfl, rfl⟩ := this
    rwa [codesAt_plain rfl] at hr

/-- **What a type check says of a function argument.** An argument of a function type with contracts
at any depth, at whose lowering the typing symbol of the type is `true`, is of the type. -/
theorem typed_of_fn_symbol {D : List Data} (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hX : ¬IsExt R.program) (hC : ClassCodes O R.program cd) {K : Id → Option Id}
    {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk R.program GT) {Γ : List (Id × Ty)}
    {vars : List Binding}
    (hE : ∀ x T a, ibVarTy Γ x = some T → lookup_var vars x = .Ok a →
      TCV O R.program (erase T) a) {k : LK} {T : Ty}
    (hT : CtOk R.program GT true true Γ T) (hg : (fnTyGraph (L.cg R) T).isSome = true)
    (hk : L.fnKindOk R T k = true) {v v' : Value}
    (hv : O.has_type R.program (.Env [] vars) v (erase T) = true)
    (hvk : VK K (codesT O R.program cd) k v v' (linkCT O cd R L))
    (h : typingGS D O R.program K (L.fnCodes O cd R (codesT O R.program cd) T) (.Env [] vars) k T
      [v'] = .Ok (.BoolV true)) : O.has_type R.program (.Env [] vars) v T = true :=
  typed_of_typingGS (lowDecides_fn hO hTW hX hC hGT hE hT hg hk hv hvk) h

/-- `typed_of_fn_symbol` for a type that mentions no variables, whose contracts a check accepts
(`ctOk`): the type of a parameter that the link guards with a typing symbol. -/
theorem param_typed_fn {D : List Data} (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hX : ¬IsExt R.program) (hC : ClassCodes O R.program cd) {K : Id → Option Id}
    {gt : List Instance} (hgt : instances_ok R.program gt gt = true) {vars : List Binding}
    {k : LK} {T : Ty} (hT : ctOk R.ctors R.sorts (instL gt) (totalFns R.program) T = true)
    (hg : (fnTyGraph (L.cg R) T).isSome = true) (hk : L.fnKindOk R T k = true) {v v' : Value}
    (hv : O.has_type R.program (.Env [] vars) v (erase T) = true)
    (hvk : VK K (codesT O R.program cd) k v v' (linkCT O cd R L))
    (h : typingGS D O R.program K (L.fnCodes O cd R (codesT O R.program cd) T) (.Env [] vars) k T
      [v'] = .Ok (.BoolV true)) : O.has_type R.program (.Env [] vars) v T = true :=
  typed_of_fn_symbol hO hTW hX hC (gtOk_of_instances_ok hgt) (Γ := [])
    (fun _ _ _ hx => by simp [ibVarTy] at hx) (ctOk_sound hT) hg hk hv hvk h

end Link

/-- The kinds of primitive values that are lowered to values of other types determine them: at
these kinds, the lowering determines the typing of every value, of any type. -/
theorem lowDecides_encoded {D : List Data} {O : Oracle} {Ps : Program} {K : Id → Option Id}
    {C : Codes} {env : Env} {k : LK} {T : Ty} {v v' : Value}
    (hk : k = .char ∨ k = .unit ∨ (∃ w, k = .sbv w) ∨ (∃ e s, k = .fp e s) ∨ k = .rm ∨
      ∃ c, k = .wrap c ∧ (findCtor D c.2).isSome = true)
    (hv : VK K C k v v') : LowDecides D O Ps K C env k T v v' := by
  refine lowDecides_unique fun k' u u' hl hu he => ?_
  obtain rfl := like_eq (by
    rcases hk with rfl | rfl | ⟨w, rfl⟩ | ⟨e, s, rfl⟩ | rfl | ⟨c, rfl, -⟩ <;> rfl) hl
  have hu := hu.2
  rcases hk with rfl | rfl | ⟨w, rfl⟩ | ⟨e, s, rfl⟩ | rfl | ⟨c, rfl, hc⟩ <;>
    simp only [VK] at hv hu
  · obtain ⟨a, rfl, rfl⟩ := hv; obtain ⟨b, rfl, rfl⟩ := hu; simp_all [trV]
  · rw [hv.1, hu.1]
  · obtain ⟨a, rfl, rfl⟩ := hv; obtain ⟨b, rfl, rfl⟩ := hu; simp_all [trV]
  · obtain ⟨a, rfl, rfl⟩ := hv; obtain ⟨b, rfl, rfl⟩ := hu; simp_all [trV]
  · obtain ⟨a, rfl, rfl⟩ := hv; obtain ⟨b, rfl, rfl⟩ := hu
    cases a <;> cases b <;> simp_all [trV, rmCode]
  · obtain ⟨a, tps, rfl, rfl⟩ := hv; obtain ⟨b, tps', rfl, rfl⟩ := hu
    obtain ⟨⟨d, i, fs⟩, hf⟩ := Option.isSome_iff_exists.mp hc
    simp only [trV, hf, trVs] at he
    cases he; rfl

/-- The arguments `vs`, of the lowerings `vs'` at the kinds `ks`, are accepted for the parameters
`ps`, each in `env` with the arguments before it bound: an argument is of the type of its
parameter, as where the type has no refinement, or its typing symbol is `true` at its lowering,
which determines its typing. -/
def ParamGuards (D : List Data) (O : Oracle) (Ps : Program) (K : Id → Option Id) (C : Codes) :
    Env → List LK → List Param → List Value → List Value → Prop
  | _, [], [], [], [] => True
  | env, k :: ks, .Param x T :: ps, v :: vs, v' :: vs' =>
    (O.has_type Ps env v T = true ∨ (LowDecides D O Ps K C env k T v v' ∧
      typingGS D O Ps K C env k T [v'] = .Ok (.BoolV true))) ∧
      ParamGuards D O Ps K C (env_bind env x v) ks ps vs vs'
  | _, _, _, _, _ => False

theorem paramsTyped_of_guards {D : List Data} {O : Oracle} {Ps : Program} {K : Id → Option Id}
    {C : Codes} : ∀ {env : Env} {ks : List LK} {ps : List Param} {vs vs' : List Value},
      ParamGuards D O Ps K C env ks ps vs vs' → ParamsTyped O Ps env vs ps
  | env, ks, ps, vs, vs', h => by
    fun_cases ParamGuards D O Ps K C env ks ps vs vs' with
    | case1 => trivial
    | case2 =>
      exact ⟨h.1.elim id fun ⟨hd, ht⟩ => typed_of_typingGS hd ht, paramsTyped_of_guards h.2⟩
    | case3 => simp only [ParamGuards] at h

/-- Arguments that the typing symbols of the parameters accept are of the types of the
parameters. -/
theorem params_of_guards {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    {D : List Data} {Ps : Program} {K : Id → Option Id} {C : Codes} {env : Env} {ks : List LK}
    {ps : List Param} {vs vs' : List Value} (h : ParamGuards D O Ps K C env ks ps vs vs') :
    O.params_have_types Ps env vs ps = true :=
  (params_have_types_iff hO hTW).mpr (paramsTyped_of_guards h)

end Inox.Joined
