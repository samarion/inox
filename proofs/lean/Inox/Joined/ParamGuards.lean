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
- `lowDecides_fo`: it does for the values of types that are first-order when erased, such as tuples
  with contracts in their components.
- `lowDecides_fn`: with the codes of the link it does for function values, as codes and as the
  closures that apply them, and `typed_of_fn_symbol`: an argument that the typing symbol of a
  function type accepts is of that type, where a check accepts the type (`param_typed_fn`) and no
  typing at it is undetermined (`NoOpenFn`).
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

/-- No typing of a function value at the type `T` is undetermined: the typing symbol of `T` is `true`
at the function values of `OpenFn` too. -/
def NoOpenFn (O : Oracle) (Ps : Program) (env : Env) (T : Ty) : Prop := ∀ u, ¬OpenFn O Ps env T u

theorem noOpenFn_of {O : Oracle} {Ps : Program} {env : Env} {T : Ty} (h : isFnTy T = false) :
    NoOpenFn O Ps env T := fun _ hu => by rw [hu.1] at h; cases h

/-- A typing symbol that is `true` at the lowering of a value whose typing it determines says that
the value is of the type. -/
theorem typed_of_typingGS {D : List Data} {O : Oracle} {Ps : Program} {K : Id → Option Id}
    {C : Codes} {env : Env} {k : LK} {T : Ty} {v v' : Value}
    (hd : LowDecides D O Ps K C env k T v v') (hop : NoOpenFn O Ps env T)
    (h : typingGS D O Ps K C env k T [v'] = .Ok (.BoolV true)) : O.has_type Ps env v T = true :=
  let ⟨u', he, k', hk, u, hu, hvk⟩ := typingGS_true_or h
  hd k' u u' hk ⟨hu.resolve_right (hop u), hvk⟩ he

/-- The call of a typing symbol at the lowering of a value whose typing it determines is `true`
exactly where the value is of the type. -/
theorem typingGS_iff {D : List Data} {O : Oracle} {Ps : Program} {K : Id → Option Id}
    {C : Codes} {env : Env} {k : LK} {T : Ty} {v v' : Value}
    (hd : LowDecides D O Ps K C env k T v v') (hop : NoOpenFn O Ps env T) (hv : VK K C k v v') :
    typingGS D O Ps K C env k T [v'] = .Ok (.BoolV true) ↔ O.has_type Ps env v T = true :=
  ⟨typed_of_typingGS hd hop, fun h => typingGS_of (typingAt_of ⟨_, h, hv⟩)⟩

/-- Values of one class at the erased type are of the same types with contracts at any depth, where
the program doesn't compare functions: `has_type_csame` for the classes of the codes, in one
environment. -/
theorem has_type_of_csame {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    (hX : ¬IsExt P) {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    {Γ : List (Id × Ty)} {vars : List Binding}
    (hE : ∀ x T a, ibVarTy Γ x = some T → lookup_var vars x = .Ok a → TCV O P (erase T) a)
    {T : Ty}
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
  obtain ⟨g, hkg, hd⟩ : ∃ g, (k = .code g ∨ ∃ n, k = .fn g n) ∧
      erase (L.dTy R g) = erase T := by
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
    (hop : NoOpenFn O R.program (.Env [] vars) T)
    (h : typingGS D O R.program K (L.fnCodes O cd R (codesT O R.program cd) T) (.Env [] vars) k T
      [v'] = .Ok (.BoolV true)) : O.has_type R.program (.Env [] vars) v T = true :=
  typed_of_typingGS (lowDecides_fn hO hTW hX hC hGT hE hT hg hk hv hvk) hop h

/-- `typed_of_fn_symbol` for a type that mentions no variables, whose contracts a check accepts
(`ctOk`): the type of a parameter that the link guards with a typing symbol. -/
theorem param_typed_fn {D : List Data} (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hX : ¬IsExt R.program) (hC : ClassCodes O R.program cd) {K : Id → Option Id}
    {gt : List Instance} (hgt : instances_ok R.program gt gt = true) {vars : List Binding}
    {k : LK} {T : Ty} (hT : ctOk R.ctors R.sorts (instL gt) (totalFns R.program) T = true)
    (hg : (fnTyGraph (L.cg R) T).isSome = true) (hk : L.fnKindOk R T k = true) {v v' : Value}
    (hv : O.has_type R.program (.Env [] vars) v (erase T) = true)
    (hvk : VK K (codesT O R.program cd) k v v' (linkCT O cd R L))
    (hop : NoOpenFn O R.program (.Env [] vars) T)
    (h : typingGS D O R.program K (L.fnCodes O cd R (codesT O R.program cd) T) (.Env [] vars) k T
      [v'] = .Ok (.BoolV true)) : O.has_type R.program (.Env [] vars) v T = true :=
  typed_of_fn_symbol hO hTW hX hC (gtOk_of_instances_ok hgt) (Γ := [])
    (fun _ _ _ hx => by simp [ibVarTy] at hx) (ctOk_sound hT) hg hk hv hvk hop h

end Link

/-! ## First-order values -/

theorem foTy_noFn {ss : List ADTSort} {E : List Id} : ∀ {T : Ty}, foTy ss E T = true →
    isFnTy T ≠ true
  | .RefinementType _ B _, h => by
    simp only [foTy] at h; simp only [isFnTy]; exact foTy_noFn h
  | .FunctionType _ _, h | .PiType _ _, h => by simp [foTy] at h
  | .IntegerType, _ | .BooleanType, _ | .RealType, _ | .StringType, _ | .CharType, _ | .UnitType, _
  | .RoundingModeType, _ | .FPType _ _, _ | .BVType _ _, _ | .TypeParameter _, _ | .ADTType _ _, _
  | .TupleType _, _ | .SigmaType _ _, _ | .SetType _, _ | .MapType _ _, _ | .BagType _, _
  | .PropType, _ => by simp [isFnTy]

theorem foV_vals {cs : List Constructor} {ss : List ADTSort} {s : Nat}
    (IH : ∀ T v, sizeOf v < s → foTy ss (foSorts cs ss) T = true → valTy cs ss T v = true →
      FoV v) :
    ∀ {Ts : List Ty} {xs : List Value}, (∀ x ∈ xs, sizeOf x < s) →
      foTys ss (foSorts cs ss) Ts = true → valTys cs ss Ts xs = true → ∀ x ∈ xs, FoV x
  | [], [], _, _, _ => by simp
  | U :: Us, x :: xs, hsz, hT, hv => by
    simp only [foTys, valTys, Bool.and_eq_true] at hT hv
    exact List.forall_mem_cons.mpr ⟨IH U x (hsz x List.mem_cons_self) hT.1 hv.1,
      foV_vals IH (fun z hz => hsz z (List.mem_cons_of_mem _ hz)) hT.2 hv.2⟩
  | [], _ :: _, _, _, hv | _ :: _, [], _, _, hv => by simp [valTys] at hv

theorem foV_step {cs : List Constructor} {ss : List ADTSort} {s : Nat}
    (IH : ∀ T v, sizeOf v < s → foTy ss (foSorts cs ss) T = true → valTy cs ss T v = true →
      FoV v) :
    ∀ T v, sizeOf v < s + 1 → foTy ss (foSorts cs ss) T = true → valTy cs ss T v = true → FoV v
  | .RefinementType _ U _, v, hs, hT, hv => by
    simp only [foTy] at hT; rw [valTy_refine] at hv
    exact foV_step IH U v hs hT hv
  | .TupleType Ts, v, hs, hT, hv => by
    cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at hv
    simp only [foTy] at hT
    simp only [Value.TupleV.sizeOf_spec] at hs
    exact .tuple (foV_vals IH (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hT hv)
  | .ADTType sn tps, v, hs, hT, hv => by
    cases v <;> simp only [valTy, baseV, Bool.false_eq_true] at hv
    split at hv
    · rename_i Fs hF
      simp only [Value.ADTV.sizeOf_spec] at hs
      simp only [Bool.and_eq_true] at hv
      exact .adt (foV_vals IH (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
        (ctorTys_foTys hF hT) hv.2)
    · simp at hv
  | .SetType U, v, hs, hT, hv => by
    cases v <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at hv
    simp only [foTy] at hT
    simp only [Value.SetV.sizeOf_spec] at hs
    exact .set fun x hx => IH U x (by have := List.sizeOf_lt_of_mem hx; omega) hT
      (valAll_iff.mp hv.1 x hx)
  | .MapType A B, v, hs, hT, hv => by
    cases v <;> simp only [valTy, baseV, Bool.false_eq_true, Bool.and_eq_true] at hv
    simp only [foTy, Bool.and_eq_true] at hT
    simp only [Value.MapV.sizeOf_spec] at hs
    have hm := valMap_iff.mp hv.1.1.1
    refine .map (IH B _ (by omega) hT.2 hv.1.1.2)
      (fun a b hx => IH A a ?_ hT.1 (hm _ hx).1) fun a b hx => IH B b ?_ hT.2 (hm _ hx).2
    all_goals
      have := List.sizeOf_lt_of_mem hx
      simp only [MapEntry.MapEntry.sizeOf_spec] at this
      omega
  | .IntegerType, v, _, _, hv | .BooleanType, v, _, _, hv | .UnitType, v, _, _, hv
  | .CharType, v, _, _, hv | .RealType, v, _, _, hv | .StringType, v, _, _, hv
  | .BVType _ _, v, _, _, hv | .FPType _ _, v, _, _, hv | .RoundingModeType, v, _, _, hv
  | .TypeParameter _, v, _, _, hv => .prim (by
    cases v <;> simp_all [valTy, baseV, Inox.Encoded.IsPrim])
  | .BagType _, _, _, hT, _ | .FunctionType _ _, _, _, hT, _ | .PropType, _, _, hT, _
  | .PiType _ _, _, _, hT, _ | .SigmaType _ _, _, _, hT, _ => by simp [foTy] at hT

/-- Values of first-order types are first-order values. -/
theorem foV_of_val {cs : List Constructor} {ss : List ADTSort} {T : Ty} {v : Value}
    (hT : foTy ss (foSorts cs ss) T = true) (hv : valTy cs ss T v = true) : FoV v := by
  suffices h : ∀ s T v, sizeOf v < s → foTy ss (foSorts cs ss) T = true →
      valTy cs ss T v = true → FoV v from h _ T v (Nat.lt_succ_self _) hT hv
  intro s
  induction s with
  | zero => intro T v h; omega
  | succ s ih => exact foV_step ih

/-- A value of a type is of type-checked closures at the erased type. -/
theorem tcv_of_type {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {T : Ty}
    {vars : List Binding} {v : Value}
    (hT : tcvTy (pSs P) (tcvSorts (pCs P) (pSs P)) (erase T) = true)
    (h : O.has_type P (.Env [] vars) v T = true) : TCV O P (erase T) v :=
  tcv_of_open hO hTW hT (openAns_of hTW.consistentC h)

/-- **What a type check says of a first-order argument.** The lowering of a value determines its
typing at a type with contracts at any depth, in the components of tuples and of dependent tuples,
that is first-order when erased. The lowerings of the values of the type are of a type `A` of the
query without function values. -/
theorem lowDecides_fo {D : List Data} (hD : DataOk D) {S : List Id}
    (hS : S.all (plainData D S) = true) {O : Oracle} (hO : O.Sound) {P : Program}
    (hTW : O.TypingWF P) {K : Id → Option Id}
    (hK : ∀ c d c', K c = some c' → K d = some c' → c = d) {C : Codes}
    {CT : DCodes} {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {Γ : List (Id × Ty)}
    {vars : List Binding}
    (hE : ∀ x T a, ibVarTy Γ x = some T → lookup_var vars x = .Ok a → TCV O P (erase T) a)
    {k : LK} (hk : k.noFn = true) {T A : Ty} (hT : CtOk P GT true true Γ T)
    (hfo : foTy (pSs P) (foSorts (pCs P) (pSs P)) (erase T) = true)
    (htc : tcvTy (pSs P) (tcvSorts (pCs P) (pSs P)) (erase T) = true)
    (hA : qArg S A = true)
    (hlow : ∀ u u', O.has_type P (.Env [] vars) u T = true → VK K C k u u' → HasV D u' A)
    {v v' : Value} (hv : O.has_type P (.Env [] vars) v (erase T) = true) (hv' : HasV D v' A)
    (hvk : VK K C k v v' CT) : LowDecides D O P K C (.Env [] vars) k T v v' := by
  intro k' u u' hl hu he
  obtain rfl := like_eq hk hl
  have wu := tr_valTy (tcv_tr (tcv_of_type hO hTW htc hu.1))
  have wv := tr_valTy (tcv_tr (tcv_of_type hO hTW (T := erase T) (by rwa [erase_erase]) hv))
  rw [erase_erase] at wv
  have hu' := hlow u u' hu.1 hu.2
  have hc : canonD u = canonD v := (vk_canonD hK hk hu.2 hvk (foV_of_val hfo wu)
    (foV_of_val hfo wv)).mpr ((trV_canonD hD hu' hv' (foV_qArg hD hS _ _ hA hu')
      (foV_qArg hD hS _ _ hA hv')).mp he)
  have same : ∀ W, SameO W P (erase T) u v := fun _ =>
    sameO_tr (.perm hfo wu wv hc) (.perm hfo wv wu hc.symm) (.perm hfo wu wu rfl)
      (.perm hfo wv wv rfl)
  have env : ∀ W, CEnv W P Γ vars vars := fun _ => cenv_refl (tenv_of_tcv (O := O) hE)
  exact has_type_csame hO hTW hGT T hT (fun _ => rfl) (fun _ => rfl) (env _) (env _)
    (same _) (fun _ => same _) hu.1 hv

/-- `param_typed_fn` for a type without function values in it, such as a type of tuples with
contracts in their components. The typing symbol of such a type reads all the codes of the link
(`fnCodes_none`). -/
theorem param_typed_fo {D : List Data} (hD : DataOk D) {S : List Id}
    (hS : S.all (plainData D S) = true) {O : Oracle} (hO : O.Sound) {P : Program}
    (hTW : O.TypingWF P) {K : Id → Option Id}
    (hK : ∀ c d c', K c = some c' → K d = some c' → c = d) {C : Codes}
    {CT : DCodes} {gt : List Instance} (hgt : instances_ok P gt gt = true) {vars : List Binding}
    {k : LK} (hk : k.noFn = true) {T A : Ty}
    (hT : ctOk (pCs P) (pSs P) (instL gt) (totalFns P) T = true)
    (hfo : foTy (pSs P) (foSorts (pCs P) (pSs P)) (erase T) = true)
    (htc : tcvTy (pSs P) (tcvSorts (pCs P) (pSs P)) (erase T) = true) (hA : qArg S A = true)
    (hlow : ∀ u u', O.has_type P (.Env [] vars) u T = true → VK K C k u u' → HasV D u' A)
    {v v' : Value} (hv : O.has_type P (.Env [] vars) v (erase T) = true) (hv' : HasV D v' A)
    (hvk : VK K C k v v' CT)
    (h : typingGS D O P K C (.Env [] vars) k T [v'] = .Ok (.BoolV true)) :
    O.has_type P (.Env [] vars) v T = true :=
  typed_of_typingGS (lowDecides_fo hD hS hO hTW hK (gtOk_of_instances_ok hgt) (Γ := [])
    (fun _ _ _ hx => by simp [ibVarTy] at hx) hk (ctOk_sound hT) hfo htc hA hlow hv hv' hvk)
    (noOpenFn_of (Bool.eq_false_iff.mpr fun hf => foTy_noFn hfo (isFnTy_erase hf))) h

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
    (O.has_type Ps env v T = true ∨ (LowDecides D O Ps K C env k T v v' ∧ NoOpenFn O Ps env T ∧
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
      exact ⟨h.1.elim id fun ⟨hd, hop, ht⟩ => typed_of_typingGS hd hop ht, paramsTyped_of_guards h.2⟩
    | case3 => simp only [ParamGuards] at h

/-- Arguments that the typing symbols of the parameters accept are of the types of the
parameters. -/
theorem params_of_guards {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    {D : List Data} {Ps : Program} {K : Id → Option Id} {C : Codes} {env : Env} {ks : List LK}
    {ps : List Param} {vs vs' : List Value} (h : ParamGuards D O Ps K C env ks ps vs vs') :
    O.params_have_types Ps env vs ps = true :=
  (params_have_types_iff hO hTW).mpr (paramsTyped_of_guards h)

end Inox.Joined
