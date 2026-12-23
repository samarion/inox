/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LinkCodes
public import Inox.Joined.CodedLow
public import Inox.Joined.TypingGraphTy
public import Inox.Joined.SameTrV
public import Inox.Joined.ArgLow
public import Inox.Joined.PropCodes
public import Inox.Joined.ContractCheck
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# The parameter types that the typing symbols of the arguments decide

The refinements of the result of an uninterpreted function hold where its arguments are of the
types of its parameters. The query guards them by the typing symbols of these types, at the
lowerings of the arguments. In the intended model such a symbol holds of a value where some value
of the same SMT value is the lowering of a value of the type (`typingGB`), which says that the
argument itself is of the type where its lowering determines its typing (`LowDecides`).

- `typingGB_iff`: the call of a typing symbol at the lowering of a value whose typing is so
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
variable [FunTyping] {br : ByResults} [NotByResults]
attribute [local instance] FunCodes.classes

/-- The lowering `v'` of `v` at the kind `k` determines that `v` is of the type `T` in `env`: where
a value of `T` has a lowering, at a kind like `k`, of the same SMT value, `v` is of `T`. -/
def LowDecides (D : List Data) (O : Oracle) (Ps : Program) (K : CMap) (C : Codes)
    (env : Env) (k : LK) (T : Ty) (v v' : Value) : Prop :=
  ∀ k' u u', k.like k' = true → LTyped O Ps K C env k' T u u' → trV D u' = trV D v' →
    O.has_type Ps env v T = true

/-- The lowering determines the typing of a value that it determines. -/
theorem lowDecides_unique {D : List Data} {O : Oracle} {Ps : Program} {K : CMap}
    {C : Codes} {env : Env} {k : LK} {T : Ty} {v v' : Value}
    (h : ∀ k' u u', k.like k' = true → LTyped O Ps K C env k' T u u' → trV D u' = trV D v' →
      u = v) :
    LowDecides D O Ps K C env k T v v' :=
  fun k' u u' hk hu he => h k' u u' hk hu he ▸ hu.1

/-- The SMT value of `v'` is that of the lowering of a function value of the erasure of the type `T`
of function values whose typing at `T` is neither determined to hold nor to fail (`OpenAt`). With
`opn`, the typing symbol of `T` is `true` at `v'` then too (`typingGB`), which says nothing of `T`. -/
def OpenNear (D : List Data) (O : Oracle) (Ps : Program) (K : CMap) (C : Codes)
    (env : Env) (k : LK) (T : Ty) (v' : Value) : Prop :=
  ∃ u', trV D u' = trV D v' ∧ OpenAt O Ps K C env k T u'

/-- Only types of function values have values of undetermined typings where their typing symbols are
`true`. -/
theorem not_openNear {D : List Data} {O : Oracle} {Ps : Program} {K : CMap} {C : Codes} {env : Env}
    {k : LK} {T : Ty} (hT : isFnTy T = false) (v' : Value) : ¬ OpenNear D O Ps K C env k T v' :=
  fun ⟨_, _, _, _, _, h, _⟩ => by rw [h.1] at hT; cases hT

/-- A typing symbol that is `true` at the lowering of a value whose typing it determines says that
the value is of the type: always with the strict meaning of the symbol, and, with the other one,
where no function value of undetermined typing has this lowering. -/
theorem typed_of_typingGB {s : Mng} {D : List Data} {O : Oracle} {Ps : Program} {K : CMap}
    {C : Codes} {env : Env} {k : LK} {T : Ty} {v v' : Value}
    (hd : LowDecides D O Ps K C env k T v v') (ho : s.opn = true → ¬ OpenNear D O Ps K C env k T v')
    (h : typingGB s D O Ps K C env k T [v'] = .Ok (.BoolV true)) : O.has_type Ps env v T = true :=
  match typingGB_true h with
  | ⟨u', he, .inl ⟨k', hk, u, hu⟩, _⟩ => hd k' u u' hk hu he
  | ⟨u', he, .inr ⟨hs, hu⟩, _⟩ => (ho hs ⟨u', he, hu⟩).elim

/-- The call of a typing symbol at the lowering of a value whose typing it determines is `true`
exactly where the value is of the type. -/
theorem typingGB_iff {s : Mng} {D : List Data} {O : Oracle} {Ps : Program} {K : CMap}
    {C : Codes} {env : Env} {k : LK} {T : Ty} {v v' : Value}
    (hd : LowDecides D O Ps K C env k T v v') (ho : s.opn = true → ¬ OpenNear D O Ps K C env k T v')
    (hv : VK K C k v v' s.ct) :
    typingGB s D O Ps K C env k T [v'] = .Ok (.BoolV true) ↔ O.has_type Ps env v T = true :=
  ⟨typed_of_typingGB hd ho, fun h => typingGB_of ⟨k, like_refl k, v, h, hv⟩⟩

/-- Values of one class at the erased type are of the same types with contracts at any depth:
`has_type_csame` for the classes of the codes, in one environment. In a program that compares
functions, the classes are those of the oracle's answers only, and `opn` is `false`: the contracts
of the results of its functions are then those of total functions. -/
theorem has_type_of_csame {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    {opn : Bool} (hX : opn = true → ¬IsExt P) {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    {Γ : List (Id × Ty)} {vars : List Binding}
    (hE : ∀ W, EnvV W P Γ vars)
    {T : Ty}
    (hT : CtOk P GT true opn true true Γ T) {u v : Value} (h : CSame O P (erase T) u v)
    (htv : TCV O P (erase T) v)
    (hu : O.has_type P (.Env [] vars) u T = true)
    (hv : O.has_type P (.Env [] vars) v (erase T) = true) :
    O.has_type P (.Env [] vars) v T = true :=
  have env : ∀ O', CEnv O' P Γ vars vars := fun _ =>
    cenv_refl (hE _)
  has_type_csame hO hTW hGT T hT (fun _ => rfl) (.inl rfl) (fun h => by cases h) (fun _ => rfl)
    (env _) (fun _ => env _)
    (fun ho => sameW_mono (fun _ hW => .inr ⟨⟨hX ho, NotByResults.off⟩, _, openAns_consistent hTW, hW⟩) h)
    (fun _ => sameW_mono (fun _ hW => .inl hW) h) htv hu (fun _ => hv) fun h => by cases h

/-- The lowering of a value determines its typing at a type with contracts at any depth whose
predicates type check, where it determines the class of the value at the erased type. -/
theorem lowDecides_csame {D : List Data} {O : Oracle} (hO : O.Sound) {P : Program}
    (hTW : O.TypingWF P) {opn : Bool} (hX : opn = true → ¬IsExt P) {K : CMap} {C : Codes}
    {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {Γ : List (Id × Ty)}
    {vars : List Binding}
    (hE : ∀ W, EnvV W P Γ vars)
    {k : LK} {T : Ty} (hT : CtOk P GT true opn true true Γ T) {v v' : Value}
    (hv : O.has_type P (.Env [] vars) v (erase T) = true) (htv : TCV O P (erase T) v)
    (h : ∀ k' u u', k.like k' = true → LTyped O P K C (.Env [] vars) k' T u u' →
      trV D u' = trV D v' → CSame O P (erase T) u v) :
    LowDecides D O P K C (.Env [] vars) k T v v' :=
  fun k' u u' hk hu he => has_type_of_csame hO hTW hX hGT hE hT (h k' u u' hk hu he) htv hu.1 hv

section Link
variable {O : Oracle} {cd : Ty → Value → Int} {R : InputRead} {L : Link}

/-- A code of the typing symbol of a type with a dispatcher stands for its function values. -/
theorem codeOf_fnCodes {T : Ty} (hg : (fnTyGraph (L.cg R) T).isSome = true)
    {ps : List Param} {b : Expr} {e : Env} {j : Int}
    (h : Own.CodeR (L.fnCodes O cd R (codesT O R.program cd) T) (.ClosureV ps b e) (.IntV j)) :
    CodeOf O R.program cd T (.ClosureV ps b e) j := by
  unfold Link.fnCodes at h
  rw [ite_eq_left hg] at h
  cases h with
  | mk hj hb => cases hj; exact hb.imp id And.right

/-- With the codes of the link, the lowering of a function value determines its typing at a
function type with contracts at any depth, as a code and as the closure that applies the code
through a dispatcher, for a typing symbol at a kind `k0` that relates the values that the kind of
the function value does (`symKind`). -/
theorem lowDecides_fn {D : List Data} (hO : O.Sound) (hTW : O.TypingWF R.program)
    {opn : Bool} (hX : opn = true → ¬IsExt R.program) (hC : ClassCodes O R.program cd) {K : CMap}
    {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk R.program GT) {Γ : List (Id × Ty)}
    {vars : List Binding}
    (hE : ∀ W, EnvV W R.program Γ vars) {k0 k : LK} (hk0 : symKind k0 k = true) {T : Ty}
    (hT : CtOk R.program GT true opn true true Γ T) (hg : (fnTyGraph (L.cg R) T).isSome = true)
    (hk : L.fnKindOk R T k = true) {v v' : Value}
    (hv : O.has_type R.program (.Env [] vars) v (erase T) = true)
    (hvk : VK K (codesT O R.program cd) k v v' (linkCT O cd R L)) :
    LowDecides D O R.program K (L.fnCodes O cd R (codesT O R.program cd) T) (.Env [] vars) k0 T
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
  refine lowDecides_csame hO hTW hX hGT hE hT hv tv fun k' u u' hl hu he => ?_
  obtain ⟨tu, ps1, b1, e1, rfl⟩ := clo hfn rfl hu.1
  have hu := hu.2
  suffices h : Own.CodeR (L.fnCodes O cd R (codesT O R.program cd) T) (.ClosureV ps1 b1 e1) (.IntV j) from
    codeOf_csame hC (codeOf_fnCodes hg h) (codeOf_erase hd hj) (.off tu) (.off tv)
  rcases hkg with rfl | ⟨n, rfl⟩
  · obtain ⟨rfl, -⟩ | ⟨qs, rfl⟩ := hv'
    · have hk1 : k0 = .code g ∨ k0 = .any := by
        cases k0 <;> simp_all [symKind, Inox.Lowered.Sub, LK.like, LK.eqB]
        exact hk0.elim Eq.symm id
      rcases hk1 with rfl | rfl
      · obtain rfl := like_eq (k := .code g) rfl hl
        obtain ⟨_, _, _, j1, B, -, rfl, -, -⟩ := vk_code_clo hu
        simp only [trV, Smtm.SmtValue.Numeral.injEq] at he
        subst he
        replace hu : Own.CodeR (codesAt .all g _) _ _ := hu
        rwa [codesAt_all] at hu
      · obtain rfl := like_eq (k := .any) rfl hl
        cases vk_any.mp hu with
        | prim h => simp [Inox.Encoded.IsPrim] at h
        | code hj1 hb1 =>
          simp only [trV, Smtm.SmtValue.Numeral.injEq] at he
          subst he
          exact .mk hj1 hb1
        | kind hk h => rename_i k; cases k <;> simp [LK.coll] at hk <;>
            first | cases vk_data.mp h | simp [VK] at h
    · obtain ⟨_, _, _, j1, _, -, h1, -, -⟩ := vk_code_clo hvk
      cases h1
  · obtain ⟨-, h⟩ | ⟨qs, rfl⟩ := hv'
    · cases h
    obtain ⟨g1, rfl⟩ : ∃ g1, k0 = .fn g1 n := by
      cases k0 <;> simp_all [symKind, Inox.Lowered.Sub, LK.like, LK.eqB]
      exact hk0.elim (fun h => h.2.symm) id
    cases k' <;> simp only [LK.like, LK.eqB, Bool.false_eq_true] at hl
    obtain ⟨j1, qs1, hr, rfl, -⟩ := hu
    have := Decidable.not_not.mp fun hne => trV_mkClo_ne (D := D) hne he
    obtain ⟨rfl, rfl⟩ := this
    rwa [codesAt_all] at hr

/-- **What a type check says of a function argument.** An argument of a function type with contracts
at any depth, at whose lowering the typing symbol of the type is `true`, is of the type: always with
the strict meaning of the symbol, and, with the other one, unless a function value of undetermined
typing has the same lowering (`OpenNear`). -/
theorem typed_of_fn_symbol {s : Mng} {D : List Data} (hO : O.Sound) (hTW : O.TypingWF R.program)
    {opn : Bool} (hX : opn = true → ¬IsExt R.program) (hC : ClassCodes O R.program cd) {K : CMap}
    {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk R.program GT) {Γ : List (Id × Ty)}
    {vars : List Binding}
    (hE : ∀ W, EnvV W R.program Γ vars) {k0 k : LK} (hk0 : symKind k0 k = true) {T : Ty}
    (hT : CtOk R.program GT true opn true true Γ T) (hg : (fnTyGraph (L.cg R) T).isSome = true)
    (hk : L.fnKindOk R T k = true) {v v' : Value}
    (hv : O.has_type R.program (.Env [] vars) v (erase T) = true)
    (hvk : VK K (codesT O R.program cd) k v v' (linkCT O cd R L))
    (ho : s.opn = true → ¬ OpenNear D O R.program K (L.fnCodes O cd R (codesT O R.program cd) T) (.Env [] vars) k0 T v')
    (h : typingGB s D O R.program K (L.fnCodes O cd R (codesT O R.program cd) T) (.Env [] vars) k0 T
      [v'] = .Ok (.BoolV true)) : O.has_type R.program (.Env [] vars) v T = true :=
  typed_of_typingGB (lowDecides_fn hO hTW hX hC hGT hE hk0 hT hg hk hv hvk) ho h

/-- `typed_of_fn_symbol` for a type that mentions no variables, whose contracts a check accepts
(`ctOk`): the type of a parameter that the link guards with a typing symbol. -/
theorem param_typed_fn {s : Mng} {D : List Data} (hO : O.Sound) (hTW : O.TypingWF R.program)
    {opn : Bool} (hX : opn = true → ¬IsExt R.program) (hC : ClassCodes O R.program cd) {K : CMap}
    {gt : List Instance} (hgt : instances_ok R.program gt gt = true) {vars : List Binding}
    {k0 k : LK} (hk0 : symKind k0 k = true) {T : Ty} (hT : ctOk R.ctors R.sorts (instL gt) (totalFns R.program) opn T = true)
    (hg : (fnTyGraph (L.cg R) T).isSome = true) (hk : L.fnKindOk R T k = true) {v v' : Value}
    (hv : O.has_type R.program (.Env [] vars) v (erase T) = true)
    (hvk : VK K (codesT O R.program cd) k v v' (linkCT O cd R L))
    (ho : s.opn = true → ¬ OpenNear D O R.program K (L.fnCodes O cd R (codesT O R.program cd) T) (.Env [] vars) k0 T v')
    (h : typingGB s D O R.program K (L.fnCodes O cd R (codesT O R.program cd) T) (.Env [] vars) k0 T
      [v'] = .Ok (.BoolV true)) : O.has_type R.program (.Env [] vars) v T = true :=
  typed_of_fn_symbol hO hTW hX hC (gtOk_of_instances_ok hgt) (Γ := [])
    (fun _ => envV_nil _) hk0 (ctOk_sound hT) hg hk hv hvk ho h

end Link

/-! ## First-order values -/

/-- A value of a type is of type-checked closures at the erased type. -/
theorem tcv_of_type {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {T : Ty}
    {vars : List Binding} {v : Value}
    (hT : tcvTy (pSs P) (tcvSorts (pCs P) (pSs P)) (erase T) = true)
    (h : O.has_type P (.Env [] vars) v T = true) : TCV O P (erase T) v :=
  tcv_of_open hO hTW hT (openAns_of hTW.consistentC h)

/-- A type that is first-order when erased is none of function values. -/
theorem isFnTy_of_fo {ss : List ADTSort} {S : List Id} {T : Ty}
    (h : foTy ss S (erase T) = true) : isFnTy T = false :=
  Bool.eq_false_iff.mpr fun hT => by
    have := isFnTy_erase hT
    generalize he : erase T = U at h this
    cases U <;> simp only [foTy, isFnTy, Bool.false_eq_true] at h this
    exact erase_ne_refine _ _ _ _ he

/-- **What a type check says of a first-order argument.** The lowering of a value determines its
typing at a type with contracts at any depth, in the components of tuples and of dependent tuples,
that is first-order when erased. The lowerings of the values of the type are of a type `A` of the
query without function values. -/
theorem lowDecides_fo {D : List Data} (hD : DataOk D) {S : List Id}
    (hS : S.all (foData D S) = true) {O : Oracle} (hO : O.Sound) {P : Program}
    (hTW : O.TypingWF P) {K : CMap}
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) {C : Codes}
    (hr : C.Plain) {CT : DCodes} {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {Γ : List (Id × Ty)}
    {vars : List Binding}
    (hE : ∀ W, EnvV W P Γ vars)
    {k : LK} {T A : Ty} (hT : CtOk P GT true true true true Γ T)
    (hfo : foTy (pSs P) (foSorts (pCs P) (pSs P)) (erase T) = true)
    (htc : tcvTy (pSs P) (tcvSorts (pCs P) (pSs P)) (erase T) = true)
    (hA : qArg S A = true)
    (hlow : ∀ k' u u', k.like k' = true → O.has_type P (.Env [] vars) u T = true →
      VK K C k' u u' → HasV D u' A)
    {v v' : Value} (hv : O.has_type P (.Env [] vars) v (erase T) = true) (hv' : HasV D v' A)
    (hvk : VK K C k v v' CT) : LowDecides D O P K C (.Env [] vars) k T v v' := by
  intro k' u u' hl hu he
  have tu := tcv_of_type hO hTW htc hu.1
  have wu := tcv_valTy tu
  have tv := tcv_of_type hO hTW (T := erase T) (by rwa [erase_erase]) hv
  rw [erase_erase] at tv
  have wv := tcv_valTy tv
  have hu' := hlow k' u u' hl hu.1 hu.2
  have hc : canonD u = canonD v := low_canonD hK hfo (erase_erase T) tu tv
    ((vk_own hr).mp hu.2) ((vk_own hr).mp hvk)
    ((trV_canonD hD hu' hv' (foV_qArg hD hS _ _ hA hu') (foV_qArg hD hS _ _ hA hv')).mp he)
  have same : ∀ W, SameO W P (erase T) u v := fun _ =>
    sameO_tr (.perm hfo wu wv hc) (.perm hfo wv wu hc.symm) (.off (tcv_oracle tu)) (.off (tcv_oracle tv))
  have env : ∀ W, CEnv W P Γ vars vars := fun _ => cenv_refl (hE _)
  exact has_type_csame hO hTW hGT T hT (fun _ => rfl) (.inl rfl) (fun h => by cases h)
    (fun _ => rfl) (env _) (fun _ => env _) (fun _ => same _) (fun _ => same _) tv hu.1
      (fun _ => hv) fun h => by cases h

/-- `param_typed_fn` for a type without function values in it, such as a type of tuples with
contracts in their components. The typing symbol of such a type reads all the codes of the link
(`fnCodes_none`). -/
theorem param_typed_fo {s : Mng} {D : List Data} (hD : DataOk D) {S : List Id}
    (hS : S.all (foData D S) = true) {O : Oracle} (hO : O.Sound) {P : Program}
    (hTW : O.TypingWF P) {K : CMap}
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) {C : Codes}
    (hr : C.Plain) {CT : DCodes} {gt : List Instance} (hgt : instances_ok P gt gt = true) {vars : List Binding}
    {k : LK} {T A : Ty}
    (hT : ctOk (pCs P) (pSs P) (instL gt) (totalFns P) true T = true)
    (hfo : foTy (pSs P) (foSorts (pCs P) (pSs P)) (erase T) = true)
    (htc : tcvTy (pSs P) (tcvSorts (pCs P) (pSs P)) (erase T) = true) (hA : qArg S A = true)
    (hlow : ∀ k' u u', k.like k' = true → O.has_type P (.Env [] vars) u T = true →
      VK K C k' u u' → HasV D u' A)
    {v v' : Value} (hv : O.has_type P (.Env [] vars) v (erase T) = true) (hv' : HasV D v' A)
    (hvk : VK K C k v v' CT)
    (h : typingGB s D O P K C (.Env [] vars) k T [v'] = .Ok (.BoolV true)) :
    O.has_type P (.Env [] vars) v T = true :=
  letI : ByResults := ⟨false, []⟩
  haveI : NotByResults := ⟨nofun⟩
  typed_of_typingGB (lowDecides_fo hD hS hO hTW hK hr (gtOk_of_instances_ok hgt) (Γ := [])
    (fun _ => envV_nil _) (ctOk_sound hT) hfo htc hA hlow hv hv' hvk)
    (fun _ => not_openNear (isFnTy_of_fo hfo) v') h

/-- The kinds of primitive values that are lowered to values of other types determine them: at
these kinds, the lowering determines the typing of every value, of any type. -/
theorem lowDecides_encoded {D : List Data} {O : Oracle} {Ps : Program} {K : CMap}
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
  · obtain ⟨a, rfl, rfl, -⟩ := hv; obtain ⟨b, rfl, rfl, -⟩ := hu; simp_all [trV]
  · rw [hv.1, hu.1]
  · obtain ⟨a, rfl, rfl, -⟩ := hv; obtain ⟨b, rfl, rfl, -⟩ := hu; simp_all [trV]
  · obtain ⟨a, rfl, rfl, -⟩ := hv; obtain ⟨b, rfl, rfl, -⟩ := hu; simp_all [trV]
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
def ParamGuards (s : Mng) (D : List Data) (O : Oracle) (Ps : Program) (K : CMap) (C : Codes) :
    Env → List LK → List Param → List Value → List Value → Prop
  | _, [], [], [], [] => True
  | env, k :: ks, .Param x T :: ps, v :: vs, v' :: vs' =>
    (O.has_type Ps env v T = true ∨ (LowDecides D O Ps K C env k T v v' ∧
      (s.opn = true → ¬ OpenNear D O Ps K C env k T v') ∧ typingGB s D O Ps K C env k T [v'] = .Ok (.BoolV true))) ∧
      ParamGuards s D O Ps K C (env_bind env x v) ks ps vs vs'
  | _, _, _, _, _ => False

theorem paramsTyped_of_guards {s : Mng} {D : List Data} {O : Oracle} {Ps : Program} {K : CMap}
    {C : Codes} : ∀ {env : Env} {ks : List LK} {ps : List Param} {vs vs' : List Value},
      ParamGuards s D O Ps K C env ks ps vs vs' → ParamsTyped O Ps env vs ps
  | env, ks, ps, vs, vs', h => by
    fun_cases ParamGuards s D O Ps K C env ks ps vs vs' with
    | case1 => trivial
    | case2 =>
      exact ⟨h.1.elim id fun ⟨hd, ho, ht⟩ => typed_of_typingGB hd ho ht, paramsTyped_of_guards h.2⟩
    | case3 => simp only [ParamGuards] at h

/-- Arguments that the typing symbols of the parameters accept are of the types of the
parameters. -/
theorem params_of_guards {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    {D : List Data} {Ps : Program} {K : CMap} {C : Codes} {env : Env} {ks : List LK}
    {ps : List Param} {vs vs' : List Value} (h : ParamGuards s D O Ps K C env ks ps vs vs') :
    O.params_have_types Ps env vs ps = true :=
  (params_have_types_iff hO hTW).mpr (paramsTyped_of_guards h)

end Inox.Joined
