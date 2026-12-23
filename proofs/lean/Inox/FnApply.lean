/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.PairTyping
import Inox.Compare
import Inox.ClosedTyping

/-!
# The functions of a type of the input and of its encoding

The functions of a type of the input and those of the type that the encoder makes of it correspond
(`fnTy_alike`), where the functions that relate have values that relate (`apply_alike`), the encoded
program admits those that encode a function of the input (`Admits`), and its evaluation keeps type
checks (`Keeps`).
-/

namespace Inox.Encoded
open Inox.Semantics Inox.SetOps Inox.Bags Inox.Typing

section
variable {O : Oracle} {Ps P : Program} {N : Names}
  {R : Nat → Value → Value → Prop} {E : Nat → Value → Value → Bool} {T0 : Nat → Ty}
  {Ko : Value → Prop} {S : Sig} {inv bi eq b1 b2 : Id}

/-- Functions that relate have values that relate, for the answers of the typing of functions,
where the bodies of functions have no assumptions of propositions. -/
theorem apply_alike (hB : Base O Ps P N R E T0 Ko S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (ht : S.totalFns = true) (hs : S.asms = false) {ks : List Kind}
    {k : Kind} {f f' : Value} (hf : Rel O P N R E T0 Ko S (.fn ks k) f f') :
    FnTyping.ApplyAlike O Ps P
      (fun vs vs' => Rel O P N R E T0 Ko S (.tuple ks) (.TupleV vs) (.TupleV vs'))
      (Rel O P N R E T0 Ko S k) f f' := by
  refine ⟨fun vs vs' hR n r e qa _ => ?_, fun vs vs' hR qa _ n r' e => ?_⟩
  · obtain ⟨r', m, hr, e'⟩ := apply_fwd hB hSo hF ⟨ht, hs⟩ hf hR _ qa e
    exact ⟨m, r', e' m (Int.le_refl _), hr⟩
  · obtain ⟨r, e1⟩ := apply_back hB hSo hF ⟨ht, hs⟩ hf hR O.hopeful qa e
    obtain ⟨r2, m, hr, e2⟩ := apply_fwd hB hSo hF ⟨ht, hs⟩ hf hR O.hopeful qa e1
    obtain rfl := Inox.BridgeWith.apply_ok_unique hB.sound (e2 m (Int.le_refl _)) e
    exact ⟨n, r, e1, hr⟩

/-- The value `v` relates to one that is equivalent to `v'`: the names of the variables of functions
don't matter. -/
def RelE (O : Oracle) (P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (Ko : Value → Prop) (S : Sig) (k : Kind)
    (v v' : Value) : Prop := ∃ w', Rel O P N R E T0 Ko S k v w' ∧ equiv_value w' v' = true

theorem Rel.toE {k : Kind} {v v' : Value} (h : Rel O P N R E T0 Ko S k v v') :
    RelE O P N R E T0 Ko S k v v' := ⟨v', h, Inox.Equivalent.eqv_refl _⟩

/-- Tuples that relate up to equivalence have components that do. -/
theorem relE_tuple {ks : List Kind} {vs vs' : List Value}
    (h : RelE O P N R E T0 Ko S (.tuple ks) (.TupleV vs) (.TupleV vs')) :
    ∃ ws', Rel O P N R E T0 Ko S (.tuple ks) (.TupleV vs) (.TupleV ws') ∧
      equiv_values ws' vs' = true := by
  obtain ⟨w', hr, he⟩ := h
  obtain ⟨_, ws', _, rfl⟩ := rel_tuple_inv hr rfl
  obtain ⟨_, e, h⟩ := (Inox.Equivalent.eqv_iff _ _).1 he
  cases e
  exact ⟨ws', hr, h⟩

/-- What the correspondence takes of the type checks of values (`admissible`) in a program: the values
of the types of `plain` type check, and so do the values of functions that type check at arguments
that do. -/
structure Keeps (O : Oracle) (P : Program) (plain : Ty → Prop) : Prop where
  typed : ∀ t, erase t = t → plain t → ∀ vars v, O.has_type P (.Env [] vars) v t = true →
    admissible O P (O.lambdas P) t v = true
  apply : ∀ ts u f vs, admissible O P (O.lambdas P) (.FunctionType ts u) f = true →
    admissible O P (O.lambdas P) (.TupleType ts) (.TupleV vs) = true → ∀ qa n r,
      apply_with O qa P true n f vs = .Ok r → admissible O P (O.lambdas P) u r = true

/-- `RelE`, where the value of the encoded program type checks at what the encoder makes of the
type `t`. -/
def RelA (O : Oracle) (P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (Ko : Value → Prop) (S : Sig) (t : Ty) (k : Kind)
    (v v' : Value) : Prop := RelE O P N R E T0 Ko S k v v' ∧ admissible O P (O.lambdas P) (encTy N t) v' = true

/-- `apply_alike` for functions and arguments that relate up to equivalence. -/
theorem apply_alike_ev (hR : O.Respects)
    (ha : ∀ ks k f f', Rel O P N R E T0 Ko S (.fn ks k) f f' →
      FnTyping.ApplyAlike O Ps P
        (fun vs vs' => Rel O P N R E T0 Ko S (.tuple ks) (.TupleV vs) (.TupleV vs'))
        (Rel O P N R E T0 Ko S k) f f') {ks : List Kind} {k : Kind} {f f' : Value}
    (hf : RelE O P N R E T0 Ko S (.fn ks k) f f') :
    FnTyping.ApplyAlike O Ps P
      (fun vs vs' => RelE O P N R E T0 Ko S (.tuple ks) (.TupleV vs) (.TupleV vs'))
      (RelE O P N R E T0 Ko S k) f f' := by
  obtain ⟨g', hg, hE⟩ := hf
  have h := ha _ _ _ _ hg
  refine ⟨fun vs vs' hv n r e qa hqa => ?_, fun vs vs' hv qa hqa n r' e => ?_⟩
  · obtain ⟨ws', hv, hE'⟩ := relE_tuple hv
    obtain ⟨m, r', e1, hr⟩ := h.fwd _ _ hv n r e qa hqa
    obtain ⟨r2, e2, hr2⟩ := (Inox.QEquiv.apply_rr' hR hqa.1 (P := P) (gd := true) hE hE' m).ok e1
    exact ⟨m, r2, e2, r', hr, hr2⟩
  · obtain ⟨ws', hv, hE'⟩ := relE_tuple hv
    obtain ⟨r2, e2, hr2⟩ := (Inox.QEquiv.apply_rr' hR hqa.1 (P := P) (gd := true)
      (Inox.Equivalent.eqv_symm hE) (Inox.Equivalent.values_symm' hE') n).ok e
    obtain ⟨m, r, e1, hr⟩ := h.back _ _ hv qa hqa n r2 e2
    exact ⟨m, r, e1, r2, hr, Inox.Equivalent.eqv_symm hr2⟩

/-- `apply_alike_ev` for functions and arguments that type check. -/
theorem apply_alike_ad {plain : Ty → Prop} (hR : O.Respects) (hK : Keeps O P plain)
    (ha : ∀ ks k f f', Rel O P N R E T0 Ko S (.fn ks k) f f' →
      FnTyping.ApplyAlike O Ps P
        (fun vs vs' => Rel O P N R E T0 Ko S (.tuple ks) (.TupleV vs) (.TupleV vs'))
        (Rel O P N R E T0 Ko S k) f f') {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind}
    {f f' : Value} (hf : RelA O P N R E T0 Ko S (.FunctionType ts u) (.fn ks k) f f') :
    FnTyping.ApplyAlike O Ps P
      (fun vs vs' => RelA O P N R E T0 Ko S (.TupleType ts) (.tuple ks) (.TupleV vs) (.TupleV vs'))
      (RelA O P N R E T0 Ko S u k) f f' := by
  have h := apply_alike_ev hR ha hf.1
  have hc := hf.2
  rw [encTy] at hc
  refine ⟨fun vs vs' hv n r e qa hqa => ?_, fun vs vs' hv qa hqa n r' e => ?_⟩
  · obtain ⟨m, r', e1, hr⟩ := h.fwd _ _ hv.1 n r e qa hqa
    exact ⟨m, r', e1, hr, hK.apply _ _ _ _ hc (by have := hv.2; rwa [encTy] at this) _ _ _ e1⟩
  · obtain ⟨m, r, e1, hr⟩ := h.back _ _ hv.1 qa hqa n r' e
    exact ⟨m, r, e1, hr, hK.apply _ _ _ _ hc (by have := hv.2; rwa [encTy] at this) _ _ _ e⟩

/-- Equivalent values have the same types. -/
theorem sq_ev {v w : Value} (h : equiv_value v w = true) (Q : Program) (env : Env) (t : Ty) :
    QEquiv.SQ (.has_type Q env v t) (.has_type Q env w t) := by
  obtain ⟨tys, vars⟩ := env
  obtain ⟨ps, hps, hd⟩ := Inox.Equivalent.refl_type (Inox.Equivalent.TEq.self tys)
    Inox.Equivalent.Diag.nil t
  exact .inr (.step (.has_type h ⟨tys, tys, vars, vars, [], rfl, rfl, ps, hps,
    Inox.Equivalent.Rel.same hd fun x =>
      Inox.Equivalent.lookup_refl vars x fun v _ => Inox.Equivalent.eqv_refl v⟩))

theorem has_type_ev (hT : O.Answered) {v w : Value} (h : equiv_value v w = true) (Q : Program)
    (env : Env) (t : Ty) : O.has_type Q env v t = O.has_type Q env w t :=
  hT.respecting _ _ (sq_ev h Q env t)

/-- The type `t` of a parameter of a quantifier that may range over functions, and the kind of its
values: a type of `ArgTy`, functions of such types and with such results, which may take and give
functions themselves, or tuples of these. The types of functions in it are of `G`. -/
inductive FnsTy (S : Sig) (N : Names) (Te : Nat → Ty → Prop) (ok : Ty → Prop) (G : Ty → Kind → Prop) :
    Ty → Kind → Prop where
  | base {t : Ty} {k : Kind} (h : ArgTy S N Te t k) (ho : BagsOf ok t) : FnsTy S N Te ok G t k
  | fn {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind} (hg : G (.FunctionType ts u) (.fn ks k))
      (hc : S.cmpArgs ks = true → ArgTy S N Te (.TupleType ts) (.tuple ks))
      (hts : FnsTy S N Te ok G (.TupleType ts) (.tuple ks)) (hu : FnsTy S N Te ok G u k) :
      FnsTy S N Te ok G (.FunctionType ts u) (.fn ks k)
  | tupleCons {t : Ty} {ts : List Ty} {k : Kind} {ks : List Kind} (hk : FnsTy S N Te ok G t k)
      (hr : FnsTy S N Te ok G (.TupleType ts) (.tuple ks)) :
      FnsTy S N Te ok G (.TupleType (t :: ts)) (.tuple (k :: ks))

/-- The values of the type `t` without refinements and those of what the encoder makes of it
correspond, in any environments without type bindings, up to equivalence, where those of the encoded
program type check. -/
def EncAlike (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (Ko : Value → Prop) (S : Sig) (t : Ty)
    (k : Kind) : Prop :=
  ∀ vars vars', FnTyping.Alike O Ps P (RelA O P N R E T0 Ko S t k) (.Env [] vars) (.Env [] vars') t
    (encTy N t)

/-- What the correspondence takes of a type of functions of the input: of the functions that type
check, the encoded program admits those that relate to one of the type, up to equivalence, and no
others, and each function of the type has one that it relates to. -/
structure Admits (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (Ko : Value → Prop) (S : Sig) (t : Ty)
    (k : Kind) : Prop where
  iff : ∀ f', admissible O P (O.lambdas P) (encTy N t) f' = true → (admitted O P (encTy N t) f' = true ↔
    ∃ f, O.has_type Ps (.Env [] []) f t = true ∧ RelE O P N R E T0 Ko S k f f')
  fwd : ∀ f, O.has_type Ps (.Env [] []) f t = true → ∃ w f', equiv_value f w = true ∧
    Rel O P N R E T0 Ko S k w f' ∧ admissible O P (O.lambdas P) (encTy N t) f' = true

/-- The encodings of the functions of the type `t` of the input have equal results at equal arguments. -/
def CongrFwd (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (Ko : Value → Prop) (S : Sig) (t : Ty)
    (k : Kind) : Prop :=
  ∀ f f', RelA O P N R E T0 Ko S t k f f' → O.has_type Ps (.Env [] []) f t = true →
    O.DetC QEquiv.SQ (.congruent P f') true

/-- Typing at a type without refinements doesn't depend on the variables. -/
theorem has_type_vars (hO : O.Sound) (hT : O.Answered) {t : Ty} (he : erase t = t) (Q : Program)
    (vars vars' : List Binding) (v : Value) :
    O.has_type Q (.Env [] vars) v t = O.has_type Q (.Env [] vars') v t := by
  have h := hT.has_type_resolved hO (tenv := []) (t := t)
    (by rw [Inox.Bridge.resolve_empty hO, he]) Q vars vars' v
  rwa [Inox.Bridge.resolve_empty hO] at h

theorem wfc_vars (hO : O.Sound) (hT : O.Answered) {t : Ty} (he : erase t = t) (Q : Program)
    (vars vars' : List Binding) (v : Value) (h : O.WFC (.has_type Q (.Env [] vars) v t)) :
    O.WFC (.has_type Q (.Env [] vars') v t) := by
  have := wfc_sq hT (sq_resolved hO (tenv := []) (t := t)
    (by rw [Inox.Bridge.resolve_empty hO, he]) Q vars vars' v) h
  rwa [Inox.Bridge.resolve_empty hO] at this

/-- Equivalent closures have parameters of the same types. -/
theorem paramsAre_ev (hO : O.Sound) {f g : Value} (h : equiv_value f g = true) {env : Env}
    {ts : List Ty} (hp : FnTyping.ParamsAre O env ts f) : FnTyping.ParamsAre O env ts g := by
  cases f with
  | ClosureV ps b e =>
    obtain ⟨tys, vars⟩ := e
    obtain ⟨qs, c, tys2, vars2, pairs, rfl, hm, hc⟩ := (Inox.Equivalent.eqv_iff _ _).1 h
    simp only [FnTyping.ParamsAre, env_types] at hp ⊢
    rw [← hp, Inox.QEquiv.closure_params hO.toSoundRest hm]
  | _ => exact hp.elim

/-- The functions of a type of the input and those of the type that the encoder makes of it
correspond, where their arguments and results do. -/
theorem fn_enc_alike (hB : BaseCore O Ps P N R E T0 Ko S inv bi eq b1 b2) (hR : O.Respects)
    {plain : Ty → Prop} (hK : Keeps O P plain)
    (hs : FnTyping.SameFns Ps P)
    (ha : ∀ ks k f f', Rel O P N R E T0 Ko S (.fn ks k) f f' →
      FnTyping.ApplyAlike O Ps P
        (fun vs vs' => Rel O P N R E T0 Ko S (.tuple ks) (.TupleV vs) (.TupleV vs'))
        (Rel O P N R E T0 Ko S k) f f')
    {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind} (hets : erase_all ts = ts)
    (heu : erase u = u) (hts : EncAlike O Ps P N R E T0 Ko S (.TupleType ts) (.tuple ks))
    (hu : EncAlike O Ps P N R E T0 Ko S u k)
    (hcg : CongrFwd O Ps P N R E T0 Ko S (.FunctionType ts u) (.fn ks k))
    (hadm : Admits O Ps P N R E T0 Ko S (.FunctionType ts u) (.fn ks k)) :
    EncAlike O Ps P N R E T0 Ko S (.FunctionType ts u) (.fn ks k) := by
  have hO := hB.sound
  have hT := hB.typing
  have hef : erase (.FunctionType ts u) = .FunctionType ts u := by simp only [erase, hets, heu]
  intro vars vars'
  have tup : ∀ (Q : Program) (env : Env) (vs : List Value) (ts : List Ty),
      O.WFC (.has_type Q env (.TupleV vs) (.TupleType ts)) →
      O.WFC (.have_types Q env vs ts) := by
    intro Q env vs ts
    exact hT.wfc_asked fun qa => by simp only [Oracle.rhsWith]
  have tupA : ∀ (Q : Program) (env : Env) (vs : List Value) (ts : List Ty),
      O.WFC (.has_type Q env (.TupleV vs) (.TupleType ts)) →
      O.has_type Q env (.TupleV vs) (.TupleType ts) = O.have_types Q env vs ts := by
    intro Q env vs ts h
    rw [(hT.so hO).has_type _ _ _ _ h]
  have args : FnTyping.BackAlike O Ps P
      (fun vs vs' => RelA O P N R E T0 Ko S (.TupleType ts) (.tuple ks) (.TupleV vs) (.TupleV vs'))
      (.Env [] vars) (.Env [] vars') ts (encTys N ts) := by
    have h := hts vars vars'
    rw [encTy] at h
    refine ⟨fun vs' => tup _ _ _ _ (h.wf _), fun vs' hv => ?_⟩
    rw [← tupA _ _ _ _ (h.wf _)] at hv
    obtain ⟨v, hv, hr⟩ := h.back _ hv
    obtain ⟨vs, _, rfl, e⟩ := rel_tuple_inv hr.1.choose_spec.1 rfl
    rw [tupA _ _ _ _ (hT.wf (q := .has_type ..) hv)] at hv
    exact ⟨vs, hv, hr⟩
  have res : FnTyping.PairAlike O Ps P (RelA O P N R E T0 Ko S u k) (.Env [] vars) (.Env [] vars') u
      (encTy N u) := ⟨(hu vars vars').wf, (hu vars vars').pair⟩
  have e1 : erase_all (O.resolve_all [] ts) = ts := by
    rw [Inox.Bridge.resolve_all_empty hO, hets]
  have e2 : erase_all (O.resolve_all [] (encTys N ts)) = encTys N ts := by
    rw [Inox.Bridge.resolve_all_empty hO, erase_all_enc, hets]
  have hF : FnTyping.FnTys O Ps P
      (fun vs vs' => RelA O P N R E T0 Ko S (.TupleType ts) (.tuple ks) (.TupleV vs) (.TupleV vs'))
      (RelA O P N R E T0 Ko S u k) (.Env [] vars) (.Env [] vars') ts (encTys N ts) u (encTy N u) := by
    refine ⟨?_, ?_, args, res⟩
    · simp only [env_types, env_vars, e1, e2]
      exact args
    · simp only [env_types, env_vars, Inox.Bridge.resolve_empty hO, erase_enc, heu]
      exact res
  rw [encTy]
  refine FnTyping.fn_alike hO hT hs hF (fun f f' hr hf => ⟨apply_alike_ad hR hK ha hr, ?_,
      hcg f f' hr (by rwa [has_type_vars hO hT hef Ps vars []] at hf)⟩) (fun f' => ?_)
    (fun f hf => let ⟨w, f', e, h1, h2⟩ := hadm.fwd f (by rwa [has_type_vars hO hT hef Ps vars []] at hf)
      ⟨w, f', e, h1.toE, h2⟩)
  · rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type ..) hf)] at hf
    obtain ⟨g', hr, hE⟩ := hr.1
    refine paramsAre_ev hO hE ?_
    obtain ⟨ps, b, tys, vars, ps', b', tys', vars', rfl, rfl, het, -⟩ := rel_fn_inv hO hr
    simp only [Bool.and_eq_true] at hf
    have e := by classical exact of_decide_eq_true hf.1.1
    simp only [env_types, e1] at e
    simp only [FnTyping.ParamsAre, env_types]
    rw [het, e, e2]
  · simp only [env_types, Inox.Bridge.resolve_empty hO]
    rw [← encTy]
    constructor
    · intro h
      have hc : admissible O P (O.lambdas P) (encTy N (.FunctionType ts u)) f' = true := by
        unfold admitted at h
        exact ((Bool.and_eq_true _ _).mp h).1
      obtain ⟨f, h1, h2⟩ := (hadm.iff f' hc).1 h
      exact ⟨f, by rwa [has_type_vars hO hT hef Ps vars []], h2, hc⟩
    · rintro ⟨f, h1, h2, hc⟩
      exact (hadm.iff f' hc).2 ⟨f, by rwa [has_type_vars hO hT hef Ps vars []] at h1, h2⟩

/-- What an environment makes of a type of `ArgTy` without refinements has none. -/
theorem argTy_resolve (hB : BaseCore O Ps P N R E T0 Ko S inv bi eq b1 b2) {Te : Nat → Ty → Prop}
    {tys tys' : List TypeBinding} (hT : TysAt O N Te T0 tys tys') {t : Ty} {k : Kind}
    (h : ArgTy S N Te t k) (ht : erase t = t) : erase (O.resolve tys t) = O.resolve tys t := by
  have hO := hB.sound
  induction h with
  | @elem i t k h _ _ => rw [hT.1 i _ h, hB.erased]
  | refine _ _ => exact absurd ht (erase_ne _ _ _ _)
  | pure _ hc _ => rw [resolve_closed hO _ _ hc, ht]
  | bag _ _ _ ih | set _ _ _ ih =>
    simp only [erase, Ty.BagType.injEq, Ty.SetType.injEq] at ht
    rw [hO.resolve]
    simp only [erase, ih ht]
  | map _ _ _ _ _ ih ih' =>
    simp only [erase, Ty.MapType.injEq] at ht
    rw [hO.resolve]
    simp only [erase, ih ht.1, ih' ht.2]
  | tupleNil => simp only [hO.resolve, hO.resolve_all, erase, erase_all]
  | tupleCons _ _ ih ihr =>
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at ht
    have h2 := ihr (by simp only [erase, ht.2])
    rw [hO.resolve] at h2 ⊢
    simp only [erase, Ty.TupleType.injEq] at h2 ⊢
    rw [hO.resolve_all]
    simp only [erase_all, ih ht.1, h2]

/-- What an environment makes of a type of `FnsTy` without refinements has none. -/
theorem fnTy_erase (hB : BaseCore O Ps P N R E T0 Ko S inv bi eq b1 b2) {Te : Nat → Ty → Prop}
    {tys tys' : List TypeBinding} (hT : TysAt O N Te T0 tys tys') {ok : Ty → Prop}
    {G : Ty → Kind → Prop} {t : Ty} {k : Kind} (h : FnsTy S N Te ok G t k) (ht : erase t = t) :
    erase (O.resolve tys t) = O.resolve tys t := by
  have hO := hB.sound
  have e : ∀ ts, O.resolve tys (.TupleType ts) = .TupleType (O.resolve_all tys ts) := fun ts => by
    rw [hO.resolve]
  induction h with
  | base h _ => exact argTy_resolve hB hT h ht
  | fn _ _ _ _ ih ihu =>
    simp only [erase, Ty.FunctionType.injEq] at ht
    have h1 := ih (by simp only [erase, ht.1])
    rw [e] at h1
    simp only [erase, Ty.TupleType.injEq] at h1
    rw [hO.resolve]
    simp only [erase, h1, ihu ht.2]
  | tupleCons _ _ ih ihr =>
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at ht
    have h2 := ihr (by simp only [erase, ht.2])
    rw [e] at h2 ⊢
    simp only [erase, Ty.TupleType.injEq] at h2 ⊢
    rw [hO.resolve_all]
    simp only [erase_all, ih ht.1, h2]

/-- The typing of a tuple is determined where that of its first component and of the others are. -/
theorem wfc_tuple_cons (hT : O.Answered) {Q : Program} {env : Env} {v : Value} {vs : List Value}
    {t : Ty} {ts : List Ty} (h1 : O.WFC (.has_type Q env v t))
    (h2 : O.WFC (.has_type Q env (.TupleV vs) (.TupleType ts))) :
    O.WFC (.has_type Q env (.TupleV (v :: vs)) (.TupleType (t :: ts))) := by
  obtain ⟨β1, d1⟩ := h1
  obtain ⟨β2, d2⟩ := hT.wfc_asked (r := .have_types Q env vs ts)
    (fun qa => by simp only [Oracle.rhsWith]) h2
  have d : O.DetC QEquiv.SQ (.have_types Q env (v :: vs) (t :: ts)) (β1 && β2) :=
    hT.step fun qa hqa => by simp only [Oracle.rhsWith, hqa.2 _ _ d1, hqa.2 _ _ d2]
  exact ⟨β1 && β2, hT.step fun qa hqa => by simp only [Oracle.rhsWith, hqa.2 _ _ d]⟩

/-- The values of a type of tuples are tuples of a value of the first type and of others. -/
theorem tuple_cons_iff (hO : O.Sound) (hT : O.Answered) {Q : Program} {env : Env} {w : Value}
    {t : Ty} {ts : List Ty} :
    O.has_type Q env w (.TupleType (t :: ts)) = true ↔ ∃ v vs, w = .TupleV (v :: vs) ∧
      O.has_type Q env v t = true ∧ O.has_type Q env (.TupleV vs) (.TupleType ts) = true := by
  have tup : ∀ {vs : List Value} {ts : List Ty},
      O.has_type Q env (.TupleV vs) (.TupleType ts) = true ↔ O.have_types Q env vs ts = true := by
    intro vs ts
    constructor
    · intro h
      rwa [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type ..) h)] at h
    · intro h
      exact hT.has_type_up hO (by simpa only [Oracle.rhsWith, Oracle.answer] using h)
  constructor
  · intro h
    have h' := h
    rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type ..) h)] at h'
    cases w <;> simp only [Bool.false_eq_true] at h'
    next vs =>
      rw [(hT.so hO).have_types _ _ _ _ (hT.wf (q := .have_types ..) h')] at h'
      cases vs with
      | nil => cases h'
      | cons v vs =>
        simp only [Bool.and_eq_true] at h'
        exact ⟨v, vs, rfl, h'.1, tup.2 h'.2⟩
  · rintro ⟨v, vs, rfl, h1, h2⟩
    exact tup.2 (hT.have_types_cons_up hO h1 (tup.1 h2))

open Classical in
/-- A value that type checks does for some instances of the functions that it calls. -/
theorem admissible_checks {L : List LambdaEntry} {t : Ty} {v : Value}
    (h : admissible O P L t v = true) : ∃ gt, ValChecks O P gt (erase t) v := by
  unfold admissible at h
  obtain ⟨w, gt, hg⟩ := of_decide_eq_true h
  simp only [Bool.and_eq_true] at hg
  exact ⟨gt, L, w, hg.1, hg.2.2⟩

open Classical in
/-- The components of a tuple type check where the tuple does. -/
theorem admissible_cons {L : List LambdaEntry} {v : Value} {vs : List Value} {t : Ty} {ts : List Ty}
    (h : admissible O P L (.TupleType (t :: ts)) (.TupleV (v :: vs)) = true) :
    admissible O P L t v = true ∧ admissible O P L (.TupleType ts) (.TupleV vs) = true := by
  unfold admissible at h ⊢
  obtain ⟨w, gt, hg⟩ := of_decide_eq_true h
  simp only [Bool.and_eq_true] at hg
  obtain ⟨hw, hi, hg⟩ := hg
  obtain ⟨ws, rfl, hE⟩ := (Inox.Equivalent.eqv_iff _ _).1 hw
  cases ws with
  | nil => simp at hE
  | cons w ws =>
    simp only [Inox.Equivalent.values_cons, Bool.and_eq_true] at hE
    simp only [erase, erase_all, value_checks, values_check, Bool.and_eq_true] at hg
    exact ⟨decide_eq_true ⟨w, gt, by simp [hE.1, hi, hg.1]⟩, decide_eq_true ⟨.TupleV ws, gt, by
      simp [(Inox.Equivalent.eqv_iff (.TupleV vs) (.TupleV ws)).2 ⟨ws, rfl, hE.2⟩, erase,
        value_checks, hi, hg.2]⟩⟩

/-- Tuples correspond where their components do. -/
theorem tuple_enc_alike (hB : BaseCore O Ps P N R E T0 Ko S inv bi eq b1 b2)
    {plain : Ty → Prop} (hK : Keeps O P plain) {t : Ty} {ts : List Ty} {k : Kind} {ks : List Kind}
    (he : erase (.TupleType (t :: ts)) = .TupleType (t :: ts))
    (hp : plain (encTy N (.TupleType (t :: ts)))) (h : EncAlike O Ps P N R E T0 Ko S t k)
    (hr : EncAlike O Ps P N R E T0 Ko S (.TupleType ts) (.tuple ks)) :
    EncAlike O Ps P N R E T0 Ko S (.TupleType (t :: ts)) (.tuple (k :: ks)) := by
  have hO := hB.sound
  have hT := hB.typing
  intro vars vars'
  have h := h vars vars'
  have hr := hr vars vars'
  have pair : ∀ v v' vs vs', RelA O P N R E T0 Ko S t k v v' →
      RelA O P N R E T0 Ko S (.TupleType ts) (.tuple ks) (.TupleV vs) (.TupleV vs') →
      O.has_type Ps (.Env [] vars) v t = true →
      O.has_type Ps (.Env [] vars) (.TupleV vs) (.TupleType ts) = true →
      O.has_type P (.Env [] vars') (.TupleV (v' :: vs')) (encTy N (.TupleType (t :: ts))) = true := by
    intro v v' vs vs' r1 r2 h1 h2
    have g := hr.pair _ _ r2 h2
    rw [encTy] at g ⊢
    rw [encTys]
    exact (tuple_cons_iff hO hT).2 ⟨_, _, rfl, h.pair _ _ r1 h1, g⟩
  have he' : erase (encTy N (.TupleType (t :: ts))) = encTy N (.TupleType (t :: ts)) := by
    rw [erase_enc, he]
  have checks := fun v' hv => hK.typed _ he' hp vars' v' hv
  refine ⟨fun w => ?_, fun w w' hw hv => ?_, fun w hv => ?_, fun w' hv => ?_⟩
  · have hr := hr.wf
    rw [encTy] at hr ⊢
    rw [encTys]
    cases w with
    | TupleV vs =>
      cases vs with
      | nil =>
        refine ⟨false, hT.step fun qa hqa => ?_⟩
        have d : O.DetC QEquiv.SQ (.have_types P (.Env [] vars') [] (encTy N t :: encTys N ts))
          false := hT.step fun qa _ => by simp only [Oracle.rhsWith]
        simp only [Oracle.rhsWith, hqa.2 _ _ d]
      | cons v vs => exact wfc_tuple_cons hT (h.wf v) (hr _)
    | _ => wfc_leaf
  · obtain ⟨v, vs, rfl, h1, h2⟩ := (tuple_cons_iff hO hT).1 hv
    obtain ⟨⟨w1, hw, hE⟩, hc⟩ := hw
    rw [← has_type_ev hT hE]
    have hc : admissible O P (O.lambdas P) (encTy N (.TupleType (t :: ts))) w1 = true := by
      rw [Inox.QEquiv.admissible_ev P _ _ hE]; exact hc
    cases hw with
    | tupleCons r1 r2 =>
      rw [encTy, encTys] at hc
      have c := admissible_cons hc
      rw [← encTy] at c
      exact pair _ _ _ _ ⟨r1.toE, c.1⟩ ⟨r2.toE, c.2⟩ h1 h2
  · obtain ⟨v, vs, rfl, h1, h2⟩ := (tuple_cons_iff hO hT).1 hv
    obtain ⟨w1, v1, q1, ⟨v', r1, e1⟩, c1⟩ := h.fwd v h1
    obtain ⟨W, w1', q2, ⟨w', r2, e2⟩, c2⟩ := hr.fwd _ h2
    rw [← Inox.QEquiv.admissible_ev P _ _ e1] at c1
    rw [← Inox.QEquiv.admissible_ev P _ _ e2] at c2
    obtain ⟨ws, vs', rfl, rfl⟩ := rel_tuple_inv r2 rfl
    obtain ⟨_, e, q2⟩ := (Inox.Equivalent.eqv_iff _ _).1 q2
    cases e
    have g1 : O.has_type Ps (.Env [] vars) w1 t = true := by rw [← has_type_ev hT q1]; exact h1
    have g2 : O.has_type Ps (.Env [] vars) (.TupleV ws) (.TupleType ts) = true := by
      rw [← has_type_ev hT (Inox.Equivalent.ev_tuple q2)]; exact h2
    exact ⟨.TupleV (w1 :: ws), _, Inox.Equivalent.ev_tuple
      (show equiv_values (v :: vs) (w1 :: ws) = true by simp [q1, q2]),
      Rel.toE (.tupleCons r1 r2),
      checks _ (pair _ _ _ _ ⟨r1.toE, c1⟩ ⟨r2.toE, c2⟩ g1 g2)⟩
  · have hc := checks _ hv
    rw [encTy, encTys] at hv
    obtain ⟨v', vs', rfl, h1, h2⟩ := (tuple_cons_iff hO hT).1 hv
    obtain ⟨v, g1, r1, -⟩ := h.back v' h1
    rw [← encTy] at h2
    obtain ⟨w, g2, r2, -⟩ := hr.back _ h2
    obtain ⟨vs, _, rfl, -⟩ := rel_tuple_inv r2.choose_spec.1 rfl
    obtain ⟨v2, r1, e1⟩ := r1
    obtain ⟨vs2, r2, e2⟩ := relE_tuple r2
    exact ⟨_, (tuple_cons_iff hO hT).2 ⟨_, _, rfl, g1, g2⟩, ⟨_, .tupleCons r1 r2,
      Inox.Equivalent.ev_tuple
        (show equiv_values (v2 :: vs2) (v' :: vs') = true by simp [e1, e2])⟩, hc⟩

/-- The values of a type of `FnsTy` without refinements and those of what the encoder makes of it
correspond, where the encoded program admits the encodings of the functions of the types that it
holds, and no others. -/
theorem fnTy_alike (hB : Base O Ps P N R E T0 Ko S inv bi eq b1 b2) (hR : O.Respects)
    {plain : Ty → Prop} (hK : Keeps O P plain) (hSo : S.Ok)
    (hC : Inox.CallPred.Same S.calls Ps P) (hs : FnTyping.SameFns Ps P)
    {Te : Nat → Ty → Prop} {tys tys' : List TypeBinding} (hT : TysAt O N Te T0 tys tys')
    (he : ∀ i, S.quant i = true → ∀ gt v v', R i v v' → O.has_type Ps (.Env [] []) v (T0 i) = true →
      ValChecks O P gt (encTy N (T0 i)) v' →
      O.has_type P (.Env [] []) v' (encTy N (T0 i)) = true)
    (ha : ∀ ks k f f', Rel O P N R E T0 Ko S (.fn ks k) f f' →
      FnTyping.ApplyAlike O Ps P
        (fun vs vs' => Rel O P N R E T0 Ko S (.tuple ks) (.TupleV vs) (.TupleV vs'))
        (Rel O P N R E T0 Ko S k) f f') {G : Ty → Kind → Prop} {t : Ty} {k : Kind}
    (h : FnsTy S N Te (fun A => ∀ i, Te i A → OwnedC O P N R T0 i) G t k)
    (hp : ∀ t k, FnsTy S N Te (fun A => ∀ i, Te i A → OwnedC O P N R T0 i) G t k → erase t = t →
      plain (encTy N (O.resolve tys t)))
    (hadm : ∀ ts u ks k, FnsTy S N Te (fun A => ∀ i, Te i A → OwnedC O P N R T0 i) G
        (.FunctionType ts u) (.fn ks k) → G (.FunctionType ts u) (.fn ks k) →
      (S.cmpArgs ks = true → ArgTy S N Te (.TupleType ts) (.tuple ks)) →
      erase (.FunctionType ts u) = .FunctionType ts u →
      CongrFwd O Ps P N R E T0 Ko S (O.resolve tys (.FunctionType ts u)) (.fn ks k) ∧
        Admits O Ps P N R E T0 Ko S (O.resolve tys (.FunctionType ts u)) (.fn ks k))
    (ht : erase t = t) :
    erase (O.resolve tys t) = O.resolve tys t ∧
      EncAlike O Ps P N R E T0 Ko S (O.resolve tys t) k := by
  have hO := hB.sound
  have hTP := hB.typing
  have base : ∀ {t : Ty} {k : Kind}, ArgTy S N Te t k →
      BagsOf (fun A => ∀ i, Te i A → OwnedC O P N R T0 i) t → erase t = t →
      erase (O.resolve tys t) = O.resolve tys t ∧
        EncAlike O Ps P N R E T0 Ko S (O.resolve tys t) k := by
    intro t k h ho ht
    have a := arg_alike hB hSo hC hT h
    have p := arg_pairC hB hSo hC hT he h ho
    have e := argTy_resolve hB.toBaseCore hT h ht
    have e' : erase (O.resolve tys' (encTy N t)) = encTy N (O.resolve tys t) := by
      rw [hT.2.2.1, resolve_enc hO, erase_enc, e]
    rw [e, e'] at a p
    have c := hK.typed _ (by rw [erase_enc, e]) (hp _ _ (.base h ho) ht)
    refine ⟨e, fun vars vars' => ⟨fun v' => hTP.wfc (a.wfP vars' v'), ?_, fun v hv => ?_,
      fun v' hv => ?_⟩⟩
    · rintro v v' ⟨⟨w', hr, hE⟩, hc⟩ hv
      rw [← has_type_ev hTP hE]
      rw [← Inox.QEquiv.admissible_ev P _ _ hE] at hc
      obtain ⟨gt, hc⟩ := admissible_checks hc
      refine p gt vars vars' v w' hr hv ?_
      rwa [Inox.Bridge.resolve_empty hO]
    · obtain ⟨v', h1, hr⟩ := a.fwd vars vars' v hv
      exact ⟨v, v', Inox.Equivalent.eqv_refl _, hr.toE, c _ _ h1⟩
    · obtain ⟨v, h1, hr⟩ := a.back vars vars' v' hv
      exact ⟨v, h1, hr.toE, c _ _ hv⟩
  induction h with
  | base h ho => exact base h ho ht
  | @fn ts u ks k hg hc hts hu iht ihu =>
    have ad := hadm _ _ _ _ (.fn hg hc hts hu) hg hc ht
    simp only [erase, Ty.FunctionType.injEq] at ht
    have ht1 := iht (by simp only [erase, ht.1])
    have hu1 := ihu ht.2
    rw [hO.resolve] at ht1 ad ⊢
    simp only [erase, Ty.TupleType.injEq] at ht1
    exact ⟨by simp only [erase, ht1.1, hu1.1],
      fn_enc_alike hB.toBaseCore hR hK hs ha ht1.1 hu1.1 ht1.2 hu1.2 ad.1 ad.2⟩
  | @tupleCons t ts k ks hk hr ih ihr =>
    have pl := hp _ _ (.tupleCons hk hr) ht
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at ht
    have h1 := ih ht.1
    have h2 := ihr (by simp only [erase, ht.2])
    have e : ∀ ts, O.resolve tys (.TupleType ts) = .TupleType (O.resolve_all tys ts) := fun ts => by
      rw [hO.resolve]
    rw [e] at h2 pl ⊢
    simp only [erase, Ty.TupleType.injEq] at h2
    rw [hO.resolve_all] at pl ⊢
    have ee : erase (.TupleType (O.resolve tys t :: O.resolve_all tys ts)) =
        .TupleType (O.resolve tys t :: O.resolve_all tys ts) := by
      simp only [erase, erase_all, h1.1, h2.1]
    exact ⟨ee, tuple_enc_alike hB.toBaseCore hK ee pl h1.2 h2.2⟩

/-- A quantifier may range over the values of such a type (`OneWay`). -/
theorem fnTy_fwd (hB : Base O Ps P N R E T0 Ko S inv bi eq b1 b2)
    (hFs : Inox.FEquivalent.FRespects noGraph O Ps)
    (hF : Inox.FEquivalent.FRespects noGraph O P) {Te : Nat → Ty → Prop}
    {tys tys' : List TypeBinding} (hT : TysAt O N Te T0 tys tys') {t : Ty} {k : Kind}
    (h : erase (O.resolve tys t) = O.resolve tys t ∧
      EncAlike O Ps P N R E T0 Ko S (O.resolve tys t) k) :
    TypedFwd O Ps P N R E T0 Ko S tys tys' t (encTy N t) k := by
  have hO := hB.sound
  have hTP := hB.typing
  obtain ⟨e, h⟩ := h
  have e' : O.resolve tys' (encTy N t) = encTy N (O.resolve tys t) := by
    rw [hT.2.2.1, resolve_enc hO]
  have e2 : erase (O.resolve tys' (encTy N t)) = O.resolve tys' (encTy N t) := by
    rw [e', erase_enc, e]
  have eS := fun vars v => hTP.has_type_resolved hO e Ps vars [] v
  have eP := fun vars v => hTP.has_type_resolved hO e2 P vars [] v
  have h := h [] []
  refine ⟨fun vars v => ?_, fun vars vars' v hv => ?_, fun vars vars' v' hv => ?_⟩
  · refine wfc_sq hTP (QEquiv.sq_equivalence.symm (sq_resolved hO e2 P vars [] v)) ?_
    rw [e']
    exact h.wf v
  · rw [eS] at hv
    obtain ⟨w, _, q, ⟨v', hr, hE⟩, hc⟩ := h.fwd v hv
    rw [← Inox.QEquiv.admissible_ev P _ _ hE] at hc
    have hw : O.has_type Ps (.Env [] []) w (O.resolve tys t) = true := by
      rw [← has_type_ev hTP q]; exact hv
    exact ⟨w, v', q, .inr hFs, by rw [eP, e']; exact h.pair w v' ⟨hr.toE, hc⟩ hw, hr⟩
  · rw [eP, e'] at hv
    obtain ⟨v, h1, ⟨w', hr, hE⟩, -⟩ := h.back v' hv
    exact ⟨v, by rw [eS]; exact h1, w', hr, hE, .inr hF⟩

end

end Inox.Encoded
