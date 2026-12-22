/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.PairTyping
import Inox.Compare
import Inox.ClosedTyping

/-!
# The functions of a type of the input and of its encoding

The functions of a type of the input and those of the type that the encoder makes of it correspond
(`fn_type_alike`), where the functions that relate have values that relate (`apply_alike`).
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

/-- The type `t` of a parameter of a quantifier that may range over functions, and the kind of its
values: a type of `ArgTy`, functions of such types and with such results, which may take and give
functions themselves, or tuples of these. -/
inductive FnTy (S : Sig) (N : Names) (Te : Nat → Ty → Prop) (ok : Ty → Prop) : Ty → Kind → Prop where
  | base {t : Ty} {k : Kind} (h : ArgTy S N Te t k) (ho : BagsOf ok t) : FnTy S N Te ok t k
  | fn {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind}
      (hts : FnTy S N Te ok (.TupleType ts) (.tuple ks)) (hu : FnTy S N Te ok u k) :
      FnTy S N Te ok (.FunctionType ts u) (.fn ks k)
  | tupleCons {t : Ty} {ts : List Ty} {k : Kind} {ks : List Kind} (hk : FnTy S N Te ok t k)
      (hr : FnTy S N Te ok (.TupleType ts) (.tuple ks)) :
      FnTy S N Te ok (.TupleType (t :: ts)) (.tuple (k :: ks))

/-- The values of the type `t` without refinements and those of what the encoder makes of it
correspond, in any environments without type bindings. -/
def EncAlike (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (Ko : Value → Prop) (S : Sig) (t : Ty)
    (k : Kind) : Prop :=
  ∀ vars vars', FnTyping.Alike O Ps P (Rel O P N R E T0 Ko S k) (.Env [] vars) (.Env [] vars') t
    (encTy N t)

/-- What the correspondence takes of a type of functions of the input: the encoded program admits
the functions that relate to one of the type, and no others, and each function of the type has one
that it relates to. -/
structure Admits (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (Ko : Value → Prop) (S : Sig) (t : Ty)
    (k : Kind) : Prop where
  iff : ∀ f', admitted O P (encTy N t) f' = true ↔
    ∃ f, O.has_type Ps (.Env [] []) f t = true ∧ Rel O P N R E T0 Ko S k f f'
  fwd : ∀ f, O.has_type Ps (.Env [] []) f t = true → ∃ f', Rel O P N R E T0 Ko S k f f'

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

/-- The functions of a type of the input and those of the type that the encoder makes of it
correspond, where their arguments and results do. -/
theorem fn_enc_alike (hB : BaseCore O Ps P N R E T0 Ko S inv bi eq b1 b2)
    (hs : FnTyping.SameFns Ps P)
    (ha : ∀ ks k f f', Rel O P N R E T0 Ko S (.fn ks k) f f' →
      FnTyping.ApplyAlike O Ps P
        (fun vs vs' => Rel O P N R E T0 Ko S (.tuple ks) (.TupleV vs) (.TupleV vs'))
        (Rel O P N R E T0 Ko S k) f f')
    {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind} (hets : erase_all ts = ts)
    (heu : erase u = u) (hts : EncAlike O Ps P N R E T0 Ko S (.TupleType ts) (.tuple ks))
    (hu : EncAlike O Ps P N R E T0 Ko S u k)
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
      (fun vs vs' => Rel O P N R E T0 Ko S (.tuple ks) (.TupleV vs) (.TupleV vs'))
      (.Env [] vars) (.Env [] vars') ts (encTys N ts) := by
    have h := hts vars vars'
    rw [encTy] at h
    refine ⟨fun vs' => tup _ _ _ _ (h.wf _), fun vs' hv => ?_⟩
    rw [← tupA _ _ _ _ (h.wf _)] at hv
    obtain ⟨v, hv, hr⟩ := h.back _ hv
    obtain ⟨vs, _, rfl, e⟩ := rel_tuple_inv hr rfl
    rw [tupA _ _ _ _ (hT.wf (q := .has_type ..) hv)] at hv
    exact ⟨vs, hv, hr⟩
  have res : FnTyping.PairAlike O Ps P (Rel O P N R E T0 Ko S k) (.Env [] vars) (.Env [] vars') u
      (encTy N u) := ⟨(hu vars vars').wf, (hu vars vars').pair⟩
  have e1 : erase_all (O.resolve_all [] ts) = ts := by
    rw [Inox.Bridge.resolve_all_empty hO, hets]
  have e2 : erase_all (O.resolve_all [] (encTys N ts)) = encTys N ts := by
    rw [Inox.Bridge.resolve_all_empty hO, erase_all_enc, hets]
  have hF : FnTyping.FnTys O Ps P
      (fun vs vs' => Rel O P N R E T0 Ko S (.tuple ks) (.TupleV vs) (.TupleV vs'))
      (Rel O P N R E T0 Ko S k) (.Env [] vars) (.Env [] vars') ts (encTys N ts) u (encTy N u) := by
    refine ⟨?_, ?_, args, res⟩
    · simp only [env_types, env_vars, e1, e2]
      exact args
    · simp only [env_types, env_vars, Inox.Bridge.resolve_empty hO, erase_enc, heu]
      exact res
  rw [encTy]
  refine FnTyping.fn_alike hO hT hs hF (fun f f' hr hf => ⟨ha _ _ f f' hr, ?_⟩) (fun f' => ?_)
    (fun f hf => hadm.fwd f (by rwa [has_type_vars hO hT hef Ps vars []] at hf))
  · rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type ..) hf)] at hf
    cases hr with
    | closure hub hcb Γ0 hids hTc hb hr hv hv' hps hnb hty =>
    simp only [Bool.and_eq_true] at hf
    have e := by classical exact of_decide_eq_true hf.1.1
    simp only [env_types, e1] at e
    subst hps
    simp only [FnTyping.ParamsAre, env_types]
    rw [param_types_enc, hTc.2.2.1, resolve_all_enc hO, erase_all_enc, e, e2]
  · simp only [env_types, Inox.Bridge.resolve_empty hO]
    rw [← encTy, hadm.iff]
    exact exists_congr fun f => by rw [has_type_vars hO hT hef Ps vars []]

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

/-- Tuples correspond where their components do. -/
theorem tuple_enc_alike (hB : BaseCore O Ps P N R E T0 Ko S inv bi eq b1 b2) {t : Ty} {ts : List Ty}
    {k : Kind} {ks : List Kind} (h : EncAlike O Ps P N R E T0 Ko S t k)
    (hr : EncAlike O Ps P N R E T0 Ko S (.TupleType ts) (.tuple ks)) :
    EncAlike O Ps P N R E T0 Ko S (.TupleType (t :: ts)) (.tuple (k :: ks)) := by
  have hO := hB.sound
  have hT := hB.typing
  intro vars vars'
  have h := h vars vars'
  have hr := hr vars vars'
  rw [encTy] at hr ⊢
  rw [encTys]
  refine ⟨fun w => ?_, fun w w' hw hv => ?_, fun w hv => ?_, fun w' hv => ?_⟩
  · cases w with
    | TupleV vs =>
      cases vs with
      | nil =>
        refine ⟨false, hT.step fun qa hqa => ?_⟩
        have d : O.DetC QEquiv.SQ (.have_types P (.Env [] vars') [] (encTy N t :: encTys N ts))
          false := hT.step fun qa _ => by simp only [Oracle.rhsWith]
        simp only [Oracle.rhsWith, hqa.2 _ _ d]
      | cons v vs => exact wfc_tuple_cons hT (h.wf v) (hr.wf _)
    | _ => wfc_leaf
  · obtain ⟨v, vs, rfl, h1, h2⟩ := (tuple_cons_iff hO hT).1 hv
    cases hw with
    | tupleCons r1 r2 =>
      exact (tuple_cons_iff hO hT).2 ⟨_, _, rfl, h.pair _ _ r1 h1, hr.pair _ _ r2 h2⟩
  · obtain ⟨v, vs, rfl, h1, h2⟩ := (tuple_cons_iff hO hT).1 hv
    obtain ⟨v', r1⟩ := h.fwd v h1
    obtain ⟨w', r2⟩ := hr.fwd _ h2
    obtain ⟨vs', rfl⟩ : ∃ ws, w' = .TupleV ws := by cases r2 <;> exact ⟨_, rfl⟩
    exact ⟨_, .tupleCons r1 r2⟩
  · obtain ⟨v', vs', rfl, h1, h2⟩ := (tuple_cons_iff hO hT).1 hv
    obtain ⟨v, g1, r1⟩ := h.back v' h1
    obtain ⟨w, g2, r2⟩ := hr.back _ h2
    obtain ⟨vs, rfl⟩ : ∃ ws, w = .TupleV ws := by cases r2 <;> exact ⟨_, rfl⟩
    exact ⟨_, (tuple_cons_iff hO hT).2 ⟨_, _, rfl, g1, g2⟩, .tupleCons r1 r2⟩

/-- The values of a type of `FnTy` without refinements and those of what the encoder makes of it
correspond, where the encoded program admits the encodings of the functions of the types that it
holds, and no others. -/
theorem fnTy_alike (hB : Base O Ps P N R E T0 Ko S inv bi eq b1 b2) (hSo : S.Ok)
    (hC : Inox.CallPred.Same S.calls Ps P) (hs : FnTyping.SameFns Ps P)
    {Te : Nat → Ty → Prop} {tys tys' : List TypeBinding} (hT : TysAt O N Te T0 tys tys')
    (he : ∀ i, S.quant i = true → ∀ v v', R i v v' → O.has_type Ps (.Env [] []) v (T0 i) = true →
      O.has_type P (.Env [] []) v' (encTy N (T0 i)) = true)
    (ha : ∀ ks k f f', Rel O P N R E T0 Ko S (.fn ks k) f f' →
      FnTyping.ApplyAlike O Ps P
        (fun vs vs' => Rel O P N R E T0 Ko S (.tuple ks) (.TupleV vs) (.TupleV vs'))
        (Rel O P N R E T0 Ko S k) f f') {t : Ty} {k : Kind}
    (h : FnTy S N Te (fun A => ∀ i, Te i A → Owned O P N R T0 i) t k)
    (hadm : ∀ ts u ks k, FnTy S N Te (fun A => ∀ i, Te i A → Owned O P N R T0 i)
      (.FunctionType ts u) (.fn ks k) →
      Admits O Ps P N R E T0 Ko S (O.resolve tys (.FunctionType ts u)) (.fn ks k))
    (ht : erase t = t) :
    erase (O.resolve tys t) = O.resolve tys t ∧
      EncAlike O Ps P N R E T0 Ko S (O.resolve tys t) k := by
  have hO := hB.sound
  have hTP := hB.typing
  have base : ∀ {t : Ty} {k : Kind}, ArgTy S N Te t k →
      BagsOf (fun A => ∀ i, Te i A → Owned O P N R T0 i) t → erase t = t →
      erase (O.resolve tys t) = O.resolve tys t ∧
        EncAlike O Ps P N R E T0 Ko S (O.resolve tys t) k := by
    intro t k h ho ht
    have a := arg_alike hB hSo hC hT h
    have p := arg_pair hB hSo hC hT he h ho
    have e := argTy_resolve hB.toBaseCore hT h ht
    have e' : erase (O.resolve tys' (encTy N t)) = encTy N (O.resolve tys t) := by
      rw [hT.2.2.1, resolve_enc hO, erase_enc, e]
    rw [e, e'] at a p
    refine ⟨e, fun vars vars' => ⟨fun v' => hTP.wfc (a.wfP vars' v'), p vars vars', fun v hv => ?_,
      a.back vars vars'⟩⟩
    obtain ⟨v', _, hr⟩ := a.fwd vars vars' v hv
    exact ⟨v', hr⟩
  induction h with
  | base h ho => exact base h ho ht
  | @fn ts u ks k hts hu iht ihu =>
    simp only [erase, Ty.FunctionType.injEq] at ht
    have ht1 := iht (by simp only [erase, ht.1])
    have hu1 := ihu ht.2
    have ad := hadm _ _ _ _ (.fn hts hu)
    rw [hO.resolve] at ht1 ad ⊢
    simp only [erase, Ty.TupleType.injEq] at ht1
    exact ⟨by simp only [erase, ht1.1, hu1.1],
      fn_enc_alike hB.toBaseCore hs ha ht1.1 hu1.1 ht1.2 hu1.2 ad⟩
  | tupleCons _ _ ih ihr =>
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at ht
    have h1 := ih ht.1
    have h2 := ihr (by simp only [erase, ht.2])
    have e : ∀ ts, O.resolve tys (.TupleType ts) = .TupleType (O.resolve_all tys ts) := fun ts => by
      rw [hO.resolve]
    rw [e] at h2 ⊢
    simp only [erase, Ty.TupleType.injEq] at h2
    rw [hO.resolve_all]
    exact ⟨by simp only [erase, erase_all, h1.1, h2.1], tuple_enc_alike hB.toBaseCore h1.2 h2.2⟩

/-- A quantifier may range over the values of such a type (`OneWay`). -/
theorem fnTy_fwd (hB : Base O Ps P N R E T0 Ko S inv bi eq b1 b2) {Te : Nat → Ty → Prop}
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
    obtain ⟨v', hr⟩ := h.fwd v hv
    exact ⟨v', by rw [eP, e']; exact h.pair v v' hr hv, hr⟩
  · rw [eP, e'] at hv
    obtain ⟨v, h1, hr⟩ := h.back v' hv
    exact ⟨v, by rw [eS]; exact h1, hr⟩

end

end Inox.Encoded
