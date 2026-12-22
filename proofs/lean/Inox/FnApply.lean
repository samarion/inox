/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.PairTyping
import Inox.Compare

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

/-- The values of a type of functions of the input and those of the type that the encoder makes of
it correspond, where the encoded program admits the functions that relate to one of the type. The
types of the arguments may be of any kind that a quantifier may range over. Those of the results
have no refinements in the elements of bags. -/
theorem fn_type_alike (hB : Base O Ps P N R E T0 Ko S inv bi eq b1 b2) (hSo : S.Ok)
    (hC : Inox.CallPred.Same S.calls Ps P) (hTS : O.TypingWF Ps) (hs : FnTyping.SameFns Ps P)
    {Te : Nat → Ty → Prop} {tys tys' : List TypeBinding} (hT : TysAt O N Te T0 tys tys')
    (he : ∀ i, S.quant i = true → ∀ v v', R i v v' → O.has_type Ps (.Env [] []) v (T0 i) = true →
      O.has_type P (.Env [] []) v' (encTy N (T0 i)) = true)
    {ts ts' : List Ty} {u u' : Ty} {ks : List Kind} {k : Kind}
    (hts : ParamKind S N Te (.TupleType ts) (.TupleType ts') (.tuple ks))
    (hts0 : ArgTy S N Te (.TupleType ts) (.tuple ks)) (hu : ParamKind S N Te u u' k)
    (hu0 : ArgTy S N Te u k) (hp : BagsPlain u)
    (ho : BagsOf (fun A => ∀ i, Te i A → Owned O P N R T0 i) u) {vars vars' : List Binding}
    (ha : ∀ f f', Rel O P N R E T0 Ko S (.fn ks k) f f' →
      O.has_type Ps (.Env tys vars) f (.FunctionType ts u) = true →
      FnTyping.ApplyAlike O Ps P
        (fun vs vs' => Rel O P N R E T0 Ko S (.tuple ks) (.TupleV vs) (.TupleV vs'))
        (Rel O P N R E T0 Ko S k) f f')
    (hadm : ∀ f', admitted O P (O.resolve tys' (.FunctionType ts' u')) f' = true ↔
      ∃ f, O.has_type Ps (.Env tys vars) f (.FunctionType ts u) = true ∧
        Rel O P N R E T0 Ko S (.fn ks k) f f')
    (hfwd : ∀ f, O.has_type Ps (.Env tys vars) f (.FunctionType ts u) = true →
      ∃ f', Rel O P N R E T0 Ko S (.fn ks k) f f') :
    FnTyping.Alike O Ps P (Rel O P N R E T0 Ko S (.fn ks k)) (.Env tys vars) (.Env tys' vars')
      (.FunctionType ts u) (.FunctionType ts' u') := by
  have hO := hB.sound
  have hTP := hB.typing
  -- the values of the arguments
  have args : ∀ {tys tys' : List TypeBinding} {ts ts' : List Ty} (vars vars' : List Binding),
      TypedAlike O Ps P N R E T0 Ko S tys tys' (.TupleType ts) (.TupleType ts') (.tuple ks) →
      FnTyping.BackAlike O Ps P
        (fun vs vs' => Rel O P N R E T0 Ko S (.tuple ks) (.TupleV vs) (.TupleV vs'))
        (.Env tys vars) (.Env tys' vars') ts ts' := by
    intro tys tys' ts ts' vars vars' h
    refine ⟨fun vs' => hTP.wfc (have_types_wf hO (h.wfP vars' _)), fun vs' hv => ?_⟩
    rw [← have_types_tuple hO (h.wfP vars' _)] at hv
    obtain ⟨v, hv, hr⟩ := h.back vars vars' _ hv
    obtain ⟨vs, _, rfl, e⟩ := rel_tuple_inv hr rfl
    exact ⟨vs, by rwa [have_types_tuple hO (h.wfS vars _)] at hv, hr⟩
  have res : ∀ {tys tys' : List TypeBinding} {u u' : Ty} (vars vars' : List Binding),
      TypedAlike O Ps P N R E T0 Ko S tys tys' u u' k →
      PairTyped O Ps P N R E T0 Ko S tys tys' u u' k →
      FnTyping.PairAlike O Ps P (Rel O P N R E T0 Ko S k) (.Env tys vars) (.Env tys' vars') u u' :=
    fun vars vars' h h' => ⟨fun v' => hTP.wfc (h.wfP vars' v'), h' vars vars'⟩
  have ets : ∀ tys, erase_all (O.resolve_all tys ts') = erase_all (O.resolve_all tys (encTys N ts)) := by
    intro tys
    have h := paramKind_erase hO tys hts
    rw [encTy, hO.resolve, hO.resolve tys (.TupleType (encTys N _))] at h
    simpa only [erase, Ty.TupleType.injEq] using h
  have eu := paramKind_erase hO tys' hu
  have a0 := arg_alike hB hSo hC hT hts0
  have r0 := arg_alike hB hSo hC hT hu0
  have hF0 : FnTyping.FnTys O Ps P
      (fun vs vs' => Rel O P N R E T0 Ko S (.tuple ks) (.TupleV vs) (.TupleV vs'))
      (Rel O P N R E T0 Ko S k) (.Env tys vars) (.Env tys' vars') ts ts' u u' := by
    refine ⟨args vars vars' ?_, ?_, args vars vars' (param_alike hB hSo hC hT hts),
      res vars vars' (param_alike hB hSo hC hT hu) (param_pair hB hSo hC hT he hu hp ho)⟩
    · rw [hO.resolve, encTy, hO.resolve tys'] at a0
      simp only [env_types, ets]
      simpa only [erase] using a0
    · simp only [env_types, eu]
      exact res vars vars' r0 (arg_pair hB hSo hC hT he hu0 ho)
  refine FnTyping.fn_alike hO hTS hTP hs hF0 (fun f f' hr hf => ⟨ha f f' hr hf, ?_⟩) hadm hfwd
  rw [(hTS.so hO).has_type _ _ _ _ (hTS.wf (q := .has_type ..) hf)] at hf
  cases hr with
  | closure hub hcb Γ0 hids hTc hb hr hv hv' hps hnb hty =>
  simp only [Bool.and_eq_true] at hf
  have e := by classical exact of_decide_eq_true hf.1.1
  simp only [env_types] at e
  subst hps
  simp only [FnTyping.ParamsAre, env_types]
  rw [param_types_enc, hTc.2.2.1, resolve_all_enc hO, erase_all_enc, e, ets, hT.2.2.1,
    resolve_all_enc hO, erase_all_enc]

end

end Inox.Encoded
