/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.FnVars

/-!
# The encodings of the values of types with refinements that hold functions

A type may refine the results and the arguments of its functions, at any depth: `Int → {r : Int | 0 ≤ r}`,
or `{x : Int | 0 ≤ x} → {f : Bag Int → Int | f(∅) = 0}`. The values of such a type have encodings as those
of the type without its refinements do (`posTy_enc`), and the predicates hold of the encodings where they hold
of the values. A function whose parameters have refinements may have no value outside of these, so it isn't
always of the type without them. What its encoding takes of it is that the program admits it, that it is
congruent, and that its results are of their type, which hold there too (`FnEnc`).

`refTy_enc` gives, for the types of `RefTy`, that what relates to a value of the type and type checks is of
the encoded type (`RefEnc.pair`), and that each value of the type relates to such a value (`RefEnc.fwd`).
-/

namespace Inox.Encoded
open Inox.Semantics Inox.SetOps Inox.Bags

variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id}

/-- The type `T` of the input, what the encoder makes of it, and the kind of its values: a type of `pos`, or one
that refines such types by predicates of `pred`, also in the results of functions, and in their arguments as
`fn` says. -/
inductive RefTy (N : Names) (pos : Ty → Kind → Prop) (pred : Kind → Id → Expr → Expr → Prop)
    (fn : List Ty → List Ty → Ty → List Kind → Kind → Prop) : Ty → Ty → Kind → Prop
  | base {t : Ty} {k : Kind} (h : pos t k) : RefTy N pos pred fn t (encTy N t) k
  | refine {t t' : Ty} {k : Kind} {x : Id} {p p' : Expr} (h : RefTy N pos pred fn t t' k)
      (hp : pred k x p p') : RefTy N pos pred fn (.RefinementType x t p) (.RefinementType x t' p') k
  | fn {ts ts' : List Ty} {u u' : Ty} {ks : List Kind} {k : Kind} (hf : fn ts ts' u ks k)
      (h : RefTy N pos pred fn u u' k) :
      RefTy N pos pred fn (.FunctionType ts u) (.FunctionType ts' u') (.fn ks k)
  | tupleCons {t t' : Ty} {ts ts' : List Ty} {k : Kind} {ks : List Kind} (h : RefTy N pos pred fn t t' k)
      (hr : RefTy N pos pred fn (.TupleType ts) (.TupleType ts') (.tuple ks)) :
      RefTy N pos pred fn (.TupleType (t :: ts)) (.TupleType (t' :: ts')) (.tuple (k :: ks))

/-- What the encodings of the functions of the type `ts → u` take, of its parameters `ts'` in the encoding: the
arguments of the types without refinements correspond, and are the same where their encodings are; the results do
in one direction; the encoded program admits the encodings of the functions, and each admitted function has one;
and typed arguments of the encoding relate to typed ones. Where bodies may have assumptions, functions have to be
total and their parameters without refinements. -/
structure FnEnc (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (ts ts' : List Ty) (u : Ty) (ks : List Kind)
    (k : Kind) : Prop where
  args0 : EncAlike O Ps P N R E T0 S (.TupleType (erase_all ts)) (.tuple ks)
  sameA : SameTy O Ps P N R E T0 S (.TupleType (erase_all ts)) (.tuple ks)
  res0 : EncPos O Ps P N R E T0 S (erase u) k
  sameR : SameTy O Ps P N R E T0 S (erase u) k
  adm : ∀ f f', RelE O P N R E T0 S (.fn ks k) f f' →
    admissible O P (O.lambdas P) (encTy N (erase (.FunctionType ts u))) f' = true →
      admitted O P (encTy N (erase (.FunctionType ts u))) f' = true
  fwd : ∀ f, admitted O Ps (erase (.FunctionType ts u)) f = true → ∃ w f', equiv_value f w = true ∧
    Rel O P N R E T0 S (.fn ks k) w f' ∧
      admissible O P (O.lambdas P) (encTy N (erase (.FunctionType ts u))) f' = true
  erased : erase_all ts' = encTys N (erase_all ts)
  argsWf : ∀ vars vs', O.WFC (.have_types P (.Env [] vars) vs' ts')
  argsBack : ∀ vars vars' vs', O.have_types P (.Env [] vars') vs' ts' = true →
    ∃ vs, O.have_types Ps (.Env [] vars) vs ts = true ∧
      RelA O P N R E T0 S (.TupleType (erase_all ts)) (.tuple ks) (.TupleV vs) (.TupleV vs')
  asm : S.asms = false ∨ Inox.AsmConverse.ftOf Ps = .TotalFunctions ∧ erase_all ts = ts

/-- The values of the type `T` of the input and those of the type `T'` of the encoded program: what relates to a
value of `T` and type checks is of `T'`, and each value of `T` is equivalent to one that relates to a value of
`T'`. -/
structure RefEnc (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (T T' : Ty) (k : Kind) : Prop where
  erased : erase T' = encTy N (erase T)
  pair : ∀ vars vars' v v', RelA O P N R E T0 S (erase T) k v v' → O.has_type Ps (.Env [] vars) v T = true →
    O.has_type P (.Env [] vars') v' T' = true
  fwd : ∀ vars v, O.has_type Ps (.Env [] vars) v T = true → ∃ w v', equiv_value v w = true ∧
    Rel O P N R E T0 S k w v' ∧ ∀ vars', O.has_type P (.Env [] vars') v' T' = true

/-- A function of a type is one that the program admits, of parameters of the types, and congruent. -/
theorem fn_parts (hO : O.Sound) (hT : O.Answered) {Q : Program} {vars : List Binding} {f : Value} {ts : List Ty}
    {u : Ty} (h : O.has_type Q (.Env [] vars) f (.FunctionType ts u) = true) :
    FnTyping.ParamsAre O (.Env [] []) (erase_all ts) f ∧ O.function_has_type Q (.Env [] vars) f ts u = true ∧
      O.function_terminates Q (.Env [] vars) f ts = true ∧ O.congruent Q f = true ∧
        admitted O Q (.FunctionType ts u) f = true := by
  rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type ..) h)] at h
  cases f with
  | ClosureV ps b e =>
    simp only [Bool.and_eq_true, env_types, Inox.Bridge.resolve_all_empty hO,
      Inox.Bridge.resolve_empty hO] at h
    refine ⟨?_, h.1.2, h.2.1.1, h.2.1.2, h.2.2⟩
    simp only [FnTyping.ParamsAre, env_types, Inox.Bridge.resolve_all_empty hO, erase_all_erase_all]
    have e := by classical exact of_decide_eq_true h.1.1
    simpa only [Inox.Bridge.resolve_all_empty hO] using e
  | _ => simp at h

section
variable (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hR : O.Respects)
  {plain : Ty → Prop} (hK : Keeps O P plain) (hSo : S.Ok) (hF : Funs O Ps P N T0 S)
  (htot : S.totalFns = true) (hFt : Inox.AsmConverse.ftOf P = Inox.AsmConverse.ftOf Ps)
  (hs : FnTyping.SameFns Ps P)
  (ha : ∀ ks k f f', Rel O P N R E T0 S (.fn ks k) f f' →
    FnTyping.ApplyAlike O Ps P
      (fun vs vs' => Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs'))
      (Rel O P N R E T0 S k) f f')
include hB hR hK hSo hF htot hFt hs ha

/-- The functions of a type with refinements have encodings where its results do. -/
theorem fn_refEnc {ts ts' : List Ty} {u u' : Ty} {ks : List Kind} {k : Kind}
    (h : FnEnc O Ps P N R E T0 S ts ts' u ks k) (hu : RefEnc O Ps P N R E T0 S u u' k) :
    RefEnc O Ps P N R E T0 S (.FunctionType ts u) (.FunctionType ts' u') (.fn ks k) := by
  have hO := hB.sound
  have hT := hB.typing
  have ee : erase (.FunctionType ts u) = .FunctionType (erase_all ts) (erase u) := by simp only [erase]
  have e0 : erase (.FunctionType ts' u') = encTy N (erase (.FunctionType ts u)) := by
    rw [ee, encTy]; simp only [erase, h.erased, hu.erased]
  have pair : ∀ vars vars' f f', RelA O P N R E T0 S (erase (.FunctionType ts u)) (.fn ks k) f f' →
      O.has_type Ps (.Env [] vars) f (.FunctionType ts u) = true →
        O.has_type P (.Env [] vars') f' (.FunctionType ts' u') = true := by
    intro vars vars' f f' hr hf
    obtain ⟨hps, hfn, hterm, hcg, -⟩ := fn_parts hO hT hf
    rw [ee] at hr
    have args0 : FnTyping.BackAlike O Ps P
        (fun vs vs' => RelA O P N R E T0 S (.TupleType (erase_all ts)) (.tuple ks) (.TupleV vs) (.TupleV vs'))
        (.Env [] vars) (.Env [] vars') (erase_all ts) (encTys N (erase_all ts)) := by
      have h := h.args0 vars vars'
      rw [encTy] at h
      refine ⟨fun vs' => hT.wfc_asked (fun qa => by simp only [Oracle.rhsWith]) (h.wf (.TupleV vs')),
        fun vs' hv => ?_⟩
      obtain ⟨v, hv, hr⟩ := h.back _ ((tupleV_iff hO hT).2 hv)
      obtain ⟨vs, _, rfl, e⟩ := rel_tuple_inv hr.1.choose_spec.1 rfl
      exact ⟨vs, (tupleV_iff hO hT).1 hv, hr⟩
    have hF' : FnTyping.FnTys O Ps P
        (fun vs vs' => RelA O P N R E T0 S (.TupleType (erase_all ts)) (.tuple ks) (.TupleV vs) (.TupleV vs'))
        (RelA O P N R E T0 S (erase u) k) (.Env [] vars) (.Env [] vars') ts ts' u u' := by
      refine ⟨?_, ?_, ⟨h.argsWf vars', fun vs' hv => h.argsBack vars vars' vs' hv⟩, ⟨hu.pair vars vars'⟩⟩
      · simp only [env_types, env_vars, Inox.Bridge.resolve_all_empty hO, h.erased]
        exact args0
      · simp only [env_types, env_vars, Inox.Bridge.resolve_empty hO, hu.erased]
        exact ⟨h.res0.pair vars vars'⟩
    -- the function of the input at arguments without their refinements
    have hets : erase_all (erase_all ts) = erase_all ts := erase_all_erase_all ts
    have res : ∀ vs n x, O.has_type Ps (.Env [] []) (.TupleV vs) (.TupleType (erase_all ts)) = true →
        apply_with O O.answer Ps true n f vs = .Ok x → O.has_type Ps (.Env [] []) x (erase u) = true := by
      intro vs n x tv e
      rw [has_type_vars hO hT (by simp only [erase, hets]) Ps [] vars] at tv
      have := (Inox.Joined.fht_with hO hT hfn hT.consistentC e).1 (by
        simpa only [env_types, env_vars, Inox.Bridge.resolve_all_empty hO] using (tupleV_iff hO hT).1 tv)
      rw [has_type_vars hO hT (erase_erase u) Ps [] vars]
      simpa only [env_types, env_vars, Inox.Bridge.resolve_empty hO] using this
    have cg := congr_fwd_of hB hSo hF htot hR hFt hets h.args0 h.sameA h.sameR hr.1 hps hcg res
      (h.asm.imp id fun ⟨hft, he⟩ vs tv => terminates_at hO hT hft hterm (by
        rw [has_type_vars hO hT (by simp only [erase, he]) Ps vars [], ← he]; exact tv))
    refine hT.detC _ _ (FnTyping.fn_typed hO hT hs hF' (apply_alike_ad hR hK ha hr) ?_ cg ?_ hf)
    · obtain ⟨g', hg, hE⟩ := hr.1
      refine paramsAre_ev hO hE ?_
      obtain ⟨ps, b, tys, vs, ps', b', tys', vs', rfl, rfl, het, -⟩ := rel_fn_inv hO hg
      simp only [FnTyping.ParamsAre, env_types, Inox.Bridge.resolve_all_empty hO, hets] at hps ⊢
      rw [het, hps, h.erased]
    · simp only [env_types, Inox.Bridge.resolve_empty hO]
      rw [admitted_erase (u := encTy N (erase (.FunctionType ts u))) (by rw [← e0, erase_erase])]
      exact h.adm f f' hr.1 (by rw [ee]; exact hr.2)
  refine ⟨e0, pair, fun vars f hf => ?_⟩
  obtain ⟨-, -, -, -, had⟩ := fn_parts hO hT hf
  obtain ⟨w, f', q, hr, hc⟩ := h.fwd f (by rwa [admitted_erase (u := .FunctionType ts u) (erase_erase _)])
  exact ⟨w, f', q, hr, fun vars' => pair vars vars' w f' ⟨hr.toE, hc⟩ (by rw [← has_type_ev hT q]; exact hf)⟩

/-- **The values of the types of `RefTy` have encodings**, of what the encoder makes of the type. -/
theorem refTy_enc {pos : Ty → Kind → Prop} {pred : Kind → Id → Expr → Expr → Prop}
    {fn : List Ty → List Ty → Ty → List Kind → Kind → Prop}
    (hpos : ∀ t k, pos t k → erase t = t ∧ EncPos O Ps P N R E T0 S t k)
    (hpred : PredsFwd O Ps P N R E T0 S pred [] [])
    (hfn : ∀ ts ts' u ks k, fn ts ts' u ks k → FnEnc O Ps P N R E T0 S ts ts' u ks k)
    {T T' : Ty} {k : Kind} (h : RefTy N pos pred fn T T' k) : RefEnc O Ps P N R E T0 S T T' k := by
  have hO := hB.sound
  have hT := hB.typing
  induction h with
  | @base t k h =>
    obtain ⟨e, h⟩ := hpos t k h
    refine ⟨by rw [erase_enc], fun vars vars' v v' hr hv => h.pair vars vars' v v' (by rwa [e] at hr) hv,
      fun vars v hv => ?_⟩
    rw [has_type_vars hO hT e Ps vars []] at hv
    obtain ⟨w, v', q, t1, hr⟩ := h.below hT _ v (Nat.lt_succ_self _) hv
    exact ⟨w, v', q, hr, fun vars' => by
      rw [has_type_vars hO hT (by rw [erase_enc, e]) P vars' []]; exact t1⟩
  | @refine t t' k x p p' _ hp ih =>
    refine ⟨by simpa only [erase] using ih.erased, fun vars vars' v v' hr hv => ?_, fun vars v hv => ?_⟩
    · obtain ⟨h1, h2⟩ := (refine_iff hO hT _ _ _ _ _ _ _).1 hv
      have t1 := ih.pair vars vars' v v' (by simpa only [erase] using hr) h1
      obtain ⟨⟨w', hw, hE⟩, -⟩ := hr
      rw [← has_type_ev hT hE] at t1 ⊢
      exact (refine_iff hO hT _ _ _ _ _ _ _).2 ⟨t1, hpred _ _ _ _ hp vars vars' v w' hw h2⟩
    · obtain ⟨w, v', q, hr, t1⟩ := ih.fwd vars v ((refine_iff hO hT _ _ _ _ _ _ _).1 hv).1
      rw [has_type_ev hT q] at hv
      exact ⟨w, v', q, hr, fun vars' => (refine_iff hO hT _ _ _ _ _ _ _).2
        ⟨t1 vars', hpred _ _ _ _ hp vars vars' w v' hr ((refine_iff hO hT _ _ _ _ _ _ _).1 hv).2⟩⟩
  | fn hf _ ih => exact fn_refEnc hB hR hK hSo hF htot hFt hs ha (hfn _ _ _ _ _ hf) ih
  | @tupleCons t t' ts ts' k ks _ _ ih ihr =>
    have er := ihr.erased
    simp only [erase, encTy, Ty.TupleType.injEq] at er
    refine ⟨by simp only [erase, erase_all, encTy, encTys, ih.erased, er], fun vars vars' v v' hr hv => ?_,
      fun vars v hv => ?_⟩
    · obtain ⟨a, as, rfl, h1, h2⟩ := (tuple_cons_iff hO hT).1 hv
      obtain ⟨⟨w1, hw, hE⟩, hc⟩ := hr
      rw [← has_type_ev hT hE]
      rw [← Inox.QEquiv.admissible_ev P _ _ hE] at hc
      cases hw with
      | tupleCons r1 r2 =>
        simp only [erase, erase_all, encTy, encTys] at hc
        have c := admissible_cons hc
        exact (tuple_cons_iff hO hT).2 ⟨_, _, rfl, ih.pair vars vars' _ _ ⟨r1.toE, c.1⟩ h1,
          ihr.pair vars vars' _ _ ⟨r2.toE, by simpa only [erase, encTy] using c.2⟩ h2⟩
    · obtain ⟨a, as, rfl, h1, h2⟩ := (tuple_cons_iff hO hT).1 hv
      obtain ⟨w1, v1, q1, r1, t1⟩ := ih.fwd vars a h1
      obtain ⟨W, w1', q2, r2, t2⟩ := ihr.fwd vars _ h2
      obtain ⟨ws, vs', rfl, rfl⟩ := rel_tuple_inv r2 rfl
      obtain ⟨_, e, q2⟩ := (Inox.Equivalent.eqv_iff _ _).1 q2
      cases e
      exact ⟨.TupleV (w1 :: ws), _, Inox.Equivalent.ev_tuple
        (show equiv_values (a :: as) (w1 :: ws) = true by simp [q1, q2]), .tupleCons r1 r2,
        fun vars' => (tuple_cons_iff hO hT).2 ⟨_, _, rfl, t1 vars', t2 vars'⟩⟩

end

end Inox.Encoded
