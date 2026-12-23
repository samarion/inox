/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.FnTyAdmits
import Inox.Joined.GTCombine
import Inox.RefArgs
import Inox.RefTypes

/-!
# Quantifiers over types with refinements that hold functions

A quantifier may range over the functions of a type with refinements, such as `{x : Int | 0 ≤ x} → Int` or
`Int → {r : Int | 0 ≤ r}`, over functions that a predicate refines, and over tuples of these. The values of such a
type and those of what the encoder makes of it correspond in both directions (`refTy_det`): with what
`Inox/RefTypes.lean` says of the encodings of the values of the input, whether a value of the encoded program is
of the type is determined (`RefDet.wf`), and one that is encodes a value of the type (`RefDet.exist`).

A function with refined parameters may be of no type without the refinements. That it is of its type follows from
the typing of its encoding (`ref_fn_back`), whose values at typed arguments don't depend on the answers.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.SetOps Inox.Bags

variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id}

/-- The arguments of functions of the parameters `ts`, which may have refinements, and those of what the encoder
makes of these, `ts'`: whether those of the input are typed is determined, and those that are check
and have encodings. -/
structure ArgsDet (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (ts ts' : List Ty) (ks : List Kind) : Prop where
  wf : ∀ vars vs, O.WFC (.have_types Ps (.Env [] vars) vs ts)
  adm : ∀ vars vs, O.have_types Ps (.Env [] vars) vs ts = true →
    admissible O Ps (O.lambdas Ps) (.TupleType (erase_all ts)) (.TupleV vs) = true
  fwd : ∀ vars vars' vs, O.have_types Ps (.Env [] vars) vs ts = true → ∃ xs vs', equiv_values vs xs = true ∧
    RelE O P N R E T0 S (.tuple ks) (.TupleV xs) (.TupleV vs') ∧ O.have_types P (.Env [] vars') vs' ts' = true

/-- What the functions of the type `ts → u` and those of their encodings take to correspond in both directions,
besides what `FnEnc` says: the arguments are as `ArgsDet` says; the typing of those of the types without
refinements is determined, and of the results where bodies have no assumptions, and whether they or the results are the same doesn't depend on the answers; a result
without its refinements is typed where its encoding is; and the encoded program admits only the encodings of the
functions that the input admits. -/
structure FnDet (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (ts ts' : List Ty) (u : Ty) (ks : List Kind)
    (k : Kind) : Prop where
  fn : FnEnc O Ps P N R E T0 S ts ts' u ks k
  args : ArgsDet O Ps P N R E T0 S ts ts' ks
  res : EncAlike O Ps P N R E T0 S (erase u) k
  det : TypeDet O Ps (.TupleType (erase_all ts))
  detR : S.asms = false → TypeDet O Ps (erase u)
  ansA : SameAns O Ps P N R E T0 S (.TupleType (erase_all ts)) (.tuple ks)
  ansR : SameAns O Ps P N R E T0 S (erase u) k
  back : ∀ r r', RelE O P N R E T0 S k r r' → admissible O Ps (O.lambdas Ps) (erase u) r = true →
    O.has_type P (.Env [] []) r' (encTy N (erase u)) = true → O.has_type Ps (.Env [] []) r (erase u) = true
  enc : ∀ f', admitted O P (encTy N (erase (.FunctionType ts u))) f' = true →
    ∃ f, admitted O Ps (erase (.FunctionType ts u)) f = true ∧
      (S.asms = true → O.has_type Ps (.Env [] []) f (erase (.FunctionType ts u)) = true) ∧
      RelE O P N R E T0 S (.fn ks k) f f'

/-- The values of the type `T` of the input and those of the type `T'` of the encoded program, where the variables
`Γ` have values that relate: whether a value is of `T'` is determined, and whether one is of `T` where bodies have no
assumptions, a value of the input that checks is of `T` where its encoding is of `T'`, each value of `T'` encodes one
of `T`, and the values of the types check. -/
structure RefDet (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (Γ : List (Id × Kind)) (T T' : Ty) (k : Kind) :
    Prop where
  wf : ∀ vars vars' v', VarsRel O P N R E T0 S Γ vars vars' → O.WFC (.has_type P (.Env [] vars') v' T')
  wfS : S.asms = false → ∀ vars vars' v, VarsRel O P N R E T0 S Γ vars vars' → O.WFC (.has_type Ps (.Env [] vars) v T)
  back : ∀ vars vars' v v', VarsRel O P N R E T0 S Γ vars vars' → RelE O P N R E T0 S k v v' →
    admissible O Ps (O.lambdas Ps) (erase T) v = true → O.has_type P (.Env [] vars') v' T' = true →
      O.has_type Ps (.Env [] vars) v T = true
  exist : ∀ vars vars' v', VarsRel O P N R E T0 S Γ vars vars' → O.has_type P (.Env [] vars') v' T' = true →
    ∃ v, RelE O P N R E T0 S k v v' ∧ O.has_type Ps (.Env [] vars) v T = true
  adm : ∀ vars v, O.has_type Ps (.Env [] vars) v T = true → admissible O Ps (O.lambdas Ps) (erase T) v = true
  admP : ∀ vars' v', O.has_type P (.Env [] vars') v' T' = true →
    admissible O P (O.lambdas P) (encTy N (erase T)) v' = true

open Classical in
/-- A tuple checks where its components do. -/
theorem admissible_tuple {L : List LambdaEntry} {t : Ty} {ts : List Ty} {v : Value} {vs : List Value}
    (h : admissible O P L t v = true) (hs : admissible O P L (.TupleType ts) (.TupleV vs) = true) :
    admissible O P L (.TupleType (t :: ts)) (.TupleV (v :: vs)) = true := by
  unfold admissible at h hs ⊢
  obtain ⟨w, gt, hg⟩ := of_decide_eq_true h
  obtain ⟨ws, gt', hg'⟩ := of_decide_eq_true hs
  simp only [Bool.and_eq_true] at hg hg'
  obtain ⟨ws, rfl, hE⟩ := (Inox.Equivalent.eqv_iff _ _).1 hg'.1
  obtain ⟨g, h1, -, h2⟩ := Inox.Joined.combine_checks (O := O) (P := P) (L := L) [(t, w), (.TupleType ts, .TupleV ws)]
    (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨gt, hg.2.1, Inox.Joined.funsOk_of_ok hg.2.1, hg.2.2⟩
      · exact ⟨gt', hg'.2.1, Inox.Joined.funsOk_of_ok hg'.2.1, hg'.2.2⟩)
  have c1 := h2 (t, w) (by simp)
  have c2 := h2 (.TupleType ts, .TupleV ws) (by simp)
  simp only [erase, value_checks] at c2
  refine decide_eq_true ⟨.TupleV (w :: ws), g, ?_⟩
  simp only [Bool.and_eq_true]
  exact ⟨Inox.Equivalent.ev_tuple (show equiv_values (_ :: _) (_ :: _) = true by simp only [equiv_values, hg.1, hE, Bool.and_self]), h1, by
    simp only [erase, erase_all, value_checks, values_check, c1, c2, Bool.and_self]⟩

/-- The components of a dependent tuple are typed in turn. -/
theorem sigma_typed_cons (hO : O.Sound) (hT : O.Answered) {Q : Program} {env : Env} {v : Value} {x : Id} {A U : Ty}
    {ps : List Param} (h : O.has_type Q env v (.SigmaType (.Param x A :: ps) U) = true) :
    ∃ w ws, v = .TupleV (w :: ws) ∧ O.has_type Q env w A = true ∧
      O.has_type Q (env_bind env x w) (.TupleV ws) (.SigmaType ps U) = true := by
  rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type ..) h)] at h
  cases v <;> simp only [Bool.false_eq_true] at h
  rw [(hT.so hO).sigma_has_type _ _ _ _ _ (hT.wf (q := .sigma_has_type ..) h)] at h
  rename_i vs
  cases vs with
  | nil => simp at h
  | cons w ws =>
    simp only [Bool.and_eq_true] at h
    exact ⟨w, ws, rfl, h.1, hT.has_type_up hO (by simpa only [Oracle.rhsWith, Oracle.answer] using h.2)⟩

theorem sigma_typed_nil (hO : O.Sound) (hT : O.Answered) {Q : Program} {env : Env} {v : Value} {U : Ty}
    (h : O.has_type Q env v (.SigmaType [] U) = true) : ∃ u, v = .TupleV [u] ∧ O.has_type Q env u U = true := by
  rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type ..) h)] at h
  cases v <;> simp only [Bool.false_eq_true] at h
  rw [(hT.so hO).sigma_has_type _ _ _ _ _ (hT.wf (q := .sigma_has_type ..) h)] at h
  rename_i vs
  match vs with
  | [] => simp at h
  | [u] => exact ⟨u, rfl, h⟩
  | _ :: _ :: _ => simp at h

/-- An argument of a parameter with refinements is of the type without these. -/
theorem RefArg.typed_erase (hO : O.Sound) (hT : O.Answered) {Q : Program} {Te : Nat → Ty → Prop}
    {Γ : List (Id × Kind)} {t t' : Ty} {k : Kind} (h : RefArg S N Te Γ t t' k) :
    ∀ vars v, O.has_type Q (.Env [] vars) v t = true → O.has_type Q (.Env [] vars) v (erase t) = true := by
  have r0 := Inox.Bridge.resolve_empty hO
  induction h with
  | base he _ => intro vars v hv; rwa [he]
  | refine _ _ ih => intro vars v hv; exact ih vars v ((refine_iff hO hT _ _ _ _ _ _ _).1 hv).1
  | tupleNil => intro vars v hv; exact hv
  | tupleCons _ _ ih ihr =>
    intro vars v hv
    obtain ⟨_, _, rfl, h1, h2⟩ := (tuple_cons_iff hO hT).1 hv
    exact (tuple_cons_iff hO hT).2 ⟨_, _, rfl, ih vars _ h1, ihr vars _ h2⟩
  | bag _ _ _ ih =>
    intro vars v hv
    obtain ⟨b, xs, rfl, h1, h2, h3⟩ := (bag_typed_iff hO hT).1 hv
    refine (bag_typed_iff hO hT).2 ⟨b, xs, rfl, ?_, fun x n hm => ⟨(h2 x n hm).1, ih vars x (h2 x n hm).2⟩, h3⟩
    simp only [env_types, r0] at h1 ⊢
    rw [h1, erase_erase]
  | set _ _ _ ih =>
    intro vars v hv
    obtain ⟨b, xs, rfl, h1, h2, h3⟩ := (set_typed_iff hO hT).1 hv
    refine (set_typed_iff hO hT).2 ⟨b, xs, rfl, ?_, fun x hm => ih vars x (h2 x hm), h3⟩
    simp only [env_types, r0] at h1 ⊢
    rw [h1, erase_erase]
  | map _ _ _ _ _ ih ih' =>
    intro vars v hv
    obtain ⟨kt, vt, xs, d, rfl, h1, h1', hd, h2, h3⟩ := (map_typed_iff hO hT).1 hv
    refine (map_typed_iff hO hT).2 ⟨kt, vt, xs, d, rfl, ?_, ?_, ih' vars d hd,
      fun k w hm => ⟨ih vars k (h2 k w hm).1, ih' vars w (h2 k w hm).2⟩, h3⟩
    all_goals simp only [env_types, r0] at h1 h1' ⊢
    · rw [h1, erase_erase]
    · rw [h1', erase_erase]
  | sigmaLast _ ih =>
    intro vars v hv
    obtain ⟨u, rfl, h⟩ := sigma_typed_nil hO hT hv
    simp only [erase, erase_params, append_types]
    exact (tuple_cons_iff hO hT).2 ⟨_, _, rfl, ih vars u h, (nil_typed hO _ _ _).2.2 rfl⟩
  | @sigmaCons Γ x A A' U U' ps ps' k ks _ _ ih ihr =>
    intro vars v hv
    obtain ⟨w, ws, rfl, h1, h2⟩ := sigma_typed_cons hO hT hv
    have h2 := ihr _ _ h2
    rw [has_type_vars hO hT (erase_erase _) Q _ vars] at h2
    simp only [erase, erase_params, append_types] at h2 ⊢
    exact (tuple_cons_iff hO hT).2 ⟨_, _, rfl, ih vars w h1, h2⟩

/-- `ArgsDet` of parameters with refinements. -/
theorem argsDet_of_refArg (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok) {plainS : Ty → Prop}
    (hKS : Keeps O Ps plainS)
    (hC : Inox.CallPred.Same S.calls Ps P) {Te : Nat → Ty → Prop} (hT : TysAt O N S.quant Te T0 [] [])
    {ts ts' : List Ty} {ks : List Kind} (h : RefArg S N Te [] (.TupleType ts) (.TupleType ts') (.tuple ks))
    (hpl : plainS (.TupleType (erase_all ts))) : ArgsDet O Ps P N R E T0 S ts ts' ks := by
  have hO := hB.sound
  have hTP := hB.typing
  obtain ⟨a1, -, -⟩ := refArg_alike hB hSo hC hTP hT h
  refine ⟨fun vars vs => ?_, fun vars vs hv => ?_, fun vars vars' vs hv => ?_⟩
  · exact hTP.wfc_asked (fun qa => by simp only [Oracle.rhsWith]) (hTP.wfc (a1.wfS vars (.TupleV vs)))
  · have := h.typed_erase hO hTP vars _ ((tupleV_iff hO hTP).2 hv)
    simp only [erase] at this
    exact hKS.typed _ (by simp only [erase, erase_all_erase_all]) hpl _ _ this
  · obtain ⟨v', tv, hr⟩ := a1.fwd vars vars' _ ((tupleV_iff hO hTP).2 hv)
    obtain ⟨_, vs', e, rfl⟩ := rel_tuple_inv hr rfl
    cases e
    exact ⟨vs, vs', by simpa only [equiv_value] using Inox.Equivalent.eqv_refl (.TupleV vs), hr.toE, (tupleV_iff hO hTP).1 tv⟩

/-- `ArgsDet` of parameters without refinements, whose typing is determined. -/
theorem argsDet_of_alike (hO : O.Sound) (hT : O.Answered) {plainS : Ty → Prop} (hKS : Keeps O Ps plainS) {ts : List Ty} {ks : List Kind} (he : erase_all ts = ts)
    (h : EncAlike O Ps P N R E T0 S (.TupleType ts) (.tuple ks)) (hd : TypeDet O Ps (.TupleType ts))
    (hpl : plainS (.TupleType ts)) : ArgsDet O Ps P N R E T0 S ts (encTys N ts) ks := by
  have e1 : erase (.TupleType ts) = .TupleType ts := by simp only [erase, he]
  refine ⟨fun vars vs => ?_, fun vars vs hv => ?_, fun vars vars' vs hv => ?_⟩
  · exact hT.wfc_asked (fun qa => by simp only [Oracle.rhsWith]) (wfc_vars hO hT e1 Ps [] vars _ (hd (.TupleV vs)))
  · rw [he]
    exact hKS.typed _ e1 hpl _ _ ((tupleV_iff hO hT).2 hv)
  · obtain ⟨w, v', hvw, hr⟩ := (h vars vars').fwd _ ((tupleV_iff hO hT).2 hv)
    obtain ⟨xs, rfl, hvs⟩ := (Inox.Equivalent.eqv_iff _ _).1 hvw
    have tw := (tupleV_iff hO hT).2 hv
    rw [has_type_ev hT hvw] at tw
    have tv := (h vars vars').pair _ _ hr tw
    obtain ⟨_, vs', rfl, -, -⟩ := relE_of_tuple hr.1
    simp only [encTy] at tv
    exact ⟨xs, vs', hvs, hr.1, (tupleV_iff hO hT).1 tv⟩

/-- Whether a value is of a type of tuples is determined where it is for the components. -/
theorem wfc_tupleType (hT : O.Answered) {Q : Program} {env : Env} {t : Ty} {ts : List Ty}
    (h : ∀ v, O.WFC (.has_type Q env v t)) (hr : ∀ v, O.WFC (.has_type Q env v (.TupleType ts))) (v : Value) :
    O.WFC (.has_type Q env v (.TupleType (t :: ts))) := by
  cases v with
  | TupleV vs =>
    refine wfc_of hT fun qa1 qa2 h1 h2 e => ?_
    simp only [Oracle.rhsWith] at e ⊢
    suffices w : O.WFC (.have_types Q env vs (t :: ts)) by
      rw [wfc_answer hT h1 w] at e
      rwa [wfc_answer hT h2 w]
    cases vs with
    | nil => exact Oracle.WFC.leaf fun _ _ => by simp only [Oracle.rhsWith]
    | cons v vs =>
      have w1 := h v
      have w := hT.wfc_asked (r := .have_types Q env vs ts) (fun qa => by simp only [Oracle.rhsWith]) (hr (.TupleV vs))
      refine wfc_of hT fun qa1 qa2 h1 h2 e => ?_
      simp only [Oracle.rhsWith] at e ⊢
      rw [wfc_answer hT h1 w1, wfc_answer hT h1 w] at e
      rwa [wfc_answer hT h2 w1, wfc_answer hT h2 w]
  | _ => exact Oracle.WFC.leaf fun _ _ => by simp only [Oracle.rhsWith]

/-- Typed arguments of the encoding encode typed arguments of the input. -/
theorem RefDet.args_back (hO : O.Sound) (hT : O.Answered) {ts ts' : List Ty} {ks : List Kind}
    (h : RefDet O Ps P N R E T0 S [] (.TupleType ts) (.TupleType ts') (.tuple ks)) (vars vars' : List Binding)
    (vs' : List Value) (hv : O.have_types P (.Env [] vars') vs' ts' = true) :
    ∃ vs, O.have_types Ps (.Env [] vars) vs ts = true ∧
      RelA O P N R E T0 S (.TupleType (erase_all ts)) (.tuple ks) (.TupleV vs) (.TupleV vs') := by
  have tv := (tupleV_iff hO hT).2 hv
  obtain ⟨v, hr, t⟩ := h.exist vars vars' _ (varsRel_nil _ _) tv
  obtain ⟨vs, _, rfl, -⟩ := rel_tuple_inv hr.choose_spec.1 rfl
  have := h.admP vars' _ tv
  simp only [erase] at this
  exact ⟨vs, (tupleV_iff hO hT).1 t, hr, this⟩

/-- `ArgsDet` of parameters of the types of `RefDet`, where bodies have no assumptions. -/
theorem argsDet_of_refDet (hO : O.Sound) (hT : O.Answered) (hA : S.asms = false) {ts ts' : List Ty} {ks : List Kind}
    (hE : RefEnc O Ps P N R E T0 S [] (.TupleType ts) (.TupleType ts') (.tuple ks))
    (hD : RefDet O Ps P N R E T0 S [] (.TupleType ts) (.TupleType ts') (.tuple ks)) :
    ArgsDet O Ps P N R E T0 S ts ts' ks := by
  refine ⟨fun vars vs => ?_, fun vars vs hv => ?_, fun vars vars' vs hv => ?_⟩
  · exact hT.wfc_asked (fun qa => by simp only [Oracle.rhsWith]) (hD.wfS hA vars vars (.TupleV vs) (varsRel_nil _ _))
  · have := hD.adm vars _ ((tupleV_iff hO hT).2 hv)
    simpa only [erase] using this
  · obtain ⟨w, v', hvw, hr, ht⟩ := hE.fwd vars _ ((tupleV_iff hO hT).2 hv)
    obtain ⟨xs, rfl, hvs⟩ := (Inox.Equivalent.eqv_iff _ _).1 hvw
    obtain ⟨_, vs', e, rfl⟩ := rel_tuple_inv hr rfl
    cases e
    exact ⟨xs, vs', hvs, hr.toE, (tupleV_iff hO hT).1 (ht vars' (varsRel_nil _ _))⟩

/-- Where the functions of a program terminate at typed arguments, their values there don't depend on the
answers. -/
theorem terminates_values (hO : O.Sound) (hT : O.Answered) {Q : Program}
    (hft : Inox.AsmConverse.ftOf Q = .TotalFunctions) {env : Env} {f : Value} {ts : List Ty}
    (h : O.function_terminates Q env f ts = true) {vs : List Value} (tv : O.have_types Q env vs ts = true)
    {qa1 qa2 : Question → Bool} (h1 : O.ConsistentC qa1) (h2 : O.ConsistentC qa2) {n : Int} {x : Value}
    (e : apply_with O qa1 Q true n f vs = .Ok x) :
    ∃ m, ∀ l, m ≤ l → apply_with O qa2 Q true l f vs = .Ok x := by
  have c := (hT.det hO (q := .function_terminates Q env f ts) h).rhs h2
  have av := h2.2 _ _ (hT.det_have_types hO tv)
  obtain ⟨_, _, _, _, _, ft⟩ := Q
  simp only [Inox.AsmConverse.ftOf] at hft
  subst hft
  simp only [Oracle.rhsWith, decide_eq_true_eq] at c
  have c := c vs
  rw [av] at c
  simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at c
  obtain ⟨m, y, ey⟩ := c
  have e1 := (Inox.BridgeWith.apply_mono_all hO (Int.le_max_left n m) _ vs).ok (h1.apply_hopeful e)
  have e2 := (Inox.BridgeWith.apply_mono_all hO (Int.le_max_right n m) _ vs).ok (h2.apply_hopeful ey)
  rw [e1] at e2
  cases e2
  exact ⟨m, fun l hl => (Inox.BridgeWith.apply_mono_all hO hl _ vs).ok ey⟩

/-- The results of a function of a type with refinements are typed without these at arguments typed without
them. -/
theorem fht_erased (hO : O.Sound) (hT : O.Answered) {Q : Program} {vars : List Binding} {f : Value} {ts : List Ty}
    {u : Ty} (hdet : TypeDet O Q (.TupleType (erase_all ts)))
    (h : O.function_has_type Q (.Env [] vars) f ts u = true) :
    O.function_has_type Q (.Env [] []) f (erase_all ts) (erase u) = true := by
  have hets : erase (.TupleType (erase_all ts)) = .TupleType (erase_all ts) := by
    simp only [erase, erase_all_erase_all]
  refine hT.detC (.function_has_type Q (.Env [] []) f (erase_all ts) (erase u)) true (hT.step fun qa hqa => ?_)
  simp only [Oracle.rhsWith, decide_eq_true_eq]
  simp only [env_types, env_vars, Inox.Bridge.resolve_all_empty hO, Inox.Bridge.resolve_empty hO,
    erase_all_erase_all, erase_erase]
  intro vs n r
  by_cases e : apply_with O qa Q true n f vs = .Ok r
  · have w : qa (.have_types Q (.Env [] []) vs (erase_all ts)) =
        O.answer (.have_types Q (.Env [] []) vs (erase_all ts)) :=
      wfc_answer hT hqa (hT.wfc_asked (fun qa => by simp only [Oracle.rhsWith]) (hdet (.TupleV vs)))
    rw [w]
    cases tv : O.answer (.have_types Q (.Env [] []) vs (erase_all ts)) with
    | false => simp
    | true =>
      have tv := (tupleV_iff hO hT).2 tv
      rw [has_type_vars hO hT hets Q [] vars] at tv
      have t := (Inox.Joined.fht_with hO hT h hqa e).1 (by
        simpa only [env_types, env_vars, Inox.Bridge.resolve_all_empty hO] using (tupleV_iff hO hT).1 tv)
      simp only [env_types, env_vars, Inox.Bridge.resolve_empty hO] at t
      rw [has_type_vars hO hT (erase_erase u) Q vars []] at t
      simp [e, hqa.2 _ _ (hT.det hO (q := .has_type ..) t)]
  · simp [e]

section
variable (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hR : O.Respects)
  (hSo : S.Ok) (hF : Funs O Ps P N T0 S)
  (htot : S.totalFns = true) (hFt : Inox.AsmConverse.ftOf P = Inox.AsmConverse.ftOf Ps)
  (hs : FnTyping.SameFns Ps P)
include hB hR hSo hF htot hFt hs

/-- **A function of the input is of a type of functions with refinements where its encoding is of what the encoder
makes of it**, where it checks at the type without them: `fn_back` for these types. -/
theorem ref_fn_back {plainS : Ty → Prop} (hKS : Keeps O Ps plainS)
    (hAd : ∀ t ps b e, admissible O Ps (O.lambdas Ps) t (.ClosureV ps b e) = true →
      admitted O Ps t (.ClosureV ps b e) = true)
    {Γ : List (Id × Kind)} {ts ts' : List Ty} {u u' : Ty} {ks : List Kind} {k : Kind}
    (h : FnDet O Ps P N R E T0 S ts ts' u ks k) (hpl : plainS (.TupleType (erase_all ts)))
    (hue : erase u' = encTy N (erase u)) (hu : RefDet O Ps P N R E T0 S Γ u u' k)
    {vars vars' : List Binding} (hΓ : VarsRel O P N R E T0 S Γ vars vars') {f f' : Value}
    (hf : RelE O P N R E T0 S (.fn ks k) f f')
    (hc : admissible O Ps (O.lambdas Ps) (erase (.FunctionType ts u)) f = true)
    (hv : O.has_type P (.Env [] vars') f' (.FunctionType ts' u') = true) :
    O.has_type Ps (.Env [] vars) f (.FunctionType ts u) = true := by
  have hO := hB.sound
  have hT := hB.typing
  have r0 := Inox.Bridge.resolve_empty hO
  have ra0 := Inox.Bridge.resolve_all_empty hO
  have hets : erase_all (erase_all ts) = erase_all ts := erase_all_erase_all ts
  have hetu : erase (.TupleType (erase_all ts)) = .TupleType (erase_all ts) := by simp only [erase, hets]
  obtain ⟨-, h1, h2, cg, -⟩ := fn_parts hO hT hv
  simp only [erase] at hc
  have cl := closure_params hO hets hf hc
  let RA := fun vs vs' => (∃ xs, equiv_values vs xs = true ∧
    RelE O P N R E T0 S (.tuple ks) (.TupleV xs) (.TupleV vs')) ∧
    admissible O Ps (O.lambdas Ps) (.TupleType (erase_all ts)) (.TupleV vs) = true
  let RR := fun r r' => (∃ y, equiv_value r y = true ∧ RelE O P N R E T0 S k y r') ∧
    admissible O Ps (O.lambdas Ps) (erase u) r = true
  -- the arguments and results without their refinements, and with them
  have args0 : FnTyping.FwdAlike O Ps P RA (.Env [] vars) (.Env [] vars') (erase_all ts)
      (encTys N (erase_all ts)) := by
    refine ⟨fun vs => hT.wfc_asked (q := .has_type Ps (.Env [] vars) (.TupleV vs) (.TupleType (erase_all ts)))
      (fun qa => by simp only [Oracle.rhsWith]) (wfc_vars hO hT hetu Ps [] vars _ (h.det _)), fun vs hv => ?_⟩
    have tv := (tupleV_iff hO hT).2 hv
    have al := h.fn.args0 vars vars'
    rw [encTy] at al
    obtain ⟨w, v', hvw, hr⟩ := al.fwd _ tv
    obtain ⟨xs, rfl, hvs⟩ := (Inox.Equivalent.eqv_iff _ _).1 hvw
    have tw : O.has_type Ps (.Env [] vars) (.TupleV xs) (.TupleType (erase_all ts)) = true := by
      rw [← has_type_ev hT hvw]; exact tv
    have tv' := al.pair _ _ hr tw
    obtain ⟨ws', vs', rfl, hr', hve⟩ := relE_of_tuple hr.1
    exact ⟨vs', (tupleV_iff hO hT).1 tv', ⟨xs, hvs, hr.1⟩, hKS.typed _ hetu hpl _ _ tv⟩
  have args : FnTyping.FwdAlike O Ps P RA (.Env [] vars) (.Env [] vars') ts ts' := by
    refine ⟨h.args.wf vars, fun vs hv => ?_⟩
    obtain ⟨xs, vs', hvs, hr, tv'⟩ := h.args.fwd vars vars' vs hv
    exact ⟨vs', tv', ⟨xs, hvs, hr⟩, h.args.adm vars vs hv⟩
  have res0 : FnTyping.PairBack O Ps P RR (.Env [] vars) (.Env [] vars') (erase u) (encTy N (erase u)) := by
    rintro r r' ⟨⟨y, hy, hr⟩, ha⟩ hv
    rw [has_type_ev hT hy, has_type_vars hO hT (erase_erase u) Ps vars []]
    rw [Inox.QEquiv.admissible_ev Ps _ _ hy] at ha
    rw [has_type_vars hO hT (by rw [erase_enc, erase_erase]) P vars' []] at hv
    exact h.back y r' hr ha hv
  have res : FnTyping.PairBack O Ps P RR (.Env [] vars) (.Env [] vars') u u' := by
    rintro r r' ⟨⟨y, hy, hr⟩, ha⟩ hv
    rw [has_type_ev hT hy]
    rw [Inox.QEquiv.admissible_ev Ps _ _ hy] at ha
    exact hu.back vars vars' y r' hΓ hr ha hv
  have hb0 := applyBack_ev hT hR (fun _ _ _ _ h => applyBack_base hB hSo hF hR hFt htot h) hf
  have hb : FnTyping.ApplyBack O Ps P RA RR f f' := by
    refine ⟨fun vs vs' hv n r e => ?_, fun vs vs' hv n r' e => ?_⟩
    · obtain ⟨⟨xs, hvs, hr⟩, ha⟩ := hv
      obtain ⟨y, e1, hy⟩ := (Inox.QEquiv.apply_rr' hR hT.hopeful_consistentC.1 (P := Ps) (gd := true)
        (Inox.Equivalent.eqv_refl f) hvs n).ok e
      obtain ⟨m, r', e2, hr⟩ := hb0.hope _ _ hr n y e1
      exact ⟨m, r', e2, ⟨y, hy, hr⟩, hKS.apply _ _ _ _ hc ha _ _ _ e⟩
    · obtain ⟨⟨xs, hvs, hr⟩, ha⟩ := hv
      obtain ⟨m, r, e1⟩ := hb0.doubt _ _ hr n r' e
      obtain ⟨y, e2, -⟩ := (Inox.QEquiv.apply_rr' hR hT.doubtful_consistentC.1 (P := Ps) (gd := true)
        (Inox.Equivalent.eqv_refl f) (Inox.Equivalent.values_symm' hvs) m).ok e1
      exact ⟨m, y, e2⟩
  have hE : FnTyping.FnTysBack O Ps P RA RR (.Env [] vars) (.Env [] vars') ts ts' u u' := by
    refine ⟨?_, ?_, args, res⟩
    · simpa only [env_types, env_vars, ra0, h.fn.erased] using args0
    · simpa only [env_types, env_vars, r0, hue] using res0
  have t1 : O.function_has_type Ps (.Env [] vars) f ts u = true :=
    hT.detC _ _ (FnTyping.function_typed_back hO hT hE hb h1)
  have t2 : O.function_terminates Ps (.Env [] vars) f ts = true :=
    hT.detC _ _ (FnTyping.function_total_back hO hT hs args hb h2)
  have hA : S.asms = false ∨ Inox.AsmConverse.ftOf Ps = .TotalFunctions ∧
      O.function_terminates Ps (.Env [] []) f (erase_all ts) = true := by
    refine h.fn.asm.imp id fun ⟨hft, he⟩ => ⟨hft, ?_⟩
    rw [he]
    refine hT.detC (.function_terminates Ps (.Env [] []) f ts) true (hT.step fun qa hqa => ?_)
    have wf0 := fun vs => wfc_answer hT hqa (h.args.wf [] vs)
    have val := fun vs (tv : O.have_types Ps (.Env [] []) vs ts = true) n x
      (e : apply_with O O.answer Ps true n f vs = .Ok x) => terminates_values hO hT hft t2
      (vs := vs) (by
        have tv := (tupleV_iff hO hT).2 tv
        rw [has_type_vars hO hT (by simp only [erase, he]) Ps [] vars] at tv
        exact (tupleV_iff hO hT).1 tv) hT.consistentC hqa e
    have ex := fun vs (tv : O.have_types Ps (.Env [] []) vs ts = true) => terminates_at hO hT hft (f := f)
      (vars := vars) (ts := ts) (vs := vs) t2 (by
        rw [has_type_vars hO hT (by simp only [erase, he]) Ps vars []]
        exact (tupleV_iff hO hT).2 tv)
    clear hE hb res res0 args args0 hb0 cl hv hf hΓ hu h t1 t2 hR hF hFt hs hB hKS hAd
    obtain ⟨_, _, _, _, _, ft⟩ := Ps
    simp only [Inox.AsmConverse.ftOf] at hft
    subst hft
    simp only [Oracle.rhsWith, decide_eq_true_eq]
    intro vs
    rw [wf0]
    cases tv : O.answer (.have_types _ (.Env [] []) vs ts) with
    | false => rfl
    | true =>
      obtain ⟨n, x, e⟩ := ex vs tv
      obtain ⟨m, e⟩ := val vs tv n x e
      simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]
      exact ⟨m, x, e m (Int.le_refl m)⟩
  refine FnTyping.fn_typed_back hO hT hs hE hb ?_ ?_ h1 h2
    (congr_back hB hSo hF htot hR hFt hets h.fn.args0 h.det h.fn.sameA h.ansA h.fn.sameR h.ansR hf cl hA
      (fht_erased hO hT h.det t1) cg)
  · obtain ⟨_, hr0, -⟩ := hf
    obtain ⟨_, _, _, _, _, _, _, _, rfl, -, -, -⟩ := rel_fn_inv hO hr0
    simpa only [FnTyping.ParamsAre, env_types, ra0, hets] using cl
  · rw [env_types, r0, admitted_erase (u := .FunctionType (erase_all ts) (erase u))
      (by simp only [erase, hets, erase_erase])]
    obtain ⟨_, hr0, -⟩ := hf
    obtain ⟨_, _, _, _, _, _, _, _, rfl, -, -, -⟩ := rel_fn_inv hO hr0
    exact hAd _ _ _ _ hc

/-- **Whether a function of the encoded program is of what the encoder makes of a type of functions with refinements
is determined**, and such a function encodes one of the type. -/
theorem fn_refDet {plainS : Ty → Prop} (hKS : Keeps O Ps plainS)
    (hAd : ∀ t ps b e, admissible O Ps (O.lambdas Ps) t (.ClosureV ps b e) = true →
      admitted O Ps t (.ClosureV ps b e) = true)
    {Γ : List (Id × Kind)} {ts ts' : List Ty} {u u' : Ty} {ks : List Kind} {k : Kind}
    (h : FnDet O Ps P N R E T0 S ts ts' u ks k) (hpl : plainS (.TupleType (erase_all ts)))
    (hue : RefEnc O Ps P N R E T0 S Γ u u' k) (hu : RefDet O Ps P N R E T0 S Γ u u' k) :
    RefDet O Ps P N R E T0 S Γ (.FunctionType ts u) (.FunctionType ts' u') (.fn ks k) := by
  have hO := hB.sound
  have hT := hB.typing
  have r0 := Inox.Bridge.resolve_empty hO
  have e0 : erase (.FunctionType ts' u') = encTy N (erase (.FunctionType ts u)) := by
    simp only [erase, encTy, h.fn.erased, hue.erased]
  have back := fun vars vars' f f' hΓ hf hc hv =>
    ref_fn_back hB hR hSo hF htot hFt hs hKS hAd h hpl hue.erased hu (vars := vars) (vars' := vars') hΓ (f := f)
      (f' := f') hf hc hv
  refine ⟨fun vars vars' f' hΓ => ?_, fun hA vars vars' f hΓ => ?_, back, fun vars vars' f' hΓ hv => ?_,
    fun vars f hv => ?_, fun vars' f' hv => ?_⟩
  · cases had : admitted O P (.FunctionType ts' u') f' with
    | false =>
      refine Oracle.WFC.leaf fun qa qa' => ?_
      cases f' <;> simp only [Oracle.rhsWith, env_types, r0, had, Bool.and_false]
    | true =>
      rw [admitted_erase (u := encTy N (erase (.FunctionType ts u))) (by rw [← e0, erase_erase])] at had
      obtain ⟨f, -, hasm, hf⟩ := h.enc f' had
      have al := h.fn.args0 [] []
      have alu := h.res [] []
      -- typed values of the encoded program are the same whatever the answers
      have same : ∀ {t k}, EncAlike O Ps P N R E T0 S t k → SameTy O Ps P N R E T0 S t k → ∀ v w,
          O.has_type P (.Env [] []) v (encTy N t) = true → O.has_type P (.Env [] []) w (encTy N t) = true → ∀ qa,
          O.ConsistentC qa → ∀ d, same_upto_with O qa P d v w = same_upto_with O O.answer P d v w := by
        intro t k h hs v w hv hw qa hqa d
        obtain ⟨a, ha, ⟨a', ra, ea⟩, -⟩ := (h [] []).back _ hv
        obtain ⟨b, hb, ⟨b', rb, eb⟩, -⟩ := (h [] []).back _ hw
        have := (hs _ _ _ _ ra rb ha hb).ev hO hR ea eb
        rw [← this qa hqa d, ← this _ hT.consistentC d]
      have s1 := same h.fn.args0 h.fn.sameA
      have s2 := same h.res h.fn.sameR
      simp only [encTy] at al s1
      refine closure_typeDet_ref hO hT (by rw [h.fn.erased]; exact al.wf) (by rw [hue.erased]; exact alu.wf)
        (h.fn.argsWf vars') (fun v => hu.wf vars vars' v hΓ) ?_ (by rw [h.fn.erased]; exact s1)
        (by rw [hue.erased]; exact s2)
      intro vs' hv qa1 qa2 h1 h2 n x e
      -- the arguments encode ones of the input
      have hv : ∃ vs, RelE O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') ∧ (S.asms = true →
          O.has_type Ps (.Env [] []) (.TupleV vs) (.TupleType (erase_all ts)) = true) := by
        rcases hv with hv | hv
        · rw [h.fn.erased] at hv
          obtain ⟨v, tv, hr, -⟩ := al.back _ hv
          obtain ⟨vs, _, rfl, -⟩ := rel_tuple_inv hr.choose_spec.1 rfl
          exact ⟨vs, hr, fun _ => tv⟩
        · obtain ⟨vs, tv, hr⟩ := h.fn.argsBack [] vars' vs' hv
          refine ⟨vs, hr.1, fun ha => ?_⟩
          rw [(h.fn.asm.resolve_left (by simp [ha])).2]
          exact (tupleV_iff hO hT).2 tv
      obtain ⟨vs, hr, tv⟩ := hv
      cases hasm' : S.asms with
      | false => exact enc_values hB hSo hF htot hR hFt hasm' hf hr h1 h2 e
      | true =>
        obtain ⟨hft, he⟩ := h.fn.asm.resolve_left (by simp [hasm'])
        have tf := hasm hasm'
        simp only [erase] at tf
        obtain ⟨-, -, tm, -, -⟩ := fn_parts hO hT tf
        obtain ⟨n0, x0, e0⟩ := terminates_at hO hT hft tm (tv hasm')
        obtain ⟨g', hg, hfe⟩ := hf
        obtain ⟨_, ws', e1, hr', hve⟩ := relE_of_tuple hr
        cases e1
        obtain ⟨m2, _, x2, -, -, e2⟩ := apply_fwdE hB hSo hF htot hR hFt hg hfe hr' hve h2 e0
        have f1 := (Inox.BridgeWith.apply_mono_all hO (Int.le_max_left n m2) _ vs').ok (h1.apply_hopeful e)
        have f2 := h2.apply_hopeful (e2 _ (Int.le_max_right n m2))
        rw [f1] at f2
        cases f2
        exact ⟨m2, e2⟩
  · cases had : admitted O Ps (.FunctionType ts u) f with
    | false =>
      refine Oracle.WFC.leaf fun qa qa' => ?_
      cases f <;> simp only [Oracle.rhsWith, env_types, r0, had, Bool.and_false]
    | true =>
      rw [admitted_erase (u := erase (.FunctionType ts u)) (erase_erase _).symm] at had
      obtain ⟨g, f', hfg, hr, -⟩ := h.fn.fwd f had
      refine wfc_sq hT (QEquiv.sq_equivalence.symm (sq_ev hfg Ps _ _)) ?_
      -- typed values of the input are the same whatever the answers
      have same : ∀ {t k}, EncAlike O Ps P N R E T0 S t k → SameAns O Ps P N R E T0 S t k → ∀ v w,
          O.has_type Ps (.Env [] []) v t = true → O.has_type Ps (.Env [] []) w t = true → ∀ qa,
          O.ConsistentC qa → ∀ d, same_upto_with O qa Ps d v w = same_upto_with O O.answer Ps d v w := by
        intro t k h hs v w hv hw qa hqa d
        obtain ⟨a, a', ea, ⟨a1, ra, -⟩, -⟩ := (h [] []).fwd _ hv
        obtain ⟨b, b', eb, ⟨b1, rb, -⟩, -⟩ := (h [] []).fwd _ hw
        rw [has_type_ev hT ea] at hv
        rw [has_type_ev hT eb] at hw
        rw [Inox.QEquiv.same_upto_ev hR hqa.1 hO.toSoundRest d ea eb,
          Inox.QEquiv.same_upto_ev hR hT.consistentC.1 hO.toSoundRest d ea eb, hs d _ _ _ _ ra rb hv hw qa hqa]
      refine closure_typeDet_ref hO hT h.det (h.detR hA) (h.args.wf vars) (fun v => hu.wfS hA vars vars' v hΓ) ?_
        (same h.fn.args0 h.ansA) (same h.res h.ansR)
      intro vs hv qa1 qa2 h1 h2 n x e
      have hv : ∃ xs vs', equiv_values vs xs = true ∧
          RelE O P N R E T0 S (.tuple ks) (.TupleV xs) (.TupleV vs') := by
        rcases hv with hv | hv
        · obtain ⟨w, v', hvw, hr⟩ := (h.fn.args0 [] []).fwd _ hv
          obtain ⟨xs, rfl, hvs⟩ := (Inox.Equivalent.eqv_iff _ _).1 hvw
          obtain ⟨_, vs', rfl, -, -⟩ := relE_of_tuple hr.1
          exact ⟨xs, vs', hvs, hr.1⟩
        · obtain ⟨xs, vs', h1, h2, -⟩ := h.args.fwd vars vars' vs hv
          exact ⟨xs, vs', h1, h2⟩
      obtain ⟨xs, vs', hvs, hr'⟩ := hv
      exact inp_values hB hSo hF htot hR hFt hA hr.toE hvs hr' h1 h2 e
  · have := FnTyping.typed_admitted hO hT hv
    rw [env_types, r0, admitted_erase (u := encTy N (erase (.FunctionType ts u))) (by rw [← e0, erase_erase])] at this
    obtain ⟨f, h1, -, hf⟩ := h.enc f' this
    exact ⟨f, hf, back vars vars' f f' hΓ hf (admissible_of_admitted h1) hv⟩
  · have := FnTyping.typed_admitted hO hT hv
    rw [env_types, r0, admitted_erase (u := erase (.FunctionType ts u)) (erase_erase _).symm] at this
    exact admissible_of_admitted this
  · have := FnTyping.typed_admitted hO hT hv
    rw [env_types, r0, admitted_erase (u := encTy N (erase (.FunctionType ts u))) (by rw [← e0, erase_erase])] at this
    exact admissible_of_admitted this

/-- **The values of the types of `RefTy` and those of what the encoder makes of these correspond**, where the
variables in scope have values that relate. -/
theorem refTy_det {plain plainS : Ty → Prop} (hK : Keeps O P plain) (hKS : Keeps O Ps plainS)
    (hAd : ∀ t ps b e, admissible O Ps (O.lambdas Ps) t (.ClosureV ps b e) = true →
      admitted O Ps t (.ClosureV ps b e) = true)
    {pos : Ty → Kind → Prop} {pred : List (Id × Kind) → Kind → Id → Expr → Expr → Prop}
    {fn : List Ty → List Ty → Ty → List Kind → Kind → Prop}
    (henc : ∀ Γ T T' k, RefTy N pos pred fn (fun _ _ _ _ _ => False) Γ T T' k → RefEnc O Ps P N R E T0 S Γ T T' k)
    (hpos : ∀ t k, pos t k → erase t = t ∧ EncAlike O Ps P N R E T0 S t k ∧
      ∀ r r', RelE O P N R E T0 S k r r' → admissible O Ps (O.lambdas Ps) t r = true →
        O.has_type P (.Env [] []) r' (encTy N t) = true → O.has_type Ps (.Env [] []) r t = true)
    (hposD : ∀ t k, pos t k → (S.asms = false → TypeDet O Ps t) ∧ plainS t ∧ plain (encTy N t))
    (hpred : ∀ Γ k x p p', pred Γ k x p p' → ∀ vars vars' v v', VarsRel O P N R E T0 S Γ vars vars' →
      Rel O P N R E T0 S k v v' → O.WFC (.holds Ps (.Env [] (.Binding x v :: vars)) p) ∧
        O.WFC (.holds P (.Env [] (.Binding x v' :: vars')) p') ∧
        O.holds Ps (.Env [] (.Binding x v :: vars)) p = O.holds P (.Env [] (.Binding x v' :: vars')) p')
    (hfn : ∀ ts ts' u ks k, fn ts ts' u ks k → FnDet O Ps P N R E T0 S ts ts' u ks k ∧
      plainS (.TupleType (erase_all ts)))
    {Γ : List (Id × Kind)} {T T' : Ty} {k : Kind} (h : RefTy N pos pred fn (fun _ _ _ _ _ => False) Γ T T' k) :
    RefDet O Ps P N R E T0 S Γ T T' k := by
  have hO := hB.sound
  have hT := hB.typing
  induction h with
  | @base Γ t k h =>
    obtain ⟨hd, hpS, hp⟩ := hposD t k h
    obtain ⟨e, h, hb⟩ := hpos t k h
    refine ⟨fun vars vars' v' _ => (h vars vars').wf v', fun hA vars _ v _ => wfc_vars hO hT e Ps [] vars v (hd hA v),
      fun vars vars' v v' _ hr hc hv => ?_, fun vars vars' v' _ hv => ?_,
      fun vars v hv => by rw [e]; exact hKS.typed t e hpS vars v hv,
      fun vars' v' hv => by rw [e]; exact hK.typed _ (by rw [erase_enc, e]) hp vars' v' hv⟩
    · rw [has_type_vars hO hT e Ps vars []]
      rw [has_type_vars hO hT (by rw [erase_enc, e]) P vars' []] at hv
      rw [e] at hc
      exact hb v v' hr hc hv
    · obtain ⟨v, t1, hr⟩ := (h vars vars').back v' hv
      exact ⟨v, hr.1, t1⟩
  | @refine Γ t t' k x p p' hr0 hp ih =>
    -- the predicates have the same truth on values that relate
    have hpE : ∀ vars vars' v v', VarsRel O P N R E T0 S Γ vars vars' → RelE O P N R E T0 S k v v' →
        O.WFC (.holds P (.Env [] (.Binding x v' :: vars')) p') ∧
          O.holds Ps (.Env [] (.Binding x v :: vars)) p = O.holds P (.Env [] (.Binding x v' :: vars')) p' := by
      intro vars vars' v v' hΓ ⟨w, hr, hE⟩
      obtain ⟨-, h1, h2⟩ := hpred _ _ _ _ _ hp vars vars' v w hΓ hr
      have ee := envEV_cons (envEV_refl vars') x hE
      refine ⟨?_, h2.trans (holds_envEV hT ee P p')⟩
      obtain ⟨ps, hps, hd⟩ := Inox.Equivalent.refl_expr (Inox.Equivalent.TEq.self [])
        Inox.Equivalent.Diag.nil p'
      exact wfc_sq hT (.inr (.step (.holds ⟨[], [], _, _, [], rfl, rfl, ps, hps,
        Inox.Equivalent.Rel.same hd ee⟩))) h1
    refine ⟨fun vars vars' v' hΓ => ?_, fun hA vars vars' v hΓ => ?_, fun vars vars' v v' hΓ hr hc hv => ?_,
      fun vars vars' v' hΓ hv => ?_,
      fun vars v hv => by simp only [erase]; exact ih.adm vars v ((refine_iff hO hT _ _ _ _ _ _ _).1 hv).1,
      fun vars' v' hv => by simp only [erase]; exact ih.admP vars' v' ((refine_iff hO hT _ _ _ _ _ _ _).1 hv).1⟩
    · have w := ih.wf vars vars' v' hΓ
      refine wfc_of hT fun qa1 qa2 h1 h2 h => ?_
      have h : qa1 (.has_type P (.Env [] vars') v' t') = true ∧
          qa1 (.holds P (.Env [] (.Binding x v' :: vars')) p') = true := by
        cases v' <;> simpa only [Oracle.rhsWith, env_bind, Bool.and_eq_true] using h
      obtain ⟨t1, t2⟩ := h
      rw [wfc_answer hT h1 w] at t1
      obtain ⟨v, hr, -⟩ := ih.exist vars vars' v' hΓ t1
      have wp := (hpE vars vars' v v' hΓ hr).1
      rw [wfc_answer hT h1 wp, ← wfc_answer hT h2 wp] at t2
      rw [← wfc_answer hT h2 w] at t1
      cases v' <;> simp only [Oracle.rhsWith, env_bind, t1, t2, Bool.and_self]
    · have w := ih.wfS hA vars vars' v hΓ
      refine wfc_of hT fun qa1 qa2 h1 h2 h => ?_
      have h : qa1 (.has_type Ps (.Env [] vars) v t) = true ∧
          qa1 (.holds Ps (.Env [] (.Binding x v :: vars)) p) = true := by
        cases v <;> simpa only [Oracle.rhsWith, env_bind, Bool.and_eq_true] using h
      obtain ⟨t1, t2⟩ := h
      rw [wfc_answer hT h1 w] at t1
      obtain ⟨w1, v', q, hr, -⟩ := (henc _ _ _ _ hr0).fwd vars v t1
      have wp : O.WFC (.holds Ps (.Env [] (.Binding x v :: vars)) p) := by
        obtain ⟨ps, hps, hd⟩ := Inox.Equivalent.refl_expr (Inox.Equivalent.TEq.self [])
          Inox.Equivalent.Diag.nil p
        exact wfc_sq hT (.inr (.step (.holds ⟨[], [], _, _, [], rfl, rfl, ps, hps,
          Inox.Equivalent.Rel.same hd (envEV_cons (envEV_refl vars) x (Inox.Equivalent.eqv_symm q))⟩)))
          (hpred _ _ _ _ _ hp vars vars' w1 v' hΓ hr).1
      rw [wfc_answer hT h1 wp, ← wfc_answer hT h2 wp] at t2
      rw [← wfc_answer hT h2 w] at t1
      cases v <;> simp only [Oracle.rhsWith, env_bind, t1, t2, Bool.and_self]
    · obtain ⟨h1, h2⟩ := (refine_iff hO hT _ _ _ _ _ _ _).1 hv
      simp only [erase] at hc
      exact (refine_iff hO hT _ _ _ _ _ _ _).2 ⟨ih.back vars vars' v v' hΓ hr hc h1,
        by rw [(hpE vars vars' v v' hΓ hr).2]; exact h2⟩
    · obtain ⟨h1, h2⟩ := (refine_iff hO hT _ _ _ _ _ _ _).1 hv
      obtain ⟨v, hr, t1⟩ := ih.exist vars vars' v' hΓ h1
      exact ⟨v, hr, (refine_iff hO hT _ _ _ _ _ _ _).2 ⟨t1, by rw [(hpE vars vars' v v' hΓ hr).2]; exact h2⟩⟩
  | fn hf h ih =>
    obtain ⟨h1, h2⟩ := hfn _ _ _ _ _ hf
    exact fn_refDet hB hR hSo hF htot hFt hs hKS hAd h1 h2 (henc _ _ _ _ h) ih
  | pi hf _ _ => exact hf.elim
  | @tupleCons Γ t t' ts ts' k ks _ _ ih ihr =>
    refine ⟨fun vars vars' v' hΓ => wfc_tupleType hT (fun v => ih.wf vars vars' v hΓ)
        (fun v => ihr.wf vars vars' v hΓ) v',
      fun hA vars vars' v hΓ => wfc_tupleType hT (fun v => ih.wfS hA vars vars' v hΓ)
        (fun v => ihr.wfS hA vars vars' v hΓ) v,
      fun vars vars' v v' hΓ hr hc hv => ?_, fun vars vars' v' hΓ hv => ?_, fun vars v hv => ?_, fun vars' v' hv => ?_⟩
    · obtain ⟨_, _, rfl, t1, t2⟩ := (tuple_cons_iff hO hT).1 hv
      obtain ⟨w', hr0, hE⟩ := hr
      cases hr0 with
      | tupleCons a1 a2 =>
        have hE2 := hE
        simp only [equiv_value, equiv_values, Bool.and_eq_true] at hE2
        simp only [erase, erase_all] at hc ihr
        have hc := admissible_cons hc
        exact (tuple_cons_iff hO hT).2 ⟨_, _, rfl, ih.back vars vars' _ _ hΓ ⟨_, a1, hE2.1⟩ hc.1 t1,
          ihr.back vars vars' _ _ hΓ ⟨_, a2, Inox.Equivalent.ev_tuple hE2.2⟩ hc.2 t2⟩
    · obtain ⟨_, _, rfl, t1, t2⟩ := (tuple_cons_iff hO hT).1 hv
      obtain ⟨a, ⟨a', ra, ea⟩, h1⟩ := ih.exist vars vars' _ hΓ t1
      obtain ⟨b, ⟨b', rb, eb⟩, h2⟩ := ihr.exist vars vars' _ hΓ t2
      obtain ⟨bs, bs', rfl, rfl⟩ := rel_tuple_inv rb rfl
      obtain ⟨_, e, eb⟩ := (Inox.Equivalent.eqv_iff _ _).1 eb
      cases e
      exact ⟨.TupleV (a :: bs), ⟨_, .tupleCons ra rb, Inox.Equivalent.ev_tuple (show equiv_values (a' :: bs') (_ :: _) = true by simp only [equiv_values, ea, eb, Bool.and_self])⟩,
        (tuple_cons_iff hO hT).2 ⟨_, _, rfl, h1, h2⟩⟩
    · obtain ⟨_, _, rfl, t1, t2⟩ := (tuple_cons_iff hO hT).1 hv
      have a2 := ihr.adm vars _ t2
      simp only [erase, erase_all] at a2 ⊢
      exact admissible_tuple (ih.adm vars _ t1) a2
    · obtain ⟨_, _, rfl, t1, t2⟩ := (tuple_cons_iff hO hT).1 hv
      have a2 := ihr.admP vars' _ t2
      simp only [erase, erase_all, encTy, encTys] at a2 ⊢
      exact admissible_tuple (ih.admP vars' _ t1) a2

end

end Inox.Encoded
