/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.BagInput.Check
import Inox.BagBase
import Inox.AnswersAt
import Inox.RelOracle
import Inox.ResolvedTyping
import Inox.CoverageMove
import Inox.FnsData
import Inox.Joined.FunRec

/-!
# The input with bags and its encoding: soundness

Where `check` holds, a solution of the input `R0`, with its bags, gives one of the encoded input
`Re` (`solution_encoded`): the values of its variables relate to values of the types of the variables
of `Re` (`param_alike`), as they do for quantifiers, with the relation of elements of bags that
`base_exists` gives. The constraints of `Re` are then true of them, as `Coverage.encoded` shows of the encoded
terms of the constraints of `R0`, with the names of the encoder that `bagsCheck` checks, so that nothing of the encoder
is trusted (`Base`). Where `Re` has no solution, neither has `R0`.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined Inox.Lowered
  Inox.Bridge Inox.Simplified

section
variable {O : Oracle} {Ps P : Program} {N : Inox.Bags.Names} {S : Inox.Encoded.Sig}
  {R : Nat → Value → Value → Prop} {E : Nat → Value → Value → Bool} {T0 : Nat → Ty}
  {Ko : Value → Prop} {inv bi eq b1 b2 : Id}

/-- The typing of the values of the encoding of a type that quantifiers range over doesn't depend on
the values of the variables. -/
theorem param_vars (hB : Base O Ps P N R E T0 Ko S inv bi eq b1 b2) (hSo : S.Ok)
    (hC : Inox.CallPred.Same S.calls Ps P) {Te : Nat → Ty → Prop} {tys tys' : List TypeBinding}
    (hT : TysAt O N Te T0 tys tys') {t t' : Ty} {k : Kind} (h : ParamKind S N Te t t' k) :
    ∀ vars vars' v, O.has_type P (.Env tys' vars) v t' = O.has_type P (.Env tys' vars') v t' := by
  have hO := hB.sound
  have pP := Inox.CallPred.pred_wf (O := O) hC.2 (invCalls hSo hB.sortsP)
  induction h with
  | @elem i T T' k h hq hk hT' hn =>
    have eP : O.resolve tys' T' = encTy N (T0 i) := hT' ▸ hT.2.1 i _ h
    intro vars vars' v
    rw [(hB.typed i hq).tyP.same tys' vars _ v eP, (hB.typed i hq).tyP.same tys' vars' _ v eP]
  | pure h =>
    exact fun vars vars' v => has_type_same hO hB.sortsP hB.sortsP hSo.1 pP pP
      (Inox.CallPred.pred_same hO ⟨hC.2, hC.2⟩ hB.sortsP hB.sortsP (invCalls hSo hB.sortsP))
      (sizeOf v) v (Nat.le_refl _) 0 vars vars' h (by simp [Cond])
  | bag h hk hi hA hA' _ =>
    have w := (param_alike hB hSo hC hT (.bag h hk hi hA hA')).wfP
    intro vars vars' v
    rw [hO.has_type _ _ _ _ (w vars v), hO.has_type _ _ _ _ (w vars' v)]
    cases v <;> rfl
  | set h hk hA hA' hn ih =>
    have w := (param_alike hB hSo hC hT h).wfP
    intro vars vars' v
    refine Bool.eq_iff_iff.2 ?_
    rw [Inox.SetOps.set_iff hO fun x _ => w vars x, Inox.SetOps.set_iff hO fun x _ => w vars' x]
    simp only [env_types, ih vars vars']
  | map h h' hf hA hA' hn hV hV' hm ih ih' =>
    have w := (param_alike hB hSo hC hT h).wfP
    have w' := (param_alike hB hSo hC hT h').wfP
    intro vars vars' v
    refine Bool.eq_iff_iff.2 ?_
    rw [Inox.SetOps.map_iff hO (fun x _ => w vars x) fun x _ => w' vars x,
      Inox.SetOps.map_iff hO (fun x _ => w vars' x) fun x _ => w' vars' x]
    simp only [env_types, ih vars vars', ih' vars vars']
  | tupleNil =>
    have w := (param_alike hB hSo hC hT .tupleNil).wfP
    intro vars vars' v
    rw [hO.has_type _ _ _ _ (w vars v), hO.has_type _ _ _ _ (w vars' v)]
    cases v <;> try rfl
    rename_i vs
    dsimp only
    rw [hO.have_types _ _ _ _ (by cases vs <;> wf_leaf),
      hO.have_types _ _ _ _ (by cases vs <;> wf_leaf)]
  | tupleCons h hr iht ihr =>
    have w := (param_alike hB hSo hC hT (.tupleCons h hr)).wfP
    have wt := (param_alike hB hSo hC hT h).wfP
    have wr := (param_alike hB hSo hC hT hr).wfP
    intro vars vars' v
    cases v with
    | TupleV vs =>
      cases vs with
      | nil =>
        rw [hO.has_type _ _ _ _ (w vars _), hO.has_type _ _ _ _ (w vars' _)]
        dsimp only
        rw [hO.have_types _ _ _ _ (by wf_leaf), hO.have_types _ _ _ _ (by wf_leaf)]
      | cons u us =>
        rw [(tuple_typed hO (wt vars u) (wr vars _)).2, (tuple_typed hO (wt vars' u) (wr vars' _)).2,
          iht vars vars' u, ihr vars vars' _]
    | _ => rw [hO.has_type _ _ _ _ (w vars _), hO.has_type _ _ _ _ (w vars' _)]
  | @refine A A' k x p p' h hp ih =>
    -- the truth of the predicate is that of the predicate of the input, whatever the variables
    have ha := param_alike hB hSo hC hT h
    have w := (param_alike hB hSo hC hT (.refine h hp)).wfP
    intro vars vars' v
    have iff : ∀ vars, O.has_type P (.Env tys' vars) v (.RefinementType x A' p') = true ↔
        O.has_type P (.Env tys' vars) v A' = true ∧
          O.holds P (.Env tys' (.Binding x v :: vars)) p' = true := fun vars => by
      rw [hO.has_type _ _ _ _ (w vars v)]
      cases v <;> simp only [env_bind, Bool.and_eq_true]
    refine Bool.eq_iff_iff.2 ?_
    rw [iff vars, iff vars', ih vars vars']
    refine and_congr_right fun hv => ?_
    obtain ⟨u, _, hu⟩ := ha.back [] vars' v hv
    have e := fun vars => (hB.refined _ _ _ _ _ hp tys tys' hT [] vars u v hu).2.2
    rw [← e vars, ← e vars']

theorem closed_not_fn {ss : List ADTSort} {free : Bool} :
    ∀ T : Ty, closedOk ss free T = true → isFnTy T = false
  | .RefinementType _ T _, h => closed_not_fn T (by simpa only [closedOk] using h)
  | .FunctionType _ _, h | .PiType _ _, h => by simp [closedOk, Joined.readTy] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .RoundingModeType, _ | .FPType _ _, _ | .BVType _ _, _ | .BagType _, _
  | .PropType, _ | .SigmaType _ _, _ | .TypeParameter _, _ | .SetType _, _ | .MapType _ _, _
  | .TupleType _, _ | .ADTType _ _, _ => rfl

/-- The function values of the fields of the values `vs` of the fields `fs` of a constructor, of a sort
of the type parameters `tparams` at the type arguments `Us`, of `fnFieldOk`, are of the types of their
fields at these arguments as `FieldFns` takes them. -/
theorem fields_fns (hO : O.Sound) (hTW : O.Answered) {Re : InputRead} {tparams : List Id}
    {Us : List Ty} : ∀ {fs : List Param} {vs : List Value} {vars : List Binding},
    (∀ p ∈ fs, fnFieldOk Re.ctors Re.sorts tparams Us p = true) →
    O.params_have_types Re.program (.Env (bind_types tparams Us []) vars) vs fs = true →
    List.Forall₂ (fun p w => match p with
      | .Param _ T0 => isArrow T0 = true →
        FunPlain O Re (fnFieldTy (arrowAt (tparams.zip (erase_all Us)) T0)) w ∧
          ∀ E, O.has_type Re.program (.Env [] E) w
            (erase (fnFieldTy (arrowAt (tparams.zip (erase_all Us)) T0))) = true) fs vs
  | [], [], _, _, _ => .nil
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by
    (rw [(hTW.so hO).params_have_types] at h <;> try twf); simp at h
  | .Param x T0 :: fs, w :: vs, vars, hf, h => by
    (rw [(hTW.so hO).params_have_types] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    refine .cons (fun ha => ?_) (fields_fns hO hTW (fun p hp => hf p (List.mem_cons_of_mem _ hp)) h.2)
    have hp := hf _ List.mem_cons_self
    simp only [fnFieldOk, ha, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨⟨⟨⟨⟨hT, h1⟩, h2⟩, hl⟩, h3⟩, hr⟩ := hp
    have e0 := tyEq_eq h1
    have eU := tysEq_eq h2
    rw [eU] at h3 hr
    cases T0 with
    | FunctionType Ts R =>
      have eX : fnFieldTy (arrowAt (tparams.zip (erase_all Us)) (.FunctionType Ts R)) =
          fieldAt tparams Us (.FunctionType Ts R) := by
        simp only [arrowAt, isArrow, ite_true, esubst, e0, eU]
        rfl
      have e3 : esubst (fun x => (tparams.zip Us).lookup x) (.FunctionType Ts R) =
          fieldAt tparams Us (.FunctionType Ts R) := by
        simp only [esubst, e0]; rfl
      rw [e3] at h3 hr
      rw [eX]
      have he := tyEq_eq h3
      have ht := (field_typing hO hTW hl.symm e0 he Re.program vars w).1
      rw [ht] at h
      have hE : ∀ E, O.has_type Re.program (.Env [] E) w (erase (fieldAt tparams Us (.FunctionType Ts R)))
          = true := fun E => by
        rw [he, has_type_vars hO hTW he _ E []]; exact h.1
      have eF : fieldAt tparams Us (.FunctionType Ts R) =
          .FunctionType (Inox.Local.tsubsts (Inox.Local.argS tparams Us) Ts)
            (Inox.Local.tsubst (Inox.Local.argS tparams Us) R) := by
        simp only [fieldAt, Inox.Local.tsubst]
      refine ⟨?_, hE⟩
      rw [eF] at hr hE ⊢
      exact funPlain_of_erase hO hTW hr (hE [])
    | _ => simp at hT

/-- The function values of the fields of a value that Inox gives a type of `fnFieldsOk` are of the
types of their fields as `FieldFns` takes them. -/
theorem fieldFns_typed (hO : O.Sound) (hTW : O.Answered) {Re : InputRead} {U : Ty} {v : Value}
    (hc : fnFieldsOk Re.ctors Re.sorts U = true) {vars : List Binding}
    (hv : O.has_type Re.program (.Env [] vars) v U = true) : FieldFns O Re U v := by
  cases U with
  | ADTType s Us =>
    cases v with
    | ADTV c tps vs =>
      intro fs tparams inv eq hc' hs'
      (rw [(hTW.so hO).has_type] at hv <;> try twf)
      simp only [InputRead.program, hc', hs', env_types, Bool.and_eq_true] at hv
      obtain ⟨-, hp, -⟩ := hv
      simp only [fnFieldsOk, hs'] at hc
      have hf := List.all_eq_true.1 hc _ (lookup_ctor_mem hc').1
      simp only [bne_self_eq_false, Bool.false_or, List.all_eq_true] at hf
      exact fields_fns hO hTW hf hp
    | _ => trivial
  | _ => trivial

end

section
variable {O : Oracle} {C : Coverage} {R0 Re : InputRead} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {Ko : Value → Prop} {inv bi eq b1 b2 : Id} {T0 : Nat → Ty}
  {ek : Nat → Kind} {fa : Id → List Ty → Option (List Kind × Kind)} {ta : Id → List Ty → Bool} {qt : Nat → Bool}

/-- The types of elements `Te` are among those of `L`. -/
theorem sub {Te L : Types} (h : (Te.all fun p => L.any fun q => q.1 == p.1 && tyEq q.2 p.2) = true)
    {i : Nat} {T : Ty} (hm : TeOf Te i T) : TeOf L i T := by
  obtain ⟨q, hq, h⟩ := List.any_eq_true.1 (List.all_eq_true.1 h _ hm)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨j, U⟩ := q
  obtain ⟨rfl, h⟩ := h
  cases tyEq_eq h
  exact hq

/-- A value of a variable of the input with bags relates to a value of the variable in the encoded
input. -/
theorem var_enc (hX : C.sig.sig.Extends ek fa ta qt)
    (hB : Base O R0.program Re.program C.names R E T0 Ko (C.sig.sig.withElems ek fa ta qt) inv bi eq b1 b2)
    (hSo : C.sig.sig.Ok) (hC : Inox.CallPred.Same C.sig.sig.calls R0.program Re.program)
    (hT : TysAt O C.names (TeOf C.elems) T0 [] [])
    (hW : OneWay O R0.program Re.program C.names R E T0 Ko (C.sig.sig.withElems ek fa ta qt))
    (hcs : ctorsTyOk Re.ctors Re.sorts = true) {T U : Ty} {k : Kind}
    (hk : varOk C Re.ctors Re.sorts T U k = true) {v : Value} {env : List Binding}
    (hv : O.has_type R0.program (.Env [] env) v T = true) :
    ∃ w v', equiv_value v w = true ∧ (w = v ∨ Inox.FEquivalent.FRespects noGraph O R0.program) ∧
      Rel O Re.program C.names R E T0 Ko (C.sig.sig.withElems ek fa ta qt) k w v' ∧ ∀ vars,
      ((OfTy Re.ctors Re.sorts U v' ∧ O.has_type Re.program (.Env [] vars) v' U = true ∧
        isFnTy U = false) ∨ (O.has_type Re.program (.Env [] vars) v' U = true ∧ isFnTy U = true)) ∧
        FieldFns O Re U v' := by
  unfold varOk at hk
  rw [Bool.and_eq_true, Bool.or_eq_true] at hk
  obtain ⟨hff, hk⟩ := hk
  rcases hk with hk | hk
  rotate_left
  · simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at hk
    obtain ⟨⟨hU, he⟩, ⟨Te, k', t, t'⟩, hm, ⟨⟨h1, h2⟩, h3⟩, hTe⟩ := hk
    obtain rfl := (tyEq_eq h1).symm
    obtain rfl := (tyEq_eq h2).symm
    obtain rfl := (kindEq_eq h3).symm
    have hT' : TysAt O C.names (TeOf Te) T0 [] [] :=
      ⟨fun i T h => hT.1 i T (sub hTe h), fun i T h => hT.2.1 i T (sub hTe h), hT.2.2⟩
    obtain ⟨w, v', hE, hw, h1, h2⟩ := (hW _ _ _ _ ⟨Te, hm, rfl⟩ [] [] hT').fwd env [] v hv
    have e : erase (O.resolve [] U) = O.resolve [] U := by
      rw [Inox.Bridge.resolve_empty hB.sound]; exact tyEq_eq he
    have ht : ∀ vars, O.has_type Re.program (.Env [] vars) v' U = true := fun vars => by
      rw [hB.typing.has_type_resolved hB.sound e _ vars [] v', Inox.Bridge.resolve_empty hB.sound]
      exact h1
    refine ⟨w, v', hE, hw, h2, fun vars => ⟨?_, fieldFns_typed hB.sound hB.typing hff (ht vars)⟩⟩
    cases hf : isFnTy U
    · rcases hU with hU | hU
      · rw [hf] at hU; cases hU
      · exact .inl ⟨ofTy_of_fnClosed hB.sound hB.typing hcs hU (ht vars), ht vars, rfl⟩
    · exact .inr ⟨ht vars, rfl⟩
  rw [Bool.and_eq_true] at hk
  obtain ⟨hU, hk⟩ := hk
  split at hk
  · next k' hp =>
    cases kindEq_eq hk
    have hp := (paramKindCheck_sound hp).move hX
    obtain ⟨v', h1, h2⟩ := (param_alike hB hSo hC hT hp).fwd env [] v hv
    have ho : OfTy Re.ctors Re.sorts U v' := ofTy_of_typed hB.sound hB.typing hcs hU h1
    have ht : ∀ vars, O.has_type Re.program (.Env [] vars) v' U = true := fun vars => by
      rw [param_vars hB hSo hC hT hp vars [] v']; exact h1
    exact ⟨v, v', Inox.Equivalent.eqv_refl _, .inl rfl, h2, fun vars => ⟨.inl ⟨ho, ht vars,
      closed_not_fn _ hU⟩, fieldFns_typed hB.sound hB.typing hff (ht vars)⟩⟩
  · cases hk

/-- The values of the variables of the input with bags relate to values of the variables of the
encoded input, of their types there. -/
theorem vars_enc (hX : C.sig.sig.Extends ek fa ta qt)
    (hB : Base O R0.program Re.program C.names R E T0 Ko (C.sig.sig.withElems ek fa ta qt) inv bi eq b1 b2)
    (hSo : C.sig.sig.Ok) (hC : Inox.CallPred.Same C.sig.sig.calls R0.program Re.program)
    (hT : TysAt O C.names (TeOf C.elems) T0 [] [])
    (hW : OneWay O R0.program Re.program C.names R E T0 Ko (C.sig.sig.withElems ek fa ta qt))
    (hcs : ctorsTyOk Re.ctors Re.sorts = true) {env : List Binding} :
    ∀ (r0 re : List (Id × Ty)) (rc : List (Id × Kind)) (vs : List Value) (bs : List Binding),
      varsOk C Re.ctors Re.sorts r0 re rc = true → bind_all (r0.map Prod.fst) vs = .Ok bs →
      List.Forall₂ (fun v T => O.has_type R0.program (.Env [] env) v T = true) vs
        (r0.map Prod.snd) →
      ∃ ws ws' vs' bs', equiv_values vs ws = true ∧
        (ws = vs ∨ Inox.FEquivalent.FRespects noGraph O R0.program) ∧
        bind_all (r0.map Prod.fst) ws = .Ok ws' ∧ bind_all (re.map Prod.fst) vs' = .Ok bs' ∧
        (∀ x k, rc.lookup x = some k → ∃ v v', lookup_var ws' x = .Ok v ∧ lookup_var bs' x = .Ok v' ∧
          Rel O Re.program C.names R E T0 Ko (C.sig.sig.withElems ek fa ta qt) k v v') ∧ ∀ vars,
        List.Forall₂ (fun v T => (OfTy Re.ctors Re.sorts T v ∧
            O.has_type Re.program (.Env [] vars) v T = true ∧ isFnTy T = false) ∨
          (O.has_type Re.program (.Env [] vars) v T = true ∧ isFnTy T = true)) vs'
          (re.map Prod.snd) ∧
        List.Forall₂ (fun v T => FieldFns O Re T v) vs' (re.map Prod.snd)
  | [], [], [], vs, bs, _, _, hg => by
    cases hg
    exact ⟨[], [], [], [], by simp, .inl rfl, by simp [bind_all], by simp [bind_all],
      fun x k hl => by simp at hl, fun _ => ⟨.nil, .nil⟩⟩
  | (x, T) :: r0, (y, U) :: re, (z, k) :: rc, v :: vs, bs, h, hb, hg => by
    simp only [varsOk, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, hk⟩, hr⟩ := h
    simp only [List.map, bind_all] at hb
    split at hb
    · next bs0 hb0 =>
      cases hb
      cases hg with
      | cons hv hrest =>
      obtain ⟨w, v', hE, hw, hrel, hty⟩ := var_enc hX hB hSo hC hT hW hcs hk hv
      obtain ⟨ws, ws', vs', bs', hEs, hws, hbw, hb', hrels, htys⟩ :=
        vars_enc hX hB hSo hC hT hW hcs r0 re rc vs bs0 hr hb0 hrest
      refine ⟨w :: ws, .Binding x w :: ws', v' :: vs', .Binding x v' :: bs', by simp [hE, hEs], ?_,
        by simp [bind_all, hbw], by simp [bind_all, hb'], fun x' k' hl => ?_,
        fun vars => ⟨.cons (hty vars).1 (htys vars).1, .cons (hty vars).2 (htys vars).2⟩⟩
      · rcases hw with rfl | hw
        · exact hws.imp_left fun h => by rw [h]
        · exact .inr hw
      by_cases hx : x' = x
      · subst hx
        simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hl
        subst hl
        exact ⟨w, v', by simp [lookup_var], by simp [lookup_var], hrel⟩
      · have hne : (x' == x) = false := by simp [hx]
        rw [List.lookup, hne] at hl
        obtain ⟨w, w', h1, h2, h3⟩ := hrels x' k' hl
        exact ⟨w, w', by simp [lookup_var, hx, h1], by simp [lookup_var, hx, h2], h3⟩
    · cases hb
    · cases hb
  | [], [], _ :: _, _, _, h, _, _ | [], _ :: _, _, _, _, h, _, _ | _ :: _, [], _, _, _, h, _, _
  | _ :: _, _ :: _, [], _, _, h, _, _ => by simp [varsOk] at h
  | _ :: _, _ :: _, _ :: _, [], _, _, hb, _ => by simp [bind_all] at hb

end

theorem queries_fst : ∀ (r0 re : List Expr) (rc : List (Expr × Expr)),
    queriesOk r0 re rc = true → ∀ p ∈ rc, p.1 ∈ r0
  | q :: r0, q' :: re, p :: rc, h, p', hp => by
    simp only [queriesOk, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [exprEq_eq _ _ _ h.1.1]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (queries_fst r0 re rc h.2 p' hp)
  | [], [], [], _, _, hp => by cases hp
  | [], [], _ :: _, h, _, _ | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _
  | _ :: _, _ :: _, [], h, _, _ => by simp [queriesOk] at h

theorem queries_snd : ∀ (r0 re : List Expr) (rc : List (Expr × Expr)),
    queriesOk r0 re rc = true → ∀ q ∈ re, ∃ p ∈ rc, p.2 = q
  | q :: r0, q' :: re, p :: rc, h, q'', hq => by
    simp only [queriesOk, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨p, List.mem_cons_self, exprEq_eq _ _ _ h.1.2⟩
    · obtain ⟨p', hp', he⟩ := queries_snd r0 re rc h.2 q'' hq
      exact ⟨p', List.mem_cons_of_mem _ hp', he⟩
  | [], [], [], _, _, hq => by cases hq
  | [], [], _ :: _, h, _, _ | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _
  | _ :: _, _ :: _, [], h, _, _ => by simp [queriesOk] at h

section
variable {O : Oracle}

theorem elemKind_or (S : CSig) {T0 : Nat → Ty} {N : Inox.Bags.Names}
    {F : List (Id × List Ty × Kind)} {i : Nat} (h : elemOk N S T0 F i = true) :
    S.sig.elemKind i = .elem i ∨ S.sig.elemKind i = elemKindAt S i := by
  simp only [elemOk, Bool.and_eq_true] at h
  have h1 := h.1.1.1.1.1
  unfold elemKindAt
  cases hk : S.sig.elemKind i with
  | elem j =>
    simp only [hk, beq_iff_eq] at h1
    exact .inl (h1 ▸ rfl)
  | _ => exact .inr rfl

/-- The elements of bags are of `elemOk`, also those that the signature doesn't number, of the
type of the integers. -/
theorem elemOk_all {C : Coverage} (h : elemsOk C = true) (i : Nat) :
    elemOk C.names C.sig (elemTy C.elems) C.ranges i = true := by
  simp only [elemsOk, Bool.and_eq_true] at h
  by_cases hi : i < C.sig.elems.length
  · exact List.all_eq_true.1 h.2 i (List.mem_range.2 hi)
  · have hl : C.elems.lookup i = none := by
      rcases hx : C.elems.lookup i with _ | T
      · rfl
      · obtain ⟨l1, l2, he, -⟩ := List.lookup_eq_some_iff.1 hx
        have := List.all_eq_true.1 h.1 (i, T) (by simp [he])
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        exact absurd this.1 hi
    have hn : C.sig.elems[i]? = none := List.getElem?_eq_none (by omega)
    have hT : elemTy C.elems i = .IntegerType := by simp [elemTy, hl]
    have hk : C.sig.sig.elemKind i = .elem i := by simp [CSig.sig, hn]
    have hf : C.sig.sig.flatElem i = false := by simp [CSig.sig, hn]
    have hq : C.sig.sig.quant i = false := by simp [CSig.sig, hn]
    have he : Inox.Input.tyEq .IntegerType .IntegerType = true := rfl
    simp [elemOk, elemKindAt, hT, hk, hf, hq, he, noBag, foKind]

/-- The types of elements are what the environment without type parameters makes them. -/
theorem elems_at (hO : O.Sound) {C : Coverage} (h : elemsOk C = true) :
    TysAt O C.names (TeOf C.elems) (elemTy C.elems) [] [] := by
  refine .of hO (fun i T hT => ?_) (TysRel.nil _)
  simp only [elemsOk, Bool.and_eq_true] at h
  have := List.all_eq_true.1 h.1 _ hT
  simp only [Bool.and_eq_true] at this
  rw [Inox.Bridge.resolve_empty hO]
  exact (tyEq_eq this.2).symm

/-- What `Coverage.encoded` assumes of the programs, where the check holds. -/
theorem base_of (hO : O.Sound) {L : BagLink} {C : Coverage} {R0 Re : InputRead}
    (hTW : O.Answered) (hSo : C.sig.sig.Ok) (hnames : C.names = L.N)
    (hb : bagsCheck L.N L.inv L.bi L.eq L.b1 L.b2 Re.program = true)
    (hpr : programsCheck C (elemTy C.elems) R0 Re = true) (hi : Re.interps = mergeInterps C.sig Re)
    (hC : Inox.CallPred.Same C.sig.sig.calls R0.program Re.program) (hel : elemsOk C = true)
    (hF : rangesCheck L.N C.sig C.refs (elemTy C.elems) C.ranges R0.program Re.program = true)
    (hcmp : (C.sig.cmpArgs.isEmpty || R0.extEq == Re.extEq) = true) (hp : C.sig.preds = [])
    (hI : ∀ {R E}, BaseCore O R0.program Re.program C.names R E (elemTy C.elems) (fun _ => False) C.sig.sig
      L.inv L.bi L.eq L.b1 L.b2 → ∀ s args k, (s, args, k) ∈ C.ranges →
        InvAlike O R0.program Re.program C.names R E (elemTy C.elems) (fun _ => False) C.sig.sig s args k)
    (hR : ∀ {R E}, BaseCore O R0.program Re.program C.names R E (elemTy C.elems) (fun _ => False) C.sig.sig
      L.inv L.bi L.eq L.b1 L.b2 → ∀ s args tps, args.length = tps.length →
        PredsAlike O R0.program Re.program C.names R E (elemTy C.elems) (fun _ => False) C.sig.sig
          (fun k x p p' => (k, x, p, p') ∈ refsFor C.refs s args tps) (bind_types tps args [])
            (bind_types tps (encTys C.names args) [])) :
    Base O R0.program Re.program C.names
      (elems O R0.program Re.program C.names (elemTy C.elems) (fun _ => False) C.sig.sig (elemKindAt C.sig))
      (fun _ => veq O R0.program) (elemTy C.elems) (fun _ => False) C.sig.sig
      L.inv L.bi L.eq L.b1 L.b2 := by
  rw [hnames] at hI hR ⊢
  obtain ⟨hN, hP, hS, hQ, h1, h2, h12, hW, hoT, hoW⟩ := bagsCheck_sound hb
  simp only [programsCheck, Bool.and_eq_true] at hpr
  obtain ⟨⟨⟨⟨⟨⟨⟨hm, hfo⟩, hnb⟩, hc0⟩, hce⟩, hs0⟩, hse⟩, -⟩ := hpr
  have hRe : ({ Re with interps := mergeInterps C.sig Re } : InputRead) = Re := by
    rw [← hi]
  have ok := fun i => by
    have h := elemOk_all hel i
    simp only [elemOk, Bool.and_eq_true] at h
    exact h
  exact base_exists (κ := elemKindAt C.sig) (A := foOf C.sig) (oks := fun _ => false)
    hO hTW hN hP hS hW hoT hoW hQ h12 hSo hC
    { eq := fun _ _ _ h _ => h.elim, refl := fun _ h => h.elim, symm := fun _ _ h _ _ => h.elim
      trans := fun _ _ _ h _ _ _ _ => h.elim }
    (fun _ h => h.elim) (fun _ _ h _ _ _ => h.elim) (fun _ _ h => h.elim)
    (fun _ _ h => h.elim) (fun _ _ h => h.elim)
    (ctors_of hc0) (ctors_of hce) (pctors_of hc0) (pctors_of hce)
    (fun f g h => hRe ▸ mergeIn_of hm _ f g h)
    (sorts_of hs0) (sorts_of hse) (fun i => elemKind_or _ (elemOk_all hel i))
    (fo_of hfo) (fun i => (ok i).1.1.2)
    (fun i hi => ⟨nbOf C.sig, nb_of hnb, by simpa [hi] using (ok i).1.2⟩)
    (fun ⟨ks, hks⟩ => by
      have hne : C.sig.cmpArgs.isEmpty = false := by
        have hks : C.sig.cmpArgs.any (kindsEq ks) = true := hks
        cases hl : C.sig.cmpArgs with
        | nil => simp [hl] at hks
        | cons => rfl
      simp only [hne, Bool.false_or, beq_iff_eq] at hcmp
      simp only [InputRead.program, ComparesFns, hcmp])
    (fun i => Inox.Bridge.resolve_empty hO _)
    (fun i => tyEq_eq (ok i).1.1.1.1.2) (fun i => hnames ▸ (ok i).1.1.1.2)
    (plainSorts_none _) (plainSorts_none _) (rangesCheck_sound hF)
    (rangesCheck_moves hF hO) (fun hB => hI hB) (fun hB s args _ tps _ hl => hR hB s args tps hl)
    (fun i hi => by
      have h := (ok i).2
      simp only [hi, Bool.not_true, Bool.false_or] at h
      rw [Bool.and_eq_true] at h
      exact ⟨hnames ▸ elemOfCheck_sound _ h.1, fun he => by simpa [he] using h.2⟩)
    (fun _ _ _ _ _ ⟨_, h, _⟩ => by simp [hp] at h)

/-- How the elements of bags of a coverage relate to those of the encoded input (`base_exists`). -/
def relOf (O : Oracle) (C : Coverage) (R0 Re : InputRead) : Nat → Value → Value → Prop :=
  elems O R0.program Re.program C.names (elemTy C.elems) (fun _ => False) C.sig.noPreds.sig
    (elemKindAt C.sig.noPreds)

/-- What `solution_of` takes of a solution of the input: the types of its values and that its
constraints hold. -/
def Solves (O : Oracle) (R0 : InputRead) (vs : List Value) : Prop :=
  List.Forall₂ (fun v T => O.has_type R0.program (.Env [] (R0.bindsOf vs)) v T = true) vs
    (R0.vars.map Prod.snd) ∧
  ∃ bs, bind_all (R0.vars.map Prod.fst) vs = .Ok bs ∧
    ∀ q ∈ R0.query, ∃ n, ftruth noGraph O R0.program n (.Env [] bs) q = .Ok true

/-- A solution of the input is one for each oracle that is the same on the input. -/
theorem Solves.sameAt {O' : Oracle} {R0 : InputRead} {vs : List Value} (h : O.SameAt O' R0.program)
    (hs : Solves O R0 vs) : Solves O' R0 vs := by
  obtain ⟨hty, bs, hb, hq⟩ := hs
  refine ⟨hty.imp fun v T hv => ?_, bs, hb, fun q hm => ?_⟩
  · exact (h.answer (.has_type R0.program _ v T) rfl).symm.trans hv
  · obtain ⟨n, hn⟩ := hq q hm
    exact ⟨n, by rw [← ftruth_congr_at h]; exact hn⟩

/-- What `coverCheck` gives of the programs of the two inputs. -/
theorem coverCheck_base (hO : O.Sound) (hTW : O.Answered) {L : BagLink} {C : Coverage} (hok : C.Ok)
    {R0 Re : InputRead} (h : coverCheck L C R0 Re = true) (hi : Re.interps = mergeInterps C.plain.sig Re) :
    C.FunsDefs O R0.program Re.program (elemTy C.elems) ∧
      TysAt O C.names (TeOf C.elems) (elemTy C.elems) [] [] ∧
      Base O R0.program Re.program C.names (relOf O C R0 Re) (fun _ => veq O R0.program)
        (elemTy C.elems) (fun _ => False) C.sig.sig L.inv L.bi L.eq L.b1 L.b2 := by
  simp only [coverCheck, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnames, hb⟩, hsig⟩, hel⟩, hF⟩, hcs⟩, hcmp⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  have hf : funsCheck C.plain (elemTy C.elems) R0 Re = true := by
    simp only [programsCheck, Bool.and_eq_true] at hsig
    exact hsig.2
  have hFs : C.FunsDefs O R0.program Re.program (elemTy C.elems) := funsDefs_of (C := C.plain) hO hf
  have hT := elems_at (C := C.plain) hO hel
  have hB := base_of (O := O) (C := C.plain) hO hTW (sigOk_sound (S := C.sig) hok.1) hnames hb hsig hi
    (Coverage.funs_parts hok hFs).2.2 hel hF hcmp rfl
    (fun hB s args k hr => C.invs hok hB hFs (fun i T h => hT.1 i T h) hr)
    fun hB s args tps hl => C.fields hok hB hFs (fun i T h => hT.1 i T h) hl
  exact ⟨hFs, hT, Coverage.base hok hB hFs⟩

private theorem append_nil_env : ∀ bs : List Binding, append_env bs [] = bs
  | [] => rfl
  | _ :: bs => by simp [append_env, append_nil_env bs]

private theorem param_ids_map : ∀ xs : List Id, param_ids (xs.map fun x => .Param x .UnitType) = xs
  | [] => rfl
  | _ :: xs => by simp [param_ids, param_ids_map xs]

/-- A proposition holds where the variables have values equivalent to ones at which it does, where the
proofs of the program don't tell equivalent values apart (`FRespects`). -/
theorem truth_evs {Q : Program} {xs : List Id} {vs ws : List Value} {bs ws' : List Binding}
    (hb : bind_all xs vs = .Ok bs) (hb' : bind_all xs ws = .Ok ws') (hE : equiv_values vs ws = true)
    (hw : ws = vs ∨ Inox.FEquivalent.FRespects noGraph O Q) {n : Int} {p : Expr} {r : Bool}
    (h : ftruth noGraph O Q n (.Env [] bs) p = .Ok r) : ftruth noGraph O Q n (.Env [] ws') p = .Ok r := by
  rcases hw with rfl | hw
  · rw [hb] at hb'
    cases hb'
    exact h
  · have hi : ftinstance noGraph O Q n (.Env [] []) (xs.map fun x => .Param x .UnitType) vs p = .Ok r := by
      simp only [ftinstanceA, param_ids_map, hb, append_nil_env]
      exact h
    have := Inox.FEquivalent.ftinstance_evs hw hE hi
    simpa only [ftinstanceA, param_ids_map, hb', append_nil_env] using this

/-- A solution of the input with bags gives one of the encoded input, where the check holds and the
functions that quantifiers range over correspond (`OneWay`). -/
theorem solution_of (hO : O.Sound) (hTW : O.Answered) {L : BagLink} {C : Coverage} (hok : C.Ok)
    {R0 Re : InputRead} (h : coverCheck L C R0 Re = true) (hi : Re.interps = mergeInterps C.plain.sig Re)
    (hu : C.sig.unint = [])
    (hW : OneWay O R0.program Re.program C.names (relOf O C R0 Re) (fun _ => veq O R0.program)
      (elemTy C.elems) (fun _ => False) C.sig.sig)
    {vs : List Value} (hs : Solves O R0 vs) : ∃ vs', InputSolution O Re vs' := by
  obtain ⟨hFs0, hT, hB⟩ := coverCheck_base hO hTW hok h hi
  have hFs : C.FunsIn O R0.program Re.program (elemTy C.elems) :=
    ⟨hFs0.1, fun f is _ _ hl => by simp [CSig.sig, hu, entryAt] at hl, hFs0.2⟩
  simp only [coverCheck, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hcs⟩, -⟩, -⟩, -⟩, hftE⟩, -⟩, hvars⟩, hqs⟩ := h
  obtain ⟨hty, bs, hbind, hq⟩ := hs
  have htyOfE : Re.vars.map (fun p => Re.tyOf p.1 p.2) = Re.vars.map Prod.snd := by
    simp [InputRead.tyOf, hftE]
  obtain ⟨ws, ws', vs', bs', hE, hw, hbw, hbind', hrel, htys⟩ := vars_enc (Sig.Extends.refl _) hB
    (sigOk_sound hok.1) (Coverage.funs hok hFs).2.2.2 hT hW hcs _ _ _ vs bs hvars hbind hty
  have henc := Coverage.encoded hok hB hFs hW (env := .Env [] ws') (env' := .Env [] bs') hT hrel
    (fun p hp => let ⟨n, hn⟩ := hq p.1 (queries_fst _ _ _ hqs p hp); ⟨n, truth_evs hbind hbw hE hw hn⟩)
  refine ⟨vs', ?_, (htys []).2, bs', hbind', ?_⟩
  · rw [htyOfE, bindsOf_eq hbind']
    exact (htys _).1
  · intro q hq'
    obtain ⟨p, hp, rfl⟩ := queries_snd _ _ _ hqs q hq'
    exact henc p hp

/-- A solution of the input with bags gives one of the encoded input, where the check holds, with the
interpretations `encodedInterps` of the uninterpreted function of merges of maps. -/
theorem solution_encoded (hO : O.Sound) {certificate : Logos.Sexp} {R0 Re : InputRead}
    (hTW : O.Answered)
    (h : check certificate R0 Re = true) {vs : List Value} (hs : InputSolution O R0 vs) :
    ∃ vs', InputSolution O { Re with interps := encodedInterps certificate Re } vs' := by
  rw [← check_interps' certificate R0 Re (encodedInterps certificate Re)] at h
  unfold check at h
  split at h
  · next L hL =>
    have hi : ({ Re with interps := encodedInterps certificate Re } : InputRead).interps =
        mergeInterps (coversRead (Inox.Input.readInput certificate (some L.N))).plain.sig
          { Re with interps := encodedInterps certificate Re } := by
      have hL' : linkOf (encoderSymbols certificate "bags") Re = some L := hL
      simp only [encodedInterps, hL']
      rfl
    have hok := coversRead_ok (Inox.Input.readInput certificate (some L.N))
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨⟨hfns, hun⟩, h⟩ := h
    refine solution_of hO hTW hok h hi hun ?_ (vs := vs) ?_
    · exact fun _ _ _ _ ⟨_, h, _⟩ => by simp [hfns] at h
    · simp only [coverCheck, Bool.and_eq_true, List.isEmpty_iff] at h
      obtain ⟨hty, _, hq⟩ := hs
      have e : R0.vars.map (fun p => R0.tyOf p.1 p.2) = R0.vars.map Prod.snd := by
        simp [InputRead.tyOf, h.1.1.1.1.2]
      rw [e] at hty
      exact ⟨hty.imp fun _ _ h => h.elim (·.2.1) (·.1), hq⟩
  · cases h

end

section
-- the typing of function values that the theorems on the encoded input are of: without it, `hinst`
-- would be of the instance `FunTyping.any`
variable [FunTyping]

end

end Inox.BagInput
