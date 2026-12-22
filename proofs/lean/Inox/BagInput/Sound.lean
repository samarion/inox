/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.BagInput.Check
import Inox.BagBase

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

theorem field_not_arrow {ss : List ADTSort} {tps : List Id} {T : Ty}
    (h : fieldTyOk ss tps T = true) : isArrow T = false := by
  cases T <;> simp_all [fieldTyOk, closedOk, Joined.readTy, isArrow]

theorem forall_of_ofTys {cs : List Constructor} {ss : List ADTSort} {σ : List (Id × Ty)}
    {q : Param → Value → Prop} : ∀ {fs : List Param} {vs : List Value},
    OfTys cs ss (substParams σ fs) vs → (∀ p ∈ fs, ∀ v, q p v) → List.Forall₂ q fs vs
  | [], _, h, _ => by simp only [substParams] at h; cases h; exact .nil
  | .Param f T :: fs, _, h, hq => by
    simp only [substParams] at h
    cases h with
    | cons _ hr => exact .cons (hq _ (.head _) _) (forall_of_ofTys hr fun p hp => hq p (.tail _ hp))

/-- Values of `OfTy` have no fields of function types, where the fields are of `fieldTyOk`. -/
theorem fieldFns_of {Re : InputRead} (hC : ctorsTyOk Re.ctors Re.sorts = true) {U : Ty} {v : Value}
    (h : OfTy Re.ctors Re.sorts U v) : FieldFns O Re U v := by
  cases h with
  | @adt c s tps fs vs tparams inv eq hc hs hl hvs =>
    intro fs' tparams' inv' eq' hc' hs'
    rw [hc] at hc'
    cases hc'
    have hm := (lookup_ctor_mem hc).1
    have := List.all_eq_true.mp hC _ hm
    simp only [hs, List.all_eq_true] at this
    refine forall_of_ofTys hvs fun p hp v => ?_
    cases p with
    | Param f T => exact fun ha => by simp [field_not_arrow (this _ hp)] at ha
  | _ => trivial

end

section
variable {O : Oracle} {C : Coverage} {R0 Re : InputRead} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {Ko : Value → Prop} {inv bi eq b1 b2 : Id}

/-- A value of a variable of the input with bags relates to a value of the variable in the encoded
input. -/
theorem var_enc (hB : Base O R0.program Re.program C.names R E (elemTy C) Ko C.sig.sig inv bi eq b1 b2)
    (hSo : C.sig.sig.Ok) (hC : Inox.CallPred.Same C.sig.sig.calls R0.program Re.program)
    (hT : TysAt O C.names (TeOf C.elems) (elemTy C) [] [])
    (hcs : ctorsTyOk Re.ctors Re.sorts = true) {T U : Ty} {k : Kind}
    (hk : varOk C Re.sorts T U k = true) {v : Value} {env : List Binding}
    (hv : O.has_type R0.program (.Env [] env) v T = true) :
    ∃ v', Rel O Re.program C.names R E (elemTy C) Ko C.sig.sig k v v' ∧ ∀ vars,
      (OfTy Re.ctors Re.sorts U v' ∧ O.has_type Re.program (.Env [] vars) v' U = true ∧
        isFnTy U = false) ∧ FieldFns O Re U v' := by
  unfold varOk at hk
  rw [Bool.and_eq_true] at hk
  obtain ⟨hU, hk⟩ := hk
  split at hk
  · next k' hp =>
    cases kindEq_eq hk
    have hp := paramKindCheck_sound hp
    obtain ⟨v', h1, h2⟩ := (param_alike hB hSo hC hT hp).fwd env [] v hv
    have ho : OfTy Re.ctors Re.sorts U v' := ofTy_of_typed hB.sound hB.typing hcs hU h1
    exact ⟨v', h2, fun vars => ⟨⟨ho, by rw [param_vars hB hSo hC hT hp vars [] v']; exact h1,
      closed_not_fn _ hU⟩, fieldFns_of hcs ho⟩⟩
  · cases hk

/-- The values of the variables of the input with bags relate to values of the variables of the
encoded input, of their types there. -/
theorem vars_enc (hB : Base O R0.program Re.program C.names R E (elemTy C) Ko C.sig.sig inv bi eq b1 b2)
    (hSo : C.sig.sig.Ok) (hC : Inox.CallPred.Same C.sig.sig.calls R0.program Re.program)
    (hT : TysAt O C.names (TeOf C.elems) (elemTy C) [] [])
    (hcs : ctorsTyOk Re.ctors Re.sorts = true) {env : List Binding} :
    ∀ (r0 re : List (Id × Ty)) (rc : List (Id × Kind)) (vs : List Value) (bs : List Binding),
      varsOk C Re.sorts r0 re rc = true → bind_all (r0.map Prod.fst) vs = .Ok bs →
      List.Forall₂ (fun v T => O.has_type R0.program (.Env [] env) v T = true) vs
        (r0.map Prod.snd) →
      ∃ vs' bs', bind_all (re.map Prod.fst) vs' = .Ok bs' ∧
        (∀ x k, rc.lookup x = some k → ∃ v v', lookup_var bs x = .Ok v ∧ lookup_var bs' x = .Ok v' ∧
          Rel O Re.program C.names R E (elemTy C) Ko C.sig.sig k v v') ∧ ∀ vars,
        List.Forall₂ (fun v T => (OfTy Re.ctors Re.sorts T v ∧
            O.has_type Re.program (.Env [] vars) v T = true ∧ isFnTy T = false) ∨
          (O.has_type Re.program (.Env [] vars) v T = true ∧ isFnTy T = true)) vs'
          (re.map Prod.snd) ∧
        List.Forall₂ (fun v T => FieldFns O Re T v) vs' (re.map Prod.snd)
  | [], [], [], vs, bs, _, _, _ =>
    ⟨[], [], by simp [bind_all], fun x k hl => by simp at hl, fun _ => ⟨.nil, .nil⟩⟩
  | (x, T) :: r0, (y, U) :: re, (z, k) :: rc, v :: vs, bs, h, hb, hg => by
    simp only [varsOk, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, hk⟩, hr⟩ := h
    simp only [List.map, bind_all] at hb
    split at hb
    · next bs0 hb0 =>
      cases hb
      cases hg with
      | cons hv hrest =>
      obtain ⟨v', hrel, hty⟩ := var_enc hB hSo hC hT hcs hk hv
      obtain ⟨vs', bs', hb', hrels, htys⟩ :=
        vars_enc hB hSo hC hT hcs r0 re rc vs bs0 hr hb0 hrest
      refine ⟨v' :: vs', .Binding x v' :: bs', by simp [bind_all, hb'], fun x' k' hl => ?_,
        fun vars => ⟨.cons (.inl (hty vars).1) (htys vars).1, .cons (hty vars).2 (htys vars).2⟩⟩
      by_cases hx : x' = x
      · subst hx
        simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hl
        subst hl
        exact ⟨v, v', by simp [lookup_var], by simp [lookup_var], hrel⟩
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
    elemOk C.names C.sig (elemTy C) C.ranges i = true := by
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
    have hT : elemTy C i = .IntegerType := by simp [elemTy, hl]
    have hk : C.sig.sig.elemKind i = .elem i := by simp [CSig.sig, hn]
    have hf : C.sig.sig.flatElem i = false := by simp [CSig.sig, hn]
    have hq : C.sig.sig.quant i = false := by simp [CSig.sig, hn]
    have he : Inox.Input.tyEq .IntegerType .IntegerType = true := rfl
    simp [elemOk, elemKindAt, hT, hk, hf, hq, he, noBag, foKind]

/-- The types of elements are what the environment without type parameters makes them. -/
theorem elems_at (hO : O.Sound) {C : Coverage} (h : elemsOk C = true) :
    TysAt O C.names (TeOf C.elems) (elemTy C) [] [] := by
  refine .of hO (fun i T hT => ?_) (TysRel.nil _)
  simp only [elemsOk, Bool.and_eq_true] at h
  have := List.all_eq_true.1 h.1 _ hT
  simp only [Bool.and_eq_true] at this
  rw [Inox.Bridge.resolve_empty hO]
  exact (tyEq_eq this.2).symm

theorem calls_same {S : CSig} (h : S.calls = []) (Ps P : Program) :
    Inox.CallPred.Same S.sig.calls Ps P := by
  have hc : ∀ f, S.sig.calls f = none := fun f => by simp [CSig.sig, h]
  constructor <;> simp [Inox.CallPred.Defines, hc]

/-- What `Coverage.encoded` assumes of the programs, where the check holds. -/
theorem base_of (hO : O.Sound) {L : BagLink} {C : Coverage} {R0 Re : InputRead}
    (hTW : O.TypingWF Re.program) (hSo : C.sig.sig.Ok) (hnames : C.names = L.N)
    (hb : bagsCheck L.N L.inv L.bi L.eq L.b1 L.b2 Re.program = true)
    (hsig : sigEmpty C.sig = true) (hel : elemsOk C = true)
    (hF : rangesCheck L.N C.sig C.refs (elemTy C) C.ranges R0.program Re.program = true)
    (hcmp : (C.sig.cmpArgs.isEmpty || R0.extEq == Re.extEq) = true) (hp : C.sig.preds = [])
    (hI : ∀ {R E}, BaseCore O R0.program Re.program C.names R E (elemTy C) (fun _ => False) C.sig.sig
      L.inv L.bi L.eq L.b1 L.b2 → ∀ s args k, (s, args, k) ∈ C.ranges →
        InvAlike O R0.program Re.program C.names R E (elemTy C) (fun _ => False) C.sig.sig s args k)
    (hR : ∀ {R E}, BaseCore O R0.program Re.program C.names R E (elemTy C) (fun _ => False) C.sig.sig
      L.inv L.bi L.eq L.b1 L.b2 → ∀ s args tps, args.length = tps.length →
        PredsAlike O R0.program Re.program C.names R E (elemTy C) (fun _ => False) C.sig.sig
          (fun k x p p' => (k, x, p, p') ∈ refsFor C.refs s args tps) (bind_types tps args [])
            (bind_types tps (encTys C.names args) [])) :
    ∃ R E, Base O R0.program Re.program C.names R E (elemTy C) (fun _ => False) C.sig.sig
      L.inv L.bi L.eq L.b1 L.b2 := by
  rw [hnames] at hI hR ⊢
  obtain ⟨hN, hP, hS, hQ, h1, h2, h12, hW, hoT, hoW⟩ := bagsCheck_sound hb
  simp only [sigEmpty, Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at hsig
  obtain ⟨⟨⟨⟨⟨⟨⟨hc, _⟩, _⟩, hs⟩, _⟩, hpc⟩, hm⟩, hcs⟩ := hsig
  have hc : ∀ c, C.sig.sig.ctors c = none := fun c => by simp [CSig.sig, hc]
  have hpc : ∀ c, C.sig.sig.pctors c = none := fun c => by simp [CSig.sig, hpc]
  have hs : ∀ s, C.sig.sig.sorts s = none := fun s => by simp [CSig.sig, hs]
  have hsorts : ∀ Q : Program, Inox.Typing.SortsIn C.sig.sig.sorts C.sig.sig.invs Q := fun Q => by
    cases Q
    exact fun s _ _ h => by simp [hs] at h
  have ok := fun i => by
    have h := elemOk_all hel i
    simp only [elemOk, Bool.and_eq_true] at h
    exact h
  exact ⟨_, _, base_exists (κ := elemKindAt C.sig) (A := fun _ => true) (oks := fun _ => false)
    hO hTW hN hP hS hW hoT hoW hQ h12 hSo (calls_same hcs _ _)
    { eq := fun _ _ _ h _ => h.elim, refl := fun _ h => h.elim, symm := fun _ _ h _ _ => h.elim
      trans := fun _ _ _ h _ _ _ _ => h.elim }
    (fun _ h => h.elim) (fun _ _ h _ _ _ => h.elim) (fun _ _ h => h.elim)
    (fun c _ _ h => by simp [hc] at h) (fun c _ _ h => by simp [hc] at h)
    (fun c _ _ h => by simp [hpc] at h) (fun c _ _ h => by simp [hpc] at h)
    (fun f g h => by simp [CSig.sig, hm] at h)
    (hsorts _) (hsorts _) (fun i => elemKind_or _ (elemOk_all hel i))
    ⟨fun c _ _ h => by simp [hc] at h, fun c _ _ h => by simp [hpc] at h⟩
    (fun i => (ok i).1.1.2)
    (fun i hi => ⟨fun _ => true, ⟨fun c _ _ h => by simp [hc] at h, fun c _ _ h => by simp [hpc] at h⟩,
      by simpa [hi] using (ok i).1.2⟩)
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
    (fun _ _ _ _ _ ⟨_, h, _⟩ => by simp [hp] at h)⟩

/-- A solution of the input with bags gives one of the encoded input, where the check holds. -/
theorem solution_encoded (hO : O.Sound) {certificate : Logos.Sexp} {R0 Re : InputRead}
    (_hTW0 : O.TypingWF R0.program) (hTW : O.TypingWF Re.program)
    (h : check certificate R0 Re = true) {vs : List Value} (hs : InputSolution O R0 vs) :
    ∃ vs', InputSolution O Re vs' := by
  unfold check at h
  split at h
  · next L _ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnames, hb⟩, hsig⟩, hel⟩, hF⟩, hcs⟩, hcmp⟩, hft0⟩, hftE⟩, huE⟩, hvars⟩, hqs⟩ := h
    have hok := coversRead_ok (Inox.Input.readInput certificate (some L.N))
    generalize Inox.Input.coversRead (Inox.Input.readInput certificate (some L.N)) = C at *
    have hSo := sigOk_sound hok.1
    have hsig' := hsig
    simp only [sigEmpty, Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at hsig'
    obtain ⟨⟨⟨⟨⟨⟨⟨_, hf⟩, hu⟩, _⟩, hfa⟩, _⟩, _⟩, hcalls⟩ := hsig'
    have hFs : C.FunsIn O R0.program Re.program (elemTy C) :=
      ⟨fun f is _ _ _ _ _ _ _ hl _ => by simp [CSig.sig, hf, entryAt] at hl,
        fun f is _ _ hl => by simp [CSig.sig, hu, entryAt] at hl,
        fun f tps _ _ _ _ _ _ _ hl _ => by simp [CSig.sig, hfa, entryOf] at hl⟩
    have hT := elems_at (C := C.plain) hO hel
    obtain ⟨R, E, hB⟩ := base_of (O := O) (C := C.plain) hO hTW hSo hnames hb hsig hel hF hcmp rfl
      (fun hB s args k hr => C.invs hok hB hFs (fun i T h => hT.1 i T h) hr)
      fun hB s args tps hl => C.fields hok hB hFs (fun i T h => hT.1 i T h) hl
    have hB := Coverage.base hok hB hFs
    obtain ⟨hty, _, bs, hbind, hq⟩ := hs
    have htyOf0 : R0.vars.map (fun p => R0.tyOf p.1 p.2) = R0.vars.map Prod.snd := by
      simp [InputRead.tyOf, hft0]
    have htyOfE : Re.vars.map (fun p => Re.tyOf p.1 p.2) = Re.vars.map Prod.snd := by
      simp [InputRead.tyOf, hftE]
    rw [htyOf0] at hty
    obtain ⟨vs', bs', hbind', hrel, htys⟩ := vars_enc hB hSo (calls_same hcalls _ _) hT hcs _ _ _ vs
      bs hvars hbind (hty.imp fun _ _ h => h.elim (·.2.1) (·.1))
    have henc := Coverage.encoded hok hB hFs
      (env := .Env [] bs) (env' := .Env [] bs') hT hrel
      (fun p hp => hq p.1 (queries_fst _ _ _ hqs p hp))
    refine ⟨vs', ?_, (htys []).2, bs', hbind', ?_⟩
    · rw [htyOfE, bindsOf_eq hbind']
      exact (htys _).1
    · intro q hq'
      obtain ⟨p, hp, rfl⟩ := queries_snd _ _ _ hqs q hq'
      exact henc p hp
  · cases h

end

section
-- the typing of function values that the theorems on the encoded input are of: without it, `hinst`
-- would be of the instance `FunTyping.any`
variable [FunTyping]

omit [FunTyping] in
theorem unintTys_of_check {certificate : Logos.Sexp} {R0 Re : InputRead}
    (h : check certificate R0 Re = true) : Re.unintTys = [] := by
  unfold check at h
  split at h
  · simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    exact h.1.1.2
  · cases h

end

end Inox.BagInput
