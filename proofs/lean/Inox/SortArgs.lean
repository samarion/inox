/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.SortClos
import Inox.TypeSubst

/-!
# The values of sorts at refined type arguments

A sort of `ArgSort`, such as `Option[T]` or `List[T]`, whose fields are of its type parameters, of types without type
parameters and of such sorts, may be used at refined type arguments, such as `List[{x : Int | 0 < x}]`, or at type
arguments that hold bags. Its values at these type arguments relate to those of the sort of the encoded program at
the encodings of the type arguments where the values of the type arguments do (`sortArgs_alike`), and a value of the
sort at type arguments is of it at other ones where the values of the first are of the second (`sortArgs_mono`).
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags Inox.Typing Inox.SetOps Inox.Local

/-- The typing at a type that mentions no type parameter is that in an environment of no types. -/
theorem sq_closed {Q : Program} {T : Ty} (hc : Inox.TypeSubst.dsubst Inox.TypeSubst.unitS T = T)
    (tys : List TypeBinding) (vars : List Binding) (v : Value) :
    QEquiv.SQ (.has_type Q (.Env tys vars) v T) (.has_type Q (.Env [] vars) v T) := by
  obtain ⟨ps, hps, hd⟩ := Inox.Equivalent.refl_type (Inox.Equivalent.TEq.self tys) Inox.Equivalent.Diag.nil T
  refine .inr (.step (.has_type (Inox.Equivalent.eqv_refl v) ⟨tys, [], vars, vars, [], rfl, rfl, ps, ?_,
    Inox.Equivalent.Rel.same hd fun x => Inox.Equivalent.lookup_refl vars x fun v _ => Inox.Equivalent.eqv_refl v⟩))
  show pair_type tys [] [] T T = some ps
  rw [(Inox.TypeSubst.free_all (tys1 := tys) (tys2 := []) _).2 T (Nat.lt_succ_self _) hc]
  exact hps

/-- Whether the type `t` of the kind `k` is a primitive type or a sort without type arguments. -/
def closedField (N : Names) : Ty → Kind → Bool
  | .IntegerType, .int | .BooleanType, .bool => true
  | .UnitType, .prim _ | .CharType, .prim _ | .RealType, .prim _ | .StringType, .prim _ | .BVType _ _, .prim _
  | .FPType _ _, .prim _ | .RoundingModeType, .prim _ => true
  | .ADTType s [], .adt _ => s != N.wbag
  | _, _ => false

theorem closedField_sound {N : Names} {t : Ty} {k : Kind} (h : closedField N t k = true) :
    (erase t = t ∧ (∀ σ, tsubst σ t = t) ∧ (∀ ks, substKind ks k = k) ∧ (∀ ts, t ≠ .TupleType ts) ∧
      encTy N t = t ∧ noBag N t = true) ∧ ∀ {O : Oracle}, O.Sound → ClosedTy O t := by
  have cl : ∀ {t : Ty}, tyClosed t = true → Inox.TypeSubst.dsubst Inox.TypeSubst.unitS t = t →
      ∀ {O : Oracle}, O.Sound → ClosedTy O t := fun h1 h2 _ hO =>
    ⟨fun tys => Inox.Local.resolve_closed hO tys h1, fun _ tys vars v => sq_closed h2 tys vars v⟩
  unfold closedField at h
  split at h
  case h_10 s s' =>
    have hs : s ≠ N.wbag := by simpa using h
    exact ⟨⟨rfl, fun _ => by simp only [tsubst, tsubsts], fun _ => by simp only [substKind], fun _ => by simp,
      by simp only [encTy, encTys], by simp only [noBag, noBags, Bool.and_true]; exact h⟩, cl rfl rfl⟩
  case h_11 => cases h
  all_goals exact ⟨⟨rfl, fun _ => by simp only [tsubst], fun _ => by simp only [substKind], fun _ => by simp,
    by simp only [encTy], rfl⟩, cl rfl rfl⟩

/-- The types without type parameters of the fields of `ArgSort`, whose values are the same after the encoders. -/
def ArgField (S : Sig) (N : Names) (t : Ty) (k : Kind) : Prop :=
  closedField N t k = true ∧ PureTy S.sorts S.ok (Inox.CallPred.Pred S.calls) [] t ∧ k = pureKind S.paramKind t

/-- The sort `s` of the type parameters `tps` may be used at type arguments with refinements: it is one of a set of
sorts whose fields are of these sorts, of their type parameters and of types of `ArgField`. -/
def ArgSort (S : Sig) (N : Names) (s : Id) (tps : List Id) : Prop :=
  ∃ D, FieldSorts S N (ArgField S N) D ∧ D s tps

theorem ArgField.base {S : Sig} {N : Names} : FieldBase N (ArgField S N) := fun _ _ h => (closedField_sound h.1).1

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id}

/-- The values of the type `T` below the size `n` in the environment `tys`, and those of `T'` in `tys'`, relate, and
the types are `U`, and its encoding, without their refinements. -/
structure ClosAlike (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (n : Nat) (tys tys' : List TypeBinding)
    (T T' : Ty) (k : Kind) (U : Ty) : Prop where
  eS : erase (O.resolve tys T) = U
  eP : erase (O.resolve tys' T') = encTy N U
  nb : noBag N U = true
  wfS : ∀ vars v, sizeOf v < n → O.WF (.has_type Ps (.Env tys vars) v T)
  wfP : ∀ vars v, sizeOf v < n → O.WF (.has_type P (.Env tys' vars) v T')
  fwd : ∀ vars vars' v, sizeOf v < n → O.has_type Ps (.Env tys vars) v T = true →
    ∃ v', Rel O P N R E T0 S k v v' ∧ O.has_type P (.Env tys' vars') v' T' = true
  back : ∀ vars vars' v', sizeOf v' < n → O.has_type P (.Env tys' vars') v' T' = true →
    ∃ v, Rel O P N R E T0 S k v v' ∧ O.has_type Ps (.Env tys vars) v T = true

theorem ClosAlike.args {n : Nat} {tys tys' : List TypeBinding} (hO : O.Sound) {args args' : List Ty}
    {ks : List Kind} {Us : List Ty} (h : Clos4 (ClosAlike O Ps P N R E T0 S n tys tys') args args' ks Us) :
    erase_all (O.resolve_all tys args) = Us ∧ erase_all (O.resolve_all tys' args') = encTys N Us ∧
      noBags N Us = true := by
  induction h with
  | nil => rw [hO.resolve_all, hO.resolve_all]; simp only [erase_all, encTys, noBags, and_self]
  | cons h _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [hO.resolve_all, hO.resolve_all]
    simp only [erase_all, encTys, noBags, h1, h2, h3, h.eS, h.eP, h.nb, Bool.and_self, and_self]

/-- The typing of the fields `ps` is well-founded where that of each of their types is. -/
theorem wf_fields {Q : Program} {tys : List TypeBinding} {n : Nat} : ∀ {ps : List Param},
    (∀ p ∈ ps, ∀ vars v, sizeOf v < n → O.WF (.has_type Q (.Env tys vars) v (paramTy p))) →
      ∀ vars vs, (∀ v ∈ vs, sizeOf v < n) → O.WF (.params_have_types Q (.Env tys vars) vs ps)
  | [], _, _, [], _ => ⟨_, .params_nil⟩
  | [], _, _, _ :: _, _ => ⟨false, Oracle.Det.step fun qa _ => by simp only [Oracle.rhsWith]⟩
  | _ :: _, _, _, [], _ => ⟨false, Oracle.Det.step fun qa _ => by simp only [Oracle.rhsWith]⟩
  | .Param x t :: ps, h, vars, v :: vs, hs =>
    .params_cons (h _ List.mem_cons_self vars v (hs _ List.mem_cons_self))
      (wf_fields (fun p hp => h p (List.mem_cons_of_mem _ hp)) _ vs fun v hv => hs v (List.mem_cons_of_mem _ hv))

/-- The typing of the values of a sort without an invariant is well-founded where that of their fields is. -/
theorem wf_sort {Q : Program} {tys : List TypeBinding} {s : Id} {tps : List Id} {args : List Ty} {n : Nat}
    (hs : SortDef Q s tps none) (hf : ∀ m, n = m + 1 → ∀ c ps, CtorDef Q c s ps → ∀ p ∈ ps, ∀ vars v, sizeOf v < m →
      O.WF (.has_type Q (.Env (bind_types tps args tys) vars) v (paramTy p))) (vars : List Binding) (v : Value)
    (hv : sizeOf v < n) : O.WF (.has_type Q (.Env tys vars) v (.ADTType s args)) := by
  cases n with
  | zero => exact absurd hv (Nat.not_lt_zero _)
  | succ m =>
  cases v with
  | ADTV c ts vs =>
    rcases Q with ⟨fs, cs, ss, is, eqs, ft⟩
    obtain ⟨s3, eqf, hs⟩ := hs
    refine wf_adt fun c1 s2 fields s4 tparams inv' eqf' hc hs' hss _ => ?_
    rw [hs] at hs'
    cases hs'
    subst hss
    obtain ⟨β, d⟩ := wf_fields (O := O) (hf m rfl c fields ⟨_, hc⟩) [] vs fun v hv' => by
      have := List.sizeOf_lt_of_mem hv'
      simp at hv
      omega
    exact ⟨β, d, fun _ _ h => by cases h⟩
  | _ => wf_leaf

/-- The fields of a constructor relate where the values of their types do. -/
theorem fields_clos_alike (hO : O.Sound) (hT : O.Answered) {n : Nat} {tys tys' : List TypeBinding}
    {ps : List Param} {ks : List Kind} {Us : List Ty}
    (h : FieldsClos (fun F k U => ClosAlike O Ps P N R E T0 S n tys tys' F F k U) ps ks Us) :
    (∀ p ∈ ps, (∀ vars v, sizeOf v < n → O.WF (.has_type Ps (.Env tys vars) v (paramTy p))) ∧
      ∀ vars v, sizeOf v < n → O.WF (.has_type P (.Env tys' vars) v (paramTy p))) ∧
    (∀ vars vars' vs, (∀ v ∈ vs, sizeOf v < n) → O.params_have_types Ps (.Env tys vars) vs ps = true →
      ∃ vs', Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') ∧
        O.params_have_types P (.Env tys' vars') vs' ps = true) ∧
      ∀ vars vars' vs', (∀ v ∈ vs', sizeOf v < n) → O.params_have_types P (.Env tys' vars') vs' ps = true →
        ∃ vs, Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') ∧
          O.params_have_types Ps (.Env tys vars) vs ps = true := by
  have nil : ∀ {Q : Program} {env : Env}, O.params_have_types Q env [] [] = true := fun {Q env} =>
    hT.params_up hO (by simp only [Oracle.rhsWith])
  induction h with
  | nil =>
    refine ⟨by simp, fun vars vars' vs _ hv => ?_, fun vars vars' vs _ hv => ?_⟩ <;>
    · have := Inox.Typing.params_have_types_length hO _ _ hv
      simp only [List.length_nil, List.length_eq_zero_iff] at this
      subst this
      exact ⟨[], .tupleNil, nil⟩
  | @cons x F U k ps ks Us h _ ih =>
    refine ⟨fun p hp => ?_, fun vars vars' vs hs hv => ?_, fun vars vars' vs hs hv => ?_⟩
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨h.wfS, h.wfP⟩
      · exact ih.1 p hp
    · obtain ⟨u, us, rfl, h1, h2⟩ := (params_parts hO hT _ _ _ _ _ _).1 hv
      obtain ⟨u', r1, t1⟩ := h.fwd vars vars' u (hs _ List.mem_cons_self) h1
      obtain ⟨us', r2, t2⟩ := ih.2.1 _ (.Binding x u' :: vars') us (fun v hv => hs v (List.mem_cons_of_mem _ hv)) h2
      exact ⟨u' :: us', .tupleCons r1 r2, (params_parts hO hT _ _ _ _ _ _).2 ⟨_, _, rfl, t1, t2⟩⟩
    · obtain ⟨u, us, rfl, h1, h2⟩ := (params_parts hO hT _ _ _ _ _ _).1 hv
      obtain ⟨u', r1, t1⟩ := h.back vars vars' u (hs _ List.mem_cons_self) h1
      obtain ⟨us', r2, t2⟩ := ih.2.2 (.Binding x u' :: vars) _ us (fun v hv => hs v (List.mem_cons_of_mem _ hv)) h2
      exact ⟨u' :: us', .tupleCons r1 r2, (params_parts hO hT _ _ _ _ _ _).2 ⟨_, _, rfl, t1, t2⟩⟩

/-- The definition of a sort of the signature in a program that has its sorts. -/
theorem SortsIn.defs {Q : Program} (hQ : SortsIn S.sorts S.invs Q) {s : Id} {tps : List Id}
    {ctors : List (Id × List Param)} (hd : S.sorts s = some (tps, ctors)) (hi : S.invs s = none) :
    SortDef Q s tps none ∧ (∀ c ps, (c, ps) ∈ ctors → CtorDef Q c s ps) ∧
      ∀ c ps, CtorDef Q c s ps → (c, ps) ∈ ctors := by
  cases Q
  obtain ⟨h1, h2, h3⟩ := hQ s tps ctors hd
  rw [hi] at h1
  exact ⟨⟨_, _, h1⟩, fun c ps h => ⟨_, h2 c ps h⟩, fun c ps ⟨c1, h⟩ => h3 c c1 ps h⟩

/-- The values of a sort relate where those of its type arguments do, and those of its fields below a smaller size. -/
theorem sort_clos_alike (hO : O.Sound) (hT : O.Answered) (hsS : SortsIn S.sorts S.invs Ps)
    (hsP : SortsIn S.sorts S.invs P) {n : Nat} {tys tys' : List TypeBinding} {s : Id} {tps : List Id}
    {ctors : List (Id × List Param)} {args args' : List Ty} {ks : List Kind} {Us : List Ty}
    (hd : S.sorts s = some (tps, ctors)) (hi : S.invs s = none) (nw : s ≠ N.wbag)
    (ha : Clos4 (ClosAlike O Ps P N R E T0 S n tys tys') args args' ks Us)
    (hf : ∀ m, n = m + 1 → ∀ c ps, (c, ps) ∈ ctors → ∃ fs, S.pctors c = some (s, fs) ∧
      FieldsClos (fun F k U => ClosAlike O Ps P N R E T0 S m (bind_types tps args tys) (bind_types tps args' tys') F F k U)
        ps ((substFields ks fs).map Prod.snd) (tsubsts (argS tps Us) (param_types ps))) :
    ClosAlike O Ps P N R E T0 S n tys tys' (.ADTType s args) (.ADTType s args') (.app s ks) (.ADTType s Us) := by
  obtain ⟨e1, e2, e3⟩ := ClosAlike.args hO ha
  obtain ⟨sS, cS, cS'⟩ := SortsIn.defs hsS hd hi
  obtain ⟨sP, cP, cP'⟩ := SortsIn.defs hsP hd hi
  have size : ∀ {m c ts} {vs : List Value}, sizeOf (Value.ADTV c ts vs) < m + 1 → ∀ v ∈ vs, sizeOf v < m := by
    intro m c ts vs hs v hv
    have := List.sizeOf_lt_of_mem hv
    simp at hs
    omega
  refine ⟨by rw [hO.resolve]; simp only [erase, e1], by rw [hO.resolve]; simp only [erase, encTy, e2],
    by simp only [noBag, e3, Bool.and_true, bne_iff_ne]; exact nw,
    wf_sort sS fun m hm c ps hc p hp => ?_, wf_sort sP fun m hm c ps hc p hp => ?_, fun vars vars' v hs hv => ?_,
    fun vars vars' v hs hv => ?_⟩
  · obtain ⟨_, _, hF⟩ := hf m hm c ps (cS' c ps hc)
    exact ((fields_clos_alike hO hT hF).1 p hp).1
  · obtain ⟨_, _, hF⟩ := hf m hm c ps (cP' c ps hc)
    exact ((fields_clos_alike hO hT hF).1 p hp).2
  · obtain ⟨c, ps, vs, rfl, hcd, hv⟩ := (sort_typed_iff hO hT sS).1 hv
    cases n with
    | zero => exact absurd hs (Nat.not_lt_zero _)
    | succ n =>
    obtain ⟨fs, h1, hF⟩ := hf n rfl c ps (cS' c ps hcd)
    obtain ⟨vs', hr, t⟩ := (fields_clos_alike hO hT hF).2.1 [] [] vs (size hs) hv
    exact ⟨.ADTV c (erase_all (O.resolve_all tys' args')) vs', .app h1 hr (by rw [e1, e2]) (by rw [e1]; exact e3),
      (sort_typed_iff hO hT sP).2 ⟨c, ps, vs', rfl, cP c ps (cS' c ps hcd), t⟩⟩
  · obtain ⟨c, ps, vs, rfl, hcd, hv⟩ := (sort_typed_iff hO hT sP).1 hv
    cases n with
    | zero => exact absurd hs (Nat.not_lt_zero _)
    | succ n =>
    obtain ⟨fs, h1, hF⟩ := hf n rfl c ps (cP' c ps hcd)
    obtain ⟨vs', hr, t⟩ := (fields_clos_alike hO hT hF).2.2 [] [] vs (size hs) hv
    exact ⟨.ADTV c (erase_all (O.resolve_all tys args)) vs', .app h1 hr (by rw [e1, e2]) (by rw [e1]; exact e3),
      (sort_typed_iff hO hT sS).2 ⟨c, ps, vs', rfl, cS c ps (cP' c ps hcd), t⟩⟩

/-- The values of the type arguments `args`, `args'` relate at the kinds `ks`. -/
def ArgsAlike (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (args args' : List Ty) (ks : List Kind) : Prop :=
  ∀ (j : Nat) A A' k, args[j]? = some A → args'[j]? = some A' → ks[j]? = some k →
    TypedAlike O Ps P N R E T0 S [] [] A A' k ∧ erase A' = encTy N (erase A)

/-- The typing at a type that the environment leaves as it is doesn't depend on the variables. -/
theorem ClosedTy.vars (hO : O.Sound) (hT : O.Answered) {t : Ty} (hc : ClosedTy O t) (he : erase t = t)
    (Q : Program) (tys tys' : List TypeBinding) (vars vars' : List Binding) (v : Value) :
    O.has_type Q (.Env tys vars) v t = O.has_type Q (.Env tys' vars') v t :=
  (hT.respecting _ _ (hc.2 Q tys vars v)).trans
    ((has_type_vars hO hT he Q vars vars' v).trans (hT.respecting _ _ (hc.2 Q tys' vars' v)).symm)

/-- **The values of a sort at type arguments `args` of the input and `args'` of the encoded program**, whose values
relate, relate to each other. The sort may be recursive. -/
theorem sortArgs_alike (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hC : Inox.CallPred.Same S.calls Ps P) (hT : O.Answered)
    {s : Id} {tps : List Id} (hs : ArgSort S N s tps) {args args' : List Ty} {ks : List Kind}
    (hl : args.length = tps.length) (hl' : args'.length = tps.length) (hk : ks.length = tps.length)
    (hn : noBags N (erase_all args) = true) (ha : ArgsAlike O Ps P N R E T0 S args args' ks) :
    TypedAlike O Ps P N R E T0 S [] [] (.ADTType s args) (.ADTType s args') (.app s ks) := by
  have hO := hB.sound
  have r0 := Inox.Bridge.resolve_empty hO
  obtain ⟨D, hD, hs⟩ := hs
  have key : ∀ n, ClosAlike O Ps P N R E T0 S n [] [] (.ADTType s args) (.ADTType s args') (.app s ks)
      (.ADTType s (args.map erase)) := fun n => by
    refine (fieldTy_induct (G := ClosAlike O Ps P N R E T0 S) ArgField.base hD ?_ ?_ ?_ ?_ ?_ ?_ n).2 hs hl
      (Clos4.of_each (by rw [hl', hl]) (by rw [hk, hl]) fun j A A' k h1 h2 h3 => ?_)
    · exact fun n tys tys' T T' k U h => ⟨h.eS, h.eP, h.nb, fun vars v hs => h.wfS vars v (by omega),
        fun vars v hs => h.wfP vars v (by omega), fun vars vars' v hs => h.fwd vars vars' v (by omega),
        fun vars vars' v hs => h.back vars vars' v (by omega)⟩
    · intro n tys tys' a y y' T T' u u' k U h1 h2 h
      refine ⟨by rw [hO.resolve]; simp only [h1, h.eS], by rw [hO.resolve]; simp only [h2, h.eP], h.nb,
        fun vars v hs => ?_, fun vars v hs => ?_, fun vars vars' v hs hv => ?_, fun vars vars' v hs hv => ?_⟩
      · obtain ⟨β, d⟩ := h.wfS [] v hs
        exact ⟨β, d.of_rhs fun qa => Oracle.rhsWith_tparam (env := .Env tys vars) qa h1⟩
      · obtain ⟨β, d⟩ := h.wfP [] v hs
        exact ⟨β, d.of_rhs fun qa => Oracle.rhsWith_tparam (env := .Env tys' vars) qa h2⟩
      · rw [tparam_typed_iff hO hT h1] at hv
        obtain ⟨v', r, t⟩ := h.fwd [] [] v hs hv
        exact ⟨v', r, by rw [tparam_typed_iff hO hT h2]; exact t⟩
      · rw [tparam_typed_iff hO hT h2] at hv
        obtain ⟨v', r, t⟩ := h.back [] [] v hs hv
        exact ⟨v', r, by rw [tparam_typed_iff hO hT h1]; exact t⟩
    · intro n tys tys' t k ⟨hf, hp, e⟩
      subst e
      obtain ⟨⟨h1, -, -, -, h2, h3⟩, hc⟩ := closedField_sound hf
      have hc := hc hO
      have h := pure_alike hB hSo hC (tys := tys) (tys' := tys') hp
      exact ⟨by rw [hc.1, h1], by rw [hc.1, h1, h2], h3, fun vars v _ => h.wfS vars v, fun vars v _ => h.wfP vars v,
        fun vars vars' v _ hv => let ⟨v', t, r⟩ := h.fwd vars vars' v hv; ⟨v', r, t⟩,
        fun vars vars' v _ hv => let ⟨v', t, r⟩ := h.back vars vars' v hv; ⟨v', r, t⟩⟩
    · intro n tys tys'
      have h := nil_alike (O := O) (Ps := Ps) (P := P) (N := N) (R := R) (E := E) (T0 := T0) (S := S) hO
        (tys := tys) (tys' := tys')
      refine ⟨by rw [hO.resolve]; dsimp only; rw [hO.resolve_all]; simp only [erase, erase_all],
        by rw [hO.resolve]; dsimp only; rw [hO.resolve_all]; simp only [erase, erase_all, encTy, encTys],
        by simp only [noBag, noBags], fun vars v _ => h.wfS vars v, fun vars v _ => h.wfP vars v,
        fun vars vars' v _ hv => let ⟨v', t, r⟩ := h.fwd vars vars' v hv; ⟨v', r, t⟩,
        fun vars vars' v _ hv => let ⟨v', t, r⟩ := h.back vars vars' v hv; ⟨v', r, t⟩⟩
    · intro n tys tys' t t' ts ts' k ks U Us h hr
      have h1 := hr.eS
      have h2 := hr.eP
      have h3 := hr.nb
      rw [hO.resolve] at h1 h2
      simp only [erase, encTy, Ty.TupleType.injEq] at h1 h2
      simp only [noBag] at h3
      have wf : ∀ {Q : Program} {env : Env} {t : Ty} {ts : List Ty},
          (∀ v, sizeOf v < n → O.WF (.has_type Q env v t)) →
          (∀ v, sizeOf v < n → O.WF (.has_type Q env v (.TupleType ts))) → ∀ v, sizeOf v < n →
            O.WF (.has_type Q env v (.TupleType (t :: ts))) :=
        fun h1 h2 v hs => tuple_wf hO (fun x hx => h1 x (by omega)) fun x hx => h2 x (by omega)
      refine ⟨by rw [hO.resolve]; dsimp only; rw [hO.resolve_all]; simp only [erase, erase_all, h.eS, h1],
        by rw [hO.resolve]; dsimp only; rw [hO.resolve_all]; simp only [erase, erase_all, encTy, encTys, h.eP, h2],
        by simp only [noBag, noBags, h.nb, h3, Bool.and_self], fun vars => wf (h.wfS vars) (hr.wfS vars),
        fun vars => wf (h.wfP vars) (hr.wfP vars), fun vars vars' v hs hv => ?_, fun vars vars' v hs hv => ?_⟩
      · obtain ⟨u, us, rfl, t1, t2⟩ := (tuple_cons_iff hO hT).1 hv
        simp only [Value.TupleV.sizeOf_spec, List.cons.sizeOf_spec] at hs
        obtain ⟨u', r1, t1⟩ := h.fwd vars vars' u (by omega) t1
        obtain ⟨W', r2, t2⟩ := hr.fwd vars vars' (.TupleV us) (by simp only [Value.TupleV.sizeOf_spec]; omega) t2
        obtain ⟨_, us', e, rfl⟩ := rel_tuple_inv r2 rfl
        cases e
        exact ⟨_, .tupleCons r1 r2, (tuple_cons_iff hO hT).2 ⟨_, _, rfl, t1, t2⟩⟩
      · obtain ⟨u, us, rfl, t1, t2⟩ := (tuple_cons_iff hO hT).1 hv
        simp only [Value.TupleV.sizeOf_spec, List.cons.sizeOf_spec] at hs
        obtain ⟨u', r1, t1⟩ := h.back vars vars' u (by omega) t1
        obtain ⟨W', r2, t2⟩ := hr.back vars vars' (.TupleV us) (by simp only [Value.TupleV.sizeOf_spec]; omega) t2
        obtain ⟨us', _, rfl, e⟩ := rel_tuple_inv r2 rfl
        cases e
        exact ⟨_, .tupleCons r1 r2, (tuple_cons_iff hO hT).2 ⟨_, _, rfl, t1, t2⟩⟩
    · exact fun n tys tys' s tps ctors args args' ks Us hd hi hw _ ha hf =>
        sort_clos_alike hO hT hB.sortsS hB.sortsP hd hi hw ha fun m hm c ps hc =>
          let ⟨fs, h1, _, h2⟩ := hf m hm c ps hc; ⟨fs, h1, h2⟩
    · obtain ⟨h, e⟩ := ha j A A' k h1 h2 h3
      exact ⟨by rw [r0], by rw [r0, e], noBags_at hn h1, fun vars v _ => h.wfS vars v, fun vars v _ => h.wfP vars v,
        fun vars vars' v _ hv => let ⟨v', t, r⟩ := h.fwd vars vars' v hv; ⟨v', r, t⟩,
        fun vars vars' v _ hv => let ⟨v', t, r⟩ := h.back vars vars' v hv; ⟨v', r, t⟩⟩
  exact .of_below hO fun n => ⟨fun vars v hs => (key n).wfS vars v hs, fun vars v hs => (key n).wfP vars v hs,
    fun vars vars' v hs hv => let ⟨v', r, t⟩ := (key n).fwd vars vars' v hs hv
      ⟨v', hO.det_true ((key (sizeOf v' + 1)).wfP vars' v' (Nat.lt_succ_self _)) t, r⟩,
    fun vars vars' v hs hv => let ⟨v', r, t⟩ := (key n).back vars vars' v hs hv
      ⟨v', hO.det_true ((key (sizeOf v' + 1)).wfS vars v' (Nat.lt_succ_self _)) t, r⟩⟩

/-- A value of a sort at the type arguments `args` is of it at type arguments `args'` of the same erasure where the
values of each type argument of `args` are of that of `args'`. -/
theorem sortArgs_mono (hO : O.Sound) (hT : O.Answered) {Q : Program} (hsQ : SortsIn S.sorts S.invs Q)
    {s : Id} {tps : List Id} (hs : ArgSort S N s tps) {args args' : List Ty}
    (hl : args.length = tps.length) (hl' : args'.length = tps.length)
    (ha : ∀ (j : Nat) A A', args[j]? = some A → args'[j]? = some A' → erase A' = erase A ∧ ∀ vars vars' v,
      O.has_type Q (.Env [] vars) v A = true → O.has_type Q (.Env [] vars') v A' = true)
    (vars : List Binding) (v : Value) (hv : O.has_type Q (.Env [] vars) v (.ADTType s args) = true) :
    O.has_type Q (.Env [] vars) v (.ADTType s args') = true := by
  have r0 := Inox.Bridge.resolve_empty hO
  obtain ⟨D, hD, hs⟩ := hs
  let G : Nat → List TypeBinding → List TypeBinding → Ty → Ty → Kind → Ty → Prop := fun n tys tys' T T' _ _ =>
    erase (O.resolve tys' T') = erase (O.resolve tys T) ∧ ∀ vars vars' v, sizeOf v < n →
      O.has_type Q (.Env tys vars) v T = true → O.has_type Q (.Env tys' vars') v T' = true
  refine ((fieldTy_induct (G := G) ArgField.base hD ?_ ?_ ?_ ?_ ?_ ?_ (sizeOf v + 1)).2 hs hl
    (Clos4.of_each (U := id) (ks := args.map fun _ => .int) (by rw [hl', hl]) (by simp) fun j A A' k h1 h2 _ =>
      ⟨by rw [r0, r0]; exact (ha j A A' h1 h2).1, fun vars vars' v _ => (ha j A A' h1 h2).2 vars vars' v⟩)).2
        vars vars v (Nat.lt_succ_self _) hv
  · exact fun n tys tys' T T' k U h => ⟨h.1, fun vars vars' v hs => h.2 vars vars' v (by omega)⟩
  · intro n tys tys' a y y' T T' u u' k U h1 h2 h
    refine ⟨by rw [hO.resolve, hO.resolve]; simp only [h1, h2, h.1], fun vars vars' v hs hv => ?_⟩
    rw [tparam_typed_iff hO hT h1] at hv
    rw [tparam_typed_iff hO hT h2]
    exact h.2 [] [] v hs hv
  · intro n tys tys' t k ⟨hf, _⟩
    obtain ⟨⟨h1, _⟩, hc⟩ := closedField_sound hf
    have hc := hc hO
    exact ⟨by rw [hc.1, hc.1], fun vars vars' v _ hv => (hc.vars hO hT h1 Q tys' tys vars' vars v).trans hv⟩
  · intro n tys tys'
    refine ⟨by rw [hO.resolve, hO.resolve]; dsimp only; rw [hO.resolve_all, hO.resolve_all], fun vars vars' v _ hv => ?_⟩
    cases (nil_typed hO _ _ _).2.1 hv
    exact (nil_typed hO _ _ _).2.2 rfl
  · intro n tys tys' t t' ts ts' k ks U Us h hr
    have h1 := hr.1
    rw [hO.resolve, hO.resolve] at h1
    simp only [erase, Ty.TupleType.injEq] at h1
    refine ⟨by rw [hO.resolve, hO.resolve]; dsimp only; rw [hO.resolve_all, hO.resolve_all]; simp only [erase, erase_all, h.1, h1],
      fun vars vars' v hs hv => ?_⟩
    obtain ⟨u, us, rfl, t1, t2⟩ := (tuple_cons_iff hO hT).1 hv
    simp only [Value.TupleV.sizeOf_spec, List.cons.sizeOf_spec] at hs
    exact (tuple_cons_iff hO hT).2 ⟨_, _, rfl, h.2 vars vars' u (by omega) t1,
      hr.2 vars vars' (.TupleV us) (by simp only [Value.TupleV.sizeOf_spec]; omega) t2⟩
  · intro n tys tys' s tps ctors args args' ks Us hd hi _ hla ha hf
    obtain ⟨sQ, cQ, cQ'⟩ := SortsIn.defs hsQ hd hi
    have e : erase_all (O.resolve_all tys' args') = erase_all (O.resolve_all tys args) := by
      clear hf hla
      induction ha with
      | nil => rw [hO.resolve_all, hO.resolve_all]
      | cons h _ ih => rw [hO.resolve_all, hO.resolve_all]; simp only [erase_all, h.1, ih]
    refine ⟨by rw [hO.resolve, hO.resolve]; simp only [erase, e], fun vars vars' v hs hv => ?_⟩
    obtain ⟨c, ps, vs, rfl, hcd, hv⟩ := (sort_typed_iff hO hT sQ).1 hv
    cases n with
    | zero => exact absurd hs (Nat.not_lt_zero _)
    | succ n =>
    obtain ⟨fs, -, -, hF⟩ := hf n rfl c ps (cQ' c ps hcd)
    refine (sort_typed_iff hO hT sQ).2 ⟨c, ps, vs, by rw [e], hcd, ?_⟩
    have sz : ∀ v ∈ vs, sizeOf v < n := fun v hv => by
      have := List.sizeOf_lt_of_mem hv
      simp at hs
      omega
    have fields : ∀ {ps ks Us}, FieldsClos (fun F k U => G n (bind_types tps args tys) (bind_types tps args' tys') F F k U)
        ps ks Us → ∀ vars vars' vs, (∀ v ∈ vs, sizeOf v < n) →
          O.params_have_types Q (.Env (bind_types tps args tys) vars) vs ps = true →
            O.params_have_types Q (.Env (bind_types tps args' tys') vars') vs ps = true := by
      intro ps ks Us h
      induction h with
      | nil =>
        intro vars vars' vs _ hv
        have := Inox.Typing.params_have_types_length hO _ _ hv
        simp only [List.length_nil, List.length_eq_zero_iff] at this
        subst this
        exact hT.params_up hO (by simp only [Oracle.rhsWith])
      | cons h _ ih =>
        intro vars vars' vs hs hv
        obtain ⟨u, us, rfl, h1, h2⟩ := (params_parts hO hT _ _ _ _ _ _).1 hv
        exact (params_parts hO hT _ _ _ _ _ _).2 ⟨_, _, rfl, h.2 vars vars' u (hs _ List.mem_cons_self) h1,
          ih _ _ us (fun v hv => hs v (List.mem_cons_of_mem _ hv)) h2⟩
    exact fields hF [] [] vs sz hv

end

end Inox.Encoded
