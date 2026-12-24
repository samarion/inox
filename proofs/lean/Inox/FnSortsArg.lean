/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.FnTyAdmits
import Inox.DataResults
import Inox.SortClosDet

/-!
# Sorts whose fields hold functions, at the arguments of functions

A function may take values of a sort whose fields hold functions, such as a box of a function. The types of
`FnsTy` hold such sorts (`FnsTy.sort`), and `fnTy_alike`, `fnTy_det`, `fnTy_back` and `fnTy_admits` take what
they need of them: their values and those of their encodings correspond in both directions, are the same where
these are, with the same answers, and are typed in the input where their encodings are and they check, and the
typing of the input at them is determined.

For the sorts of `DataSorts`, whose fields are of types of `DataTy`, `sorts_det`, `sorts_sameAns` and `sorts_back`
give determined typing, the same answers and typing back where the types of the fields have them, by inductions on
the size of the values, as sorts may be recursive; `fnSorts_alike` gives both directions and sameness for the sorts
of `FnSorts`, whose fields hold functions of types of functions that take no such sorts, where the encoded program
admits the encodings of the functions of these types. `exactAdmits_of` puts them together.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.SetOps Inox.Bags Inox.Typing Inox.Local

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}

/-! ## Determined typing -/

/-- The typing of the values below the size `n` at the type `t` of the program `Q` is determined. -/
def DetBelow (O : Oracle) (Q : Program) (t : Ty) (n : Nat) : Prop :=
  ∀ v, sizeOf v < n → O.WFC (.has_type Q (.Env [] []) v t)

theorem tuple_detBelow (hT : O.Answered) {Q : Program} {t : Ty} {ts : List Ty} {n : Nat} (h : DetBelow O Q t n)
    (hr : DetBelow O Q (.TupleType ts) n) : DetBelow O Q (.TupleType (t :: ts)) n := by
  intro v hs
  cases v with
  | TupleV vs =>
    refine wfc_of hT fun qa1 qa2 h1 h2 e => ?_
    simp only [Oracle.rhsWith] at e ⊢
    suffices w : O.WFC (.have_types Q (.Env [] []) vs (t :: ts)) by
      rw [wfc_answer hT h1 w] at e
      rwa [wfc_answer hT h2 w]
    cases vs with
    | nil => exact Oracle.WFC.leaf fun _ _ => by simp only [Oracle.rhsWith]
    | cons v vs =>
      have s1 : sizeOf v < n := by
        simp only [Value.TupleV.sizeOf_spec, List.cons.sizeOf_spec] at hs; omega
      have s2 : sizeOf (Value.TupleV vs) < n := by
        simp only [Value.TupleV.sizeOf_spec, List.cons.sizeOf_spec] at hs ⊢; omega
      have w := hT.wfc_asked (r := .have_types Q (.Env [] []) vs ts)
        (fun qa => by simp only [Oracle.rhsWith]) (hr (.TupleV vs) s2)
      refine wfc_of hT fun qa1 qa2 h1 h2 e => ?_
      simp only [Oracle.rhsWith] at e ⊢
      rw [wfc_answer hT h1 (h v s1), wfc_answer hT h1 w] at e
      rwa [wfc_answer hT h2 (h v s1), wfc_answer hT h2 w]
  | _ => exact Oracle.WFC.leaf fun _ _ => by simp only [Oracle.rhsWith]

/-- The typing of the values of the fields of a constructor below a size is determined where that of each
field is. -/
theorem fields_detBelow (hO : O.Sound) (hT : O.Answered) {tps : List Id} {args : List Ty} {n : Nat}
    (hl : args.length = tps.length) {field : Ty → Kind → Prop} (hfe : ∀ T k, field T k → erase T = T)
    (hf : ∀ T k, field T k → DetBelow O Ps T n) :
    ∀ {ps ps' : List Param} {ks : List Kind}, FieldsEnc N (fun _ _ _ _ => False) field tps args ps ps' ks →
      ∀ vs : List Value, (∀ v ∈ vs, sizeOf v < n) → ∀ vars,
        O.WFC (.params_have_types Ps (.Env (bind_types tps args []) vars) vs ps) := by
  intro ps ps' ks h
  induction h with
  | nil => exact fun vs _ vars => wfc_params_nil _ _
  | @cons x x' F F' B k ps ps' ks hF hk _ ih =>
    cases hF with
    | refine _ hx => exact hx.elim
    | base hB =>
    intro vs hs vars
    have tS := field_typing hO hT hl hB (hfe _ _ hk)
    refine wfc_params_cons hT (fun v hv => wfc_sq hT (QEquiv.sq_equivalence.symm (tS Ps vars v).2)
      (hf _ _ hk v (hs v hv))) fun v us e => ?_
    subst e
    exact ih us (fun w hw => hs w (List.mem_cons_of_mem _ hw)) (.Binding x v :: vars)

/-- The typing of the values of a sort without invariant below a size is determined where that of its fields is
below the size. -/
theorem sort_detBelow (hO : O.Sound) (hT : O.Answered) {s : Id} {args : List Ty} {k : Kind} {tps : List Id}
    {n : Nat} {field : Ty → Kind → Prop} (h : SortEnc Ps P N S (fun _ _ _ _ => False) field s args k tps)
    (hi : S.invs s = none) (hfe : ∀ T k, field T k → erase T = T) (hf : ∀ T k, field T k → DetBelow O Ps T n) :
    DetBelow O Ps (.ADTType s args) (n + 1) := by
  have hS := h.sortS
  rw [hi] at hS
  intro v hs
  refine wfc_sort hT hS v fun c us vs ps e hc => ?_
  subst e
  obtain ⟨ps', ks, -, -, hF⟩ := h.ctorS c ps hc
  exact fields_detBelow hO hT h.len hfe hf hF vs (fun w hw => by
    have := List.sizeOf_lt_of_mem hw
    simp only [Value.ADTV.sizeOf_spec] at hs
    omega) []

/-- The typing of the values of a type of `DataTy` below a size is determined where that of the types of `B` is,
and that of the sorts of `D` below the size. -/
theorem data_detBelow (hT : O.Answered) {B : Ty → Kind → Prop} {D : Id → List Ty → Kind → Prop}
    {n : Nat} (hb : ∀ t k, B t k → erase t = t → TypeDet O Ps t)
    (hsort : ∀ s args k, D s args k → DetBelow O Ps (.ADTType s args) n) {t : Ty} {k : Kind}
    (h : DataTy B D t k) (ht : erase t = t) : DetBelow O Ps t n := by
  induction h with
  | base h => exact fun v _ => hb _ _ h ht v
  | sort hd => exact hsort _ _ _ hd
  | tupleCons _ _ ih ihr =>
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at ht
    exact tuple_detBelow hT (ih ht.1) (ihr (by simp only [erase, ht.2]))

/-- The typing of the input at the sorts of `DataSorts` is determined where it is at the types of `B`. -/
theorem sorts_det (hO : O.Sound) (hT : O.Answered) {B : Ty → Kind → Prop} {D : Id → List Ty → Kind → Prop}
    (hD : DataSorts O Ps P S N B D) (hb : ∀ t k, B t k → erase t = t → TypeDet O Ps t) :
    ∀ s args k, D s args k → TypeDet O Ps (.ADTType s args) := by
  have below : ∀ n s args k, D s args k → DetBelow O Ps (.ADTType s args) n := by
    intro n
    induction n with
    | zero => exact fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro s args k hd
      obtain ⟨-, hi, -, tps, hE⟩ := hD s args k hd
      exact sort_detBelow hO hT hE hi (fun T k h => h.2) fun T k h => data_detBelow hT hb ih h.1 h.2
  exact fun s args k hd v => below (sizeOf v + 1) s args k hd v (Nat.lt_succ_self _)

/-! ## The same answers -/

/-- `SameAnsAt` at the values below the size `n`. -/
def SameAnsBelow (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (d : Int) (t : Ty) (k : Kind) (n : Nat) : Prop :=
  ∀ a a' b b', sizeOf a < n → sizeOf b < n → Rel O P N R E T0 S k a a' → Rel O P N R E T0 S k b b' →
    O.has_type Ps (.Env [] []) a t = true → O.has_type Ps (.Env [] []) b t = true →
    ∀ qa, O.ConsistentC qa → same_upto_with O qa Ps d a b = same_upto_with O O.answer Ps d a b

theorem tuple_sameAnsBelow (hO : O.Sound) (hT : O.Answered) {t : Ty} {ts : List Ty} {k : Kind} {ks : List Kind}
    {d : Int} {n : Nat} (h : SameAnsBelow O Ps P N R E T0 S d t k n)
    (hr : SameAnsBelow O Ps P N R E T0 S d (.TupleType ts) (.tuple ks) n) :
    SameAnsBelow O Ps P N R E T0 S d (.TupleType (t :: ts)) (.tuple (k :: ks)) n := by
  intro a a' b b' hs hs' ha hb ta tb qa hqa
  by_cases hd : 0 < d
  · cases ha with
    | tupleCons a1 a2 =>
    cases hb with
    | tupleCons c1 c2 =>
    obtain ⟨_, _, e, t1, t2⟩ := (tuple_cons_iff hO hT).1 ta
    cases e
    obtain ⟨_, _, e, u1, u2⟩ := (tuple_cons_iff hO hT).1 tb
    cases e
    simp only [Value.TupleV.sizeOf_spec, List.cons.sizeOf_spec] at hs hs'
    have e2 := hr _ _ _ _ (by simp only [Value.TupleV.sizeOf_spec]; omega)
      (by simp only [Value.TupleV.sizeOf_spec]; omega) a2 c2 t2 u2 qa hqa
    rw [same_upto_tuple hd, same_upto_tuple hd] at e2 ⊢
    simp only [all_same_upto_with]
    rw [h _ _ _ _ (by omega) (by omega) a1 c1 t1 u1 qa hqa, e2]
  · rw [same_upto_nonpos (by omega), same_upto_nonpos (by omega)]

/-- The fields of a constructor have the same answers where each field does. -/
theorem fields_sameAns (hO : O.Sound) (hT : O.Answered) {tps : List Id} {args : List Ty} {n : Nat}
    {d : Int} (hl : args.length = tps.length) {field : Ty → Kind → Prop}
    (hfe : ∀ T k, field T k → erase T = T) (hf : ∀ T k, field T k → SameAnsBelow O Ps P N R E T0 S d T k n)
    {ps ps' : List Param} {ks : List Kind} (h : FieldsEnc N (fun _ _ _ _ => False) field tps args ps ps' ks)
    {qa : Question → Bool} (hqa : O.ConsistentC qa) :
    ∀ {vs vs' ws ws' : List Value}, Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') →
      Rel O P N R E T0 S (.tuple ks) (.TupleV ws) (.TupleV ws') → (∀ v ∈ vs, sizeOf v < n) → (∀ v ∈ ws, sizeOf v < n) →
      ∀ vars vars', O.params_have_types Ps (.Env (bind_types tps args []) vars) vs ps = true →
      O.params_have_types Ps (.Env (bind_types tps args []) vars') ws ps = true →
      all_same_upto_with O qa Ps d vs ws = all_same_upto_with O O.answer Ps d vs ws := by
  induction h with
  | nil => intro _ _ _ _ h1 h2 _ _ _ _ _ _; cases h1; cases h2; simp only [all_same_upto_with]
  | @cons x x' F F' B k ps ps' ks hF hk _ ih =>
    intro _ _ _ _ h1 h2 hs hs' vars vars' hv hw
    cases h1 with
    | tupleCons r1 r2 =>
    cases h2 with
    | tupleCons r3 r4 =>
    obtain ⟨_, _, q, t1, t2⟩ := (params_parts hO hT _ _ _ _ _ _).1 hv
    cases q
    obtain ⟨_, _, q, u1, u2⟩ := (params_parts hO hT _ _ _ _ _ _).1 hw
    cases q
    have he := hfe _ _ hk
    have hB := hF.erased
    have t0 := field_base hO hT hF t1
    rw [(field_typing hO hT hl hB he Ps vars _).1] at t0
    have u0 := field_base hO hT hF u1
    rw [(field_typing hO hT hl hB he Ps vars' _).1] at u0
    simp only [all_same_upto_with]
    rw [hf _ _ hk _ _ _ _ (hs _ List.mem_cons_self) (hs' _ List.mem_cons_self) r1 r3 t0 u0 qa hqa,
      ih r2 r4 (fun v hv => hs v (List.mem_cons_of_mem _ hv))
        (fun v hv => hs' v (List.mem_cons_of_mem _ hv)) _ _ t2 u2]

/-- The values of a sort below a size have the same answers at a depth where those of its fields do. -/
theorem sort_sameAns (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {s : Id} {args : List Ty} {k : Kind}
    {tps : List Id} {n : Nat} {field : Ty → Kind → Prop}
    (h : SortEnc Ps P N S (fun _ _ _ _ => False) field s args k tps) {d : Int}
    (hfe : ∀ T k, field T k → erase T = T) (hf : ∀ T k, field T k → SameAnsBelow O Ps P N R E T0 S d T k n) :
    SameAnsBelow O Ps P N R E T0 S d (.ADTType s args) k (n + 1) := by
  have hO := hB.sound
  have hT := hB.typing
  -- values of constructors, of fields of the kinds of the constructor
  have key : ∀ {c c2 : Id} {tys us : List Ty} {vs vs' ws ws' : List Value},
      sort_equality Ps c = none →
      (∀ ks, CtorKind S c s args k ks → Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs')) →
      (∀ ks, CtorKind S c2 s args k ks → Rel O P N R E T0 S (.tuple ks) (.TupleV ws) (.TupleV ws')) →
      sizeOf (Value.ADTV c tys vs) < n + 1 → sizeOf (Value.ADTV c2 us ws) < n + 1 →
      O.has_type Ps (.Env [] []) (.ADTV c tys vs) (.ADTType s args) = true →
      O.has_type Ps (.Env [] []) (.ADTV c2 us ws) (.ADTType s args) = true →
      ∀ qa, O.ConsistentC qa → same_upto_with O qa Ps d (.ADTV c tys vs) (.ADTV c2 us ws) =
        same_upto_with O O.answer Ps d (.ADTV c tys vs) (.ADTV c2 us ws) := by
    intro c c2 tys us vs vs' ws ws' e1 r1 r2 hs hs' hv hw qa hqa
    by_cases hd : 0 < d
    swap
    · rw [same_upto_nonpos (by omega), same_upto_nonpos (by omega)]
    rw [same_upto_adt hd e1, same_upto_adt hd e1]
    by_cases hc : c = c2
    swap
    · simp [hc]
    subst hc
    obtain ⟨ps, hd1, p1⟩ := sort_params hO hT h.sortS hv
    obtain ⟨_, hd2, p2⟩ := sort_params hO hT h.sortS hw
    obtain rfl := hd1.eq hd2
    obtain ⟨ps', ks, -, hk, hF⟩ := h.ctorS c ps hd1
    rw [fields_sameAns hO hT h.len hfe hf hF hqa (r1 ks hk) (r2 ks hk) (fun v hv => by
      have := List.sizeOf_lt_of_mem hv
      simp at hs
      omega) (fun v hv => by
      have := List.sizeOf_lt_of_mem hv
      simp at hs'
      omega) _ _ p1 p2]
  have kinds : ∀ {c s' : Id} {fs : List (Id × Kind)} {vs vs' : List Value}, k = .adt s' →
      S.ctors c = some (s', fs) →
      Rel O P N R E T0 S (.tuple (fs.map Prod.snd)) (.TupleV vs) (.TupleV vs') →
      ∀ ks, CtorKind S c s args k ks → Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') := by
    intro c s' fs vs vs' e hc hr ks hk
    subst e
    rcases hk with ⟨_, e, fs0, h0, rfl⟩ | ⟨_, _, e, _, _⟩
    · cases e
      rw [hc] at h0
      cases h0
      exact hr
    · cases e
  have kindsP : ∀ {c s' : Id} {κs : List Kind} {fs : List (Id × Kind)} {vs vs' : List Value}, k = .app s' κs →
      S.pctors c = some (s', fs) →
      Rel O P N R E T0 S (.tuple ((substFields κs fs).map Prod.snd)) (.TupleV vs) (.TupleV vs') →
      ∀ ks, CtorKind S c s args k ks → Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') := by
    intro c s' κs fs vs vs' e hc hr ks hk
    subst e
    rcases hk with ⟨_, e, _⟩ | ⟨fs0, κs', e, h0, rfl⟩
    · cases e
    · cases e
      rw [hc] at h0
      cases h0
      exact hr
  intro a a' b b' hs hs' ha hb ta tb
  rcases h.kind with rfl | ⟨κs, rfl⟩
  · cases ha with
    | adt h1 r1 _ =>
    cases hb with
    | adt h2 r2 _ =>
    exact key (sort_equality_ctor (hB.ctorS _ _ _ h1)) (kinds rfl h1 r1) (kinds rfl h2 r2) hs hs' ta tb
  · cases ha with
    | app h1 r1 _ _ =>
    cases hb with
    | app h2 r2 _ _ =>
    exact key (sort_equality_ctor (hB.pctorS _ _ _ h1)) (kindsP rfl h1 r1) (kindsP rfl h2 r2) hs hs' ta tb

/-- The values of a type of `DataTy` below a size have the same answers at a depth where those of the types of
`B` do, and those of the sorts of `D` below the size. -/
theorem data_sameAnsBelow (hO : O.Sound) (hT : O.Answered) {B : Ty → Kind → Prop}
    {D : Id → List Ty → Kind → Prop} {d : Int} {n : Nat}
    (hb : ∀ t k, B t k → erase t = t → SameAns O Ps P N R E T0 S t k)
    (hsort : ∀ s args k, D s args k → SameAnsBelow O Ps P N R E T0 S d (.ADTType s args) k n) {t : Ty} {k : Kind}
    (h : DataTy B D t k) (ht : erase t = t) : SameAnsBelow O Ps P N R E T0 S d t k n := by
  induction h with
  | base h => exact fun a a' b b' _ _ => hb _ _ h ht d a a' b b'
  | sort hd => exact hsort _ _ _ hd
  | tupleCons _ _ ih ihr =>
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at ht
    exact tuple_sameAnsBelow hO hT (ih ht.1) (ihr (by simp only [erase, ht.2]))

/-- The values of the sorts of `DataSorts` have the same answers where those of the types of `B` do. -/
theorem sorts_sameAns (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {B : Ty → Kind → Prop}
    {D : Id → List Ty → Kind → Prop} (hD : DataSorts O Ps P S N B D)
    (hb : ∀ t k, B t k → erase t = t → SameAns O Ps P N R E T0 S t k) :
    ∀ s args k, D s args k → SameAns O Ps P N R E T0 S (.ADTType s args) k := by
  have below : ∀ d n s args k, D s args k → SameAnsBelow O Ps P N R E T0 S d (.ADTType s args) k n := by
    intro d n
    induction n with
    | zero => exact fun _ _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro s args k hd
      obtain ⟨-, -, -, tps, hE⟩ := hD s args k hd
      exact sort_sameAns hB hE (fun T k h => h.2) fun T k h => data_sameAnsBelow hB.sound hB.typing hb ih h.1 h.2
  exact fun s args k hd d a a' b b' => below d (sizeOf a + sizeOf b + 1) s args k hd a a' b b' (by omega) (by omega)

/-! ## Typing back -/

/-- A value below the size `n` is of the type `t` of the input where it checks and relates to one of the
encoded type. -/
def BackBelow (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (t : Ty) (k : Kind) (n : Nat) : Prop :=
  ∀ r r', sizeOf r < n → RelE O P N R E T0 S k r r' → admissible O Ps (O.lambdas Ps) t r = true →
    O.has_type P (.Env [] []) r' (encTy N t) = true → O.has_type Ps (.Env [] []) r t = true

theorem tuple_backBelow (hO : O.Sound) (hT : O.Answered) {t : Ty} {ts : List Ty} {k : Kind} {ks : List Kind}
    {n : Nat} (h : BackBelow O Ps P N R E T0 S t k n)
    (hr : BackBelow O Ps P N R E T0 S (.TupleType ts) (.tuple ks) n) :
    BackBelow O Ps P N R E T0 S (.TupleType (t :: ts)) (.tuple (k :: ks)) n := by
  intro r r' hs ⟨w', hw, hE⟩ hc hv
  cases hw with
  | tupleCons r1 r2 =>
  simp only [encTy, encTys] at hv
  obtain ⟨b, bs, rfl, t1, t2⟩ := (tuple_cons_iff hO hT).1 hv
  simp only [equiv_value, equiv_values, Bool.and_eq_true] at hE
  have c := admissible_cons hc
  simp only [Value.TupleV.sizeOf_spec, List.cons.sizeOf_spec] at hs
  have g := hr _ _ (by simp only [Value.TupleV.sizeOf_spec]; omega) ⟨_, r2, Inox.Equivalent.ev_tuple hE.2⟩ c.2
    (by simp only [encTy]; exact t2)
  exact (tuple_cons_iff hO hT).2 ⟨_, _, rfl, h _ _ (by omega) ⟨_, r1, hE.1⟩ c.1 t1, g⟩

/-- The values of the fields of a constructor are of their types where they check and relate to values of the
fields of the encoding, where those of each field below a size are. -/
theorem fieldsEnc_back (hO : O.Sound) (hT : O.Answered) {tps : List Id} {args : List Ty} {n : Nat}
    (hl : args.length = tps.length) {field : Ty → Kind → Prop}
    (hfe : ∀ T k, field T k → erase T = T) (hf : ∀ T k, field T k → BackBelow O Ps P N R E T0 S T k n) :
    ∀ {ps ps' : List Param} {ks : List Kind}, FieldsEnc N (fun _ _ _ _ => False) field tps args ps ps' ks →
      ∀ {vs ws' vs' : List Value} vars vars', (∀ v ∈ vs, sizeOf v < n) →
      Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV ws') → equiv_values ws' vs' = true →
      admissible O Ps (O.lambdas Ps) (.TupleType (tsubsts (argS tps args) (param_types ps))) (.TupleV vs) = true →
      O.params_have_types P (.Env (bind_types tps (encTys N args) []) vars') vs' ps' = true →
      O.params_have_types Ps (.Env (bind_types tps args []) vars) vs ps = true := by
  intro ps ps' ks h
  induction h with
  | nil =>
    intro vs ws' vs' vars vars' _ hr _ _ _
    cases hr
    exact hT.params_up hO (by simp only [Oracle.rhsWith])
  | @cons x x' F F' B k ps ps' ks hF hk _ ih =>
    cases hF with
    | refine _ hx => exact hx.elim
    | base hB =>
    intro vs ws' vs' vars vars' hs hr hE hc hv
    cases hr with
    | tupleCons r1 r2 =>
    obtain ⟨u', us', rfl, h1, h2⟩ := (params_parts hO hT _ _ _ _ _ _).1 hv
    simp only [equiv_values, Bool.and_eq_true] at hE
    simp only [param_types, tsubsts] at hc
    have c := admissible_cons hc
    have he := hfe _ _ hk
    rw [(field_typing_enc (N := N) hO hT hl hB he P vars' u').1] at h1
    refine (params_parts hO hT _ _ _ _ _ _).2 ⟨_, _, rfl, ?_,
      ih _ _ (fun v hv => hs v (List.mem_cons_of_mem _ hv)) r2 hE.2 c.2 h2⟩
    rw [(field_typing hO hT hl hB he Ps vars _).1]
    exact hf _ _ hk _ _ (hs _ List.mem_cons_self) ⟨_, r1, hE.1⟩ c.1 h1

theorem FieldsEnc.erased {pred : Kind → Id → Expr → Expr → Prop} {field : Ty → Kind → Prop} {tps : List Id}
    {args : List Ty} (hp : ∀ k x p p', ¬ pred k x p p') {ps ps' : List Param} {ks : List Kind}
    (h : FieldsEnc N pred field tps args ps ps' ks) : erase_all (param_types ps) = param_types ps := by
  induction h with
  | nil => rfl
  | cons hF _ _ ih =>
    cases hF with
    | refine _ hx => exact absurd hx (hp _ _ _ _)
    | base hB => simp only [param_types, erase_all, hB, ih]

/-- The values related to values of a sort are values of its constructors, whose fields relate at the kinds of
the constructor. -/
theorem rel_sort_inv {pred : Kind → Id → Expr → Expr → Prop} {field : Ty → Kind → Prop} {s : Id}
    {args : List Ty} {k : Kind} {tps : List Id} (h : SortEnc Ps P N S pred field s args k tps) {v v' : Value}
    (hr : Rel O P N R E T0 S k v v') : ∃ c tys vs tys' vs', v = .ADTV c tys vs ∧ v' = .ADTV c tys' vs' ∧
      ∀ ks, CtorKind S c s args k ks → Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') := by
  rcases h.kind with rfl | ⟨κs, rfl⟩
  · cases hr with
    | adt h1 r1 _ =>
    refine ⟨_, _, _, _, _, rfl, rfl, fun ks hk => ?_⟩
    rcases hk with ⟨_, e, fs0, h0, rfl⟩ | ⟨_, _, e, _, _⟩
    · cases e
      rw [h1] at h0
      cases h0
      exact r1
    · cases e
  · cases hr with
    | app h1 r1 _ _ =>
    refine ⟨_, _, _, _, _, rfl, rfl, fun ks hk => ?_⟩
    rcases hk with ⟨_, e, _⟩ | ⟨fs0, κs', e, h0, rfl⟩
    · cases e
    · cases e
      rw [h1] at h0
      cases h0
      exact r1

/-- The values of a sort without invariant below a size are of it where they check and relate to values of its
encoding, where those of its fields are below the size. -/
theorem sort_backBelow (hO : O.Sound) (hT : O.Answered) {s : Id} {args : List Ty} {k : Kind} {tps : List Id}
    {n : Nat} {field : Ty → Kind → Prop} (h : SortEnc Ps P N S (fun _ _ _ _ => False) field s args k tps)
    (hea : erase_all args = args) (hi : S.invs s = none) (hfe : ∀ T k, field T k → erase T = T)
    (hf : ∀ T k, field T k → BackBelow O Ps P N R E T0 S T k n) :
    BackBelow O Ps P N R E T0 S (.ADTType s args) k (n + 1) := by
  have sS := h.sortS
  have sP := h.sortP
  rw [hi] at sS sP
  intro r r' hs ⟨w', hw, hE⟩ hc hv
  simp only [encTy] at hv
  obtain ⟨c, ps', vs', rfl, hcd, hv⟩ := (sort_typed_iff hO hT sP).1 hv
  obtain ⟨c0, tys, vs, tys', ws', rfl, rfl, hks⟩ := rel_sort_inv h hw
  obtain ⟨_, e, hE2⟩ := (Inox.Equivalent.eqv_iff _ _).1 hE
  cases e
  obtain ⟨ps, hcS⟩ := h.ctorP c ps' hcd
  obtain ⟨ps'', ks, hcP, hk, hF⟩ := h.ctorS c ps hcS
  obtain rfl := hcd.eq hcP
  have eT : tys = erase_all (O.resolve_all [] args) := by
    obtain ⟨w, gt, q, -, hc⟩ := admissible_iff.1 hc
    obtain ⟨ws, rfl, -⟩ := (Inox.Equivalent.eqv_iff _ _).1 q
    simp only [erase, hea] at hc
    obtain ⟨-, -, e, -⟩ := adt_checks_at sS hc
    rw [Inox.Bridge.resolve_all_empty hO]; exact e
  subst eT
  have hps := hF.erased (fun _ _ _ _ h => h)
  exact (sort_typed_iff hO hT sS).2 ⟨c, ps, vs, rfl, hcS, fieldsEnc_back hO hT h.len hfe hf hF [] [] (fun v hv => by
    have := List.sizeOf_lt_of_mem hv
    simp only [Value.ADTV.sizeOf_spec] at hs
    omega) (hks ks hk) hE2 (admissible_fields sS hcS hea hps hc) hv⟩

/-- The values of a type of `DataTy` below a size are of it where they check and relate to values of its
encoding, where those of the types of `B` are, and those of the sorts of `D` below the size. -/
theorem data_backBelow (hO : O.Sound) (hT : O.Answered) {B : Ty → Kind → Prop} {D : Id → List Ty → Kind → Prop}
    {n : Nat}
    (hb : ∀ t k, B t k → erase t = t → ∀ r r', RelE O P N R E T0 S k r r' →
      admissible O Ps (O.lambdas Ps) t r = true → O.has_type P (.Env [] []) r' (encTy N t) = true →
      O.has_type Ps (.Env [] []) r t = true)
    (hsort : ∀ s args k, D s args k → BackBelow O Ps P N R E T0 S (.ADTType s args) k n) {t : Ty} {k : Kind}
    (h : DataTy B D t k) (ht : erase t = t) : BackBelow O Ps P N R E T0 S t k n := by
  induction h with
  | base h => exact fun r r' _ => hb _ _ h ht r r'
  | sort hd => exact hsort _ _ _ hd
  | tupleCons _ _ ih ihr =>
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at ht
    exact tuple_backBelow hO hT (ih ht.1) (ihr (by simp only [erase, ht.2]))

/-- The values of the sorts of `DataSorts` are of them where they check and relate to values of their
encodings, where those of the types of `B` are. -/
theorem sorts_back (hO : O.Sound) (hT : O.Answered) {B : Ty → Kind → Prop} {D : Id → List Ty → Kind → Prop}
    (hD : DataSorts O Ps P S N B D)
    (hb : ∀ t k, B t k → erase t = t → ∀ r r', RelE O P N R E T0 S k r r' →
      admissible O Ps (O.lambdas Ps) t r = true → O.has_type P (.Env [] []) r' (encTy N t) = true →
      O.has_type Ps (.Env [] []) r t = true) :
    ∀ s args k, D s args k → ∀ r r', RelE O P N R E T0 S k r r' →
      admissible O Ps (O.lambdas Ps) (.ADTType s args) r = true →
      O.has_type P (.Env [] []) r' (encTy N (.ADTType s args)) = true →
      O.has_type Ps (.Env [] []) r (.ADTType s args) = true := by
  have below : ∀ n s args k, D s args k → BackBelow O Ps P N R E T0 S (.ADTType s args) k n := by
    intro n
    induction n with
    | zero => exact fun _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro s args k hd
      obtain ⟨hea, hi, -, tps, hE⟩ := hD s args k hd
      exact sort_backBelow hO hT hE hea hi (fun T k h => h.2) fun T k h => data_backBelow hO hT hb ih h.1 h.2
  exact fun s args k hd r r' => below (sizeOf r + 1) s args k hd r r' (Nat.lt_succ_self _)

theorem FieldsEnc.monoF {pred : Kind → Id → Expr → Expr → Prop} {field field' : Ty → Kind → Prop}
    {tps : List Id} {args : List Ty} (hf : ∀ T k, field T k → field' T k) {ps ps' : List Param} {ks : List Kind}
    (h : FieldsEnc N pred field tps args ps ps' ks) : FieldsEnc N pred field' tps args ps ps' ks := by
  induction h with
  | nil => exact .nil
  | cons h hk _ ih => exact .cons h (hf _ _ hk) ih

theorem SortEnc.monoF {pred : Kind → Id → Expr → Expr → Prop} {field field' : Ty → Kind → Prop} {s : Id}
    {args : List Ty} {k : Kind} {tps : List Id} (hf : ∀ T k, field T k → field' T k)
    (h : SortEnc Ps P N S pred field s args k tps) : SortEnc Ps P N S pred field' s args k tps :=
  ⟨h.len, h.noBag, h.kind, h.sortS, h.sortP, fun c ps hc => by
    obtain ⟨ps', ks, h1, h2, h3⟩ := h.ctorS c ps hc
    exact ⟨ps', ks, h1, h2, h3.monoF hf⟩, h.ctorP⟩


/-! ## Helpers -/

/-- The types of `G` that are of `FnsTy` without sorts, without refinements, and of kinds whose arguments have no
functions but in types of functions: those whose derivations the types of functions in a type of `FnsTy` carry. -/
def Owns (S : Sig) (N : Names) (Te : Nat → Ty → Prop) (ok : Ty → Prop) (G : Ty → Kind → Prop) (A : Id → Bool)
    (t : Ty) (k : Kind) : Prop :=
  G t k ∧ FnsTy S N Te ok G NoSorts t k ∧ erase t = t ∧ argFo A k = true

/-- The types of functions in a type of `FnsTy` without sorts are of `Owns`. -/
theorem FnsTy.owns {S : Sig} {N : Names} {Te : Nat → Ty → Prop} {ok : Ty → Prop} {G : Ty → Kind → Prop}
    {A : Id → Bool} {t : Ty} {k : Kind} (h : FnsTy S N Te ok G NoSorts t k) (ht : erase t = t)
    (hk : argFo A k = true) : FnsTy S N Te ok (Owns S N Te ok G A) NoSorts t k := by
  induction h with
  | base h ho => exact .base h ho
  | sort h => exact h.elim
  | @fn ts u ks k hg hc hts hu iht ihu =>
    have ht0 := ht
    have hk0 := hk
    simp only [erase, Ty.FunctionType.injEq] at ht
    simp only [argFo, Bool.and_eq_true] at hk
    exact .fn ⟨hg, .fn hg hc hts hu, ht0, hk0⟩ hc
      (iht (by simp only [erase, ht.1]) (by simp only [argFo]; exact hk.1)) (ihu ht.2 hk.2)
  | tupleCons _ _ ih ihr =>
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at ht
    simp only [argFo, argFos, Bool.and_eq_true] at hk
    exact .tupleCons (ih ht.1 hk.1) (ihr (by simp only [erase, ht.2]) (by simp only [argFo]; exact hk.2))

theorem DataTy.mono_erased {B B' : Ty → Kind → Prop} {D : Id → List Ty → Kind → Prop}
    (hB : ∀ t k, B t k → erase t = t → B' t k) {t : Ty} {k : Kind} (h : DataTy B D t k) (ht : erase t = t) :
    DataTy B' D t k := by
  induction h with
  | base h => exact .base (hB _ _ h ht)
  | sort h => exact .sort h
  | tupleCons _ _ ih ihr =>
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at ht
    exact .tupleCons (ih ht.1) (ihr (by simp only [erase, ht.2]))

theorem DataSorts.mono_erased {O : Oracle} {Ps P : Program} {S : Sig} {N : Names} {B B' : Ty → Kind → Prop}
    {D : Id → List Ty → Kind → Prop} (hB : ∀ t k, B t k → erase t = t → B' t k) (h : DataSorts O Ps P S N B D) :
    DataSorts O Ps P S N B' D := fun s args k hd => by
  obtain ⟨h1, h2, h3, tps, hE⟩ := h s args k hd
  exact ⟨h1, h2, h3, tps, hE.monoF fun T k h => ⟨h.1.mono_erased hB h.2, h.2⟩⟩

theorem PosTy.monoAll {S : Sig} {N : Names} {Te : Nat → Ty → Prop} {ok ok' : Ty → Prop} {F F' : Kind → Prop}
    {X X' G G' : Ty → Kind → Prop} {Y Y' D D' : Id → List Ty → Kind → Prop} (hok : ∀ A, ok A → ok' A)
    (hF : ∀ {k}, F k → F' k) (hX : ∀ t k, X t k → X' t k) (hY : ∀ s args k, Y s args k → Y' s args k)
    (hG : ∀ {t k}, G t k → G' t k) (hD : ∀ {s args k}, D s args k → D' s args k) {t : Ty} {k : Kind}
    (h : PosTy S N Te ok F X Y G D t k) : PosTy S N Te ok' F' X' Y' G' D' t k := by
  induction h with
  | base h hk => exact .base (h.mono hok hX hY) (hF hk)
  | sort h => exact .sort (hD h)
  | fn hg hts hk _ ih => exact .fn (hG hg) (hts.mono hok hX hY) (hF hk) ih
  | tupleCons _ _ ih ihr => exact .tupleCons ih ihr
  | set _ hn ih => exact .set ih hn
  | map _ _ hn hn' ih ihv => exact .map ih ihv hn hn'

end

/-! ## Both directions -/

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}
  {inv bi eq b1 b2 : Id}
  (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hR : O.Respects)
  {plain : Ty → Prop} (hK : Keeps O P plain) (hSo : S.Ok) (hF : Funs O Ps P N T0 S)
  (htot : S.totalFns = true) (hFt : Inox.AsmConverse.ftOf P = Inox.AsmConverse.ftOf Ps)
  (hA : S.asms = false ∨ Inox.AsmConverse.ftOf Ps = .TotalFunctions) {A : Id → Bool} (hfo : S.fo A)
  (hq : ∀ i, S.quant i = true → foKind A (S.elemKind i) = true)
  (hpk : foKind A S.paramKind = true)
  (hC : Inox.CallPred.Same S.calls Ps P) (hs : FnTyping.SameFns Ps P)
  (he : ∀ i, S.quant i = true → ∀ gt v v', R i v v' → O.has_type Ps (.Env [] []) v (T0 i) = true →
    ValChecks O P gt (encTy N (T0 i)) v' →
    O.has_type P (.Env [] []) v' (encTy N (T0 i)) = true)
  (ha : ∀ ks k f f', Rel O P N R E T0 S (.fn ks k) f f' →
    FnTyping.ApplyAlike O Ps P
      (fun vs vs' => Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs'))
      (Rel O P N R E T0 S k) f f')
include hB hR hK hSo hF htot hFt hA hfo hq hpk hC hs he ha

/-- **The values of the sorts of `FnSorts` and those of their encodings correspond in both directions**, and are
the same where these are, where the encoded program admits the encodings of the functions of the types of
functions of their fields. -/
theorem fnSorts_alike {Te : Nat → Ty → Prop} (hTe : TysAt O N S.quant Te T0 [] [])
    {G : Ty → Kind → Prop} {D : Id → List Ty → Kind → Prop}
    (hp : ∀ t k, PosTy S N Te (fun A => ∀ i, Te i A → OwnedC O P N R T0 i) (fun _ => True) G NoSorts
      (fun _ _ => False) D t k → erase t = t → plain (encTy N t))
    (hadm : ∀ ts u ks k, FnsTy S N Te (fun A => ∀ i, Te i A → OwnedC O P N R T0 i) G NoSorts
        (.FunctionType ts u) (.fn ks k) → G (.FunctionType ts u) (.fn ks k) →
      (S.cmpArgs ks = true → ArgTy S N Te (.TupleType ts) (.tuple ks)) →
      erase (.FunctionType ts u) = .FunctionType ts u →
      Admits O Ps P N R E T0 S (.FunctionType ts u) (.fn ks k))
    (hD : FnSorts O Ps P S N A Te (fun A => ∀ i, Te i A → OwnedC O P N R T0 i) G D)
    {s : Id} {args : List Ty} {k : Kind} (hd : D s args k) :
    (∀ tys, O.resolve tys (.ADTType s args) = .ADTType s args) ∧
      EncAlike O Ps P N R E T0 S (.ADTType s args) k ∧ SameTy O Ps P N R E T0 S (.ADTType s args) k := by
  have hO := hB.sound
  have hT := hB.typing
  have r0 := Inox.Bridge.resolve_empty hO
  obtain ⟨hea, -, hres, -, -⟩ := hD s args k hd
  have hee : erase (.ADTType s args) = .ADTType s args := by simp only [erase, hea]
  have hee' : erase (encTy N (.ADTType s args)) = encTy N (.ADTType s args) := by
    simp only [encTy, erase, erase_all_enc, hea]
  have below := sorts_below hB hR hK hSo hF htot hFt hA hfo hq hpk hC hs he ha hTe
    (fun t k h ht => by rw [r0]; exact hp t k (.base h trivial) ht)
    (fun ts u ks k h1 h2 h3 h4 => by rw [r0]; exact hadm ts u ks k h1 h2 h3 h4) hD
  have all := EncBelow.all hO hT hee hee' fun n => by simp only [encTy]; exact below n s args k hd
  have pos := dataSorts_pos hB hR hK hSo hF htot hFt hA hfo hq hpk hC hs hTe he ha
    (hY := fun _ _ _ h => h.elim) (hp := hp) (hX := hadm) (hadm := fun _ _ _ _ _ h => h.elim)
    (pred := fun _ _ _ _ _ _ _ => False)
    (hD := fun s args k hd => by
      obtain ⟨hea, -, hres, tps, hE⟩ := hD s args k hd
      exact ⟨hea, hres, tps, hE.monoF fun T k h =>
        ⟨h.1.mono fun _ _ h => .base h.1 h.2, h.2⟩⟩)
    (hpr := fun _ _ _ _ _ _ => predsFwd_none)
    (hI := fun s args k hd => invFwd_none (hD s args k hd).2.1) hd
  refine ⟨hres, fun vars vars' => ⟨(all vars vars').1, pos.1.pair vars vars', pos.1.fwd vars, fun v' hv' => ?_⟩,
    pos.2⟩
  obtain ⟨v, w', h1, h2, h3⟩ := (all vars vars').2.2 v' hv'
  exact ⟨v, h1, ⟨w', h2, h3⟩, hK.typed _ hee' (hp _ _ (.sort hd) hee) vars' v' hv'⟩

end

end Inox.Encoded
