/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.FnVars
import Inox.PairTy

/-!
# The encodings of the values of datatypes that hold functions

Functions may give values of datatypes that hold functions. Such functions have encodings where the values
of the datatypes do (`sorts_fwdBelow`), where the encoded values that relate to typed values are typed
(`EncPos.pair`), and where values are the same if their encodings are (`SameTy`).
`dataSorts_pos` gives both for the sorts of `DataSortsInv`, where the types of their fields outside of these
sorts have them. A sort may so hold functions that give values of other such sorts, but not of itself.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.SetOps Inox.Bags

variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}
  {inv bi eq b1 b2 : Id}

/-- A value of a sort has fields of the types of its constructor. -/
theorem sort_params (hO : O.Sound) (hT : O.Answered) {Q : Program} {s c : Id} {args tys : List Ty}
    {tps : List Id} {I : Option Id} {vs : List Value} (hs : SortDef Q s tps I)
    (hv : O.has_type Q (.Env [] []) (.ADTV c tys vs) (.ADTType s args) = true) :
    ∃ ps, CtorDef Q c s ps ∧ O.params_have_types Q (.Env (bind_types tps args []) []) vs ps = true := by
  rcases Q with ⟨fs, cs, ss, is, eqs, ft⟩
  obtain ⟨s3, eqf, hss⟩ := hs
  rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type ..) hv)] at hv
  simp only [hss, env_types, Inox.Bridge.resolve_all_empty hO] at hv
  split at hv
  · next c1 s2 fields hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨rfl, -⟩, hpar, -⟩ := hv
    exact ⟨fields, ⟨c1, hc⟩, hpar⟩
  · cases hv

/-- The type that the type of a field refines is without refinements. -/
theorem FieldEnc.erased {pred : Id → Expr → Expr → Prop} {F F' B : Ty} (h : FieldEnc N pred F F' B) :
    erase B = B := by
  induction h with
  | base h => exact h
  | refine _ _ ih => exact ih

/-! ## Sameness -/

/-- `SameTy`, for the values of the input below a size. -/
def SameBelow (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (t : Ty) (k : Kind) (n : Nat) : Prop :=
  ∀ a a' b b', sizeOf a < n → Rel O P N R E T0 S k a a' → Rel O P N R E T0 S k b b' →
    O.has_type Ps (.Env [] []) a t = true → O.has_type Ps (.Env [] []) b t = true → SameUp O Ps P a a' b b'

/-- The fields of a constructor are the same where their encodings are. -/
theorem fields_same (hO : O.Sound) (hT : O.Answered) {tps : List Id} {args : List Ty} {n : Nat}
    (hl : args.length = tps.length) {pr : Kind → Id → Expr → Expr → Prop} {field : Ty → Kind → Prop}
    (hfe : ∀ T k, field T k → erase T = T) (hf : ∀ T k, field T k → SameBelow O Ps P N R E T0 S T k n)
    {ps ps' : List Param} {ks : List Kind} (h : FieldsEnc N pr field tps args ps ps' ks)
    {qa : Question → Bool} (hqa : O.ConsistentC qa) (d : Int) :
    ∀ {vs vs' ws ws' : List Value}, Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') →
      Rel O P N R E T0 S (.tuple ks) (.TupleV ws) (.TupleV ws') → (∀ v ∈ vs, sizeOf v < n) →
      ∀ vars vars', O.params_have_types Ps (.Env (bind_types tps args []) vars) vs ps = true →
      O.params_have_types Ps (.Env (bind_types tps args []) vars') ws ps = true →
      all_same_upto_with O O.answer Ps d vs ws = all_same_upto_with O qa P d vs' ws' := by
  induction h with
  | nil => intro _ _ _ _ h1 h2 _ _ _ _ _; cases h1; cases h2; simp only [all_same_upto_with]
  | @cons x x' F F' B k ps ps' ks hF hk _ ih =>
    intro _ _ _ _ h1 h2 hs vars vars' hv hw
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
    rw [hf _ _ hk _ _ _ _ (hs _ List.mem_cons_self) r1 r3 t0 u0 qa hqa d,
      ih r2 r4 (fun v hv => hs v (List.mem_cons_of_mem _ hv)) _ _ t2 u2]

/-- The values of a sort below a size are the same where their encodings are, where those of its fields
are. -/
theorem sort_same (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) {s : Id} {args : List Ty} {k : Kind}
    {tps : List Id} {n : Nat} {pr : Kind → Id → Expr → Expr → Prop} {field : Ty → Kind → Prop}
    (h : SortEnc Ps P N S pr field s args k tps)
    (hfe : ∀ T k, field T k → erase T = T) (hf : ∀ T k, field T k → SameBelow O Ps P N R E T0 S T k n) :
    SameBelow O Ps P N R E T0 S (.ADTType s args) k (n + 1) := by
  have hO := hB.sound
  have hT := hB.typing
  -- values of constructors, of fields of the kinds of the constructor
  have key : ∀ {c c2 : Id} {tys tys' us us' : List Ty} {vs vs' ws ws' : List Value},
      sort_equality Ps c = none → sort_equality P c = none →
      (∀ ks, CtorKind S c s args k ks → Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs')) →
      (∀ ks, CtorKind S c2 s args k ks → Rel O P N R E T0 S (.tuple ks) (.TupleV ws) (.TupleV ws')) →
      sizeOf (Value.ADTV c tys vs) < n + 1 →
      O.has_type Ps (.Env [] []) (.ADTV c tys vs) (.ADTType s args) = true →
      O.has_type Ps (.Env [] []) (.ADTV c2 us ws) (.ADTType s args) = true →
      SameUp O Ps P (.ADTV c tys vs) (.ADTV c tys' vs') (.ADTV c2 us ws) (.ADTV c2 us' ws') := by
    intro c c2 tys tys' us us' vs vs' ws ws' e1 e2 r1 r2 hs hv hw
    refine SameUp.nonpos fun qa hqa d hd => ?_
    rw [same_upto_adt hd e1, same_upto_adt hd e2]
    by_cases hc : c = c2
    swap
    · simp [hc]
    subst hc
    obtain ⟨ps, hd1, p1⟩ := sort_params hO hT h.sortS hv
    obtain ⟨_, hd2, p2⟩ := sort_params hO hT h.sortS hw
    obtain rfl := hd1.eq hd2
    obtain ⟨ps', ks, -, hk, hF⟩ := h.ctorS c ps hd1
    rw [fields_same hO hT h.len hfe hf hF hqa d (r1 ks hk) (r2 ks hk) (fun v hv => by
      have := List.sizeOf_lt_of_mem hv
      simp at hs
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
  intro a a' b b' hs ha hb ta tb
  rcases h.kind with rfl | ⟨κs, rfl⟩
  · cases ha with
    | adt h1 r1 _ =>
    cases hb with
    | adt h2 r2 _ =>
    exact key (sort_equality_ctor (hB.ctorS _ _ _ h1)) (sort_equality_ctor (hB.ctor _ _ _ h1))
      (kinds rfl h1 r1) (kinds rfl h2 r2) hs ta tb
  · cases ha with
    | app h1 r1 _ _ =>
    cases hb with
    | app h2 r2 _ _ =>
    exact key (sort_equality_ctor (hB.pctorS _ _ _ h1)) (sort_equality_ctor (hB.pctor _ _ _ h1))
      (kindsP rfl h1 r1) (kindsP rfl h2 r2) hs ta tb

/-- The values of a type of `DataTy` below a size are the same where their encodings are, where those of the
types of `B` and of the sorts of `D` are. -/
theorem data_same (hO : O.Sound) (hT : O.Answered) {B : Ty → Kind → Prop} {D : Id → List Ty → Kind → Prop}
    {n : Nat} (hb : ∀ t k, B t k → erase t = t → SameTy O Ps P N R E T0 S t k)
    (hs : ∀ s args k, D s args k → SameBelow O Ps P N R E T0 S (.ADTType s args) k n)
    {t : Ty} {k : Kind} (h : DataTy B D t k) (ht : erase t = t) : SameBelow O Ps P N R E T0 S t k n := by
  induction h with
  | base h => exact fun _ _ _ _ _ => hb _ _ h ht _ _ _ _
  | sort hd => exact hs _ _ _ hd
  | tupleCons _ _ ih ihr =>
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at ht
    have h1 := ih ht.1
    have h2 := ihr (by simp only [erase, ht.2])
    intro a a' b b' hs ha hb ta tb
    cases ha with
    | tupleCons r1 r2 =>
    cases hb with
    | tupleCons r3 r4 =>
    obtain ⟨v, vs, e1, hv, hvs⟩ := (tuple_cons_iff hO hT).1 ta
    obtain ⟨w, ws, e2, hw, hws⟩ := (tuple_cons_iff hO hT).1 tb
    cases e1
    cases e2
    simp at hs
    refine SameUp.nonpos fun qa hqa d hd => ?_
    have c1 := h1 _ _ _ _ (by omega) r1 r3 hv hw qa hqa d
    have c2 := h2 _ _ _ _ (by simp; omega) r2 r4 hvs hws qa hqa d
    rw [same_upto_tuple hd, same_upto_tuple hd] at c2
    rw [same_upto_tuple hd, same_upto_tuple hd]
    simp only [all_same_upto_with]
    rw [c1, c2]

/-! ## Typing -/

/-- The values that relate to a typed value and are admissible at the encoded type are of this type, below
a size. -/
def PairBelow (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (t : Ty) (k : Kind) (n : Nat) : Prop :=
  ∀ v v', sizeOf v' < n → Rel O P N R E T0 S k v v' → O.has_type Ps (.Env [] []) v t = true →
    admissible O P (O.lambdas P) (encTy N t) v' = true → O.has_type P (.Env [] []) v' (encTy N t) = true

/-- The values of a type of `DataTy` are typed as `PairBelow` says, where those of the types of `B` and of the
sorts of `D` are. -/
theorem data_pair (hO : O.Sound) (hT : O.Answered) {B : Ty → Kind → Prop} {D : Id → List Ty → Kind → Prop}
    {n : Nat} (hb : ∀ t k, B t k → erase t = t → EncPos O Ps P N R E T0 S t k)
    (hs : ∀ s args k, D s args k → PairBelow O Ps P N R E T0 S (.ADTType s args) k n)
    {t : Ty} {k : Kind} (h : DataTy B D t k) (ht : erase t = t) : PairBelow O Ps P N R E T0 S t k n := by
  induction h with
  | base h => exact fun v v' _ hr hv hc => (hb _ _ h ht).pair [] [] v v' ⟨hr.toE, hc⟩ hv
  | sort hd => exact hs _ _ _ hd
  | tupleCons _ _ ih ihr =>
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at ht
    have h1 := ih ht.1
    have h2 := ihr (by simp only [erase, ht.2])
    intro v v' hs hr hv hc
    cases hr with
    | tupleCons r1 r2 =>
    obtain ⟨_, _, e, hv1, hv2⟩ := (tuple_cons_iff hO hT).1 hv
    cases e
    simp at hs
    rw [encTy, encTys] at hc ⊢
    have c := admissible_cons hc
    rw [← encTy] at c
    have g := h2 _ _ (by simp; omega) r2 hv2 c.2
    rw [encTy] at g
    exact (tuple_cons_iff hO hT).2 ⟨_, _, rfl, h1 _ _ (by omega) r1 hv1 c.1, g⟩

/-! ## The sorts -/

/-- The values of the sorts of `DataSortsInv` have encodings of the encoded sorts, and are the same where
these are, where this holds of the types of `B`. -/
theorem dataSorts_pos (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2)
    {plain : Ty → Prop} (hK : Keeps O P plain) {B : Ty → Kind → Prop}
    {pred : Id → List Ty → List Id → Kind → Id → Expr → Expr → Prop}
    {D : Id → List Ty → Kind → Prop} (hD : DataSortsInv O Ps P S N pred B D)
    (hp : ∀ s args k, D s args k → ∀ tps, args.length = tps.length → PredsFwd O Ps P N R E T0 S
      (pred s args tps) (bind_types tps args []) (bind_types tps (encTys N args) []))
    (hI : ∀ s args k, D s args k → InvFwd O Ps P N R E T0 S s args k)
    (hpl : ∀ s args k, D s args k → plain (encTy N (.ADTType s args)))
    (hb : ∀ t k, B t k → erase t = t → EncPos O Ps P N R E T0 S t k ∧ SameTy O Ps P N R E T0 S t k)
    {s : Id} {args : List Ty} {k : Kind} (hd : D s args k) :
    EncPos O Ps P N R E T0 S (.ADTType s args) k ∧ SameTy O Ps P N R E T0 S (.ADTType s args) k := by
  have hO := hB.sound
  have hT := hB.typing
  have same : ∀ n s args k, D s args k → SameBelow O Ps P N R E T0 S (.ADTType s args) k n := by
    intro n
    induction n with
    | zero => exact fun _ _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro s args k hd
      obtain ⟨-, -, tps, hE⟩ := hD s args k hd
      exact sort_same hB hE (fun T k h => h.2)
        fun T k h => data_same hO hT (fun t k h he => (hb t k h he).2) ih h.1 h.2
  have pair : ∀ n s args k, D s args k → PairBelow O Ps P N R E T0 S (.ADTType s args) k n := by
    intro n
    induction n with
    | zero => exact fun _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro s args k hd v v' hs hr hv hc
      obtain ⟨he, -, tps, hE⟩ := hD s args k hd
      exact sort_pair (R := R) hO hT .admissible hE he (hp s args k hd tps hE.len) (hI s args k hd) id
        (fun T k h => h.2)
        (fun T k h v v' hs => data_pair hO hT (fun t k h he => (hb t k h he).1) ih h.1 h.2 v v' hs) hs hr hv hc
  have fwd := sorts_fwdBelow hO hT hD hp hI
    (fun t k h he n => (hb t k h he).1.below hT n)
  have he : erase (.ADTType s args) = .ADTType s args := by simp only [erase, (hD s args k hd).1]
  have he' : erase (encTy N (.ADTType s args)) = encTy N (.ADTType s args) := by rw [erase_enc, he]
  refine ⟨⟨fun vars vars' v v' hr hv => ?_, fun vars v hv => ?_⟩,
    fun a a' b b' => same _ s args k hd a a' b b' (Nat.lt_succ_self _)⟩
  · obtain ⟨⟨w, hr, hE⟩, hc⟩ := hr
    rw [← has_type_ev hT hE, has_type_vars hO hT he' P vars' []]
    rw [has_type_vars hO hT he Ps vars []] at hv
    exact pair _ s args k hd v w (Nat.lt_succ_self _) hr hv
      (by rw [Inox.QEquiv.admissible_ev P _ _ hE]; exact hc)
  · rw [has_type_vars hO hT he Ps vars []] at hv
    obtain ⟨w, v', q, h1, hr⟩ := fwd _ s args k hd v (Nat.lt_succ_self _) hv
    rw [← encTy] at h1
    exact ⟨w, v', q, hr.toE, hK.typed _ he' (hpl s args k hd) [] v' h1⟩

end Inox.Encoded
