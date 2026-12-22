/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.PairTyping
import Inox.FnApply
import Inox.ElemCheck

/-!
# Every value that relates to an element of bags is typed

The tree of a bag in the encoded program may hold elements that aren't in the bag, such as those that a
difference removes, so its typing needs that of every value that relates to an element (`Owned`), not
only of those that relate to a typed value of the input.

The elements of `base_exists` relate where their values relate at the kind `κ i` of the elements
(`elems`). Where the kind of a type determines the typing of the values of the encoded program, these
are then of the type of the elements (`Exact`): type parameters, integers, booleans, unit, rounding
modes, tuples of these and bags of elements whose types are of these (`elems_owned`). `exactCheck`
decides it.

The kinds of the other types don't determine the typing: bit vectors and floating-point values of
any width relate at their class, and so do characters, reals and strings that aren't valid (a code
out of range, a fraction that isn't reduced), the annotations of sets and maps relate to those of
the input, whatever they are, and sets of the encoded program needn't have distinct elements, and
the type arguments of the values of sorts relate to those of the input too, whose invariants nothing
checks.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Bags Inox.Typing

/-- The types whose values are typed by their kind alone: integers, booleans, unit, rounding modes,
and tuples of these. -/
inductive FlatTy : Ty → Prop where
  | int : FlatTy .IntegerType
  | bool : FlatTy .BooleanType
  | unit : FlatTy .UnitType
  | rm : FlatTy .RoundingModeType
  | tupleNil : FlatTy (.TupleType [])
  | tupleCons {t : Ty} {ts : List Ty} (h : FlatTy t) (hr : FlatTy (.TupleType ts)) :
      FlatTy (.TupleType (t :: ts))

/-- A type of elements whose kind determines the typing of the values of the encoded program that
relate at it: a type parameter, whose values are integers, a type of `FlatTy`, the elements `i`, bags
of elements `i` of `D`, and tuples of these. The elements `i` of bags are of the type `T0 i`, and their
values of the kind `κ i`. -/
inductive Exact (S : Sig) (T0 : Nat → Ty) (κ : Nat → Kind) (D : Nat → Prop) : Ty → Kind → Prop where
  | tparam (a : Id) : Exact S T0 κ D (.TypeParameter a) .int
  | flat {T : Ty} (h : FlatTy T) : Exact S T0 κ D T (pureKind S.paramKind T)
  | elem {i : Nat} (h : Exact S T0 κ D (T0 i) (κ i)) : Exact S T0 κ D (T0 i) (.elem i)
  | bag {i : Nat} (h : Exact S T0 κ D (T0 i) (κ i)) (hd : D i) :
      Exact S T0 κ D (.BagType (T0 i)) (.bag i)
  | tupleNil : Exact S T0 κ D (.TupleType []) (.tuple [])
  | tupleCons {t : Ty} {ts : List Ty} {k : Kind} {ks : List Kind} (h : Exact S T0 κ D t k)
      (hr : Exact S T0 κ D (.TupleType ts) (.tuple ks)) :
      Exact S T0 κ D (.TupleType (t :: ts)) (.tuple (k :: ks))

theorem FlatTy.enc {N : Names} : ∀ {T : Ty}, FlatTy T → encTy N T = T
  | _, .int | _, .bool | _, .unit | _, .rm => rfl
  | _, .tupleNil => by simp only [encTy, encTys]
  | _, .tupleCons h hr => by
    have e := hr.enc (N := N)
    simp only [encTy, Ty.TupleType.injEq] at e
    simp only [encTy, encTys, h.enc, e]

section
variable {O : Oracle} {P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {Ko : Value → Prop} {S : Sig}

/-- A primitive value of a class whose values are all of its type. -/
private theorem prim_typed (hO : O.Sound) {env : Env} {T : Ty} {v : Value}
    (hT : T = .UnitType ∨ T = .RoundingModeType)
    (h : Rel O P N R E T0 Ko S (pureKind S.paramKind T) v v') : O.has_type P env v' T = true := by
  rcases hT with rfl | rfl <;> simp only [pureKind] at h <;>
  · cases h with
    | prim _ _ h =>
      rw [hO.has_type _ _ _ _ (by wf_leaf)]
      cases v' <;> simp_all [Inox.Prim.PrimC.has, prim_has_type]

/-- The values of the encoded program that relate at the kind of a type of `FlatTy` are of that type. -/
theorem flat_typed (hO : O.Sound) (hT : O.Answered) {env : Env} :
    ∀ {T : Ty}, FlatTy T → ∀ {v v' : Value}, Rel O P N R E T0 Ko S (pureKind S.paramKind T) v v' →
      O.has_type P env v' T = true
  | _, .int, _, _, h => by
    simp only [pureKind] at h
    cases h
    exact hO.det Oracle.Det.int
  | _, .bool, _, _, h => by
    simp only [pureKind] at h
    cases h
    exact hO.det Oracle.Det.bool
  | _, .unit, _, _, h => prim_typed hO (.inl rfl) h
  | _, .rm, _, _, h => prim_typed hO (.inr rfl) h
  | _, .tupleNil, _, _, h => by
    simp only [pureKind, pureKinds] at h
    cases h
    exact (nil_typed hO _ _ _).2.2 rfl
  | _, .tupleCons ht hr, _, _, h => by
    simp only [pureKind, pureKinds] at h
    cases h with
    | tupleCons h1 h2 =>
      exact (tuple_cons_iff hO hT).2 ⟨_, _, rfl, flat_typed hO hT ht h1,
        flat_typed hO hT hr (by simpa only [pureKind] using h2)⟩

/-- The values of the encoded program that relate at the kind of a type of `Exact` are of what the
encoder makes of the type, where those that relate to the elements `i` of `Exact` are, and the
encodings of the types of the elements `i` of `D` are types of elements. -/
theorem exact_typed {κ : Nat → Kind} {D : Nat → Prop} (hO : O.Sound) (hT : O.Answered)
    (hN : N.Distinct) {inv bi eq : Id} (hP : HasBags N P) (hS : HasSort N inv bi P)
    (hW : HasWrap N eq P) (hD : ∀ i, D i → ElemTy O P (encTy N (T0 i)))
    (hR : ∀ i, Exact S T0 κ D (T0 i) (κ i) → ∀ v v', R i v v' →
      O.has_type P (.Env [] []) v' (encTy N (T0 i)) = true) :
    ∀ {T : Ty} {k : Kind}, Exact S T0 κ D T k → ∀ {v v' : Value}, Rel O P N R E T0 Ko S k v v' →
      O.has_type P (.Env [] []) v' (encTy N T) = true := by
  intro T k h
  induction h with
  | tparam a =>
    intro v v' hr
    cases hr
    simp only [encTy]
    exact (tparam_iff hO P [] _ a).2.2 ⟨_, rfl⟩
  | flat h =>
    intro v v' hr
    rw [h.enc]
    exact flat_typed hO hT h hr
  | elem h _ =>
    intro v v' hr
    cases hr with
    | elem _ _ _ hr => exact hR _ h v v' hr
  | @bag i h hd _ =>
    intro v v' hr
    have ho := hD i hd
    have eP : O.resolve [] (encTy N (T0 i)) = encTy N (T0 i) := Inox.Bridge.resolve_empty hO _
    cases hr with
    | bag _ t xs c args hxs henc hc ht hto =>
    obtain ⟨⟨d, ks, sh⟩, _⟩ := henc
    simp only [encTy]
    refine hO.det (has_type_wrap hO hN hP hS hW ?_ hto (shape_of sh fun k' hk => ?_) [])
    · rw [hO.resolve_all]
      simp only [hO.resolve_all [] [], Semantics.erase_all, eP, ho.erased]
    · obtain ⟨k, hk⟩ := shape_keys sh k' hk
      exact hO.det_true (ho.wf [] [] _ k' eP) (by
        simp only [Oracle.answer]
        rw [ho.same [] [] _ k' eP]; exact hR i h k k' hk)
  | tupleNil =>
    intro v v' hr
    cases hr
    simp only [encTy, encTys]
    exact (nil_typed hO _ _ _).2.2 rfl
  | tupleCons _ _ ih ihr =>
    intro v v' hr
    cases hr with
    | tupleCons h1 h2 =>
      have e := ihr h2
      simp only [encTy] at e
      simp only [encTy, encTys]
      exact (tuple_cons_iff hO hT).2 ⟨_, _, rfl, ih h1, e⟩

open Inox.Local in
/-- Every value that relates to the elements `i` of `base_exists` of a type of `Exact` is of the type of
these elements, where the encodings of the types of the elements of `D` are types of elements. -/
theorem elems_owned {Ps : Program} {κ : Nat → Kind} {D : Nat → Prop} {R' : Nat → Value → Value → Prop}
    {inv bi eq b1 b2 : Id} (hB : BaseCore O Ps P N R' E T0 Ko S inv bi eq b1 b2)
    (hD : ∀ i, D i → ElemTy O P (encTy N (T0 i))) {i : Nat}
    (hx : Exact S T0 κ D (T0 i) (κ i)) (hi : D i) : Owned O P N (elems O Ps P N T0 Ko S κ) T0 i := by
  have stage : ∀ n i, Exact S T0 κ D (T0 i) (κ i) → ∀ v v', stage O Ps P N T0 Ko S κ n i v v' →
      O.has_type P (.Env [] []) v' (encTy N (T0 i)) = true := by
    intro n
    induction n with
    | zero => exact fun _ _ _ _ h => h.elim
    | succ n ih =>
      intro i hx v v' h
      exact exact_typed hB.sound hB.typing hB.names hB.bags hB.sort hB.wrap hD ih hx h
  exact ⟨hD i hi, fun v v' ⟨n, h⟩ => stage n i hx v v' h⟩

open Inox.Local in
/-- The encodings of the types of elements of `ElemOf` are types of elements. -/
theorem elemOf_elemTy {Ps : Program} {R : Nat → Value → Value → Prop}
    {inv bi eq b1 b2 : Id} (hB : BaseCore O Ps P N R E T0 Ko S inv bi eq b1 b2) (hSo : S.Ok)
    (hC : Inox.CallPred.Same S.calls Ps P) {oks : Id → Bool} (hoS : PlainSorts Ps oks)
    (hoP : PlainSorts P oks) {F : Id → List Ty → Kind → Prop} {κ : Nat → Kind}
    (hF : SortsOf Ps P S N oks F T0 κ) {i : Nat} (h : ElemOf S N oks F T0 κ (T0 i) (κ i)) :
    ElemTy O P (encTy N (T0 i)) :=
  Fixed.elemTy hB.sound (fun n => (elemOf_fixed hB hSo hC hoS hoP hF n h (hB.erased i) (hB.noBag i)).2)
    (by rw [erase_enc, hB.erased i])

open Inox.Local in
/-- `Owned` for the elements of `base_exists` whose types are of `ElemOf` and `Exact`, where the
elements of the bags in them are of `ElemOf`. -/
theorem elems_owned_of {Ps : Program} {κ : Nat → Kind} {inv bi eq b1 b2 : Id}
    (hB : BaseCore O Ps P N (elems O Ps P N T0 Ko S κ) E T0 Ko S inv bi eq b1 b2) (hSo : S.Ok)
    (hC : Inox.CallPred.Same S.calls Ps P) {oks : Id → Bool} (hoS : PlainSorts Ps oks)
    (hoP : PlainSorts P oks) {F : Id → List Ty → Kind → Prop}
    (hF : SortsOf Ps P S N oks F T0 κ) {i : Nat}
    (hx : Exact S T0 κ (fun j => ElemOf S N oks F T0 κ (T0 j) (κ j)) (T0 i) (κ i))
    (hi : ElemOf S N oks F T0 κ (T0 i) (κ i)) : Owned O P N (elems O Ps P N T0 Ko S κ) T0 i :=
  elems_owned hB (fun _ h => elemOf_elemTy hB hSo hC hoS hoP hF h) hx hi

end

end Inox.Encoded

namespace Inox.Input
open Inox.Semantics Inox.Encoded

/-- Whether a type is of `FlatTy`. -/
def flatTyCheck : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .RoundingModeType => true
  | .TupleType [] => true
  | .TupleType (t :: ts) => flatTyCheck t && flatTyCheck (.TupleType ts)
  | _ => false

theorem flatTyCheck_sound : ∀ {T : Ty}, flatTyCheck T = true → FlatTy T
  | .IntegerType, _ => .int
  | .BooleanType, _ => .bool
  | .UnitType, _ => .unit
  | .RoundingModeType, _ => .rm
  | .TupleType [], _ => .tupleNil
  | .TupleType (t :: ts), h => by
    simp only [flatTyCheck, Bool.and_eq_true] at h
    exact .tupleCons (flatTyCheck_sound h.1) (flatTyCheck_sound h.2)
  | .CharType, h | .RealType, h | .StringType, h | .BVType _ _, h | .FPType _ _, h
  | .TypeParameter _, h | .SetType _, h | .BagType _, h | .MapType _ _, h | .ADTType _ _, h
  | .FunctionType _ _, h | .RefinementType _ _ _, h | .PiType _ _, h | .SigmaType _ _, h
  | .PropType, h => by simp [flatTyCheck] at h

/-- Whether the kind `k` of the type `T` determines the typing of the values of the encoded program
that relate at it (`Inox.Encoded.Exact`), where the bags in it are of elements of `D`. -/
def exactCheck (S : CSig) (T0 : Nat → Ty) (D : Nat → Bool) : Nat → Ty → Kind → Bool
  | 0, _, _ => false
  | n + 1, T, k =>
    (flatTyCheck T && kindEq k (pureKind S.sig.paramKind T)) ||
    match k with
    | .elem i => tyEq (T0 i) T && exactCheck S T0 D n T (elemKindAt S i)
    | .int => match T with
      | .TypeParameter _ => true
      | _ => false
    | .bag i => match T with
      | .BagType A => tyEq (T0 i) A && D i && exactCheck S T0 D n A (elemKindAt S i)
      | _ => false
    | .tuple [] => match T with
      | .TupleType [] => true
      | _ => false
    | .tuple (k :: ks) => match T with
      | .TupleType (t :: ts) => exactCheck S T0 D n t k && exactCheck S T0 D n (.TupleType ts) (.tuple ks)
      | _ => false
    | _ => false

theorem exactCheck_sound {S : CSig} {T0 : Nat → Ty} {D : Nat → Bool} :
    ∀ (n : Nat) {T : Ty} {k : Kind}, exactCheck S T0 D n T k = true →
      Exact S.sig T0 (elemKindAt S) (fun i => D i = true) T k
  | 0, _, _, h => by simp [exactCheck] at h
  | n + 1, T, k, h => by
    unfold exactCheck at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Bool.and_eq_true] at h
      rw [kindEq_eq h.2]
      exact .flat (flatTyCheck_sound h.1)
    split at h
    · rw [Bool.and_eq_true] at h
      cases tyEq_eq h.1
      exact .elem (exactCheck_sound n h.2)
    · split at h
      · exact .tparam _
      · cases h
    · split at h
      · simp only [Bool.and_eq_true] at h
        cases tyEq_eq h.1.1
        exact .bag (exactCheck_sound n h.2) h.1.2
      · cases h
    · split at h
      · exact .tupleNil
      · cases h
    · split at h
      · rw [Bool.and_eq_true] at h
        exact .tupleCons (exactCheck_sound n h.1) (exactCheck_sound n h.2)
      · cases h
    · cases h

end Inox.Input
