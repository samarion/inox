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

What the encoded program checks of a value (`value_checks`) gives more: the type arguments of the
values of sorts, so that the values that relate and check at the kind of a type of `Checked`, which
adds sorts without invariants whose fields are of `Checked` (`SortsChecked`), are typed
(`checked_typed`, `elems_ownedC`, which gives `OwnedC` of PairTyping.lean). `checkedCheck` decides
`Checked`. It doesn't give the annotations of sets and maps, nor their distinct elements, the bits of
bit vectors and floating-point values, nor the validity of characters, reals and strings.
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
    (hC : Inox.CallPred.Same S.calls Ps P) {oks : Id → Bool} (hoS : PlainSorts O Ps oks)
    (hoP : PlainSorts O P oks) {F : Id → List Ty → Kind → Prop} {κ : Nat → Kind}
    (hF : SortsOf Ps P S N oks F T0 κ) {i : Nat} (h : ElemOf S N oks F T0 κ (T0 i) (κ i)) :
    ElemTy O P (encTy N (T0 i)) :=
  Fixed.elemTy hB.sound (fun n => (elemOf_fixed hB hSo hC hoS hoP hF n h (hB.erased i) (hB.noBag i)).2)
    (by rw [erase_enc, hB.erased i])

open Inox.Local in
/-- `Owned` for the elements of `base_exists` whose types are of `ElemOf` and `Exact`, where the
elements of the bags in them are of `ElemOf`. -/
theorem elems_owned_of {Ps : Program} {κ : Nat → Kind} {inv bi eq b1 b2 : Id}
    (hB : BaseCore O Ps P N (elems O Ps P N T0 Ko S κ) E T0 Ko S inv bi eq b1 b2) (hSo : S.Ok)
    (hC : Inox.CallPred.Same S.calls Ps P) {oks : Id → Bool} (hoS : PlainSorts O Ps oks)
    (hoP : PlainSorts O P oks) {F : Id → List Ty → Kind → Prop}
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

namespace Inox.Encoded
open Inox.Semantics Inox.Bags Inox.Typing

section
variable {O : Oracle} {P : Program} {N : Names} {gt : List Instance}

end
end Inox.Encoded

namespace Inox.Encoded
open Inox.Semantics Inox.Bags Inox.Typing Inox.Local

private theorem ctx_type_zip : ∀ (tps : List Id) (args : List Ty) (a : Id),
    ctx_type (zip_params tps args) a = argS tps args a
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | x :: xs, t :: ts, a => by
    simp only [zip_params, ctx_type, argS, List.zip_cons_cons, List.lookup]
    by_cases h : a = x
    · subst h; simp
    · have hb : (a == x) = false := by simpa using h
      simp only [h, dite_false, hb]
      exact ctx_type_zip xs ts a

theorem argS_erased {tps : List Id} {args : List Ty} (h : erase_all args = args) {a : Id} {u : Ty}
    (hu : argS tps args a = some u) : erase u = u := by
  induction tps generalizing args with
  | nil => simp [argS] at hu
  | cons x xs ih =>
    cases args with
    | nil => simp [argS] at hu
    | cons t ts =>
      simp only [erase_all, List.cons.injEq] at h
      simp only [argS, List.zip_cons_cons, List.lookup] at hu
      split at hu
      · cases hu; exact h.1
      · exact ih h.2 hu

mutual
/-- The substitution of the semantics and that of `fieldAt` agree on erased types, at erased type
arguments. -/
theorem subst_zip {tps : List Id} {args : List Ty} (ha : erase_all args = args) :
    ∀ {F : Ty}, erase F = F → erase (subst_type (zip_params tps args) F) = tsubst (argS tps args) F
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => rfl
  | .TypeParameter a, _ => by
    simp only [subst_type, tsubst, ctx_type_zip]
    cases hu : argS tps args a with
    | none => rfl
    | some u => exact argS_erased ha hu
  | .TupleType ts, h => by
    simp only [erase, Ty.TupleType.injEq] at h
    simp only [subst_type, tsubst, erase, substs_zip ha h]
  | .SetType u, h => by
    simp only [erase, Ty.SetType.injEq] at h
    simp only [subst_type, tsubst, erase, subst_zip ha h]
  | .BagType u, h => by
    simp only [erase, Ty.BagType.injEq] at h
    simp only [subst_type, tsubst, erase, subst_zip ha h]
  | .MapType u w, h => by
    simp only [erase, Ty.MapType.injEq] at h
    simp only [subst_type, tsubst, erase, subst_zip ha h.1, subst_zip ha h.2]
  | .FunctionType ts u, h => by
    simp only [erase, Ty.FunctionType.injEq] at h
    simp only [subst_type, tsubst, erase, substs_zip ha h.1, subst_zip ha h.2]
  | .ADTType s ts, h => by
    simp only [erase, Ty.ADTType.injEq] at h
    simp only [subst_type, tsubst, erase, substs_zip ha h.2]
  | .RefinementType x u p, h => absurd h (erase_ne_refine _)
  | .PiType _ _, h => by simp [erase] at h
  | .SigmaType _ _, h => by simp [erase] at h
theorem substs_zip {tps : List Id} {args : List Ty} (ha : erase_all args = args) :
    ∀ {Fs : List Ty}, erase_all Fs = Fs →
      erase_all (subst_types (zip_params tps args) Fs) = tsubsts (argS tps args) Fs
  | [], _ => rfl
  | F :: Fs, h => by
    simp only [erase_all, List.cons.injEq] at h
    simp only [subst_types, erase_all, tsubsts, subst_zip ha h.1, substs_zip ha h.2]
end

end Inox.Encoded

namespace Inox.Encoded
open Inox.Semantics Inox.Bags Inox.Typing Inox.Local

/-- A type of elements whose kind, with what `value_checks` checks in the encoded program, determines
the typing of the values of the encoded program that relate at it: those of `Exact`, and the sorts of
`G` at type arguments, which `value_checks` fixes. The elements `i` of bags are of the type `T0 i`, and
their values of the kind `κ i`. -/
inductive Checked (S : Sig) (T0 : Nat → Ty) (κ : Nat → Kind) (D : Nat → Prop)
    (G : Id → List Ty → Kind → Prop) : Ty → Kind → Prop where
  | tparam (a : Id) : Checked S T0 κ D G (.TypeParameter a) .int
  | flat {T : Ty} (h : FlatTy T) : Checked S T0 κ D G T (pureKind S.paramKind T)
  | elem {i : Nat} (h : Checked S T0 κ D G (T0 i) (κ i)) : Checked S T0 κ D G (T0 i) (.elem i)
  | bag {i : Nat} (h : Checked S T0 κ D G (T0 i) (κ i)) (hd : D i) :
      Checked S T0 κ D G (.BagType (T0 i)) (.bag i)
  | sort {s : Id} {args : List Ty} {k : Kind} (h : G s args k) : Checked S T0 κ D G (.ADTType s args) k
  | tupleNil : Checked S T0 κ D G (.TupleType []) (.tuple [])
  | tupleCons {t : Ty} {ts : List Ty} {k : Kind} {ks : List Kind} (h : Checked S T0 κ D G t k)
      (hr : Checked S T0 κ D G (.TupleType ts) (.tuple ks)) :
      Checked S T0 κ D G (.TupleType (t :: ts)) (.tuple (k :: ks))

theorem Exact.checked {S : Sig} {T0 : Nat → Ty} {κ : Nat → Kind} {D : Nat → Prop}
    {G : Id → List Ty → Kind → Prop} {T : Ty} {k : Kind} (h : Exact S T0 κ D T k) :
    Checked S T0 κ D G T k := by
  induction h with
  | tparam a => exact .tparam a
  | flat h => exact .flat h
  | elem _ ih => exact .elem ih
  | bag _ hd ih => exact .bag ih hd
  | tupleNil => exact .tupleNil
  | tupleCons _ _ ih ihr => exact .tupleCons ih ihr

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {Ko : Value → Prop} {S : Sig} {gt : List Instance}

/-- The sorts of `G` at their type arguments are encoded as `SortEnc` says, with fields of `Checked`
types whose typing is fixed. -/
def SortsChecked (O : Oracle) (Ps P : Program) (N : Names) (S : Sig) (T0 : Nat → Ty) (κ : Nat → Kind)
    (D : Nat → Prop) (G : Id → List Ty → Kind → Prop) : Prop :=
  ∀ s args k, G s args k → erase_all args = args ∧ ∃ tps, SortEnc Ps P N S
    (fun T k => Checked S T0 κ D G T k ∧ ∀ n, Fixed O Ps T n ∧ Fixed O P (encTy N T) n) s args k tps

/-- The fields of a constructor of a sort of `G` that relate and check are typed. -/
private theorem fields_typed {κ : Nat → Kind} {D : Nat → Prop} {G : Id → List Ty → Kind → Prop}
    {tps : List Id} {args : List Ty} (ha : erase_all args = args) {m : Nat}
    (ih : ∀ {T : Ty} {k : Kind}, Checked S T0 κ D G T k → erase T = T → ∀ {v v' : Value},
      sizeOf v' < m → Rel O P N R E T0 Ko S k v v' → value_checks O P gt (O.lambdas P) (encTy N T) v' = true →
      O.has_type P (.Env [] []) v' (encTy N T) = true) :
    ∀ {ps : List Param} {ks : List Kind} {vs vs' : List Value},
      (∀ p ∈ ps, erase (paramTy p) = paramTy p) →
      List.Forall₂ (fun p k => Checked S T0 κ D G (fieldAt tps args (paramTy p)) k) ps ks →
      Rel O P N R E T0 Ko S (.tuple ks) (.TupleV vs) (.TupleV vs') → (∀ v' ∈ vs', sizeOf v' < m) →
      values_check O P gt (O.lambdas P) (erase_all (subst_types (zip_params tps (encTys N args))
        (param_types (encParams N ps)))) vs' = true →
      List.Forall₂ (fun v' p => O.has_type P (.Env [] []) v' (encTy N (fieldAt tps args (paramTy p))) = true)
        vs' ps
  | [], [], _, _, _, .nil, hr, _, _ => by cases hr; exact .nil
  | .Param x F :: ps, k :: ks, _, _, he, .cons hk hks, hr, hs, hc => by
    cases hr with
    | tupleCons h1 h2 =>
      have hF : erase F = F := he _ List.mem_cons_self
      simp only [encParams, param_types, subst_types, erase_all, values_check,
        Bool.and_eq_true] at hc
      have e : erase (subst_type (zip_params tps (encTys N args)) (encTy N F)) =
          encTy N (fieldAt tps args F) := by
        rw [subst_zip (by rw [erase_all_enc, ha]) (by rw [erase_enc, hF])]
        exact fieldAt_enc N hF
      rw [e] at hc
      have hF' : erase (fieldAt tps args F) = fieldAt tps args F := by
        have e := subst_zip (tps := tps) ha hF
        simp only [fieldAt, ← e, erase_erase]
      exact .cons (ih hk hF' (hs _ List.mem_cons_self) h1 hc.1)
        (fields_typed ha ih (fun p hp => he p (List.mem_cons_of_mem _ hp)) hks h2
          (fun v hv => hs v (List.mem_cons_of_mem _ hv)) hc.2)


/-- A value of a sort that checks is built by a constructor of the sort, at the type arguments, with
fields that check. -/
theorem adt_checks {s c : Id} {tparams : List Id} {tps vtps : List Ty} {xs : List Value}
    (hs : SortDef P s tparams) (h : value_checks O P gt (O.lambdas P) (.ADTType s tps) (.ADTV c vtps xs) = true) :
    ∃ fields, CtorDef P c s fields ∧ vtps = erase_all tps ∧
      values_check O P gt (O.lambdas P) (erase_all (subst_types (zip_params tparams tps) (param_types fields))) xs = true := by
  cases P with
  | Program fs cs ss is eqs ft =>
  obtain ⟨s3, eqf, hs⟩ := hs
  simp only [value_checks, field_types, hs] at h
  cases hl : lookup_ctor cs c
  case Ok d =>
    obtain ⟨c1, s2, fields⟩ := d
    simp only [hl] at h
    by_cases he : s2 = s
    · subst he
      simp only [dite_true, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨fields, ⟨c1, hl⟩, h.1, h.2⟩
    · simp [he] at h
  all_goals simp [hl] at h

/-- The values of the encoded program that relate at the kind of a type of `Checked` and check at what
the encoder makes of it are of that type, where those that relate to the elements `i` of `Checked`
and check are, the encodings of the types of the elements `i` of `D` are types of elements, and the
sorts of `G` are encoded as `SortsChecked` says. -/
theorem checked_typed {κ : Nat → Kind} {D : Nat → Prop} {G : Id → List Ty → Kind → Prop}
    (hO : O.Sound) (hT : O.Answered)
    (hN : N.Distinct) {inv bi eq : Id} (hP : HasBags N P) (hS : HasSort N inv bi P)
    (hW : HasWrap N eq P) (hD : ∀ i, D i → ElemTy O P (encTy N (T0 i)))
    (hG : SortsChecked O Ps P N S T0 κ D G)
    (hR : ∀ i, Checked S T0 κ D G (T0 i) (κ i) → ∀ v v', R i v v' →
      value_checks O P gt (O.lambdas P) (encTy N (T0 i)) v' = true →
      O.has_type P (.Env [] []) v' (encTy N (T0 i)) = true) :
    ∀ (m : Nat) {T : Ty} {k : Kind}, Checked S T0 κ D G T k → erase T = T → ∀ {v v' : Value},
      sizeOf v' < m → Rel O P N R E T0 Ko S k v v' → value_checks O P gt (O.lambdas P) (encTy N T) v' = true →
      O.has_type P (.Env [] []) v' (encTy N T) = true := by
  intro m
  induction m with
  | zero => exact fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ m ihm =>
  intro T k h
  induction h with
  | tparam a =>
    intro _ v v' _ hr _
    cases hr
    simp only [encTy]
    exact (tparam_iff hO P [] _ a).2.2 ⟨_, rfl⟩
  | flat h =>
    intro _ v v' _ hr _
    rw [h.enc]
    exact flat_typed hO hT h hr
  | elem h _ =>
    intro _ v v' _ hr hc
    cases hr with
    | elem _ _ _ hr => exact hR _ h v v' hr hc
  | @bag i h hd _ =>
    intro _ v v' _ hr hc
    have ho := hD i hd
    have eP : O.resolve [] (encTy N (T0 i)) = encTy N (T0 i) := Inox.Bridge.resolve_empty hO _
    cases hr with
    | bag _ t xs c args hxs henc hc' ht hto =>
    obtain ⟨⟨d, ks, sh⟩, _⟩ := henc
    have htc := wrap_check hW ho.erased (by simpa only [encTy] using hc)
    have keys := tree_keys_check hP hS ho.erased sh htc
    simp only [encTy]
    refine hO.det (has_type_wrap hO hN hP hS hW ?_ hto (shape_of sh fun k' hk => ?_) [])
    · rw [hO.resolve_all]
      simp only [hO.resolve_all [] [], Semantics.erase_all, eP, ho.erased]
    · obtain ⟨k, hk'⟩ := shape_keys sh k' hk
      exact hO.det_true (ho.wf [] [] _ k' eP) (by
        simp only [Oracle.answer]
        rw [ho.same [] [] _ k' eP]; exact hR i h k k' hk' (keys k' hk))
  | @sort s args k h =>
    intro _ v v' hs hr hc
    obtain ⟨ha, tps, hE⟩ := hG s args k h
    have hl' : (encTys N args).length = tps.length := by rw [encTys_length, hE.len]
    have fx := fun n => (hE.fixed (n := n) fun T k h => h.2 n).2
    have iP := sort_iff hO hE.sortP hl' (fx (sizeOf v')) (Inox.Bridge.resolve_all_empty hO _) []
      (Nat.lt_succ_self (sizeOf v'))
    simp only [encTy] at hc ⊢
    -- the constructor of the value, its fields and their kinds
    have key : ∀ {c : Id} {tps' : List Ty} {vs vs' : List Value},
        v' = .ADTV c tps' vs' → (∀ ps, CtorDef Ps c s ps → ∀ ks, CtorKind S c s args k ks →
          Rel O P N R E T0 Ko S (.tuple ks) (.TupleV vs) (.TupleV vs')) →
        O.has_type P (.Env [] []) v' (.ADTType s (encTys N args)) = true := by
      intro c tps' vs vs' e hrel
      subst e
      obtain ⟨fields, hcP, rfl, hvc⟩ := adt_checks hE.sortP hc
      obtain ⟨ps, hcS⟩ := hE.ctorP c fields hcP
      obtain rfl := hcP.eq (hE.ctorS c ps hcS)
      obtain ⟨ks, hk, hks⟩ := hE.fields c ps hcS
      have size : ∀ w ∈ vs', sizeOf w < m := by
        intro w hw
        have := List.sizeOf_lt_of_mem hw
        simp at hs
        omega
      have hf := fields_typed ha ihm (hE.erased c ps hcS)
        (hks.imp fun _ _ h => h.1) (hrel ps hcS ks hk) size hvc
      exact iP.2.2 ⟨c, _, vs', rfl, hcP,
        (fields_enc (q := fun v T => O.has_type P (.Env [] []) v T = true) (hE.erased c ps hcS)).2 hf⟩
    rcases hE.kind with rfl | ⟨κs, rfl⟩
    · cases hr with
      | @adt _ _ _ _ _ vs0 _ h' hr' _ =>
        refine key (vs := vs0) rfl fun ps _ ks hk => ?_
        rcases hk with ⟨_, _, fs0, h0, rfl⟩ | ⟨_, _, he, _, _⟩
        · rw [h'] at h0
          cases h0
          exact hr'
        · cases he
    · cases hr with
      | @app _ _ _ _ _ _ vs0 _ h' hr' _ _ =>
        refine key (vs := vs0) rfl fun ps _ ks hk => ?_
        rcases hk with ⟨_, he, _⟩ | ⟨fs0, κs', he, h0, rfl⟩
        · cases he
        · cases he
          rw [h'] at h0
          cases h0
          exact hr'
  | tupleNil =>
    intro _ v v' _ hr _
    cases hr
    simp only [encTy, encTys]
    exact (nil_typed hO _ _ _).2.2 rfl
  | tupleCons _ _ ih ihr =>
    intro he v v' hs hr hc
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at he
    cases hr with
    | @tupleCons _ _ w w' ws ws' h1 h2 =>
      simp only [encTy, encTys, value_checks, values_check, Bool.and_eq_true] at hc
      have s1 : sizeOf w' < m + 1 := by simp at hs; omega
      have s2 : sizeOf (Value.TupleV ws') < m + 1 := by simp at hs ⊢; omega
      have e := ihr (by simp only [erase, he.2]) s2 h2 (by simpa only [encTy, value_checks] using hc.2)
      simp only [encTy] at e
      simp only [encTy, encTys]
      exact (tuple_cons_iff hO hT).2 ⟨_, _, rfl, ih he.1 s1 h1 hc.1, e⟩

/-- Every value that relates to the elements `i` of `base_exists` of a type of `Checked` and checks at
the type of these elements is of that type, where the encodings of the types of the elements of `D` are
types of elements and the sorts of `G` are encoded as `SortsChecked` says. -/
theorem elems_ownedC {κ : Nat → Kind} {D : Nat → Prop} {G : Id → List Ty → Kind → Prop}
    {R' : Nat → Value → Value → Prop} {inv bi eq b1 b2 : Id}
    (hB : BaseCore O Ps P N R' E T0 Ko S inv bi eq b1 b2)
    (hD : ∀ i, D i → ElemTy O P (encTy N (T0 i))) (hG : SortsChecked O Ps P N S T0 κ D G) {i : Nat}
    (hx : Checked S T0 κ D G (T0 i) (κ i)) (hi : D i) :
    OwnedC O P N (elems O Ps P N T0 Ko S κ) T0 i := by
  have stage : ∀ n gt i, Checked S T0 κ D G (T0 i) (κ i) → ∀ v v', stage O Ps P N T0 Ko S κ n i v v' →
      value_checks O P gt (O.lambdas P) (encTy N (T0 i)) v' = true →
      O.has_type P (.Env [] []) v' (encTy N (T0 i)) = true := by
    intro n
    induction n with
    | zero => exact fun _ _ _ _ _ h => h.elim
    | succ n ih =>
      intro gt i hx v v' h hc
      exact checked_typed (gt := gt) hB.sound hB.typing hB.names hB.bags hB.sort hB.wrap hD hG
        (ih gt) _ hx (hB.erased i) (Nat.lt_succ_self _) h hc
  exact ⟨hD i hi, fun gt v v' ⟨n, h⟩ => stage n gt i hx v v' h⟩

end
end Inox.Encoded

namespace Inox.Input
open Inox.Semantics Inox.Encoded

/-- Whether the kind `k` of the type `T`, with what `value_checks` checks, determines the typing of the
values of the encoded program that relate at it (`Inox.Encoded.Checked`), where the bags in it are of
elements of `D` and its sorts at type arguments of `F`. -/
def checkedCheck (S : CSig) (T0 : Nat → Ty) (D : Nat → Bool) (F : List (Id × List Ty × Kind)) :
    Nat → Ty → Kind → Bool
  | 0, _, _ => false
  | n + 1, T, k =>
    (flatTyCheck T && kindEq k (pureKind S.sig.paramKind T)) ||
    (match T with
      | .ADTType s args => F.any fun e => e.1 == s && tysEq e.2.1 args && kindEq e.2.2 k
      | _ => false) ||
    match k with
    | .elem i => tyEq (T0 i) T && checkedCheck S T0 D F n T (elemKindAt S i)
    | .int => match T with
      | .TypeParameter _ => true
      | _ => false
    | .bag i => match T with
      | .BagType A => tyEq (T0 i) A && D i && checkedCheck S T0 D F n A (elemKindAt S i)
      | _ => false
    | .tuple [] => match T with
      | .TupleType [] => true
      | _ => false
    | .tuple (k :: ks) => match T with
      | .TupleType (t :: ts) =>
        checkedCheck S T0 D F n t k && checkedCheck S T0 D F n (.TupleType ts) (.tuple ks)
      | _ => false
    | _ => false

theorem checkedCheck_sound {S : CSig} {T0 : Nat → Ty} {D : Nat → Bool} {F : List (Id × List Ty × Kind)} :
    ∀ (n : Nat) {T : Ty} {k : Kind}, checkedCheck S T0 D F n T k = true →
      Checked S.sig T0 (elemKindAt S) (fun i => D i = true) (fun s args k => (s, args, k) ∈ F) T k
  | 0, _, _, h => by simp [checkedCheck] at h
  | n + 1, T, k, h => by
    unfold checkedCheck at h
    rw [Bool.or_assoc, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Bool.and_eq_true] at h
      rw [kindEq_eq h.2]
      exact .flat (flatTyCheck_sound h.1)
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · obtain ⟨⟨s', args', k'⟩, he, h⟩ := List.any_eq_true.1 h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨rfl, h1⟩, h2⟩ := h
        cases tysEq_eq h1
        cases kindEq_eq h2
        exact .sort he
      · cases h
    split at h
    · rw [Bool.and_eq_true] at h
      cases tyEq_eq h.1
      exact .elem (checkedCheck_sound n h.2)
    · split at h
      · exact .tparam _
      · cases h
    · split at h
      · simp only [Bool.and_eq_true] at h
        cases tyEq_eq h.1.1
        exact .bag (checkedCheck_sound n h.2) h.1.2
      · cases h
    · split at h
      · exact .tupleNil
      · cases h
    · split at h
      · rw [Bool.and_eq_true] at h
        exact .tupleCons (checkedCheck_sound n h.1) (checkedCheck_sound n h.2)
      · cases h
    · cases h

end Inox.Input
