/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.SameAlike
public import Inox.Lowered.TypingOf
public import Inox.BagInput.PastValues
import all Inox.Semantics

@[expose] public section

/-!
# The values of type parameters that bodies only pass around

In an environment without type bindings, the values of a type parameter `a` are the generic values
`GenericV a n`, the same in both programs, and the relation at the kind `.other a` relates each to
itself only (`Rel.other`). So these values have encodings both ways, of the same type (`EncAlike`),
and are the same where these are (`SameTy`), whatever the programs, the relations of the elements and the
signature: `tparam_alike`. This is the parametric case of the types of the declarations of
uninterpreted functions with type parameters at the elements of these, which bodies only pass around.
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags

variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}

theorem rel_other_inv {a : Id} {v v' : Value} (h : Rel O P N R E T0 S (.other a) v v') :
    ∃ n, v = .GenericV a n ∧ v' = .GenericV a n := by
  cases h
  exact ⟨_, rfl, rfl⟩

theorem equiv_generic {a : Id} {n : Int} {w : Value} (h : equiv_value (.GenericV a n) w = true) :
    w = .GenericV a n := by
  simp only [equiv_value, decide_eq_true_eq] at h
  exact h.symm

theorem admissible_generic (L : List LambdaEntry) (a : Id) (n : Int) :
    admissible O P L (.TypeParameter a) (.GenericV a n) = true := by
  simp only [admissible, decide_eq_true_eq]
  refine ⟨.GenericV a n, [], ?_⟩
  simp [equiv_value, instances_ok, value_checks, erase, base_value, value_in_range]

theorem relA_other_iff {a : Id} {v v' : Value} :
    RelA O P N R E T0 S (.TypeParameter a) (.other a) v v' ↔ ∃ n, v = .GenericV a n ∧ v' = .GenericV a n := by
  constructor
  · rintro ⟨⟨w', hr, he⟩, -⟩
    obtain ⟨n, rfl, rfl⟩ := rel_other_inv hr
    exact ⟨n, rfl, equiv_generic he⟩
  · rintro ⟨n, rfl, rfl⟩
    exact ⟨⟨_, .other a n, by simp [equiv_value]⟩, by
      rw [show encTy N (.TypeParameter a) = .TypeParameter a from rfl]; exact admissible_generic _ a n⟩

section
variable (hO : O.Sound) (hTW : O.Answered)
include hO hTW

theorem has_type_generic_nil {Q : Program} {vars : List Binding} {a : Id} {v : Value} :
    O.has_type Q (.Env [] vars) v (.TypeParameter a) = true ↔ ∃ n, v = .GenericV a n :=
  Inox.Lowered.has_type_tparam_free hO hTW (by simp [env_types, lookup_type])

/-- **The values of a type parameter have encodings both ways and are the same**, at the kind `.other a`,
in environments without type bindings. -/
theorem tparam_alike (a : Id) :
    EncAlike O Ps P N R E T0 S (.TypeParameter a) (.other a) ∧ SameTy O Ps P N R E T0 S (.TypeParameter a) (.other a) := by
  refine ⟨fun vars vars' => ?_, ?_⟩
  · refine ⟨fun v' => ?_, fun v v' hr _ => ?_, fun v hv => ?_, fun v' hv' => ?_⟩
    · exact Oracle.WFC.leaf fun _ _ => by simp [Oracle.rhsWith, env_types, lookup_type, encTy]
    · obtain ⟨n, rfl, rfl⟩ := relA_other_iff.1 hr
      exact (has_type_generic_nil hO hTW).2 ⟨n, rfl⟩
    · obtain ⟨n, rfl⟩ := (has_type_generic_nil hO hTW).1 hv
      exact ⟨_, _, by simp [equiv_value], relA_other_iff.2 ⟨n, rfl, rfl⟩⟩
    · obtain ⟨n, rfl⟩ := (has_type_generic_nil hO hTW).1 hv'
      exact ⟨_, (has_type_generic_nil hO hTW).2 ⟨n, rfl⟩, relA_other_iff.2 ⟨n, rfl, rfl⟩⟩
  · intro x x' y y' hx hy _ _ qa _ d
    obtain ⟨n, rfl, rfl⟩ := rel_other_inv hx
    obtain ⟨m, rfl, rfl⟩ := rel_other_inv hy
    have e : ∀ fuel, O.value_eq Ps fuel (.GenericV a n) (.GenericV a m) =
        O.value_eq P fuel (.GenericV a n) (.GenericV a m) := fun _ => Inox.Typing.value_eq_scalar hO (Or.inl trivial)
    unfold same_upto_with
    split
    · rfl
    · simp [e]

end

end Inox.Encoded

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input

mutual
theorem foTyIn_erase {C : Coverage} {xs : List Id} : ∀ {t : Ty}, foTyIn C xs t = true → erase t = t
  | .TypeParameter _, _ => rfl
  | .TupleType ts, h => by
    simp only [foTyIn] at h
    have := foTysIn_erase h
    simp only [erase] at this ⊢
    rw [this]
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h | .StringType, h
  | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .PropType, h | .SetType _, h | .BagType _, h
  | .MapType _ _, h | .FunctionType _ _, h | .ADTType _ _, h | .RefinementType _ _ _, h | .PiType _ _, h
  | .SigmaType _ _, h => by
    simp only [foTyIn, foLeafOk, Bool.and_eq_true] at h
    exact foLeaf_erase h.1.1.1
theorem foTysIn_erase {C : Coverage} {xs : List Id} : ∀ {ts : List Ty}, foTysIn C xs ts = true → erase_all ts = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [foTysIn, Bool.and_eq_true] at h
    simp only [erase_all, foTyIn_erase h.1, foTysIn_erase h.2]
end

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id} {C : Coverage}
  {plain : Ty → Prop}

/-- **The first-order types where type parameters stand for themselves have encodings both ways and are the same**:
the types of `foTyIn C xs`, whose type parameters are of `xs` and of the kind `.other` (`tparam_alike`), and
whose other parts are first-order types of `foTyIn C []`, of which `hleaf` gives it. -/
theorem foTyIn_alike (hB : BaseCore O Ps P N R E T0 S inv bi eq b1 b2) (hK : Keeps O P plain) {xs : List Id}
    (htp : ∀ a, kindOf (K_of C) (.TypeParameter a) = .other a)
    (hleaf : ∀ t, foTyIn C [] t = true →
      EncAlike O Ps P N R E T0 S t (kindOf (K_of C) t) ∧ SameTy O Ps P N R E T0 S t (kindOf (K_of C) t))
    (hpl : ∀ ts, foTysIn C xs ts = true → plain (encTy N (.TupleType ts))) :
    ∀ t, foTyIn C xs t = true →
      EncAlike O Ps P N R E T0 S t (kindOf (K_of C) t) ∧ SameTy O Ps P N R E T0 S t (kindOf (K_of C) t)
  | .TypeParameter a, _ => by rw [htp]; exact tparam_alike hB.sound hB.typing a
  | .TupleType ts, h => by
    simp only [foTyIn] at h
    exact tuples ts h
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h | .StringType, h
  | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .PropType, h | .SetType _, h | .BagType _, h
  | .MapType _ _, h | .FunctionType _ _, h | .ADTType _ _, h | .RefinementType _ _ _, h | .PiType _ _, h
  | .SigmaType _ _, h => hleaf _ (by simpa [foTyIn] using h)
where
  tuples : ∀ ts, foTysIn C xs ts = true →
      EncAlike O Ps P N R E T0 S (.TupleType ts) (kindOf (K_of C) (.TupleType ts)) ∧
        SameTy O Ps P N R E T0 S (.TupleType ts) (kindOf (K_of C) (.TupleType ts))
    | [], _ => hleaf _ (by simp [foTyIn, foTysIn])
    | t :: ts, h => by
      simp only [foTysIn, Bool.and_eq_true] at h
      have h1 := foTyIn_alike hB hK htp hleaf hpl t h.1
      have h2 := tuples ts h.2
      simp only [Encoded.kindOf, Encoded.kindsOf] at h2 ⊢
      have he : erase (.TupleType (t :: ts)) = .TupleType (t :: ts) := by
        simp only [erase, erase_all, foTyIn_erase h.1, foTysIn_erase h.2]
      exact ⟨tuple_enc_alike hB hK he (hpl _ (by simp [foTysIn, h.1, h.2])) h1.1 h2.1,
        tuple_sameTy hB.sound hB.typing h1.2 h2.2⟩

end

end Inox.BagInput

