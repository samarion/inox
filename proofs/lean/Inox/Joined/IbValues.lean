/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Read
import Inox.Joined.Codes

/-!
# Integers and Booleans as typed values

The integer and Boolean values of a type (`IBV`) are those that `OfTy` and Inox give the type.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes
open Inox.Simplified (OfTy)

/-- The integer and the Boolean types. -/
def isIB : Ty → Bool
  | .IntegerType | .BooleanType => true
  | _ => false

/-- A value of a type whose type without refinements is the integer or the Boolean type is of it. -/
theorem ibv_of_ofTy {cs : List Constructor} {ss : List ADTSort} :
    ∀ {T : Ty} {x : Value}, OfTy cs ss T x → isIB (baseTy T) = true → IBV (baseTy T) x
  | _, _, .int _, _ | _, _, .bool _, _ => trivial
  | _, _, .refine h, hp => by rw [baseTy] at hp ⊢; exact ibv_of_ofTy h hp
  | _, _, .real _, hp | _, _, .adt .., hp | _, _, .bv _, hp | _, _, .char _, hp | _, _, .unit, hp
  | _, _, .tparam .., hp | _, _, .fn, hp | _, _, .pi, hp | _, _, .sigma _, hp | _, _, .set _ _ _, hp | _, _, .map .., hp
  | _, _, .tuple _, hp => by simp [baseTy, isIB] at hp

theorem ofTy_of_ibv {cs : List Constructor} {ss : List ADTSort} :
    ∀ {T : Ty} {x : Value}, IBV T x → OfTy cs ss T x
  | .IntegerType, .IntV _, _ => .int _
  | .BooleanType, .BoolV _, _ => .bool _

variable {O : Oracle} {P : Program}

/-- Values that Inox types at integer and Boolean types are integers and Booleans. -/
theorem ibv_of_have_types (hO : O.Sound) (env : Env) : ∀ {xs : List Value} {As : List Ty},
    (∀ T ∈ As, intOrBool T = true) → O.have_types P env xs As = true → List.Forall₂ IBV As xs
  | [], [], _, _ => .nil
  | [], _ :: _, _, h => by rw [hO.have_types _ _ _ _ (by wf_leaf)] at h; cases h
  | _ :: _, [], _, h => by rw [hO.have_types _ _ _ _ (by wf_leaf)] at h; cases h
  | x :: xs, T :: As, hA, h => by
    rw [hO.have_types _ _ _ _ (have_types_base_wf hO env (intOrBool_base hA))] at h
    simp only [Bool.and_eq_true] at h
    have hT := hA T List.mem_cons_self
    refine .cons ?_ (ibv_of_have_types hO env (fun U hU => hA U (List.mem_cons_of_mem _ hU)) h.2)
    have h1 := h.1
    cases T <;> simp [intOrBool] at hT <;>
      (rw [hO.has_type _ _ _ _ (by wf_leaf)] at h1; cases x <;> simp_all [IBV])

/-- A type whose erasure is an integer or a Boolean type is one, without its refinements. -/
theorem baseTy_of_erase : ∀ {T : Ty}, intOrBool (erase T) = true → baseTy T = erase T
  | .RefinementType _ U _, h => by
    rw [erase] at h ⊢; rw [baseTy]; exact baseTy_of_erase h
  | .IntegerType, _ | .BooleanType, _ => rfl
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h | .BVType _ _, h
  | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h | .TupleType _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .ADTType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by simp [erase, intOrBool] at h

theorem ib_of_ibv : ∀ {As : List Ty} {xs : List Value},
    List.Forall₂ IBV As xs → ∀ T ∈ As, intOrBool T = true
  | [], [], .nil, _, hT => by cases hT
  | T :: As, x :: xs, .cons h1 h2, U, hU => by
    rcases List.mem_cons.mp hU with rfl | hU
    · cases U <;> cases x <;> simp_all [IBV, intOrBool]
    · exact ib_of_ibv h2 U hU

/-- Integers and Booleans of integer and Boolean types are of these types for Inox. -/
theorem have_types_of_ibv (hO : O.Sound) (env : Env) : ∀ {As : List Ty} {xs : List Value},
    List.Forall₂ IBV As xs → O.have_types P env xs As = true
  | [], [], .nil => by rw [hO.have_types _ _ _ _ (by wf_leaf)]
  | T :: As, x :: xs, .cons h1 h2 => by
    have hA : ∀ U ∈ T :: As, intOrBool U = true := ib_of_ibv (.cons h1 h2)
    rw [hO.have_types _ _ _ _ (have_types_base_wf hO env (intOrBool_base hA))]
    simp only [Bool.and_eq_true]
    refine ⟨?_, have_types_of_ibv hO env h2⟩
    rw [hO.has_type _ _ _ _ (by cases T <;> cases x <;> simp_all [IBV] <;> wf_leaf)]
    cases T <;> cases x <;> simp_all [IBV]

end Inox.Joined
