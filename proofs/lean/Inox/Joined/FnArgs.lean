/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Read
import Inox.Typing

namespace Inox.Joined

/-!
# Arguments of types of integers and Booleans

Values that Inox gives types of integers and Booleans are of these types as `OfTy` types them.
-/

variable [Inox.Bridge.FunTyping]

open Inox.Semantics
open Inox.Simplified (OfTy)

omit [Bridge.FunTyping] in
theorem erase_of_intOrBool : ∀ (T : Ty), intOrBool (baseTy T) = true → erase T = baseTy T
  | .RefinementType _ B _, h => by
    simp only [baseTy] at h ⊢; simp only [erase]; exact erase_of_intOrBool B h
  | .IntegerType, _ => rfl
  | .BooleanType, _ => rfl
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h | .BVType _ _, h
  | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h | .TupleType _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .ADTType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by simp [baseTy, intOrBool] at h

/-- Values that Inox gives the types without refinements of types of integers and Booleans are
of these types as `OfTy` types them. -/
theorem ofTys_of_have_types {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {env : Env}
    {cs : List Constructor} {ss : List ADTSort} :
    ∀ {xs : List Value} {Ts : List Ty}, (∀ T ∈ Ts, intOrBool (baseTy T) = true) →
      O.have_types P env xs (erase_all Ts) = true →
      List.Forall₂ (fun x T => OfTy cs ss T x) xs Ts
  | [], [], _, _ => .nil
  | [], _ :: _, _, h => by simp only [erase_all] at h; (rw [(hTW.so hO).have_types] at h <;> try twf); cases h
  | _ :: _, [], _, h => by simp only [erase_all] at h; (rw [(hTW.so hO).have_types] at h <;> try twf); cases h
  | x :: xs, T :: Ts, hT, h => by
    simp only [erase_all] at h
    (rw [(hTW.so hO).have_types] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    have hb := hT T List.mem_cons_self
    have h1 : OfTy cs ss (baseTy (erase T)) x :=
      ofTy_intOrBool hO hTW (erase T) (by rw [erase_of_intOrBool T hb, baseTy_baseTy]; exact hb) h.1
    rw [erase_of_intOrBool T hb, baseTy_baseTy] at h1
    exact .cons (ofTy_of_base T h1)
      (ofTys_of_have_types hO hTW (fun U hU => hT U (List.mem_cons_of_mem _ hU)) h.2)


end Inox.Joined
