/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Read
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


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

variable {O : Oracle} {P : Program}

/-- A type whose erasure is an integer or a Boolean type is one, without its refinements. -/
theorem baseTy_of_erase : ∀ {T : Ty}, intOrBool (erase T) = true → baseTy T = erase T
  | .RefinementType _ U _, h => by
    rw [erase] at h ⊢; rw [baseTy]; exact baseTy_of_erase h
  | .IntegerType, _ | .BooleanType, _ => rfl
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h | .BVType _ _, h
  | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h | .TupleType _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .ADTType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by simp [erase, intOrBool] at h

end Inox.Joined
