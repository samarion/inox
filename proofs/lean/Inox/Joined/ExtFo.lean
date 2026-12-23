/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.ExtTy
import Inox.Joined.ExtTypes
import Inox.Joined.PropLink
import Inox.Joined.Stored
import Inox.Joined.FoEq
import Inox.Joined.ShTy
import Inox.Lowered.TypingOf
import Inox.Joined.FnTyErase

/-!
# First-order types at which extensional equality and typing go by the shapes of values

At every first-order type, two values are extensionally equal exactly when their normal forms for
the equality are the same (`ext_canonD`, `resT0_of_fo`). At the types of `shTy`, the semantics
gives the type exactly the values of its shape (`argT0_of_sh`): primitive types, type parameters,
tuples, sets and maps whose elements and keys are of types that the semantics compares as values,
and datatypes of the sorts of `shSorts`, without invariants, custom equalities nor refined fields,
whose fields are of such types.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {O : Oracle} {P : Program}

/-- At every first-order type, extensional equality compares the normal forms of values. -/
theorem resT0_of_fo (hO : O.Sound) (hEC : O.ExtCoherent) {T : Ty} (hT : FoTy P T) : ResT0 O P T :=
  ⟨hT, fun a b ha hb => ext_canonD hO hEC (max (sizeOf a) (sizeOf b) + 1) T a b (by omega)
    (by omega) hT ha hb⟩

/-- The semantics gives the types of `shTy` exactly the values of their shapes. -/
theorem argT0_of_sh (hO : O.Sound) (hTW : O.TypingWF P) {T : Ty} (hT : Sh P T) : ArgT0 O P T :=
  ⟨sh_fo hT, fun v => has_type_sh hO hTW hTW _ T v [] (Nat.lt_succ_self _) hT⟩

/-- Where the program compares functions by their values, function values of a type of `extTy` are
extensionally equal exactly when they are of one class (`ext_iff_csame`). -/
theorem extT_of_extTy (hO : O.Sound) (hTW : O.TypingWF P) (hEC : O.ExtCoherent) :
    ∀ {T : Ty}, extTy P T = true → ExtT O P T
  | .FunctionType Ts U, h => by
    simp only [extTy, extTyOf, Bool.and_eq_true, shTys_iff] at h
    exact .fn (fun T hT => argT0_of_sh hO hTW (h.1 T hT)) (extT_of_extTy hO hTW hEC h.2)
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .TupleType _, h | .SetType _, h | .BagType _, h
  | .MapType _ _, h | .ADTType _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h | .RefinementType _ _ _, h =>
    .res (resT0_of_fo hO hEC (sh_fo (by simpa only [extTy, extTyOf] using h)))

/-! ## Function values of the types -/

/-- A value of a type of `extTy` whose closures are type checked is of `ExtV`. -/
theorem extV_of_tcv (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') : ∀ {T : Ty},
    extTy P T = true → ∀ {v : Value}, TCV O P T v → ExtV O P T v
  | .FunctionType Ts U, hT, v, h => by
    simp only [extTy, extTyOf, Bool.and_eq_true, shTys_iff] at hT
    unfold ExtV
    obtain ⟨ps, b, e, rfl⟩ := tcv_closure h
    refine ⟨tcv_tr h, ⟨ps, b, e, rfl⟩, by rw [ptypes, tcv_params hO.toSoundRest h],
      fun xs hxs a ⟨n, ha⟩ => extV_of_tcv hO hTW hT.2 ?_⟩
    exact (resAll_tcv hO h (tcvl_of_trl (fun T hm => sh_fo (hT.1 T hm)) hxs)).answer hTW n a ha
  | .IntegerType, _, _, h | .BooleanType, _, _, h | .UnitType, _, _, h | .CharType, _, _, h
  | .RealType, _, _, h | .StringType, _, _, h | .BVType _ _, _, _, h | .FPType _ _, _, _, h
  | .RoundingModeType, _, _, h | .TypeParameter _, _, _, h | .TupleType _, _, _, h
  | .SetType _, _, _, h | .BagType _, _, _, h | .MapType _ _, _, _, h | .ADTType _ _, _, _, h
  | .PropType, _, _, h | .PiType _ _, _, _, h | .SigmaType _ _, _, _, h
  | .RefinementType _ _ _, _, _, h => by simpa only [ExtV] using tcv_tr h

end Inox.Joined
