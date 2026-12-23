/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ExtTy
public import Inox.Joined.ExtTypes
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
# Types at which extensional equality is the equality of classes

At the types of `toldTy`, the semantics gives the type exactly the values of type-checked closures,
functions of any order included where functions are partial (`has_type_told`). At the types of
`extTy`, whose functions have parameters of such types, two values of type-checked closures are
extensionally equal exactly when they are of one class (`ext_iff_csame`, by `extT_of_extTy`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {O : Oracle} {P : Program} [KeepsAdmitted O P] (hO : O.Sound) (hTW : O.TypingWF P)
include hO hTW

/-- The semantics gives the types of `toldTy` exactly the values of type-checked closures, in every
environment. -/
theorem has_type_told {T : Ty} (hT : Told P T) (E : List Binding) (v : Value) :
    O.has_type P (.Env [] E) v T = true ↔ TCV O P T v := by
  simp only [Told, toldTy, Bool.or_eq_true, Bool.and_eq_true] at hT
  rcases hT with h | ⟨hP, h⟩
  · exact has_type_sh_tcv hO hTW h E v
  · exact has_type_kn hO hTW (partFns_iff.1 hP) T h E v

theorem have_types_told {Ts : List Ty} (hT : ∀ T ∈ Ts, Told P T) (E : List Binding)
    (xs : List Value) : O.have_types P (.Env [] E) xs Ts = true ↔ TCVL O P Ts xs := by
  rw [Inox.Lowered.have_types_iff hO hTW, tcvl_iff_forall₂]
  exact forall₂_congr_mem fun v _ T hm => has_type_told hO hTW (hT T hm) E v

theorem argsTold_told {Ts : List Ty} (hT : ∀ T ∈ Ts, Told P T) : ArgsTold (.admitted O P) O P Ts :=
  have_types_told hO hTW hT []

omit hO hTW in
theorem told_erase {T : Ty} (h : Told P T) : erase T = T := by
  simp only [Told, toldTy, Bool.or_eq_true, Bool.and_eq_true] at h
  exact h.elim sh_erase fun h => knTy_erase T h.2

omit hO hTW in
/-- Where functions are total, the types of `toldTy` are those of `shTy`. -/
theorem told_sh {T : Ty} (h : Told P T) (hP : partFns P = false) : Sh P T := by
  simpa [Told, toldTy, hP] using h

/-- The types of `extTy` are those of `ext_iff_csame`. -/
theorem extT_of_extTy : ∀ {T : Ty}, extTy P T = true → ExtT O P T
  | .FunctionType Ts U, h => by
    simp only [extTy, extTyOf, Bool.and_eq_true, List.all_eq_true] at h
    exact .fn (argsTold_told hO hTW h.1) (extT_of_extTy h.2)
  | .TupleType Ts, h => by
    simp only [extTy, extTyOf, extTysOf_iff] at h
    exact .tuple fun T hT =>
      have := List.sizeOf_lt_of_mem hT
      extT_of_extTy (h T hT)
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .SetType _, h | .BagType _, h
  | .MapType _ _, h | .ADTType _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h | .RefinementType _ _ _, h =>
    .fo (by simpa only [extTy, extTyOf] using h)

end Inox.Joined
