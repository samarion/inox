/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.EncodesSubst
public import Inox.KeyTy

@[expose] public section

/-! # Substitutions of elements keep the types of keys that the checks accept (`keyTyOk`) -/

namespace Inox.Encoded
open Inox.Semantics Inox.Typing

/-- Substitutions of elements keep the types of keys. -/
theorem keyTyOk_subst (σ : KSub) : ∀ {k : Kind} {t : Ty}, keyTyOk k t = true →
    keyTyOk (σ.kind k) t = true
  | .elem _, _, h | .other _, _, h => by simp [keyTyOk, fixedKind] at h
  | .int, _, h | .bool, _, h | .prim _, _, h | .adt _, _, h | .param _, _, h | .prop, _, h => by
    simpa only [KSub.kind] using h
  | .bag _, _, h | .tuple _, _, h | .fn _ _, _, h | .set _, _, h | .app _ _, _, h | .map _ _, _, h => by
    simpa [keyTyOk, keyTyIn, fixedKind, keyTyOf, KSub.kind] using h

theorem keyTyOk_refine {k : Kind} {x : Id} {t : Ty} {p : Expr} :
    keyTyOk k (.RefinementType x t p) = keyTyOk k t := by
  simp only [keyTyOk, keyTyIn, erase, keyInfTy]

theorem keyTyOkT_refine {x : Id} {t : Ty} {p : Expr} :
    keyTyOkT (.RefinementType x t p) = keyTyOkT t := by
  simp only [keyTyOkT, erase, keyInfTy]

/-- The written types of keys of `keyTyOkT` are types of keys of the kinds that the encoder gives them,
under any substitution of their type parameters. -/
theorem keyTyOkT_kind (K : EncCfg) (sub : List Param) : ∀ {t : Ty}, keyTyOkT t = true →
    keyTyOk (kindOf K (erase (subst_type sub t))) t = true
  | .RefinementType x t p, h => by
    rw [keyTyOkT_refine] at h
    rw [keyTyOk_refine]
    simpa only [subst_type, erase] using keyTyOkT_kind K sub h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .BVType _ _, _ | .RoundingModeType, _ => by
    simp [subst_type, erase, kindOf, keyTyOk, keyTyIn, fixedKind, keyTyOf, isBaseTy]
  | .TupleType ts, h | .SetType _, h | .MapType _ _, h => by
    simp only [keyTyOkT, erase] at h
    simp [subst_type, erase, kindOf, keyTyOk, keyTyIn, fixedKind, keyTyOf, h]
  | .FPType _ _, h | .TypeParameter _, h | .BagType _, h | .ADTType _ _, h | .FunctionType _ _, h
  | .PiType _ _, h | .SigmaType _ _, h | .PropType, h => by
    simp [keyTyOkT, erase, keyInfTy] at h

end Inox.Encoded
