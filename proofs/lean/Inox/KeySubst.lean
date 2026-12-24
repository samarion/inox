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

end Inox.Encoded
