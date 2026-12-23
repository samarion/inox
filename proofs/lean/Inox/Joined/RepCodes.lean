/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Codes
public import Inox.Lowered.Flat
public import Inox.Lowered.Representatives
import all Inox.Semantics

@[expose] public section


/-!
# The codes of the values of the input with their representatives

The facts of `Codes.lean`, where the lowering reads quotients by their representatives: they hold of
the values with these (`vk_flat`), which are of the kinds of the values (`has_repV`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Lowered

variable {O : Oracle} {Ps P : Program} {K : CMap} {C : Codes} {CT : DCodes} {Cd : Vals}
  {E Q : Id → Bool}

/-- `vk_of_vr_df`, whatever representatives the lowering reads: `DF` holds of the codes of the value
with these. -/
theorem vk_of_vr_reps (hR : Inox.Lowered.RepsOk O Ps P K.kinds Cd E C.rep)
    (hT : ∀ c s tps ks, K.kinds c tps = some (s, ks) → Q s = true →
      ks.all (LK.plainIn Q) = true)
    {v v' : Value} {k : LK} (hk : k.plainIn Q = true) (h : VR K C v v') (hh : Has K.kinds Cd k v)
    (hd : ∀ w, RepV C.rep v w → DF K CT k w v') : VK K C k v v' CT :=
  let ⟨w, hw, h1⟩ := vr_factor h
  vk_flat.mpr ⟨w, hw, vk_of_vr_df (Cd := ⟨Cd.code, fun _ => True, fun _ => True⟩) Codes.flat_plain hT
    (fun _ _ h => hR.clo h) hk h1 (has_repV hR hw hh) (hd w hw)⟩

end Inox.Joined
