/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.InputGraph
import Inox.Joined.Foralls

/-!
# Lowering without function values

`FirstOrder` says of a signature that it lowers no function values, no uninterpreted functions, no
merges of maps, no operations on floating-point numbers and no typing symbols. The graph of the
query then has nothing to answer but what the reading of the input (`InputOn`) says of it, so that
the constraints of the query that `holdsCheck` accepts hold where those of the input do
(`holds_firstOrder`), with any graph that the input is read with.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Encoded (FunIn)

/-- The signature `S` lowers first-order programs only. -/
structure FirstOrder (S : LSig) : Prop where
  tenv : S.tenv = []
  apps : ∀ g, S.apps g = none
  unints : ∀ f, S.unints f = none
  unintsT : ∀ f θ, S.unintsT f θ = none
  gfuns : ∀ f, S.gfuns f = none
  lams : ∀ c, S.lams c = none
  valKinds : ∀ t, S.valKinds t = []
  urefs : S.urefs = []
  merges : ∀ g kk, S.merges g kk = false
  consts : ∀ g, S.consts g = false
  fps : ∀ g, S.fps g = none
  nf : ∀ f, S.nf f = none
  tysI : ∀ t, S.tysI t = none
  typFns : S.typFns = []
  qfn : ∀ T, S.qfn T = none

variable {Gs G : Graph} [Gs.Unfolds] [G.Unfolds] {O : Oracle} {Ps P : Program} {S : LSig} {C : Codes} {Cd : Vals}
  {CT : DCodes} {cd : Ty → Value → Int}

/-- The constraint `q'` of the query that `holdsCheck` accepts for the constraint `q` of the input,
without the typings, the witnesses and the guards of quantifiers over data, holds where `q` does. -/
theorem holds_firstOrder {Pc : Program} (hO : O.Sound) (hTW : O.TypingWF Ps) (hTP : O.TypingWF P)
    (hS : FirstOrder S) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none → G g = none)
    (hIn : InputOn Gs G O Ps P S C Cd CT cd S.held)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hpt : partialFns Ps = true → S.isPartial = true)
    (hPc : Inox.Simplified.ctorsOf Pc = Inox.Simplified.ctorsOf Ps ∧
      Inox.Simplified.sortsOf Pc = Inox.Simplified.sortsOf Ps)
    (hDK : ∀ s tps E v, S.dsorts s (erase_all tps) = true → closedTys tps = true →
      O.has_type Ps E v (.ADTType s tps) = true →
      Has S.kinds Cd (.data (S.instOf s (erase_all tps))) v ∧ contains_function v = false)
    (hW : ∀ v' a c s' E', S.wraps a = some (c, s') → O.has_type P E' v' (.ADTType s' []) = true →
      ∃ i, v' = .ADTV c [] [.IntV i])
    (hBI : InvsBool O Ps) {Γ : Id → Option (Expr × LK)} {B : Int} {env env' : Env}
    (hty : env_types env = []) (hE : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT)
    {n : Nat} {q q' : Expr} {fuel : Int}
    (h : holdsCheck S Pc (fun _ => false) (fun _ _ _ _ => false) [] Γ [] [] [] [] n q q' = true)
    (hq : ftruth Gs O Ps fuel env q = .Ok true) :
    ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' q' = .Ok (.BoolV true) :=
  holds_sound hO hTW hTP hF hC hG hIn.src
    (fun g _ _ h => by rw [hS.apps] at h; cases h)
    (fun f _ _ h => by rw [hS.unints] at h; cases h)
    (fun f _ _ _ h => by rw [hS.unintsT] at h; cases h)
    (fun f _ _ _ h => by rw [hS.gfuns] at h; cases h)
    ⟨fun c _ _ _ h => (by obtain ⟨_, _, h, -⟩ := h; rw [hS.lams] at h; cases h),
      fun t k h => (by rw [hS.valKinds] at h; cases h)⟩
    hInl
    (fun f _ _ _ h => by rw [hS.urefs] at h; cases h)
    ⟨fun g _ h => (by rw [hS.merges] at h; cases h), fun g h => (by rw [hS.consts] at h; cases h),
      fun g _ h => (by rw [hS.fps] at h; cases h)⟩
    (fun h => absurd hS.urefs h)
    (fun hp => ⟨hpt hp, fun g _ _ h => (by rw [hS.apps] at h; cases h),
      fun f _ _ h => (by rw [hS.unints] at h; cases h),
      fun f _ _ _ h => (by rw [hS.unintsT] at h; cases h),
      fun f _ _ _ h => (by rw [hS.gfuns] at h; cases h)⟩)
    hS.tenv hPc hDK hBI hIn.invs hIn.truth hIn.refs
    ⟨fun f _ _ _ h => (by rw [hS.gfuns] at h; cases h), fun g _ _ h => (by rw [hS.apps] at h; cases h),
      fun f _ h => (by rw [hS.nf] at h; cases h), fun u _ _ _ _ h => (by rw [hS.unints] at h; cases h)⟩
    (fun t _ _ _ h => by rw [hS.tysI] at h; cases h)
    (up := id)
    { prim := fun _ _ => rfl
      data := fun _ _ _ _ _ _ h => by cases h
      wrap := hW
      tuple := fun _ => rfl
      total := fun _ _ _ _ _ _ h => by rw [hS.typFns] at h; cases h
      guarded := fun _ _ _ _ _ _ h => by rw [hS.typFns] at h; cases h
      code := fun T _ h => by rw [hS.qfn] at h; cases h }
    hty (fun U g h => by revert h; cases U <;> simp [witFnKind, fnTyGraph])
    hE (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ _ _ _ h => by cases h) n q q' (max fuel 0) (le_max_right _ _)
    (fun _ h => by cases h) h
    ((Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left fuel 0) q _).ok hq)

end Inox.Joined
