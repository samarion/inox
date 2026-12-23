/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.InputGraph
public import Inox.Joined.Foralls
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

/-- The signature `S` lowers no function values but those that dispatchers apply (`LSig.apps`). -/
structure ApplyOnly (S : LSig) : Prop where
  tenv : S.tenv = []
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

/-- The signature `S` lowers first-order programs only. -/
structure FirstOrder (S : LSig) : Prop extends ApplyOnly S where
  apps : ∀ g, S.apps g = none

variable {Gs G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {C : Codes} {Cd : Vals}
  {CT : DCodes} {cd : Ty → Value → Int}

/-- The graph `G` answers the dispatchers of `S` with the lowering of the results of the applications
that they are lowered from, on the graph `Gs` and in the semantics, and gets stuck where these do. -/
structure AppsOk (Gs G : Graph) (O : Oracle) (Ps : Program) (S : LSig) (C : Codes) (Cd : Vals)
    (CT : DCodes) : Prop where
  ok : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w → ∀ j B, codesAt CT g C j = some B → B w →
    ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
      ∀ fuel r, fapply Gs O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
        ∃ r', VK S.cmap C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r'
  stuck : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w → ∀ j B, codesAt CT g C j = some B → B w →
    ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
      ∀ fuel, fapply Gs O Ps fuel w vs = .Stuck →
        ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Stuck
  sem : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w → ∀ j B, codesAt CT g C j = some B → B w →
    ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
      ∀ fuel r, apply O Ps true fuel w vs = .Ok r → Has S.kinds Cd k r ∧
        ∃ r', VK S.cmap C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r'

/-- Where there are no dispatchers, nothing is needed. -/
theorem FirstOrder.appsOk (hS : FirstOrder S) : AppsOk Gs G O Ps S C Cd CT where
  ok g _ _ h := by rw [hS.apps] at h; cases h
  stuck g _ _ h := by rw [hS.apps] at h; cases h
  sem g _ _ h := by rw [hS.apps] at h; cases h

/-- The constraint `q'` of the query that `holdsCheck` accepts for the constraint `q` of the input,
without the typings, the witnesses and the guards of quantifiers over data, holds where `q` does, if
the graph of the query answers the dispatchers of the function values as the input applies these. -/
theorem holds_applyOnly [G.Reads] [G.Unfolds] [S.Applies Gs] [S.Selects Gs] {Pc : Program} (hO : O.Sound) (hTW : O.TypingWF Ps) (hTP : O.TypingWF P)
    (hS : ApplyOnly S) (hAp : AppsOk Gs G O Ps S C Cd CT) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none →
      G g = none ∨ AnsCall Gs G O Ps S.kinds Cd S.cmap C CT f o g ks k)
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
    (h : holdsCheck S noNx Pc (fun _ => false) (fun _ _ _ _ => false) [] Γ [] [] [] [] n q q' = true)
    (hq : ftruth Gs O Ps fuel env q = .Ok true) :
    ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' q' = .Ok (.BoolV true) :=
  holds_sound hO hTW hTP hF hC hG hIn.src
    hAp.ok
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
    (fun hp => ⟨hpt hp, hAp.stuck,
      fun f _ _ h => (by rw [hS.unints] at h; cases h),
      fun f _ _ _ h => (by rw [hS.unintsT] at h; cases h),
      fun f _ _ _ h => (by rw [hS.gfuns] at h; cases h)⟩)
    hS.tenv hPc hDK hBI hIn.invs hIn.truth hIn.refs
    ⟨fun f _ _ _ h => (by rw [hS.gfuns] at h; cases h), hAp.sem,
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
    hty noStuckAt_none (fun U g h => by revert h; cases U <;> simp [witFnKind, fnTyGraph])
    hE (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ _ _ _ h => by cases h) n q q' (max fuel 0) (le_max_right _ _)
    (fun _ h => by cases h) h
    ((Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left fuel 0) q _).ok hq)

/-- `holds_applyOnly` where there are no dispatchers. -/
theorem holds_firstOrder [G.Reads] [G.Unfolds] [S.Applies Gs] [S.Selects Gs] {Pc : Program} (hO : O.Sound) (hTW : O.TypingWF Ps) (hTP : O.TypingWF P)
    (hS : FirstOrder S) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none →
      G g = none ∨ AnsCall Gs G O Ps S.kinds Cd S.cmap C CT f o g ks k)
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
    (h : holdsCheck S noNx Pc (fun _ => false) (fun _ _ _ _ => false) [] Γ [] [] [] [] n q q' = true)
    (hq : ftruth Gs O Ps fuel env q = .Ok true) :
    ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' q' = .Ok (.BoolV true) :=
  holds_applyOnly hO hTW hTP hS.toApplyOnly hS.appsOk hF hC hG hIn hInl hpt hPc hDK hW hBI hty hE h hq

end Inox.Joined
