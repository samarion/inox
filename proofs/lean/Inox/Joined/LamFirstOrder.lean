/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.FirstOrder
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
# Lowering with lambdas, without other function values

`ApplyLams` is `ApplyOnly` where the signature may name lambdas by constants (`LSig.lams`). The
constraints of the query that `holdsCheck` accepts then hold where those of the input do
(`holds_applyLams`), with any graph `Gs` that the input is read with, if the graph of the query
answers the constants of the lambdas with the lowerings of their closures (`LamOk`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Encoded (FunIn)

/-- The signature `S` lowers no function values but those that dispatchers apply (`LSig.apps`) and
the closures of the lambdas that it names by constants (`LSig.lams`), and no merges of maps or
operations on floating-point numbers. It may lower constant maps (`LSig.consts`). -/
structure ApplyLams (S : LSig) : Prop where
  tenv : S.tenv = absTys S.abs
  unints : ∀ f, S.unints f = none
  unintsT : ∀ f θ, S.unintsT f θ = none
  gfuns : ∀ f, S.gfuns f = none
  valKinds : ∀ t, S.valKinds t = []
  urefs : S.urefs = []
  fps : ∀ g, S.fps g = none
  nf : ∀ f, S.nf f = none
  tysI : ∀ t, S.tysI t = none
  typFns : S.typFns = []
  qfn : ∀ T, S.qfn T = none
  typs : ∀ t, S.typs t = false
  invSorts : S.invSorts = []

variable {Gs G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {C : Codes} {Cd : Vals}
  {CT : DCodes} {cd : Ty → Value → Int}

/-- The type parameters of the input are their own types. -/
theorem ApplyLams.tyOk0 (hS : ApplyLams S) (hO : O.Sound) : TyOk0 O S := fun _ he => by
  rw [hS.tenv]; exact tyOk_abs hO _ he

mutual
/-- A closed type has its type parameters, none, bound in any `Θ`. -/
theorem boundTy_of_closedTy (Θ : List (Id × Ty)) : ∀ {t : Ty}, closedTy t = true → boundTy Θ t = true
  | .TypeParameter _, h => by simp [closedTy] at h
  | .TupleType ts, h => by
    simp only [closedTy] at h; simp only [boundTy]; exact boundTys_of_closedTys Θ h
  | .SetType u, h | .BagType u, h => by
    simp only [closedTy] at h; simp only [boundTy]; exact boundTy_of_closedTy Θ h
  | .MapType u w, h => by
    simp only [closedTy, Bool.and_eq_true] at h
    simp only [boundTy, boundTy_of_closedTy Θ h.1, boundTy_of_closedTy Θ h.2, Bool.and_self]
  | .FunctionType ts u, h => by
    simp only [closedTy, Bool.and_eq_true] at h
    simp only [boundTy, boundTys_of_closedTys Θ h.1, boundTy_of_closedTy Θ h.2, Bool.and_self]
  | .ADTType _ ts, h => by
    simp only [closedTy] at h; simp only [boundTy]; exact boundTys_of_closedTys Θ h
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .PropType, h
  | .RefinementType _ _ _, h | .PiType _ _, h | .SigmaType _ _, h => by
    simpa only [boundTy] using h
/-- `boundTy_of_closedTy` of each type. -/
theorem boundTys_of_closedTys (Θ : List (Id × Ty)) : ∀ {ts : List Ty}, closedTys ts = true → boundTys Θ ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [closedTys, Bool.and_eq_true] at h
    simp only [boundTys, boundTy_of_closedTy Θ h.1, boundTys_of_closedTys Θ h.2, Bool.and_self]
end

/-- Type arguments whose type parameters are those of the input are themselves at its types. -/
theorem ApplyLams.tysAt (hS : ApplyLams S) {tps : List Ty} (hcl : boundTys S.tenv tps = true) :
    TysAt S.tenv tps tps := by
  have hm : tps.map (Inox.Lowered.tyAt S.tenv) = tps := by
    rw [hS.tenv]
    exact List.map_id'' (fun t => tyAt_free (freeTs_ids S.abs) t) _
  exact ⟨hm, hcl⟩

/-- A signature of `ApplyLams` refines no results of uninterpreted functions. -/
theorem ApplyLams.refsOk (hS : ApplyLams S) : RefsOk Gs G O Ps C Cd S CT :=
  ⟨fun f _ _ _ _ h => by simp [LSig.uref, hS.urefs] at h,
    fun f _ _ _ h => by rw [hS.unintsT] at h; cases h⟩

/-- The constraint `q'` of the query that `holdsCheck` accepts for the constraint `q` of the input,
without the typings, the witnesses and the guards of quantifiers over data, holds where `q` does, if
the graph of the query answers the dispatchers of the function values as the input applies these,
where the signature names lambdas by constants, which the graph of the query
answers with the lowerings of their closures (`hLam`), and lowers constant maps to calls of functions
that the graph answers with these maps (`hK`). -/
theorem holds_applyLams [ByResults] [G.Reads] [G.Unfolds] [S.Applies Gs] [S.Selects Gs] {Pc : Program} (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hTP : O.TypingWF P) (hS : ApplyLams S) (hLam : LamOk CT S C Cd Gs G O Ps)
    (hK : ∀ g, S.consts g = true → ConstOk G O P g) (hM : ∀ g kk, S.merges g kk = true → MergeOk G O P g kk)
    (hAp : AppsOk Gs G O Ps S C Cd CT) (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none →
      G g = none ∨ AnsCall Gs G O Ps S.kinds Cd S.cmap C CT f o g ks k)
    (hIn : InputOn Gs G O Ps P S C Cd CT cd)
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
    (h : holdsCheck S (fun _ => false) noNx Pc (fun _ => false) (fun _ _ _ _ => false) [] Γ [] {} [] [] n q q' = true)
    (hq : ftruth Gs O Ps fuel env q = .Ok true) :
    ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' q' = .Ok (.BoolV true) :=
  holds_sound hO hTW hTP hF hC hG hIn.src
    hAp.ok
    (fun f _ _ h => by rw [hS.unints] at h; cases h)
    (fun f _ _ _ h => by rw [hS.unintsT] at h; cases h)
    (fun f _ _ _ h => by rw [hS.gfuns] at h; cases h)
    ⟨hLam, fun t k h => (by rw [hS.valKinds] at h; cases h),
      fun t h => (by rw [hS.typs] at h; cases h)⟩
    hInl
    hS.refsOk
    ⟨hM, hK,
      fun g _ h => (by rw [hS.fps] at h; cases h)⟩
    (fun h => absurd hS.urefs h)
    (fun hp => ⟨hpt hp, hAp.stuck,
      fun f _ _ h => (by rw [hS.unints] at h; cases h),
      fun f _ _ _ h => (by rw [hS.unintsT] at h; cases h),
      fun f _ _ _ h => (by rw [hS.gfuns] at h; cases h)⟩)
    (hS.tyOk0 hO) hPc hDK hBI hIn.invs hIn.truth hIn.refs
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
      inv := fun _ _ _ _ _ _ _ h => by rw [hS.invSorts] at h; cases h
      shapes := hC.shapes
      code := fun T _ h => by rw [hS.qfn] at h; cases h }
    hty noStuckAt_none witsOk_nil
    hE (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ _ _ _ h => by cases h) (fun _ h => by cases h) n q q' (max fuel 0) (le_max_right _ _)
    (fun _ h => by cases h) h
    ((Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left fuel 0) q _).ok hq)

/-- Where `S` names no lambdas, the graph needn't answer any. -/
theorem lamOk_none (hS : ∀ c, S.lams c = none) : LamOk CT S C Cd Gs G O Ps :=
  fun _ c _ _ h => by obtain ⟨_, _, h, -⟩ := h; rw [LSig.at, hS] at h; cases h

end Inox.Joined
