/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.QuotCall
public import Inox.Lowered.LowersEval
public import Inox.Props
public import Inox.Quotient.Laws
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics
import all Inox.FEval

@[expose] public section

/-!
# The calls of the predicates of the input in the query

A predicate of the input, whose body is a proposition, that the link lowers to a predicate of the
query, whose body is the lowering of it, holds or fails in the query where it holds or fails in the
input (`predCall_truth`), on the lowerings of the arguments: the call evaluates to its body, as a
proposition, in the environment of the arguments, whose truth the lowering keeps (`lowers_truth`),
and so does the call of the predicate of the query (`ptruth`).

An equivalence of a quotient that is such a predicate then holds in the query of the lowerings of
two values where it holds in the input of the values (`eqvP_lowered`, `EqvH`), where the input decides
the truth of its proposition (`PredDecided`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Encoded (FunIn)

set_option linter.unusedSectionVars false
variable {Gs G : Graph} [G.Unfolds] {O : Oracle} {Ps P : Program} {S : LSig} [S.Applies Gs] {C : Codes} {Cd : Vals}
  {CT : DCodes} {cd : Ty → Value → Int}

/-- A predicate `f` of the input, of the body `body` over `params`, is lowered to the predicate `g` of
the query, of the body `body'` over `params'`, at the parameters of the kinds `ks`: both bodies are
propositions, and `body'` is the lowering of `body` in the environment of the parameters. -/
structure PredLow (Gs G : Graph) (Ps P : Program) (S : LSig) (f g : Id) (o : Option (List Ty))
    (ks : List LK) : Prop where
  low : ∃ tparams params params' body body', FunIn f tparams params body Ps ∧
    FunIn g [] params' body' P ∧ params'.Nodup ∧ params.length = ks.length ∧
    params'.length = ks.length ∧ Inox.FMono.propForm body = true ∧
    Inox.FMono.propForm body' = true ∧
    Lowers (S.scope o tparams) (paramsCtx params params' ks) body body' .any
  free : Gs f = none
  freeQ : G g = none

/-- **A lowered predicate holds or fails in the query as it does in the input**: where the call of
the predicate `f` of the input evaluates to a proposition that holds or fails, the call of the
predicate `g` of the query, at the lowerings of the arguments, holds or fails, from some fuel on. -/
theorem predCall_truth [G.Reads] [S.Selects Gs] (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hS : ApplyLams S) (hLam : LamOk CT S C Cd Gs G O Ps)
    (hK : ∀ g, S.consts g = true → ConstOk G O P g)
    (hM : ∀ g kk, S.merges g kk = true → MergeOk G O P g kk) (hAp : AppsOk Gs G O Ps S C Cd CT)
    (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none →
      G g = none ∨ AnsCall Gs G O Ps S.kinds Cd S.cmap C CT f o g ks k)
    (hsrc : Source Gs G O Ps P S C Cd CT)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hpt : partialFns Ps = true → S.isPartial = true)
    {f g : Id} {ks : List LK} {tps : List Ty} {o : Option (List Ty)}
    (hL : PredLow Gs G Ps P S f g o ks)
    (ho : ∀ θ, o = some θ → θ = tps) (hcl : closedTys tps = true)
    {vs vs' : List Value} (hHas : Has S.kinds Cd (.tuple ks) (.TupleV vs))
    (hvrs : VKs S.cmap C ks vs vs' CT)
    {n m : Int} {t : Expr} {env : Env} (hc : fcall Gs O Ps n f tps [] vs = .Ok (.PropV t env))
    {b : Bool} (hr : ftruth Gs O Ps m env t = .Ok b) :
    ∃ N, ∀ n', N ≤ n' → ptruth G O P n' g [] vs' = .Ok b := by
  obtain ⟨tparams, params, params', body, body', hFS, hFP, hnd, hl1, hl2, hp, hp', hlow⟩ := hL.low
  obtain ⟨-, bs, hbs, hbody⟩ := fcall_inv hL.free hFS hc
  rw [Inox.FMono.feval_propForm hp] at hbody
  cases hbody
  rw [Inox.FLocal.ftruth_capture Inox.FLocal.asmC_local] at hr
  obtain ⟨bs', hbs', hl⟩ := bind_lowered hnd hl1 hl2 hHas hvrs hbs
  have hE := envOk_params (G := G) (O := O) (P := P) (tys := bind_types tparams tps [])
    (tys' := bind_types [] [] []) hl 0
  have hθ : TysAt S.tenv tps tps := by
    refine ⟨?_, hcl⟩
    rw [hS.tenv]
    exact List.map_id'' (fun t => Inox.Lowered.tyAt_nil t) _
  have hTy : TyOk O (S.scope o tparams).tenv (Env.Env (bind_types tparams tps []) bs) :=
    tyOk_scope (env := Env.Env [] []) hO (by rw [hS.tenv]; exact tyOk_nil _ _)
      (fun θ h => by rw [ho θ h]; exact hθ)
  have hlow' : Lowers (S.scope o tparams) (paramsCtx params params' ks) t body' (propK t) := by
    rw [show propK t = .any by simp [propK, hp]]; exact hlow
  obtain ⟨N, hN⟩ := lowers_truth hO hTW hF hC hG hsrc hAp.ok
    (fun f _ _ h => by rw [hS.unints] at h; cases h)
    (fun f _ _ _ h => by rw [hS.unintsT] at h; cases h)
    (fun f _ _ _ h => by rw [hS.gfuns] at h; cases h)
    ⟨hLam, fun t k h => (by rw [hS.valKinds] at h; cases h),
      fun t h => (by rw [hS.typs] at h; cases h)⟩
    hInl
    (fun f _ _ _ h => by rw [hS.urefs] at h; cases h)
    ⟨hM, hK, fun g _ h => (by rw [hS.fps] at h; cases h)⟩
    (fun h => absurd hS.urefs h)
    (fun hp => ⟨hpt hp, hAp.stuck,
      fun f _ _ h => (by rw [hS.unints] at h; cases h),
      fun f _ _ _ h => (by rw [hS.unintsT] at h; cases h),
      fun f _ _ _ h => (by rw [hS.gfuns] at h; cases h)⟩)
    hlow' hE hTy hr
  refine ⟨max N 0 + 1, fun n' hn' => ?_⟩
  unfold ptruth
  rw [fcall_fun hL.freeQ hFP (by omega) _ _ hbs', Inox.FMono.feval_propForm hp']
  simp only [Inox.FMono.leafT, show ¬ n' ≤ 0 by omega, ite_false, hp', ite_true]
  rw [Inox.FLocal.ftruth_capture Inox.FLocal.asmC_local]
  exact hN _ (by omega)

/-- The input decides the proposition of each call of the equivalence `f` on `x` and `y`, on the graph
`Gs`, as the oracle answers it: with some fuel, its truth is that of `prop_holds`. -/
def PredDecidedOn (Gs : Graph) (O : Oracle) (Ps : Program) (f : Id) (tps : List Ty) (x y : Value) : Prop :=
  ∀ n t env, call O Ps false n f tps [] [x, y] = .Ok (.PropV t env) →
    ∃ m b, ftruth Gs O Ps m env t = .Ok b ∧ O.answer (.prop_holds Ps env t) = b

/-- **An equivalence that is a predicate holds in the query as it does in the input** (what
`classOk_of` needs of it): where its call on `x` and `y` gives a proposition, which the input decides,
the predicate of the query that the link lowers it to holds or fails on the lowerings `x'` and `y'`
as the equivalence holds (`EqvH`) or not. -/
theorem eqvP_lowered [G.Reads] [S.Selects Gs] (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hS : ApplyLams S) (hLam : LamOk CT S C Cd Gs G O Ps)
    (hK : ∀ g, S.consts g = true → ConstOk G O P g)
    (hM : ∀ g kk, S.merges g kk = true → MergeOk G O P g kk) (hAp : AppsOk Gs G O Ps S C Cd CT)
    (hF : Funs Gs O Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none →
      G g = none ∨ AnsCall Gs G O Ps S.kinds Cd S.cmap C CT f o g ks k)
    (hsrc : Source Gs G O Ps P S C Cd CT)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hpt : partialFns Ps = true → S.isPartial = true)
    (hheld : ∀ fs cs ss is eqs ft, Ps = .Program fs cs ss is eqs ft →
      heldOk fs cs ss = true ∧ HeldOn Gs fs cs ss)
    {f g : Id} {k : LK} {tps : List Ty} {o : Option (List Ty)}
    (hL : PredLow Gs G Ps P S f g o [k, k])
    (ho : ∀ θ, o = some θ → θ = tps)
    (hh : ∀ fs cs ss is eqs ft, Ps = .Program fs cs ss is eqs ft → (heldSet fs cs ss).contains f = true)
    (hcl : closedTys tps = true)
    {x y x' y' : Value} (hx : Has S.kinds Cd k x) (hy : Has S.kinds Cd k y)
    (hvx : VK S.cmap C k x x' CT) (hvy : VK S.cmap C k y y' CT)
    (htot : ∃ n, (∃ b, call O Ps false n f tps [] [x, y] = .Ok (.BoolV b)) ∨
      ∃ t env, call O Ps false n f tps [] [x, y] = .Ok (.PropV t env))
    (hdec : PredDecidedOn Gs O Ps f tps x y) :
    ∃ n β, ptruth G O P n g [] [x', y'] = .Ok β ∧ (β = true ↔ Inox.Quotient.EqvH O Ps f tps x y) := by
  have held : ∀ {n v}, call O Ps false n f tps [] [x, y] = .Ok v → fcall Gs O Ps n f tps [] [x, y] = .Ok v := by
    intro n v h
    cases Ps with
    | Program fs cs ss is eqs ft =>
      obtain ⟨h1, h2⟩ := hheld _ _ _ _ _ _ rfl
      exact call_heldOn h1 h2 (hh _ _ _ _ _ _ rfl) h
  -- the call of a predicate gives its body, a proposition
  have hprop : ∀ {n v}, call O Ps false n f tps [] [x, y] = .Ok v → ∃ t env, v = .PropV t env := by
    intro n v h
    obtain ⟨tparams, params, params', body, body', hFS, -, -, -, -, hp, -⟩ := hL.low
    obtain ⟨-, bs, -, hbody⟩ := fcall_inv hL.free hFS (held h)
    rw [Inox.FMono.feval_propForm hp] at hbody
    cases hbody
    exact ⟨_, _, rfl⟩
  obtain ⟨n, ⟨b, hb⟩ | ⟨t, env, hc⟩⟩ := htot
  · obtain ⟨_, _, h⟩ := hprop hb; cases h
  obtain ⟨m, b, hr, hans⟩ := hdec n t env hc
  obtain ⟨N, hN⟩ := predCall_truth hO hTW hS hLam hK hM hAp hF hC hG hsrc hInl hpt hL ho hcl
    (.tupleCons hx (.tupleCons hy .tupleNil)) (vs' := [x', y']) (by simp only [VKs]; exact ⟨hvx, hvy, trivial⟩)
    (held hc) hr
  refine ⟨N, b, hN N (Int.le_refl _), ⟨fun hb => .inr ⟨n, t, env, hc, hans.trans hb⟩, ?_⟩⟩
  rintro (⟨n', h'⟩ | ⟨n', t', env', h', ht⟩)
  · cases Inox.Quotient.call_ok_det hO hc h'
  · cases Inox.Quotient.call_ok_det hO hc h'
    exact hans.symm.trans ht

end Inox.Joined
