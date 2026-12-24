/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LetArgs
public import Inox.InstSubst
public import Inox.Rules.FRespectsGraph
public import Inox.Lowered.Kinds
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Unfolding a call of a function with type parameters

A call of a function with type parameters evaluates the body of the function where the type
parameters are bound to the type arguments of the call. Its unfolding is the body where the type
parameters are replaced by the type arguments (`esubst`), under lets of the parameters
(`letArgs`), which evaluates in the environment of the call. Where the type arguments are plain
(`closedTyArg`: no type parameters, refinements or dependent types) and the body names no other
type parameters, the body and its instance match as the body matches itself
(`TypeSubst.inst_all`, `tsubOn_bind`), so they have equivalent values (`FEquivalent.feval_respects_k`):
the closures that the body builds capture its type bindings, which the instance doesn't, so the
values are the same only up to `EV` (`genUnfold_ev`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Equivalent Inox.FEquivalent Inox.TypeSubst Inox.Semantics.Intended

mutual
/-- The type has no type parameters, refinements or dependent types. -/
def closedTyArg : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType => true
  | .TupleType ts => closedTyArgs ts
  | .SetType u | .BagType u => closedTyArg u
  | .MapType u w => closedTyArg u && closedTyArg w
  | .FunctionType ts u => closedTyArgs ts && closedTyArg u
  | .ADTType _ ts => closedTyArgs ts
  | _ => false
/-- `closedTyArg` of each type. -/
def closedTyArgs : List Ty → Bool
  | [] => true
  | t :: ts => closedTyArg t && closedTyArgs ts
end

mutual
/-- A plain type resolves to itself in any environment and has no refinements to erase. -/
theorem closedArg_resolve (tys : List TypeBinding) : ∀ t : Ty, closedTyArg t = true →
    resolveT tys t = t ∧ erase t = t
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => by
    simp [resolveT, erase]
  | .TupleType ts, h => by
    obtain ⟨h1, h2⟩ := closedArgs_resolve tys ts (by simpa [closedTyArg] using h)
    simp [resolveT, erase, h1, h2]
  | .SetType u, h | .BagType u, h => by
    obtain ⟨h1, h2⟩ := closedArg_resolve tys u (by simpa [closedTyArg] using h)
    simp [resolveT, erase, h1, h2]
  | .MapType u w, h => by
    simp only [closedTyArg, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := closedArg_resolve tys u h.1
    obtain ⟨h3, h4⟩ := closedArg_resolve tys w h.2
    simp [resolveT, erase, h1, h2, h3, h4]
  | .FunctionType ts u, h => by
    simp only [closedTyArg, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := closedArgs_resolve tys ts h.1
    obtain ⟨h3, h4⟩ := closedArg_resolve tys u h.2
    simp [resolveT, erase, h1, h2, h3, h4]
  | .ADTType s ts, h => by
    obtain ⟨h1, h2⟩ := closedArgs_resolve tys ts (by simpa [closedTyArg] using h)
    simp [resolveT, erase, h1, h2]
  | .TypeParameter _, h | .RefinementType _ _ _, h | .PiType _ _, h | .SigmaType _ _, h
  | .PropType, h => by simp [closedTyArg] at h
/-- `closedArg_resolve` of each type. -/
theorem closedArgs_resolve (tys : List TypeBinding) : ∀ ts : List Ty, closedTyArgs ts = true →
    resolveA tys ts = ts ∧ erase_all ts = ts
  | [], _ => by simp [resolveA, erase_all]
  | t :: ts, h => by
    simp only [closedTyArgs, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := closedArg_resolve tys t h.1
    obtain ⟨h3, h4⟩ := closedArgs_resolve tys ts h.2
    simp [resolveA, erase_all, h1, h2, h3, h4]
end

theorem closedArg_not_tp {t : Ty} (h : closedTyArg t = true) (x : Id) : t ≠ .TypeParameter x := by
  rintro rfl; simp [closedTyArg] at h

/-- A plain type matches itself, pairing no variables, in any environment. -/
theorem pair_closedArg (tys : List TypeBinding) {u : Ty} (h : closedTyArg u = true) :
    pair_type tys tys [] u u = some [] := by
  obtain ⟨h1, h2⟩ := closedArg_resolve tys u h
  exact ((pair_resolved _ tys (Nat.lt_succ_self _) _).1 u (Nat.lt_succ_self _)
    (by rw [h1, h2])).2

/-- The type that the pairs of `ids` and `Us` give a type parameter is the one that it is bound
to in `bind_types`. -/
theorem lookup_bind_zip (tys : List TypeBinding) : ∀ (ids : List Id) (Us : List Ty) {x : Id} {u : Ty},
    (ids.zip Us).lookup x = some u →
      u ∈ Us ∧ ∃ a, lookup_type (bind_types ids Us tys) x = some (.TypeBinding a u tys)
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | y :: ids, U :: Us, x, u, h => by
    simp only [List.zip_cons_cons, List.lookup_cons] at h
    simp only [bind_types, lookup_type]
    by_cases hxy : x = y
    · subst hxy
      simp only [beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact ⟨List.mem_cons_self, _, by simp; rfl⟩
    · have hne : (x == y) = false := by simp [hxy]
      rw [hne] at h
      obtain ⟨hm, a, hl⟩ := lookup_bind_zip tys ids Us h
      exact ⟨List.mem_cons_of_mem _ hm, a, by simp [hxy, hl]⟩

theorem closedTyArgs_mem : ∀ {Us : List Ty}, closedTyArgs Us = true → ∀ u ∈ Us, closedTyArg u = true
  | [], _, _, hu => by cases hu
  | U :: Us, h, u, hu => by
    simp only [closedTyArgs, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h.1
    · exact closedTyArgs_mem h.2 u hu

/-- Plain type arguments, bound in `bind_types`, match the type parameters that they replace. -/
theorem tsubOn_bind {ids : List Id} {Us : List Ty} (tys : List TypeBinding)
    (hU : closedTyArgs Us = true) :
    TSubOn (domS (ids.zip Us)) (instS (ids.zip Us)) (bind_types ids Us tys) tys := fun x hx => by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨hm, a, hl⟩ := lookup_bind_zip tys ids Us hu
  have hp := closedTyArgs_mem hU u hm
  simp only [dsubst, instS, hu]
  rw [pair_type_bound [] hl hl, pair_type_unfold (bind_types ids Us tys) tys [] (.TypeParameter x) u,
    ite_eq_left (bound_iff.2 ⟨_, _, _, hl⟩), not_bound (closedArg_not_tp hp)]
  simp only [Bool.false_eq_true, ite_false]
  rw [unfold_left_eq, hl]
  dsimp only
  rw [pair_closedArg tys hp]
  rfl

/-- Whether `t'` is the body of the function that `t` calls, with its type parameters replaced by
the type arguments of the call, which are plain, under lets of its parameters to the arguments of
the call. -/
def genUnfoldCheck (fns : List FunDef) (t t' : Expr) : Bool :=
  match t with
  | .FunctionInvocation f tps args =>
    match lookup_fun fns f with
    | .Ok (.FunDef _ tparams params _ _ body) =>
      closedTyArgs tps && argsApart params args &&
        Inox.Lowered.exprEq 1000 (Inox.TypeSubst.esubst (outS (domS (tparams.zip tps))) body) body &&
        (fvE (Inox.TypeSubst.esubst (instS (tparams.zip tps)) body)).all (fun x => params.contains x) &&
        Inox.Lowered.exprEq 1000 (letArgs params args (Inox.TypeSubst.esubst (instS (tparams.zip tps)) body)) t'
    | _ => false
  | _ => false

section
variable {O : Oracle} {P : Program}

/-- The unfolding of a call has a value equivalent to that of the call. -/
theorem genUnfold_ev (hO : O.Sound) (hR : O.Respects) (hTW : O.TypingWF P) {fns : List FunDef}
    {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
    {eqm : FunctionEquality} {ft : FunctionTypes} (hP : P = .Program fns cs ss is eqm ft)
    {t t' : Expr} (h : genUnfoldCheck fns t t' = true) (fuel : Int) (env : Env) {v : Value}
    (hv : feval noGraph O P fuel env t = .Ok v) :
    ∃ w, feval noGraph O P fuel env t' = .Ok w ∧ EV v w := by
  have hF := Rules.fRespects_noGraph_of_typingWF (P := P) hO hR hTW
  unfold genUnfoldCheck at h
  split at h
  · next f tps args =>
    split at h
    · next g tparams params pts U body hf =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨hpl, ha⟩, hout⟩, hfv⟩, he⟩ := h
      obtain rfl := Inox.Lowered.exprEq_eq _ _ _ he
      have hout' := Inox.Lowered.exprEq_eq _ _ _ hout
      obtain ⟨tys, vars⟩ := env
      have hl := letArgs_eval (O := O) (P := P) (k := fuel) (tys := tys) (vs := vars)
        (b := Inox.TypeSubst.esubst (instS (tparams.zip tps)) body) (vs' := vars) ha fun _ _ _ _ => rfl
      simp only [fevalA] at hv
      revert hl
      cases hvs : feval_list noGraph O P fuel (.Env tys vars) args with
      | Stuck => rw [hvs] at hv; cases hv
      | OutOfFuel => rw [hvs] at hv; cases hv
      | Ok xs =>
        rintro ⟨bs, vs'', hbs, hz, hl⟩
        rw [hvs] at hv
        simp only at hv
        rw [hl, unfold_env hbs hz hfv]
        subst hP
        simp only [env_types] at hv
        unfold fcallA at hv
        split at hv
        · cases hv
        · simp only [hf, hbs] at hv
          have hS := tsubOn_bind (ids := tparams) tys hpl
          obtain ⟨ps, hps, hd⟩ := refl_expr (TEq.self (bind_types tparams tps tys)) Diag.nil body
          have hG : G [] bs bs (pair_expr (bind_types tparams tps tys) tys []
              body (Inox.TypeSubst.esubst (instS (tparams.zip tps)) body)) := by
            rw [(inst_all hS _).1 body (Nat.lt_succ_self _) hout' []]
            refine ⟨ps, hps, Rel.of_captures ((captures_iff _ _ _).2 fun x y hm => ?_)⟩
            obtain rfl := hd x y hm
            exact lookup_refl bs x fun v _ => eqv_refl v
          have hrl := (feval_respects_k hF.oracle hF.graph
            (asmC_respects hF.sound hF.oracle hF.graph hF.ext hF.types) hF.ext
            (fuel - 1).toNat (fuel - 1) (Nat.le_refl _) _ _ [] bs bs _ _ hG).1
          obtain ⟨w, hw, hev⟩ := hrl.ok hv
          exact ⟨w, (Inox.FMono.feval_mono_all hO (show fuel - 1 ≤ fuel by omega) _ _).ok hw, hev⟩
    · cases h
  · cases h

end

end Inox.Joined
