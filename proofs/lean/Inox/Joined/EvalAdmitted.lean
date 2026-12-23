/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.LamsGeneric
import Inox.Joined.TcESubst
import Inox.Joined.ScopedTyping

/-!
# The lambdas of the instances of functions are listed

The bodies of the functions of a program type check generically (`GenericBodies`): with the type
parameters for themselves, and the types of the parameters as written. Evaluating a body at an
instance of its function then comes to the lambdas of `progLams P`, in contexts whose types are
those of the listed ones with the type parameters replaced by the type arguments of the instance
(`lamIn_call`).
-/

namespace Inox.Joined

open Inox.Semantics

/-- The bodies of the functions of `P` type check generically: some consistent instances have one
of each function at its own type parameters, with the types of its parameters and result as
written. -/
def GenericBodies (P : Program) : Prop :=
  ∃ GT, GTOk P GT ∧ ∀ g nm tparams ids pts r body,
    lookup_fun (progFuns P) g = .Ok (.FunDef nm tparams ids pts r body) →
      (.DefinedFun g, tparams.map .TypeParameter, erase_all pts, erase r) ∈ GT

theorem lookup_zip_tp : ∀ (xs : List Id) (x : Id),
    (xs.zip (xs.map Ty.TypeParameter)).lookup x = none ∨
      (xs.zip (xs.map Ty.TypeParameter)).lookup x = some (Ty.TypeParameter x)
  | [], _ => .inl rfl
  | y :: xs, x => by
    simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons]
    by_cases h : x = y
    · subst h; exact .inr (by simp)
    · have : (x == y) = false := by simpa using h
      rw [this]; exact lookup_zip_tp xs x

mutual
theorem tsubst_tps {f : Id → Option Ty} (hf : ∀ x, f x = none ∨ f x = some (Ty.TypeParameter x)) :
    ∀ t : Ty, Inox.Local.tsubst f t = t
  | .TypeParameter x => by
    rcases hf x with h | h <;> simp [Inox.Local.tsubst, h]
  | .TupleType ts => by simp [Inox.Local.tsubst, tsubsts_tps hf ts]
  | .SetType u => by simp [Inox.Local.tsubst, tsubst_tps hf u]
  | .BagType u => by simp [Inox.Local.tsubst, tsubst_tps hf u]
  | .MapType u w => by simp [Inox.Local.tsubst, tsubst_tps hf u, tsubst_tps hf w]
  | .FunctionType ts u => by simp [Inox.Local.tsubst, tsubsts_tps hf ts, tsubst_tps hf u]
  | .ADTType s ts => by simp [Inox.Local.tsubst, tsubsts_tps hf ts]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .RefinementType _ _ _ | .PropType
  | .PiType _ _ | .SigmaType _ _ => by simp [Inox.Local.tsubst]
theorem tsubsts_tps {f : Id → Option Ty} (hf : ∀ x, f x = none ∨ f x = some (Ty.TypeParameter x)) :
    ∀ ts : List Ty, Inox.Local.tsubsts f ts = ts
  | [] => rfl
  | t :: ts => by simp [Inox.Local.tsubsts, tsubst_tps hf t, tsubsts_tps hf ts]
end

/-- Substituting the type parameters for themselves only removes refinements. -/
theorem esubst_tps (xs : List Id) (T : Ty) :
    esubst (fun x => (xs.zip (xs.map Ty.TypeParameter)).lookup x) T = erase T :=
  tsubst_tps (lookup_zip_tp xs) _

/-- `tcE_subst` as `TysSubst`. -/
theorem tysSubst_of {P : Program} {GT0 GT : List (Callee × List Ty × List Ty × Ty)}
    {σ : List (Id × Ty)} (h0 : GTOk P GT0) (h : GTOk P GT) (hcl : closedTC P = true)
    (hI : InterpSubst P σ) : TysSubst P GT0 GT σ := fun e Γ0 Γ T0 T hC hT0 hT => by
  rw [tcE_subst h0 h hcl hI e (fun x U0 U hx hy => by
    have := hC x
    rw [hx, hy] at this
    exact Option.some.inj this) hT0 hT, erase_erase]

/-- A body of the program type checks generically, with consistent instances. -/
theorem GenericBodies.typed {P : Program} (hG : GenericBodies P) :
    ∃ GT0, GTOk P GT0 ∧ ∀ g nm tparams ids pts r body,
      lookup_fun (progFuns P) g = .Ok (.FunDef nm tparams ids pts r body) →
        ∃ T0, tcE (pCs P) (pSs P) GT0 [] (ids.zip (erase_all pts)) body = some T0 := by
  obtain ⟨GT0, h0, hm⟩ := hG
  refine ⟨GT0, h0, fun g nm tparams ids pts r body hg => ?_⟩
  obtain ⟨nm', tparams', ids', pts', r', body', hg', -, -, hb⟩ :=
    h0.fn (hm _ _ _ _ _ _ _ hg) rfl
  rw [hg] at hg'
  cases hg'
  exact ⟨_, tcE_mono_of (instAgree_refl GT0) (fun T => by rw [esubst_nil, esubst_tps]) body
    (ctxAgree_refl _) _ hb⟩

/-- The parameters of an instance, against those of the generic body. -/
theorem ctxSubst_zip {σ : List (Id × Ty)} : ∀ (ids : List Id) {Ts0 Ts : List Ty},
    erase_all Ts = erase_all (Ts0.map (esubst fun y => σ.lookup y)) →
      CtxSubst σ (ids.zip (erase_all Ts0)) (ids.zip Ts)
  | [], _, _, _ => fun x => by simp [ibVarTy]
  | _ :: _, [], [], _ => fun x => by simp [erase_all, ibVarTy]
  | _ :: _, [], _ :: _, h | _ :: _, _ :: _, [], h => by simp [erase_all] at h
  | y :: ids, T0 :: Ts0, T :: Ts, h => by
    simp only [List.map_cons, erase_all, List.cons.injEq] at h
    simp only [erase_all, List.zip_cons_cons]
    refine (ctxSubst_zip ids h.2).cons ?_
    rw [h.1]
    simp only [esubst, erase_erase]

/-- Evaluating the body of a function at an instance comes to lambdas of `progLams P`, in contexts
whose types are those of the listed ones with the type parameters replaced by the type arguments
of the instance. -/
theorem lamIn_call {P : Program} (hG : GenericBodies P) (hcl : closedTC P = true)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    {q : Callee × List Ty × List Ty × Ty} (hq : q ∈ GT) {g : Id} (hg : q.1 = .DefinedFun g)
    {nm : Id} {tparams ids : List Id} {pts : List Ty} {r : Ty} {body : Expr}
    (hl : lookup_fun (progFuns P) g = .Ok (.FunDef nm tparams ids pts r body))
    (hI : InterpSubst P (tparams.zip q.2.1))
    {Δ : List (Id × Ty)} {ps : List Param} {b : Expr}
    (h : LamIn P GT (tparams.zip q.2.1) (ids.zip q.2.2.1) body Δ ps b) :
    ∃ Δ0, (Δ0, ps, b) ∈ progLams P ∧ CtxSubst (tparams.zip q.2.1) Δ0 Δ := by
  obtain ⟨GT0, h0, hb⟩ := hG.typed
  obtain ⟨T0, hT0⟩ := hb _ _ _ _ _ _ _ hl
  obtain ⟨nm', tparams', ids', pts', r', body', hl', -, ⟨hTs, -⟩, -⟩ := hGT.fn hq hg
  rw [hl] at hl'
  cases hl'
  obtain ⟨Δ0, h0', hr⟩ := lamIn_generic (tysSubst_of h0 hGT hcl hI) h (ctxSubst_zip ids hTs) hT0
  exact ⟨Δ0, progLams_fn h0 hl h0', hr⟩

end Inox.Joined
