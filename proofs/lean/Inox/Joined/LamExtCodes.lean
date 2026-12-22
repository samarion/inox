import Inox.Joined.LamSafe
import Inox.Joined.PropCodes

/-!
# Results of the closures of lambdas of `ibTy`

The closures of a lambda whose body is of `ibTy` give integers or Booleans at integers and Booleans
(`lam_ib_result`), which are of their types for Inox (`have_types_of_ibv`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {O : Oracle} {P : Program}

/-- The values of a closure of a lambda of `ibTy` at integers and Booleans of the types of its
parameters are of the type of its body. -/
theorem lam_ib_result (hO : O.Sound) {Γ : List (Id × Ty)} {Ts : List Ty} {U : Ty}
    {ps : List Param} {b : Expr} {vs : List Binding} {F : List (Id × List Ty × Ty)}
    (hpi : ∀ T ∈ param_types ps, intOrBool T = true)
    (hpe : erase_all (param_types ps) = erase_all Ts)
    (hU : ibTy (ibCtx (param_ids ps) Ts ++ Γ) b F = some (baseTy U))
    (hE : IBEnv Γ vs) (hF : IBFEnv O O.answer P Γ vs) (hTs : ∀ T ∈ Ts, NoFnTy (baseTy T))
    {xs : List Value} (hxs : O.have_types P noEnv xs (erase_all (param_types ps)) = true)
    {n : Int} {r : Value} (hr : apply O P true n (.ClosureV ps b (.Env [] vs)) xs = .Ok r)
    (hFk : ibFunsOk P F = true := by first | exact ibFuns_ok _ | rfl) :
    IBV (baseTy U) r := by
  have hA := ib_erase_all _ hpi
  have hib := ibv_of_have_types hO noEnv hA hxs
  rw [hpe] at hA hib
  rw [apply] at hr
  split at hr
  · cases hr
  split at hr
  · rename_i bs hbs
    exact eval_primTyF (ibCalls_of_ok hFk _ _ le_rfl) hU (ibEnv_bindV hE (ibv_baseTy hA hib) hbs)
      (ibfEnv_bind hF hTs (by rw [(List.Forall₂.length_eq hib).symm, eraseAll_length]) hbs)
      (by rw [eval_with_answer]; exact hr)
  · cases hr
  · cases hr

theorem ib_of_ibv : ∀ {As : List Ty} {xs : List Value},
    List.Forall₂ IBV As xs → ∀ T ∈ As, intOrBool T = true
  | [], [], .nil, _, hT => by cases hT
  | T :: As, x :: xs, .cons h1 h2, U, hU => by
    rcases List.mem_cons.mp hU with rfl | hU
    · cases U <;> cases x <;> simp_all [IBV, intOrBool]
    · exact ib_of_ibv h2 U hU

/-- Integers and Booleans of integer and Boolean types are of these types for Inox. -/
theorem have_types_of_ibv (hO : O.Sound) (env : Env) : ∀ {As : List Ty} {xs : List Value},
    List.Forall₂ IBV As xs → O.have_types P env xs As = true
  | [], [], .nil => by rw [hO.have_types _ _ _ _ (by wf_leaf)]
  | T :: As, x :: xs, .cons h1 h2 => by
    have hA : ∀ U ∈ T :: As, intOrBool U = true := ib_of_ibv (.cons h1 h2)
    rw [hO.have_types _ _ _ _ (have_types_base_wf hO env (intOrBool_base hA))]
    simp only [Bool.and_eq_true]
    refine ⟨?_, have_types_of_ibv hO env h2⟩
    rw [hO.has_type _ _ _ _ (by cases T <;> cases x <;> simp_all [IBV] <;> wf_leaf)]
    cases T <;> cases x <;> simp_all [IBV]

end Inox.Joined
