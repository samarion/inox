/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.EquivSymm
import Inox.QEquiv

/-!
# Questions that ask the same of equivalent values, the other way around

`QE.symm` proves that `QEquiv.QE` is symmetric, by the reversal of matches (`Inox.PairTrans`).
-/

namespace Inox.QEquiv
open Inox.Semantics Inox.Equivalent Inox.PairTrans

theorem swapAll_swapAll (rho : List IdPair) : swapAll (swapAll rho) = rho := by
  induction rho with
  | nil => rfl
  | cons p rho ih => cases p; simp only [swapAll, List.map_cons, swapP] at ih ⊢; rw [ih]

theorem G.symm {rho : List IdPair} {v1 v2 : List Binding} {a a' : Option (List IdPair)}
    (h : G rho v1 v2 a) (hs : Sw a a') : G (swapAll rho) v2 v1 a' := by
  obtain ⟨xs, ha, hr⟩ := h
  obtain ⟨ys, ha', hy⟩ := hs xs ha
  refine ⟨ys, ha', fun y x qs hq hm => ?_⟩
  obtain ⟨qs', hq', hm'⟩ := Sw.var (swapAll rho) y x qs hq
  rw [swapAll_swapAll] at hq'
  exact lookup_symm (fun _ _ _ _ h => eqv_symm h)
    (hr x y qs' hq' fun q h => by obtain ⟨a, b⟩ := q; exact hy b a (hm _ (hm' a b h)))

theorem sw_type {A B : List TypeBinding} (rho : List IdPair) (t u : Ty) :
    Sw (pair_type A B rho t u) (pair_type B A (swapAll rho) u t) :=
  (sw_all _ A B (Nat.lt_succ_self _) _).2 t (Nat.lt_succ_self _) rho u

theorem EnvM.symm {m m' : List TypeBinding → List TypeBinding → List IdPair → Option (List IdPair)}
    {e1 e2 : Env} (h : EnvM m e1 e2) (hs : ∀ A B rho, Sw (m A B rho) (m' B A (swapAll rho))) :
    EnvM m' e2 e1 := by
  obtain ⟨ta, tb, v1, v2, rho, rfl, rfl, hG⟩ := h
  exact ⟨tb, ta, v2, v1, _, rfl, rfl, G.symm hG (hs _ _ _)⟩

theorem QE.symm {q q' : Question} (h : QE q q') : QE q' q := by
  have hvs : ∀ {vs ws : List Value}, EVs vs ws → EVs ws vs := fun h =>
    values_symm _ _ (fun _ _ _ => eqv_symm) h
  have ht : ∀ (t u : Ty) A B rho, Sw (pair_type A B rho t u) (pair_type B A (swapAll rho) u t) :=
    fun t u A B rho => sw_type rho t u
  have hts : ∀ (ts us : List Ty) A B rho,
      Sw (pair_types A B rho ts us) (pair_types B A (swapAll rho) us ts) :=
    fun ts us A B rho => sw_types ts us rho fun t _ rho u => sw_type rho t u
  have hps : ∀ (ps qs : List Param) A B rho,
      Sw (pair_params A B rho ps qs) (pair_params B A (swapAll rho) qs ps) :=
    fun ps qs A B rho => sw_params ps qs rho fun _ t _ rho u => sw_type rho t u
  have hes : ∀ (p q : Expr) A B rho, Sw (pair_expr A B rho p q) (pair_expr B A (swapAll rho) q p) :=
    fun p q A B rho => sw_expr rho p q
  cases h with
  | has_type hv he => exact .has_type (eqv_symm hv) (he.symm (ht _ _))
  | holds he => exact .holds (he.symm (hes _ _))
  | fails he => exact .fails (he.symm (hes _ _))
  | invariant_holds hv ha =>
    obtain ⟨ps, h, -⟩ := hts _ _ _ _ [] _ ha
    exact .invariant_holds (eqv_symm hv) h
  | function_has_type hv he => exact .function_has_type (eqv_symm hv) (he.symm (ht _ _))
  | pi_has_type hv he => exact .pi_has_type (eqv_symm hv) (he.symm (ht _ _))
  | function_terminates hv he => exact .function_terminates (eqv_symm hv) (he.symm (hts _ _))
  | pi_terminates hv he => exact .pi_terminates (eqv_symm hv) (he.symm (hps _ _))
  | sigma_has_type hv he => exact .sigma_has_type (hvs hv) (he.symm (ht _ _))
  | have_types hv he => exact .have_types (hvs hv) (he.symm (hts _ _))
  | params_have_types hv he => exact .params_have_types (hvs hv) (he.symm (hps _ _))
  | all_have_type hv he => exact .all_have_type (hvs hv) (he.symm (ht _ _))
  | bag_has_type hv he =>
    exact .bag_has_type (bag_symm _ _ (fun _ _ _ _ => eqv_symm) hv) (he.symm (ht _ _))
  | map_has_type hv he =>
    exact .map_has_type (map_symm _ _ (fun _ _ _ => ⟨fun _ => eqv_symm, fun _ => eqv_symm⟩) hv)
      (he.symm (ht _ _))
  | assumption_holds hv => exact .assumption_holds (eqv_symm hv)
  | assumption_fails hv => exact .assumption_fails (eqv_symm hv)
  | prop_holds hv => exact .prop_holds (eqv_symm hv)
  | prop_fails hv => exact .prop_fails (eqv_symm hv)
  | ext_equal h1 h2 => exact .ext_equal (eqv_symm h1) (eqv_symm h2)

end Inox.QEquiv
