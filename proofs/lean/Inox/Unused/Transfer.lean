/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Unused.Rhs
import Inox.Unused.Symm

/-!
# Determined answers are the same in both programs

Where the definitions determine the answer to a question that only reaches shared definitions, they
determine the same answer in the other program (`det_transfer`), whichever equivalence of questions
the answers respect, such as equality or `QEquiv.SQ` (`detC_eq_transfer`, `wfc_transfer`).
-/

namespace Inox.Unused
open Inox.Semantics Inox.QEquiv Inox.Equivalent

variable {C : Reach} {O : Oracle} {S : Question → Question → Prop} {P Q : Program}

/-! ## Questions about equivalent values -/

/-- The variables of the environments that a match relates. -/
theorem Vars_G {m : Option (List IdPair)} {pe pf : Id → Bool} {rho : List IdPair}
    {v1 v2 : List Binding} (hc : Cv rho m (fun x => pe x = true) (fun x => pf x = true))
    (h : G rho v1 v2 m) (hv : Vars C pe v1) : Vars C pf v2 := by
  obtain ⟨xs, hm, hr⟩ := h
  intro y w hy hw
  obtain ⟨x, qs, hq, hs, hx⟩ := (hc xs hm).2 y hy
  have := hr x y qs hq hs
  rw [lookup_eq, hw] at this
  cases hl : lookup_var v1 x with
  | Ok v => rw [hl] at this; exact RV_equiv this (hv x v hx hl)
  | Stuck => rw [hl] at this; cases this
  | OutOfFuel => rw [hl] at this; cases this

theorem envR_M {e1 e2 : Env} {p q : Expr}
    (h : EnvM (fun ta tb rho => pair_expr ta tb rho p q) e1 e2) (hr : EnvR C p e1) :
    EnvR C q e2 := by
  obtain ⟨ta, tb, v1, v2, rho, rfl, rfl, hG⟩ := h
  obtain ⟨xs, hm⟩ := hG.some
  exact ⟨RE_pair hm hr.1, Vars_G ((cv_all_k _ ta tb (Nat.lt_succ_self _) _).1 p
    (Nat.lt_succ_self _) rho q) hG hr.2⟩

theorem cv_type {tys1 tys2 : List TypeBinding} (t : Ty) (rho : List IdPair) (u : Ty) :
    Cv rho (pair_type tys1 tys2 rho t u) (fun x => occurs_free_type x t = true)
      (fun y => occurs_free_type y u = true) :=
  (cv_all_k _ tys1 tys2 (Nat.lt_succ_self _) _).2 t (Nat.lt_succ_self _) rho u

theorem envT_M {e1 e2 : Env} {t u : Ty}
    (h : EnvM (fun ta tb rho => pair_type ta tb rho t u) e1 e2) (hr : EnvT C t e1) :
    EnvT C u e2 := by
  obtain ⟨ta, tb, v1, v2, rho, rfl, rfl, hG⟩ := h
  obtain ⟨xs, hm⟩ := hG.some
  exact ⟨RD_pair hm hr.1, Vars_G (cv_type t rho u) hG hr.2⟩

theorem envTs_M {e1 e2 : Env} {ts us : List Ty}
    (h : EnvM (fun ta tb rho => pair_types ta tb rho ts us) e1 e2) (hr : EnvTs C ts e1) :
    EnvTs C us e2 := by
  obtain ⟨ta, tb, v1, v2, rho, rfl, rfl, hG⟩ := h
  obtain ⟨xs, hm⟩ := hG.some
  exact ⟨RDs_RDat.2 (RDat_pair' hm (RDs_RDat.1 hr.1)),
    Vars_G (cv_types ts us rho fun t _ => cv_type t) hG hr.2⟩

theorem envTps_M {e1 e2 : Env} {ps qs : List Param}
    (h : EnvM (fun ta tb rho => pair_params ta tb rho ps qs) e1 e2) (hr : EnvTps C ps e1) :
    EnvTps C qs e2 := by
  obtain ⟨ta, tb, v1, v2, rho, rfl, rfl, hG⟩ := h
  obtain ⟨xs, hm⟩ := hG.some
  exact ⟨RDps_pair' hm hr.1, Vars_G (cv_params ps qs rho fun _ t _ => cv_type t) hG hr.2⟩

theorem envT_map {t u : Ty} {env : Env} :
    EnvT C (.MapType t u) env ↔ EnvT C t env ∧ EnvT C u env := by
  simp only [EnvT, RD, Vars, occurs_free_type, Bool.or_eq_true]
  exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1.1, fun x v h => h2 x v (.inl h)⟩, h1.2, fun x v h => h2 x v (.inr h)⟩,
    fun ⟨h1, h2⟩ => ⟨⟨h1.1, h2.1⟩, fun x v h => h.elim (h1.2 x v) (h2.2 x v)⟩⟩

/-- Questions about equivalent values reach the same definitions. -/
theorem reached_qe {q q' : Question} (h : QE q q') (hr : Reached C P q) : Reached C P q' := by
  cases h <;> simp only [Reached] at hr ⊢ <;> refine ⟨hr.1, ?_⟩ <;> replace hr := hr.2
  case has_type _ he => exact envT_M he hr
  case all_have_type _ he => exact envT_M he hr
  case bag_has_type _ he => exact envT_M he hr
  case sigma_has_type _ he => exact envT_M he hr
  case map_has_type _ he => exact envT_map.1 (envT_M he (envT_map.2 hr))
  case have_types _ he => exact envTs_M he hr
  case params_have_types _ he => exact envTps_M he hr
  case holds he => exact envR_M he hr
  case fails he => exact envR_M he hr
  case invariant_holds hv ha => exact ⟨hr.1, RDat_pair' ha hr.2.1, RV_equiv hv hr.2.2⟩
  case ext_equal h1 h2 => exact ⟨RV_equiv h1 hr.1, RV_equiv h2 hr.2.1, hr.2.2⟩
  all_goals
    rename_i h
    exact RV_prop'.1 (RV_equiv h (RV_prop'.2 hr))

theorem qe_onProg {q q' : Question} (h : QE q q') : QE (onProg Q q) (onProg Q q') := by
  cases h <;> simp only [onProg] <;> constructor <;> assumption

/-- What the transfer of answers asks of an equivalence of questions. -/
structure Transfers (C : Reach) (O : Oracle) (S : Question → Question → Prop) : Prop where
  equiv : Equivalence S
  rhs : ∀ q q' qa, S q q' → Respecting S qa → O.rhsWith qa q = O.rhsWith qa q'
  reached : ∀ P q q', S q q' → Reached C P q → Reached C P q'
  onProg : ∀ Q q q', S q q' → S (onProg Q q) (onProg Q q')

theorem transfers_eq : Transfers C O Eq where
  equiv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  rhs _ _ _ h _ := h ▸ rfl
  reached _ _ _ h hr := h ▸ hr
  onProg _ _ _ h := h ▸ rfl

theorem transfers_sq (hO : O.SoundRest) (hR : O.Respects) : Transfers C O SQ where
  equiv := sq_equivalence
  rhs := rhs_sq hO hR
  reached P q q' h hr := by
    rcases h with rfl | h
    · exact hr
    · have : Reached C P q ↔ Reached C P q' := by
        clear hr
        induction h with
        | step h => exact ⟨reached_qe h, reached_qe h.symm⟩
        | symm _ ih => exact ih.symm
        | trans _ _ h1 h2 => exact h1.trans h2
      exact this.1 hr
  onProg Q q q' h := by
    rcases h with rfl | h
    · exact .inl rfl
    · refine .inr ?_
      induction h with
      | step h => exact .step (qe_onProg h)
      | symm _ ih => exact .symm ih
      | trans _ _ h1 h2 => exact .trans h1 h2

/-! ## The transfer -/

open Classical in
/-- **An answer that the definitions determine in one program is determined in the other**, for a
question that only reaches what the programs share. -/
theorem det_transfer (hO : O.SoundRest) (hA : C.Agree P Q) (hS : Transfers C O S) {q : Question}
    {β : Bool} (h : O.DetC S q β) : Reached C P q → O.DetC S (onProg Q q) β := by
  refine (Oracle.DetC.induct (S := S)
    (fun q β => O.DetC S q β ∧ (Reached C P q → O.DetC S (onProg Q q) β)) ?_ h).2
  rintro q β ⟨E, hE, hf, hs⟩
  have hq : O.DetC S q β := .closed ⟨E, fun r γ e => (hE r γ e).1, hf, hs⟩
  refine ⟨hq, fun hr => ?_⟩
  by_cases hv : ValuesR C q
  · refine .closed ⟨O.DetC S, fun _ _ => id,
      fun r r' γ γ' hrr h h' => Oracle.DetC.classFun hS.equiv hS.rhs h hrr h', fun qa' hqa he => ?_⟩
    -- The answers in `P` are those in `Q`, and those of `E` for the other questions.
    let qa : Question → Bool := fun r =>
      if Reached C P r then qa' (onProg Q r) else decide (∃ r0, S r0 r ∧ E r0 true)
    have hsame : SameAnswers C P Q qa qa' := by
      refine ⟨fun r hr => ite_eq_left hr, fun r hr hv => ?_⟩
      rw [show qa r = _ from ite_eq_left hr]
      exact he _ _ (reached_untyped hO hA.symm (reached_onProg hr) fun h => hv (valuesR_onProg.1 h))
    rw [← rhs_same hO hA hsame hr hv]
    refine hs qa (fun r r' hrr => ?_) fun r γ e => ?_
    · by_cases h : Reached C P r
      · rw [show qa r = _ from ite_eq_left h, show qa r' = _ from ite_eq_left (hS.reached _ _ _ hrr h)]
        exact hqa _ _ (hS.onProg _ _ _ hrr)
      · rw [show qa r = _ from ite_eq_right h,
          show qa r' = _ from ite_eq_right fun h' => h (hS.reached _ _ _ (hS.equiv.symm hrr) h')]
        exact decide_eq_decide.2 ⟨fun ⟨r0, h1, h2⟩ => ⟨r0, hS.equiv.trans h1 hrr, h2⟩,
          fun ⟨r0, h1, h2⟩ => ⟨r0, hS.equiv.trans h1 (hS.equiv.symm hrr), h2⟩⟩
    · by_cases h : Reached C P r
      · rw [show qa r = _ from ite_eq_left h]
        exact he _ _ ((hE r γ e).2 h)
      · rw [show qa r = _ from ite_eq_right h]
        cases γ with
        | true => exact decide_eq_true ⟨r, hS.equiv.refl r, e⟩
        | false => exact decide_eq_false fun ⟨r0, h1, h2⟩ => by cases hf _ _ _ _ h1 h2 e
  · have := Oracle.DetC.classFun hS.equiv hS.rhs hq (hS.equiv.refl q) (reached_untyped hO hA hr hv)
    subst this
    exact reached_untyped hO hA.symm (reached_onProg hr) fun h => hv (valuesR_onProg.1 h)

end Inox.Unused
