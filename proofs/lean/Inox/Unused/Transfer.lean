/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Founded
import Inox.Unused.Rhs
import Inox.Unused.Symm

/-!
# Determined answers are the same in both programs

Where the definitions determine the answer to a question that only reaches shared definitions, they
determine the same answer in the other program (`det_transfer`), whichever equivalence of questions
the answers respect: equality (`det_same`) or `QEquiv.SQ` (`detC_same`).
-/

namespace Inox.Unused
open Inox.Semantics Inox.QEquiv Inox.Equivalent

variable {C : Reach} {O : Oracle} {S : Question → Question → Prop} {P Q : Program} {g : Bool}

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

theorem transfers_sq (h : ∀ q q' qa, SQ q q' → Respecting SQ qa → O.rhsWith qa q = O.rhsWith qa q') :
    Transfers C O SQ where
  equiv := sq_equivalence
  rhs := h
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

theorem onProg_iff {R : Question → Bool → Prop} {q : Question} {β : Bool} (h : Reached C P q)
    (h1 : R q β → R (onProg Q q) β) (h2 : R (onProg Q q) β → R (onProg P (onProg Q q)) β) :
    R q β ↔ R (onProg Q q) β :=
  ⟨h1, fun h' => onProg_onProg (Q := Q) h ▸ h2 h'⟩

/-- The definitions determine the same answer in both programs, with answers that respect the
equivalence of questions. -/
theorem detC_same (hO : O.SoundRest) (hA : C.Agree P Q) (hS : Transfers C O S) {q : Question}
    {β : Bool} (h : Reached C P q) : O.DetC S q β ↔ O.DetC S (onProg Q q) β :=
  onProg_iff h (fun hd => det_transfer hO hA hS hd h)
    fun hd => det_transfer hO hA.symm hS hd (reached_onProg h)

theorem detC_eq_iff {q : Question} {β : Bool} : O.DetC Eq q β ↔ O.Det q β := by
  constructor
  · exact Oracle.DetC.induct (S := Eq) O.Det fun q β ⟨E, hE, hf, hs⟩ =>
      .closed ⟨E, hE, fun r γ γ' e e' => hf r r γ γ' rfl e e',
        fun qa he => hs qa (fun _ _ h => h ▸ rfl) he⟩
  · exact Oracle.Det.induct (O.DetC Eq) fun q β ⟨E, hE, hf, hs⟩ =>
      .closed ⟨E, hE, fun r r' γ γ' h e e' => hf r γ γ' e (h ▸ e'), fun qa _ he => hs qa he⟩

/-- **The definitions determine the same answer in both programs.** -/
theorem det_same (hO : O.SoundRest) (hA : C.Agree P Q) {q : Question} {β : Bool}
    (h : Reached C P q) : O.Det q β ↔ O.Det (onProg Q q) β := by
  rw [← detC_eq_iff, ← detC_eq_iff]; exact detC_same hO hA transfers_eq h

/-- A well-founded question has the same answer in both programs. -/
theorem wf_answer_same (hO : O.Sound) (hA : C.Agree P Q) {q : Question} (h : Reached C P q)
    (hw : O.WF q) : O.answer q = O.answer (onProg Q q) := by
  obtain ⟨β, hd⟩ := hw
  rw [hO.det hd, hO.det ((det_same hO.toSoundRest hA h).1 hd)]

/-- Oracles whose true answers are determined (`Oracle.TypingWF`) answer the questions other than
extensional equalities alike in both programs. -/
theorem typingWF_answer_same (hO : O.SoundRest) (hA : C.Agree P Q) {P' : Program}
    (hT : O.TypingWF P') {q : Question} (h : Reached C P q) (hq : ¬q.IsExt) :
    O.answer q = O.answer (onProg Q q) := by
  have key : O.answer q = true ↔ O.answer (onProg Q q) = true := by
    have hs := detC_same (β := true) hO hA (transfers_sq hT.rhs_sq) h
    refine ⟨fun e => hT.detC _ _ (hs.1 (hT.true_detC q hq e)), fun e => ?_⟩
    exact hT.detC _ _ (hs.2 (hT.true_detC _ (by cases q <;> simp_all [Question.IsExt, onProg]) e))
  exact Bool.eq_iff_iff.2 key

/-- The values that such an oracle gives a type of `RD`, or a list of them, only reach shared
definitions. The two programs may be the same one. -/
theorem typingWF_values (hO : O.SoundRest) (hA : C.Agree P Q) {P' : Program}
    (hT : O.TypingWF P') {q : Question} (h : Reached C P q) (ha : O.answer q = true) :
    ValuesR C q := Classical.byContradiction fun hv => by
  rw [hT.detC _ _ (reached_untyped hO hA h hv)] at ha; cases ha

/-- A value of a type of `RD` only reaches shared definitions. -/
theorem has_type_RV (hO : O.SoundRest) (hA : C.Agree P Q) {P' : Program} (hT : O.TypingWF P')
    {env : Env} {v : Value} {t : Ty} (ht : EnvT C t env) (h : O.has_type P env v t = true) :
    RV C v := typingWF_values hO hA hT (q := .has_type P env v t) ⟨rfl, ht⟩ h

/-- The values of the parameters of a quantifier of `RE` only reach shared definitions. -/
theorem params_have_types_RV (hO : O.SoundRest) (hA : C.Agree P Q) {P' : Program}
    (hT : O.TypingWF P') {env : Env} {vs : List Value} {ps : List Param} (ht : EnvTps C ps env)
    (h : O.params_have_types P env vs ps = true) : ∀ v ∈ vs, RV C v :=
  typingWF_values hO hA hT (q := .params_have_types P env vs ps) ⟨rfl, ht⟩ h

/-! ## Guarded evaluation -/

/-- **Evaluation is the same in both programs**, for every expression that only reaches what they
share, where the oracle answers the assumptions of such propositions alike. -/
theorem eval_same (hO : O.SoundRest) (hA : C.Agree P Q)
    (hg : g = true → SameAssumptions C P Q O.answer O.answer) {e : Expr} {env : Env}
    (h : EnvR C e env) (n : Int) : Same (RV C) (eval O P g n env e) (eval O Q g n env e) := by
  simpa using eval_with_same hO hA hg n e env h

/-- The oracles whose true answers are determined answer assumptions alike. -/
theorem typingWF_assumptions (hO : O.SoundRest) (hA : C.Agree P Q) {P' : Program}
    (hT : O.TypingWF P') : SameAssumptions C P Q O.answer O.answer := fun env p h =>
  ⟨typingWF_answer_same hO hA hT (q := .assumption_holds P env p) ⟨rfl, h⟩ id,
    typingWF_answer_same hO hA hT (q := .assumption_fails P env p) ⟨rfl, h⟩ id⟩

/-- **Guarded evaluation is the same in both programs**, for the oracles whose true answers are
determined. -/
theorem eval_guarded_same (hO : O.SoundRest) (hA : C.Agree P Q) {P' : Program}
    (hT : O.TypingWF P') {e : Expr} {env : Env} (h : EnvR C e env) (n : Int) :
    Same (RV C) (eval O P g n env e) (eval O Q g n env e) :=
  eval_same hO hA (fun _ => typingWF_assumptions hO hA hT) h n

end Inox.Unused
