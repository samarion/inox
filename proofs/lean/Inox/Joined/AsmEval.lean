/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AsmTruth
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Evaluation where no recursion reaches an assumption

`AsmRanks` gives the functions of a program ranks: the parts `Q k` of the expressions of the rank `k` call functions
of ranks up to `k`, and in the bodies of their lambdas and in what they assume only ones of lower ranks. Then what an
expression evaluates to with any consistent answers, it evaluates to, up to `funRel`, where only the
assumptions that are determined to hold do (`eval_ranked`), and what it assumes is determined (`asm_ranked`): by
induction on the rank, and then on the fuel.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.QEquiv Inox.AsmConverse Inox.TypeSubst

/-- The calls of the function `g` keep the typed relation, whatever the answers: they ask for no assumption. -/
def SilentCall (O : Oracle) (P : Program) (GT : List (Callee × List Ty × List Ty × Ty)) (g : Id) : Prop :=
  ∀ {X : List Ty → Ty → Value → Value → Prop} {tps Ts : List Ty} {U : Ty}, findInst GT g tps = some (Ts, U) →
    ∀ (qs qt : Question → Bool) (n : Int) (tps0 : List Ty) (tenv : List TypeBinding) {xs ys : List Value},
      TRLs P X (erase_all Ts) xs ys → (∀ tparams : List Id, TyAgree (tparams.zip tps) (bind_types tparams tps0 tenv)) →
      ER (TRs P X (erase U)) (call (O.withAnswers qs) P true n g tps0 tenv xs)
        (fun m => call (O.withAnswers qt) P true m g tps0 tenv ys)

/-- The calls of the interpretation of the uninterpreted function `f` keep the typed relation, whatever the answers. -/
def SilentInterp (O : Oracle) (P : Program) (GT : List (Callee × List Ty × List Ty × Ty)) (f : Id) : Prop :=
  ∀ {X : List Ty → Ty → Value → Value → Prop} {tps Ts : List Ty} {U : Ty}, findInterp GT f tps = some (Ts, U) →
    ∀ (qs qt : Question → Bool) (n : Int) (tps0 : List Ty) (tenv : List TypeBinding) {xs ys : List Value},
      TRLs P X (erase_all Ts) xs ys → erase_all (O.resolve_all tenv tps0) = tps →
      ER (TRs P X (erase U)) (callInterp (O.withAnswers qs) P true n f tps0 tenv xs)
        (fun m => callInterp (O.withAnswers qt) P true m f tps0 tenv ys)

/-- The context `Γ` without the refinements of its types. -/
abbrev eraseCtx (Γ : List (Id × Ty)) : List (Id × Ty) := Γ.map fun p => (p.1, erase p.2)

theorem ctxBound_eraseCtx {Γ : List (Id × Ty)} {vs : List Binding} {e : Expr} : CtxBound (eraseCtx Γ) vs e ↔ CtxBound Γ vs e := by
  simp only [CtxBound, eraseCtx, ibVarTy_map_erase, Option.isSome_map]

/-- The parts of the expressions of each rank, with the type instances that `Good` takes: they have no
propositions but the assumed ones, whose operands are of a lower rank, as are the bodies of lambdas. The functions that are
called have bodies of no higher rank, unless their evaluation asks for no assumption. -/
structure AsmRanks (O : Oracle) (P : Program) (Good : List (Callee × List Ty × List Ty × Ty) → Prop)
    (Q : Nat → List (Callee × List Ty × List Ty × Ty) → List (Id × Ty) → List TypeBinding → Parts) : Prop where
  gt : ∀ {GT}, Good GT → GTOk P GT
  prop : ∀ k GT σ tys, (Q k GT σ tys).prop = false
  ctor : ∀ {k GT σ tys c g}, (Q k GT σ tys).ctor c = true → ctorInv P c = some g → (Q k GT σ tys).call g = true
  call : ∀ {k GT σ tys g}, Good GT → (Q k GT σ tys).call g = true → SilentCall O P GT g ∨
    ∃ j ≤ k, ∀ q ∈ GT, q.1 = .DefinedFun g → ∀ {nm : Id} {tparams ids : List Id} {pts : List Ty} {r : Ty} {body : Expr},
      lookup_fun (progFuns P) g = .Ok (.FunDef nm tparams ids pts r body) →
      ∀ tys, partsOk (Q j GT (tparams.zip q.2.1) tys) (tcE (pCs P) (pSs P) GT (tparams.zip q.2.1)) (ids.zip q.2.2.1) body = true
  interp : ∀ {k GT σ tys f}, Good GT → (Q k GT σ tys).call f = true → SilentInterp O P GT f ∨
    ∃ j ≤ k, ∀ q ∈ GT, q.1 = .UninterpretedFun f → ∀ {f' : Id} {us : List Ty} {ps : List Id} {pts : List Ty} {r : Ty}
      {body : Expr}, lookup_interpretation (pIs P) f (erase_all q.2.1) = .Ok (.Interpretation f' us ps pts r body) →
      ∀ tys, partsOk (Q j GT [] tys) (tcE (pCs P) (pSs P) GT []) (ps.zip q.2.2.1) body = true
  lam : ∀ {k GT σ tys Γ ps b}, Good GT → (Q k GT σ tys).lam Γ ps b = true →
    ∃ j < k, partsOk (Q j GT σ tys) (tcE (pCs P) (pSs P) GT σ) (paramCtx σ ps ++ Γ) b = true
  /-- what is assumed type checks with some instances, which may be others than those of the code that assumes it, in
  the context without refinements -/
  asm : ∀ {k GT σ tys Γ p}, Good GT → (Q k GT σ tys).asm Γ p = true →
    ∃ GT' j, Good GT' ∧ j < k ∧ PropR O P (Q j GT' σ tys) GT' σ tys (eraseCtx Γ) p

section
variable (O : Oracle) (P : Program) (C : Id → Nat)

/-- Evaluation with the fuel `n` of the expressions of the parts `Q`: what it gives with consistent answers, it
gives where only the determined assumptions hold. -/
def EvalR (Good : List (Callee × List Ty × List Ty × Ty) → Prop)
    (Q : List (Callee × List Ty × List Ty × Ty) → List (Id × Ty) → List TypeBinding → Parts) (n : Int) : Prop :=
  ∀ {GT}, Good GT → ∀ {σ Γ : List (Id × Ty)} {e : Expr} {T : Ty} {tys : List TypeBinding} {vs1 vs2 : List Binding},
    tcE (pCs P) (pSs P) GT σ Γ e = some T → TEnvs P (funRel O P C) Γ vs1 vs2 → TyAgree σ tys →
    CtxBound Γ vs1 e → CtxBound Γ vs2 e → partsOk (Q GT σ tys) (tcE (pCs P) (pSs P) GT σ) Γ e = true →
    ∀ {qa : Question → Bool}, O.ConsistentC qa →
      ER (TRs P (funRel O P C) (erase T)) (eval (O.withAnswers qa) P true n (.Env tys vs1) e)
        (fun m => eval (O.withAnswers (detAns O)) P true m (.Env tys vs2) e)
end

section
variable {O : Oracle} {P : Program} {C : Id → Nat} {Good : List (Callee × List Ty × List Ty × Ty) → Prop}

/-- Closures of a lambda in related environments are related, if the evaluation of its body keeps the relation. -/
theorem closure_rel (hC : FieldLvls C P) {Q : List (Callee × List Ty × List Ty × Ty) → List (Id × Ty) → List TypeBinding → Parts}
    (hB : ∀ n, EvalR O P C Good Q n) {GT} (hGT : Good GT) {σ Γ : List (Id × Ty)} {ps : List Param} {b : Expr} {U : Ty}
    (hU : tcE (pCs P) (pSs P) GT σ (paramCtx σ ps ++ Γ) b = some U)
    {tys : List TypeBinding} (hQ : partsOk (Q GT σ tys) (tcE (pCs P) (pSs P) GT σ) (paramCtx σ ps ++ Γ) b = true)
    (hag : TyAgree σ tys) {vs1 vs2 : List Binding} (hE : TEnvs P (funRel O P C) Γ vs1 vs2)
    (b1 : CtxBound Γ vs1 (.Lambda ps b)) (b2 : CtxBound Γ vs2 (.Lambda ps b)) :
    TRs P (funRel O P C) (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) (erase U))
      (.ClosureV ps b (.Env tys vs1)) (.ClosureV ps b (.Env tys vs2)) := by
  refine .sem (hs := id) ((funRel_iff hC).2 fun qa hqa xs ys hxy n r hr => ?_) ⟨_, _, _, rfl⟩ ⟨_, _, _, rfl⟩
  rw [apply] at hr
  split at hr
  · cases hr
  split at hr
  · rename_i bs hbs
    obtain ⟨bs', hbs', hE'⟩ := tenv_bind (Ts := erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) hE
      (by rw [erase_all_erase_all]; exact hxy) hbs
    have hlen : (param_ids ps).length = (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))).length := by
      simp [erase_all_len, Inox.Typing.param_ids_length', Inox.QEquiv.param_types_length]
    obtain ⟨N, r', hrr, hN⟩ := hB _ hGT hU hE' hag
      (.bind hlen hbs fun x hx hxb => b1 x (by simp [occurs_free, hx, hxb]))
      (.bind hlen hbs' fun x hx hxb => b2 x (by simp [occurs_free, hx, hxb])) hQ hqa r hr
    refine ⟨max (N + 1) 1, r', hrr, fun m hm => ?_⟩
    dsimp only
    rw [apply, dite_eq_right (by omega), hbs']
    exact hN _ (by omega)
  · cases hr
  · cases hr

/-! ## What is assumed is determined -/

/-- A question whose definition holds with all consistent answers is determined to hold. -/
theorem det_of_rhs (hT : O.Answered) {r : Question} {β : Bool} (h : ∀ qa, O.ConsistentC qa → O.rhsWith qa r = β) :
    O.DetC SQ r β :=
  Oracle.DetC.closed ⟨O.DetC SQ, fun _ _ h => h, fun _ _ _ _ hr e e' => Oracle.DetC.classFun sq_equivalence hT.rhs_sq e hr e',
    fun qa hqa he => h qa ⟨hqa, he⟩⟩

/-- The definition of a question that holds with some consistent answers holds with some. -/
theorem rhs_of_ans (hT : O.Answered) {r : Question} {qa : Question → Bool} (hqa : O.ConsistentC qa) (h : qa r = true) :
    ∃ qa', O.ConsistentC qa' ∧ O.rhsWith qa' r = true := by
  by_cases hn : ∃ qa', O.ConsistentC qa' ∧ O.rhsWith qa' r = true
  · exact hn
  · have := hqa.2 _ _ (det_of_rhs hT (r := r) (β := false) fun qa' h' => by
      simpa using fun h => hn ⟨qa', h', h⟩)
    rw [this] at h; cases h

/-- What is determined has the definition that says so. -/
theorem rhs_of_detC {r : Question} {β : Bool} (h : O.DetC SQ r β) {qa : Question → Bool} (hqa : O.ConsistentC qa) :
    O.rhsWith qa r = β :=
  let ⟨_, hE, _, hs⟩ := h.unfold
  hs qa hqa.1 fun _ _ e => hqa.2 _ _ (hE _ _ e)

theorem tenv_capture {X : List Ty → Ty → Value → Value → Prop} {Γ : List (Id × Ty)} {vs1 vs2 : List Binding}
    (h : TEnvs P X Γ vs1 vs2) (tys : List TypeBinding) (e : Expr) : TEnvs P X Γ (cvars tys vs1 e) (cvars tys vs2 e) := by
  simp only [cvars_eq]; exact tenv_trim h e

theorem ctxBound_capture {Γ : List (Id × Ty)} {vs : List Binding} {a e : Expr} (h : CtxBound Γ vs e) (hs : SubFree a e)
    (tys : List TypeBinding) : CtxBound Γ (cvars tys vs e) a := fun x hx => by
  rw [cvars_eq, Inox.Canon.lookup_sort_trim (hs x hx)]; exact h x (hs x hx)

/-- The body of a quantifier in what the quantifier captures. -/
theorem ctxBound_body {σ Γ : List (Id × Ty)} {vs : List Binding} {ps : List Param} {b : Expr} {xs : List Value}
    {bs : List Binding} (h : CtxBound Γ vs (.Forall ps b)) (hbs : bind_all (param_ids ps) xs = .Ok bs)
    (tys : List TypeBinding) : CtxBound (paramCtx σ ps ++ Γ) (append_env bs (cvars tys vs (.Forall ps b))) b := by
  refine .bind (by simp [erase_all_len, Inox.Typing.param_ids_length', Inox.QEquiv.param_types_length]) hbs
    fun x hx hxb => ?_
  have hf : occurs_free x (.Forall ps b) = true := by simp [occurs_free, hx, hxb]
  rw [cvars_eq, Inox.Canon.lookup_sort_trim hf]; exact h x hf

section
variable (hO : O.Sound) (hR : O.Respects) (hT : O.Answered) (hpp : progPartial P = false) (hC : FieldLvls C P)
  {Q : List (Callee × List Ty × List Ty × Ty) → List (Id × Ty) → List TypeBinding → Parts} (hB : ∀ n, EvalR O P C Good Q n)
include hO hR hT hpp hB

omit hR in
/-- **An operand of an assumption whose definition holds with some consistent answers is determined to hold**, in
related environments. -/
theorem oper_ranked {GT} (hGT : Good GT) {σ : List (Id × Ty)} {tys : List TypeBinding} (hag : TyAgree σ tys) :
    ∀ (s : Nat) (e : Expr), sizeOf e < s → ∀ (Γ : List (Id × Ty)) (vs1 vs2 : List Binding),
      OperR O P (Q GT σ tys) GT σ tys Γ e → TEnvs P (funRel O P C) Γ vs1 vs2 → CtxBound Γ vs1 e → CtxBound Γ vs2 e → ∀ pos : Bool,
      (∀ {qa : Question → Bool}, O.ConsistentC qa → O.rhsWith qa (asksHolds P pos (.Env tys vs1) e) = true →
        O.DetC SQ (asksHolds P pos (.Env tys vs2) e) true) ∧
      (PropR O P (Q GT σ tys) GT σ tys Γ e → ∀ {qa : Question → Bool}, O.ConsistentC qa → qa (propQ P pos (.Env tys vs1) e) = true →
        O.DetC SQ (propQ P pos (.Env tys vs2) e) true)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | s + 1, e, hs => by
    intro Γ vs1 vs2 he hE hb1 hb2 pos
    have ih := fun (a : Expr) (ha : sizeOf a < sizeOf e) => oper_ranked hGT hag s a (by omega)
    -- propositions
    have hprop : PropR O P (Q GT σ tys) GT σ tys Γ e → ∀ {ws1 ws2 : List Binding}, TEnvs P (funRel O P C) Γ ws1 ws2 → CtxBound Γ ws1 e →
        CtxBound Γ ws2 e → ∀ pos, ∀ {qa : Question → Bool}, O.ConsistentC qa → qa (propQ P pos (.Env tys ws1) e) = true →
          O.DetC SQ (propQ P pos (.Env tys ws2) e) true := by
      intro hp ws1 ws2 hE hb1 hb2 pos qa hqa hh
      obtain ⟨qa1, hqa1, hr⟩ := rhs_of_ans hT hqa hh
      refine det_of_rhs hT fun qa2 hqa2 => prop_rhs hO hpp hp ?_ ?_ pos hr
      · intro a ha ho hsub pos h
        obtain ⟨qa3, hqa3, h⟩ := rhs_of_ans hT hqa1 h
        exact hqa2.2 _ _ ((ih a ha _ _ _ ho (tenv_capture hE tys e) (ctxBound_capture hb1 hsub tys) (ctxBound_capture hb2 hsub tys)
          pos).1 hqa3 h)
      · rintro ps b rfl hq hb xs
        obtain ⟨⟨β, hd⟩, hv⟩ := params_det hO hT hq (cvars tys ws2 (.Forall ps (.BooleanLiteral true))) xs
        refine ⟨(hqa1.2 _ _ (params_same hT hq hd)).trans (hqa2.2 _ _ hd).symm, fun h bs hbs pos hh => ?_⟩
        rw [hqa2.2 _ _ hd] at h
        subst h
        have hx := hv hd
        have hrel : TRLs P (funRel O P C) (erase_all (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))) xs xs := by
          rw [erase_all_erase_all, quant_closed hag hq]; exact quant_sole (quant_types hq) hx
        obtain ⟨bs', hbs', hE'⟩ := tenv_bind (tenv_capture hE tys (.Forall ps b)) hrel hbs
        cases hbs.symm.trans hbs'
        obtain ⟨qa3, hqa3, hh⟩ := rhs_of_ans hT hqa1 hh
        have := ((ih b (by simp) _ _ _ hb hE' (ctxBound_body hb1 hbs tys) (ctxBound_body hb2 hbs tys) pos).1 hqa3 hh)
        exact ⟨hqa2.2 _ _ this, rhs_of_detC this hqa2⟩
    refine ⟨fun {qa1} hqa1 hr => ?_, fun hp {qa} hqa hh => hprop hp hE hb1 hb2 pos hqa hh⟩
    refine det_of_rhs hT fun qa2 hqa2 => ?_
    obtain ⟨n, v, hv, hh⟩ := (rhs_holds_iff pos).1 hr
    cases he with
    | bool ht hU hq hl =>
      rw [eval_with_eq] at hv
      obtain ⟨N, w, hw, hN⟩ := hB n hGT ht hE hag hb1 hb2 hq hqa1 v hv
      obtain ⟨rfl, c, rfl⟩ := trq_bool hw hU
      exact (rhs_holds_iff pos).2 ⟨N, _, by rw [eval_with_eq]; exact detAns_eval hqa2 (hN N (Int.le_refl _)),
        by rw [valT_bool]; exact hh⟩
    | prop hp =>
      rw [Inox.Truth.eval_with_propForm hp.form] at hv
      cases hv
      rw [valT_prop] at hh
      refine (rhs_holds_iff pos).2 ⟨0, _, Inox.Truth.eval_with_propForm hp.form, ?_⟩
      rw [valT_prop]
      simp only [Inox.AsmConverse.capture_env] at hh ⊢
      exact hqa2.2 _ _ (hprop hp (tenv_capture hE tys e) (ctxBound_capture hb1 (fun _ h => h) tys)
        (ctxBound_capture hb2 (fun _ h => h) tys) pos hqa1 hh)

/-- **What is assumed is determined.** -/
theorem asm_ranked {GT} (hGT : Good GT) {σ Γ : List (Id × Ty)} {tys : List TypeBinding} (hag : TyAgree σ tys) {p : Expr}
    {vs1 vs2 : List Binding} (hp : PropR O P (Q GT σ tys) GT σ tys Γ p) (hE : TEnvs P (funRel O P C) Γ vs1 vs2)
    (hb1 : CtxBound Γ vs1 p) (hb2 : CtxBound Γ vs2 p) {qa : Question → Bool} (hqa : O.ConsistentC qa)
    (h : qa (.assumption_holds P (capture (.Env tys vs1) p) p) = true) :
    O.DetC SQ (.assumption_holds P (capture (.Env tys vs2) p) p) true := by
  have key : ∀ {qa : Question → Bool}, O.ConsistentC qa → ∀ vs, O.rhsWith qa (.assumption_holds P (capture (.Env tys vs) p) p) =
      O.rhsWith qa (.holds P (.Env tys (cvars tys vs p)) p) := fun {qa} hqa vs => by
    have := rhs_asm (Q := P) hR hqa.1 true (capture (.Env tys vs) p) p
    simp only [ite_true] at this
    rw [this, Inox.FMono.capture_idem, Inox.AsmConverse.capture_env]
  obtain ⟨qa1, hqa1, hr⟩ := rhs_of_ans hT hqa h
  rw [key hqa1] at hr
  have hsf : SubFree p p := fun _ h => h
  refine det_of_rhs hT fun qa2 hqa2 => ?_
  rw [key hqa2]
  obtain ⟨n, v, hv, hh⟩ := (rhs_holds_iff true).1 hr
  rw [Inox.Truth.eval_with_propForm hp.form] at hv
  cases hv
  rw [valT_prop] at hh
  refine (rhs_holds_iff true).2 ⟨0, _, Inox.Truth.eval_with_propForm hp.form, ?_⟩
  rw [valT_prop]
  simp only [Inox.AsmConverse.capture_env] at hh ⊢
  exact hqa2.2 _ _ ((oper_ranked hO hT hpp hB hGT hag _ p (Nat.lt_succ_self _) _ _ _ (.prop hp)
    (tenv_capture (tenv_capture hE tys p) tys p) (ctxBound_capture (ctxBound_capture hb1 hsf tys) hsf tys)
    (ctxBound_capture (ctxBound_capture hb2 hsf tys) hsf tys) true).2 hp hqa1 hh)
end

/-! ## The induction -/

variable (hO : O.Sound) (hR : O.Respects) (hT : O.Answered) (hpp : progPartial P = false) (hC : FieldLvls C P)
  {Q : Nat → List (Callee × List Ty × List Ty × Ty) → List (Id × Ty) → List TypeBinding → Parts} (hQ : AsmRanks O P Good Q)
include hO hR hT hpp hC hQ

/-- The step: evaluation with the fuel `n` at the rank `k`, given evaluation at the lower ranks, and with less fuel
at this one. -/
theorem eval_ranked_step {k : Nat} {n : Int} (hlow : ∀ j < k, ∀ n, EvalR O P C Good (Q j) n)
    (hpred : 0 < n → ∀ j ≤ k, EvalR O P C Good (Q j) (n - 1)) : EvalR O P C Good (Q k) n := by
  intro GT hGT σ Γ e T tys vs1 vs2 hok hE hag hb1 hb2 hq qa hqa
  have hG := hQ.gt hGT
  have hM := callMono_of_sound (P := P) hO
  refine tr_step_s (Ws := fun _ => False) (Os := O.withAnswers qa) (O := O) (Ot := O.withAnswers (detAns O)) (P := P)
    (l := some (soleLeaf (funRel O P C))) (n := n) (GT := GT) (σ := σ) (Q := Q k GT σ tys) (I := fun tys' _ _ _ => tys' = tys)
    hO.toSoundRest hM ?_ (eqResp_all hO.toSoundRest hM n) ⟨GT, hG, instAgree_refl GT⟩ _ e (Nat.lt_succ_self _) Γ T tys vs1 vs2 hok hE
    soleLeaf_env soleLeaf_env hag soleLeaf_tys ⟨fun _ _ => ⟨hb1, hb2⟩⟩ hq rfl
  exact {
    app := fun hfg hxy _ _ => funRel_app hC hfg hqa hxy n
    call := fun {g _ _ _} hg hf tps0 tenv _ _ hxy hx hy hag' _ => by
      rcases hQ.call hGT hg with h | ⟨j, hj, h⟩
      · exact h hf _ _ n tps0 tenv hxy hag'
      · exact tr_call_body hG.fns tps0 tenv (fun hn q hq hqg _ _ _ _ _ _ _ hl _ _ hok hE hag hB _ =>
          hpred hn j hj hGT hok hE hag (hB.out _ rfl).1 (hB.out _ rfl).2 (h q hq hqg hl _) hqa) hf hxy hx hy hag'
    interp := fun {f _ _ _} hg hf tps0 tenv _ _ hxy hx hy htps => by
      rcases hQ.interp hGT hg with h | ⟨j, hj, h⟩
      · exact h hf _ _ n tps0 tenv hxy htps
      · exact tr_interp_body hG (fun hn q hq hqf _ _ _ _ _ _ hl _ _ hok hE hB _ =>
          hpred hn j hj hGT hok hE tyAgree_nil (hB.out _ rfl).1 (hB.out _ rfl).2 (h q hq hqf hl _) hqa) hf tps0 tenv hxy hx hy
          htps rfl
    ctor := hQ.ctor
    lam := fun hl hw hU hE _ _ hag _ hB => by
      obtain ⟨_, _, rfl, -⟩ := hw
      obtain ⟨j, hj, h⟩ := hQ.lam hGT hl
      exact closure_rel hC (hlow j hj) hGT hU h hag hE (hB.out _ rfl).1 (hB.out _ rfl).2
    prop := fun h => by rw [hQ.prop] at h; cases h
    keeps := fun _ h => by cases h; exact soleLeaf_keeps
    asks := fun _ _ _ _ _ _ _ _ _ => soleLeaf_asks
    near := ⟨⟨qa, rfl⟩, ⟨detAns O, rfl⟩⟩
    asm := fun hp _ hE _ _ hag _ hB hI h => by
      subst hI
      obtain ⟨GT', j, hg, hj, hp⟩ := hQ.asm hGT hp
      exact lowOf_holds.2 (asm_ranked hO hR hT hpp (hlow j hj) hg hag hp hE.erased
        (ctxBound_eraseCtx.2 (hB.out _ rfl).1) (ctxBound_eraseCtx.2 (hB.out _ rfl).2) hqa h)
    icons := fun _ _ _ _ h => h }

/-- **Evaluation where no recursion reaches an assumption**: what an expression of the parts of some rank evaluates
to with consistent answers, it evaluates to in related environments, up to `funRel`, where only the
assumptions that are determined to hold do. -/
theorem eval_ranked (k : Nat) : ∀ n, EvalR O P C Good (Q k) n := by
  induction k using Nat.strongRecOn with
  | ind k ihk =>
    have : ∀ (m : Nat) (n : Int), n.toNat ≤ m → EvalR O P C Good (Q k) n := by
      intro m
      induction m with
      | zero => exact fun n hn => eval_ranked_step hO hR hT hpp hC hQ ihk fun h => absurd hn (by omega)
      | succ m ihm =>
        exact fun n hn => eval_ranked_step hO hR hT hpp hC hQ ihk fun h j hj =>
          (Nat.lt_or_eq_of_le hj).elim (fun h => ihk j h _) (fun h => h ▸ ihm (n - 1) (by omega))
    exact fun n => this _ n (Nat.le_refl _)
end

end Inox.Joined
