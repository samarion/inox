/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AsmEval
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
# Assumptions hold alike where no recursion reaches one

The values that the semantics admits are related to themselves by `funRel` (`self_rel`), where the parts of the bodies
of admitted closures have ranks (`AsmPlan`). So what they evaluate to with some consistent answers is what they
evaluate to with all others, and an operand of an assumption that holds with some of them is determined to
hold (`oper_self`). From this, what is assumed holds alike of function values that any leaf relation relates:
`asmsAlike_of_plan`, by induction on determination.
-/

set_option linter.unusedSectionVars false

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.QEquiv Inox.AsmConverse Inox.TypeSubst Inox.Classes

/-- `AsmRanks` for the parts of what a program assumes, and of the closures that the semantics admits: their free variables
are of the types of `G`, whose values hold no propositions but in function values. -/
structure AsmPlan (O : Oracle) (P : Program) (Good : List (Callee × List Ty × List Ty × Ty) → Prop)
    (Q : Nat → List (Callee × List Ty × List Ty × Ty) → List (Id × Ty) → Parts) (G : Ty → Prop) : Prop
    extends AsmRanks O P Good Q where
  self : SelfTys P G
  fo : ∀ {T}, FcB P (fun _ => false) T → G T
  clo : ∀ {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {ps : List Param} {b : Expr} {U : Ty}
    {tys : List TypeBinding} {vs : List Binding}, GTOk P GT → tcE (pCs P) (pSs P) GT σ (paramCtx σ ps ++ Γ) b = some U →
    CtxBound Γ vs (.Lambda ps b) → CtxVA (.admitted O P) P Γ vs → TyAgree σ tys →
    CloAsk (.admitted O P) (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) (erase U)
      (.ClosureV ps b (.Env tys vs)) →
    ∃ GT' k, Good GT' ∧ tcE (pCs P) (pSs P) GT' σ (paramCtx σ ps ++ Γ) b = some U ∧
      partsOk (Q k GT' σ) (tcE (pCs P) (pSs P) GT' σ) (paramCtx σ ps ++ Γ) b = true ∧
      ∀ x T, ibVarTy Γ x = some T → occurs_free x (.Lambda ps b) = true → G (erase T)
  asms : ∀ {GT : List (Callee × List Ty × List Ty × Ty)} {σ Γ : List (Id × Ty)} {p : Expr}, GTOk P GT →
    assumedAt GT σ Γ p = true → ∃ GT' k, Good GT' ∧ PropR O P (Q k GT' σ) GT' σ Γ p ∧
      ∀ x T, ibVarTy Γ x = some T → occurs_free x p = true → G (erase T)

section
variable {O : Oracle} {P : Program} {C : Id → Nat} {Good : List (Callee × List Ty × List Ty × Ty) → Prop}
  {Q : Nat → List (Callee × List Ty × List Ty × Ty) → List (Id × Ty) → Parts} {G : Ty → Prop}

/-- A closure applies as with the variables that it captures alone. -/
theorem apply_cvars (W : Oracle) (n : Int) (ps : List Param) (b : Expr) (tys : List TypeBinding) (vs : List Binding)
    (xs : List Value) : apply W P true n (.ClosureV ps b (.Env tys (cvars tys vs (.Lambda ps b)))) xs =
      apply W P true n (.ClosureV ps b (.Env tys vs)) xs := by
  rw [apply, apply]
  split
  · rfl
  · cases hb : bind_all (param_ids ps) xs with
    | Ok bs =>
      exact Inox.Local.eval_local (Inox.FLocal.agree_binder (e := .Lambda ps b)
        (fun z hz hm => by simp [occurs_free, hz, hm]) hb vs tys) _
    | _ => rfl

/-- What a term captures is related to itself, if the values of its free variables are. -/
theorem tenv_self {X : List Ty → Ty → Value → Value → Prop} {Γ : List (Id × Ty)} {vs : List Binding} {e : Expr}
    (h : ∀ x T a, ibVarTy Γ x = some T → occurs_free x e = true → lookup_var vs x = .Ok a → TRs P X (erase T) a a)
    (tys : List TypeBinding) : TEnvs P X Γ (cvars tys vs e) (cvars tys vs e) := by
  refine ⟨fun x T a _ ha => by simp [ha], fun x T a a' hx ha ha' => ?_, fun _ _ _ h => h⟩
  rw [ha] at ha'; cases ha'
  rw [cvars_eq] at ha
  obtain ⟨hf, ha⟩ := lookup_trim_ok ha
  exact h x T a hx hf ha

section
variable (hO : O.Sound) (hR : O.Respects) (hT : O.Answered) (hpp : progPartial P = false) (hC : FieldLvls C P)
  (hQ : AsmPlan O P Good Q G)
include hO hR hT hpp hC hQ

/-- **The values that the semantics admits are related to themselves.** -/
theorem self_rel {T : Ty} {v : Value} (h : TCV O P T v) (hG : G T) : TRs P (funRel O P C) T v v := by
  refine tcv_sole hQ.self ?_ h hG
  intro GT σ Γ ps b U tys vs hGT hU hbd hval ih hag hA _
  obtain ⟨GT', k, hg, hU', hq, hfv⟩ := hQ.clo hGT hU hbd hval hag hA
  have hc := closure_rel hC (eval_ranked hO hR hT hpp hC hQ.toAsmRanks k) hg hU' hq hag
    (tenv_self (fun x T a hx hf ha => ih x T a hx ha (hfv x T hx hf)) tys)
    (ctxBound_capture hbd (fun _ h => h) tys) (ctxBound_capture hbd (fun _ h => h) tys)
  refine .sem (hs := id) ((funRel_iff hC).2 fun qa hqa xs ys hxy n r hr => ?_) ⟨_, _, _, rfl⟩ ⟨_, _, _, rfl⟩
  rw [← apply_cvars] at hr
  obtain ⟨N, r', hrr, hN⟩ := funRel_app hC hc hqa hxy n r hr
  exact ⟨N, r', hrr, fun m hm => by dsimp only; rw [← apply_cvars]; exact hN m hm⟩

/-- **An operand of an assumption whose definition holds with some consistent answers is determined to hold.** -/
theorem oper_self {GT} (hGT : Good GT) {k : Nat} {σ Γ : List (Id × Ty)} {tys : List TypeBinding} (hag : TyAgree σ tys)
    {e : Expr} {vs : List Binding} (he : OperR O P (Q k GT σ) GT σ Γ e) (hb : CtxBound Γ vs e)
    (hv : CtxVA (.admitted O P) P Γ vs) (hG : ∀ x T, ibVarTy Γ x = some T → occurs_free x e = true → G (erase T))
    {pos : Bool} {qa : Question → Bool} (hqa : O.ConsistentC qa)
    (h : O.rhsWith qa (asksHolds P pos (.Env tys vs) e) = true) : O.DetC SQ (asksHolds P pos (.Env tys vs) e) true := by
  have key : ∀ qa, O.rhsWith qa (asksHolds P pos (.Env tys vs) e) =
      O.rhsWith qa (asksHolds P pos (.Env tys (cvars tys vs e)) e) := fun qa => by
    refine Bool.eq_iff_iff.2 ((rhs_holds_iff pos).trans (Iff.trans ?_ (rhs_holds_iff pos).symm))
    have : ∀ n, eval_with O qa P true n (.Env tys vs) e = eval_with O qa P true n (.Env tys (cvars tys vs e)) e := fun n =>
      Inox.Local.eval_with_local (fun z hz => by rw [cvars_eq, Inox.Canon.lookup_sort_trim hz]) n
    simp only [this]
  refine Oracle.DetC.of_rhs ?_ key
  rw [key] at h
  have hE := tenv_self (P := P) (X := funRel O P C) (fun x T a hx hf ha => self_rel hO hR hT hpp hC hQ (hv x T a hx ha) (hG x T hx hf)) tys
  have hb' := ctxBound_capture hb (fun _ h => h) tys
  exact (oper_ranked hO hT hpp (eval_ranked hO hR hT hpp hC hQ.toAsmRanks k) hGT hag _ e (Nat.lt_succ_self _) _ _ _ he
    hE hb' hb' pos).1 hqa h
end
end

/-! ## Assumptions of related environments -/

/-- The question asks whether values are of the types of parameters. -/
def isPht : Question → Bool
  | .params_have_types .. => true
  | _ => false

theorem sq_isPht {q q' : Question} (h : SQ q q') : isPht q = isPht q' := by
  rcases h with rfl | h
  · rfl
  · induction h with
    | step h => cases h <;> rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- What `classAnswers` answers `true` is `true` for a question of the class. -/
theorem classAnswers_true {S : Question → Question → Prop} {E E' : Question → Bool → Prop} {r : Question}
    (h : classAnswers S E E' r = true) : (∃ r0, S r0 r ∧ E r0 true) ∨ ∃ r0, S r0 r ∧ E' r0 true := by
  unfold classAnswers at h
  split at h
  · next hx =>
    have := Classical.choose_spec (Classical.choose_spec hx)
    rw [h] at this; exact .inl ⟨_, this⟩
  · split at h
    · next hx =>
      have := Classical.choose_spec (Classical.choose_spec hx)
      rw [h] at this; exact .inr ⟨_, this⟩
    · cases h

section
variable (Ws : Oracle → Prop) (O : Oracle) (P : Program) (Good : List (Callee × List Ty × List Ty × Ty) → Prop)
  (Q : Nat → List (Callee × List Ty × List Ty × Ty) → List (Id × Ty) → Parts) (G : Ty → Prop) (L : LeafRel)

/-- Environments that the leaf relation `L` relates, for the term `e`. -/
structure EnvL (Γ : List (Id × Ty)) (vs1 vs2 : List Binding) (e : Expr) : Prop where
  rel : TEnvq Ws P (some L) Γ vs1 vs2
  asks1 : leafEnv (some L) Γ vs1
  asks2 : leafEnv (some L) Γ vs2
  b1 : CtxBound Γ vs1 e
  b2 : CtxBound Γ vs2 e
  tys : ∀ x T, ibVarTy Γ x = some T → occurs_free x e = true → G (erase T)

/-- The truths of operands and propositions, and assumptions, in environments of `EnvL`. -/
inductive LikeQ : Question → Question → Prop
  | oper {GT : List (Callee × List Ty × List Ty × Ty)} {k : Nat} {σ Γ : List (Id × Ty)} {tys : List TypeBinding}
      {vs1 vs2 : List Binding} {e : Expr} (hg : Good GT) (hag : TyAgree σ tys) (htys : leafTys (some L) σ tys)
      (he : OperR O P (Q k GT σ) GT σ Γ e) (hE : EnvL Ws P G L Γ vs1 vs2 e) (pos : Bool) :
      LikeQ (asksHolds P pos (.Env tys vs1) e) (asksHolds P pos (.Env tys vs2) e)
  | prop {GT : List (Callee × List Ty × List Ty × Ty)} {k : Nat} {σ Γ : List (Id × Ty)} {tys : List TypeBinding}
      {vs1 vs2 : List Binding} {e : Expr} (hg : Good GT) (hag : TyAgree σ tys) (htys : leafTys (some L) σ tys)
      (he : PropR O P (Q k GT σ) GT σ Γ e) (hE : EnvL Ws P G L Γ vs1 vs2 e) (pos : Bool) :
      LikeQ (propQ P pos (.Env tys vs1) e) (propQ P pos (.Env tys vs2) e)
  | asm {GT : List (Callee × List Ty × List Ty × Ty)} {k : Nat} {σ Γ : List (Id × Ty)} {tys : List TypeBinding}
      {vs1 vs2 : List Binding} {e : Expr} (hg : Good GT) (hag : TyAgree σ tys) (htys : leafTys (some L) σ tys)
      (he : PropR O P (Q k GT σ) GT σ Γ e) (hE : EnvL Ws P G L Γ vs1 vs2 e) :
      LikeQ (.assumption_holds P (capture (.Env tys vs1) e) e) (.assumption_holds P (capture (.Env tys vs2) e) e)
end

theorem ibVarTy_zip {Γ : List (Id × Ty)} {x : Id} {T : Ty} : ∀ {ids : List Id} {Ts : List Ty}, ids.length = Ts.length →
    ibVarTy (ids.zip Ts ++ Γ) x = some T → T ∈ Ts ∨ (mem_id x ids = false ∧ ibVarTy Γ x = some T)
  | [], _, _, h => .inr ⟨rfl, by simpa using h⟩
  | y :: ids, [], hl, _ => by simp at hl
  | y :: ids, U :: Ts, hl, h => by
    simp only [List.zip_cons_cons, List.cons_append, ibVarTy] at h
    split at h
    · cases h; exact .inl (.head _)
    · next hxy =>
      rcases ibVarTy_zip (by simpa using hl) h with h | ⟨h1, h2⟩
      · exact .inl (.tail _ h)
      · exact .inr ⟨by simp [mem_id, hxy, h1], h2⟩

section
variable {Ws : Oracle → Prop} {O : Oracle} {P : Program} {C : Id → Nat}
  {Good : List (Callee × List Ty × List Ty × Ty) → Prop}
  {Q : Nat → List (Callee × List Ty × List Ty × Ty) → List (Id × Ty) → Parts} {G : Ty → Prop} {L : LeafRel}

theorem EnvL.capture {Γ : List (Id × Ty)} {vs1 vs2 : List Binding} {e a : Expr} (h : EnvL Ws P G L Γ vs1 vs2 e)
    (hs : SubFree a e) (tys : List TypeBinding) : EnvL Ws P G L Γ (cvars tys vs1 e) (cvars tys vs2 e) a where
  rel := by simp only [cvars_eq]; exact tenv_trim h.rel e
  asks1 := by simp only [cvars_eq]; exact leafEnv_trim h.asks1 e
  asks2 := by simp only [cvars_eq]; exact leafEnv_trim h.asks2 e
  b1 := ctxBound_capture h.b1 hs tys
  b2 := ctxBound_capture h.b2 hs tys
  tys x T hx hf := h.tys x T hx (hs x hf)

theorem asks_tcvl {A : Ask} [ht : Takes A P (some L)] : ∀ {Ts : List Ty} {xs : List Value}, TCVLA A P Ts xs →
    List.Forall₂ (leafAsks (some L)) Ts xs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (ht.asks h) (asks_tcvl t)

theorem EnvL.body [ht : Takes (.admitted O P) P (some L)] {σ Γ : List (Id × Ty)} {vs1 vs2 : List Binding} {ps : List Param} {b : Expr}
    (hf : ∀ {T}, FcB P (fun _ => false) T → G T) (h : EnvL Ws P G L Γ vs1 vs2 (.Forall ps b))
    (hq : ∀ T ∈ param_types ps, QuantOk P T) {xs : List Value} (hx : TCVL O P (param_types ps) xs) {bs : List Binding}
    (hbs : bind_all (param_ids ps) xs = .Ok bs) (tys : List TypeBinding) :
    EnvL Ws P G L (paramCtx σ ps ++ Γ) (append_env bs (cvars tys vs1 (.Forall ps b)))
      (append_env bs (cvars tys vs2 (.Forall ps b))) b := by
  have hc := h.capture (a := .Forall ps b) (fun _ h => h) tys
  have hx' : TCVL O P (erase_all (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))) xs := by
    rw [erase_all_erase_all, quant_closed _ hq]; exact hx
  obtain ⟨bs', hbs', hE⟩ := tenv_bind hc.rel (tcvl_tr hx') hbs
  cases hbs.symm.trans hbs'
  refine ⟨hE, leafEnv_bind hc.asks1 (asks_tcvl hx') hbs, leafEnv_bind hc.asks2 (asks_tcvl hx') hbs,
    ctxBound_body h.b1 hbs tys, ctxBound_body h.b2 hbs tys, fun x T hxT hxb => ?_⟩
  rcases ibVarTy_zip (by simp [erase_all_len, Inox.Typing.param_ids_length', Inox.QEquiv.param_types_length]) hxT with hm | ⟨hm, hxT⟩
  · rw [quant_closed _ hq] at hm
    have h1 := (hq T hm).closed fun _ => none
    rw [← h1, erase_erase, h1]; exact hf (hq T hm).fo
  · exact h.tys x T hxT (by simp [occurs_free, hm, hxb])

section
variable (hO : O.Sound) (hR : O.Respects) (hT : O.Answered) (hpp : progPartial P = false) (hC : FieldLvls C P)
  (hQ : AsmPlan O P Good Q G) [ht : Takes (.admitted O P) P (some L)] (hl : LeafOk Ws P (some L)) {q : Question → Bool}
  (hq : O.ConsistentC q) (hW : Ws (O.withAnswers q))
include hO hR hT hpp hC hQ ht hl hq hW

/-- A question that is determined to be true is true of environments that `L` relates. -/
theorem ask_alike {r : Question} (h : O.DetC SQ r true) : ∀ r1, SQ r r1 → ∀ r2, LikeQ Ws O P Good Q G L r1 r2 →
    O.DetC SQ r2 true := by
  have key := Oracle.DetC.induct (S := SQ) (fun r β => O.DetC SQ r β ∧ (β = true →
    ∀ r1, SQ r r1 → ∀ r2, LikeQ Ws O P Good Q G L r1 r2 → O.DetC SQ r2 true)) ?_ h
  · exact key.2 rfl
  rintro r β ⟨E, hE, hf, hs⟩
  have hdr : O.DetC SQ r β := Oracle.DetC.closed ⟨E, fun r γ e => (hE r γ e).1, hf, hs⟩
  refine ⟨hdr, ?_⟩
  rintro rfl r1 hr1 r2 hrel
  have hcf : ∀ {r r' : Question} {β γ : Bool}, SQ r r' → O.DetC SQ r β → O.DetC SQ r' γ → β = γ := fun hs d d' =>
    Oracle.DetC.classFun sq_equivalence hT.rhs_sq d hs d'
  -- the answers that say no more than the step needs, and what is determined of the types of quantifiers
  let E' : Question → Bool → Prop := fun r γ => isPht r = true ∧ O.DetC SQ r γ
  let qE := classAnswers SQ E E'
  obtain ⟨hq1, hq2, hq3⟩ := classAnswers_spec (S := SQ) sq_equivalence (E := E) (E' := E') hf
    (fun _ _ _ _ hs d d' => hcf hs d.2 d'.2) fun _ _ _ _ hs d d' => hcf hs (hE _ _ d).1 d'.2
  have hr : O.rhsWith qE r1 = true := (hT.rhs_sq _ _ qE hr1 hq1).symm.trans (hs qE hq1 hq2)
  have f0 : ∀ {x}, qE x = true → O.DetC SQ x true := fun h => by
    rcases classAnswers_true h with ⟨r0, hs, h⟩ | ⟨r0, hs, h⟩
    · exact (hE _ _ h).1.inv hT.rhs_sq hs
    · exact h.2.inv hT.rhs_sq hs
  have f1 : ∀ {x y}, qE x = true → isPht x = false → LikeQ Ws O P Good Q G L x y → O.DetC SQ y true := fun h hp hxy => by
    rcases classAnswers_true h with ⟨r0, hs, h⟩ | ⟨r0, hs, h⟩
    · exact (hE _ _ h).2 rfl _ hs _ hxy
    · have := h.1; rw [sq_isPht hs, hp] at this; cases this
  have f2 : ∀ {x β}, isPht x = true → O.DetC SQ x β → qE x = β := fun hp h => hq3 _ _ ⟨hp, h⟩
  have hnp : ∀ pos env e, isPht (asksHolds P pos env e) = false := fun pos _ _ => by cases pos <;> rfl
  have hnp' : ∀ pos env e, isPht (propQ P pos env e) = false := fun pos _ _ => by cases pos <;> rfl
  -- assumptions
  have hA : AsmAt Ws (O.withAnswers qE) (O.withAnswers q) P (some L) := by
    intro GT hGT σ Γ p tys vs1 vs2 hp hE h1 h2 hag htys _ _ hbd hh
    obtain ⟨hb1, hb2⟩ := hbd.out L rfl
    obtain ⟨GT', k, hg, hp, hG⟩ := hQ.asms hGT hp
    exact hq.2 _ _ (f1 hh rfl (.asm hg hag htys hp ⟨hE, h1, h2, hb1, hb2, hG⟩))
  -- propositions
  have hprop : ∀ {GT : List (Callee × List Ty × List Ty × Ty)} {k : Nat} {σ Γ : List (Id × Ty)} {tys : List TypeBinding}
      {vs1 vs2 : List Binding} {e : Expr}, Good GT → TyAgree σ tys → leafTys (some L) σ tys →
      PropR O P (Q k GT σ) GT σ Γ e → EnvL Ws P G L Γ vs1 vs2 e → ∀ pos, O.rhsWith qE (propQ P pos (.Env tys vs1) e) = true →
        O.DetC SQ (propQ P pos (.Env tys vs2) e) true := by
    intro GT k σ Γ tys vs1 vs2 e hg hag htys he hE pos hr
    refine det_of_rhs hT fun qa2 hqa2 => prop_rhs hO hpp he ?_ ?_ pos hr
    · intro a _ ho hsub pos h
      exact hqa2.2 _ _ (f1 h (hnp _ _ _) (.oper hg hag htys ho (hE.capture hsub tys) pos))
    · rintro ps b rfl hq hb xs
      obtain ⟨⟨β, hd⟩, hv⟩ := params_det hO hT hq tys (cvars tys vs2 (.Forall ps (.BooleanLiteral true))) xs
      refine ⟨(f2 rfl (params_same hT hq hd)).trans (hqa2.2 _ _ hd).symm, fun h bs hbs pos hh => ?_⟩
      rw [hqa2.2 _ _ hd] at h
      subst h
      have := f1 hh (hnp _ _ _) (.oper hg hag htys hb (hE.body hQ.fo hq (hv hd) hbs tys) pos)
      exact ⟨hqa2.2 _ _ this, rhs_of_detC this hqa2⟩
  cases hrel with
  | prop hg hag htys he hE pos => exact hprop hg hag htys he hE pos hr
  | @asm GT k σ Γ tys vs1 vs2 e hg hag htys he hE =>
    have key : ∀ {qa : Question → Bool}, Respecting SQ qa → ∀ vs, O.rhsWith qa (.assumption_holds P (capture (.Env tys vs) e) e) =
        O.rhsWith qa (.holds P (.Env tys (cvars tys vs e)) e) := fun {qa} hqa vs => by
      have := rhs_asm (Q := P) hR hqa true (capture (.Env tys vs) e) e
      simp only [ite_true] at this
      rw [this, Inox.FMono.capture_idem, Inox.AsmConverse.capture_env]
    rw [key hq1] at hr
    refine det_of_rhs hT fun qa2 hqa2 => ?_
    rw [key hqa2.1]
    obtain ⟨n, v, hv, hh⟩ := (rhs_holds_iff true).1 hr
    rw [Inox.Truth.eval_with_propForm he.form] at hv
    cases hv
    rw [valT_prop] at hh
    refine (rhs_holds_iff true).2 ⟨0, _, Inox.Truth.eval_with_propForm he.form, ?_⟩
    rw [valT_prop]
    simp only [Inox.AsmConverse.capture_env] at hh ⊢
    exact hqa2.2 _ _ (f1 hh (hnp' _ _ _) (.prop hg hag htys he ((hE.capture (fun _ h => h) tys).capture (fun _ h => h) tys) true))
  | @oper GT k σ Γ tys vs1 vs2 e hg hag htys he hE pos =>
    have he' := he
    cases he with
    | prop hp =>
      obtain ⟨n, v, hv, hh⟩ := (rhs_holds_iff pos).1 hr
      rw [Inox.Truth.eval_with_propForm hp.form] at hv
      cases hv
      rw [valT_prop] at hh
      refine det_of_rhs hT fun qa2 hqa2 => (rhs_holds_iff pos).2 ⟨0, _, Inox.Truth.eval_with_propForm hp.form, ?_⟩
      rw [valT_prop]
      simp only [Inox.AsmConverse.capture_env] at hh ⊢
      exact hqa2.2 _ _ (f1 hh (hnp' _ _ _) (.prop hg hag htys hp (hE.capture (fun _ h => h) tys) pos))
    | bool ht' hU _ hlam =>
      refine oper_self hO hR hT hpp hC hQ hg hag he' hE.b2 (fun x T a hx ha => ht.tcv L rfl (hE.asks2 x T a hx ha L rfl))
        hE.tys hq ?_
      obtain ⟨n, v, hv, hh⟩ := (rhs_holds_iff pos).1 hr
      rw [eval_with_eq] at hv
      obtain ⟨N, w, hw, hN⟩ := tr_congr_k (qs := qE) (qt := q) hW (fun _ _ h => hq.2 _ _ (f0 h)) hO.toSoundRest
        (callMono_of_sound (P := P) hO) hl hA _ n (Nat.le_refl _) GT (hQ.gt hg) σ Γ e _ tys vs1 vs2 ht' hE.rel hag htys
        ⟨fun _ _ => ⟨⟨hE.b1, hE.b2⟩, ⟨hE.asks1, hE.asks2⟩, ⟨[], tys, vs1, vs2⟩, ⟨rfl, rooted_self, rooted_self⟩,
          LamsFit.parts (r := ⟨[], tys, vs1, vs2⟩) (hlam tys hag)⟩⟩ v hv
      obtain ⟨rfl, c, rfl⟩ := trq_bool hw hU
      exact (rhs_holds_iff pos).2 ⟨N, _, by rw [eval_with_eq]; exact hN N (Int.le_refl _), by rw [valT_bool]; exact hh⟩
end

/-- **What type-checked code assumes about function values holds alike of values that give the same results, where no
recursion reaches an assumption.** -/
theorem asmsAlike_of_plan (hO : O.Sound) (hR : O.Respects) (hT : O.Answered) (hpp : progPartial P = false)
    (hC : FieldLvls C P) (hQ : AsmPlan O P Good Q G) : AsmsAlike O P where
  asms := by
    intro q hq A Ws L ht _ hW hl hA GT hGT σ Γ p tys vs1 vs2 hp hE h1 h2 hag htys _ _ hbd hh
    obtain rfl := askOf_withAnswers.1 hA
    obtain ⟨hb1, hb2⟩ := hbd.out L rfl
    obtain ⟨GT', k, hg, hpr, hG⟩ := hQ.asms hGT hp
    have hv1 : CtxVA (.admitted O P) P Γ vs1 := fun x T a hx ha => ht.tcv L rfl (h1 x T a hx ha L rfl)
    have hsf : SubFree p p := fun _ h => h
    have hself := tenv_self (P := P) (X := funRel O P C) (e := p)
      (fun x T a hx hf ha => self_rel hO hR hT hpp hC hQ (hv1 x T a hx ha) (hG x T hx hf)) tys
    have hb' := ctxBound_capture hb1 hsf tys
    -- the assumption is determined to hold in the first environment
    have hd : O.DetC SQ (.assumption_holds P (capture (.Env tys vs1) p) p) true := by
      have := asm_ranked hO hR hT hpp (eval_ranked hO hR hT hpp hC hQ.toAsmRanks k) hg hag hpr hself hb' hb' hq
      rw [← Inox.AsmConverse.capture_env, Inox.FMono.capture_idem] at this
      exact this hh
    exact hq.2 _ _ (ask_alike hO hR hT hpp hC hQ hl hq hW hd _ (.inl rfl) _
      (.asm hg hag htys hpr ⟨hE, h1, h2, hb1, hb2, hG⟩))
end

end Inox.Joined
