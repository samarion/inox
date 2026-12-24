/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.InterpAgree
public import Inox.Joined.InterpReads
import all Inox.Semantics

@[expose] public section


/-!
# Applications agree across interpretations, with any answers

The applications of closures of type-checked closures (`TCVA`) at arguments of their types have the
same results in two programs that differ only in their interpretations, with any answers given to
the oracle in each (`apply_interps_iff`), from the agreement of evaluation (`evAgree`), and these
results are of the result types (`apply_interps_typed`). These are the hypotheses `apply` and
`apply_typed` of `InterpsHyps`.
-/

namespace Inox.Joined

open Inox.Semantics

section
variable {O : Oracle} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is is' : List Interpretation} {eq : FunctionEquality} {ft : FunctionTypes} {A : Ask}
  {Q : Expr → Prop} [EvalAdmits A (.Program fs cs ss is eq ft)]
  (hO : O.Sound) (hC : ∀ qa, CollsOk A (O.withAnswers qa) (.Program fs cs ss is eq ft))

include hO hC in
/-- Applications of type-checked closures at arguments of their types give results of their result
types, with any answers. -/
theorem apply_interps_typed (qa : Question → Bool) {Ts : List Ty} {U : Ty} {f : Value} {vs : List Value}
    {n : Int} {r : Value} (hf : TCVA A (.Program fs cs ss is eq ft) (.FunctionType Ts U) f)
    (hx : TCVLA A (.Program fs cs ss is eq ft) Ts vs)
    (hr : apply_with O qa (.Program fs cs ss is eq ft) true n f vs = .Ok r) :
    TCVA A (.Program fs cs ss is eq ft) U r := by
  have := hC qa
  rw [Inox.QEquiv.apply_with_eq] at hr
  exact tcva_apply (fun _ => tcva_eval_at (Oracle.soundRest_withAnswers hO.toSoundRest qa)
    (callMono_withAnswers hO qa) _) hf hx hr

variable [DataFree A]
  (hops : ∀ qa qa', OpsAgree A (.Program fs cs ss is eq ft) Q (O.withAnswers qa) (.Program fs cs ss is eq ft)
    (O.withAnswers qa') (.Program fs cs ss is' eq ft))
  (hops' : ∀ qa qa', OpsAgree A (.Program fs cs ss is eq ft) Q (O.withAnswers qa') (.Program fs cs ss is' eq ft)
    (O.withAnswers qa) (.Program fs cs ss is eq ft))
  (hI : ∀ qa qa', InterpsAgree A (.Program fs cs ss is eq ft) (O.withAnswers qa) (.Program fs cs ss is eq ft)
    (O.withAnswers qa') (.Program fs cs ss is' eq ft))
  (hI' : ∀ qa qa', InterpsAgree A (.Program fs cs ss is eq ft) (O.withAnswers qa') (.Program fs cs ss is' eq ft)
    (O.withAnswers qa) (.Program fs cs ss is eq ft))
  (hQ : AsmsIn A (.Program fs cs ss is eq ft) Q)
include hO hC hops hops' hI hI' hQ

/-- **Applications agree across interpretations, with any answers.** -/
theorem apply_interps_iff (qa qa' : Question → Bool) (Ts : List Ty) (U : Ty) (f : Value) (vs : List Value)
    (r : Value) (hf : TCVA A (.Program fs cs ss is eq ft) (.FunctionType Ts U) f)
    (hx : TCVLA A (.Program fs cs ss is eq ft) Ts vs) :
    (∃ n, apply_with O qa (.Program fs cs ss is eq ft) true n f vs = .Ok r) ↔
      ∃ n, apply_with O qa' (.Program fs cs ss is' eq ft) true n f vs = .Ok r := by
  simp only [Inox.QEquiv.apply_with_eq]
  have hP : AlikeBut (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) := rfl
  have hT : TypedBy A (.Program fs cs ss is eq ft) (O.withAnswers qa) (.Program fs cs ss is eq ft)
      (O.withAnswers qa') (.Program fs cs ss is' eq ft) :=
    fun n GT hGT σ Γ e T tys vs Γ0 vs0 hok hL hR hE hB hag v hv _ =>
      have := hC qa
      tcva_eval_at (Oracle.soundRest_withAnswers hO.toSoundRest qa) (callMono_withAnswers hO qa) n GT hGT
        σ Γ e T tys vs Γ0 vs0 hok hL hR hE hB hag v hv
  have hT' : TypedBy A (.Program fs cs ss is eq ft) (O.withAnswers qa') (.Program fs cs ss is' eq ft)
      (O.withAnswers qa) (.Program fs cs ss is eq ft) :=
    fun _ GT hGT σ Γ e T tys vs Γ0 vs0 hok hL hR hE hB hag v _ hv =>
      have := hC qa
      let ⟨N, hN⟩ := hv
      tcva_eval_at (Oracle.soundRest_withAnswers hO.toSoundRest qa) (callMono_withAnswers hO qa) N GT hGT
        σ Γ e T tys vs Γ0 vs0 hok hL hR hE hB hag v (hN N (Int.le_refl _))
  constructor
  · rintro ⟨n, hn⟩
    have := ev_apply (O₁ := O.withAnswers qa) (P₁ := .Program fs cs ss is eq ft) (O₂ := O.withAnswers qa')
      (P₂ := .Program fs cs ss is' eq ft) hQ
      (fun _ => evAgree (Oracle.soundRest_withAnswers hO.toSoundRest qa) (AlikeBut.refl _) hP
        (hops qa qa') (hI qa qa') hQ hT _) hf hx (by rw [hn]; simp)
    rw [hn] at this
    exact this.exists
  · rintro ⟨n, hn⟩
    have := ev_apply (O₁ := O.withAnswers qa') (P₁ := .Program fs cs ss is' eq ft) (O₂ := O.withAnswers qa)
      (P₂ := .Program fs cs ss is eq ft) hQ
      (fun _ => evAgree (Oracle.soundRest_withAnswers hO.toSoundRest qa') hP (AlikeBut.refl _)
        (hops' qa qa') (hI' qa qa') hQ hT' _) hf hx (by rw [hn]; simp)
    rw [hn] at this
    exact this.exists

/-- The hypotheses of `Oracle.DetC.interps`, with the applications from the agreement of
evaluation. -/
theorem InterpsHyps.ofEval {A' : Ask} [AdmitsCaptured A O (.Program fs cs ss is eq ft)]
    [AdmitsCaptured A' O (.Program fs cs ss is' eq ft)] [AdmitsBags A O (.Program fs cs ss is eq ft)]
    [AdmitsBags A' O (.Program fs cs ss is' eq ft)] (hTW : O.Answered)
    (hGT' : ∀ GT, GTOk (.Program fs cs ss is' eq ft) GT → GTOk (.Program fs cs ss is eq ft) GT)
    (hA' : ∀ T v, A' T v → A T v)
    (hadm : ∀ t v, Inox.Semantics.admitted O (.Program fs cs ss is eq ft) t v =
      Inox.Semantics.admitted O (.Program fs cs ss is' eq ft) t v)
    (hdist : ∀ T xs, FoTy (.Program fs cs ss is eq ft) T → (∀ x ∈ xs, TCVA A (.Program fs cs ss is eq ft) T x) →
      ((∃ n, distinct_values O (.Program fs cs ss is eq ft) n xs = .Ok true) ↔
        ∃ n, distinct_values O (.Program fs cs ss is' eq ft) n xs = .Ok true))
    (hfields : ∀ c c' s fps s3 tparams inv eqf args tenv, lookup_ctor cs c = .Ok (.Constructor c' s fps) →
      lookup_sort ss s = .Ok (.Sort s3 tparams inv eqf) →
      TyCs O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A (.Env tenv []) args →
      ParamsC O (.Program fs cs ss is eq ft) (.Program fs cs ss is' eq ft) A
        (.Env (bind_types tparams args tenv) []) fps) :
    InterpsHyps O fs cs ss is is' eq ft A :=
  InterpsHyps.ofTyped hO hTW hGT' hA' hadm (apply_interps_iff hO hC hops hops' hI hI' hQ)
    (fun qa _ _ _ _ _ _ hf hx hr => apply_interps_typed hO hC qa hf hx hr) hdist hfields

end

end Inox.Joined
