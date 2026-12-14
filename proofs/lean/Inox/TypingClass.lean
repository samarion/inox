/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Founded

/-!
# Reading the answers of an oracle whose true answers are determined

An oracle of `Oracle.TypingWF` answers equivalent questions alike, as determination by such
answers (`Oracle.DetC`) determines, and `true` only where it determines `true`. Its true answers
are then determined, and so are those that their definitions need: a step of that
determination (`Oracle.TypingWF.step`) and the questions that the definitions of typings that
hold consult (`Oracle.TypingWF.wf_adt_inv`, `Oracle.TypingWF.wf_refinement_holds`).
-/

namespace Inox.Semantics

variable {O : Oracle} {P' : Program}

/-- A question whose definition gives `β` with all answers that answer equivalent questions
alike and agree with determination by such answers is determined to be `β`. -/
theorem Oracle.TypingWF.step (hT : O.TypingWF P') {q : Question} {β : Bool}
    (h : ∀ qa, O.ConsistentC qa → O.rhsWith qa q = β) : O.DetC QEquiv.SQ q β :=
  Oracle.DetC.closed ⟨O.DetC QEquiv.SQ, fun _ _ h => h,
    fun _ _ _ _ hr e e' => Oracle.DetC.classFun QEquiv.sq_equivalence hT.rhs_sq e hr e',
    fun qa hqa he => h qa ⟨hqa, he⟩⟩

/-- A step of determination is one of determination by such answers. -/
theorem Oracle.TypingWF.answer_of_step (hT : O.TypingWF P') {q : Question} {β : Bool}
    (h : ∀ qa, O.ConsistentC qa → O.rhsWith qa q = β) : O.answer q = β :=
  hT.detC _ _ (hT.step h)

/-- The invariant of a value of a datatype that the oracle types is determined. -/
theorem Oracle.TypingWF.wf_adt_inv (hT : O.TypingWF P') (hO : O.Sound) {fs : List FunDef}
    {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation} {eq : FunctionEquality}
    {ft : FunctionTypes} {env : Env} {c : Id} {tps : List Ty} {vs : List Value} {s : Id}
    {args : List Ty} {c1 s2 : Id} {fields : List Param} {s3 : Id} {tparams : List Id} {f : Id}
    {eqf : Option Id}
    (h : O.has_type (.Program fs cs ss is eq ft) env (.ADTV c tps vs) (.ADTType s args) = true)
    (hc : lookup_ctor cs c = .Ok (.Constructor c1 s2 fields))
    (hs : lookup_sort ss s = .Ok (.Sort s3 tparams (some f) eqf)) :
    O.WFC (.invariant_holds (.Program fs cs ss is eq ft) f args (env_types env)
      (.ADTV c tps vs)) := by
  have h' := h
  rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type _ _ _ _) h)] at h'
  simp only [hc, hs, Bool.and_eq_true] at h'
  exact hT.wf (q := .invariant_holds _ _ _ _ _) h'.2.2

/-- The predicate of a refinement type of a value that the oracle types is determined. -/
theorem Oracle.TypingWF.wf_refinement_holds (hT : O.TypingWF P') (hO : O.Sound) {P : Program}
    {env : Env} {v : Value} {x : Id} {u : Ty} {p : Expr}
    (h : O.has_type P env v (.RefinementType x u p) = true) :
    O.WFC (.holds P (env_bind env x v) p) := by
  have h' := h
  rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type _ _ _ _) h)] at h'
  simp only [Bool.and_eq_true] at h'
  exact hT.wf (q := .holds _ _ _) h'.2

end Inox.Semantics
