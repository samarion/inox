/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.Rules
import all Inox.Extend
import all Cpc.Logos
import all Cpc.SmtEval

/-!
# The elements of `Outside` steps of the reals are values of Inox

An SMT real needn't be a fraction, so a quantifier over the reals is instantiated only at terms whose
values are rational numbers (`valueB`). The element `c` of an `Outside` step (`Step.outside`) that
has sets to avoid is one: the model that the steps construct makes it a natural number outside the
sets (`Extend.outsideValue`), and the later steps keep it (`Step.Only`). `valueOB` also accepts these
elements, and `value_of_valueOB` gives them their value of Inox in each model of the steps where
`Step.Only` holds.
-/

@[expose] public section

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge

/-- The elements of the `Outside` steps of `fresh` with sets to avoid. -/
def outsideElems (fresh : List Step) : List SmtTerm :=
  fresh.filterMap fun st => match st with
    | .outside c _ sets => if sets.isEmpty then none else some (__eo_to_smt c)
    | _ => none

/-- In a model where the steps have `Step.Only`, an element of `outsideElems` of the reals is a
rational number. -/
theorem rational_of_outsideElems {fresh : List Step} {M : SmtModel}
    (hO : ∀ st ∈ fresh, st.Only M) {u : SmtTerm} (hu : u ∈ outsideElems fresh)
    (hR : __smtx_typeof u = SmtType.Real) :
    ∃ q : ℚ, __smtx_model_eval M u = SmtValue.Real q := by
  obtain ⟨st, hst, he⟩ := List.mem_filterMap.mp hu
  cases st with
  | outside c g sets =>
    simp only at he
    split at he
    · cases he
    next hne =>
    cases he
    have ho := hO _ hst
    simp only [Step.Only] at ho
    exact ho (by simpa using hne) hR
  | _ => simp at he

/-- `valueB`, which also accepts the elements `Os` of `Outside` steps (`outsideElems`) of the
reals. -/
def valueOB (D : List Data) (Os : List SmtTerm) (T : Ty) (u : SmtTerm) : Bool :=
  valueB D T u || (match T with
    | .RealType => decide (u ∈ Os) && decide (__smtx_typeof u = SmtType.Real)
    | _ => false)

theorem valueB_valueOB {D : List Data} {Os : List SmtTerm} {T : Ty} {u : SmtTerm}
    (h : valueB D T u = true) : valueOB D Os T u = true := by
  simp [valueOB, h]

/-- The value of a term that `valueOB` accepts is that of a value of Inox of the type, in each model
where the steps whose elements it accepts have `Step.Only`. -/
theorem value_of_valueOB [Inox.Bridge.FunTyping] [Joined.ByResults] {D : List Data} {S : List Sig} (hD : DataOk D)
    {x : Id} {T : Ty} (hB : QBinder D S x T) {fresh : List Step} {u : SmtTerm}
    (h : valueOB D (outsideElems fresh) T u = true) {M : SmtModel}
    (hO : ∀ st ∈ fresh, st.Only M)
    (hTy : __smtx_typeof_value (__smtx_model_eval M u) = trT D T) {uc : SmtUSortDom}
    (hc : __smtx_value_canonical uc (__smtx_model_eval M u) = true) :
    ∃ v, trV D v = __smtx_model_eval M u ∧ HasV D v T ∧ NodupV D v := by
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · exact value_of_valueB hD hB h hTy hc
  cases T <;> try cases h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨q, hq⟩ := rational_of_outsideElems hO h.1 h.2
  refine ⟨.RealV q.num q.den, ?_, hasV_real_of q, by simp [NodupV]⟩
  rw [hq]
  simp [trV, ratOf_num_den, native_rat_to_real]

end Inox.Certify
