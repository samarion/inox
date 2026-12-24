/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.QuotModel
public import Inox.Certify.ReadForm
public import Inox.Joined.PartsInput
public import Inox.Joined.NamedLams
public import Inox.Joined.MadeLams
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
# The values of the variables of `selfs` are equal to themselves

The reader adds of the variables of `InputRead.selfs` that each is equal to itself (`Fact.self`), which
holds by the laws of the quotients of the input. The arm of the rules takes this of the input
(`InputRead.SelfsRefl`); `QuotLawsOf` states the laws that give it, of a program alone, so that it holds of
every input that reads the same program, and `selfsRefl_of` gives `SelfsRefl` from them where the check
of the arm (`selfsOk`) holds. What the solver assumes of the quotients of an input gives these laws
(`quotLawsOf_assumed`).
-/

namespace Inox.Certify

open Inox Inox.Joined Inox.Semantics
open Inox.Quotient (HasQuotients QuotientAssumption fieldShapes)

/-- What the solver assumes of the quotients of the program `P`, if it has some, where the reader reads
the equivalences `props` as propositions: of some variables and constraints. -/
def QuotLawsOf (O : Oracle) (P : Program) (props : List Id) : Prop :=
  HasQuotients P → ∃ (A : Id → Option (List Ty)) (vars : List (Id × Ty)) (qs : List Expr)
    (F I : Value → Prop),
    QuotientAssumption (LinkRep (cmpSorts P) O P) O P (fieldShapes P) A vars qs F I
      (fun f => props.contains f = true)

/-- What the solver assumes of the quotients of an input gives the laws of its program. -/
theorem quotLawsOf_assumed {O : Oracle} {R : InputRead} (h : R.QuotientsAssumed O) :
    QuotLawsOf O R.program R.props := fun hq => by
  unfold InputRead.QuotientsAssumed at h
  exact ⟨_, _, _, _, _, (h hq).quots⟩

/-- The values of the variables of `selfs` are equal to themselves, where the arm checks `selfsOk`, by the
laws of the quotients of the program of the input. -/
theorem selfsRefl_of {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hq : QuotLawsOf O R.program R.props) (hs : selfsOk R = true) : R.SelfsRefl O := by
  intro bs
  unfold selfsOk at hs
  rcases Bool.or_eq_true_iff.mp hs with he | hs
  · intro x hx
    rw [List.isEmpty_iff.mp he] at hx
    cases hx
  rw [Bool.and_eq_true] at hs
  obtain ⟨hc, hQ⟩ := hs
  have hc' : cmpSortsB R.sorted = true := hc
  have hS : Inox.Quotient.SortsCmp (cmpSorts R.program) R.program := by
    rw [Inox.Quotient.cmpSorts_congr (P := R.program) (P' := R.sorted) rfl rfl]
    have h := sortsCmp_cmpSorts hc'
    exact ⟨h.weak, h.fields, h.one⟩
  have hH : HasQuotients R.program := by
    obtain ⟨k, -, hk⟩ := List.any_eq_true.mp hQ
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hk
    exact ⟨_, f, hf⟩
  obtain ⟨A, vars, qs, F, I, hA⟩ := hq hH
  exact selfs_refl hO hTW hS (fun x hx T hT => by
    obtain ⟨T', hT', hc, -⟩ := R.selfs_spec hx
    rw [hT] at hT'
    cases hT'
    exact hc) hA

theorem selfs_nil {R : InputRead} (h : selfsNone R = true) : R.selfs = [] := by
  unfold selfsNone at h
  unfold InputRead.selfs
  have h' : ((R.sorts.any fun | .Sort _ _ _ eq => eq.isSome) &&
      R.sorts.all (fun | .Sort _ _ _ eq => eq.all fun f => !R.props.contains f)) = false := by
    simpa only [Bool.not_eq_true'] using h
  rw [h']
  rfl

/-- What the arm of the rules takes of the quotients of the input `R` with the interpretations `is`: the
laws of its program, or that it has no variables of `selfs`. Both hold of the inputs that extend `R` by
variables (`SelfsLaws.of`). -/
def SelfsLaws (O : Oracle) (R : InputRead) (is : List Interpretation) : Prop :=
  QuotLawsOf O ({ R with interps := is } : InputRead).program R.props ∨ selfsNone R = true

theorem SelfsLaws.of {O : Oracle} {R R' : InputRead} {is : List Interpretation}
    (hP : ({ R' with interps := is } : InputRead).program = ({ R with interps := is } : InputRead).program)
    (hS : R'.sorts = R.sorts) (hp : R'.props = R.props) (h : SelfsLaws O R is) : SelfsLaws O R' is := by
  unfold SelfsLaws
  rw [hP, hp]
  rcases h with h | h
  · exact .inl h
  · right
    unfold selfsNone at h ⊢
    rw [hS, hp]; exact h

/-- The arm of the rules has what it takes of the variables of `selfs`. -/
theorem SelfsLaws.refl {O : Oracle} (hO : O.Sound) {R : InputRead} {is : List Interpretation}
    (hTW : O.TypingWF ({ R with interps := is } : InputRead).program) (h : SelfsLaws O R is)
    (hs : selfsOk R = true) : InputRead.SelfsRefl O { R with interps := is } := by
  rcases h with h | h
  · exact selfsRefl_of hO hTW h hs
  · intro bs x hx
    have : ({ R with interps := is } : InputRead).selfs = [] := selfs_nil (R := { R with interps := is }) h
    rw [this] at hx
    cases hx

theorem addVarsL_props : ∀ (ds : List DiffDef) (R : InputRead), (R.addVarsL ds).props = R.props
  | [], _ => rfl
  | d :: ds, R => addVarsL_props ds (R.addVars d.ws d.Ts)

theorem addParts_props : ∀ (ds : List PartDef) (R : InputRead), (R.addParts ds).props = R.props
  | [], _ => rfl
  | d :: ds, R => addParts_props ds (R.addPart d)

theorem nameLams_props : ∀ (ds : List NamedLam) (R : InputRead),
    (R.nameLams ds).props = R.props ∧ (R.nameLams ds).sorts = R.sorts
  | [], _ => ⟨rfl, rfl⟩
  | d :: ds, R => nameLams_props ds (R.nameLam d)

end Inox.Certify
