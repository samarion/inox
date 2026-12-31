/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.QuotLams
public import Inox.Joined.LamsPure
public import Inox.UnitSubst
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section

/-!
# Checks of the lambdas that the query names by codes

What the solver assumes of the quotients of an input covers its lambdas that the query names by codes
(`InputRead.QuotientsOk`). Where a check `K` of these lambdas gives it instead (`LamCheck.Holds`), it has to
accept those that the constants of the link name, in the types of the variables that they capture and of their
parameters and results (`codedLamsB`). These lambdas then name no type parameters.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Lowered
open Inox.TypeSubst (unitS)

/-- A check of the lambdas of an input, by the types of the variables that they may capture, their parameters
and bodies, and the types of their parameters and results. -/
abbrev LamCheck := InputRead → List (Id × Ty) → List Param → Expr → List Ty → Ty → Bool

/-- The check `K` accepts the lambda. Without a check, every lambda is accepted. -/
def LamCheck.Holds (K : Option LamCheck) (R : InputRead) (Γ : List (Id × Ty)) (ps : List Param) (b : Expr)
    (ts : List Ty) (u : Ty) : Prop :=
  ∀ k, K = some k → k R Γ ps b ts u = true

/-- The check doesn't read the interpretations of the input. -/
def LamCheck.Interps (K : Option LamCheck) : Prop :=
  ∀ k, K = some k → ∀ (R : InputRead) is, k { R with interps := is } = k R

theorem LamCheck.interps_none : LamCheck.Interps none := fun _ h => by cases h

/-- The check `K`, if any, accepts the lambdas that the constants of the link name, and the lambdas of the input
that the query may name name no type parameters. -/
def codedLamsB (K : Option LamCheck) (R : InputRead) (L : Link) : Bool :=
  K.all fun k =>
    R.codedLams.all (fun q => noTyLam q.1 q.2) &&
    R.codedDivs.all (fun q => Inox.Input.exprEq (Inox.TypeSubst.esubst unitS q.2) q.2) &&
    (L.lc ++ L.lf).all fun p => match erase (L.dTy R p.2.2.2) with
      | .FunctionType ts u => k R (L.inCtx R p.1) p.2.1 p.2.2.1 ts u &&
          L.lr.all fun q => q.1 != p.1 || k R (L.inCtx R p.1) q.2.1 q.2.2 ts u
      | _ => true

/-- A lambda that the query may name by a code names no type parameters, where those of the input don't. -/
theorem noTy_of_codes {R : InputRead} (h1 : ∀ q ∈ R.codedLams, noTyLam q.1 q.2 = true)
    (h2 : ∀ q ∈ R.codedDivs, Inox.Input.exprEq (Inox.TypeSubst.esubst unitS q.2) q.2 = true) {ps : List Param}
    {b : Expr} (h : R.codes (.Lambda ps b) = true) :
    Inox.TypeSubst.esubst unitS (.Lambda ps b) = .Lambda ps b := by
  simp only [InputRead.codes, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨q, hq, hp, hb⟩ | h
  · rw [← paramsEq_eq hp, ← exprEq_eq _ _ _ hb]
    exact Inox.Input.exprEq_eq (h1 q hq)
  · unfold InputRead.codesDiv at h
    split at h
    · next x i y d hd =>
      simp only [Bool.and_eq_true, List.any_eq_true] at h
      obtain ⟨-, q, hq, -, he⟩ := h
      have he := Inox.Input.exprEq_eq (h2 q hq) |> (exprEq_eq _ _ _ he ▸ ·)
      unfold divOf? at hd
      split at hd <;> cases hd <;>
        simp only [Inox.TypeSubst.esubst, Inox.TypeSubst.psubst, Inox.TypeSubst.dsubst, he]
    · cases h

/-- The lambdas that the constants of the link name are ones that the check accepts. -/
theorem codedLamsB_ok {K : Option LamCheck} {R : InputRead} {L : Link} (h : codedLamsB K R L = true) :
    ∀ c ps0 b0 g, (L.lc.lookup c <|> L.lf.lookup c) = some (ps0, b0, g) → ∀ ps b,
      R.codes (.Lambda ps b) = true → L.LamFor c ps0 b0 ps b → ∀ ts u, erase (L.dTy R g) = .FunctionType ts u →
        LamCheck.Holds K R (L.inCtx R c) ps b ts u := by
  rintro c ps0 b0 g hg ps b hc hf ts u he k rfl
  simp only [codedLamsB, Option.all_some, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h3 := List.all_eq_true.1 h3 _ (mem_lcf hg)
  simp only [he, Bool.and_eq_true] at h3
  have key : ∀ {ps b}, (ps, b) = (ps0, b0) ∨ (c, ps, b) ∈ L.lr → k R (L.inCtx R c) ps b ts u = true := by
    rintro ps b (h | h)
    · cases h; exact h3.1
    · simpa using List.all_eq_true.1 h3.2 _ h
  rcases hf with hf | ⟨Θ, ps1, b1, hf, hs⟩
  · exact key hf
  · rw [Inox.TypeSubst.esubst_free _ (noTy_of_codes (List.all_eq_true.1 h1) (List.all_eq_true.1 h2) hc)] at hs
    cases hs
    exact key hf

/-- The check doesn't read the interpretations, if `K` doesn't. -/
theorem codedLamsB_interps {K : Option LamCheck} (hK : LamCheck.Interps K) (R : InputRead) (is : List Interpretation)
    (L : Link) : codedLamsB K { R with interps := is } L = codedLamsB K R L := by
  cases K with
  | none => rfl
  | some k =>
    simp only [codedLamsB, Option.all_some, hK k rfl R is]
    rfl

/-! ## The sorts that the program compares don't read the interpretations -/

section
open Inox.Quotient

theorem cmpRound_interps (R : InputRead) (is : List Interpretation) (E : Id → Bool) (b : Bool) : ∀ n S,
    cmpRound ({ R with interps := is } : InputRead).program E b n S = cmpRound R.program E b n S
  | 0, _ => rfl
  | n + 1, S => by
    have h1 : allCtors ({ R with interps := is } : InputRead).program = allCtors R.program := rfl
    have h2 : sort_equality ({ R with interps := is } : InputRead).program = sort_equality R.program := rfl
    have h3 : ctors ({ R with interps := is } : InputRead).program = ctors R.program := rfl
    simp only [cmpRound, h1, h2, h3, cmpRound_interps R is E b n]

theorem cmpDecls_interps (R : InputRead) (is : List Interpretation) : cmpDecls ({ R with interps := is } : InputRead).program = cmpDecls R.program := by
  have h : sortNames ({ R with interps := is } : InputRead).program = sortNames R.program := rfl
  simp only [cmpDecls, h, cmpRound_interps]

end

end Inox.Joined
