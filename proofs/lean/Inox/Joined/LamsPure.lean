/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AdmissibleIff
public import Inox.Joined.ScopedTyping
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
# The semantics admits the closures of pure lambdas

The semantics admits the closures that the evaluation of an expression makes (`LamsOk`), where the
bodies of its lambdas are pure expressions, name no type parameters, and capture variables of
declared types (`lamsPure`), if the oracle admits each closure that type checks.
-/

namespace Inox.Joined

open Inox.Semantics

/-- The lambdas with a pure body and declared types of the variables that they capture and of the
parameters that the body reads, which name no type parameters. -/
def pureParts (ss : List ADTSort) : Parts where
  call _ := true
  ctor _ := true
  prop := true
  lam Γ ps b := pure_expr ss b && reads_declared ss ps b && lamClosedIn (fvE (.Lambda ps b)) ps b &&
    Γ.all fun p => !occurs_free p.1 (.Lambda ps b) || declared_type ss (erase p.2)

/-- The lambdas that the evaluation of `e` comes to are of `pureParts`. -/
def lamsPure (cs : List Constructor) (ss : List ADTSort) (GT : List (Callee × List Ty × List Ty × Ty))
    (σ Γ : List (Id × Ty)) (e : Expr) : Bool :=
  partsOk (pureParts ss) (tcE cs ss GT σ) Γ e

theorem mem_of_ibVarTy {x : Id} {T : Ty} : ∀ {Γ : List (Id × Ty)}, ibVarTy Γ x = some T → (x, T) ∈ Γ
  | [], h => by simp [ibVarTy] at h
  | (y, U) :: Γ, h => by
    simp only [ibVarTy] at h
    split at h
    · next e => cases h; subst e; exact .head _
    · exact .tail _ (mem_of_ibVarTy h)

/-- The semantics admits the closures that the evaluation of an expression of `lamsPure` makes. -/
theorem lamsOk_of_pure {O : Oracle} {P : Program} (hO : O.SoundRest) (hR : DistinctEv O P)
    (hAd : AskChecked (.admitted O P) O P) (hE : AskEv (.admitted O P))
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {σ Γ : List (Id × Ty)} {e : Expr}
    (h : lamsPure (pCs P) (pSs P) GT σ Γ e = true) : LamsOk (.admitted O P) P GT σ Γ e := by
  intro Δ ps b hm U hb tys vs _ _ hbd hval
  have hl := partsOk_lam hm h
  simp only [pureParts, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at hl
  obtain ⟨⟨⟨hp, hrd⟩, hcl⟩, hd⟩ := hl
  obtain ⟨hn1, hn2⟩ := lamClosedIn_noTy hcl
  refine ⟨.inr (ctxDecl_of_mem fun p hp hx => (hd p hp).resolve_left (by simp [hx])), ?_⟩
  have hps : ∀ σ : List (Id × Ty), erase_all ((param_types ps).map (esubst fun x => σ.lookup x)) =
      erase_all (param_types ps) := fun σ => by
    rw [esubsts_noTy _ (dsubsts_param_types hn1), erase_all_map_erase]
  rw [hps σ, tcE_noTyParams σ hn2, ← hps []] at hb
  rw [hps σ, ← hps []]
  refine hE _ _ _ (ev_lam_tys hcl tys [] vs) (hAd _ _ (by simp only [erase, erase_erase,
    erase_all_erase_all]) ?_)
  exact admissible_of_clo hR hO hGT hb tyAgree_nil hp hrd hbd
    (fun x T hT hx => (hd _ (mem_of_ibVarTy hT)).resolve_left (by simp [hx])) hval

/-- `lamsOk_of_pure`, where the oracle admits each closure that type checks. -/
theorem KeepsAdmitted.lamsOk {O : Oracle} {P : Program} [KeepsAdmitted O P] (hO : O.Sound)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {σ Γ : List (Id × Ty)} {e : Expr}
    (h : lamsPure (pCs P) (pSs P) GT σ Γ e = true) : LamsOk (.admitted O P) P GT σ Γ e :=
  lamsOk_of_pure hO.toSoundRest KeepsAdmitted.distinct KeepsAdmitted.checked KeepsAdmitted.ev hGT h

end Inox.Joined
