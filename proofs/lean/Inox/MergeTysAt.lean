/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.EncodesCheck
import Inox.BoundTyping
import Inox.ExprEqRefl

/-!
# Merges of maps at the instances of a function with type parameters

The encoded input interprets the uninterpreted function of merges at the type arguments of
`CSig.mergeAt` only, as `lookup_interpretation` compares type arguments exactly. A merge in the body
of a function with type parameters is at type arguments that mention them, and resolves, where the
body is taken at one of the instances `Is` of the function, to its type arguments under the
substitution of that instance, up to refinements (`erase_resolve_tsubst`). `mergeTysAt` checks that
`CSig.mergeAt` has these for every instance (`mergeTysAt_sound`), and `mergeAtInsts` adds them to
what is read of merges.
-/

namespace Inox.Input

open Inox.Semantics Inox.Local

/-- The substitution of an instance: its type parameters and the erased types they stand for. -/
def instS (σ : List (Id × Ty)) (a : Id) : Option Ty := σ.lookup a

theorem tsubsts_append (σ : Id → Option Ty) (ts us : List Ty) :
    tsubsts σ (append_types ts us) = append_types (tsubsts σ ts) (tsubsts σ us) := by
  induction ts with
  | nil => simp [append_types, tsubsts]
  | cons t ts ih => simp [append_types, tsubsts, ih]

theorem tpFrees_append {ts us : List Ty} (h : tpFrees (append_types ts us) = true) :
    tpFrees ts = true ∧ tpFrees us = true := by
  induction ts with
  | nil => simpa [append_types, tpFrees] using h
  | cons t ts ih =>
    simp only [append_types, tpFrees, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1, (ih h.2).1⟩, (ih h.2).2⟩

section
variable {O : Oracle} (hO : O.Sound) {tys : List TypeBinding} {σ : Id → Option Ty}
include hO

mutual
/-- **A type resolves, up to refinements, to its substitution**, where the substitution gives the
type parameters the erasures of what they resolve to, and leaves none. -/
theorem erase_resolve_tsubst
    (hσ : ∀ a u, σ a = some u → erase (O.resolve tys (.TypeParameter a)) = u) : ∀ (t : Ty), tpFree (tsubst σ (erase t)) = true →
    erase (O.resolve tys t) = tsubst σ (erase t)
  | .TypeParameter a, h => by
    simp only [erase, tsubst] at h ⊢
    cases e : σ a with
    | none => simp [e, tpFree] at h
    | some u => exact hσ a u e
  | .TupleType ts, h => by
    rw [hO.resolve]
    simp only [erase, tsubst, tpFree] at h ⊢
    rw [erase_resolve_tsubsts hσ ts h]
  | .SetType u, h => by
    rw [hO.resolve]
    simp only [erase, tsubst, tpFree] at h ⊢
    rw [erase_resolve_tsubst hσ u h]
  | .BagType u, h => by
    rw [hO.resolve]
    simp only [erase, tsubst, tpFree] at h ⊢
    rw [erase_resolve_tsubst hσ u h]
  | .MapType u w, h => by
    rw [hO.resolve]
    simp only [erase, tsubst, tpFree, Bool.and_eq_true] at h ⊢
    rw [erase_resolve_tsubst hσ u h.1, erase_resolve_tsubst hσ w h.2]
  | .FunctionType ts u, h => by
    rw [hO.resolve]
    simp only [erase, tsubst, tpFree, Bool.and_eq_true] at h ⊢
    rw [erase_resolve_tsubsts hσ ts h.1, erase_resolve_tsubst hσ u h.2]
  | .ADTType s ts, h => by
    rw [hO.resolve]
    simp only [erase, tsubst, tpFree] at h ⊢
    rw [erase_resolve_tsubsts hσ ts h]
  | .RefinementType x u p, h => by
    rw [hO.resolve]
    simp only [erase] at h ⊢
    exact erase_resolve_tsubst hσ u h
  | .PiType ps u, h => by
    rw [hO.resolve]
    simp only [erase, tsubst, tpFree, Bool.and_eq_true] at h ⊢
    rw [erase_resolve_tparams hσ ps h.1, erase_resolve_tsubst hσ u h.2]
  | .SigmaType ps u, h => by
    rw [hO.resolve]
    simp only [erase, tsubst, tpFree] at h ⊢
    rw [tsubsts_append] at h ⊢
    obtain ⟨h1, h2⟩ := tpFrees_append h
    simp only [tsubsts, tpFrees, Bool.and_true] at h2
    rw [erase_resolve_tparams hσ ps h1, erase_resolve_tsubst hσ u h2]
    simp [tsubsts]
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by
    rw [hO.resolve]; simp [erase, tsubst]

theorem erase_resolve_tsubsts
    (hσ : ∀ a u, σ a = some u → erase (O.resolve tys (.TypeParameter a)) = u) : ∀ (ts : List Ty), tpFrees (tsubsts σ (erase_all ts)) = true →
    erase_all (O.resolve_all tys ts) = tsubsts σ (erase_all ts)
  | [], _ => by rw [hO.resolve_all]; rfl
  | t :: ts, h => by
    rw [hO.resolve_all]
    simp only [erase_all, tsubsts, tpFrees, Bool.and_eq_true] at h ⊢
    rw [erase_resolve_tsubst hσ t h.1, erase_resolve_tsubsts hσ ts h.2]

theorem erase_resolve_tparams
    (hσ : ∀ a u, σ a = some u → erase (O.resolve tys (.TypeParameter a)) = u) : ∀ (ps : List Param), tpFrees (tsubsts σ (erase_params ps)) = true →
    erase_params (O.resolve_params tys ps) = tsubsts σ (erase_params ps)
  | [], _ => by rw [hO.resolve_params]; rfl
  | .Param x t :: ps, h => by
    rw [hO.resolve_params]
    simp only [erase_params, tsubsts, tpFrees, Bool.and_eq_true] at h ⊢
    rw [erase_resolve_tsubst hσ t h.1, erase_resolve_tparams hσ ps h.2]
end
end

/-- The type arguments of a merge of maps in the body of a function with the instances `Is`: two
types, of `S.mergeAt` where they have no type parameters, and otherwise, at each instance, the types
that the instance makes of them, without type parameters left. -/
def mergeTysAt (S : CSig) (Is : List (List (Id × Ty))) (tps : List Ty) : Bool :=
  tps.length == 2 && (tysGround tps && S.mergeAt.any (tysEq (erase_all tps)) ||
    !Is.isEmpty && Is.all fun σ => tpFrees (tsubsts (instS σ) (erase_all tps)) &&
      S.mergeAt.any (tysEq (tsubsts (instS σ) (erase_all tps))))

/-- The environments of a body that is taken at one of the instances `Is`: the type parameters of
the instance resolve, up to refinements, to the types it gives them. -/
def InstsAt (O : Oracle) (Is : List (List (Id × Ty))) (tys : List TypeBinding) : Prop :=
  ∃ σ ∈ Is, ∀ a u, σ.lookup a = some u → erase (O.resolve tys (.TypeParameter a)) = u

/-- **The type arguments of a merge that `mergeTysAt` takes resolve to some of `S.mergeAt`**, in the
environments of the instances. -/
theorem mergeTysAt_sound {S : CSig} {Is : List (List (Id × Ty))} {tps : List Ty}
    (h : mergeTysAt S Is tps = true) : tps.length = 2 ∧ ∀ (O : Oracle), O.Sound → ∀ tys,
      (Is = [] ∨ InstsAt O Is tys) →
      S.mergeAt.any (tysEq (erase_all (O.resolve_all tys tps))) = true := by
  simp only [mergeTysAt, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true] at h
  refine ⟨h.1, fun O hO tys hI => ?_⟩
  rcases h.2 with ⟨hg, hm⟩ | ⟨hne, hall⟩
  · rw [resolve_all_ground hO tys hg]; exact hm
  · rcases hI with hI | ⟨σ, hσ, hr⟩
    · exact absurd hI hne
    · obtain ⟨hf, hm⟩ := hall σ hσ
      rw [erase_resolve_tsubsts hO (σ := instS σ) hr tps hf]
      exact hm

/-- What is read of merges, with the type arguments that the instances `Is` make of those of the
merges of the body of a function with type parameters. -/
def mergeAtInsts (mergeAt : List (List Ty)) (Is : List (List (Id × Ty))) (tps : List Ty) :
    List (List Ty) :=
  (Is.map fun σ => tsubsts (instS σ) (erase_all tps)).foldl
    (fun l us => if l.any (tysEq us) then l else l ++ [us]) mergeAt

theorem mem_mergeAtInsts {mergeAt : List (List Ty)} {Is : List (List (Id × Ty))} {tps : List Ty}
    {σ : List (Id × Ty)} (hσ : σ ∈ Is) :
    (mergeAtInsts mergeAt Is tps).any (tysEq (tsubsts (instS σ) (erase_all tps))) = true := by
  have keep : ∀ (L : List (List Ty)) (l : List (List Ty)) (us : List Ty), l.any (tysEq us) = true →
      (L.foldl (fun l vs => if l.any (tysEq vs) then l else l ++ [vs]) l).any (tysEq us) = true := by
    intro L
    induction L with
    | nil => intro l us h; exact h
    | cons vs L ih =>
      intro l us h
      simp only [List.foldl_cons]
      apply ih
      split
      · exact h
      · simp only [List.any_append, h, Bool.true_or]
  have add : ∀ (L : List (List Ty)) (l : List (List Ty)) (us : List Ty), us ∈ L →
      (L.foldl (fun l vs => if l.any (tysEq vs) then l else l ++ [vs]) l).any (tysEq us) = true := by
    intro L
    induction L with
    | nil => intro l us h; cases h
    | cons vs L ih =>
      intro l us h
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | h
      · apply keep
        split
        · rename_i h'
          obtain ⟨w, hw, e⟩ := List.any_eq_true.mp h'
          cases tysEq_eq e
          exact List.any_eq_true.mpr ⟨_, hw, tysBeq_refl _⟩
        · simp [List.any_append, tysEq, tysBeq_refl]
      · exact ih _ _ h
  exact add _ _ _ (List.mem_map.mpr ⟨σ, hσ, rfl⟩)

end Inox.Input
