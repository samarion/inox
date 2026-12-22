/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.LamTR
import Inox.PrimsDistinct

/-!
# The sets and maps that the semantics admits

The sets and maps of `OfTy` satisfy the checks of the semantics on the values it admits, `storedOk`
and `MapOk`, where their elements and keys are of `eqPrim`.
-/

namespace Inox.Joined

open Inox.Semantics

/-- The distinct values of `eq_prim` that `prims_distinct` gives are distinct values of `OfTy`'s
`eqPrim`, where they all are. -/
theorem nodup_of_prims_distinct {xs : List Value} (h : prims_distinct xs = true)
    (hp : ∀ x ∈ xs, Inox.Simplified.eqPrim x = true) : xs.Nodup := by
  rw [prims_distinct_iff] at h
  have hp' : ∀ x ∈ xs, eq_prim x = true := fun x hx => by
    have := hp x hx; revert this; cases x <;> simp [Inox.Simplified.eqPrim, eq_prim]
  exact List.Pairwise.imp_of_mem (fun hx _ h => h (hp' _ hx)) h

theorem storedOk_iff {T t : Ty} {xs : List Value} :
    storedOk T t xs = true ↔ erase t = erase T ∧ prims_distinct xs = true := by
  simp [storedOk]

theorem storedOk_of {T t : Ty} {xs ys : List Value} (h : storedOk T t xs = true)
    (hy : prims_distinct ys = true) : storedOk T t ys = true :=
  storedOk_iff.mpr ⟨(storedOk_iff.mp h).1, hy⟩

/-- A set of `OfTy`, of a stored type of the erasure of its type, satisfies `storedOk` where its
elements are of `eqPrim`. -/
theorem storedOk_of_nodup {T t : Ty} {xs : List Value} (ht : erase t = erase T)
    (hp : ∀ x ∈ xs, Inox.Simplified.eqPrim x = true) (hn : (∀ x ∈ xs, Inox.Simplified.eqPrim x = true) → xs.Nodup) :
    storedOk (erase T) t xs = true :=
  storedOk_iff.mpr ⟨ht.trans (erase_erase T).symm, prims_distinct_of_nodup (hn hp)⟩

/-- A map of `OfTy`, of stored types of the erasures of its types, satisfies `MapOk` where its keys
are of `eqPrim`. -/
theorem mapOk_of_nodup {K V k t : Ty} {xs : List MapEntry} (hk : erase k = erase K) (ht : erase t = erase V)
    (hp : ∀ x ∈ map_keys xs, Inox.Simplified.eqPrim x = true)
    (hn : (∀ x ∈ map_keys xs, Inox.Simplified.eqPrim x = true) → (map_keys xs).Nodup) :
    MapOk K V k t xs xs :=
  have h := storedOk_iff.mpr ⟨hk, prims_distinct_of_nodup (hn hp)⟩
  ⟨h, h, ht⟩

section
variable {O : Oracle} (hO : O.SoundRest) {P : Program} {n : Int}
include hO

/-- Evaluating the entries of a map literal keeps its keys distinct. -/
theorem eval_map_entries_pd {g : Bool} {env : Env} : ∀ {es : List ExprPair} {acc r : List MapEntry},
    prims_distinct (map_keys acc) = true → eval_map_entries O P g n env acc es = .Ok r →
    prims_distinct (map_keys r) = true
  | [], _, _, hx, h => by rw [eval_map_entries] at h; cases h; exact hx
  | .ExprPair _ _ :: _, _, _, hx, h => by
    rw [eval_map_entries] at h
    split at h
    · split at h
      · split at h
        · rename_i acc2 hacc
          exact eval_map_entries_pd (map_put_pd hO hx hacc) h
        all_goals cases h
      all_goals cases h
    all_goals cases h

end

end Inox.Joined
