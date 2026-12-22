import Inox.Joined.LamExtCodes
import Inox.MonoAll

/-!
# Variables of contexts and of captured environments

The variables of a context (`ibVarTy`) are among its entries, and the environment that a term
captures gives its free variables the values that they have where it is captured.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

/-- A variable with a type in a context has an entry there. -/
theorem ibVarTy_mem : ∀ {Γ : List (Id × Ty)} {x : Id} {T : Ty}, ibVarTy Γ x = some T →
    ∃ p ∈ Γ, p.1 = x
  | [], _, _, h => by simp [ibVarTy] at h
  | (y, U) :: Γ, x, T, h => by
    simp only [ibVarTy] at h
    split at h
    · next he => exact ⟨(y, U), .head _, he.symm⟩
    · obtain ⟨p, hp, hpx⟩ := ibVarTy_mem h
      exact ⟨p, .tail _ hp, hpx⟩

/-- A variable of the context of the entries `as`, typed by `f`, is of one of them. -/
theorem ibVarTy_map {f : Id × Id → Ty} : ∀ {as : List (Id × Id)} {x : Id} {T : Ty},
    ibVarTy (as.map fun p => (p.1, f p)) x = some T → ∃ p ∈ as, p.1 = x ∧ f p = T
  | [], _, _, h => by simp [ibVarTy] at h
  | q :: as, x, T, h => by
    simp only [List.map_cons, ibVarTy] at h
    split at h
    · next he => cases h; exact ⟨q, .head _, he.symm, rfl⟩
    · obtain ⟨p, hp, hpx, hT⟩ := ibVarTy_map h
      exact ⟨p, .tail _ hp, hpx, hT⟩

/-- A variable that a term captures has the value that the environment gives it. -/
theorem lookup_trim_ok {e : Expr} {l : List Binding} {x : Id} {w : Value}
    (h : lookup_var (sort_bindings (trim_vars e [] l)) x = .Ok w) :
    occurs_free x e = true ∧ lookup_var l x = .Ok w := by
  by_cases hx : occurs_free x e = true
  · exact ⟨hx, (Inox.Canon.lookup_sort_trim hx l).symm.trans h⟩
  · exfalso
    have : lookup_var (sort_bindings (trim_vars e [] l)) x = .Stuck :=
      Inox.Canon.lookup_not_mem fun v hm =>
        hx ((Inox.Canon.mem_trim e [] l x v).1 (Inox.Canon.mem_sort.mp hm)).1
    rw [this] at h; cases h

end Inox.Joined
