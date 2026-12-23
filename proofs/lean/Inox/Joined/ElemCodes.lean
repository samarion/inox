/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.CanonK

/-!
# What elements are lowered to reads no codes

The values of a kind of elements hold no function values, so what they are lowered to doesn't depend
on the codes of these (`vk_elK_codes`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered

section
variable {K : CMap} {C C' : Codes} {CT CT' : DCodes} {E : Id → Bool}

theorem rels_elK {R R' : LK → Value → Value → Prop}
    (h : ∀ k v v', elK E k = true → R k v v' → R' k v v') :
    ∀ {ks : List LK} {vs vs' : List Value}, elKs E ks = true → Rels R ks vs vs' → Rels R' ks vs vs'
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, hk, hr => by
    simp only [elKs, Bool.and_eq_true] at hk
    exact ⟨h _ _ _ hk.1 hr.1, rels_elK h hk.2 hr.2⟩
  | [], [], _ :: _, _, hs | [], _ :: _, _, _, hs | _ :: _, [], _, _, hs
  | _ :: _, _ :: _, [], _, hs => hs.elim

/-- **What a value of a kind of elements is lowered to is that at any codes of function values.** -/
theorem vk_elK_codes (hE : ElCtors E K.kinds) {k : LK} (hk : elK E k = true) {v v' : Value}
    (h : VK K C k v v' CT) : VK K C' k v v' CT' := by
  refine vk_ind (M := fun k v v' => elK E k = true → VK K C' k v v' CT') ?_ h hk
  intro k v v' h hk
  cases k <;> simp only [elK, Bool.false_eq_true, Bool.and_eq_true] at hk
  case data s =>
    cases h with
    | mk hc hks hr =>
      exact vk_data.mpr (.mk hc hks (rels_elK (fun _ _ _ hk h => h.2 hk) (hE.2 _ _ _ _ hks hk) hr))
  case tuple ks =>
    cases v <;> cases v' <;> try exact h.elim
    exact vks_rels.mpr (rels_elK (fun _ _ _ hk h => h.2 hk) hk h)
  case mset A e =>
    cases v <;> cases v' <;> try exact h.elim
    exact pm_mono (fun _ _ h => h.2 hk) h
  case mmap A B k w =>
    cases v <;> cases v' <;> try exact h.elim
    simp only [VKF] at h
    simp only [VK]
    exact lookRel_mono (fun _ _ h => h.2 hk.1) (fun _ _ h => h.2 hk.2) h
  all_goals exact h

end

end Inox.Joined
