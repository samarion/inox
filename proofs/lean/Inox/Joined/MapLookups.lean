/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.TypingsTrue
public import Inox.Lowered.CanonK
import all Inox.Semantics

/-! # Lookups of maps of keys of kinds

What a lookup of a key finds in maps whose keys are of a kind that the lowering keeps: the facts that
the guards need to read lookups of map fields (`map_get_mget`). -/

@[expose] public section

namespace Inox.Joined
open Inox.Semantics Inox.Lowered

/-- A lookup of a key that no key of the entries has the normal form of finds the default. -/
theorem mget_none {xs : List MapEntry} {d a : Value}
    (h : ∀ e ∈ xs, canonD (entryKey e) ≠ canonD a) : mget xs d a = d := by
  have : keyCls (canonD a) xs = [] := List.filter_eq_nil_iff.mpr fun e he => by simpa using h e he
  simp [mget, this, clsVal]

/-- What a lookup finds is the default or the value of an entry. -/
theorem mget_cases (xs : List MapEntry) (d a : Value) :
    mget xs d a = d ∨ ∃ k, MapEntry.MapEntry k (mget xs d a) ∈ xs := by
  unfold mget clsVal
  cases hc : keyCls (canonD a) xs with
  | nil => simp
  | cons e es =>
    right
    have he : e ∈ keyCls (canonD a) xs := by rw [hc]; simp
    obtain ⟨hm, -⟩ := mem_keyCls.mp he
    obtain ⟨k, v⟩ := e
    exact ⟨k, by simpa [entryVal] using hm⟩

/-- A lookup, by `map_get`, of a key of a kind in entries whose keys are of that kind finds what `mget`
does. -/
theorem map_get_mget {O : Oracle} (hO : O.Sound) {k : ValK} (hk : k ≠ .other) {x d : Value}
    (hx : k.has x) (P : Program) (fuel : Int) :
    ∀ {es : List MapEntry}, (∀ a b, MapEntry.MapEntry a b ∈ es → k.has a) →
      O.map_get P fuel es x d = .Ok (mget es d x)
  | [], _ => by rw [hO.map_get]; simp [mget, keyCls, clsVal]
  | .MapEntry a b :: es, h => by
    have ha := h a b (.head _)
    have ih := map_get_mget hO hk (d := d) hx P fuel (es := es) fun a' b' hm => h a' b' (.tail _ hm)
    rw [hO.map_get]
    simp only
    rw [value_eq_kinds_dec hO hk ha hx]
    have hpa := isPrim_of_has hk ha
    have hpx := isPrim_of_has hk hx
    by_cases hax : a = x
    · subst hax; simp [mget, keyCls, clsVal, entryKey, entryVal]
    · have hne : canonD a ≠ canonD x := fun h => hax (canonD_prim_inj hpx h)
      simp only [hax, decide_false, Bool.false_eq_true, dite_false, ih]
      simp [mget, keyCls, clsVal, entryKey, hne]

end Inox.Joined
