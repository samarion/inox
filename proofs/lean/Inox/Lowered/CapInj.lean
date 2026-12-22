/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.Relation

/-!
# Captured values that are lowered to the same value are equal

The values of the kinds whose equality the lowering keeps (`eqKind`) are equal where they are
lowered to the same value, if the lowering of constructors is injective (`CapInj`).
-/

namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim)

variable {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
  {K : Id → List Ty → Option Id} {C : Codes}

theorem has_prim_of {k : LK} {v : Value} (h : Has T Cd k v)
    (hk : k = .int ∨ k = .prim ∨ k = .bool ∨ (∃ s w, k = .bv s w) ∨ k = .real ∨ k = .char ∨
      k = .unit ∨ (∃ w, k = .sbv w) ∨ (∃ e s, k = .fp e s) ∨ k = .rm ∨ ∃ c, k = .wrap c) :
    IsPrim v = true := by
  cases h <;> simp_all [IsPrim]

/-- Values of a kind of `eqKindT` (whose datatypes are of `E`, with fields of `eqKind`) that are
lowered to the same value are equal, where the lowering of constructors is injective. -/
theorem vr_inj_eq {E : Id → Bool} {D : Id → List Ty}
    (hK : ∀ c1 tps1 c2 tps2 c', K c1 tps1 = some c' → K c2 tps2 = some c' → c1 = c2)
    (hE : ∀ c s tps ks, T c tps = some (s, ks) → E s = true → ks.all (eqKind E) = true)
    (hD : ∀ c s tps ks, T c tps = some (s, ks) → D s = tps)
    (hr : C.Plain) {k : LK} {v1 : Value} (h1 : Has T Cd k v1) :
    eqKindT E k = true → ∀ {v2 v' : Value}, Has T Cd k v2 → VR K C v1 v' → VR K C v2 v' →
      v1 = v2 := by
  induction h1 with
  | int n =>
    intro _ v2 v' h2 r1 r2
    rw [vr_prim r1 rfl] at r2
    exact vr_prim r2 (has_prim_of h2 (by simp))
  | @prim v hp => intro hk; simp [eqKindT, eqKind] at hk
  | tupleNil =>
    intro _ v2 v' h2 _ _
    cases h2; rfl
  | @tupleCons k ks v vs h hr ih ihr =>
    intro hk v2 v' h2 r1 r2
    simp only [eqKindT, List.all_cons, Bool.and_eq_true] at hk
    cases h2 with
    | tupleCons h2a h2r =>
    cases r1 with
    | prim hp => simp [IsPrim] at hp
    | tuple hs1 =>
    cases r2 with
    | prim hp => simp [IsPrim] at hp
    | tuple hs2 =>
    cases hs1 with
    | cons ra ras =>
    cases hs2 with
    | cons rb rbs =>
    have e1 := ih (eqKindT_of hk.1) h2a ra rb
    have e2 := ihr (by simpa [eqKindT] using hk.2) h2r (.tuple ras) (.tuple rbs)
    cases e1; cases e2; rfl
  | @data s c tps ks vs hc h _ ih =>
    intro hk v2 v' h2 r1 r2
    cases h2 with
    | data hc2 h2 _ =>
    cases r1 with
    | prim hp => simp [IsPrim] at hp
    | adt hK1 hs1 =>
    cases r2 with
    | prim hp => simp [IsPrim] at hp
    | adt hK2 hs2 =>
    rw [hr.1] at hs1 hs2
    obtain rfl := hK _ _ _ _ _ hK1 hK2
    obtain rfl := (hD _ _ _ _ hc).symm.trans (hD _ _ _ _ hc2)
    rw [hc] at hc2
    simp only [Option.some.injEq, Prod.mk.injEq] at hc2
    obtain ⟨-, rfl⟩ := hc2
    have e := ih (by simpa [eqKindT] using hE _ _ _ _ hc (by simpa [eqKindT, eqKind] using hk))
      h2 (.tuple hs1) (.tuple hs2)
    cases e; rfl
  | bool _ | bv _ | real _ =>
    intro _ v2 v' h2 r1 r2
    rw [vr_prim r1 (by simp [IsPrim])] at r2
    exact vr_prim r2 (has_prim_of h2 (by simp))
  | str _ =>
    intro _ v2 v' h2 r1 r2
    rw [vr_prim r1 (by simp [IsPrim])] at r2
    cases h2
    exact vr_prim r2 (by simp [IsPrim])
  | any _ | code _ | wrap _ | set _ | map _ _ _ | mset _ | char _ | unit | sbv _ | fn _ | fp _
  | rm _ | mmap | tupd _ _ => intro hk; simp [eqKindT, eqKind] at hk

/-- The lowering of the constructors of `S` is injective, and the fields of the datatypes whose
equality it keeps are of kinds whose equality it keeps (`Ctors`): captured values of datatypes
lowered to the same value are equal. -/
def CapInj (S : LSig) : Prop :=
  (∀ c tps d tps' c', S.ctors c tps = some c' → S.ctors d tps' = some c' → c = d) ∧
    (∀ c s tps ks, S.kinds c tps = some (s, ks) → S.eqSorts s = true →
      ks.all (eqKind S.eqSorts) = true) ∧
    ∀ c s tps ks, S.kinds c tps = some (s, ks) → S.dtargs s = tps

theorem Ctors.capInj {Ps P : Program} {S : LSig} (h : Ctors Ps P S) : CapInj S :=
  ⟨h.ctorInj, h.eqKinds, h.targs⟩

end Inox.Lowered
