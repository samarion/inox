/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Countless
public import Inox.BoundTyping
import all Inox.Semantics

@[expose] public section

/-!
# The check of the key types of maps for normal forms

`foKeys` (`Inox/Joined/FoKeys.lean`) asks that the maps of a type, and of the fields of the
constructors of the program, have keys of types that no program counts (`countless`). Its
definition is here, below the Joined layer, so that its definitions of types can use it.
-/

namespace Inox.Joined

open Inox.Semantics

mutual
/-- The types of the keys of the maps of the type are `countless`. -/
def keysTop : Ty → Bool
  | .TupleType Ts => keysTops Ts
  | .SetType T => keysTop T
  | .MapType K W => countless K && keysTop K && keysTop W
  | .ADTType _ tps => keysTops tps
  | .RefinementType _ T _ => keysTop T
  | _ => true

/-- `keysTop` of each type. -/
def keysTops : List Ty → Bool
  | [] => true
  | T :: Ts => keysTop T && keysTops Ts
end

mutual
/-- The types of the keys of the maps of the type are `countless` without type parameters, so
they stay so where the type parameters are bound (`keysTop_tsubst`). -/
def keysFixed : Ty → Bool
  | .TupleType Ts => keysFixeds Ts
  | .SetType T => keysFixed T
  | .MapType K W => countless K && Inox.Local.tpFree K && keysFixed K && keysFixed W
  | .ADTType _ tps => keysFixeds tps
  | .RefinementType _ T _ => keysFixed T
  | _ => true

/-- `keysFixed` of each type. -/
def keysFixeds : List Ty → Bool
  | [] => true
  | T :: Ts => keysFixed T && keysFixeds Ts
end

mutual
/-- The type reaches no datatype where `keysTop` looks, so that its values hold no data values
there. -/
def adtFree : Ty → Bool
  | .TupleType Ts => adtFrees Ts
  | .SetType T => adtFree T
  | .MapType K W => adtFree K && adtFree W
  | .ADTType _ _ => false
  | .RefinementType _ T _ => adtFree T
  | _ => true

/-- `adtFree` of each type. -/
def adtFrees : List Ty → Bool
  | [] => true
  | T :: Ts => adtFree T && adtFrees Ts
end

/-- The erased fields of every constructor are of `keysFixed` types. -/
def ctorKeysOk (cs : List Constructor) : Bool :=
  cs.all fun | .Constructor _ _ fs => (param_types fs).all fun F => keysFixed (erase F)

set_option linter.unusedVariables false in
/-- The maps of values of the type `T`, of the constructors `cs` and sorts `ss`, have keys of types
that the program counts as infinite, also in the fields of its data values. The check of the normal
forms of maps: `value_eq_canonD` holds at the types of `foKeys`. The constructors are checked
only where the type reaches a datatype. -/
def foKeys (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  keysTop T && (adtFree T || ctorKeysOk cs)

theorem adtFrees_iff : ∀ {Ts : List Ty}, adtFrees Ts = true ↔ ∀ T ∈ Ts, adtFree T = true
  | [] => by simp [adtFrees]
  | T :: Ts => by simp [adtFrees, adtFrees_iff (Ts := Ts)]

theorem keysTops_iff : ∀ {Ts : List Ty}, keysTops Ts = true ↔ ∀ T ∈ Ts, keysTop T = true
  | [] => by simp [keysTops]
  | T :: Ts => by simp [keysTops, keysTops_iff (Ts := Ts)]

mutual
theorem keysFixed_keysTop : ∀ {T : Ty}, keysFixed T = true → keysTop T = true
  | .TupleType Ts, h => by
    simp only [keysFixed] at h; simp only [keysTop]; exact keysFixeds_keysTops h
  | .SetType T, h => by simp only [keysFixed] at h; simp only [keysTop]; exact keysFixed_keysTop h
  | .MapType K W, h => by
    simp only [keysFixed, Bool.and_eq_true] at h
    simp only [keysTop, Bool.and_eq_true]
    exact ⟨⟨h.1.1.1, keysFixed_keysTop h.1.2⟩, keysFixed_keysTop h.2⟩
  | .ADTType _ tps, h => by
    simp only [keysFixed] at h; simp only [keysTop]; exact keysFixeds_keysTops h
  | .RefinementType _ T _, h => by
    simp only [keysFixed] at h; simp only [keysTop]; exact keysFixed_keysTop h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .TypeParameter _, _
  | .BagType _, _ | .FunctionType _ _, _ | .PropType, _ | .PiType _ _, _ | .SigmaType _ _, _ => rfl

theorem keysFixeds_keysTops : ∀ {Ts : List Ty}, keysFixeds Ts = true → keysTops Ts = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [keysFixeds, Bool.and_eq_true] at h
    simp only [keysTops, Bool.and_eq_true]
    exact ⟨keysFixed_keysTop h.1, keysFixeds_keysTops h.2⟩
end

mutual
/-- A type of `keysFixed` with its type parameters bound to types of `keysTop` is of `keysTop`. -/
theorem keysTop_tsubst {σ : Id → Option Ty} (hσ : ∀ x u, σ x = some u → keysTop u = true) :
    ∀ T, keysFixed T = true → keysTop (Inox.Local.tsubst σ T) = true
  | .TypeParameter x, _ => by
    simp only [Inox.Local.tsubst]
    cases h : σ x with
    | none => rfl
    | some u => exact hσ x u h
  | .TupleType Ts, h => by
    simp only [keysFixed] at h; simp only [Inox.Local.tsubst, keysTop]
    exact keysTops_tsubsts hσ Ts h
  | .SetType T, h => by
    simp only [keysFixed] at h; simp only [Inox.Local.tsubst, keysTop]
    exact keysTop_tsubst hσ T h
  | .MapType K W, h => by
    simp only [keysFixed, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubst, keysTop, Bool.and_eq_true]
    rw [Inox.Local.tsubst_free σ h.1.1.2]
    exact ⟨⟨h.1.1.1, keysFixed_keysTop h.1.2⟩, keysTop_tsubst hσ W h.2⟩
  | .ADTType _ tps, h => by
    simp only [keysFixed] at h; simp only [Inox.Local.tsubst, keysTop]
    exact keysTops_tsubsts hσ tps h
  | .RefinementType _ T _, h => by
    simp only [keysFixed] at h; simp only [Inox.Local.tsubst, keysTop]
    exact keysFixed_keysTop h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .BagType _, _ | .FunctionType _ _, _ | .PropType, _ | .PiType _ _, _ | .SigmaType _ _, _ => by
    simp [Inox.Local.tsubst, keysTop]

theorem keysTops_tsubsts {σ : Id → Option Ty} (hσ : ∀ x u, σ x = some u → keysTop u = true) :
    ∀ Ts, keysFixeds Ts = true → keysTops (Inox.Local.tsubsts σ Ts) = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [keysFixeds, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubsts, keysTops, Bool.and_eq_true]
    exact ⟨keysTop_tsubst hσ T h.1, keysTops_tsubsts hσ Ts h.2⟩
end


theorem lookup_zip_keysTop : ∀ {tparams : List Id} {tps : List Ty} {x : Id} {u : Ty},
    keysTops tps = true → (tparams.zip tps).lookup x = some u → keysTop u = true
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | y :: ys, t :: ts, x, u, ht, h => by
    simp only [keysTops, Bool.and_eq_true] at ht
    simp only [List.zip_cons_cons, List.lookup] at h
    split at h
    · cases h; exact ht.1
    · exact lookup_zip_keysTop ht.2 h

end Inox.Joined
