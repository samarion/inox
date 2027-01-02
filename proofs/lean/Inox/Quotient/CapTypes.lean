/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.CapDeep
import all Inox.Semantics

@[expose] public section


/-!
# Which function values take quotients and give function values

The function values of the types of `CapTy` are applied to the chosen members of the classes of their arguments
(`argMem`). `capFnB` says that a type of functions is one of them, and `plainFnB` that it is none.
-/

namespace Inox.Quotient
open Inox.Semantics

/-- The type is one of the values of a quotient, or of bags. -/
def quotTyB (P : Program) : Ty → Bool
  | .ADTType s _ => (ctors P).any fun k => ctorSort P (ctorId k) == some s && (sort_equality P (ctorId k)).isSome
  | .BagType _ => true
  | _ => false

/-- The type is one of function values. -/
def arrowB : Ty → Bool
  | .FunctionType _ _ => true
  | _ => false

theorem quotTyB_iff {P : Program} {T : Ty} : quotTyB P T = true ↔ QuotTy P T := by
  cases T with
  | ADTType s θ =>
    simp only [quotTyB, QuotTy, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨k, -, h⟩; exact ⟨_, h⟩
    · rintro ⟨c, h1, h2⟩
      obtain ⟨k, fs, hk⟩ := ctorSort_ok h1
      obtain ⟨h3, h4⟩ := lookup_ctor_spec hk
      exact ⟨_, h3, by rw [h4]; exact h1, by rw [h4]; exact h2⟩
  | BagType _ => simp [quotTyB, QuotTy]
  | _ => simp [quotTyB, QuotTy]

theorem arrowB_iff {T : Ty} : arrowB T = true ↔ ArrowTy T := by cases T <;> simp [arrowB, ArrowTy]

mutual
/-- No type of `p` is a part of the type, but in the fields of the instances `W`. -/
def noTyB (p : Ty → Bool) (W : List (Id × List Ty)) (T : Ty) : Bool :=
  !p T && match T with
    | .TupleType ts => noTysB p W ts
    | .SetType t => noTyB p W t
    | .MapType t u => noTyB p W t && noTyB p W u
    | .ADTType s θ => inList W s θ
    | _ => true
/-- `noTyB` of each type. -/
def noTysB (p : Ty → Bool) (W : List (Id × List Ty)) : List Ty → Bool
  | [] => true
  | t :: ts => noTyB p W t && noTysB p W ts
end

theorem noTysB_mem {p : Ty → Bool} {W : List (Id × List Ty)} : ∀ {ts : List Ty}, noTysB p W ts = true →
    ∀ t ∈ ts, noTyB p W t = true
  | t :: ts, h, x, hx => by
    simp only [noTysB, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact noTysB_mem h.2 x hx

/-- No type of `p` is a part of the types of the fields of the instance, unless it is one of a quotient. -/
def noInst (P : Program) (p : Ty → Bool) (W : List (Id × List Ty)) (i : Id × List Ty) : Bool :=
  allCtors P i.1 fun c => (sort_equality P c).isSome || match fieldTysB P c i.2 with
    | some ts => noTysB p W ts
    | none => true

/-- **A type without a part of `p`** holds no such type. -/
theorem not_tyHas {P : Program} {p : Ty → Bool} {q : Ty → Prop} (hp : ∀ T, p T = true ↔ q T) {W : List (Id × List Ty)}
    (hW : W.all (noInst P p W) = true) {T : Ty} (h : TyHas P q T) : noTyB p W T = false := by
  refine Bool.eq_false_iff.2 fun hT => ?_
  induction h with
  | here h =>
    unfold noTyB at hT
    simp [(hp _).2 h] at hT
  | tuple ht _ ih =>
    unfold noTyB at hT
    simp only [Bool.and_eq_true] at hT
    exact ih (noTysB_mem hT.2 _ ht)
  | set _ ih =>
    unfold noTyB at hT
    simp only [Bool.and_eq_true] at hT
    exact ih hT.2
  | key _ ih =>
    unfold noTyB at hT
    simp only [Bool.and_eq_true] at hT
    exact ih hT.2.1
  | val _ ih =>
    unfold noTyB at hT
    simp only [Bool.and_eq_true] at hT
    exact ih hT.2.2
  | field hs he hts ht _ ih =>
    unfold noTyB at hT
    simp only [Bool.and_eq_true] at hT
    have h := allCtors_ok (List.all_eq_true.1 hW _ (inList_mem hT.2)) hs
    simp only [he, Option.isSome_none, Bool.false_or, fieldTysB_eq, hts] at h
    exact ih (noTysB_mem h _ ht)

mutual
/-- The instances of sorts of the constructions that the values of the type hold in tuples, sets and maps. -/
def instsOf : Ty → List (Id × List Ty)
  | .TupleType ts => instsAll ts
  | .SetType t => instsOf t
  | .MapType t u => instsOf t ++ instsOf u
  | .ADTType s θ => [(s, θ)]
  | _ => []
/-- `instsOf` of each type. -/
def instsAll : List Ty → List (Id × List Ty)
  | [] => []
  | t :: ts => instsOf t ++ instsAll ts
end

/-- The instances `W` with those of the fields of their constructors (`instsOf`), `n` deep, but for quotients. -/
def instsIn (P : Program) : Nat → List (Id × List Ty) → List (Id × List Ty)
  | 0, W => W
  | n + 1, W =>
    let new := W.flatMap fun (s, θ) => (ctors P).flatMap fun k =>
      if ctorSort P (ctorId k) == some s && (sort_equality P (ctorId k)).isNone then
        ((fieldTysB P (ctorId k) θ).map instsAll).getD [] else []
    let W' := new.foldl (fun W p => if inList W p.1 p.2 then W else W ++ [p]) W
    if W'.length == W.length then W else instsIn P n W'

/-- The type holds no type of `p`. -/
def noPart (P : Program) (p : Ty → Bool) (T : Ty) : Bool :=
  let W := instsIn P ((sorts P).length + 1) ((instsOf T).foldl (fun W p => if inList W p.1 p.2 then W else W ++ [p]) [])
  noTyB p W T && W.all (noInst P p W)

/-- The type of functions is none of `CapTy`. -/
def plainFnB (P : Program) : Ty → Bool
  | .FunctionType Ts U => Ts.all (noPart P (quotTyB P)) || noPart P arrowB U
  | _ => true

theorem not_capTy {P : Program} {Ts : List Ty} {U : Ty} (h : plainFnB P (.FunctionType Ts U) = true) :
    ¬ CapTy P Ts U := by
  have key : ∀ {p : Ty → Bool} {q : Ty → Prop}, (∀ T, p T = true ↔ q T) → ∀ {T}, noPart P p T = true → ¬ TyHas P q T :=
    fun {_ _} hp {_} h ht => by
      unfold noPart at h
      simp only [Bool.and_eq_true] at h
      exact Bool.false_ne_true ((not_tyHas hp h.2 ht).symm.trans h.1)
  rintro ⟨⟨T, hT, h1⟩, h2⟩
  simp only [plainFnB, Bool.or_eq_true, List.all_eq_true] at h
  rcases h with h | h
  · exact key (fun _ => quotTyB_iff) (h T hT) h1
  · exact key (fun _ => arrowB_iff) h h2

/-- The type has a part of `p`, looking `n` deep. -/
def hasPart (P : Program) (p : Ty → Bool) : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, T => p T || match T with
    | .TupleType ts => ts.any (hasPart P p n)
    | .SetType t => hasPart P p n t
    | .MapType t u => hasPart P p n t || hasPart P p n u
    | .ADTType s θ => (ctors P).any fun k => ctorSort P (ctorId k) == some s && (sort_equality P (ctorId k)).isNone &&
        (fieldTysB P (ctorId k) θ).any (·.any (hasPart P p n))
    | _ => false

theorem hasPart_ok {P : Program} {p : Ty → Bool} {q : Ty → Prop} (hp : ∀ T, p T = true ↔ q T) : ∀ {n : Nat} {T : Ty},
    hasPart P p n T = true → TyHas P q T
  | n + 1, T, h => by
    unfold hasPart at h
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · exact .here ((hp _).1 h)
    split at h
    · obtain ⟨t, ht, h⟩ := List.any_eq_true.1 h
      exact .tuple ht (hasPart_ok hp h)
    · exact .set (hasPart_ok hp h)
    · rcases Bool.or_eq_true _ _ ▸ h with h | h
      · exact .key (hasPart_ok hp h)
      · exact .val (hasPart_ok hp h)
    · obtain ⟨k, -, h⟩ := List.any_eq_true.1 h
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, Option.any_eq_true, List.any_eq_true] at h
      obtain ⟨⟨hs, he⟩, ts, hts, t, ht, h⟩ := h
      exact .field hs he (by rw [← fieldTysB_eq]; exact hts) ht (hasPart_ok hp h)
    · cases h

/-- The type of functions is one of `CapTy`. -/
def capFnB (P : Program) : Ty → Bool
  | .FunctionType Ts U => Ts.any (hasPart P (quotTyB P) ((sorts P).length + 2)) &&
      hasPart P arrowB ((sorts P).length + 2) U
  | _ => false

theorem capTy_of {P : Program} {Ts : List Ty} {U : Ty} (h : capFnB P (.FunctionType Ts U) = true) : CapTy P Ts U := by
  simp only [capFnB, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨⟨T, hT, h1⟩, h2⟩ := h
  exact ⟨⟨T, hT, hasPart_ok (fun _ => quotTyB_iff) h1⟩, hasPart_ok (fun _ => arrowB_iff) h2⟩

end Inox.Quotient
