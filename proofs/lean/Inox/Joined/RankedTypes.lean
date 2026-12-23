/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.ExprEq
import Inox.Joined.TypedOfRanked

/-!
# The ranks of types

`rankedOk` checks that a list of types, each with its rank, holds the types of the parts of their
values and those of the results of their function values, at a smaller rank (`ranked_of_ok`).
`rankTypes` collects such a list from a type: for enough steps and a rank that is large enough, at types
from which finitely many types are reached, and none of whose function values has a result that holds
a function value of its own type, at any depth.
-/

namespace Inox.Joined

open Inox.Semantics

/-- The equality of types is decided by `tyBeq`. -/
local instance tyDecEq : DecidableEq Ty := fun a b =>
  if h : tyBeq a b = true then .isTrue (tyBeq_eq a b h)
  else .isFalse fun e => h (e ▸ tyBeq_refl a)

/-- The types of the parts of the values of a type, outside of functions. -/
def partTys (P : Program) : Ty → List Ty
  | .TupleType Ts => Ts
  | .SetType T | .BagType T => [T]
  | .MapType K V => [K, V]
  | .ADTType s tps => (pCs P).flatMap fun
    | .Constructor c _ _ => ((ctorTys (pCs P) (pSs P) s tps c).map erase_all).getD []
  | _ => []

/-- The ranked types `L` hold the types of the parts of their values, and those of the results of
their function values at a smaller rank. -/
def rankedOk (P : Program) (L : List (Nat × Ty)) : Bool :=
  L.all fun (n, T) => (partTys P T).all (fun U => decide ((n, U) ∈ L)) && match T with
    | .FunctionType _ U => L.any fun (m, V) => decide (m < n) && decide (V = U)
    | _ => true

/-- The types that the types `w` reach, with their ranks, added to `L`, in some steps. -/
def rankClose (P : Program) : Nat → List (Nat × Ty) → List (Nat × Ty) → List (Nat × Ty)
  | 0, _, L | _ + 1, [], L => L
  | k + 1, (n, T) :: w, L =>
    if (n, T) ∈ L then rankClose P k w L else
      rankClose P k ((match T with
        | .FunctionType _ U => [(n - 1, U)]
        | _ => (partTys P T).map fun U => (n, U)) ++ w) ((n, T) :: L)

/-- The ranked types that `T` reaches at the rank `n`, in `k` steps, if `rankedOk` accepts them. -/
def rankTypes (P : Program) (k n : Nat) (T : Ty) : Option (List (Nat × Ty)) :=
  let L := rankClose P k [(n, T)] []
  if (n, T) ∈ L ∧ rankedOk P L = true then some L else none

/-- Types that `rankedOk` accepts are ranked. -/
theorem ranked_of_ok {P : Program} {L : List (Nat × Ty)} (h : rankedOk P L = true) :
    Ranked P fun n T => (n, T) ∈ L := by
  have key : ∀ {n T}, (n, T) ∈ L → (∀ U ∈ partTys P T, (n, U) ∈ L) ∧
      ∀ Ts U, T = .FunctionType Ts U → ∃ m, m < n ∧ (m, U) ∈ L := fun {n T} hm => by
    have := List.all_eq_true.mp h _ hm
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
    refine ⟨this.1, fun Ts U hT => ?_⟩
    subst hT
    have h2 := this.2
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
    obtain ⟨⟨m, V⟩, hm', hlt, rfl⟩ := h2
    exact ⟨m, hlt, hm'⟩
  refine ⟨fun n => ⟨fun hk T hm => (key hk).1 T hm, fun hk => (key hk).1 _ (.head _),
    fun hk => (key hk).1 _ (.head _),
    fun hk => ⟨(key hk).1 _ (.head _), (key hk).1 _ (.tail _ (.head _))⟩,
    fun {s c tps Fs} hk hF F hm => (key hk).1 F ?_⟩, fun hk => (key hk).2 _ _ rfl⟩
  have hF' := hF
  unfold ctorTys at hF'
  split at hF'
  · rename_i hc _
    obtain ⟨hm1, _, _, he⟩ := Inox.Simplified.lookup_ctor_mem hc
    rw [he] at hm1
    simp only [partTys, List.mem_flatMap]
    exact ⟨_, hm1, by simp only [hF, Option.map_some, Option.getD_some]; exact hm⟩
  · cases hF'

/-- The type that `rankTypes` starts from is among those that it collects, which are ranked. -/
theorem rankTypes_ok {P : Program} {k n : Nat} {T : Ty} {L : List (Nat × Ty)}
    (h : rankTypes P k n T = some L) : (n, T) ∈ L ∧ Ranked P fun n T => (n, T) ∈ L := by
  simp only [rankTypes] at h
  split at h
  · next hk => cases h; exact ⟨hk.1, ranked_of_ok hk.2⟩
  · cases h

/-- The sort `s` has no invariant, and the fields of its constructors have no refinement. -/
def plainSort (P : Program) (s : Id) : Bool :=
  ((pCs P).all fun | .Constructor _ s' fs => s' != s || Quotient.simpleA (param_types fs)) &&
    match lookup_sort (pSs P) s with
    | .Ok (.Sort _ _ inv _) => inv.isNone
    | _ => false

/-- The datatypes among the ranked types `L` are of sorts of `plainSort`. -/
def plainTypes (P : Program) (L : List (Nat × Ty)) : Bool :=
  L.all fun
    | (_, .ADTType s _) => plainSort P s
    | _ => true

/-- What `semantics.md` checks of the parts of the values that it admits is what Inox checks of them
beyond their types, but for function values and for the invariants and the refinements of data. -/
theorem ask_typed_of_admitted {O : Oracle} {P : Program} {T : Ty} {v : Value}
    (hS : ∀ s tps, T = .ADTType s tps → plainSort P s = true)
    (hF : ∀ Ts U, T ≠ .FunctionType Ts U) (h : Ask.admitted O P T v) : Ask.typed O P T v := by
  cases T with
  | FunctionType Ts U => exact absurd rfl (hF Ts U)
  | SetType T => cases v <;> exact h
  | MapType K V => cases v <;> exact h
  | BagType T => cases v <;> first | exact h.2 | trivial
  | ADTType s tps =>
    cases v with
    | ADTV c t xs =>
      intro c' fs n tparams inv eqf hc hs
      have := hS s tps rfl
      simp only [plainSort, hs, Bool.and_eq_true, List.all_eq_true, Option.isNone_iff_eq_none] at this
      obtain ⟨h1, rfl⟩ := this
      refine ⟨.inl ?_, fun f hf => by cases hf⟩
      have := h1 _ (Inox.Simplified.lookup_ctor_mem hc).1
      simpa using this
    | _ => trivial
  | _ => cases v <;> trivial

/-- Inox gives the values of type-checked closures that the semantics admits their type, where
functions are partial and finitely many types are reached from the type (`rankTypes`), whose data has
no invariants and refinements: if the values that Inox gives the types of the parameters of the
function values are again values of type-checked closures, and the function values are congruent. -/
theorem typed_of_tcad {O : Oracle} {P : Program} [EvalAdmits (.admitted O P) P] (hO : O.Sound)
    (hT : O.Answered) (hP : Inox.Typing.PartialFns P)
    (hC : ∀ qa, CollsOk (.admitted O P) (O.withAnswers qa) P) {k n : Nat} {T : Ty}
    {L : List (Nat × Ty)} (hr : rankTypes P k n T = some L) (hS : plainTypes P L = true)
    (hargs : ∀ n Ts U, (n, .FunctionType Ts U) ∈ L → ∀ qa, O.ConsistentC qa → ∀ vs,
      qa (.have_types P (.Env [] []) vs Ts) = true → TCVLA (.admitted O P) P Ts vs)
    (hcg : ∀ n Ts U f, (n, .FunctionType Ts U) ∈ L → TCAd O P (.FunctionType Ts U) f →
      O.DetC QEquiv.SQ (.congruent P f) true) {v : Value} (h : TCAd O P T v) (hE : erase T = T) :
    O.DetC QEquiv.SQ (.has_type P (.Env [] []) v T) true := by
  obtain ⟨hm, hR⟩ := rankTypes_ok hr
  refine typed_of_ranked hO hT hC hR (fun Ts U f h => tcva_ask h) (fun n T v hk _ ha hF =>
    ask_typed_of_admitted (fun s tps e => ?_) hF ha) hargs
    (fun n Ts U f hk h => ⟨?_, hcg n Ts U f hk h⟩) n hm h hE
  · subst e; exact List.all_eq_true.mp hS _ hk
  · obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
    simp only [Inox.Typing.PartialFns] at hP
    subst hP
    exact hT.step fun qa _ => by simp only [Oracle.rhsWith]

end Inox.Joined
