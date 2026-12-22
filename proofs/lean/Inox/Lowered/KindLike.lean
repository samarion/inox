/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.TypingOf

/-!
# Kinds up to the graphs of their function values

A kind `.fn h n` of function values names the graph `h` that applies them. The link picks a graph
for each function variable of the input, while a type has one typing symbol in the query, which
holds of the values of all the variables of that type.

- `LK.like`: the kinds are the same up to these graphs.
- `LK.noFn`: the kind has no function values that are lowered to closures. It is then the only
  one like it (`like_eq`).
- `TypingAt`: the typing of a lowered value (`TypingOf`) at one of the kinds like `k`, which is
  the typing at `k` where that has no function values (`typingAt_iff`).
-/

namespace Inox.Lowered

open Inox.Semantics

mutual
/-- The kinds `k` and `k'` are the same up to the graphs that apply their function values. -/
def LK.like : LK → LK → Bool
  | .fn _ n, .fn _ n' => n == n'
  | .tuple ks, .tuple ks' => LK.likes ks ks'
  | .tupd c ks, .tupd c' ks' => c == c' && LK.likes ks ks'
  | k, k' => k.eqB k'
/-- `LK.like` of the kinds of each component. -/
def LK.likes : List LK → List LK → Bool
  | [], [] => true
  | k :: ks, k' :: ks' => LK.like k k' && LK.likes ks ks'
  | _, _ => false
end

mutual
/-- The values of the kind `k` have no function values that are lowered to closures. -/
def LK.noFn : LK → Bool
  | .fn _ _ => false
  | .tuple ks | .tupd _ ks => LK.noFns ks
  | _ => true
/-- `LK.noFn` of each of the kinds. -/
def LK.noFns : List LK → Bool
  | [] => true
  | k :: ks => LK.noFn k && LK.noFns ks
end

mutual
theorem like_refl : ∀ k : LK, k.like k = true
  | .fn _ _ => by simp [LK.like]
  | .tuple ks => by simp only [LK.like]; exact likes_refl ks
  | .tupd c ks => by simp only [LK.like, beq_self_eq_true, Bool.true_and]; exact likes_refl ks
  | .int | .prim | .any | .data _ | .code _ | .wrap _ | .bool | .set _ | .map _ _ | .mset _
  | .mmap _ _ | .bv _ _ | .char | .real | .unit | .sbv _ | .fp _ _ | .rm | .str => by
    simp [LK.like, LK.eqB]
theorem likes_refl : ∀ ks : List LK, LK.likes ks ks = true
  | [] => rfl
  | k :: ks => by simp only [LK.likes, like_refl k, likes_refl ks, Bool.and_self]
end

mutual
/-- A kind without function values is the only one like it. -/
theorem like_eq : ∀ {k k' : LK}, k.noFn = true → k.like k' = true → k' = k
  | .fn _ _, _, h, _ => by simp [LK.noFn] at h
  | .tuple ks, .tuple ks', h, e => by
    simp only [LK.noFn] at h
    simp only [LK.like] at e
    rw [likes_eq h e]
  | .tupd c ks, k', h, e => by
    simp only [LK.noFn] at h
    cases k' <;> simp [LK.like, LK.eqB] at e
    obtain ⟨rfl, e⟩ := e
    rw [likes_eq h e]
  | .tuple _, .tupd _ _, _, e | .tuple _, .int, _, e | .tuple _, .prim, _, e | .tuple _, .any, _, e | .tuple _, .data _, _, e
  | .tuple _, .code _, _, e | .tuple _, .wrap _, _, e | .tuple _, .bool, _, e
  | .tuple _, .set _, _, e | .tuple _, .map _ _, _, e | .tuple _, .mset _, _, e
  | .tuple _, .mmap _ _, _, e | .tuple _, .bv _ _, _, e | .tuple _, .char, _, e
  | .tuple _, .real, _, e | .tuple _, .unit, _, e | .tuple _, .sbv _, _, e
  | .tuple _, .fn _ _, _, e | .tuple _, .fp _ _, _, e | .tuple _, .rm, _, e
  | .tuple _, .str, _, e => by simp [LK.like, LK.eqB] at e
  | .int, _, _, e | .prim, _, _, e | .any, _, _, e | .data _, _, _, e | .code _, _, _, e
  | .wrap _, _, _, e | .bool, _, _, e | .set _, _, _, e | .map _ _, _, _, e | .mset _, _, _, e
  | .mmap _ _, _, _, e | .bv _ _, _, _, e | .char, _, _, e | .real, _, _, e | .unit, _, _, e
  | .sbv _, _, _, e | .fp _ _, _, _, e | .rm, _, _, e | .str, _, _, e => by
    simp only [LK.like] at e
    exact (LK.eqB_eq _ _ e).symm
theorem likes_eq : ∀ {ks ks' : List LK}, LK.noFns ks = true → LK.likes ks ks' = true → ks' = ks
  | [], [], _, _ => rfl
  | [], _ :: _, _, e | _ :: _, [], _, e => by simp [LK.likes] at e
  | k :: ks, k' :: ks', h, e => by
    simp only [LK.noFns, Bool.and_eq_true] at h
    simp only [LK.likes, Bool.and_eq_true] at e
    rw [like_eq h.1 e.1, likes_eq h.2 e.2]
end

/-- The value `v'` of the lowered program is the lowering of a value of the type `T` in `env`, at
the kind `k` or one like it. -/
def TypingAt (O : Oracle) (P : Program) (K : Id → List Ty → Option Id) (C : Codes) (env : Env) (k : LK)
    (T : Ty) (v' : Value) : Prop :=
  ∃ k', k.like k' = true ∧ TypingOf O P K C env k' T v'

theorem typingAt_of {O : Oracle} {P : Program} {K : Id → List Ty → Option Id} {C : Codes} {env : Env}
    {k : LK} {T : Ty} {v' : Value} (h : TypingOf O P K C env k T v') :
    TypingAt O P K C env k T v' :=
  ⟨k, like_refl k, h⟩

/-- At a kind without function values, `TypingAt` is `TypingOf`. -/
theorem typingAt_iff {O : Oracle} {P : Program} {K : Id → List Ty → Option Id} {C : Codes} {env : Env}
    {k : LK} {T : Ty} {v' : Value} (hk : k.noFn = true) :
    TypingAt O P K C env k T v' ↔ TypingOf O P K C env k T v' :=
  ⟨fun ⟨_, hl, h⟩ => like_eq hk hl ▸ h, typingAt_of⟩

/-- The codes `CF T` of the function values of each type `T`, at which the typing symbol of `T` reads
them, are among the codes `C`, and those that `CT` accepts for a kind that `ok` allows for `T` are
of `CF T`. -/
structure CodesAtTy (O : Oracle) (Ps : Program) (K : Id → List Ty → Option Id) (C : Codes) (CT : DCodes)
    (CF : Ty → Codes) (ok : Ty → LK → Bool) : Prop where
  le : ∀ T, CodesLe (CF T) C
  vk : ∀ {T : Ty} {k : LK} {vars : List Binding} {v v' : Value}, ok T k = true →
    O.has_type Ps (.Env [] vars) v T = true → VK K C k v v' CT → VK K (CF T) k v v'

end Inox.Lowered
