/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Typed
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.SmtEval
import all Cpc.SmtModelDefs

@[expose] public section

/-!
# Chains of clauses that make a literal true where a blocker holds

`holdsAt C n b c` decides that the Boolean `c` is true in every model of the clauses `C` where `b`
is true, by a chain of at most `n` steps of the clauses: `b` itself, a conjunct of `b`, `true`, or
what a clause gives (`gives`): a clause that is `c`, a conjunct of it, the conclusion of an
implication whose premise holds where `b` does, the branch of a conditional whose condition does,
one side of an equality whose other side does, or the disjunct of a disjunction with `false`, as
the targets of `Enables` rules with one blocker mean (`Inox.Certify.blockClauses`).

These are the chains along which Inox's typings and blockers are defined (see
`Inox/Rules/Coverage/Typed.lean`). `holdsAt_sound` proves the check, and `Derives` is the inductive
relation of the chains, which `holdsAt` decides (`holdsAt_of_derives`) once its fuel is at least
the height of the chain.
-/

namespace Inox.Rules.Coverage

open Eo SmtEval Smtm Inox.Fresh Inox.Extend

set_option linter.internalConstructors false

/-- The term `c` is `t` or one of its subterms, through the connectives that `gives` follows. -/
def inT (c : SmtTerm) : SmtTerm → Bool
  | t@(.and x y) => decide (t = c) || inT c x || inT c y
  | t@(.imp _ y) => decide (t = c) || inT c y
  | t@(.ite _ x _) => decide (t = c) || inT c x
  | t@(.eq x y) => decide (t = c) || inT c x || inT c y
  | t@(.or x y) => decide (t = c) || inT c x || inT c y
  | t => decide (t = c)

mutual
/-- `c` is true where `b` is, by the clauses `C`, in at most `n` steps. -/
def holdsAt (C : List SmtTerm) : Nat → SmtTerm → SmtTerm → Bool
  | 0, _, _ => false
  | n + 1, b, c =>
    decide (c = .Boolean true) || decide (c = b) ||
    (match b with
      | .and x y => holdsAt C n x c || holdsAt C n y c
      | _ => false) ||
    C.any fun φ => inT c φ && gives C n b φ c

/-- Where `b` is true, the clause `φ` true makes `c` true, in at most `n` steps. -/
def gives (C : List SmtTerm) : Nat → SmtTerm → SmtTerm → SmtTerm → Bool
  | 0, _, _, _ => false
  | n + 1, b, φ, c =>
    decide (φ = c) ||
    match φ with
    | .and x y => gives C n b x c || gives C n b y c
    | .imp k ψ => inT c ψ && gives C n b ψ c && holdsAt C n b k
    | .ite k ψ _ => inT c ψ && gives C n b ψ c && holdsAt C n b k
    | .eq p ψ => (inT c ψ && gives C n b ψ c && holdsAt C n b p) ||
        (inT c p && gives C n b p c && holdsAt C n b ψ)
    | .or x y => (decide (y = .Boolean false) && gives C n b x c) ||
        (decide (x = .Boolean false) && gives C n b y c)
    | _ => false
end

/-! ## Soundness -/

theorem eval_true_eq : ∀ {M : SmtModel}, __smtx_model_eval M (.Boolean true) = .Boolean true := by
  intro M; simp [__smtx_model_eval]

theorem eval_ite_true {M : SmtModel} {k x y : SmtTerm}
    (hk : __smtx_model_eval M k = .Boolean true) :
    __smtx_model_eval M (.ite k x y) = __smtx_model_eval M x := by
  simp [__smtx_model_eval, hk, __smtx_model_eval_ite]

/-- An equality that is true, with a side that is true, has its other side true. -/
theorem eval_eq_true_left {M : SmtModel} {x y : SmtTerm}
    (h : __smtx_model_eval M (.eq x y) = .Boolean true)
    (hx : __smtx_model_eval M x = .Boolean true) :
    __smtx_model_eval M y = .Boolean true := by
  simp only [__smtx_model_eval, hx] at h
  cases hy : __smtx_model_eval M y <;> simp_all [__smtx_model_eval_eq, native_veq]

theorem eval_and_true {M : SmtModel} {a b : SmtTerm}
    (h : __smtx_model_eval M (.and a b) = .Boolean true) :
    __smtx_model_eval M a = .Boolean true ∧ __smtx_model_eval M b = .Boolean true := by
  simp only [__smtx_model_eval] at h
  cases ha : __smtx_model_eval M a <;> cases hb : __smtx_model_eval M b <;>
    simp_all [__smtx_model_eval_and, native_and]

theorem eval_or_false_right {M : SmtModel} {a : SmtTerm}
    (h : __smtx_model_eval M (.or a (.Boolean false)) = .Boolean true) :
    __smtx_model_eval M a = .Boolean true := by
  simp only [__smtx_model_eval] at h
  cases ha : __smtx_model_eval M a <;> simp_all [__smtx_model_eval_or, native_or]

theorem eval_or_false_left {M : SmtModel} {a : SmtTerm}
    (h : __smtx_model_eval M (.or (.Boolean false) a) = .Boolean true) :
    __smtx_model_eval M a = .Boolean true := by
  simp only [__smtx_model_eval] at h
  cases ha : __smtx_model_eval M a <;> simp_all [__smtx_model_eval_or, native_or]

theorem eval_imp_mp {M : SmtModel} {a b : SmtTerm}
    (himp : __smtx_model_eval M (.imp a b) = .Boolean true)
    (ha : __smtx_model_eval M a = .Boolean true) :
    __smtx_model_eval M b = .Boolean true := by
  simp only [__smtx_model_eval, ha] at himp
  cases hb : __smtx_model_eval M b <;>
    simp_all [__smtx_model_eval_imp, __smtx_model_eval_not, __smtx_model_eval_or, native_not, native_or]

theorem eval_eq_true_right {M : SmtModel} {x y : SmtTerm}
    (h : __smtx_model_eval M (.eq x y) = .Boolean true)
    (hy : __smtx_model_eval M y = .Boolean true) :
    __smtx_model_eval M x = .Boolean true :=
  Inox.eval_eq_bool h hy

mutual
theorem holdsAt_sound {M : SmtModel} {C : List SmtTerm}
    (hC : ∀ φ ∈ C, __smtx_model_eval M φ = .Boolean true) :
    ∀ (n : Nat) (b c : SmtTerm), holdsAt C n b c = true →
      __smtx_model_eval M b = .Boolean true → __smtx_model_eval M c = .Boolean true
  | 0, _, _, h, _ => by simp [holdsAt] at h
  | n + 1, b, c, h, hb => by
    unfold holdsAt at h
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true] at h
    rcases h with ((h | h) | h) | ⟨φ, hφ, _, hg⟩
    · subst h; exact eval_true_eq
    · subst h; exact hb
    · cases b with
      | and x y =>
        have hxy := eval_and_true hb
        simp only [Bool.or_eq_true] at h
        rcases h with h | h
        · exact holdsAt_sound hC n x c h hxy.1
        · exact holdsAt_sound hC n y c h hxy.2
      | _ => simp at h
    · exact gives_sound hC n b φ c hg hb (hC φ hφ)

theorem gives_sound {M : SmtModel} {C : List SmtTerm}
    (hC : ∀ φ ∈ C, __smtx_model_eval M φ = .Boolean true) :
    ∀ (n : Nat) (b φ c : SmtTerm), gives C n b φ c = true →
      __smtx_model_eval M b = .Boolean true → __smtx_model_eval M φ = .Boolean true →
        __smtx_model_eval M c = .Boolean true
  | 0, _, _, _, h, _, _ => by simp [gives] at h
  | n + 1, b, φ, c, h, hb, hφ => by
    simp only [gives, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | h
    · exact hφ
    split at h
    · next x y =>
      have hxy := eval_and_true hφ
      simp only [Bool.or_eq_true] at h
      rcases h with h | h
      · exact gives_sound hC n b x c h hb hxy.1
      · exact gives_sound hC n b y c h hb hxy.2
    · next k ψ =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨_, hg⟩, hk⟩ := h
      exact gives_sound hC n b ψ c hg hb
        (eval_imp_mp hφ (holdsAt_sound hC n b k hk hb))
    · next k ψ χ =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨_, hg⟩, hk⟩ := h
      have hk := holdsAt_sound hC n b k hk hb
      exact gives_sound hC n b ψ c hg hb (by rw [← eval_ite_true (y := χ) hk]; exact hφ)
    · next p ψ =>
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨⟨_, hg⟩, hp⟩ | ⟨⟨_, hg⟩, hψ⟩
      · exact gives_sound hC n b ψ c hg hb (eval_eq_true_left hφ (holdsAt_sound hC n b p hp hb))
      · exact gives_sound hC n b p c hg hb (eval_eq_true_right hφ (holdsAt_sound hC n b ψ hψ hb))
    · next x y =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨rfl, hg⟩ | ⟨rfl, hg⟩
      · exact gives_sound hC n b x c hg hb (eval_or_false_right hφ)
      · exact gives_sound hC n b y c hg hb (eval_or_false_left hφ)
    · cases h
end

/-! ## Completeness -/

mutual
/-- The chains that `holdsAt` follows, of height at most `n`: `c` is true where `b` is. -/
inductive Derives (C : List SmtTerm) : Nat → SmtTerm → SmtTerm → Prop
  | tru {n : Nat} {b : SmtTerm} : Derives C (n + 1) b (.Boolean true)
  | refl {n : Nat} {b : SmtTerm} : Derives C (n + 1) b b
  | andL {n : Nat} {x y c : SmtTerm} : Derives C n x c → Derives C (n + 1) (.and x y) c
  | andR {n : Nat} {x y c : SmtTerm} : Derives C n y c → Derives C (n + 1) (.and x y) c
  | clause {n : Nat} {b φ c : SmtTerm} : φ ∈ C → Yields C n b φ c → Derives C (n + 1) b c

/-- The steps that `gives` follows: where `b` is true, the clause `φ` makes `c` true. -/
inductive Yields (C : List SmtTerm) : Nat → SmtTerm → SmtTerm → SmtTerm → Prop
  | self {n : Nat} {b c : SmtTerm} : Yields C (n + 1) b c c
  | andL {n : Nat} {b x y c : SmtTerm} : Yields C n b x c → Yields C (n + 1) b (.and x y) c
  | andR {n : Nat} {b x y c : SmtTerm} : Yields C n b y c → Yields C (n + 1) b (.and x y) c
  | imp {n : Nat} {b k ψ c : SmtTerm} : Yields C n b ψ c → Derives C n b k →
      Yields C (n + 1) b (.imp k ψ) c
  | ite {n : Nat} {b k ψ χ c : SmtTerm} : Yields C n b ψ c → Derives C n b k →
      Yields C (n + 1) b (.ite k ψ χ) c
  | eqL {n : Nat} {b p ψ c : SmtTerm} : Yields C n b ψ c → Derives C n b p →
      Yields C (n + 1) b (.eq p ψ) c
  | eqR {n : Nat} {b p ψ c : SmtTerm} : Yields C n b p c → Derives C n b ψ →
      Yields C (n + 1) b (.eq p ψ) c
  | orF {n : Nat} {b x c : SmtTerm} : Yields C n b x c → Yields C (n + 1) b (.or x (.Boolean false)) c
end

theorem inT_self (c : SmtTerm) : inT c c = true := by
  cases c <;> simp [inT]

theorem inT_of_yields {C : List SmtTerm} :
    ∀ {n : Nat} {b φ c : SmtTerm}, Yields C n b φ c → inT c φ = true
  | _, _, _, _, .self => inT_self _
  | _, _, _, _, .andL h => by simp [inT, inT_of_yields h]
  | _, _, _, _, .andR h => by simp [inT, inT_of_yields h]
  | _, _, _, _, .imp h _ => by simp [inT, inT_of_yields h]
  | _, _, _, _, .ite h _ => by simp [inT, inT_of_yields h]
  | _, _, _, _, .eqL h _ => by simp [inT, inT_of_yields h]
  | _, _, _, _, .eqR h _ => by simp [inT, inT_of_yields h]
  | _, _, _, _, .orF h => by simp [inT, inT_of_yields h]

mutual
theorem holdsAt_of_derives {C : List SmtTerm} :
    ∀ {n : Nat} {b c : SmtTerm}, Derives C n b c → holdsAt C n b c = true
  | _, _, _, .tru => by simp [holdsAt]
  | _, _, _, .refl => by simp [holdsAt]
  | _, _, _, .andL h => by simp [holdsAt, holdsAt_of_derives h]
  | _, _, _, .andR h => by simp [holdsAt, holdsAt_of_derives h]
  | _, _, _, .clause (φ := φ) hφ h => by
    unfold holdsAt
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
    exact .inr ⟨φ, hφ, inT_of_yields h, gives_of_yields h⟩

theorem gives_of_yields {C : List SmtTerm} :
    ∀ {n : Nat} {b φ c : SmtTerm}, Yields C n b φ c → gives C n b φ c = true
  | _, _, _, _, .self => by simp [gives]
  | _, _, _, _, .andL h => by simp [gives, gives_of_yields h]
  | _, _, _, _, .andR h => by simp [gives, gives_of_yields h]
  | _, _, _, _, .imp h hk => by
    simp [gives, gives_of_yields h, holdsAt_of_derives hk, inT_of_yields h]
  | _, _, _, _, .ite h hk => by
    simp [gives, gives_of_yields h, holdsAt_of_derives hk, inT_of_yields h]
  | _, _, _, _, .eqL h hk => by
    simp [gives, gives_of_yields h, holdsAt_of_derives hk, inT_of_yields h]
  | _, _, _, _, .eqR h hk => by
    simp [gives, gives_of_yields h, holdsAt_of_derives hk, inT_of_yields h]
  | _, _, _, _, .orF h => by simp [gives, gives_of_yields h]
end

mutual
/-- A chain of height `n` is one of every larger height. -/
theorem Derives.mono {C : List SmtTerm} :
    ∀ {n : Nat} {b c : SmtTerm}, Derives C n b c → Derives C (n + 1) b c
  | _, _, _, .tru => .tru
  | _, _, _, .refl => .refl
  | _, _, _, .andL h => .andL h.mono
  | _, _, _, .andR h => .andR h.mono
  | _, _, _, .clause hφ h => .clause hφ h.mono

theorem Yields.mono {C : List SmtTerm} :
    ∀ {n : Nat} {b φ c : SmtTerm}, Yields C n b φ c → Yields C (n + 1) b φ c
  | _, _, _, _, .self => .self
  | _, _, _, _, .andL h => .andL h.mono
  | _, _, _, _, .andR h => .andR h.mono
  | _, _, _, _, .imp h hk => .imp h.mono hk.mono
  | _, _, _, _, .ite h hk => .ite h.mono hk.mono
  | _, _, _, _, .eqL h hk => .eqL h.mono hk.mono
  | _, _, _, _, .eqR h hk => .eqR h.mono hk.mono
  | _, _, _, _, .orF h => .orF h.mono
end

theorem Derives.le {C : List SmtTerm} {n m : Nat} {b c : SmtTerm} (h : Derives C n b c)
    (hle : n ≤ m) : Derives C m b c := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ih.mono

/-! ## Facts -/

/-- The fuel of the chains of the facts: deeper than the nesting of the typings that Inox unrolls. -/
def hornFuel : Nat := 16

/-- The fact `(=> b φ)` holds in the models of `C`: `φ`, or `c` when `φ` is `(= c true)`, holds
where `b` does (`holdsAt`). -/
def hornFact (C : List SmtTerm) : SmtTerm → Bool
  | .imp b φ => decide (__smtx_typeof b = .Bool) && decide (__smtx_typeof φ = .Bool) &&
      (holdsAt C hornFuel b φ || match φ with
        | .eq c (.Boolean true) => holdsAt C hornFuel b c
        | _ => false)
  | _ => false

theorem eval_eq_true_of {M : SmtModel} {c : SmtTerm} (h : __smtx_model_eval M c = .Boolean true) :
    __smtx_model_eval M (.eq c (.Boolean true)) = .Boolean true := by
  simp [__smtx_model_eval, h, __smtx_model_eval_eq, native_veq]

theorem hornFact_sound (hty : LogosTyping) {M : SmtModel} (hwf : model_wf M) {C : List SmtTerm}
    (hC : ∀ φ ∈ C, __smtx_model_eval M φ = .Boolean true) {t : SmtTerm}
    (h : hornFact C t = true) : __smtx_model_eval M t = .Boolean true := by
  cases t with
  | imp b φ =>
    simp only [hornFact, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    obtain ⟨⟨hb, hφ⟩, h⟩ := h
    obtain ⟨vb, hvb⟩ := eval_bool hty hwf hb
    cases vb with
    | false =>
      obtain ⟨vφ, hvφ⟩ := eval_bool hty hwf hφ
      simp only [__smtx_model_eval, hvb, hvφ, __smtx_model_eval_imp, __smtx_model_eval_not,
        __smtx_model_eval_or, native_not, native_or]
      cases vφ <;> rfl
    | true =>
      have hgoal : __smtx_model_eval M φ = .Boolean true := by
        rcases h with h | h
        · exact holdsAt_sound hC _ _ _ h hvb
        · split at h
          · next c => exact eval_eq_true_of (holdsAt_sound hC _ _ _ h hvb)
          · cases h
      simp only [__smtx_model_eval, hvb, hgoal, __smtx_model_eval_imp, __smtx_model_eval_not,
        __smtx_model_eval_or, native_not, native_or]
      rfl
  | _ => simp [hornFact] at h

/-- The facts that follow from the clauses of `Inox.Rules.clausesIT` along chains (`hornFact`). -/
def hornIT (r : TermSteps) (Rf : List Inox.Bridge.Refinement) (typed : Bool) (X : List SmtTerm) (t : Term) :
    Bool :=
  hornFact (Inox.Rules.clausesOfIT r Rf typed X) (__eo_to_smt t)

/-- A fact that `hornIT` accepts holds in the models where the clauses of `clausesOfIT` do, as
`Inox.Rules.holds_clausesIT` asks of the facts that `clausesIT` accepts. -/
theorem holds_hornIT (hty : LogosTyping) {Good : SmtModel → Prop} {r : TermSteps}
    {Rf : List Inox.Bridge.Refinement} {typed : Bool} {X : List SmtTerm} {t : Term}
    (ht : hornIT r Rf typed X t = true) {assums : List Term}
    (hC : ∀ M, Good M → Satisfies M assums → ∀ c ∈ Inox.Rules.clausesOfIT r Rf typed X,
      __smtx_model_eval M c = SmtValue.Boolean true) :
    Holds Good assums t := fun M hM hsat =>
  hornFact_sound hty hsat.1 (hC M hM hsat) ht

end Inox.Rules.Coverage
