/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Quotient.ValueEq
import Inox.Mathlib.Forall2

/-!
# What the solver assumes of a program with quotients

`semantics.md` ("The solver assumes more of a program with quotients") states it in words: the
equivalence of each quotient gives a Boolean on all representations of its type and is
reflexive, symmetric and transitive, and the functions of the program give equal results on equal
values, though they may read their representations. `QuotientLaws O P` states it of the oracle
`O` and the program `P`:

- `laws`: the laws of `Inox/Quotient/ValueEq.lean` on the representations of the values of the
  quotients (`TypedRep`): the representations `x` of the values `abs(x)` that have the type of
  the quotient, at the type arguments `tps` that they hold, in some environment;
- `congr`: a call of a function of the program, on arguments equal to those of another call,
  has a result equal to that of the other call, or the same failure. Invariants are functions of
  the program, so they are congruent too.

A program without quotients satisfies the laws whatever its representations
(`laws_of_noEq`), so the assumption is only needed of programs with quotients
(`HasQuotients`). Under the laws, the equality of the values of a shape is an equivalence
(`veq_refl`, `veq_symm`, `veq_trans` of `Inox/Quotient/ValueEq.lean`), and the representations
of `TypedRep` are those of the values of the quotients' types.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge

/-- The program has a quotient: a constructor of a sort with an equivalence. -/
def HasQuotients (P : Program) : Prop := ∃ c f, sort_equality P c = some f

/-- `x` is the representation of a value `abs(x)` of a quotient of equivalence `f`, which holds the
type arguments `tps`, and has the type of its sort in some environment. -/
def TypedRep (O : Oracle) (P : Program) (f : Id) (tps : List Ty) (x : Value) : Prop :=
  ∃ c env s args, sort_equality P c = some f ∧ O.has_type P env (.ADTV c tps [x]) (.ADTType s args)

/-- Two values that are the same, or equal with enough fuel. -/
def EqV (O : Oracle) (P : Program) (v w : Value) : Prop := v = w ∨ Veq O P v w true

/-- The calls of the functions of the program on equal arguments have equal results, and fail
alike: a call that gets stuck on some arguments gets stuck on equal ones, and one that has a
value has an equal value on equal ones. -/
def Congruent (O : Oracle) (P : Program) : Prop :=
  ∀ (f : Id) (tps : List Ty) (tenv : List TypeBinding) (vs ws : List Value),
    List.Forall₂ (EqV O P) vs ws →
      (∀ n v, call O P false n f tps tenv vs = .Ok v →
        ∃ m w, call O P false m f tps tenv ws = .Ok w ∧ EqV O P v w) ∧
      (∀ n, call O P false n f tps tenv vs = .Stuck → ∃ m, call O P false m f tps tenv ws = .Stuck)

/-- What the solver assumes of a program with quotients: their equivalences are equivalences on
the representations of the values of their types, and the functions of the program respect
them. -/
structure QuotientLaws (O : Oracle) (P : Program) : Prop where
  laws : Laws O P (TypedRep O P)
  congr : Congruent O P

/-- A program without quotients satisfies the laws, on any representations. -/
theorem laws_of_noEq {O : Oracle} {P : Program} {Rep : Id → List Ty → Value → Prop}
    (h : ¬ HasQuotients P) : Laws O P Rep where
  total c f _ _ _ hc := absurd ⟨c, f, hc⟩ h
  refl c f _ _ hc := absurd ⟨c, f, hc⟩ h
  symm c f _ _ _ _ hc := absurd ⟨c, f, hc⟩ h
  trans c f _ _ _ _ _ _ hc := absurd ⟨c, f, hc⟩ h

/-- Laws on a set of representations hold on its subsets. -/
theorem Laws.mono {O : Oracle} {P : Program} {Rep Rep' : Id → List Ty → Value → Prop}
    (h : Laws O P Rep) (hR : ∀ f tps x, Rep' f tps x → Rep f tps x) : Laws O P Rep' where
  total c f tps x y hc hx hy := h.total c f tps x y hc (hR _ _ _ hx) (hR _ _ _ hy)
  refl c f tps x hc hx := h.refl c f tps x hc (hR _ _ _ hx)
  symm c f tps x y n hc hx hy := h.symm c f tps x y n hc (hR _ _ _ hx) (hR _ _ _ hy)
  trans c f tps x y z n n' hc hx hy hz :=
    h.trans c f tps x y z n n' hc (hR _ _ _ hx) (hR _ _ _ hy) (hR _ _ _ hz)

/-- `EqV` is an equivalence on the values of a shape whose quotient values are typed. -/
theorem eqV_trans {O : Oracle} {P : Program} {F : Id → List Ty → Option (List Shape)} {T : Shape}
    (hO : O.Sound) (hL : QuotientLaws O P) {a b c : Value}
    (ha : HasS O P F (TypedRep O P) T a) (hb : HasS O P F (TypedRep O P) T b)
    (hc : HasS O P F (TypedRep O P) T c) (hab : EqV O P a b) (hbc : EqV O P b c) : EqV O P a c := by
  rcases hab with rfl | hab
  · exact hbc
  rcases hbc with rfl | hbc
  · exact .inr hab
  · exact .inr (veq_trans hO hL.laws ha hb hc hab hbc)

end Inox.Quotient
