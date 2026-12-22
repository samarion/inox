/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.PropKinds

/-!
# The definitions of the query of whether two function values differ

Where the input says that two function values differ, the query has a variable `d` of its own,
defined as whether they differ at arguments `ws`: `d = ¬(a(ws) = b(ws))`. The arguments are
variables of the input extended by arguments where the two function values differ
(`Inox/Joined/DiffCheck.lean`), whose constraint `¬(f(ws) = g(ws))` entails `¬(a(ws) = b(ws))`.
The check (`witDefOk`) takes such a definition where a constraint of the input entails
`¬(a(ws) = b(ws))`, and the value of `d` is `true`.
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false

open Inox.Semantics Inox.Bridge Inox.Lowered

/-- The names of a list of variables. -/
def varIdsE : List Expr → Option (List Id)
  | [] => some []
  | .Variable x :: es => (varIdsE es).map (x :: ·)
  | _ => none

theorem varIdsE_eq {es : List Expr} : ∀ {ws : List Id}, varIdsE es = some ws →
    es = ws.map .Variable := by
  induction es with
  | nil => intro ws h; simp only [varIdsE, Option.some.injEq] at h; subst h; rfl
  | cons e es ih =>
    intro ws h
    cases e <;> simp only [varIdsE, reduceCtorEq, Option.map_eq_some_iff] at h
    obtain ⟨ws', h1, rfl⟩ := h
    rw [ih h1]; rfl

/-- The parts `(d, a, b, ws)` of a definition `d = ¬(a(ws) = b(ws))`. -/
def witDefParts : Expr → Option (Id × Id × Id × List Id)
  | .Equals (.Variable d) (.Not (.Equals (.Application (.Variable a) as)
      (.Application (.Variable b) bs))) =>
    match varIdsE as, varIdsE bs with
    | some ws, some ws' => if ws = ws' then some (d, a, b, ws) else none
    | _, _ => none
  | _ => none

/-- The applications of `a` and `b` at the variables `ws`, compared. -/
def witNe (a b : Id) (ws : List Id) : Expr :=
  .Not (.Equals (.Application (.Variable a) (ws.map .Variable))
    (.Application (.Variable b) (ws.map .Variable)))

theorem witDefParts_spec {q : Expr} {d a b : Id} {ws : List Id}
    (h : witDefParts q = some (d, a, b, ws)) : q = .Equals (.Variable d) (witNe a b ws) := by
  unfold witDefParts at h
  split at h
  · next d0 a0 as b0 bs =>
    split at h
    · next ws0 ws1 h1 h2 =>
      split at h
      · next he =>
        subst he
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        rw [varIdsE_eq h1, varIdsE_eq h2]; rfl
      · cases h
    · cases h
  · cases h

/-- The Booleans of a list of literals. -/
def boolLits : List Expr → Option (List Bool)
  | [] => some []
  | .BooleanLiteral b :: es => (boolLits es).map (b :: ·)
  | _ => none

theorem boolLits_eq {es : List Expr} : ∀ {cs : List Bool}, boolLits es = some cs →
    es = cs.map .BooleanLiteral := by
  induction es with
  | nil => intro cs h; simp only [boolLits, Option.some.injEq] at h; subst h; rfl
  | cons e es ih =>
    intro cs h
    cases e <;> simp only [boolLits, reduceCtorEq, Option.map_eq_some_iff] at h
    obtain ⟨cs', h1, rfl⟩ := h
    rw [ih h1]; rfl

/-- The applications of variables at Boolean literals that the evaluation of `e` evaluates,
where it has a value: those of its equalities. -/
def appsE : Expr → List (Id × List Bool)
  | .Equals a b => appsE a ++ appsE b
  | .Application (.Variable f) es => match boolLits es with
    | some cs => [(f, cs)]
    | none => []
  | _ => []

/-- The pairs of variables of function values that differ where `e` holds: those of the
conjuncts `¬(f = g)`. -/
def neqT : Expr → List (Id × Id)
  | .PropAnd es => es.attach.flatMap fun ⟨e, _⟩ => neqT e
  | .PropNot (.ExtEquals (.Variable f) (.Variable g)) => [(f, g)]
  | _ => []

/-- The input says that the function values of `f` and `g` differ. -/
def neqIn (R : InputRead) (f g : Id) : Bool :=
  R.query.any fun q => (neqT q).any fun p => p == (f, g) || p == (g, f)

/-- The variables of a definition of whether two function values differ. -/
def witDefVars (q : Expr) : List Id :=
  match witDefParts q with
  | some (d, _, _, ws) => d :: ws
  | none => []

/-- A definition `d = ¬(a(ws) = b(ws))` of the query that the values of the query that the
theorem gives `d` make true: `d` is a Boolean variable of the query that is matched with no
variable of the input, nor a witness of quantifiers, and not a literal of the query, and `hold`
says that `¬(a(ws) = b(ws))` holds, as some constraint of the input entails it. The value of `d` is
then `true`. Where the input says that two function values differ, the arguments `ws` are
variables of the input extended by them (`Inox/Joined/DiffCheck.lean`). -/
def witDefOk (L : Link) (W Γt : List (Id × Ty)) (Qt : List Expr) (hold : Expr → Bool)
    (q' : Expr) : Bool :=
  match witDefParts q' with
  | some (d, a, b, ws) =>
    L.pre d == none && (W.lookup d).isNone && (Γt.lookup d matches some .BooleanType) &&
      Qt.all (fun q => match q with
        | .Variable z | .Not (.Variable z) => z != d
        | _ => true) &&
      hold (witNe a b ws)
  | none => false

/-- The definition `q` that the check takes defines `d`. -/
def witDefines (L : Link) (W Γt : List (Id × Ty)) (Qt : List Expr) (hold : Expr → Bool) (d : Id)
    (q : Expr) : Bool :=
  witDefOk L W Γt Qt hold q && match witDefParts q with
    | some (d', _, _, _) => d' == d
    | none => false

/-- The definition `q` that the check takes defines `d` as whether `a` and `b`, in either order,
differ at `ws`. -/
def witDefinesAt (L : Link) (W Γt : List (Id × Ty)) (Qt : List Expr) (hold : Expr → Bool)
    (a b d : Id) (ws : List Id) (q : Expr) : Bool :=
  witDefOk L W Γt Qt hold q && match witDefParts q with
    | some (d', a', b', ws') => d' == d && ws' == ws &&
      ((a' == a && b' == b) || (a' == b && b' == a))
    | none => false

end Inox.Joined

