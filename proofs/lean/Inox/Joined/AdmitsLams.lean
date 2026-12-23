/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lams
import Inox.Joined.Names

/-!
# The closures that the oracle admits

The proofs that the input linked with the query has no solution type the closures of the lambdas
of the link (`Link.lamsOf`), which `lamsInCheck` checks are lambdas of the input
(`InputRead.lams`). They need of the oracle only that it admit those closures
(`Oracle.AdmitsLams`), which an oracle that admits every closure does
(`Oracle.TypingWF.admitsLams`).
-/

namespace Inox.Joined

open Inox.Semantics

/-- The variables that the lambda `ps b` captures are those of `Γ`, and `vs` gives them integers
where `Γ` gives them the type of integers, and function values that Inox types at their types
otherwise. -/
def CapsTyped (O : Oracle) (P : Program) (Γ : List (Id × Ty)) (ps : List Param) (b : Expr)
    (vs : List Binding) : Prop :=
  ∀ x, occurs_free x (.Lambda ps b) = true → ∃ T w, (x, T) ∈ Γ ∧ lookup_var vs x = .Ok w ∧
    ((T = .IntegerType ∧ ∃ i, w = .IntV i) ∨
      ((∃ As B, T = .FunctionType As B) ∧ ∀ E, O.has_type P (.Env [] E) w (erase T) = true))

/-- The oracle admits in `P` the closures of the lambdas `lams` (`Lambda ps b`) that the proofs
build: those of parameters of integers and Booleans whose captured variables are those of some
`Γ`, with integers as values where `Γ` gives them the type of integers, and function values that
Inox types at their types otherwise (`CapsTyped`), wherever such a closure is admissible at a type
of function values `Ts → U` with the types of its parameters, and Inox types its applications
(`function_has_type`, `function_terminates`) in every environment without types. An oracle that
admits every closure does (`Oracle.TypingWF.admitsLams`); an oracle that admits fewer closures, as
that of an encoded program, needs it of the lambdas of the input (`InputRead.lams`). -/
def _root_.Inox.Semantics.Oracle.AdmitsLams (O : Oracle) (P : Program)
    (lams : List (List Param × Expr)) : Prop :=
  ∀ ps b, (ps, b) ∈ lams → ∀ (Γ : List (Id × Ty)) (vs : List Binding) (Ts : List Ty) (U : Ty),
    (∀ T ∈ param_types ps, intOrBool T = true) → CapsTyped O P Γ ps b vs →
    erase_all (param_types ps) = erase_all Ts →
    admissible O P (.FunctionType Ts U) (.ClosureV ps b (.Env [] vs)) = true →
    (∀ E, O.function_has_type P (.Env [] E) (.ClosureV ps b (.Env [] vs)) (erase_all Ts)
      (erase U) = true) →
    (∀ E, O.function_terminates P (.Env [] E) (.ClosureV ps b (.Env [] vs)) (erase_all Ts) = true) →
    admitted O P (.FunctionType Ts U) (.ClosureV ps b (.Env [] vs)) = true

/-- An oracle that admits every closure admits those of any lambdas. -/
theorem _root_.Inox.Semantics.Oracle.TypingWF.admitsLams {O : Oracle} {P : Program} (hT : O.TypingWF P)
    (lams : List (List Param × Expr)) : O.AdmitsLams P lams :=
  fun _ _ _ _ _ _ _ _ _ _ hA _ _ => by rw [hT.admitted]; exact hA

theorem _root_.Inox.Semantics.Oracle.AdmitsLams.mono {O : Oracle} {P : Program}
    {lams lams' : List (List Param × Expr)} (h : O.AdmitsLams P lams')
    (hs : ∀ l ∈ lams, l ∈ lams') : O.AdmitsLams P lams :=
  fun ps b hm => h ps b (hs _ hm)

/-- The lambdas of the link (`lm`, `lc`): the lambdas whose closures the proofs type
(`Oracle.AdmitsLams`). -/
def Link.lamsOf (L : Link) : List (List Param × Expr) :=
  (L.lm ++ L.lc).map fun (_, ps, b, _) => (ps, b)

theorem Link.mem_lamsOf {L : Link} {c : Id} {ps : List Param} {b : Expr} {h : Id}
    (hm : (c, ps, b, h) ∈ L.lm ∨ (c, ps, b, h) ∈ L.lc) : (ps, b) ∈ L.lamsOf :=
  List.mem_map.mpr ⟨_, List.mem_append.mpr hm, rfl⟩

/-- Whether the lambda `ps b` is one of `l`. -/
def lamIn (l : List (List Param × Expr)) (ps : List Param) (b : Expr) : Bool :=
  l.any fun (qs, c) => Inox.Lowered.paramsEq 1000 qs ps && Inox.Lowered.exprEq 1000 c b

theorem mem_of_lamIn {l : List (List Param × Expr)} {ps : List Param} {b : Expr}
    (h : lamIn l ps b = true) : (ps, b) ∈ l := by
  obtain ⟨⟨qs, c⟩, hm, he⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at he
  rw [← Inox.Lowered.paramsEq_eq he.1, ← Inox.Lowered.exprEq_eq _ _ _ he.2]
  exact hm

/-- The lambdas of the input that don't depend on its interpretations: those of its functions,
of the fields of its constructors, of the types of its variables, and of its constraints, before
and after their simplifications. -/
def InputRead.srcLams (R : InputRead) : List (List Param × Expr) :=
  R.funs.flatMap Inox.Lams.funLams ++ R.ctors.flatMap Inox.Lams.ctorLams ++
    Inox.Lams.tysLams (R.vars.map Prod.snd) ++ Inox.Lams.exprsLams R.query ++
    Inox.Lams.exprsLams R.final

/-- The lambdas of the input (see `Inox/Lams.lean`): those of `srcLams`, and of the
interpretations of its uninterpreted functions. -/
def InputRead.lams (R : InputRead) : List (List Param × Expr) :=
  R.srcLams ++ R.interps.flatMap Inox.Lams.interpLams

/-- The lambdas of the input hold the lambdas of the parameters and bodies of each of them. -/
theorem InputRead.lams_closed (R : InputRead) : Inox.Lams.LamsClosed R.lams :=
  Inox.Lams.lamsClosed_append (Inox.Lams.lamsClosed_append (Inox.Lams.lamsClosed_append
    (Inox.Lams.lamsClosed_append (Inox.Lams.lamsClosed_append
      (Inox.Lams.lamsClosed_flatMap Inox.Lams.funLams_closed _)
      (Inox.Lams.lamsClosed_flatMap Inox.Lams.ctorLams_closed _)) (Inox.Lams.tysLams_closed _))
      (Inox.Lams.exprsLams_closed _)) (Inox.Lams.exprsLams_closed _))
    (Inox.Lams.lamsClosed_flatMap Inox.Lams.interpLams_closed _)

theorem InputRead.srcLams_sub (R : InputRead) : ∀ x ∈ R.srcLams, x ∈ R.lams :=
  fun _ h => List.mem_append_left _ h

/-- The lambdas of the link are lambdas of the input. -/
def lamsInCheck (R : InputRead) (L : Link) : Bool :=
  L.lamsOf.all fun (ps, b) => lamIn R.srcLams ps b

theorem lamsOf_sub {R : InputRead} {L : Link} (h : lamsInCheck R L = true) :
    ∀ x ∈ L.lamsOf, x ∈ R.lams := fun ⟨_, _⟩ hx =>
  R.srcLams_sub _ (mem_of_lamIn (List.all_eq_true.mp h _ hx))

theorem srcLams_interps (R : InputRead) (is : List Interpretation) :
    InputRead.srcLams { R with interps := is } = R.srcLams := rfl

end Inox.Joined
