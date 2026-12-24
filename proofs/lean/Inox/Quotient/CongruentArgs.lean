/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Congruent
import all Inox.Semantics
import all Inox.FEval

@[expose] public section

/-!
# Congruent functions that take functions

`CongruentFn` says of a function value that equal arguments have equal results, where the arguments
are values that the program compares. Function values aren't compared, so it says nothing of a function
that takes functions. The lowering gives such a function the code of a function value, and one code
stands for one function value up to its class. `CongruentT` therefore asks for equal results where the
arguments that are functions are the same, and congruent themselves, and the other arguments are equal.
It is `CongruentFn` for functions that take none (`congruentT_iff`).

`assumption_of_check_answeredArgs` derives the assumption on quotients where the solver also answers such
functions by their results.
-/

namespace Inox.Quotient
open Inox.Semantics

section
variable (O : Oracle) (P : Program) (Rep : Id → List Ty → Value → Prop)

mutual
/-- Two arguments of the erased type: the same congruent function value, or equal values of the shape
of the type. -/
def ArgRel : Ty → Value → Value → Prop
  | .FunctionType ts u, a, b => a = b ∧ ∀ vs vs' : List Value, ArgsRel ts vs vs' →
      ∀ n v, fapply noGraph O P n a vs = .Ok v → ∃ m w, fapply noGraph O P m a vs' = .Ok w ∧
        Alike O P (fieldShapes P) Rep (shapeT u) v w
  | t, a, b => Alike O P (fieldShapes P) Rep (shapeT t) a b
/-- `ArgRel` position by position. -/
def ArgsRel : List Ty → List Value → List Value → Prop
  | [], [], [] => True
  | t :: ts, a :: vs, b :: vs' => ArgRel t a b ∧ ArgsRel ts vs vs'
  | _, _, _ => False
end

/-- The function value `f` has equal results of the type `u` on arguments of the types `ts` that `ArgsRel`
relates. -/
def CongruentT (ts : List Ty) (u : Ty) (f : Value) : Prop :=
  ∀ vs vs' : List Value, ArgsRel O P Rep ts vs vs' →
    ∀ n v, fapply noGraph O P n f vs = .Ok v → ∃ m w, fapply noGraph O P m f vs' = .Ok w ∧
      Alike O P (fieldShapes P) Rep (shapeT u) v w

end

/-- The type is not one of functions. -/
def dataT : Ty → Bool
  | .FunctionType _ _ => false
  | _ => true

variable {O : Oracle} {P : Program} {Rep : Id → List Ty → Value → Prop}

theorem shapeA_eq_map : ∀ ts : List Ty, shapeA ts = ts.map shapeT
  | [] => rfl
  | t :: ts => by rw [shapeA, shapeA_eq_map ts]; rfl

theorem argRel_fn {ts : List Ty} {u : Ty} {a b : Value} :
    ArgRel O P Rep (.FunctionType ts u) a b ↔ a = b ∧ CongruentT O P Rep ts u a := by
  rw [ArgRel]; rfl

theorem argRel_data {t : Ty} (h : dataT t = true) {a b : Value} :
    ArgRel O P Rep t a b ↔ Alike O P (fieldShapes P) Rep (shapeT t) a b := by
  cases t <;> first | (cases h; done) | simp only [ArgRel]

theorem argsRel_iff : ∀ {ts : List Ty} {vs vs' : List Value}, ArgsRel O P Rep ts vs vs' ↔
    vs.length = ts.length ∧ vs'.length = ts.length ∧ ∀ (i : Nat) t a b, ts[i]? = some t →
      vs[i]? = some a → vs'[i]? = some b → ArgRel O P Rep t a b
  | [], [], [] => by simp [ArgsRel]
  | [], _ :: _, _ => by simp [ArgsRel]
  | [], [], _ :: _ => by simp [ArgsRel]
  | _ :: _, [], _ => by simp [ArgsRel]
  | _ :: _, _ :: _, [] => by simp [ArgsRel]
  | t :: ts, a :: vs, b :: vs' => by
    rw [ArgsRel, argsRel_iff]
    constructor
    · rintro ⟨h, h1, h2, h3⟩
      refine ⟨by simp [h1], by simp [h2], fun i t' a' b' e1 e2 e3 => ?_⟩
      cases i with
      | zero => cases e1; cases e2; cases e3; exact h
      | succ i => exact h3 i _ _ _ e1 e2 e3
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h3 0 _ _ _ rfl rfl rfl, by simpa using h1, by simpa using h2, fun i t' a' b' e1 e2 e3 =>
        h3 (i + 1) _ _ _ e1 e2 e3⟩

/-- For a function that takes no functions, `CongruentT` is `CongruentFn` at the shapes of the types. -/
theorem congruentT_iff {ts : List Ty} (hd : ∀ t ∈ ts, dataT t = true) {u : Ty} {f : Value} :
    CongruentT O P Rep ts u f ↔ CongruentFn O P Rep (shapeA ts) (shapeT u) f := by
  have h : ∀ {vs vs' : List Value}, ArgsRel O P Rep ts vs vs' ↔ vs.length = (shapeA ts).length ∧
      vs'.length = (shapeA ts).length ∧ ∀ (i : Nat) T a b, (shapeA ts)[i]? = some T → vs[i]? = some a →
        vs'[i]? = some b → Alike O P (fieldShapes P) Rep T a b := fun {vs vs'} => by
    rw [argsRel_iff, shapeA_length]
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h i T a b e1 e2 e3 => ?_,
      fun h i t a b e1 e2 e3 => ?_⟩
    · rw [shapeA_eq_map, List.getElem?_map, Option.map_eq_some_iff] at e1
      obtain ⟨t, e1, rfl⟩ := e1
      exact (argRel_data (hd t (List.mem_of_getElem? e1))).1 (h i t a b e1 e2 e3)
    · exact (argRel_data (hd t (List.mem_of_getElem? e1))).2 (h i _ a b
        (by rw [shapeA_eq_map, List.getElem?_map, e1]; rfl) e2 e3)
  constructor
  · intro hc vs vs' h1 h2 h3
    exact hc vs vs' (h.2 ⟨h1, h2, h3⟩)
  · intro hc vs vs' hr
    obtain ⟨h1, h2, h3⟩ := h.1 hr
    exact hc vs vs' h1 h2 h3

/-- The argument `a` of the erased type `t` is a congruent function value, or a value of the shape of the
type. -/
def GoodArg (O : Oracle) (P : Program) (Rep : Id → List Ty → Value → Prop) (t : Ty) (a : Value) : Prop :=
  match t with
  | .FunctionType ts u => CongruentT O P Rep ts u a
  | t => Good O P (fieldShapes P) Rep (shapeT t) a

theorem goodArg_data {t : Ty} (h : dataT t = true) {a : Value} :
    GoodArg O P Rep t a ↔ Good O P (fieldShapes P) Rep (shapeT t) a := by
  cases t <;> first | (cases h; done) | rfl

mutual
/-- The type is one of values that the program compares, or of functions from such types to a type of
values that the program compares. -/
def cmpArg (E : Bool → Id → Bool) : Ty → Bool
  | .FunctionType ts u => cmpArgs E ts && cmpT E false u
  | t => cmpT E false t
/-- `cmpArg` of each type. -/
def cmpArgs (E : Bool → Id → Bool) : List Ty → Bool
  | [] => true
  | t :: ts => cmpArg E t && cmpArgs E ts
end

theorem dataT_of_cmpT {E : Bool → Id → Bool} {b : Bool} {t : Ty} (h : cmpT E b t = true) : dataT t = true := by
  cases t <;> first | rfl | (simp [cmpT] at h)

theorem cmpArg_of_cmpT {E : Bool → Id → Bool} {t : Ty} (h : cmpT E false t = true) : cmpArg E t = true := by
  cases t <;> first | exact h | (simp [cmpT] at h)

theorem cmpArgs_of_cmpA {E : Bool → Id → Bool} : ∀ {ts : List Ty}, cmpA E false ts = true →
    cmpArgs E ts = true ∧ ∀ t ∈ ts, dataT t = true
  | [], _ => ⟨rfl, fun _ h => by cases h⟩
  | t :: ts, h => by
    simp only [cmpA, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := cmpArgs_of_cmpA h.2
    refine ⟨by simp only [cmpArgs, cmpArg_of_cmpT h.1, h1, Bool.and_self], fun t' ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact dataT_of_cmpT h.1
    · exact h2 _ ht

/-- The function value `v` is congruent at each type that it is admitted at, and these are of values
that the program compares, and take functions of such types too. -/
def CongruentArgsAt (E : Bool → Id → Bool) (O : Oracle) (P : Program)
    (Rep : Id → List Ty → Value → Prop) (v : Value) : Prop :=
  ∀ T ts u, erase T = .FunctionType ts u → admitted O P T v = true →
    cmpArgs E ts = true ∧ cmpT E false u = true ∧ CongruentT O P Rep ts u v

theorem CongruentAt.args {E : Bool → Id → Bool} {v : Value} (h : CongruentAt E O P Rep v) :
    CongruentArgsAt E O P Rep v := fun T ts u hT ha => by
  obtain ⟨h1, h2, h3⟩ := h T ts u hT ha
  exact ⟨(cmpArgs_of_cmpA h1).1, h2, (congruentT_iff (cmpArgs_of_cmpA h1).2).2 h3⟩

/-- The value is a closure that is equivalent to a function value that is congruent at some type, which
may be one of functions that take functions, in a program with quotients. -/
def AnsweredArgsFn (O : Oracle) (P : Program) (Rep : Id → List Ty → Value → Prop) (v : Value) : Prop :=
  HasQuotients P ∧ (∃ ps b e, v = .ClosureV ps b e) ∧ ∃ w, Classes.Same v w ∧
    ((∃ Ss S, CongruentFn O P Rep Ss S w) ∨ ∃ ts u, CongruentT O P Rep ts u w)

/-- `assumption_of_check_answered`, where those that are equivalent to a function value that is congruent
at a type of functions that take functions are answered too. -/
theorem assumption_of_check_answeredArgs {dc : Decls} {P0 : Program} {vars : List (Id × Ty)} {qs : List Expr}
    (hc : dc.check P vars qs = true) (hq : dc.qfn = false) (hO : O.Sound) (hT : O.TypingWF P0)
    (hL : Laws O P Rep)
    (hS : ∀ f tps x, TypedRep (CmpArgs dc.E) O P f tps x → Rep f tps x)
    (hE : ∀ c f tps x y, sort_equality P c = some f → Rep f tps x → Rep f tps y →
      Veq O P x y true → ∃ n, call O P false n f tps [] [x, y] = .Ok (.BoolV true))
    (hD : (dc.congruent O P Rep (AnsweredArgsFn O P Rep)).Laws P O Rep) :
    QuotientAssumption Rep O P (fieldShapes P) dc.A vars qs (AnsweredArgsFn O P Rep)
      (CongruentAt dc.E O P Rep) := by
  refine assumption_of_check_congruent hc hq hO hT hL hS hE hD ?_ ?_ ?_
  · rintro - v w h ⟨hQ, ⟨ps, b, e, rfl⟩, u, h1, h2⟩
    refine ⟨hQ, ?_, u, .trans (.symm (.step h)) h1, h2⟩
    obtain ⟨tys, vars⟩ := e
    unfold equiv_value at h
    cases w <;> simp only [Bool.false_eq_true] at h
    exact ⟨_, _, _, rfl⟩
  · intro hQ; funext v; exact propext ⟨fun h => hQ h.1, False.elim⟩
  · intro hQ T v ts u hT' ha hv
    obtain ⟨h1, h2, h3⟩ := hv T ts u hT' ha
    exact .inl ⟨h1, h2, v, .refl v, .inl rfl, ⟨hQ, closure_of_admitted ha, v, .refl v, .inl ⟨_, _, h3⟩⟩, h3⟩

end Inox.Quotient
