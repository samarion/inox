/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Steps.InhabGen
public import Inox.Joined.Inhabited
import all Inox.Semantics

@[expose] public section

/-!
# The quantifier steps over parameters of function types

`Steps.InhabProg.truthCheckP` knows a value of a function type only where the function returns an
integer, a Boolean or the unit (`Steps.Drop.inertWit`), as the body of a closure of these needs no
admission. So it refuses to drop a parameter of type `Int => String`. Inox drops it, as the type has
values (`hasInstance`).

`ihA` passes the types of `inhabTyP` and those of `Inox.Joined.inhabited`, whose function values
are constant closures `λ xs. $c` that capture a value that assumes nothing. The oracle admits
these where it has no opaque closures (`Oracle.TypingWF.admitsConsts`). So `truthCheckA`, the
drop and prenex checks over `ihA` (`Steps.InhabGen.truthCheckG`), is sound under `O.TypingWF P`
and `O.NoOpaque P` in the environments that bind no types, those of the step contexts
(`CtxH`). Both `certify_sound` (through `Oracle.AdmitsAll.noOpaque`) and `certifyTotal_sound`
(through `Oracle.TypingFull`) give `NoOpaque`.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Simplified Inox.Lowered Inox.Steps.Drop Inox.Steps.DropPart
open Inox.Steps.Quant Inox.Steps.Prenex Inox.Steps.InhabGen

/-- The types that the checks of the quantifier steps know to have values, at a depth of at most
`n`: those of `inhabTyP`, and those of `inhabited`, whose functions are constant. -/
def ihA (cs : List Constructor) (ss : List ADTSort) (n : Nat) (T : Ty) : Bool :=
  Inox.Steps.InhabProg.inhabTyP cs ss [] n T || inhabited false cs ss n T

/-- The drop and prenex checks over `ihA`. -/
def truthCheckA (cs : List Constructor) (ss : List ADTSort) (n : Nat) (tot : Bool) (rule : String)
    (Fs : List Simplified.Fact) (t t' : Expr) : Bool :=
  truthCheckG (ihA cs ss n) tot rule Fs t t'

section
variable {O : Oracle} {P : Program}

/-- A type of `ihA` has a value in every environment that binds no types. -/
theorem ihA_typed (hO : O.Sound) (hTW : O.TypingWF P) (hN : O.NoOpaque P) {n : Nat} {T : Ty}
    (h : ihA (pCs P) (pSs P) n T = true) (E : List Binding) :
    ∃ v, O.DetC QEquiv.SQ (.has_type P (.Env [] E) v T) true := by
  simp only [ihA, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨v, hv⟩ := Inox.Steps.InhabProg.inhabTyP_det (P := P) hO (by cases P; rfl) (by cases P; rfl)
      n T h (.Env [] E)
    exact ⟨v, hTW.toAnswered.detC_of_det hv⟩
  · obtain ⟨v, -, hv⟩ := inhabited_typed hO hTW.toAnswered (hTW.admitsConsts hN) (pt := false)
      (fun h => by cases h) n T h
    exact ⟨v, hv E⟩

/-- Parameters of types of `ihA` have values in every environment that binds no types. -/
theorem ihA_vals (hO : O.Sound) (hTW : O.TypingWF P) (hN : O.NoOpaque P) (n : Nat) :
    IhVals O P [] (ihA (pCs P) (pSs P) n) := by
  have key : ∀ ps : List Param, ihPs (ihA (pCs P) (pSs P) n) ps = true → ∀ E,
      ∃ vs, O.DetC QEquiv.SQ (.params_have_types P (.Env [] E) vs ps) true := by
    intro ps
    induction ps with
    | nil => exact fun _ _ => ⟨[], hTW.toAnswered.step fun _ _ => by simp only [Oracle.rhsWith]⟩
    | cons p ps ihp =>
      obtain ⟨x, T⟩ := p
      intro h E
      simp only [ihPs, List.all_cons, Bool.and_eq_true] at h
      obtain ⟨v, h1⟩ := ihA_typed hO hTW hN h.1 E
      obtain ⟨vs, h2⟩ := ihp h.2 (.Binding x v :: E)
      exact ⟨v :: vs, hTW.toAnswered.step fun qa hqa => by
        simp only [Oracle.rhsWith, env_bind, hqa.2 _ _ h1, hqa.2 _ _ h2, Bool.and_self]⟩
  intro ps h E hE
  obtain ⟨tys, vars⟩ := E
  simp only [env_types] at hE
  subst hE
  obtain ⟨vs, hv⟩ := key ps h vars
  exact ⟨vs, hTW.toAnswered.detC _ _ hv⟩

/-- `truthCheckA` refines in the environments that bind no types. -/
theorem truthCheckA_refines (hO : O.Sound) (hTW : O.TypingWF P) (hN : O.NoOpaque P) {n : Nat}
    {tot : Bool} (htot : tot = true → partialFns P = false) {rule : String}
    {Fs : List Simplified.Fact} {t t' : Expr}
    (h : truthCheckA (pCs P) (pSs P) n tot rule Fs t t' = true) :
    ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) → env_types env = [] →
      ftruth noGraph O P fuel env t = .Ok r → ∃ m, ftruth noGraph O P m env t' = .Ok r :=
  truthCheckG_refines hO (ihA_vals hO hTW hN n) htot hTW.toAnswered h

/-! ## What the checks accept -/

/-- `ihA` passes the types of `inhabTyP`. -/
theorem ihA_of_inhabTyP {cs : List Constructor} {ss : List ADTSort} {n : Nat} {T : Ty}
    (h : Inox.Steps.InhabProg.inhabTyP cs ss [] n T = true) : ihA cs ss n T = true := by
  simp [ihA, h]

/-- `ihA` passes a function type whose result has a value that is the same as itself, and has no
refinements: the constant functions of this value. -/
theorem ihA_function {cs : List Constructor} {ss : List ADTSort} {n : Nat} (Ts : List Ty) {U : Ty}
    (he : Inox.Lowered.tyEq 0 (erase U) U = true) (hd : declared_type ss U = true)
    (hU : inhabitedR true false cs ss n [] true U = true) :
    ihA cs ss (n + 1) (.FunctionType Ts U) = true := by
  simp [ihA, inhabited, inhabitedR, he, hd, hU]

/-- The function type of the example of `hasInstance`, `Int => String`, passes `ihA`, where
`inhabTyP` refuses it. -/
example : ihA [] [] 2 (.FunctionType [.IntegerType] .StringType) = true := by
  simp [ihA, inhabited, inhabitedR, erase, declared_type, Inox.Lowered.tyEq, Inox.tyBeq_refl]

/-- `truthCheckA` accepts the drop of a parameter of a type of `ihA` that the body doesn't read. -/
theorem truthCheckA_dropSome {cs : List Constructor} {ss : List ADTSort} {n : Nat} (tot : Bool)
    {rule : String} (hr : rule = "drop-variables" ∨ rule = "unused") (Fs : List Simplified.Fact)
    (pre : List Param) (z : Id) (U : Ty) (post : List Param) (b : Expr)
    (hz : occurs_free_params z post = false) (hU : ihA cs ss n U = true)
    (hav : ((param_ids pre).contains z || avoids [z] b || offX [z] b) = true) :
    truthCheckA cs ss n tot rule Fs (.Forall (pre ++ .Param z U :: post) b) (.Forall (pre ++ post) b)
      = true := by
  have hrule : (rule == "drop-variables" || rule == "unused") = true := by
    rcases hr with rfl | rfl <;> rfl
  simp [truthCheckA, truthCheckG, hrule, dropSomeG_drop_one _ Fs pre z U post b hz hU hav]

/-- `truthCheckA` accepts the drop of all the parameters of a quantifier, of types of `ihA`, that
its body doesn't read, where functions are total. -/
theorem truthCheckA_drop {cs : List Constructor} {ss : List ADTSort} {n : Nat}
    {rule : String} (hr : rule = "drop-variables" ∨ rule = "unused") (Fs : List Simplified.Fact)
    (ps : List Param) (b : Expr) (hread : (avoids (param_ids ps) b || offX (param_ids ps) b) = true)
    (hin : ihPs (ihA cs ss n) ps = true) :
    truthCheckA cs ss n true rule Fs (.Forall ps b) b = true := by
  have hrule : (rule == "drop-variables" || rule == "unused") = true := by
    rcases hr with rfl | rfl <;> rfl
  simp [truthCheckA, truthCheckG, hrule, dropCheckG_accepts _ Fs ps b hread hin]

/-- `truthCheckA` accepts the lift of a quantifier of parameters of types of `ihA` out of a
conjunction under a quantifier, where functions are total. -/
theorem truthCheckA_prenexAnd {cs : List Constructor} {ss : List ADTSort} {n : Nat}
    (Fs : List Simplified.Fact) (x : Id) (T : Ty) (xr : List Param) (pre post : List Expr)
    (zs : List Param) (ys : List Id) (b b' : Expr) (hpre : NoInhabForallG (ihA cs ss n) pre)
    (hin : ihPs (ihA cs ss n) zs = true) (hly : ys.length = zs.length)
    (hsb : Inox.Steps.Prenex.substBody zs ys b = some b')
    (hok : Inox.Steps.Prenex.liftOK x T xr zs ys b b' = true)
    (hpp : (pre ++ post).all (Inox.Steps.Quant.tav ys) = true) :
    truthCheckA cs ss n true "prenex" Fs
      (.Forall (.Param x T :: xr) (.PropAnd (pre ++ .Forall zs b :: post)))
      (.Forall (.Param x T :: (xr ++ Inox.Steps.Quant.rn zs ys)) (.PropAnd (pre ++ b' :: post))) = true := by
  simp [truthCheckA, truthCheckG,
    prenexAndG_accepts Fs x T xr pre post zs ys b b' hpre hin hly hsb hok hpp]

/-- `truthCheckA` accepts the lift of a quantifier of parameters of types of `ihA` out of a
conjunction, where functions are total. -/
theorem truthCheckA_prenexBareAnd {cs : List Constructor} {ss : List ADTSort} {n : Nat}
    (Fs : List Simplified.Fact) (pre post : List Expr) (zs : List Param) (ys : List Id) (b b' : Expr)
    (hne : zs.isEmpty = false) (hpre : NoInhabForallG (ihA cs ss n) pre)
    (hin : ihPs (ihA cs ss n) zs = true) (hly : ys.length = zs.length)
    (hsb : Inox.Steps.Prenex.substBody zs ys b = some b')
    (hrt : Inox.Steps.Prenex.rnTys zs ys = true) (hren : Inox.Steps.Prenex.renStep zs ys b b' = true)
    (hpp : (pre ++ post).all (Inox.Steps.Quant.tav ys) = true) :
    truthCheckA cs ss n true "prenex" Fs (.PropAnd (pre ++ .Forall zs b :: post))
      (.Forall (Inox.Steps.Quant.rn zs ys) (.PropAnd (pre ++ b' :: post))) = true := by
  simp [truthCheckA, truthCheckG,
    prenexBareAndG_accepts Fs pre post zs ys b b' hne hpre hin hly hsb hrt hren hpp]

end

end Inox.Joined
