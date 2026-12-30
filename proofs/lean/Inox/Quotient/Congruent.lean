/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Decide
public import Inox.Quotient.Undisciplined
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# Function values that respect the equivalences

The solver may take the application of a function value of the input as its result, on chosen
members, and not unfold its code (`Graph.app`). The assumption on reads then asks nothing of this
code, and `CongruentFn` is what it asks of the function: equal arguments have equal results. This is a
condition on the function that the closure is, where `ReadDiscipline` is one on its code, which
closures that satisfy this one may break (`Inox.Quotient.Undisciplined`). The arguments and the
results are of the types whose values the program compares, so that they hold no function.

`assumption_of_check_congruent` derives the assumption where each function value of the input is
congruent or obeys the discipline, for a program that the check accepts without quantifiers over
functions (`Decls.qfn`): these range over all closures and not over those of the input. The program
of `Inox.Quotient.Undisciplined`, whose assumption fails where its closures are unfolded, satisfies
it where the congruent ones are answered (`Undisciplined.answered`).
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge
open Inox.Semantics.Intended (resolveT resolveA resolveP)

/-- The function value `f` has equal results, of the shape `S`, on arguments of the shapes `Ss` that
are equal. -/
def CongruentFn (O : Oracle) (P : Program) (Rep : Id → List Ty → Value → Prop) (Ss : List Shape)
    (S : Shape) (f : Value) : Prop :=
  ∀ vs vs' : List Value, vs.length = Ss.length → vs'.length = Ss.length →
    (∀ (i : Nat) T a b, Ss[i]? = some T → vs[i]? = some a → vs'[i]? = some b →
      Alike O P (fieldShapes P) Rep T a b) →
    ∀ n v, fapply noGraph O P n f vs = .Ok v → ∃ m w, fapply noGraph O P m f vs' = .Ok w ∧
      Alike O P (fieldShapes P) Rep S v w

/-- The congruent function values of `F`, at their types of the check. -/
def CongruentIn (O : Oracle) (P : Program) (Rep : Id → List Ty → Value → Prop) (F : Value → Prop)
    (Ts : List ST) (U : ST) (f : Value) : Prop :=
  F f ∧ ∃ Ss S, Ts = Ss.map .sh ∧ U = .sh S ∧ CongruentFn O P Rep Ss S f

/-- The declarations, where the congruent function values of `F` are related to themselves. -/
abbrev Decls.congruent (dc : Decls) (O : Oracle) (P : Program)
    (Rep : Id → List Ty → Value → Prop) (F : Value → Prop) : Decls :=
  { dc with fn := CongruentIn O P Rep F }

/-- The check doesn't read `fn`. -/
theorem Decls.check_fn (P : Program) (dc : Decls) (fn : List ST → ST → Value → Prop) :
    Decls.check P { dc with fn } = dc.check P := by
  have h : ∀ σ n, Decls.tableN P { dc with fn } σ n = dc.tableN P σ n := fun σ n => by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Decls.tableN, ih]; rfl
  have h : ∀ σ, Decls.table P { dc with fn } σ = dc.table P σ := fun σ => h σ _
  funext vars qs
  have h1 : Decls.sigOk P { dc with fn } = dc.sigOk P := by
    funext s; unfold Decls.sigOk Decls.has; simp only [h]; rfl
  have h2 : Decls.intOk P { dc with fn } = dc.intOk P := by
    funext s; unfold Decls.intOk Decls.has; simp only [h]
  unfold Decls.check
  simp only [h, h1, h2]
  rfl

variable {dc : Decls} {O : Oracle} {P : Program} {Rep : Id → List Ty → Value → Prop}
  {F I : Value → Prop}

theorem Decls.Fns.congruent
    (hF : Coded O P Rep → ∀ {v w}, equiv_value v w = true → F v → F w) :
    (dc.congruent O P Rep F).Fns P O Rep F where
  ans h := h.1
  res := by
    rintro _ _ f vs vs' n v ⟨-, Ss, S, rfl, rfl, h⟩ hr hv
    have hl := hr.length
    simp only [List.length_map] at hl
    obtain ⟨m, w, h1, h2⟩ := h vs vs' hl.1 hl.2 (fun i T a b e1 e2 e3 =>
      r_sh.1 (hr.at i (.sh T) a b (by simp [e1]) e2 e3)) n v hv
    exact ⟨m, w, h1, .sh h2⟩
  cls := hF

/-- `assumption_of_check_congruent`, where the solver reads any choice `ch` of the members of the
classes. -/
theorem assumption_of_check_congruent_at {P0 : Program} {vars : List (Id × Ty)} {qs : List Expr} {ch : Value → Value}
    (hc : dc.check P vars qs = true) (hq : dc.qfn = false) (hO : O.Sound) (hT : O.TypingWF P0)
    (hL : Laws O P Rep)
    (hS : ∀ f tps x, TypedRep (CmpArgs dc.E) O P f tps x → Rep f tps x)
    (hE : ∀ c f tps x y, sort_equality P c = some f → Rep f tps x → Rep f tps y →
      Veq O P x y true → ∃ n, call O P false n f tps [] [x, y] = .Ok (.BoolV true))
    (hD : (dc.congruent O P Rep F).Laws P O Rep)
    (hF : Coded O P Rep → ∀ {v w}, equiv_value v w = true → F v → F w)
    (hN : ¬ HasQuotients P → F = fun _ => False)
    (hI : HasQuotients P → ∀ T v ts u, erase T = .FunctionType ts u → admitted O P T v = true →
      I v → (cmpA dc.E false ts = true ∧ cmpT dc.E false u = true ∧
          ∃ w, Classes.Same v w ∧ (w = v ∨ Coded O P Rep) ∧ F w ∧
            CongruentFn O P Rep (shapeA ts) (shapeT u) w) ∨
        NearV (Coded O P Rep) ((dc.congruent O P Rep F).rules P O) O P Rep (SameTys O)
          (.fn (stA dc.E ts) (stT dc.E u)) v)
    (hch : HasQuotients P → Choice O P (fieldShapes P) Rep ch) :
    QuotientAssumption Rep O P (fieldShapes P) dc.A vars qs F I (ch := ch) := by
  refine assumption_of_check_fns_at (dc := dc.congruent O P Rep F)
    (by rw [Decls.check_fn]; exact hc) hO hT hL hS hE hD (.congruent hF)
    hN (fun h => absurd h (by simp [hq])) (fun hQ T v ts u hT' ha hv => ?_) hch
  rcases hI hQ T v ts u hT' ha hv with ⟨h1, h2, w, h3, h4, h5, h6⟩ | h
  · exact ⟨w, h3, h4, .opq (.inr ⟨h5, _, _, stA_map h1, stT_cmp h2, h6⟩)⟩
  · exact h

/-- The assumption of the solver on a program with quotients that the check accepts, where the
applications of the function values of `F` are answered by their results: those of the input, `I`,
are congruent and in `F`, or obey the discipline, up to equivalence. -/
theorem assumption_of_check_congruent {P0 : Program} {vars : List (Id × Ty)} {qs : List Expr}
    (hc : dc.check P vars qs = true) (hq : dc.qfn = false) (hO : O.Sound) (hT : O.TypingWF P0)
    (hL : Laws O P Rep)
    (hS : ∀ f tps x, TypedRep (CmpArgs dc.E) O P f tps x → Rep f tps x)
    (hE : ∀ c f tps x y, sort_equality P c = some f → Rep f tps x → Rep f tps y →
      Veq O P x y true → ∃ n, call O P false n f tps [] [x, y] = .Ok (.BoolV true))
    (hD : (dc.congruent O P Rep F).Laws P O Rep)
    (hF : Coded O P Rep → ∀ {v w}, equiv_value v w = true → F v → F w)
    (hN : ¬ HasQuotients P → F = fun _ => False)
    (hI : HasQuotients P → ∀ T v ts u, erase T = .FunctionType ts u → admitted O P T v = true →
      I v → (cmpA dc.E false ts = true ∧ cmpT dc.E false u = true ∧
          ∃ w, Classes.Same v w ∧ (w = v ∨ Coded O P Rep) ∧ F w ∧
            CongruentFn O P Rep (shapeA ts) (shapeT u) w) ∨
        NearV (Coded O P Rep) ((dc.congruent O P Rep F).rules P O) O P Rep (SameTys O)
          (.fn (stA dc.E ts) (stT dc.E u)) v) :
    QuotientAssumption Rep O P (fieldShapes P) dc.A vars qs F I :=
  assumption_of_check_congruent_at hc hq hO hT hL hS hE hD hF hN hI fun _ => by
    rw [leastX_eq_least hO hL]; exact choice_least hO hL

/-- The values that the semantics admits at a type of functions are closures. -/
theorem closure_of_admitted {T : Ty} {v : Value} (h : admitted O P T v = true) :
    ∃ ps b e, v = .ClosureV ps b e := by
  cases v <;> simp only [admitted, Bool.and_false, Bool.false_eq_true] at h
  exact ⟨_, _, _, rfl⟩

/-- The function value `v` is congruent at each type that it is admitted at, and these are of values
that the program compares. -/
def CongruentAt (E : Bool → Id → Bool) (O : Oracle) (P : Program)
    (Rep : Id → List Ty → Value → Prop) (v : Value) : Prop :=
  ∀ T ts u, erase T = .FunctionType ts u → admitted O P T v = true →
    cmpA E false ts = true ∧ cmpT E false u = true ∧
      CongruentFn O P Rep (shapeA ts) (shapeT u) v

/-- The value is a closure that is equivalent to a function value that is congruent at some type, in a
program with quotients. -/
def AnsweredFn (O : Oracle) (P : Program) (Rep : Id → List Ty → Value → Prop) (v : Value) : Prop :=
  HasQuotients P ∧ (∃ ps b e, v = .ClosureV ps b e) ∧ ∃ Ss S w, Classes.Same v w ∧ CongruentFn O P Rep Ss S w

/-- `assumption_of_check_congruent`, where all function values of the input are congruent, and those
that are equivalent to a congruent one are answered. -/
theorem assumption_of_check_answered {P0 : Program} {vars : List (Id × Ty)} {qs : List Expr}
    (hc : dc.check P vars qs = true) (hq : dc.qfn = false) (hO : O.Sound) (hT : O.TypingWF P0)
    (hL : Laws O P Rep)
    (hS : ∀ f tps x, TypedRep (CmpArgs dc.E) O P f tps x → Rep f tps x)
    (hE : ∀ c f tps x y, sort_equality P c = some f → Rep f tps x → Rep f tps y →
      Veq O P x y true → ∃ n, call O P false n f tps [] [x, y] = .Ok (.BoolV true))
    (hD : (dc.congruent O P Rep (AnsweredFn O P Rep)).Laws P O Rep) :
    QuotientAssumption Rep O P (fieldShapes P) dc.A vars qs (AnsweredFn O P Rep)
      (CongruentAt dc.E O P Rep) := by
  refine assumption_of_check_congruent hc hq hO hT hL hS hE hD ?_ ?_ ?_
  · rintro - v w h ⟨hQ, ⟨ps, b, e, rfl⟩, Ss, S, u, h1, h2⟩
    refine ⟨hQ, ?_, Ss, S, u, .trans (.symm (.step h)) h1, h2⟩
    obtain ⟨tys, vars⟩ := e
    unfold equiv_value at h
    cases w <;> simp only [Bool.false_eq_true] at h
    exact ⟨_, _, _, rfl⟩
  · intro hQ; funext v; exact propext ⟨fun h => hQ h.1, False.elim⟩
  · intro hQ T v ts u hT' ha hv
    obtain ⟨h1, h2, h3⟩ := hv T ts u hT' ha
    exact .inl ⟨h1, h2, v, .refl v, .inl rfl, ⟨hQ, closure_of_admitted ha, _, _, v, .refl v, h3⟩, h3⟩

/-! ## Function values congruent on typed arguments -/

/-- Arguments that a function value congruent at the types `Ts` of the check takes alike: values
alike at a shape, and, at a type of the program (`ST.ty`), values alike at the shape that are of
this type (`Typ`). -/
def ArgAlike (O : Oracle) (P : Program) (Rep : Id → List Ty → Value → Prop)
    (Typ : Ty → Value → Prop) : ST → Value → Value → Prop
  | .sh S, a, b => Alike O P (fieldShapes P) Rep S a b
  | .both (.sh S) (.ty t), a, b => Alike O P (fieldShapes P) Rep S a b ∧ Typ t a ∧ Typ t b
  | _, _, _ => True

/-- The function value `f` has results alike, of the shape `S`, on arguments alike at the types `Ts`
of the check (`ArgAlike`). -/
def CongruentFnTy (O : Oracle) (P : Program) (Rep : Id → List Ty → Value → Prop)
    (Typ : Ty → Value → Prop) (Ts : List ST) (S : Shape) (f : Value) : Prop :=
  ∀ vs vs' : List Value, vs.length = Ts.length → vs'.length = Ts.length →
    (∀ (i : Nat) T a b, Ts[i]? = some T → vs[i]? = some a → vs'[i]? = some b →
      ArgAlike O P Rep Typ T a b) →
    ∀ n v, fapply noGraph O P n f vs = .Ok v → ∃ m w, fapply noGraph O P m f vs' = .Ok w ∧
      Alike O P (fieldShapes P) Rep S v w

/-- The function values of `F` that are congruent at their types of the check, on typed arguments
where these are of types of the program. -/
def CongruentInTy (O : Oracle) (P : Program) (Rep : Id → List Ty → Value → Prop) (F : Value → Prop)
    (Typ : Ty → Value → Prop) (Ts : List ST) (U : ST) (f : Value) : Prop :=
  F f ∧ ∃ S, U = .sh S ∧ CongruentFnTy O P Rep Typ Ts S f

/-- The values of the types of the program of the rules of declarations. -/
def Decls.typUp (dc : Decls) (t : Ty) (v : Value) : Prop := ∃ w, equiv_value w v = true ∧ dc.typ t w

/-- The declarations, where the function values of `F` that are congruent on typed arguments are
related to themselves. -/
abbrev Decls.congruentTy (dc : Decls) (O : Oracle) (P : Program)
    (Rep : Id → List Ty → Value → Prop) (F : Value → Prop) : Decls :=
  { dc with fn := CongruentInTy O P Rep F dc.typUp }

theorem Decls.table_fn (P : Program) (dc : Decls) (fn : List ST → ST → Value → Prop) (σ : List Param) :
    Decls.table P { dc with fn } σ = dc.table P σ := by
  have h : ∀ n, Decls.tableN P { dc with fn } σ n = dc.tableN P σ n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Decls.tableN, ih]; rfl
  exact h _

/-- `Decls.checkTy` doesn't read `fn`. -/
theorem Decls.checkTy_fn (P : Program) (dc : Decls) (fn : List ST → ST → Value → Prop) :
    Decls.checkTy P { dc with fn } = dc.checkTy P := by
  funext vars qs
  unfold Decls.checkTy
  rw [Decls.check_fn, Decls.table_fn]
  rfl

theorem argAlike_of_r {D : Rules} {Te : List TypeBinding → List TypeBinding → Prop}
    {Typ : Ty → Value → Prop} (hF : D.F = fieldShapes P) (hT : ∀ t v, D.Typ t v → Typ t v)
    {T : ST} {a b : Value} (h : R D O P Rep Te T a b) : ArgAlike O P Rep Typ T a b := by
  cases h with
  | sh h => rw [hF] at h; exact h
  | both h1 h2 =>
    cases h1 with
    | sh h1 =>
      cases h2 with
      | ty t1 t2 => rw [hF] at h1; exact ⟨h1, hT _ _ t1, hT _ _ t2⟩
      | _ => trivial
    | _ => trivial
  | _ => trivial

theorem congruentFnTy_of_fn {Typ : Ty → Value → Prop} {Ss : List Shape} {S : Shape} {f : Value}
    (h : CongruentFn O P Rep Ss S f) : CongruentFnTy O P Rep Typ (Ss.map .sh) S f := by
  intro vs vs' h1 h2 ha
  simp only [List.length_map] at h1 h2
  exact h vs vs' h1 h2 fun i T a b e1 e2 e3 => ha i (.sh T) a b (by simp [e1]) e2 e3

theorem Decls.Fns.congruentTy
    (hF : Coded O P Rep → ∀ {v w}, equiv_value v w = true → F v → F w) :
    (dc.congruentTy O P Rep F).Fns P O Rep F where
  ans h := h.1
  res := by
    rintro _ _ f vs vs' n v ⟨-, S, rfl, h⟩ hr hv
    obtain ⟨m, w, h1, h2⟩ := h vs vs' hr.length.1 hr.length.2 (fun i T a b e1 e2 e3 =>
      argAlike_of_r rfl (fun _ _ h => h) (hr.at i T a b e1 e2 e3)) n v hv
    exact ⟨m, w, h1, .sh h2⟩
  cls := hF

/-- `assumption_of_check_congruent_at`, where the check gives the variables of `dc.tvars` the types of the
program (`Decls.checkTy`). The function values of these variables are congruent on typed arguments
(`hIty`), the others fully (`hI`), and the values of the other variables hold function values of
`I₀`. -/
theorem assumption_of_check_congruent_ty {P0 : Program} {vars : List (Id × Ty)} {qs : List Expr}
    {ch : Value → Value} {I₀ : Value → Prop}
    (hc : dc.checkTy P vars qs = true) (hq : dc.qfn = false) (hO : O.Sound) (hT : O.TypingWF P0)
    (hL : Laws O P Rep)
    (hS : ∀ f tps x, TypedRep (CmpArgs dc.E) O P f tps x → Rep f tps x)
    (hE : ∀ c f tps x y, sort_equality P c = some f → Rep f tps x → Rep f tps y →
      Veq O P x y true → ∃ n, call O P false n f tps [] [x, y] = .Ok (.BoolV true))
    (hD : (dc.congruentTy O P Rep F).Laws P O Rep)
    (hF : Coded O P Rep → ∀ {v w}, equiv_value v w = true → F v → F w)
    (hN : ¬ HasQuotients P → F = fun _ => False)
    (hI : HasQuotients P → ∀ T v ts u, erase T = .FunctionType ts u → admitted O P T v = true →
      I₀ v → (cmpA dc.E false ts = true ∧ cmpT dc.E false u = true ∧
          ∃ w, Classes.Same v w ∧ (w = v ∨ Coded O P Rep) ∧ F w ∧
            CongruentFn O P Rep (shapeA ts) (shapeT u) w) ∨
        NearV (Coded O P Rep) ((dc.congruentTy O P Rep F).rules P O) O P Rep (SameTys O)
          (.fn (stA dc.E ts) (stT dc.E u)) v)
    (hIty : HasQuotients P → ∀ ts u, .FunctionType ts u ∈ vars.map Prod.snd →
      dc.tvars (.FunctionType ts u) = true → ∀ bs v,
        O.has_type P (.Env [] bs) v (.FunctionType ts u) = true → Within I v →
          cmpT dc.E false (erase u) = true ∧ ∃ w, Classes.Same v w ∧ (w = v ∨ Coded O P Rep) ∧ F w ∧
            CongruentFnTy O P Rep dc.typUp (ts.map (argST dc.E)) (shapeT (erase u)) w)
    (htyp : ∀ t bs v, dc.tvars t = true → O.has_type P (.Env [] bs) v t = true → dc.typ t v)
    (hAI : ∀ f θ, dc.A f = some θ → ∀ vs, TypedArgs O P f θ [] vs → (∀ v ∈ vs, Within I v) →
      ∀ v ∈ vs, Within I₀ v)
    (hv0 : ∀ t ∈ vars.map Prod.snd, ¬ (dc.tvars t = true ∧ ∃ ts u, t = .FunctionType ts u) →
      ∀ bs v, O.has_type P (.Env [] bs) v t = true → Within I v → Within I₀ v)
    (hch : HasQuotients P → Choice O P (fieldShapes P) Rep ch) :
    QuotientAssumption Rep O P (fieldShapes P) dc.A vars qs F I (ch := ch) := by
  refine assumption_of_check_fns_ty (dc := dc.congruentTy O P Rep F)
    (by rw [Decls.checkTy_fn]; exact hc) hO hT hL hS hE hD (.congruentTy hF)
    hN (fun h => absurd h (by simp [hq])) (fun hQ T v ts u hT' ha hv => ?_) hch hAI hv0 htyp
    (fun hQ ts u hm ht bs v hv hW => ?_)
  · rcases hI hQ T v ts u hT' ha hv with ⟨h1, h2, w, h3, h4, h5, h6⟩ | h
    · refine ⟨w, h3, h4, .opq (.inr ⟨h5, _, stT_cmp h2, ?_⟩)⟩
      rw [show (dc.congruentTy O P Rep F).E = dc.E from rfl, stA_map h1]
      exact congruentFnTy_of_fn h6
    · exact h
  · obtain ⟨h1, w, h3, h4, h5, h6⟩ := hIty hQ ts u hm ht bs v hv hW
    exact ⟨w, h3, h4, .opq (.inr ⟨h5, _, stT_cmp h1, h6⟩)⟩

namespace Undisciplined

/-- The declarations for the check of the constraint. -/
def decls : Decls where
  cmp := ["Q"]
  cmpS := ["Q"]
  sigs := []
  claws := []
  cons := []
  ints := []
  reps := []
  data := []
  ans := []
  qfn := false

theorem decls_check : decls.check prog vars [constraint] = true := by decide +kernel

/-- The assumption holds of the program and the constraint where the congruent function values are
answered by their results and those of the input are congruent, as the closures that break it where
they are unfolded are (`undisciplined`, `closure_congruent`). -/
theorem answered {O : Oracle} (hO : O.Sound) {P0 : Program} (hT : O.TypingWF P0)
    {Rep : Id → List Ty → Value → Prop}
    (hs : ∀ {f θ v}, Rep f θ v → ∃ c, sort_equality prog c = some f)
    (hS : ∀ f tps x, TypedRep (CmpArgs E) O prog f tps x → Rep f tps x) :
    QuotientAssumption Rep O prog (fieldShapes prog) (fun _ => none) vars [constraint]
      (AnsweredFn O prog Rep) (CongruentAt E O prog Rep) := by
  have hE : decls.E = E := by
    funext b s; cases b <;> simp only [Decls.E, decls, E, List.contains, List.elem] <;>
      cases s == "Q" <;> rfl
  have h := assumption_of_check_answered (dc := decls) decls_check rfl hO hT laws (hE ▸ hS)
    (fun c f tps x y hc _ _ _ => by
      obtain ⟨-, rfl⟩ := eq_abs hc; exact ⟨1, eqv_true 1 (by omega) _ _ _⟩)
    { funs := fun _ h => by obtain ⟨s, hs, -⟩ := h; exact absurd hs List.not_mem_nil
      funsDef := fun _ h => by obtain ⟨s, hs, -⟩ := h; exact absurd hs List.not_mem_nil
      ctors := fun h => by cases h
      ctorsDef := fun h => by cases h
      exps := fun h => by cases h
      reps := fun h => by cases h
      sort := hs }
  rw [hE] at h
  exact h

/-- The closures that break the assumption are congruent. -/
theorem closure_congruent {O : Oracle} (hO : O.Sound) {Rep : Id → List Ty → Value → Prop} (z : Int) :
    CongruentFn O prog Rep [.adt "Q" []] (.base .int) (closure z) := by
  have app : ∀ {m : Int} (v : Value), 2 < m →
      fapply noGraph O prog m (closure z) [v] = .Ok (.IntV 1) := fun v hm => by
    rw [apply_closure hO hm (k := z + 1) (fun n hn => call_readFn rfl read_isRead hn (reads _)) v]
    simp only [show ¬ z + 1 = z by omega, ite_false]
  rintro vs vs' h1 h2 - n v hv
  match vs, vs', h1, h2 with
  | [a], [b], _, _ =>
    have h := (FMono.fapply_mono_all hO (Int.le_max_left n 3) _ _).ok hv
    rw [app a (by omega)] at h
    cases h
    exact ⟨3, _, app b (by omega), (alike_base hO).2 ⟨rfl, rfl, rfl⟩⟩

end Undisciplined

end Inox.Quotient
