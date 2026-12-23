/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.StuckValues

/-!
# The simulation of the link, as one property

What the link theorem establishes of the graph `G` that it chooses: expressions of the input have
the values of the expressions that they are lowered to (`LinkSim.low`), the graph answers the codes
of function values as their applications do (`LinkSim.app`) and the calls of the functions that
lift lambdas with their codes (`LinkSim.vals`), and the variables of the query that
name lambdas have the codes of closures of these lambdas, of the values of the variables that they
capture (`LamVar`).
-/

namespace Inox.Lowered

open Inox.Semantics Inox.Bridge

/-- Bindings do not run out of fuel. -/
theorem bind_all_ne_oof : ∀ (ps : List Id) (vs : List Value), bind_all ps vs ≠ .OutOfFuel
  | [], [] | [], _ :: _ | _ :: _, [] => by simp [bind_all]
  | p :: ps, v :: vs => by
    have := bind_all_ne_oof ps vs
    simp only [bind_all]
    split
    · simp
    · simp
    · next h => exact absurd h this

/-- The interpretations of functions are found without fuel. -/
theorem lookup_interpretation_ne_oof : ∀ (is : List Interpretation) (f : Id) (θ : List Ty),
    lookup_interpretation is f θ ≠ .OutOfFuel
  | [], _, _ => by simp [lookup_interpretation]
  | i :: is, f, θ => by
    have := lookup_interpretation_ne_oof is f θ
    unfold lookup_interpretation
    repeat' split
    all_goals simp_all

/-- The graph `G` answers the codes of function values only where their applications have
values. -/
def AppRefl (G : Graph) (O : Oracle) (Ps : Program) (S : LSig) (C : Codes) (Cd : Id → Value → Prop)
    (CT : DCodes) : Prop :=
  ∀ g ks k, S.apps g = some (ks, k) →
    ∀ w, Cd g w → ∀ w', (∀ ps b e, w = .ClosureV ps b e →
      ∃ j B, w' = .IntV j ∧ codesAt CT g C j = some B ∧ B w) →
    ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
    ∃ gg, G g = some gg ∧ ∀ r, gg (w' :: vs') = .Ok r → ∃ n v, fapply noGraph O Ps n w vs = .Ok v

/-- The calls of the uninterpreted function `f` at the type arguments `θ` are lowered to applications
of the function value `c`, by calls of `g`. -/
def LSig.UnintAt (S : LSig) (f : Id) (θ : List Ty) (c g : Id) : Prop :=
  (θ = [] ∧ S.unints f = some (c, g)) ∨ S.unintsT f θ = some (c, g)

/-- The graph `G` answers the applications that calls of uninterpreted functions are lowered to only
where these calls have values. -/
def UnintRefl (G : Graph) (O : Oracle) (Ps : Program) (S : LSig) (C : Codes)
    (Cd : Id → Value → Prop) (CT : DCodes) : Prop :=
  ∀ f θ c g, S.UnintAt f θ c g → ∃ gc j, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
    ∀ ks k, S.apps g = some (ks, k) →
    ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
    ∃ gg, G g = some gg ∧ ∀ r, gg (.IntV j :: vs') = .Ok r → ∃ n v, unintEvalAt O Ps n f θ vs = .Ok v

/-- The expressions of the program `Ps` have the values of those of `P` that they are lowered to, in
the bodies of polymorphic functions at an instance `Θ` too, and the operations on values get stuck
only where those that they are lowered to do. Where `G` answers the codes of function values only
where they have values, it does so for uninterpreted functions too. -/
structure OpSim (G : Graph) (O : Oracle) (P Ps : Program) (S : LSig) (C : Codes)
    (Cd : Id → Value → Prop) (CT : DCodes) : Prop where
  low : ∀ {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK},
    Lowers (S.at Θ) Γ e e' k → ∀ {B : Int} {env env' : Env},
    EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT → TyOk O Θ env →
    ∀ fuel v, feval noGraph O Ps fuel env e = .Ok v →
    Has S.kinds Cd k v ∧ ∃ v', VK S.cmap C k v v' CT ∧
      ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' e' = .Ok v'
  stuck : CtorsNoInv Ps S → ∀ {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {e e' : Expr}
    {k : LK}, Lowers (S.vals.at Θ) Γ e e' k → ∀ {B : Int} {env env' : Env},
    EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT → TyOk O Θ env → ∀ {fuel : Int},
    fevalA noAsm noGraph O Ps fuel env e = .Stuck → ∃ m : Int, feval G O P m env' e' = .Stuck
  unints : AppRefl G O Ps S C Cd CT → UnintRefl G O Ps S C Cd CT

/-- The signature at an instance simulates as the signature does. -/
theorem OpSim.at {G : Graph} {O : Oracle} {P Ps : Program} {S : LSig} {C : Codes}
    {Cd : Id → Value → Prop} {CT : DCodes} (h : OpSim G O P Ps S C Cd CT) (Θ : List (Id × Ty)) :
    OpSim G O P Ps (S.at Θ) C Cd CT := ⟨h.low, h.stuck, h.unints⟩

/-- The expressions of the program `Ps` have the values of those of `P` that they are lowered to
(`Lowers`) under conditions that hold, where the graph `G` answers the free functions of `P`, and `G` answers the codes of
the function values of `Ps`. -/
structure LinkSim (G : Graph) (O : Oracle) (P Ps : Program) (S : LSig) (C : Codes)
    (Cd : Id → Value → Prop) (CT : DCodes) : Prop where
  low : ∀ {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK}, Lowers S Γ e e' k →
    ∀ {B : Int} {env env' : Env}, EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT →
    env_types env = [] → ∀ fuel v, feval noGraph O Ps fuel env e = .Ok v →
    Has S.kinds Cd k v ∧ ∃ v', VK S.cmap C k v v' CT ∧
      ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' e' = .Ok v'
  app : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w → ∀ j B, codesAt CT g C j = some B →
    B w → ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
    ∀ fuel r, fapply noGraph O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
      ∃ r', VK S.cmap C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r'
  eqk : ∀ k, eqLK S.eqSorts S.clSorts k = true → EqK O Ps P S.kinds Cd S.cmap C CT k
  vals : ValuesOk CT S C Cd G O Ps
  ops : OpSim G O P Ps S C Cd CT

/-- Values of the kinds whose equality the lowering keeps compare as their lowerings do, where
`Ctors` holds. -/
theorem eqK_link {O : Oracle} (hO : O.Sound) {P Ps : Program} {S : LSig} {C : Codes}
    {Cd : Id → Value → Prop} {CT : DCodes} (hC : Ctors Ps P S) :
    ∀ k, eqLK S.eqSorts S.clSorts k = true → EqK O Ps P S.kinds Cd S.cmap C CT k :=
  fun _ hk _ _ _ _ _ _ ha hb ra rb hr =>
    eq_kept (K := S.cmap) hO hC.ctorInj hC.eqKinds hC.clKinds hC.clSrc hC.noEq hk ⟨ha, ra⟩ ⟨hb, rb⟩ hr

/-- The variable `x` that a lambda captures has the value `w` of the input, of the kind that `kd`
gives `x`, and the query passes `v` for it, which `w` is lowered to at this kind. -/
def CapVal (S : LSig) (C : Codes) (Cd : Id → Value → Prop) (CT : DCodes) (kd : Id → LK)
    (x : Id) (w v : Value) : Prop :=
  Has S.kinds Cd (kd x) w ∧ VK S.cmap C (kd x) w v CT

/-- The variable `c` of the query has in `bs'` the value `val` of the code of a closure of the
lambda of the parameters `ps` and the body `b`, whose applications the function `h` calls, in an
environment where each variable of the input of `as` has a value that is lowered to that of the
variable of the query that it is paired with. The code is `code` of these values of the query. -/
def LamVar (S : LSig) (C : Codes) (Cd : Id → Value → Prop) (CT : DCodes) (kd : Id → LK)
    (val : Int → Value) (code : List Value → Int) (bs' : List Binding) (c : Id) (ps : List Param)
    (b : Expr) (h : Id) (as : List (Id × Id)) : Prop :=
  ∃ vs ws B, lookup_var bs' c = .Ok (val (code ws)) ∧ codesAt CT h C (code ws) = some B ∧
    B (.ClosureV ps b (.Env [] vs)) ∧ Cd h (.ClosureV ps b (.Env [] vs)) ∧
    List.Forall₂ (fun p v => ∃ w, lookup_var vs p.1 = .Ok w ∧ lookup_var bs' p.2 = .Ok v ∧
      CapVal S C Cd CT kd p.1 w v) as ws

/-- Closures that apply a code through a function are of one function and one code. -/
theorem mkClo_code {h h' : Id} {ps qs : List Param} {j k : Int} (he : mkClo h ps j = mkClo h' qs k) :
    h = h' ∧ j = k := by
  simp only [mkClo, Value.ClosureV.injEq, Expr.FunctionInvocation.injEq, List.cons.injEq,
    Expr.IntegerLiteral.injEq] at he
  exact ⟨he.2.1.1, he.2.1.2.2.1⟩

end Inox.Lowered
