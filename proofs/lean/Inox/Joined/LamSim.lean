/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.Check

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

variable {Gs : Graph}

/-- The expressions of the program `Ps` have the values of those of `P` that they are lowered to
(`Lowers`) under conditions that hold, where the graph `G` answers the free functions of `P`, and `G` answers the codes of
the function values of `Ps`. -/
structure LinkSim (Gs G : Graph) (O : Oracle) (P Ps : Program) (S : LSig) (C : Codes)
    (Cd : Vals) (CT : DCodes) : Prop where
  low : ∀ {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK}, Lowers S Γ e e' k →
    ∀ {B : Int} {env env' : Env}, EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT →
    env_types env = [] → ∀ fuel v, feval Gs O Ps fuel env e = .Ok v →
    Has S.kinds Cd k v ∧ ∃ v', VK S.cmap C k v v' CT ∧
      ∃ B' : Int, ∀ f, B' ≤ f → feval G O P f env' e' = .Ok v'
  app : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w → ∀ j B, codesAt CT g C j = some B →
    B w → ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.cmap C ks vs vs' CT →
    ∀ fuel r, fapply Gs O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
      ∃ r', VK S.cmap C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r'
  eqk : ∀ k, eqLK S.eqSorts S.clSorts k = true → EqK O Ps P S.kinds Cd S.cmap C CT k
  vals : ValuesOk CT S C Cd Gs G O Ps

/-- `Source` of the signature without the functions and the fields that it only has where their results or
their values are typed. -/
theorem Source.base {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {C : Codes} {Cd : Vals}
    {CT : DCodes} (h : Source Gs G O Ps P S C Cd CT)
    (hr : ∀ f o x, S.rfuns f o = some x → S.funs f o = some x) :
    Source Gs G O Ps P S.base C Cd CT :=
  { h with ans := fun f o g ks k hs hf => h.ans f o g ks k hs (hr f o _ hf) }

mutual
theorem clK_mono {E F F' : Id → Bool} (hF : ∀ s, F s = true → F' s = true) :
    ∀ {k : LK}, clK E F k = true → clK E F' k = true
  | .mset _ e, h => clK_mono hF (k := e) h
  | .mmap _ _ k w, h => by
    simp only [clK, Bool.and_eq_true] at h ⊢; exact ⟨h.1, clK_mono hF h.2⟩
  | .tuple ks, h => clKs_mono hF (ks := ks) h
  | .data _, h => hF _ h
  | .int, _ | .bool, _ | .real, _ | .bv _ _, _ | .str, _ | .char, _ | .unit, _ | .wrap _, _
  | .sbv _, _ | .fp _ _, _ | .rm, _ | .code _, _ => rfl
  | .prim, h | .any, h | .fn _ _, h | .tupd _ _, h => by simp [clK] at h
theorem clKs_mono {E F F' : Id → Bool} (hF : ∀ s, F s = true → F' s = true) :
    ∀ {ks : List LK}, clKs E F ks = true → clKs E F' ks = true
  | [], _ => rfl
  | k :: ks, h => by
    simp only [clKs, Bool.and_eq_true] at h ⊢; exact ⟨clK_mono hF h.1, clKs_mono hF h.2⟩
end

mutual
/-- The equality of more datatypes keeps that of more kinds. -/
theorem eqLK_mono {E F F' : Id → Bool} (hF : ∀ s, F s = true → F' s = true) :
    ∀ {k : LK}, eqLK E F k = true → eqLK E F' k = true
  | .mset _ e, h => clK_mono hF (k := e) h
  | .mmap _ _ k w, h => by
    simp only [eqLK, Bool.and_eq_true] at h ⊢; exact ⟨h.1, clK_mono hF h.2⟩
  | .tuple ks, h | .tupd _ ks, h => eqLKs_mono hF (ks := ks) h
  | .data _, h => hF _ h
  | .int, _ | .bool, _ | .real, _ | .bv _ _, _ | .str, _ | .char, _ | .unit, _ | .wrap _, _
  | .sbv _, _ | .fp _ _, _ | .rm, _ | .code _, _ | .prim, _ => rfl
  | .any, h | .fn _ _, h => by simp [eqLK] at h
theorem eqLKs_mono {E F F' : Id → Bool} (hF : ∀ s, F s = true → F' s = true) :
    ∀ {ks : List LK}, eqLKs E F ks = true → eqLKs E F' ks = true
  | [], _ => rfl
  | k :: ks, h => by
    simp only [eqLKs, Bool.and_eq_true] at h ⊢; exact ⟨eqLK_mono hF h.1, eqLKs_mono hF h.2⟩
end

/-- Values of the kinds whose equality the lowering keeps compare as their lowerings do. -/
theorem eqK_link {O : Oracle} (hO : O.Sound) {P Ps : Program} {S : LSig} {C : Codes}
    {Cd : Vals} {CT : DCodes} (hK : KeepsEq O Ps P S.kinds Cd S.cmap C CT S.eqSorts S.clSorts) :
    ∀ k, eqLK S.eqSorts S.clSorts k = true → EqK O Ps P S.kinds Cd S.cmap C CT k :=
  fun _ hk _ _ _ _ _ _ ha hb ra rb hr => eq_kept hO hK hk ⟨ha, ra⟩ ⟨hb, rb⟩ hr

/-- The variable `x` that a lambda captures has the value `w` of the input, of the kind that `kd`
gives `x`, and the query passes `v` for it, which `w` is lowered to at this kind. -/
def CapVal (S : LSig) (C : Codes) (Cd : Vals) (CT : DCodes) (kd : Id → LK)
    (x : Id) (w v : Value) : Prop :=
  Has S.kinds Cd (kd x) w ∧ VK S.cmap C (kd x) w v CT

/-- The variable `c` of the query has in `bs'` the value `val` of the code of a closure of the
lambda of the parameters `ps` and the body `b`, whose applications the function `h` calls, in an
environment where each variable of the input of `as` has a value that is lowered to that of the
variable of the query that it is paired with. The code is `code` of these values of the query. -/
def LamVar (S : LSig) (C : Codes) (Cd : Vals) (CT : DCodes) (kd : Id → LK)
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
