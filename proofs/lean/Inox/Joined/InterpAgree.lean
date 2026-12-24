/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.TypedEval
public import Inox.Joined.LamsGeneric
import all Inox.Semantics

@[expose] public section


/-!
# Evaluation agrees across programs that differ only in their interpretations

Two programs that have the same functions, constructors, sorts, equality and totality, and differ
only in the interpretations of their uninterpreted functions (`AlikeBut`), evaluate a type-checked
expression, in an environment of values of type-checked closures (`CtxVA`), to the same values
(`eval_interps_iff`), if:

- their interpretations, at arguments of the types that the instances of `GT` give them, have the
  same values (`InterpsAgree`), maybe with more fuel in one of them;
- their oracles answer the questions that evaluation asks alike at such values (`OpsAgree`): the
  comparisons of values (`value_eq`, `set_contains`, `subset`, `bag_get`, `map_get`) and whether the
  propositions that evaluation assumes hold (`assumption_holds`).

Only the first program `P` types the values: the values that evaluation in the second gives are
those that it gives in `P`, so that they are typed there too (`tcva_eval_at`).

The proof is one statement for both directions (`evAgree`): evaluation in `P₁` with the oracle
`O₁` gives values that evaluation in `P₂` with `O₂` eventually gives too (`EvOk`), given that
what both give is typed in `P` (`TypedBy`). It goes by induction on the fuel of `P₁` and on the
size of the expression, as `tcva_step_s` does.
-/

namespace Inox.Joined
open Inox.Semantics

/-- `g` is `r` from some fuel on. -/
def EvIs {α : Type} (g : Int → Result α) (r : Result α) : Prop := ∃ N, ∀ m, N ≤ m → g m = r

theorem EvIs.exists {α : Type} {g : Int → Result α} {r : Result α} (h : EvIs g r) : ∃ m, g m = r :=
  let ⟨N, hN⟩ := h; ⟨N, hN N (Int.le_refl _)⟩

/-- A result that doesn't run out of fuel is eventually what it is, where more fuel never changes a
result but running out of fuel (`Le`). -/
theorem EvIs.of_mono {α : Type} {g : Int → Result α}
    (hg : ∀ n m, n ≤ m → Inox.Bridge.Le (g n) (g m)) {n : Int} (h : g n ≠ .OutOfFuel) :
    EvIs g (g n) :=
  ⟨n, fun m hm => by rcases hg n m hm with h' | h' <;> [exact absurd h' h; exact h']⟩

/-- The program with the interpretations `is`. -/
def withInterps : Program → List Interpretation → Program
  | .Program fs cs ss _ eq ft, is => .Program fs cs ss is eq ft

/-- `Q` has the functions, constructors, sorts, equality and totality of `P`: it differs from `P`
only in its interpretations. -/
def AlikeBut (P Q : Program) : Prop := Q = withInterps P (pIs Q)

theorem AlikeBut.refl (P : Program) : AlikeBut P P := by
  cases P; unfold AlikeBut; rfl

/-- The predicates of the assumptions that the evaluation of `e` may come to, also in the bodies of
its lambdas, are of `Q`. -/
def AsmsOk (Q : Expr → Prop) : Expr → Prop
  | .PropAssume p b => Q p ∧ AsmsOk Q b
  | .Let _ v b => AsmsOk Q v ∧ AsmsOk Q b
  | .Lambda _ b => AsmsOk Q b
  | e => ∀ a, (h : a ∈ valKids e) → AsmsOk Q a
termination_by e => sizeOf e
decreasing_by all_goals first | exact sizeOf_valKid (by assumption) | decreasing_tactic

/-- The interpretations of `P₂`, with the oracle `O₂`, eventually have the results that those of
`P₁` have with `O₁`, but running out of fuel, at arguments of the types of the instances of `GT`
whose bodies type check in `P`. -/
def InterpsAgree (A : Ask) (P : Program) (O₁ : Oracle) (P₁ : Program) (O₂ : Oracle) (P₂ : Program) :
    Prop :=
  ∀ GT, GTOk P GT → ∀ f tps Ts U, findInterp GT f tps = some (Ts, U) → ∀ tps0 tenv xs,
    erase_all (O₁.resolve_all tenv tps0) = tps → TCVLA A P (erase_all Ts) xs →
    ∀ n, callInterp O₁ P₁ true n f tps0 tenv xs ≠ .OutOfFuel →
      EvIs (fun m => callInterp O₂ P₂ true m f tps0 tenv xs) (callInterp O₁ P₁ true n f tps0 tenv xs)

/-- The oracle `O₂` with the program `P₂` eventually answers the questions that evaluation asks as
`O₁` does with `P₁`, at values of `TCVA A P`, but where `O₁` runs out of fuel: it compares them
alike, and assumes the propositions of `Q` that `O₁` assumes. -/
structure OpsAgree (A : Ask) (P : Program) (Q : Expr → Prop) (O₁ : Oracle) (P₁ : Program)
    (O₂ : Oracle) (P₂ : Program) : Prop where
  resolve : O₁.resolve = O₂.resolve
  resolve_all : O₁.resolve_all = O₂.resolve_all
  value_eq : ∀ T a b, TCVA A P T a → TCVA A P T b → ∀ n, O₁.value_eq P₁ n a b ≠ .OutOfFuel →
    EvIs (fun m => O₂.value_eq P₂ m a b) (O₁.value_eq P₁ n a b)
  set_contains : ∀ T xs a, (∀ x ∈ xs, TCVA A P T x) → TCVA A P T a →
    ∀ n, O₁.set_contains P₁ n xs a ≠ .OutOfFuel →
      EvIs (fun m => O₂.set_contains P₂ m xs a) (O₁.set_contains P₁ n xs a)
  subset : ∀ T xs ys, (∀ x ∈ xs, TCVA A P T x) → (∀ y ∈ ys, TCVA A P T y) →
    ∀ n, O₁.subset P₁ n xs ys ≠ .OutOfFuel →
      EvIs (fun m => O₂.subset P₂ m xs ys) (O₁.subset P₁ n xs ys)
  bag_get : ∀ T xs a, (∀ x k, BagEntry.BagEntry x k ∈ xs → TCVA A P T x) → TCVA A P T a →
    ∀ n, O₁.bag_get P₁ n xs a ≠ .OutOfFuel →
      EvIs (fun m => O₂.bag_get P₂ m xs a) (O₁.bag_get P₁ n xs a)
  map_get : ∀ K V xs k d, (∀ k w, MapEntry.MapEntry k w ∈ xs → TCVA A P K k ∧ TCVA A P V w) →
    TCVA A P K k → TCVA A P V d → ∀ n, O₁.map_get P₁ n xs k d ≠ .OutOfFuel →
      EvIs (fun m => O₂.map_get P₂ m xs k d) (O₁.map_get P₁ n xs k d)
  assumption_holds : ∀ e env, Q e → TCVA A P .PropType (.PropV e env) →
    O₁.assumption_holds P₁ env e = true → O₂.assumption_holds P₂ env e = true
  assumption_fails : ∀ e env, Q e → TCVA A P .PropType (.PropV e env) →
    O₁.assumption_holds P₁ env e = false → O₁.assumption_fails P₁ env e = true →
      O₂.assumption_holds P₂ env e = false ∧ O₂.assumption_fails P₂ env e = true

/-- The assumptions that evaluation may come to in the program `P` and in the closures that `A`
asks for are of `Q`. -/
structure AsmsIn (A : Ask) (P : Program) (Q : Expr → Prop) : Prop where
  fn : ∀ g nm tparams ids pts r body,
    lookup_fun (progFuns P) g = .Ok (.FunDef nm tparams ids pts r body) → AsmsOk Q body
  clo : ∀ T ps b env, A T (.ClosureV ps b env) → AsmsOk Q b

/-- What evaluation in `P₁` gives, where evaluation in `P₂` eventually gives it too, is typed in
`P`. -/
def TypedBy (A : Ask) (P : Program) (O₁ : Oracle) (P₁ : Program) (O₂ : Oracle) (P₂ : Program) :
    Prop :=
  ∀ n GT, GTOk P GT → ∀ σ Γ e T tys vs Γ0 vs0, tcE (pCs P) (pSs P) GT σ Γ e = some T →
    LamsAt A P GT σ Γ0 tys vs0 Γ e → Rooted Γ0 vs0 Γ vs → CtxVA A P Γ vs →
    CtxBound Γ vs e → TyAgree σ tys →
    ∀ v, eval O₁ P₁ true n (.Env tys vs) e = .Ok v →
      EvIs (fun m => eval O₂ P₂ true m (.Env tys vs) e) (.Ok v) → TCVA A P (erase T) v

/-- Evaluation with the fuel `n` in `P₁` gives type-checked expressions, in environments of values
of type-checked closures, results that evaluation in `P₂` eventually gives too, but where it runs
out of fuel. -/
def EvAgree (A : Ask) (P : Program) (Q : Expr → Prop) (O₁ : Oracle) (P₁ : Program) (O₂ : Oracle)
    (P₂ : Program) (n : Int) : Prop :=
  ∀ GT, GTOk P GT → ∀ σ Γ e T tys vs Γ0 vs0, tcE (pCs P) (pSs P) GT σ Γ e = some T →
    LamsAt A P GT σ Γ0 tys vs0 Γ e → Rooted Γ0 vs0 Γ vs → CtxVA A P Γ vs →
    CtxBound Γ vs e → TyAgree σ tys → AsmsOk Q e →
    eval O₁ P₁ true n (.Env tys vs) e ≠ .OutOfFuel →
      EvIs (fun m => eval O₂ P₂ true m (.Env tys vs) e) (eval O₁ P₁ true n (.Env tys vs) e)

/-! ## The operations on collections, which compare values with the oracle -/

section
variable {A : Ask} {P P₁ P₂ : Program} {Q : Expr → Prop} {O₁ O₂ : Oracle}
  (hops : OpsAgree A P Q O₁ P₁ O₂ P₂) {n : Int}
include hops

theorem ev_set_insert {T : Ty} {xs : List Value} {v : Value} (hx : ∀ x ∈ xs, TCVA A P T x)
    (hv : TCVA A P T v) (h : set_insert O₁ P₁ n xs v ≠ .OutOfFuel) :
    EvIs (fun m => set_insert O₂ P₂ m xs v) (set_insert O₁ P₁ n xs v) := by
  by_cases hc : contains_function v = true
  · exact ⟨0, fun m _ => by simp only [set_insert, hc, dite_true]⟩
  · have h1 : O₁.set_contains P₁ n (without_functions xs) v ≠ .OutOfFuel := fun e =>
      h (by simp [set_insert, hc, e])
    obtain ⟨N, hN⟩ := hops.set_contains T _ v (fun x hm => hx x (mem_without_functions.mp hm).1)
      hv n h1
    exact ⟨N, fun m hm => by simp only [set_insert, hc, hN m hm]⟩

theorem ev_set_insert_all {T : Ty} : ∀ {vs xs : List Value}, (∀ x ∈ xs, TCVA A P T x) →
    (∀ v ∈ vs, TCVA A P T v) → set_insert_all O₁ P₁ n xs vs ≠ .OutOfFuel →
    EvIs (fun m => set_insert_all O₂ P₂ m xs vs) (set_insert_all O₁ P₁ n xs vs)
  | [], _, _, _, _ => ⟨0, fun m _ => by simp only [set_insert_all]⟩
  | v :: vs, xs, hx, hv, h => by
    have h1 : set_insert O₁ P₁ n xs v ≠ .OutOfFuel := fun e => h (by simp [set_insert_all, e])
    obtain ⟨N1, hN1⟩ := ev_set_insert hops hx (hv v (.head _)) h1
    cases hz : set_insert O₁ P₁ n xs v with
    | Ok zs =>
      have h2 : set_insert_all O₁ P₁ n zs vs ≠ .OutOfFuel := fun e =>
        h (by simp [set_insert_all, hz, e])
      obtain ⟨N2, hN2⟩ := ev_set_insert_all (all_set_insert hz hx (hv v (.head _)))
        (fun w hw => hv w (.tail _ hw)) h2
      exact ⟨max N1 N2, fun m hm => by
        simp only [set_insert_all, hN1 m (by omega), hz, hN2 m (by omega)]⟩
    | Stuck => exact ⟨N1, fun m hm => by simp only [set_insert_all, hN1 m hm, hz]⟩
    | OutOfFuel => exact absurd hz h1

theorem ev_set_filter {T : Ty} {ws : List Value} {keep : Bool} (hw : ∀ w ∈ ws, TCVA A P T w) :
    ∀ {xs : List Value}, (∀ x ∈ xs, TCVA A P T x) → set_filter O₁ P₁ n xs ws keep ≠ .OutOfFuel →
    EvIs (fun m => set_filter O₂ P₂ m xs ws keep) (set_filter O₁ P₁ n xs ws keep)
  | [], _, _ => ⟨0, fun m _ => by simp only [set_filter]⟩
  | x :: xs, hx, h => by
    have h1 : O₁.set_contains P₁ n ws x ≠ .OutOfFuel := fun e => h (by simp [set_filter, e])
    obtain ⟨N1, hN1⟩ := hops.set_contains T ws x hw (hx x (.head _)) n h1
    cases hb : O₁.set_contains P₁ n ws x with
    | Ok b =>
      have h2 : set_filter O₁ P₁ n xs ws keep ≠ .OutOfFuel := fun e =>
        h (by simp [set_filter, hb, e])
      obtain ⟨N2, hN2⟩ := ev_set_filter hw (fun y hy => hx y (.tail _ hy)) h2
      exact ⟨max N1 N2, fun m hm => by
        simp only [set_filter, hN1 m (by omega), hb, hN2 m (by omega)]⟩
    | Stuck => exact ⟨N1, fun m hm => by simp only [set_filter, hN1 m hm, hb]⟩
    | OutOfFuel => exact absurd hb h1

theorem ev_bag_remove {T : Ty} {v : Value} (hv : TCVA A P T v) :
    ∀ {xs : List BagEntry}, (∀ x k, BagEntry.BagEntry x k ∈ xs → TCVA A P T x) →
    bag_remove O₁ P₁ n xs v ≠ .OutOfFuel →
    EvIs (fun m => bag_remove O₂ P₂ m xs v) (bag_remove O₁ P₁ n xs v)
  | [], _, _ => ⟨0, fun m _ => by simp only [bag_remove]⟩
  | .BagEntry x k :: xs, hx, h => by
    have h1 : O₁.value_eq P₁ n x v ≠ .OutOfFuel := fun e => h (by simp [bag_remove, e])
    obtain ⟨N1, hN1⟩ := hops.value_eq T x v (hx x k (.head _)) hv n h1
    have hx' : ∀ x k, BagEntry.BagEntry x k ∈ xs → TCVA A P T x := fun x k hm => hx x k (.tail _ hm)
    cases hb : O₁.value_eq P₁ n x v with
    | Ok b =>
      have h2 : bag_remove O₁ P₁ n xs v ≠ .OutOfFuel := fun e => h (by
        cases b <;> simp [bag_remove, hb, e])
      obtain ⟨N2, hN2⟩ := ev_bag_remove hv hx' h2
      exact ⟨max N1 N2, fun m hm => by
        simp only [bag_remove, hN1 m (by omega), hb, hN2 m (by omega)]⟩
    | Stuck => exact ⟨N1, fun m hm => by simp only [bag_remove, hN1 m hm, hb]⟩
    | OutOfFuel => exact absurd hb h1

theorem ev_bag_set {T : Ty} {v : Value} {k : Int} {xs : List BagEntry} (hv : TCVA A P T v)
    (hx : ∀ x k, BagEntry.BagEntry x k ∈ xs → TCVA A P T x) (h : bag_set O₁ P₁ n xs v k ≠ .OutOfFuel) :
    EvIs (fun m => bag_set O₂ P₂ m xs v k) (bag_set O₁ P₁ n xs v k) := by
  have h1 : bag_remove O₁ P₁ n xs v ≠ .OutOfFuel := fun e => h (by simp [bag_set, e])
  obtain ⟨N, hN⟩ := ev_bag_remove hops hv hx h1
  exact ⟨N, fun m hm => by simp only [bag_set, hN m hm]⟩

theorem ev_bag_merge {T : Ty} {op : BagOp} {ws : List BagEntry}
    (hw : ∀ x k, BagEntry.BagEntry x k ∈ ws → TCVA A P T x) :
    ∀ {xs acc : List BagEntry}, (∀ x k, BagEntry.BagEntry x k ∈ acc → TCVA A P T x) →
    (∀ x k, BagEntry.BagEntry x k ∈ xs → TCVA A P T x) →
    bag_merge O₁ P₁ n op acc xs ws ≠ .OutOfFuel →
    EvIs (fun m => bag_merge O₂ P₂ m op acc xs ws) (bag_merge O₁ P₁ n op acc xs ws)
  | [], _, _, _, _ => ⟨0, fun m _ => by simp only [bag_merge]⟩
  | .BagEntry x k :: xs, acc, ha, hx, h => by
    have h1 : O₁.bag_get P₁ n ws x ≠ .OutOfFuel := fun e => h (by simp [bag_merge, e])
    obtain ⟨N1, hN1⟩ := hops.bag_get T ws x hw (hx x k (.head _)) n h1
    cases hj : O₁.bag_get P₁ n ws x with
    | Ok j =>
      have h2 : bag_set O₁ P₁ n acc x (bag_combine op k j) ≠ .OutOfFuel := fun e =>
        h (by simp [bag_merge, hj, e])
      obtain ⟨N2, hN2⟩ := ev_bag_set hops (hx x k (.head _)) ha h2
      cases hz : bag_set O₁ P₁ n acc x (bag_combine op k j) with
      | Ok zs =>
        have h3 : bag_merge O₁ P₁ n op zs xs ws ≠ .OutOfFuel := fun e =>
          h (by simp [bag_merge, hj, hz, e])
        obtain ⟨N3, hN3⟩ := ev_bag_merge hw (all_bag_set_elems hz ha (hx x k (.head _)))
          (fun v j hm => hx v j (.tail _ hm)) h3
        exact ⟨max N1 (max N2 N3), fun m hm => by
          simp only [bag_merge, hN1 m (by omega), hj, hN2 m (by omega), hz, hN3 m (by omega)]⟩
      | Stuck => exact ⟨max N1 N2, fun m hm => by
          simp only [bag_merge, hN1 m (by omega), hj, hN2 m (by omega), hz]⟩
      | OutOfFuel => exact absurd hz h2
    | Stuck => exact ⟨N1, fun m hm => by simp only [bag_merge, hN1 m hm, hj]⟩
    | OutOfFuel => exact absurd hj h1

theorem ev_bag_add_all {T : Ty} :
    ∀ {xs acc : List BagEntry}, (∀ x k, BagEntry.BagEntry x k ∈ acc → TCVA A P T x) →
    (∀ x k, BagEntry.BagEntry x k ∈ xs → TCVA A P T x) → bag_add_all O₁ P₁ n acc xs ≠ .OutOfFuel →
    EvIs (fun m => bag_add_all O₂ P₂ m acc xs) (bag_add_all O₁ P₁ n acc xs)
  | [], _, _, _, _ => ⟨0, fun m _ => by simp only [bag_add_all]⟩
  | .BagEntry x k :: xs, acc, ha, hx, h => by
    have h1 : O₁.bag_get P₁ n acc x ≠ .OutOfFuel := fun e => h (by simp [bag_add_all, e])
    obtain ⟨N1, hN1⟩ := hops.bag_get T acc x ha (hx x k (.head _)) n h1
    cases hj : O₁.bag_get P₁ n acc x with
    | Ok j =>
      have h2 : bag_set O₁ P₁ n acc x (j + k) ≠ .OutOfFuel := fun e =>
        h (by simp [bag_add_all, hj, e])
      obtain ⟨N2, hN2⟩ := ev_bag_set hops (hx x k (.head _)) ha h2
      cases hz : bag_set O₁ P₁ n acc x (j + k) with
      | Ok zs =>
        have h3 : bag_add_all O₁ P₁ n zs xs ≠ .OutOfFuel := fun e =>
          h (by simp [bag_add_all, hj, hz, e])
        obtain ⟨N3, hN3⟩ := ev_bag_add_all (all_bag_set_elems hz ha (hx x k (.head _)))
          (fun v j hm => hx v j (.tail _ hm)) h3
        exact ⟨max N1 (max N2 N3), fun m hm => by
          simp only [bag_add_all, hN1 m (by omega), hj, hN2 m (by omega), hz, hN3 m (by omega)]⟩
      | Stuck => exact ⟨max N1 N2, fun m hm => by
          simp only [bag_add_all, hN1 m (by omega), hj, hN2 m (by omega), hz]⟩
      | OutOfFuel => exact absurd hz h2
    | Stuck => exact ⟨N1, fun m hm => by simp only [bag_add_all, hN1 m hm, hj]⟩
    | OutOfFuel => exact absurd hj h1

theorem ev_map_remove {K : Ty} {k : Value} (hk : TCVA A P K k) :
    ∀ {xs : List MapEntry}, (∀ x w, MapEntry.MapEntry x w ∈ xs → TCVA A P K x) →
    map_remove O₁ P₁ n xs k ≠ .OutOfFuel →
    EvIs (fun m => map_remove O₂ P₂ m xs k) (map_remove O₁ P₁ n xs k)
  | [], _, _ => ⟨0, fun m _ => by simp only [map_remove]⟩
  | .MapEntry x w :: xs, hx, h => by
    have h1 : O₁.value_eq P₁ n x k ≠ .OutOfFuel := fun e => h (by simp [map_remove, e])
    obtain ⟨N1, hN1⟩ := hops.value_eq K x k (hx x w (.head _)) hk n h1
    have hx' : ∀ x w, MapEntry.MapEntry x w ∈ xs → TCVA A P K x := fun x w hm => hx x w (.tail _ hm)
    cases hb : O₁.value_eq P₁ n x k with
    | Ok b =>
      have h2 : map_remove O₁ P₁ n xs k ≠ .OutOfFuel := fun e => h (by
        cases b <;> simp [map_remove, hb, e])
      obtain ⟨N2, hN2⟩ := ev_map_remove hk hx' h2
      exact ⟨max N1 N2, fun m hm => by
        simp only [map_remove, hN1 m (by omega), hb, hN2 m (by omega)]⟩
    | Stuck => exact ⟨N1, fun m hm => by simp only [map_remove, hN1 m hm, hb]⟩
    | OutOfFuel => exact absurd hb h1

theorem ev_map_put {K : Ty} {k v : Value} {xs : List MapEntry} (hk : TCVA A P K k)
    (hx : ∀ x w, MapEntry.MapEntry x w ∈ xs → TCVA A P K x) (h : map_put O₁ P₁ n xs k v ≠ .OutOfFuel) :
    EvIs (fun m => map_put O₂ P₂ m xs k v) (map_put O₁ P₁ n xs k v) := by
  have h1 : map_remove O₁ P₁ n xs k ≠ .OutOfFuel := fun e => h (by simp [map_put, e])
  obtain ⟨N, hN⟩ := ev_map_remove hops hk hx h1
  exact ⟨N, fun m hm => by simp only [map_put, hN m hm]⟩

theorem ev_map_without {K : Ty} {ks : List Value} (hks : ∀ k ∈ ks, TCVA A P K k) :
    ∀ {xs : List MapEntry}, (∀ x w, MapEntry.MapEntry x w ∈ xs → TCVA A P K x) →
    map_without O₁ P₁ n xs ks ≠ .OutOfFuel →
    EvIs (fun m => map_without O₂ P₂ m xs ks) (map_without O₁ P₁ n xs ks)
  | [], _, _ => ⟨0, fun m _ => by simp only [map_without]⟩
  | .MapEntry x w :: xs, hx, h => by
    have h1 : O₁.set_contains P₁ n ks x ≠ .OutOfFuel := fun e => h (by simp [map_without, e])
    obtain ⟨N1, hN1⟩ := hops.set_contains K ks x hks (hx x w (.head _)) n h1
    cases hb : O₁.set_contains P₁ n ks x with
    | Ok b =>
      have h2 : map_without O₁ P₁ n xs ks ≠ .OutOfFuel := fun e =>
        h (by simp [map_without, hb, e])
      obtain ⟨N2, hN2⟩ := ev_map_without hks (fun x w hm => hx x w (.tail _ hm)) h2
      exact ⟨max N1 N2, fun m hm => by
        simp only [map_without, hN1 m (by omega), hb, hN2 m (by omega)]⟩
    | Stuck => exact ⟨N1, fun m hm => by simp only [map_without, hN1 m hm, hb]⟩
    | OutOfFuel => exact absurd hb h1

theorem ev_map_take (hO₁ : O₁.SoundRest) {K V : Ty} {d : Value} (hd : TCVA A P V d)
    {xs : List MapEntry} (hx : ∀ k w, MapEntry.MapEntry k w ∈ xs → TCVA A P K k ∧ TCVA A P V w) :
    ∀ {ks : List Value} {acc : List MapEntry}, (∀ k ∈ ks, TCVA A P K k) →
    (∀ k w, MapEntry.MapEntry k w ∈ acc → TCVA A P K k ∧ TCVA A P V w) →
    map_take O₁ P₁ n acc ks xs d ≠ .OutOfFuel →
    EvIs (fun m => map_take O₂ P₂ m acc ks xs d) (map_take O₁ P₁ n acc ks xs d)
  | [], _, _, _, _ => ⟨0, fun m _ => by simp only [map_take]⟩
  | k :: ks, acc, hk, ha, h => by
    have h1 : O₁.map_get P₁ n xs k d ≠ .OutOfFuel := fun e => h (by simp [map_take, e])
    obtain ⟨N1, hN1⟩ := hops.map_get K V xs k d hx (hk k (.head _)) hd n h1
    cases hv : O₁.map_get P₁ n xs k d with
    | Ok v =>
      have h2 : map_put O₁ P₁ n acc k v ≠ .OutOfFuel := fun e => h (by simp [map_take, hv, e])
      obtain ⟨N2, hN2⟩ := ev_map_put hops (hk k (.head _)) (fun x w hm => (ha x w hm).1) h2
      cases hz : map_put O₁ P₁ n acc k v with
      | Ok zs =>
        have h3 : map_take O₁ P₁ n zs ks xs d ≠ .OutOfFuel := fun e =>
          h (by simp [map_take, hv, hz, e])
        have hv' : TCVA A P V v := all_map_get hO₁ hd hv fun k w hm => (hx k w hm).2
        obtain ⟨N3, hN3⟩ := ev_map_take hO₁ hd hx (fun j hj => hk j (.tail _ hj))
          (all_map_put_kv (p := fun k w => TCVA A P K k ∧ TCVA A P V w) hz ha ⟨hk k (.head _), hv'⟩) h3
        exact ⟨max N1 (max N2 N3), fun m hm => by
          simp only [map_take, hN1 m (by omega), hv, hN2 m (by omega), hz, hN3 m (by omega)]⟩
      | Stuck => exact ⟨max N1 N2, fun m hm => by
          simp only [map_take, hN1 m (by omega), hv, hN2 m (by omega), hz]⟩
      | OutOfFuel => exact absurd hz h2
    | Stuck => exact ⟨N1, fun m hm => by simp only [map_take, hN1 m hm, hv]⟩
    | OutOfFuel => exact absurd hv h1

end

section
variable {A : Ask} {P P₁ P₂ : Program} {Q : Expr → Prop} {O₁ O₂ : Oracle}

/-- Evaluation in `P₁` gives results that evaluation in `P₂` eventually gives, at every fuel. -/
theorem evAgree [EvalAdmits A P] (hO₁ : O₁.SoundRest) (h₁ : AlikeBut P P₁) (h₂ : AlikeBut P P₂)
    (hops : OpsAgree A P Q O₁ P₁ O₂ P₂) (hI : InterpsAgree A P O₁ P₁ O₂ P₂)
    (hQ : AsmsIn A P Q) (hT : TypedBy A P O₁ P₁ O₂ P₂) (n : Int) : EvAgree A P Q O₁ P₁ O₂ P₂ n := by
  sorry

end

section
variable {A : Ask} {Q : Expr → Prop} {O O' : Oracle} {P P' : Program}

/-- **Evaluation agrees across interpretations.** Where `P'` differs from `P` only in its
interpretations, which have the same results as those of `P` at arguments of their types, and the
oracles answer alike at values of `TCVA A P`, a type-checked expression, in an environment of
such values, has the same results in both programs but running out of fuel, maybe with
different fuels: the same values, and it gets stuck in one where it gets stuck in the other. -/
theorem eval_interps_iff [EvalAdmits A P] [CollsOk A O P] (hO : O.SoundRest) (hO' : O'.SoundRest)
    (hM : CallMono O P) (hP : AlikeBut P P') (hops : OpsAgree A P Q O P O' P')
    (hops' : OpsAgree A P Q O' P' O P) (hI : InterpsAgree A P O P O' P')
    (hI' : InterpsAgree A P O' P' O P) (hQ : AsmsIn A P Q)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {σ Γ : List (Id × Ty)}
    {e : Expr} {T : Ty} {tys : List TypeBinding} {vs vs0 : List Binding} {Γ0 : List (Id × Ty)}
    (hok : tcE (pCs P) (pSs P) GT σ Γ e = some T) (hL : LamsAt A P GT σ Γ0 tys vs0 Γ e)
    (hR : Rooted Γ0 vs0 Γ vs) (hE : CtxVA A P Γ vs) (hB : CtxBound Γ vs e)
    (hag : TyAgree σ tys) (he : AsmsOk Q e) (r : Result Value) (hr : r ≠ .OutOfFuel) :
    (∃ n, eval O P true n (.Env tys vs) e = r) ↔ ∃ n, eval O' P' true n (.Env tys vs) e = r := by
  have hT : TypedBy A P O P O' P' := fun n GT hGT σ Γ e T tys vs Γ0 vs0 hok hL hR hE hB hag v hv _ =>
    tcva_eval_at hO hM n GT hGT σ Γ e T tys vs Γ0 vs0 hok hL hR hE hB hag v hv
  have hT' : TypedBy A P O' P' O P := fun _ GT hGT σ Γ e T tys vs Γ0 vs0 hok hL hR hE hB hag v _ hv =>
    let ⟨N, hN⟩ := hv
    tcva_eval_at hO hM N GT hGT σ Γ e T tys vs Γ0 vs0 hok hL hR hE hB hag v (hN N (Int.le_refl _))
  constructor
  · rintro ⟨n, rfl⟩
    exact (evAgree hO (AlikeBut.refl P) hP hops hI hQ hT n GT hGT σ Γ e T tys vs Γ0 vs0 hok hL hR hE
      hB hag he hr).exists
  · rintro ⟨n, rfl⟩
    exact (evAgree hO' hP (AlikeBut.refl P) hops' hI' hQ hT' n GT hGT σ Γ e T tys vs Γ0 vs0 hok hL hR
      hE hB hag he hr).exists

/-- Termination agrees across interpretations. -/
theorem eval_interps_terminates [EvalAdmits A P] [CollsOk A O P] (hO : O.SoundRest)
    (hO' : O'.SoundRest) (hM : CallMono O P) (hP : AlikeBut P P') (hops : OpsAgree A P Q O P O' P')
    (hops' : OpsAgree A P Q O' P' O P) (hI : InterpsAgree A P O P O' P')
    (hI' : InterpsAgree A P O' P' O P) (hQ : AsmsIn A P Q)
    {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {σ Γ : List (Id × Ty)}
    {e : Expr} {T : Ty} {tys : List TypeBinding} {vs vs0 : List Binding} {Γ0 : List (Id × Ty)}
    (hok : tcE (pCs P) (pSs P) GT σ Γ e = some T) (hL : LamsAt A P GT σ Γ0 tys vs0 Γ e)
    (hR : Rooted Γ0 vs0 Γ vs) (hE : CtxVA A P Γ vs) (hB : CtxBound Γ vs e)
    (hag : TyAgree σ tys) (he : AsmsOk Q e) :
    (∃ n, eval O P true n (.Env tys vs) e ≠ .OutOfFuel) ↔
      ∃ n, eval O' P' true n (.Env tys vs) e ≠ .OutOfFuel := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨m, hm⟩ := (eval_interps_iff hO hO' hM hP hops hops' hI hI' hQ hGT hok hL hR hE hB hag he
      _ hn).1 ⟨n, rfl⟩
    exact ⟨m, hm ▸ hn⟩
  · rintro ⟨n, hn⟩
    obtain ⟨m, hm⟩ := (eval_interps_iff hO hO' hM hP hops hops' hI hI' hQ hGT hok hL hR hE hB hag he
      _ hn).2 ⟨n, rfl⟩
    exact ⟨m, hm ▸ hn⟩

end

end Inox.Joined
