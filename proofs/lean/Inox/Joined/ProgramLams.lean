/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Admitting
import Inox.Joined.AdmissibleIff
import Inox.Joined.TcvEquiv
import Inox.Joined.TypedClosures

/-!
# The lambdas that a program comes to

The semantics admits the closures of the lambdas that its oracle lists for the program
(`O.lambdas P`), each with the types of its free variables. `progLams P` lists those that
evaluating the bodies of the functions of `P` and of its interpretations comes to, and those that
evaluating the bodies of these lambdas comes to: the list is closed (`progLams_closed`). The types
of the variables that `let` binds are those that the type check gives, which don't depend on the
instances of functions that it reads (`tcE_unique`).
-/

namespace Inox.Joined

open Inox.Semantics
open Inox.Bridge (lookup_fun_mem)
open Classical

/-- The type check gives an expression one type, whatever consistent instances it reads. -/
theorem tcE_unique {P : Program} {GT GT' : List (Callee × List Ty × List Ty × Ty)} (h : GTOk P GT)
    (h' : GTOk P GT') {σ Γ : List (Id × Ty)} {e : Expr} {T T' : Ty}
    (hT : tcE (pCs P) (pSs P) GT σ Γ e = some T) (hT' : tcE (pCs P) (pSs P) GT' σ Γ e = some T') :
    T = T' := by
  have h1 := tcE_mono (instAgree_append GT GT') e Γ T hT
  rw [tcE_mono (instAgree_shadow_gt h h') e Γ T' hT'] at h1
  exact (Option.some.inj h1).symm

/-- The type that the type check gives `a`, with some consistent instances of functions. -/
noncomputable def someTy (P : Program) (Γ : List (Id × Ty)) (a : Expr) : Ty :=
  if h : ∃ U GT, GTOk P GT ∧ tcE (pCs P) (pSs P) GT [] Γ a = some U then h.choose else .UnitType

theorem someTy_eq {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    {Γ : List (Id × Ty)} {a : Expr} {U : Ty} (h : tcE (pCs P) (pSs P) GT [] Γ a = some U) :
    someTy P Γ a = U := by
  have he : ∃ U GT, GTOk P GT ∧ tcE (pCs P) (pSs P) GT [] Γ a = some U := ⟨U, GT, hGT, h⟩
  unfold someTy
  rw [dif_pos he]
  obtain ⟨GT', h1, h2⟩ := he.choose_spec
  exact tcE_unique h1 hGT h2 h

/-- The context of the body of a lambda in the context `Γ`. -/
def lamCtx (ps : List Param) (Γ : List (Id × Ty)) : List (Id × Ty) :=
  (param_ids ps).zip (erase_all (param_types ps)) ++ Γ

/-- The types of the free variables of a lambda in the context `Γ`. -/
def lamFree (Γ : List (Id × Ty)) (ps : List Param) (b : Expr) : List Param :=
  freeCtx (.Lambda ps b) (eCtx Γ)

/-- The lambdas that evaluating `e` in the context `Γ` comes to, those that evaluating their bodies
in the context of their free variables comes to, and so on, each with its context, for an expression
smaller than the number. -/
noncomputable def lamsOf (P : Program) : Nat → List (Id × Ty) → Expr →
    List (List (Id × Ty) × List Param × Expr)
  | 0, _, _ => []
  | n + 1, Γ, .Lambda ps b => (Γ, ps, b) :: lamsOf P n (lamCtx ps (ctxL (lamFree Γ ps b))) b
  | n + 1, Γ, .Let y a c => lamsOf P n Γ a ++ lamsOf P n ((y, someTy P Γ a) :: Γ) c
  | n + 1, Γ, e => (valKids e).flatMap (lamsOf P n Γ)

theorem sizeOf_valKid {a e : Expr} (h : a ∈ valKids e) : sizeOf a < sizeOf e := by
  have hp : ∀ {es : List ExprPair}, a ∈ es.flatMap (fun | .ExprPair a b => [a, b]) →
      sizeOf a < sizeOf es := by
    intro es h
    obtain ⟨⟨c, d⟩, hm, h⟩ := List.mem_flatMap.1 h
    have := List.sizeOf_lt_of_mem hm
    simp only [ExprPair.ExprPair.sizeOf_spec] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> omega
  cases e <;> simp only [valKids, List.mem_cons, List.not_mem_nil, or_false] at h
  all_goals first
    | exact absurd h id
    | (simp; first
        | (rcases h with rfl | rfl | rfl | rfl <;> omega)
        | (rcases h with rfl | rfl | rfl <;> omega)
        | (rcases h with rfl | rfl <;> omega)
        | (subst h; omega)
        | (have := List.sizeOf_lt_of_mem h; omega)
        | (have := hp h; omega)
        | (rcases h with rfl | h
           · omega
           · first | (have := List.sizeOf_lt_of_mem h; omega) | (have := hp h; omega)))

theorem lamsOf_kid {P : Program} {n : Nat} {Γ : List (Id × Ty)} {a e : Expr} (h : a ∈ valKids e) :
    lamsOf P n Γ a ⊆ lamsOf P (n + 1) Γ e := by
  intro x hx
  cases e <;> first
    | exact absurd h (by simp [valKids])
    | exact List.mem_flatMap.2 ⟨a, h, hx⟩

/-- `lamsOf` has the lambdas that evaluating the expression comes to. -/
theorem lamsOf_of_lamIn {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)}
    (hGT : GTOk P GT) {Γ Δ : List (Id × Ty)} {e : Expr} {ps : List Param} {b : Expr}
    (h : LamIn P GT [] Γ e Δ ps b) : ∀ {n : Nat}, sizeOf e < n → (Δ, ps, b) ∈ lamsOf P n Γ e := by
  induction h with
  | lam => rintro (_ | n) hn
           · omega
           · exact .head _
  | kid ha _ ih =>
    rintro (_ | n) hn
    · omega
    · exact lamsOf_kid ha (ih (by have := sizeOf_valKid ha; omega))
  | letV ha _ ih =>
    rintro (_ | n) hn
    · omega
    · simp only [Expr.Let.sizeOf_spec] at hn
      simp only [lamsOf, someTy_eq hGT ha]
      exact List.mem_append_right _ (ih (by omega))
  | letA _ ih =>
    rintro (_ | n) hn
    · omega
    · simp only [Expr.Let.sizeOf_spec] at hn
      exact List.mem_append_left _ (ih (by omega))

/-- `lamsOf` has all of the lambdas of the bodies of those that it has. -/
theorem lamsOf_body {P : Program} : ∀ {n : Nat} {Γ Δ : List (Id × Ty)} {e : Expr} {ps : List Param}
    {b : Expr}, sizeOf e < n → (Δ, ps, b) ∈ lamsOf P n Γ e →
      ∃ m, sizeOf b < m ∧ lamsOf P m (lamCtx ps (ctxL (lamFree Δ ps b))) b ⊆ lamsOf P n Γ e
  | 0, _, _, _, _, _, hn, _ => by omega
  | n + 1, Γ, Δ, e, ps, b, hn, h => by
    have hk : ∀ {a : Expr}, a ∈ valKids e → (Δ, ps, b) ∈ lamsOf P n Γ a →
        ∃ m, sizeOf b < m ∧ lamsOf P m (lamCtx ps (ctxL (lamFree Δ ps b))) b ⊆ lamsOf P (n + 1) Γ e := fun ha hm =>
      have ⟨m, h1, h2⟩ := lamsOf_body (by have := sizeOf_valKid ha; omega) hm
      ⟨m, h1, h2.trans (lamsOf_kid ha)⟩
    cases e
    case Lambda qs c =>
      simp only [Expr.Lambda.sizeOf_spec] at hn
      rcases List.mem_cons.1 h with h | h
      · cases h; exact ⟨n, by omega, List.subset_cons_self _ _⟩
      · obtain ⟨m, h1, h2⟩ := lamsOf_body (by omega) h
        exact ⟨m, h1, h2.trans (List.subset_cons_self _ _)⟩
    case Let y a c =>
      simp only [Expr.Let.sizeOf_spec] at hn
      rcases List.mem_append.1 h with h | h
      · obtain ⟨m, h1, h2⟩ := lamsOf_body (by omega) h
        exact ⟨m, h1, h2.trans (List.subset_append_left _ _)⟩
      · obtain ⟨m, h1, h2⟩ := lamsOf_body (by omega) h
        exact ⟨m, h1, h2.trans (List.subset_append_right _ _)⟩
    all_goals
      obtain ⟨a, ha, hm⟩ := List.mem_flatMap.1 h
      exact hk ha hm

/-- The entry of the list of lambdas for a lambda in a context. -/
def lamEntry : List (Id × Ty) × List Param × Expr → LambdaEntry
  | (Δ, ps, b) => .LambdaEntry ps b (lamFree Δ ps b)

/-- The lambdas that evaluating `e` in the context `Γ` comes to, directly or in the bodies of
others. -/
noncomputable def lamsAll (P : Program) (Γ : List (Id × Ty)) (e : Expr) :
    List (List (Id × Ty) × List Param × Expr) := lamsOf P (sizeOf e + 1) Γ e

/-- The lambdas that evaluating the bodies of functions and interpretations of `P` comes to, directly
or in the bodies of others. -/
noncomputable def progLams (P : Program) : List (List (Id × Ty) × List Param × Expr) :=
  (progFuns P).flatMap (fun | .FunDef _ _ ids pts _ body => lamsAll P (ids.zip (erase_all pts)) body) ++
    (pIs P).flatMap fun | .Interpretation _ _ ps pts _ body => lamsAll P (ps.zip (erase_all pts)) body

theorem progLams_fn {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    {g nm : Id} {tparams ids : List Id} {pts : List Ty} {r : Ty} {body : Expr}
    (hg : lookup_fun (progFuns P) g = .Ok (.FunDef nm tparams ids pts r body))
    {Δ : List (Id × Ty)} {ps : List Param} {b : Expr}
    (h : LamIn P GT [] (ids.zip (erase_all pts)) body Δ ps b) : (Δ, ps, b) ∈ progLams P :=
  List.mem_append_left _ (List.mem_flatMap.2 ⟨_, lookup_fun_mem hg,
    lamsOf_of_lamIn hGT h (Nat.lt_succ_self _)⟩)

theorem progLams_interp {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)}
    (hGT : GTOk P GT) {f : Id} {us : List Ty} {qs : List Id} {pts : List Ty} {r : Ty} {body : Expr}
    (hf : Interpretation.Interpretation f us qs pts r body ∈ pIs P)
    {Δ : List (Id × Ty)} {ps : List Param} {b : Expr}
    (h : LamIn P GT [] (qs.zip (erase_all pts)) body Δ ps b) : (Δ, ps, b) ∈ progLams P :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hf, lamsOf_of_lamIn hGT h (Nat.lt_succ_self _)⟩)

/-- Evaluating the body of a lambda of `progLams P`, in the context of its free variables, comes to
lambdas of `progLams P` alone. -/
theorem progLams_closed {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)}
    (hGT : GTOk P GT) {Δ0 Δ : List (Id × Ty)} {ps0 ps : List Param} {b0 b : Expr}
    (h0 : (Δ0, ps0, b0) ∈ progLams P)
    (h : LamIn P GT [] (lamCtx ps0 (ctxL (lamFree Δ0 ps0 b0))) b0 Δ ps b) :
    (Δ, ps, b) ∈ progLams P := by
  have hall : ∀ {Γ : List (Id × Ty)} {e : Expr}, (Δ0, ps0, b0) ∈ lamsAll P Γ e →
      (Δ, ps, b) ∈ lamsAll P Γ e := fun hm =>
    have ⟨_, h1, h2⟩ := lamsOf_body (Nat.lt_succ_self _) hm
    h2 (lamsOf_of_lamIn hGT h h1)
  rcases List.mem_append.1 h0 with h0 | h0 <;> obtain ⟨d, hd, hm⟩ := List.mem_flatMap.1 h0
  · obtain ⟨_, _, _, _, _, _⟩ := d
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨_, hd, hall hm⟩)
  · obtain ⟨_, _, _, _, _, _⟩ := d
    exact List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hd, hall hm⟩)

/-- The entries of the lambdas that a program comes to. -/
noncomputable def lamEntries (P : Program) : List LambdaEntry := (progLams P).map lamEntry

theorem mem_lambda_iff {ps : List Param} {b : Expr} {ctx : List Param} : ∀ {L : List LambdaEntry},
    mem_lambda ps b ctx L = true ↔ LambdaEntry.LambdaEntry ps b ctx ∈ L
  | [] => by simp [mem_lambda]
  | .LambdaEntry qs c d :: L => by
    simp only [mem_lambda, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons,
      LambdaEntry.LambdaEntry.injEq, mem_lambda_iff (L := L), and_assoc]

theorem mem_lamEntries {P : Program} {ps : List Param} {b : Expr} {ctx : List Param} :
    mem_lambda ps b ctx (lamEntries P) = true ↔
      ∃ Δ, ctx = lamFree Δ ps b ∧ (Δ, ps, b) ∈ progLams P := by
  rw [mem_lambda_iff]
  constructor
  · intro h
    obtain ⟨⟨Δ, qs, c⟩, hm, he⟩ := List.mem_map.1 h
    cases he
    exact ⟨Δ, rfl, hm⟩
  · rintro ⟨Δ, rfl, h⟩
    exact List.mem_map.2 ⟨_, h, rfl⟩

end Inox.Joined
