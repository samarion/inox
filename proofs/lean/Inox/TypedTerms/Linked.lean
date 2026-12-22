/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.TypedTerms.Query
import Inox.Joined.Link
import Inox.Joined.Names
import Inox.Lowered.Eval
import Inox.Joined.PathTy
import Inox.Joined.TypingGraphTy

/-!
# The typed terms of a query that is linked to its input

The link gives each variable of the input the variable of the query that it is lowered to, and its
kind (`Link.ctx`): `Link.qVars` are these variables. `queryTyped_of_env` proves that they have
values of their types where the link lowers the values of the variables of a solution of the input
(`EnvOk`), whose constraints then hold too.
-/

namespace Inox.TypedTerms

open Inox.Semantics Inox.Lowered Inox.Joined Inox.Bridge

/-- The variables of the input `R` that the link `L` lowers to variables of the query, of the types
`Γ`: each is one of them, or the signed view of an unsigned bit-vector. -/
def qVars (R : InputRead) (L : Link) (Γ : List (Id × Ty)) : List QVar :=
  R.vars.filterMap fun (x, _) => match R.vars.lookup x, L.ctx R x with
    | some T, some (.Variable q, k) => (Γ.lookup q).map fun B => ⟨x, q, k, R.tyOf x T, B, B⟩
    | some T, some (.BVUnsignedToSigned (.Variable q), k) => match Γ.lookup q with
      | some (.BVType s w) => some ⟨x, q, k, R.tyOf x T, .BVType s w, .BVType true w⟩
      | _ => none
    | _, _ => none

theorem lookup_tyOf (R : InputRead) (x : Id) (T : Ty) : ∀ {xs : List (Id × Ty)},
    xs.lookup x = some T → (xs.map fun p => (p.1, R.tyOf p.1 p.2)).lookup x = some (R.tyOf x T)
  | (y, U) :: xs, h => by
    simp only [List.map_cons, List.lookup_cons] at h ⊢
    split at h
    · next hy => cases h; rw [beq_iff_eq.mp hy]
    · exact lookup_tyOf R x T h

/-- The typing symbols of a link, those of `tys`, whose types mention no variable, and those of
`tysD`, with the expressions of the input that give the values of the parameters that theirs
mention. -/
def typSyms (tys : List (Id × LK × Ty)) (tysD : List (Id × LK × Ty × List (Id × Expr))) :
    List TypSym :=
  tys.map (fun t => (t.1, t.2.1, t.2.2, none)) ++
    tysD.map fun t => (t.1, t.2.1, t.2.2.1, some t.2.2.2)

theorem typSyms_find {tys : List (Id × LK × Ty)} {tysD : List (Id × LK × Ty × List (Id × Expr))}
    {g g0 : Id} {k : LK} {T : Ty} {δ : Option (List (Id × Expr))}
    (h : (typSyms tys tysD).find? (·.1 == g) = some (g0, k, T, δ)) :
    (δ = none ∧ tys.find? (·.1 == g) = some (g0, k, T)) ∨
      ∃ d, δ = some d ∧ tys.find? (·.1 == g) = none ∧ tysD.find? (·.1 == g) = some (g0, k, T, d) := by
  simp only [typSyms, List.find?_append, List.find?_map, Function.comp_def, Option.or_eq_some_iff,
    Option.map_eq_some_iff, Option.map_eq_none_iff, Prod.mk.injEq] at h
  rcases h with ⟨⟨g1, k1, T1⟩, h, h1, h2, h3, h4⟩ | ⟨h0, ⟨g1, k1, T1, d⟩, h, h1, h2, h3, h4⟩
  · simp only at h1 h2 h3
    subst h1 h2 h3
    exact .inl ⟨h4.symm, h⟩
  · simp only at h1 h2 h3 h4
    subst h1 h2 h3
    exact .inr ⟨d, h4.symm, h0, h⟩

/-- The environment of the values of the variables that a type mentions gives each the value of its
expression. -/
theorem depEnvOk_depEnv {O : Oracle} {R : InputRead} {E : List Binding} {δ : List (Id × Expr)} :
    DepEnvOk O R.program E (some δ) (depEnv O R E δ) := by
  intro d hd y v h
  cases hd
  unfold depEnv depSrc at *
  induction δ with
  | nil =>
    have := h ⟨fun _ _ _ => none, fun _ _ => none⟩ (fun _ => none) 0
    simpa only [fevalA, env_vars, List.lookup, Option.getD_none, List.map_nil,
      List.nil_append] using this
  | cons e δ ih =>
    obtain ⟨x, e⟩ := e
    simp only [List.map_cons, List.cons_append, lookup_var, List.lookup_cons] at h ⊢
    by_cases hx : y = x
    · subst hx
      simp only [beq_self_eq_true, Option.getD_some] at h
      simp [inVal_eq h]
    · simp only [beq_false_of_ne hx] at h
      simpa [hx] using ih h

variable [FunTyping] [FunCodes]

/-- The graph interprets each typing symbol of `tysD` that is not one of `tys` by `typingGS` of its
type, where the variables of the input have the values `E` and the parameters that the type
mentions those of their expressions. -/
def TysGraphD (G : Graph) (D : List Data) (O : Oracle) (R : InputRead) (K : Id → Option Id)
    (C : Codes) (tys : List (Id × LK × Ty)) (tysD : List (Id × LK × Ty × List (Id × Expr)))
    (E : List Binding) : Prop :=
  ∀ g g0 k T δ, tys.find? (·.1 == g) = none → tysD.find? (·.1 == g) = some (g0, k, T, δ) →
    G g = some (typingGS D O R.program K C (.Env [] (depEnv O R E δ)) k T)

theorem queryTyped_of_env {D : List Data} {G : Graph} {O : Oracle} {P : Program} {R : InputRead}
    {L : Link} {K : Id → Option Id} {C : Codes} {CT : DCodes} {I : Id → Option (Id × List Ty × List LK)}
    {Cd : Id → Value → Prop} {n : Int} {Γ : List (Id × Ty)} {vs : List Value}
    {bs bs' : List Binding} (hsol : InputSolution O R vs)
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs)
    (hEnv : EnvOk G O P K C I Cd n (L.ctx R) (.Env [] bs) (.Env [] bs') CT)
    {N : List Binding → Prop} (hN : N bs)
    (hV : ∀ q A, Γ.lookup q = some A → ∃ w, lookup_var bs' q = .Ok w ∧ HasV D w A) :
    QueryTyped D O R.program K C CT Γ (.Env [] bs') (qVars R L Γ) R.query N := by
  obtain ⟨hvs, bs0, hbs0, hq⟩ := hsol
  rw [hbs] at hbs0
  cases hbs0
  refine ⟨bs, hN, ?_, hq⟩
  intro c hc
  obtain ⟨⟨x, T0⟩, -, hc⟩ := List.mem_filterMap.mp hc
  have hty : ∀ T, R.vars.lookup x = some T → ∃ v, lookup_var bs x = .Ok v ∧
      O.has_type R.program (.Env [] bs) v (R.tyOf x T) = true := by
    intro T hT
    obtain ⟨v, h1, h2⟩ := bind_lookup_typed
      (Q := fun v T => O.has_type R.program (.Env [] bs) v T = true)
      (R.vars.map fun p => (p.1, R.tyOf p.1 p.2)) vs bs (by rw [List.map_map]; exact hbs)
      (by
        rw [List.map_map]
        refine hvs.imp fun {v T} h => ?_
        rw [bindsOf_eq hbs] at h
        rcases h with ⟨-, h, -⟩ | ⟨h, -⟩ <;> exact h) x (R.tyOf x T)
      (lookup_tyOf R x T hT)
    exact ⟨v, h1, h2⟩
  simp only at hc
  split at hc
  · next T q k hT hctx =>
    obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.mp hc
    obtain ⟨v, hx, hv⟩ := hty T hT
    obtain ⟨v0, hx0, -, v', hvk, hfe⟩ := hEnv x _ _ hctx
    obtain ⟨u, hu, hA⟩ := hV q B hB
    have hy := hfe n (Int.le_refl _)
    rw [fevalA] at hy
    simp only [env_vars] at hy
    rw [hu] at hy
    cases hy
    simp only [env_vars] at hx0
    rw [hx] at hx0
    cases hx0
    exact ⟨hB, v, _, _, hx, hu, rfl, hA, ⟨hv, vk_all hvk⟩, hvk⟩
  · next T q k hT hctx =>
    split at hc
    · next s w hB =>
      cases hc
      obtain ⟨v, hx, hv⟩ := hty T hT
      obtain ⟨v0, hx0, -, v', hvk, hfe⟩ := hEnv x _ _ hctx
      obtain ⟨u, hu, hA⟩ := hV q _ hB
      have hy := hfe n (Int.le_refl _)
      rw [fevalA, fevalA] at hy
      simp only [env_vars] at hy
      rw [hu] at hy
      simp only [env_vars] at hx0
      rw [hx] at hx0
      cases hx0
      cases u with
      | BVV s' w' x' =>
        obtain ⟨rfl, rfl, h⟩ := hA
        cases s' <;> cases hy
        exact ⟨hB, v, .BVV true w' x', .BVV false w' x', hx, hu, rfl, ⟨rfl, rfl, h⟩, ⟨hv, vk_all hvk⟩, hvk⟩
      | _ => cases hy
    · cases hc
  · cases hc

end Inox.TypedTerms
