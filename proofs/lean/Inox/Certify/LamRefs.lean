/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LamTyped
public import Inox.Certify.Lambdas
public import Inox.TypedTerms.Symbols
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
# The typings of the lambdas of the query

The variables of the query that name lambdas have the codes of closures of these (`LamVars`). Those
of lambdas of integers and Booleans, whose bodies are of the expressions that `tk` reads and which
capture integers and Booleans, are function values of the types of the lambdas as Inox types them,
under total functions too (`valLamRefs`, `valLamRefs_hold`).
-/

namespace Inox.Certify

open Inox.Joined Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Eo SmtEval Smtm Inox.Fresh Inox.Extend
open Inox.TypedTerms

/-- The variables of the query that name lambdas of `Link.lc` have in `bs` the codes of closures of
these (`Inox.Lowered.LamVar`). -/
def LamVars (O : Oracle) (R : InputRead) (L : Link) (bs : List Binding) : Prop :=
  ∀ c ps b h, L.lc.lookup c = some (ps, b, h) →
    (∀ p ∈ (L.la.lookup c).getD [], occurs_free p.1 (.Lambda ps b) = true ∧
      L.ωg.any (·.2 == p.2) = false ∧ L.capOk R p = true) →
    LamVar (L.sig R) (codesT O R.program (linkCd O R.program)) (CodeTy O R L)
      (linkCT O (linkCd O R.program) R L) ((L.sig R).lamKind c) .IntV
      (L.lcCode O (linkCd O R.program) R ps b h (((L.la.lookup c).getD []).map Prod.fst)) bs c ps b h
      ((L.la.lookup c).getD [])

theorem capOk_congr {L L' : Link} {R R' : InputRead} (hψ : L.ψ = L'.ψ)
    (hk : ∀ x, eqKind (L.sig R).injSorts (valK L.τ (L.ds R) (L.ltTy x)) =
      eqKind (L'.sig R').injSorts (valK L'.τ (L'.ds R') (L'.ltTy x)))
    (hl : ∀ x, L.ltTy x = L'.ltTy x) (hd : ∀ s, L.dataKind R s = L'.dataKind R' s)
    (hn : ∀ s θ, L.nm s θ = L'.nm s θ)
    (ht : ∀ i s Us, L.instIs R i s Us = L'.instIs R' i s Us) (hp : ∀ x, L.pre x = L'.pre x)
    (hc : ∀ x, L.ctx R x = L'.ctx R' x)
    (ha : ∀ T, argK L.τ (L.ds R) (L.cg R) T = argK L'.τ (L'.ds R') (L'.cg R') T)
    (q : Id × Id) : L.capOk R q = L'.capOk R' q := by
  unfold Link.capOk
  rw [hψ, hk, hl, hp, hc, ha, capData_congr (L := L') (L' := L) (R := R') (R' := R) hd hn ht]

/-- What the link gives of the lambdas of the query. -/
theorem lamVars_of_linked {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link} {G : Graph}
    {vs : List Value} (hL : LamsLinked O R r L0 L G vs) {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs =
      .Ok bs) : LamVars O R L0 bs := by
  intro c ps b h hlc hf
  have hv := hL.vars bs hbs c ps b h
  obtain ⟨Bs, rfl | rfl⟩ := hL.link
  all_goals
    obtain ⟨vs, ws, B, h1, h2, h3, h4, h5⟩ := hv hlc fun p hp =>
      have h := hf p hp
      ⟨h.1, h.2.1, Eq.trans (by
        refine capOk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ <;> intros <;> rfl) h.2.2⟩
    exact ⟨vs, ws, B, h1, h2, h3, h4, h5.imp fun _ _ ⟨w, hw, hv, hc⟩ => ⟨w, hw, hv, hc.1, hc.2⟩⟩

/-- The captured variables of a lambda that are integers and Booleans, with these kinds. -/
def capKinds (kd : Id → LK) (as : List (Id × Id)) : List (Id × SK) :=
  as.filterMap fun p => match kd p.1 with
    | .int => some (p.1, .int)
    | .bool => some (p.1, .bool)
    | _ => none

/-- The variables of the query that name lambdas of integers and Booleans whose applications have
values, at the types of these lambdas. -/
def valLamRefs (R : InputRead) (r : TermSteps) (L : Link) : List TRef :=
  let fk := fkOf false R.program
  let Γ := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query
  L.lc.filterMap fun (c, _) =>
    match L.lc.lookup c, Γ.lookup c with
    | some (ps, b, h), some .IntegerType => match (L.appTy R h).map erase with
      | some (.FunctionType Ts U) =>
        match Ts.mapM skOf, skOf U with
        | some ks, some k =>
          let as := (L.la.lookup c).getD []
          if (param_ids ps).length == ks.length && as.all (fun p =>
              occurs_free p.1 (.Lambda ps b) && !L.ωg.any (·.2 == p.2) && L.capOk R p) &&
              ((tk false fk ((param_ids ps).zip ks ++ capKinds ((L.sig R).lamKind c) as) b).map
                (·.1)) == some k then
            some ⟨[], [], .UConst (nm c) (trT (dataOf r) .IntegerType), .code h, .FunctionType Ts U,
              .IntegerType⟩
          else none
        | _, _ => none
      | _ => none
    | _, _ => none

theorem valLamRefs_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    valLamRefs { R with interps := is } r L = valLamRefs R r L := by
  unfold valLamRefs
  have h1 : fkOf false { R with interps := is }.program = fkOf false R.program := rfl
  have h2 : ∀ g, L.appTy { R with interps := is } g = L.appTy R g := fun _ => rfl
  have h3 : ∀ x, L.capOk { R with interps := is } x = L.capOk R x := fun x => by
    refine capOk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ <;> intros <;> rfl
  have h4 : ∀ c, (L.sig { R with interps := is }).lamKind c = (L.sig R).lamKind c := fun _ => rfl
  simp only [h1, h2, h3, h4]

theorem mapM_skOf : ∀ {Ts : List Ty} {ks : List SK}, Ts.mapM skOf = some ks →
    Ts.map skOf = ks.map some
  | [], _, h => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | T :: Ts, _, h => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨k, hk, ks, hks, rfl⟩ := h
    simp only [List.map_cons, hk, mapM_skOf hks]

/-- The captured integers and Booleans have values of their kinds. -/
theorem envK_capKinds {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
    {kd : Id → LK} {vs : List Binding} {as : List (Id × Id)}
    (h : ∀ p ∈ as, ∃ w, lookup_var vs p.1 = .Ok w ∧ Has T Cd (kd p.1) w) :
    EnvK (capKinds kd as) (.Env [] vs) := by
  intro x k hx
  obtain ⟨p, hp, he⟩ := List.mem_filterMap.mp (Inox.Lowered.mem_of_lookup hx)
  obtain ⟨w, hw, hhas⟩ := h p hp
  split at he
  · next hk => cases he; rw [hk] at hhas; cases hhas; exact ⟨_, hw, _, rfl⟩
  · next hk => cases he; rw [hk] at hhas; cases hhas; exact ⟨_, hw, _, rfl⟩
  · cases he

/-- The terms of `valLamRefs` are at types without variables. -/
theorem valLamRefs_closed {R : InputRead} {r : TermSteps} {L : Link} :
    ∀ t ∈ valLamRefs R r L, t.tenv = [] ∧ t.ctx = [] := by
  intro t ht
  obtain ⟨⟨c, x⟩, -, ht⟩ := List.mem_filterMap.mp ht
  simp only at ht
  repeat' split at ht
  all_goals first
    | (cases ht; done)
    | (cases ht; exact ⟨rfl, rfl⟩)

/-- The typings of `valLamRefs` hold. -/
theorem valLamRefs_hold [FunTyping] {O : Oracle} (hO : O.Sound) {R : InputRead}
    {r : TermSteps} {L : Link} [KeepsAdmitted O R.program] (hTW : O.TypingWF R.program) {env : Env}
    (hLm : LamVars O R L (env_vars env)) {M : SmtModel}
    (hM : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      env M) :
    RefsHold (dataOf r) O R.program (L.sig R).cmap (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L) M (valLamRefs R r L) := by
  intro t ht
  obtain ⟨⟨c, x⟩, -, ht⟩ := List.mem_filterMap.mp ht
  simp only at ht
  split at ht
  swap
  · cases ht
  next ps b h hlc hΓ =>
  split at ht
  swap
  · cases ht
  next Ts U hT =>
  split at ht
  swap
  · cases ht
  next ks k hks hk =>
  split at ht
  swap
  · cases ht
  next hc =>
  cases ht
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true',
    Option.map_eq_some_iff, Prod.exists, exists_and_right, exists_eq_right] at hc
  obtain ⟨⟨hl, hcap⟩, n, hb⟩ := hc
  obtain ⟨vs, ws, B, hcv, hj, hB, hcd, hcaps⟩ :=
    hLm c ps b h hlc fun p hp => by simpa only [and_assoc] using hcap p hp
  obtain ⟨T0, hT0, hplain, -⟩ := hcd
  rw [hT0, Option.map_some, Option.some.injEq] at hT
  have htcv := hplain.2
  rw [hT] at htcv
  have hE := envK_capKinds (T := (L.sig R).kinds) (Cd := CodeTy O R L)
    (kd := (L.sig R).lamKind c) (vs := vs) (as := (L.la.lookup c).getD []) fun p hp => by
      obtain ⟨v, -, w, hw, -, hhas, -⟩ := forall₂_mem hcaps p hp
      exact ⟨w, hw, hhas⟩
  have hvk := vk_code_of (K := (L.sig R).cmap) hj hB
  exact ⟨[], trivial, _, _, hM c _ hΓ _ hcv, by simp [HasV],
    ⟨typed_lam hO hTW htcv (mapM_skOf hks) hk (fkOf_ok false _) hE hl hb [], vk_all hvk⟩, hvk⟩
where
  forall₂_mem {α β : Type} {P : α → β → Prop} : ∀ {xs : List α} {ys : List β},
      List.Forall₂ P xs ys → ∀ x ∈ xs, ∃ y, y ∈ ys ∧ P x y
    | _, _, .cons h _, _, .head _ => ⟨_, .head _, h⟩
    | _, _, .cons _ hs, x, .tail _ hm =>
      let ⟨y, hy, h⟩ := forall₂_mem hs x hm
      ⟨y, .tail _ hy, h⟩

end Inox.Certify
