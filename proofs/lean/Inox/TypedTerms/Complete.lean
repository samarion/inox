/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TypedTerms.Clauses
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
# What the generator of the typing clauses reaches

`typingClauses_sound` says that the clauses of the typings of terms hold; this file, that none is
missing. `Reach step n x y` says that `y` is reached from `x` in at most `n` steps, with the
conditions of the steps. `close_complete` proves that `close` keeps every such term, though it
expands each only once, and `clause_of_reach` that `typingClauses` then has the clauses of its
type, under these conditions.

For sets, `member_reach` is one step: the members of a set are the elements that Logos chooses
down a chain from it and the terms of the memberships that the script tests, wherever they occur
in it (`mem_members`). So the predicate of a set of refined elements, of any depth, is a clause at
each member of its members (`refined_member_clause`).
-/

namespace Inox.TypedTerms

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Semantics Inox.Lowered

/-- The terms that one step gives of the term of `x`, with the conditions of both. -/
def next (step : TRef → List (List SmtTerm × TRef)) (x : List SmtTerm × TRef) :
    List (List SmtTerm × TRef) :=
  (step x.2).map fun y => ((y.1 ++ x.1).eraseDups, y.2)

/-- `y` is reached from `x` in at most `n` steps. -/
inductive Reach (step : TRef → List (List SmtTerm × TRef)) :
    Nat → List SmtTerm × TRef → List SmtTerm × TRef → Prop
  | refl {n x} : Reach step n x x
  | step {n x y z} : y ∈ next step x → Reach step n y z → Reach step (n + 1) x z

theorem Reach.trans {step : TRef → List (List SmtTerm × TRef)} {m : Nat} :
    ∀ {n : Nat} {x y z : List SmtTerm × TRef}, Reach step n x y → Reach step m y z →
      Reach step (n + m) x z
  | n, _, _, _, .refl, h => by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have mono : ∀ {k x y}, Reach step k x y → Reach step (k + 1) x y := by
        intro k x y h
        induction h with
        | refl => exact .refl
        | step h _ ih => exact .step h ih
      rw [Nat.succ_add]
      exact mono ih
  | n + 1, _, _, _, .step h1 h2, h => by
    rw [Nat.succ_add]
    exact .step h1 (h2.trans h)

/-- What `fresh` leaves out is among the terms seen or those that it keeps. -/
theorem mem_fresh {y : List SmtTerm × TRef} :
    ∀ (seen : List (List SmtTerm × TRef)) {gs : List (List SmtTerm × TRef)}, y ∈ gs →
      y ∈ seen ∨ y ∈ fresh seen gs
  | seen, g :: gs, h => by
    unfold fresh
    rcases List.mem_cons.mp h with rfl | h
    · split
      · next hs =>
        obtain ⟨g', hg', hs⟩ := List.any_eq_true.mp hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        have : g' = y := Prod.ext hs.1 (TRef.same_eq hs.2)
        exact .inl (this ▸ hg')
      · exact .inr (.head _)
    · split
      · exact mem_fresh seen h
      · rcases mem_fresh (g :: seen) h with h | h
        · rcases List.mem_cons.mp h with rfl | h
          · exact .inr (.head _)
          · exact .inl h
        · exact .inr (.tail _ h)

/-- `close` keeps what its steps reach. -/
theorem close_complete {step : TRef → List (List SmtTerm × TRef)} :
    ∀ {n : Nat} {seen front : List (List SmtTerm × TRef)} {x y : List SmtTerm × TRef},
      (∀ z ∈ seen, z ∈ front ∨ ∀ w ∈ next step z, w ∈ seen) → (∀ z ∈ front, z ∈ seen) →
      x ∈ seen → Reach step n x y → y ∈ close step n seen front
  | 0, _, _, _, _, _, _, hx, .refl => hx
  | n + 1, seen, [], x, y, hI, _, hx, h => by
    show y ∈ seen
    have hI' : ∀ z ∈ seen, ∀ w ∈ next step z, w ∈ seen := fun z hz =>
      (hI z hz).resolve_left List.not_mem_nil
    clear hI
    generalize n + 1 = k at h
    induction h with
    | refl => exact hx
    | step h _ ih => exact ih (hI' _ hx _ h)
  | n + 1, seen, g :: gs, x, y, hI, hf, hx, h => by
    simp only [close]
    have hnew : ∀ z ∈ g :: gs, ∀ w ∈ next step z, w ∈ seen ∨
        w ∈ fresh seen ((g :: gs).flatMap fun (G, r) => (step r).map fun (G', r') =>
          ((G' ++ G).eraseDups, r')) := fun z hz w hw =>
      mem_fresh seen (List.mem_flatMap.mpr ⟨z, hz, hw⟩)
    have hI' : ∀ z ∈ seen ++ fresh seen ((g :: gs).flatMap fun (G, r) => (step r).map
        fun (G', r') => ((G' ++ G).eraseDups, r')), z ∈ fresh seen ((g :: gs).flatMap
          fun (G, r) => (step r).map fun (G', r') => ((G' ++ G).eraseDups, r')) ∨
        ∀ w ∈ next step z, w ∈ seen ++ fresh seen ((g :: gs).flatMap fun (G, r) =>
          (step r).map fun (G', r') => ((G' ++ G).eraseDups, r')) := by
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · right
        intro w hw
        rcases hI z hz with hz' | hz'
        · exact List.mem_append.mpr (hnew z hz' w hw)
        · exact List.mem_append_left _ (hz' w hw)
      · exact .inl hz
    have hf' : ∀ z ∈ fresh seen ((g :: gs).flatMap fun (G, r) => (step r).map fun (G', r') =>
        ((G' ++ G).eraseDups, r')), z ∈ seen ++ fresh seen ((g :: gs).flatMap fun (G, r) =>
          (step r).map fun (G', r') => ((G' ++ G).eraseDups, r')) :=
      fun z hz => List.mem_append_right _ hz
    cases h with
    | refl => exact close_complete hI' hf' (List.mem_append_left _ hx) .refl
    | step h1 h2 =>
      refine close_complete hI' hf' ?_ h2
      rcases hI x hx with hx' | hx'
      · exact List.mem_append.mpr (hnew x hx' _ h1)
      · exact List.mem_append_left _ (hx' _ h1)

/-- The clauses of the type of each term that the steps reach from the typed terms `rs`, under the
conditions of the steps, are among the clauses of `rs`. -/
theorem clause_of_reach {D : List Data} {cs : List Constructor} {ss : List ADTSort}
    {K : CMap} {leaf : Leaf} {n : Nat} {sc : Scan} {rs : List TRef} {r0 r : TRef}
    {G : List SmtTerm} {c : SmtTerm} (h0 : r0 ∈ rs)
    (h : Reach (steps D cs ss K sc) n ([], r0) (G, r)) (hc : c ∈ leaf r)
    (hb : __smtx_typeof (orAll G c) = .Bool) :
    orAll G c ∈ typingClauses D cs ss K leaf n sc rs := by
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨(G, r), ?_, ?_⟩)
  · exact close_complete (fun z hz => .inl hz) (fun z hz => hz)
      (List.mem_map.mpr ⟨r0, h0, rfl⟩) h
  · exact List.mem_filterMap.mpr ⟨c, hc, by simp [hb]⟩

/-- The members of a set of the script are typed terms of its elements in one step, under the
conditions under which they are members. -/
theorem member_reach {D : List Data} {cs : List Constructor} {ss : List ADTSort}
    {K : CMap} {sc : Scan} {G : List SmtTerm} {r : TRef} {U A : Ty}
    (hT : r.T = .SetType U) (hA : r.A = .SetType A) {B : Option Ty} {e : LK} (hk : r.k = .mset B e)
    {g a : SmtTerm}
    (hm : (g, a) ∈ setMembers sc r.z) :
    Reach (steps D cs ss K sc) 1 (G, r)
      ((g :: G).eraseDups, { r with z := a, k := e, T := U, A }) := by
  refine .step (List.mem_map.mpr ⟨([g], _), List.mem_append_right _ ?_, rfl⟩) .refl
  unfold partSteps
  simp only [hT, hA, hk]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨(g, a), hm, rfl⟩)

/-- The sets of sets, `k` deep, of elements of the type `U`. -/
def setN (U : Ty) : Nat → Ty
  | 0 => U
  | k + 1 => .SetType (setN U k)

/-- The sets of sets are as deep as their types. -/
theorem le_tyDepth_setN {U : Ty} : ∀ k, k ≤ tyDepth (setN U k)
  | 0 => Nat.zero_le _
  | k + 1 => by
    have := le_tyDepth_setN (U := U) k
    simp only [setN, tyDepth]
    omega

/-- The kind of the sets of sets, `k` deep, of elements of the kind `κ`, of the stored types `B`. -/
def msetN (B : Nat → Option Ty) (κ : LK) : Nat → LK
  | 0 => κ
  | k + 1 => .mset (B k) (msetN B κ k)

/-- `a` is a member of a member of `z`, `k` deep, unless one of the conditions `G` holds. -/
inductive NestMember (sc : Scan) : Nat → SmtTerm → List SmtTerm → SmtTerm → Prop
  | zero {z} : NestMember sc 0 z [] z
  | succ {k z g b G a} : (g, b) ∈ setMembers sc z → NestMember sc k b G a →
      NestMember sc (k + 1) z (g :: G) a

/-- The members of a set of sets, `k` deep, are typed terms of its innermost elements in `k` steps,
under no condition but those of the memberships. -/
theorem nestMember_reach {D : List Data} {cs : List Constructor} {ss : List ADTSort}
    {K : CMap} {sc : Scan} {U A : Ty} {tenv : List TypeBinding} {ctx : List CVar}
    {B : Nat → Option Ty} {κ : LK} : ∀ {k : Nat} {z a : SmtTerm} {G : List SmtTerm} (G0 : List SmtTerm),
      NestMember sc k z G a → ∃ G', (∀ g ∈ G', g ∈ G0 ∨ g ∈ G) ∧
        Reach (steps D cs ss K sc) k (G0, ⟨tenv, ctx, z, msetN B κ k, setN U k, setN A k⟩)
          (G', ⟨tenv, ctx, a, κ, U, A⟩)
  | 0, _, _, _, G0, .zero => ⟨G0, fun _ h => .inl h, .refl⟩
  | k + 1, z, a, _, G0, .succ (g := g) (b := b) (G := G) hm hn => by
    obtain ⟨G', hG', hr⟩ := nestMember_reach (D := D) (cs := cs) (ss := ss) (K := K) (U := U)
      (A := A) (tenv := tenv) (ctx := ctx) (B := B) (κ := κ) (g :: G0).eraseDups hn
    refine ⟨G', fun g' h => ?_, ?_⟩
    · rcases hG' g' h with h | h
      · rcases List.mem_cons.mp (List.mem_eraseDups.mp h) with rfl | h
        · exact .inr (.head _)
        · exact .inl h
      · exact .inr (.tail _ h)
    · have h1 := member_reach (D := D) (cs := cs) (ss := ss) (K := K) (G := G0)
        (r := ⟨tenv, ctx, z, msetN B κ (k + 1), setN U (k + 1), setN A (k + 1)⟩) rfl rfl rfl hm
      have h2 := h1.trans hr
      rw [Nat.add_comm 1 k] at h2
      exact h2

/-- The clauses of a set of refined elements, `k` deep: what `pr` gives of the predicate at each
member of its members is a clause, under no condition but those of the memberships. -/
theorem refined_member_clause {D : List Data} {cs : List Constructor} {ss : List ADTSort}
    {K : CMap} {leaf : Leaf} {n : Nat} {sc : Scan} {rs : List TRef} {pr : PredTr}
    (hl : ∀ r, ∀ c ∈ predLeaf pr r, c ∈ leaf r) {k : Nat} (hk : k ≤ n) {tenv : List TypeBinding}
    {ctx : List CVar} {z a : SmtTerm} {B : Nat → Option Ty} {κ : LK} {y : Id} {U A : Ty} {p : Expr}
    (h0 : ⟨tenv, ctx, z, msetN B κ k, setN (.RefinementType y U p) k, setN A k⟩ ∈ rs) {G : List SmtTerm}
    (hm : NestMember sc k z G a) {c : SmtTerm}
    (hc : c ∈ pr tenv (⟨y, κ, U, A, a⟩ :: ctx) p) :
    ∃ G', (∀ g ∈ G', g ∈ G) ∧ (__smtx_typeof (orAll G' c) = .Bool →
      orAll G' c ∈ typingClauses D cs ss K leaf n sc rs) := by
  obtain ⟨G', hG', hr⟩ := nestMember_reach (D := D) (cs := cs) (ss := ss) (K := K)
    (U := .RefinementType y U p) (A := A) (tenv := tenv) (ctx := ctx) (B := B) (κ := κ) [] hm
  refine ⟨G', fun g h => (hG' g h).resolve_left List.not_mem_nil, fun hb => ?_⟩
  have hr' := hr.trans (.refl (n := n - k))
  rw [Nat.add_sub_cancel' hk] at hr'
  exact clause_of_reach h0 hr' (hl _ _ hc) hb

/-- The memberships anywhere in the terms `ts` are those of the script. -/
theorem mem_members {Cs ts : List SmtTerm} {dflts : List (SmtTerm × SmtTerm)} {fo : Id → Bool} {t a S : SmtTerm}
    (ht : t ∈ ts) (h : .set_member a S ∈ subterms t) :
    (a, S) ∈ (scanOf Cs ts dflts fo).members := by
  simp only [scanOf]
  exact List.mem_filterMap.mpr
    ⟨_, List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨t, ht, h⟩), rfl⟩

/-- The terms of the memberships of a set `z` in the terms `ts` are members of it. -/
theorem setMembers_of_mem {Cs ts : List SmtTerm} {dflts : List (SmtTerm × SmtTerm)}
    {fo : Id → Bool} {t a z : SmtTerm} (ht : t ∈ ts) (h : .set_member a z ∈ subterms t)
    (hb : __smtx_typeof (.not (.set_member a z)) = .Bool)
    (hz : __smtx_typeof z = .Set (__smtx_typeof a)) :
    (.not (.set_member a z), a) ∈ setMembers (scanOf Cs ts dflts fo) z := by
  refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, mem_members ht h, ?_⟩)
  simp [hb, hz, chainB]

end Inox.TypedTerms
