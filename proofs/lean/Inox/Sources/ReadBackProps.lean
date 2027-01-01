/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Sources.ReadBack
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Model
open Inox.Semantics
open Inox.Fresh

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.deprecated false

variable [FunTyping] [FunCodes]

section Heads
variable (tl : List native_String) (al : BackHints) (gl : List native_String)

theorem assumeOf_cases (p b : Expr) :
    (∃ x y, assumeOf al p b = .PropAssume x y) ∨ ∃ x y, assumeOf al p b = .Assume x y := by
  unfold assumeOf
  split
  · exact .inl ⟨_, _, rfl⟩
  · split_ifs
    · exact .inl ⟨_, _, rfl⟩
    · exact .inr ⟨_, _, rfl⟩

theorem assumeEach_cases {es : List Expr} (hes : es ≠ []) (b : Expr) :
    ∃ x y, assumeEach al es b = .PropAssume x y := by
  cases es with
  | nil => exact absurd rfl hes
  | cons p ps =>
    unfold assumeEach
    split <;> exact ⟨_, _, rfl⟩

theorem any_ne_nil {α} {f : α → Bool} {es : List α} (h : es.any f = true) : es ≠ [] := by
  rintro rfl; simp at h

set_option hygiene false in
/-- The readings that are not of the head of a given constructor: all but those of the terms of the
given head and of the bodies of `let`s. -/
macro "inv_tac" : tactic => `(tactic| (
  unfold backG at h
  split at h
  all_goals first
    | (cases h; done)
    | exact .inl ⟨_, _, rfl⟩
    | exact .inr ⟨_, _, _, rfl⟩
    | exact .inl ⟨_, _, _, rfl⟩
    | exact .inr (.inl ⟨_, _, rfl⟩)
    | exact .inr (.inr ⟨_, _, _, rfl⟩)
    | skip
  all_goals exfalso
  all_goals first
    | (dsimp only at h; split_ifs at h <;> cases h; done)
    | (revert h; split
       all_goals (try split_ifs)
       all_goals first
         | (intro h; cases h; done)
         | (rcases assumeEach_cases al (any_ne_nil (by assumption)) _ with ⟨_, _, he⟩
            rw [he]; intro h; cases h; done)
         | (rcases assumeOf_cases al _ _ with ⟨_, _, he⟩ | ⟨_, _, he⟩ <;> rw [he] <;>
            intro h <;> cases h; done)
         | (intro h; split at h <;> cases h; done))))

theorem backG_and_inv {t : SmtTerm} {es : List Expr} (h : backG tl al gl t = .And es) :
    (∃ a r, t = .and a r) ∨ ∃ c b b', t = .ite (.xor c (.Boolean true)) b b' := by
  inv_tac

theorem backG_or_inv {t : SmtTerm} {es : List Expr} (h : backG tl al gl t = .Or es) :
    (∃ a r, t = .or a r) ∨ ∃ c b b', t = .ite (.xor c (.Boolean true)) b b' := by
  inv_tac

theorem backG_implies_inv {t : SmtTerm} {a b : Expr} (h : backG tl al gl t = .Implies a b) :
    (∃ x y, t = .imp x y) ∨ ∃ c b b', t = .ite (.xor c (.Boolean true)) b b' := by
  inv_tac

theorem backG_call_inv {t : SmtTerm} {f : Id} {tps : List Ty} {args : List Expr}
    (h : backG tl al gl t = .FunctionInvocation f tps args) :
    (∃ s T, t = .UConst s T) ∨ (∃ g a, t = .Apply g a) ∨
      ∃ c b b', t = .ite (.xor c (.Boolean true)) b b' := by
  inv_tac

theorem backG_propAssume_inv {t : SmtTerm} {x y : Expr} (h : backG tl al gl t = .PropAssume x y) :
    (∃ c b b', t = .ite (.xor c (.Boolean false)) b b') ∨
      ∃ c b b', t = .ite (.xor c (.Boolean true)) b b' := by
  inv_tac

end Heads

section TrHeads
variable {D : List Data} {S : List Sig} {Γ : List (Id × Ty)}

theorem andT_cases (ts : List SmtTerm) : andT ts = .Boolean true ∨ ∃ a r, andT ts = .and a r := by
  cases ts <;> simp [andT]

theorem orT_cases (ts : List SmtTerm) : orT ts = .Boolean false ∨ ∃ a r, orT ts = .or a r := by
  cases ts <;> simp [orT]

theorem spine_eq_nonapp {h t : SmtTerm} {ts : List SmtTerm} (ht : ∀ f a, t ≠ .Apply f a)
    (he : spine h ts = t) : ts = [] ∧ h = t := by
  rcases List.eq_nil_or_concat ts with rfl | ⟨ts', a, rfl⟩
  · exact ⟨rfl, he⟩
  · rw [List.concat_eq_append, spine_append] at he; exact absurd he.symm (ht _ _)

theorem spine_ne {h : SmtTerm} {ts : List SmtTerm} {t : SmtTerm}
    (ht : ∀ f a, t ≠ .Apply f a) (he : spine h ts = t) : h = t := by
  rcases spine_cases h ts with e | ⟨f, a, e⟩
  · rw [← e, he]
  · rw [he] at e; exact absurd e (ht f a)

set_option hygiene false in
/-- The printed terms of a given head: those of the expressions whose translations have it. -/
macro "trinv_tac" : tactic => `(tactic| (
  cases e
  all_goals simp only [trM] at h
  all_goals first | (cases h; done) | skip
  all_goals (repeat' (first | (split at h) | (split_ifs at h)))
  all_goals first
    | (cases h; done)
    | (exact absurd (spine_ne (fun _ _ => by simp) h) (by simp))
    | (rcases andT_cases (trsM D S Γ _) with e | ⟨_, _, e⟩ <;> rw [e] at h <;> cases h; done)
    | (rcases orT_cases (trsM D S Γ _) with e | ⟨_, _, e⟩ <;> rw [e] at h <;> cases h; done)
    | (left; exact ⟨_, rfl⟩) | (right; left; exact ⟨_, rfl⟩) | (right; right; left; exact ⟨_, _, _, rfl⟩)
    | (right; right; right; exact ⟨_, .inl rfl⟩) | (right; right; right; exact ⟨_, .inr rfl⟩)))

theorem trM_and_inv {e : Expr} {a r : SmtTerm} (h : trM D S Γ e = .and a r) :
    (∃ es, e = .And es) ∨ (∃ es, e = .PropAnd es) ∨ (∃ x v b, e = .Let x v b) ∨
      ∃ a, e = .BVUnsignedToSigned a ∨ e = .BVSignedToUnsigned a := by
  trinv_tac

theorem trM_or_inv {e : Expr} {a r : SmtTerm} (h : trM D S Γ e = .or a r) :
    (∃ es, e = .Or es) ∨ (∃ es, e = .PropOr es) ∨ (∃ x v b, e = .Let x v b) ∨
      ∃ a, e = .BVUnsignedToSigned a ∨ e = .BVSignedToUnsigned a := by
  trinv_tac

theorem trM_imp_inv {e : Expr} {a r : SmtTerm} (h : trM D S Γ e = .imp a r) :
    (∃ x y, e = .Implies x y) ∨ (∃ x y, e = .PropImplies x y) ∨ (∃ x v b, e = .Let x v b) ∨
      ∃ a, e = .BVUnsignedToSigned a ∨ e = .BVSignedToUnsigned a := by
  cases e
  all_goals simp only [trM] at h
  all_goals first | (cases h; done) | skip
  all_goals (repeat' (first | (split at h) | (split_ifs at h)))
  all_goals first
    | (cases h; done)
    | (exact absurd (spine_ne (fun _ _ => by simp) h) (by simp))
    | (rcases andT_cases (trsM D S Γ _) with e | ⟨_, _, e⟩ <;> rw [e] at h <;> cases h; done)
    | (rcases orT_cases (trsM D S Γ _) with e | ⟨_, _, e⟩ <;> rw [e] at h <;> cases h; done)
    | (left; exact ⟨_, _, rfl⟩) | (right; left; exact ⟨_, _, rfl⟩)
    | (right; right; left; exact ⟨_, _, _, rfl⟩)
    | (right; right; right; exact ⟨_, .inl rfl⟩) | (right; right; right; exact ⟨_, .inr rfl⟩)

theorem trM_xorTrue_inv {e : Expr} {c b b' : SmtTerm}
    (h : trM D S Γ e = .ite (.xor c (.Boolean true)) b b') :
    (∃ c0 a0 b0, (e = .IfExpr c0 a0 b0 ∨ e = .PropIf c0 a0 b0) ∧ trM D S Γ c0 = .xor c (.Boolean true)) ∨
      (∃ x v b, e = .Let x v b) ∨ ∃ a, e = .BVUnsignedToSigned a ∨ e = .BVSignedToUnsigned a := by
  cases e
  all_goals simp only [trM] at h
  all_goals first | (cases h; done) | skip
  all_goals (repeat' (first | (split at h) | (split_ifs at h)))
  all_goals first
    | (cases h; done)
    | (exact absurd (spine_ne (fun _ _ => by simp) h) (by simp))
    | (rcases andT_cases (trsM D S Γ _) with e | ⟨_, _, e⟩ <;> rw [e] at h <;> cases h; done)
    | (rcases orT_cases (trsM D S Γ _) with e | ⟨_, _, e⟩ <;> rw [e] at h <;> cases h; done)
    | (simp only [SmtTerm.ite.injEq] at h; exact .inl ⟨_, _, _, .inl rfl, h.1⟩)
    | (simp only [SmtTerm.ite.injEq] at h; exact .inl ⟨_, _, _, .inr rfl, h.1⟩)
    | (right; left; exact ⟨_, _, _, rfl⟩)
    | (right; right; exact ⟨_, .inl rfl⟩) | (right; right; exact ⟨_, .inr rfl⟩)

set_option hygiene false in
macro "trinv2_tac" : tactic => `(tactic| (
  cases e
  all_goals simp only [trM] at h
  all_goals first | (cases h; done) | skip
  all_goals (repeat' (first | (split at h) | (split_ifs at h)))
  all_goals first
    | (cases h; done)
    | (rcases andT_cases (trsM D S Γ _) with e | ⟨_, _, e⟩ <;> rw [e] at h <;> cases h; done)
    | (rcases orT_cases (trsM D S Γ _) with e | ⟨_, _, e⟩ <;> rw [e] at h <;> cases h; done)
    | skip))

theorem trM_uconst_inv {e : Expr} {s : native_String} {T : SmtType} (h : trM D S Γ e = .UConst s T) :
    (∃ x, e = .Variable x) ∨ (∃ f tps, e = .FunctionInvocation f tps []) ∨
      (∃ x v b, e = .Let x v b) ∨ ∃ a, e = .BVUnsignedToSigned a ∨ e = .BVSignedToUnsigned a := by
  trinv2_tac
  all_goals first
    | exact .inl ⟨_, rfl⟩
    | exact .inr (.inr (.inl ⟨_, _, _, rfl⟩))
    | exact .inr (.inr (.inr ⟨_, .inl rfl⟩))
    | exact .inr (.inr (.inr ⟨_, .inr rfl⟩))
    | skip
  all_goals first
    | (obtain ⟨hn, hh⟩ := spine_eq_nonapp (fun _ _ => by simp) h; cases hh; done)
    | (obtain ⟨hn, hh⟩ := spine_eq_nonapp (fun _ _ => by simp) h
       simp only [trsM_eq, List.map_eq_nil_iff] at hn; subst hn; exact .inr (.inl ⟨_, _, rfl⟩))
    | (obtain ⟨hn, hh⟩ := spine_eq_nonapp (fun _ _ => by simp) h; simp [trsM] at hn)

/-- The expressions whose printed terms may be applications. -/
def callLike : Expr → Bool
  | .FunctionInvocation _ _ _ | .Application _ _ | .ADT _ _ _ | .Tuple _ | .IsConstructor _ _
  | .ADTSelector _ _ | .TupleSelect _ _ | .Let _ _ _ | .BVUnsignedToSigned _
  | .BVSignedToUnsigned _ => true
  | _ => false

/-- The expressions whose printed terms may be marks of assumptions. -/
def markLike : Expr → Bool
  | .Assume _ _ | .PropAssume _ _ | .IfExpr _ _ _ | .PropIf _ _ _ | .Let _ _ _
  | .BVUnsignedToSigned _ | .BVSignedToUnsigned _ => true
  | _ => false

theorem trM_apply_inv {e : Expr} {g a : SmtTerm} (h : trM D S Γ e = .Apply g a) :
    callLike e = true := by
  trinv2_tac
  all_goals first | rfl | (exact absurd (spine_eq_nonapp (fun _ _ => by simp) (h.trans rfl)).2 (by simp))

theorem trM_mark_inv {e : Expr} {c b b' : SmtTerm}
    (h : trM D S Γ e = .ite (.xor c (.Boolean false)) b b') : markLike e = true := by
  trinv2_tac
  all_goals first | rfl | (exact absurd (spine_eq_nonapp (fun _ _ => by simp) h).2 (by simp))

end TrHeads


/-! ## Facts -/

section Facts
variable {tl : List native_String} {al : BackHints} {D : List Data} {S : List Sig}
  {Γ : List (Id × Ty)}

/-- The expression read back from the term that Inox prints of `e`, outside of quantifiers. -/
abbrev rd (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (e : Expr) : Expr :=
  back tl al (trM D S Γ e)

/-- The facts `Φ'` of the readings are those that the facts `Φ` read as: each fact of `Φ` is a
printed Boolean of the fragment, whose reading is a fact of `Φ'` of the same value. -/
def FactsRead (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (Φ Φ' : List (Expr × Bool)) : Prop :=
  ∀ p ∈ Φ, Printable tl al D S Γ [] p.1 ∧ infer D S Γ p.1 = some .bool ∧
    (rd tl al D S Γ p.1, p.2) ∈ Φ'

theorem FactsRead.nil (Φ' : List (Expr × Bool)) : FactsRead tl al D S Γ [] Φ' :=
  fun _ h => (List.not_mem_nil h).elim

theorem FactsRead.mono {Φ Φ' Ψ' : List (Expr × Bool)} (h : FactsRead tl al D S Γ Φ Φ')
    (hs : Φ' ⊆ Ψ') : FactsRead tl al D S Γ Φ Ψ' :=
  fun p hp => ⟨(h p hp).1, (h p hp).2.1, hs (h p hp).2.2⟩

theorem FactsRead.append {Φ Ψ Φ' Ψ' : List (Expr × Bool)} (h1 : FactsRead tl al D S Γ Φ Φ')
    (h2 : FactsRead tl al D S Γ Ψ Ψ') : FactsRead tl al D S Γ (Φ ++ Ψ) (Φ' ++ Ψ') := fun p hp =>
  (List.mem_append.mp hp).elim (fun hp => (h1.mono (List.subset_append_left _ _)) p hp)
    (fun hp => (h2.mono (List.subset_append_right _ _)) p hp)

theorem bound0 : BoundOk al S [] :=
  ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩

/-- `readsAs` outside of quantifiers. -/
theorem readsAs0 (hR : ReadsBack tl al D S Γ) {e : Expr} (hp : Printable tl al D S Γ [] e) {k : K}
    (h : infer D S Γ e = some k) :
    infer D S Γ (rd tl al D S Γ e) = some k.unsign ∧ tr D S Γ (rd tl al D S Γ e) = tr D S Γ e ∧
      al.propE (rd tl al D S Γ e) = false ∧ plainTop (trM D S Γ e) = true ∧
      (k = .real → isNumT (trM D S Γ e) = false) ∧
      __smtx_typeof (trM D S Γ e) = __smtx_typeof (tr D S Γ e) ∧
      noForallTop (rd tl al D S Γ e) = true := by
  have h' := readsAs hR bound0 hp h
  simp only [ReadsAs, substSmt_nil] at h'
  exact h'

theorem mem_boolFactsL {p : Expr × Bool} {r : Bool} :
    ∀ {es : List Expr}, p ∈ boolFactsL es r ↔ ∃ e ∈ es, p ∈ boolFacts e r
  | [] => by simp [boolFactsL]
  | e :: es => by simp [boolFactsL, mem_boolFactsL (es := es)]

theorem boolFactsL_map {f : Expr → Expr} {r : Bool} {es : List Expr}
    (h : ∀ e ∈ es, ∀ p ∈ boolFacts e r, p ∈ boolFacts (f e) r) :
    ∀ p ∈ boolFactsL es r, p ∈ boolFactsL (es.map f) r := by
  intro p hp
  obtain ⟨e, he, hp⟩ := mem_boolFactsL.mp hp
  exact mem_boolFactsL.mpr ⟨f e, List.mem_map_of_mem he, h e he p hp⟩

theorem mem_boolFacts_self (x : Expr) (r : Bool) (h1 : ∀ es, x = .And es → r = false)
    (h2 : ∀ es, x = .Or es → r = true) (h3 : ∀ a b, x = .Implies a b → r = true) :
    (x, r) ∈ boolFacts x r := by
  cases x
  case Not a => simp [boolFacts]
  case And es => cases h1 es rfl; simp [boolFacts]
  case Or es => cases h2 es rfl; simp [boolFacts]
  case Implies a b => cases h3 a b rfl; simp [boolFacts]
  all_goals simp [boolFacts]

/-- A printed Boolean reads as a conjunction only where it is one. -/
theorem rd_and_inv (hR : ReadsBack tl al D S Γ) {e : Expr} (hp : Printable tl al D S Γ [] e)
    (hk : infer D S Γ e = some .bool) {es : List Expr} (h : rd tl al D S Γ e = .And es) :
    ∃ es', e = .And es' := by
  rcases backG_and_inv tl al al.calls h with ⟨a, r, ht⟩ | ⟨c, b, b', ht⟩
  · rcases trM_and_inv ht with ⟨es', rfl⟩ | ⟨es', rfl⟩ | ⟨x, v, b, rfl⟩ | ⟨a, rfl | rfl⟩
    · exact ⟨es', rfl⟩
    · simp [infer] at hk
    · have := hp.node; simp [printableNode] at this
    all_goals (simp only [infer] at hk; split at hk <;> cases hk)
  · rcases trM_xorTrue_inv ht with ⟨c0, a0, b0, rfl | rfl, hc⟩ | ⟨x, v, b, rfl⟩ | ⟨a, rfl | rfl⟩
    · simp only [infer] at hk
      split at hk
      · rename_i hc0 _ _
        have := (readsAs0 hR (hp.sub c0 (by simp [readSubs])) hc0).2.2.2.1
        rw [hc] at this; cases this
      · cases hk
    · simp [infer] at hk
    · have := hp.node; simp [printableNode] at this
    all_goals (simp only [infer] at hk; split at hk <;> cases hk)

/-- A printed Boolean reads as a disjunction only where it is one. -/
theorem rd_or_inv (hR : ReadsBack tl al D S Γ) {e : Expr} (hp : Printable tl al D S Γ [] e)
    (hk : infer D S Γ e = some .bool) {es : List Expr} (h : rd tl al D S Γ e = .Or es) :
    ∃ es', e = .Or es' := by
  rcases backG_or_inv tl al al.calls h with ⟨a, r, ht⟩ | ⟨c, b, b', ht⟩
  · rcases trM_or_inv ht with ⟨es', rfl⟩ | ⟨es', rfl⟩ | ⟨x, v, b, rfl⟩ | ⟨a, rfl | rfl⟩
    · exact ⟨es', rfl⟩
    · simp [infer] at hk
    · have := hp.node; simp [printableNode] at this
    all_goals (simp only [infer] at hk; split at hk <;> cases hk)
  · rcases trM_xorTrue_inv ht with ⟨c0, a0, b0, rfl | rfl, hc⟩ | ⟨x, v, b, rfl⟩ | ⟨a, rfl | rfl⟩
    · simp only [infer] at hk
      split at hk
      · rename_i hc0 _ _
        have := (readsAs0 hR (hp.sub c0 (by simp [readSubs])) hc0).2.2.2.1
        rw [hc] at this; cases this
      · cases hk
    · simp [infer] at hk
    · have := hp.node; simp [printableNode] at this
    all_goals (simp only [infer] at hk; split at hk <;> cases hk)

/-- A printed Boolean reads as a implication only where it is one. -/
theorem rd_implies_inv (hR : ReadsBack tl al D S Γ) {e : Expr} (hp : Printable tl al D S Γ [] e)
    (hk : infer D S Γ e = some .bool) {x y : Expr} (h : rd tl al D S Γ e = .Implies x y) :
    ∃ x' y', e = .Implies x' y' := by
  rcases backG_implies_inv tl al al.calls h with ⟨a, r, ht⟩ | ⟨c, b, b', ht⟩
  · rcases trM_imp_inv ht with ⟨x', y', rfl⟩ | ⟨x', y', rfl⟩ | ⟨x, v, b, rfl⟩ | ⟨a, rfl | rfl⟩
    · exact ⟨x', y', rfl⟩
    · simp [infer] at hk
    · have := hp.node; simp [printableNode] at this
    all_goals (simp only [infer] at hk; split at hk <;> cases hk)
  · rcases trM_xorTrue_inv ht with ⟨c0, a0, b0, rfl | rfl, hc⟩ | ⟨x, v, b, rfl⟩ | ⟨a, rfl | rfl⟩
    · simp only [infer] at hk
      split at hk
      · rename_i hc0 _ _
        have := (readsAs0 hR (hp.sub c0 (by simp [readSubs])) hc0).2.2.2.1
        rw [hc] at this; cases this
      · cases hk
    · simp [infer] at hk
    · have := hp.node; simp [printableNode] at this
    all_goals (simp only [infer] at hk; split at hk <;> cases hk)

theorem rd_not (hR : ReadsBack tl al D S Γ) {a : Expr} (hp : Printable tl al D S Γ [] (.Not a))
    (hk : infer D S Γ (.Not a) = some .bool) : rd tl al D S Γ (.Not a) = .Not (rd tl al D S Γ a) := by
  have ha : infer D S Γ a = some .bool := by
    simp only [infer] at hk; split at hk <;> simp_all
  obtain ⟨-, -, pa, qa, -⟩ := readsAs0 hR (hp.sub a (by simp [readSubs])) ha
  simp only [rd, back] at pa ⊢
  simp only [trM, backG_not_plain _ qa, pa, Bool.false_eq_true, ↓reduceIte]

theorem rd_implies (hR : ReadsBack tl al D S Γ) {a b : Expr}
    (hp : Printable tl al D S Γ [] (.Implies a b)) (hk : infer D S Γ (.Implies a b) = some .bool) :
    rd tl al D S Γ (.Implies a b) = .Implies (rd tl al D S Γ a) (rd tl al D S Γ b) := by
  have hab : infer D S Γ a = some .bool ∧ infer D S Γ b = some .bool := by
    simp only [infer] at hk; split at hk <;> simp_all
  obtain ⟨-, -, pa, -⟩ := readsAs0 hR (hp.sub a (by simp [readSubs])) hab.1
  obtain ⟨-, -, pb, -⟩ := readsAs0 hR (hp.sub b (by simp [readSubs])) hab.2
  simp only [rd, back] at pa pb ⊢
  simp only [trM, backG, pa, pb, Bool.or_false, Bool.false_eq_true, ↓reduceIte]

theorem inferAll_mem {es : List Expr} (h : inferAll D S Γ es = true) :
    ∀ e ∈ es, infer D S Γ e = some .bool := (inferAll_iff es).mp h

theorem rd_and (hR : ReadsBack tl al D S Γ) {es : List Expr} (hne : es ≠ [])
    (hp : Printable tl al D S Γ [] (.And es)) (hk : infer D S Γ (.And es) = some .bool) :
    rd tl al D S Γ (.And es) = .And (es.map (rd tl al D S Γ)) := by
  have hall : ∀ e ∈ es, infer D S Γ e = some .bool := by
    simp only [infer] at hk; split at hk
    · exact inferAll_mem (by assumption)
    · cases hk
  have hq : ∀ e ∈ es, al.propE (rd tl al D S Γ e) = false := fun e he =>
    (readsAs0 hR (hp.sub e (by simpa [readSubs] using he)) (hall e he)).2.2.1
  cases es with
  | nil => exact absurd rfl hne
  | cons e es =>
    have hq' : (backG tl al al.calls (trM D S Γ e) ::
        List.map (backG tl al al.calls ∘ trM D S Γ) es).any al.propE = false := by
      simp only [List.any_cons, List.any_map, Bool.or_eq_false_iff, List.any_eq_false,
        Function.comp, Bool.not_eq_true]
      exact ⟨hq e List.mem_cons_self, fun x hx => hq x (List.mem_cons_of_mem _ hx)⟩
    simp only [rd, back, trM, trsM, andT, backG, backAndG_andT, trsM_eq, List.map_map, hq',
      Bool.false_eq_true, ↓reduceIte, List.map_cons]
    rfl

theorem rd_or (hR : ReadsBack tl al D S Γ) {es : List Expr} (hne : es ≠ [])
    (hp : Printable tl al D S Γ [] (.Or es)) (hk : infer D S Γ (.Or es) = some .bool) :
    rd tl al D S Γ (.Or es) = .Or (es.map (rd tl al D S Γ)) := by
  have hall : ∀ e ∈ es, infer D S Γ e = some .bool := by
    simp only [infer] at hk; split at hk
    · exact inferAll_mem (by assumption)
    · cases hk
  have hq : ∀ e ∈ es, al.propE (rd tl al D S Γ e) = false := fun e he =>
    (readsAs0 hR (hp.sub e (by simpa [readSubs] using he)) (hall e he)).2.2.1
  cases es with
  | nil => exact absurd rfl hne
  | cons e es =>
    have hq' : (backG tl al al.calls (trM D S Γ e) ::
        List.map (backG tl al al.calls ∘ trM D S Γ) es).any al.propE = false := by
      simp only [List.any_cons, List.any_map, Bool.or_eq_false_iff, List.any_eq_false,
        Function.comp, Bool.not_eq_true]
      exact ⟨hq e List.mem_cons_self, fun x hx => hq x (List.mem_cons_of_mem _ hx)⟩
    simp only [rd, back, trM, trsM, orT, backG, backOrG_orT, trsM_eq, List.map_map, hq',
      Bool.false_eq_true, ↓reduceIte, List.map_cons]
    rfl

theorem infer_not_bool {a : Expr} (hk : infer D S Γ (.Not a) = some .bool) :
    infer D S Γ a = some .bool := by
  simp only [infer] at hk; split at hk <;> simp_all

theorem infer_implies_bool {a b : Expr} (hk : infer D S Γ (.Implies a b) = some .bool) :
    infer D S Γ a = some .bool ∧ infer D S Γ b = some .bool := by
  simp only [infer] at hk; split at hk <;> simp_all

theorem infer_and_bool {es : List Expr} (hk : infer D S Γ (.And es) = some .bool) :
    ∀ e ∈ es, infer D S Γ e = some .bool := by
  simp only [infer] at hk; split at hk
  · exact inferAll_mem (by assumption)
  · cases hk

theorem infer_or_bool {es : List Expr} (hk : infer D S Γ (.Or es) = some .bool) :
    ∀ e ∈ es, infer D S Γ e = some .bool := by
  simp only [infer] at hk; split at hk
  · exact inferAll_mem (by assumption)
  · cases hk

/-- The facts of the value `r` of a printed Boolean read as facts of its reading. -/
theorem factsRead_bool (hR : ReadsBack tl al D S Γ) : ∀ (n : Nat) (e : Expr), sizeOf e < n →
    Printable tl al D S Γ [] e → infer D S Γ e = some .bool → ∀ r : Bool,
      FactsRead tl al D S Γ (boolFacts e r) (boolFacts (rd tl al D S Γ e) r)
  | 0, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, e, hn, hp, hk, r => by
    have self : ∀ x, (x, r) ∈ boolFacts x r → (∀ p ∈ boolFacts e r, p = (e, r)) →
        rd tl al D S Γ e = x → FactsRead tl al D S Γ (boolFacts e r) (boolFacts x r) := by
      intro x hx he hxe p hp'
      rw [he p hp']
      exact ⟨hp, hk, by rw [hxe]; exact hx⟩
    have dflt : (∀ es, e = .And es → r = false) → (∀ es, e = .Or es → r = true) →
        (∀ a b, e = .Implies a b → r = true) → (∀ a, e ≠ .Not a) →
        FactsRead tl al D S Γ (boolFacts e r) (boolFacts (rd tl al D S Γ e) r) := by
      intro h1 h2 h3 h4
      have he : boolFacts e r = [(e, r)] := by
        cases e
        case Not a => exact absurd rfl (h4 a)
        case And es => cases h1 es rfl; simp [boolFacts]
        case Or es => cases h2 es rfl; simp [boolFacts]
        case Implies a b => cases h3 a b rfl; simp [boolFacts]
        all_goals simp [boolFacts]
      refine self _ (mem_boolFacts_self _ r ?_ ?_ ?_) (by simp [he]) rfl
      · intro es h; obtain ⟨es', rfl⟩ := rd_and_inv hR hp hk h; exact h1 es' rfl
      · intro es h; obtain ⟨es', rfl⟩ := rd_or_inv hR hp hk h; exact h2 es' rfl
      · intro a b h; obtain ⟨a', b', rfl⟩ := rd_implies_inv hR hp hk h; exact h3 a' b' rfl
    have ih : ∀ e', sizeOf e' < sizeOf e → Printable tl al D S Γ [] e' →
        infer D S Γ e' = some .bool → ∀ r, FactsRead tl al D S Γ (boolFacts e' r)
          (boolFacts (rd tl al D S Γ e') r) :=
      fun e' he' => factsRead_bool hR n e' (by omega)
    cases e
    case Not a =>
      have ha := infer_not_bool hk
      have iha := ih a (by simp) (hp.sub a (by simp [readSubs])) ha (!r)
      rw [rd_not hR hp hk]
      simp only [boolFacts]
      intro p hp'
      rcases List.mem_cons.mp hp' with rfl | hp'
      · exact ⟨hp, hk, by rw [← rd_not hR hp hk]; exact List.mem_cons_self⟩
      · exact (iha.mono (List.subset_cons_self _ _)) p hp'
    case And es =>
      cases r
      · exact dflt (fun _ _ => rfl) (by simp) (by simp) (by simp)
      · by_cases hne : es = []
        · subst hne; simp [boolFacts, boolFactsL]; exact FactsRead.nil _
        rw [rd_and hR hne hp hk]
        simp only [boolFacts]
        intro p hp'
        obtain ⟨x, hx, hpx⟩ := mem_boolFactsL.mp hp'
        have hix := ih x (by have := List.sizeOf_lt_of_mem hx; simp; omega)
          (hp.sub x (by simpa [readSubs] using hx)) (infer_and_bool hk x hx) true p hpx
        exact ⟨hix.1, hix.2.1, mem_boolFactsL.mpr ⟨_, List.mem_map_of_mem hx, hix.2.2⟩⟩
    case Or es =>
      cases r
      · by_cases hne : es = []
        · subst hne; simp [boolFacts, boolFactsL]; exact FactsRead.nil _
        rw [rd_or hR hne hp hk]
        simp only [boolFacts]
        intro p hp'
        obtain ⟨x, hx, hpx⟩ := mem_boolFactsL.mp hp'
        have hix := ih x (by have := List.sizeOf_lt_of_mem hx; simp; omega)
          (hp.sub x (by simpa [readSubs] using hx)) (infer_or_bool hk x hx) false p hpx
        exact ⟨hix.1, hix.2.1, mem_boolFactsL.mpr ⟨_, List.mem_map_of_mem hx, hix.2.2⟩⟩
      · exact dflt (by simp) (fun _ _ => rfl) (by simp) (by simp)
    case Implies a b =>
      cases r
      · have hab := infer_implies_bool hk
        rw [rd_implies hR hp hk]
        simp only [boolFacts]
        exact (ih a (by first | (simp; done) | (simp; omega)) (hp.sub a (by simp [readSubs])) hab.1 true).append
          (ih b (by first | (simp; done) | (simp; omega)) (hp.sub b (by simp [readSubs])) hab.2 false)
      · exact dflt (by simp) (by simp) (fun _ _ _ => rfl) (by simp)
    all_goals exact dflt (by simp) (by simp) (by simp) (by simp)

theorem ite_xorTrue_absurd (hR : ReadsBack tl al D S Γ) {e : Expr} (hp : Printable tl al D S Γ [] e)
    (hk : infer D S Γ e = some .bool) {c b b' : SmtTerm}
    (ht : trM D S Γ e = .ite (.xor c (.Boolean true)) b b') : False := by
  rcases trM_xorTrue_inv ht with ⟨c0, a0, b0, rfl | rfl, hc⟩ | ⟨x, v, b, rfl⟩ | ⟨a, rfl | rfl⟩
  · simp only [infer] at hk
    split at hk
    · rename_i hc0 _ _
      have := (readsAs0 hR (hp.sub c0 (by simp [readSubs])) hc0).2.2.2.1
      rw [hc] at this; cases this
    · cases hk
  · simp [infer] at hk
  · have := hp.node; simp [printableNode] at this
  all_goals (simp only [infer] at hk; split at hk <;> cases hk)

/-- A printed Boolean reads as a call only where it is one. -/
theorem rd_call_inv (hR : ReadsBack tl al D S Γ) {e : Expr} (hp : Printable tl al D S Γ [] e)
    (hk : infer D S Γ e = some .bool) {f : Id} {tps : List Ty} {args : List Expr}
    (h : rd tl al D S Γ e = .FunctionInvocation f tps args) :
    ∃ f' tps' args', e = .FunctionInvocation f' tps' args' := by
  rcases backG_call_inv tl al al.calls h with ⟨s, T, ht⟩ | ⟨g, a, ht⟩ | ⟨c, b, b', ht⟩
  · rcases trM_uconst_inv ht with ⟨x, rfl⟩ | ⟨f', tps', rfl⟩ | ⟨x, v, b, rfl⟩ | ⟨a, rfl | rfl⟩
    · simp only [infer] at hk
      cases hx : Γ.lookup x with
      | none => simp [hx] at hk
      | some T =>
        have hc := hR.varNotCall x T hx
        simp only [rd, back, trM, hx, backG, hc, Bool.false_eq_true, ↓reduceIte] at h
        cases h
    · exact ⟨_, _, _, rfl⟩
    · have := hp.node; simp [printableNode] at this
    all_goals (simp only [infer] at hk; split at hk <;> cases hk)
  · have hcl := trM_apply_inv ht
    cases e <;> simp only [callLike, Bool.false_eq_true] at hcl
    case FunctionInvocation => exact ⟨_, _, _, rfl⟩
    case Application fn xs =>
      simp only [rd, back, trM] at h
      split at h
      · split at h
        · rename_i s hs
          rw [backG_spine_app _ _ _ _ _ _ _ (by rw [idOf_nm]; exact hR.apps _ _ s hs)] at h
          cases h
        · simp [backG] at h
      · simp [backG] at h
    case ADT =>
      simp only [rd, back, trM] at h
      split at h
      · rw [backG_spine_ctor] at h; split_ifs at h <;> cases h
      · simp [backG] at h
    case Tuple =>
      simp only [rd, back, trM] at h
      split at h
      · rw [backG_spine_ctor] at h; split_ifs at h <;> cases h
      · simp [backG] at h
    case IsConstructor =>
      simp only [rd, back, trM] at h
      split at h <;> simp [backG] at h
    case ADTSelector =>
      simp only [rd, back, trM] at h
      split at h
      · simp only [backG] at h; split_ifs at h <;> cases h
      · simp [backG] at h
    case TupleSelect =>
      simp only [rd, back, trM] at h
      split at h
      · simp only [backG] at h; split_ifs at h <;> cases h
      · simp [backG] at h
    case Let => have := hp.node; simp [printableNode] at this
    all_goals (simp only [infer] at hk; split at hk <;> cases hk)
  · exact (ite_xorTrue_absurd hR hp hk ht).elim

/-- A printed Boolean never reads as an assumption of a proposition. -/
theorem rd_propAssume_absurd (hR : ReadsBack tl al D S Γ) {e : Expr} (hp : Printable tl al D S Γ [] e)
    (hk : infer D S Γ e = some .bool) {x y : Expr} (h : rd tl al D S Γ e = .PropAssume x y) : False := by
  rcases backG_propAssume_inv tl al al.calls h with ⟨c, b, b', ht⟩ | ⟨c, b, b', ht⟩
  · have hcl := trM_mark_inv ht
    cases e <;> simp only [markLike, Bool.false_eq_true] at hcl
    case Assume p q =>
      simp only [infer] at hk
      split at hk
      · rename_i hpb
        obtain ⟨-, -, pp, -, -, -, np⟩ := readsAs0 hR (hp.sub p (by simp [readSubs])) hpb
        obtain ⟨-, -, pq, -⟩ := readsAs0 hR (hp.sub q (by simp [readSubs])) hk
        simp only [rd, back] at pp np pq h
        have hf := forallOf_of_noForallTop np
        simp only [trM, backG_mark _ np pp, assumeOf, hf, pp, pq, Bool.or_false,
          Bool.false_eq_true, ↓reduceIte] at h
        cases h
      · cases hk
    case IfExpr c0 a0 b0 =>
      simp only [trM, SmtTerm.ite.injEq] at ht
      simp only [infer] at hk
      split at hk
      · rename_i hc0 _ _
        have := (readsAs0 hR (hp.sub c0 (by simp [readSubs])) hc0).2.2.2.1
        rw [ht.1] at this; cases this
      · cases hk
    case PropIf => simp [infer] at hk
    case PropAssume => have := hp.node; simp [printableNode] at this
    case Let => have := hp.node; simp [printableNode] at this
    all_goals (simp only [infer] at hk; split at hk <;> cases hk)
  · exact ite_xorTrue_absurd hR hp hk ht

theorem propFacts_of {x : Expr} (r : Bool) (h1 : ∀ f tps args, x ≠ .FunctionInvocation f tps args)
    (h2 : ∀ p b, x ≠ .PropAssume p b) (h3 : infer D S Γ x = some .bool) :
    propFacts x r = boolFacts x r := by
  cases x
  case FunctionInvocation f tps args => exact absurd rfl (h1 f tps args)
  case PropAssume p b => exact absurd rfl (h2 p b)
  all_goals first | (simp [infer] at h3; done) | (cases r <;> rfl) | (cases r <;> simp [propFacts])

/-- The facts of the value `r` of a printed Boolean, as a proposition, read as facts of its
reading. -/
theorem factsRead_prop (hR : ReadsBack tl al D S Γ) {e : Expr} (hp : Printable tl al D S Γ [] e)
    (hk : infer D S Γ e = some .bool) (r : Bool) :
    FactsRead tl al D S Γ (propFacts e r) (propFacts (rd tl al D S Γ e) r) := by
  by_cases hc : ∃ f tps args, e = .FunctionInvocation f tps args
  · obtain ⟨f, tps, args, rfl⟩ := hc
    simp only [propFacts]; exact FactsRead.nil _
  have hnc : ∀ f tps args, e ≠ .FunctionInvocation f tps args := fun f tps args he => hc ⟨_, _, _, he⟩
  have he : propFacts e r = boolFacts e r := by
    refine propFacts_of r hnc (fun p b h => ?_) hk
    subst h; have := hp.node; simp [printableNode] at this
  have hr : propFacts (rd tl al D S Γ e) r = boolFacts (rd tl al D S Γ e) r := by
    refine propFacts_of r (fun f tps args h => ?_) (fun p b h => rd_propAssume_absurd hR hp hk h)
      (readsAs0 hR hp hk).1
    obtain ⟨f', tps', args', rfl⟩ := rd_call_inv hR hp hk h
    exact hnc f' tps' args' rfl
  rw [he, hr]
  exact factsRead_bool hR _ e (Nat.lt_succ_self _) hp hk r

end Facts

end Inox.Bridge
