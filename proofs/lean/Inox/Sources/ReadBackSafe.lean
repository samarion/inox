/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Sources.ReadBackProps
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

/-!
# The readings of printed expressions are safe where the expressions are

`safeE` (`Inox/Bridge/Translation.lean`) says of an expression of the fragment that it can't get
stuck where the facts `Φ` hold. This file proves that it says so of the reading of a printed
expression (`back` of `trM`, under the bound variables `bk` of quantifiers, `rdB`) where the facts
`Φ'` of the readings hold, if it says so of the expression where the facts `Φ` hold (`safeReads`):

    safeP Φ e → FactsReadB Φ Φ' → safeP Φ' (rdB e)

The facts `Φ'` are the readings of the facts `Φ` (`FactsReadB`, `FactsRead` of
`Inox/Sources/ReadBackProps.lean` under bound variables). The reading of a printed expression has the
operations of the expression, of the same types up to signedness, with the operands read back
(`shape` lemmas below), and the facts of a printed Boolean read as the facts of its reading
(`safeReads`, second part), so that what `safeE` asks of the facts (`nonzero`, `selSafe`, the
conditions of the assumptions) holds of the readings.

`safeReadsTop` is the case of no bound variables, `safeB_reads` the one of no facts (`safeB`), and
`quantSafe` discharges the premise `QuantSafe` of `PPrintable.all`: the facts of the context that
don't mention the parameters of a quantifier read, under its bound variables, as the facts of
the reading.
-/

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

/-! ## Types without signedness -/

mutual
theorem flatEqTyB_tyU : ∀ T : Ty, flatEqTyB (tyU T) = flatEqTyB T
  | .BVType _ _ => rfl
  | .SetType A => by simp only [tyU, flatEqTyB, flatEqTyB_tyU A]
  | .BagType _ => rfl
  | .MapType A B => by simp only [tyU, flatEqTyB, flatEqTyB_tyU A, flatEqTyB_tyU B]
  | .FunctionType _ _ => rfl
  | .TupleType Ts => by simp only [tyU, flatEqTyB, flatEqTysB_tysU Ts]
  | .ADTType _ _ => rfl
  | .IntegerType | .BooleanType | .RealType | .StringType | .UnitType | .CharType | .FPType _ _
  | .RoundingModeType | .TypeParameter _ | .RefinementType _ _ _ | .PropType | .SigmaType _ _
  | .PiType _ _ => rfl
theorem flatEqTysB_tysU : ∀ Ts : List Ty, flatEqTysB (tysU Ts) = flatEqTysB Ts
  | [] => rfl
  | T :: Ts => by simp only [tysU, flatEqTysB, flatEqTyB_tyU T, flatEqTysB_tysU Ts]
end

mutual
theorem foInB_tyU (fo : List Id) : ∀ T : Ty, foInB fo (tyU T) = foInB fo T
  | .BVType _ _ => rfl
  | .SetType A => by simp only [tyU, foInB, foInB_tyU fo A]
  | .BagType _ => rfl
  | .MapType A B => by simp only [tyU, foInB, foInB_tyU fo A, foInB_tyU fo B]
  | .FunctionType _ _ => rfl
  | .TupleType Ts => by simp only [tyU, foInB, foInsB_tysU fo Ts]
  | .ADTType _ _ => rfl
  | .IntegerType | .BooleanType | .RealType | .StringType | .UnitType | .CharType | .FPType _ _
  | .RoundingModeType | .TypeParameter _ | .RefinementType _ _ _ | .PropType | .SigmaType _ _
  | .PiType _ _ => rfl
theorem foInsB_tysU (fo : List Id) : ∀ Ts : List Ty, foInsB fo (tysU Ts) = foInsB fo Ts
  | [] => rfl
  | T :: Ts => by simp only [tysU, foInsB, foInB_tyU fo T, foInsB_tysU fo Ts]
end

theorem eqTyCheck_tyU (D : List Data) (T : Ty) : eqTyCheck D (tyU T) = eqTyCheck D T := by
  simp only [eqTyCheck, flatEqTyB_tyU, foInB_tyU]

section Reading
variable {tl : List native_String} {al : BackHints} {D : List Data} {S : List Sig}
  {Γ : List (Id × Ty)} {bk : List (native_String × SmtType)}

/-- The expression read back from the term that Inox prints of `e`, under the bound variables
`bk`. -/
abbrev rdB (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (bk : List (native_String × SmtType)) (e : Expr) : Expr :=
  back tl al (substSmt (boundSubst bk) (trM D S Γ e))

theorem rdB_nil (e : Expr) : rdB tl al D S Γ [] e = rd tl al D S Γ e := by
  simp only [rdB, rd, substSmt_nil]

/-- The facts `Φ'` of the readings are those that the facts `Φ` read as, under the bound variables
`bk`: each fact of `Φ` is a printed Boolean of the fragment, whose reading is a fact of `Φ'` of the
same value. -/
def FactsReadB (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (bk : List (native_String × SmtType)) (Φ Φ' : List (Expr × Bool)) : Prop :=
  ∀ p ∈ Φ, Printable tl al D S Γ bk p.1 ∧ infer D S Γ p.1 = some .bool ∧
    (rdB tl al D S Γ bk p.1, p.2) ∈ Φ'

theorem FactsReadB.nil (Φ' : List (Expr × Bool)) : FactsReadB tl al D S Γ bk [] Φ' :=
  fun _ h => (List.not_mem_nil h).elim

theorem FactsReadB.mono {Φ Φ' Ψ' : List (Expr × Bool)} (h : FactsReadB tl al D S Γ bk Φ Φ')
    (hs : Φ' ⊆ Ψ') : FactsReadB tl al D S Γ bk Φ Ψ' :=
  fun p hp => ⟨(h p hp).1, (h p hp).2.1, hs (h p hp).2.2⟩

theorem FactsReadB.append {Φ Ψ Φ' Ψ' : List (Expr × Bool)} (h1 : FactsReadB tl al D S Γ bk Φ Φ')
    (h2 : FactsReadB tl al D S Γ bk Ψ Ψ') : FactsReadB tl al D S Γ bk (Φ ++ Ψ) (Φ' ++ Ψ') := fun p hp =>
  (List.mem_append.mp hp).elim (fun hp => (h1.mono (List.subset_append_left _ _)) p hp)
    (fun hp => (h2.mono (List.subset_append_right _ _)) p hp)

theorem FactsReadB.filter {Φ Φ' : List (Expr × Bool)} (h : FactsReadB tl al D S Γ bk Φ Φ')
    {f g : Expr × Bool → Bool} (hfg : ∀ p ∈ Φ, f p = true → g (rdB tl al D S Γ bk p.1, p.2) = true) :
    FactsReadB tl al D S Γ bk (Φ.filter f) (Φ'.filter g) := fun p hp => by
  obtain ⟨hp, hf⟩ := List.mem_filter.mp hp
  obtain ⟨a, b, c⟩ := h p hp
  exact ⟨a, b, List.mem_filter.mpr ⟨c, hfg p hp hf⟩⟩

theorem factsReadB_nil_iff {Φ Φ' : List (Expr × Bool)} :
    FactsReadB tl al D S Γ [] Φ Φ' ↔ FactsRead tl al D S Γ Φ Φ' := by
  simp only [FactsReadB, FactsRead, rdB_nil]

/-- The reading of `e` can't get stuck where the facts of the readings hold if `e` can't where
its facts hold, and the facts of a printed Boolean read as those of its reading. -/
def SafeRd (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (bk : List (native_String × SmtType)) (e : Expr) : Prop :=
  (∀ Φ Φ', FactsReadB tl al D S Γ bk Φ Φ' → safeP D S Φ Γ e = true →
      safeP D S Φ' Γ (rdB tl al D S Γ bk e) = true) ∧
    (infer D S Γ e = some .bool → ∀ r,
      FactsReadB tl al D S Γ bk (boolFacts e r) (boolFacts (rdB tl al D S Γ bk e) r))

/-- `SafeRd` of the printed expressions of the fragment below the size `n`. -/
def SBelow (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (bk : List (native_String × SmtType)) (n : Nat) : Prop :=
  ∀ e, sizeOf e < n → Printable tl al D S Γ bk e → ∀ k, infer D S Γ e = some k →
    SafeRd tl al D S Γ bk e

/-- The facts of a Boolean whose facts are itself, read as those of its reading. -/
theorem bf_one {e x : Expr} {r : Bool} (hp : Printable tl al D S Γ bk e)
    (hk : infer D S Γ e = some .bool) (hx : rdB tl al D S Γ bk e = x)
    (he : boolFacts e r = [(e, r)]) (hxr : (x, r) ∈ boolFacts x r) :
    FactsReadB tl al D S Γ bk (boolFacts e r) (boolFacts x r) := by
  rw [he]; intro p hp'
  rw [List.mem_singleton.mp hp']
  exact ⟨hp, hk, by rw [hx]; exact hxr⟩

theorem safeP_eq (Φ : List (Expr × Bool)) (e : Expr) :
    safeP D S Φ Γ e = safeE D S (fun _ _ _ => false) Φ Γ e := rfl

/-- The first part of `SafeRd`. -/
def SafeA (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (bk : List (native_String × SmtType)) (e : Expr) : Prop :=
  ∀ Φ Φ', FactsReadB tl al D S Γ bk Φ Φ' → safeP D S Φ Γ e = true →
    safeP D S Φ' Γ (rdB tl al D S Γ bk e) = true

theorem sa_true {e : Expr} (h : ∀ Φ, safeP D S Φ Γ (rdB tl al D S Γ bk e) = true) :
    SafeA tl al D S Γ bk e := fun _ _ _ _ => h _

theorem sa_false {e : Expr} (h : ∀ Φ, safeP D S Φ Γ e = false) : SafeA tl al D S Γ bk e :=
  fun Φ _ _ hs => by rw [h Φ] at hs; cases hs

theorem sa_un {e a x : Expr} (hs : ∀ Φ, safeP D S Φ Γ e = safeP D S Φ Γ a)
    (hrd : rdB tl al D S Γ bk e = x)
    (hx : ∀ Φ, safeP D S Φ Γ x = safeP D S Φ Γ (rdB tl al D S Γ bk a))
    (iha : SafeA tl al D S Γ bk a) : SafeA tl al D S Γ bk e := by
  intro Φ Φ' hΦ h
  rw [hrd, hx]; rw [hs] at h
  exact iha Φ Φ' hΦ h

theorem sa_bin {e a b x : Expr}
    (hs : ∀ Φ, safeP D S Φ Γ e = (safeP D S Φ Γ a && safeP D S Φ Γ b))
    (hrd : rdB tl al D S Γ bk e = x)
    (hx : ∀ Φ, safeP D S Φ Γ x =
      (safeP D S Φ Γ (rdB tl al D S Γ bk a) && safeP D S Φ Γ (rdB tl al D S Γ bk b)))
    (iha : SafeA tl al D S Γ bk a) (ihb : SafeA tl al D S Γ bk b) : SafeA tl al D S Γ bk e := by
  intro Φ Φ' hΦ h
  rw [hrd, hx]; rw [hs] at h
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨iha Φ Φ' hΦ h.1, ihb Φ Φ' hΦ h.2⟩

theorem sa_tern {e a b c x : Expr}
    (hs : ∀ Φ, safeP D S Φ Γ e = (safeP D S Φ Γ a && safeP D S Φ Γ b && safeP D S Φ Γ c))
    (hrd : rdB tl al D S Γ bk e = x)
    (hx : ∀ Φ, safeP D S Φ Γ x = (safeP D S Φ Γ (rdB tl al D S Γ bk a) &&
      safeP D S Φ Γ (rdB tl al D S Γ bk b) && safeP D S Φ Γ (rdB tl al D S Γ bk c)))
    (iha : SafeA tl al D S Γ bk a) (ihb : SafeA tl al D S Γ bk b) (ihc : SafeA tl al D S Γ bk c) :
    SafeA tl al D S Γ bk e := by
  intro Φ Φ' hΦ h
  rw [hrd, hx]; rw [hs] at h
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨⟨iha Φ Φ' hΦ h.1.1, ihb Φ Φ' hΦ h.1.2⟩, ihc Φ Φ' hΦ h.2⟩

theorem safeAll_map {es : List Expr} (h : ∀ e ∈ es, SafeA tl al D S Γ bk e)
    {Φ Φ' : List (Expr × Bool)} (hΦ : FactsReadB tl al D S Γ bk Φ Φ')
    (hs : safeAllE D S (fun _ _ _ => false) Φ Γ es = true) :
    safeAllE D S (fun _ _ _ => false) Φ' Γ (es.map (rdB tl al D S Γ bk)) = true := by
  induction es with
  | nil => rfl
  | cons e es ihl =>
    simp only [safeAllE, Bool.and_eq_true, List.map_cons] at hs ⊢
    exact ⟨h e List.mem_cons_self Φ Φ' hΦ hs.1,
      ihl (fun x hx => h x (List.mem_cons_of_mem _ hx)) hs.2⟩

theorem safeSeq_map {r : Bool} {es : List Expr} (h : ∀ e ∈ es, SafeRd tl al D S Γ bk e)
    (hk : ∀ e ∈ es, infer D S Γ e = some .bool) :
    ∀ {Φ Φ' : List (Expr × Bool)}, FactsReadB tl al D S Γ bk Φ Φ' →
    safeSeqE D S (fun _ _ _ => false) r Φ Γ es = true →
    safeSeqE D S (fun _ _ _ => false) r Φ' Γ (es.map (rdB tl al D S Γ bk)) = true := by
  induction es with
  | nil => intros; rfl
  | cons e es ihl =>
    intro Φ Φ' hΦ hs
    simp only [safeSeqE, Bool.and_eq_true, List.map_cons] at hs ⊢
    have he := h e List.mem_cons_self
    exact ⟨he.1 Φ Φ' hΦ hs.1,
      ihl (fun x hx => h x (List.mem_cons_of_mem _ hx)) (fun x hx => hk x (List.mem_cons_of_mem _ hx))
        ((he.2 (hk e List.mem_cons_self) r).append hΦ) hs.2⟩

/-! ## What `safeE` asks of the facts -/

theorem rdB_integerLiteral (i : Int) : rdB tl al D S Γ bk (.IntegerLiteral i) = .IntegerLiteral i := by
  simp only [rdB, back, trM, substSmt, backG]

theorem rdB_fraction {n d : Int} (hd : d ≠ 0) : ∃ n' d', rdB tl al D S Γ bk (.FractionLiteral n d) =
    .FractionLiteral n' d' ∧ d' ≠ 0 ∧ (n' = 0 ↔ n = 0) := by
  simp only [rdB, back, trM, substSmt]
  split
  · rename_i hneg
    simp only [substSmt, backG]
    have hden : (0 : Int) < ((native_mk_rational (-n) (-d)).den : Int) := by
      exact_mod_cast (native_mk_rational (-n) (-d)).den_pos
    refine ⟨_, _, rfl, by omega, ?_⟩
    have hd0 : ((-d : Int) : ℚ) ≠ 0 := by exact_mod_cast (by omega : -d ≠ 0)
    simp only [native_mk_rational, neg_eq_zero, Rat.num_eq_zero, div_eq_zero_iff, hd0, or_false,
      Int.cast_eq_zero]
  · rename_i hnn
    have hd' : 0 ≤ d := by omega
    simp only [substSmt, lit, hd', ↓reduceIte]
    split
    · simp only [substSmt, backG]; exact ⟨_, _, rfl, hd, Iff.rfl⟩
    · simp only [substSmt, backG, neg_neg]; exact ⟨_, _, rfl, hd, Iff.rfl⟩

theorem litNonzero_rdB {b : Expr} {k : K} (hk : infer D S Γ b = some k) (h : litNonzero b = true) :
    litNonzero (rdB tl al D S Γ bk b) = true := by
  cases b <;> simp only [litNonzero] at h
  case IntegerLiteral i => rw [rdB_integerLiteral]; exact h
  case FractionLiteral n d =>
    have hd : d ≠ 0 := by
      simp only [infer] at hk; split at hk
      · assumption
      · cases hk
    obtain ⟨n', d', he, -, hn⟩ := rdB_fraction (tl := tl) (al := al) (D := D) (S := S) (Γ := Γ)
      (bk := bk) (n := n) hd
    rw [he]; simp only [litNonzero, decide_eq_true_eq] at h ⊢
    exact fun h' => h (hn.mp h')
  all_goals cases h

theorem litAt_rdB {T : Ty} {y : Expr} {k : K} (hk : infer D S Γ y = some k) {i : Int}
    (h : litAt T y = some i) : litAt T (rdB tl al D S Γ bk y) = some i := by
  unfold litAt at h
  split at h
  · rw [rdB_integerLiteral]; exact h
  · rename_i d
    split at h
    · cases h
    · rename_i hd
      cases h
      obtain ⟨n', d', he, hd', hn⟩ := rdB_fraction (tl := tl) (al := al) (D := D) (S := S) (Γ := Γ)
        (bk := bk) (n := 0) hd
      rw [he, hn.mpr rfl]
      simp only [litAt, hd', ↓reduceIte]
  · cases h

theorem cmpRefutes_rdB {T : Ty} {b x y : Expr} {f : Int → Int → Bool} {r : Bool}
    (hx : ∃ k, infer D S Γ x = some k) (hy : ∃ k, infer D S Γ y = some k)
    (h : cmpRefutes T b f x y r = true) :
    cmpRefutes T (rdB tl al D S Γ bk b) f (rdB tl al D S Γ bk x) (rdB tl al D S Γ bk y) r = true := by
  obtain ⟨kx, hx⟩ := hx
  obtain ⟨ky, hy⟩ := hy
  simp only [cmpRefutes, Bool.or_eq_true, Bool.and_eq_true, Option.any_eq_true] at h ⊢
  rcases h with ⟨he, i, hi, hf⟩ | ⟨he, i, hi, hf⟩
  · rw [exprBeq_eq _ _ he]
    exact .inl ⟨exprBeq_refl _, i, litAt_rdB hy hi, hf⟩
  · rw [exprBeq_eq _ _ he]
    exact .inr ⟨exprBeq_refl _, i, litAt_rdB hx hi, hf⟩

theorem refutesZero_ty {T : Ty} {b p : Expr} {r : Bool} (h : refutesZero T b p r = true) :
    T = .IntegerType ∨ T = .RealType := by
  have hl : ∀ y i, litAt T y = some i → T = .IntegerType ∨ T = .RealType := fun y i hy => by
    unfold litAt at hy
    split at hy
    · exact .inl rfl
    · exact .inr rfl
    · cases hy
  cases p <;> simp only [refutesZero, cmpRefutes, Bool.or_eq_true, Bool.and_eq_true,
    Option.any_eq_true] at h
  all_goals first
    | (rcases h with ⟨-, i, hi, -⟩ | ⟨-, i, hi, -⟩ <;> exact hl _ _ hi)
    | cases h

theorem litAt_kind {T : Ty} {y : Expr} {i : Int} {k : K} (hy : infer D S Γ y = some k)
    (h : litAt T y = some i) : k = .int ∨ k = .real := by
  cases T <;> cases y <;> simp only [litAt] at h
  all_goals first | cases h | skip
  · simp only [infer, Option.some.injEq] at hy; exact .inl hy.symm
  · simp only [infer] at hy; split at hy
    · simp only [Option.some.injEq] at hy; exact .inr hy.symm
    · cases hy

end Reading

section Facts
variable {tl : List native_String} {al : BackHints} {D : List Data} {S : List Sig}
  {Γ : List (Id × Ty)} {bk : List (native_String × SmtType)}

theorem tyE_rdB (hR : ReadsBack tl al D S Γ) (hB : BoundOk al S bk) {a : Expr}
    (hp : Printable tl al D S Γ bk a) {k : K} (h : infer D S Γ a = some k) :
    tyE D S Γ (rdB tl al D S Γ bk a) = tyU (tyE D S Γ a) := by
  rw [(factsU hR (readsAs hR hB hp h).1).2.2.2.2, (facts hR h).2.2.2.2, K.unsign_ty']

theorem rdB_equals (hR : ReadsBack tl al D S Γ) (hB : BoundOk al S bk) {x y : Expr}
    (hp : Printable tl al D S Γ bk (.Equals x y)) (hk : ∃ k, infer D S Γ (.Equals x y) = some k) :
    rdB tl al D S Γ bk (.Equals x y) = .Equals (rdB tl al D S Γ bk x) (rdB tl al D S Γ bk y) := by
  obtain ⟨k, hk⟩ := hk
  simp only [infer] at hk
  split at hk
  · rename_i kx ky hx hy
    have px := (readsAs hR hB (hp.sub x (by simp [readSubs])) hx).2.2.1
    have py := (readsAs hR hB (hp.sub y (by simp [readSubs])) hy).2.2.1
    simp only [rdB, back] at px py ⊢
    simp only [trM, substSmt, backG, px, py, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  · cases hk

/-- The operands of a comparison of the fragment. -/
theorem infer_cmp_args {x y : Expr} {k : K}
    (h : (match infer D S Γ x, infer D S Γ y with
      | some .int, some .int => some .bool
      | some (.bv s w), some (.bv s' w') => if s = s' ∧ w = w' then some .bool else none
      | some .real, some .real => some .bool
      | _, _ => none) = some k) :
    ∃ kx ky, infer D S Γ x = some kx ∧ infer D S Γ y = some ky ∧ kx.ty.isBv = ky.ty.isBv := by
  split at h
  · rename_i hx hy; exact ⟨_, _, hx, hy, rfl⟩
  · rename_i hx hy; exact ⟨_, _, hx, hy, rfl⟩
  · rename_i hx hy; exact ⟨_, _, hx, hy, rfl⟩
  · cases h

theorem isBv_of_cmpRefutes (hR : ReadsBack tl al D S Γ) {T : Ty} {b x y : Expr}
    {f : Int → Int → Bool} {r : Bool} {kx ky : K} (hx : infer D S Γ x = some kx)
    (hy : infer D S Γ y = some ky) (hxy : kx.ty.isBv = ky.ty.isBv)
    (h : cmpRefutes T b f x y r = true) : isBv D S Γ x = false := by
  rw [(facts hR hx).1]
  simp only [cmpRefutes, Bool.or_eq_true, Bool.and_eq_true, Option.any_eq_true] at h
  rcases h with ⟨-, i, hi, -⟩ | ⟨-, i, hi, -⟩
  · rw [hxy]; rcases litAt_kind hy hi with rfl | rfl <;> rfl
  · rcases litAt_kind hx hi with rfl | rfl <;> rfl

set_option hygiene false in
/-- `refutesZero` of a comparison of the fragment, read back. -/
macro "rz_cmp_tac" : tactic => `(tactic| (
  obtain ⟨kx, ky, hx, hy, hxy⟩ := infer_cmp_args (by simp only [infer] at hk; exact hk)
  simp only [refutesZero] at h ⊢
  have hbv := isBv_of_cmpRefutes hR hx hy hxy h
  simp only [rdB, back, trM, substSmt, hbv, Bool.false_eq_true, ↓reduceIte, backG]
  exact cmpRefutes_rdB ⟨_, hx⟩ ⟨_, hy⟩ h))

/-- What a fact says of the zero of a divisor, its reading says of the divisor read back. -/
theorem refutesZero_rdB (hR : ReadsBack tl al D S Γ) (hB : BoundOk al S bk) {T : Ty} {b p : Expr}
    {r : Bool} (hp : Printable tl al D S Γ bk p) (hk : infer D S Γ p = some .bool)
    (h : refutesZero T b p r = true) :
    refutesZero T (rdB tl al D S Γ bk b) (rdB tl al D S Γ bk p) r = true := by
  cases p
  case Equals x y =>
    have hk' := hk
    simp only [infer] at hk'
    split at hk'
    · rename_i kx ky hx hy
      rw [rdB_equals hR hB hp ⟨_, hk⟩]
      simp only [refutesZero] at h ⊢
      exact cmpRefutes_rdB ⟨_, hx⟩ ⟨_, hy⟩ h
    · cases hk'
  case LessThan x y => rz_cmp_tac
  case GreaterThan x y => rz_cmp_tac
  case LessEquals x y => rz_cmp_tac
  case GreaterEquals x y => rz_cmp_tac
  all_goals simp [refutesZero] at h

/-- What `nonzero` says of a divisor where the facts hold, it says of its reading where the
readings of the facts hold, at its type without signedness. -/
theorem nonzero_rdB (hR : ReadsBack tl al D S Γ) (hB : BoundOk al S bk) {T : Ty} {b : Expr}
    {k : K} (hb : infer D S Γ b = some k) {Φ Φ' : List (Expr × Bool)}
    (hΦ : FactsReadB tl al D S Γ bk Φ Φ') (h : nonzero T Φ b = true) :
    nonzero (tyU T) Φ' (rdB tl al D S Γ bk b) = true := by
  cases T
  case BVType => rfl
  all_goals
    simp only [nonzero, tyU, Bool.or_eq_true, List.any_eq_true] at h ⊢
    rcases h with h | ⟨p, hp, hz⟩
    · exact .inl (litNonzero_rdB hb h)
    · right
      obtain ⟨hpp, hpk, hm⟩ := hΦ p hp
      exact ⟨_, hm, refutesZero_rdB hR hB hpp hpk hz⟩

theorem rdB_isConstructor (hR : ReadsBack tl al D S Γ) {a : Expr} {c : Id}
    (hp : Printable tl al D S Γ bk (.IsConstructor a c)) {k : K}
    (hk : infer D S Γ (.IsConstructor a c) = some k) :
    rdB tl al D S Γ bk (.IsConstructor a c) = .IsConstructor (rdB tl al D S Γ bk a) c := by
  simp only [infer] at hk
  split at hk
  · rename_i d i fs hc
    have hnt : d.tuple = false := by
      have := hp.node; simp only [printableNode, hc] at this; simpa using this
    obtain ⟨hcn, -⟩ := hR.ctors c d i fs hc hnt
    simp only [rdB, back, trM, substSmt, hc, backG, ← hcn]
  · cases hk

/-- What `refutesCtor` says of the facts, it says of their readings. -/
theorem refutesCtor_rdB (hR : ReadsBack tl al D S Γ) {a : Expr} {c : Id}
    {Φ Φ' : List (Expr × Bool)} (hΦ : FactsReadB tl al D S Γ bk Φ Φ')
    (h : refutesCtor Φ a c = true) : refutesCtor Φ' (rdB tl al D S Γ bk a) c = true := by
  simp only [refutesCtor, List.any_eq_true] at h ⊢
  obtain ⟨⟨p, b⟩, hp, hz⟩ := h
  cases p <;> simp only [Bool.false_eq_true] at hz
  case IsConstructor a' c' =>
    obtain ⟨hpp, hpk, hm⟩ := hΦ _ hp
    rw [rdB_isConstructor hR hpp hpk] at hm
    refine ⟨_, hm, ?_⟩
    simp only [Bool.and_eq_true] at hz ⊢
    rw [exprBeq_eq _ _ hz.1]
    exact ⟨exprBeq_refl _, hz.2⟩

theorem selSafe_rdB (hR : ReadsBack tl al D S Γ) {a : Expr} {x : Id}
    {Φ Φ' : List (Expr × Bool)} (hΦ : FactsReadB tl al D S Γ bk Φ Φ')
    (h : selSafe D Φ a x = true) : selSafe D Φ' (rdB tl al D S Γ bk a) x = true := by
  unfold selSafe at h ⊢
  split at h
  · simp only [List.all_eq_true] at h ⊢
    intro j hj
    have := h j hj
    simp only [Bool.or_eq_true] at this ⊢
    rcases this with h1 | h1
    · exact .inl h1
    · right
      split at h1
      · rename_i c hc
        first | exact refutesCtor_rdB hR hΦ h1 | (simp only [hc]; exact refutesCtor_rdB hR hΦ h1)
      · cases h1
  · cases h

/-- The assumption of a fact, read back. -/
theorem assumed_rdB {p : Expr} {Φ Φ' : List (Expr × Bool)} (hΦ : FactsReadB tl al D S Γ bk Φ Φ')
    (h : (Φ.any fun q => exprBeq q.1 p && q.2) = true) :
    (Φ'.any fun q => exprBeq q.1 (rdB tl al D S Γ bk p) && q.2) = true := by
  simp only [List.any_eq_true, Bool.and_eq_true] at h ⊢
  obtain ⟨q, hq, he, ht⟩ := h
  obtain ⟨-, -, hm⟩ := hΦ q hq
  refine ⟨_, hm, ?_, ht⟩
  rw [exprBeq_eq _ _ he]; exact exprBeq_refl _

end Facts

end Inox.Bridge
