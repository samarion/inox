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

/-- The variables that the reading of `e` mentions are those that `e` does. -/
def FreeRd (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (bk : List (native_String × SmtType)) (e : Expr) : Prop :=
  ∀ y, occurs_free y (rdB tl al D S Γ bk e) = true → occurs_free y e = true

mutual
theorem fv_Kty (y : Id) : ∀ k : K, occurs_free_type y k.ty = false
  | .int | .bool | .real | .bv _ _ | .str | .data _ | .nil | .cons _ _ => by
    simp [K.ty, occurs_free_type, occurs_free_types]
  | .set k => by simp only [K.ty, occurs_free_type]; exact fv_Kty y k
  | .map a b => by simp only [K.ty, occurs_free_type, fv_Kty y a, fv_Kty y b, Bool.or_self]
  | .tuple ks => by simp only [K.ty, occurs_free_type]; exact fv_Ktys y ks
  | .fn as b => by simp only [K.ty, occurs_free_type, fv_Ktys y as, fv_Kty y b, Bool.or_self]
theorem fv_Ktys (y : Id) : ∀ k : K, occurs_free_types y (K.tys k) = false
  | .cons k ks => by simp only [K.tys, occurs_free_types, fv_Kty y k, fv_Ktys y ks, Bool.or_self]
  | .int | .bool | .real | .bv _ _ | .str | .data _ | .nil | .set _ | .map _ _ | .tuple _
  | .fn _ _ => by simp [K.tys, occurs_free_types]
end

/-- The types of the kinds mention no variables. -/
theorem fv_kind {T : Ty} {k : K} (h : kind D T = some k) (y : Id) : occurs_free_type y T = false := by
  rw [kind_spec' T k h]; exact fv_Kty y k

theorem fv_tyOfN (y : Id) : ∀ (n : Nat) (T : SmtType), occurs_free_type y (tyOfN tl n T) = false
  | 0, _ => by simp [tyOfN, occurs_free_type]
  | n + 1, T => by
    unfold tyOfN
    split
    all_goals try simp [occurs_free_type, occurs_free_types, fv_tyOfN y n]
    split
    · simp only [occurs_free_type]
      generalize (firstFields _) = l
      induction l with
      | nil => simp [occurs_free_types]
      | cons a l ihl => simp [occurs_free_types, fv_tyOfN y n] at ihl ⊢; exact ihl
    · simp [occurs_free_type, occurs_free_types]

theorem fv_tyOf (y : Id) (T : SmtType) : occurs_free_type y (tyOf tl T) = false := fv_tyOfN y _ T

theorem fv_exprs_map {f : Expr → Expr} {y : Id} : ∀ {es : List Expr},
    (∀ e ∈ es, occurs_free y (f e) = true → occurs_free y e = true) →
    occurs_free_exprs y (es.map f) = true → occurs_free_exprs y es = true
  | [], _, h => by simp [occurs_free_exprs] at h
  | e :: es, hf, h => by
    simp only [List.map_cons, occurs_free_exprs, Bool.or_eq_true] at h ⊢
    exact h.imp (hf e List.mem_cons_self) (fv_exprs_map (fun x hx => hf x (List.mem_cons_of_mem _ hx)))

example (P Q R S : Prop) (h1 : P → Q) (h2 : R → S) (h : P ∨ R) : Q ∨ S := by tauto

/-- The reading of `e` can't get stuck where the facts of the readings hold if `e` can't where
its facts hold, and the facts of a printed Boolean read as those of its reading. -/
def SafeRd (tl : List native_String) (al : BackHints) (D : List Data) (S : List Sig)
    (Γ : List (Id × Ty)) (bk : List (native_String × SmtType)) (e : Expr) : Prop :=
  (∀ Φ Φ', FactsReadB tl al D S Γ bk Φ Φ' → safeP D S Φ Γ e = true →
      safeP D S Φ' Γ (rdB tl al D S Γ bk e) = true) ∧
    (infer D S Γ e = some .bool → ∀ r,
      FactsReadB tl al D S Γ bk (boolFacts e r) (boolFacts (rdB tl al D S Γ bk e) r)) ∧
    FreeRd tl al D S Γ bk e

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
        ((he.2.1 (hk e List.mem_cons_self) r).append hΦ) hs.2⟩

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

/-! ## The cases -/

section Cases
variable {tl : List native_String} {al : BackHints} {D : List Data} {S : List Sig}
  {Γ : List (Id × Ty)} {bk : List (native_String × SmtType)}

set_option hygiene false in
set_option hygiene false in
/-- The third part of `SafeRd`, of an expression whose reading `hrd` computes. -/
macro "fr_tac" : tactic => `(tactic| (
  intro y hy
  rw [hrd] at hy
  simp only [occurs_free, occurs_free_exprs, occurs_free_types, Bool.or_eq_true, Bool.false_eq_true,
    or_false, false_or] at hy ⊢
  all_goals (repeat' (refine Or.elim hy (fun hy => ?_) (fun hy => ?_)))
  all_goals first
    | with_reducible exact hy
    | (have h' := iha.2.2 y hy; simp [h']; done)
    | (have h' := ihb.2.2 y hy; simp [h']; done)
    | (have h' := ihc.2.2 y hy; simp [h']; done)
    | (have h' := ihe.2.2 y hy; simp [h']; done)
    | (have h' := ihs.2.2 y hy; simp [h']; done)
    | (have h' := ihu.2.2 y hy; simp [h']; done)
    | (have h' := ihp.2.2 y hy; simp [h']; done)
    | (have h' := ihm.2.2 y hy; simp [h']; done)
    | (have h' := ihx.2.2 y hy; simp [h']; done)
    | (have h' := ihw.2.2 y hy; simp [h']; done)
    | (have h' := fv_exprs_map (fun e he => (ihs e he).2.2 y) hy; simp [h']; done)))

set_option hygiene false in
/-- `fr_tac`, once the reading is computed in `hy`. -/
macro "fr_core" : tactic => `(tactic| (
  simp only [occurs_free, occurs_free_exprs, occurs_free_types, Bool.or_eq_true, Bool.false_eq_true,
    or_false, false_or] at hy ⊢
  all_goals (repeat' (refine Or.elim hy (fun hy => ?_) (fun hy => ?_)))
  all_goals first
    | with_reducible exact hy
    | (have h' := iha.2.2 y hy; simp [h']; done)
    | (have h' := ihb.2.2 y hy; simp [h']; done)
    | (have h' := ihc.2.2 y hy; simp [h']; done)
    | (have h' := ihe.2.2 y hy; simp [h']; done)
    | (have h' := ihs.2.2 y hy; simp [h']; done)
    | (have h' := ihu.2.2 y hy; simp [h']; done)
    | (have h' := ihp.2.2 y hy; simp [h']; done)
    | (have h' := ihm.2.2 y hy; simp [h']; done)
    | (have h' := ihx.2.2 y hy; simp [h']; done)
    | (have h' := ihw.2.2 y hy; simp [h']; done)
    | (have h' := fv_exprs_map (fun e he => (ihs e he).2.2 y) hy; simp [h']; done)))

/-- The second part of `SafeRd` of an expression that is no Boolean. -/
macro "nb_tac" : tactic => `(tactic| (
  intro hb
  simp only [infer] at hb
  repeat' (first | (split at hb) | (split_ifs at hb))
  all_goals first | (cases hb; done) | (simp at hb; done) | (simp_all; done)))

set_option hygiene false in
/-- The second part of `SafeRd` of a Boolean whose facts are itself, and whose reading `hrd`
computes. -/
macro "bf_tac" : tactic => `(tactic| (
  intro hb r
  rw [hrd]
  exact bf_one hp hb hrd (by cases r <;> rfl) (by cases r <;> simp [boolFacts])))

set_option hygiene false in
/-- The kinds of the two operands of an operation of the fragment. -/
macro "args2_tac" : tactic => `(tactic| (
  simp only [infer] at h
  repeat' (first | (split at h) | (split_ifs at h))
  all_goals first | (cases h; done) | exact ⟨⟨_, by assumption⟩, ⟨_, by assumption⟩⟩))

set_option hygiene false in
macro "args1_tac" : tactic => `(tactic| (
  simp only [infer] at h
  repeat' (first | (split at h) | (split_ifs at h))
  all_goals first | (cases h; done) | exact ⟨_, by assumption⟩ | (exact ⟨_, (by assumption : _ ∧ _).1⟩)))

theorem sr_variable (hR : ReadsBack tl al D S Γ) {x : Id}
    (hp : Printable tl al D S Γ bk (.Variable x)) {k : K} (h : infer D S Γ (.Variable x) = some k) :
    SafeRd tl al D S Γ bk (.Variable x) := by
  simp only [infer] at h
  cases hx : Γ.lookup x with
  | none => simp [hx] at h
  | some T =>
    have hc := hR.varNotCall x T hx
    have hrd : rdB tl al D S Γ bk (.Variable x) = .Variable x := by
      simp only [rdB, back, trM, hx, substSmt]
      rcases substConst_bound bk (nm x) (trT D T) with he | he <;> rw [he] <;>
        simp only [backG, hc, Bool.false_eq_true, ↓reduceIte, idOf_nm]
    exact ⟨sa_true fun Φ => by rw [hrd]; simp [safeP, safeE], by bf_tac, by fr_tac⟩

theorem sr_integerLiteral {i : Int} : SafeRd tl al D S Γ bk (.IntegerLiteral i) :=
  ⟨sa_true fun Φ => by rw [rdB_integerLiteral]; simp [safeP, safeE], by nb_tac,
    fun y hy => by simp [rdB_integerLiteral, occurs_free] at hy⟩

theorem sr_booleanLiteral {b : Bool} (hp : Printable tl al D S Γ bk (.BooleanLiteral b)) :
    SafeRd tl al D S Γ bk (.BooleanLiteral b) := by
  have hrd : rdB tl al D S Γ bk (.BooleanLiteral b) = .BooleanLiteral b := by
    simp only [rdB, back, trM, substSmt, backG]
  exact ⟨sa_true fun Φ => by rw [hrd]; simp [safeP, safeE], by bf_tac, by fr_tac⟩

theorem sr_bvLiteral {s : Bool} {w x : Int} : SafeRd tl al D S Γ bk (.BVLiteral s w x) := by
  have hrd : rdB tl al D S Γ bk (.BVLiteral s w x) = .BVLiteral false w x := by
    simp only [rdB, back, trM, substSmt, backG]
  exact ⟨sa_true fun Φ => by rw [hrd]; simp [safeP, safeE], by nb_tac, by fr_tac⟩

theorem sr_stringLiteral {cs : List Int} : SafeRd tl al D S Γ bk (.StringLiteral cs) := by
  have hrd : ∃ cs', rdB tl al D S Γ bk (.StringLiteral cs) = .StringLiteral cs' := by
    simp only [rdB, back, trM, substSmt, backG]; exact ⟨_, rfl⟩
  obtain ⟨cs', hrd⟩ := hrd
  exact ⟨sa_true fun Φ => by rw [hrd]; simp [safeP, safeE], by nb_tac, by fr_tac⟩

theorem sr_fractionLiteral {n d : Int} {k : K} (h : infer D S Γ (.FractionLiteral n d) = some k) :
    SafeRd tl al D S Γ bk (.FractionLiteral n d) := by
  have hd : d ≠ 0 := by
    simp only [infer] at h; split at h
    · assumption
    · cases h
  obtain ⟨n', d', hrd, -⟩ := rdB_fraction (tl := tl) (al := al) (D := D) (S := S) (Γ := Γ)
    (bk := bk) (n := n) hd
  exact ⟨sa_true fun Φ => by rw [hrd]; simp [safeP, safeE], by nb_tac, by fr_tac⟩

theorem sr_ifExpr (hR : ReadsBack tl al D S Γ) (hB : BoundOk al S bk) {c a b : Expr}
    (ih : SBelow tl al D S Γ bk (sizeOf (Expr.IfExpr c a b)))
    (hp : Printable tl al D S Γ bk (.IfExpr c a b)) {k : K}
    (h : infer D S Γ (.IfExpr c a b) = some k) : SafeRd tl al D S Γ bk (.IfExpr c a b) := by
  simp only [infer] at h
  split at h
  · rename_i ka kb hc ha hb
    split at h
    · rename_i hk; subst hk
      have ihc := ih c (by size_tac) (hp.sub c (by simp [readSubs])) _ hc
      have iha := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
      have ihb := ih b (by size_tac) (hp.sub b (by simp [readSubs])) _ hb
      obtain ⟨-, -, pc, qc, -⟩ := readsAs hR hB (hp.sub c (by simp [readSubs])) hc
      obtain ⟨-, -, pa, -⟩ := readsAs hR hB (hp.sub a (by simp [readSubs])) ha
      obtain ⟨-, -, pb, -⟩ := readsAs hR hB (hp.sub b (by simp [readSubs])) hb
      have hrd : rdB tl al D S Γ bk (.IfExpr c a b) =
          .IfExpr (rdB tl al D S Γ bk c) (rdB tl al D S Γ bk a) (rdB tl al D S Γ bk b) := by
        simp only [rdB, back] at pc qc pa pb ⊢
        simp only [trM, substSmt, backG_ite_plain _ qc, pc, pa, pb, Bool.or_false,
          Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, by bf_tac, by fr_tac⟩
      intro Φ Φ' hΦ hs
      rw [hrd]
      simp only [safeP, safeE, Bool.and_eq_true] at hs ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hs
      exact ⟨⟨ihc.1 Φ Φ' hΦ h1, iha.1 _ _ ((ihc.2.1 hc true).append hΦ) h2⟩,
        ihb.1 _ _ ((ihc.2.1 hc false).append hΦ) h3⟩
    · cases h
  · cases h

theorem sr_not (hR : ReadsBack tl al D S Γ) (hB : BoundOk al S bk) {a : Expr}
    (ih : SBelow tl al D S Γ bk (sizeOf (Expr.Not a)))
    (hp : Printable tl al D S Γ bk (.Not a)) {k : K}
    (h : infer D S Γ (.Not a) = some k) : SafeRd tl al D S Γ bk (.Not a) := by
  simp only [infer] at h
  split at h
  · rename_i ha
    have iha := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
    obtain ⟨-, -, pa, qa, -⟩ := readsAs hR hB (hp.sub a (by simp [readSubs])) ha
    have hrd : rdB tl al D S Γ bk (.Not a) = .Not (rdB tl al D S Γ bk a) := by
      simp only [rdB, back] at pa qa ⊢
      simp only [trM, substSmt, backG_not_plain _ qa, pa, Bool.false_eq_true, ↓reduceIte]
    refine ⟨sa_un (fun _ => by simp only [safeP, safeE]) hrd (fun _ => by simp only [safeP, safeE])
      iha.1, fun hb r => ?_, by fr_tac⟩
    rw [hrd]
    simp only [boolFacts]
    intro p hp'
    rcases List.mem_cons.mp hp' with rfl | hp'
    · exact ⟨hp, hb, by rw [hrd]; exact List.mem_cons_self⟩
    · exact ((iha.2.1 ha (!r)).mono (List.subset_cons_self _ _)) p hp'
  · cases h

theorem sr_implies (hR : ReadsBack tl al D S Γ) (hB : BoundOk al S bk) {a b : Expr}
    (ih : SBelow tl al D S Γ bk (sizeOf (Expr.Implies a b)))
    (hp : Printable tl al D S Γ bk (.Implies a b)) {k : K}
    (h : infer D S Γ (.Implies a b) = some k) : SafeRd tl al D S Γ bk (.Implies a b) := by
  simp only [infer] at h
  split at h
  · rename_i hab
    obtain ⟨ha, hb⟩ := hab
    have iha := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
    have ihb := ih b (by size_tac) (hp.sub b (by simp [readSubs])) _ hb
    obtain ⟨-, -, pa, -⟩ := readsAs hR hB (hp.sub a (by simp [readSubs])) ha
    obtain ⟨-, -, pb, -⟩ := readsAs hR hB (hp.sub b (by simp [readSubs])) hb
    have hrd : rdB tl al D S Γ bk (.Implies a b) =
        .Implies (rdB tl al D S Γ bk a) (rdB tl al D S Γ bk b) := by
      simp only [rdB, back] at pa pb ⊢
      simp only [trM, substSmt, backG, pa, pb, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, fun hk r => ?_, by fr_tac⟩
    · intro Φ Φ' hΦ hs
      rw [hrd]
      simp only [safeP, safeE, Bool.and_eq_true] at hs ⊢
      exact ⟨iha.1 Φ Φ' hΦ hs.1, ihb.1 _ _ ((iha.2.1 ha true).append hΦ) hs.2⟩
    · cases r
      · rw [hrd]
        simp only [boolFacts]
        exact (iha.2.1 ha true).append (ihb.2.1 hb false)
      · rw [hrd]; exact bf_one hp hk hrd rfl (by simp [boolFacts])
  · cases h

theorem rdB_andT (hR : ReadsBack tl al D S Γ) (hB : BoundOk al S bk) {es : List Expr}
    (hne : es ≠ []) (hp : ∀ e ∈ es, Printable tl al D S Γ bk e)
    (hk : ∀ e ∈ es, ∃ k, infer D S Γ e = some k) (isOr : Bool) :
    back tl al (substSmt (boundSubst bk) (if isOr then orT (trsM D S Γ es) else andT (trsM D S Γ es))) =
      if isOr then .Or (es.map (rdB tl al D S Γ bk)) else .And (es.map (rdB tl al D S Γ bk)) := by
  have hq : ∀ e ∈ es, al.propE (rdB tl al D S Γ bk e) = false := fun e he => by
    obtain ⟨k, hk⟩ := hk e he
    exact (readsAs hR hB (hp e he) hk).2.2.1
  cases es with
  | nil => exact absurd rfl hne
  | cons e es =>
    have hm : ((trsM D S Γ es).map (substSmt (boundSubst bk))).map (backG tl al al.calls) =
        es.map fun x => back tl al (substSmt (boundSubst bk) (trM D S Γ x)) := by
      rw [trsM_eq, List.map_map, List.map_map]; rfl
    have hq2 : (backG tl al al.calls (substSmt (boundSubst bk) (trM D S Γ e)) ::
        es.map (fun x => backG tl al al.calls (substSmt (boundSubst bk) (trM D S Γ x)))).any
          al.propE = false := by
      simp only [List.any_cons, List.any_map, Bool.or_eq_false_iff, List.any_eq_false,
        Function.comp, Bool.not_eq_true]
      exact ⟨hq e List.mem_cons_self, fun x hx => hq x (List.mem_cons_of_mem _ hx)⟩
    cases isOr
    · simp only [back, trsM, substSmt, substSmt_andT, List.map_cons, andT, backG, backAndG_andT, hm,
        hq2, Bool.false_eq_true, ↓reduceIte]
      rfl
    · simp only [back, trsM, substSmt, substSmt_orT, List.map_cons, orT, backG, backOrG_orT, hm,
        hq2, Bool.false_eq_true, ↓reduceIte]
      rfl

theorem sr_andOr (hR : ReadsBack tl al D S Γ) (hB : BoundOk al S bk) {es : List Expr}
    (isOr : Bool) (ih : ∀ e ∈ es, SafeRd tl al D S Γ bk e)
    (hp : Printable tl al D S Γ bk (if isOr then .Or es else .And es))
    (hall : inferAll D S Γ es = true) :
    SafeRd tl al D S Γ bk (if isOr then .Or es else .And es) := by
  have hk := (inferAll_iff es).mp hall
  have hps : ∀ e ∈ es, Printable tl al D S Γ bk e := fun e he =>
    hp.sub e (by cases isOr <;> simpa [readSubs] using he)
  have hL : ∀ r, FactsReadB tl al D S Γ bk (boolFactsL es r)
      (boolFactsL (es.map (rdB tl al D S Γ bk)) r) := fun r p hp' => by
    obtain ⟨x, hx, hpx⟩ := mem_boolFactsL.mp hp'
    have hix := (ih x hx).2.1 (hk x hx) r p hpx
    exact ⟨hix.1, hix.2.1, mem_boolFactsL.mpr ⟨_, List.mem_map_of_mem hx, hix.2.2⟩⟩
  by_cases hne : es = []
  · subst hne
    have hrd : rdB tl al D S Γ bk (if isOr then .Or [] else .And []) = .BooleanLiteral (!isOr) := by
      cases isOr <;> simp only [rdB, back, trM, trsM, andT, orT, substSmt, backG] <;> rfl
    refine ⟨sa_true fun Φ => by rw [hrd]; simp [safeP, safeE], fun hb r => ?_,
      fun y hy => by rw [hrd] at hy; simp [occurs_free] at hy⟩
    cases isOr <;> cases r
    all_goals simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false] at hp hb hrd ⊢
    all_goals first
      | (simp only [boolFacts, boolFactsL]; exact FactsReadB.nil _)
      | (rw [hrd]; exact bf_one hp hb hrd (by simp [boolFacts]) (by simp [boolFacts]))
  · have hrd0 := rdB_andT hR hB hne hps (fun e he => ⟨_, hk e he⟩) isOr
    have hrd : rdB tl al D S Γ bk (if isOr then .Or es else .And es) =
        if isOr then .Or (es.map (rdB tl al D S Γ bk)) else .And (es.map (rdB tl al D S Γ bk)) := by
      cases isOr <;> exact hrd0
    refine ⟨fun Φ Φ' hΦ hs => ?_, fun hb r => ?_, fun y hy => ?_⟩
    rotate_left 2
    · rw [hrd] at hy
      cases isOr <;> simp only [occurs_free, Bool.false_eq_true, ↓reduceIte] at hy ⊢ <;>
        exact fv_exprs_map (fun e he => (ih e he).2.2 y) hy
    · rw [hrd]
      cases isOr <;> simp only [safeP, safeE, Bool.false_eq_true, ↓reduceIte] at hs ⊢ <;>
        exact safeSeq_map ih (fun e he => hk e he) hΦ hs
    · cases isOr <;> cases r
      all_goals simp only [Bool.false_eq_true, ↓reduceIte] at hp hb hrd ⊢
      all_goals first
        | (rw [hrd]; simp only [boolFacts]; exact hL _)
        | (rw [hrd]; exact bf_one hp hb hrd (by simp [boolFacts]) (by simp [boolFacts]))

theorem sr_equals (hR : ReadsBack tl al D S Γ) (hB : BoundOk al S bk) {a b : Expr}
    (ih : SBelow tl al D S Γ bk (sizeOf (Expr.Equals a b)))
    (hp : Printable tl al D S Γ bk (.Equals a b)) {k : K}
    (h : infer D S Γ (.Equals a b) = some k) : SafeRd tl al D S Γ bk (.Equals a b) := by
  have hrd := rdB_equals hR hB hp ⟨_, h⟩
  have h0 := h
  simp only [infer] at h
  split at h
  · rename_i ka kb ha hb
    have iha := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
    have ihb := ih b (by size_tac) (hp.sub b (by simp [readSubs])) _ hb
    have hty := tyE_rdB hR hB (hp.sub a (by simp [readSubs])) ha
    refine ⟨fun Φ Φ' hΦ hs => ?_, by bf_tac, by fr_tac⟩
    rw [hrd]
    simp only [safeP, safeE, Bool.and_eq_true] at hs ⊢
    exact ⟨⟨iha.1 Φ Φ' hΦ hs.1.1, ihb.1 Φ Φ' hΦ hs.1.2⟩, by rw [hty, eqTyCheck_tyU]; exact hs.2⟩
  · cases h

set_option hygiene false in
/-- A binary operation read back as the same operation of the readings. -/
macro "bin_tac" : tactic => `(tactic| (
  obtain ⟨⟨ka, ha⟩, ⟨kb, hb⟩⟩ : (∃ ka, infer D S Γ a = some ka) ∧ (∃ kb, infer D S Γ b = some kb) := by
    args2_tac
  have iha := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
  have ihb := ih b (by size_tac) (hp.sub b (by simp [readSubs])) _ hb
  refine ⟨sa_bin (fun _ => by simp only [safeP, safeE]) hrd (fun _ => by simp only [safeP, safeE])
    iha.1 ihb.1, by nb_tac, by fr_tac⟩))

theorem sr_plus {a b : Expr} (ih : SBelow tl al D S Γ bk (sizeOf (Expr.Plus a b)))
    (hp : Printable tl al D S Γ bk (.Plus a b)) {k : K} (h : infer D S Γ (.Plus a b) = some k) :
    SafeRd tl al D S Γ bk (.Plus a b) := by
  have hrd : rdB tl al D S Γ bk (.Plus a b) = .Plus (rdB tl al D S Γ bk a) (rdB tl al D S Γ bk b) := by
    simp only [rdB, back, trM]; split_ifs <;> simp only [substSmt, backG]
  bin_tac

theorem sr_minus {a b : Expr} (ih : SBelow tl al D S Γ bk (sizeOf (Expr.Minus a b)))
    (hp : Printable tl al D S Γ bk (.Minus a b)) {k : K} (h : infer D S Γ (.Minus a b) = some k) :
    SafeRd tl al D S Γ bk (.Minus a b) := by
  have hrd : rdB tl al D S Γ bk (.Minus a b) = .Minus (rdB tl al D S Γ bk a) (rdB tl al D S Γ bk b) := by
    simp only [rdB, back, trM]; split_ifs <;> simp only [substSmt, backG]
  bin_tac

theorem sr_times {a b : Expr} (ih : SBelow tl al D S Γ bk (sizeOf (Expr.Times a b)))
    (hp : Printable tl al D S Γ bk (.Times a b)) {k : K} (h : infer D S Γ (.Times a b) = some k) :
    SafeRd tl al D S Γ bk (.Times a b) := by
  have hrd : rdB tl al D S Γ bk (.Times a b) = .Times (rdB tl al D S Γ bk a) (rdB tl al D S Γ bk b) := by
    simp only [rdB, back, trM]; split_ifs <;> simp only [substSmt, backG]
  bin_tac

theorem sr_bvAnd {a b : Expr} (ih : SBelow tl al D S Γ bk (sizeOf (Expr.BVAnd a b)))
    (hp : Printable tl al D S Γ bk (.BVAnd a b)) {k : K} (h : infer D S Γ (.BVAnd a b) = some k) :
    SafeRd tl al D S Γ bk (.BVAnd a b) := by
  have hrd : rdB tl al D S Γ bk (.BVAnd a b) = .BVAnd (rdB tl al D S Γ bk a) (rdB tl al D S Γ bk b) := by
    simp only [rdB, back, trM, substSmt, backG]
  bin_tac

theorem sr_bvOr {a b : Expr} (ih : SBelow tl al D S Γ bk (sizeOf (Expr.BVOr a b)))
    (hp : Printable tl al D S Γ bk (.BVOr a b)) {k : K} (h : infer D S Γ (.BVOr a b) = some k) :
    SafeRd tl al D S Γ bk (.BVOr a b) := by
  have hrd : rdB tl al D S Γ bk (.BVOr a b) = .BVOr (rdB tl al D S Γ bk a) (rdB tl al D S Γ bk b) := by
    simp only [rdB, back, trM, substSmt, backG]
  bin_tac

theorem sr_bvXor {a b : Expr} (ih : SBelow tl al D S Γ bk (sizeOf (Expr.BVXor a b)))
    (hp : Printable tl al D S Γ bk (.BVXor a b)) {k : K} (h : infer D S Γ (.BVXor a b) = some k) :
    SafeRd tl al D S Γ bk (.BVXor a b) := by
  have hrd : rdB tl al D S Γ bk (.BVXor a b) = .BVXor (rdB tl al D S Γ bk a) (rdB tl al D S Γ bk b) := by
    simp only [rdB, back, trM, substSmt, backG]
  bin_tac

theorem sr_bvShiftLeft {a b : Expr} (ih : SBelow tl al D S Γ bk (sizeOf (Expr.BVShiftLeft a b)))
    (hp : Printable tl al D S Γ bk (.BVShiftLeft a b)) {k : K}
    (h : infer D S Γ (.BVShiftLeft a b) = some k) : SafeRd tl al D S Γ bk (.BVShiftLeft a b) := by
  have hrd : rdB tl al D S Γ bk (.BVShiftLeft a b) =
      .BVShiftLeft (rdB tl al D S Γ bk a) (rdB tl al D S Γ bk b) := by
    simp only [rdB, back, trM, substSmt, backG]
  bin_tac

theorem sr_bvAShiftRight {a b : Expr} (ih : SBelow tl al D S Γ bk (sizeOf (Expr.BVAShiftRight a b)))
    (hp : Printable tl al D S Γ bk (.BVAShiftRight a b)) {k : K}
    (h : infer D S Γ (.BVAShiftRight a b) = some k) : SafeRd tl al D S Γ bk (.BVAShiftRight a b) := by
  have hrd : rdB tl al D S Γ bk (.BVAShiftRight a b) =
      .BVAShiftRight (rdB tl al D S Γ bk a) (rdB tl al D S Γ bk b) := by
    simp only [rdB, back, trM, substSmt, backG]
  bin_tac

theorem sr_bvLShiftRight {a b : Expr} (ih : SBelow tl al D S Γ bk (sizeOf (Expr.BVLShiftRight a b)))
    (hp : Printable tl al D S Γ bk (.BVLShiftRight a b)) {k : K}
    (h : infer D S Γ (.BVLShiftRight a b) = some k) : SafeRd tl al D S Γ bk (.BVLShiftRight a b) := by
  have hrd : rdB tl al D S Γ bk (.BVLShiftRight a b) =
      .BVLShiftRight (rdB tl al D S Γ bk a) (rdB tl al D S Γ bk b) := by
    simp only [rdB, back, trM, substSmt, backG]
  bin_tac

theorem sr_stringConcat {a b : Expr} (ih : SBelow tl al D S Γ bk (sizeOf (Expr.StringConcat a b)))
    (hp : Printable tl al D S Γ bk (.StringConcat a b)) {k : K}
    (h : infer D S Γ (.StringConcat a b) = some k) : SafeRd tl al D S Γ bk (.StringConcat a b) := by
  have hrd : rdB tl al D S Γ bk (.StringConcat a b) =
      .StringConcat (rdB tl al D S Γ bk a) (rdB tl al D S Γ bk b) := by
    simp only [rdB, back, trM, substSmt, backG]
  obtain ⟨ha, hb⟩ : infer D S Γ a = some .str ∧ infer D S Γ b = some .str := by
    simp only [infer] at h; split at h
    · assumption
    · cases h
  have iha := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
  have ihb := ih b (by size_tac) (hp.sub b (by simp [readSubs])) _ hb
  exact ⟨sa_bin (fun _ => by simp only [safeP, safeE]) hrd (fun _ => by simp only [safeP, safeE])
    iha.1 ihb.1, by nb_tac, by fr_tac⟩

theorem sr_mapApply {a b : Expr} (ih : SBelow tl al D S Γ bk (sizeOf (Expr.MapApply a b)))
    (hp : Printable tl al D S Γ bk (.MapApply a b)) {k : K} (h : infer D S Γ (.MapApply a b) = some k) :
    SafeRd tl al D S Γ bk (.MapApply a b) := by
  have hrd : rdB tl al D S Γ bk (.MapApply a b) = .MapApply (rdB tl al D S Γ bk a) (rdB tl al D S Γ bk b) := by
    simp only [rdB, back, trM, substSmt, backG]
  obtain ⟨⟨ka, ha⟩, ⟨kb, hb⟩⟩ : (∃ ka, infer D S Γ a = some ka) ∧ (∃ kb, infer D S Γ b = some kb) := by
    args2_tac
  have iha := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
  have ihb := ih b (by size_tac) (hp.sub b (by simp [readSubs])) _ hb
  exact ⟨sa_bin (fun _ => by simp only [safeP, safeE]) hrd (fun _ => by simp only [safeP, safeE])
    iha.1 ihb.1, by bf_tac, by fr_tac⟩

set_option hygiene false in
/-- A comparison, read back as the same comparison of the readings, of their signed views where
they are signed bit-vectors. -/
macro "cmp_tac" : tactic => `(tactic| (
  obtain ⟨⟨ka, ha⟩, ⟨kb, hb⟩⟩ : (∃ ka, infer D S Γ a = some ka) ∧ (∃ kb, infer D S Γ b = some kb) := by
    args2_tac
  have iha := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
  have ihb := ih b (by size_tac) (hp.sub b (by simp [readSubs])) _ hb
  rcases hrd with hrd | hrd
  all_goals exact ⟨sa_bin (fun _ => by simp only [safeP, safeE]) hrd
    (fun _ => by simp only [safeP, safeE]) iha.1 ihb.1, by bf_tac, by fr_tac⟩))

theorem sr_lessThan {a b : Expr} (ih : SBelow tl al D S Γ bk (sizeOf (Expr.LessThan a b)))
    (hp : Printable tl al D S Γ bk (.LessThan a b)) {k : K} (h : infer D S Γ (.LessThan a b) = some k) :
    SafeRd tl al D S Γ bk (.LessThan a b) := by
  have hrd : rdB tl al D S Γ bk (.LessThan a b) = .LessThan (rdB tl al D S Γ bk a) (rdB tl al D S Γ bk b) ∨
      rdB tl al D S Γ bk (.LessThan a b) = .LessThan (.BVUnsignedToSigned (rdB tl al D S Γ bk a))
        (.BVUnsignedToSigned (rdB tl al D S Γ bk b)) := by
    simp only [rdB, back, trM]; split_ifs <;> simp only [substSmt, backG, true_or, or_true]
  cmp_tac

theorem sr_greaterThan {a b : Expr} (ih : SBelow tl al D S Γ bk (sizeOf (Expr.GreaterThan a b)))
    (hp : Printable tl al D S Γ bk (.GreaterThan a b)) {k : K}
    (h : infer D S Γ (.GreaterThan a b) = some k) : SafeRd tl al D S Γ bk (.GreaterThan a b) := by
  have hrd : rdB tl al D S Γ bk (.GreaterThan a b) = .GreaterThan (rdB tl al D S Γ bk a) (rdB tl al D S Γ bk b) ∨
      rdB tl al D S Γ bk (.GreaterThan a b) = .GreaterThan (.BVUnsignedToSigned (rdB tl al D S Γ bk a))
        (.BVUnsignedToSigned (rdB tl al D S Γ bk b)) := by
    simp only [rdB, back, trM]; split_ifs <;> simp only [substSmt, backG, true_or, or_true]
  cmp_tac

theorem sr_lessEquals {a b : Expr} (ih : SBelow tl al D S Γ bk (sizeOf (Expr.LessEquals a b)))
    (hp : Printable tl al D S Γ bk (.LessEquals a b)) {k : K}
    (h : infer D S Γ (.LessEquals a b) = some k) : SafeRd tl al D S Γ bk (.LessEquals a b) := by
  have hrd : rdB tl al D S Γ bk (.LessEquals a b) = .LessEquals (rdB tl al D S Γ bk a) (rdB tl al D S Γ bk b) ∨
      rdB tl al D S Γ bk (.LessEquals a b) = .LessEquals (.BVUnsignedToSigned (rdB tl al D S Γ bk a))
        (.BVUnsignedToSigned (rdB tl al D S Γ bk b)) := by
    simp only [rdB, back, trM]; split_ifs <;> simp only [substSmt, backG, true_or, or_true]
  cmp_tac

theorem sr_greaterEquals {a b : Expr} (ih : SBelow tl al D S Γ bk (sizeOf (Expr.GreaterEquals a b)))
    (hp : Printable tl al D S Γ bk (.GreaterEquals a b)) {k : K}
    (h : infer D S Γ (.GreaterEquals a b) = some k) : SafeRd tl al D S Γ bk (.GreaterEquals a b) := by
  have hrd : rdB tl al D S Γ bk (.GreaterEquals a b) = .GreaterEquals (rdB tl al D S Γ bk a) (rdB tl al D S Γ bk b) ∨
      rdB tl al D S Γ bk (.GreaterEquals a b) = .GreaterEquals (.BVUnsignedToSigned (rdB tl al D S Γ bk a))
        (.BVUnsignedToSigned (rdB tl al D S Γ bk b)) := by
    simp only [rdB, back, trM]; split_ifs <;> simp only [substSmt, backG, true_or, or_true]
  cmp_tac

/-- A division, read back: its reading divides the readings by what `nonzero` says isn't zero, or by
a bit-vector. -/
theorem sa_div (hR : ReadsBack tl al D S Γ) (hB : BoundOk al S bk) {e a b : Expr}
    (hpa : Printable tl al D S Γ bk a) {ka kb : K} (ha : infer D S Γ a = some ka)
    (hb : infer D S Γ b = some kb)
    (hs : ∀ Φ, safeP D S Φ Γ e = (safeP D S Φ Γ a && safeP D S Φ Γ b && nonzero (tyE D S Γ a) Φ b))
    (hx : (∀ Φ, safeP D S Φ Γ (rdB tl al D S Γ bk e) = (safeP D S Φ Γ (rdB tl al D S Γ bk a) &&
        safeP D S Φ Γ (rdB tl al D S Γ bk b) &&
        nonzero (tyE D S Γ (rdB tl al D S Γ bk a)) Φ (rdB tl al D S Γ bk b))) ∨
      (∀ Φ, safeP D S Φ Γ (rdB tl al D S Γ bk e) = (safeP D S Φ Γ (rdB tl al D S Γ bk a) &&
        safeP D S Φ Γ (rdB tl al D S Γ bk b))))
    (iha : SafeA tl al D S Γ bk a) (ihb : SafeA tl al D S Γ bk b) : SafeA tl al D S Γ bk e := by
  intro Φ Φ' hΦ h
  rw [hs] at h
  simp only [Bool.and_eq_true] at h
  rcases hx with hx | hx <;> rw [hx] <;> simp only [Bool.and_eq_true]
  · refine ⟨⟨iha Φ Φ' hΦ h.1.1, ihb Φ Φ' hΦ h.1.2⟩, ?_⟩
    rw [tyE_rdB hR hB hpa ha]
    exact nonzero_rdB hR hB hb hΦ h.2
  · exact ⟨iha Φ Φ' hΦ h.1.1, ihb Φ Φ' hΦ h.1.2⟩

theorem tyE_rdB_bv (hR : ReadsBack tl al D S Γ) (hB : BoundOk al S bk) {a : Expr}
    (hp : Printable tl al D S Γ bk a) {s : Bool} {w : Int} (h : infer D S Γ a = some (.bv s w)) :
    tyE D S Γ (rdB tl al D S Γ bk a) = .BVType false w := by
  rw [tyE_rdB hR hB hp h, (facts hR h).2.2.2.2]; rfl

set_option hygiene false in
/-- The divisions of integers, bit-vectors and reals, read back. -/
macro "div_tac" : tactic => `(tactic| (
  have hpa := hp.sub a (by simp [readSubs])
  have hpb := hp.sub b (by simp [readSubs])
  simp only [infer] at h
  split at h
  · rename_i ha hb
    have iha := ih a (by size_tac) hpa _ ha
    have ihb := ih b (by size_tac) hpb _ hb
    have fa := facts hR ha
    refine ⟨sa_div hR hB hpa ha hb hs (.inl fun Φ => ?_) iha.1 ihb.1, by nb_tac, fun y hy => ?_⟩
    · simp only [rdB, back, trM, substSmt, fa.1, fa.2.2.2.1, K.ty, Ty.isBv, Ty.isReal,
        Bool.false_eq_true, ↓reduceIte, backG, safeP, safeE, Bool.or_false]
    · simp only [rdB, back, trM, substSmt, fa.1, fa.2.2.2.1, K.ty, Ty.isBv, Ty.isReal,
        Bool.false_eq_true, ↓reduceIte, backG] at hy
      fr_core
  · rename_i s w s' w' ha hb
    split at h
    · rename_i hw
      obtain ⟨rfl, rfl⟩ := hw
      have iha := ih a (by size_tac) hpa _ ha
      have ihb := ih b (by size_tac) hpb _ hb
      have fa := facts hR ha
      have hta := tyE_rdB_bv hR hB hpa ha
      cases s with
      | false =>
        refine ⟨sa_div hR hB hpa ha hb hs (.inl fun Φ => ?_) iha.1 ihb.1, by nb_tac, fun y hy => ?_⟩
        · simp only [rdB, back, trM, substSmt, fa.1, fa.2.1, K.ty, Ty.isBv, Ty.isSigned,
            Bool.false_eq_true, ↓reduceIte, backG, safeP, safeE, Bool.or_false]
        · simp only [rdB, back, trM, substSmt, fa.1, fa.2.1, K.ty, Ty.isBv, Ty.isSigned,
            Bool.false_eq_true, ↓reduceIte, backG] at hy
          fr_core
      | true =>
        refine ⟨sa_div hR hB hpa ha hb hs (.inr fun Φ => ?_) iha.1 ihb.1, by nb_tac, fun y hy => ?_⟩
        · simp only [rdB, back, trM, substSmt, fa.1, fa.2.1, K.ty, Ty.isBv, Ty.isSigned,
            ↓reduceIte, backG, safeP, safeE, Bool.or_false]
          simp only [rdB, back] at hta
          simp only [tyE, hta, nonzero, Bool.and_true]
        · simp only [rdB, back, trM, substSmt, fa.1, fa.2.1, K.ty, Ty.isBv, Ty.isSigned,
            ↓reduceIte, backG] at hy
          fr_core
    · cases h
  all_goals first
    | (cases h; done)
    | (rename_i ha hb
       have iha := ih a (by size_tac) hpa _ ha
       have ihb := ih b (by size_tac) hpb _ hb
       have fa := facts hR ha
       obtain ⟨-, -, -, -, qb, -⟩ := readsAs hR hB hpb hb
       refine ⟨sa_div hR hB hpa ha hb hs (.inl fun Φ => ?_) iha.1 ihb.1, by nb_tac, fun y hy => ?_⟩
       · simp only [rdB, back, trM, substSmt, fa.1, fa.2.2.2.1, K.ty, Ty.isBv, Ty.isReal,
           Bool.false_eq_true, ↓reduceIte]
         rw [backG_qdiv_plain _ (qb rfl)]
         simp only [safeP, safeE, Bool.or_false]
       · simp only [rdB, back, trM, substSmt, fa.1, fa.2.2.2.1, K.ty, Ty.isBv, Ty.isReal,
           Bool.false_eq_true, ↓reduceIte] at hy
         rw [backG_qdiv_plain _ (qb rfl)] at hy
         fr_core)))

theorem sr_division (hR : ReadsBack tl al D S Γ) (hB : BoundOk al S bk) {a b : Expr}
    (ih : SBelow tl al D S Γ bk (sizeOf (Expr.Division a b)))
    (hp : Printable tl al D S Γ bk (.Division a b)) {k : K} (h : infer D S Γ (.Division a b) = some k) :
    SafeRd tl al D S Γ bk (.Division a b) := by
  have hs : ∀ Φ, safeP D S Φ Γ (.Division a b) =
      (safeP D S Φ Γ a && safeP D S Φ Γ b && nonzero (tyE D S Γ a) Φ b) :=
    fun _ => by simp only [safeP, safeE, Bool.or_false]
  div_tac

theorem sr_remainder (hR : ReadsBack tl al D S Γ) (hB : BoundOk al S bk) {a b : Expr}
    (ih : SBelow tl al D S Γ bk (sizeOf (Expr.Remainder a b)))
    (hp : Printable tl al D S Γ bk (.Remainder a b)) {k : K} (h : infer D S Γ (.Remainder a b) = some k) :
    SafeRd tl al D S Γ bk (.Remainder a b) := by
  have hs : ∀ Φ, safeP D S Φ Γ (.Remainder a b) =
      (safeP D S Φ Γ a && safeP D S Φ Γ b && nonzero (tyE D S Γ a) Φ b) :=
    fun _ => by simp only [safeP, safeE, Bool.or_false]
  div_tac

theorem sr_modulo (hR : ReadsBack tl al D S Γ) (hB : BoundOk al S bk) {a b : Expr}
    (ih : SBelow tl al D S Γ bk (sizeOf (Expr.Modulo a b)))
    (hp : Printable tl al D S Γ bk (.Modulo a b)) {k : K} (h : infer D S Γ (.Modulo a b) = some k) :
    SafeRd tl al D S Γ bk (.Modulo a b) := by
  have hs : ∀ Φ, safeP D S Φ Γ (.Modulo a b) =
      (safeP D S Φ Γ a && safeP D S Φ Γ b && nonzero (tyE D S Γ a) Φ b) :=
    fun _ => by simp only [safeP, safeE, Bool.or_false]
  div_tac

set_option hygiene false in
/-- An operation of one operand, read back as an operation of the reading of the same safety. -/
macro "un_tac" : tactic => `(tactic| (
  obtain ⟨ka, ha⟩ : ∃ ka, infer D S Γ a = some ka := by args1_tac
  have iha := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
  first
    | (rcases hrd with hrd | hrd
       all_goals exact ⟨sa_un (fun _ => by simp only [safeP, safeE]) hrd
         (fun _ => by simp only [safeP, safeE]) iha.1, by nb_tac, by fr_tac⟩)
    | exact ⟨sa_un (fun _ => by simp only [safeP, safeE]) hrd
         (fun _ => by simp only [safeP, safeE]) iha.1, by nb_tac, by fr_tac⟩))

theorem sr_uMinus {a : Expr} (ih : SBelow tl al D S Γ bk (sizeOf (Expr.UMinus a)))
    (hp : Printable tl al D S Γ bk (.UMinus a)) {k : K} (h : infer D S Γ (.UMinus a) = some k) :
    SafeRd tl al D S Γ bk (.UMinus a) := by
  have hrd : rdB tl al D S Γ bk (.UMinus a) = .UMinus (rdB tl al D S Γ bk a) := by
    simp only [rdB, back, trM]; split_ifs <;> simp only [substSmt, backG]
  un_tac

theorem sr_bvNot {a : Expr} (ih : SBelow tl al D S Γ bk (sizeOf (Expr.BVNot a)))
    (hp : Printable tl al D S Γ bk (.BVNot a)) {k : K} (h : infer D S Γ (.BVNot a) = some k) :
    SafeRd tl al D S Γ bk (.BVNot a) := by
  have hrd : rdB tl al D S Γ bk (.BVNot a) = .BVNot (rdB tl al D S Γ bk a) := by
    simp only [rdB, back, trM, substSmt, backG]
  un_tac

theorem sr_stringLength {a : Expr} (ih : SBelow tl al D S Γ bk (sizeOf (Expr.StringLength a)))
    (hp : Printable tl al D S Γ bk (.StringLength a)) {k : K} (h : infer D S Γ (.StringLength a) = some k) :
    SafeRd tl al D S Γ bk (.StringLength a) := by
  have hrd : rdB tl al D S Γ bk (.StringLength a) = .StringLength (rdB tl al D S Γ bk a) := by
    simp only [rdB, back, trM, substSmt, backG]
  un_tac

theorem sr_u2s {a : Expr} (ih : SBelow tl al D S Γ bk (sizeOf (Expr.BVUnsignedToSigned a)))
    (hp : Printable tl al D S Γ bk (.BVUnsignedToSigned a)) {k : K}
    (h : infer D S Γ (.BVUnsignedToSigned a) = some k) : SafeRd tl al D S Γ bk (.BVUnsignedToSigned a) := by
  have hrd : rdB tl al D S Γ bk (.BVUnsignedToSigned a) = rdB tl al D S Γ bk a := by
    simp only [rdB, trM]
  un_tac

theorem sr_s2u {a : Expr} (ih : SBelow tl al D S Γ bk (sizeOf (Expr.BVSignedToUnsigned a)))
    (hp : Printable tl al D S Γ bk (.BVSignedToUnsigned a)) {k : K}
    (h : infer D S Γ (.BVSignedToUnsigned a) = some k) : SafeRd tl al D S Γ bk (.BVSignedToUnsigned a) := by
  have hrd : rdB tl al D S Γ bk (.BVSignedToUnsigned a) = rdB tl al D S Γ bk a := by
    simp only [rdB, trM]
  un_tac

theorem sr_bvToInt {a : Expr} (ih : SBelow tl al D S Γ bk (sizeOf (Expr.BVToInt a)))
    (hp : Printable tl al D S Γ bk (.BVToInt a)) {k : K} (h : infer D S Γ (.BVToInt a) = some k) :
    SafeRd tl al D S Γ bk (.BVToInt a) := by
  have hrd : rdB tl al D S Γ bk (.BVToInt a) = .BVToInt (rdB tl al D S Γ bk a) ∨
      rdB tl al D S Γ bk (.BVToInt a) = .BVToInt (.BVUnsignedToSigned (rdB tl al D S Γ bk a)) := by
    simp only [rdB, back, trM]; split_ifs <;> simp only [substSmt, backG, true_or, or_true]
  un_tac

theorem sr_intToBV {w : Int} {s : Bool} {a : Expr} (ih : SBelow tl al D S Γ bk (sizeOf (Expr.IntToBV w s a)))
    (hp : Printable tl al D S Γ bk (.IntToBV w s a)) {k : K} (h : infer D S Γ (.IntToBV w s a) = some k) :
    SafeRd tl al D S Γ bk (.IntToBV w s a) := by
  have hrd : rdB tl al D S Γ bk (.IntToBV w s a) = .IntToBV w false (rdB tl al D S Γ bk a) := by
    simp only [rdB, back, trM, substSmt, backG]
  un_tac

theorem sr_bvNarrowingCast {a : Expr} {v : Int}
    (ih : SBelow tl al D S Γ bk (sizeOf (Expr.BVNarrowingCast a v)))
    (hp : Printable tl al D S Γ bk (.BVNarrowingCast a v)) {k : K}
    (h : infer D S Γ (.BVNarrowingCast a v) = some k) : SafeRd tl al D S Γ bk (.BVNarrowingCast a v) := by
  have hrd : rdB tl al D S Γ bk (.BVNarrowingCast a v) = .BVNarrowingCast (rdB tl al D S Γ bk a) (v - 1 + 1) := by
    simp only [rdB, back, trM, substSmt, backG]
  un_tac

theorem sr_bvWideningCast {a : Expr} {v : Int}
    (ih : SBelow tl al D S Γ bk (sizeOf (Expr.BVWideningCast a v)))
    (hp : Printable tl al D S Γ bk (.BVWideningCast a v)) {k : K}
    (h : infer D S Γ (.BVWideningCast a v) = some k) : SafeRd tl al D S Γ bk (.BVWideningCast a v) := by
  have hrd : (∃ v', rdB tl al D S Γ bk (.BVWideningCast a v) = .BVWideningCast (rdB tl al D S Γ bk a) v') ∨
      ∃ v', rdB tl al D S Γ bk (.BVWideningCast a v) =
        .BVSignedToUnsigned (.BVWideningCast (.BVUnsignedToSigned (rdB tl al D S Γ bk a)) v') := by
    simp only [rdB, back, trM]; split_ifs <;> simp only [substSmt, backG] <;>
      first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, rfl⟩
  obtain ⟨ka, ha⟩ : ∃ ka, infer D S Γ a = some ka := by args1_tac
  have iha := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
  rcases hrd with ⟨v', hrd⟩ | ⟨v', hrd⟩
  all_goals exact ⟨sa_un (fun _ => by simp only [safeP, safeE]) hrd
    (fun _ => by simp only [safeP, safeE]) iha.1, by nb_tac, by fr_tac⟩

theorem sr_subString {a b c : Expr} (ih : SBelow tl al D S Γ bk (sizeOf (Expr.SubString a b c)))
    (hp : Printable tl al D S Γ bk (.SubString a b c)) {k : K}
    (h : infer D S Γ (.SubString a b c) = some k) : SafeRd tl al D S Γ bk (.SubString a b c) := by
  have hrd : rdB tl al D S Γ bk (.SubString a b c) =
      .SubString (rdB tl al D S Γ bk a) (rdB tl al D S Γ bk b) (rdB tl al D S Γ bk c) := by
    simp only [rdB, back, trM, substSmt, backG, ↓reduceIte]
  obtain ⟨ha, hb, hc⟩ : infer D S Γ a = some .str ∧ infer D S Γ b = some .int ∧
      infer D S Γ c = some .int := by
    simp only [infer] at h; split at h
    · assumption
    · cases h
  have iha := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
  have ihb := ih b (by size_tac) (hp.sub b (by simp [readSubs])) _ hb
  have ihc := ih c (by size_tac) (hp.sub c (by simp [readSubs])) _ hc
  exact ⟨sa_tern (fun _ => by simp only [safeP, safeE]) hrd (fun _ => by simp only [safeP, safeE])
    iha.1 ihb.1 ihc.1, by nb_tac, by fr_tac⟩

theorem sr_mapUpdated {m x w : Expr} (ih : SBelow tl al D S Γ bk (sizeOf (Expr.MapUpdated m x w)))
    (hp : Printable tl al D S Γ bk (.MapUpdated m x w)) {k : K}
    (h : infer D S Γ (.MapUpdated m x w) = some k) : SafeRd tl al D S Γ bk (.MapUpdated m x w) := by
  have hrd : rdB tl al D S Γ bk (.MapUpdated m x w) =
      .MapUpdated (rdB tl al D S Γ bk m) (rdB tl al D S Γ bk x) (rdB tl al D S Γ bk w) := by
    simp only [rdB, back, trM, substSmt, backG]
  obtain ⟨⟨km, hm⟩, ⟨kx, hx⟩, ⟨kw, hw⟩⟩ : (∃ k, infer D S Γ m = some k) ∧
      (∃ k, infer D S Γ x = some k) ∧ (∃ k, infer D S Γ w = some k) := by
    simp only [infer] at h
    repeat' (first | (split at h) | (split_ifs at h))
    all_goals first | (cases h; done) | exact ⟨⟨_, by assumption⟩, ⟨_, by assumption⟩, ⟨_, by assumption⟩⟩
  have ihm := ih m (by size_tac) (hp.sub m (by simp [readSubs])) _ hm
  have ihx := ih x (by size_tac) (hp.sub x (by simp [readSubs])) _ hx
  have ihw := ih w (by size_tac) (hp.sub w (by simp [readSubs])) _ hw
  exact ⟨sa_tern (fun _ => by simp only [safeP, safeE]) hrd (fun _ => by simp only [safeP, safeE])
    ihm.1 ihx.1 ihw.1, by nb_tac, by fr_tac⟩

theorem rdB_args {es : List Expr} :
    ((trsM D S Γ es).map (substSmt (boundSubst bk))).map (backG tl al al.calls) =
      es.map (rdB tl al D S Γ bk) := by
  rw [trsM_eq, List.map_map, List.map_map]; rfl

theorem sr_call (hR : ReadsBack tl al D S Γ) (hB : BoundOk al S bk) {f : Id} {args : List Expr}
    (ih : SBelow tl al D S Γ bk (sizeOf (Expr.FunctionInvocation f [] args)))
    (hp : Printable tl al D S Γ bk (.FunctionInvocation f [] args)) {k : K}
    (h : infer D S Γ (.FunctionInvocation f [] args) = some k) :
    SafeRd tl al D S Γ bk (.FunctionInvocation f [] args) := by
  simp only [infer] at h
  split at h
  · rename_i s hs
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      obtain ⟨hnp, hargs⟩ := hc
      obtain ⟨hsS, hsn⟩ := findSig_spec hs
      have hfree : ∀ T, substConst (boundSubst bk) (nm f) T = .UConst (nm f) T := fun T =>
        substConst_free fun k hk => by rw [← hsn]; exact hB.notFun k hk s hsS
      have ihs : ∀ e ∈ args, SafeRd tl al D S Γ bk e := fun e he => by
        obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.mp (inferArgs_isSome hargs e he)
        exact ih e (by have := List.sizeOf_lt_of_mem he; simp; omega)
          (hp.sub e (by simpa [readSubs] using he)) _ hk'
      have happ : al.apps.contains f = false := by
        have := hp.node; simpa [printableNode] using this
      have hrd : rdB tl al D S Γ bk (.FunctionInvocation f [] args) =
          .FunctionInvocation f [] (args.map (rdB tl al D S Γ bk)) := by
        simp only [rdB, trM, substSmt, substSmt_spine_map, hfree, hs]
        cases args with
        | nil =>
          have hps : s.params = [] := by
            have := inferArgs_nil hargs; simpa using this
          have hcall := hR.calls s hsS hps
          rw [hsn] at hcall
          simp only [trsM, List.map_nil, spine, back, backG, hcall, ↓reduceIte, idOf_nm]
        | cons a rest =>
          have hne : (trsM D S Γ (a :: rest)).map (substSmt (boundSubst bk)) ≠ [] := by simp [trsM]
          simp only [back]
          rw [backG_spine_call tl al al.calls _ _ hne (by rw [idOf_nm]; exact happ), idOf_nm, rdB_args]
      refine ⟨fun Φ Φ' hΦ hsf => ?_, by bf_tac, by fr_tac⟩
      rw [hrd]
      simp only [safeP, safeE, Bool.or_false, Bool.and_eq_true] at hsf ⊢
      exact ⟨safeAll_map (fun e he => (ihs e he).1) hΦ hsf.1, hsf.2⟩
    · cases h
  · cases h

theorem sr_application (hR : ReadsBack tl al D S Γ) (hB : BoundOk al S bk) {f : Expr}
    {args : List Expr} (ih : SBelow tl al D S Γ bk (sizeOf (Expr.Application f args)))
    (hp : Printable tl al D S Γ bk (.Application f args)) {k : K}
    (h : infer D S Γ (.Application f args) = some k) :
    SafeRd tl al D S Γ bk (.Application f args) := by
  simp only [infer] at h
  split at h
  · rename_i ks b hf
    split at h
    · rename_i hc
      obtain ⟨hsome, hargs⟩ := hc
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hsome
      obtain ⟨hsS, _, hps, _⟩ := findApp_spec hs
      have hfree : ∀ T, substConst (boundSubst bk) (nm s.name) T = .UConst (nm s.name) T := fun T =>
        substConst_free fun k hk => hB.notFun k hk s hsS
      have ff := (facts hR hf).2.2.2.2
      have happ := hR.apps _ _ s hs
      have hrd : rdB tl al D S Γ bk (.Application f args) =
          .Application (rdB tl al D S Γ bk f) (args.map (rdB tl al D S Γ bk)) := by
        simp only [rdB, trM, substSmt, substSmt_spine_map, hfree, ff, K.ty, hs]
        simp only [back, List.map_cons]
        rw [backG_spine_app tl al al.calls _ _ _ _ (by rw [idOf_nm]; exact happ), rdB_args]
      refine ⟨sa_false fun Φ => by simp [safeP, safeE], by bf_tac, fun y hy => ?_⟩
      have ihf := ih f (by size_tac) (hp.sub f (by simp [readSubs])) _ hf
      rw [hrd] at hy
      simp only [occurs_free, Bool.or_eq_true] at hy ⊢
      refine hy.imp (ihf.2.2 y) (fv_exprs_map (fun e he => ?_))
      obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.mp (inferArgs_isSome hargs e he)
      exact (ih e (by have := List.sizeOf_lt_of_mem he; simp; omega)
        (hp.sub e (by simp [readSubs, he])) _ hk').2.2 y
    · cases h
  · cases h

theorem sr_assume (hR : ReadsBack tl al D S Γ) (hB : BoundOk al S bk) {p b : Expr}
    (ih : SBelow tl al D S Γ bk (sizeOf (Expr.Assume p b)))
    (hp : Printable tl al D S Γ bk (.Assume p b)) {k : K} (h : infer D S Γ (.Assume p b) = some k) :
    SafeRd tl al D S Γ bk (.Assume p b) := by
  simp only [infer] at h
  split at h
  · rename_i hpb
    have ihp := ih p (by size_tac) (hp.sub p (by simp [readSubs])) _ hpb
    have ihb := ih b (by size_tac) (hp.sub b (by simp [readSubs])) _ h
    obtain ⟨-, -, pp, -, -, -, np⟩ := readsAs hR hB (hp.sub p (by simp [readSubs])) hpb
    obtain ⟨-, -, pb, -⟩ := readsAs hR hB (hp.sub b (by simp [readSubs])) h
    have hrd : rdB tl al D S Γ bk (.Assume p b) =
        .Assume (rdB tl al D S Γ bk p) (rdB tl al D S Γ bk b) := by
      simp only [rdB, back] at pp np pb ⊢
      have hf := forallOf_of_noForallTop np
      simp only [trM, substSmt, backG_mark _ np pp, assumeOf, hf, pp, pb, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun Φ Φ' hΦ hs => ?_, by bf_tac, by fr_tac⟩
    rw [hrd]
    simp only [safeP, safeE, Bool.or_false, Bool.and_eq_true] at hs ⊢
    exact ⟨⟨ihp.1 Φ Φ' hΦ hs.1.1, ihb.1 _ _ ((ihp.2.1 hpb true).append hΦ) hs.1.2⟩,
      assumed_rdB hΦ hs.2⟩
  · cases h

theorem sr_adt (hR : ReadsBack tl al D S Γ) {c : Id} {args : List Expr}
    (ih : SBelow tl al D S Γ bk (sizeOf (Expr.ADT c [] args)))
    (hp : Printable tl al D S Γ bk (.ADT c [] args)) {k : K} (h : infer D S Γ (.ADT c [] args) = some k) :
    SafeRd tl al D S Γ bk (.ADT c [] args) := by
  have h0 := h
  simp only [infer] at h
  split at h
  · rename_i d i fs hc
    split at h
    · rename_i hargs
      have hnt : d.tuple = false := by
        have := hp.node; simp only [printableNode, hc] at this; simpa using this
      obtain ⟨hcn, htl⟩ := hR.ctors c d i fs hc hnt
      have ihs : ∀ e ∈ args, SafeRd tl al D S Γ bk e := fun e he => by
        obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.mp (inferArgs_isSome hargs e he)
        exact ih e (by have := List.sizeOf_lt_of_mem he; simp; omega)
          (hp.sub e (by simpa [readSubs] using he)) _ hk'
      have hrd : rdB tl al D S Γ bk (.ADT c [] args) = .ADT c [] (args.map (rdB tl al D S Γ bk)) := by
        simp only [rdB, trM, substSmt, substSmt_spine_map, hc, back, backG_spine_ctor, htl,
          Bool.false_eq_true, ↓reduceIte, ← hcn]
        rw [rdB_args]
      refine ⟨fun Φ Φ' hΦ hs => ?_, fun hb => by rw [h0] at hb; cases hb; simp at h, by fr_tac⟩
      rw [hrd]
      simp only [safeP, safeE] at hs ⊢
      exact safeAll_map (fun e he => (ihs e he).1) hΦ hs
    · cases h
  · cases h

theorem sr_isConstructor (hR : ReadsBack tl al D S Γ) {a : Expr} {c : Id}
    (ih : SBelow tl al D S Γ bk (sizeOf (Expr.IsConstructor a c)))
    (hp : Printable tl al D S Γ bk (.IsConstructor a c)) {k : K}
    (h : infer D S Γ (.IsConstructor a c) = some k) : SafeRd tl al D S Γ bk (.IsConstructor a c) := by
  have hrd := rdB_isConstructor hR hp h
  obtain ⟨ka, ha⟩ : ∃ ka, infer D S Γ a = some ka := by args1_tac
  have iha := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
  exact ⟨sa_un (fun _ => by simp only [safeP, safeE]) hrd (fun _ => by simp only [safeP, safeE])
    iha.1, by bf_tac, by fr_tac⟩

theorem sr_adtSelector (hR : ReadsBack tl al D S Γ) {a : Expr} {x : Id}
    (ih : SBelow tl al D S Γ bk (sizeOf (Expr.ADTSelector a x)))
    (hp : Printable tl al D S Γ bk (.ADTSelector a x)) {k : K}
    (h : infer D S Γ (.ADTSelector a x) = some k) : SafeRd tl al D S Γ bk (.ADTSelector a x) := by
  simp only [infer] at h
  split at h
  · rename_i d i j T hx
    split at h
    · rename_i ha
      have hnt : d.tuple = false := by
        have := hp.node; simp only [printableNode, hx] at this; simpa using this
      obtain ⟨hxn, htl⟩ := hR.sels x d i j T hx hnt
      have iha := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
      have hrd : rdB tl al D S Γ bk (.ADTSelector a x) = .ADTSelector (rdB tl al D S Γ bk a) x := by
        simp only [rdB, back, trM, substSmt, hx, backG, htl, Bool.false_eq_true, ↓reduceIte, ← hxn]
      refine ⟨fun Φ Φ' hΦ hs => ?_, by bf_tac, by fr_tac⟩
      rw [hrd]
      simp only [safeP, safeE, Bool.or_false, Bool.and_eq_true] at hs ⊢
      exact ⟨iha.1 Φ Φ' hΦ hs.1, selSafe_rdB hR hΦ hs.2⟩
    · cases h
  · cases h

theorem sr_tuple (hR : ReadsBack tl al D S Γ) {es : List Expr}
    (ih : SBelow tl al D S Γ bk (sizeOf (Expr.Tuple es)))
    (hp : Printable tl al D S Γ bk (.Tuple es)) {k : K} (h : infer D S Γ (.Tuple es) = some k) :
    SafeRd tl al D S Γ bk (.Tuple es) := by
  have h0 := h
  simp only [infer] at h
  split at h
  · rename_i ks hks
    split at h
    · rename_i hsome
      have ihs : ∀ e ∈ es, SafeRd tl al D S Γ bk e := fun e he => by
        obtain ⟨k', hk'⟩ := inferList_mem hks e he
        exact ih e (by have := List.sizeOf_lt_of_mem he; simp; omega)
          (hp.sub e (by simpa [readSubs] using he)) _ hk'
      have hty := tyEs_of_inferList hR hks
      obtain ⟨k0, hk0⟩ := Option.isSome_iff_exists.mp hsome
      have ht0 := infer_sound hR.sig.data hR.fo S Γ _ _ (show infer D S Γ (.Tuple es) = some (.tuple ks) by
        simp only [infer, hks, hsome, ↓reduceIte])
      have hfr := HasTy.fragTy hR.sig ht0
      simp only [K.ty, FragTy] at hfr
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hfr.2
      have htT : trT D (.TupleType (K.tys ks)) = .Datatype (nm d.name) d.decl := by
        simp only [trT, hd]
      have htl := hR.tuples _ _ _ htT
      have hrd : rdB tl al D S Γ bk (.Tuple es) = .Tuple (es.map (rdB tl al D S Γ bk)) := by
        simp only [rdB, trM, substSmt, substSmt_spine_map, hty, htT, back, backG_spine_ctor, htl,
          ↓reduceIte]
        rw [rdB_args]
      refine ⟨fun Φ Φ' hΦ hs => ?_, fun hb => by rw [h0] at hb; cases hb; simp at h, by fr_tac⟩
      rw [hrd]
      simp only [safeP, safeE] at hs ⊢
      exact safeAll_map (fun e he => (ihs e he).1) hΦ hs
    · cases h
  · cases h

theorem sr_tupleSelect (hR : ReadsBack tl al D S Γ) {e : Expr} {i : Int}
    (ih : SBelow tl al D S Γ bk (sizeOf (Expr.TupleSelect e i)))
    (hp : Printable tl al D S Γ bk (.TupleSelect e i)) {k : K}
    (h : infer D S Γ (.TupleSelect e i) = some k) : SafeRd tl al D S Γ bk (.TupleSelect e i) := by
  simp only [infer] at h
  split at h
  · rename_i ks he
    split at h
    · rename_i hi
      have ihe := ih e (by size_tac) (hp.sub e (by simp [readSubs])) _ he
      have fe := (facts hR he).2.2.2.2
      have hfr := HasTy.fragTy hR.sig (infer_sound hR.sig.data hR.fo S Γ _ _ he)
      simp only [K.ty, FragTy] at hfr
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hfr.2
      have htT : trT D (.TupleType (K.tys ks)) = .Datatype (nm d.name) d.decl := by
        simp only [trT, hd]
      have htl := hR.tuples _ _ _ htT
      have hj : (((i - 1).toNat : Nat) : Int) + 1 = i := by omega
      have hrd : rdB tl al D S Γ bk (.TupleSelect e i) = .TupleSelect (rdB tl al D S Γ bk e) i := by
        simp only [rdB, back, trM, substSmt, fe, K.ty, htT, backG, htl, ↓reduceIte, hj]
      exact ⟨sa_un (fun _ => by simp only [safeP, safeE]) hrd (fun _ => by simp only [safeP, safeE])
        ihe.1, by bf_tac, by fr_tac⟩
    · cases h
  · cases h

theorem sr_finiteSet {es : List Expr} {A : Ty}
    (ih : SBelow tl al D S Γ bk (sizeOf (Expr.FiniteSet es A)))
    (hp : Printable tl al D S Γ bk (.FiniteSet es A)) {k : K} (h : infer D S Γ (.FiniteSet es A) = some k) :
    SafeRd tl al D S Γ bk (.FiniteSet es A) := by
  have h0 := h
  simp only [infer] at h
  split at h
  · rename_i ka hka
    split at h
    · rename_i hc
      obtain ⟨⟨hlen, -⟩, hargs⟩ := hc
      match es, hlen, hargs with
      | [], _, _ =>
        refine ⟨sa_true fun Φ => by simp [rdB, back, trM, trsM, substSmt, backG, safeP, safeE, safeAllE],
          fun hb => by rw [h0] at hb; cases hb; simp at h, fun y hy => ?_⟩
        simp only [rdB, back, trM, trsM, substSmt, backG, occurs_free, occurs_free_exprs, fv_tyOf,
          Bool.or_false, Bool.false_eq_true] at hy
      | [a], _, hargs =>
        have ha : ∃ k', infer D S Γ a = some k' :=
          Option.isSome_iff_exists.mp (inferArgs_isSome hargs a (List.mem_singleton_self _))
        obtain ⟨k', ha⟩ := ha
        have iha := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
        have hrd : rdB tl al D S Γ bk (.FiniteSet [a] A) =
            .FiniteSet [rdB tl al D S Γ bk a] (setTyOf tl al D S Γ bk [a] A) := by
          simp only [rdB, back, trM, trsM, substSmt, backG, setTyOf]
        have hkT : kind D (setTyOf tl al D S Γ bk [a] A) = some ka.unsign := by
          have hk := hp.node
          simp only [printableNode, hka, Option.map_some, Bool.and_eq_true, decide_eq_true_eq] at hk
          exact hk.1
        refine ⟨sa_un (fun _ => by simp [safeP, safeE, safeAllE]) hrd
          (fun _ => by simp [safeP, safeE, safeAllE]) iha.1,
          fun hb => by rw [h0] at hb; cases hb; simp at h, fun y hy => ?_⟩
        rw [hrd] at hy
        simp only [occurs_free, occurs_free_exprs, fv_kind hkT y, Bool.or_false] at hy
        simp [occurs_free, occurs_free_exprs, iha.2.2 y hy]
    · cases h
  · cases h

set_option hygiene false in
/-- An operation on two sets, read back. -/
macro "set2_tac" : tactic => `(tactic| (
  obtain ⟨⟨ka, ha⟩, ⟨kb, hb⟩⟩ : (∃ ka, infer D S Γ a = some ka) ∧ (∃ kb, infer D S Γ b = some kb) := by
    args2_tac
  have iha := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
  have ihb := ih b (by size_tac) (hp.sub b (by simp [readSubs])) _ hb
  have hty := tyE_rdB hR hB (hp.sub a (by simp [readSubs])) ha
  refine ⟨fun Φ Φ' hΦ hs => ?_, by first | bf_tac | nb_tac, by fr_tac⟩
  rw [hrd]
  simp only [safeP, safeE, Bool.and_eq_true] at hs ⊢
  refine ⟨⟨iha.1 Φ Φ' hΦ hs.1.1, ihb.1 Φ Φ' hΦ hs.1.2⟩, ?_⟩
  rw [hty]
  have h2 := hs.2
  revert h2
  generalize tyE D S Γ a = T
  cases T <;> simp [tyU, eqTyCheck_tyU]))

theorem sr_subsetOf (hR : ReadsBack tl al D S Γ) (hB : BoundOk al S bk) {a b : Expr}
    (ih : SBelow tl al D S Γ bk (sizeOf (Expr.SubsetOf a b)))
    (hp : Printable tl al D S Γ bk (.SubsetOf a b)) {k : K} (h : infer D S Γ (.SubsetOf a b) = some k) :
    SafeRd tl al D S Γ bk (.SubsetOf a b) := by
  have hrd : rdB tl al D S Γ bk (.SubsetOf a b) = .SubsetOf (rdB tl al D S Γ bk a) (rdB tl al D S Γ bk b) := by
    simp only [rdB, back, trM, substSmt, backG]
  set2_tac

theorem sr_setIntersection (hR : ReadsBack tl al D S Γ) (hB : BoundOk al S bk) {a b : Expr}
    (ih : SBelow tl al D S Γ bk (sizeOf (Expr.SetIntersection a b)))
    (hp : Printable tl al D S Γ bk (.SetIntersection a b)) {k : K}
    (h : infer D S Γ (.SetIntersection a b) = some k) : SafeRd tl al D S Γ bk (.SetIntersection a b) := by
  have hrd : rdB tl al D S Γ bk (.SetIntersection a b) =
      .SetIntersection (rdB tl al D S Γ bk a) (rdB tl al D S Γ bk b) := by
    simp only [rdB, back, trM, substSmt, backG]
  set2_tac

theorem sr_setDifference (hR : ReadsBack tl al D S Γ) (hB : BoundOk al S bk) {a b : Expr}
    (ih : SBelow tl al D S Γ bk (sizeOf (Expr.SetDifference a b)))
    (hp : Printable tl al D S Γ bk (.SetDifference a b)) {k : K}
    (h : infer D S Γ (.SetDifference a b) = some k) : SafeRd tl al D S Γ bk (.SetDifference a b) := by
  have hrd : rdB tl al D S Γ bk (.SetDifference a b) =
      .SetDifference (rdB tl al D S Γ bk a) (rdB tl al D S Γ bk b) := by
    simp only [rdB, back, trM, substSmt, backG]
  set2_tac

theorem sr_setAdd (hR : ReadsBack tl al D S Γ) (hB : BoundOk al S bk) {s a : Expr}
    (ih : SBelow tl al D S Γ bk (sizeOf (Expr.SetAdd s a)))
    (hp : Printable tl al D S Γ bk (.SetAdd s a)) {k : K} (h : infer D S Γ (.SetAdd s a) = some k) :
    SafeRd tl al D S Γ bk (.SetAdd s a) := by
  have h0 := h
  simp only [infer] at h
  split at h
  · rename_i k1 k2 hs ha
    split at h
    · rename_i hk
      obtain ⟨rfl, -⟩ := hk
      have ihs := ih s (by size_tac) (hp.sub s (by simp [readSubs])) _ hs
      have iha := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
      have is := (readsAs hR hB (hp.sub s (by simp [readSubs])) hs).1
      have ia := (readsAs hR hB (hp.sub a (by simp [readSubs])) ha).1
      simp only [K.unsign] at is
      have hre := reSet_id hR ia is
      have hty := tyE_rdB hR hB (hp.sub a (by simp [readSubs])) ha
      have hrd : rdB tl al D S Γ bk (.SetAdd s a) = .SetAdd (rdB tl al D S Γ bk s) (rdB tl al D S Γ bk a) := by
        simp only [back] at hre
        simp only [rdB, back, trM, substSmt, backG, hre]
      refine ⟨fun Φ Φ' hΦ hsf => ?_, fun hb => by rw [h0] at hb; cases hb; simp at h, by fr_tac⟩
      rw [hrd]
      simp only [safeP, safeE, Bool.and_eq_true] at hsf ⊢
      exact ⟨⟨ihs.1 Φ Φ' hΦ hsf.1.1, iha.1 Φ Φ' hΦ hsf.1.2⟩, by rw [hty, eqTyCheck_tyU]; exact hsf.2⟩
    · cases h
  · cases h

theorem sr_elementOfSet (hR : ReadsBack tl al D S Γ) (hB : BoundOk al S bk) {a s : Expr}
    (ih : SBelow tl al D S Γ bk (sizeOf (Expr.ElementOfSet a s)))
    (hp : Printable tl al D S Γ bk (.ElementOfSet a s)) {k : K}
    (h : infer D S Γ (.ElementOfSet a s) = some k) : SafeRd tl al D S Γ bk (.ElementOfSet a s) := by
  simp only [infer] at h
  split at h
  · rename_i k2 k1 ha hs
    split at h
    · rename_i hk
      obtain ⟨rfl, -⟩ := hk
      have ihs := ih s (by size_tac) (hp.sub s (by simp [readSubs])) _ hs
      have iha := ih a (by size_tac) (hp.sub a (by simp [readSubs])) _ ha
      have is := (readsAs hR hB (hp.sub s (by simp [readSubs])) hs).1
      have ia := (readsAs hR hB (hp.sub a (by simp [readSubs])) ha).1
      simp only [K.unsign] at is
      have hre := reSet_id hR ia is
      have hty := tyE_rdB hR hB (hp.sub a (by simp [readSubs])) ha
      have hrd : rdB tl al D S Γ bk (.ElementOfSet a s) =
          .ElementOfSet (rdB tl al D S Γ bk a) (rdB tl al D S Γ bk s) := by
        simp only [back] at hre
        simp only [rdB, back, trM, substSmt, backG, hre]
      refine ⟨fun Φ Φ' hΦ hsf => ?_, by bf_tac, by fr_tac⟩
      rw [hrd]
      simp only [safeP, safeE, Bool.and_eq_true] at hsf ⊢
      exact ⟨⟨iha.1 Φ Φ' hΦ hsf.1.1, ihs.1 Φ Φ' hΦ hsf.1.2⟩, by rw [hty, eqTyCheck_tyU]; exact hsf.2⟩
    · cases h
  · cases h

theorem substConst_ne_single (ks : List (native_String × SmtType)) (s : native_String) (T : SmtType)
    (x : SmtTerm) : substConst (boundSubst ks) s T ≠ .set_singleton x := by
  rcases substConst_bound ks s T with h | h <;> rw [h] <;> simp

theorem spine_ne_single {hd : SmtTerm} (hh : ∀ x, hd ≠ .set_singleton x) :
    ∀ (ts : List SmtTerm) (x : SmtTerm), spine hd ts ≠ .set_singleton x := by
  intro ts x he
  rcases spine_cases hd ts with e | ⟨f, a, e⟩ <;> rw [e] at he
  · exact hh _ he
  · cases he

theorem andT_ne_single (ts : List SmtTerm) (x : SmtTerm) : andT ts ≠ .set_singleton x := by
  cases ts <;> simp [andT]

theorem orT_ne_single (ts : List SmtTerm) (x : SmtTerm) : orT ts ≠ .set_singleton x := by
  cases ts <;> simp [orT]

/-- The printed sets whose terms are sets of one element are those of one element. -/
theorem single_inv {s : Expr} (hp : Printable tl al D S Γ bk s) {k : K}
    (hk : infer D S Γ s = some (.set k)) {x : SmtTerm}
    (h : substSmt (boundSubst bk) (trM D S Γ s) = .set_singleton x) :
    ∃ a A, s = .FiniteSet [a] A ∧ x = substSmt (boundSubst bk) (trM D S Γ a) := by
  cases s
  case FiniteSet es A =>
    simp only [trM] at h
    split at h
    · simp [substSmt] at h
    · rename_i t ht
      simp only [substSmt, SmtTerm.set_singleton.injEq] at h
      cases es with
      | nil => simp [trsM] at ht
      | cons a rest =>
        cases rest with
        | nil => simp only [trsM, List.cons.injEq, and_true] at ht; exact ⟨a, A, rfl, by rw [← h, ht]⟩
        | cons => simp [trsM] at ht
    · simp [substSmt] at h
  case Let => exact absurd hp.node (by simp [printableNode])
  case BVUnsignedToSigned a => simp only [infer] at hk; split at hk <;> cases hk
  case BVSignedToUnsigned a => simp only [infer] at hk; split at hk <;> cases hk
  all_goals exfalso
  all_goals simp only [trM] at h
  all_goals (repeat' (first | (split at h) | (split_ifs at h)))
  all_goals simp only [substSmt, substSmt_spine_map, substSmt_andT, substSmt_orT] at h
  all_goals first
    | (cases h; done)
    | exact substConst_ne_single _ _ _ _ h
    | exact spine_ne_single (fun _ => substConst_ne_single _ _ _ _) _ _ h
    | exact spine_ne_single (fun _ h => by cases h) _ _ h
    | exact andT_ne_single _ _ h
    | exact orT_ne_single _ _ h

theorem sr_setUnion (hR : ReadsBack tl al D S Γ) (hB : BoundOk al S bk) {s u : Expr}
    (ih : SBelow tl al D S Γ bk (sizeOf (Expr.SetUnion s u)))
    (hp : Printable tl al D S Γ bk (.SetUnion s u)) {k : K} (h : infer D S Γ (.SetUnion s u) = some k) :
    SafeRd tl al D S Γ bk (.SetUnion s u) := by
  have h0 := h
  simp only [infer] at h
  split at h
  · rename_i k1 k2 hs hu
    split at h
    · rename_i hk
      obtain ⟨rfl, -⟩ := hk
      have hps := hp.sub s (by simp [readSubs])
      have hpu := hp.sub u (by simp [readSubs])
      have ihs := ih s (by size_tac) hps _ hs
      have ihu := ih u (by size_tac) hpu _ hu
      have iu := (readsAs hR hB hpu hu).1
      simp only [K.unsign] at iu
      by_cases hsg : ∃ x, substSmt (boundSubst bk) (trM D S Γ s) = .set_singleton x
      · obtain ⟨x, hx⟩ := hsg
        obtain ⟨a, A, rfl, rfl⟩ := single_inv hps hs hx
        have hpa := hps.sub a (by simp [readSubs])
        -- the element of the set of one element
        have hs' := hs
        simp only [infer] at hs'
        split at hs'
        · rename_i ka hka
          split at hs'
          · rename_i hc
            obtain ⟨-, hargs⟩ := hc
            simp only [Option.some.injEq, K.set.injEq] at hs'
            subst hs'
            have ha : infer D S Γ a = some ka := by
              simp only [List.map_cons, List.map_nil, inferArgs, Bool.and_eq_true] at hargs
              obtain ⟨⟨-, he⟩, -⟩ := hargs
              simpa [hka] using he
            have iha := ihs.1
            have ia := (readsAs hR hB hpa ha).1
            have hre := reSet_id hR ia iu
            have hty := tyE_rdB hR hB hpa ha
            have hA : tyE D S Γ a = A := by rw [(facts hR ha).2.2.2.2, kind_spec hka]
            have iha' := ih a (by simp; omega) hpa _ ha
            have hrd : rdB tl al D S Γ bk (.SetUnion (.FiniteSet [a] A) u) =
                .SetAdd (rdB tl al D S Γ bk u) (rdB tl al D S Γ bk a) := by
              simp only [back] at hre
              simp only [rdB, back, trM, trsM, substSmt, backG, hre]
            refine ⟨fun Φ Φ' hΦ hsf => ?_, fun hb => by rw [h0] at hb; cases hb; simp at h,
              fun y hy => ?_⟩
            rotate_left
            · rw [hrd] at hy
              simp only [occurs_free, Bool.or_eq_true] at hy
              rcases hy with hy | hy
              · simp [occurs_free, ihu.2.2 y hy]
              · simp [occurs_free, occurs_free_exprs, iha'.2.2 y hy]
            rw [hrd]
            simp only [safeP, safeE, safeAllE, Bool.and_eq_true, Bool.and_true, tyE] at hsf ⊢
            refine ⟨⟨ihu.1 Φ Φ' hΦ hsf.1.2, iha'.1 Φ Φ' hΦ hsf.1.1.1⟩, ?_⟩
            rw [hty, eqTyCheck_tyU, hA]
            have h2 := hsf.2
            simpa using h2
          · cases hs'
        · cases hs'
      · have hsg' : ∀ x, substSmt (boundSubst bk) (trM D S Γ s) ≠ .set_singleton x :=
          fun x hx => hsg ⟨x, hx⟩
        have hrd : rdB tl al D S Γ bk (.SetUnion s u) = .SetUnion (rdB tl al D S Γ bk s) (rdB tl al D S Γ bk u) := by
          simp only [rdB, back, trM, substSmt]
          rw [backG_set_union_plain _ hsg']
        have hty := tyE_rdB hR hB hps hs
        refine ⟨fun Φ Φ' hΦ hsf => ?_, fun hb => by rw [h0] at hb; cases hb; simp at h, by fr_tac⟩
        rw [hrd]
        simp only [safeP, safeE, Bool.and_eq_true] at hsf ⊢
        refine ⟨⟨ihs.1 Φ Φ' hΦ hsf.1.1, ihu.1 Φ Φ' hΦ hsf.1.2⟩, ?_⟩
        rw [hty]
        have h2 := hsf.2
        revert h2
        generalize tyE D S Γ s = T
        cases T <;> simp [tyU, eqTyCheck_tyU]
    · cases h
  · cases h

end Cases


/-! ## The induction -/

section Main
variable {tl : List native_String} {al : BackHints} {D : List Data} {S : List Sig}
  {Γ : List (Id × Ty)} {bk : List (native_String × SmtType)}

theorem infer_andOr_all {es : List Expr} {isOr : Bool} {k : K}
    (h : infer D S Γ (if isOr then .Or es else .And es) = some k) : inferAll D S Γ es = true := by
  cases isOr <;> simp only [Bool.false_eq_true, ↓reduceIte, infer] at h <;> split at h <;>
    first | assumption | cases h

private theorem sr_step (hR : ReadsBack tl al D S Γ) (hB : BoundOk al S bk) {n : Nat}
    (ih : SBelow tl al D S Γ bk n) : SBelow tl al D S Γ bk (n + 1) := by
  intro e he hp k h
  have ih' : SBelow tl al D S Γ bk (sizeOf e) := fun e' he' => ih e' (by omega)
  have lst : ∀ {es : List Expr}, inferAll D S Γ es = true → (∀ x ∈ es, sizeOf x < sizeOf e) →
      (∀ x ∈ es, Printable tl al D S Γ bk x) → ∀ x ∈ es, SafeRd tl al D S Γ bk x :=
    fun hall hs hps x hx => ih' x (hs x hx) (hps x hx) _ ((inferAll_iff _).mp hall x hx)
  cases e with
  | Variable x => exact sr_variable hR hp h
  | IntegerLiteral i => exact sr_integerLiteral
  | BooleanLiteral b => exact sr_booleanLiteral hp
  | IfExpr c a b => exact sr_ifExpr hR hB ih' hp h
  | And es =>
    have hall := infer_andOr_all (isOr := false) h
    exact sr_andOr hR hB false (lst hall (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp; omega)
      (fun x hx => hp.sub x (by simpa [readSubs] using hx))) hp hall
  | Or es =>
    have hall := infer_andOr_all (isOr := true) h
    exact sr_andOr hR hB true (lst hall (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp; omega)
      (fun x hx => hp.sub x (by simpa [readSubs] using hx))) hp hall
  | Not a => exact sr_not hR hB ih' hp h
  | Implies a b => exact sr_implies hR hB ih' hp h
  | Equals a b => exact sr_equals hR hB ih' hp h
  | BVLiteral s w x => exact sr_bvLiteral
  | FractionLiteral n d => exact sr_fractionLiteral h
  | Plus a b => exact sr_plus ih' hp h
  | Minus a b => exact sr_minus ih' hp h
  | Times a b => exact sr_times ih' hp h
  | Division a b => exact sr_division hR hB ih' hp h
  | Remainder a b => exact sr_remainder hR hB ih' hp h
  | Modulo a b => exact sr_modulo hR hB ih' hp h
  | BVUnsignedToSigned a => exact sr_u2s ih' hp h
  | BVSignedToUnsigned a => exact sr_s2u ih' hp h
  | UMinus a => exact sr_uMinus ih' hp h
  | BVNot a => exact sr_bvNot ih' hp h
  | BVAnd a b => exact sr_bvAnd ih' hp h
  | BVOr a b => exact sr_bvOr ih' hp h
  | BVXor a b => exact sr_bvXor ih' hp h
  | BVShiftLeft a b => exact sr_bvShiftLeft ih' hp h
  | BVAShiftRight a b => exact sr_bvAShiftRight ih' hp h
  | BVLShiftRight a b => exact sr_bvLShiftRight ih' hp h
  | BVNarrowingCast a v => exact sr_bvNarrowingCast ih' hp h
  | BVWideningCast a v => exact sr_bvWideningCast ih' hp h
  | BVToInt a => exact sr_bvToInt ih' hp h
  | StringLiteral cs => exact sr_stringLiteral
  | StringConcat a b => exact sr_stringConcat ih' hp h
  | StringLength a => exact sr_stringLength ih' hp h
  | SubString a b c => exact sr_subString ih' hp h
  | IntToBV w s a => exact sr_intToBV ih' hp h
  | LessThan a b => exact sr_lessThan ih' hp h
  | GreaterThan a b => exact sr_greaterThan ih' hp h
  | LessEquals a b => exact sr_lessEquals ih' hp h
  | GreaterEquals a b => exact sr_greaterEquals ih' hp h
  | FunctionInvocation f tps args =>
    cases tps with
    | nil => exact sr_call hR hB ih' hp h
    | cons _ _ => simp [infer] at h
  | Application f args => exact sr_application hR hB ih' hp h
  | Assume p b => exact sr_assume hR hB ih' hp h
  | PropAssume p b => have := hp.node; simp [printableNode] at this
  | Let x a b => have := hp.node; simp [printableNode] at this
  | ADT c tps args =>
    cases tps with
    | nil => exact sr_adt hR ih' hp h
    | cons _ _ => simp [infer] at h
  | IsConstructor a c => exact sr_isConstructor hR ih' hp h
  | ADTSelector a x => exact sr_adtSelector hR ih' hp h
  | Tuple es => exact sr_tuple hR ih' hp h
  | TupleSelect e i => exact sr_tupleSelect hR ih' hp h
  | FiniteSet es A => exact sr_finiteSet ih' hp h
  | SetAdd s a => exact sr_setAdd hR hB ih' hp h
  | ElementOfSet a s => exact sr_elementOfSet hR hB ih' hp h
  | SubsetOf s u => exact sr_subsetOf hR hB ih' hp h
  | SetUnion s u => exact sr_setUnion hR hB ih' hp h
  | SetIntersection s u => exact sr_setIntersection hR hB ih' hp h
  | SetDifference s u => exact sr_setDifference hR hB ih' hp h
  | MapApply m x => exact sr_mapApply ih' hp h
  | MapUpdated m x w => exact sr_mapUpdated ih' hp h
  | _ => simp [infer] at h

private theorem sr_below (hR : ReadsBack tl al D S Γ) (hB : BoundOk al S bk) :
    ∀ n, SBelow tl al D S Γ bk n
  | 0 => fun _ h => absurd h (Nat.not_lt_zero _)
  | n + 1 => sr_step hR hB (sr_below hR hB n)

/-- `SafeRd` of the printed expressions of the fragment. -/
theorem safeRd (hR : ReadsBack tl al D S Γ) (hB : BoundOk al S bk) {e : Expr}
    (hp : Printable tl al D S Γ bk e) {k : K} (h : infer D S Γ e = some k) :
    SafeRd tl al D S Γ bk e :=
  sr_below hR hB (sizeOf e + 1) e (Nat.lt_succ_self _) hp k h

/-- **The readings are safe.** The reading of a printed expression of the fragment, under the
bound variables `bk`, can't get stuck where the readings `Φ'` of the facts `Φ` hold if the
expression can't where they hold. -/
theorem safeReads (hR : ReadsBack tl al D S Γ) (hB : BoundOk al S bk) {e : Expr}
    (hp : Printable tl al D S Γ bk e) {k : K} (h : infer D S Γ e = some k)
    {Φ Φ' : List (Expr × Bool)} (hΦ : FactsReadB tl al D S Γ bk Φ Φ')
    (hs : safeP D S Φ Γ e = true) : safeP D S Φ' Γ (rdB tl al D S Γ bk e) = true :=
  (safeRd hR hB hp h).1 Φ Φ' hΦ hs

/-- The facts of a printed Boolean, under the bound variables `bk`, read as the facts of its
reading. -/
theorem factsReadB_bool (hR : ReadsBack tl al D S Γ) (hB : BoundOk al S bk) {e : Expr}
    (hp : Printable tl al D S Γ bk e) (h : infer D S Γ e = some .bool) (r : Bool) :
    FactsReadB tl al D S Γ bk (boolFacts e r) (boolFacts (rdB tl al D S Γ bk e) r) :=
  (safeRd hR hB hp h).2.1 h r

/-- The reading of a printed expression of the fragment mentions no variable that the expression
doesn't. -/
theorem freeReads (hR : ReadsBack tl al D S Γ) (hB : BoundOk al S bk) {e : Expr}
    (hp : Printable tl al D S Γ bk e) {k : K} (h : infer D S Γ e = some k) {y : Id}
    (hy : occurs_free y (rdB tl al D S Γ bk e) = true) : occurs_free y e = true :=
  (safeRd hR hB hp h).2.2 y hy

/-- `safeReads` outside of quantifiers. -/
theorem safeReadsTop (hR : ReadsBack tl al D S Γ) {e : Expr} (hp : Printable tl al D S Γ [] e)
    {k : K} (h : infer D S Γ e = some k) {Φ Φ' : List (Expr × Bool)}
    (hΦ : FactsRead tl al D S Γ Φ Φ') (hs : safeP D S Φ Γ e = true) :
    safeP D S Φ' Γ (rd tl al D S Γ e) = true := by
  rw [← rdB_nil]
  exact safeReads hR bound0 hp h (factsReadB_nil_iff.mpr hΦ) hs

/-- `safeReads` of `safeB`: the reading of a printed expression of the fragment that can't get
stuck can't either. -/
theorem safeB_reads (hR : ReadsBack tl al D S Γ) {e : Expr} (hp : Printable tl al D S Γ [] e)
    {k : K} (h : infer D S Γ e = some k) (hs : safeB D S Γ e = true) :
    safeB D S Γ (back tl al (trM D S Γ e)) = true :=
  safeReadsTop hR hp h (FactsRead.nil _) hs

end Main

end Inox.Bridge
