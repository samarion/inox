/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Unused.FEval

/-!
# The truth of propositions only depends on the definitions that are reached

The certificates read the truth of quantifiers and of assumed propositions at a depth (`asmD`), by
the determined answers of the oracle. It is the same at every depth in two programs that agree
(`asmD_same`), so that the evaluator of the certificates is, with no assignment left to choose
(`feval_unused`, `ftruth_unused`).

The oracle has to be one whose true answers are determined (`Oracle.TypingWF`), as the certificates
ask: the answers to undetermined extensional equalities, which such an oracle may give differently
in the two programs, aren't read.
-/

namespace Inox.Unused
open Inox.Semantics

variable {C : Reach} {O : Oracle} {P Q P' : Program} {A A' : Asm} {G : Graph} {n : Int}

/-! ## Determined extensional equalities -/

section
variable (hO : O.Sound) (hT : O.TypingWF P') (hA : C.Agree P Q)
include hO hT hA

/-- The answers that are determined by class are the same. -/
theorem wfc_same {q : Question} (h : Reached C P q) :
    (O.WFC q ↔ O.WFC (onProg Q q)) ∧ (O.WFC q → O.answer q = O.answer (onProg Q q)) := by
  have hs := fun β => detC_same (β := β) hO.toSoundRest hA (transfers_sq hT.rhs_sq) h
  exact ⟨exists_congr hs, fun ⟨β, hd⟩ => (hT.detC _ β hd).trans (hT.detC _ β ((hs β).1 hd)).symm⟩

variable (hx : C.ext ∨ C.noFunEq)
include hx

theorem ext_det_same {a b : Value} (ha : RV C a) (hb : RV C b) :
    (O.Det (.ext_equal P a b) (O.ext_equal P a b) ↔ O.Det (.ext_equal Q a b) (O.ext_equal Q a b)) ∧
    (O.WFC (.ext_equal P a b) ↔ O.WFC (.ext_equal Q a b)) ∧
    (O.Det (.ext_equal P a b) (O.ext_equal P a b) ∨ O.WFC (.ext_equal P a b) →
      O.ext_equal P a b = O.ext_equal Q a b) := by
  have hr : Reached C P (.ext_equal P a b) := ⟨rfl, ha, hb, hx⟩
  have hd := fun β => det_same (β := β) hO.toSoundRest hA hr
  obtain ⟨h1, h2⟩ := wfc_same hO hT hA hr
  have h3 : O.Det (.ext_equal P a b) (O.ext_equal P a b) → O.ext_equal P a b = O.ext_equal Q a b :=
    fun h => (hO.det ((hd _).1 h)).symm
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, h1, fun h => h.elim h3 h2⟩
  · rw [← h3 h]; exact (hd _).1 h
  · have h4 := (hd _).2 h
    rw [show O.ext_equal P a b = O.ext_equal Q a b from hO.det h4]; exact h4

theorem ext_mem_det_same {xs : List Value} {a : Value} (hv : ∀ x ∈ xs, RV C x) (ha : RV C a) :
    (ExtMemDet O P xs a ↔ ExtMemDet O Q xs a) ∧
    (ExtMemDet O P xs a → ext_member O P xs a = ext_member O Q xs a) := by
  have h := fun x hm => ext_det_same hO hT hA hx ha (hv x hm)
  have hall : (∀ x ∈ xs, O.Det (.ext_equal P a x) (O.ext_equal P a x) ∨ O.WFC (.ext_equal P a x)) →
      ext_member O P xs a = ext_member O Q xs a := by
    intro hd
    clear hv
    induction xs with
    | nil => rw [ext_member, ext_member]
    | cons x xs ih =>
      rw [ext_member, ext_member, (h x List.mem_cons_self).2.2 (hd x List.mem_cons_self),
        ih (fun y hm => h y (List.mem_cons_of_mem _ hm)) fun y hm => hd y (List.mem_cons_of_mem _ hm)]
  constructor
  · unfold ExtMemDet
    refine or_congr (forall_congr' fun x => forall_congr' fun hm => (h x hm).1)
      (or_congr (exists_congr fun x => and_congr_right fun hm => ?_)
        (forall_congr' fun x => forall_congr' fun hm => (h x hm).2.1))
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(h x hm).2.1.1 h1, (h x hm).2.2 (.inr h1) ▸ h2⟩
    · rintro ⟨h1, h2⟩
      have h1 := (h x hm).2.1.2 h1
      exact ⟨h1, ((h x hm).2.2 (.inr h1)).trans h2⟩
  · rintro (hd | ⟨x, hm, h1, h2⟩ | hd)
    · exact hall fun x hm => .inl (hd x hm)
    · rw [ext_member_true hm h2, ext_member_true hm ((h x hm).2.2 (.inr h1) ▸ h2)]
    · exact hall fun x hm => .inr (hd x hm)

theorem ext_sub_det_same {xs ys : List Value} (h1 : ∀ x ∈ xs, RV C x) (h2 : ∀ y ∈ ys, RV C y) :
    (ExtSubDet O P xs ys ↔ ExtSubDet O Q xs ys) ∧
    (ExtSubDet O P xs ys → ext_subset O P xs ys = ext_subset O Q xs ys) := by
  have h := fun x hm => ext_mem_det_same hO hT hA hx h2 (h1 x hm)
  constructor
  · unfold ExtSubDet
    refine or_congr (forall_congr' fun x => forall_congr' fun hm => (h x hm).1)
      (exists_congr fun x => and_congr_right fun hm => ?_)
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(h x hm).1.1 h1, (h x hm).2 h1 ▸ h2⟩
    · rintro ⟨h1, h2⟩
      have h1 := (h x hm).1.2 h1
      exact ⟨h1, ((h x hm).2 h1).trans h2⟩
  · rintro (hd | ⟨x, hm, h1, h2⟩)
    · clear h1
      induction xs with
      | nil => rw [ext_subset, ext_subset]
      | cons x xs ih =>
        rw [ext_subset, ext_subset, (h x List.mem_cons_self).2 (hd x List.mem_cons_self),
          ih (fun y hm => h y (List.mem_cons_of_mem _ hm)) fun y hm => hd y (List.mem_cons_of_mem _ hm)]
    · rw [ext_subset_false hm h2, ext_subset_false hm ((h x hm).2 h1 ▸ h2)]

end

/-! ## Truth -/

theorem EnvR.part {e a : Expr} {env : Env} (h : EnvR C e env)
    (ha : RE C (TyOk C (env_types env)) e → RE C (TyOk C (env_types env)) a)
    (hs : ∀ x, occurs_free x a = true → occurs_free x e = true) : EnvR C a env :=
  ⟨ha h.1, h.2.mono hs⟩

theorem ftruth_lists_same {env : Env} : ∀ {es : List Expr},
    (∀ e ∈ es, ftruthA A G O P n env e = ftruthA A' G O Q n env e) →
    ftruth_allA A G O P n env es = ftruth_allA A' G O Q n env es ∧
    ftruth_anyA A G O P n env es = ftruth_anyA A' G O Q n env es
  | [], _ => by rw [ftruth_allA, ftruth_allA, ftruth_anyA, ftruth_anyA]; exact ⟨rfl, rfl⟩
  | e :: es, h => by
    obtain ⟨h1, h2⟩ := ftruth_lists_same (es := es) fun a ha => h a (List.mem_cons_of_mem _ ha)
    rw [ftruth_allA, ftruth_allA, ftruth_anyA, ftruth_anyA, h1, h2, h e List.mem_cons_self]
    exact ⟨rfl, rfl⟩

/-- **A proposition that only reaches shared definitions has the same truth in both programs**, if
the assignments agree on such propositions. -/
theorem ftruth_same_k (hO : O.Sound) (hT : O.TypingWF P') (hA : C.Agree P Q) (hG : GraphR C G)
    (hAs : AsmSame C A A') : ∀ (k s : Nat) (n : Int) (e : Expr) (env : Env), n.toNat ≤ k →
      sizeOf e < s → EnvR C e env → ftruthA A G O P n env e = ftruthA A' G O Q n env e := by
  intro k
  induction k with
  | zero | succ k ihk =>
    intro s
    induction s with
    | zero => intro n e env _ h; omega
    | succ s ih =>
      intro n e env hk hs hr
      have hev := fun e (h : EnvR C e env) => feval_same (n := n) hO.toSoundRest hA hG hAs e env h
      cases hf : FMono.propForm e with
      | false =>
        have h1 := hev e hr
        rw [FMono.ftruthA_leaf _ _ _ _ _ _ hf, FMono.ftruthA_leaf _ _ _ _ _ _ hf, ← h1.1]
        cases hv : fevalA A G O P n env e with
        | Stuck => rfl
        | OutOfFuel => rfl
        | Ok v =>
          cases v with
          | PropV t penv =>
            simp only [FMono.leafT]
            split
            · rfl
            · next hn =>
              split
              · first
                | exact absurd hk (by omega)
                | exact ihk _ (n - 1) t penv (by omega) (Nat.lt_succ_self _) (RV_prop'.1 (h1.2 _ hv))
              · rfl
          | _ => rfl
      | true =>
      cases e <;> try (cases hf; done)
      all_goals
        simp at hs
        rw [ftruthA, ftruthA]
      case Forall ps b => rw [hAs.1 env ps b hr]
      case PropAnd es =>
        exact (ftruth_lists_same fun a ha => ih n a env hk
          (by have := List.sizeOf_lt_of_mem ha; omega) (hr.part (fun h => by
            simp only [RE] at h; exact REs_iff.1 h a ha) fun x hx => Local.occurs_exprs_mem ha hx)).1
      case PropOr es =>
        exact (ftruth_lists_same fun a ha => ih n a env hk
          (by have := List.sizeOf_lt_of_mem ha; omega) (hr.part (fun h => by
            simp only [RE] at h; exact REs_iff.1 h a ha) fun x hx => Local.occurs_exprs_mem ha hx)).2
      case PropNot a =>
        rw [ih n a env hk (by omega) (hr.part (fun h => by simpa only [RE] using h) fun x hx => hx)]
      case PropImplies a b =>
        rw [ih n a env hk (by omega) (hr.part (fun h => by simp only [RE] at h; exact h.1)
            fun x hx => by simp [occurs_free, hx]),
          ih n b env hk (by omega) (hr.part (fun h => by simp only [RE] at h; exact h.2)
            fun x hx => by simp [occurs_free, hx])]
      case PropEquals a b =>
        rw [ih n a env hk (by omega) (hr.part (fun h => by simp only [RE] at h; exact h.1)
            fun x hx => by simp [occurs_free, hx]),
          ih n b env hk (by omega) (hr.part (fun h => by simp only [RE] at h; exact h.2)
            fun x hx => by simp [occurs_free, hx])]
      case PropIf c a b =>
        rw [ih n c env hk (by omega) (hr.part (fun h => by simp only [RE] at h; exact h.1)
            fun x hx => by simp [occurs_free, hx]),
          ih n a env hk (by omega) (hr.part (fun h => by simp only [RE] at h; exact h.2.1)
            fun x hx => by simp [occurs_free, hx]),
          ih n b env hk (by omega) (hr.part (fun h => by simp only [RE] at h; exact h.2.2)
            fun x hx => by simp [occurs_free, hx])]
      case ExtEquals a b =>
        have hre := hr.1
        simp only [RE] at hre
        have h1 := hev a (hr.part (fun _ => hre.1) fun x hx => by simp [occurs_free, hx])
        have h2 := hev b (hr.part (fun _ => hre.2.1) fun x hx => by simp [occurs_free, hx])
        rw [← h1.1, ← h2.1]
        split
        · next v hv =>
          split
          · next w hw =>
            obtain ⟨h3, h4, h5⟩ := ext_det_same hO hT hA hre.2.2 (h1.2 v hv) (h2.2 w hw)
            by_cases h : O.Det (.ext_equal P v w) (O.ext_equal P v w) ∨ O.WFC (.ext_equal P v w)
            · rw [dite_eq_left h, dite_eq_left ((or_congr h3 h4).1 h), h5 h]
            · rw [dite_eq_right h, dite_eq_right fun h' => h ((or_congr h3 h4).2 h')]
          · rfl
          · rfl
        · rfl
        · rfl
      case ExtElementOfSet a b =>
        have hre := hr.1
        simp only [RE] at hre
        have h1 := hev a (hr.part (fun _ => hre.1) fun x hx => by simp [occurs_free, hx])
        have h2 := hev b (hr.part (fun _ => hre.2.1) fun x hx => by simp [occurs_free, hx])
        rw [← h1.1, ← h2.1]
        split
        · next v hv =>
          split
          · next t xs hw =>
            obtain ⟨h3, h4⟩ := ext_mem_det_same hO hT hA hre.2.2 (RV_set.1 (h2.2 _ hw)) (h1.2 v hv)
            by_cases h : ExtMemDet O P xs v
            · rw [dite_eq_left h, dite_eq_left (h3.1 h), h4 h]
            · rw [dite_eq_right h, dite_eq_right fun h' => h (h3.2 h')]
          · rfl
          · rfl
          · rfl
        · rfl
        · rfl
      case ExtSubsetOf a b =>
        have hre := hr.1
        simp only [RE] at hre
        have h1 := hev a (hr.part (fun _ => hre.1) fun x hx => by simp [occurs_free, hx])
        have h2 := hev b (hr.part (fun _ => hre.2.1) fun x hx => by simp [occurs_free, hx])
        rw [← h1.1, ← h2.1]
        split
        · next t xs hv =>
          split
          · next u ys hw =>
            obtain ⟨h3, h4⟩ := ext_sub_det_same hO hT hA hre.2.2 (RV_set.1 (h1.2 _ hv))
              (RV_set.1 (h2.2 _ hw))
            by_cases h : ExtSubDet O P xs ys
            · rw [dite_eq_left h, dite_eq_left (h3.1 h), h4 h]
            · rw [dite_eq_right h, dite_eq_right fun h' => h (h3.2 h')]
          · rfl
          · rfl
          · rfl
        · rfl
        · rfl
        · rfl

theorem ftruth_same (hO : O.Sound) (hT : O.TypingWF P') (hA : C.Agree P Q) (hG : GraphR C G)
    (hAs : AsmSame C A A') {e : Expr} {env : Env} (h : EnvR C e env) (n : Int) :
    ftruthA A G O P n env e = ftruthA A' G O Q n env e :=
  ftruth_same_k hO hT hA hG hAs _ _ n e env (Nat.le_refl _) (Nat.lt_succ_self _) h

/-! ## The truth of quantifiers -/

open Classical in
/-- **Quantifiers and assumptions that only reach shared definitions have the same truth at every
depth in both programs.** -/
theorem asmD_same (hO : O.Sound) (hT : O.TypingWF P') (hA : C.Agree P Q) (hG : GraphR C G) :
    ∀ d : Depth, AsmSame C (asmD G O P d) (asmD G O Q d) := by
  intro d
  induction d with
  | zero => exact ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  | node g ih =>
    constructor
    · intro env ps b hr
      have hc : EnvR C (.Forall ps b) (capture env (.Forall ps b)) := hr.capture hr.1 fun _ => id
      have hp := forall_params hr
      simp only [asmD]
      generalize capture env (.Forall ps (.BooleanLiteral true)) = penv at hp ⊢
      revert hc
      generalize capture env (.Forall ps b) = cenv
      intro hc
      have hq := fun vs => wfc_same hO hT hA (q := .params_have_types P penv vs ps) ⟨rfl, hp⟩
      have hv : ∀ vs, (O.WFC (.params_have_types P penv vs ps) →
          O.params_have_types P penv vs ps = true) → ∀ v ∈ vs, RV C v := fun vs h =>
        Classical.byContradiction fun hv => by
          have hd := reached_untyped (S := QEquiv.SQ) hO.toSoundRest hA
            (q := .params_have_types P penv vs ps) ⟨rfl, hp⟩ hv
          have := h ⟨_, hd⟩
          rw [show O.params_have_types P penv vs ps = false from hT.detC _ _ hd] at this
          cases this
      have hi : ∀ vs, (∀ v ∈ vs, RV C v) → ∀ m,
          ftinstanceA (asmD G O P (g cenv ps b vs)) G O P m cenv ps vs b =
            ftinstanceA (asmD G O Q (g cenv ps b vs)) G O Q m cenv ps vs b := fun vs hvs m => by
        obtain ⟨tys, vars⟩ := cenv
        simp only [ftinstanceA]
        split
        · next bs hb => exact ftruth_same hO hT hA hG (ih _ _ _ _) (forall_body hc hb hvs) m
        · rfl
        · rfl
      have h1 : (∃ vs, O.WFC (.params_have_types P penv vs ps) ∧ O.params_have_types P penv vs ps = true ∧
            ∃ m, ftinstanceA (asmD G O P (g cenv ps b vs)) G O P m cenv ps vs b = .Ok false) ↔
          ∃ vs, O.WFC (.params_have_types Q penv vs ps) ∧ O.params_have_types Q penv vs ps = true ∧
            ∃ m, ftinstanceA (asmD G O Q (g cenv ps b vs)) G O Q m cenv ps vs b = .Ok false := by
        refine exists_congr fun vs => ?_
        rw [← and_assoc, ← and_assoc]
        have : (O.WFC (.params_have_types P penv vs ps) ∧ O.params_have_types P penv vs ps = true) ↔
            (O.WFC (.params_have_types Q penv vs ps) ∧ O.params_have_types Q penv vs ps = true) :=
          ⟨fun ⟨a, b⟩ => ⟨(hq vs).1.1 a, ((hq vs).2 a).symm.trans b⟩,
            fun ⟨a, b⟩ => ⟨(hq vs).1.2 a, ((hq vs).2 ((hq vs).1.2 a)).trans b⟩⟩
        rw [← this]
        exact and_congr_right fun ⟨_, h⟩ => by simp only [hi vs (hv vs fun _ => h)]
      have h2 : (∀ vs, (O.WFC (.params_have_types P penv vs ps) → O.params_have_types P penv vs ps = true) →
            ∃ m, ftinstanceA (asmD G O P (g cenv ps b vs)) G O P m cenv ps vs b = .Ok true) ↔
          ∀ vs, (O.WFC (.params_have_types Q penv vs ps) → O.params_have_types Q penv vs ps = true) →
            ∃ m, ftinstanceA (asmD G O Q (g cenv ps b vs)) G O Q m cenv ps vs b = .Ok true := by
        refine forall_congr' fun vs => ?_
        have : (O.WFC (.params_have_types P penv vs ps) → O.params_have_types P penv vs ps = true) ↔
            (O.WFC (.params_have_types Q penv vs ps) → O.params_have_types Q penv vs ps = true) :=
          ⟨fun h a => ((hq vs).2 ((hq vs).1.2 a)).symm.trans (h ((hq vs).1.2 a)),
            fun h a => ((hq vs).2 a).trans (h ((hq vs).1.1 a))⟩
        rw [← this]
        exact forall_congr' fun h => by simp only [hi vs (hv vs h)]
      simp only [h1, h2]
    · intro env p hr
      have hc : EnvR C p (capture env p) := hr.capture hr.1 fun _ => id
      simp only [asmD, ftruth_same hO hT hA hG (ih _ _ _ _) hc]

/-- **Quantifiers and assumptions that only reach shared definitions have the same truth in both
programs.** -/
theorem asmC_same (hO : O.Sound) (hT : O.TypingWF P') (hA : C.Agree P Q) (hG : GraphR C G) :
    AsmSame C (asmC G O P) (asmC G O Q) := by
  have hP := asmD_same hO hT hA hG
  have hle := fun P d => FMono.asmD_le_asmC (G := G) (P := P) hO d
  constructor
  · intro env ps b hr
    refine Option.ext fun r => ⟨fun h => ?_, fun h => ?_⟩
    · exact (hle Q (dstar G O P)).1 _ _ _ _ (((hP _).1 env ps b hr).symm.trans h)
    · exact (hle P (dstar G O Q)).1 _ _ _ _ (((hP _).1 env ps b hr).trans h)
  · intro env p hr
    refine Option.ext fun r => ⟨fun h => ?_, fun h => ?_⟩
    · exact (hle Q (dstar G O P)).2 _ _ _ (((hP _).2 env p hr).symm.trans h)
    · exact (hle P (dstar G O Q)).2 _ _ _ (((hP _).2 env p hr).trans h)

/-- **What the certificates say of the value of an expression in one program holds in the other**,
if the expression only reaches definitions that the programs share. -/
theorem feval_unused (hO : O.Sound) (hT : O.TypingWF P') (hA : C.Agree P Q) (hG : GraphR C G)
    {e : Expr} {env : Env} (h : EnvR C e env) (n : Int) :
    Same (RV C) (feval G O P n env e) (feval G O Q n env e) :=
  feval_same hO.toSoundRest hA hG (asmC_same hO hT hA hG) n e env h

/-- **What the certificates say of the truth of a proposition in one program holds in the other**,
if the proposition only reaches definitions that the programs share. -/
theorem ftruth_unused (hO : O.Sound) (hT : O.TypingWF P') (hA : C.Agree P Q) (hG : GraphR C G)
    {e : Expr} {env : Env} (h : EnvR C e env) (n : Int) :
    ftruth G O P n env e = ftruth G O Q n env e :=
  ftruth_same hO hT hA hG (asmC_same hO hT hA hG) h n

/-- The calls of shared functions have the same results in both programs. -/
theorem fcall_unused (hO : O.Sound) (hT : O.TypingWF P') (hA : C.Agree P Q) (hG : GraphR C G)
    {f : Id} {tps : List Ty} {tenv : List TypeBinding} {vs : List Value} (hf : C.fn f)
    (ht : RDat C (TyOk C tenv) (C.fnDom f) tps) (hv : ∀ v ∈ vs, RV C v) (n : Int) :
    Same (RV C) (fcall G O P n f tps tenv vs) (fcall G O Q n f tps tenv vs) :=
  fcall_same hA hG (fun _ => feval_same hO.toSoundRest hA hG (asmC_same hO hT hA hG) _) hf ht hv

/-- The applications of function values have the same results in both programs. -/
theorem fapply_unused (hO : O.Sound) (hT : O.TypingWF P') (hA : C.Agree P Q) (hG : GraphR C G)
    {f : Value} {vs : List Value} (hf : RV C f) (hv : ∀ v ∈ vs, RV C v) (n : Int) :
    Same (RV C) (fapply G O P n f vs) (fapply G O Q n f vs) :=
  fapply_same (fun _ => feval_same hO.toSoundRest hA hG (asmC_same hO hT hA hG) _) hf hv

/-- Without a graph, as the encodings of the certificates evaluate. -/
theorem graphR_none : GraphR C noGraph := fun _ _ _ _ h => nomatch h

end Inox.Unused
