/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.InputRelTRead
public import Inox.InputRelTRefl
public import Inox.InputRelQuant
public import Inox.InputRelTypes
import all Inox.FEval
import all Inox.Semantics
import all Inox.InputNorm
import all Inox.InputRel
import all Inox.InputRelSim
import all Inox.InputRelTr
import all Inox.InputRelRefl
import all Inox.InputRelEval
import all Inox.InputRelTruth
import all Inox.InputRelTTr
import all Inox.InputRelTRead
import all Inox.InputRelTRefl
import all Inox.InputRelQuant
import all Inox.InputNormCalls
import all Inox.InputReadFree
import all Inox.InputRelResp
import all Inox.InputRelExt
import all Inox.InputRelTypes

@[expose] public section

/-!
# The read-back form of a proposition has its truth, quantifiers included

The program read back is `normP (readBack N c) P`, with the truth of quantifiers `asmC` on both
sides. Expressions are related to themselves and to their read-back forms where they meet the
conditions (`RB`); quantifiers and assumptions likewise (`QB`, `QaB`). By induction on the depth of
the truth of quantifiers (`asmR_asmC`), whose instances are simulated by the translations of
propositions into themselves and into their read-back forms, the quantifiers and assumptions of
these pairs have the same truth on both sides in related environments (`asmR_readBack`). Then a
proposition that meets the conditions has, in each related environment, the truth of its
read-back form (`readBack_truth_rel`): the conditions on quantifiers and assumptions (`AsFaAll`,
`AsHoldsAll` in `InputNormEval`) are gone, and what remains of them is syntactic (the bodies of
quantifiers and assumed propositions meet the conditions of truth) or about the oracle:

* `RespR`: the oracle compares related values in the read-back program as the values in `P`;
* `ExtR`: it decides their extensional comparisons alike;
* `TypesQ`: it answers the types of the parameters of the quantifiers alike in related
  environments (`TypesR` gives it for all parameters);
* and, where the functions are partial only, a stuck instance of a quantifier stays stuck
  (`hstuck`; `readBack_truth_total` is the case of total functions, without it).
-/

namespace Inox.InputNorm
open Inox.Semantics Inox.InputEval Inox.InputPrint

section
variable (N : Names) (c : Inox.Input.Ctx) (O : Oracle) (P : Program)

/-- The program read back. -/
abbrev PB : Program := normP (readBack N c) P

/-- The target's truth of quantifiers. -/
noncomputable abbrev AB : Asm := asmC noGraph O (PB N c P)

/-- An expression and itself, or one that meets the conditions and its read-back form. -/
def RB (b b' : Expr) : Prop :=
  b' = b ∨ (EvalOk4 (AB N c O P) O P (PB N c P) N c b ∧ b' = readBack N c b)

/-- A quantifier and itself, or one whose body meets the conditions of its truth and its
read-back form. -/
def QB (_ : List Param) (b b' : Expr) : Prop :=
  b' = b ∨ (BagTysOk N c b ∧ TruthOk4 (AB N c O P) O P (PB N c P) N c b ∧ b' = readBack N c b)

/-- An assumed proposition and itself, or one that meets the conditions of its truth and its
read-back form. -/
def QaB (p p' : Expr) : Prop :=
  p' = p ∨ (TruthOk4 (AB N c O P) O P (PB N c P) N c p ∧ BagTysOk N c p ∧ p' = readBack N c p)
end

variable {N : Names} {c : Inox.Input.Ctx} {O : Oracle} {P : Program}

theorem rb_refl (b : Expr) : RB N c O P b b := .inl rfl

theorem progR_rb (hP : GoodP (EvalOk4 (AB N c O P) O P (PB N c P) N c) P) :
    ProgR (RB N c O P) P (PB N c P) :=
  (progR_norm hP).mono fun _ _ h => .inr ⟨h.1, h.2⟩

theorem partialFns_normP (f : Expr → Expr) : partialFns (normP f P) = partialFns P := by
  cases P with
  | Program _ _ _ _ _ ft => cases ft <;> rfl

section
variable (hN : RespR (RB N c O P) O P (PB N c P))
  (hX : ExtR (RB N c O P) O P (PB N c P))
  (hP : GoodP (EvalOk4 (AB N c O P) O P (PB N c P) N c) P)

include hN hX hP in
/-- The instances of the quantifiers of the pairs are simulated by any source assignment that
relates to the target's truth on the pairs. -/
theorem hsim_rb (A : Asm) (hA : AsmR (RB N c O P) A (AB N c O P) (QB N c O P) (QaB N c O P))
    (fuel : Int) :
    (∀ ps b b', QB N c O P ps b b' → TSimR (RB N c O P) A (AB N c O P) O P (PB N c P) fuel b b') ∧
    (∀ p p', QaB N c O P p p' → TSimR (RB N c O P) A (AB N c O P) O P (PB N c P) fuel p p') := by
  have hPR := progR_rb hP
  have hAs : ∀ p, AsHoldsR (RB N c O P) A (AB N c O P) p p :=
    fun p env env' he h => hA.2 p p (.inl rfl) env env' true he h
  have hF : ∀ ps b, FaR (RB N c O P) A (AB N c O P) ps b b :=
    fun ps b env env' r he h => hA.1 ps b b (.inl rfl) env env' r he h
  have hQa : ∀ p, TruthOk4 (AB N c O P) O P (PB N c P) N c p → BagTysOk N c p →
      AsHoldsR (RB N c O P) A (AB N c O P) p (readBack N c p) :=
    fun p h1 h2 env env' he h => hA.2 p _ (.inr ⟨h1, h2, rfl⟩) env env' true he h
  have hQ : ∀ ps b, BagTysOk N c b → TruthOk4 (AB N c O P) O P (PB N c P) N c b →
      FaR (RB N c O P) A (AB N c O P) ps b (readBack N c b) :=
    fun ps b h1 h2 env env' r he h => hA.1 ps b _ (.inr ⟨h1, h2, rfl⟩) env env' r he h
  have hRB : ∀ b, EvalOk4 (AB N c O P) O P (PB N c P) N c b → RB N c O P b (readBack N c b) :=
    fun b h => .inr ⟨h, rfl⟩
  have hG : ∀ b b', RB N c O P b b' → TrR (RB N c O P) A (AB N c O P) O P (PB N c P) b b' := by
    rintro b b' (e | ⟨h, rfl⟩)
    · rw [e]; exact trR_refl hN hPR rb_refl hAs b
    · exact trR_readBack N c hN hPR hRB hQa b h
  have hGT : ∀ t t', RB N c O P t t' → Inox.FMono.propForm t = true →
      Inox.FMono.propForm t' = true ∧ TTrR (RB N c O P) A (AB N c O P) O P (PB N c P) t t' := by
    rintro t t' (e | ⟨h, rfl⟩) hp
    · rw [e]; exact ⟨hp, ttrR_refl hN hPR rb_refl hAs hX hF t⟩
    · exact goodR_prop N c hN hPR hRB hQa hQ t h hp
  refine ⟨?_, ?_⟩
  · rintro ps b b' (e | ⟨_, h2, rfl⟩)
    · rw [e]; exact ttrR_sim hPR hG hGT (ttrR_refl hN hPR rb_refl hAs hX hF b) fuel
    · exact ttrR_sim hPR hG hGT (ttrR_readBack N c hN hPR hRB hQa hQ b h2) fuel
  · rintro p p' (e | ⟨h1, _, rfl⟩)
    · rw [e]; exact ttrR_sim hPR hG hGT (ttrR_refl hN hPR rb_refl hAs hX hF p) fuel
    · exact ttrR_sim hPR hG hGT (ttrR_readBack N c hN hPR hRB hQa hQ p h1) fuel

include hN hX hP in
/-- **The quantifiers and assumptions of the input and of its read-back form have the same truth.**
In related environments, a quantifier whose body meets the conditions of its truth has the truth of
its read-back form, and every quantifier that of itself, in the read-back program; and likewise
for assumed propositions. -/
theorem asmR_readBack (hO : O.Sound) (hT : TypesQ (RB N c O P) O P (PB N c P) (QB N c O P))
    (hstuck : partialFns P = true → ∀ A, AsmR (RB N c O P) A (AB N c O P) (QB N c O P) (QaB N c O P) →
      ∀ ps b b', QB N c O P ps b b' → ∀ fuel e e', REnv (RB N c O P) e e' →
        fevalA A noGraph O P fuel e b = .Stuck →
          ∃ m, fevalA (AB N c O P) noGraph O (PB N c P) m e' b' = .Stuck) :
    AsmR (RB N c O P) (asmC noGraph O P) (AB N c O P) (QB N c O P) (QaB N c O P) := by
  refine asmR_asmC hO rb_refl (partialFns_normP _) hT ?_ ?_ (hsim_rb hN hX hP) hstuck
  · rintro ps b b' (e | ⟨h1, -, rfl⟩) x
    · rw [e]
    · have := fv_readBack N c x (.Forall ps b) (by simpa only [BagTysOk] using h1)
      simpa only [readBack] using this
  · rintro p p' (e | ⟨-, h2, rfl⟩) x
    · rw [e]
    · exact fv_readBack N c x p h2

include hN hX hP in
/-- **A proposition reads back with its truth, quantifiers included.** Where a proposition meets
the conditions of its truth, the bodies of the program meet the conditions, and the oracle
answers about related values in the read-back program as about the values (`RespR`, `ExtR`,
`TypesQ`), wherever the proposition holds or fails in an environment, its read-back form does the
same in each related environment, in the read-back program, with the truth of quantifiers on both
sides. -/
theorem readBack_truth_rel (hO : O.Sound) (hT : TypesQ (RB N c O P) O P (PB N c P) (QB N c O P))
    (hstuck : partialFns P = true → ∀ A, AsmR (RB N c O P) A (AB N c O P) (QB N c O P) (QaB N c O P) →
      ∀ ps b b', QB N c O P ps b b' → ∀ fuel e e', REnv (RB N c O P) e e' →
        fevalA A noGraph O P fuel e b = .Stuck →
          ∃ m, fevalA (AB N c O P) noGraph O (PB N c P) m e' b' = .Stuck)
    {e : Expr} (h : TruthOk4 (AB N c O P) O P (PB N c P) N c e) (he : BagTysOk N c e)
    {fuel : Int} {env env' : Env} {r : Bool} (hE : REnv (RB N c O P) env env')
    (hr : ftruthA (asmC noGraph O P) noGraph O P fuel env e = .Ok r) :
    ftruthA (AB N c O P) noGraph O (PB N c P) fuel env' (readBack N c e) = .Ok r :=
  ((hsim_rb hN hX hP _ (asmR_readBack hN hX hP hO hT hstuck) fuel).2 e _
    (.inr ⟨h, he, rfl⟩)) env env' r hE hr

include hN hX hP in
/-- `readBack_truth_rel` where the functions are total, so that no instance is skipped. -/
theorem readBack_truth_total (hO : O.Sound) (hT : TypesQ (RB N c O P) O P (PB N c P) (QB N c O P))
    (hpf : partialFns P = false)
    {e : Expr} (h : TruthOk4 (AB N c O P) O P (PB N c P) N c e) (he : BagTysOk N c e)
    {fuel : Int} {env env' : Env} {r : Bool} (hE : REnv (RB N c O P) env env')
    (hr : ftruthA (asmC noGraph O P) noGraph O P fuel env e = .Ok r) :
    ftruthA (AB N c O P) noGraph O (PB N c P) fuel env' (readBack N c e) = .Ok r :=
  readBack_truth_rel hN hX hP hO hT (fun h => absurd (hpf ▸ h) Bool.false_ne_true) h he hE hr

end

/-! ## The conditions on the oracle, from its soundness

Where the program runs no code to compare values or to check the types of parameters, the
conditions on the oracle follow from its soundness: `RespR` where no sort has an equality of its
own (`respR_rb`); `ExtR` where moreover no functions are compared extensionally (`extR_rb`); and
`TypesR` on parameters whose checks run no code in the type bindings of the environment
(`typesROn_rb`), such as ground parameters in every environment (`typesROn_rb_ground`), where the
sorts have no invariants and their constructors fields of plain types (`PlainProg`). -/

section
variable (hP : GoodP (EvalOk4 (AB N c O P) O P (PB N c P) N c) P)
include hP

theorem respR_rb (hO : O.SoundRest) (hEq : ∀ c, sort_equality P c = none) :
    RespR (RB N c O P) O P (PB N c P) :=
  respR_of_noEq hO (progR_rb hP) hEq

theorem extR_rb (hO : O.Sound) (hF : ExtFree P) : ExtR (RB N c O P) O P (PB N c P) :=
  extR_of_extFree hO (progR_rb hP) hF

theorem typesROn_rb (hO : O.Sound) (hRs : O.Respects) (hEq : ∀ c, sort_equality P c = none)
    (hPl : PlainProg P) : TypesROn (RB N c O P) O P (PB N c P) TyOkParams :=
  typesROn_tyOk hO hRs (progR_rb hP) rb_refl hEq hPl

theorem typesROn_rb_ground (hO : O.Sound) (hRs : O.Respects)
    (hEq : ∀ c, sort_equality P c = none) (hPl : PlainProg P) :
    TypesROn (RB N c O P) O P (PB N c P) GroundParams :=
  typesROn_ground hO hRs (progR_rb hP) rb_refl hEq hPl


/-- **A proposition reads back with its truth, from the soundness of the oracle.**
`readBack_truth_rel` where the program compares no functions extensionally and its sorts have
no equalities of their own (`ExtFree`), so that `RespR` and `ExtR` follow from the soundness of
the oracle; `TypesQ` remains, which `typesROn_rb` gives at quantifiers of ground parameters. -/
theorem readBack_truth_sound (hO : O.Sound) (hF : ExtFree P)
    (hT : TypesQ (RB N c O P) O P (PB N c P) (QB N c O P))
    (hstuck : partialFns P = true → ∀ A, AsmR (RB N c O P) A (AB N c O P) (QB N c O P) (QaB N c O P) →
      ∀ ps b b', QB N c O P ps b b' → ∀ fuel e e', REnv (RB N c O P) e e' →
        fevalA A noGraph O P fuel e b = .Stuck →
          ∃ m, fevalA (AB N c O P) noGraph O (PB N c P) m e' b' = .Stuck)
    {e : Expr} (h : TruthOk4 (AB N c O P) O P (PB N c P) N c e) (he : BagTysOk N c e)
    {fuel : Int} {env env' : Env} {r : Bool} (hE : REnv (RB N c O P) env env')
    (hr : ftruthA (asmC noGraph O P) noGraph O P fuel env e = .Ok r) :
    ftruthA (AB N c O P) noGraph O (PB N c P) fuel env' (readBack N c e) = .Ok r :=
  readBack_truth_rel (respR_rb hP hO.toSoundRest hF.2) (extR_rb hP hO hF) hP hO hT hstuck h he hE hr

/-- `readBack_truth_sound` where the functions are total. -/
theorem readBack_truth_sound_total (hO : O.Sound) (hF : ExtFree P)
    (hT : TypesQ (RB N c O P) O P (PB N c P) (QB N c O P)) (hpf : partialFns P = false)
    {e : Expr} (h : TruthOk4 (AB N c O P) O P (PB N c P) N c e) (he : BagTysOk N c e)
    {fuel : Int} {env env' : Env} {r : Bool} (hE : REnv (RB N c O P) env env')
    (hr : ftruthA (asmC noGraph O P) noGraph O P fuel env e = .Ok r) :
    ftruthA (AB N c O P) noGraph O (PB N c P) fuel env' (readBack N c e) = .Ok r :=
  readBack_truth_total (respR_rb hP hO.toSoundRest hF.2) (extR_rb hP hO hF) hP hO hT hpf h he hE hr

end
end Inox.InputNorm
