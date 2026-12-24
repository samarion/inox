/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Admissible
public import Inox.Joined.GTMono
public import Inox.Joined.GtOf
public import Inox.Joined.PerCheck
public import Inox.Joined.Read
public import Inox.Joined.ScopedTyping
public import Inox.Joined.TypeOfBridge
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
# The instances of the functions that a lambda calls

The type check of the body of a lambda reads the types of the functions that it calls at their
type arguments. `lamGt` computes these instances, and those that their bodies call, and they are
as Inox checks them (`lamGt_ok`).
-/

namespace Inox.Joined

open Inox.Semantics

/-- `instances-ok`, with the type check of `tcE` and the comparisons of types of `ebeq`. -/
def gtOkB : Program → List Instance → List Instance → Bool
  | .Program fs cs ss _ _ _, gt, insts => insts.all fun
    | .Instance (.Uninterpreted _) _ _ _ => false
    | .Instance (.Defined g) tps ts u => match lookup_fun fs g with
      | .Ok (.FunDef _ tparams ids pts r body) =>
        ids_fit_exactly ids ts &&
        ebeqs (erase_all ts) (erase_all (subst_types (zip_params tparams tps) pts)) &&
        ebeq (erase u) (erase (subst_type (zip_params tparams tps) r)) &&
        match tcE cs ss (instL gt) (ctxL (zip_params tparams tps)) (ctxL (zip_params ids ts))
            body with
        | some T => ebeq T (erase u)
        | none => false
      | _ => false

theorem instances_ok_of_gtOkB {P : Program} {gt : List Instance} :
    ∀ {insts : List Instance}, gtOkB P gt insts = true → instances_ok P gt insts = true
  | [], _ => by simp [instances_ok]
  | .Instance (.Uninterpreted _) _ _ _ :: _, h => by
    cases P; simp [gtOkB] at h
  | .Instance (.Defined g) tps ts u :: rest, h => by
    obtain ⟨fs, cs, ss, is, eqs, x⟩ := P
    simp only [gtOkB, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have ih := instances_ok_of_gtOkB (P := .Program fs cs ss is eqs x) (gt := gt)
      (insts := rest) (by simpa [gtOkB] using h2)
    simp only [instances_ok, instance_body_ok, ih, Bool.and_true]
    split at h1
    · rename_i nm tparams ids pts r body hl
      simp only [hl]
      simp only [Bool.and_eq_true] at h1
      obtain ⟨⟨⟨hf, he⟩, hr⟩, ht⟩ := h1
      rw [type_of_eq _ _ _ _ _ _ gt _ body (Nat.lt_succ_self _)]
      split at ht
      · rename_i T hT
        rw [hT, ebeq_sound ht, ebeqs_sound he, ebeq_sound hr]
        simp [hf, is_type]
      · cases ht
    · cases h1

/-- The instances of the functions that the body `b` of a lambda calls, if `gtOkB` accepts them. -/
def lamGt (R : InputRead) (b : Expr) : List Instance :=
  let gt := (gtOf R.funs R.ctors R.sorts b).map fun (g, tps, ts, u) => Instance.Instance g tps ts u
  if gtOkB R.program gt gt then gt else []

theorem lamGt_ok (R : InputRead) (b : Expr) : instances_ok R.program (lamGt R b) (lamGt R b) = true := by
  unfold lamGt
  dsimp only
  split
  · exact instances_ok_of_gtOkB (by assumption)
  · simp [instances_ok]

/-- What a checker without interpretations reads of the instances `gt`: those of the functions of the
program are accepted with the list `gt0`, and those of uninterpreted functions, without type parameters,
are at the types that the input declares. -/
def InstsOf (R : InputRead) (gt0 gt : List Instance) : Prop :=
  ∀ i ∈ gt, match i with
    | .Instance (.Defined _) _ _ _ => instances_ok R.program gt0 [i] = true
    | .Instance (.Uninterpreted f) tps ts u =>
      tps = [] ∧ ∃ T, (f, [], T) ∈ R.unintTys ∧ erase T = .FunctionType ts u

theorem lookup_interpretation_some : ∀ {is : List Interpretation} {f : Id} {tps : List Ty}
    {ps : List Id} {pts : List Ty} {rt : Ty} {b : Expr}, Interpretation.Interpretation f tps ps pts rt b ∈ is →
      ∃ i, lookup_interpretation is f tps = .Ok i
  | [], _, _, _, _, _, _, h => by cases h
  | .Interpretation g us ps' _ _ b' :: is, f, tps, ps, _, _, b, h => by
    rw [lookup_interpretation]
    split
    · exact ⟨_, rfl⟩
    · next hne =>
      rcases List.mem_cons.mp h with h | h
      · simp only [Interpretation.Interpretation.injEq] at h
        exact absurd ⟨h.1, h.2.1⟩ hne
      · exact lookup_interpretation_some h

/-- The instances of the functions that `b` calls, those of uninterpreted functions included, at the types
that the input declares: `InstsOf` accepts them. Where the classes go by results, only those of
`lamGt`. -/
def lamGtU [ByResults] (R : InputRead) (b : Expr) : List Instance :=
  if ByResults.on then lamGt R b else
  let gt := (gtOfU R.unintTys R.funs R.ctors R.sorts b).map fun (g, tps, ts, u) =>
    Instance.Instance g tps ts u
  if gt.all fun i => match i with
      | .Instance (.Uninterpreted f) tps ts u => declaredBy R.unintTys f tps ts u
      | _ => gtOkB R.program gt [i] then gt
  else []

theorem lamGtU_of_on [ByResults] (on : ByResults.on) (R : InputRead) (b : Expr) :
    lamGtU R b = lamGt R b := by simp [lamGtU, on]

theorem lamGtU_ok [ByResults] (R : InputRead) (b : Expr) : InstsOf R (lamGtU R b) (lamGtU R b) := by
  unfold lamGtU
  split
  · intro i hi
    have hok := instances_ok_mem (lamGt_ok R b) i hi
    unfold lamGt at hi
    dsimp only at hi
    split at hi
    · next h =>
      have := List.all_eq_true.mp h i hi
      obtain ⟨g, tps, ts, u⟩ := i
      cases g with
      | Defined g => exact hok
      | Uninterpreted f => cases this
    · cases hi
  dsimp only
  split
  · next h =>
    intro i hi
    have := List.all_eq_true.mp h i hi
    obtain ⟨g, tps, ts, u⟩ := i
    cases g with
    | Defined g => exact instances_ok_of_gtOkB this
    | Uninterpreted f =>
      simp only [declaredBy, Bool.and_eq_true, List.isEmpty_iff, List.any_eq_true, beq_iff_eq] at this
      obtain ⟨rfl, ⟨g, tparams, T⟩, hm, ⟨rfl, rfl⟩, hT⟩ := this
      exact ⟨rfl, T, hm, ebeq_sound hT⟩
  · exact fun _ h => by cases h

/-- Instances that a checker reads make, with those of the interpretations, a list that `instances-ok`
accepts, in which they have the same types. A model whose interpretations are of the types of their
functions has it (`instsOf_ok`). -/
def InstsExt (R : InputRead) : Prop :=
  ∀ gt, InstsOf R gt gt →
    ∃ gt', instances_ok R.program gt' gt' = true ∧ InstAgree (instL gt) (instL gt')

/-- An expression that type checks with the instances of `lamGtU` does so with instances that
`instances-ok` accepts, which are those of `lamGt` where the classes go by results. -/
theorem tcE_lamGtU [ByResults] {R : InputRead} (hX : InstsExt R) {b e : Expr}
    {cs : List Constructor} {ss : List ADTSort} {σ Γ : List (Id × Ty)} {T : Ty}
    (h : tcE cs ss (instL (lamGtU R b)) σ Γ e = some T) :
    ∃ gt, instances_ok R.program gt gt = true ∧ tcE cs ss (instL gt) σ Γ e = some T ∧
      (ByResults.on → gt = lamGt R b) := by
  by_cases on : ByResults.on
  · exact ⟨_, lamGt_ok R b, by rwa [lamGtU_of_on on] at h, fun _ => rfl⟩
  · obtain ⟨gt, h1, h2⟩ := hX _ (lamGtU_ok R b)
    exact ⟨gt, h1, tcE_mono h2 _ _ _ h, fun h => absurd h on⟩

/-- The expression `e`, a lambda or lets around one, names only variables of `Γ`, and it type
checks at `T` without refinements, with the instances of the functions that it
calls (`lamGtU`), where the variables of `Γ` have their types, erased: its values in environments
of values of the same codes are then function values of `T` of the same code (`let_val`). Where the
classes go by results, it has the same results in environments of values of one class (`sameB`). -/
def lamWfB [ByResults] (R : InputRead) (Γ : List (Id × Ty)) (e : Expr) (T : Ty) : Bool :=
  lamClosedIn (Γ.map Prod.fst) [] e &&
    (!ByResults.on ||
      sameB (defsProg R.funs R.ctors R.sorts) (instL (lamGtU R e)) (ctxL (Γ.map fun p => .Param p.1 (erase p.2))) e) &&
    match tcE R.ctors R.sorts (instL (lamGtU R e)) []
        (ctxL (Γ.map fun p => .Param p.1 (erase p.2))) e with
    | some U => ebeq U (erase T)
    | none => false

/-- The instances of the functions that `b` calls, those of uninterpreted functions included, whichever the
classes go by: evaluation doesn't read these. -/
def runGt (R : InputRead) (b : Expr) : List (Callee × List Ty × List Ty × Ty) :=
  instL (@lamGtU ⟨false, []⟩ R b)

theorem runGt_sub {R : InputRead} (hX : InstsExt R) (b : Expr) : GTSub R.program (runGt R b) := by
  obtain ⟨gt, h1, h2⟩ := hX _ (@lamGtU_ok ⟨false, []⟩ R b)
  exact ⟨_, gtOk_of_instances_ok h1, h2⟩

end Inox.Joined
