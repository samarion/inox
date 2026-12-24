/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Admissible
public import Inox.Joined.GTMono
public import Inox.Joined.GtOf
public import Inox.Joined.PerCheck
public import Inox.Joined.Read
public import Inox.Joined.ScopedTyping
public import Inox.Joined.TypeOfBridge
public import Inox.Joined.LamsPure
public import Inox.Joined.TcvEquiv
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

/-- `instances-ok` of instances of functions of the program, with the type check of `tcE` and the
comparisons of types of `ebeq`. -/
def gtOkB : Program → List Inst → List Inst → Bool
  | .Program fs cs ss _ _ _, gt, insts => insts.all fun
    | .Instance g tps ts u => match lookup_fun fs g with
      | .Ok (.FunDef _ tparams ids pts r body) =>
        ids_fit_exactly ids ts && ids_fit_exactly tparams tps && declared_types ss tps &&
        ebeqs (erase_all ts) (erase_all (subst_types (zip_params tparams tps) pts)) &&
        ebeq (erase u) (erase (subst_type (zip_params tparams tps) r)) &&
        match tcE cs ss (instL gt) (ctxL (zip_params tparams tps)) (ctxL (zip_params ids ts))
            body with
        | some T => ebeq T (erase u)
        | none => false
      | _ => false
    | .Interp _ _ _ _ => false

theorem instances_ok_of_gtOkB {P : Program} {gt : List Inst} :
    ∀ {insts : List Inst}, gtOkB P gt insts = true → instances_ok P gt insts = true
  | [], _ => by simp [instances_ok]
  | .Instance g tps ts u :: rest, h => by
    obtain ⟨fs, cs, ss, is, eqs, x⟩ := P
    simp only [gtOkB, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have ih := instances_ok_of_gtOkB (P := .Program fs cs ss is eqs x) (gt := gt)
      (insts := rest) (by simpa [gtOkB] using h2)
    simp only [instances_ok, ih, Bool.and_true]
    split at h1
    · rename_i nm tparams ids pts r body hl
      simp only [hl]
      simp only [Bool.and_eq_true] at h1
      obtain ⟨⟨⟨⟨⟨hf, hf'⟩, hd⟩, he⟩, hr⟩, ht⟩ := h1
      rw [type_of_eq _ _ _ _ _ _ gt _ body (Nat.lt_succ_self _)]
      split at ht
      · rename_i T hT
        rw [hT, ebeq_sound ht, ebeqs_sound he, ebeq_sound hr]
        simp [hf, hf', hd, program_sorts, is_type]
      · cases ht
    · cases h1
  | .Interp _ _ _ _ :: _, h => by
    obtain ⟨fs, cs, ss, is, eqs, x⟩ := ‹Program›
    simp [gtOkB] at h

/-- The instances of the functions that the body `b` of a lambda calls, if `gtOkB` accepts them. -/
def lamGt (R : InputRead) (b : Expr) : List Inst :=
  let gt := (gtOf R.funs R.ctors R.sorts b).map tupInst
  if gtOkB R.program gt gt then gt else []

theorem lamGt_ok (R : InputRead) (b : Expr) : instances_ok R.program (lamGt R b) (lamGt R b) = true := by
  unfold lamGt
  dsimp only
  split
  · exact instances_ok_of_gtOkB (by assumption)
  · simp [instances_ok]

/-- What a checker without interpretations reads of the instances `gt`: those of the functions of the
program are accepted with the list `gt0`, and those of uninterpreted functions are of the declarations of
the input (`unintInsts`). -/
def InstsOf (R : InputRead) (gt0 gt : List Inst) : Prop :=
  ∀ i ∈ gt, match i with
    | .Instance _ _ _ _ => instances_ok R.program gt0 [i] = true
    | .Interp f tps ts u => (.UninterpretedFun f, tps, ts, u) ∈ unintInsts R.unintTys

/-- The instances of `tcGtKeepU` are of functions that type check with all of them, and those of `D`. -/
theorem tcGtKeepU_mem {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {D : List (Callee × List Ty × List Ty × Ty)} : ∀ (n : Nat) (GT : List (Callee × List Ty × List Ty × Ty)),
    ∀ q ∈ tcGtKeepU fs cs ss D n GT, tcGtOne fs cs ss (tcGtKeepU fs cs ss D n GT) q = true ∨ q ∈ D
  | 0, _, _, h => .inr h
  | n + 1, GT, q, h => by
    unfold tcGtKeepU at h ⊢
    split at h
    · next hk =>
      rw [ite_eq_left hk]
      exact (List.mem_append.mp h).imp (List.all_eq_true.mp hk q) id
    · next hk => rw [ite_eq_right hk]; exact tcGtKeepU_mem n _ q h

theorem erase_all_map_esubst (σ : Id → Option Ty) : ∀ ts : List Ty,
    erase_all (ts.map (esubst σ)) = erase_all (Inox.Local.tsubsts σ (erase_all ts))
  | [] => rfl
  | t :: ts => by
    simp only [List.map_cons, erase_all, Inox.Local.tsubsts, erase_all_map_esubst σ ts, esubst]

/-- `InstsOf` accepts the instances of `gtOfU`, with the types that the input declares. -/
theorem gtOfU_insts (R : InputRead) (e : Expr) :
    InstsOf R ((R.stepGt e).map tupInst) ((R.stepGt e).map tupInst) := by
  intro i hi
  obtain ⟨⟨g, tps, ts, u⟩, hq, rfl⟩ := List.mem_map.mp hi
  have hL : instL ((R.stepGt e).map tupInst) = R.stepGt e := instL_surj _
  rcases tcGtKeepU_mem _ _ _ hq with h | h
  · cases g with
    | UninterpretedFun f => cases h
    | DefinedFun g =>
      refine instances_ok_of_gtOkB ?_
      simp only [tcGtOne] at h
      simp only [gtOkB, InputRead.program, List.all_cons, List.all_nil, Bool.and_true]
      split at h
      swap
      · cases h
      next nm tparams ids pts r body hl =>
      simp only [Bool.and_eq_true, beq_iff_eq, etysEq, etyEq] at h
      obtain ⟨⟨⟨⟨⟨hlen, hts⟩, hu⟩, hd⟩, hlt⟩, hty⟩ := h
      simp only [tupInst, hl, hL, ctxL_zip, subst_types_eq, subst_type_eq, ← erase_all_map_esubst,
        Bool.and_eq_true]
      exact ⟨⟨⟨⟨⟨ids_fit_exactly_of_length hlen, ids_fit_exactly_of_length hlt⟩, hd⟩, hts⟩, hu⟩, hty⟩
  · cases g with
    | UninterpretedFun f => exact h
    | DefinedFun g =>
      obtain ⟨⟨f, tparams, T⟩, -, hf⟩ := List.mem_filterMap.mp h
      dsimp only at hf
      split at hf <;> cases hf

/-- The instances of the functions that `b` calls, those of uninterpreted functions included, at the types
that the input declares: `InstsOf` accepts them. Where the classes go by results, only those of
`lamGt`. -/
def lamGtU [ByResults] (R : InputRead) (b : Expr) : List Inst :=
  if ByResults.on then lamGt R b else (R.stepGt b).map tupInst

theorem lamGtU_of_on [ByResults] (on : ByResults.on) (R : InputRead) (b : Expr) :
    lamGtU R b = lamGt R b := by simp [lamGtU, on]

theorem instL_lamGtU [ByResults] {R : InputRead} {b : Expr} (off : ¬ByResults.on) :
    instL (lamGtU R b) = R.stepGt b := by
  unfold lamGtU
  rw [ite_eq_right off, instL_surj]

theorem instsOf_of_gtOkB {R : InputRead} {gt : List Inst} (h : gtOkB R.program gt gt = true) :
    InstsOf R gt gt := fun i hi => by
  have := instances_ok_mem (instances_ok_of_gtOkB h) i hi
  cases i with
  | Instance => exact this
  | Interp =>
    have h := List.all_eq_true.mp h _ hi
    cases h

theorem lamGtU_ok [ByResults] (R : InputRead) (b : Expr) : InstsOf R (lamGtU R b) (lamGtU R b) := by
  unfold lamGtU
  split
  · unfold lamGt
    dsimp only
    split
    · next h => exact instsOf_of_gtOkB h
    · exact fun _ h => by cases h
  · exact gtOfU_insts R b

/-- Instances that a checker reads make, with those of the interpretations, a list that `instances-ok`
accepts, in which they have the same types. A model whose interpretations are of the types of their
functions has it (`instsOf_ok`). -/
def InstsExt (R : InputRead) : Prop :=
  ∀ gt, InstsOf R gt gt →
    ∃ gt', instances_ok R.program gt' gt' = true ∧ InstAgree (instL gt) (instL gt')

/-- An expression that type checks with the instances of `lamGtU` does so with instances that
`instances-ok` accepts, which are those of `lamGt` where the classes go by results. They extend the others. -/
theorem lamGtU_ext [ByResults] {R : InputRead} (hX : InstsExt R) (b : Expr) :
    ∃ gt, instances_ok R.program gt gt = true ∧ InstAgree (instL (lamGtU R b)) (instL gt) ∧
      (ByResults.on → gt = lamGt R b) := by
  by_cases on : ByResults.on
  · exact ⟨_, lamGt_ok R b, by rw [lamGtU_of_on on]; exact instAgree_refl _, fun _ => rfl⟩
  · obtain ⟨gt, h1, h2⟩ := hX _ (lamGtU_ok R b)
    exact ⟨gt, h1, h2, fun h => absurd h on⟩

theorem tcE_lamGtU [ByResults] {R : InputRead} (hX : InstsExt R) {b e : Expr}
    {cs : List Constructor} {ss : List ADTSort} {σ Γ : List (Id × Ty)} {T : Ty}
    (h : tcE cs ss (instL (lamGtU R b)) σ Γ e = some T) :
    ∃ gt, instances_ok R.program gt gt = true ∧ tcE cs ss (instL gt) σ Γ e = some T ∧
      (ByResults.on → gt = lamGt R b) :=
  let ⟨gt, h1, h2, h3⟩ := lamGtU_ext hX b
  ⟨gt, h1, tcE_mono h2 _ _ _ h, h3⟩

/-- The expression `e`, a lambda or lets around one, names only variables of `Γ`, and it type
checks at `T` without refinements, with the instances of the functions that it
calls (`lamGtU`), where the variables of `Γ` have their types, erased, and its lambdas are of
`lamsPure`: its values in environments
of values of the same codes are then function values of `T` of the same code (`let_val`). Where the
classes go by results, it has the same results in environments of values of one class (`sameB`). -/
def lamWfB [ByResults] (R : InputRead) (Γ : List (Id × Ty)) (e : Expr) (T : Ty) : Bool :=
  lamClosedIn (Γ.map Prod.fst) [] e &&
    (!ByResults.on ||
      sameB (defsProg R.funs R.ctors R.sorts) (instL (lamGtU R e)) (ctxL (Γ.map fun p => .Param p.1 (erase p.2))) e) &&
    (match tcE R.ctors R.sorts (instL (lamGtU R e)) []
        (ctxL (Γ.map fun p => .Param p.1 (erase p.2))) e with
    | some U => ebeq U (erase T)
    | none => false) &&
    lamsPure R.ctors R.sorts (instL (lamGtU R e)) []
      (ctxL (Γ.map fun p => .Param p.1 (erase p.2))) (.Lambda [] e)

/-- The instances that the steps of simplifications read are among some that Inox accepts. -/
theorem stepGt_ext {R : InputRead} (hX : InstsExt R) (e : Expr) : GTSub R.program (R.stepGt e) := by
  obtain ⟨gt', h1, h2⟩ := hX _ (gtOfU_insts R e)
  rw [instL_surj] at h2
  exact ⟨_, gtOk_of_instances_ok h1, h2⟩

end Inox.Joined
