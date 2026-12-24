/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.DeclaredErase
public import Inox.LocalTyping
public import Inox.Joined.ClassLower
public import Inox.Joined.DfltFns
public import Inox.Joined.Down
public import Inox.Joined.LamsPure
public import Inox.Joined.ScopedTyping
public import Inox.Joined.TypedClosures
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
# The function values that integers stand for

The query quantifies over the integers where the input quantifies over function values, but not
every integer is the code of a function value of a type. An integer that is the code of none stands
for a default function value of the type (`dfltV`), whose body is a literal, so that every integer
stands for a function value of the type (`codeOf_total`), and for those of one class only
(`codeOf_uniq`).
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false
open Inox.Semantics Inox.Bridge Inox.Classes

theorem param_types_dflt (Ts : List Ty) : param_types (Ts.map (.Param "$x")) = Ts := by
  induction Ts with
  | nil => rfl
  | cons T Ts ih => simp only [List.map_cons, param_types, ih]

mutual
theorem dfltE_tc {cs : List Constructor} {ss : List ADTSort}
    {GT : List (Callee × List Ty × List Ty × Ty)} :
    ∀ {T : Ty} {e : Expr} {Γ : List (Id × Ty)}, dfltE (dfltTys cs ss) T = some e →
      tcE cs ss GT [] Γ e = some (erase T)
  | .IntegerType, _, _, h | .BooleanType, _, _, h | .UnitType, _, _, h | .RealType, _, _, h => by
    simp only [dfltE, Option.some.injEq] at h; subst h; simp [tcE, erase]
  | .StringType, _, _, h => by
    simp only [dfltE, Option.some.injEq] at h; subst h; simp [tcE, erase, value_in_range, valid_chars]
  | .SetType T, _, _, h => by
    simp only [dfltE, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨-, rfl⟩ := h
    have := esubst_nil (erase T)
    simp only [List.lookup_nil] at this
    simp [tcE, tcL, erase, this, erase_erase]
  | .BagType T, _, _, h => by
    simp only [dfltE] at h
    split at h
    · next hE =>
      cases h
      simp only [dfltTys, Bool.and_eq_true] at hE
      have := esubst_nil (erase T)
      simp only [List.lookup_nil] at this
      simp [tcE, tcP, erase, this, erase_erase, hE.2]
    · cases h
  | .TupleType Ts, _, _, h => by
    simp only [dfltE, Option.map_eq_some_iff] at h
    obtain ⟨es, h, rfl⟩ := h
    simp [tcE, erase, dfltEs_tc h]
  | .FunctionType Ts U, _, _, h => by
    simp only [dfltE, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
    obtain ⟨-, b, h, rfl⟩ := h
    simp only [tcE, erase, dfltE_tc h, Option.map_some, param_types_dflt]
    rw [esubsts_nil (erase_all Ts), erase_all_erase_all]
  | .CharType, _, _, h | .BVType _ _, _, _, h | .FPType _ _, _, _, h | .RoundingModeType, _, _, h
  | .TypeParameter _, _, _, h | .MapType _ _, _, _, h | .ADTType _ _, _, _, h
  | .RefinementType _ _ _, _, _, h | .PropType, _, _, h | .PiType _ _, _, _, h
  | .SigmaType _ _, _, _, h => by simp [dfltE] at h
theorem dfltEs_tc {cs : List Constructor} {ss : List ADTSort}
    {GT : List (Callee × List Ty × List Ty × Ty)} :
    ∀ {Ts : List Ty} {es : List Expr} {Γ : List (Id × Ty)}, dfltEs (dfltTys cs ss) Ts = some es →
      tcL cs ss GT [] Γ es = some (erase_all Ts)
  | [], _, _, h => by simp only [dfltEs, Option.some.injEq] at h; subst h; simp [tcL, erase_all]
  | T :: Ts, _, _, h => by
    simp only [dfltEs] at h
    split at h
    · next e es he hes =>
      cases h
      simp [tcL, erase_all, dfltE_tc he, dfltEs_tc hes]
    · cases h
end

mutual
/-- The default expression of a type is pure. -/
theorem dfltE_pure {cs : List Constructor} {ss : List ADTSort} :
    ∀ {T : Ty} {e : Expr}, dfltE (dfltTys cs ss) T = some e → pure_expr ss e = true
  | .IntegerType, _, h | .BooleanType, _, h | .UnitType, _, h | .RealType, _, h
  | .StringType, _, h => by
    simp only [dfltE, Option.some.injEq] at h; subst h; simp [pure_expr]
  | .SetType T, _, h => by
    simp only [dfltE, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨hd, rfl⟩ := h
    simpa [pure_expr, pure_exprs, dfltTys] using declared_erase _ _ hd
  | .BagType T, _, h => by
    simp only [dfltE, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨hd, rfl⟩ := h
    simp only [dfltTys, Bool.and_eq_true] at hd
    simpa [pure_expr, pure_entries] using declared_erase _ _ hd.1
  | .TupleType Ts, _, h => by
    simp only [dfltE, Option.map_eq_some_iff] at h
    obtain ⟨es, h, rfl⟩ := h
    simpa only [pure_expr] using dfltEs_pure h
  | .FunctionType Ts U, _, h => by
    simp only [dfltE, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
    obtain ⟨hd, b, h, rfl⟩ := h
    simp only [pure_expr, dfltE_pure h, Bool.and_true]
    clear h
    induction Ts with
    | nil => rfl
    | cons T Ts ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hd
      simp only [erase_all, List.map_cons, declared_params, ih hd.2, Bool.and_true]
      exact declared_erase _ _ hd.1
  | .CharType, _, h | .BVType _ _, _, h | .FPType _ _, _, h | .RoundingModeType, _, h
  | .TypeParameter _, _, h | .MapType _ _, _, h | .ADTType _ _, _, h
  | .RefinementType _ _ _, _, h | .PropType, _, h | .PiType _ _, _, h
  | .SigmaType _ _, _, h => by simp [dfltE] at h
/-- `dfltE_pure` of each type. -/
theorem dfltEs_pure {cs : List Constructor} {ss : List ADTSort} :
    ∀ {Ts : List Ty} {es : List Expr}, dfltEs (dfltTys cs ss) Ts = some es →
      pure_exprs ss es = true
  | [], _, h => by simp only [dfltEs, Option.some.injEq] at h; subst h; rfl
  | T :: Ts, _, h => by
    simp only [dfltEs] at h
    split at h
    · next e es he hes =>
      cases h
      simp [pure_exprs, dfltE_pure he, dfltEs_pure hes]
    · cases h
end

mutual
/-- The default expression of a type reads no variable. -/
theorem dfltE_closed {E : DfltTys} {x : Id} :
    ∀ {T : Ty} {e : Expr}, dfltE E T = some e → occurs_free x e = false
  | .IntegerType, _, h | .BooleanType, _, h | .UnitType, _, h | .RealType, _, h
  | .StringType, _, h => by
    simp only [dfltE, Option.some.injEq] at h; subst h; simp [occurs_free]
  | .SetType T, _, h | .BagType T, _, h => by
    simp only [dfltE, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simp [occurs_free, occurs_free_exprs, occurs_free_entries, Inox.Local.fv_erase]
  | .TupleType Ts, _, h => by
    simp only [dfltE, Option.map_eq_some_iff] at h
    obtain ⟨es, h, rfl⟩ := h
    simpa only [occurs_free] using dfltEs_closed h
  | .FunctionType Ts U, _, h => by
    simp only [dfltE, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
    obtain ⟨-, b, h, rfl⟩ := h
    have : ∀ Ts : List Ty, occurs_free_params x ((erase_all Ts).map (.Param "$x")) = false := fun Ts => by
      induction Ts with
      | nil => rfl
      | cons T Ts ih => simp [erase_all, occurs_free_params, Inox.Local.fv_erase, ih]
    simp [occurs_free, dfltE_closed (x := x) h, this]
  | .CharType, _, h | .BVType _ _, _, h | .FPType _ _, _, h | .RoundingModeType, _, h
  | .TypeParameter _, _, h | .MapType _ _, _, h | .ADTType _ _, _, h
  | .RefinementType _ _ _, _, h | .PropType, _, h | .PiType _ _, _, h
  | .SigmaType _ _, _, h => by simp [dfltE] at h
/-- `dfltE_closed` of each type. -/
theorem dfltEs_closed {E : DfltTys} {x : Id} :
    ∀ {Ts : List Ty} {es : List Expr}, dfltEs E Ts = some es → occurs_free_exprs x es = false
  | [], _, h => by simp only [dfltEs, Option.some.injEq] at h; subst h; simp [occurs_free_exprs]
  | T :: Ts, _, h => by
    simp only [dfltEs] at h
    split at h
    · next e es he hes =>
      cases h
      simp [occurs_free_exprs, dfltE_closed (x := x) he, dfltEs_closed (x := x) hes]
    · cases h
end

/-- A function value of a type of functions that has a default one, whose applications get stuck. -/
def stuckV (E : DfltTys) : Ty → Value
  | .FunctionType Ts U => match dfltE E U with
    | some b => .ClosureV (Ts.map (.Param "$x")) (.Assume (.BooleanLiteral false) b) (.Env [] [])
    | none => .UnitV
  | _ => .UnitV

variable {O : Oracle} {P : Program} {cd : Ty → Value → Int}

/-- No application of `stuckV` has a value. -/
theorem stuckV_apply (T : Ty) (n : Int) (xs : List Value) (r : Value) :
    apply O P true n (stuckV (compP P) T) xs ≠ .Ok r := by
  intro h
  unfold stuckV at h
  split at h
  · split at h
    · rw [apply] at h
      split at h
      · cases h
      · split at h
        · simp [eval, eval_bool] at h
        · cases h
        · cases h
    · simp [apply] at h
  · simp [apply] at h


/-- A closure of a pure body that captures nothing is of the type that its body has, and one that the
semantics admits. -/
theorem clo_tcv [KeepsAdmitted O P] (hO : O.Sound) {ps : List Param} {b : Expr} {U : Ty}
    (hb : ∀ Γ, tcE (pCs P) (pSs P) [] [] Γ b = some (erase U)) (hp : pure_expr (pSs P) b = true)
    (hc : ∀ x, occurs_free x b = false) :
    TCV O P (.FunctionType (erase_all (param_types ps)) (erase U))
      (.ClosureV ps b (.Env [] [])) := by
  have had := admissible_of_clo (KeepsAdmitted.distinct (O := O) (P := P)) hO.toSoundRest (Γ := [])
    (vs := []) gtOk_nil (hb ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => List.lookup x []))) ++ [])) tyAgree_nil hp
    (reads_declared_of_closed hc ps) (fun x _ => by simp [ibVarTy, lookup_var]) (by simp [ibVarTy]) (fun x T a hx => by simp [ibVarTy] at hx)
  have hA := KeepsAdmitted.checked (O := O) (P := P) _ _
    (by simp only [erase, erase_erase, erase_all_erase_all]) had
  have := TCVA.clo (A := .admitted O P) (P := P) (ps := ps) (b := b) (tys := []) (vs := [])
    (hA := ⟨hA⟩) [] gtOk_nil [] [] (hb _) (fun x _ => by simp [ibVarTy, lookup_var])
    (fun x T a hx => by simp [ibVarTy] at hx) tyAgree_nil (.inr (ctxDecl_of_mem (by simp)))
  simpa only [esubsts_nil, erase, erase_erase] using this

/-- The default function value of a type is of the erased type. -/
theorem dfltV_tcv [KeepsAdmitted O P] (hO : O.Sound) {T : Ty} {v : Value}
    (h : dfltV (compP P) T = some v) : TCV O P (erase T) v := by
  cases T <;> simp only [dfltV, reduceCtorEq] at h
  case FunctionType Ts U =>
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  simpa only [param_types_dflt, erase] using
    clo_tcv (O := O) hO (ps := Ts.map (.Param "$x")) (fun _ => dfltE_tc hb) (dfltE_pure hb)
      (fun _ => dfltE_closed hb)

theorem stuckV_tcv [KeepsAdmitted O P] (hO : O.Sound) {T : Ty} {v : Value}
    (h : dfltV (compP P) T = some v) : TCV O P (erase T) (stuckV (compP P) T) := by
  cases T <;> simp only [dfltV, reduceCtorEq] at h
  case FunctionType Ts U =>
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [stuckV, hb]
  simpa only [param_types_dflt, erase] using
    clo_tcv (O := O) hO (ps := Ts.map (.Param "$x")) (b := .Assume (.BooleanLiteral false) b)
      (fun _ => by simp [tcE, isTy, dfltE_tc hb, ebeq]) (by simp [pure_expr, dfltE_pure hb])
      (fun _ => by simp [occurs_free, dfltE_closed hb])

/-- The integer `j` is the code of no function value of the erasure of `T`, which has a default
function value, `v`. -/
def DfltAt (O : Oracle) (P : Program) (cd : Ty → Value → Int) (T : Ty) (v : Value) (j : Int) :
    Prop :=
  dfltV (compP P) (erase T) = some v ∧ ∀ T' w, erase T' = erase T → TCV O P (erase T) w →
    cd T' w ≠ j

/-- The integer `j` stands for the function value `v` at the type `T`: it is its code, or the code of
no function value of the type, and `v` is the default one. -/
def CodeOf (O : Oracle) (P : Program) (cd : Ty → Value → Int) (T : Ty) (v : Value) (j : Int) :
    Prop :=
  (∃ T', erase T' = erase T ∧ cd T' v = j) ∨ DfltAt O P cd T v j

/-- `CodeOf`, where an integer that is the code of no function value stands for the default one at the
erased types of `dt` only. -/
def CodeAt (O : Oracle) (P : Program) (cd : Ty → Value → Int) (dt : Ty → Prop) (T : Ty) (v : Value)
    (j : Int) : Prop :=
  (∃ T', erase T' = erase T ∧ cd T' v = j) ∨ dt (erase T) ∧ DfltAt O P cd T v j

theorem CodeAt.codeOf {dt : Ty → Prop} {T : Ty} {v : Value} {j : Int} (h : CodeAt O P cd dt T v j) :
    CodeOf O P cd T v j := h.imp id And.right

theorem codeOf_cd (cd : Ty → Value → Int) (T : Ty) (v : Value) : CodeOf O P cd T v (cd T v) :=
  .inl ⟨T, rfl, rfl⟩

theorem codeOf_erase {T T' : Ty} (h : erase T = erase T') {v : Value} {j : Int}
    (hv : CodeOf O P cd T v j) : CodeOf O P cd T' v j := by
  simpa only [CodeOf, DfltAt, h] using hv

/-- Every integer stands for a function value of a type that has a default one. -/
theorem codeOf_total [KeepsAdmitted O P] (hO : O.Sound) {T : Ty} (h : (dfltV (compP P) (erase T)).isSome = true) (j : Int) :
    ∃ v, CodeOf O P cd T v j ∧ TCV O P (erase T) v := by
  by_cases hj : ∃ T' w, erase T' = erase T ∧ TCV O P (erase T) w ∧ cd T' w = j
  · obtain ⟨T', w, hT, hw, hj⟩ := hj
    exact ⟨w, .inl ⟨T', hT, hj⟩, hw⟩
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
    exact ⟨v, .inr ⟨hv, fun T' w hT hw he => hj ⟨T', w, hT, hw, he⟩⟩,
      by simpa only [erase_erase] using dfltV_tcv (O := O) (P := P) hO hv⟩

/-- An integer stands for the function values of one class of a type. -/
theorem codeOf_uniq (hC : ClassCodes O P cd) {T : Ty} {u w : Value} {j : Int}
    (hu : CodeOf O P cd T u j) (hw : CodeOf O P cd T w j) (tu : TCV O P (erase T) u)
    (tw : TCV O P (erase T) w) : u = w ∨ CSame O P (erase T) u w := by
  rcases hu with ⟨T1, h1, hu⟩ | ⟨hu, nu⟩ <;> rcases hw with ⟨T2, h2, hw⟩ | ⟨hw, nw⟩
  · obtain ⟨-, h⟩ := hC (hu.trans hw.symm)
    rwa [h1] at h
  · exact absurd hu (nw T1 u h1 tu)
  · exact absurd hw (nu T2 w h2 tw)
  · exact .inl (Option.some.inj (hu.symm.trans hw))

/-- `codeOf_uniq`, of one class. -/
theorem codeOf_csame (hC : ClassCodes O P cd) {T : Ty} {u w : Value} {j : Int}
    (hu : CodeOf O P cd T u j) (hw : CodeOf O P cd T w j) (tu : TCV O P (erase T) u)
    (tw : TCV O P (erase T) w) : CSame O P (erase T) u w := by
  rcases codeOf_uniq hC hu hw tu tw with rfl | h
  · exact .step (cstep_self tu)
  · exact h

/-- The function values that each integer stands for, at any type. -/
noncomputable def codesT (O : Oracle) (P : Program) (cd : Ty → Value → Int) : Inox.Lowered.Codes where
  code j := some fun v => ∃ T, CodeOf O P cd T v j

theorem codesT_plain {cd : Ty → Value → Int} : (codesT O P cd).Plain := rfl

theorem codesT_code (cd : Ty → Value → Int) (T : Ty) (v : Value) :
    ∃ B, codesT O P cd (cd T v) = some B ∧ B v :=
  ⟨_, rfl, T, codeOf_cd cd T v⟩

/-- The integer `j` stands for `v`, a function value of the type `T`. -/
def TypedCodeOf (O : Oracle) (P : Program) (cd : Ty → Value → Int) (T : Ty) (v : Value) (j : Int) :
    Prop :=
  CodeOf O P cd T v j ∧ TCV O P (erase T) v

/-- The code of a function value at a type stands for it at each type of the same erasure. -/
theorem typedCodeOf_cd {T T' : Ty} (h : erase T' = erase T) {v : Value}
    (hv : TCV O P (erase T) v) : TypedCodeOf O P cd T v (cd T' v) := ⟨.inl ⟨T', h, rfl⟩, hv⟩

theorem TypedCodeOf.csame (hC : ClassCodes O P cd) {T : Ty} {u w : Value} {j : Int}
    (hu : TypedCodeOf O P cd T u j) (hw : TypedCodeOf O P cd T w j) : CSame O P (erase T) u w :=
  codeOf_csame hC hu.1 hw.1 hu.2 hw.2

theorem trl_of_forall : ∀ {xs : List Value} {Ts : List Ty},
    List.Forall₂ (fun x T => SelfT O P (erase T) x) xs Ts → SelfTs O P (erase_all Ts) xs
  | _, _, .nil => by simp only [erase_all]; exact .nil
  | _, _, .cons h hs => by
    simp only [erase_all]; exact .cons h (trl_of_forall hs)

/-- No function value that the code of `stuckV` stands for has a value when applied: the default one
isn't among them. -/
theorem typedCodeOf_stuckV [KeepsAdmitted O P] (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P')
    (hC : ClassCodes O P cd) {T T0 : Ty} (h0 : erase T0 = erase T) {Ts : List Ty} {U : Ty}
    (hT : erase T = .FunctionType Ts U) {w : Value}
    (hw : TypedCodeOf O P cd T w (cd T0 (stuckV (compP P) (erase T0)))) {xs : List Value}
    (hxs : SelfTs O P Ts xs) (n : Int) (r : Value) : apply O P true n w xs ≠ .Ok r := by
  intro ha
  obtain ⟨⟨T1, h1, h⟩ | ⟨hd, hn⟩, -⟩ := hw
  · obtain ⟨-, rfl | hc⟩ := hC h
    · exact stuckV_apply _ _ _ _ ha
    · rw [h1, hT] at hc
      obtain ⟨m, b, hb, -⟩ := (csame_apply_fun hO hTW hxs hc).1 n r ha
      exact stuckV_apply _ _ _ _ hb
  · refine hn T0 _ h0 ?_ rfl
    rw [h0]
    simpa only [erase_erase] using stuckV_tcv (O := O) (P := P) hO hd

open Classical in
/-- A function value of the type `T` that `j` stands for, where there is one. -/
noncomputable def decodeT (O : Oracle) (P : Program) (cd : Ty → Value → Int) (T : Ty) (j : Int) :
    Value :=
  if h : ∃ v, TypedCodeOf O P cd T v j then h.choose else .IntV j

theorem decodeT_spec {T : Ty} {v : Value} {j : Int} (hv : TypedCodeOf O P cd T v j) :
    TypedCodeOf O P cd T (decodeT O P cd T j) j := by
  have h : ∃ v, TypedCodeOf O P cd T v j := ⟨v, hv⟩
  simp only [decodeT, dite_eq_left h]
  exact h.choose_spec

/-- The integer of a type, so that every integer is one of a type. -/
def tyInt : Ty → Int
  | .BVType _ n => n
  | _ => 0

open Classical in
/-- Codes at types such that each integer that stands for a function value is its code at some
type. -/
noncomputable def allCd (O : Oracle) (P : Program) (cd : Ty → Value → Int) : Ty → Value → Int :=
  fun T v => if ∃ T', CodeOf O P cd T' v (tyInt T) then tyInt T else cd T v

theorem allCd_of {T : Ty} {v : Value} {j : Int} (h : CodeOf O P cd T v j) :
    allCd O P cd (.BVType true j) v = j := by
  unfold allCd
  exact ite_eq_left ⟨T, h⟩

theorem codesT_all (cd : Ty → Value → Int) (T : Ty) (v : Value) :
    ∃ B, codesT O P cd (allCd O P cd T v) = some B ∧ B v := by
  refine ⟨_, rfl, ?_⟩
  unfold allCd
  split
  · next h => exact h
  · exact ⟨T, codeOf_cd cd T v⟩

mutual
/-- A lowering with codes is one with those of `allCd`. -/
theorem lowOf_all {K : Id → List Ty → Option Id} :
    ∀ {v w : Value}, LowOf cd K v w → LowOf (allCd O P cd) K v w
  | .ClosureV ps b e, _, .clo T => by
    have h := LowOf.clo (cd := allCd O P cd) (K := K) (ps := ps) (b := b) (e := e)
      (.BVType true (cd T (.ClosureV ps b e)))
    rwa [allCd_of (codeOf_cd cd T _)] at h
  | _, _, .tuple h => .tuple (lowOfs_all h)
  | _, _, .adt h => .adt (lowOfs_all h)
  | _, _, .other hc ht ha => by
    rw [lowerV_other (cd' := allCd O P cd .UnitType) hc ht ha]
    exact .other hc ht ha
/-- `lowOf_all`, position by position. -/
theorem lowOfs_all {K : Id → List Ty → Option Id} :
    ∀ {vs ws : List Value}, LowOfs cd K vs ws → LowOfs (allCd O P cd) K vs ws
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (lowOf_all h) (lowOfs_all hs)
end

/-- What holds of the lowerings with the codes of `allCd` holds of those with codes. -/
theorem invLow_of_all {Pin Pout : Program} {K : Id → List Ty → Option Id} {I : Id → Option Id}
    (h : InvLow (allCd O P cd) O Pin Pout K I) : InvLow cd O Pin Pout K I :=
  fun s g hg T E w hw hr w' hw' => h s g hg T E w hw hr w' (lowOf_all hw')

end Inox.Joined
