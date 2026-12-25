/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ExtFo
public import Inox.Joined.HasTypeTcv
public import Inox.Joined.OpenTyping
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
# Types of function values whose values of one class are extensionally equal

At the types of `extIn`, whose functions have parameters of types that Inox gives only values of
type-checked closures (`inTy`), two values of one class are extensionally equal.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {O : Oracle} {P : Program} [KeepsAdmitted O P] (hO : O.Sound) (hTW : O.TypingWF P)
include hO hTW

/-! ## The types whose values of one class are extensionally equal -/

/-- Types whose values, as Inox types them, are values of type-checked closures: those of `toldTy`, and
types without refinements of `HasTyOk`, such as types of functions, where functions are total too. Where
the classes go by results, only the former, whose values are the same as themselves as functions. -/
def inTy [ByResults] (P : Program) (T : Ty) : Bool :=
  toldTy ByResults.looses (partFns P) ByResults.on (pCs P) (pSs P) T ||
    !ByResults.on && (hasTyFieldsB P && HasTyOk (pSs P) T && eqCovB P T && tyBeq (erase T) T)

mutual
/-- As `extTy`, of function types whose parameters are of `inTy`: values of one class at such a type are
extensionally equal. Those that aren't are lowered to distinct integers. -/
def extIn [ByResults] (P : Program) : Ty → Bool
  | .FunctionType Ts U => Ts.all (inTy P) && extIn P U
  | .TupleType Ts => extIns P Ts
  | T => foTy (pSs P) (foSorts (pCs P) (pSs P)) T && foKeys (pCs P) (pSs P) T
/-- `extIn` of each type. -/
def extIns [ByResults] (P : Program) : List Ty → Bool
  | [] => true
  | T :: Ts => extIn P T && extIns P Ts
end

omit hO hTW [KeepsAdmitted O P] in
theorem extIns_iff [ByResults] {P : Program} : ∀ {Ts : List Ty}, extIns P Ts = true ↔ ∀ T ∈ Ts, extIn P T = true
  | [] => by simp [extIns]
  | T :: Ts => by simp [extIns, extIns_iff (Ts := Ts)]

omit hO hTW [KeepsAdmitted O P] in
mutual
/-- The types of `extIn` don't depend on the interpretations of the program. -/
theorem extIn_interps [ByResults] {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is is' : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes} : ∀ T : Ty,
    extIn (.Program fs cs ss is fe ft) T = extIn (.Program fs cs ss is' fe ft) T
  | .FunctionType Ts U => by simp only [extIn, extIn_interps (is' := is') U]; rfl
  | .TupleType Ts => by simp only [extIn, extIns_interps (is' := is') Ts]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType
  | .StringType | .BVType _ _ | .FPType _ _ | .RoundingModeType
  | .TypeParameter _ | .SetType _ | .BagType _ | .MapType _ _ | .ADTType _ _ | .RefinementType _ _ _
  | .PiType _ _ | .SigmaType _ _ | .PropType => rfl
/-- `extIn_interps` of each type. -/
theorem extIns_interps [ByResults] {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is is' : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes} : ∀ Ts : List Ty,
    extIns (.Program fs cs ss is fe ft) Ts = extIns (.Program fs cs ss is' fe ft) Ts
  | [] => rfl
  | T :: Ts => by simp only [extIns, extIn_interps (is' := is') T, extIns_interps (is' := is') Ts]
end

omit hO hTW [KeepsAdmitted O P] in
theorem inTy_told [ByResults] {P : Program} {T : Ty} (h : ToldR P T) : inTy P T = true := by
  simp only [inTy, Bool.or_eq_true]; exact .inl h

omit hO hTW [KeepsAdmitted O P] in
theorem inTy_erase [ByResults] {T : Ty} (h : inTy P T = true) : erase T = T := by
  simp only [inTy, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact toldR_erase h
  · exact tyBeq_eq _ _ h.2.2

/-- What Inox gives a type of `inTy` is a value that the classes speak of. -/
theorem val_of_inTy [ByResults] (hR : ByResults.on → ResTold O P) {T : Ty} (hT : inTy P T = true)
    {E : List Binding} {v : Value} (h : O.has_type P (.Env [] E) v T = true) : CVal O P T v := by
  have he := inTy_erase hT
  simp only [inTy, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hT
  rcases hT with hT | ⟨off, hT⟩
  · exact (has_type_toldR hO hTW hR hT E v).1 h
  · exact ⟨he ▸ tcv_of_has_type_nil hO hTW (hasTyFieldsB_ok hT.1.1.1) hT.1.1.2
      (by rw [he]; exact eqCovB_ok hT.1.2) h, fun on => by
      rw [off] at on; cases on⟩

theorem vals_of_inTy [ByResults] (hR : ByResults.on → ResTold O P) {Ts : List Ty}
    (hT : ∀ T ∈ Ts, inTy P T = true) {E : List Binding}
    {xs : List Value} (h : O.have_types P (.Env [] E) xs Ts = true) : CVals O P Ts xs := by
  rw [Inox.Lowered.have_types_iff hO hTW] at h
  rw [vals_iff_forall₂]
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    exact .cons (val_of_inTy hO hTW hR (hT _ (.head _)) h) (ih fun T h => hT T (.tail _ h))

theorem argsIn_of [ByResults] (hR : ByResults.on → ResTold O P) {Ts : List Ty}
    (hT : ∀ T ∈ Ts, inTy P T = true) : ArgsIn O P Ts :=
  fun _ => vals_of_inTy hO hTW hR hT

omit [KeepsAdmitted O P] in
/-- What the semantics gives a type of `inTy` in one environment, it gives it in every other. -/
theorem have_types_inTy [ByResults] {Ts : List Ty} (hT : ∀ T ∈ Ts, inTy P T = true) (E E' : List Binding)
    {xs : List Value} (h : O.have_types P (.Env [] E) xs Ts = true) :
    List.Forall₂ (fun x T => O.has_type P (.Env [] E') x T = true) xs Ts := by
  rw [Inox.Lowered.have_types_iff hO hTW] at h
  induction h with
  | nil => exact .nil
  | @cons v T _ _ h _ ih =>
    refine .cons ?_ (ih fun T h => hT T (.tail _ h))
    have := hTW.respecting _ _ (sq_erased (P := P) (inTy_erase (hT T (.head _))) E' E v)
    simp only [Oracle.answer] at this
    rw [this]; exact h

/-- The types of `extIn` are those of `ext_of_csame`. -/
theorem extIn_of [ByResults] (hR : ByResults.on → ResTold O P) : ∀ {T : Ty}, extIn P T = true → ExtIn O P T
  | .FunctionType Ts U, h => by
    simp only [extIn, Bool.and_eq_true, List.all_eq_true] at h
    exact .fn (argsIn_of hO hTW hR h.1) (extIn_of hR h.2)
  | .TupleType Ts, h => by
    simp only [extIn, extIns_iff] at h
    exact .tuple fun T hT =>
      have := List.sizeOf_lt_of_mem hT
      extIn_of hR (h T hT)
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .SetType _, h | .BagType _, h
  | .MapType _ _, h | .ADTType _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h | .RefinementType _ _ _, h => by
    simp only [extIn, Bool.and_eq_true] at h; exact .fo h.1 (FoKeys.of_foKeys h.2)

omit hO hTW [KeepsAdmitted O P] in
theorem extIn_of_extTy [ByResults] : ∀ {T : Ty}, extTy P T = true → extIn P T = true
  | .FunctionType Ts U, h => by
    simp only [extTy, extTyOf, Bool.and_eq_true, List.all_eq_true] at h
    simp only [extIn, Bool.and_eq_true, List.all_eq_true]
    exact ⟨fun T hT => inTy_told (h.1 T hT), extIn_of_extTy h.2⟩
  | .TupleType Ts, h => by
    simp only [extTy, extTyOf, extTysOf_iff] at h
    simp only [extIn, extIns_iff]
    exact fun T hT =>
      have := List.sizeOf_lt_of_mem hT
      extIn_of_extTy (h T hT)
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .SetType _, h | .BagType _, h
  | .MapType _ _, h | .ADTType _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h | .RefinementType _ _ _, h => by simpa only [extTy, extTyOf, extIn] using h

end Inox.Joined
