/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ExtTy
public import Inox.Joined.ExtTypes
public import Inox.Joined.HasTypeTcv
public import Inox.Joined.OpenTyping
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
# Types at which extensional equality is the equality of classes

At the types of `toldTy`, the semantics gives the type exactly the values of type-checked closures,
functions of any order included where functions are partial (`has_type_told`). At the types of
`extTy`, whose functions have parameters of such types, two values of type-checked closures are
extensionally equal exactly when they are of one class (`ext_iff_csame`, by `extT_of_extTy`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {O : Oracle} {P : Program} [KeepsAdmitted O P] (hO : O.Sound) (hTW : O.TypingWF P)
include hO hTW

/-- The semantics gives the types of `toldTy` exactly the values of type-checked closures, in every
environment. -/
theorem has_type_told {T : Ty} (hT : Told P T) (E : List Binding) (v : Value) :
    O.has_type P (.Env [] E) v T = true ↔ TCV O P T v := by
  simp only [Told, toldTy, Bool.or_eq_true, Bool.and_eq_true] at hT
  rcases hT with h | ⟨hP, h⟩
  · exact has_type_sh_tcv hO hTW h E v
  · exact has_type_kn hO hTW (partFns_iff.1 hP) T h E v

theorem have_types_told {Ts : List Ty} (hT : ∀ T ∈ Ts, Told P T) (E : List Binding)
    (xs : List Value) : O.have_types P (.Env [] E) xs Ts = true ↔ TCVL O P Ts xs := by
  rw [Inox.Lowered.have_types_iff hO hTW, tcvl_iff_forall₂]
  exact forall₂_congr_mem fun v _ T hm => has_type_told hO hTW (hT T hm) E v

theorem argsTold_told {Ts : List Ty} (hT : ∀ T ∈ Ts, Told P T) : ArgsTold (.admitted O P) O P Ts :=
  have_types_told hO hTW hT []

omit hO hTW in
theorem told_erase {T : Ty} (h : Told P T) : erase T = T := by
  simp only [Told, toldTy, Bool.or_eq_true, Bool.and_eq_true] at h
  exact h.elim sh_erase fun h => knTy_erase T h.2

omit hO hTW in
/-- Where functions are total, the types of `toldTy` are those of `shTy`. -/
theorem told_sh {T : Ty} (h : Told P T) (hP : partFns P = false) : Sh P T := by
  simpa [Told, toldTy, hP] using h

/-- The types of `extTy` are those of `ext_iff_csame`. -/
theorem extT_of_extTy : ∀ {T : Ty}, extTy P T = true → ExtT O P T
  | .FunctionType Ts U, h => by
    simp only [extTy, extTyOf, Bool.and_eq_true, List.all_eq_true] at h
    exact .fn (argsTold_told hO hTW h.1) (extT_of_extTy h.2)
  | .TupleType Ts, h => by
    simp only [extTy, extTyOf, extTysOf_iff] at h
    exact .tuple fun T hT =>
      have := List.sizeOf_lt_of_mem hT
      extT_of_extTy (h T hT)
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .SetType _, h | .BagType _, h
  | .MapType _ _, h | .ADTType _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h | .RefinementType _ _ _, h =>
    .fo (by simpa only [extTy, extTyOf] using h)

/-! ## The types whose values of one class are extensionally equal -/

/-- Types whose values, as Inox types them, are values of type-checked closures: those of `toldTy`, and
types without refinements of `HasTyOk`, such as types of functions, where functions are total too,
whose data types have the typing of their equalities (`eqCovB`). -/
def inTy (P : Program) (T : Ty) : Bool :=
  toldTy (partFns P) (pCs P) (pSs P) T ||
    hasTyFieldsB P && HasTyOk (pSs P) T && eqCovB P T && tyBeq (erase T) T

mutual
/-- As `extTy`, of function types whose parameters are of `inTy`: values of one class at such a type are
extensionally equal. Those that aren't are lowered to distinct integers. -/
def extIn (P : Program) : Ty → Bool
  | .FunctionType Ts U => Ts.all (inTy P) && extIn P U
  | .TupleType Ts => extIns P Ts
  | T => foTy (pSs P) (foSorts (pCs P) (pSs P)) T
/-- `extIn` of each type. -/
def extIns (P : Program) : List Ty → Bool
  | [] => true
  | T :: Ts => extIn P T && extIns P Ts
end

omit hO hTW [KeepsAdmitted O P] in
theorem extIns_iff {P : Program} : ∀ {Ts : List Ty}, extIns P Ts = true ↔ ∀ T ∈ Ts, extIn P T = true
  | [] => by simp [extIns]
  | T :: Ts => by simp [extIns, extIns_iff (Ts := Ts)]

omit hO hTW [KeepsAdmitted O P] in
mutual
/-- The types of `extIn` don't depend on the interpretations of the program. -/
theorem extIn_interps {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is is' : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes} : ∀ T : Ty,
    extIn (.Program fs cs ss is fe ft) T = extIn (.Program fs cs ss is' fe ft) T
  | .FunctionType Ts U => by simp only [extIn, extIn_interps (is' := is') U]; rfl
  | .TupleType Ts => by simp only [extIn, extIns_interps (is' := is') Ts]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType
  | .StringType | .BVType _ _ | .FPType _ _ | .RoundingModeType
  | .TypeParameter _ | .SetType _ | .BagType _ | .MapType _ _ | .ADTType _ _ | .RefinementType _ _ _
  | .PiType _ _ | .SigmaType _ _ | .PropType => rfl
/-- `extIn_interps` of each type. -/
theorem extIns_interps {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is is' : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes} : ∀ Ts : List Ty,
    extIns (.Program fs cs ss is fe ft) Ts = extIns (.Program fs cs ss is' fe ft) Ts
  | [] => rfl
  | T :: Ts => by simp only [extIns, extIn_interps (is' := is') T, extIns_interps (is' := is') Ts]
end

omit hO hTW [KeepsAdmitted O P] in
theorem inTy_told {P : Program} {T : Ty} (h : Told P T) : inTy P T = true := by
  simp only [inTy, Bool.or_eq_true]; exact .inl h

omit hO hTW [KeepsAdmitted O P] in
theorem inTy_erase {T : Ty} (h : inTy P T = true) : erase T = T := by
  simp only [inTy, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact told_erase h
  · exact tyBeq_eq _ _ h.2

/-- What Inox gives a type of `inTy` is a value of type-checked closures. -/
theorem tcv_of_inTy {T : Ty} (hT : inTy P T = true) {E : List Binding} {v : Value}
    (h : O.has_type P (.Env [] E) v T = true) : TCV O P T v := by
  have he := inTy_erase hT
  simp only [inTy, Bool.or_eq_true, Bool.and_eq_true] at hT
  rcases hT with hT | hT
  · exact (has_type_told hO hTW hT E v).1 h
  · exact he ▸ tcv_of_has_type_nil hO hTW (hasTyFieldsB_ok hT.1.1.1) hT.1.1.2
      (by rw [he]; exact eqCovB_ok hT.1.2) h

theorem tcvl_of_inTy {Ts : List Ty} (hT : ∀ T ∈ Ts, inTy P T = true) {E : List Binding}
    {xs : List Value} (h : O.have_types P (.Env [] E) xs Ts = true) : TCVL O P Ts xs := by
  rw [Inox.Lowered.have_types_iff hO hTW] at h
  rw [tcvl_iff_forall₂]
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    exact .cons (tcv_of_inTy hO hTW (hT _ (.head _)) h) (ih fun T h => hT T (.tail _ h))

theorem argsIn_of {Ts : List Ty} (hT : ∀ T ∈ Ts, inTy P T = true) : ArgsIn O P Ts :=
  fun _ => tcvl_of_inTy hO hTW hT

omit [KeepsAdmitted O P] in
/-- What the semantics gives a type of `inTy` in one environment, it gives it in every other. -/
theorem have_types_inTy {Ts : List Ty} (hT : ∀ T ∈ Ts, inTy P T = true) (E E' : List Binding)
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
theorem extIn_of : ∀ {T : Ty}, extIn P T = true → ExtIn O P T
  | .FunctionType Ts U, h => by
    simp only [extIn, Bool.and_eq_true, List.all_eq_true] at h
    exact .fn (argsIn_of hO hTW h.1) (extIn_of h.2)
  | .TupleType Ts, h => by
    simp only [extIn, extIns_iff] at h
    exact .tuple fun T hT =>
      have := List.sizeOf_lt_of_mem hT
      extIn_of (h T hT)
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .SetType _, h | .BagType _, h
  | .MapType _ _, h | .ADTType _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h | .RefinementType _ _ _, h =>
    .fo (by simpa only [extIn] using h)

omit hO hTW [KeepsAdmitted O P] in
theorem extIn_of_extTy : ∀ {T : Ty}, extTy P T = true → extIn P T = true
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
