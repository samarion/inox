/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Truth
import Inox.ExprEqRefl
import Inox.Joined.LinkRich
import Inox.Joined.LowTyped
import Inox.Joined.ArgLow
import Inox.Bridge.Complete
import Inox.Joined.ChainLower
import Inox.Joined.ClassLower
import Inox.Joined.SameTrV
import Inox.Joined.ClassExt
import Inox.Joined.DiffInput
import Inox.Joined.Down
import Inox.Joined.Fails
import Inox.Joined.ForallData
import Inox.Joined.ForallRef
import Inox.Lowered.CapInj
import Inox.Lowered.ConjunctsSound
import Inox.Lowered.SplitSound
import Inox.Joined.InvLow
import Inox.Joined.Held
import Inox.Joined.Mk
import Inox.Joined.LamRen
import Inox.Joined.PathTy
import Inox.Joined.InBs
import Inox.Joined.LetVals
import Inox.Joined.ScopedTyping
import Inox.Joined.IbValues
import Inox.Joined.Admissible
import Inox.Joined.LamTCongr
import Inox.Joined.LamInstances
import Inox.Joined.LamHasType
import Inox.Joined.FnArgs
import Inox.Joined.FnTyErase
import Inox.Joined.FnClo
import Inox.Joined.PropCodes
import Inox.Joined.TypingGraphTy
import Inox.Joined.QueryGuards
import Inox.Joined.ForallTyped
import Inox.Joined.SetGuard
import Inox.Joined.ElemGuard
import Inox.Joined.TupleGuard
import Inox.Reached.Sound
import Inox.Rules.TypingFacts
import Inox.TypedTerms.Linked
import Inox.TypedTerms.Compared
import Inox.TypedTerms.PredLinked
import Inox.TypedTerms.Build
import Inox.Bridge.Complete
import Inox.Joined.FalseSound
import Inox.Joined.WitVals
import Inox.Joined.PiDepSound
import Inox.Joined.WitFns
import Inox.Joined.SameTrV
import Inox.Joined.TupleSel
import Inox.Joined.TypeOfBridge
import Inox.Joined.ExtKinds
import Inox.Joined.WitLink
import Inox.Joined.KindClasses
import Inox.Joined.LamSim
import Inox.Joined.DefCodes

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (Fact Step stepsApply stepsApply_refines Refines primValue OfTy OfTys
  substParams substTy substTys lookup_ctor_mem)
open Inox.Input (sectionOf Table Ctx funsOf readExpr)
open Inox.Encoded (FunIn IsPrim)

variable {fe : FunctionEquality} {cd : Ty → Value → Int} {D : List Data}
/-- The bindings of the variables `xs` to the values `ws`, in order. -/
def zipB (xs : List Id) (ws : List Value) : List Binding :=
  (xs.zip ws).map fun (x, w) => .Binding x w

/-- The environment that the closures of the lambda of the parameters `ps` and the body `b` of
the link capture, where its variables `xs` have the values `ws`: the bindings of its free
variables, in the order of their names (`capture`). -/
def capEnv (ps : List Param) (b : Expr) (xs : List Id) (ws : List Value) : List Binding :=
  sort_bindings (trim_vars (.Lambda ps b) [] (zipB xs ws))

open Classical in
/-- A value of the code `j`, where there is one. -/
noncomputable def decode (cd : Value → Int) (j : Int) : Value :=
  if h : ∃ v, cd v = j then Classical.choose h else .IntV j

/-- The type at which the codes of the function values that the dispatcher `g` applies are
taken: the type of its function values. -/
def Link.dTy (L : Link) (R : InputRead) (g : Id) : Ty := (L.appTy R g).getD .UnitType

open Classical in
/-- The codes of the link: a dispatcher `h` takes the codes of function values made at a type
with the erasure of its type (`dTy`), and, where the query quantifies over function values of this
type (`Link.qf`), the integers that stand for the default one (`DfltAt`). -/
noncomputable def linkCT (O : Oracle) (cd : Ty → Value → Int) (R : InputRead) (L : Link) :
    DCodes where
  ct h j v := decide ((∃ T, erase T = erase (L.dTy R h) ∧ cd T v = j) ∨
    L.qfTy (erase (L.dTy R h)) = true ∧ DfltAt O R.program cd (L.dTy R h) v j)
  wk := L.wkeys R

theorem linkCT_ct {O : Oracle} {cd : Ty → Value → Int} {R : InputRead} {L : Link} {h : Id} {T : Ty}
    (hT : erase T = erase (L.dTy R h)) (v : Value) : (linkCT O cd R L).ct h (cd T v) v = true := by
  simp only [linkCT, decide_eq_true_eq]
  exact .inl ⟨T, hT, rfl⟩

/-- A code that a dispatcher takes for a function value stands for it at its type. -/
theorem linkCT_ct_inv {O : Oracle} {cd : Ty → Value → Int} {R : InputRead} {L : Link} {h : Id}
    {j : Int} {v : Value} (hj : (linkCT O cd R L).ct h j v = true) :
    CodeOf O R.program cd (L.dTy R h) v j := by
  simp only [linkCT, decide_eq_true_eq] at hj
  exact hj.imp id And.right

/-- The integer `j` stands for the function value `v` at the type `T` in the link: it is its code, or,
where the query quantifies over the function values of `T` (`Link.qf`), one that stands for the
default one. -/
def Link.StandsFor (L : Link) (O : Oracle) (cd : Ty → Value → Int) (R : InputRead) (T : Ty)
    (v : Value) (j : Int) : Prop :=
  (∃ T', erase T' = erase T ∧ cd T' v = j) ∨ L.qfTy (erase T) = true ∧ DfltAt O R.program cd T v j

theorem standsFor_erase {O : Oracle} {cd : Ty → Value → Int} {R : InputRead} {L : Link} {T T' : Ty}
    (h : erase T = erase T') {v : Value} {j : Int} (hv : L.StandsFor O cd R T v j) :
    L.StandsFor O cd R T' v j := by
  simpa only [Link.StandsFor, DfltAt, h] using hv

open Classical in
/-- The codes at which the typing symbol of the type `T` reads function values: those that stand for
a function value at `T`, where a dispatcher applies the codes of the function values of `T`, and all
those of `C` where there is none. An integer may be the code of a function value of `T` at another
type, such as that of one with no value at any argument, that the dispatcher of `T` doesn't apply as
this function value. -/
noncomputable def Link.fnCodes (L : Link) (O : Oracle) (cd : Ty → Value → Int) (R : InputRead)
    (C : Codes) (T : Ty) : Codes :=
  if (fnTyGraph (L.cg R) T).isSome then fun j => some fun v => L.StandsFor O cd R T v j else C

theorem fnCodes_none {O : Oracle} {cd : Ty → Value → Int} {R : InputRead} {L : Link} {C : Codes}
    {T : Ty} (h : (fnTyGraph (L.cg R) T).isNone = true) : L.fnCodes O cd R C T = C := by
  unfold Link.fnCodes
  rw [ite_eq_right (by simpa using h)]

theorem fnCodes_le {O : Oracle} {cd : Ty → Value → Int} {R : InputRead} {L : Link} (T : Ty) :
    CodesLe (L.fnCodes O cd R (codesT O R.program cd) T) (codesT O R.program cd) := by
  unfold Link.fnCodes
  split
  · intro j B v h hb
    cases h
    exact ⟨_, rfl, T, hb.imp id And.right⟩
  · exact codesLe_refl _

theorem fnCodes_code {O : Oracle} {cd : Ty → Value → Int} {R : InputRead} {L : Link}
    {T T' : Ty} (h : erase T' = erase T) (v : Value) :
    ∃ B, L.fnCodes O cd R (codesT O R.program cd) T (cd T' v) = some B ∧ B v := by
  unfold Link.fnCodes
  split
  · exact ⟨_, rfl, .inl ⟨T', h, rfl⟩⟩
  · exact codesT_code cd T' v

/-- The values of a type of function values, possibly refined, are closures of its type without
refinements. -/
theorem has_type_fn_clo {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {vars : List Binding} {T : Ty} {v : Value} (hT : isFnTy T = true)
    (h : O.has_type R.program (.Env [] vars) v T = true) :
    FunPlain O R (baseTy T) v ∧ ∃ ps b e, v = .ClosureV ps b e := by
  have ha : isArrow (baseTy T) = true := by
    have hb := isFnTy_baseTy T
    rw [hT] at hb
    have hs := fnShape_baseTy hT
    revert hb hs
    cases baseTy T <;> simp [isFnTy, isArrow]
  have hp := funPlain_of_has_type hO hTW ha (has_type_base hO hTW T h)
  exact ⟨hp, funPlain_closure hp⟩

/-- A type with a dispatcher of its function values is one of function values. -/
theorem isFnTy_of_graph {R : InputRead} {L : Link} {T : Ty} {g : Id}
    (h : fnTyGraph (L.cg R) T = some g) : isFnTy T = true := by
  obtain ⟨Ts, U, -, he, -⟩ := fnTyGraph_cg h
  cases hf : isFnTy T with
  | true => rfl
  | false =>
    have := isArrow_erase hf
    rw [← he] at this
    simp [erase, isArrow] at this

/-- The typing symbols of the link read the codes of the values of a type `T` at the kinds that
`Link.fnKindOk` accepts for it, which the dispatchers of function values of `T` apply. -/
theorem codesAtTy_link {O : Oracle} (hO : O.Sound) {cd : Ty → Value → Int} {R : InputRead}
    (hTW : O.TypingWF R.program) {L : Link} {K : CMap} :
    CodesAtTy O R.program K (codesT O R.program cd) (linkCT O cd R L)
      (L.fnCodes O cd R (codesT O R.program cd)) (L.fnKindOk R) where
  le := fnCodes_le
  vk := by
    intro T k vars v v' hok ht hv
    cases hg : fnTyGraph (L.cg R) T with
    | none =>
      rw [fnCodes_none (by rw [hg]; rfl)]
      exact vk_all hv
    | some g0 =>
      obtain ⟨-, ps, b, e, rfl⟩ := has_type_fn_clo hO hTW (isFnTy_of_graph hg) ht
      have hC : L.fnCodes O cd R (codesT O R.program cd) T =
          fun j => some fun v => L.StandsFor O cd R T v j := by
        unfold Link.fnCodes
        rw [ite_eq_left (by rw [hg]; rfl)]
      -- a code that a dispatcher of the function values of `T` takes stands for the value at `T`
      have hct : ∀ {g : Id} {j : Int} {B : Value → Prop} {u : Value},
          ((L.appTy R g).any fun T' => tyEq 100 (erase T') (erase T)) = true →
          codesAt (linkCT O cd R L) g (codesT O R.program cd) j = some B → B u →
          L.StandsFor O cd R T u j := by
        intro g j B u ha hj hb
        rw [Option.any_eq_true] at ha
        obtain ⟨T', hT', he⟩ := ha
        have hc : L.StandsFor O cd R (L.dTy R g) u j := by
          simpa only [linkCT, decide_eq_true_eq, Link.StandsFor] using (codesAt_inv hj hb).2
        rw [Link.dTy, hT', Option.getD_some] at hc
        exact standsFor_erase (Inox.Lowered.tyEq_eq _ _ _ he) hc
      rw [hC]
      simp only [Link.fnKindOk, hg, Option.isNone_some, Bool.false_or] at hok
      split at hok
      · next g =>
        obtain ⟨_, _, _, j, B, h, rfl, hj, hb⟩ := vk_code_clo hv
        cases h
        exact vk_code_of (by rw [codesAt_all]) (hct hok hj hb)
      · next g n =>
        obtain ⟨j, qs, hr, rfl, hn, hl⟩ := hv
        refine ⟨j, qs, ?_, rfl, hn, hl⟩
        rw [codesAt_all]
        cases hr with
        | mk hj hb => exact .mk rfl (hct hok hj hb)
      · cases hok

/-- A code that a dispatcher takes for a function value is its code, where the query quantifies over
no function values of the type. -/
theorem linkCT_ct_cd {O : Oracle} {cd : Ty → Value → Int} {R : InputRead} {L : Link} {h : Id}
    {j : Int} {v : Value} (hj : (linkCT O cd R L).ct h j v = true)
    (hq : L.qfTy (erase (L.dTy R h)) = false) :
    ∃ T, erase T = erase (L.dTy R h) ∧ cd T v = j := by
  simp only [linkCT, decide_eq_true_eq, hq, Bool.false_eq_true, false_and, or_false] at hj
  exact hj

/-- A function value of the codes of the link at a dispatcher has a code that stands for it at the
type of the dispatcher. -/
theorem codeOf_codesAt {O : Oracle} {cd : Ty → Value → Int} {R : InputRead} {L : Link} {h : Id}
    {j : Int} {B : Value → Prop} {v : Value}
    (hj : codesAt (linkCT O cd R L) h (codesT O R.program cd) j = some B) (hb : B v) :
    CodeOf O R.program cd (L.dTy R h) v j :=
  linkCT_ct_inv ((codesAt_inv hj hb).2)

/-- The code of a function value at a type of the erasure of that of a dispatcher is one of its
codes. -/
theorem codesAt_cd {O : Oracle} {cd : Ty → Value → Int} {R : InputRead} {L : Link} {h : Id} {T : Ty}
    (hT : erase T = erase (L.dTy R h)) (v : Value) :
    ∃ B, codesAt (linkCT O cd R L) h (codesT O R.program cd) (cd T v) = some B ∧ B v :=
  let ⟨_, hj, hb⟩ := codesT_code cd T v
  codesAt_mk hj hb (linkCT_ct hT v)

theorem erase_all_baseTy : ∀ Ts : List Ty, erase_all (Ts.map baseTy) = erase_all Ts
  | [] => rfl
  | T :: Ts => by
    simp only [List.map_cons, erase_all_cons, erase_all_baseTy Ts, ← erase_baseTy T]

/-- The codes of the function values of the input in the link: the classes of values related
to themselves at the erasure of the type at which they are taken (`chainCodeT`). -/
noncomputable def linkCd (O : Oracle) (P : Program) : Ty → Value → Int :=
  fun T => chainCodeT O P (erase T)

theorem classCd_link {O : Oracle} {P : Program} : ClassCd O P (linkCd O P) := classCd_chain

/-- The type at which the code of the function value of the variable `x` of the input is taken:
that of its dispatcher. -/
def Link.xCodeTy (L : Link) (R : InputRead) (x : Id) : Ty :=
  match L.ψ.lookup x with
  | some g => L.dTy R g
  | none => .UnitType

open Classical in
/-- A value of the kind `k` that is lowered to `v`, and `v` where there is none. -/
noncomputable def decodeK (K : CMap) (C : Codes) (k : LK) (v : Value) : Value :=
  if h : ∃ u, Has K.kinds (fun _ _ => True) k u ∧ VK K C k u v then h.choose else v

/-- The value of the variable `x` that a lambda captures, from the one that the query passes: a
function value of its code, where `capG` reads `x` as one, the value of the type of `Link.lt` that is
lowered to it, or the integer itself. -/
noncomputable def Link.dec (L : Link) (O : Oracle) (cd : Ty → Value → Int) (R : InputRead) (x : Id) :
    Value → Value :=
  match L.capG R x with
  | some g => fun
    | .IntV j => decodeT O R.program cd (L.dTy R g) j
    | .ClosureV _ (.FunctionInvocation _ _ (.IntegerLiteral j :: _)) _ =>
      decodeT O R.program cd (L.dTy R g) j
    | v => v
  | none => match L.lt.lookup x with
    | some T => decodeK (L.sig R).cmap (codesT O R.program cd) (valK L.τ (L.ds R) T)
    | none => id

/-- `Link.dec` of each variable that a lambda captures. -/
noncomputable def Link.decs (L : Link) (O : Oracle) (cd : Ty → Value → Int) (R : InputRead)
    (as : List (Id × Id)) : List (Value → Value) :=
  as.map fun p => L.dec O cd R p.1

/-- The values `ws` of the variables that a lambda captures, as the query passes them, decoded. -/
def decArgs : List (Value → Value) → List Value → List Value
  | f :: fs, w :: ws => f w :: decArgs fs ws
  | _, ws => ws

/-- The type at which the function values of the witness `y` are coded: the type of the
parameter it witnesses (`wkeys`). -/
def Link.witCodeTy (L : Link) (R : InputRead) (y : Id) : Ty :=
  ((L.wkeys R).lookup y).getD .UnitType

/-- The value of a witness of a quantifier of the integers: the witness `AW`, or `0`. -/
noncomputable def awVal (cd : Ty → Value → Int) (R : InputRead) (L : Link) (AW : List (Id × Value))
    (y : Id) : Value :=
  match AW.lookup y with
  | some v => lowerT R.ctors R.sorts cd (L.sig R).ctors (L.witCodeTy R y) v
  | none => .IntV 0

/-- The value of a variable of the query of the type `T` that witnesses nothing: `b` for a Boolean,
and otherwise the default of the type. -/
def dfltW (b : Bool) : Ty → Value
  | .BooleanType => .BoolV b
  | T => dflt T

theorem dfltW_witV0 {b : Bool} {T : Ty} (hk : keptTy T = true) : WitV.WitV0 (dfltW b T) T := by
  cases T <;> first | exact ⟨rfl, rfl⟩ | exact dflt_witV0 hk

/-- The value that the query gives to the variable `p.2` that stands for the variable `p.1` that a
lambda of the link captures, as `queryVal` gives it: the function value of the input, as its code or
as the closure that applies it, for a variable of a function, the value of the variable of the input that `p.2` stands for, and
otherwise the witness, or its default. -/
noncomputable def laVal (cd : Ty → Value → Int) (R : InputRead) (r : TermSteps) (L : Link)
    (bs : List Binding) (AW : List (Id × Value)) (p : Id × Id) : Value :=
  if (L.ψ.lookup p.1).isSome then match lookup_var bs p.1 with
    | .Ok v => L.fnVal p.1 (cd (L.xCodeTy R p.1) v)
    | _ => .IntV 0
  else match L.pre p.2 with
    | some x => match R.vars.lookup x, lookup_var bs x with
      | some T, .Ok v =>
        if isFunArrow T then L.fnVal x (cd (L.xCodeTy R x) v)
        else tdWrap (L.td.lookup p.2) T
          (lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ (L.ds R) T v)
      | _, _ => .UnitV
    | none => match AW.lookup p.2 with
      | some v => lowerT R.ctors R.sorts cd (L.sig R).ctors (L.witCodeTy R p.2) v
      | none => match (L.wkeys R).lookup p.2 with
        | some .IntegerType => .IntV 0
        | some (.TupleType Ts) => dfltT (.TupleType Ts)
        | some T => if (witFnKind (L.wg R) T).isSome then .IntV 0
          else dfltW (!negated (queryOf r.tuples (appIds r) r.query) p.2) T
        | none => .IntV 0

/-- The distinct integers of the set of the variable `x` of the input. -/
def sdInts (bs : List Binding) (x : Id) : List Int :=
  match lookup_var bs x with
  | .Ok (.SetV _ xs) => (xs.filterMap fun | .IntV i => some i | _ => none).dedup
  | _ => []

/-- The first of the integers of the set of the variable of the input that `sd` names the
variable `y` of the query for an element of. -/
def sdElem (L : Link) (bs : List Binding) (y : Id) : Option Value :=
  L.sd.findSome? fun (x, e, _) => if e == y then
    (match sdInts bs x with
      | i :: _ => some (.IntV i)
      | [] => none) else none

/-- The set of the other integers of the set of the variable of the input that `sd` names the
variable `y` of the query for the rest of. -/
def sdRest (L : Link) (bs : List Binding) (y : Id) : Option Value :=
  L.sd.findSome? fun (x, _, rest) => if rest == y then
    (match sdInts bs x with
      | _ :: is => some (.SetV .IntegerType (is.map .IntV))
      | [] => none) else none

theorem sdInts_nodup (bs : List Binding) (x : Id) : (sdInts bs x).Nodup := by
  unfold sdInts
  split
  · exact List.nodup_dedup _
  · exact List.nodup_nil

/-- A set of distinct integers is of the type of sets of integers. -/
theorem has_type_intSet {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    {P : Program} (env : Env) {is : List Int} (hn : is.Nodup) :
    O.has_type P env (.SetV .IntegerType (is.map .IntV)) (.SetType .IntegerType) = true := by
  refine (Inox.Lowered.has_type_set hO hTW).mpr ⟨_, _, rfl, ?_, fun x hx => ?_, 0, ?_⟩
  · rw [hO.resolve]
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    (rw [(hTW.so hO).has_type] <;> (first | twf | rfl))
  · rw [Inox.Bridge.distinct_of_eq hO (κ := fun v => match v with | .IntV i => i | _ => 0)
      (fun a ha => by obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha; simp [contains_function])
      fun a ha b hb => ?_]
    · simpa [List.map_map, Function.comp_def] using hn
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
      rw [hO.value_eq]; simp

theorem sdElem_getD (L : Link) (bs : List Binding) (y : Id) (j : Int) :
    ∃ i, (sdElem L bs y).getD (.IntV j) = .IntV i := by
  cases h : sdElem L bs y with
  | none => exact ⟨j, rfl⟩
  | some v =>
    unfold sdElem at h
    obtain ⟨⟨x, e, rest⟩, -, hf⟩ := List.exists_of_findSome?_eq_some h
    simp only at hf
    split at hf
    · split at hf
      · next i _ _ => cases hf; exact ⟨i, rfl⟩
      · cases hf
    · cases hf

theorem sdRest_getD (L : Link) (bs : List Binding) (y : Id) :
    ∃ is : List Int, is.Nodup ∧
      (sdRest L bs y).getD (.SetV .IntegerType []) = .SetV .IntegerType (is.map .IntV) := by
  cases h : sdRest L bs y with
  | none => exact ⟨[], List.nodup_nil, rfl⟩
  | some v =>
    unfold sdRest at h
    obtain ⟨⟨x, e, rest⟩, -, hf⟩ := List.exists_of_findSome?_eq_some h
    simp only at hf
    split at hf
    · split at hf
      · next is hs =>
        cases hf
        have hn := sdInts_nodup bs x
        rw [hs] at hn
        exact ⟨is, (List.nodup_cons.mp hn).2, rfl⟩
      · cases hf
    · cases hf

/-- Renaming the variable of a predicate of `pShape` of no other variable keeps its value. -/
theorem peval_pRen {y z : Id} {w : Value} : ∀ (p : Expr), pShape p = true →
    (∀ v ∈ pVars p, v = y) → peval z w (pRen y z p) = peval y w p
  | .IntegerLiteral _, _, _ => rfl
  | .BooleanLiteral _, _, _ => rfl
  | .Variable x, _, hv => by
    have hx : x = y := hv x (by simp [pVars])
    subst hx
    simp [pRen, peval]
  | .LessThan a b, hs, hv => by
    simp only [pShape, Bool.and_eq_true] at hs
    simp only [pRen, peval, peval_pRen a hs.1 (fun v h => hv v (by simp [pVars, h])),
      peval_pRen b hs.2 (fun v h => hv v (by simp [pVars, h]))]
  | .GreaterThan a b, hs, hv => by
    simp only [pShape, Bool.and_eq_true] at hs
    simp only [pRen, peval, peval_pRen a hs.1 (fun v h => hv v (by simp [pVars, h])),
      peval_pRen b hs.2 (fun v h => hv v (by simp [pVars, h]))]
  | .LessEquals a b, hs, hv => by
    simp only [pShape, Bool.and_eq_true] at hs
    simp only [pRen, peval, peval_pRen a hs.1 (fun v h => hv v (by simp [pVars, h])),
      peval_pRen b hs.2 (fun v h => hv v (by simp [pVars, h]))]
  | .GreaterEquals a b, hs, hv => by
    simp only [pShape, Bool.and_eq_true] at hs
    simp only [pRen, peval, peval_pRen a hs.1 (fun v h => hv v (by simp [pVars, h])),
      peval_pRen b hs.2 (fun v h => hv v (by simp [pVars, h]))]
  | .Not a, hs, hv => by
    simp only [pShape] at hs
    simp only [pRen, peval, peval_pRen a hs (fun v h => hv v (by simp [pVars, h]))]

theorem erase_resolve_ref {O : Oracle} (hO : O.Sound) (z : Id) (p : Expr) :
    erase (O.resolve [] (.RefinementType z .IntegerType p)) = erase (O.resolve [] .IntegerType) := by
  have h2 : O.resolve [] .IntegerType = .IntegerType := by rw [hO.resolve]
  rw [hO.resolve]
  simp [erase, h2]

/-- The unfolded typing of a set of integers holds where the value of the set is that of its
integers `is0`, and, where they are some, its element and its rest are one of them and the
others, and its body is `true`. -/
theorem setAsm_eval {A : Asm} {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program} {m : Int}
    {bs : List Binding} {q e rest : Id} {B0 B1 Bq : Ty} {b : Expr} {is0 : List Int}
    (hq : lookup_var bs q = .Ok (.SetV Bq (is0.map .IntV)))
    (hne : is0 ≠ [] → ∃ (i0 : Int) (is : List Int), (∀ k, k ∈ is0 ↔ k = i0 ∨ k ∈ is) ∧
      lookup_var bs e = .Ok (.IntV i0) ∧
      lookup_var bs rest = .Ok (.SetV .IntegerType (is.map .IntV)) ∧
      fevalA A G O P m (.Env [] bs) b = .Ok (.BoolV true)) :
    feval_boolA A G O P m (.Env [] bs) (.IfExpr (.Equals (.Variable q) (.FiniteSet [] B0))
      (.BooleanLiteral true) (.Assume (.Equals (.Variable q)
        (.SetUnion (.SetAdd (.FiniteSet [] B1) (.Variable e)) (.Variable rest))) b)) = .Ok true := by
  have hV : ∀ y, fevalA A G O P m (.Env [] bs) (.Variable y) = lookup_var bs y := fun y => by
    rw [fevalA]; rfl
  have hF : ∀ B, fevalA A G O P m (.Env [] bs) (.FiniteSet [] B) =
      .Ok (.SetV (O.resolve [] B) (([] : List Int).map .IntV)) := fun B => by
    rw [fevalA]; simp [feval_listA, set_insert_all, env_types]
  have hEq : ∀ l r a c, fevalA A G O P m (.Env [] bs) l = .Ok a →
      fevalA A G O P m (.Env [] bs) r = .Ok c →
      fevalA A G O P m (.Env [] bs) (.Equals l r) = (match O.value_eq P m a c with
        | .Ok s => .Ok (.BoolV s) | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel) := by
    intro l r a c hl hr
    rw [fevalA, hl, hr]
    rfl
  have hVE : ∀ B B' (xs ys : List Int), O.value_eq P m (.SetV B (xs.map .IntV))
      (.SetV B' (ys.map .IntV)) =
      .Ok (xs.all (fun i => decide (i ∈ ys)) && ys.all (fun i => decide (i ∈ xs))) := by
    intro B B' xs ys
    rw [hO.value_eq]
    dsimp only
    rw [subset_ints hO xs ys, subset_ints hO ys xs]
    cases xs.all (fun i => decide (i ∈ ys)) <;> simp
  have hc0 := hEq _ _ _ _ (by rw [hV]; exact hq) (hF B0)
  rw [hVE] at hc0
  by_cases h0 : is0 = []
  · subst h0
    simp only [List.all_nil, Bool.and_self] at hc0
    rw [feval_boolA, fevalA, feval_boolA, hc0]
    simp [fevalA]
  · obtain ⟨i0, is, hmem, he, hr, hb⟩ := hne h0
    have hf : is0.all (fun i => decide (i ∈ ([] : List Int))) = false := by
      cases is0 with
      | nil => exact absurd rfl h0
      | cons _ _ => simp
    rw [hf, Bool.false_and] at hc0
    obtain ⟨ks, hks, hki⟩ := set_insert_ints hO [] i0
    obtain ⟨ks2, hks2, hki2⟩ := set_insert_all_ints hO ks is
    have hadd : feval_setA A G O P m (.Env [] bs) (.SetAdd (.FiniteSet [] B1) (.Variable e)) =
        .Ok (.SetV (O.resolve [] B1) (ks.map .IntV)) := by
      rw [feval_setA, fevalA, feval_setA, hF, hV, he]
      dsimp only [set_elems]
      rw [hki P m]
      rfl
    have hun : fevalA A G O P m (.Env [] bs)
        (.SetUnion (.SetAdd (.FiniteSet [] B1) (.Variable e)) (.Variable rest)) =
        .Ok (.SetV (O.resolve [] B1) (ks2.map .IntV)) := by
      rw [fevalA, hadd, feval_setA, hV, hr]
      dsimp only [set_elems]
      rw [hki2 P m]
      rfl
    have hc1 := hEq _ _ _ _ (by rw [hV]; exact hq) hun
    have hsub1 : is0.all (fun i => decide (i ∈ ks2)) = true := by
      simp only [List.all_eq_true, decide_eq_true_eq]
      intro k hk
      rw [hks2, hks]
      rcases (hmem k).mp hk with h | h
      · exact .inl (.inl h)
      · exact .inr h
    have hsub2 : ks2.all (fun i => decide (i ∈ is0)) = true := by
      simp only [List.all_eq_true, decide_eq_true_eq]
      intro k hk
      rw [hmem]
      rcases (hks2 k).mp hk with h | h
      · rcases (hks k).mp h with h | h
        · exact .inl h
        · cases h
      · exact .inr h
    rw [hVE, hsub1, hsub2, Bool.and_self] at hc1
    rw [feval_boolA, fevalA, feval_boolA, hc0]
    simp only [Bool.false_eq_true, dite_false]
    rw [fevalA, feval_boolA, hc1]
    simp [hb]

/-- The first of a list that `f` answers, where `f` answers none of those before the first that
`p` holds of. -/
theorem findSome?_of_find? {α β : Type} {p : α → Bool} {f : α → Option β} {a : α} {b : β}
    (hf : ∀ y, p y = false → f y = none) (ha : f a = some b) :
    ∀ {l : List α}, l.find? p = some a → l.findSome? f = some b
  | [], h => by simp at h
  | y :: l, h => by
    by_cases hy : p y = true
    · rw [List.find?_cons_of_pos hy] at h
      cases h
      simp [ha]
    · have hy' : p y = false := by simpa using hy
      rw [List.find?_cons_of_neg (by simpa using hy')] at h
      simp only [List.findSome?_cons, hf y hy']
      exact findSome?_of_find? hf ha h

/-- The element that `sd` names for the variable of a set with members is its first integer. -/
theorem sdElem_some {L : Link} {bs : List Binding} {x e e0 rest : Id} {i0 : Int} {is : List Int}
    (hf : L.sd.find? (·.2.1 == e) = some (x, e0, rest)) (hs : sdInts bs x = i0 :: is) :
    sdElem L bs e = some (.IntV i0) := by
  have he : e0 = e := by simpa using List.find?_some hf
  subst he
  unfold sdElem
  refine findSome?_of_find? (p := (·.2.1 == e0)) ?_ ?_ hf
  · rintro ⟨x', e', r'⟩ h
    simp only [beq_eq_false_iff_ne, ne_eq] at h
    simp [h]
  · simp [hs]

/-- The rest that `sd` names for the variable of a set with members is the set of its other
integers. -/
theorem sdRest_some {L : Link} {bs : List Binding} {x e1 r1 rest : Id} {i0 : Int} {is : List Int}
    (hf : L.sd.find? (·.2.2 == rest) = some (x, e1, r1)) (hs : sdInts bs x = i0 :: is) :
    sdRest L bs rest = some (.SetV .IntegerType (is.map .IntV)) := by
  have hr : r1 = rest := by simpa using List.find?_some hf
  subst hr
  unfold sdRest
  refine findSome?_of_find? (p := (·.2.2 == r1)) ?_ ?_ hf
  · rintro ⟨x', e', r'⟩ h
    simp only [beq_eq_false_iff_ne, ne_eq] at h
    simp [h]
  · simp [hs]

/-- The distinct integers of a set of the input whose values are those integers. -/
theorem sdInts_eq {bs : List Binding} {x : Id} {B : Ty} {is0 : List Int}
    (hv : lookup_var bs x = .Ok (.SetV B (is0.map .IntV))) (hn : is0.Nodup) :
    sdInts bs x = is0 := by
  unfold sdInts
  rw [hv]
  dsimp only
  have h2 : ((is0.map Value.IntV).filterMap fun | .IntV i => some i | _ => none) = is0 := by
    clear hv hn
    induction is0 with
    | nil => rfl
    | cons i is ih => simp only [List.map_cons, List.filterMap_cons, ih]
  rw [h2]
  exact hn.dedup

/-- The elements of a set of integers and those of what it is lowered to are the same
integers. -/
theorem pm_int {K : CMap} {C : Codes} {CT : DCodes} {xs xs' : List Value}
    (h : Pm (fun v v' => VK K C .int v v' CT) xs xs') :
    ∃ is is' : List Int, xs = is.map .IntV ∧ xs' = is'.map .IntV ∧ ∀ k, k ∈ is ↔ k ∈ is' := by
  have key : ∀ {ys : List Value}, (∀ y ∈ ys, ∃ i, y = .IntV i) → ∃ is : List Int, ys = is.map .IntV := by
    intro ys
    induction ys with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons y ys ih =>
      intro h
      obtain ⟨i, rfl⟩ := h y (by simp)
      obtain ⟨is, rfl⟩ := ih fun z hz => h z (by simp [hz])
      exact ⟨i :: is, rfl⟩
  obtain ⟨is, rfl⟩ := key (ys := xs) fun y hy => by
    obtain ⟨_, -, hi, -⟩ := h.1 y hy; exact hi
  obtain ⟨is', rfl⟩ := key (ys := xs') fun y hy => by
    obtain ⟨_, -, ⟨i, rfl⟩, rfl⟩ := h.2 y hy; exact ⟨i, rfl⟩
  refine ⟨is, is', rfl, rfl, fun k => ⟨fun hk => ?_, fun hk => ?_⟩⟩
  · obtain ⟨y, hy, -, rfl⟩ := h.1 (.IntV k) (List.mem_map.mpr ⟨k, hk, rfl⟩)
    simpa using hy
  · obtain ⟨y, hy, -, he⟩ := h.2 (.IntV k) (List.mem_map.mpr ⟨k, hk, rfl⟩)
    subst he
    simpa using hy

theorem pm_int_refl {K : CMap} {C : Codes} {CT : DCodes} (is : List Int) :
    Pm (fun v v' => VK K C .int v v' CT) (is.map .IntV) (is.map .IntV) := by
  constructor <;>
  · intro y hy
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
    exact ⟨_, hy, ⟨i, rfl⟩, rfl⟩

/-- Integers are distinct values exactly where they are distinct. -/
theorem distinct_ints {O : Oracle} (hO : O.Sound) {P : Program} (fuel : Int) (is : List Int) :
    distinct_values O P fuel (is.map .IntV) = .Ok (decide is.Nodup) := by
  rw [Inox.Bridge.distinct_of_eq hO (κ := fun v => match v with | .IntV i => i | _ => 0)
    (fun a ha => by obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha; simp [contains_function])
    fun a ha b hb => ?_]
  · simp [List.map_map, Function.comp_def]
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
    rw [hO.value_eq]; simp

/-- The value that the query gives to the variable `y`: that of the variable of the input that
`y` stands for, as Logos reads it; otherwise the witness `AW` of the quantifier that is false, or
a default (`sk` for the integers). -/
noncomputable def queryVal (O : Oracle) (cd : Ty → Value → Int) (R : InputRead) (r : TermSteps) (L : Link) (bs : List Binding)
    (AW AWg : List (Id × Value)) (sk : Id → Int) (y : Id) : Value :=
  match L.pre y with
  | some x => match R.vars.lookup x, lookup_var bs x with
    | some T, .Ok v =>
      if isFunArrow T then L.fnVal x (cd (L.xCodeTy R x) v)
      else tdWrap (L.td.lookup y) T (lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ (L.ds R) T v)
    | _, _ => .UnitV
  | none => match AW.lookup y with
    | some v => lowerT R.ctors R.sorts cd (L.sig R).ctors (L.witCodeTy R y) v
    | none => match (L.wkeys R).lookup y with
      | some .IntegerType => .IntV 0
      | some (.TupleType Ts) => dfltT (.TupleType Ts)
      | some T => if (witFnKind (L.wg R) T).isSome then .IntV 0
        else dfltW (!negated (queryOf r.tuples (appIds r) r.query) y) T
      | none => match (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y with
        | some .IntegerType => match L.lc.lookup y with
          | some (ps, b, h) =>
            let as := (L.la.lookup y).getD []
            .IntV (cd (L.dTy R h) (.ClosureV ps b (.Env []
              (capEnv ps b (as.map Prod.fst) (decArgs (L.decs O cd R as)
                (as.map fun p => laVal cd R r L bs (AW ++ AWg) p))))))
          | none => (sdElem L bs y).getD (.IntV (sk y))
        | some (.SetType .IntegerType) => (sdRest L bs y).getD (.SetV .IntegerType [])
        | some (.FunctionType _ _) => match L.lm.lookup y with
          | some (ps, b, h) =>
            let as := (L.la.lookup y).getD []
            mkClo h (Inox.Lowered.fnParams ps.length) (cd (L.dTy R h) (.ClosureV ps b (.Env []
              (capEnv ps b (as.map Prod.fst) (decArgs (L.decs O cd R as)
                (as.map fun p => laVal cd R r L bs (AW ++ AWg) p))))))
          | none => .BoolV (!negated (queryOf r.tuples (appIds r) r.query) y)
        | _ => .BoolV (!negated (queryOf r.tuples (appIds r) r.query) y)

/-- The variable `p.2` of a witness that stands for the variable `p.1` that a lambda captures has
the value `laVal` in the query. -/
theorem queryVal_laVal_wit {cd : Ty → Value → Int} {R : InputRead} {r : TermSteps} {L : Link}
    {bs : List Binding} {AW AWg AW' : List (Id × Value)} {sk : Id → Int}
    {p : Id × Id} {T : Ty} (hψ : L.ψ.lookup p.1 = none) (hp : L.pre p.2 = none)
    (hT : (L.wkeys R).lookup p.2 = some T) (hA : AW'.lookup p.2 = AW.lookup p.2) :
    queryVal O cd R r L bs AW AWg sk p.2 = laVal cd R r L bs AW' p := by
  rw [queryVal.eq_def, laVal.eq_def]
  simp only [hψ, hp, hT, hA, Option.isSome_none, Bool.false_eq_true, ite_false]
  cases AW.lookup p.2 with
  | some v => rfl
  | none => cases T <;> rfl

/-- The variable `p.2` that the variable `p.1` of the input that a lambda captures is matched with
has the value `laVal` in the query. -/
theorem queryVal_laVal_pre {cd : Ty → Value → Int} {R : InputRead} {r : TermSteps} {L : Link}
    {bs : List Binding} {AW AWg AW' : List (Id × Value)} {sk : Id → Int}
    {p : Id × Id} (hψ : L.ψ.lookup p.1 = none) (hp : L.pre p.2 = some p.1) :
    queryVal O cd R r L bs AW AWg sk p.2 = laVal cd R r L bs AW' p := by
  rw [queryVal.eq_def, laVal.eq_def]
  simp only [hψ, hp, Option.isSome_none, Bool.false_eq_true, ite_false]

/-! ## Applications of function values over datatypes -/

mutual
/-- Values of a type of `plainQField S` that are the same SMT values are the same. -/
theorem trV_inj_plain {D : List Data} (hD : DataOk D) {S : List Id}
    (hS : S.all (plainData D S) = true) :
    ∀ (v v' : Value) (T : Ty), plainQField S T = true → HasV D v T → HasV D v' T →
      trV D v = trV D v' → v = v'
  | v, v', T, hT, h1, h2, h => by
    cases T with
    | IntegerType => cases v <;> cases v' <;> simp_all [HasV, trV]
    | BooleanType => cases v <;> cases v' <;> simp_all [HasV, trV]
    | RealType =>
      cases v <;> cases v' <;> simp [HasV] at h1 h2
      obtain ⟨q, rfl, rfl⟩ := h1
      obtain ⟨q', rfl, rfl⟩ := h2
      have hq : q = q' := by simpa [trV, ratOf_num_den, SmtEval.native_rat_to_real] using h
      subst hq; rfl
    | StringType =>
      cases v <;> cases v' <;> simp [HasV] at h1 h2
      simp only [trV, Smtm.SmtValue.Seq.injEq] at h
      rw [pack_string_inj (fun c hc => (h1 c hc).1) (fun c hc => (h2 c hc).1) h]
    | BVType sg w =>
      cases v <;> cases v' <;> simp [HasV] at h1 h2
      simp only [trV] at h
      injection h with _ hx
      obtain ⟨rfl, rfl, -⟩ := h1
      obtain ⟨rfl, rfl, -⟩ := h2
      rw [hx]
    | ADTType s args =>
      cases args with
      | cons _ _ => simp [plainQField] at hT
      | nil =>
      cases v <;> simp [HasV] at h1
      cases v' <;> simp [HasV] at h2
      rename_i c tps vs c' tps' vs'
      obtain ⟨rfl, d, i, fs, hc, hd, hvs⟩ := h1
      obtain ⟨rfl, d', i', fs', hc', hd', hvs'⟩ := h2
      have hl := (hasVs_iff.mp hvs).length_eq
      have hl' := (hasVs_iff.mp hvs').length_eq
      simp only [List.length_map] at hl hl'
      obtain ⟨rfl, hm⟩ := (trV_adt_eq hD hc hc' hl hl').mp h
      rw [hc] at hc'
      cases hc'
      simp only [plainQField, List.contains_iff_mem] at hT
      have hp := List.all_eq_true.mp hS s hT
      simp only [plainData] at hp
      split at hp
      · next d0 hd0 =>
        obtain ⟨hd0m, hd0n⟩ := findData_spec hd0
        have := data_eq_of_name hD.nodup (findCtor_spec hc).1 hd0m (hd.trans hd0n.symm)
        subst this
        have hcm := List.mem_of_getElem? (findCtor_spec hc).2
        have hfs := List.all_eq_true.mp (List.all_eq_true.mp hp _ hcm)
        rw [trVs_inj_plain hD hS vs vs' (fs.map Prod.snd)
          (fun T hT => by
            obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hT
            exact hfs f hf) hvs hvs' hm]
      · cases hp
    | TupleType Ts =>
      cases v <;> simp [HasV] at h1
      cases v' <;> simp [HasV] at h2
      rename_i vs vs'
      obtain ⟨⟨-, hd⟩, hvs⟩ := h1
      obtain ⟨-, hvs'⟩ := h2
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hd
      have hf := hasVs_iff.mp hvs
      have hf' := hasVs_iff.mp hvs'
      rw [trV_tuple hD hd hf, trV_tuple hD hd hf'] at h
      have hm := (applyVs_inj _ _ _ _ (by simp [hf.length_eq, hf'.length_eq]) h).2
      simp only [plainQField] at hT
      rw [trVs_inj_plain hD hS vs vs' Ts (plainQFields_iff.mp hT) hvs hvs' hm]
    | _ => simp [plainQField] at hT
/-- `trV_inj_plain` of lists. -/
theorem trVs_inj_plain {D : List Data} (hD : DataOk D) {S : List Id}
    (hS : S.all (plainData D S) = true) :
    ∀ (vs vs' : List Value) (Ts : List Ty), (∀ T ∈ Ts, plainQField S T = true) →
      HasVs D vs Ts → HasVs D vs' Ts → vs.map (trV D) = vs'.map (trV D) → vs = vs'
  | [], [], _, _, _, _, _ => rfl
  | v :: vs, v' :: vs', T :: Ts, hT, h1, h2, h => by
    simp only [HasVs] at h1 h2
    simp only [List.map_cons, List.cons.injEq] at h
    rw [trV_inj_plain hD hS v v' T (hT T (by simp)) h1.1 h2.1 h.1,
      trVs_inj_plain hD hS vs vs' Ts (fun U hU => hT U (by simp [hU])) h1.2 h2.2 h.2]
  | [], _ :: _, _, _, _, _, h | _ :: _, [], _, _, _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, h1, _, _ => by simp [HasVs] at h1
end

theorem kept_plainQ {S : List Id} {T : Ty} (h : keptTy T = true) : plainQField S T = true := by
  cases T with
  | BVType s w => cases s <;> simp_all [keptTy, plainQField]
  | _ => first | rfl | simp [keptTy] at h

/-- Values of a type of `keptTy` that are the same SMT values are the same. -/
theorem trV_inj_kept {D : List Data} {v v' : Value} {T : Ty} (h : WitV.WitV0 v T)
    (h' : WitV.WitV0 v' T) (he : trV D v = trV D v') : v = v' := by
  have hn : ∀ {w : Value}, WitV.WitV0 w T → trV [] w = trV D w := fun {w} hw => by
    have := witV0_prim hw
    cases w <;> simp_all [IsPrim, trV]
  exact trV_inj_plain (D := []) ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩ (S := []) rfl v v' T
    (kept_plainQ h.1) (kept_hasV h) (kept_hasV h') (by rw [hn h, hn h', he])

/-- The value `w` is a function value of the type of those whose applications call `g`: a closure
whose body type checks (`FunPlain`), of the erasure of the type as Inox types it where `g` is of
`Link.clTyped`. -/
def CodeTy (O : Oracle) (R : InputRead) (L : Link) (g : Id) (w : Value) : Prop :=
  ∃ T, L.appTy R g = some T ∧ FunPlain O R T w ∧
    (L.clTyped R g = true → ∀ E, O.has_type R.program (.Env [] E) w (erase T) = true)

/-- `CodeTy` of a function value that Inox types in every environment. -/
theorem codeTy_of_typed {O : Oracle} {R : InputRead} {L : Link} {g : Id} {w : Value} {T : Ty}
    (hT : L.appTy R g = some T) (h : FunPlain O R T w)
    (ht : ∀ E, O.has_type R.program (.Env [] E) w (erase T) = true) : CodeTy O R L g w :=
  ⟨T, hT, h, fun _ => ht⟩

/-- An argument `x` of a parameter of the type `T` of a function value, that, where `T` is a type of
function values of `H`, Inox gives the erasure of `T` in any environment of variables. -/
def ArgT (O : Oracle) (R : InputRead) (H : Ty → Bool) (x : Value) (T : Ty) : Prop :=
  ArgOf O R x T ∧ (isFnTy T = true → H T = true →
    ∀ E, O.has_type R.program (.Env [] E) x (erase T) = true)

theorem args_of_argT {O : Oracle} {R : InputRead} {H : Ty → Bool} {xs : List Value} {Ts : List Ty}
    (h : List.Forall₂ (ArgT O R H) xs Ts) : List.Forall₂ (ArgOf O R) xs Ts :=
  h.imp fun _ _ h => h.1

theorem argsT_of_ib {O : Oracle} {R : InputRead} {H : Ty → Bool} {xs : List Value} {Ts : List Ty}
    (h : List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts)
    (hT : ∀ T ∈ Ts, intOrBool T = true) : List.Forall₂ (ArgT O R H) xs Ts := by
  have h := args_of_intOrBool (O := O) h hT
  induction h with
  | nil => exact .nil
  | cons h1 _ ih =>
    refine .cons ⟨h1, fun hf => ?_⟩ (ih ?_ fun U hU => hT U (List.mem_cons_of_mem _ hU))
    · rw [intOrBool_isFnTy (hT _ List.mem_cons_self)] at hf; cases hf
    · cases ‹List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) (_ :: _) _› with | cons _ h => exact h

/-- What `cloSort` checks of a field of the instance `i`: it is of a type of `plainField`, or the
dispatcher of its kind applies function values of its type. -/
def Link.CloField (L : Link) (R : InputRead) (S : List Id) (i : Id) (σ : List (Id × Ty)) (f : Id)
    (T : Ty) : Prop :=
  (plainField S (L.ins R) (Inox.Simplified.substTy σ T) = true ∧
    erase (Inox.Simplified.substTy σ T) = erase (esubst (fun x => σ.lookup x) T)) ∨
  isArrow T = true ∧ ∃ g U, L.fieldKind R i (.Param f T) = .code g ∧ L.appTy R g = some U ∧
    erase U = erase (esubst (fun x => σ.lookup x) T)

/-- The instances `S` are of `cloSort`, given `S`. -/
def Link.CloSorts (L : Link) (R : InputRead) (S : List Id) : Prop :=
  ∀ i ∈ S, ∃ tparams inv, lookup_sort R.sorts (L.srt i) = .Ok (.Sort (L.srt i) tparams inv none) ∧
    tparams.length = (L.instTargs R i).length ∧ erase_all (L.instTargs R i) = L.instTargs R i ∧
    L.rich i = false ∧ ∀ c fs, Constructor.Constructor c (L.srt i) fs ∈ R.ctors → ∀ f T, Param.Param f T ∈ fs →
      L.CloField R S i (tparams.zip (L.instTargs R i)) f T

section
variable {O : Oracle} {R : InputRead} {L : Link} {S : List Id}

/-- A type of a field of the sorts of `CloSorts` is none of a datatype of `Link.rich`. -/
theorem clo_notRich (hS : L.CloSorts R S) :
    ∀ {T : Ty}, plainField S (L.ins R) T = true → L.notRich T
  | .ADTType s Us, h, j, hj => by
    simp only [plainField, List.contains_iff_mem, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hm, -⟩, hU⟩ := h
    have hU := tysEqB_eq hU
    obtain ⟨_, _, _, _, he, hr, _⟩ := hS _ hm
    have heU : erase_all Us = Us := by rw [hU]; exact he
    simp only [fieldKindOfTy, heU, LK.data.injEq] at hj
    subst hj
    exact hr
  | .RefinementType _ T _, h, j, hj =>
    clo_notRich hS (T := T) h j (by simpa only [fieldKindOfTy] using hj)
  | .IntegerType, _, _, hj | .BooleanType, _, _, hj => by cases hj
  | .UnitType, h, _, _ | .CharType, h, _, _ | .RealType, h, _, _ | .StringType, h, _, _
  | .BVType _ _, h, _, _ | .FPType _ _, h, _, _ | .RoundingModeType, h, _, _
  | .TypeParameter _, h, _, _ | .TupleType _, h, _, _ | .SetType _, h, _, _ | .BagType _, h, _, _
  | .MapType _ _, h, _, _ | .FunctionType _ _, h, _, _ | .PropType, h, _, _ | .PiType _ _, h, _, _
  | .SigmaType _ _, h, _, _ => by simp [plainField] at h

/-- A value of the kind of a field of a type of `plainField` is of that type, where those of the
kinds of the sorts of `S` are. -/
theorem clo_field_val (hS : L.CloSorts R S) {k : LK} {v : Value}
    (h1 : ∀ i, k = .data i → i ∈ S →
      OfTy R.ctors R.sorts (.ADTType (L.srt i) (L.instTargs R i)) v ∧
      TCV O R.program (.ADTType (L.srt i) (L.instTargs R i)) v)
    (h3 : k = .int → ∃ n, v = .IntV n) (h4 : k = .bool → ∃ b, v = .BoolV b) :
    ∀ T, plainField S (L.ins R) T = true → k = fieldKindOfTy L.nm T →
      OfTy R.ctors R.sorts T v ∧ TCV O R.program (erase T) v
  | .IntegerType, _, hk => by obtain ⟨n, rfl⟩ := h3 hk; exact ⟨.int n, .base rfl⟩
  | .BooleanType, _, hk => by obtain ⟨n, rfl⟩ := h4 hk; exact ⟨.bool n, .base rfl⟩
  | .ADTType s Us, hp, hk => by
    simp only [plainField, List.contains_iff_mem, Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨⟨hm, hs⟩, hU⟩ := hp
    have hU := tysEqB_eq hU
    obtain ⟨_, _, _, _, he, _⟩ := hS _ hm
    have heU : erase_all Us = Us := by rw [hU]; exact he
    simp only [fieldKindOfTy, heU] at hk
    have := h1 _ hk hm
    simp only [Link.ins] at hs hU
    rw [hs, ← hU] at this
    simpa only [erase, heU] using this
  | .RefinementType x T p, hp, hk => by
    obtain ⟨a, b⟩ := clo_field_val hS h1 h3 h4 T hp hk
    rw [erase_refinement]
    exact ⟨.refine a, b⟩
  | .UnitType, hp, _ | .CharType, hp, _ | .RealType, hp, _ | .StringType, hp, _
  | .BVType _ _, hp, _ | .FPType _ _, hp, _ | .RoundingModeType, hp, _ | .TypeParameter _, hp, _
  | .TupleType _, hp, _ | .SetType _, hp, _ | .BagType _, hp, _ | .MapType _ _, hp, _
  | .FunctionType _ _, hp, _ | .PropType, hp, _ | .PiType _ _, hp, _
  | .SigmaType _ _, hp, _ => by simp [plainField] at hp

/-- The values of the kinds of the sorts of `S` (`CloSorts`), with function values in their
fields, are of their types. -/
theorem clo_of_has (hS : L.CloSorts R S) {k : LK} {v : Value}
    (h : Has (L.sig R).kinds (CodeTy O R L) k v) :
    (∀ i, k = .data i → i ∈ S →
      OfTy R.ctors R.sorts (.ADTType (L.srt i) (L.instTargs R i)) v ∧
      TCV O R.program (.ADTType (L.srt i) (L.instTargs R i)) v) ∧
    (∀ i σ fs, k = .tuple ((Inox.Simplified.substParams σ fs).map (L.fieldKind R i)) →
      L.rich i = false → (∀ f T, Param.Param f T ∈ fs → L.CloField R S i σ f T) →
        ∃ vs, v = .TupleV vs ∧ OfTys R.ctors R.sorts (Inox.Simplified.substParams σ fs) vs ∧
          TCVL O R.program (erase_all ((param_types fs).map (esubst fun x => σ.lookup x))) vs) ∧
    (k = .int → ∃ n, v = .IntV n) ∧ (k = .bool → ∃ b, v = .BoolV b) := by
  induction h with
  | int n => exact ⟨by simp, by simp, fun _ => ⟨n, rfl⟩, by simp⟩
  | bool b => exact ⟨by simp, by simp, by simp, fun _ => ⟨b, rfl⟩⟩
  | tupleNil =>
    refine ⟨by simp, fun i σ fs h _ _ => ?_, by simp, by simp⟩
    cases fs with
    | nil => exact ⟨[], rfl, by simp only [Inox.Simplified.substParams]; exact .nil, .nil⟩
    | cons p _ => cases p; simp [Inox.Simplified.substParams] at h
  | @tupleCons k ks v vs hv _ ih1 ihr =>
    refine ⟨by simp, fun i σ fs h hri hp => ?_, by simp, by simp⟩
    cases fs with
    | nil => simp [Inox.Simplified.substParams] at h
    | cons p fs =>
      obtain ⟨f, T⟩ := p
      simp only [Inox.Simplified.substParams, List.map_cons, LK.tuple.injEq, List.cons.injEq] at h
      obtain ⟨hk, hks⟩ := h
      obtain ⟨ws, hws, hofs, htc⟩ := ihr.2.1 i σ fs (by rw [hks]) hri fun g U hm => hp g U (by simp [hm])
      cases hws
      have key : OfTy R.ctors R.sorts (Inox.Simplified.substTy σ T) v ∧
          TCV O R.program (erase (esubst (fun x => σ.lookup x) T)) v := by
        rcases hp f T (by simp) with ⟨hpf, he⟩ | ⟨harr, g, U, hg, hU, he⟩
        · rw [fieldKind_nfn L R hri (clo_notRich hS hpf) (nfn_of_plainField hpf), fieldKindOf] at hk
          rw [← he]
          exact clo_field_val hS ih1.1 ih1.2.2.1 ih1.2.2.2 _ hpf hk
        · rw [fieldKind_subst L R harr, hg] at hk
          subst hk
          cases hv with
          | code hc =>
          obtain ⟨U', hU', hfp, -⟩ := hc
          rw [hU] at hU'
          cases hU'
          obtain ⟨ps, b, e, rfl⟩ := funPlain_closure hfp
          refine ⟨?_, he ▸ hfp.2⟩
          cases T <;> simp only [isArrow, Bool.false_eq_true] at harr
          · exact .fn
          · exact .pi
      exact ⟨v :: _, rfl, by simp only [Inox.Simplified.substParams]; exact .cons key.1 hofs,
        by simp only [param_types, List.map_cons, erase_all]; exact .cons key.2 htc⟩
  | @data i c tps ks vs hc _ ih =>
    refine ⟨fun s0 hs0 hm => ?_, by simp, by simp, by simp⟩
    cases hs0
    obtain ⟨fs, hl, -, rfl, rfl⟩ := link_kinds_inv hc
    obtain ⟨hmem, _, _, hk⟩ := Inox.Simplified.lookup_ctor_mem hl
    cases hk
    obtain ⟨tparams, inv, hls, hlen, herase, hri, hcs⟩ := hS i hm
    rw [instFields_eq, instFieldsA_of hls] at ih
    obtain ⟨ws, hws, hofs, htc⟩ := ih.2.1 _ _ _ rfl hri (hcs _ _ hmem)
    cases hws
    refine ⟨.adt hl hls hlen hofs herase, .adt (Fs := (param_types fs).map
      (esubst fun x => (tparams.zip (L.instTargs R i)).lookup x)) ?_ htc rfl⟩
    show ctorTys R.ctors R.sorts (L.srt i) _ c = _
    simp [ctorTys, hl, hls, hlen]
  | _ => exact ⟨by simp, by simp, by simp, by simp⟩

end

/-- What `Link.cloArg` checks. -/
theorem cloArg_spec {L : Link} {R : InputRead} (hcl : L.CloSorts R (L.cloSorts R)) {T : Ty}
    (h : L.cloArg R T = true) : ∃ i, T = .ADTType (L.srt i) (L.instTargs R i) ∧ i ∈ L.cloSorts R ∧
      erase_all (L.instTargs R i) = L.instTargs R i ∧ L.nm (L.srt i) (L.instTargs R i) = i := by
  cases T <;> simp only [Link.cloArg, Bool.false_eq_true] at h
  simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at h
  obtain ⟨⟨hm, hs⟩, hU⟩ := h
  have hU := Inox.Lowered.tysEqB_eq hU
  obtain ⟨_, _, _, _, he, _⟩ := hcl _ hm
  refine ⟨_, ?_, hm, he, ?_⟩
  · rw [hs, ← hU]
  · rw [hs, ← hU]

section
variable {O : Oracle} {R : InputRead} {L : Link}

/-- A value of the kind of a type of `argP` is of the type. -/
theorem argP_of_has
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true)
    {T : Ty} (ha : L.argP R T = true) {x : Value}
    (h : Has (L.sig R).kinds (CodeTy O R L) (argK L.τ (L.ds R) (L.cg R) T) x) :
    OfTy R.ctors R.sorts T x ∧ TCV O R.program (erase T) x := by
  rw [argL_argK ha] at h
  have h0 := argL_ofTy (dsIn_link L R) (richIn_link L R fun _ h => h) hS ha h
  exact ⟨h0, (argL_tcv (P := R.program) (richIn_link L R fun _ h => h) hS (fun _ h => h) T ha h0).1⟩

/-- The values of the kind of a dispatcher of codes are of the type of its function values. -/
theorem cg_of_has {T : Ty} {g : Id} (hg : fnTyGraph (L.cg R) T = some g) {x : Value}
    (h : Has (L.sig R).kinds (CodeTy O R L) (.code g) x) :
    (∃ ps b e, x = .ClosureV ps b e) ∧ TCV O R.program (erase T) x := by
  cases h with
  | code hc =>
  obtain ⟨T'', hT'', hfp, -⟩ := hc
  obtain ⟨Ts', U', hT', he, -⟩ := fnTyGraph_cg hg
  rw [hT'] at hT''
  cases hT''
  exact ⟨funPlain_closure hfp, he ▸ hfp.2⟩

mutual
/-- A value of the kind of a type of `argN` is of the type, as `OfTy` types it and at its erasure. -/
theorem argN_of_has
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true)
    (hcl : L.CloSorts R (L.cloSorts R)) : ∀ {T : Ty}, L.argN R T = true → ∀ {x : Value},
      Has (L.sig R).kinds (CodeTy O R L) (argK L.τ (L.ds R) (L.cg R) T) x →
        OfTy R.ctors R.sorts T x ∧ TCV O R.program (erase T) x
  | .FunctionType As B, ha, x, h => by
    simp only [Link.argN, Option.isSome_iff_exists] at ha
    obtain ⟨g, hg⟩ := ha
    simp only [argK, hg] at h
    obtain ⟨⟨ps, b, e, rfl⟩, ht⟩ := cg_of_has hg h
    exact ⟨.fn, ht⟩
  | .RefinementType _ T _, ha, x, h => by
    simp only [Link.argN] at ha
    simp only [argK] at h
    obtain ⟨h1, h2⟩ := argN_of_has hS hcl ha h
    rw [erase_refinement]
    exact ⟨.refine h1, h2⟩
  | .TupleType Ts, ha, x, h => by
    simp only [Link.argN] at ha
    simp only [argK] at h
    obtain ⟨vs, rfl⟩ := has_tuple_inv h
    obtain ⟨h1, h2⟩ := argNs_of_has hS hcl ha h
    simp only [erase]
    exact ⟨.tuple (ofTys_of_forall h1), .tuple h2⟩
  | .SetType E, ha, x, h => by
    simp only [Link.argN, Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none] at ha
    rcases ha with ha | ⟨⟨he, ha⟩, -⟩
    · exact argP_of_has hS ha h
    simp only [argK, he, Option.getD_none] at h
    cases h with
    | mset hx hA hn =>
    have hp := fun x hm => argN_of_has hS hcl ha (hx x hm)
    simp only [erase]
    exact ⟨.set (fun x hm => (hp x hm).1) (hA _ rfl) (nodup_of_distinct hn),
      .set (tcve_iff.2 fun x hm => (hp x hm).2)
        (storedOk_iff.mpr ⟨(hA _ rfl).trans (erase_erase E).symm, hn⟩)⟩
  | .MapType A B, ha, x, h => by
    simp only [Link.argN, Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none] at ha
    rcases ha with ha | ⟨⟨⟨⟨he, ha⟩, -⟩, hb⟩, -⟩
    · exact argP_of_has hS ha h
    simp only [argK, he, Option.getD_none] at h
    cases h with
    | mmap hk hw hd hA hB hn =>
    have hn' := hn
    rw [show entryKeys _ = map_keys _ from
      (entryKeys_eq_map _).trans (map_keys_eq _).symm] at hn'
    have hpk := fun a b hm => argP_of_has hS ha (hk a b hm)
    have hpw := fun a b hm => argN_of_has hS hcl hb (hw a b hm)
    have hpd := argN_of_has hS hcl hb hd
    simp only [erase]
    exact ⟨.map (fun a b hm => (hpk a b hm).1) (fun a b hm => (hpw a b hm).1) hpd.1 (hA _ rfl)
        (hB _ rfl) (nodup_of_distinct hn'),
      .map (tcvm_iff.2 fun a b hm => ⟨(hpk a b hm).2, (hpw a b hm).2⟩) hpd.2
        ⟨storedOk_iff.mpr ⟨(hA _ rfl).trans (erase_erase A).symm, hn'⟩,
          (hB _ rfl).trans (erase_erase B).symm⟩⟩
  | .ADTType s Us, ha, x, h => by
    simp only [Link.argN, Bool.or_eq_true, Bool.and_eq_true] at ha
    rcases ha with ha | ⟨ha, -⟩
    · exact argP_of_has hS ha h
    obtain ⟨i, he, hs, hU, hn⟩ := cloArg_spec hcl ha
    cases he
    simp only [erase, hU]
    exact (clo_of_has hcl h).1 i (by simp only [argK, valK, hU]; exact congrArg LK.data hn) hs
  | .IntegerType, ha, x, h | .BooleanType, ha, x, h | .UnitType, ha, x, h | .CharType, ha, x, h
  | .RealType, ha, x, h | .StringType, ha, x, h | .FPType _ _, ha, x, h
  | .RoundingModeType, ha, x, h | .BVType _ _, ha, x, h | .TypeParameter _, ha, x, h
  | .BagType _, ha, x, h | .PropType, ha, x, h | .PiType _ _, ha, x, h
  | .SigmaType _ _, ha, x, h => by simp only [Link.argN] at ha; exact argP_of_has hS ha h
/-- `argN_of_has` position by position. -/
theorem argNs_of_has
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true)
    (hcl : L.CloSorts R (L.cloSorts R)) : ∀ {Ts : List Ty}, L.argNs R Ts = true → ∀ {xs : List Value},
      Has (L.sig R).kinds (CodeTy O R L) (.tuple (argKs L.τ (L.ds R) (L.cg R) Ts)) (.TupleV xs) →
        List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts ∧ TCVL O R.program (erase_all Ts) xs
  | [], _, [], _ => by simp only [erase_all]; exact ⟨.nil, .nil⟩
  | [], _, _ :: _, h => by cases h
  | T :: Ts, ha, xs, h => by
    simp only [Link.argNs, Bool.and_eq_true] at ha
    simp only [argKs] at h
    cases h with
    | tupleCons h1 hr =>
    have a := argN_of_has hS hcl ha.1 h1
    have b := argNs_of_has hS hcl ha.2 hr
    simp only [erase_all]
    exact ⟨.cons a.1 b.1, .cons a.2 b.2⟩
end

end

/-- Arguments of the kinds of parameters of `ArgL` or of `fnArg` are of the types of the
parameters, as `OfTy` types them and as `ArgT` asks: a function value of a graph of `gt` is a
closure of the type of the graph, of the erasure of the parameter's type. -/
theorem args_of_has_fn {O : Oracle} {L : Link} {R : InputRead} {r : TermSteps}
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) =
      true)
    (hcl : L.CloSorts R (L.cloSorts R)) (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true) :
    ∀ {Ts : List Ty} {xs : List Value},
      (∀ T ∈ Ts, L.argC R T = true ∨ fnArg L.fg T = true ∨
        fnArg (L.cg R) T = true) →
      Has (L.sig R).kinds (CodeTy O R L) (.tuple (Ts.map (paramKind L.τ (L.ds R) L.fg (L.cg R)))) (.TupleV xs) →
      List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts ∧
        List.Forall₂ (ArgT O R (L.argTyped R)) xs Ts
  | [], [], _, _ => ⟨.nil, .nil⟩
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | T :: Ts, x :: xs, hT, h => by
    simp only [List.map_cons] at h
    cases h with
    | tupleCons h1 hr =>
      obtain ⟨ih1, ih2⟩ :=
        args_of_has_fn hS hcl hgt (fun U hU => hT U (List.mem_cons_of_mem _ hU)) hr
      rcases hT T List.mem_cons_self with ha | hf | hc
      · simp only [Link.argC, Bool.and_eq_true, Bool.not_eq_true'] at ha
        rw [paramKind_argK ha.1] at h1
        have h0 := argN_of_has hS hcl ha.2 h1
        exact ⟨.cons h0.1 ih1, .cons ⟨h0, fun hf => by rw [ha.1] at hf; cases hf⟩ ih2⟩
      · obtain ⟨⟨g, hg⟩, As, B, rfl⟩ := fnArg_spec hf
        simp only [paramKind, hg] at h1
        cases h1 with
        | fn hc =>
        obtain ⟨T'', hT'', hfp, hty⟩ := hc
        obtain ⟨T', hT', he, hgc⟩ := fnTyGraph_gt hgt hg
        rw [hT'] at hT''
        cases hT''
        obtain ⟨Ts', U', hpT, -⟩ := gtCheck_spec hgc
        simp only at hpT
        subst hpT
        obtain ⟨ps, b, e, rfl⟩ := funPlain_closure hfp
        exact ⟨.cons .fn ih1, .cons ⟨⟨.fn, he ▸ hfp.2⟩, fun _ hH E => by
          rw [← he]; exact hty (by simpa only [Link.argTyped, hg] using hH) E⟩ ih2⟩
      · obtain ⟨⟨g, hg⟩, As, B, rfl⟩ := fnArg_spec hc
        cases hfg : fnTyGraph L.fg (.FunctionType As B) with
        | some g' =>
          simp only [paramKind, hfg] at h1
          cases h1 with
          | fn hc =>
          obtain ⟨T'', hT'', hfp, hty⟩ := hc
          obtain ⟨T', hT', he, hgc⟩ := fnTyGraph_gt hgt hfg
          rw [hT'] at hT''
          cases hT''
          obtain ⟨Ts', U', hpT, -⟩ := gtCheck_spec hgc
          simp only at hpT
          subst hpT
          obtain ⟨ps, b, e, rfl⟩ := funPlain_closure hfp
          exact ⟨.cons .fn ih1, .cons ⟨⟨.fn, he ▸ hfp.2⟩, fun _ hH E => by
            rw [← he]; exact hty (by simpa only [Link.argTyped, hfg] using hH) E⟩ ih2⟩
        | none =>
          simp only [paramKind, hfg, hg] at h1
          cases h1 with
          | code hc =>
          obtain ⟨T'', hT'', hfp, hty⟩ := hc
          obtain ⟨Ts', U', hT', he, -⟩ := fnTyGraph_cg hg
          rw [hT'] at hT''
          cases hT''
          obtain ⟨ps, b, e, rfl⟩ := funPlain_closure hfp
          exact ⟨.cons .fn ih1, .cons ⟨⟨.fn, he ▸ hfp.2⟩, fun _ hH E => by
            rw [← he]; exact hty (by simpa only [Link.argTyped, hfg, hg] using hH) E⟩ ih2⟩

/-- The types of the parameters of an application that `appCheckL` accepts, as
`csames_of_vks` asks: function types of a dispatcher of the same erasure, or types of values
without function values. -/
theorem argCase {L : Link} {R : InputRead} {r : TermSteps}
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true) {T : Ty}
    (hT : L.argC R T = true ∨ fnArg L.fg T = true ∨
      fnArg (L.cg R) T = true) :
    (∃ As B h, T = .FunctionType As B ∧
      (paramKind L.τ (L.ds R) L.fg (L.cg R) T = .code h ∨ ∃ n, paramKind L.τ (L.ds R) L.fg (L.cg R) T = .fn h n) ∧
      erase (L.dTy R h) = erase T) ∨ L.argC R T = true := by
  have viaFg : ∀ As B g, fnTyGraph L.fg (.FunctionType As B) = some g →
      ∃ As' B' h, Ty.FunctionType As B = .FunctionType As' B' ∧
        (paramKind L.τ (L.ds R) L.fg (L.cg R) (.FunctionType As B) = .code h ∨
          ∃ n, paramKind L.τ (L.ds R) L.fg (L.cg R) (.FunctionType As B) = .fn h n) ∧
        erase (L.dTy R h) = erase (.FunctionType As B) := by
    intro As B g hg
    obtain ⟨T', hT', he, -⟩ := fnTyGraph_gt hgt hg
    exact ⟨As, B, g, rfl, .inr ⟨As.length, by simp [paramKind, hg]⟩, by
      simp only [Link.dTy, hT', Option.getD_some]; exact he⟩
  rcases hT with ha | hf | hc
  · exact .inr ha
  · obtain ⟨⟨g, hg⟩, As, B, rfl⟩ := fnArg_spec hf
    exact .inl (viaFg As B g hg)
  · obtain ⟨⟨g, hg⟩, As, B, rfl⟩ := fnArg_spec hc
    cases hfg : fnTyGraph L.fg (.FunctionType As B) with
    | some g' => exact .inl (viaFg As B g' hfg)
    | none =>
      obtain ⟨Ts', U', hT', he, -⟩ := fnTyGraph_cg hg
      exact .inl ⟨As, B, g, rfl, .inl (by simp [paramKind, hfg, hg]), by
        simp only [Link.dTy, hT', Option.getD_some]; exact he⟩

/-- Arguments of `ArgOf` are related to themselves at their erased types. -/
theorem args_self {O : Oracle} {R : InputRead} : ∀ {xs : List Value} {Ts : List Ty},
    List.Forall₂ (ArgOf O R) xs Ts →
      List.Forall₂ (fun v T => TR O R.program (erase T) v v) xs Ts
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (tcv_tr h.2) (args_self hs)

/-- Arguments of `ArgOf` are of their erased types. -/
theorem args_tcvs {O : Oracle} {R : InputRead} {xs : List Value} {Ts : List Ty}
    (h : List.Forall₂ (ArgOf O R) xs Ts) :
    List.Forall₂ (fun v T => TCV O R.program (erase T) v) xs Ts :=
  h.imp fun _ _ h => h.2

open Classical in
/-- The function that applications of function values of the parameter types `Ts` and of the
result type `U` call: of the code `j` of a function value and of arguments, the lowering of the
value of the application of the value of the code `j` to the values of the types `Ts` that are
related to the arguments by the kinds of the parameters, where it has one of the type `U`,
and none where it has none: an application without a value has none in Logos either. `W` is what
else these values and the arguments satisfy, such as that the function values among them are of
the types of the functions that apply them (`Link.argsW`). -/
noncomputable def appFun (cd : Ty → Value → Int) (O : Oracle) (R : InputRead) (K : CMap)
    (C : Codes) (CT : DCodes) (τ τs : List (Id × Id)) (μ : List (Ty × Id)) (ds : Insts)
    (fg cg : List (Ty × Id)) (H : Ty → Bool) (W : List Value → List Value → Prop) (Ts : List Ty) (U : Ty) (vs : List Value) :
    Result Value :=
  match vs with
  | .IntV j :: xs' =>
    if h : ∃ r, ∃ xs, (∃ xs'', canonDs xs'' = canonDs xs' ∧
          VKs K C (Ts.map (paramKind τ ds fg cg)) xs xs'' CT) ∧
        List.Forall₂ (ArgT O R H) xs Ts ∧
        List.Forall₂ (fun x T => TR O R.program (erase T) x x) xs Ts ∧
        (∃ w n, TypedCodeOf O R.program cd (.FunctionType Ts U) w j ∧
          apply O R.program true n w xs = .Ok r) ∧ OfTy R.ctors R.sorts U r ∧
        W xs xs' then
      .Ok (lowerR R.ctors R.sorts cd K.name τ τs μ U h.choose)
    else .Stuck
  | _ => .Stuck

variable {H : Ty → Bool} {ds : Insts} {CT : DCodes}

/-- `W` relates values of the input to arguments up to what the graphs of function variables read
of these: closures of the same function and code, and values of the same normal forms. -/
def ArgsRel (W : List Value → List Value → Prop) : Prop :=
  ∀ xs us us', (List.Forall₂ SameArg us us' ∨ canonDs us = canonDs us') → W xs us → W xs us'

/-- `appFun` answers a code and arguments as it answers the code and the same arguments up to
closures of the same function and code (`SameArg`): it relates the values of the input to the
arguments through their kinds only. -/
theorem appFun_congr {O : Oracle} {R : InputRead} {K : CMap} {C : Codes} {τ τs : List (Id × Id)} {μ : List (Ty × Id)}
    {fg cg : List (Ty × Id)} {Ts : List Ty} {U : Ty} {j : Int} {vs vs' : List Value}
    {W : List Value → List Value → Prop} (hW : ArgsRel W) (hs : List.Forall₂ SameArg vs vs') :
    appFun cd O R K C CT τ τs μ ds fg cg H W Ts U (.IntV j :: vs) = appFun cd O R K C CT τ τs μ ds fg cg H W Ts U (.IntV j :: vs') := by
  simp only [appFun]
  refine dite_choose_congr (α := Value) (f := fun r => Result.Ok (lowerR R.ctors R.sorts cd K.name τ τs μ U r)) ?_ _
  intro r
  have go : ∀ {us us' : List Value}, List.Forall₂ SameArg us us' → ∀ xs,
      (∃ xs'', canonDs xs'' = canonDs us ∧ VKs K C (Ts.map (paramKind τ ds fg cg)) xs xs'' CT) →
      ∃ xs'', canonDs xs'' = canonDs us' ∧ VKs K C (Ts.map (paramKind τ ds fg cg)) xs xs'' CT :=
    fun hs xs ⟨xs'', h0, h1⟩ =>
      let ⟨ys, hy1, hy2⟩ := canonDs_sameArgs h0 hs
      ⟨ys, hy2, vks_sameArgs h1 hy1⟩
  exact ⟨fun ⟨xs, h1, h2, h3, h4, h5, h6⟩ => ⟨xs, go hs xs h1, h2, h3, h4, h5, hW _ _ _ (.inl hs) h6⟩,
    fun ⟨xs, h1, h2, h3, h4, h5, h6⟩ => ⟨xs, go (sameArgs_symm hs) xs h1, h2, h3, h4, h5,
      hW _ _ _ (.inl (sameArgs_symm hs)) h6⟩⟩

/-- `appFun` answers arguments of the same normal forms alike: it relates the values of the input
to the arguments up to the order of sets and maps. -/
theorem appFun_congr_canonD {O : Oracle} {R : InputRead} {K : CMap} {C : Codes}
    {τ τs : List (Id × Id)} {μ : List (Ty × Id)} {fg cg : List (Ty × Id)} {Ts : List Ty} {U : Ty}
    {W : List Value → List Value → Prop} (hW : ArgsRel W) :
    ∀ {vs vs' : List Value}, canonDs vs = canonDs vs' →
      appFun cd O R K C CT τ τs μ ds fg cg H W Ts U vs = appFun cd O R K C CT τ τs μ ds fg cg H W Ts U vs'
  | [], [], _ => rfl
  | x :: vs, y :: vs', h => by
    simp only [canonDs, List.cons.injEq] at h
    by_cases hx : ∃ j, x = .IntV j
    · obtain ⟨j, rfl⟩ := hx
      obtain rfl := eq_int_of_canonD h.1
      simp only [appFun]
      refine dite_choose_congr (α := Value) (f := fun r => Result.Ok (lowerR R.ctors R.sorts cd K.name τ τs μ U r)) (fun r => ?_) _
      rw [h.2]
      exact ⟨fun ⟨xs, h1, h2, h3, h4, h5, h6⟩ => ⟨xs, h1, h2, h3, h4, h5, hW _ _ _ (.inr h.2) h6⟩,
        fun ⟨xs, h1, h2, h3, h4, h5, h6⟩ => ⟨xs, h1, h2, h3, h4, h5, hW _ _ _ (.inr h.2.symm) h6⟩⟩
    · have hy : ¬ ∃ j, y = .IntV j := fun ⟨j, hj⟩ => hx ⟨j, eq_int_of_canonD (hj ▸ h.1.symm)⟩
      have hs : ∀ {z : Value} {zs : List Value}, (¬ ∃ j, z = .IntV j) →
          appFun cd O R K C CT τ τs μ ds fg cg H W Ts U (z :: zs) = .Stuck := fun {z zs} hz => by
        cases z <;> first | exact absurd ⟨_, rfl⟩ hz | rfl
      rw [hs hx, hs hy]
  | [], _ :: _, h | _ :: _, [], h => by simp [canonDs] at h

/-- Integers and Booleans whose lowerings have the same normal forms are the same. -/
theorem args_ib_unique {cs : List Constructor} {ss : List ADTSort} {K : CMap} {C : Codes}
    {τ : List (Id × Id)} {fg cg : List (Ty × Id)} :
    ∀ {Ts : List Ty} {xs xs0 xs' xs'' : List Value}, (∀ T ∈ Ts, intOrBool T = true) →
      List.Forall₂ (fun x T => OfTy cs ss T x) xs Ts → List.Forall₂ (fun x T => OfTy cs ss T x) xs0 Ts →
      VKs K C (Ts.map (paramKind τ ds fg cg)) xs xs' CT → canonDs xs'' = canonDs xs' →
      VKs K C (Ts.map (paramKind τ ds fg cg)) xs0 xs'' CT → xs0 = xs
  | _, _, _, _, _, _, .nil, .nil, _, _, _ => rfl
  | T :: _, _, _, [], _, _, .cons _ _, .cons _ _, h, _, _ => by simp [VKs] at h
  | T :: _, _, _, _ :: _, [], _, .cons _ _, .cons _ _, _, _, h => by simp [VKs] at h
  | T :: _, x :: _, x0 :: _, a :: _, b :: _, hT, .cons h hr, .cons h0 hr0, h1, hc, h2 => by
    simp only [List.map_cons, VKs] at h1 h2
    simp only [canonDs, List.cons.injEq] at hc
    rw [args_ib_unique (fun U hU => hT U (.tail _ hU)) hr hr0 h1.2 hc.2 h2.2]
    congr 1
    have ht := hT T (.head _)
    have e1 : x = a := by
      cases T <;> simp [intOrBool] at ht <;> cases h <;>
        (have h := h1.1; simp only [paramKind, argK, valK, VK] at h; exact h.2.symm)
    have e2 : x0 = b := by
      cases T <;> simp [intOrBool] at ht <;> cases h0 <;>
        (have h := h2.1; simp only [paramKind, argK, valK, VK] at h; exact h.2.symm)
    subst e1 e2
    cases T <;> simp [intOrBool] at ht <;> cases h <;> cases h0 <;> simpa [canonD] using hc.1

/-- `args_ib_unique` for arguments that are related to values of the normal forms of `xs'`. -/
theorem args_ib_eq {cs : List Constructor} {ss : List ADTSort} {K : CMap} {C : Codes}
    {τ : List (Id × Id)} {fg cg : List (Ty × Id)} {Ts : List Ty} {xs xs0 xs' : List Value}
    (hT : ∀ T ∈ Ts, intOrBool T = true) (h : List.Forall₂ (fun x T => OfTy cs ss T x) xs Ts)
    (h0 : List.Forall₂ (fun x T => OfTy cs ss T x) xs0 Ts)
    (h1 : VKs K C (Ts.map (paramKind τ ds fg cg)) xs xs' CT)
    (h2 : ∃ xs'', canonDs xs'' = canonDs xs' ∧ VKs K C (Ts.map (paramKind τ ds fg cg)) xs0 xs'' CT) :
    xs0 = xs :=
  let ⟨_, hc, h2⟩ := h2
  args_ib_unique hT h h0 h1 hc h2

/-- The type of the uninterpreted function `f` that definitions call. -/
def InputRead.unintTy (R : InputRead) (f : Id) : Ty :=
  ((R.unintTys.find? (·.1 == f)).map (·.2.2)).getD .UnitType

/-- The closure of the interpretation of the uninterpreted function `f` without type
arguments, if it has one, and otherwise a function value whose applications get stuck. -/
noncomputable def interpOf (R : InputRead) (f : Id) : Value :=
  match lookup_interpretation R.interps f [] with
  | .Ok (.Interpretation _ _ ps b) => interpClosure (R.unintTy f) ps b
  | _ => stuckV (compSorts R.ctors R.sorts) (erase (R.unintTy f))

/-- The type parameters of the uninterpreted function `f` that definitions call. -/
def InputRead.unintTparams (R : InputRead) (f : Id) : List Id :=
  ((R.unintTys.find? (·.1 == f)).map (·.2.1)).getD []

/-- The closure of the interpretation of the uninterpreted function `f` at the type arguments
`θ`, if it has one, and a function value without results otherwise. -/
noncomputable def interpAt (R : InputRead) (f : Id) (θ : List Ty) : Value :=
  match lookup_interpretation R.interps f θ with
  | .Ok (.Interpretation _ _ ps b) =>
    interpClosure (tyAt ((R.unintTparams f).zip θ) (R.unintTy f)) ps b
  | _ => stuckV (compSorts R.ctors R.sorts) (erase (tyAt ((R.unintTparams f).zip θ) (R.unintTy f)))

/-- The type of the interpretation of the uninterpreted function `f` at the type arguments `θ`,
at which its code is taken. -/
def interpTy (R : InputRead) (f : Id) (θ : List Ty) : Ty :=
  tyAt ((R.unintTparams f).zip θ) (R.unintTy f)

theorem interpAt_nil (R : InputRead) (f : Id) : interpAt R f [] = interpOf R f := by
  simp only [interpAt, interpOf, List.zip_nil_right, tyAt_nil]

/-- The graph of the free functions that the functions that merge maps call, the merge and a
code, of those that constant maps are lowered to calls of, the constant map, of the constants of
closed lambdas, their closures, and of those that operations on floating-point numbers are
lowered to calls of, the operation. -/
noncomputable def mergeGraph (O : Oracle) (cd : Ty → Value → Int) (R : InputRead) (L : Link) (g : Id) :
    Option (List Value → Result Value) :=
  if L.mg.any (·.h == g) then some Inox.MergeFn.mergeG
  else if L.mg.any (·.c == g) then some fun _ => .Ok (.IntV 0)
  else match L.cs.find? (·.1 == g) with
    | some (_, K, V) => some (Inox.Lowered.constG K V)
    | none => match L.lm.lookup g with
      | some (ps, b, h) => some fun ws =>
        .Ok (mkClo h (Inox.Lowered.fnParams ps.length) (cd (L.dTy R h) (.ClosureV ps b (.Env []
          (capEnv ps b (((L.la.lookup g).getD []).map Prod.fst)
            (decArgs (L.decs O cd R ((L.la.lookup g).getD [])) ws))))))
      | none => match L.fps.find? (·.1 == g) with
        | some q => some q.2.graph
        | none => match L.lc.lookup g <|> L.lf.lookup g with
          | some (ps, b, h) => some fun ws =>
            .Ok (.IntV (cd (L.dTy R h) (letsFn O R.program ((L.ld.lookup g).getD []) ps b
              (zipB (((L.la.lookup g).getD []).map Prod.fst)
                (decArgs (L.decs O cd R ((L.la.lookup g).getD [])) ws)))))
          | none => none

/-- The graph of the typing symbols of the query: the typing of the lowered values of their type
at their kind, up to the SMT values of the datatypes of the query (`typingGS`), where the
variables that the type mentions (`Link.tysD`) have their values in the solution of the input that
the link carries (`depEnv`). -/
noncomputable def typingGraph (cd : Ty → Value → Int) (O : Oracle) (R : InputRead) (L : Link) (C : Codes) (D : List Data)
    (g : Id) : Option (List Value → Result Value) :=
  match L.tys.find? (·.1 == g) with
  | some (_, k, T) => some (typingGS D O R.program (L.sig R).cmap (L.fnCodes O cd R C T) (.Env [] []) k T)
  | none => (L.tysD.find? (·.1 == g)).map fun (_, k, T, δ) =>
    typingGS D O R.program (L.sig R).cmap (L.fnCodes O cd R C T) (.Env [] (depEnv O R L.inBs δ)) k T

/-- The value of the uninterpreted function `f`, without type arguments, at the arguments `vs`,
in the semantics: `unintEval` with `eval` for `feval`. -/
noncomputable def unintSem (O : Oracle) (Ps : Program) (fuel : Int) (f : Id) (vs : List Value) :
    Result Value :=
  if fuel ≤ 0 then .OutOfFuel else
  match Ps with
  | .Program _ _ _ is _ _ => match lookup_interpretation is f [] with
    | .Ok (.Interpretation _ _ params body) => match bind_all params vs with
      | .Ok bs => eval O Ps true (fuel - 1) (.Env [] bs) body
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel
    | .Stuck => .Stuck
    | .OutOfFuel => .OutOfFuel

/-- A value of an uninterpreted function in the evaluator of the proofs is its value in the
semantics. -/
theorem unintSem_of_eval {O : Oracle} (hO : O.Sound) {Ps : Program} (hTW : O.TypingWF Ps)
    {n : Int} {u : Id} {vs : List Value} {v : Value} (h : unintEval O Ps n u vs = .Ok v) :
    unintSem O Ps n u vs = .Ok v := by
  unfold unintEval at h
  unfold unintSem
  by_cases hn : n ≤ 0
  · simp [hn] at h
  simp only [hn, ite_false] at h ⊢
  cases Ps with
  | Program fs cs ss is eq fe =>
  simp only at h ⊢
  rcases hl : lookup_interpretation is u [] with i | _ | _ <;> simp only [hl] at h <;>
    try cases h
  obtain ⟨_, _, ps, b⟩ := i
  simp only at h ⊢
  rcases hb : bind_all ps vs with bs | _ | _ <;> simp only [hb] at h <;> try cases h
  exact Inox.Truth.feval_sound_guarded hO hTW h

/-- An uninterpreted function has at most one value of its arguments in the semantics. -/
theorem unintSem_det {O : Oracle} (hO : O.Sound) {Ps : Program} {n m : Int} {u : Id}
    {vs : List Value} {v w : Value} (h1 : unintSem O Ps n u vs = .Ok v)
    (h2 : unintSem O Ps m u vs = .Ok w) : v = w := by
  unfold unintSem at h1 h2
  by_cases hn : n ≤ 0
  · simp [hn] at h1
  by_cases hm : m ≤ 0
  · simp [hm] at h2
  simp only [hn, hm, ite_false] at h1 h2
  cases Ps with
  | Program fs cs ss is eq fe =>
  simp only at h1 h2
  rcases hl : lookup_interpretation is u [] with i | _ | _ <;> simp only [hl] at h1 h2 <;>
    try cases h1
  obtain ⟨_, _, ps, b⟩ := i
  simp only at h1 h2
  rcases hb : bind_all ps vs with bs | _ | _ <;> simp only [hb] at h1 h2 <;> try cases h1
  have := Inox.Bridge.eval_det hO (by rw [h1]; simp) (by rw [h2]; simp) (n := n - 1) (m := m - 1)
    (e := b) (env := .Env [] bs) (P := .Program fs cs ss is eq fe) (g := true) (O := O)
  rw [h1, h2] at this
  cases this
  rfl

/-- A call of an uninterpreted function without type arguments, in the semantics, is
`unintSem` of the values of its arguments. -/
theorem eval_unint_sem {O : Oracle} (hO : O.Sound) {Ps : Program} {fuel : Int} {env : Env}
    {f : Id} {es : List Expr} {vs : List Value}
    (h : eval_list O Ps true fuel env es = .Ok vs) :
    eval O Ps true fuel env (.UninterpretedCall f [] es) = unintSem O Ps fuel f vs := by
  rw [eval, h]
  simp only [hO.resolve_all, unintSem]
  by_cases hf : fuel ≤ 0
  · simp [hf]
  · simp only [hf, dite_false, ite_false]
    cases Ps with
    | Program _ _ _ is _ _ =>
      simp only [erase_all]
      rcases lookup_interpretation is f [] with i | _ | _ <;> simp only
      obtain ⟨_, _, ps, b⟩ := i
      simp only
      rcases bind_all ps vs with _ | _ | _ <;> rfl

/-- Variables evaluate, in the semantics, to their values in the environment. -/
theorem eval_vars_sem {O : Oracle} {P : Program} {g : Bool} {n : Int} {tys : List TypeBinding}
    {vs : List Binding} :
    ∀ {as : List Id} {ws : List Value}, List.Forall₂ (fun a u => lookup_var vs a = .Ok u) as ws →
      eval_list O P g n (.Env tys vs) (as.map .Variable) = .Ok ws
  | [], [], .nil => by simp [eval_list]
  | _ :: _, _ :: _, .cons h1 h2 => by
    rw [List.map_cons, eval_list, eval]
    simp only [env_vars, h1, eval_vars_sem h2]

/-- A call of a function, in the semantics, evaluates its body where its parameters are the
arguments. -/
theorem call_inv_sem {O : Oracle} {g : Bool} {Q : Program} {f : Id} {tparams params : List Id}
    {body : Expr} (h : FunIn f tparams params body Q) {fuel : Int} {tps : List Ty}
    {tenv : List TypeBinding} {vs : List Value} {v : Value}
    (hc : call O Q g fuel f tps tenv vs = .Ok v) :
    0 < fuel ∧ ∃ bs, bind_all params vs = .Ok bs ∧
      eval O Q g (fuel - 1) (Env.Env (bind_types tparams tps tenv) bs) body = .Ok v := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  obtain ⟨_, _, h⟩ : ∃ pts r, lookup_fun fns f = .Ok (.FunDef f tparams params pts r body) := h
  rw [call] at hc
  by_cases hf : fuel ≤ 0
  · rw [dite_eq_left_of_eq_true (eq_true hf)] at hc
    cases hc
  · rw [dite_eq_right_of_eq_false (eq_false hf)] at hc
    simp only [h] at hc
    split at hc
    · next bs hbs => exact ⟨by omega, bs, hbs, hc⟩
    · cases hc
    · cases hc

/-- An application of the closure of an interpretation, in the semantics, is its call. -/
theorem apply_interp {O : Oracle} {P : Program} {fuel : Int} {T : Ty} {ps : List Id}
    {b : Expr} {vs : List Value} {bs : List Binding} (hpos : ¬ fuel ≤ 0)
    (hbs : bind_all ps vs = .Ok bs) :
    apply O P true fuel (interpClosure T ps b) vs = eval O P true (fuel - 1) (.Env [] bs) b := by
  simp only [interpClosure]
  rw [apply]
  simp only [hpos, dite_false, param_ids_interpParams, hbs, append_env_nil]

open Classical in
/-- The value of the uninterpreted function `u`, of the result type `U`, at the arguments `vs`,
in the semantics, where it has one of the type that `U` refines. -/
noncomputable def gfFn (O : Oracle) (R : InputRead) (u : Id) (U : Ty) (vs : List Value) :
    Result Value :=
  if h : ∃ v, (∃ fuel, unintSem O R.program fuel u vs = .Ok v) ∧
      OfTy R.ctors R.sorts (baseTy U) v then .Ok h.choose else .Stuck

/-- The graph of the free functions of the query that the functions of the input of `gf` are
lowered to calls of: the value of the uninterpreted function that the body of the function of
the input calls (`gfFn`). -/
noncomputable def gfGraph (O : Oracle) (R : InputRead) (L : Link) (g : Id) :
    Option (List Value → Result Value) :=
  (L.gf.find? (·.2 == g)).bind fun (f, _) => (gfInfo R f).map fun (u, _, U) => gfFn O R u U

/-- The arguments that the graph of the link applies function values of parameters of the types `Ts`
to: values of the kinds of the parameters, which the arguments are lowered from with the codes
of the link. So a code among them is one of a function value of the type of the function that
applies it. -/
def Link.argsW (cd : Ty → Value → Int) (O : Oracle) (R : InputRead) (L : Link) (C : Codes)
    (Ts : List Ty) (xs xs' : List Value) : Prop :=
  Has (L.sig R).kinds (CodeTy O R L) (.tuple (Ts.map (paramKind L.τ (L.ds R) L.fg (L.cg R)))) (.TupleV xs) ∧
    ∃ xs'', canonDs xs'' = canonDs xs' ∧
      VKs (L.sig R).cmap C (Ts.map (paramKind L.τ (L.ds R) L.fg (L.cg R))) xs xs'' (linkCT O cd R L)

theorem argsRel_argsW {O : Oracle} {R : InputRead} {L : Link} {C : Codes} {Ts : List Ty} :
    ArgsRel (L.argsW cd O R C Ts) := by
  rintro xs us us' hs ⟨hH, xs'', h0, h1⟩
  refine ⟨hH, ?_⟩
  rcases hs with hs | hs
  · obtain ⟨ys, hy1, hy2⟩ := canonDs_sameArgs h0 hs
    exact ⟨ys, hy2, vks_sameArgs h1 hy1⟩
  · exact ⟨xs'', h0.trans hs, h1⟩

/-- The answers of `f`, where they are codes of function values that a graph `h` applies, as closures
that apply them. -/
def wrapF (o : Option (Id × Nat)) (f : List Value → Result Value) : List Value → Result Value :=
  match o with
  | none => f
  | some (h, n) => fun vs => match f vs with
    | .Ok (.IntV j) => .Ok (Inox.Lowered.mkClo h (Inox.Lowered.fnParams n) j)
    | r => r

theorem wrapF_congr {o : Option (Id × Nat)} {f : List Value → Result Value} {vs vs' : List Value}
    (h : f vs = f vs') : wrapF o f vs = wrapF o f vs' := by
  cases o <;> simp only [wrapF, h]

theorem wrapF_ok {o : Option (Id × Nat)} {f : List Value → Result Value} {vs : List Value}
    {v : Value} (h : wrapF o f vs = .Ok v) : ∃ u, f vs = .Ok u := by
  cases o with
  | none => exact ⟨v, h⟩
  | some p =>
    simp only [wrapF] at h
    split at h
    · next j hj => exact ⟨_, hj⟩
    · exact ⟨v, h⟩

theorem wrapF_stuck {o : Option (Id × Nat)} {f : List Value → Result Value} {vs : List Value}
    (h : f vs = .Stuck) : wrapF o f vs = .Stuck := by
  cases o <;> simp only [wrapF, h]

/-- The graph of the functions that applications of function values call, and of the functions
of no parameters that give the codes of the interpretations of uninterpreted functions. -/
noncomputable def appGraph (cd : Ty → Value → Int) (O : Oracle) (R : InputRead) (L : Link) (C : Codes)
    (D : List Data) : Graph := fun g =>
  match L.appTy R g with
  | some (.FunctionType Ts U) => some (wrapF (fnRes L.fg U)
      (appFun cd O R (L.sig R).cmap C (linkCT O cd R L) L.τ L.τs L.μ (L.ds R) L.fg (L.cg R) (L.argTyped R) (L.argsW cd O R C Ts) Ts U))
  | _ => match L.υ.find? (·.2 == g) with
    | some (f, _) => some fun _ =>
      .Ok (.IntV (cd (interpTy R (L.fn f) ((L.θs.lookup f).getD []))
        (interpAt R (L.fn f) ((L.θs.lookup f).getD []))))
    | none => ((mergeGraph O cd R L g).or (typingGraph cd O R L C D g)).or (gfGraph O R L g)

theorem fnRes_ib {fg : List (Ty × Id)} {B : Ty} (h : intOrBool B = true) : fnRes fg B = none := by
  cases B <;> first | rfl | cases h

/-- The graph of the applications whose results no graph applies. -/
theorem appGraph_app {O : Oracle} {R : InputRead} {L : Link} {C : Codes} {D : List Data} {g : Id}
    {Ts : List Ty} {U : Ty} (hT : L.appTy R g = some (.FunctionType Ts U))
    (hU : fnRes L.fg U = none) :
    appGraph cd O R L C D g =
      some (appFun cd O R (L.sig R).cmap C (linkCT O cd R L) L.τ L.τs L.μ (L.ds R) L.fg (L.cg R) (L.argTyped R)
        (L.argsW cd O R C Ts) Ts U) := by
  simp only [appGraph, hT, hU, wrapF]

/-- The sorts of the variables of the refinement of the result `y`, of type `B`, of a function
of the integer parameters `ps` (`qSort`). -/
def uSorts (ps : List Param) (y : Id) (B : Ty) (x : Id) : Option Bool :=
  if x = y then some (isBoolTy B) else if x ∈ param_ids ps then some false else none

/-- The refinement of the results of the calls of the function `g` of Logos that the
applications of the code of the interpretation of the uninterpreted function `f`, the result of
`c`, call: that of the result of the type of `f`, a dependent type of integers to integers or
Booleans, where the parameters of `g` are integers, the first one the code. -/
def unintRef (R : InputRead) (r : TermSteps) (f c g : Id) : Option ResultRef :=
  match R.unintTy f with
  | .PiType ps (.RefinementType y B p) =>
    if (param_types ps).all (· matches .IntegerType) && intOrBool B &&
        qSort (uSorts ps y B) p == some true && decide (y ∉ param_ids ps) &&
        decide ("$code" ∉ param_ids ps) && decide ("$code" ≠ y) &&
        (sigsR r).all (fun s => s.name != g || s.params.all (·.2 matches .IntegerType)) then
      some ⟨g, "$code" :: param_ids ps, y, some ("$code", c), p⟩
    else none
  | _ => none

/-- The refinements of the results of the calls of the functions of Logos that the applications
of the codes of the interpretations of the uninterpreted functions call. -/
def Link.resultRefs (L : Link) (R : InputRead) (r : TermSteps) : List ResultRef :=
  L.υ.filterMap fun (f, c) =>
    if (L.θs.lookup f).isNone then (L.ψ.lookup f).bind (unintRef R r f c) else none

/-- An integer of a predicate of the variables `xs`: a literal or one of them. -/
def pIntIn (xs : List Id) : Expr → Bool
  | .IntegerLiteral _ => true
  | .Variable z => decide (z ∈ xs)
  | _ => false

mutual
/-- A predicate of the integer variables `xs` that `pevalE` evaluates: comparisons of them and
of literals, their negations and literals. -/
def pBoolIn (xs : List Id) : Expr → Bool
  | .BooleanLiteral _ => true
  | .LessThan a b | .GreaterThan a b | .LessEquals a b | .GreaterEquals a b =>
    pIntIn xs a && pIntIn xs b
  | .Not a => pBoolIn xs a
  | .And es => pBoolIns xs es
  | _ => false

/-- `pBoolIn` of each conjunct. -/
def pBoolIns (xs : List Id) : List Expr → Bool
  | [] => true
  | e :: es => pBoolIn xs e && pBoolIns xs es
end

theorem pIntIn_eval {O : Oracle} {P : Program} {xs : List Id} {ρ : List (Id × Value)} {env : Env}
    (hρ : ∀ x ∈ xs, ∃ i, ρ.lookup x = some (.IntV i) ∧
      lookup_var (env_vars env) x = .Ok (.IntV i)) :
    ∀ a, pIntIn xs a = true →
      ∃ k, pevalE ρ a = some (.IntV k) ∧ ∀ fuel, eval O P true fuel env a = .Ok (.IntV k) := by
  intro a ha
  cases a with
  | IntegerLiteral k => exact ⟨k, rfl, fun _ => by simp [eval]⟩
  | Variable z =>
    simp only [pIntIn, decide_eq_true_eq] at ha
    obtain ⟨i, h1, h2⟩ := hρ z ha
    exact ⟨i, by simp [pevalE, h1], fun _ => by simp [eval, h2]⟩
  | _ => simp [pIntIn] at ha

mutual
/-- A predicate of `pBoolIn` has a Boolean value, the one `pevalE` gives it, where its variables
are integers. -/
theorem pBoolIn_eval {O : Oracle} {P : Program} {xs : List Id} {ρ : List (Id × Value)}
    {env : Env} (hρ : ∀ x ∈ xs, ∃ i, ρ.lookup x = some (.IntV i) ∧
      lookup_var (env_vars env) x = .Ok (.IntV i)) :
    ∀ q, pBoolIn xs q = true →
      ∃ b, pevalE ρ q = some (.BoolV b) ∧ ∀ fuel, eval O P true fuel env q = .Ok (.BoolV b)
  | .BooleanLiteral b, _ => ⟨b, rfl, fun _ => by simp [eval]⟩
  | .LessThan a b, h => by
    simp only [pBoolIn, Bool.and_eq_true] at h
    obtain ⟨m, hm, em⟩ := pIntIn_eval (O := O) (P := P) hρ a h.1
    obtain ⟨k, hk, ek⟩ := pIntIn_eval (O := O) (P := P) hρ b h.2
    exact ⟨decide (m < k), by simp [pevalE, hm, hk],
      fun fuel => by simp [eval, em fuel, ek fuel, arith_lt]⟩
  | .GreaterThan a b, h => by
    simp only [pBoolIn, Bool.and_eq_true] at h
    obtain ⟨m, hm, em⟩ := pIntIn_eval (O := O) (P := P) hρ a h.1
    obtain ⟨k, hk, ek⟩ := pIntIn_eval (O := O) (P := P) hρ b h.2
    exact ⟨decide (k < m), by simp [pevalE, hm, hk],
      fun fuel => by simp [eval, em fuel, ek fuel, arith_lt]⟩
  | .LessEquals a b, h => by
    simp only [pBoolIn, Bool.and_eq_true] at h
    obtain ⟨m, hm, em⟩ := pIntIn_eval (O := O) (P := P) hρ a h.1
    obtain ⟨k, hk, ek⟩ := pIntIn_eval (O := O) (P := P) hρ b h.2
    exact ⟨!decide (k < m), by simp [pevalE, hm, hk],
      fun fuel => by simp [eval, em fuel, ek fuel, arith_lt, arith_le]⟩
  | .GreaterEquals a b, h => by
    simp only [pBoolIn, Bool.and_eq_true] at h
    obtain ⟨m, hm, em⟩ := pIntIn_eval (O := O) (P := P) hρ a h.1
    obtain ⟨k, hk, ek⟩ := pIntIn_eval (O := O) (P := P) hρ b h.2
    exact ⟨!decide (m < k), by simp [pevalE, hm, hk],
      fun fuel => by simp [eval, em fuel, ek fuel, arith_lt, arith_le]⟩
  | .Not a, h => by
    simp only [pBoolIn] at h
    obtain ⟨b, hb, eb⟩ := pBoolIn_eval (O := O) (P := P) hρ a h
    exact ⟨!b, by simp [pevalE, hb], fun fuel => by simp [eval, eval_bool, eb fuel]⟩
  | .And es, h => by
    simp only [pBoolIn] at h
    obtain ⟨b, hb, eb⟩ := pBoolIns_eval (O := O) (P := P) hρ es h
    exact ⟨b, by simp [pevalE, hb], fun fuel => by simp [eval, eb fuel]⟩

/-- `pBoolIn_eval` of a conjunction. -/
theorem pBoolIns_eval {O : Oracle} {P : Program} {xs : List Id} {ρ : List (Id × Value)}
    {env : Env} (hρ : ∀ x ∈ xs, ∃ i, ρ.lookup x = some (.IntV i) ∧
      lookup_var (env_vars env) x = .Ok (.IntV i)) :
    ∀ es, pBoolIns xs es = true →
      ∃ b, pevalAnd ρ es = some (.BoolV b) ∧ ∀ fuel, eval_and O P true fuel env es = .Ok (.BoolV b)
  | [], _ => ⟨true, rfl, fun _ => by simp [eval_and]⟩
  | e :: es, h => by
    simp only [pBoolIns, Bool.and_eq_true] at h
    obtain ⟨b1, hb1, eb1⟩ := pBoolIn_eval (O := O) (P := P) hρ e h.1
    obtain ⟨b2, hb2, eb2⟩ := pBoolIns_eval (O := O) (P := P) hρ es h.2
    refine ⟨b1 && b2, by simp [pevalAnd, hb1, hb2], fun fuel => ?_⟩
    rw [eval_and, eval_bool, eb1 fuel]
    cases b1 <;> simp [eb2 fuel]
end

mutual
/-- The predicate `e` of `pBoolIn` where its variables are the expressions that `σ` gives them. -/
def substI (σ : List (Id × Expr)) : Expr → Expr
  | .Variable z => (σ.lookup z).getD (.Variable z)
  | .LessThan a b => .LessThan (substI σ a) (substI σ b)
  | .GreaterThan a b => .GreaterThan (substI σ a) (substI σ b)
  | .LessEquals a b => .LessEquals (substI σ a) (substI σ b)
  | .GreaterEquals a b => .GreaterEquals (substI σ a) (substI σ b)
  | .Not a => .Not (substI σ a)
  | .And es => .And (substIs σ es)
  | e => e

/-- `substI` of each conjunct. -/
def substIs (σ : List (Id × Expr)) : List Expr → List Expr
  | [] => []
  | e :: es => substI σ e :: substIs σ es
end

/-- A call of a function of `fs` whose body is a predicate of its parameters of `pBoolIn`, to
integers of the variables `xs` (`pIntIn`). -/
def pCallIn (fs : List FunDef) (xs : List Id) : Expr → Bool
  | .FunctionInvocation f _ args => match lookup_fun fs f with
    | .Ok (.FunDef _ _ params _ _ body) =>
      args.length == params.length && args.all (pIntIn xs) && pBoolIn params body
    | _ => false
  | _ => false

/-- The body of the function of `fs` that `e` calls, at its arguments, where `e` is a call. -/
def inlineP (fs : List FunDef) : Expr → Expr
  | .FunctionInvocation f tps args => match lookup_fun fs f with
    | .Ok (.FunDef _ _ params _ _ body) => substI (params.zip args) body
    | _ => .FunctionInvocation f tps args
  | e => e

/-- A predicate of the integer variables `xs` that `pevalE` evaluates once the calls of the
functions of `fs` are their bodies (`inlineP`): one of `pBoolIn` or a call of `pCallIn`. -/
def pDomIn (fs : List FunDef) (xs : List Id) (q : Expr) : Bool :=
  pBoolIn xs q || pCallIn fs xs q

theorem substI_int {σ : List (Id × Expr)} {ρ ρ' : List (Id × Value)} {ps : List Id}
    (hσ : ∀ x ∈ ps, ∃ a, σ.lookup x = some a ∧ pevalE ρ a = ρ'.lookup x) :
    ∀ e, pIntIn ps e = true → pevalE ρ (substI σ e) = pevalE ρ' e := by
  intro e h
  cases e with
  | IntegerLiteral _ => rfl
  | Variable z =>
    simp only [pIntIn, decide_eq_true_eq] at h
    obtain ⟨a, ha, he⟩ := hσ z h
    simp [substI, ha, he, pevalE]
  | _ => simp [pIntIn] at h

mutual
theorem substI_bool {σ : List (Id × Expr)} {ρ ρ' : List (Id × Value)} {ps : List Id}
    (hσ : ∀ x ∈ ps, ∃ a, σ.lookup x = some a ∧ pevalE ρ a = ρ'.lookup x) :
    ∀ e, pBoolIn ps e = true → pevalE ρ (substI σ e) = pevalE ρ' e := by
  intro e h
  cases e with
  | BooleanLiteral _ => rfl
  | LessThan a b =>
    simp only [pBoolIn, Bool.and_eq_true] at h
    simp only [substI, pevalE, substI_int hσ a h.1, substI_int hσ b h.2]
  | GreaterThan a b =>
    simp only [pBoolIn, Bool.and_eq_true] at h
    simp only [substI, pevalE, substI_int hσ a h.1, substI_int hσ b h.2]
  | LessEquals a b =>
    simp only [pBoolIn, Bool.and_eq_true] at h
    simp only [substI, pevalE, substI_int hσ a h.1, substI_int hσ b h.2]
  | GreaterEquals a b =>
    simp only [pBoolIn, Bool.and_eq_true] at h
    simp only [substI, pevalE, substI_int hσ a h.1, substI_int hσ b h.2]
  | Not a =>
    simp only [pBoolIn] at h
    simp only [substI, pevalE, substI_bool hσ a h]
  | And es =>
    simp only [pBoolIn] at h
    simp only [substI, pevalE, substIs_bool hσ es h]
  | _ => simp [pBoolIn] at h

theorem substIs_bool {σ : List (Id × Expr)} {ρ ρ' : List (Id × Value)} {ps : List Id}
    (hσ : ∀ x ∈ ps, ∃ a, σ.lookup x = some a ∧ pevalE ρ a = ρ'.lookup x) :
    ∀ es, pBoolIns ps es = true → pevalAnd ρ (substIs σ es) = pevalAnd ρ' es
  | [], _ => rfl
  | e :: es, h => by
    simp only [pBoolIns, Bool.and_eq_true] at h
    simp only [substIs, pevalAnd, substI_bool hσ e h.1, substIs_bool hσ es h.2]
end

/-- Integers of `pIntIn` have their values in all fuels, those that `pevalE` gives them. -/
theorem pIntIn_list {O : Oracle} {P : Program} {xs : List Id} {ρ : List (Id × Value)} {env : Env}
    (hρ : ∀ x ∈ xs, ∃ i, ρ.lookup x = some (.IntV i) ∧
      lookup_var (env_vars env) x = .Ok (.IntV i)) :
    ∀ args : List Expr, args.all (pIntIn xs) = true → ∃ vs,
      List.Forall₂ (fun a v => pevalE ρ a = some v ∧ ∃ k, v = .IntV k) args vs ∧
      ∀ fuel, eval_list O P true fuel env args = .Ok vs
  | [], _ => ⟨[], .nil, fun _ => by simp [eval_list]⟩
  | a :: args, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨k, hk, ek⟩ := pIntIn_eval (O := O) (P := P) hρ a h.1
    obtain ⟨vs, hvs, evs⟩ := pIntIn_list (O := O) (P := P) hρ args h.2
    exact ⟨.IntV k :: vs, .cons ⟨hk, k, rfl⟩ hvs, fun fuel => by
      simp [eval_list, ek fuel, evs fuel]⟩

theorem lookup_zip_forall₂ {R : Expr → Value → Prop} {x : Id} :
    ∀ {ps : List Id} {args : List Expr} {vs : List Value}, List.Forall₂ R args vs →
      args.length = ps.length → x ∈ ps → ∃ a v, (ps.zip args).lookup x = some a ∧
        (ps.zip vs).lookup x = some v ∧ R a v
  | [], _, _, _, _, hx => by cases hx
  | _ :: _, [], _, .nil, hl, _ => by simp at hl
  | p :: ps, a :: args, v :: vs, .cons hav h, hl, hx => by
    by_cases hp : x = p
    · subst hp
      exact ⟨a, v, by simp, by simp, hav⟩
    · have hx' : x ∈ ps := by
        rcases List.mem_cons.mp hx with h' | h'
        · exact absurd h' hp
        · exact h'
      obtain ⟨a', v', h1, h2, h3⟩ := lookup_zip_forall₂ h (by simpa using hl) hx'
      have hne : (x == p) = false := by simpa using hp
      exact ⟨a', v', by simp [List.lookup_cons, hne, h1], by simp [List.lookup_cons, hne, h2], h3⟩

/-- A predicate of `pDomIn` has a Boolean value, the one `pevalE` gives it once its calls are
their bodies, with any positive fuel, where its variables are integers. -/
theorem pDomIn_eval {O : Oracle} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes}
    {xs : List Id} {ρ : List (Id × Value)}
    {env : Env} (hρ : ∀ x ∈ xs, ∃ i, ρ.lookup x = some (.IntV i) ∧
      lookup_var (env_vars env) x = .Ok (.IntV i)) :
    ∀ q, pDomIn fs xs q = true → ∃ b, pevalE ρ (inlineP fs q) = some (.BoolV b) ∧
      ∀ fuel, 0 < fuel → eval O (.Program fs cs ss is eqs ft) true fuel env q = .Ok (.BoolV b) := by
  intro q hq
  simp only [pDomIn, Bool.or_eq_true] at hq
  rcases hq with hq | hq
  · obtain ⟨b, hb, eb⟩ := pBoolIn_eval (O := O) (P := .Program fs cs ss is eqs ft) hρ q hq
    refine ⟨b, ?_, fun fuel _ => eb fuel⟩
    cases q <;> first | exact hb | simp [pBoolIn] at hq
  cases q with
  | FunctionInvocation f tps args =>
    cases hfd : lookup_fun fs f with
    | Ok fd =>
      cases fd with
      | FunDef g tparams params _ _ body =>
      simp only [pCallIn, hfd, Bool.and_eq_true, beq_iff_eq] at hq
      obtain ⟨⟨hl, ha⟩, hb⟩ := hq
      obtain ⟨vs, hvs, evs⟩ := pIntIn_list (O := O) (P := .Program fs cs ss is eqs ft) hρ args ha
      have hlv : params.length = vs.length := by rw [← hl, hvs.length_eq]
      obtain ⟨bs, hbs⟩ := bind_all_len params vs hlv
      have hρ' : ∀ x ∈ params, ∃ i, (params.zip vs).lookup x = some (.IntV i) ∧
          lookup_var (env_vars (Env.Env (bind_types tparams tps (env_types env)) bs)) x =
            .Ok (.IntV i) := by
        intro x hx
        obtain ⟨w, hw⟩ := bind_all_mem hbs hx
        obtain ⟨hz, -, -⟩ := bind_all_lookup hbs hw
        obtain ⟨a, v, -, h2, -, k, rfl⟩ := lookup_zip_forall₂ hvs hl hx
        rw [hz] at h2
        cases h2
        exact ⟨k, hz, hw⟩
      have hσ : ∀ x ∈ params, ∃ a, (params.zip args).lookup x = some a ∧
          pevalE ρ a = (params.zip vs).lookup x := by
        intro x hx
        obtain ⟨a, v, h1, h2, hpe, -⟩ := lookup_zip_forall₂ hvs hl hx
        exact ⟨a, h1, by rw [h2, hpe]⟩
      obtain ⟨b, hb', eb⟩ := pBoolIn_eval (O := O) (P := .Program fs cs ss is eqs ft) hρ' body hb
      refine ⟨b, ?_, fun fuel hf => ?_⟩
      · simp only [inlineP, hfd]
        rw [substI_bool hσ body hb, hb']
      · have hnf : ¬ fuel ≤ 0 := by omega
        simp only [eval, evs fuel, call, hnf, ↓reduceDIte, hfd, hbs]
        exact eb _
    | Stuck => simp [pCallIn, hfd] at hq
    | OutOfFuel => simp [pCallIn, hfd] at hq
  | _ => simp [pCallIn] at hq

/-- A variable of the bindings `bs` before those of `E` has its value in them, or in `E` where
it has none in them. -/
theorem lookup_append_env : ∀ {bs E : List Binding} {x : Id} {w : Value},
    lookup_var (append_env bs E) x = .Ok w →
      lookup_var bs x = .Ok w ∨ ((∀ w', lookup_var bs x ≠ .Ok w') ∧ lookup_var E x = .Ok w)
  | [], E, x, w, h => .inr ⟨fun w' h' => by simp [lookup_var] at h', by simpa [append_env] using h⟩
  | .Binding y v :: bs, E, x, w, h => by
    simp only [append_env] at h
    rw [lookup_var] at h
    split at h
    · next hx =>
      left
      subst hx
      rw [lookup_var]
      simpa using h
    · next hx =>
      rcases lookup_append_env h with h' | ⟨h1, h2⟩
      · left
        rw [lookup_var]
        simp only [hx, ↓reduceDIte]
        exact h'
      · right
        refine ⟨fun w' hw' => ?_, h2⟩
        rw [lookup_var] at hw'
        simp only [hx, ↓reduceDIte] at hw'
        exact h1 w' hw'

theorem lookup_append_env_ok : ∀ {bs E : List Binding} {x : Id} {w : Value},
    lookup_var bs x = .Ok w → lookup_var (append_env bs E) x = .Ok w
  | [], _, _, _, h => by simp [lookup_var] at h
  | .Binding y v :: bs, E, x, w, h => by
    simp only [append_env]
    rw [lookup_var] at h ⊢
    split at h
    · next hx => simp only [hx, ↓reduceDIte]; exact h
    · next hx => simp only [hx, ↓reduceDIte]; exact lookup_append_env_ok h

/-- The values of the variables of the query that `os` names, where they are the integers that
the variables of the input have in `E`. -/
theorem outerV_of {env : Env} {E : List Binding} : ∀ (os : List (Id × Id)),
    (∀ q ∈ os, ∃ i, lookup_var (env_vars env) q.2 = .Ok (.IntV i) ∧
      lookup_var E q.1 = .Ok (.IntV i)) →
    ∃ ρo, OuterV env os ρo ∧ ∀ o ∈ os.map Prod.fst, ∃ j,
      ρo.lookup o = some (.IntV j) ∧ lookup_var E o = .Ok (.IntV j)
  | [], _ => ⟨[], List.Forall₂.nil, fun _ h => by simp at h⟩
  | q :: os, h => by
    obtain ⟨i, h1, h2⟩ := h q List.mem_cons_self
    obtain ⟨ρo, hρ, hl⟩ := outerV_of os fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
    refine ⟨(q.1, .IntV i) :: ρo, List.Forall₂.cons ⟨rfl, h1⟩ hρ, fun o ho => ?_⟩
    by_cases hoq : o = q.1
    · subst hoq
      exact ⟨i, by simp, h2⟩
    · simp only [List.map_cons, List.mem_cons] at ho
      obtain ⟨j, hj, hE⟩ := hl o (ho.resolve_left hoq)
      refine ⟨j, ?_, hE⟩
      simp only [List.lookup_cons, show (o == q.1) = false from by simpa using hoq]
      exact hj

/-- The refinements of the results of the applications of the results of the applications of
the curried variables of function values, of integers to function values of integers to
refined integers: where the applications call the function of `ψ` of the variable, the
applications of their results call the function of `ψr`, whose parameters after the code are
integers, of the variable of the query of the variable. -/
def Link.appRefs2 (L : Link) (R : InputRead) (r : TermSteps) : List AppRef :=
  L.ψr.filterMap fun (x, g0) =>
    match R.funTys.lookup x, R.vars.lookup x, L.ψ.lookup x, L.ρ.lookup x with
    | some T'@(.FunctionType Ts (.FunctionType Ts' (.RefinementType y B p))), some T,
        some g1, some z =>
      if (fnRes L.fg (.FunctionType Ts' B)).isNone && intOrBool B && closedIn 100 [] T' &&
          tyEq 100 T (plainTy T') && Ts.all (· matches .IntegerType) &&
          Ts'.all (· matches .IntegerType) && pShape p && decide (y ≠ "$code") &&
          decide (y ≠ "$arg") && L.ψ.find? (·.2 == g1) == some (x, g1) &&
          L.ψr.find? (·.2 == g0) == some (x, g0) && L.ψ.all (·.2 != g0) &&
          (sigsR r).all (fun s => (s.name != g1 ||
            s.params.length == Ts.length + 1 && s.params.all (·.2 matches .IntegerType)) &&
            (s.name != g0 ||
              s.params.length == Ts'.length + 1 && s.params.all (·.2 matches .IntegerType))) then
        some ⟨g0, "$code" :: Ts'.map (fun _ => "$arg"), y, "$code", [g1], z, p, none, [], [], []⟩
      else none
    | _, _, _, _ => none

/-- The predicate of the domain of `Link.piRefM`: of the parameters `ys`, where `rwT` makes the
selections of components of the tuples among them variables, and of the integer variables of the
input `os`. -/
def piOkM (R : InputRead) (ps : List Param) (sn os ys : List Id) (q : Expr) : Bool :=
  match rwT (zsIn (tupsOf ps) ys) sn q with
  | some q' => pDomIn R.funs (intsOf ps ys ++ (selsOf (zsIn (tupsOf ps) ys)).map (·.1) ++ os) q'
  | none => false

/-- The conjunction of predicates, where there is one. -/
def andD : List Expr → Option Expr
  | [] => none
  | qs => some (.And qs)

theorem andD_some {qs : List Expr} {q : Expr} (h : andD qs = some q) : q = .And qs := by
  cases qs with
  | nil => cases h
  | cons _ _ => simp only [andD, Option.some.injEq] at h; exact h.symm

theorem andD_ne {qs : List Expr} (h : qs ≠ []) : andD qs = some (.And qs) := by
  cases qs with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

theorem pevalE_and {ρ : List (Id × Value)} {es : List Expr} :
    pevalE ρ (.And es) = pevalAnd ρ es := by
  simp [pevalE]

theorem pevalAnd_bool {ρ : List (Id × Value)} : ∀ {es : List Expr},
    (∀ e ∈ es, ∃ b, pevalE ρ e = some (.BoolV b)) → ∃ b, pevalAnd ρ es = some (.BoolV b)
  | [], _ => ⟨true, by simp [pevalAnd]⟩
  | e :: es, h => by
    obtain ⟨b, hb⟩ := h e List.mem_cons_self
    obtain ⟨c, hc⟩ := pevalAnd_bool (es := es) fun e' he => h e' (List.mem_cons_of_mem _ he)
    exact ⟨b && c, by simp [pevalAnd, hb, hc]⟩

theorem pevalAnd_true {ρ : List (Id × Value)} : ∀ {es : List Expr},
    pevalAnd ρ es = some (.BoolV true) → ∀ e ∈ es, pevalE ρ e = some (.BoolV true)
  | [], _, _, h => by cases h
  | e :: es, h, e', he' => by
    simp only [pevalAnd] at h
    split at h
    · next c d hc hd =>
      simp only [Option.some.injEq, Value.BoolV.injEq, Bool.and_eq_true] at h
      obtain ⟨rfl, rfl⟩ := h
      rcases List.mem_cons.mp he' with rfl | he'
      · exact hc
      · exact pevalAnd_true hd e' he'
    · cases h

/-- A signature whose first parameter is an integer, the code of a function value. -/
def codeFirst (s : Sig) : Bool :=
  match s.params with
  | (_, .IntegerType) :: _ => true
  | _ => false

/-- The types of function values without refinements, of parameters: Inox types the closures
that `ArgOf` gives them as they are. -/
def fnArgOk (T : Ty) : Bool :=
  (T matches .FunctionType _ _) && Inox.Lowered.tyEq 100 (erase T) T

/-- The types of the parameters of function values whose applications have refinements that the
query reads: those of `argOk`, and types of function values without refinements, of `H`. -/
def argOkF (H : Ty → Bool) (cs : List Constructor) (ss : List ADTSort) (T : Ty) : Bool :=
  argOk cs ss T || fnArgOk T && H T

theorem argOkF_base {cs : List Constructor} {ss : List ADTSort} {T : Ty}
    (h : argOkF H cs ss T = true) : baseTy T = T := by
  simp only [argOkF, Bool.or_eq_true] at h
  rcases h with h | h
  · exact argOk_base h
  · cases T <;> simp_all [fnArgOk, baseTy]

theorem isFnTy_argOkF {cs : List Constructor} {ss : List ADTSort} {T : Ty}
    (h : argOkF H cs ss T = true) (hf : isFnTy T = false) : argOk cs ss T = true := by
  simp only [argOkF, Bool.or_eq_true] at h
  rcases h with h | h
  · exact h
  · cases T <;> simp_all [fnArgOk, isFnTy]

/-- Inox types the arguments of `ArgT` of the types of `argOkF` as they are. -/
theorem has_type_argOkF {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {vars : List Binding} {a : Value} {T : Ty} (h : argOkF H R.ctors R.sorts T = true)
    (ha : ArgT O R H a T) : O.has_type R.program (.Env [] vars) a T = true := by
  cases hf : isFnTy T
  · exact has_type_arg hO hTW ha.1.1 (argTyOk_of (isFnTy_argOkF h hf))
  · simp only [argOkF, Bool.or_eq_true] at h
    rcases h with h | h
    · cases T <;> simp_all [argOk, isIntTup, argOk0, fieldPlain, isFnTy]
    · simp only [fnArgOk, Bool.and_eq_true] at h
      have h1 := ha.2 hf h.2 vars
      rwa [Inox.Lowered.tyEq_eq _ _ _ h.1.2] at h1

/-- The parameters of a type of function values of the types `Ts`, from the position `i`: of the
variables of their refinements, and of `$arg` and their positions otherwise. -/
def fnPsAux : Nat → List Ty → List Param
  | _, [] => []
  | i, T :: Ts => .Param (match T with
      | .RefinementType x _ _ => x
      | _ => "$arg" ++ toString i) T :: fnPsAux (i + 1) Ts

theorem fnPsAux_types : ∀ (i : Nat) (Ts : List Ty), param_types (fnPsAux i Ts) = Ts
  | _, [] => rfl
  | i, T :: Ts => by simp [fnPsAux, param_types, fnPsAux_types (i + 1) Ts]

/-- The function `g` applies function values of the type `T` without its refinements and dependency
(`plainTy`). -/
def Link.appAt (L : Link) (R : InputRead) (g : Id) (T : Ty) : Bool :=
  (L.appTy R g).any (tyEq 100 · (plainTy T))

theorem appAt_appTy {L : Link} {R : InputRead} {g : Id} {T : Ty} (h : L.appAt R g T = true) :
    L.appTy R g = some (plainTy T) := by
  obtain ⟨A, hA, he⟩ := (Option.any_eq_true ..).mp h
  rw [hA, Inox.Lowered.tyEq_eq _ _ _ he]

/-- The refinement of the results of the applications of a function value of a type `T'` of
parameters of `argOk` types to refined integers or Booleans that mentions no variable of the
input: the applications call the function `g1`, which applies function values of `T'`
(`Link.appAt`), at the term down the path `zp` of selections from the variable `z` of the query.
Where parameters are refined (`piNamesT` of `fnPsAux`), by predicates of them only, which may
select components of tuples of integers (`rwT`), they hold of the applications to arguments of
which the predicates hold. -/
def Link.fnRefM (L : Link) (R : InputRead) (r : TermSteps) (g1 : Id) (T' : Ty) (z : Id)
    (zp : List SelStep) : Option AppRef :=
  match T' with
  | .FunctionType Ts (.RefinementType y B p) =>
    match piNamesT (argOkF (L.argTyped R) R.ctors R.sorts) (fun ys q => piOkM R (fnPsAux 0 Ts)
        ((selsOf (tupsOf (fnPsAux 0 Ts))).map (·.1)) [] (ys.take 1) q) [] (fnPsAux 0 Ts) with
    | some d =>
      if intOrBool B && closedIn 100 [] T' && pShape p &&
          decide (y ≠ "$code") && decide (y ∉ param_ids (fnPsAux 0 Ts)) &&
          decide ("$code" ∉ param_ids (fnPsAux 0 Ts)) &&
          decide (param_ids (fnPsAux 0 Ts)).Nodup &&
          decide (y ∉ (selsOf (tupsOf (fnPsAux 0 Ts))).map (·.1)) &&
          decide ((selsOf (tupsOf (fnPsAux 0 Ts))).map (·.1)).Nodup &&
          ((selsOf (tupsOf (fnPsAux 0 Ts))).map (·.1)).all (fun n => decide (n ≠ "$code") &&
            decide (n ∉ param_ids (fnPsAux 0 Ts))) &&
          L.appAt R g1 T' &&
          (sigsR r).all (fun s => s.name != g1 || codeFirst s) then
        some ⟨g1, "$code" :: param_ids (fnPsAux 0 Ts), y, "$code", [], z, p,
          andD ((d.filterMap fun (_, q, ys) => rwT (zsIn (tupsOf (fnPsAux 0 Ts)) (ys.take 1))
            ((selsOf (tupsOf (fnPsAux 0 Ts))).map (·.1)) q).map (inlineP R.funs)),
          [], selsOf (tupsOf (fnPsAux 0 Ts)), zp⟩
      else none
    | none => none
  | _ => none

/-- The refinements of the results of the applications of the variables of function values, of
first-order parameters to refined integers (`Link.fnRefM`). -/
def Link.appRefs1 (L : Link) (R : InputRead) (r : TermSteps) : List AppRef :=
  L.ψ.filterMap fun (x, g1) =>
    match R.funTys.lookup x, R.vars.lookup x, L.ρ.lookup x with
    | some T', some T, some z =>
      if tyEq 100 T (plainTy T') && L.ψ.lookup x == some g1 then L.fnRefM R r g1 T' z [] else none
    | _, _, _ => none

/-- The integer variables of the input that the predicates of the type `T` of function values
may mention, with their variables of the query: none where its refinements mention no variable
of the input (`closedIn`), and those whose names aren't in `avoid` otherwise. -/
def Link.outerInts (L : Link) (R : InputRead) (T : Ty) (avoid : List Id) : List (Id × Id) :=
  if closedIn 100 [] T then [] else
    L.ρ.filter fun (o, z) => (R.vars.lookup o matches some .IntegerType) &&
      L.ρ.lookup o == some z && !decide (o ∈ avoid)

/-- The variables of `Link.outerInts` have the integers in the query that they have in the
environment of the typing. -/
theorem outerInts_spec {L : Link} {R : InputRead} {T : Ty} {avoid : List Id} {env : Env}
    {bs0 : List Binding}
    (ho : ∀ o z, L.ρ.lookup o = some z → R.vars.lookup o = some .IntegerType → ∃ i,
      lookup_var (env_vars env) z = .Ok (.IntV i) ∧ lookup_var bs0 o = .Ok (.IntV i)) :
    ∀ q ∈ L.outerInts R T avoid, q.1 ∉ avoid ∧ ∃ i,
      lookup_var (env_vars env) q.2 = .Ok (.IntV i) ∧
      lookup_var (tyEnv T bs0) q.1 = .Ok (.IntV i) := by
  intro q hq
  unfold Link.outerInts at hq
  split at hq
  · cases hq
  · next hcl =>
    obtain ⟨o, z⟩ := q
    obtain ⟨-, hc⟩ := List.mem_filter.mp hq
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hc
    obtain ⟨⟨hT, hz⟩, hav⟩ := hc
    have hT' : R.vars.lookup o = some .IntegerType := by
      revert hT
      cases R.vars.lookup o with
      | none => simp
      | some T => cases T <;> simp
    simp only [tyEnv, hcl, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hav, ho o z hz hT'⟩

/-- The refinement of the results of the applications of a function value of a dependent type `T'`
of parameters of `argOk` types to refined integers or Booleans: the applications call the function
`g1`, which applies function values of `T'` (`Link.appAt`), at the term down the path `zp` of
selections from the variable `z` of the query. Where parameters are
refined (`piNamesT`), by predicates that may mention them and the parameters before them, they
hold of the applications to arguments of which the predicates hold. The predicates are of the integer
parameters and the components of the tuples of integers (`rwT`), and may mention integer
variables of the input (`Link.outerInts`), which are those of the query that the link gives
them. -/
def Link.piRefM (L : Link) (R : InputRead) (r : TermSteps) (g1 : Id) (T' : Ty) (z : Id)
    (zp : List SelStep) : Option AppRef :=
  match T' with
  | .PiType ps (.RefinementType y B p) =>
    match piNamesT (argOkF (L.argTyped R) R.ctors R.sorts) (piOkM R ps ((selsOf (tupsOf ps)).map (·.1))
        ((L.outerInts R T' ("$code" :: param_ids ps)).map (·.1))) [] ps,
      rwT (tupsOf ps) ((selsOf (tupsOf ps)).map (·.1)) p with
    | some d, some p' =>
      if intOrBool B && pShapeA p' &&
          (pVarsA p').all (fun x => decide (x = y ∨ x ∈ intsP ps ∨
            x ∈ (selsOf (tupsOf ps)).map (·.1) ∨
            x ∈ (L.outerInts R T' ("$code" :: param_ids ps)).map (·.1))) &&
          decide (y ≠ "$code") && decide (y ∉ param_ids ps) &&
          decide ("$code" ∉ param_ids ps) && decide (param_ids ps).Nodup &&
          decide (y ∉ (selsOf (tupsOf ps)).map (·.1)) &&
          decide ((selsOf (tupsOf ps)).map (·.1)).Nodup &&
          ((selsOf (tupsOf ps)).map (·.1)).all (fun n => decide (n ≠ "$code") &&
            decide (n ∉ param_ids ps) &&
            decide (n ∉ (L.outerInts R T' ("$code" :: param_ids ps)).map (·.1))) &&
          L.appAt R g1 T' &&
          (sigsR r).all (fun s => s.name != g1 || codeFirst s) then
        some ⟨g1, "$code" :: param_ids ps, y, "$code", [], z, p',
          andD ((d.filterMap fun (_, q, ys) => rwT (zsIn (tupsOf ps) ys)
            ((selsOf (tupsOf ps)).map (·.1)) q).map (inlineP R.funs)),
          L.outerInts R T' ("$code" :: param_ids ps), selsOf (tupsOf ps), zp⟩
      else none
    | _, _ => none
  | _ => none

/-- The refinements of the results of the applications of the variables of function values of a
dependent type to refined integers, whose refinements may be of the parameters
(`Link.piRefM`). -/
def Link.appRefsPiV (L : Link) (R : InputRead) (r : TermSteps) : List AppRef :=
  L.ψ.filterMap fun (x, g1) =>
    match R.funTys.lookup x, R.vars.lookup x, L.ρ.lookup x with
    | some T', some T, some z =>
      if tyEq 100 T (plainTy T') && L.ψ.lookup x == some g1 then L.piRefM R r g1 T' z []
      else none
    | _, _, _ => none

/-- The path of selections from the variable `z` of the query of a variable of the input of type
`T0`, given the path `zp` of selections from its value: `zp` where the link lowers the variable
plainly, and where it lowers the tuple to the construction of its tuple datatype by the
constructor `c` (`Link.td`), the selection of its component `j` is that of the field `j` of `c`.
-/
def Link.tdPath (L : Link) (D : List Data) (z : Id) (T0 : Ty) (zp : List SelStep) :
    Option (List SelStep) :=
  match L.td.lookup z with
  | none => some zp
  | some (c, _) => match T0, zp, findCtor D c with
    | .TupleType _, .tup j :: ps, some (d, i, _) => some (.adt d.name i j :: ps)
    | _, _, _ => none

/-- The selection of the field `j` of a construction is that of the component `j` of the tuple of
its fields. -/
theorem selPathV_adt_tup {D : List Data} {s : Id} {i j : Nat} {ps : List SelStep} {c : Id}
    {ws : List Value} {w1 : Value} :
    SelPathV D (.adt s i j :: ps) (.ADTV c [] ws) w1 → SelPathV D (.tup j :: ps) (.TupleV ws) w1 := by
  rintro ⟨c', vs, d, fs, w, h, -, -, hj, hp⟩
  cases h
  exact ⟨_, w, rfl, hj, hp⟩

/-- The refinements of the results of the applications of the function values that are components
of variables of the input, of tuples and of fields of datatypes at any nesting (`pathsFrom`,
`pathTy`), to refined integers or Booleans (`Link.piRefM`, `Link.fnRefM`): the applications call
a function that applies function values of the type of the component, at the term down the path of
selections (`selPathOf`) from the variable of the query of the variable of the input, which the
link lowers plainly. -/
def Link.appRefsPath (L : Link) (R : InputRead) (r : TermSteps) : List AppRef :=
  let gs := L.ψ.map Prod.snd ++ L.wa.map Prod.fst
  R.vars.flatMap fun (b, _) =>
    match L.ρ.lookup b, R.vars.lookup b with
    | some z, some T0 =>
      if !isFunArrow T0 && (smKind L.τ (L.ds R) T0).isNone && (wrapTy L.τ T0).isNone then
        (pathsFrom R 4 (.Variable b)).flatMap fun p =>
          match pathTy R 1000 p, selPathOf R (L.sig R).cmap (dataOf r) 1000 p with
          | some T', some (b', zp) =>
            if b' == b && isArrow T' then
              match L.tdPath (dataOf r) z T0 zp with
              | some zp' => gs.filterMap fun g => (L.piRefM R r g T' z zp').or (L.fnRefM R r g T' z zp')
              | none => []
            else []
          | _, _ => []
      else []
    | _, _ => []

/-- The refinements of the results of the applications of function values of a dependent type
of variables of the input, and of function values of their components (`Link.appRefsPiV`,
`Link.appRefsPath`). -/
def Link.appRefsPi (L : Link) (R : InputRead) (r : TermSteps) : List AppRef :=
  L.appRefsPiV R r ++ L.appRefsPath R r

/-- The refinements of the results of the applications of the witnesses of quantifiers over
function values of a dependent type or not, to refined integers (`Link.piRefM`,
`Link.fnRefM`): those of the
negated quantifiers that are conjuncts of the constraints, which have witnesses where the
constraints hold (`adtWitOk`), whose types mention no variable of the input, and whose variables
of the query `ω` gives, which are variables of the query of no variable of the input. -/
def Link.appRefsW (L : Link) (R : InputRead) (r : TermSteps) : List AppRef :=
  -- the function that applies the function values of a witness: that of `ψ`, or the one of `wa`
  -- of their type (`wg`)
  let ws := L.ω.filterMap fun (x, z) => if L.ψ.any (·.1 == x) then none else
    (((L.wkeys R).lookup z).bind (fnTyGraph (L.wg R))).map (x, ·)
  (L.ψ ++ ws).filterMap fun (x, g1) =>
    match L.ω.lookup x with
    | some z => match (L.wkeys R).lookup z, L.xTy R x with
      | some T', some T =>
        if (L.pre z).isNone && adtWitOk R L z && closedIn 100 [] T' &&
            isArrow T' && tyEq 100 T (plainTy T') &&
            (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).any (·.1 == z) then
          (L.piRefM R r g1 T' z []).or (L.fnRefM R r g1 T' z [])
        else none
      | _, _ => none
    | none => none

/-- The refinements of the results of the applications of the variables of function values
that the query has as codes (`Link.appRefs1`, `Link.appRefsPi`), of the applications of their
results (`Link.appRefs2`), and of those of witnesses (`Link.appRefsW`). -/
def Link.appRefsC (L : Link) (R : InputRead) (r : TermSteps) : List AppRef :=
  L.appRefs1 R r ++ L.appRefsPi R r ++ L.appRefs2 R r ++ L.appRefsW R r

/-- A function `s` of the query applies the function values of the type of the closures that
the link lowers a variable to, through the function `h` of `fnT` of `n` arguments (a dispatcher
of the reading with the hints for function values): its first parameter is a function value of
as many arguments to integers, whose closures that call `h` the typing of the link types
(`linkHs`), its result is an integer, and every function of the query of its name is a
dispatcher that no equation defines. -/
def dispOk (R : InputRead) (r : TermSteps) (L : Link) (h : Id) (n : Nat) (s : Sig) : Bool :=
  s.app && (s.ret matches .IntegerType) && (sigsOf r.equations).all (·.name != s.name) &&
    match s.params.map Prod.snd, L.appTy R h with
    | .FunctionType As B :: As', some (.FunctionType _ U) =>
      As.length == n && As'.length == n && (B matches .IntegerType) &&
        resOk (dataOf r) L.μ L.τ L.τs (L.ds R) R.fo U B
    | _, _ => false

/-- The refinements of the results of the applications of the variables of function values
that the link lowers to closures that apply their values through a function `h` of `fnT` (the
reading with the hints for function values), of first-order parameters to refined integers
(`Link.fnRefM`): the query applies them through its dispatchers (`dispOk`), whose first argument
is then the closure of the variable `z` of the query. -/
def Link.appRefsT (L : Link) (R : InputRead) (r : TermSteps) : List AppRef :=
  L.ψ.flatMap fun (x, h) =>
    match L.fnT.lookup h, R.funTys.lookup x, R.vars.lookup x, L.ρ.lookup x with
    | some n, some T', some T, some z =>
      if tyEq 100 T (plainTy T') && L.ψ.lookup x == some h then
        match L.fnRefM R r h T' z [] with
        | some e =>
          let ss := (sigsR r).filter (·.app)
          (ss.filter fun s => (sigsR r).all fun s' => s'.name != s.name || dispOk R r L h n s').map
            fun s => { e with g := s.name }
        | none => []
      else []
    | _, _, _, _ => []

/-- The refinements of the results of the applications of function values (`Link.appRefsC`,
`Link.appRefsT`). -/
def Link.appRefs (L : Link) (R : InputRead) (r : TermSteps) : List AppRef :=
  L.appRefsC R r ++ L.appRefsT R r

/-- What `lamWfB` checks. -/
def LamWf (R : InputRead) (Γ : List (Id × Ty)) (e : Expr) (T : Ty) : Prop :=
  lamClosedIn (Γ.map Prod.fst) [] e = true ∧
    ∃ gt, instances_ok R.program gt gt = true ∧ tcE R.ctors R.sorts (instL gt) []
      (ctxL (Γ.map fun p => .Param p.1 (erase p.2))) e = some (erase T)

theorem lamWfB_spec {R : InputRead} {Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    (h : lamWfB R Γ e T = true) : LamWf R Γ e T := by
  simp only [lamWfB, Bool.and_eq_true] at h
  obtain ⟨hc, h⟩ := h
  refine ⟨hc, _, lamGt_ok R e, ?_⟩
  split at h
  · next U hU => rw [hU, (ebeq_iff_r (erase_erase T)).mp h]
  · cases h

/-- The types that the body of a lambda of `Link.lc` gives the variables `as` that it captures. -/
def Link.laCtx (L : Link) (R : InputRead) (as : List (Id × Id)) : List (Id × Ty) :=
  as.map fun p => (p.1, (L.laTy R p.1).getD .IntegerType)

theorem laVal_none {cd : Ty → Value → Int} {R : InputRead} {r : TermSteps} {L : Link}
    {bs : List Binding} {AW : List (Id × Value)} {p : Id × Id} (h : L.ψ.lookup p.1 = none)
    (hp : L.pre p.2 = none) (hT : ∀ T, (L.wkeys R).lookup p.2 = some T → T = .IntegerType) :
    laVal cd R r L bs AW p = awVal cd R L AW p.2 := by
  simp only [laVal, h, hp, awVal, Option.isSome_none, Bool.false_eq_true, ite_false]
  cases AW.lookup p.2 with
  | some v => rfl
  | none => cases hw : (L.wkeys R).lookup p.2 with
    | none => rfl
    | some T => cases hT T hw; rfl

/-- A lambda that the link names by a constant (`Link.lm`): it captures only the variables
of `Link.la`, of the types of `Link.laTy`, names no type parameter and has no lets around it, and
it is applied through a function `h` of `fnT` of as many arguments, whose type is its own
(`lamWfB`). -/
def lamCheck (R : InputRead) (L : Link) : Id × List Param × Expr × Id → Bool
  | (c, ps, b, h) =>
    (L.ld.lookup c).isNone &&
    L.fnT.lookup h == some ps.length &&
    match L.appTy R h with
    | some (.FunctionType Ts U) =>
      Inox.Lowered.tysEqB (erase_all (param_types ps)) (erase_all Ts) &&
      R.extOk (.FunctionType Ts U) &&
      lamWfB R (L.laCtx R ((L.la.lookup c).getD [])) (.Lambda ps b) (.FunctionType Ts U)
    | _ => false

/-- A lambda whose closures' codes the link names by a constant (`Link.lc`): the constant is an
integer of the query that names nothing else, the variables that it captures are those of
`lamFree`, and the lambda is of `lamCheck`, compared through a dispatcher `h` of codes, of `ψ`
and not of `fnT`. Whatever types the variables that it captures have, its closures have one code over
values of the codes of theirs, since it type checks (`letsFn_code`). -/
def lcCheck (R : InputRead) (r : TermSteps) (L : Link) : Id × List Param × Expr × Id → Bool
  | (c, ps, b, h) =>
    let as := (L.la.lookup c).getD []
    ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup c matches some .IntegerType) &&
    (L.pre c).isNone && ((L.wkeys R).lookup c).isNone && (L.appTy R c).isNone &&
    L.υ.all (·.2 != c) && L.mg.all (fun m => m.h != c && m.c != c) &&
    L.cs.all (·.1 != c) && L.φ.all (·.2 != c) && r.equations.all (fun e => (sigOf e).name != c) &&
    (freeSigs r).all (·.name != c) && (L.lm.lookup c).isNone && L.fps.all (·.1 != c) &&
    as.all (laCheck R r L) &&
    decide (as.map Prod.fst).Nodup &&
    (L.ld.lookup c).isNone &&
    (L.fnT.lookup h).isNone &&
    match L.appTy R h with
    | some (.FunctionType Ts U) =>
      Inox.Lowered.tysEqB (erase_all (param_types ps)) (erase_all Ts) &&
      R.extOk (.FunctionType Ts U) &&
      lamWfB R (L.laCtx R as) (.Lambda ps b) (.FunctionType Ts U)
    | _ => false

theorem lcCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {c : Id} {ps : List Param}
    {b : Expr} {h : Id} (hc : lcCheck R r L (c, ps, b, h) = true) :
    (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup c = some .IntegerType ∧ L.pre c = none ∧
    (L.wkeys R).lookup c = none ∧ L.appTy R c = none ∧ (∀ p ∈ L.υ, p.2 ≠ c) ∧
    (∀ m ∈ L.mg, m.h ≠ c ∧ m.c ≠ c) ∧ (∀ p ∈ L.cs, p.1 ≠ c) ∧ (∀ p ∈ L.φ, p.2 ≠ c) ∧
    (∀ e ∈ r.equations, (sigOf e).name ≠ c) ∧ (∀ s ∈ freeSigs r, s.name ≠ c) ∧
    L.lm.lookup c = none ∧ (∀ q ∈ L.fps, q.1 ≠ c) ∧
    (∀ p ∈ (L.la.lookup c).getD [], LaOk R r L p) ∧
    (((L.la.lookup c).getD []).map Prod.fst).Nodup ∧
    L.ld.lookup c = none ∧
    L.fnT.lookup h = none ∧ ∃ Ts U, L.appTy R h = some (.FunctionType Ts U) ∧
      Inox.Lowered.tysEqB (erase_all (param_types ps)) (erase_all Ts) = true ∧
      R.extOk (.FunctionType Ts U) = true ∧
      LamWf R (L.laCtx R ((L.la.lookup c).getD [])) (.Lambda ps b) (.FunctionType Ts U) := by
  simp only [lcCheck, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
    Option.isNone_iff_eq_none, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv, h0⟩, h00⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, hlm⟩, hfp⟩, h8⟩, h9⟩,
    hsc⟩, hfT⟩, hty⟩ := hc
  refine ⟨?_, h0, h00, h1, h2, h3, h4, h5, h6, h7, hlm, hfp, fun p hp => ?_, h9, hsc, hfT, ?_⟩
  · revert hv
    cases (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup c with
    | none => simp
    | some T => cases T <;> simp
  · exact laCheck_spec (h8 p hp)
  · split at hty
    · next Ts U hT =>
      simp only [Bool.and_eq_true] at hty
      obtain ⟨⟨hpe, hexc⟩, hib⟩ := hty
      exact ⟨Ts, U, hT, hpe, hexc, lamWfB_spec hib⟩
    · cases hty

/-- A lambda that the certificate lifts to a function `c` of the query (`Link.lf`): every
function of the query of that name is of integers to an integer and neither applies function
values nor says where applications fail, `c` names nothing else of the link, the variables that
the lambda captures are of the types of `laTy`, and the lambda is as in `lcCheck`, with the lets
of `ld` around it, which can be moved into it (`letsIn`). -/
def lfCheck (R : InputRead) (r : TermSteps) (L : Link) : Id × List Param × Expr × Id → Bool
  | (c, ps, b, h) =>
    let as := (L.la.lookup c).getD []
    let ds := (L.ld.lookup c).getD []
    (freeSigs r).all (fun s => s.name != c || !s.app && !s.fail && (s.ret matches .IntegerType) &&
      s.params.all (fun p => plainQField (plainDatas (dataOf r)) p.2) &&
      (plainDatas (dataOf r)).all (plainData (dataOf r) (plainDatas (dataOf r)))) &&
    (L.appTy R c).isNone &&
    L.υ.all (·.2 != c) && L.mg.all (fun m => m.h != c && m.c != c) &&
    L.cs.all (·.1 != c) && L.φ.all (·.2 != c) && r.equations.all (fun e => (sigOf e).name != c) &&
    (L.lm.lookup c).isNone && (L.lc.lookup c).isNone && L.fps.all (·.1 != c) &&
    as.all (fun p => (L.laTy R p.1).isSome) &&
    decide (as.map Prod.fst).Nodup &&
    letsIn ps ds &&
    (L.fnT.lookup h).isNone &&
    match L.appTy R h with
    | some (.FunctionType Ts U) =>
      Inox.Lowered.tysEqB (erase_all (param_types ps)) (erase_all Ts) &&
      R.extOk (.FunctionType Ts U) &&
      lamWfB R (L.laCtx R as) (Inox.Lowered.letsE ds (.Lambda ps b)) (.FunctionType Ts U) &&
      lamWfB R (L.laCtx R as) (.Lambda ps (Inox.Lowered.letsE ds b)) (.FunctionType Ts U)
    | _ => false

/-- A variable that a lambda of the link captures: one that `capG` doesn't read as a function
value, or a function value of `laTy`. -/
def LaW (R : InputRead) (L : Link) (p : Id × Id) : Prop :=
  L.capG R p.1 = none ∧ (L.laTy R p.1).isSome = true ∨ ∃ g Ts U, L.capG R p.1 = some g ∧
    L.appTy R g = some (.FunctionType Ts U) ∧ L.laTy R p.1 = some (.FunctionType Ts U)

theorem laW_of_laOk {R : InputRead} {r : TermSteps} {L : Link} {p : Id × Id}
    (h : LaOk R r L p) : LaW R L p := by
  rcases h with ⟨hn, hl, -⟩ | ⟨g, Ts, U, hg, hA, hl, -⟩
  · exact .inl ⟨hn, hl⟩
  · exact .inr ⟨g, Ts, U, Link.capG_some hg, hA, hl⟩

/-- A variable that `laTy` gives a type is as `LaW` asks. -/
theorem laW_of_laTy {R : InputRead} {L : Link} {p : Id × Id} (h : (L.laTy R p.1).isSome = true) :
    LaW R L p := by
  cases hg : L.capG R p.1 with
  | none => exact .inl ⟨hg, h⟩
  | some g =>
    obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp h
    have hT' := hT
    simp only [Link.laTy, hg] at hT'
    split at hT'
    · next Ts U hA => cases hT'; exact .inr ⟨g, Ts, U, hg, hA, hT⟩
    · cases hT'

/-- What the link says of a lambda `c` that it names by a constant, in either reading, with the
lets around it, of its captured variables and of its type: of `lamCheck`, of `lcCheck` and of
`lfCheck`. -/
def LamTOk (R : InputRead) (L : Link) (c : Id) (ps : List Param) (b : Expr) (h : Id) : Prop :=
  (∀ p ∈ (L.la.lookup c).getD [], LaW R L p) ∧
  (((L.la.lookup c).getD []).map Prod.fst).Nodup ∧
  letsIn ps ((L.ld.lookup c).getD []) = true ∧
  ∃ Ts U, L.appTy R h = some (.FunctionType Ts U) ∧
    LamWf R (L.laCtx R ((L.la.lookup c).getD []))
      (Inox.Lowered.letsE ((L.ld.lookup c).getD []) (.Lambda ps b)) (.FunctionType Ts U) ∧
    LamWf R (L.laCtx R ((L.la.lookup c).getD []))
      (.Lambda ps (Inox.Lowered.letsE ((L.ld.lookup c).getD []) b)) (.FunctionType Ts U)

theorem lamTOk_of_lm {R : InputRead} {r : TermSteps} {L : Link} {c : Id} {ps : List Param}
    {b : Expr} {h : Id} (hla : ∀ p ∈ (L.la.lookup c).getD [], LaOk R r L p)
    (hnd : (((L.la.lookup c).getD []).map Prod.fst).Nodup)
    (hc : lamCheck R L (c, ps, b, h) = true) : L.ld.lookup c = none ∧ LamTOk R L c ps b h := by
  simp only [lamCheck, Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
  obtain ⟨⟨hld, -⟩, hty⟩ := hc
  split at hty
  · next Ts U hT =>
    simp only [Bool.and_eq_true] at hty
    obtain ⟨-, hib⟩ := hty
    exact ⟨hld, fun p hp => laW_of_laOk (hla p hp), hnd, by rw [hld]; rfl, Ts, U, hT,
      by rw [hld]; exact lamWfB_spec hib, by rw [hld]; exact lamWfB_spec hib⟩
  · cases hty

theorem lamTOk_of_lc {R : InputRead} {r : TermSteps} {L : Link} {c : Id} {ps : List Param}
    {b : Expr} {h : Id} (hc : lcCheck R r L (c, ps, b, h) = true) : LamTOk R L c ps b h := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hwit, hnd, hld, -, Ts, U, hT, -, -, hwf⟩ :=
    lcCheck_spec hc
  exact ⟨fun p hp => laW_of_laOk (hwit p hp), hnd, by rw [hld]; rfl, Ts, U, hT,
    by rw [hld]; exact hwf, by rw [hld]; exact hwf⟩

theorem lfCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {c : Id} {ps : List Param}
    {b : Expr} {h : Id} (hc : lfCheck R r L (c, ps, b, h) = true) :
    (∀ s ∈ freeSigs r, s.name = c → s.app = false ∧ s.fail = false ∧ s.ret = .IntegerType ∧
      (∀ p ∈ s.params, plainQField (plainDatas (dataOf r)) p.2 = true) ∧
      (plainDatas (dataOf r)).all (plainData (dataOf r) (plainDatas (dataOf r))) = true) ∧
    L.appTy R c = none ∧ (∀ p ∈ L.υ, p.2 ≠ c) ∧
    (∀ m ∈ L.mg, m.h ≠ c ∧ m.c ≠ c) ∧ (∀ p ∈ L.cs, p.1 ≠ c) ∧ (∀ p ∈ L.φ, p.2 ≠ c) ∧
    (∀ e ∈ r.equations, (sigOf e).name ≠ c) ∧
    L.lm.lookup c = none ∧ L.lc.lookup c = none ∧ (∀ q ∈ L.fps, q.1 ≠ c) ∧
    (∀ p ∈ (L.la.lookup c).getD [], (L.laTy R p.1).isSome = true) ∧
    (((L.la.lookup c).getD []).map Prod.fst).Nodup ∧
    letsIn ps ((L.ld.lookup c).getD []) = true ∧
    L.fnT.lookup h = none ∧ ∃ Ts U, L.appTy R h = some (.FunctionType Ts U) ∧
      Inox.Lowered.tysEqB (erase_all (param_types ps)) (erase_all Ts) = true ∧
      R.extOk (.FunctionType Ts U) = true ∧
      LamWf R (L.laCtx R ((L.la.lookup c).getD []))
        (Inox.Lowered.letsE ((L.ld.lookup c).getD []) (.Lambda ps b)) (.FunctionType Ts U) ∧
      LamWf R (L.laCtx R ((L.la.lookup c).getD []))
        (.Lambda ps (Inox.Lowered.letsE ((L.ld.lookup c).getD []) b)) (.FunctionType Ts U) := by
  simp only [lfCheck, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
    Option.isNone_iff_eq_none, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hlm⟩, hlc⟩, hfp⟩, hψ⟩, hnd⟩,
    hsc⟩, hfT⟩, hty⟩ := hc
  refine ⟨fun s hs' he => ?_, h1, h2, h3, h4, h5, h6, hlm, hlc, hfp, hψ, hnd, hsc, hfT, ?_⟩
  · have := hs s hs'
    simp only [he, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
      List.all_eq_true] at this
    obtain ⟨⟨⟨⟨ha, hf⟩, hr⟩, hp⟩, hS⟩ := this
    refine ⟨ha, hf, ?_, hp, List.all_eq_true.mpr hS⟩
    revert hr; cases s.ret <;> simp
  · split at hty
    · next Ts U hT =>
      simp only [Bool.and_eq_true] at hty
      obtain ⟨⟨⟨hpe, hexc⟩, hib⟩, hib'⟩ := hty
      exact ⟨Ts, U, hT, hpe, hexc, lamWfB_spec hib, lamWfB_spec hib'⟩
    · cases hty

theorem lamTOk_of_lf {R : InputRead} {r : TermSteps} {L : Link} {c : Id} {ps : List Param}
    {b : Expr} {h : Id} (hc : lfCheck R r L (c, ps, b, h) = true) : LamTOk R L c ps b h := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hψ, hnd, hds, -, Ts, U, hT, -, -, hwf⟩ :=
    lfCheck_spec hc
  exact ⟨fun p hp => laW_of_laTy (hψ p hp), hnd, hds, Ts, U, hT, hwf⟩

/-- A lambda of `Link.lr`: it is as `lrNamed` says, and it type checks at the type of the dispatcher
of its constant, as the lambda of the constant does. The constant has no lets around its lambda. -/
def lrCheck (R : InputRead) (L : Link) : Id × List Param × Expr → Bool
  | (c, ps, b) =>
    let as := (L.la.lookup c).getD []
    lrNamed L (c, ps, b) && lamClosedIn (as.map Prod.fst) ps b && (L.ld.lookup c).isNone &&
    match (L.lm.lookup c <|> (L.lc.lookup c <|> L.lf.lookup c)).bind fun q => L.appTy R q.2.2 with
    | some (.FunctionType Ts U) => lamWfB R (L.laCtx R as) (.Lambda ps b) (.FunctionType Ts U)
    | _ => false

theorem lrCheck_spec {R : InputRead} {L : Link} {c h : Id} {ps ps0 : List Param} {b b0 : Expr}
    (hc : lrCheck R L (c, ps, b) = true)
    (hl : (L.lm.lookup c <|> (L.lc.lookup c <|> L.lf.lookup c)) = some (ps0, b0, h)) :
    L.ld.lookup c = none ∧ lamClosedIn (((L.la.lookup c).getD []).map Prod.fst) ps b = true ∧
      Inox.Alpha.lamAlpha ps b ps0 b0 = true ∧
      ∃ Ts U, L.appTy R h = some (.FunctionType Ts U) ∧
        LamWf R (L.laCtx R ((L.la.lookup c).getD [])) (.Lambda ps b) (.FunctionType Ts U) := by
  simp only [lrCheck, lrNamed, hl, Option.bind_some, Bool.and_eq_true,
    Option.isNone_iff_eq_none] at hc
  obtain ⟨⟨⟨⟨ha, -⟩, hsc⟩, hld⟩, hty⟩ := hc
  split at hty
  · next Ts U hT => exact ⟨hld, hsc, ha, Ts, U, hT, lamWfB_spec hty⟩
  · cases hty

/-- `Link.appRefs` of the link of the input to the query, of the functions of the query: a
refinement of the applications of another function is of no term of the query. -/
def appRefsOf (R : InputRead) (r : TermSteps) (L : Link) : List AppRef :=
  (L.appRefs R r).filter fun e => (sigsR r).any (·.name == e.g)

/-- A link that lowers function variables to closures (`Link.fnT`) assumes no refinements of the
results of calls, which the reading with the hints for function values doesn't allow (`NoApp`),
and none of the results of the applications of function values that the query has as codes
(`Link.appRefsC`) that are applications of a function of the query. The refinements of the
applications of the closures by the dispatchers (`Link.appRefsT`) hold in either reading. -/
def fnTCheck (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  (L.lm.all (lamCheck R L) && L.lc.all (lcCheck R r L)) &&
    (r.fns.ords.isEmpty && (L.lf.all (lfCheck R r L) && L.lr.all (lrCheck R L))) &&
    (L.fnT.isEmpty && r.fns.apps.isEmpty ||
      ((L.appRefsC R r).filter fun e => (sigsR r).any (·.name == e.g)).isEmpty &&
        (L.resultRefs R r).isEmpty)

/-- The types of the graphs that the link applies typed function variables through (`fnT`): the
graph `h` gives values of type `B` when it is the graph of the applications of a function
variable whose results the query has as values of `B` (`Link.fitsAt`). The typing of function values that the
link theorem picks (`mkTyping`) types the closures that call these graphs. -/
def linkHs (R : InputRead) (r : TermSteps) (L : Link) (_As : List Ty) (B : Ty) (h : Id) : Prop :=
  ∃ Ts U, L.appTy R h = some (.FunctionType Ts U) ∧ L.fitsAt R r h B U = true

theorem withRefs_appRefs {R : InputRead} {r : TermSteps} (L : Link) :
    (L.withRefs R r).appRefs R r = L.appRefs R r := rfl

theorem withRefs_resultRefs {R : InputRead} {r : TermSteps} (L : Link) :
    (L.withRefs R r).resultRefs R r = L.resultRefs R r := rfl

/-- `Link.resultRefs` of the link of the input to the query. -/
def resultRefsOf (R : InputRead) (r : TermSteps) (L : Link) : List ResultRef :=
  L.resultRefs R r

theorem lookup_interpretation_some : ∀ {is : List Interpretation} {f : Id} {tps : List Ty}
    {ps : List Id} {b : Expr}, Interpretation.Interpretation f tps ps b ∈ is →
      ∃ i, lookup_interpretation is f tps = .Ok i
  | [], _, _, _, _, h => by cases h
  | .Interpretation g us ps' b' :: is, f, tps, ps, b, h => by
    rw [lookup_interpretation]
    split
    · exact ⟨_, rfl⟩
    · next hne =>
      rcases List.mem_cons.mp h with h | h
      · simp only [Interpretation.Interpretation.injEq] at h
        exact absurd ⟨h.1, h.2.1⟩ hne
      · exact lookup_interpretation_some h

theorem lookup_append_some {l l' : List (Id × Value)} {x : Id} {w : Value}
    (h : l.lookup x = some w) : (l ++ l').lookup x = some w := by
  induction l with
  | nil => simp at h
  | cons q l ih =>
    obtain ⟨a, b⟩ := q
    by_cases hx : x = a
    · subst hx; simpa [List.lookup] using h
    · simp only [List.cons_append, List.lookup, show (x == a) = false from by simpa using hx] at h ⊢
      exact ih h

theorem lookup_append_none {l l' : List (Id × Value)} {x : Id}
    (h : l.lookup x = none) : (l ++ l').lookup x = l'.lookup x := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    obtain ⟨a, b⟩ := q
    by_cases hx : x = a
    · subst hx; simp [List.lookup] at h
    · simp only [List.cons_append, List.lookup, show (x == a) = false from by simpa using hx] at h ⊢
      exact ih h

/-- Integers of integer types are values of them, and related to themselves as values of their
kinds. -/
theorem ints_typed {cs : List Constructor} {ss : List ADTSort} {K : CMap}
    {C : Codes} {τ : List (Id × Id)} {CT : DCodes} :
    ∀ {as : List Value} {Ts : List Ty}, (∀ a ∈ as, ∃ i, a = .IntV i) →
      (∀ T ∈ Ts, T = .IntegerType) → as.length = Ts.length →
      List.Forall₂ (fun x T => OfTy cs ss T x) as Ts ∧ VKs K C (Ts.map (paramKind τ ds fg cg)) as as CT
  | [], [], _, _, _ => ⟨.nil, trivial⟩
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: as, T :: Ts, ha, hT, h => by
    obtain ⟨i, rfl⟩ := ha a List.mem_cons_self
    have hT0 := hT T List.mem_cons_self
    subst hT0
    obtain ⟨h1, h2⟩ := ints_typed (cs := cs) (ss := ss) (K := K) (C := C) (τ := τ) (CT := CT)
      (fun a h => ha a (List.mem_cons_of_mem _ h)) (fun T h => hT T (List.mem_cons_of_mem _ h))
      (by simpa using h)
    exact ⟨.cons (.int i) h1, ⟨⟨_, rfl⟩, rfl⟩, h2⟩

/-- Integers are arguments of parameters of integers, related to themselves as `Link.argsW` asks. -/
theorem argsW_ints {cd : Ty → Value → Int} {O : Oracle} {R : InputRead} {L : Link} {C : Codes}
    {as : List Value} {Ts : List Ty} (ha : ∀ a ∈ as, ∃ i, a = .IntV i)
    (hT : ∀ T ∈ Ts, T = .IntegerType) (hl : as.length = Ts.length) : L.argsW cd O R C Ts as as := by
  refine ⟨?_, as, rfl, (ints_typed (cs := R.ctors) (ss := R.sorts) (CT := linkCT O cd R L) ha hT hl).2⟩
  induction as generalizing Ts with
  | nil => cases Ts with
    | nil => exact .tupleNil
    | cons => simp at hl
  | cons a as ih => cases Ts with
    | nil => simp at hl
    | cons T Ts =>
      obtain ⟨i, rfl⟩ := ha a List.mem_cons_self
      obtain rfl := hT T List.mem_cons_self
      have h1 : Has (L.sig R).kinds (CodeTy O R L)
          (paramKind L.τ (L.ds R) L.fg (L.cg R) .IntegerType) (.IntV i) :=
        .int i
      exact .tupleCons h1 (ih (fun a h => ha a (List.mem_cons_of_mem _ h))
        (fun T h => hT T (List.mem_cons_of_mem _ h)) (by simpa using hl))

theorem hasVs_ints {D : List Data} : ∀ {as : List Value} {Ts : List Ty},
    List.Forall₂ (HasV D) as Ts → (∀ T ∈ Ts, T = .IntegerType) → ∀ a ∈ as, ∃ i, a = .IntV i
  | [], _, _, _, a, h => by cases h
  | a :: as, T :: Ts, .cons h hs, hT, a', ha' => by
    rcases List.mem_cons.mp ha' with rfl | ha'
    · rw [hT T List.mem_cons_self] at h
      exact hasV_int h
    · exact hasVs_ints hs (fun T h => hT T (List.mem_cons_of_mem _ h)) a' ha'

/-- A value without function values in it, as `contains_function` tells. -/
theorem cloFree_has {v : Value} (h : CloFree v) : contains_function v = false := by
  induction h with
  | @prim w hp => cases w <;> simp_all [IsPrim, contains_function]
  | adt _ ih => simp only [contains_function]; exact any_contains_function_false ih
  | tuple _ ih => simp only [contains_function]; exact any_contains_function_false ih

/-- A value of a sort of `elemData` has no function values in it. -/
theorem elemData_noClo {L : Link} {R : InputRead} {s : Id} {v : Value}
    (hd : L.ds R s = true) (hv : OfTy R.ctors R.sorts (.ADTType s []) v) :
    contains_function v = false := by
  obtain ⟨⟨hdk, hsr, hnm, hta⟩, -⟩ := elemData_spec hd
  simp only [Link.dataKind, Bool.and_eq_true, List.contains_iff_mem] at hdk
  obtain ⟨⟨hsS, hS⟩, -⟩ := hdk
  refine cloFree_has (cloFree_plain hS hv ?_)
  simp [plainField, Link.ins, hsr, hnm, hsS, hta, Inox.Lowered.tysEqB, Inox.tysBeq]

theorem appFun_ty {O : Oracle} {R : InputRead} {D : List Data} {K : CMap}
    {C : Codes} {M : List (Ty × Id)} {τ τs : List (Id × Id)} {fo : Ty → Bool} {Ts : List Ty}
    {U T' : Ty}
    (hM : dataMapOk R.ctors R.sorts K D M = true) (hF : FoData D)
    (hDs : DataHasV cd K R.ctors R.sorts D τ τs M ds)
    (hU : resOk D M τ τs ds fo U T' = true) (vs : List Value) (v : Value)
    {W : List Value → List Value → Prop}
    (h : appFun cd O R K C CT τ τs M ds fg cg H W Ts U vs = .Ok v) : HasV D v T' := by
  unfold appFun at h
  split at h
  · split at h
    · next hh =>
      cases h
      obtain ⟨_, _, _, _, _, hr, -⟩ := hh.choose_spec
      exact resOk_lower hM hF hDs hU hr
    · cases h
  · cases h

/-- The applications of function values of results of function values have integers, the
codes of the results. -/
theorem appFun_fn {O : Oracle} {R : InputRead} {K : CMap} {C : Codes}
    {τ τs : List (Id × Id)} {μ : List (Ty × Id)} {Ts Ts1 : List Ty} {U1 : Ty} (vs : List Value) (v : Value)
    {W : List Value → List Value → Prop}
    (h : appFun cd O R K C CT τ τs μ ds fg cg H W Ts (.FunctionType Ts1 U1) vs = .Ok v) : ∃ i, v = .IntV i := by
  unfold appFun at h
  split at h
  · split at h
    · next hh =>
      cases h
      obtain ⟨_, _, _, _, _, hr, -⟩ := hh.choose_spec
      generalize hh.choose = w at hr ⊢
      cases hr
      simp [lowerR, canonD, lowC, lowerIn, wrapTy, lowerT]
    · cases h
  · cases h

/-- Where an application of function values of results of function values has a value, it is
that of the application of the value of the code to values related to the arguments. -/
theorem appFun_ok_fn {O : Oracle} {R : InputRead} {K : CMap}
    {C : Codes} {τ τs : List (Id × Id)} {μ : List (Ty × Id)} {Ts Ts1 : List Ty} {U1 : Ty} {j : Int}
    {xs' : List Value} {v : Value}
    {W : List Value → List Value → Prop}
    (h : appFun cd O R K C CT τ τs μ ds fg cg H W Ts (.FunctionType Ts1 U1) (.IntV j :: xs') = .Ok v) :
    ∃ w r xs, TypedCodeOf O R.program cd (.FunctionType Ts (.FunctionType Ts1 U1)) w j ∧ (∃ xs'', canonDs xs'' = canonDs xs' ∧ VKs K C (Ts.map (paramKind τ ds fg cg)) xs xs'' CT) ∧
      List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts ∧
      (∃ n, apply O R.program true n w xs = .Ok r) ∧
      List.Forall₂ (fun x T => TR O R.program (erase T) x x) xs Ts ∧ W xs xs' := by
  simp only [appFun] at h
  split at h
  · next hh =>
    obtain ⟨xs, h1, h2, hS, ⟨w, n, hbw, h3⟩, -, hW⟩ := hh.choose_spec
    exact ⟨w, _, xs, hbw, h1, args_ofTy (args_of_argT h2), ⟨n, h3⟩, hS, hW⟩
  · cases h

/-- Where an application of function values has a value, it is the lowering of that of the
application of a value of the code to values related to the arguments. -/
theorem appFun_ok {O : Oracle} {R : InputRead} {K : CMap}
    {C : Codes} {τ τs : List (Id × Id)} {μ : List (Ty × Id)} {Ts : List Ty} {U : Ty} {j : Int}
    {xs' : List Value} {v : Value}
    {W : List Value → List Value → Prop}
    (h : appFun cd O R K C CT τ τs μ ds fg cg H W Ts U (.IntV j :: xs') = .Ok v) :
    ∃ w r xs, TypedCodeOf O R.program cd (.FunctionType Ts U) w j ∧ (∃ xs'', canonDs xs'' = canonDs xs' ∧ VKs K C (Ts.map (paramKind τ ds fg cg)) xs xs'' CT) ∧
      List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts ∧
      (∃ n, apply O R.program true n w xs = .Ok r) ∧ OfTy R.ctors R.sorts U r ∧
      List.Forall₂ (fun x T => TR O R.program (erase T) x x) xs Ts ∧ W xs xs' := by
  simp only [appFun] at h
  split at h
  · next hh =>
    obtain ⟨xs, h1, h2, hS, ⟨w, n, hbw, h3⟩, h4, hW⟩ := hh.choose_spec
    exact ⟨w, _, xs, hbw, h1, args_ofTy (args_of_argT h2), ⟨n, h3⟩, h4, hS, hW⟩
  · cases h

/-- `appFun_ok`, with the arguments of the types of the parameters as `ArgT` asks: function
values among them are of their types as Inox types them. -/
theorem appFun_okA {O : Oracle} {R : InputRead} {K : CMap}
    {C : Codes} {τ τs : List (Id × Id)} {μ : List (Ty × Id)} {Ts : List Ty} {U : Ty} {j : Int}
    {xs' : List Value} {v : Value}
    {W : List Value → List Value → Prop}
    (h : appFun cd O R K C CT τ τs μ ds fg cg H W Ts U (.IntV j :: xs') = .Ok v) :
    ∃ w r xs, TypedCodeOf O R.program cd (.FunctionType Ts U) w j ∧ (∃ xs'', canonDs xs'' = canonDs xs' ∧ VKs K C (Ts.map (paramKind τ ds fg cg)) xs xs'' CT) ∧
      List.Forall₂ (ArgT O R H) xs Ts ∧
      (∃ n, apply O R.program true n w xs = .Ok r) ∧ OfTy R.ctors R.sorts U r ∧
      v = lowerR R.ctors R.sorts cd K τ τs μ U r ∧
      List.Forall₂ (fun x T => TR O R.program (erase T) x x) xs Ts ∧ W xs xs' := by
  simp only [appFun] at h
  split at h
  · next hh =>
    obtain ⟨xs, h1, h2, hS, ⟨w, n, hbw, h3⟩, h4, hW⟩ := hh.choose_spec
    simp only [Result.Ok.injEq] at h
    exact ⟨w, _, xs, hbw, h1, h2, ⟨n, h3⟩, h4, h.symm, hS, hW⟩
  · cases h

/-- `appFun` answers with the lowering of the value of an application whose function value has
the code `j` and whose arguments are related to `xs'`, where all such applications that have
values have values lowered alike: for codes by classes, values of one class at `U`. -/
theorem appFun_appL {O : Oracle} {R : InputRead} {K : CMap}
    {C : Codes} {τ τs : List (Id × Id)} {μ : List (Ty × Id)} {Ts : List Ty} {U : Ty} {j : Int} {w : Value}
    {xs xs' : List Value} {n : Int} {r : Value} (hw : TypedCodeOf O R.program cd (.FunctionType Ts U) w j)
    (hdet : ∀ w0 xs0 n0 r0, TypedCodeOf O R.program cd (.FunctionType Ts U) w0 j →
      (∃ xs'', canonDs xs'' = canonDs xs' ∧ VKs K C (Ts.map (paramKind τ ds fg cg)) xs0 xs'' CT) →
      List.Forall₂ (ArgT O R H) xs0 Ts →
      apply O R.program true n0 w0 xs0 = .Ok r0 →
        lowerR R.ctors R.sorts cd K τ τs μ U r0 = lowerR R.ctors R.sorts cd K τ τs μ U r)
    (hvr : VKs K C (Ts.map (paramKind τ ds fg cg)) xs xs' CT)
    (hxs : List.Forall₂ (ArgT O R H) xs Ts)
    (hxsS : List.Forall₂ (fun x T => TR O R.program (erase T) x x) xs Ts)
    {W : List Value → List Value → Prop} (hW : W xs xs')
    (ha : apply O R.program true n w xs = .Ok r) (hr : OfTy R.ctors R.sorts U r) :
    appFun cd O R K C CT τ τs μ ds fg cg H W Ts U (.IntV j :: xs') = .Ok (lowerR R.ctors R.sorts cd K τ τs μ U r) := by
  have h : ∃ r, ∃ xs, (∃ xs'', canonDs xs'' = canonDs xs' ∧ VKs K C (Ts.map (paramKind τ ds fg cg)) xs xs'' CT) ∧
      List.Forall₂ (ArgT O R H) xs Ts ∧
      List.Forall₂ (fun x T => TR O R.program (erase T) x x) xs Ts ∧
      (∃ w n, TypedCodeOf O R.program cd (.FunctionType Ts U) w j ∧ apply O R.program true n w xs = .Ok r) ∧ OfTy R.ctors R.sorts U r ∧ W xs xs' :=
    ⟨r, xs, ⟨xs', rfl, hvr⟩, hxs, hxsS, ⟨w, n, hw, ha⟩, hr, hW⟩
  simp only [appFun]
  rw [dite_eq_left_of_eq_true (eq_true h)]
  obtain ⟨xs0, hvr0, hxs0, -, ⟨w0, m, hb0, hm⟩, _⟩ := h.choose_spec
  rw [hdet w0 xs0 m _ hb0 hvr0 hxs0 hm]

/-- `appFun` answers with the lowering of the value of an application whose function value has
the code `j` and whose arguments are related to `xs'`, where all such applications that have
values have the same one. -/
theorem appFun_app' {O : Oracle} {R : InputRead} {K : CMap}
    {C : Codes} {τ τs : List (Id × Id)} {μ : List (Ty × Id)} {Ts : List Ty} {U : Ty} {j : Int} {w : Value}
    {xs xs' : List Value} {n : Int} {r : Value} (hw : TypedCodeOf O R.program cd (.FunctionType Ts U) w j)
    (hdet : ∀ w0 xs0 n0 r0, TypedCodeOf O R.program cd (.FunctionType Ts U) w0 j →
      (∃ xs'', canonDs xs'' = canonDs xs' ∧ VKs K C (Ts.map (paramKind τ ds fg cg)) xs0 xs'' CT) →
      List.Forall₂ (ArgT O R H) xs0 Ts →
      apply O R.program true n0 w0 xs0 = .Ok r0 → r0 = r)
    (hvr : VKs K C (Ts.map (paramKind τ ds fg cg)) xs xs' CT)
    (hxs : List.Forall₂ (ArgT O R H) xs Ts)
    (hxsS : List.Forall₂ (fun x T => TR O R.program (erase T) x x) xs Ts)
    {W : List Value → List Value → Prop} (hW : W xs xs')
    (ha : apply O R.program true n w xs = .Ok r) (hr : OfTy R.ctors R.sorts U r) :
    appFun cd O R K C CT τ τs μ ds fg cg H W Ts U (.IntV j :: xs') = .Ok (lowerR R.ctors R.sorts cd K τ τs μ U r) :=
  appFun_appL hw (fun w0 xs0 n0 r0 hb hv hx hm => by rw [hdet w0 xs0 n0 r0 hb hv hx hm])
    hvr hxs hxsS hW ha hr

theorem appFun_app {O : Oracle} {R : InputRead} {K : CMap}
    {C : Codes} {τ τs : List (Id × Id)} {μ : List (Ty × Id)} {Ts : List Ty} {U : Ty} {j : Int} {w : Value}
    {xs xs' : List Value} {n : Int} {r : Value} (hw : TypedCodeOf O R.program cd (.FunctionType Ts U) w j)
    (hTs : ∀ T ∈ Ts, intOrBool T = true)
    (hdet : ∀ w0 n0 r0, TypedCodeOf O R.program cd (.FunctionType Ts U) w0 j → apply O R.program true n0 w0 xs = .Ok r0 → r0 = r)
    (hvr : VKs K C (Ts.map (paramKind τ ds fg cg)) xs xs' CT)
    (hxs : List.Forall₂ (ArgT O R H) xs Ts)
    (hxsS : List.Forall₂ (fun x T => TR O R.program (erase T) x x) xs Ts)
    {W : List Value → List Value → Prop} (hW : W xs xs')
    (ha : apply O R.program true n w xs = .Ok r) (hr : OfTy R.ctors R.sorts U r) :
    appFun cd O R K C CT τ τs μ ds fg cg H W Ts U (.IntV j :: xs') = .Ok (lowerR R.ctors R.sorts cd K τ τs μ U r) :=
  appFun_app' hw (fun w0 xs0 n0 r0 hb0 ⟨_, hc, hvr0⟩ hxs0 hm => by
    have := args_ib_unique hTs (args_ofTy (args_of_argT hxs))
      (args_ofTy (args_of_argT hxs0)) hvr hc hvr0
    subst this
    exact hdet w0 n0 r0 hb0 hm) hvr hxs hxsS hW ha hr

theorem codes_some {O : Oracle} {P : Program} {cd : Ty → Value → Int} {j : Int} {B : Value → Prop}
    (h : codesT O P cd j = some B) {u : Value} (hu : B u) : ∃ T, CodeOf O P cd T u j := by
  cases h; exact hu

theorem mkClo_inj {h : Id} {ps ps' : List Param} {j j' : Int} (he : mkClo h ps j = mkClo h ps' j') :
    j = j' := by
  simp only [mkClo, Value.ClosureV.injEq, Expr.FunctionInvocation.injEq, List.cons.injEq,
    Expr.IntegerLiteral.injEq] at he
  exact he.2.1.2.2.1

/-- A function value at a kind of a dispatcher `h` is lowered to a code that stands for it at the type
of `h`. -/
theorem vk_codeOf {K : CMap} {O : Oracle} {cd : Ty → Value → Int} {R : InputRead}
    {L : Link} {k : LK} {h : Id} (hk : k = .code h ∨ ∃ n, k = .fn h n) {ps : List Param} {b : Expr}
    {e : Env} {u' : Value}
    (hu : VK K (codesT O R.program cd) k (.ClosureV ps b e) u' (linkCT O cd R L)) :
    ∃ j, CodeOf O R.program cd (L.dTy R h) (.ClosureV ps b e) j ∧
      (u' = .IntV j ∧ k = .code h ∨ ∃ qs, u' = mkClo h qs j) := by
  rcases hk with rfl | ⟨n, rfl⟩
  · obtain ⟨_, _, _, j, B, h, rfl, hj, hb⟩ := vk_code_clo hu
    cases h
    exact ⟨j, codeOf_codesAt hj hb, .inl ⟨rfl, rfl⟩⟩
  · obtain ⟨j, ps', hv, rfl, -⟩ := hu
    cases hv with
    | mk hj hb => exact ⟨j, codeOf_codesAt hj hb, .inr ⟨ps', rfl⟩⟩

/-- A closure at the kind of a dispatcher is lowered to an integer or a closure, which its normal
form is. -/
theorem vk_fn_canonD {K : CMap} {C : Codes} {CT : DCodes} {k : LK} {h : Id}
    (hk : k = .code h ∨ ∃ n, k = .fn h n) {ps : List Param} {b : Expr} {e : Env} {u v : Value}
    (hu : VK K C k (.ClosureV ps b e) u CT) (hc : canonD u = canonD v) : v = u := by
  rcases hk with rfl | ⟨n, rfl⟩
  · obtain ⟨_, _, _, j, _, -, rfl, -⟩ := vk_code_clo hu
    exact eq_int_of_canonD hc
  · obtain ⟨j, ps', -, rfl, -⟩ := hu
    exact eq_clo_of_canonD (by simpa only [mkClo] using hc)

/-- Function values of the erased type of a dispatcher `h`, lowered at a kind of `h` to one value, are
of one class at that type, with codes by classes. -/
theorem csame_of_vk {K : CMap} {cd : Ty → Value → Int} {R : InputRead} {L : Link}
    {O : Oracle} (hC : ClassCodes O R.program cd) {k : LK} {h : Id}
    (hk : k = .code h ∨ ∃ n, k = .fn h n) {u w u' : Value}
    (hu : VK K (codesT O R.program cd) k u u' (linkCT O cd R L))
    (hw : VK K (codesT O R.program cd) k w u' (linkCT O cd R L))
    (hcu : ∃ ps b e, u = .ClosureV ps b e) (hcw : ∃ ps b e, w = .ClosureV ps b e)
    (tu : TCV O R.program (erase (L.dTy R h)) u) (tw : TCV O R.program (erase (L.dTy R h)) w) :
    CSame O R.program (erase (L.dTy R h)) u w := by
  obtain ⟨ps, b, e, rfl⟩ := hcu
  obtain ⟨qs, c, f, rfl⟩ := hcw
  obtain ⟨j, hj, h1⟩ := vk_codeOf hk hu
  obtain ⟨j', hj', h2⟩ := vk_codeOf hk hw
  obtain rfl : j = j' := by
    rcases h1 with ⟨rfl, -⟩ | ⟨qs1, rfl⟩ <;> rcases h2 with ⟨h2, -⟩ | ⟨qs2, h2⟩
    · exact Value.IntV.inj h2
    · cases h2
    · cases h2
    · exact mkClo_inj h2
  exact codeOf_csame hC hj hj' tu tw

section
variable {O : Oracle} {R : InputRead} {L : Link}

/-- `argL_csame` at a type of `Link.argP`. -/
theorem argP_csame
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' →
      (L.sig R).cmap d tps' = some c' → c = d)
    {C : Codes} {CT CT' : DCodes}
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true)
    {T : Ty} (hT : L.argP R T = true) {x y a b : Value} (hx : OfTy R.ctors R.sorts T x)
    (hy : OfTy R.ctors R.sorts T y)
    (h1 : VK (L.sig R).cmap C (argK L.τ (L.ds R) (L.cg R) T) x a CT)
    (h2 : VK (L.sig R).cmap C (argK L.τ (L.ds R) (L.cg R) T) y b CT')
    (hc : canonD a = canonD b) : CSame O R.program (erase T) x y := by
  rw [argL_argK hT] at h1 h2
  have hR : RichIn (L.ds R) (pCs R.program) (pSs R.program) (L.sig R).cmap.kinds (L.foE R) R.fo :=
    richIn_link L R fun _ h => h
  exact argL_csame (P := R.program) (dsIn_link L R) hR
    (fun i h => Bool.or_eq_true_iff.mpr (.inl h)) hK (foCtors_link hS) hS (fun _ h => h) hT hx hy h1 h2 hc

/-- Function values at a kind of a dispatcher that are lowered at the codes of the link to
values of the same normal form are of one class. -/
theorem fn_csame {cd : Ty → Value → Int} (hC : ClassCodes O R.program cd) {K : CMap} {k : LK} {g : Id}
    (hk : k = .code g ∨ ∃ n, k = .fn g n) {x y a b : Value} (ha : VK K (codesT O R.program cd) k x a (linkCT O cd R L))
    (hb : VK K (codesT O R.program cd) k y b (linkCT O cd R L)) (hc : canonD a = canonD b) (hx : ∃ ps b e, x = .ClosureV ps b e)
    (hy : ∃ ps b e, y = .ClosureV ps b e) (tx : TCV O R.program (erase (L.dTy R g)) x)
    (ty : TCV O R.program (erase (L.dTy R g)) y) :
    CSame O R.program (erase (L.dTy R g)) x y := by
  obtain ⟨_, _, _, rfl⟩ := id hy
  obtain rfl := vk_fn_canonD hk hb hc.symm
  exact csame_of_vk hC hk ha hb hx hy tx ty

/-- Values at a kind and a type of `Link.classOk` that are lowered at the codes of the
link to values of the same normal form are of one class. -/
theorem classOk_csame
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' →
      (L.sig R).cmap d tps' = some c' → c = d)
    {cd : Ty → Value → Int} (hC : ClassCodes O R.program cd)
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true)
    {k : LK} {U : Ty} (hk : L.classOk R k U = true) {x y a b : Value} (hx : TCV O R.program U x)
    (hy : TCV O R.program U y) (ha : VK (L.sig R).cmap (codesT O R.program cd) k x a (linkCT O cd R L))
    (hb : VK (L.sig R).cmap (codesT O R.program cd) k y b (linkCT O cd R L)) (hc : canonD a = canonD b) :
    CSame O R.program U x y := by
  refine ck_csame (fun _ _ _ => instAt_ok) hK (link_kindsFn L R) (foCtors_link hS)
    (fun {k Ts U x y a b} hf tx ty h1 h2 hc => ?_) _ (Nat.lt_succ_self _) hk hx hy ha hb hc
  have hclo : ∀ {v : Value}, TCV O R.program (.FunctionType Ts U) v → ∃ ps b e, v = .ClosureV ps b e :=
    fun hv => by
      cases hv with
      | base h => simp [baseV] at h
      | clo => exact ⟨_, _, _, rfl⟩
  have key : ∀ {g : Id}, (k = .code g ∨ ∃ n, k = .fn g n) → (match L.appTy R g with
      | some T => Inox.Lowered.tyEq 100 (.FunctionType Ts U) (erase T)
      | none => false) = true → CSame O R.program (.FunctionType Ts U) x y := fun {g} hk hf => by
    split at hf
    · next T hT =>
      have hdT : .FunctionType Ts U = erase (L.dTy R g) := by
        rw [Inox.Lowered.tyEq_eq _ _ _ hf]; simp [Link.dTy, hT]
      have h := fn_csame hC hk h1 h2 hc (hclo tx) (hclo ty) (hdT ▸ tx) (hdT ▸ ty)
      rwa [← hdT] at h
    · cases hf
  unfold Link.fnAt at hf
  split at hf
  · exact key (.inl rfl) hf
  · exact key (.inr ⟨_, rfl⟩) hf
  · cases hf

mutual
/-- Values of a type of `argN` that are lowered at the codes of the link to values of the
same normal form are of one class. -/
theorem argN_csame
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' →
      (L.sig R).cmap d tps' = some c' → c = d)
    {cd : Ty → Value → Int} (hC : ClassCodes O R.program cd)
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true) :
    ∀ {T : Ty}, L.argN R T = true → ∀ {x y a b : Value}, ArgOf O R x T → ArgOf O R y T →
      VK (L.sig R).cmap (codesT O R.program cd) (argK L.τ (L.ds R) (L.cg R) T) x a (linkCT O cd R L) →
      VK (L.sig R).cmap (codesT O R.program cd) (argK L.τ (L.ds R) (L.cg R) T) y b (linkCT O cd R L) →
      canonD a = canonD b → CSame O R.program (erase T) x y
  | .FunctionType As B, hT, x, y, a, b, hx, hy, h1, h2, hc => by
    simp only [Link.argN, Option.isSome_iff_exists] at hT
    obtain ⟨g, hg⟩ := hT
    simp only [argK, hg] at h1 h2
    obtain ⟨Ts', U', hT', he, -⟩ := fnTyGraph_cg hg
    have hdT : erase (L.dTy R g) = erase (.FunctionType As B) := by simp [Link.dTy, hT', he]
    have hclo : ∀ {v : Value}, OfTy R.ctors R.sorts (.FunctionType As B) v →
        ∃ ps b e, v = .ClosureV ps b e := fun h => by cases h; exact ⟨_, _, _, rfl⟩
    rw [← hdT]
    exact fn_csame hC (.inl rfl) h1 h2 hc (hclo hx.1) (hclo hy.1) (hdT ▸ hx.2) (hdT ▸ hy.2)
  | .RefinementType _ T _, hT, x, y, a, b, ⟨hx, hx'⟩, ⟨hy, hy'⟩, h1, h2, hc => by
    simp only [Link.argN] at hT
    simp only [argK] at h1 h2
    rw [erase_refinement] at hx' hy' ⊢
    cases hx with
    | refine hx => cases hy with
      | refine hy => exact argN_csame hK hC hS hT ⟨hx, hx'⟩ ⟨hy, hy'⟩ h1 h2 hc
  | .TupleType Ts, hT, x, y, a, b, ⟨hx, hx'⟩, ⟨hy, hy'⟩, h1, h2, hc => by
    simp only [Link.argN] at hT
    simp only [argK] at h1 h2
    cases hx with
    | tuple hx => cases hy with
      | tuple hy =>
      simp only [erase] at hx' hy' ⊢
      obtain ⟨_, he, tx⟩ := tcv_tuple hx'
      cases he
      obtain ⟨_, he, ty⟩ := tcv_tuple hy'
      cases he
      cases a <;> simp only [VK] at h1
      cases b <;> simp only [VK] at h2
      simp only [canonD, Value.TupleV.injEq] at hc
      exact csame_tuple (argNs_csame hK hC hS hT (forall_of_ofTys hx) tx (forall_of_ofTys hy) ty
        h1 h2 hc)
  | .SetType E, hT, x, y, a, b, hx, hy, h1, h2, hc => by
    simp only [Link.argN, Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none] at hT
    rcases hT with hT | ⟨⟨he, -⟩, hk⟩
    · exact argP_csame hK hS hT hx.1 hy.1 h1 h2 hc
    simp only [argK, he, Option.getD_none] at h1 h2
    simp only [erase] at hx hy ⊢
    exact classOk_csame hK hC hS (by simp only [Link.classOk, ck, Bool.or_eq_true]; exact .inl hk)
      hx.2 hy.2 h1 h2 hc
  | .MapType A B, hT, x, y, a, b, hx, hy, h1, h2, hc => by
    simp only [Link.argN, Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none] at hT
    rcases hT with hT | ⟨⟨⟨⟨he, ha⟩, hkt⟩, -⟩, hk⟩
    · exact argP_csame hK hS hT hx.1 hy.1 h1 h2 hc
    simp only [argK, he, Option.getD_none] at h1 h2
    simp only [erase] at hx hy ⊢
    refine classOk_csame hK hC hS ?_ hx.2 hy.2 h1 h2 hc
    have hfa := argL_foK (E := L.foE R) (dsIn_link L R) (fun i h => Bool.or_eq_true_iff.mpr (.inl h))
      (richIn_link L R (fo := R.fo) fun _ h => h).el (plainSorts_erased hS) ha
    simp only [Link.classOk, ck, Bool.or_eq_true, Bool.and_eq_true]
    exact .inl ⟨⟨by rw [argL_argK ha]; exact hfa, hkt⟩, hk⟩
  | .ADTType s Us, hT, x, y, a, b, hx, hy, h1, h2, hc => by
    simp only [Link.argN, Bool.or_eq_true, Bool.and_eq_true] at hT
    rcases hT with hT | ⟨-, hk⟩
    · exact argP_csame hK hS hT hx.1 hy.1 h1 h2 hc
    exact classOk_csame hK hC hS hk hx.2 hy.2 h1 h2 hc
  | .IntegerType, hT, x, y, a, b, hx, hy, h1, h2, hc
  | .BooleanType, hT, x, y, a, b, hx, hy, h1, h2, hc
  | .UnitType, hT, x, y, a, b, hx, hy, h1, h2, hc | .CharType, hT, x, y, a, b, hx, hy, h1, h2, hc
  | .RealType, hT, x, y, a, b, hx, hy, h1, h2, hc | .StringType, hT, x, y, a, b, hx, hy, h1, h2, hc
  | .FPType _ _, hT, x, y, a, b, hx, hy, h1, h2, hc
  | .RoundingModeType, hT, x, y, a, b, hx, hy, h1, h2, hc
  | .BVType _ _, hT, x, y, a, b, hx, hy, h1, h2, hc
  | .TypeParameter _, hT, x, y, a, b, hx, hy, h1, h2, hc
  | .BagType _, hT, x, y, a, b, hx, hy, h1, h2, hc | .PropType, hT, x, y, a, b, hx, hy, h1, h2, hc
  | .PiType _ _, hT, x, y, a, b, hx, hy, h1, h2, hc
  | .SigmaType _ _, hT, x, y, a, b, hx, hy, h1, h2, hc => by
    simp only [Link.argN] at hT
    exact argP_csame hK hS hT hx.1 hy.1 h1 h2 hc
/-- `argN_csame` position by position. -/
theorem argNs_csame
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' →
      (L.sig R).cmap d tps' = some c' → c = d)
    {cd : Ty → Value → Int} (hC : ClassCodes O R.program cd)
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true) :
    ∀ {Ts : List Ty}, L.argNs R Ts = true → ∀ {xs ys as bs : List Value},
      List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts → TCVL O R.program (erase_all Ts) xs →
      List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) ys Ts → TCVL O R.program (erase_all Ts) ys →
      VKs (L.sig R).cmap (codesT O R.program cd) (argKs L.τ (L.ds R) (L.cg R) Ts) xs as (linkCT O cd R L) →
      VKs (L.sig R).cmap (codesT O R.program cd) (argKs L.τ (L.ds R) (L.cg R) Ts) ys bs (linkCT O cd R L) →
      canonDs as = canonDs bs → RelTs (CSame O R.program) (erase_all Ts) xs ys
  | [], _, _, _, _, _, .nil, _, .nil, _, _, _, _ => by simp only [erase_all]; trivial
  | T :: Ts, hT, x :: xs, y :: ys, as, bs, .cons hx hxs, tx, .cons hy hys, ty, h1, h2, hc => by
    simp only [Link.argNs, Bool.and_eq_true] at hT
    simp only [erase_all] at tx ty ⊢
    simp only [argKs] at h1 h2
    cases tx with | cons tx txs =>
    cases ty with | cons ty tys =>
    cases as <;> simp only [VKs] at h1
    cases bs <;> simp only [VKs] at h2
    simp only [canonDs, List.cons.injEq] at hc
    exact ⟨argN_csame hK hC hS hT.1 ⟨hx, tx⟩ ⟨hy, ty⟩ h1.1 h2.1 hc.1,
      argNs_csame hK hC hS hT.2 hxs txs hys tys h1.2 h2.2 hc.2⟩
end
end

/-- An admissible value is related to itself at its erased type. -/
theorem tr_self_of_admissible {O : Oracle} (hO : O.SoundRest) {P : Program} {t : Ty} {v : Value}
    (h : admissible O P t v = true) : TR O P (erase t) v v := by
  obtain ⟨_, _, hv⟩ := tcv_of_admissible hO h
  exact tcv_tr hv

/-- A function value of the input is related to itself at its erased type. -/
theorem tr_self_of_funPlain {O : Oracle} {R : InputRead} {T : Ty} {v : Value}
    (h : FunPlain O R T v) : TR O R.program (erase T) v v :=
  tcv_tr h.2

/-- The variables of an empty context have related values. -/
theorem envRel_nil {S : Ty → Value → Value → Prop} {vs1 vs2 : List Binding} :
    EnvRel S [] vs1 vs2 := fun _ _ h => by simp [ibVarTy] at h

/-- The type of a variable in a context of erased types. -/
theorem ibVarTy_erase {Γ : List (Id × Ty)} {x : Id} :
    ibVarTy (ctxL (Γ.map fun p => .Param p.1 (erase p.2))) x = (ibVarTy Γ x).map erase := by
  induction Γ with
  | nil => rfl
  | cons p Γ ih => simp only [List.map_cons, ctxL_cons, ibVarTy, ih]; split <;> rfl

/-- Arguments of the types `Ts`, at the link codes, and other values of those types related by
their kinds to lowered values of the same normal forms, are of one class at
the erased types, where each argument is related to itself: function values of a type with a dispatcher
whose type has the same erasure are of one class by their codes (`csame_of_vk`), and the others by
`argL_csame`. -/
theorem csames_of_vks {R : InputRead} {L : Link}
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' →
      (L.sig R).cmap d tps' = some c' → c = d)
    {cd : Ty → Value → Int} {O : Oracle} (hC : ClassCodes O R.program cd)
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true)
    {ds : Insts} (hds : ds.name = L.nm)
    {fg : List (Ty × Id)} :
    ∀ {Ts : List Ty} {xs xs0 xs' : List Value},
      List.Forall₂ (fun v T => OfTy R.ctors R.sorts T v) xs Ts →
      List.Forall₂ (ArgOf O R) xs0 Ts →
      (∀ T ∈ Ts, (∃ As B h, T = .FunctionType As B ∧
          (paramKind L.τ (L.ds R) fg (L.cg R) T = .code h ∨ ∃ n, paramKind L.τ (L.ds R) fg (L.cg R) T = .fn h n) ∧
          erase (L.dTy R h) = erase T) ∨ L.argC R T = true) →
      List.Forall₂ (fun v T => TCV O R.program (erase T) v) xs Ts →
      VKs (L.sig R).cmap (codesT O R.program cd) (Ts.map (paramKind L.τ (L.ds R) fg (L.cg R))) xs xs' (linkCT O cd R L) →
      (∃ xs'', canonDs xs'' = canonDs xs' ∧ VKs (L.sig R).cmap (codesT O R.program cd) (Ts.map (paramKind L.τ (L.ds R) fg (L.cg R))) xs0 xs'' (linkCT O cd R L)) →
      RelTs (CSame O R.program) (erase_all Ts) xs0 xs
  | [], _, _, _, .nil, .nil, _, _, _, _ => by simp [erase_all, RelTs]
  | T :: Ts, x :: xs, x0 :: xs0, xs', .cons h hr, .cons h0 hr0, hT, .cons hs hsr, h1,
      ⟨xs'', hse, h2⟩ => by
    cases xs' with
    | nil => simp [VKs] at h1
    | cons v' xs' =>
    cases xs'' with
    | nil => simp [VKs] at h2
    | cons v'' xs'' =>
      simp only [List.map_cons, VKs] at h1 h2
      simp only [canonDs, List.cons.injEq] at hse
      simp only [erase_all, RelTs]
      refine ⟨?_, csames_of_vks hK hC hS hds hr hr0 (fun U hU => hT U (List.mem_cons_of_mem _ hU)) hsr
        h1.2 ⟨xs'', hse.2, h2.2⟩⟩
      rcases hT T List.mem_cons_self with ⟨As, B, g, rfl, hk, hdT⟩ | ha
      · cases h with
        | @fn _ _ ps b e =>
        cases h0.1 with
        | @fn _ _ ps' b' e' =>
        exact .symm (hdT ▸ fn_csame hC hk h1.1 h2.1 hse.1.symm ⟨_, _, _, rfl⟩ ⟨_, _, _, rfl⟩
          (by rw [hdT]; exact hs) (by rw [hdT]; exact h0.2))
      · simp only [Link.argC, Bool.and_eq_true, Bool.not_eq_true'] at ha
        rw [paramKind_argK ha.1] at h1 h2
        exact .symm (argN_csame hK hC hS ha.2 ⟨h, hs⟩ h0 h1.1 h2.1 hse.1.symm)

theorem appGraph_ty {O : Oracle} {R : InputRead} {L : Link} {D : List Data} (hD : DataOk D)
    (hF : FoData D)
    {C : Codes} {s : Sig} {Ts Ts' : List Ty} {U : Ty} {SD : List Id}
    (hT : L.appTy R s.name = some (.FunctionType Ts U)) (hSD : SD.all (plainData D SD) = true)
    (hp : s.params.map Prod.snd = .IntegerType :: Ts') (hTs' : ∀ T ∈ Ts', qArg SD T = true)
    (hM : dataMapOk R.ctors R.sorts (L.sig R).ctors D L.μ = true)
    (hrm : richMapOk R.ctors R.sorts (L.sig R).ctors D L.τ L.τs L.μ L.kd = true)
    (hr : resOk D L.μ L.τ L.τs (L.ds R) R.fo U s.ret = true ∨
      (∃ Ts1 U1, U = .FunctionType Ts1 U1) ∧ s.ret = .IntegerType ∧ fnRes L.fg U = none) :
    GraphTy (appGraph cd O R L C D) D s := by
  refine ⟨appFun cd O R (L.sig R).cmap C (linkCT O cd R L) L.τ L.τs L.μ (L.ds R) L.fg (L.cg R) (L.argTyped R) (L.argsW cd O R C Ts) Ts U,
    appGraph_app hT (hr.elim fnRes_resOk (·.2.2)), fun vs v hvs hv => ⟨?_, ?_⟩⟩
  · rcases hr with hr | ⟨⟨Ts1, U1, rfl⟩, hsr, -⟩
    · exact appFun_ty hM hF (dataHasV_link hM hF hrm) hr vs v hv
    · obtain ⟨i, rfl⟩ := appFun_fn vs v hv
      rw [hsr]; simp [HasV]
  · intro vs' v' hvs' he hv'
    rw [hp] at hvs hvs'
    have := trVs_canonDs hD hSD vs vs' (.IntegerType :: Ts') (fun T hT' => by
      rcases List.mem_cons.mp hT' with rfl | h
      · rfl
      · exact hTs' T h) (hasVs_iff.mpr hvs) (hasVs_iff.mpr hvs') he
    rw [← appFun_congr_canonD argsRel_argsW this, hv] at hv'
    cases hv'
    rfl

/-- `appFun` gets stuck where it has no value. -/
theorem appFun_stuck {O : Oracle} {R : InputRead} {K : CMap}
    {C : Codes} {τ τs : List (Id × Id)} {μ : List (Ty × Id)} {fg cg : List (Ty × Id)} {Ts : List Ty}
    {U : Ty} {W : List Value → List Value → Prop} {vs : List Value}
    (h : ∀ v, appFun cd O R K C CT τ τs μ ds fg cg H W Ts U vs ≠ .Ok v) :
    appFun cd O R K C CT τ τs μ ds fg cg H W Ts U vs = .Stuck := by
  unfold appFun at h ⊢
  split
  · split
    · next hh => exact absurd (dite_eq_left hh) (h _)
    · rfl
  · rfl

/-- With codes at erased types that give the function values of one class one code, results of one
class are lowered alike (`resOk_csame`), function values in their fields included. -/
theorem appFun_app_classN {O : Oracle} (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P')
    {R : InputRead} {K : CMap} (hC : ClassCd O R.program cd)
    {τ τs : List (Id × Id)} {μ : List (Ty × Id)} {fg cg : List (Ty × Id)} {Ts : List Ty} {U : Ty}
    {j : Int} {w : Value} {xs xs' : List Value} {n : Int} {r : Value}
    (hw : TypedCodeOf O R.program cd (.FunctionType Ts U) w j)
    (hargs : ∀ xs0, (∃ xs'', canonDs xs'' = canonDs xs' ∧
        VKs K (codesT O R.program cd) (Ts.map (paramKind τ ds fg cg)) xs0 xs'' CT) →
      List.Forall₂ (ArgT O R H) xs0 Ts → RelTs (CSame O R.program) (erase_all Ts) xs0 xs)
    (hvr : VKs K (codesT O R.program cd) (Ts.map (paramKind τ ds fg cg)) xs xs' CT)
    (hxs : List.Forall₂ (ArgT O R H) xs Ts)
    (hxsS : List.Forall₂ (fun x T => TR O R.program (erase T) x x) xs Ts)
    {W : List Value → List Value → Prop} (hW : W xs xs')
    (ha : apply O R.program true n w xs = .Ok r) (hr : OfTy R.ctors R.sorts U r)
    (hres : ∀ r0, CSame O R.program (erase U) r0 r →
      lowerR R.ctors R.sorts cd K τ τs μ U r0 = lowerR R.ctors R.sorts cd K τ τs μ U r) :
    appFun cd O R K (codesT O R.program cd) CT τ τs μ ds fg cg H W Ts U (.IntV j :: xs') =
      .Ok (lowerR R.ctors R.sorts cd K τ τs μ U r) :=
  appFun_appL hw (fun w0 xs0 n0 r0 hb0 hvr0 hxs0 hm => by
    have hfs := hb0.csame hC.1 hw
    simp only [erase] at hfs
    obtain ⟨m, b, hb, hab⟩ := csame_apply hO hTW hfs (hargs xs0 hvr0 hxs0) hm
    have := Inox.Bridge.apply_ok_unique hO hb ha
    subst this
    exact hres _ hab) hvr hxs hxsS hW ha hr

/-- Closures of the arguments `Ts` that are integers and Booleans after erasure are such
integers and Booleans at the erased types. -/
theorem ibv_erase_of_ofTy {cs : List Constructor} {ss : List ADTSort} :
    ∀ {xs : List Value} {Ts : List Ty}, (∀ T ∈ erase_all Ts, intOrBool T = true) →
      List.Forall₂ (fun x T => OfTy cs ss T x) xs Ts → List.Forall₂ IBV (erase_all Ts) xs
  | _, _, _, .nil => by simp only [erase_all]; exact .nil
  | x :: xs, T :: Ts, hA, .cons h1 h2 => by
    simp only [erase_all] at hA ⊢
    have hT := hA _ List.mem_cons_self
    refine .cons ?_ (ibv_erase_of_ofTy (fun U hU => hA U (List.mem_cons_of_mem _ hU)) h2)
    have := ibv_of_ofTy h1 (by rw [baseTy_of_erase hT]; exact hT)
    rwa [baseTy_of_erase hT] at this

/-- With codes of classes, a function value `w` that the integer `j` stands for at a type erased to
results of integers or Booleans has the applications on arguments related to themselves of any other,
`v`. -/
theorem app_of_codeC {O : Oracle} (hO : O.Sound) {P P' : Program} (hTW : O.TypingWF P')
    (hC : ClassCodes O P cd) {T : Ty} {v w : Value} {j : Int} (hw : TypedCodeOf O P cd T w j)
    (hv : TypedCodeOf O P cd T v j) {As : List Ty} {U : Ty}
    (hT : erase T = .FunctionType As U) (hU : intOrBool U = true) {xs : List Value}
    (hxs : TRL O P As xs xs) {n : Int} {r : Value}
    (ha : apply O P true n w xs = .Ok r) : ∃ n', apply O P true n' v xs = .Ok r := by
  have hc := hw.csame hC hv
  rw [hT] at hc
  obtain ⟨m, b, hb, hab⟩ := (csame_apply_fun hO hTW hxs hc).1 n r ha
  rw [← csame_ib_eq hU hab] at hb
  exact ⟨m, hb⟩

/-- With codes of classes, a function value `v` that the integer `j` stands for at a function type
has applications where any other, `w`, does, on arguments related to themselves. -/
theorem app_of_codeCS {O : Oracle} (hO : O.Sound) {P P' : Program} (hTW : O.TypingWF P')
    (hC : ClassCodes O P cd) {T : Ty} {v w : Value} {j : Int} (hw : TypedCodeOf O P cd T w j)
    (hv : TypedCodeOf O P cd T v j) {As : List Ty} {U : Ty}
    (hT : erase T = .FunctionType As U) {xs : List Value}
    (hxs : TRL O P As xs xs) {n : Int} {r : Value}
    (ha : apply O P true n w xs = .Ok r) : ∃ n' r', apply O P true n' v xs = .Ok r' := by
  have hc := hw.csame hC hv
  rw [hT] at hc
  obtain ⟨m, b, hb, -⟩ := (csame_apply_fun hO hTW hxs hc).1 n r ha
  exact ⟨m, b, hb⟩

/-- With codes of classes, the function values that an integer stands for at a type erased to results
of integers or Booleans have the same results on arguments related to themselves. -/
theorem det_codesC {O : Oracle} (hO : O.Sound) {P P' : Program} (hTW : O.TypingWF P')
    (hC : ClassCodes O P cd) {j : Int} {w : Value} {T : Ty} (hw : TypedCodeOf O P cd T w j)
    {As : List Ty} {U : Ty} (hT : erase T = .FunctionType As U) (hU : intOrBool U = true)
    {xs : List Value} (hxs : TRL O P As xs xs) {n : Int} {r : Value}
    (ha : apply O P true n w xs = .Ok r) :
    ∀ w0 n0 r0, TypedCodeOf O P cd T w0 j → apply O P true n0 w0 xs = .Ok r0 → r0 = r := by
  intro w0 n0 r0 hb0 h0
  obtain ⟨m, hb⟩ := app_of_codeC hO hTW hC hb0 hw hT hU hxs h0
  exact Inox.Bridge.apply_ok_unique hO hb ha

/-- Lists related to themselves are of one class position by position. -/
theorem relTs_of_trl {O : Oracle} {P : Program} :
    ∀ {Ts : List Ty} {xs : List Value}, TRL O P Ts xs xs → RelTs (CSame O P) Ts xs xs
  | _, _, .nil => trivial
  | _, _, .cons h t => ⟨.step (cstep_self h), relTs_of_trl t⟩

/-- Values related to themselves at the erasures of their types, as a list. -/
theorem trl_of_forall2 {O : Oracle} {P : Program} : ∀ {Ts : List Ty} {xs : List Value},
    List.Forall₂ (fun x T => TR O P (erase T) x x) xs Ts → TRL O P (erase_all Ts) xs xs
  | _, _, .nil => by simp only [erase_all]; exact .nil
  | _, _, .cons h t => by simp only [erase_all]; exact .cons h (trl_of_forall2 t)

/-- Integers and Booleans are related to themselves at their types. -/
theorem trs_self_ib {O : Oracle} {P : Program} : ∀ {Ts : List Ty} {xs : List Value},
    (∀ T ∈ Ts, intOrBool T = true) → List.Forall₂ IBV Ts xs →
      List.Forall₂ (fun x T => TR O P (erase T) x x) xs Ts
  | _, _, _, .nil => .nil
  | T :: _, _, hT, .cons h t => by
    have hT0 := hT T List.mem_cons_self
    have hTe : erase T = T := by revert hT0; cases T <;> simp [intOrBool, erase]
    exact .cons (by rw [hTe]; exact .base (ibv_baseV h))
      (trs_self_ib (fun U hU => hT U (List.mem_cons_of_mem _ hU)) t)

theorem eq_of_nodup_map {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup →
    ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by simp at ha
  | c :: l, hnd, a, b, ha, hb, he => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd he.symm (hnd.1 b hb')
    · exact absurd he (hnd.1 a ha')
    · exact eq_of_nodup_map hnd.2 ha' hb' he

/-- The parameters of the function values that a graph applies: of `argL`, or of `fnArg`, of typed
function values or of codes. -/
def ArgsL (L : Link) (R : InputRead) (Ts : List Ty) : Prop :=
  ∀ T ∈ Ts, L.argC R T = true ∨ fnArg L.fg T = true ∨
    fnArg (L.cg R) T = true

theorem argsL_of {L : Link} {R : InputRead} {Ts : List Ty}
    (h : Ts.all (fun T => L.argC R T || fnArg L.fg T ||
      fnArg (L.cg R) T) = true) : ArgsL L R Ts := fun T hT => by
  have := List.all_eq_true.mp h T hT
  simp only [Bool.or_eq_true, or_assoc] at this
  exact this

/-- What `appCheck` checks. -/
theorem appCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {x g : Id}
    (h : appCheck R r L x g = true) : ∃ Ts U, L.xTy R x = some (.FunctionType Ts U) ∧
      L.appTy R g = some (.FunctionType Ts U) ∧
      (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true ∧
      ArgsL L R Ts ∧
      (∀ e ∈ r.equations, (sigOf e).name ≠ g) ∧
      (∀ p ∈ L.φ, p.2 ≠ g) ∧
      (plainDatas (dataOf r)).all (plainData (dataOf r) (plainDatas (dataOf r))) = true ∧
      ((∃ s ∈ freeSigs r, s.name = g ∧
        (L.resCode g = none → resOk (dataOf r) L.μ L.τ L.τs (L.ds R) R.fo U s.ret = true) ∧
        (∀ g0, L.resCode g = some g0 → s.ret = .IntegerType) ∧ ∃ Ts',
        s.params.map Prod.snd = .IntegerType :: Ts' ∧
          ∀ T ∈ Ts', qArg (plainDatas (dataOf r)) T = true) ∨
        (∀ s ∈ freeSigs r, s.name ≠ g) ∧ L.resCode g = none ∧
          resOk (dataOf r) L.μ L.τ L.τs (L.ds R) R.fo U U = true) := by
  unfold appCheck at h
  split at h
  · next T T' hx hg =>
    simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨⟨hf, he⟩, hs⟩, hφ⟩, hm⟩ := h
    have hTT := Inox.Lowered.tyEq_eq _ _ _ he
    subst hTT
    cases T with
    | FunctionType Ts U =>
      obtain ⟨hS, hTs, hSD, hm⟩ : _ ∧ _ ∧ _ ∧ _ := by
        simp only [Bool.and_eq_true] at hm
        exact ⟨hm.1.1.1, hm.1.1.2, hm.1.2, hm.2⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hm
      refine ⟨Ts, U, hx, hg, hS, argsL_of hTs,
        fun e he' => hs _ (List.mem_map_of_mem he'), hφ, hSD, ?_⟩
      rcases hm with ⟨s, hs', ⟨hn, hr⟩, hp⟩ | ⟨⟨hno, hrc⟩, hUU⟩
      · split at hp
        · next Ts' hps =>
          exact .inl ⟨s, hs', hn, fun h0 => by simpa [h0] using hr,
            fun g0 h0 => by revert hr; rw [h0]; cases s.ret <;> simp,
            Ts', hps, fun T hT => List.all_eq_true.mp hp T hT⟩
        · cases hp
      · simp only [List.all_eq_true, bne_iff_ne, ne_eq] at hno
        exact .inr ⟨hno, Option.isNone_iff_eq_none.mp hrc, hUU⟩
    | _ => simp [isFunArrow] at hf
  · cases h

/-- What `appCheckT` checks. -/
theorem appCheckT_spec {R : InputRead} {r : TermSteps} {L : Link} {x g : Id}
    (h : appCheckT R r L x g = true) : ∃ Ts U, L.xTy R x = some (.FunctionType Ts U) ∧
      L.appTy R g = some (.FunctionType Ts U) ∧
      (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true ∧
      ArgsL L R Ts ∧
      (∀ e ∈ r.equations, (sigOf e).name ≠ g) ∧
      (∀ p ∈ L.φ, p.2 ≠ g) ∧
      (plainDatas (dataOf r)).all (plainData (dataOf r) (plainDatas (dataOf r))) = true ∧
      (∀ s ∈ sigsR r, s.name ≠ g) ∧ L.resCode g = none ∧ L.fnT.lookup g = some Ts.length ∧
      ((fnRes L.fg U).isSome = true ∨
        ∃ T, resOk (dataOf r) L.μ L.τ L.τs (L.ds R) R.fo U T = true) := by
  unfold appCheckT at h
  split at h
  · next T T' hx hg =>
    simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨⟨hf, he⟩, hs⟩, hφ⟩, hm⟩ := h
    have hTT := Inox.Lowered.tyEq_eq _ _ _ he
    subst hTT
    cases T with
    | FunctionType Ts U =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne,
        ne_eq, Option.isNone_iff_eq_none] at hm
      obtain ⟨⟨⟨⟨⟨⟨hS, hTs⟩, hSD⟩, hsR⟩, hrc⟩, hfn⟩, hr⟩ := hm
      exact ⟨Ts, U, hx, hg, by simpa using hS, argsL_of (List.all_eq_true.mpr hTs),
        fun e he' => hs _ (List.mem_map_of_mem he'), hφ, by simpa using hSD, hsR, hrc, hfn,
        (Bool.or_eq_true_iff.mp hr).imp id fun h =>
          let ⟨s, _, hs⟩ := List.any_eq_true.mp h; ⟨s, hs⟩⟩
    | _ => simp [isFunArrow] at hf
  · cases h

/-- What `appCheckN` checks. -/
theorem appCheckN_spec {R : InputRead} {r : TermSteps} {L : Link} {x g : Id}
    (h : appCheckN R r L x g = true) : ∃ Ts U, L.xTy R x = some (.FunctionType Ts U) ∧
      L.appTy R g = some (.FunctionType Ts U) ∧ (∀ e ∈ r.equations, (sigOf e).name ≠ g) ∧
      (∀ p ∈ L.φ, p.2 ≠ g) ∧ (∀ s ∈ sigsR r, s.name ≠ g) ∧ L.resCode g = none := by
  unfold appCheckN at h
  split at h
  · next T T' hx hg =>
    simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
      Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨⟨⟨hf, he⟩, hsR⟩, hs⟩, hφ⟩, hrc⟩ := h
    have hTT := Inox.Lowered.tyEq_eq _ _ _ he
    subst hTT
    cases T with
    | FunctionType Ts U =>
      exact ⟨Ts, U, hx, hg, fun e he' => hs _ (List.mem_map_of_mem he'), hφ, hsR, hrc⟩
    | _ => simp [isFunArrow] at hf
  · cases h

/-- What `appCheckL` checks of every link: the types and names, and, of the graphs that `Link.na`
doesn't have, what `appCheck` and `appCheckT` both check. -/
theorem appCheckL_spec {R : InputRead} {r : TermSteps} {L : Link} {x g : Id}
    (h : appCheckL R r L x g = true) : ∃ Ts U, L.xTy R x = some (.FunctionType Ts U) ∧
      L.appTy R g = some (.FunctionType Ts U) ∧
      (∀ e ∈ r.equations, (sigOf e).name ≠ g) ∧
      (∀ p ∈ L.φ, p.2 ≠ g) ∧
      (∀ s ∈ freeSigs r, s.name = g → L.na.contains g = false) ∧
      (L.na.contains g = false →
        (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true ∧
        ArgsL L R Ts ∧
        (plainDatas (dataOf r)).all (plainData (dataOf r) (plainDatas (dataOf r))) = true ∧
        (L.resCode g = none → (fnRes L.fg U).isSome = true ∨
          ∃ T', resOk (dataOf r) L.μ L.τ L.τs (L.ds R) R.fo U T' = true)) := by
  unfold appCheckL at h
  split at h
  · next hn =>
    obtain ⟨Ts, U, h1, h2, h5, h6, hsR, -⟩ := appCheckN_spec h
    exact ⟨Ts, U, h1, h2, h5, h6, fun s hs he =>
      absurd he (hsR s (List.mem_append_right _ hs)), fun h0 => by rw [hn] at h0; cases h0⟩
  next hn =>
  have hn : L.na.contains g = false := by simpa using hn
  split at h
  · obtain ⟨Ts, U, h1, h2, h3, h4, h5, h6, h7, -, -, -, hr⟩ := appCheckT_spec h
    exact ⟨Ts, U, h1, h2, h5, h6, fun _ _ _ => hn, fun _ => ⟨h3, h4, h7, fun _ => hr⟩⟩
  · obtain ⟨Ts, U, h1, h2, h3, h4, h5, h6, h7, hs⟩ := appCheck_spec h
    refine ⟨Ts, U, h1, h2, h5, h6, fun _ _ _ => hn, fun _ => ⟨h3, h4, h7, fun h0 => ?_⟩⟩
    rcases hs with ⟨s, -, -, hr, -⟩ | ⟨-, -, hUU⟩
    · exact .inr ⟨_, hr h0⟩
    · exact .inr ⟨_, hUU⟩

/-- `appCheckL` where the results are codes is `appCheck`. -/
theorem appCheckL_res {R : InputRead} {r : TermSteps} {L : Link} {x g g0 : Id}
    (h : appCheckL R r L x g = true) (hrc : L.resCode g = some g0) :
    appCheck R r L x g = true := by
  unfold appCheckL at h
  split at h
  · obtain ⟨-, -, -, -, -, -, -, hrc'⟩ := appCheckN_spec h
    rw [hrc] at hrc'; cases hrc'
  split at h
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, hrc', -⟩ := appCheckT_spec h
    rw [hrc] at hrc'; cases hrc'
  · exact h

/-- `appCheckL` of a function of the query is `appCheck`. -/
theorem appCheckL_plain {R : InputRead} {r : TermSteps} {L : Link} {x g : Id}
    (h : appCheckL R r L x g = true) {s : Sig} (hs : s ∈ freeSigs r) (hn : s.name = g) :
    appCheck R r L x g = true := by
  unfold appCheckL at h
  split at h
  · obtain ⟨-, -, -, -, -, -, hsR, -⟩ := appCheckN_spec h
    exact absurd hn (hsR s (List.mem_append_right _ hs))
  split at h
  · obtain ⟨-, -, -, -, -, -, -, -, -, hsR, -⟩ := appCheckT_spec h
    exact absurd hn (hsR s (List.mem_append_right _ hs))
  · exact h

/-- `Link.na` has no function that `rappCheck` accepts. -/
theorem rappCheck_na {R : InputRead} {r : TermSteps} {L : Link} {x g : Id}
    (h : rappCheck R r L x g = true) : L.na.contains g = false := by
  unfold rappCheck at h
  split at h
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.1.1.1.1.1.1.1
  · cases h

/-- What `rappCheck` checks. -/
theorem rappCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {x g : Id}
    (h : rappCheck R r L x g = true) : ∃ Ts0 Ts U,
      L.xTy R x = some (.FunctionType Ts0 (.FunctionType Ts U)) ∧
      L.appTy R g = some (.FunctionType Ts U) ∧
      (∀ T ∈ Ts, L.argC R T = true ∨ fnArg (L.cg R) T = true) ∧
      (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true ∧
      (∀ e ∈ r.equations, (sigOf e).name ≠ g) ∧
      (∀ p ∈ L.φ, p.2 ≠ g) ∧ (∀ p ∈ L.ψ, p.2 ≠ g) ∧
      (plainDatas (dataOf r)).all (plainData (dataOf r) (plainDatas (dataOf r))) = true ∧
      ∃ s ∈ freeSigs r, s.name = g ∧ L.resTo R r g U s.ret = true ∧ ∃ Ts',
        s.params.map Prod.snd = .IntegerType :: Ts' ∧
          ∀ T ∈ Ts', qArg (plainDatas (dataOf r)) T = true := by
  unfold rappCheck at h
  split at h
  · next Ts0 Ts U T' hx hg =>
    simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
      List.any_eq_true, beq_iff_eq, Bool.or_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨-, hc1⟩, he⟩, hs⟩, hφ⟩, hψ⟩, ⟨hS, hSD⟩, s, hs', ⟨hn, hr⟩, hp⟩ := h
    replace hc1 := fun T hT => (hc1 T hT)
    have hTT := Inox.Lowered.tyEq_eq _ _ _ he
    subst hTT
    split at hp
    · next Ts' hps =>
      exact ⟨Ts0, Ts, U, hx, hg, hc1, List.all_eq_true.mpr hS,
        fun e he' => hs _ (List.mem_map_of_mem he'), hφ, hψ, List.all_eq_true.mpr hSD, s, hs',
        hn, hr, Ts', hps, fun T hT => List.all_eq_true.mp hp T hT⟩
    · cases hp
  · cases h

/-- No graph applies the results of `rappCheck` in place of `g`. -/
theorem rappCheck_fnRes {R : InputRead} {r : TermSteps} {L : Link} {x g : Id}
    (h : rappCheck R r L x g = true) {Ts : List Ty} {U : Ty}
    (hx : L.xTy R x = some (.FunctionType Ts U)) : fnRes L.fg U = none := by
  unfold rappCheck at h
  rw [hx] at h
  split at h
  · next he _ =>
    cases he
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    exact h.1.1.1.1.1.1.2
  · cases h

theorem unintsCheck_spec {R : InputRead} {r : TermSteps} {L : Link}
    (h : unintsCheck R r L = true) : (L.υ.map Prod.snd).Nodup ∧ ∀ f c, (f, c) ∈ L.υ →
      (∃ f' tps T, R.unintTys.find? (·.1 == L.fn f) = some (f', tps, T) ∧
        (L.θs.lookup f = none → tps = [] ∧ L.fn f = f) ∧
        (∀ θ, L.θs.lookup f = some θ → θ.length = tps.length ∧ R.fvTy f = none ∧
          L.fieldFnTy R f = none) ∧
        (R.total = true → totalFnTy (tyAt (tps.zip ((L.θs.lookup f).getD [])) T) = true)) ∧
      R.vars.lookup f = none ∧
      (L.ψ.lookup f).isSome ∧
      (∀ e ∈ r.equations, (sigOf e).name ≠ c) ∧ (∀ p ∈ L.φ, p.2 ≠ c) ∧
      (∀ p ∈ L.ψ, p.2 ≠ c) ∧ ((∀ p ∈ L.ψr, p.2 ≠ c) ∧ ∀ p ∈ L.gt, p.1 ≠ c) ∧
      ∃ s ∈ freeSigs r, s.name = c ∧ s.params = [] ∧ s.ret = .IntegerType := by
  unfold unintsCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1, fun f c hm => ?_⟩
  have h2 := h.2 _ hm
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true,
    Option.any_eq_true, beq_iff_eq, List.isEmpty_iff] at h2
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f', tps, T⟩, hfd, htps, htot⟩, hv⟩, hψ⟩, he⟩, hφ⟩, hψ'⟩, hψr⟩, hgt⟩, s, hs,
    ⟨hn, hp⟩, hr⟩ := h2
  refine ⟨⟨f', tps, T, hfd, fun h0 => by simpa [h0] using htps,
    fun θ h0 => by simpa [h0, and_assoc] using htps, fun ht => by simpa [ht] using htot⟩,
    Option.isNone_iff_eq_none.mp hv, hψ,
    fun e he' => he _ (List.mem_map_of_mem he'), hφ, hψ', ⟨hψr, hgt⟩, s, hs, hn, hp,
    ?_⟩
  revert hr; cases s.ret <;> simp

theorem mergeKeyCheck_spec {D : List Data} {cs : List Constructor} {K : Ty}
    (h : mergeKeyCheck D cs K = true) :
    Inox.MergeFn.MergeKeyD D K ∧
      ∀ k, K = .ADTType k [] → ∀ c' c0 ps, lookup_ctor cs c' = .Ok (.Constructor c0 k ps) →
        ∃ y, ps = [.Param y .IntegerType] := by
  cases K with
  | IntegerType | BooleanType | RealType | BVType _ _ =>
    exact ⟨trivial, fun _ hK => by cases hK⟩
  | ADTType k args =>
    cases args with
    | nil =>
      simp only [mergeKeyCheck, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true,
        Bool.or_eq_true] at h
      refine ⟨?_, ?_⟩
      · intro c0 d i fs hf hdn
        obtain ⟨hd, hi⟩ := findCtor_spec hf
        rcases h.1 d hd with hn | hall
        · exact absurd hdn hn
        · have := hall (c0, fs) (List.mem_of_getElem? hi)
          revert this
          simp only
          split
          · intro; exact ⟨_, rfl⟩
          · simp
      · intro k' hkk c' c0 ps hl'
        cases hkk
        obtain ⟨hmem, -⟩ := Inox.Simplified.lookup_ctor_mem hl'
        rcases h.2 _ hmem with hn | hps
        · simp at hn
        · revert hps
          simp only
          split
          · intro; exact ⟨_, rfl⟩
          · simp
    | cons _ _ => simp [mergeKeyCheck] at h
  | _ => simp [mergeKeyCheck] at h

/-- What `mergeCheck` checks of a function that merges maps. -/
theorem mergeCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {m : MergeEntry}
    (hm : mergeCheck R r L m = true) :
    (∃ e ∈ r.equations, (sigOf e).name = m.g) ∧
    (∃ p1 p2 p3 x, FunIn m.g [] [p1, p2, p3]
        (Inox.MergeFn.mergeBody m.h m.c p1 p2 p3 x m.keyTy) (linkProgram R r L) ∧
      x ≠ p1 ∧ x ≠ p2 ∧ x ≠ p3 ∧ p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3 ∧
      Inox.MergeFn.MergeKeyD (dataOf r) m.keyTy ∧
      (∀ k, m.keyTy = .ADTType k [] → ∀ c' c0 ps,
        lookup_ctor ((dataOf r).flatMap (ctorsOfDataR (L.refinements R))) c' =
          .Ok (.Constructor c0 k ps) → ∃ y, ps = [.Param y .IntegerType]) ∧
      ∃ s ∈ freeSigs r, s.name = m.h ∧
        s.params.map Prod.snd = [.IntegerType, .SetType m.keyTy,
          .MapType m.keyTy m.valTy, .MapType m.keyTy m.valTy] ∧
        s.ret = .MapType m.keyTy m.valTy) ∧
    (∃ s ∈ freeSigs r, s.name = m.c ∧ s.params = [] ∧ s.ret = .IntegerType) ∧
    m.h ≠ m.c ∧ L.appTy R m.h = none ∧ L.appTy R m.c = none ∧
    (∀ p ∈ L.υ, p.2 ≠ m.h ∧ p.2 ≠ m.c) ∧
    (∀ m' ∈ L.mg, m'.h ≠ m.c) ∧ (∀ p ∈ L.φ, p.2 ≠ m.h ∧ p.2 ≠ m.c) ∧
    (∀ e ∈ r.equations, (sigOf e).name ≠ m.h ∧ (sigOf e).name ≠ m.c) := by
  unfold mergeCheck at hm
  simp only [Bool.and_eq_true] at hm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hg, hb⟩, hc⟩, hhc⟩, hah⟩, hac⟩, hυ⟩, hmg⟩, hφ⟩, he⟩ := hm
  refine ⟨?_, ?_, ?_, by simpa using hhc, by simpa using hah, by simpa using hac, ?_, ?_, ?_, ?_⟩
  · simp only [sigsOf, List.any_map, List.any_eq_true, Function.comp, beq_iff_eq] at hg
    exact hg
  · split at hb
    · next g0 tps ps pts rt b hl =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hb
      obtain ⟨rfl, hb⟩ := hb
      split at hb
      · next h' c' p1 p2 p3 x K hms =>
        obtain ⟨rfl, rfl, rfl⟩ := Inox.MergeFn.mergeShape_spec hms
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.any_eq_true] at hb
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hK⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hmk⟩, s, hs, hsn, hsh⟩ := hb
        cases Inox.Lowered.tyEq_eq _ _ _ hK
        obtain ⟨hD, hcs⟩ := mergeKeyCheck_spec hmk
        refine ⟨p1, p2, p3, x, ⟨_, _, hl⟩, h1, h2, h3, h4, h5, h6, hD, hcs, s, hs, hsn, ?_⟩
        revert hsh
        split
        · next K1 K2 B1 K3 B2 K4 B3 hp hr =>
          simp only [Bool.and_eq_true]
          rintro ⟨⟨⟨⟨⟨⟨hK1, hK2⟩, hK3⟩, hK4⟩, hB1⟩, hB2⟩, hB3⟩
          cases Inox.Lowered.tyEq_eq _ _ _ hK1
          cases Inox.Lowered.tyEq_eq _ _ _ hK2
          cases Inox.Lowered.tyEq_eq _ _ _ hK3
          cases Inox.Lowered.tyEq_eq _ _ _ hK4
          cases Inox.Lowered.tyEq_eq _ _ _ hB1
          cases Inox.Lowered.tyEq_eq _ _ _ hB2
          cases Inox.Lowered.tyEq_eq _ _ _ hB3
          exact ⟨hp, hr⟩
        · simp
      · simp at hb
    · cases hb
  · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hc
    obtain ⟨s, hs, ⟨hn, hp⟩, hr⟩ := hc
    refine ⟨s, hs, hn, hp, ?_⟩
    revert hr; cases s.ret <;> simp
  · simpa [List.all_eq_true] using hυ
  · simpa [List.all_eq_true] using hmg
  · simpa [List.all_eq_true] using hφ
  · simp only [sigsOf, List.all_map, List.all_eq_true, Function.comp, Bool.and_eq_true,
      bne_iff_ne, ne_eq] at he
    exact he

/-- The graph of the functions that applications of function values call answers the calls of
the free function that a function that merges maps constrains with the merge. -/
theorem merge_graphH {O : Oracle} {R : InputRead} {L : Link} {C : Codes}
    {m : MergeEntry} (hm : m ∈ L.mg) (hT : L.appTy R m.h = none)
    (hυ : ∀ p ∈ L.υ, p.2 ≠ m.h) :
    appGraph cd O R L C D m.h = some Inox.MergeFn.mergeG := by
  unfold appGraph
  rw [hT, List.find?_eq_none.mpr fun q hq he => hυ q hq (by simpa using he)]
  simp only [mergeGraph]
  rw [ite_eq_left (List.any_eq_true.mpr ⟨m, hm, by simp⟩)]
  rfl

theorem merge_graphC {O : Oracle} {R : InputRead} {L : Link} {C : Codes}
    {m : MergeEntry} (hm : m ∈ L.mg) (hT : L.appTy R m.c = none)
    (hυ : ∀ p ∈ L.υ, p.2 ≠ m.c) (hc : ∀ m' ∈ L.mg, m'.h ≠ m.c) :
    appGraph cd O R L C D m.c = some fun _ => .Ok (.IntV 0) := by
  unfold appGraph
  rw [hT, List.find?_eq_none.mpr fun q hq he => hυ q hq (by simpa using he)]
  simp only [mergeGraph]
  have hn : L.mg.any (·.h == m.c) = false := by
    rw [Bool.eq_false_iff]
    intro h'
    obtain ⟨m', hm', he⟩ := List.any_eq_true.mp h'
    exact hc m' hm' (by simpa using he)
  rw [ite_eq_right (by simp only [hn]; decide), ite_eq_left (List.any_eq_true.mpr ⟨m, hm, by simp⟩)]
  rfl

theorem constCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {g : Id} {K V : Ty}
    (hc : constCheck R r L (g, K, V) = true) :
    (∃ s ∈ freeSigs r, s.name = g ∧ s.params.map Prod.snd = [V] ∧ s.ret = .MapType K V) ∧
    (kind (dataOf r) (.MapType K V)).isSome = true ∧ L.appTy R g = none ∧
    (∀ p ∈ L.υ, p.2 ≠ g) ∧ (∀ m ∈ L.mg, m.h ≠ g ∧ m.c ≠ g) ∧ (∀ p ∈ L.φ, p.2 ≠ g) ∧
    (∀ e ∈ r.equations, (sigOf e).name ≠ g) := by
  unfold constCheck at hc
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none]
    at hc
  obtain ⟨⟨⟨⟨⟨⟨hs, hk⟩, hT⟩, hυ⟩, hmg⟩, hφ⟩, he⟩ := hc
  refine ⟨?_, hk, hT, hυ, fun m hm => ?_, hφ, fun e he' => ?_⟩
  · obtain ⟨s, hs, h⟩ := List.any_eq_true.mp hs
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hn, hp⟩, hr⟩ := h
    refine ⟨s, hs, hn, ?_, ?_⟩
    · split at hp
      · next V' hV => rw [hV, Inox.Lowered.tyEq_eq _ _ _ hp]
      · cases hp
    · split at hr
      · next K' V' hR =>
        simp only [Bool.and_eq_true] at hr
        rw [hR, Inox.Lowered.tyEq_eq _ _ _ hr.1, Inox.Lowered.tyEq_eq _ _ _ hr.2]
      · cases hr
  · exact hmg m hm
  · exact he _ (List.mem_map.mpr ⟨e, he', rfl⟩)

/-- The graph of a free function that constant maps are lowered to calls of is the constant map
of its argument. -/
theorem const_graph {O : Oracle} {R : InputRead} {L : Link} {C : Codes} {g : Id}
    {c : Id × Ty × Ty} (hf : L.cs.find? (·.1 == g) = some c) (hT : L.appTy R g = none)
    (hυ : ∀ p ∈ L.υ, p.2 ≠ g) (hm : ∀ m ∈ L.mg, m.h ≠ g ∧ m.c ≠ g) :
    appGraph cd O R L C D g = some (Inox.Lowered.constG c.2.1 c.2.2) := by
  unfold appGraph
  rw [hT, List.find?_eq_none.mpr fun q hq he => hυ q hq (by simpa using he)]
  simp only [mergeGraph]
  have h1 : L.mg.any (·.h == g) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hm m hm').1 (by simpa using he)
  have h2 : L.mg.any (·.c == g) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hm m hm').2 (by simpa using he)
  rw [ite_eq_right (by simp only [h1]; decide), ite_eq_right (by simp only [h2]; decide), hf]
  rfl

/-- What `tysCheck` checks of a typing symbol `g`: the free functions of the query named `g`
are of one parameter to the Booleans, no other table of the graph answers `g`, and `g` is no
function of the input and no equation of the query. -/
theorem tysCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {g : Id} {k : LK} {T : Ty}
    (hc : tysCheck R r L (g, k, T) = true) :
    (∀ s ∈ freeSigs r, s.name = g → ∃ A, s.params.map Prod.snd = [A] ∧ s.ret = .BooleanType ∧
      s.app = false ∧ s.fail = false) ∧
    L.appTy R g = none ∧ (∀ p ∈ L.υ, p.2 ≠ g) ∧ (∀ m ∈ L.mg, m.h ≠ g ∧ m.c ≠ g) ∧
    (∀ p ∈ L.cs, p.1 ≠ g) ∧ (∀ q ∈ L.fps, q.1 ≠ g) ∧ L.lm.lookup g = none ∧
    L.lc.lookup g = none ∧ L.lf.lookup g = none ∧ (∀ p ∈ L.φ, p.2 ≠ g) ∧
    (∀ e ∈ r.equations, (sigOf e).name ≠ g) := by
  unfold tysCheck at hc
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none]
    at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hs⟩, -⟩, hT⟩, hυ⟩, hmg⟩, hcs⟩, hfps⟩, hlm⟩, hlc⟩, hlf⟩, hφ⟩, he⟩ := hc
  refine ⟨fun s hs' hn => ?_, hT, hυ, hmg, hcs, hfps, hlm, hlc, hlf, hφ, he⟩
  · have h := hs s hs'
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq,
      Bool.not_eq_true'] at h
    rcases h with h | ⟨⟨⟨⟨hl, hr⟩, happ⟩, hfail⟩, -⟩
    · exact absurd hn h
    · obtain ⟨⟨x, A⟩, ha⟩ : ∃ a, s.params = [a] := by
        match s.params, hl with
        | [a], _ => exact ⟨a, rfl⟩
      refine ⟨A, by simp [ha], ?_, happ, hfail⟩
      revert hr
      cases s.ret <;> simp

/-- The parameter sort of a typing symbol that the check accepts lowers its type, at a plain
kind, or is the integers of the codes of the values of a type of functions, or is the sort of a type of
sets or maps (`collSym`), or of tuples of primitive values, where the kind has no closures. -/
theorem tysCheck_field {R : InputRead} {r : TermSteps} {L : Link} {g : Id} {k : LK} {T : Ty}
    (hc : tysCheck R r L (g, k, T) = true) (hk : k.noFn = true) {s} (hs : s ∈ freeSigs r) (hn : s.name = g) :
    ∃ A, s.params.map Prod.snd = [A] ∧
      (k.plain = true ∧ (fieldTyOk L.μ T A = true ∨ A = .IntegerType) ∨
        smKindIs L.τ (L.ds R) T k = true ∧ collSym R r L T A = true ∨
        tupSym (dataOf r) T A = true ∨ wrapSymOk R r L k A = true) := by
  unfold tysCheck at hc
  simp only [Bool.and_eq_true, List.all_eq_true] at hc
  have h := hc.1.1.1.1.1.1.1.1.1.1.1.2 s hs
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true] at h
  rcases h with h | ⟨-, hm⟩
  · exact absurd hn h
  · revert hm
    match s.params.map Prod.snd with
    | [A] =>
      intro hm
      refine ⟨A, rfl, ?_⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hm
      rcases hm with (((⟨hk, hm | ⟨-, hm⟩⟩ | hm) | ⟨-, hm⟩) | hm) | hm
      · exact .inl ⟨hk, .inl hm⟩
      · exact .inl ⟨hk, .inr (by cases A <;> simp_all)⟩
      · exact .inr (.inl hm)
      · exact .inr (.inr (.inl hm))
      · exact .inr (.inr (.inr hm))
      · simp [hk] at hm
    | [] => simp
    | _ :: _ :: _ => simp

/-- A type of tuples is no type of function values, nor of the fields of `fieldTyOk`. -/
theorem fieldTyOk_tup {M : List (Ty × Id)} {A : Ty} {Ts : List Ty} :
    ∀ {T : Ty}, erase T = .TupleType Ts → isFnTy T = false ∧ fieldTyOk M T A = false
  | .RefinementType _ U _, h => by
    simp only [erase] at h
    simpa only [isFnTy, fieldTyOk] using fieldTyOk_tup h
  | .TupleType _, _ | .SigmaType _ _, _ => by simp [isFnTy, fieldTyOk]
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .SetType _, h | .BagType _, h | .MapType _ _, h
  | .FunctionType _ _, h | .ADTType _ _, h | .PropType, h | .PiType _ _, h => by
    simp [erase] at h

/-- The sort of the parameter of a typing symbol of a type of tuples that the check accepts, at a
plain kind. -/
theorem tysCheck_tup {R : InputRead} {r : TermSteps} {L : Link} {g : Id} {k k' : LK} {T T' : Ty}
    (hc : tysCheck R r L (g, k, T) = true) (hk : k.noFn = true) (hpl : k.plain = true)
    (ht : guardedTup T = some (T', k')) : tupSym (dataOf r) T T' = true := by
  unfold tysCheck at hc
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hc
  obtain ⟨s, hs, hn⟩ := hc.1.1.1.1.1.1.1.1.1.1.2
  have h := hc.1.1.1.1.1.1.1.1.1.1.1.2 s hs
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true] at h
  obtain ⟨he, -, Ts, rfl⟩ := guardedTup_spec ht
  rcases h with h | ⟨-, hm⟩
  · exact absurd hn h
  · revert hm
    match s.params.map Prod.snd with
    | [A] =>
      intro hm
      obtain ⟨h1, h2⟩ := fieldTyOk_tup (M := L.μ) (A := A) he
      simp only [Bool.or_eq_true, Bool.and_eq_true, h1, h2, Bool.false_eq_true, false_and,
        and_false, or_self, false_or] at hm
      rcases hm with ((⟨hm, -⟩ | ⟨-, hm⟩) | hm) | hm
      · have h := smKindIs_eq hm
        exfalso; revert h he
        cases T <;> simp [smKind, erase]
      · obtain ⟨_, hg, -⟩ := tupSym_spec hm
        cases hg.symm.trans ht
        exact hm
      · unfold wrapSymOk at hm
        split at hm <;> first | (simp [LK.plain] at hpl; done) | cases hm
      · simp [hk] at hm
    | [] => simp
    | _ :: _ :: _ => simp

/-- The graph answers a typing symbol that no other table answers as `typingGraph` does. -/
theorem typing_graph_eq {O : Oracle} {R : InputRead} {L : Link} {C : Codes} {g : Id}
    {F : List Value → Result Value} (hf : typingGraph cd O R L C D g = some F)
    (hT : L.appTy R g = none)
    (hυ : ∀ p ∈ L.υ, p.2 ≠ g) (hm : ∀ m ∈ L.mg, m.h ≠ g ∧ m.c ≠ g) (hcs : ∀ p ∈ L.cs, p.1 ≠ g)
    (hfp : ∀ q ∈ L.fps, q.1 ≠ g) (hl : L.lm.lookup g = none) (hlc : L.lc.lookup g = none)
    (hlf : L.lf.lookup g = none) :
    appGraph cd O R L C D g = some F := by
  unfold appGraph
  rw [hT, List.find?_eq_none.mpr fun q hq he => hυ q hq (by simpa using he)]
  simp only [mergeGraph]
  have h1 : L.mg.any (·.h == g) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hm m hm').1 (by simpa using he)
  have h2 : L.mg.any (·.c == g) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hm m hm').2 (by simpa using he)
  rw [ite_eq_right (by simp only [h1]; decide), ite_eq_right (by simp only [h2]; decide),
    List.find?_eq_none.mpr fun q hq he => hcs q hq (by simpa using he), hl,
    List.find?_eq_none.mpr fun q hq he => hfp q hq (by simpa using he), hlc, hlf]
  simp only [hf]; rfl

/-- The graph answers a typing symbol of `tys` that no other table answers with the typing of its
type. -/
theorem typing_graph {O : Oracle} {R : InputRead} {L : Link} {C : Codes} {g g0 : Id} {k : LK}
    {T : Ty} (hf : L.tys.find? (·.1 == g) = some (g0, k, T)) (hT : L.appTy R g = none)
    (hυ : ∀ p ∈ L.υ, p.2 ≠ g) (hm : ∀ m ∈ L.mg, m.h ≠ g ∧ m.c ≠ g) (hcs : ∀ p ∈ L.cs, p.1 ≠ g)
    (hfp : ∀ q ∈ L.fps, q.1 ≠ g) (hl : L.lm.lookup g = none) (hlc : L.lc.lookup g = none)
    (hlf : L.lf.lookup g = none) :
    appGraph cd O R L C D g =
      some (typingGS D O R.program (L.sig R).cmap (L.fnCodes O cd R C T) (.Env [] []) k T) :=
  typing_graph_eq (by simp only [typingGraph, hf]) hT hυ hm hcs hfp hl hlc hlf

/-- The graph answers a typing symbol of a type that mentions variables (`Link.tysD`) with the
typing of its type where they have their values. -/
theorem typingD_graph {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {C : Codes}
    (htys : ∀ t ∈ L.tysAll, tysCheck R r L t = true) {g g0 : Id} {k : LK} {T : Ty}
    {δ : List (Id × Expr)} (h0 : L.tys.find? (·.1 == g) = none)
    (hf : L.tysD.find? (·.1 == g) = some (g0, k, T, δ)) :
    appGraph cd O R L C D g = some (typingGS D O R.program (L.sig R).cmap
      (L.fnCodes O cd R C T) (.Env [] (depEnv O R L.inBs δ)) k T) := by
  have he : g0 = g := by simpa using List.find?_some hf
  subst he
  obtain ⟨-, hT, hυ, hmg, hcs, hfp, hl, hlc, hlf, -, -⟩ := tysCheck_spec (htys (g0, k, T)
    (List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_of_find?_eq_some hf, rfl⟩)))
  exact typing_graph_eq (by simp only [typingGraph, h0, hf, Option.map_some]) hT hυ hmg hcs hfp hl
    hlc hlf

/-- The graph answers every typing symbol of the link by the typing of its type, in some
environment. -/
theorem typingAll_graph {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {C : Codes}
    (htys : ∀ t ∈ L.tysAll, tysCheck R r L t = true) {g : Id} (hg : ∃ t ∈ L.tysAll, t.1 = g) :
    ∃ env k T, (g, k, T) ∈ L.tysAll ∧
      appGraph cd O R L C D g = some (typingGS D O R.program (L.sig R).cmap
        (L.fnCodes O cd R C T) env k T) := by
  cases h0 : L.tys.find? (·.1 == g) with
  | some t =>
    obtain ⟨g0, k, T⟩ := t
    have hm := List.mem_append_left (L.tysD.map fun t => (t.1, t.2.1, t.2.2.1))
      (List.mem_of_find?_eq_some h0)
    have he : g0 = g := by simpa using List.find?_some h0
    subst he
    obtain ⟨-, hT, hυ, hmg, hcs, hfp, hl, hlc, hlf, -, -⟩ := tysCheck_spec (htys _ hm)
    exact ⟨_, k, T, hm, typing_graph h0 hT hυ hmg hcs hfp hl hlc hlf⟩
  | none =>
    cases h1 : L.tysD.find? (·.1 == g) with
    | some t =>
      obtain ⟨g0, k, T, δ⟩ := t
      have he : g0 = g := by simpa using List.find?_some h1
      subst he
      exact ⟨_, k, T, List.mem_append_right _
        (List.mem_map.mpr ⟨_, List.mem_of_find?_eq_some h1, rfl⟩), typingD_graph htys h0 h1⟩
    | none =>
      obtain ⟨t, ht, he⟩ := hg
      rcases List.mem_append.mp ht with ht | ht
      · exact absurd he (by simpa using List.find?_eq_none.mp h0 _ ht)
      · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
        exact absurd he (by simpa using List.find?_eq_none.mp h1 _ ht')

/-- The graph of a link whose typing symbols `tysCheck` accepts interprets them by `typingGS`. -/
theorem tysGraph_appGraph {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {C : Codes}
    (htys : ∀ t ∈ L.tys, tysCheck R r L t = true) :
    Inox.Rules.TysGraph (appGraph cd O R L C D) D O R.program (L.sig R).cmap
      (L.fnCodes O cd R C) L.tys := by
  intro g g0 k T hf
  have hm := List.mem_of_find?_eq_some hf
  obtain ⟨-, hT, hυ, hmg, hcs, hfp, hl, hlc, hlf, -, -⟩ := tysCheck_spec (htys _ hm)
  have he : g0 = g := by simpa using List.find?_some hf
  subst he
  exact typing_graph hf hT hυ hmg hcs hfp hl hlc hlf

/-- The graph answers the typing symbol that the lowering assumes of the code of the
interpretation of an uninterpreted function (`Link.utypOf`) with `true` at that code: the
interpretation is a closure of the type of the function, which `typingGS` reads without its
refinements. -/
theorem utyp_graph {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hit : R.InterpsTyped O) {r : TermSteps} {L : Link}
    (htys : ∀ t ∈ L.tys, tysCheck R r L t = true) {f t : Id} (ht : L.utypOf R f = some t) :
    ∃ gt, appGraph cd O R L (codesT O R.program cd) D t = some gt ∧
      gt [.IntV (cd (interpTy R f []) (interpAt R f []))] = .Ok (.BoolV true) := by
  unfold Link.utypOf at ht
  split at ht
  · next f' T hfd =>
    split at ht
    · next hfn =>
      obtain ⟨⟨t1, k1, T1⟩, -, he⟩ := List.exists_of_findSome?_eq_some ht
      simp only at he
      split at he
      · next t0 U hf =>
        split at he
        · next hU =>
          cases he
          have hG := tysGraph_appGraph (cd := cd) (D := D) (O := O) (C := codesT O R.program cd) htys
            _ _ _ _ hf
          refine ⟨_, hG, ?_⟩
          have hUe := Inox.Lowered.tyEq_eq _ _ _ hU
          subst hUe
          have hfm := List.mem_of_find?_eq_some hfd
          have hff : f' = f := by simpa using List.find?_some hfd
          subst hff
          obtain ⟨ps0, b0, hmi0⟩ := hit.1 f' _ hfm
          obtain ⟨i0, hl⟩ := lookup_interpretation_some hmi0
          obtain ⟨hmi, ps', b', rfl⟩ := lookup_interpretation_mem hl
          have hty : R.unintTy f' = T := by simp [InputRead.unintTy, hfd]
          have hw : interpAt R f' [] = interpClosure T ps' b' := by
            rw [interpAt_nil]; simp only [interpOf, hl, hty]
          have hit2 := (hit.2 f' [] T hfm [] ps' b' hmi rfl).2.1
          simp only [List.zip_nil_left, tyAt_nil] at hit2
          have hT : interpTy R f' [] = T := by
            simp only [interpTy, List.zip_nil_right, tyAt_nil, hty]
          rw [hT, hw]
          simp only [typingGS, Result.Ok.injEq, Value.BoolV.injEq, decide_eq_true_eq]
          rw [Bool.and_eq_true] at hfn
          refine ⟨_, rfl, typingAt_of ⟨interpClosure T ps' b', has_type_erase_isFn hO hTW hfn.1
            (fun ht => by simpa [ht] using hfn.2) hit2 [], ?_⟩⟩
          obtain ⟨B, hB, hb⟩ := fnCodes_code (O := O) (cd := cd) (L := L) (T' := T)
            (erase_erase T).symm (interpClosure T ps' b')
          exact vk_any_of_vr (.code hB hb)
        · cases he
      · cases he
    · cases ht
  · cases ht

/-- `Link.instArrow` with the type parameters of the sort. -/
theorem instArrow_eq {L : Link} {R : InputRead} {i s' : Id} {tparams : List Id}
    {inv eq : Option Id} (hs : lookup_sort R.sorts (L.srt i) = .Ok (.Sort s' tparams inv eq))
    (T : Ty) : L.instArrow R i T = arrowAt (tparams.zip (L.instTargs R i)) T := by
  unfold Link.instArrow Link.instTargs
  simp only [hs]
  cases tparams <;> simp

/-- The dispatcher that a field of function values of a sort of `fnSort` is matched with applies
function values of the type of the field at the instance of the sort. -/
theorem fnSort_disp {R : InputRead} {r : TermSteps} {L : Link}
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true) {i s' f g : Id} {T0 : Ty} {tparams : List Id}
    {inv eq : Option Id} (hs : lookup_sort R.sorts (L.srt i) = .Ok (.Sort s' tparams inv eq))
    (harr : isArrow T0 = true) (hk : L.fieldKind R i (.Param f T0) = .code g)
    (hty : (match L.fieldFnTy R (L.fieldKey i f) with
      | some U => tyEq 100 U (fnFieldTy (L.instArrow R i T0))
      | none => false) = true) :
    L.appTy R g = some (fnFieldTy (arrowAt (tparams.zip (L.instTargs R i)) T0)) := by
  obtain ⟨hnv, hg⟩ := fieldKind_code harr hk
  obtain ⟨Ts, U, hxT, hgT, -⟩ := appCheckL_spec (hψ _ (Inox.Lowered.mem_of_lookup hg))
  simp only at hxT hgT
  split at hty
  · next U0 hU0 =>
    have hx : L.xTy R (L.fieldKey i f) = some U0 := by
      simp only [Option.isNone_iff_eq_none] at hnv
      simp [Link.xTy, hnv, hU0]
    rw [hx] at hxT
    cases hxT
    rw [hgT, Inox.Lowered.tyEq_eq _ _ _ hty, instArrow_eq hs]
  · cases hty

/-- The sorts that `cloSort` holds of are of `CloSorts`. -/
theorem cloSorts_spec {R : InputRead} {r : TermSteps} {L : Link} {S : List Id}
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true) (h : S.all (L.cloSort R S) = true) :
    L.CloSorts R S := by
  intro s hs
  have h := List.all_eq_true.mp h s hs
  unfold Link.cloSort at h
  split at h
  · next s' tps inv hsl =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨hri, rfl⟩, -⟩, hl⟩, he⟩, hc⟩ := h
    refine ⟨tps, inv, hsl, hl, tysEqB_eq he, hri, fun c fs hm f T hf => ?_⟩
    have := hc _ hm
    simp only [bne_self_eq_false, Bool.false_or, List.all_eq_true] at this
    have := this _ hf
    simp only [Bool.or_eq_true, Bool.and_eq_true] at this
    rcases this with ⟨hp, ht⟩ | ⟨⟨harr, hk⟩, hty⟩
    · exact .inl ⟨hp, tyEq_eq _ _ _ ht⟩
    · refine .inr ⟨harr, ?_⟩
      generalize hfk : L.fieldKind R s (.Param f T) = k at hk
      cases k with
      | code g =>
        refine ⟨g, _, rfl, fnSort_disp hψ hsl harr hfk hty, ?_⟩
        rw [erase_fnFieldTy, arrowAt, ite_eq_left harr]
      | _ => simp at hk
  · cases h

/-- Inox types the arguments of `ArgT` of the types of `argAsIs` as they are. -/
theorem has_type_argAsIs {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {H : Ty → Bool} {vars : List Binding} {a : Value} {T : Ty}
    (h : argAsIs H R.ctors R.sorts T = true) (ha : ArgT O R H a T) : O.has_type R.program (.Env [] vars) a T = true := by
  simp only [argAsIs, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨⟨hf, he⟩, hH⟩
  · exact has_type_arg hO hTW ha.1.1 h
  · have h1 := ha.2 (by cases T <;> simp_all [isFnTy]) hH vars
    rwa [Inox.Lowered.tyEq_eq _ _ _ he] at h1

/-- `has_type_argAsIs` of each argument. -/
theorem have_types_argAsIs {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) {H : Ty → Bool} {vars : List Binding} :
    ∀ {vs : List Value} {Ts : List Ty},
      Ts.all (argAsIs H R.ctors R.sorts) = true → List.Forall₂ (ArgT O R H) vs Ts →
      O.have_types R.program (.Env [] vars) vs Ts = true
  | [], [], _, _ => by rw [(hTW.so hO).have_types]; twf
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | v :: vs, T :: Ts, hT, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hT
    obtain ⟨h, hr⟩ := List.forall₂_cons.mp h
    up_typing
    simp only [Bool.and_eq_true]
    exact ⟨has_type_argAsIs hO hTW hT.1 h, have_types_argAsIs hO hTW hT.2 hr⟩

/-- `has_type_argAsIs` of each argument, of the parameters of a dependent type. -/
theorem params_have_types_argAsIs {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) {H : Ty → Bool} :
    ∀ {ps : List Param} {vs : List Value} {vars : List Binding},
      (param_types ps).all (argAsIs H R.ctors R.sorts) = true →
      List.Forall₂ (ArgT O R H) vs (param_types ps) →
      O.params_have_types R.program (.Env [] vars) vs ps = true
  | [], [], _, _, _ => by rw [(hTW.so hO).params_have_types]; twf
  | [], _ :: _, _, _, h => by simp [param_types] at h
  | .Param _ _ :: _, [], _, _, h => by simp [param_types] at h
  | .Param x T :: ps, v :: vs, vars, hT, h => by
    simp only [param_types, List.all_cons, Bool.and_eq_true] at hT h
    obtain ⟨h, hr⟩ := List.forall₂_cons.mp h
    up_typing
    simp only [Bool.and_eq_true]
    exact ⟨has_type_argAsIs hO hTW hT.1 h, params_have_types_argAsIs hO hTW hT.2 hr⟩

/-- A type of `argAsIs` is no refinement. -/
theorem baseTy_argAsIs {H : Ty → Bool} {cs : List Constructor} {ss : List ADTSort} {T : Ty}
    (h : argAsIs H cs ss T = true) : baseTy T = T := by
  cases T <;> simp_all [argAsIs, argTyOk, argTyOk0, baseTy]

/-- The typing symbol of the results of an uninterpreted function (`Link.restypOf`) holds of what
they are lowered to: Inox gives the arguments the types of the parameters, so that it gives the
results the type of the results of the interpretation. -/
theorem restyp_graph {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hit : R.InterpsTyped O) {r : TermSteps} {L : Link}
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true)
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (hυ : unintsCheck R r L = true)
    (htys : ∀ t ∈ L.tys, tysCheck R r L t = true) {f c g t : Id} (hu : L.υ.lookup f = some c)
    (hg : L.ψ.lookup f = some g)
    (ht : L.restypOf R f t = true) {ks : List LK} {k : LK}
    (hk : (L.sig R).apps g = some (ks, k)) {vs : List Value}
    (hHas : Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs)) {fuel : Int} {v : Value}
    (hv : unintEval O R.program fuel f vs = .Ok v) {v' : Value}
    (hvk : VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L)) :
    ∃ gt, appGraph cd O R L (codesT O R.program cd) D t = some gt ∧ gt [v'] = .Ok (.BoolV true) := by
  unfold Link.restypOf at ht
  split at ht
  · next f' T g' t' k' U' hfd hg' hft =>
    rw [hg] at hg'
    cases hg'
    split at ht
    · next Ts U _ k0 hst hks =>
      simp only [Bool.and_eq_true, Bool.or_eq_true] at ht
      obtain ⟨⟨⟨⟨hcl, hTs⟩, hkk⟩, hkT⟩, hU'⟩ := ht
      have hff : f' = f := by simpa using List.find?_some hfd
      subst hff
      have hfm := List.mem_of_find?_eq_some hfd
      -- the kinds of the applications are those of the plain type of `f'`
      obtain ⟨-, hvn, -⟩ := (unintsCheck_spec hυ).2 _ _ (Inox.Lowered.mem_of_lookup hu)
      obtain ⟨hna, hk⟩ := sig_apps_inv hk
      obtain ⟨Ts0, U0, hxT, hgT, -, -, -, hL⟩ :=
        appCheckL_spec (hψ _ (Inox.Lowered.mem_of_lookup hg))
      obtain ⟨hS, hArgs, -⟩ := hL hna
      rw [xTy_fv (fvTy_unint hvn hfd)] at hxT
      have hTb : Ts.map baseTy = Ts := by
        rw [List.map_congr_left fun T h => baseTy_argAsIs (List.all_eq_true.mp hTs T h)]; simp
      have hT0 : Ts0 = Ts := by
        cases T <;> simp only [unintSigTys, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hst
        all_goals
          obtain ⟨rfl, rfl⟩ := hst
          simp only [plainTy, Option.some.injEq, Ty.FunctionType.injEq] at hxT
          rw [← hxT.1]
          split
          · rfl
          · exact hTb
      subst hT0
      simp only [hgT, Option.bind_some, funKinds, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hk hks
      obtain ⟨rfl, rfl⟩ := hk
      obtain ⟨-, rfl⟩ := hks
      have hargs := (args_of_has_fn hS (cloSorts_spec hψ (cloSorts_ok L R)) hgt hArgs hHas).2
      -- the result is typed
      have hvT : O.has_type R.program (.Env [] []) v U = true := by
        unfold unintEval at hv
        by_cases hpos : fuel ≤ 0
        · simp [hpos] at hv
        simp only [hpos, ite_false, InputRead.program] at hv
        split at hv
        · next f0 tps0 ps' b hl =>
          obtain ⟨hmi, ps'', b', hi⟩ := lookup_interpretation_mem hl
          simp only [Interpretation.Interpretation.injEq] at hi
          obtain ⟨h1, h2, rfl, rfl⟩ := hi
          subst f0 tps0
          split at hv
          · next bs' hbs' =>
            have hft := (hit.2 f' [] _ hfm [] ps' b hmi rfl).1
            simp only [List.zip_nil_left, tyAt_nil] at hft
            have happ : apply O R.program true fuel (interpClosure T ps' b) vs = .Ok v :=
              Inox.Truth.fapply_sound_guarded hO hTW (by rw [fapply_interp hpos hbs']; exact hv)
            unfold FunTyped at hft
            cases T <;> simp only [unintSigTys, reduceCtorEq, Option.some.injEq,
              Prod.mk.injEq] at hst
            · obtain ⟨rfl, rfl⟩ := hst
              exact ((hft.2.2 vs (args_of_argT hargs)).answer hTW fuel v happ).2
                (have_types_argAsIs hO hTW hTs hargs)
            · obtain ⟨rfl, rfl⟩ := hst
              obtain ⟨bs, -, h⟩ := ((hft.2.2 vs (args_of_argT hargs)).answer hTW fuel v happ).2
                (params_have_types_argAsIs hO hTW hTs hargs)
              exact has_type_closedC hTW hcl h
          · cases hv
          · cases hv
        · cases hv
        · cases hv
      have hvT' : O.has_type R.program (.Env [] []) v U' = true := by
        rcases hU' with h | h
        · rw [Inox.Lowered.tyEq_eq _ _ _ h]; exact hvT
        · rw [Inox.Lowered.tyEq_eq _ _ _ h]; exact has_type_base hO hTW U hvT
      have hG := tysGraph_appGraph (cd := cd) (D := D) (O := O) (C := codesT O R.program cd) htys
        _ _ _ _ hft
      refine ⟨_, hG, ?_⟩
      obtain ⟨a, hl, ha⟩ := vk_of_symKind hkk ((codesAtTy_link hO hTW).vk hkT hvT' hvk)
      simp only [typingGS, Result.Ok.injEq, Value.BoolV.injEq, decide_eq_true_eq]
      exact ⟨v', rfl, a, hl, v, hvT', ha⟩
    · cases ht
  · cases ht

/-- The typing symbols of `Link.valKindsOf` hold of what the values of their kinds are lowered to:
such a value is of the type of the symbol. -/
theorem valKinds_graph {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {r : TermSteps} {L : Link} (htys : ∀ t ∈ L.tys, tysCheck R r L t = true) :
    ValTypOk (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L)
      (appGraph cd O R L (codesT O R.program cd) D) := by
  intro t k hk
  simp only [Link.sig, Link.valKindsOf] at hk
  split at hk
  · next t' k' U hft =>
    have hG := tysGraph_appGraph (cd := cd) (D := D) (O := O) (C := codesT O R.program cd) htys _ _ _ _ hft
    refine ⟨_, hG, fun v v' hv hvk => ?_⟩
    rcases List.mem_append.mp hk with hk | hk
    · split at hk
      · next hc =>
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨⟨⟨hat, hal⟩, hS⟩, hkk⟩, hkT⟩ := hc
        obtain rfl := List.mem_singleton.mp hk
        rw [argL_paramKind hal] at hv
        have h0 := argL_ofTy (ds := L.ds R) (dsIn_link L R) (richIn_link L R fun _ h => h) hS hal hv
        have hvT : O.has_type R.program (.Env [] []) v U = true := has_type_arg hO hTW h0 hat
        obtain ⟨a, hl, ha⟩ := vk_of_symKind hkk ((codesAtTy_link hO hTW).vk hkT hvT hvk)
        simp only [typingGS, Result.Ok.injEq, Value.BoolV.injEq, decide_eq_true_eq]
        exact ⟨v', rfl, a, hl, v, hvT, ha⟩
      · cases hk
    · split at hk
      · next As B =>
        obtain ⟨g, -, hk⟩ := List.mem_flatMap.mp hk
        split at hk
        · next T hT =>
          split at hk
          · next he =>
            simp only [Bool.and_eq_true] at he
            obtain ⟨he, hgc⟩ := he
            obtain ⟨hk, hkk⟩ := List.mem_filter.mp hk
            simp only [Bool.and_eq_true] at hkk
            obtain ⟨hkk, hkT⟩ := hkk
            have hcd : CodeTy O R L g v := by
              rcases List.mem_cons.mp hk with rfl | hk
              · cases hv; assumption
              · obtain rfl := List.mem_singleton.mp hk
                cases hv; assumption
            obtain ⟨T', hT', -, hty⟩ := hcd
            rw [hT] at hT'
            cases hT'
            have hvT := hty hgc []
            rw [← Inox.Lowered.tyEq_eq _ _ _ he] at hvT
            obtain ⟨a, hl, ha⟩ := vk_of_symKind hkk ((codesAtTy_link hO hTW).vk hkT hvT hvk)
            simp only [typingGS, Result.Ok.injEq, Value.BoolV.injEq, decide_eq_true_eq]
            exact ⟨v', rfl, a, hl, v, hvT, ha⟩
          · cases hk
        · cases hk
      · cases hk
  · cases hk

/-- A value of a type is lowered to itself at a kind of its primitive values. -/
theorem vk_primKind {K : CMap} {C : Codes} {CT : DCodes} {cs : List Constructor}
    {ss : List ADTSort} {k : LK} {T : Ty} {v : Value} (hk : primKindOk k T = true)
    (hp : Inox.Encoded.IsPrim v = true) (hv : OfTy cs ss T v) : VK K C k v v CT := by
  unfold primKindOk at hk
  split at hk <;> cases hv
  all_goals first
    | exact ⟨hp, rfl⟩
    | exact ⟨⟨_, rfl⟩, rfl⟩
    | simp_all [VK]

/-- The typing symbol of the primitive type that the result of an uninterpreted function refines
(`Link.rtypOf`) holds of its results: values of that type. -/
theorem rtyp_graph {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) {r : TermSteps} {L : Link}
    (htys : ∀ t ∈ L.tys, tysCheck R r L t = true) {f f' t : Id} {ps : List Param} {U : Ty}
    (hfd : R.unintTys.find? (·.1 == f) = some (f', [], .PiType ps U))
    (ht : L.rtypOf R f = some t) {v : Value} (hv : OfTy R.ctors R.sorts (baseTy U) v) :
    Inox.Encoded.IsPrim v = true ∧
      ∃ gt, appGraph cd O R L (codesT O R.program cd) D t = some gt ∧ gt [v] = .Ok (.BoolV true) := by
  unfold Link.rtypOf at ht
  rw [hfd] at ht
  simp only at ht
  split at ht
  · next hib =>
    have hpv : Inox.Encoded.IsPrim v = true := isPrim_basicTy hib hv
    refine ⟨hpv, ?_⟩
    obtain ⟨⟨t1, k1, T1⟩, -, he⟩ := List.exists_of_findSome?_eq_some ht
    simp only at he
    split at he
    · next t0 k U' hf =>
      split at he
      · next hc =>
        cases he
        simp only [Bool.and_eq_true] at hc
        obtain ⟨hkp, hU⟩ := hc
        have hG := tysGraph_appGraph (cd := cd) (D := D) (O := O) (C := codesT O R.program cd) htys
          _ _ _ _ hf
        refine ⟨_, hG, ?_⟩
        have hUe := Inox.Lowered.tyEq_eq _ _ _ hU
        subst hUe
        simp only [typingGS, Result.Ok.injEq, Value.BoolV.injEq, decide_eq_true_eq]
        refine ⟨v, rfl, typingAt_of ⟨v, has_type_arg hO hTW hv (argTyOk_basicTy hib), ?_⟩⟩
        exact vk_primKind hkp hpv hv
      · cases he
    · cases he
  · cases ht

/-- The type of a variable of the input other than one of function values or of dependent tuples
mentions no variable. -/
theorem closed_tyOf {R : InputRead} (hR : R.funTysOk = true) {x : Id} {T : Ty}
    (hx : R.vars.lookup x = some T) (hf : isFnTy (R.tyOf x T) = false)
    (hs : ∀ ps U, R.tyOf x T ≠ .SigmaType ps U) : closedIn 100 [] (R.tyOf x T) = true := by
  unfold InputRead.funTysOk at hR
  simp only [Bool.and_eq_true] at hR
  have hm := Inox.Lowered.mem_of_lookup hx
  have h1 := List.all_eq_true.mp hR.1.1 (x, T) hm
  have h3 := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hR.2 (x, T) hm)).1
  simp only [hf, Bool.false_or] at h3
  unfold InputRead.tyOf at hf hs ⊢
  simp only at h1
  cases hl : R.funTys.lookup x with
  | none => exact h3
  | some T' =>
    rw [hl, Option.getD_some] at hf hs
    rw [Option.getD_some]
    simp only [hl] at h1
    have he := Inox.Lowered.tyEq_eq 100 _ _ h1
    rw [(varTy_of_not_sigma hs).1] at he
    have hp : plainTy T' = T' := by cases T' <;> first | rfl | cases hf
    rwa [← hp, he]

/-- What `Link.typedVars` says of the variables of the query that it types: a variable of no
function type, or one of a closed type of function values (`fnTypedAsm`). -/
theorem typedVars_spec {R : InputRead} {L : Link} {q g : Id} (h : (q, g) ∈ L.typedVars R) :
    (∃ x T k k' g0, R.vars.lookup x = some T ∧ isFnTy (R.tyOf x T) = false ∧
      closedIn 100 [] (R.tyOf x T) = true ∧
      L.ctx R x = some (.Variable q, k) ∧ symKind k' k = true ∧
      L.tys.find? (·.1 == g) = some (g0, k', R.tyOf x T) ∧
      L.fnKindOk R (R.tyOf x T) k = true) ∨ fnTypedAsm R L g q = true := by
  unfold Link.typedVars at h
  obtain ⟨⟨x, T0⟩, -, hx⟩ := List.mem_filterMap.mp h
  simp only at hx
  split at hx
  · next T q' k hT hctx =>
    split at hx
    · right
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hx
      obtain ⟨t, ht, rfl, rfl⟩ := hx
      have h1 := List.find?_some ht
      exact h1
    · next hnf =>
      left
      split at hx
      · next g' k1 T1 _ =>
        split at hx
        · next g0 k' T' hf =>
          split at hx
          · next hok =>
            cases hx
            simp only [Bool.and_eq_true] at hok
            obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok
            have e2 := Inox.Lowered.tyEq_eq _ _ _ h2
            subst e2
            exact ⟨x, T, k, k', g0, hT, by simpa using hnf, h3, hctx, h1, hf, h4⟩
          · cases hx
        · cases hx
      · cases hx
  · cases hx

/-- What `fnTypedAsm` says: `q` is the lowering of a function variable of the input, of a closed
function type, whose typing symbol is `g`. -/
theorem fnTypedAsm_spec {R : InputRead} {L : Link} {g q : Id} (h : fnTypedAsm R L g q = true) :
    ∃ x T k k' g0, R.vars.lookup x = some T ∧ isFnTy (R.tyOf x T) = true ∧
      closedIn 100 [] (R.tyOf x T) = true ∧ L.ctx R x = some (.Variable q, k) ∧
      symKind k' k = true ∧ L.tys.find? (·.1 == g) = some (g0, k', R.tyOf x T) ∧
      L.fnKindOk R (R.tyOf x T) k = true := by
  unfold fnTypedAsm at h
  obtain ⟨⟨x, T0⟩, -, hx⟩ := List.any_eq_true.mp h
  simp only at hx
  split at hx
  · next T hT =>
    simp only [Bool.and_eq_true] at hx
    obtain ⟨⟨hf, hc⟩, hm⟩ := hx
    split at hm
    · next q' k g0 k' T' hq hfd =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      obtain ⟨⟨⟨rfl, hk⟩, hty⟩, hkT⟩ := hm
      cases Inox.Lowered.tyEq_eq _ _ _ hty
      exact ⟨x, T, k, k', g0, hT, hf, hc, hq, hk, hfd, hkT⟩
    · cases hm
  · cases hx


/-- The invariant of a datatype holds of a value of the datatype: its call at an expression of
that value is `true`. -/
theorem inv_call_holds {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hBI : InvsBool O R.program) (hIH : InvsHeld O R.program) {bs : List Binding} {e : Expr}
    {s f s0 : Id} {tps : List Ty} {tparams : List Id} {eq : Option Id} {v : Value}
    (he : ∀ m, feval noGraph O R.program m (.Env [] bs) e = .Ok v)
    {w : List Binding} (hv : O.has_type R.program (.Env [] w) v (.ADTType s tps) = true)
    (hs : lookup_sort R.sorts s = .Ok (.Sort s0 tparams (some f) eq)) :
    ∃ N : Int, ∀ m, N ≤ m →
      feval noGraph O R.program m (.Env [] bs) (.FunctionInvocation f tps [e]) =
        .Ok (.BoolV true) := by
  simp only [InputRead.program] at hv he ⊢
  have hv0 := hv
  (rw [(hTW.so hO).has_type] at hv <;> try twf)
  cases v with
  | ADTV c tps0 vs =>
    simp only at hv
    split at hv
    · next c' s2 fs2 hc' =>
      rw [hs] at hv
      have hwi := hTW.wf_adt_inv hO hv0 hc' hs
      simp (disch := exact hwi) only [Bool.and_eq_true, (hTW.so hO).invariant_holds,
        decide_eq_true_eq] at hv
      obtain ⟨_, _, N, r, hN, hr⟩ := hv
      obtain rfl := holds_bool (hBI _ _ _ _ _ hs _ _ _ _ _ hN) hr
      simp only [env_types] at hN
      refine ⟨N, fun m hm => ?_⟩
      have hcall := (Inox.FMono.fcall_mono_all hO (G := noGraph) (O := O)
        (P := .Program R.funs R.ctors R.sorts R.interps
          (if R.extEq then .ExtensionalEquality else .NoFunctionEquality)
          (if R.total then .TotalFunctions else .PartialFunctions)) hm f tps
        [] [.ADTV c tps0 vs]).ok (hIH _ _ _ _ _ hs _ _ _ _ _ hN)
      simp [fevalA, feval_listA, he m, hcall, env_types]
    · simp at hv
  | _ => simp at hv

/-- The conjuncts of an expression that isn't a conjunction are itself. -/
theorem conjsOf_not_and {b : Expr} (h : ¬ ∃ cs, b = .And cs) : conjsOf b = [b] := by
  cases b <;> simp_all [conjsOf]

/-- The expression `q'` of the query holds in the reading `QH`, and evaluates to `true` where it has
no equality of function values. -/
def PHe (G : Graph) (O : Oracle) (P : Program) (D : List Data) (S : List Sig) (Γ : List (Id × Ty))
    (env : Env) (m : Int) (q' : Expr) : Prop :=
  QH G O P D S m Γ env q' ∧
    (hasFnEq D S Γ q' = false → feval G O P m env q' = .Ok (.BoolV true))

theorem phe_of_eval {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {Γ : List (Id × Ty)} {env : Env} {m : Int} {q' : Expr}
    (h : feval G O P m env q' = .Ok (.BoolV true)) : PHe G O P D S Γ env m q' :=
  ⟨.bool h, fun _ => h⟩

/-- A variable of the query is equal to itself, whatever its type but the sets of function
values. -/
theorem varEq_holds {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program} {D : List Data}
    (hD : DataOk D) (hF : FoData D) (hPD : ProgData D P) {S : List Sig} {Γ : List (Id × Ty)}
    {env : Env} {m : Int} {y : Id} {T : Ty} {w : Value}
    (hq : (inferQ D S Γ (.Equals (.Variable y) (.Variable y))).isSome = true)
    (hT : Γ.lookup y = some T) (hns : ∀ As B, T ≠ .SetType (.FunctionType As B))
    (hw : lookup_var (env_vars env) y = .Ok w) (hv : HasV D w T) :
    PHe G O P D S Γ env m (.Equals (.Variable y) (.Variable y)) := by
  obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.mp hq
  have hev : feval G O P m env (.Variable y) = .Ok w := by simp only [fevalA, hw]
  cases inferQ_sound hD hF S Γ _ _ hq' with
  | leaf h =>
    cases h with
    | equals ha _ hE =>
      cases ha with
      | var hx _ =>
        rw [hT] at hx
        cases hx
        rcases hE with hE | ⟨As, B, rfl, _⟩ | ⟨A, rfl, As, B, rfl, _⟩
        · refine phe_of_eval ?_
          rw [feval_equals_ok hev hev, value_eq_hasV hD hO P hPD hE hv hv]
          simp
        · refine ⟨.fnEq ?_ hev hev rfl, fun h => ?_⟩
          · simp [tyE, hT, arrowTyB]
          · simp [hasFnEq, tyE, hT, arrowTyB] at h
        · exact absurd rfl (hns As B)

/-- An assumption that holds, on an expression that holds. -/
theorem PHe.assume {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {Γ : List (Id × Ty)} {env : Env} {m : Int} {a b : Expr}
    (ha : feval_boolA (asmC G O P) G O P m env a = .Ok true) (hb : PHe G O P D S Γ env m b) :
    PHe G O P D S Γ env m (.Assume a b) := by
  refine ⟨.assume (fevalA_of_boolA ha) hb.1, fun hf => ?_⟩
  have hb' := hb.2 (by simpa [hasFnEq] using hf)
  simp [fevalA, ha, hb']

/-- Where the conjuncts that `guardStrip` removes are `true`, an expression holds, or doesn't, in
the reading `QH`, as what `guardStrip` leaves of it. -/
theorem guardStrip_qh {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {Γ : List (Id × Ty)} {env : Env} {m : Int} {hd : Expr → Bool} :
    ∀ k q, (∀ e ∈ stripGuards hd k q, feval G O P m env e = .Ok (.BoolV true)) →
      (QH G O P D S m Γ env (guardStrip hd k q) → QH G O P D S m Γ env q) ∧
      (QF G O P D S m Γ env (guardStrip hd k q) → QF G O P D S m Γ env q)
  | 0, q, _ => by simp [guardStrip]
  | k + 1, q, H => by
    have hT := fun v => guardStrip_eval' (A := asmC G O P) (G := G) (O := O) (P := P) (n := m)
      (env := env) (hd := hd) (k + 1) q v H
    unfold guardStrip at hT ⊢
    split
    · rename_i a b
      simp only at hT
      have H1 : ∀ e ∈ (condsOf a).filter hd, feval G O P m env e = .Ok (.BoolV true) :=
        fun e he => H e (by simp only [stripGuards]; exact List.mem_append_left _ he)
      have ih := guardStrip_qh k b (D := D) (S := S) (Γ := Γ) (m := m) (env := env) (hd := hd)
        fun e he => H e (by simp only [stripGuards]; exact List.mem_append_right _ he)
      split
      · next hr =>
        have ha := guardRest_true' H1 hr (fun _ h => by cases h)
        exact ⟨fun h => .assume ha (ih.1 h), fun h => .assume ha (ih.2 h)⟩
      · next a' hr =>
        simp only [hr] at hT
        have ha := fun h' => guardRest_true' H1 hr (fun _ h => by cases h; exact h')
        refine ⟨fun h => ?_, fun h => ?_⟩
        · cases h with
          | assume hp hb => exact .assume (ha hp) (ih.1 hb)
          | bool h => exact .bool (hT _ h)
        · cases h with
          | assume hp hb => exact .assume (ha hp) (ih.2 hb)
          | bool h => exact .bool (hT _ h)
    · rename_i a b
      simp only at hT
      have H1 : ∀ e ∈ (condsOf a).filter hd, feval G O P m env e = .Ok (.BoolV true) :=
        fun e he => H e (by simp only [stripGuards]; exact List.mem_append_left _ he)
      have ih := guardStrip_qh k b (D := D) (S := S) (Γ := Γ) (m := m) (env := env) (hd := hd)
        fun e he => H e (by simp only [stripGuards]; exact List.mem_append_right _ he)
      split
      · next hr =>
        have ha := guardRest_true' H1 hr (fun _ h => by cases h)
        refine ⟨fun h => ?_, fun h => ?_⟩
        · cases h with
          | not h => exact .not (.imp (.bool ha) (ih.2 h))
          | bool h => simp only [hr] at hT; exact .bool (hT _ h)
        · cases h with
          | not h => exact .not (.impR (ih.1 h))
          | bool h => simp only [hr] at hT; exact .bool (hT _ h)
      · next a' hr =>
        simp only [hr] at hT
        have hneg : ∀ (e : Expr) (c : Bool), feval G O P m env e = .Ok (.BoolV c) →
            feval G O P m env (.Not e) = .Ok (.BoolV !c) := fun e c h => by
          simp [fevalA, feval_boolA, h]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · cases h with
          | not h =>
            cases h with
            | imp ha hb => exact .not (.imp ha (ih.2 hb))
            | bool h => exact .bool (hT _ (hneg _ _ h))
          | bool h => exact .bool (hT _ h)
        · cases h with
          | not h =>
            cases h with
            | impL ha => exact .not (.impL ha)
            | impR hb => exact .not (.impR (ih.1 hb))
            | bool h => exact .bool (hT _ (hneg _ _ h))
          | bool h => exact .bool (hT _ h)
    · exact ⟨id, id⟩

/-- `guardStrip` leaves no equality of function values where there was none. -/
theorem guardStrip_noFnEq {D : List Data} {S : List Sig} {Γ : List (Id × Ty)} {hd : Expr → Bool} :
    ∀ k q, hasFnEq D S Γ q = false → hasFnEq D S Γ (guardStrip hd k q) = false
  | 0, q, h => by simpa [guardStrip] using h
  | k + 1, q, h => by
    unfold guardStrip
    split
    · have h' := guardStrip_noFnEq (hd := hd) k _ (by simpa [hasFnEq] using h)
      split
      · exact h'
      · simpa [hasFnEq] using h'
    · simp only [hasFnEq, Bool.or_eq_false_iff] at h
      have h' := guardStrip_noFnEq (hd := hd) k _ h.2
      split <;> simp [hasFnEq, h.1, h']
    · exact h

/-- `PHe` of what `guardStrip` leaves of an expression, where what it removes is `true`. -/
theorem guardStrip_phe {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {Γ : List (Id × Ty)} {env : Env} {m : Int} {hd : Expr → Bool} (k : Nat) (q : Expr)
    (H : ∀ e ∈ stripGuards hd k q, feval G O P m env e = .Ok (.BoolV true))
    (h : PHe G O P D S Γ env m (guardStrip hd k q)) : PHe G O P D S Γ env m q :=
  ⟨(guardStrip_qh k q H).1 h.1, fun hf => guardStrip_eval' k q _ H (h.2 (guardStrip_noFnEq k q hf))⟩

/-- What an expression under assumptions that `typedAsm` accepts needs to hold: that the assumptions
hold, and that what `ok` accepts under them does. -/
theorem typedAsmsOk_holds {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {Γ : List (Id × Ty)} {env : Env} {R : InputRead} {L : Link} {Γs : List (Id × Ty)}
    {ok : Expr → Bool}
    (hAsm : ∀ a, typedAsm R L Γs a = true → ∃ N : Int, ∀ m, N ≤ m →
      feval_boolA (asmC G O P) G O P m env a = .Ok true)
    (hok : ∀ b, ok b = true → ∃ N : Int, ∀ m, N ≤ m → PHe G O P D S Γ env m b) :
    ∀ n q', typedAsmsOk R L Γs ok n q' = true →
      ∃ N : Int, ∀ m, N ≤ m → PHe G O P D S Γ env m q' := by
  intro n
  induction n with
  | zero => intro q' h; simp [typedAsmsOk] at h
  | succ n ih =>
    intro q' h
    cases q' with
    | Assume a b =>
      simp only [typedAsmsOk, Bool.and_eq_true, Bool.or_eq_true] at h
      rcases h with ⟨ha, hb⟩ | h
      · obtain ⟨Na, hNa⟩ := hAsm a ha
        obtain ⟨Nb, hNb⟩ := hb.elim (hok b) (ih b)
        exact ⟨max Na Nb, fun m hm => .assume (hNa m (le_trans (le_max_left _ _) hm))
          (hNb m (le_trans (le_max_right _ _) hm))⟩
      · -- the conjunction of an assumption that holds with another one `c`
        split at h
        · rename_i a1 c
          simp only [Bool.and_eq_true, Bool.or_eq_true] at h
          obtain ⟨ha, hb⟩ := h
          obtain ⟨Na, hNa⟩ := hAsm a1 ha
          obtain ⟨Nb, hNb⟩ := hb.elim (hok _) (ih _)
          refine ⟨max Na Nb, fun m hm => ?_⟩
          have hA' := hNa m (le_trans (le_max_left _ _) hm)
          have hB' := hNb m (le_trans (le_max_right _ _) hm)
          have hand (hc : feval_boolA (asmC G O P) G O P m env c = .Ok true) :
              feval_boolA (asmC G O P) G O P m env (.And [a1, c]) = .Ok true := by
            rw [feval_boolA, fevalA, feval_andA, hA']
            simp only [dite_true, feval_andA, hc]
          have hinv (he : feval G O P m env (.Assume c b) = .Ok (.BoolV true)) :
              feval G O P m env (.Assume (.And [a1, c]) b) = .Ok (.BoolV true) := by
            rw [fevalA] at he
            split at he
            · rename_i bc hc
              split at he
              · subst_vars
                rw [fevalA, hand hc]
                simp [he]
              · cases he
            · cases he
            · cases he
          refine ⟨?_, fun hf => hinv (hB'.2 (by simpa [hasFnEq] using hf))⟩
          cases hB'.1 with
          | assume hp hb => exact .assume (fevalA_of_boolA (hand (by rw [feval_boolA, hp]))) hb
          | bool he => exact .bool (hinv he)
        · simp at h
    | _ => simp [typedAsmsOk] at h

/-- What `typedAsm` says. -/
theorem typedAsm_spec {R : InputRead} {L : Link} {Γs : List (Id × Ty)} {a : Expr}
    (h : typedAsm R L Γs a = true) :
    (∃ g q, a = .FunctionInvocation g [] [.Variable q] ∧
      ((q, g) ∈ L.typedVars R ∨ fnTypedAsm R L g q = true)) ∨
    (∃ g e, a = .FunctionInvocation g [] [e] ∧
      (pathTypedAsm R L g e = true ∨ witTypedAsm R L g e = true ∨ depTypedAsm R L g e = true)) ∨
    (∃ x T, R.vars.lookup x = some T ∧ closedIn 100 [] (R.tyOf x T) = true ∧
      unfTypingOk R L (L.ctx R) 40 (.Variable x) (R.tyOf x T) none a = true) ∨
    setTypingAsm R L Γs a = true := by
  simp only [typedAsm, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · split at h
    · next g q =>
      simp only [Bool.or_eq_true, List.contains_iff_mem] at h
      exact .inl ⟨g, q, rfl, h⟩
    · cases h
  · split at h
    · next g e =>
      simp only [Bool.or_eq_true, or_assoc] at h
      exact .inr (.inl ⟨g, e, rfl, h⟩)
    · cases h
  · obtain ⟨⟨x, T0⟩, -, hx⟩ := List.any_eq_true.mp h
    simp only at hx
    split at hx
    · next T hT =>
      simp only [Bool.and_eq_true] at hx
      exact .inr (.inr (.inl ⟨x, T, hT, hx.1, hx.2⟩))
    · cases hx
  · exact .inr (.inr (.inr h))

/-- What `setTypingAsm` says. -/
theorem setTypingAsm_spec {R : InputRead} {L : Link} {Γs : List (Id × Ty)} {a : Expr}
    (h : setTypingAsm R L Γs a = true) :
    ∃ q B0 B1 e rest b x T U, a = .IfExpr (.Equals (.Variable q) (.FiniteSet [] B0))
        (.BooleanLiteral true) (.Assume (.Equals (.Variable q)
          (.SetUnion (.SetAdd (.FiniteSet [] B1) (.Variable e)) (.Variable rest))) b) ∧
      e ≠ rest ∧ Γs.lookup e = some .IntegerType ∧ Γs.lookup rest = some (.SetType .IntegerType) ∧
      L.pre e = none ∧ L.pre rest = none ∧ (L.wkeys R).lookup e = none ∧
      (L.wkeys R).lookup rest = none ∧ L.lc.lookup e = none ∧ L.lm.lookup rest = none ∧
      (∃ e0, L.sd.find? (·.2.1 == e) = some (x, e0, rest)) ∧
      (∃ e1 r1, L.sd.find? (·.2.2 == rest) = some (x, e1, r1)) ∧
      R.vars.lookup x = some T ∧ R.tyOf x T = .SetType U ∧ intRefTy 100 U = true ∧
      L.ctx R x = some (.Variable q, .mset (some .IntegerType) .int) ∧
      ∀ c ∈ conjsOf b, refTypingAt R L (.Variable e) .int U c = true ∨
        (∃ y p, (x, y, p) ∈ setPredsOf R ∧ c = pRen y e p) ∨
        ∃ g g0 T', c = .FunctionInvocation g [] [.Variable rest] ∧
          L.tys.find? (·.1 == g) = some (g0, .mset (some .IntegerType) .int, T') ∧
          (T' = .SetType U ∨ U = .IntegerType ∧ ∃ z y p, (x, y, p) ∈ setPredsOf R ∧
            T' = .SetType (.RefinementType z .IntegerType (pRen y z p))) := by
  unfold setTypingAsm at h
  split at h
  · next q B0 q' B1 e rest b =>
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq, hne⟩, hΓe⟩, hΓr⟩, hpe⟩, hpr⟩, hwe⟩, hwr⟩, hlc⟩, hlm⟩, h⟩ := h
    subst hq
    have hΓe' : Γs.lookup e = some .IntegerType := by
      split at hΓe
      · assumption
      · cases hΓe
    have hΓr' : Γs.lookup rest = some (.SetType .IntegerType) := by
      split at hΓr
      · assumption
      · cases hΓr
    split at h
    · next x e0 rest0 x' e1 r1 hf1 hf2 =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hr0, hx'⟩, h⟩ := h
      subst hr0 hx'
      split at h
      · next T hT =>
        split at h
        · next U hU =>
          simp only [Bool.and_eq_true, List.all_eq_true] at h
          obtain ⟨⟨hU', hctx⟩, hcs⟩ := h
          have hctx' : L.ctx R x' = some (.Variable q', .mset (some .IntegerType) .int) := by
            revert hctx
            split
            · next q0 hq0 => simp only [beq_iff_eq]; rintro rfl; exact hq0
            · simp
          refine ⟨q', B0, B1, e, rest0, b, x', T, U, rfl, hne, hΓe', hΓr', hpe, hpr, hwe, hwr, hlc, hlm,
            ⟨e0, hf1⟩, ⟨e1, r1, hf2⟩, hT, hU, hU', hctx', fun c hc => ?_⟩
          have := hcs c hc
          simp only [Bool.or_eq_true] at this
          rcases this with (h1 | h3) | h2
          · exact .inl h1
          · obtain ⟨⟨x0, y, p⟩, hm, hxe⟩ := List.any_eq_true.mp h3
            simp only [Bool.and_eq_true, beq_iff_eq] at hxe
            obtain ⟨rfl, he⟩ := hxe
            exact .inr (.inl ⟨y, p, hm, (Inox.Lowered.exprEq_eq _ _ _ he).symm⟩)
          · refine .inr (.inr ?_)
            split at h2
            · next g rest' =>
              simp only [Bool.and_eq_true, beq_iff_eq] at h2
              obtain ⟨rfl, h2⟩ := h2
              split at h2
              · next g0 T' hf =>
                refine ⟨g, g0, T', rfl, hf, ?_⟩
                simp only [Bool.or_eq_true, Bool.and_eq_true] at h2
                rcases h2 with h2 | ⟨hUi, h2⟩
                · exact .inl (Inox.Lowered.tyEq_eq _ _ _ h2)
                · refine .inr ⟨by revert hUi; cases U <;> simp, ?_⟩
                  split at h2
                  · next z p' =>
                    obtain ⟨⟨x0, y, p⟩, hm, hxe⟩ := List.any_eq_true.mp h2
                    simp only [Bool.and_eq_true, beq_iff_eq] at hxe
                    obtain ⟨rfl, he⟩ := hxe
                    exact ⟨z, y, p, hm, by rw [Inox.Lowered.exprEq_eq _ _ _ he]⟩
                  · cases h2
              · cases h2
            · cases h2
        · cases h
      · cases h
    · cases h
  · cases h

/-- The call of a function that the graph answers with the typing of a type at an expression whose
value is the lowering of a value of the type is `true`. -/
theorem typingGS_call {A : Asm} {G : Graph} {O : Oracle} {P Ps : Program} {D : List Data}
    {K : CMap} {C : Codes} {g : Id} {k : LK} {T : Ty} {env0 : Env}
    (hg : G g = some (typingGS D O Ps K C env0 k T)) {e : Expr} {env : Env} {w : Value} {n : Int}
    (hn : 0 < n) (he : fevalA A G O P n env e = .Ok w) (hw : TypingAt O Ps K C env0 k T w) :
    feval_boolA A G O P n env (.FunctionInvocation g [] [e]) = .Ok true := by
  have hn' : ¬ n ≤ 0 := by omega
  rw [feval_boolA, fevalA, feval_listA, he, feval_listA]
  simp only
  rw [fcallA]
  simp only [hn', dite_false, hg, Inox.Joined.typingGS_of (D := D) hw]

/-- The call of a typing symbol of the graph at an expression whose value is the lowering of a
value of its type, at a kind like that of the symbol, is `true`. -/
theorem typingSym_call {A : Asm} {G : Graph} {O : Oracle} {P Ps : Program} {D : List Data}
    {K : CMap} {C : Ty → Codes} {tys : List (Id × LK × Ty)}
    (hG : Inox.Rules.TysGraph G D O Ps K C tys) {g g0 : Id} {k : LK} {T : Ty}
    (hf : tys.find? (·.1 == g) = some (g0, k, T)) {e : Expr} {env : Env} {w : Value} {n : Int}
    (hn : 0 < n) (he : fevalA A G O P n env e = .Ok w)
    (hw : TypingAt O Ps K (C T) (.Env [] []) k T w) :
    feval_boolA A G O P n env (.FunctionInvocation g [] [e]) = .Ok true :=
  typingGS_call (hG g g0 k T hf) hn he hw

/-- A conjunction of conjuncts that are `true` is `true`. -/
theorem feval_andA_true {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env} :
    ∀ {cs : List Expr}, (∀ c ∈ cs, feval_boolA A G O P n env c = .Ok true) →
      feval_andA A G O P n env cs = .Ok (.BoolV true)
  | [], _ => by simp [feval_andA]
  | c :: cs, h => by
    rw [feval_andA]
    simp only [h c List.mem_cons_self, dite_true]
    exact feval_andA_true fun c' hc' => h c' (List.mem_cons_of_mem _ hc')

/-- The component of a tuple of a tuple type is of the type at its position. -/
theorem nth_have_types {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {E : Env} :
    ∀ {Ts : List Ty} {vs : List Value} {i : Nat} {U : Ty},
      O.have_types P E vs Ts = true → Ts[i]? = some U →
      ∃ u, nth vs (i + 1) = .Ok u ∧ O.has_type P E u U = true
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, h, _ => by
    (rw [(hTW.so hO).have_types] at h <;> try twf)
    simp at h
  | T :: Ts, v :: vs, i, U, h, hi => by
    (rw [(hTW.so hO).have_types] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact ⟨v, by simp [nth], h.1⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      obtain ⟨u, hu, ht⟩ := nth_have_types hO hTW h.2 hi
      refine ⟨u, ?_, ht⟩
      rw [nth, dite_eq_right_of_eq_false (eq_false (by omega))]
      rw [← hu]; congr 1; omega

section Unfolded
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {R : InputRead} {L : Link}
  {C : Codes} {Cd : Id → Value → Prop} {CT : DCodes} {bs : List Binding} {env' : Env} {B0 : Int}

/-- What a value that the lowering relates gives for the expressions that `Lowers` lowers. -/
def LowerEval (G : Graph) (O : Oracle) (P : Program) (R : InputRead) (L : Link) (C : Codes)
    (Cd : Id → Value → Prop) (CT : DCodes) : Prop :=
  ∀ {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK}, Lowers (L.sig R) Γ e e' k →
    ∀ (B : Int) (bs : List Binding) (env' : Env),
      EnvOk G O P (L.sig R).cmap C (L.sig R).kinds Cd B Γ (Env.Env [] bs) env' CT →
      ∀ (fuel : Int) (v : Value), feval noGraph O R.program fuel (Env.Env [] bs) e = .Ok v →
        Has (L.sig R).kinds Cd k v ∧ ∃ v', VK (L.sig R).cmap C k v v' CT ∧
          ∃ B' : Int, ∀ f', max fuel B' ≤ f' → feval G O P f' env' e' = .Ok v'

/-- The assumption `c` of `leafTypingOk` holds where `es` has a value of the type `T`. -/
theorem leafTypingOk_holds (hO : O.Sound) (hTW : O.TypingWF R.program)
    {CF : Ty → Codes} (hCF : CodesAtTy O R.program (L.sig R).cmap C CT CF (L.fnKindOk R))
    (hTG : Inox.Rules.TysGraph G D O R.program (L.sig R).cmap CF L.tys)
    (hRH : RefsHeld O R.program (heldSet R.funs)) (hBI : InvsBool O R.program)
    (hIH : InvsHeld O R.program)
    (hEnv : EnvOk G O P (L.sig R).cmap C (L.sig R).kinds Cd B0 Γ (Env.Env [] bs) env' CT)
    (hLE : LowerEval G O P R L C Cd CT) {es : Expr} {T : Ty} {c : Expr}
    (h : leafTypingOk R L Γ es T c = true) {u : Value} {bsE : List Binding}
    (hu : ∀ (A : Asm) (n : Int), fevalA A noGraph O R.program n (Env.Env [] bs) es = .Ok u)
    (htu : O.has_type R.program (Env.Env [] bsE) u T = true) :
    ∃ N : Int, ∀ m, N ≤ m → feval_boolA (asmC G O P) G O P m env' c = .Ok true := by
  simp only [leafTypingOk, Bool.or_eq_true] at h
  rcases h with ((h | h) | hrt) | h
  · -- the typing symbol, called at the lowering
    split at h
    · next g e' =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨hcl, h⟩ := h
      split at h
      · next e'' k g0 k' T' hl hf =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨he, hk⟩, hT⟩, hkT⟩ := h
        cases Inox.Lowered.exprEq_eq _ _ _ he
        cases Inox.Lowered.tyEq_eq _ _ _ hT
        have htu0 := has_type_closed hO hTW hcl htu
        obtain ⟨-, u', hvku, B', hev⟩ :=
          hLE (Inox.Lowered.lower_lowers 1000 hl) _ _ _ hEnv 0 _ (hu _ 0)
        exact ⟨max (max 0 B') 1, fun m hm => typingSym_call hTG hf (by omega)
          (hev m (by omega))
          ((vk_of_symKind hk (hCF.vk hkT htu0 hvku)).imp fun _ h => ⟨h.1, _, htu0, h.2⟩)⟩
      · cases h
    · cases h
  · -- the predicate of the refinement
    split at h
    · next z B p =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨hB, hpure⟩, hl⟩ := h
      simp only [Option.any_eq_true] at hl
      obtain ⟨c'', hc', he⟩ := hl
      cases Inox.Lowered.exprEq_eq _ _ _ he
      (rw [(hTW.so hO).has_type] at htu <;> try twf)
      simp only [Bool.and_eq_true] at htu
      obtain ⟨hi, hh⟩ := htu
      have hnp := np_of_has_type hO hTW (fun _ => rfl) hB hi
      rw [(hTW.so hO).holds _ _ _ (hTW.wf hh)] at hh
      simp only [decide_eq_true_eq, Bool.and_eq_true] at hh
      obtain ⟨f0, w0, hf0, hw0⟩ := hh
      simp only [env_bind] at hf0
      have hpe := Inox.Input.pureExprCheck_sound hpure
      have hw1 : w0 = .BoolV true := holds_true (eval_pure_noprop hpe hnp hf0) hw0
      subst hw1
      have hin : feval noGraph O R.program f0 (Env.Env [] bs) (substVar z es p) =
          .Ok (.BoolV true) := by
        rw [feval_substVar hO (Q' := R.program) (hu _ f0) hpe [] bsE]
        exact hf0
      obtain ⟨-, b', hvkb, B', hev⟩ := hLE
        (Inox.Lowered.atK_lowers (fun _ _ hr => Inox.Lowered.lower_lowers 1000 hr) hc')
        _ _ _ hEnv f0 _ hin
      rw [show b' = .BoolV true from any_prim hvkb rfl] at hev
      exact ⟨max f0 B', fun m hm => by simp [feval_boolA, hev m hm]⟩
    · cases h
  · -- the predicate of one of the refinements, with its variable bound to the lowering
    unfold refTypingOk at hrt
    simp only [Bool.and_eq_true] at hrt
    obtain ⟨hheld, hrt⟩ := hrt
    split at hrt
    · next e'' k2 hl =>
      obtain ⟨r0, hr0, hlc⟩ := List.any_eq_true.mp hrt
      obtain ⟨hhas, u', hvku, B', hev⟩ :=
        hLE (Inox.Lowered.lower_lowers 1000 hl) _ _ _ hEnv 0 _ (hu _ 0)
      obtain ⟨-, f0, w, hf0, hw⟩ := refs_spec hO hTW hRH 100 T htu
        (fun r hr => List.all_eq_true.mp hheld r hr) r0 hr0
      have hE0 := envOk_letIn (B := max 0 B') (Γ := fun _ => none) (env := Env.Env [] bsE)
        (x := r0.1) (fun _ _ _ h => by cases h) hhas hvku (fun f hf => hev f hf)
      simp only [env_bind] at hE0
      obtain ⟨hh, w', rw', B'', hm⟩ :=
        hLE ((lowers_sound _ 1000).1 _ _ _ _ hlc) _ _ _ hE0 f0 _ hf0
      have hnp : ∀ a b, w ≠ .PropV a b := fun a b h => by
        subst h
        cases Inox.Lowered.has_primLike rfl hh
      rw [holds_true hnp hw] at rw'
      rw [vk_primLike_eq rfl rw'] at hm
      exact ⟨max f0 B'', fun m hm' => by simp [feval_boolA, hm m hm']⟩
    · cases hrt
  · -- the invariant of the datatype
    split at h
    · next s' tps' =>
      split at h
      · next s0' tp' f eqf hsl =>
        simp only [Option.any_eq_true] at h
        obtain ⟨c'', hc', he⟩ := h
        cases Inox.Lowered.exprEq_eq _ _ _ he
        obtain ⟨N0, hN0⟩ := inv_call_holds hO hTW hBI hIH (bs := bs) (fun m => hu _ m) htu hsl
        obtain ⟨-, b', hvkb, B', hev⟩ := hLE
          (Inox.Lowered.atK_lowers (fun _ _ hr => Inox.Lowered.lower_lowers 1000 hr) hc')
          _ _ _ hEnv N0 _ (hN0 N0 (le_refl _))
        rw [show b' = .BoolV true from any_prim hvkb rfl] at hev
        exact ⟨max N0 B', fun m hm => by simp [feval_boolA, hev m hm]⟩
      · cases h
    · cases h

/-- A constructor of a datatype of one instance is lowered to the same one at any type arguments. -/
theorem link_ctors1 {R : InputRead} {L : Link} {c c' : Id} (hc : (L.sig R).ctors1 c = some c')
    (θ : List Ty) : (L.sig R).ctors c θ = some c' := by
  simp only [Link.sig] at hc
  split at hc
  · next h1 =>
    split at hc
    · next h2 => simp only [Link.sig, Link.ctorAt, h1, nm_oneInst h2]; exact hc
    · cases hc
  · cases hc

/-- A construction of the constructor `cI` at the instance `vtps` that is lowered at a kind of
`instKind` is lowered to one of the constructor that this instance of `cI` is lowered to. -/
theorem instKind_ctor {R : InputRead} {L : Link} {C : Codes} {CT : DCodes} {k : LK} {cI c'' : Id}
    {vtps : List Ty} (hk : instKind R L k cI vtps = true)
    (hK : (L.sig R).ctors cI vtps = some c'')
    (hsub : ∀ {v v' : Value}, VK (L.sig R).cmap C k v v' CT → VK (L.sig R).cmap C .any v v' CT)
    {vs : List Value} {u : Value} (hv : VK (L.sig R).cmap C k (.ADTV cI vtps vs) u CT) :
    ∃ tps' vs', u = .ADTV c'' tps' vs' := by
  unfold instKind at hk
  split at hk
  · next i =>
    split at hk
    · next j ks hj =>
      obtain rfl := eq_of_beq hk
      cases vk_data.mp hv with
      | mk hc hk' hs =>
        obtain ⟨-, -, -, h1, -⟩ := link_kinds_inv hj
        obtain ⟨-, -, -, h2, -⟩ := link_kinds_inv hk'
        subst h1 h2
        cases hK.symm.trans hc
        exact ⟨_, _, rfl⟩
    · cases hk
  · obtain ⟨c2, tps', vs', θ2, rfl, hK2, -⟩ := any_adt_inv (hsub hv)
    obtain ⟨c3, h3⟩ := Option.isSome_iff_exists.mp hk
    have h1 := link_ctors1 h3 vtps
    have h2 := link_ctors1 h3 θ2
    cases hK.symm.trans h1
    cases Option.some.inj (h2.symm.trans hK2)
    exact ⟨_, _, rfl⟩

/-- What `testAt` says: the condition has the value `b` where `es` has a value of the constructor
`cI`. -/
theorem testAt_eval
    (hEnv : EnvOk G O P (L.sig R).cmap C (L.sig R).kinds Cd B0 Γ (Env.Env [] bs) env' CT)
    (hLE : LowerEval G O P R L C Cd CT) {es : Expr} {cI : Id} {g : Expr} {b : Bool}
    {vtps : List Ty} (h : testAt R L Γ es cI vtps g = some b) {vs : List Value}
    (hu : ∀ (A : Asm) (n : Int),
      fevalA A noGraph O R.program n (Env.Env [] bs) es = .Ok (.ADTV cI vtps vs)) :
    ∃ N : Int, ∀ m, N ≤ m → feval_boolA (asmC G O P) G O P m env' g = .Ok b := by
  unfold testAt at h
  split at h
  · cases h
    exact ⟨0, fun m _ => by simp [feval_boolA, fevalA]⟩
  · next y' c' =>
    split at h
    · next e k c'' hl hK =>
      split at h
      · next hc =>
        simp only [Option.some.injEq] at h
        simp only [Bool.and_eq_true] at hc
        cases Inox.Lowered.exprEq_eq _ _ _ hc.1.1
        obtain ⟨-, u', hvku, B', hev⟩ :=
          hLE (Inox.Lowered.lower_lowers 1000 hl) _ _ _ hEnv 0 _ (hu _ 0)
        obtain ⟨tps', vs', rfl⟩ := instKind_ctor hc.2 hK (vk_sub hc.1.2) hvku
        refine ⟨max 0 B', fun m hm => ?_⟩
        have hym := hev m hm
        subst h
        by_cases hcc : c'' = c'
        · subst hcc; simp [feval_boolA, fevalA, hym]
        · simp [feval_boolA, fevalA, hym, hcc, Ne.symm hcc]
      · cases h
    · cases h
  · cases h

/-- An assumption of `unfTypingOk` holds where `es` has a value of the type `T`, of the
constructor of `κ` where there is one. -/
theorem unfTypingOk_holds (hO : O.Sound) (hTW : O.TypingWF R.program)
    {CF : Ty → Codes} (hCF : CodesAtTy O R.program (L.sig R).cmap C CT CF (L.fnKindOk R))
    (hTG : Inox.Rules.TysGraph G D O R.program (L.sig R).cmap CF L.tys)
    (hRH : RefsHeld O R.program (heldSet R.funs)) (hBI : InvsBool O R.program)
    (hIH : InvsHeld O R.program)
    (hEnv : EnvOk G O P (L.sig R).cmap C (L.sig R).kinds Cd B0 Γ (Env.Env [] bs) env' CT)
    (hLE : LowerEval G O P R L C Cd CT) : ∀ (n : Nat) (es : Expr) (T : Ty)
      (κ : Option (Id × List Param)) (a : Expr), unfTypingOk R L Γ n es T κ a = true →
      ∀ (v : Value) (bsE : List Binding),
      (∀ (A : Asm) (n : Int), fevalA A noGraph O R.program n (Env.Env [] bs) es = .Ok v) →
      O.has_type R.program (Env.Env [] bsE) v T = true →
      (∀ cI fs, κ = some (cI, fs) → ∃ vtps vs s, v = .ADTV cI vtps vs ∧
        lookup_ctor R.ctors cI = .Ok (.Constructor cI s fs)) →
      ∃ N : Int, ∀ m, N ≤ m → feval_boolA (asmC G O P) G O P m env' a = .Ok true := by
  intro n
  induction n with
  | zero => intro es T κ a h; cases h
  | succ n ih =>
    intro es T κ a h v bsE hu hty hκ
    unfold unfTypingOk at h
    simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact leafTypingOk_holds hO hTW hCF hTG hRH hBI hIH hEnv hLE h hu hty
    · split at h
      · next b => subst h; exact ⟨0, fun m _ => by simp [feval_boolA, fevalA]⟩
      · next as =>
        obtain ⟨N, hN⟩ := fuel_all (Q := fun m c =>
          feval_boolA (asmC G O P) G O P m env' c = .Ok true) as fun c hc =>
            ih es T κ c (List.all_eq_true.mp h c hc) v bsE hu hty hκ
        refine ⟨N, fun m hm => ?_⟩
        have := feval_andA_true fun c hc => hN c hc m hm
        simp [feval_boolA, fevalA, this]
      · next g a1 a2 =>
        split at h
        · next cI fs s0 tps0 =>
          split at h
          · next b hb =>
            obtain ⟨vtps, vs, s, rfl, -⟩ := hκ cI fs rfl
            obtain ⟨_, _, _, _, _, _, _, _, _, he, _, _, rfl, _⟩ :=
              (Inox.Lowered.has_type_adt hO hTW).mp hty
            cases he
            have hte : erase_all (O.resolve_all (env_types (Env.Env [] bsE)) tps0) = erase_all tps0 := by
              simp only [env_types, resolve_all_empty hO]
            rw [hte] at hu hκ hty
            obtain ⟨N1, h1⟩ := testAt_eval hEnv hLE hb hu
            obtain ⟨N2, h2⟩ := ih es _ _ _ h _ bsE hu hty hκ
            refine ⟨max N1 N2, fun m hm => ?_⟩
            have h1' := h1 m (by omega)
            have h2' := fevalA_of_boolA (h2 m (by omega))
            cases b <;> simp_all [feval_boolA, fevalA]
          · cases h
        · cases h
      · cases h
    · split at h
      · next z B p =>
        refine ih es B κ a h v bsE hu ?_ hκ
        (rw [(hTW.so hO).has_type] at hty <;> try twf)
        simp only [Bool.and_eq_true] at hty
        exact hty.1
      · next Ts =>
        obtain ⟨i, -, hi⟩ := List.any_eq_true.mp h
        split at hi
        · next U hU =>
          (rw [(hTW.so hO).has_type] at hty <;> try twf)
          cases v <;> simp only [Bool.false_eq_true] at hty
          next vs =>
          obtain ⟨u, hn, ht⟩ := nth_have_types hO hTW hty hU
          exact ih _ U none a hi u bsE (fun A m => by
            simp only [fevalA, hu A m, hn]) ht (fun _ _ h => by cases h)
        · cases hi
      · next s tps =>
        obtain ⟨cI, vtps, vs, fs, tparams, rfl, hc, -, -⟩ :=
          Inox.Joined.has_type_adt hO hTW hty
        have hm := (lookup_ctor_mem hc).1
        have h1 := List.all_eq_true.mp h _ hm
        simp only [bne_self_eq_false, Bool.false_or] at h1
        exact ih es _ _ a h1 _ bsE hu hty fun cI' fs' he => by
          cases he; exact ⟨_, _, _, rfl, hc⟩
      · next s tps cI fs =>
        obtain ⟨vtps, vs, s1, rfl, hc⟩ := hκ cI fs rfl
        obtain ⟨cI', vtps', vs', fs', tparams, he, hc', hσ, hp0⟩ :=
          Inox.Joined.has_type_adt hO hTW hty
        cases he
        rw [hc] at hc'
        cases hc'
        obtain ⟨⟨sel, T0⟩, -, hp⟩ := List.any_eq_true.mp h
        simp only at hp
        split at hp
        · next U hT' =>
          cases hU : fieldTy fs sel with
          | none => simp [hU] at hT'
          | some U0 =>
          simp only [hU, Option.bind_some] at hT'
          obtain ⟨u, E'', hsel, hE'', ht⟩ := select_field_ty hO hTW hp0 hU
          rw [hσ] at hT'
          obtain ⟨⟨ts, bs'⟩, hE', ht'⟩ :=
            fieldTyAt_typed hO hTW (plainOk_plain R) (by rw [hE'']; rfl) hT' ht
          simp only [env_types] at hE'
          subst hE'
          refine ih _ U none a hp u bs' (fun A m => ?_) ht' (fun _ _ h => by cases h)
          have := hu A m
          simp only [InputRead.program] at this ⊢
          simp only [fevalA, this, hc, hsel]
        · cases hp
      · cases h

/-- `typGuards` accepts guards that hold. -/
theorem typGuards_ok (hO : O.Sound) (hTW : O.TypingWF R.program)
    {CF : Ty → Codes} (hCF : CodesAtTy O R.program (L.sig R).cmap C CT CF (L.fnKindOk R))
    (hTG : Inox.Rules.TysGraph G D O R.program (L.sig R).cmap CF L.tys)
    (hRH : RefsHeld O R.program (heldSet R.funs)) (hBI : InvsBool O R.program)
    (hIH : InvsHeld O R.program) (hLE : LowerEval G O P R L C Cd CT) :
    TypGuardsOk G O P R.program (L.sig R) C Cd CT B0 env' (typGuards R L) := by
  intro Γ x T g h vars hEnv v bsE hv ht
  exact unfTypingOk_holds hO hTW hCF hTG hRH hBI hIH hEnv hLE 40 _ T none g h v bsE
    (fun A m => by simp only [fevalA, env_vars, hv]) ht (fun _ _ h => by cases h)

end Unfolded

theorem capEnv_nil (ps : List Param) (b : Expr) (ws : List Value) : capEnv ps b [] ws = [] := by
  simp [capEnv, zipB, trim_vars, sort_bindings]

/-- The bindings of distinct variables to values related to them give each its value. -/
theorem lookup_zipB {P : Id × Id → Value → Prop} : ∀ {as : List (Id × Id)} {ws : List Value},
    List.Forall₂ P as ws → (as.map Prod.fst).Nodup → ∀ p ∈ as,
      ∃ w, P p w ∧ lookup_var (zipB (as.map Prod.fst) ws) p.1 = .Ok w
  | [], [], .nil, _, _, hp => by cases hp
  | q :: as, w :: ws, .cons h1 h2, hnd, p, hp => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [zipB, List.map_cons, List.zip_cons_cons, List.map_cons] at *
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨w, h1, by simp [lookup_var]⟩
    · obtain ⟨u, hu, hl⟩ := lookup_zipB h2 hnd.2 p hp
      have hne : p.1 ≠ q.1 := fun he => hnd.1 (he ▸ List.mem_map_of_mem hp)
      refine ⟨u, hu, ?_⟩
      simp only [lookup_var]
      rw [dite_eq_right hne]
      exact hl

theorem forall₂_mem {P : Id × Id → Value → Prop} : ∀ {as : List (Id × Id)} {ws : List Value},
    List.Forall₂ P as ws → ∀ p ∈ as, ∃ w, P p w
  | [], [], .nil, _, hp => by cases hp
  | _ :: _, w :: _, .cons h1 h2, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨w, h1⟩
    · exact forall₂_mem h2 p hp

theorem ibVarTy_ints : ∀ {as : List (Id × Id)} {x : Id} {T : Ty},
    ibVarTy (as.map fun p => (p.1, .IntegerType)) x = some T → T = .IntegerType ∧ ∃ p ∈ as, p.1 = x
  | [], _, _, h => by simp [ibVarTy] at h
  | q :: as, x, T, h => by
    simp only [List.map_cons, ibVarTy] at h
    split at h
    · next he => cases h; exact ⟨rfl, q, .head _, he.symm⟩
    · obtain ⟨hT, p, hp, hpx⟩ := ibVarTy_ints h
      exact ⟨hT, p, .tail _ hp, hpx⟩

/-- The graph answers the constant of a lambda of the link with the closure that applies the code
of the lambda's closure through its function `h`, in the environment of the values of the
variables that it captures, which the call takes as arguments. -/
theorem lam_graph {O : Oracle} {R : InputRead} {L : Link} {C : Codes} {c h : Id}
    {ps : List Param} {b : Expr} (hl : L.lm.lookup c = some (ps, b, h))
    (hT : L.appTy R c = none) (hυ : ∀ p ∈ L.υ, p.2 ≠ c)
    (hm : ∀ m ∈ L.mg, m.h ≠ c ∧ m.c ≠ c) (hcs : ∀ p ∈ L.cs, p.1 ≠ c) :
    appGraph cd O R L C D c = some fun ws =>
      .Ok (mkClo h (Inox.Lowered.fnParams ps.length) (cd (L.dTy R h) (.ClosureV ps b (.Env []
        (capEnv ps b (((L.la.lookup c).getD []).map Prod.fst)
          (decArgs (L.decs O cd R ((L.la.lookup c).getD [])) ws)))))) := by
  unfold appGraph
  rw [hT, List.find?_eq_none.mpr fun q hq he => hυ q hq (by simpa using he)]
  simp only [mergeGraph]
  have h1 : L.mg.any (·.h == c) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hm m hm').1 (by simpa using he)
  have h2 : L.mg.any (·.c == c) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hm m hm').2 (by simpa using he)
  rw [ite_eq_right (by simp only [h1]; decide), ite_eq_right (by simp only [h2]; decide),
    List.find?_eq_none.mpr fun q hq he => hcs q hq (by simpa using he), hl]
  rfl

theorem tys_eq_of_zip : ∀ {l1 l2 : List Ty}, l1.length = l2.length →
    (l1.zip l2).all (fun p => Inox.Lowered.tyEq 100 p.1 p.2) = true → l1 = l2
  | [], [], _, _ => rfl
  | A :: l1, B :: l2, hl, h => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    rw [Inox.Lowered.tyEq_eq _ _ _ h.1, tys_eq_of_zip (by simpa using hl) h.2]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem fpCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {g : Id}
    {o : Inox.Lowered.FpFn} (hc : fpCheck R r L (g, o) = true) :
    (∃ s ∈ freeSigs r, s.name = g ∧ s.app = false ∧ s.fail = false ∧
      s.params.map Prod.snd = o.params ∧ s.ret = o.ret) ∧
    L.appTy R g = none ∧ (∀ p ∈ L.υ, p.2 ≠ g) ∧ (∀ m ∈ L.mg, m.h ≠ g ∧ m.c ≠ g) ∧
    (∀ p ∈ L.cs, p.1 ≠ g) ∧ L.lm.lookup g = none ∧ (∀ p ∈ L.φ, p.2 ≠ g) ∧
    (∀ e ∈ r.equations, (sigOf e).name ≠ g) := by
  unfold fpCheck at hc
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none]
    at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hs, hT⟩, hυ⟩, hmg⟩, hcs⟩, hlm⟩, hφ⟩, he⟩ := hc
  refine ⟨?_, hT, hυ, fun m hm => hmg m hm, hcs, hlm, hφ, fun e he' => ?_⟩
  · obtain ⟨s, hs, h⟩ := List.any_eq_true.mp hs
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨hn, ha⟩, hf⟩, hl⟩, hz⟩, hr⟩ := h
    exact ⟨s, hs, hn, ha, hf, tys_eq_of_zip hl hz, Inox.Lowered.tyEq_eq _ _ _ hr⟩
  · exact he _ (List.mem_map.mpr ⟨e, he', rfl⟩)

/-- The graph of a free function that an operation on floating-point numbers is lowered to calls
of is the operation. -/
theorem fp_graph {O : Oracle} {R : InputRead} {L : Link} {C : Codes} {g : Id}
    {q : Id × Inox.Lowered.FpFn} (hf : L.fps.find? (·.1 == g) = some q)
    (hT : L.appTy R g = none) (hυ : ∀ p ∈ L.υ, p.2 ≠ g)
    (hm : ∀ m ∈ L.mg, m.h ≠ g ∧ m.c ≠ g) (hcs : ∀ p ∈ L.cs, p.1 ≠ g)
    (hl : L.lm.lookup g = none) :
    appGraph cd O R L C D g = some q.2.graph := by
  unfold appGraph
  rw [hT, List.find?_eq_none.mpr fun q hq he => hυ q hq (by simpa using he)]
  simp only [mergeGraph]
  have h1 : L.mg.any (·.h == g) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hm m hm').1 (by simpa using he)
  have h2 : L.mg.any (·.c == g) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hm m hm').2 (by simpa using he)
  rw [ite_eq_right (by simp only [h1]; decide), ite_eq_right (by simp only [h2]; decide),
    List.find?_eq_none.mpr fun q hq he => hcs q hq (by simpa using he), hl, hf]
  rfl

/-- The context of the captured variables `as` has the types of the variables that an expression of
`lamClosedIn` names, where the environment has their values. -/
theorem ctxBound_captured {ps : List Param} {b : Expr} {Γ : List (Id × Ty)}
    {vs : List Binding} (hsc : lamClosedIn (Γ.map Prod.fst) ps b = true)
    (h : ∀ p ∈ Γ, ∃ a, lookup_var vs p.1 = .Ok a) : CtxBound Γ vs (.Lambda ps b) := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (free_lam_closedIn hsc hx)
  refine ⟨fun _ => h p hp, fun _ => ?_⟩
  clear h hsc hx
  induction Γ with
  | nil => cases hp
  | cons q Γ ih =>
    simp only [ibVarTy]
    split
    · rfl
    · next hne =>
      rcases List.mem_cons.mp hp with rfl | hp
      · exact absurd rfl hne
      · exact ih hp

/-- What `LamWf` gives in environments whose values have the same codes, without the refinements of
the types of its context. -/
theorem envRel_erase {R : Ty → Value → Value → Prop} {Γ : List (Id × Ty)}
    {vs1 vs2 : List Binding} (h : EnvRel R Γ vs1 vs2) :
    EnvRel R (ctxL (Γ.map fun p => .Param p.1 (erase p.2))) vs1 vs2 := fun x T hx => by
  rw [ibVarTy_erase, Option.map_eq_some_iff] at hx
  obtain ⟨T0, hx, rfl⟩ := hx
  rw [erase_erase]
  exact h x T0 hx

theorem ctxBound_erase {Γ : List (Id × Ty)} {vs : List Binding} {e : Expr} (h : CtxBound Γ vs e) :
    CtxBound (ctxL (Γ.map fun p => .Param p.1 (erase p.2))) vs e := fun x hx => by
  rw [ibVarTy_erase, Option.isSome_map]; exact h x hx

/-- A value of a type-checked lambda with lets around it is a function value of its type, and it has
the code of the value that the lambda has in any environment of values of the same codes. -/
theorem lamWf_val {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {Γ : List (Id × Ty)} {e : Expr} {Ts : List Ty} {U : Ty}
    (hw : LamWf R Γ e (.FunctionType Ts U)) {vs1 vs2 : List Binding}
    (hb : ∀ p ∈ Γ, ∃ a, lookup_var vs1 p.1 = .Ok a)
    (hv : EnvRel (fun T a b => TCV O R.program T a ∧
      chainCodeT O R.program T a = chainCodeT O R.program T b) Γ vs1 vs2)
    {tys : List TypeBinding} {n : Int} {v : Value}
    (h : eval O R.program true n (.Env tys vs1) e = .Ok v) :
    FunPlain O R (.FunctionType Ts U) v ∧ ∃ m v', eval O R.program true m (.Env [] vs2) e = .Ok v' ∧
      linkCd O R.program (.FunctionType Ts U) v = linkCd O R.program (.FunctionType Ts U) v' := by
  obtain ⟨hc, gt, hgt, hT⟩ := hw
  obtain ⟨ht, m, v', hv', he⟩ := (let_val (P := R.program) hO hTW (gtOk_of_instances_ok hgt) hc hT
    (ctxBound_erase (ctxBound_captured hc hb)) (envRel_erase hv)).1 h
  rw [erase_erase] at ht he
  exact ⟨⟨rfl, ht⟩, m, v', hv', he⟩

/-- The function value of a type-checked lambda with lets around it (`letsFn`) is of its type, and
has one code in environments of values of the same codes. -/
theorem lamWf_letsFn {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {Γ : List (Id × Ty)} {ds : List (Id × Expr)} {ps : List Param} {b : Expr} {Ts : List Ty} {U : Ty}
    (hw : LamWf R Γ (Inox.Lowered.letsE ds (.Lambda ps b)) (.FunctionType Ts U))
    (hw' : LamWf R Γ (.Lambda ps (Inox.Lowered.letsE ds b)) (.FunctionType Ts U))
    {vs1 vs2 : List Binding} (hb : ∀ p ∈ Γ, ∃ a, lookup_var vs1 p.1 = .Ok a)
    (hv : EnvRel (fun T a b => TCV O R.program T a ∧
      chainCodeT O R.program T a = chainCodeT O R.program T b) Γ vs1 vs2) :
    FunPlain O R (.FunctionType Ts U) (letsFn O R.program ds ps b vs1) ∧
      linkCd O R.program (.FunctionType Ts U) (letsFn O R.program ds ps b vs1) =
        linkCd O R.program (.FunctionType Ts U) (letsFn O R.program ds ps b vs2) := by
  obtain ⟨hc, gt, hgt, hT⟩ := hw
  obtain ⟨hc', gt', hgt', hT'⟩ := hw'
  obtain ⟨ht, he⟩ := letsFn_code (P := R.program) hO hTW (gtOk_of_instances_ok hgt)
    (gtOk_of_instances_ok hgt') hc hT hc' hT' (ctxBound_erase (ctxBound_captured hc hb))
    (ctxBound_erase (ctxBound_captured hc' hb)) (envRel_erase hv)
  rw [erase_erase] at ht he
  exact ⟨⟨rfl, ht⟩, he⟩

/-- `CodeTy` of a closure of a lambda of the link. -/
theorem codeTy_lam {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {L : Link} {c h : Id} {ps : List Param} {b : Expr} {T : Ty} {w : Value}
    (hT : L.appTy R h = some T) (hv : FunPlain O R T w)
    (hl : (c, ps, b, h) ∈ L.lm ++ (L.lc ++ L.lf)) : CodeTy O R L h w := by
  refine ⟨_, hT, hv, fun hc E => ?_⟩
  rcases clTyped_spec hc with ⟨hP, T', hT', hTU⟩ | ⟨-, hc⟩
  · obtain rfl : T = T' := Option.some.inj (hT.symm.trans hT')
    exact has_type_of_funPlain hO hTW hP hTU hv E
  · exact absurd rfl (hc _ hl)

/-- `CodeTy`, whatever the dispatcher `g` is: Inox gives `w` its type in every environment. -/
def CodeTyE (O : Oracle) (R : InputRead) (L : Link) (g : Id) (w : Value) : Prop :=
  ∃ T, L.appTy R g = some T ∧ FunPlain O R T w ∧
    ∀ E, O.has_type R.program (.Env [] E) w (erase T) = true

theorem CodeTyE.codeTy {O : Oracle} {R : InputRead} {L : Link} (g : Id) (w : Value) :
    CodeTyE O R L g w → CodeTy O R L g w :=
  fun ⟨_, hT, h1, h2⟩ => codeTy_of_typed hT h1 h2

/-- `Has` is monotone in the predicate of the function values. -/
theorem has_cd_mono
    {Tk : Id → List Ty → Option (Id × List LK)}
    {Cd1 Cd2 : Inox.Semantics.Id → Inox.Semantics.Value → Prop}
    (h : ∀ g w, Cd1 g w → Cd2 g w) :
    ∀ {k v}, Inox.Lowered.Has Tk Cd1 k v → Inox.Lowered.Has Tk Cd2 k v := by
  intro k v hv
  induction hv with
  | int n => exact .int n
  | prim hp => exact .prim hp
  | any x => exact .any x
  | tupleNil => exact .tupleNil
  | tupleCons _ _ ih1 ih2 => exact .tupleCons ih1 ih2
  | data hc _ ih => exact .data hc ih
  | code hc => exact .code (h _ _ hc)
  | wrap i => exact .wrap i
  | tupd _ ih => exact .tupd ih
  | bool b => exact .bool b
  | mset _ hA hn ih => exact .mset (fun x hx => ih x hx) hA hn
  | mmap _ _ _ hA hB hn ih1 ih2 ih3 =>
    exact .mmap (fun a b hab => ih1 a b hab) (fun a b hab => ih2 a b hab) ih3 hA hB hn
  | bv hb => exact .bv hb
  | char hc => exact .char hc
  | unit => exact .unit
  | real hr => exact .real hr
  | sbv hs => exact .sbv hs
  | fn hc => exact .fn (h _ _ hc)
  | fp hf hc => exact .fp hf hc
  | rm m => exact .rm m
  | str hs => exact .str hs

/-- The function values of `CodeTy` are of the type of the dispatcher. -/
theorem codeTy_tcv {O : Oracle} {R : InputRead} {L : Link} {g : Id} {w : Value}
    (h : CodeTy O R L g w) : TCV O R.program (erase (L.dTy R g)) w := by
  obtain ⟨T, hT, hp, -⟩ := h
  simpa only [Link.dTy, hT, Option.getD_some] using hp.2

/-- The function values of `CodeTy` are closures. -/
theorem codeTy_clo {O : Oracle} {R : InputRead} {L : Link} {g : Id} {w : Value}
    (h : CodeTy O R L g w) : ∃ ps b e, w = .ClosureV ps b e :=
  funPlain_closure h.choose_spec.2.1

/-- The values of the variables that a lambda of the link captures. -/
theorem lamArgs_src {vars : List Binding} {Q : Id × Id → Value → Value → Prop} :
    ∀ {as : List (Id × Id)} {ws : List Value},
      List.Forall₂ (fun p v => ∃ w, lookup_var vars p.1 = .Ok w ∧ Q p w v) as ws →
      ∃ us, List.Forall₂ (fun p w => lookup_var vars p.1 = .Ok w) as us
  | [], [], .nil => ⟨[], .nil⟩
  | _ :: _, _ :: _, .cons ⟨w, hw, _⟩ hr =>
    let ⟨us, h⟩ := lamArgs_src hr
    ⟨w :: us, .cons hw h⟩

/-- The kind of the types of `keptTy`. -/
theorem valK_kept {τ : List (Id × Id)} {ds : Insts} {T : Ty} (h : keptTy T = true) :
    valK τ ds T = primK T := by
  cases T with
  | BVType s w => cases s <;> simp_all [keptTy, valK, primK]
  | _ => first | rfl | simp [keptTy] at h

/-- The kind of a type of the input is none of function values. -/
theorem valK_ne_fn (τ : List (Id × Id)) (ds : Insts) (g : Id) :
    ∀ T : Ty, valK τ ds T ≠ .code g ∧ ∀ n, valK τ ds T ≠ .fn g n
  | .RefinementType _ T _ => by simp only [valK]; exact valK_ne_fn τ ds g T
  | .BVType s w => by cases s <;> simp [valK]
  | .TypeParameter a => by simp only [valK]; split <;> simp
  | .SetType E => by simp only [valK, ekOf]; cases ekOf τ ds E <;> simp
  | .MapType A B => by simp only [valK, ekOf]; split <;> simp
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .FPType _ _
  | .RoundingModeType | .ADTType _ _ | .TupleType _ | .FunctionType _ _ | .PiType _ _
  | .SigmaType _ _ | .PropType | .BagType _ => by simp [valK]

/-- A captured value of a lambda of the link that is no function value is of the type that
`Link.laTy` gives the variable. -/
theorem lamArg_tcv {O : Oracle} {R : InputRead} {L : Link} {Cd : Id → Value → Prop} {c x : Id}
    {u : Value} {T : Ty} (hψ : L.capG R x = none) (hT : L.laTy R x = some T)
    (h : Has (L.sig R).kinds Cd ((L.sig R).lamKind c x) u) : TCV O R.program (erase T) u := by
  simp only [Link.laTy, hψ] at hT
  have hk : (L.sig R).lamKind c x = match L.lt.lookup x with
      | some T => valK L.τ (L.ds R) T
      | none => .int := by
    simp only [Link.sig, hψ]
    cases L.lt.lookup x <;> rfl
  rw [hk] at h
  cases hl : L.lt.lookup x with
  | none =>
    simp only [hl, Option.some.injEq] at hT h
    subst hT
    cases h
    exact .base rfl
  | some T' =>
    simp only [hl] at hT h
    split at hT
    · next hc =>
      cases hT
      simp only [Link.capTy, Bool.and_eq_true] at hc
      exact (argL_tcv (P := R.program) (richIn_link L R fun _ h => h) hc.1.1 (fun _ h => h) T hc.1.2
        (argL_ofTy (ds := L.ds R) (dsIn_link L R) (richIn_link L R fun _ h => h) hc.1.1 hc.1.2 h)).1
    · cases hT

theorem clKs_eq_all (E F : Id → Bool) : ∀ ks : List LK, clKs E F ks = ks.all (clK E F)
  | [] => rfl
  | k :: ks => by simp only [clKs, List.all_cons, clKs_eq_all E F ks]

/-- The fields of the datatypes of `clSorts` are of kinds of `clK`. -/
theorem link_clKinds (L : Link) (R : InputRead) :
    ClCtors (L.sig R).eqSorts (L.sig R).clSorts (L.sig R).kinds := by
  have e1 : (L.sig R).eqSorts = (L.eqList R).contains := rfl
  have e2 : (L.sig R).clSorts = fun s => (L.eqList R).contains s || (L.clList R).contains s := rfl
  rw [e1, e2]
  refine ⟨link_kindsFn L R, fun s hs => Bool.or_eq_true_iff.mpr (.inl hs),
    fun c s tps ks hk hs => ?_⟩
  rcases Bool.or_eq_true_iff.mp hs with hs | hs
  · refine elKs_clKs (fun s h => Bool.or_eq_true_iff.mpr (.inl h)) ?_
    rw [elKs_eq_all]
    exact kinds_all hk hs (keptList_spec (chk := elK) hs).2
  · rw [clKs_eq_all]
    exact kinds_all hk hs (keptList_spec
      (chk := fun F => clK (L.eqList R).contains fun s => (L.eqList R).contains s || F s) hs).2

/-- The kind of a field of an instance that is none of `Link.rich` is that of its type, that of any
value, or that of the codes of a dispatcher. -/
theorem fieldKind_cases (L : Link) (R : InputRead) {i : Id} (hi : L.rich i = false) (f : Id) (T : Ty) :
    (L.fieldKind R i (.Param f T) = fieldKindOfTy L.nm T ∧ L.notRich T) ∨
      L.fieldKind R i (.Param f T) = .any ∨ ∃ g, L.fieldKind R i (.Param f T) = .code g := by
  have h0 : L.fieldKind0 R i (.Param f T) = fieldKindOfTy L.nm T ∨
      ∃ g, L.fieldKind0 R i (.Param f T) = .code g := by
    simp only [Link.fieldKind0]
    split
    · split
      · exact .inr ⟨_, rfl⟩
      · exact .inl rfl
    · exact .inl rfl
  simp only [Link.fieldKind, hi, Bool.false_eq_true, ite_false]
  rcases h0 with h | ⟨g, h⟩ <;> rw [h]
  · cases hk : fieldKindOfTy L.nm T
    case data j =>
      cases hj : L.rich j
      · exact .inl ⟨by simp [hj], fun j' h' => by rw [hk] at h'; cases h'; exact hj⟩
      · exact .inr (.inl (by simp [hj]))
    all_goals exact .inl ⟨rfl, fun j' h' => by rw [hk] at h'; cases h'⟩
  · exact .inr (.inr ⟨g, rfl⟩)

/-- The fields of the constructors of `anyCtors` of the link are of kinds in that of any value. -/
theorem anyFields_link (L : Link) (R : InputRead) : Inox.TypedTerms.AnyFields (L.sig R).cmap := by
  intro c θ c' s ks hc hF hk
  obtain ⟨fs, hl, hnm, -, rfl⟩ := link_kinds_inv hk
  have hκ : L.κ.lookup (c, s) = some c' := by
    simp only [Link.sig] at hc
    rwa [ctorAt_eq hl, hnm] at hc
  have hF : L.fieldsAllOf R (Inox.Lowered.Sub · .any) (· == c') = true := hF
  unfold Link.fieldsAllOf at hF
  have h := List.all_eq_true.mp hF _ (mem_of_lookupB hκ)
  dsimp only at h
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_or, hl] at h
  clear hk hl hF
  revert h
  induction L.instFields R s fs with
  | nil => exact fun _ => rfl
  | cons p fs ih =>
    intro h
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at h
    simp only [List.map_cons, SubAny, h.1, ih h.2, Bool.and_self]

/-- Values captured by the lambdas of the link that are lowered to the same value are equal. -/
theorem capInj_link {R : InputRead} {L : Link} {Ps P : Program} (hC : Ctors Ps P (L.sig R)) :
    Inox.Lowered.CapInj (L.sig R) := by
  refine ⟨hC.ctorInj, fun c s tps ks hc hs => ?_, hC.targs⟩
  have e : (L.sig R).injSorts = (L.injList R).contains := rfl
  rw [e] at hs ⊢
  exact kinds_all hc hs (keptList_spec (chk := eqKind) hs).2

/-- The decoded values of the variables that a lambda of the link captures, with the values of
the variables: these values themselves, and function values that the same codes stand for. -/
theorem lamArgs_dec {R : InputRead} {L : Link} {Cd : Id → Value → Prop} {c : Id}
    {vars : List Binding} {cd : Ty → Value → Int}
    (hCd : ∀ g w, Cd g w → ∃ ps b e, w = .ClosureV ps b e)
    (hCdT : ∀ g w, Cd g w → TCV O R.program (erase (L.dTy R g)) w)
    (hI : Inox.Lowered.CapInj (L.sig R)) :
    ∀ {as : List (Id × Id)} {ws : List Value},
      List.Forall₂ (fun p v => ∃ w, lookup_var vars p.1 = .Ok w ∧
        Inox.Lowered.LamArgV (linkCT O cd R L) (L.sig R) (codesT O R.program cd) Cd c p.1 w v)
          as ws →
      List.Forall₂ (fun p d => ∃ u, lookup_var vars p.1 = .Ok u ∧
          (L.capG R p.1 = none ∧ Has (L.sig R).kinds Cd ((L.sig R).lamKind c p.1) u ∧ u = d ∨
            ∃ g, L.capG R p.1 = some g ∧ Cd g u ∧ ∃ j,
              TypedCodeOf O R.program cd (L.dTy R g) u j ∧
                TypedCodeOf O R.program cd (L.dTy R g) d j))
        as (decArgs (L.decs O cd R as) ws)
  | [], [], .nil => by simp [decArgs, Link.decs]
  | p :: as, v :: ws, .cons ⟨w, hw, hl⟩ hr => by
    have h2 := lamArgs_dec hCd hCdT hI hr
    obtain ⟨hlk, hH, hvk⟩ := hl
    refine .cons ⟨w, hw, ?_⟩ h2
    cases hs : L.capG R p.1 with
    | none =>
      refine .inl ⟨rfl, hH, ?_⟩
      have hk : (L.sig R).lamKind c p.1 = match L.lt.lookup p.1 with
          | some T => valK L.τ (L.ds R) T
          | none => .int := by
        simp only [Link.sig, hs]
        cases L.lt.lookup p.1 <;> rfl
      simp only [Link.dec, hs]
      cases ht : L.lt.lookup p.1 with
      | none =>
        simp only [ht] at hk ⊢
        rw [hk] at hH hvk
        cases hH with | int i =>
        exact (vk_primLike_eq rfl hvk).symm
      | some T =>
        simp only [ht] at hk ⊢
        have hE : eqKind (L.sig R).injSorts (valK L.τ (L.ds R) T) = true := by
          rw [hk] at hlk
          have hc := fun g => valK_ne_fn L.τ (L.ds R) g T
          generalize valK L.τ (L.ds R) T = k at hlk hc
          cases k <;> first
            | exact absurd rfl (hc _).1
            | exact absurd rfl ((hc _).2 _)
            | simpa [Inox.Lowered.lamK] using hlk
        rw [hk] at hH hvk
        have hH' := has_cd_mono (Cd2 := fun _ _ => True) (fun _ _ _ => trivial) hH
        have hex : ∃ u, Has (L.sig R).kinds (fun _ _ => True) (valK L.τ (L.ds R) T) u ∧
            VK (L.sig R).cmap (codesT O R.program cd) (valK L.τ (L.ds R) T) u v :=
          ⟨w, hH', vk_all hvk⟩
        simp only [decodeK, dite_eq_left hex]
        exact Inox.Lowered.vk_inj_eq hI.1 hI.2.1 hI.2.2 hH' (eqKindT_of hE) hex.choose_spec.1 hvk
          hex.choose_spec.2
    | some g =>
      -- the code of a function value, in either reading
      have hcode : Cd g w ∧ ∃ j B,
          codesAt (linkCT O cd R L) g (codesT O R.program cd) j = some B ∧ B w ∧
          L.dec O cd R p.1 v = decodeT O R.program cd (L.dTy R g) j := by
        cases hn : L.fnT.lookup g with
        | none =>
          have hk : (L.sig R).lamKind c p.1 = .code g := by simp only [Link.sig, hs, hn]
          rw [hk] at hH hvk
          cases hH with | code hcd =>
          obtain ⟨ps, b, e, rfl⟩ := hCd g w hcd
          obtain ⟨_, _, _, j, B, h, rfl, hj, hb⟩ := Inox.Lowered.vk_code_clo hvk
          cases h
          exact ⟨hcd, j, B, hj, hb, by simp only [Link.dec, hs]⟩
        | some n =>
          have hk : (L.sig R).lamKind c p.1 = .fn g n := by simp only [Link.sig, hs, hn]
          rw [hk] at hH hvk
          cases hH with | fn hcd =>
          obtain ⟨ps, b, e, rfl⟩ := hCd g w hcd
          simp only [VK] at hvk
          obtain ⟨j, qs, hvr, rfl, -, -⟩ := hvk
          cases hvr with
          | mk hj hb => exact ⟨hcd, j, _, hj, hb, by simp only [Link.dec, hs, mkClo]⟩
      obtain ⟨hcd, j, B, hj, hb, hd⟩ := hcode
      have hu : TypedCodeOf O R.program cd (L.dTy R g) w j := ⟨codeOf_codesAt hj hb, hCdT g w hcd⟩
      exact .inr ⟨g, rfl, hcd, j, hu, by beta_reduce; rw [hd]; exact decodeT_spec hu⟩

/-- The graph of a constant of a lambda that the query names by its code, or lifts, with the lets
around it. -/
theorem lf_graph {O : Oracle} {R : InputRead} {L : Link} {C : Codes} {c h : Id}
    {ps : List Param} {b : Expr} (hl : (L.lc.lookup c <|> L.lf.lookup c) = some (ps, b, h))
    (hT : L.appTy R c = none) (hυ : ∀ p ∈ L.υ, p.2 ≠ c)
    (hm : ∀ m ∈ L.mg, m.h ≠ c ∧ m.c ≠ c) (hcs : ∀ p ∈ L.cs, p.1 ≠ c)
    (hlm : L.lm.lookup c = none) (hfp : ∀ q ∈ L.fps, q.1 ≠ c) :
    appGraph cd O R L C D c = some fun ws =>
      .Ok (.IntV (cd (L.dTy R h) (letsFn O R.program ((L.ld.lookup c).getD []) ps b
        (zipB (((L.la.lookup c).getD []).map Prod.fst)
          (decArgs (L.decs O cd R ((L.la.lookup c).getD [])) ws))))) := by
  unfold appGraph
  rw [hT, List.find?_eq_none.mpr fun q hq he => hυ q hq (by simpa using he)]
  simp only [mergeGraph]
  have h1 : L.mg.any (·.h == c) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hm m hm').1 (by simpa using he)
  have h2 : L.mg.any (·.c == c) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hm m hm').2 (by simpa using he)
  rw [ite_eq_right (by simp only [h1]; decide), ite_eq_right (by simp only [h2]; decide),
    List.find?_eq_none.mpr fun q hq he => hcs q hq (by simpa using he), hlm,
    List.find?_eq_none.mpr fun q hq he => hfp q hq (by simpa using he), hl]
  rfl

/-- The graph of a constant of a lambda without lets around it. -/
theorem lc_graph {O : Oracle} (hO : O.Sound) {R : InputRead} {L : Link} {C : Codes} {c h : Id}
    {ps : List Param} {b : Expr} (hl : (L.lc.lookup c <|> L.lf.lookup c) = some (ps, b, h))
    (hT : L.appTy R c = none) (hυ : ∀ p ∈ L.υ, p.2 ≠ c)
    (hm : ∀ m ∈ L.mg, m.h ≠ c ∧ m.c ≠ c) (hcs : ∀ p ∈ L.cs, p.1 ≠ c)
    (hlm : L.lm.lookup c = none) (hfp : ∀ q ∈ L.fps, q.1 ≠ c)
    (hld : L.ld.lookup c = none) :
    appGraph cd O R L C D c = some fun ws =>
      .Ok (.IntV (cd (L.dTy R h) (.ClosureV ps b (.Env []
        (capEnv ps b (((L.la.lookup c).getD []).map Prod.fst)
          (decArgs (L.decs O cd R ((L.la.lookup c).getD [])) ws)))))) := by
  rw [lf_graph hl hT hυ hm hcs hlm hfp, hld]
  simp only [Option.getD_none, letsFn_nil hO]
  rfl

/-- The parameters of the function of Logos that stands for an operation on floating-point
numbers are bit-vectors. -/
theorem fpFn_params_bv (o : Inox.Lowered.FpFn) :
    ∀ T ∈ o.params, (∃ w, T = .BVType false w) ∨ T = .RealType := by
  intro T hT
  cases o <;> simp only [Inox.Lowered.FpFn.params, List.mem_cons,     List.not_mem_nil, or_false] at hT <;>
    first
      | exact .inl ⟨_, List.eq_of_mem_replicate hT⟩
      | (rcases hT with rfl | hT
         · exact .inl ⟨_, rfl⟩
         · first | exact .inl ⟨_, List.eq_of_mem_replicate hT⟩ | exact .inr hT)

/-- The results of an operation on floating-point numbers are of the type of the result of the
function of Logos that stands for it. -/
theorem fpFn_ret_ty {D : List Data} {o : Inox.Lowered.FpFn} {vs : List Value} {v : Value}
    (hv : o.graph vs = .Ok v) : HasV D v o.ret := by
  have hb : ∀ {e s x : Int}, Inox.Lowered.fpBits e s x = .Ok v →
      HasV D v (.BVType false (e + s)) := by
    intro e s x h
    unfold Inox.Lowered.fpBits at h
    split at h
    · next hx => cases h; exact ⟨rfl, rfl, hx⟩
    · cases h
  have hc : ∀ {m : RoundingMode} {e s : Int} {w : Value}, Inox.Lowered.fpCastBits m e s w = .Ok v →
      HasV D v (.BVType false (e + s)) := by
    intro m e s w h
    unfold Inox.Lowered.fpCastBits at h
    split at h
    · exact hb h
    · cases h
    · cases h
  have hr : ∀ {e s x : Int}, Inox.Lowered.fpToReal e s x = .Ok v → HasV D v .RealType := by
    intro e s x h
    unfold Inox.Lowered.fpToReal at h
    split at h
    · cases h
    · split at h
      rename_i n d heq
      have hd := Inox.Lowered.FpRange.fp_rat_den_pos (e := e) (s := s) (x := x)
      rw [heq] at hd
      simp only [Inox.Lowered.FpRange.ratDen] at hd
      rw [real_eq (by omega)] at h
      cases h
      exact hasV_real_of _
  have hw : ∀ {w x : Int}, Inox.Lowered.bvBits w x = .Ok v → HasV D v (.BVType false w) := by
    intro w x h
    unfold Inox.Lowered.bvBits at h
    split at h
    · next hx => cases h; exact ⟨rfl, rfl, hx⟩
    · cases h
  unfold Inox.Lowered.FpFn.graph at hv
  split at hv
  · obtain ⟨r, rfl⟩ := Inox.Lowered.fpCmp_bool hv
    simp [HasV, Inox.Lowered.FpFn.ret]
  · obtain ⟨r, rfl⟩ := Inox.Lowered.fp_class_bool hv
    simp [HasV, Inox.Lowered.FpFn.ret]
  all_goals first
    | exact hb hv
    | exact hr hv
    | cases hv
    | (split at hv
       · first | exact hb hv | exact hc hv | exact hw hv
       · cases hv)

/-- Values of bit-vector types with the same SMT values are the same. -/
theorem bv_args_eq {D : List Data} {vs vs' : List Value} {Ts : List Ty}
    (hT : ∀ T ∈ Ts, (∃ w, T = .BVType false w) ∨ T = .RealType) (h1 : List.Forall₂ (HasV D) vs Ts)
    (h2 : List.Forall₂ (HasV D) vs' Ts) (h : vs.map (trV D) = vs'.map (trV D)) : vs = vs' := by
  induction h1 generalizing vs' with
  | nil => cases h2; rfl
  | @cons v T vs Ts hv _ ih =>
    cases h2 with
    | @cons v' _ vs' _ hv' r2 =>
      simp only [List.map_cons, List.cons.injEq] at h
      have hvv : v = v' := by
        rcases hT T (by simp) with ⟨w, rfl⟩ | rfl
        · cases v <;> (simp [HasV] at hv); cases v' <;> (simp [HasV] at hv');
            simp_all [trV]
        · cases v <;> (simp [HasV] at hv); cases v' <;> (simp [HasV] at hv')
          obtain ⟨q, rfl, rfl⟩ := hv
          obtain ⟨q', rfl, rfl⟩ := hv'
          have h1 := h.1
          simp only [trV, ratOf_num_den] at h1
          injection h1 with h1
          have : q = q' := by simpa [SmtEval.native_rat_to_real] using h1
          subst this; rfl
      rw [hvv, ih (fun T' hT' => hT T' (by simp [hT'])) r2 h.2]

theorem instFields_interps (L : Link) (R : InputRead) (is : List Interpretation) :
    L.instFields { R with interps := is } = L.instFields R := rfl

theorem fieldKind_interps (L : Link) (R : InputRead) (is : List Interpretation) :
    L.fieldKind { R with interps := is } = L.fieldKind R := rfl

/-- The function of no parameters of the code of the interpretation of an uninterpreted
function gives the code. -/
theorem unint_graphAt {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}
    (hυ : unintsCheck R r L = true) (hwa : ∀ p ∈ L.wa, waCheck R r L p = true) {f c : Id}
    (hm : (f, c) ∈ L.υ) :
    appGraph cd O R L (codesT O R.program cd) (dataOf r) c = some fun _ =>
      .Ok (.IntV (cd (interpTy R (L.fn f) ((L.θs.lookup f).getD []))
        (interpAt R (L.fn f) ((L.θs.lookup f).getD [])))) := by
  have hU := unintsCheck_spec hυ
  obtain ⟨-, -, -, -, -, hψc, hψrc, -⟩ := hU.2 _ _ hm
  have hT : L.appTy R c = none := appTy_none hψc hψrc (wa_not_unint hwa hm)
  obtain ⟨q, hq⟩ : ∃ q, L.υ.find? (·.2 == c) = some q := by
    rcases h' : L.υ.find? (·.2 == c) with _ | q
    · exact absurd (List.find?_eq_none.mp h' _ hm) (by simp)
    · exact ⟨q, h'⟩
  have hq1 : q = (f, c) := by
    have hqm := List.mem_of_find?_eq_some hq
    have hqe : q.2 = c := by simpa using List.find?_some hq
    exact eq_of_nodup_map hU.1 hqm hm hqe
  subst hq1
  simp only [appGraph, hT, hq]

theorem unint_graph {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}
    (hυ : unintsCheck R r L = true) (hwa : ∀ p ∈ L.wa, waCheck R r L p = true) {f c : Id}
    (hm : (f, c) ∈ L.υ) (hθ : L.θs.lookup f = none) :
    appGraph cd O R L (codesT O R.program cd) (dataOf r) c =
      some fun _ => .Ok (.IntV (cd (interpTy R f []) (interpOf R f))) := by
  obtain ⟨⟨_, _, _, _, htp, _⟩, _⟩ := (unintsCheck_spec hυ).2 _ _ hm
  rw [unint_graphAt hυ hwa hm, hθ, Option.getD_none, (htp hθ).2, interpAt_nil]

/-- The refinements of the results of the calls of the functions of Logos that the
applications of the codes of the interpretations call hold where the interpretations are of
the types of the uninterpreted functions. -/
theorem rrOk_link {O : Oracle} {R : InputRead} (hC : ClassCodes O R.program cd) {r : TermSteps} {L : Link} {P : Program}
    (hO : O.Sound) (hTW : O.TypingWF R.program) (hit : R.InterpsTyped O) (hυ : unintsCheck R r L = true)
    (hwa : ∀ p ∈ L.wa, waCheck R r L p = true) (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (_hK : ∀ c tps d tps' c', (L.sig R).ctors c tps = some c' →
      (L.sig R).ctors d tps' = some c' → c = d) :
    RrOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O P (dataOf r) (sigsR r) (L.resultRefs R r) := by
  have hU := unintsCheck_spec hυ
  intro e he s hs hse n vs v hvs hv hlen
  obtain ⟨⟨f, c⟩, hm, he'⟩ := List.mem_filterMap.mp he
  simp only at he'
  split at he'
  swap
  · cases he'
  rename_i hθ
  have hθ' : L.θs.lookup f = none := Option.isNone_iff_eq_none.mp hθ
  obtain ⟨g, hg, he''⟩ := Option.bind_eq_some_iff.mp he'
  obtain ⟨⟨f', tps, T, hfd, htp, -⟩, hvn, -, -, -, -, -⟩ := hU.2 _ _ hm
  obtain ⟨rfl, hfn⟩ := htp hθ'
  rw [hfn] at hfd
  have hfm := List.mem_of_find?_eq_some hfd
  have hff : f' = f := by simpa using List.find?_some hfd
  subst hff
  have hty : R.unintTy f' = T := by simp [InputRead.unintTy, hfd]
  unfold unintRef at he''
  split at he''
  · next ps y B p hT =>
    split at he''
    · next hc =>
      simp only [Option.some.injEq] at he''
      subst he''
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
        Bool.or_eq_true] at hc
      obtain ⟨⟨⟨⟨⟨⟨hpi, hB⟩, hp⟩, hy⟩, hk⟩, hky⟩, hsg⟩ := hc
      simp only [beq_iff_eq] at hp
      have hBc : B = .IntegerType ∨ B = .BooleanType := by
        cases B <;> first | exact .inl rfl | exact .inr rfl | simp [intOrBool] at hB
      have hBb : baseTy B = B := by rcases hBc with rfl | rfl <;> rfl
      have hBe : erase B = B := by rcases hBc with rfl | rfl <;> rfl
      dsimp only at hse hlen ⊢
      rw [hty] at hT
      subst hT
      -- the parameters of `g` are integers
      have hsi : ∀ q ∈ s.params, q.2 = .IntegerType := by
        intro q hq
        rcases hsg s hs with h | h
        · exact absurd hse h
        · have := h q hq
          revert this; cases q.2 <;> simp
      obtain ⟨w0, args, rfl⟩ : ∃ w0 args, vs = w0 :: args := by
        cases vs with
        | nil => simp at hlen
        | cons w0 args => exact ⟨w0, args, rfl⟩
      have hvi : ∀ a ∈ w0 :: args, ∃ i, a = .IntV i :=
        hasVs_ints hvs (fun T hT => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hT
          exact hsi q hq)
      have hlen' : args.length = (param_types ps).length := by
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        rw [hlen, Inox.Encoded.param_ids_length, param_types_len]
      -- the interpretation of `f`
      obtain ⟨ps0, b0, hmi0⟩ := hit.1 f' _ hfm
      obtain ⟨i0, hl⟩ := lookup_interpretation_some hmi0
      obtain ⟨hmi, ps', b', rfl⟩ := lookup_interpretation_mem hl
      have hw : interpOf R f' = interpClosure (.PiType ps (.RefinementType y B p))
          ps' b' := by
        simp only [interpOf, hl, hty]
      have hit2 := (hit.2 f' [] _ hfm [] ps' b' hmi rfl).1
      simp only [List.zip_nil_left, tyAt_nil] at hit2
      have hft := hit2
      -- the function of `g`
      obtain ⟨Ts, U, hxT, hgT, -⟩ := appCheckL_spec (hψ _ (Inox.Lowered.mem_of_lookup hg))
      rw [xTy_fv (fvTy_unint hvn hfd), plainTy_pi_base (fun T h => by
        have := hpi T h; revert this; cases T <;> simp [baseTy])] at hxT
      simp only [baseTy, hBb, Option.some.injEq, Ty.FunctionType.injEq] at hxT
      obtain ⟨rfl, rfl⟩ := hxT
      have hn : ¬ n ≤ 0 := by
        intro h0; rw [fcallA, dite_eq_left h0] at hv; cases hv
      rw [fcall_graph (appGraph_app hgT (fnRes_ib hB)) hn] at hv
      refine ⟨⟨1, _, fcall_graph (unint_graph hυ hwa hm hθ') (by omega) _ _ _⟩, ?_⟩
      intro m w hwm w' hw' htr
      have hm0 : ¬ m ≤ 0 := by
        intro h0; rw [fcallA, dite_eq_left h0] at hwm; cases hwm
      rw [fcall_graph (unint_graph hυ hwa hm hθ') hm0] at hwm
      cases hwm
      simp only [List.zip_cons_cons, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hw'
      subst hw'
      obtain ⟨i, rfl⟩ := hvi w0 List.mem_cons_self
      simp only [trV] at htr
      cases htr
      -- the application of the interpretation to the arguments
      have hai : ∀ a ∈ args, ∃ i, a = .IntV i := fun a h => hvi a (List.mem_cons_of_mem _ h)
      obtain ⟨hxs, hvk⟩ := ints_typed (cs := R.ctors) (ss := R.sorts) (K := (L.sig R).cmap)
        (C := (codesT O R.program cd)) (τ := L.τ) hai
        (fun T h => by have := hpi T h; revert this; cases T <;> simp)
        hlen'
      obtain ⟨w2, r0, xs2, hbw2, hvk2, hxs2, ⟨n', ha⟩, -, -, hW2⟩ := appFun_ok hv
      have hpiI : ∀ T ∈ param_types ps, intOrBool T = true := fun T h => by
        have := hpi T h; revert this; cases T <;> simp [intOrBool]
      have hTe : erase (interpTy R f' []) = .FunctionType (param_types ps) B := by
        simp only [interpTy, List.zip_nil_right, tyAt_nil, hty, erase, Inox.QEquiv.erase_params_eq_all,
          erase_all_ibs hpiI, hBe]
      have hibA : List.Forall₂ IBV (param_types ps) args := by
        have := ibv_erase_of_ofTy (by rw [erase_all_ibs hpiI]; exact hpiI) hxs
        rwa [erase_all_ibs hpiI] at this
      rw [args_ib_eq hpiI hxs hxs2 hvk hvk2] at ha hW2
      have hTe' : erase (.FunctionType (param_types ps) B) = .FunctionType (param_types ps) B := by
        simp only [erase, erase_all_ibs hpiI, hBe]
      have hcv : TypedCodeOf O R.program cd (.FunctionType (param_types ps) B) (interpOf R f')
          (cd (interpTy R f' []) (interpOf R f')) := by
        refine ⟨codeOf_erase (hTe.trans hTe'.symm) (codeOf_cd _ _ _), ?_⟩
        rw [hw]
        refine (funPlain_at hO hTW (T := .PiType ps (.RefinementType y B p)) rfl
          (by simpa only [List.zip_nil_left, tyAt_nil] using (hit.2 f' [] _ hfm [] ps' b' hmi rfl).2.1)
          (T' := .FunctionType (param_types ps) B) rfl
          (hTe'.trans ?_)).2
        simp only [erase, Inox.QEquiv.erase_params_eq_all, erase_all_ibs hpiI, hBe]
      obtain ⟨n', ha⟩ := app_of_codeC hO hTW hC hbw2 hcv hTe' hB (trl_of_ibv hibA) ha
      rw [hw] at ha
      obtain ⟨hr0, hth⟩ := (hft.2.2 args (args_of_intOrBool hxs hpiI)).answer hTW n' r0 ha
      obtain ⟨bs, hbs, hht⟩ := hth (params_have_types_ints hO hTW ps args _
        (fun T h => by have := hpi T h; revert this; cases T <;> simp) hai
        (hlen'.trans (param_types_len ps)))
      have hrh := refHolds_of_has_type hO hTW _ hht
      simp only [baseTy, hBb] at hr0
      rw [← hw] at ha
      rw [appFun_app hcv hpiI
        (det_codesC hO hTW hC hcv hTe' hB (trl_of_ibv hibA) ha) hvk
        (argsT_of_ib hxs hpiI)
        (trs_self_ib hpiI hibA) hW2 ha hr0] at hv
      have hrv : r0 = v ∧ SortV (isBoolTy B) v := by
        rcases hBc with rfl | rfl <;> cases hr0 <;>
          simp only [Result.Ok.injEq] at hv <;> subst hv <;>
          simp [lowerR, canonD, lowC, lowerIn, wrapTy, lowerT, lowerV, SortV, isBoolTy]
      obtain ⟨rfl, hsv⟩ := hrv
      obtain ⟨hw_hrh, hrh⟩ := hrh.1
      rw [(hTW.so hO).holds _ _ _ hw_hrh] at hrh
      simp only [decide_eq_true_eq, Bool.and_eq_true] at hrh
      obtain ⟨fuel, w0, hev, hw0⟩ := hrh
      refine qSort_holds hO ?_ hp hev hw0
      intro x s hs
      simp only [uSorts] at hs
      split at hs
      · next hxy =>
        subst hxy
        simp only [Option.some.injEq] at hs
        subst hs
        refine ⟨r0, ?_, hsv, ?_⟩
        · simp only [List.zip_cons_cons, List.cons_append, List.lookup_cons]
          rw [show (x == "$code") = false from by simpa using fun h => hky h.symm]
          have hnone : (List.zip (param_ids ps) args).lookup x = none := by
            rcases h : (List.zip (param_ids ps) args).lookup x with _ | w
            · rfl
            · exact absurd (lookup_zip_mem h) hy
          rw [lookup_append_none hnone]
          simp
        · simp [env_bind, env_vars, append_env_nil, lookup_var]
      · next hxy =>
        split at hs
        · next hxp =>
          simp only [Option.some.injEq] at hs
          subst hs
          obtain ⟨w, hlw⟩ := bind_all_mem hbs hxp
          obtain ⟨h1, h2, h3⟩ := bind_all_lookup hbs hlw
          refine ⟨w, ?_, hai w h3, ?_⟩
          · simp only [List.zip_cons_cons, List.cons_append, List.lookup_cons]
            have hxk : x ≠ "$code" := fun h => hk (h ▸ h2)
            rw [show (x == "$code") = false from by simpa using hxk]
            exact lookup_append_some h1
          · simp only [env_bind, env_vars, append_env_nil]
            rw [lookup_var]
            simp only [hxy]
            exact hlw
        · cases hs
    · cases he''
  · cases he''

/-- The constructors of the instances of `dataSorts` that `κ` all matches are of the kinds of their
fields at the type arguments of the instance. -/
theorem dataSorts_hK {R : InputRead} {L : Link}
    (hS : ∀ i ∈ L.dataSorts R, plainSort R.ctors R.sorts (L.dataSorts R) (L.ins R) i = true)
    (hκ : ∀ i ∈ L.dataSorts R, ∀ x ∈ R.ctors, (match x with
      | .Constructor c s0 _ => s0 != L.srt i || (L.κ.lookup (c, i)).isSome) = true) :
    ∀ c i fs, lookup_ctor R.ctors c = .Ok (.Constructor c ((L.ins R).sort i) fs) →
      i ∈ L.dataSorts R → (L.sig R).kinds c ((L.ins R).targs i) =
        some (i, (instFieldsA R.sorts (L.ins R) i fs).map (fieldKindOf (L.ins R).name)) := by
  intro c i fs hc hi
  have h := hκ i hi _ (lookup_ctor_mem hc).1
  have hnm : L.nm (L.srt i) (L.instTargs R i) = i :=
    (plainSort_spec (hS i hi)).choose_spec.choose_spec.choose_spec.2.2.2.2
  obtain ⟨_, _, _, hls, _, _, hcs, -⟩ := plainSort_spec (hS i hi)
  refine sig_kinds hc (by simpa [Link.ins] using h) hnm (plainSort_rich (hS i hi))
    (plain_noFn (hS i hi) hc) fun p hp => ?_
  rw [instFieldsA_of hls] at hp
  have := List.all_eq_true.mp (hcs _ _ _ (lookup_ctor_mem hc).1 rfl) p hp
  exact notRich_plain (List.all_eq_true.mpr hS) (by cases p; exact this)

/-- The datatypes of the link that are lowered at their own kinds have fields of first-order kinds. -/
theorem dataFo_link (L : Link) (R : InputRead) : DataFo L.τ (L.ds R) (L.sig R).kinds := by
  refine ⟨(L.sig R).eqSorts, fun s Us e he => ?_, (link_elKinds L R).fo⟩
  simp only [ekOf] at he
  split at he
  · next hr => cases he; exact (richAt_spec hr).2.2.2
  · split at he <;> cases he
    next hs => exact (elemData_spec (Bool.and_eq_true_iff.mp hs).2).2.1

/-- The values of the datatypes of the elements of sets of the link are of their kinds. -/
theorem elemData_has {O : Oracle} {R : InputRead} {L : Link} {s : Id} (hs : L.ds R s = true)
    {x : Value} (hx : OfTy R.ctors R.sorts (.ADTType s []) x) :
    Has (L.sig R).kinds (CodeTy O R L) (.data s) x := by
  obtain ⟨⟨hdk, hsrt, hnm, hinst⟩, -, -⟩ := elemData_spec hs
  simp only [Link.dataKind, Bool.and_eq_true, List.all_eq_true] at hdk
  obtain ⟨⟨hsS, hS⟩, hκc⟩ := hdk
  have hK := dataSorts_hK hS hκc
  have h := has_data_of_ofTy (Cd := CodeTy O R L) (List.all_eq_true.mpr hS) hK hx
    (by simpa [PlainFieldE, Link.ins, erase_all, hnm, hsrt, hinst] using hsS)
  simpa [fieldKindOfTy, Link.ins, erase_all, hnm] using h

/-- The kinds that are plain and none of a datatype are of `LK.plainIn`. -/
theorem plainIn_of_plain {P : Id → Bool} {k : LK} (h : k.plain = true) (hd : ∀ s, k ≠ .data s) :
    k.plainIn P = true := by
  cases k <;> first | exact h | exact absurd rfl (hd _)

/-- The fields of the constructors of the instances that are none of `Link.rich` are of the kinds of
`LK.plain`, and those of datatypes are of such instances. -/
theorem sig_plain (L : Link) (R : InputRead) :
    ∀ c s tps ks, (L.sig R).cmap.kinds c tps = some (s, ks) → (!L.rich s) = true →
      ks.all (LK.plainIn fun s => !L.rich s) = true := by
  intro c s tps ks hc hs
  obtain ⟨fs, -, -, -, rfl⟩ := link_kinds_inv hc
  simp only [List.all_map, List.all_eq_true, Function.comp_apply]
  rintro ⟨f, T⟩ -
  rcases fieldKind_cases L R (by simpa using hs) f T with ⟨h, hT⟩ | h | ⟨g, h⟩ <;> rw [h]
  · by_cases hd : ∃ j, fieldKindOfTy L.nm T = .data j
    · obtain ⟨j, hj⟩ := hd
      rw [hj]
      show (!L.rich j) = true
      rw [hT j hj]; rfl
    · exact plainIn_of_plain (fieldKindOfTy_plain _ T) fun j hj => hd ⟨j, hj⟩
  · rfl
  · rfl

/-- A variable of a type whose values are lowered as those of a field is none of a kind of `smKind`. -/
theorem smKind_field {R : InputRead} {L : Link} {D : List Data}
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors D L.μ = true) {T T' : Ty}
    (h : fieldTyOk L.μ T T' = true) : smKind L.τ (L.ds R) T = none := by
  cases T with
  | ADTType s Us =>
    have hr : (L.ds R).rich s Us = false := by
      by_contra hr
      have h1 := (richAt_spec (Bool.eq_true_of_not_eq_false hr)).2.1
      rw [richIn_field hdm h] at h1; cases h1
    simp [smKind, hr]
  | _ => first | rfl | simp [fieldTyOk] at h

/-- The instances of `dataKind` are none of `Link.rich`. -/
theorem dataKind_notRich {L : Link} {R : InputRead} {i : Id} (h : L.dataKind R i = true) :
    (!L.rich i) = true := by
  simp only [Link.dataKind, Bool.and_eq_true, List.contains_iff_mem] at h
  have h1 : L.rich i = false := plainSort_rich (List.all_eq_true.mp h.1.2 i h.1.1)
  rw [h1]; rfl

/-- The instances of `fnSort` are none of `Link.rich`. -/
theorem fnSort_notRich {L : Link} {R : InputRead} {i : Id} (h : L.fnSort R i = true) :
    (!L.rich i) = true := by
  unfold Link.fnSort at h
  simp only [Bool.and_eq_true] at h
  have h := h.1.2
  split at h
  · simp only [Bool.and_eq_true] at h; exact h.1.1.1.1
  · cases h

theorem dsorts_notRich {L : Link} {R : InputRead} {s : Id} {tps : List Ty}
    (h : (L.sig R).dsorts s (erase_all tps) = true) :
    (!L.rich ((L.sig R).instOf s (erase_all tps))) = true := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp h
  unfold Link.dataArg at hi
  simp only [erase_all_erase_all] at hi
  split at hi <;> cases hi
  next hc => exact dataKind_notRich (Bool.and_eq_true_iff.mp hc).1

theorem witDK_notRich {L : Link} {R : InputRead} {i s : Id} {tps : List Ty}
    (h : L.witDK R s tps = some i) : (!L.rich i) = true := by
  unfold Link.witDK at h
  simp only at h
  split at h <;> cases h
  next hc =>
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
  rcases hc with ⟨-, hd | ⟨⟨hfn, -⟩, -⟩⟩
  · exact dataKind_notRich hd
  · exact fnSort_notRich hfn

/-- The values of the datatypes of the link are of their kinds, and lowered to values that these
kinds relate them to. -/
theorem dataHas_link {O : Oracle} {R : InputRead} {L : Link} {D : List Data}
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' →
      (L.sig R).cmap d tps' = some c' → c = d)
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors D L.μ = true) :
    DataHas cd (CodeTy O R L) (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L) R.ctors R.sorts
      L.τ L.τs L.μ (L.ds R) :=
  dataHas_of (K := (L.sig R).cmap) hdm (P := fun s => !L.rich s) (codesT_code _) (sig_plain L R)
    (fun _ _ h => codeTy_clo h)
    (fun _ hs => (elemData_spec hs).2.2) (fun _ hs => dataKind_notRich (elemData_spec hs).1.1)
    (fun _ hs _ hx => elemData_has hs hx) (fun _ hs _ hx => elemData_noClo hs hx)
    fun _ _ hs => ⟨fun _ hx => rich_has hs hx, fun _ hy => rich_vk hK hs hy⟩

/-- `apply_has_type` of an oracle that types the values that it answers for. -/
theorem apply_has_type_tw {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    {env : Env} {f : Value} {As : List Ty} {B : Ty}
    (hf : O.has_type P env f (.FunctionType As B) = true) {vs : List Value}
    (hvs : O.have_types P env vs As = true) {n : Int} {r : Value}
    (ha : apply O P true n f vs = .Ok r) : O.has_type P env r B = true := by
  rw [(hTW.so hO).has_type _ _ _ _ (by twf)] at hf
  cases f <;> simp only [Bool.and_eq_true, reduceCtorEq] at hf
  have h := hf.1.2
  rw [(hTW.so hO).function_has_type _ _ _ _ _ (by twf)] at h
  simp only [decide_eq_true_eq] at h
  have h := h vs n r
  simp only [ha, decide_true, Bool.not_true, Bool.false_or, hvs, Bool.and_eq_true] at h
  exact h.2

set_option maxHeartbeats 400000 in
/-- A result `v` of a function value of `CodeTy` is one of a function `g` that applies such results
(`Link.resSrc`): where Inox types the function value and its arguments (`Link.resIn`), it types the
result. -/
theorem codeTy_res {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {L : Link} {g g' : Id} {w v : Value} {Ts : List Ty} {U T : Ty} {xs : List Value} {n : Int}
    (hT : L.appTy R g' = some (.FunctionType Ts U))
    (hw : L.clTyped R g' = true →
      ∀ E, O.has_type R.program (.Env [] E) w (erase (.FunctionType Ts U)) = true)
    (hs : L.resSrc R g g' = true) (hm : g' ∈ L.resGs)
    (hxs : List.Forall₂ (ArgT O R (L.argTyped R)) xs Ts)
    (hv : apply O R.program true n w xs = .Ok v) (hgT : L.appTy R g = some T)
    (he : erase T = erase U) (hp : FunPlain O R T v) : CodeTy O R L g v := by
  have hty : L.resIn R (L.typedGs R) g = true →
      ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true := by
    intro h E
    have h1 := List.all_eq_true.mp h g' hm
    simp only [hs, Bool.not_true, Bool.false_or, hT, Bool.and_eq_true] at h1
    obtain ⟨hc, hTs, hTe⟩ := h1
    have hE : erase_all Ts = Ts := by
      clear hT hw hxs hTs
      induction Ts with
      | nil => rfl
      | cons T0 Ts ih =>
        simp only [List.all_cons, Bool.and_eq_true] at hTe
        rw [erase_all_cons, Inox.Lowered.tyEq_eq _ _ _ hTe.1, ih hTe.2]
    have hwt := hw hc E
    simp only [erase, hE] at hwt
    rw [he]
    exact apply_has_type_tw hO hTW hwt (have_types_argAsIs hO hTW hTs hxs) hv
  refine ⟨T, hgT, hp, fun h => ?_⟩
  rcases clTyped_spec h with ⟨hP, T', hT', hTU⟩ | ⟨h, -⟩
  · obtain rfl : T = T' := Option.some.inj (hgT.symm.trans hT')
    exact has_type_of_funPlain hO hTW hP hTU hp
  · exact hty h

/-- The function that the applications of the function values of a code call answers the code and
the lowerings of arguments with the lowering of the value of the application, where it has one. -/
theorem app_link_sem {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) (hCC : ClassCd O R.program cd) {r : TermSteps} {L : Link}
    {CT : DCodes} (hCT : CT = linkCT O cd R L)
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.μ = true)
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (hψr : ∀ p ∈ L.ψr, rappCheck R r L p.1 p.2 = true)
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true) (hwa : ∀ p ∈ L.wa, waCheck R r L p = true)
    (hK : ∀ c tps d tps' c', (L.sig R).ctors c tps = some c' →
      (L.sig R).ctors d tps' = some c' → c = d)
    (hDE : DataFo L.τ (L.ds R) (L.sig R).kinds) :
    ∀ g' ks k, (L.sig R).apps g' = some (ks, k) → ∀ w, CodeTy O R L g' w →
      ∀ j B, codesAt CT g' (codesT O R.program cd) j = some B → B w → ∀ xs xs',
        Has (L.sig R).kinds (CodeTy O R L) (.tuple ks)
        (.TupleV xs) → VKs (L.sig R).cmap (codesT O R.program cd) ks xs xs' CT → ∀ fuel v,
          apply O R.program true fuel w xs = .Ok v →
            Has (L.sig R).kinds (CodeTy O R L) k v ∧
            ∃ v', VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L) ∧ ∃ gg,
              appGraph cd O R L (codesT O R.program cd) (dataOf r) g' = some gg ∧
                gg (.IntV j :: xs') = .Ok v' := by
  intro g' ks k hk w ⟨T, hT, hw, hwT⟩ j B hjC hbj xs xs' hxs hvr fuel v hv
  subst hCT
  have hcl := cloSorts_spec hψ (cloSorts_ok L R)
  have hC : ClassCodes O R.program cd := hCC.1
  -- with the link codes, the code stands for the function value at the function's type
  have hjw : TypedCodeOf O R.program cd T w j :=
    ⟨by simpa only [Link.dTy, hT, Option.getD_some] using codeOf_codesAt hjC hbj, hw.2⟩
  obtain ⟨hna, hk'⟩ := sig_apps_inv hk
  rw [hT] at hk'
  -- the applications of the codes of function values, answered by classes
  have cls : ∀ Ts U, T = .FunctionType Ts U → L.resCode g' = none →
      (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) =
        true →
      (∀ T ∈ Ts, L.argC R T = true ∨ fnArg L.fg T = true ∨
        fnArg (L.cg R) T = true) →
      (∃ s, resOk (dataOf r) L.μ L.τ L.τs (L.ds R) R.fo U s = true) →
      Has (L.sig R).kinds (CodeTy O R L) k v ∧
        ∃ v', VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L) ∧ ∃ gg,
          appGraph cd O R L (codesT O R.program cd) (dataOf r) g' = some gg ∧ gg (.IntV j :: xs') = .Ok v' := by
    intro Ts U hTU hrc hS hTs ⟨s, hU⟩
    subst hTU
    simp only [Option.bind_some, funKinds, hrc, Option.map_none, Option.getD_none,
      Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk'
    obtain ⟨rfl, rfl⟩ := hk'
    have hxa := args_of_has_fn hS hcl hgt hTs hxs
    have hnf : fnRes L.fg U = none := fnRes_resOk hU
    rw [resKindF_none hnf]
    have h0 := (funPlain_res hO hw (args_of_argT hxa.2)).answer hTW fuel v hv |>.1
    have hr : OfTy R.ctors R.sorts U v := by rw [← baseTy_of_resOk hU]; exact h0
    obtain ⟨hk1, hk2⟩ := resOk_vk (K := (L.sig R).cmap) (D := dataOf r) hdm
      (codesT_code _) (dataHas_link hK hdm) hDE hK hU hr
    exact ⟨hk1, _, hk2, appFun cd O R (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L) L.τ L.τs L.μ (L.ds R) L.fg (L.cg R) (L.argTyped R) (L.argsW cd O R (codesT O R.program cd) Ts) Ts U,
      appGraph_app hT hnf, appFun_app_classN hO hTW hCC hjw
        (fun xs0 hvr0 hxs0 => csames_of_vks (ds := L.ds R) hK hC hS rfl hxa.1 (args_of_argT hxs0)
          (fun T0 hT0 => argCase hgt (hTs T0 hT0)) (args_tcvs (args_of_argT hxa.2)) hvr hvr0)
        hvr hxa.2 (args_self (args_of_argT hxa.2))
        ⟨hxs, _, rfl, hvr⟩ hv hr
        fun _ hc => resOk_csame (K := (L.sig R).cmap) (D := dataOf r) (M := L.μ) hCC hdm (fun _ h => h) hU hr hc⟩
  -- the applications whose results are function values that a graph applies
  have clsF : ∀ Ts U, T = .FunctionType Ts U → L.resCode g' = none →
      (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) =
        true →
      (∀ T ∈ Ts, L.argC R T = true ∨ fnArg L.fg T = true ∨
        fnArg (L.cg R) T = true) →
      (fnRes L.fg U).isSome = true →
      ((∃ p ∈ L.ψ, p.2 = g') ∨ ∃ p ∈ L.gt, p.1 = g') →
      Has (L.sig R).kinds (CodeTy O R L) k v ∧
        ∃ v', VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L) ∧ ∃ gg,
          appGraph cd O R L (codesT O R.program cd) (dataOf r) g' = some gg ∧ gg (.IntV j :: xs') = .Ok v' := by
    intro Ts U hTU hrc hS hTs hU hmem
    subst hTU
    obtain ⟨⟨h, n⟩, hU⟩ := Option.isSome_iff_exists.mp hU
    obtain ⟨As, B', rfl, rfl, hfg⟩ := fnRes_spec hU
    obtain ⟨Th, hTh, heTh, hgc⟩ := fnTyGraph_gt hgt hfg
    obtain ⟨Tsh, Uh, hpTh, -⟩ := gtCheck_spec hgc
    simp only at hpTh
    subst hpTh
    simp only [Option.bind_some, funKinds, hrc, Option.map_none, Option.getD_none,
      Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk'
    obtain ⟨rfl, rfl⟩ := hk'
    simp only [resKindF, hU]
    have hxa := args_of_has_fn hS hcl hgt hTs hxs
    obtain ⟨hr1, hrT⟩ := (funPlain_res hO hw (args_of_argT hxa.2)).answer hTW fuel v hv
    have hr1' : OfTy R.ctors R.sorts (.FunctionType As B') v := hr1
    cases hr1' with
    | @fn _ _ ps b e =>
    have hm : g' ∈ L.resGs := by
      rcases hmem with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hp))
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hp))
    have hcd : CodeTy O R L h (.ClosureV ps b e) :=
      codeTy_res hO hTW hT hwT (by simp [Link.resSrc, hT, hU]) hm hxa.2 hv hTh heTh
        ⟨rfl, heTh ▸ hrT⟩
    obtain ⟨Bh, hBh, hbh⟩ := codesAt_cd (O := O) (cd := cd) (R := R) (L := L) (h := h)
      (T := .FunctionType As B') (by rw [Link.dTy, hTh, Option.getD_some, heTh])
      (.ClosureV ps b e)
    refine ⟨.fn hcd, Inox.Lowered.mkClo h (Inox.Lowered.fnParams As.length)
        (cd (.FunctionType As B') (.ClosureV ps b e)),
      ⟨_, Inox.Lowered.fnParams As.length,
        .mk hBh hbh, rfl, Inox.Lowered.fnParams_nodup _,
        Inox.Lowered.fnParams_length _⟩,
      _, by simp only [appGraph, hT, hU]; rfl, ?_⟩
    simp only [wrapF]
    rw [appFun_app_classN hO hTW hCC hjw
      (fun xs0 hvr0 hxs0 => csames_of_vks (ds := L.ds R) hK hC hS rfl hxa.1 (args_of_argT hxs0)
        (fun T0 hT0 => argCase hgt (hTs T0 hT0))
        (args_tcvs (args_of_argT hxa.2)) hvr hvr0) hvr
      hxa.2
      (args_self (args_of_argT hxa.2)) ⟨hxs, _, rfl, hvr⟩ hv .fn fun _ hc => lowerR_clo hCC rfl hc]
    simp [lowerR, canonD, lowC, lowerIn, wrapTy, lowerT]
  have clsR : ∀ Ts U, T = .FunctionType Ts U → L.resCode g' = none →
      (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) =
        true →
      (∀ T ∈ Ts, L.argC R T = true ∨ fnArg L.fg T = true ∨
        fnArg (L.cg R) T = true) →
      ((fnRes L.fg U).isSome = true ∨
        ∃ s, resOk (dataOf r) L.μ L.τ L.τs (L.ds R) R.fo U s = true) →
      ((∃ p ∈ L.ψ, p.2 = g') ∨ ∃ p ∈ L.gt, p.1 = g') →
      Has (L.sig R).kinds (CodeTy O R L) k v ∧
        ∃ v', VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L) ∧ ∃ gg,
          appGraph cd O R L (codesT O R.program cd) (dataOf r) g' = some gg ∧ gg (.IntV j :: xs') = .Ok v' :=
    fun Ts U hTU hrc hS hTs hU hm => hU.elim (fun hU => clsF Ts U hTU hrc hS hTs hU hm)
      fun hU => cls Ts U hTU hrc hS hTs hU
  have hib : ∀ Ts : List Ty, (∀ T ∈ Ts, intOrBool T = true) → ∀ T ∈ Ts,
      argL (L.plainSorts R) (L.ins R) L.τ (L.ds R) R.fo T = true := by
    intro Ts h T hT
    have := h T hT
    cases T <;> simp [intOrBool, argL] at this ⊢
  -- the applications whose results are function values that a function applies by their codes
  have clsC : ∀ Ts Ts1 U1 g0, T = .FunctionType Ts (.FunctionType Ts1 U1) →
      L.resCode g' = some g0 → L.appTy R g0 = some (.FunctionType Ts1 U1) →
      fnRes L.fg (.FunctionType Ts1 U1) = none →
      (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) =
        true →
      (∀ T ∈ Ts, L.argC R T = true ∨ fnArg L.fg T = true ∨
        fnArg (L.cg R) T = true) →
      g' ∈ L.resGs →
      Has (L.sig R).kinds (CodeTy O R L) k v ∧
        ∃ v', VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L) ∧ ∃ gg,
          appGraph cd O R L (codesT O R.program cd) (dataOf r) g' = some gg ∧ gg (.IntV j :: xs') = .Ok v' := by
    intro Ts Ts1 U1 g0 hTU hrc hgT0 hnf hS hTs hm
    subst hTU
    simp only [Option.bind_some, funKinds, hrc, Option.map_some, Option.getD_some,
      Option.some.injEq, Prod.mk.injEq] at hk'
    obtain ⟨rfl, rfl⟩ := hk'
    obtain ⟨hxs1, hxa⟩ := args_of_has_fn hS hcl hgt hTs hxs
    obtain ⟨hr1, hrT⟩ := (funPlain_res hO hw (args_of_argT hxa)).answer hTW fuel v hv
    have hr1' : OfTy R.ctors R.sorts (.FunctionType Ts1 U1) v := hr1
    cases hr1' with
    | @fn _ _ ps b e =>
    have hcd : CodeTy O R L g0 (.ClosureV ps b e) :=
      codeTy_res hO hTW hT hwT (by simp [Link.resSrc, hrc])
        hm
        hxa hv hgT0 rfl ⟨rfl, hrT⟩
    refine ⟨.code hcd, .IntV (cd (.FunctionType Ts1 U1) (.ClosureV ps b e)), ?_,
      appFun cd O R (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L) L.τ L.τs L.μ (L.ds R) L.fg (L.cg R) (L.argTyped R) (L.argsW cd O R (codesT O R.program cd) Ts) Ts (.FunctionType Ts1 U1),
      appGraph_app hT hnf, ?_⟩
    · let ⟨_, hB0, hb0⟩ := codesAt_cd (O := O) (cd := cd) (R := R) (L := L) (h := g0)
        (T := .FunctionType Ts1 U1) (by simp [Link.dTy, hgT0]) (.ClosureV ps b e)
      exact vk_code_of hB0 hb0
    rw [appFun_app_classN hO hTW hCC hjw
      (fun xs0 hvr0 hxs0 => csames_of_vks (ds := L.ds R) hK hC hS rfl hxs1 (args_of_argT hxs0)
        (fun T0 hT0 => argCase hgt (hTs T0 hT0))
        (args_tcvs (args_of_argT hxa)) hvr hvr0) hvr
      hxa
      (args_self (args_of_argT hxa)) ⟨hxs, _, rfl, hvr⟩ hv .fn fun _ hc => lowerR_clo hCC rfl hc]
    simp [lowerR, canonD, lowC, lowerIn, wrapTy, lowerT]
  have clsTo : ∀ Ts U s, T = .FunctionType Ts U → L.resTo R r g' U s = true →
      (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) =
        true →
      (∀ T ∈ Ts, L.argC R T = true ∨ fnArg L.fg T = true ∨
        fnArg (L.cg R) T = true) →
      L.ψ.find? (·.2 == g') = none → L.gt.lookup g' = none →
      Has (L.sig R).kinds (CodeTy O R L) k v ∧
        ∃ v', VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L) ∧ ∃ gg,
          appGraph cd O R L (codesT O R.program cd) (dataOf r) g' = some gg ∧ gg (.IntV j :: xs') = .Ok v' := by
    intro Ts U s hTU hU hS hTs hf0 hgt0
    rcases resTo_spec hU with ⟨hrc, hU⟩ | ⟨g0, Ts1, U1, hrc, rfl, -, hnf, hgT0⟩
    · exact cls Ts U hTU hrc hS hTs ⟨_, hU⟩
    · have hl : L.wr.lookup g' = some g0 := by simpa [Link.resCode, hf0, hgt0] using hrc
      exact clsC Ts Ts1 U1 g0 hTU hrc hgT0 hnf hS hTs (List.mem_append_right _
        (List.mem_map_of_mem (f := Prod.fst) (Inox.Lowered.mem_of_lookup hl)))
  rcases appTy_cases hT with ⟨x, hf, hx⟩ | ⟨hf0, x, T0, hf, hx, hres⟩ | ⟨hf0, hfr0, hgl⟩ |
    ⟨hf0, hfr0, hgt0, hwl⟩
  rotate_right
  · obtain ⟨Ts, U, hpT, hL, -⟩ := waCheck_spec (hwa _ (Inox.Lowered.mem_of_lookup hwl))
    obtain ⟨hS, hTs, hU⟩ := hL hna
    simp only at hpT
    subst hpT
    obtain ⟨s, hU⟩ := hU
    exact clsTo Ts U s rfl hU hS hTs hf0 hgt0
  rotate_right
  · obtain ⟨Ts, U, hpT, hL, -⟩ := gtCheck_spec (hgt _ (Inox.Lowered.mem_of_lookup hgl))
    obtain ⟨hS, hTs, hU⟩ := hL hna
    simp only at hpT
    subst hpT
    exact clsR Ts U rfl (by simp [Link.resCode, hf0, hgl]) hS (fun T h => (hTs T h).imp id .inl) hU
      (.inr ⟨_, Inox.Lowered.mem_of_lookup hgl, rfl⟩)
  · obtain ⟨Ts, U, hxT, hgT, -, -, -, hL⟩ :=
      appCheckL_spec (hψ _ (List.mem_of_find?_eq_some hf))
    obtain ⟨hS, hTs, -, hU⟩ := hL hna
    rw [hx] at hxT
    cases hxT
    cases hrc : L.resCode g' with
    | none =>
      exact clsR Ts U rfl hrc hS hTs (hU hrc)
        (.inl ⟨_, List.mem_of_find?_eq_some hf, by simp⟩)
    | some g0 =>
      obtain ⟨Tsc, Uc, -, -, -, -, -, -, -, hsig⟩ :=
        appCheck_spec (appCheckL_res (hψ _ (List.mem_of_find?_eq_some hf)) hrc)
      have hsig' := hsig.resolve_right fun h => by
        rw [hrc] at h; exact absurd h.2.1 (by simp)
      obtain ⟨-, -, -, -, hUc, -⟩ := hsig'
      have hl : L.ψr.lookup x = some g0 := by simpa [Link.resCode, hf] using hrc
      obtain ⟨Ts0, Ts1, U1, hxT', hgT0, hc1, -⟩ :=
        rappCheck_spec (hψr _ (Inox.Lowered.mem_of_lookup hl))
      rw [hx] at hxT'
      simp only [Option.some.injEq, Ty.FunctionType.injEq] at hxT'
      obtain ⟨rfl, rfl⟩ := hxT'
      exact clsC Ts Ts1 U1 g0 rfl hrc hgT0
        (rappCheck_fnRes (hψr _ (Inox.Lowered.mem_of_lookup hl)) hx) hS hTs
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr
          ⟨_, List.mem_of_find?_eq_some hf, by simp⟩)))
  · obtain ⟨Ts0, Ts1, U1, hxT, hgT0, hc1, hS, -, -, -, -, s0, -, -, hU, -⟩ :=
      rappCheck_spec (hψr _ (List.mem_of_find?_eq_some hf))
    rw [hgT0] at hT
    cases hT
    have hgt0 : L.gt.lookup g' = none := by
      cases hg0 : L.gt.lookup g' with
      | none => rfl
      | some T1 =>
        obtain ⟨-, -, -, -, -, -, hgψr, -⟩ := gtCheck_spec (hgt _ (Inox.Lowered.mem_of_lookup hg0))
        exact absurd (by simp) (hgψr _ (List.mem_of_find?_eq_some hf))
    exact clsTo Ts1 U1 _ rfl hU hS (fun T h => (hc1 T h).imp id .inr) hf0 hgt0

/-- `app_link_sem` for the applications of the evaluator of the proofs. -/
theorem app_link {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) (hCC : ClassCd O R.program cd) {r : TermSteps} {L : Link}
    {CT : DCodes} (hCT : CT = linkCT O cd R L)
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.μ = true)
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (hψr : ∀ p ∈ L.ψr, rappCheck R r L p.1 p.2 = true)
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true) (hwa : ∀ p ∈ L.wa, waCheck R r L p = true)
    (hK : ∀ c tps d tps' c', (L.sig R).ctors c tps = some c' →
      (L.sig R).ctors d tps' = some c' → c = d)
    (hDE : DataFo L.τ (L.ds R) (L.sig R).kinds) :
    ∀ g' ks k, (L.sig R).apps g' = some (ks, k) → ∀ w, CodeTy O R L g' w →
      ∀ j B, codesAt CT g' (codesT O R.program cd) j = some B → B w → ∀ xs xs',
        Has (L.sig R).kinds (CodeTy O R L) (.tuple ks)
        (.TupleV xs) → VKs (L.sig R).cmap (codesT O R.program cd) ks xs xs' CT → ∀ fuel v,
          fapply noGraph O R.program fuel w xs = .Ok v →
            Has (L.sig R).kinds (CodeTy O R L) k v ∧
            ∃ v', VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L) ∧ ∃ gg,
              appGraph cd O R L (codesT O R.program cd) (dataOf r) g' = some gg ∧
                gg (.IntV j :: xs') = .Ok v' :=
  fun g' ks k hk w hw j B hjC hbj xs xs' hxs hvr fuel v hv =>
    app_link_sem hO hTW hCC hCT hdm hψ hψr hgt hwa hK hDE g' ks k hk w hw j B hjC hbj xs xs' hxs hvr
      fuel v (Inox.Truth.fapply_sound_guarded hO hTW hv)

/-- The types of the function values whose applications call a function of the link are those of
functions of parameters whose values the link lowers. -/
theorem appTy_args {R : InputRead} {r : TermSteps} {L : Link}
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (hψr : ∀ p ∈ L.ψr, rappCheck R r L p.1 p.2 = true)
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true) (hwa : ∀ p ∈ L.wa, waCheck R r L p = true)
    {g : Id} {T : Ty} (hna : L.na.contains g = false) (hT : L.appTy R g = some T) :
    ∃ Ts U, T = .FunctionType Ts U ∧
      (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true ∧
      ∀ T ∈ Ts, L.argC R T = true ∨ fnArg L.fg T = true ∨
        fnArg (L.cg R) T = true := by
  rcases appTy_cases hT with ⟨x, hf, hx⟩ | ⟨hf0, x, T0, hf, hx, hres⟩ | ⟨hf0, hfr0, hgl⟩ |
    ⟨hf0, hfr0, -, hwl⟩
  · obtain ⟨Ts, U, hxT, hgT, -, -, -, hL⟩ :=
      appCheckL_spec (hψ _ (List.mem_of_find?_eq_some hf))
    obtain ⟨hS, hTs, -⟩ := hL hna
    rw [hx] at hxT
    cases hxT
    exact ⟨Ts, U, rfl, hS, hTs⟩
  · obtain ⟨Ts0, Ts1, U1, hxT, hgT0, hc1, hS, -⟩ :=
      rappCheck_spec (hψr _ (List.mem_of_find?_eq_some hf))
    rw [hgT0] at hT
    cases hT
    exact ⟨Ts1, U1, rfl, hS, fun T h => (hc1 T h).imp id .inr⟩
  · obtain ⟨Ts, U, hpT, hL, -⟩ := gtCheck_spec (hgt _ (Inox.Lowered.mem_of_lookup hgl))
    obtain ⟨hS, hTs, -⟩ := hL hna
    exact ⟨Ts, U, hpT, hS, fun T h => (hTs T h).imp id .inl⟩
  · obtain ⟨Ts, U, hpT, hL, -⟩ := waCheck_spec (hwa _ (Inox.Lowered.mem_of_lookup hwl))
    obtain ⟨hS, hTs, -⟩ := hL hna
    exact ⟨Ts, U, hpT, hS, hTs⟩

/-- An application of the closure of an interpretation to arguments that its parameters don't
bind gets stuck. -/
theorem fapply_interp_stuck {O : Oracle} {P : Program} {fuel : Int} {T : Ty} {ps : List Id}
    {b : Expr} {vs : List Value} (hpos : ¬ fuel ≤ 0) (hbs : bind_all ps vs = .Stuck) :
    fapply noGraph O P fuel (interpClosure T ps b) vs = .Stuck := by
  simp only [interpClosure]
  rw [fapplyA]
  simp only [hpos, dite_false, param_ids_interpParams, hbs]

omit [FunTyping] in
/-- A value of a kind that tells its type (`kindVTy`) is of that type. -/
theorem tcv_of_has {O : Oracle} {R : InputRead} {L : Link}
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true)
    {k : LK} {v : Value} (h : Has (L.sig R).kinds (CodeTy O R L) k v) :
    (∀ T, kindVTy R L k = some T → TCV O R.program (erase T) v) ∧
    ∀ ks, k = .tuple ks → ∃ vs, v = .TupleV vs ∧ ∀ Ts, kindVTysOf (L.appTy R) (fun s =>
      if plainField (L.plainSorts R) (L.ins R) (.ADTType (L.srt s) (L.instTargs R s)) then
          some (.ADTType (L.srt s) (L.instTargs R s)) else none) ks =
        some Ts → TCVL O R.program (erase_all Ts) vs := by
  have hfn : ∀ g v T, CodeTy O R L g v → L.appTy R g = some T → TCV O R.program (erase T) v := by
    intro g v T ⟨T', hT', hf, _⟩ hT
    rw [hT] at hT'
    cases hT'
    exact hf.2
  have h0 := h
  induction h with
  | tupleNil =>
    have hn : TCVL O R.program (erase_all []) [] := .nil
    refine ⟨fun T hT => ?_, fun ks hk => ?_⟩
    · simp only [kindVTy, kindVTyOf, kindVTysOf, Option.map_some, Option.some.injEq] at hT
      subst hT
      exact .tuple hn
    · cases hk
      exact ⟨[], rfl, fun Ts hTs => by
        simp only [kindVTysOf, Option.some.injEq] at hTs; subst hTs; exact hn⟩
  | @tupleCons k ks v vs hv hr ih1 ihr =>
    have hc : ∀ Ts, kindVTysOf (L.appTy R) (fun s =>
        if plainField (L.plainSorts R) (L.ins R) (.ADTType (L.srt s) (L.instTargs R s)) then
          some (.ADTType (L.srt s) (L.instTargs R s)) else none)
          (k :: ks) = some Ts → TCVL O R.program (erase_all Ts) (v :: vs) := by
      intro Ts hTs
      simp only [kindVTysOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hTs
      obtain ⟨T, hT, Us, hUs, rfl⟩ := hTs
      obtain ⟨vs', he, h2⟩ := (ihr hr).2 ks rfl
      cases he
      rw [erase_all_cons]
      exact .cons ((ih1 hv).1 T hT) (h2 Us hUs)
    refine ⟨fun T hT => ?_, fun ks' hk => ?_⟩
    · simp only [kindVTy, kindVTyOf, Option.map_eq_some_iff] at hT
      obtain ⟨Ts, hTs, rfl⟩ := hT
      exact .tuple (hc Ts hTs)
    · cases hk
      exact ⟨_, rfl, hc⟩
  | @data s c tps ks vs hc h ih =>
    refine ⟨fun T hT => ?_, fun _ h => by cases h⟩
    simp only [kindVTy, kindVTyOf] at hT
    split at hT
    · next hs =>
      cases hT
      obtain ⟨_, _, hnm, htps, -⟩ := link_kinds_inv hc
      have hs' : s ∈ L.plainSorts R := by
        simp only [plainField, Bool.and_eq_true, List.contains_iff_mem, Link.ins, ← htps, hnm] at hs
        exact hs.1.1
      exact (argL_tcv (P := R.program) (τ := []) (ds := {}) (fo := fun _ => false) richIn_none hS (by simp) _
        (by simpa only [plainField, argL, Bool.false_and, Bool.or_false] using hs)
        ((ofTy_of_has hS h0).1 s rfl hs')).1
    · cases hT
  | code hcd =>
    exact ⟨fun T hT => hfn _ _ T hcd hT, fun _ h => by cases h⟩
  | fn hcd =>
    exact ⟨fun T hT => hfn _ _ T hcd hT, fun _ h => by cases h⟩
  | bv hx | sbv hx =>
    refine ⟨fun T hT => ?_, fun _ h => by cases h⟩
    cases hT
    refine .base ?_
    simp [erase, baseV, value_in_range, hx, pow2_eq (Int.le_of_lt hx.1)]
  | str hx =>
    refine ⟨fun T hT => ?_, fun _ h => by cases h⟩
    cases hT
    exact .base (by simp [erase, baseV, value_in_range, valid_chars_of_bound hx])
  | @fp e s x hx hc =>
    refine ⟨fun T hT => ?_, fun _ h => by cases h⟩
    simp only [kindVTy, kindVTyOf] at hT
    split at hT
    · next hes =>
      cases hT
      have : (0 : Int) ≤ e + s := by omega
      exact .base (by simp [erase, baseV, value_in_range, fp_bits_ok, fp_format, hx, hc, hes, pow2_eq this])
    · cases hT
  | _ =>
    refine ⟨fun T hT => ?_, fun _ h => by cases h⟩
    first
    | (simp [kindVTy, kindVTyOf] at hT; done)
    | cases hT; exact .base (by simp_all [erase, baseV, value_in_range])

/-- The variables of `opCtx` have values. -/
theorem opCtx_bound {O : Oracle} {R : InputRead} {L : Link}
    {G : Graph} {P : Program} {C : Codes} {B : Int} {Γ : Id → Option (Expr × LK)}
    {vars : List Binding} {env' : Env} {CT : DCodes}
    (hE : EnvOk G O P (L.sig R).cmap C (L.sig R).kinds (CodeTy O R L) B Γ (.Env [] vars) env' CT)
    {Δ : Id → Option Ty} (hΔ : DeclV O R.program Δ vars) {e : Expr}
    (h : ∀ x ∈ fvE e, (ibVarTy (opCtx R L Γ Δ e) x).isSome = true) :
    CtxBound (opCtx R L Γ Δ e) vars e := by
  refine fun x hx => ⟨fun hs => ?_, fun _ => h x (fvE_sound _ hx)⟩
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨p, hp, rfl⟩ := ibVarTy_mem hT
  simp only [opCtx, List.mem_filterMap, Option.map_eq_some_iff] at hp
  obtain ⟨y, -, U, hU, rfl⟩ := hp
  cases hk : (Γ y).bind fun p => kindVTy R L p.2 with
  | none =>
    rw [hk] at hU
    obtain ⟨T, hT, -⟩ := Option.map_eq_some_iff.mp (show (Δ y).map erase = some U from hU)
    exact (hΔ y T hT).imp fun _ h => h.1
  | some V =>
    obtain ⟨⟨z, k⟩, hΓ, -⟩ := Option.bind_eq_some_iff.mp hk
    obtain ⟨u, hu, -⟩ := hE _ _ _ hΓ
    exact ⟨u, by simpa only [env_vars] using hu⟩

/-- The variables of an operand have values of `TCV` at the types of `opCtx`. -/
theorem opCtx_val {O : Oracle} {R : InputRead} {L : Link}
    {G : Graph} {P : Program} {C : Codes} {B : Int} {Γ : Id → Option (Expr × LK)}
    {vars : List Binding} {env' : Env} {CT : DCodes}
    (hE : EnvOk G O P (L.sig R).cmap C (L.sig R).kinds (CodeTy O R L) B Γ (.Env [] vars) env' CT)
    {Δ : Id → Option Ty} (hΔ : DeclV O R.program Δ vars) (e : Expr) :
    CtxV O R.program (opCtx R L Γ Δ e) vars := by
  intro x T a hx ha
  have hm : (x, T) ∈ opCtx R L Γ Δ e := by
    revert hx
    generalize opCtx R L Γ Δ e = l
    intro hx
    induction l with
    | nil => simp [ibVarTy] at hx
    | cons p l ih =>
      obtain ⟨y, U⟩ := p
      simp only [ibVarTy] at hx
      split at hx
      · next hxy => cases hx; subst hxy; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hx)
  simp only [opCtx, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq] at hm
  obtain ⟨y, -, U, hU, rfl, rfl⟩ := hm
  cases hk : (Γ y).bind fun p => kindVTy R L p.2 with
  | none =>
    rw [hk] at hU
    obtain ⟨T, hT, rfl⟩ := Option.map_eq_some_iff.mp (show (Δ y).map erase = some U from hU)
    rw [erase_erase]
    obtain ⟨u, hu, ht⟩ := hΔ y T hT
    rw [ha] at hu
    cases hu
    exact ht
  | some V =>
    rw [hk] at hU
    obtain rfl : V = U := Option.some.inj hU
    obtain ⟨⟨z, k⟩, hΓ, hU⟩ := Option.bind_eq_some_iff.mp hk
    obtain ⟨u, hu, hH, -⟩ := hE _ _ _ hΓ
    simp only [env_vars] at hu
    rw [ha] at hu
    cases hu
    exact (tcv_of_has (plainSorts_ok L R) hH).1 _ hU

omit [FunTyping] in
/-- The closures that are values of an expression of `closShape` are those of its variables. -/
theorem closShape_clo {G : Graph} {O : Oracle} {P : Program} {A : Asm} {env' : Env} {ok : Id → Bool}
    {Q : Value → Prop} (hok : ∀ y v, ok y = true → lookup_var (env_vars env') y = .Ok v → Q v) :
    ∀ {e : Expr} {m : Int} {v : Value}, closShape ok e = true → fevalA A G O P m env' e = .Ok v →
      Q v := by
  intro e
  induction e using closShape.induct with
  | case1 y => intro m v h hv; rw [fevalA] at hv; exact hok y v h hv
  | case2 c a b iha ihb =>
    intro m v h hv
    simp only [closShape, Bool.and_eq_true] at h
    rw [fevalA] at hv
    split at hv
    · split at hv
      · exact iha h.1 hv
      · exact ihb h.2 hv
    · cases hv
    · cases hv
  | case3 p a iha =>
    intro m v h hv
    simp only [closShape] at h
    rw [fevalA] at hv
    split at hv
    · split at hv
      · exact iha h hv
      · cases hv
    · cases hv
    · cases hv
  | case4 e h1 h2 h3 => intro m v h; simp [closShape] at h

/-- The code of the closure of the type of the dispatcher `g`, at the kind of its codes, is the code
of its class at that type, where the query quantifies over no function values of the type. -/
theorem code_chain {O : Oracle} {R : InputRead} {L : Link} {g : Id} {k : LK}
    (hg : kindTy R L k = L.dTy R g) (hq : L.qfTy (erase (kindTy R L k)) = false) {ps : List Param} {b : Expr} {e : Env} {j : Int}
    (hr : CodeR (codesAt (linkCT O (linkCd O R.program) R L) g (codesT O R.program (linkCd O R.program)))
      (.ClosureV ps b e) (.IntV j)) :
    j = chainCodeT O R.program (erase (kindTy R L k)) (.ClosureV ps b e) := by
  cases hr with
  | mk hj hb =>
    obtain ⟨T, hT, rfl⟩ := linkCT_ct_cd (codesAt_inv hj hb).2 (hg ▸ hq)
    rw [hg, ← hT]
    rfl

/-- A function value of the type of the dispatcher `g`, a type of `extTy`, is related by `RelK` to
what it is lowered to at the kind of the codes of `g`. -/
theorem relK_of_vk {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hEC : O.ExtCoherent) {L : Link} {g : Id} {v v' : Value}
    (hext : extTy R.program (erase (kindTy R L (.code g))) = true)
    (hq : L.qfTy (erase (kindTy R L (.code g))) = false)
    (hfp : FunPlain O R (kindTy R L (.code g)) v)
    (hvk : VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) (.code g) v v'
      (linkCT O (linkCd O R.program) R L)) :
    RelK O R.program (kindTy R L) (.code g) v v' := by
  refine ⟨?_, (relK_of_funPlain (L := L) (k := .code g) hO hTW hEC rfl hext hfp).2⟩
  obtain ⟨ps, b, e, rfl⟩ := funPlain_closure hfp
  obtain ⟨_, _, _, j, _, -, rfl, -⟩ := vk_code_clo hvk
  rw [← code_chain (k := .code g) (by simp [kindTy, Link.dTy]) hq hvk]
  rfl

/-- How the link relates the operands of extensional equalities that aren't function values to
their values in the query: as the ordinary lowering, at a kind and a type of `xOk`. -/
def XRel (O : Oracle) (R : InputRead) (L : Link) (k : LK) (v v' : Value) : Prop :=
  ∃ U, xTy R L k = some U ∧ xOk R L k (erase U) = true ∧ TCV O R.program (erase U) v ∧
    Has (L.sig R).kinds (CodeTy O R L) k v ∧
    VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k v v' (linkCT O (linkCd O R.program) R L)

/-- Function values of a type of `xFn` are extensionally equal exactly when their codes are equal. -/
theorem xFn_ext {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hEC : O.ExtCoherent) (hE : IsExt R.program) {L : Link} {g : Id} {U : Ty} {v w v' w' : Value}
    (hg : xFn R L g U = true) (tv : TCV O R.program U v) (tw : TCV O R.program U w)
    (rv : VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) (.code g) v v'
      (linkCT O (linkCd O R.program) R L))
    (rw' : VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) (.code g) w w'
      (linkCT O (linkCd O R.program) R L)) :
    ∃ i j : Int, v' = .IntV i ∧ w' = .IntV j ∧ (O.ext_equal R.program v w = true ↔ i = j) := by
  simp only [xFn, Bool.and_eq_true] at hg
  obtain ⟨⟨⟨harr, hext⟩, hq⟩, hT⟩ := hg
  replace hq : L.qfTy (erase (kindTy R L (.code g))) = false := by simpa using hq
  obtain rfl := Inox.Lowered.tyEq_eq _ _ _ hT
  have h1 := relK_of_vk hO hTW hEC hext hq ⟨harr, tv⟩ rv
  have h2 := relK_of_vk hO hTW hEC hext hq ⟨harr, tw⟩ rw'
  obtain ⟨-, i, rfl⟩ := relK_code_closure h1
  obtain ⟨-, j, rfl⟩ := relK_code_closure h2
  exact ⟨i, j, rfl, rfl, relK_code_eq hO hTW hEC hE h1 h2⟩

/-- Values related by `XRel` are extensionally equal exactly when their values in the query are
equal. -/
theorem extX_link {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hEC : O.ExtCoherent) (hE : IsExt R.program) {L : Link} {Pq : Program}
    (hC : Ctors R.program Pq (L.sig R)) : ExtX O R.program Pq (XRel O R L) := by
  rintro k v w v' w' m ⟨U, hU, hx, tv, hv, rv⟩ ⟨U', hU', -, tw, hw, rw'⟩
  rw [hU] at hU'
  cases hU'
  exact xk_ext hO hEC (E := (L.sig R).eqSorts) hC.eqKinds.1 (fun _ _ _ h => xDt_ok h)
      (fun c d tps tps' c' => hC.ctorInj c tps d tps' c') hC.noEq
    (fun k hk => eq_kept (K := (L.sig R).cmap) hO hC.ctorInj hC.eqKinds (ElCtors.cl hC.eqKinds) hC.eqSrc hC.noEq hk)
    (fun _ _ _ _ _ _ => xFn_ext hO hTW hEC hE) _ k _ v w v' w' m (Nat.lt_succ_self _) hx tv tw hv hw rv rw'

/-- The query finds what values are lowered to in what sets of them are lowered to where they are
extensionally equal to an element, and the inclusions of these sets alike. -/
theorem extS_link {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hEC : O.ExtCoherent) (hE : IsExt R.program) {L : Link} {Pq : Program}
    (hC : Ctors R.program Pq (L.sig R)) :
    ExtS O R.program Pq (RelO O R.program (kindTy R L) (XRel O R L)) := by
  have hEq : ∀ k, eqLK (L.sig R).eqSorts (L.sig R).eqSorts k = true → ∀ {m : Int}
      {a a' b b' : Value} {r : Bool}, VH (L.sig R).kinds (CodeTy O R L) (L.sig R).cmap
        (codesT O R.program (linkCd O R.program)) k a a' (linkCT O (linkCd O R.program) R L) →
      VH (L.sig R).kinds (CodeTy O R L) (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k b b'
        (linkCT O (linkCd O R.program) R L) → O.value_eq R.program m a b = .Ok r →
      O.value_eq Pq m a' b' = .Ok r := fun k hk =>
    eq_kept (K := (L.sig R).cmap) hO hC.ctorInj hC.eqKinds (ElCtors.cl hC.eqKinds) hC.eqSrc hC.noEq hk
  -- a set of an operand, its elements, and what they are lowered to
  have hset : ∀ {k : LK} {A : Ty} {xs : List Value} {s' : Value},
      RelO O R.program (kindTy R L) (XRel O R L) (.mset none k) (.SetV A xs) s' →
      ∃ U A' xs', xTy R L k = some U ∧ s' = .SetV A' xs' ∧
        xOk R L (.mset none k) (.SetType (erase U)) = true ∧
        (∀ x ∈ xs, TCV O R.program (erase U) x ∧ Has (L.sig R).kinds (CodeTy O R L) k x) ∧
        Pm (fun x x' => VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k x x'
          (linkCT O (linkCd O R.program) R L)) xs xs' := by
    intro k A xs s' h
    obtain ⟨U0, hU, hx, tv, hv, rv⟩ := relO_x h rfl
    simp only [xTy, xTyOf, Option.map_eq_some_iff] at hU
    obtain ⟨U, hU, rfl⟩ := hU
    simp only [erase] at hx tv
    obtain ⟨_, _, he, tx, -⟩ := tcv_set tv
    cases he
    cases s' <;> simp only [VK] at rv
    cases hv with
    | mset hv _ _ => exact ⟨U, _, _, hU, rfl, hx, fun x hm => ⟨tx x hm, hv x hm⟩, rv⟩
  have hel : ∀ {k : LK} {U : Ty} {v w v' w' : Value} {m : Int},
      xOk R L (.mset none k) (.SetType (erase U)) = true →
      TCV O R.program (erase U) v → TCV O R.program (erase U) w →
      Has (L.sig R).kinds (CodeTy O R L) k v → Has (L.sig R).kinds (CodeTy O R L) k w →
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k v v' (linkCT O (linkCd O R.program) R L) →
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k w w' (linkCT O (linkCd O R.program) R L) →
      O.value_eq Pq m w' v' = .Ok (O.ext_equal R.program v w) := fun hx tv tw hv hw rv rw' =>
    (xk_ext_elem hO hEC hC.eqKinds.1 (fun _ _ _ h => xDt_ok h)
      (fun c d tps tps' c' => hC.ctorInj c tps d tps' c') hC.noEq hEq
      (fun g U v w v' w' => xFn_ext hO hTW hEC hE) hx tv tw hv hw rv rw').2.1
  constructor
  · intro k v v' A ys s' m hv hs
    obtain ⟨U, A', ys', hU, rfl, hx, hys, hy⟩ := hset hs
    refine ⟨A', ys', rfl, contains_ext hO hy fun y hym y' ry => ?_⟩
    obtain ⟨ty, hy'⟩ := hys y hym
    rcases hv with ⟨hk, hv⟩ | ⟨hk, U', hU', -, tv, hv, rv⟩
    · -- a function value, by the codes of its type
      cases k <;> simp only [fnKind, Bool.false_eq_true] at hk
      case fn => simp [xOk, xk, eqLK, clK] at hx
      case code g =>
        have hcl : contains_function y = true := by
          obtain ⟨_, _, _, _, _, rfl, -⟩ := vk_code_clo ry; rfl
        have hg : xFn R L g (erase U) = true := by
          simp only [xOk, xk, Bool.or_eq_true, Bool.and_eq_true] at hx
          refine hx.resolve_right fun h => ?_
          have := fo_no_closure (cs := R.ctors) (ss := R.sorts) (T := erase U)
            (by simpa only [foTy] using h.2) (tr_valTy (tcv_tr ty))
          rw [this] at hcl; cases hcl
        simp only [xFn, Bool.and_eq_true] at hg
        obtain ⟨⟨⟨harr, hext⟩, hqf⟩, hT⟩ := hg
        have hT := Inox.Lowered.tyEq_eq _ _ _ hT
        have h2 := relK_of_vk hO hTW hEC hext (by simpa using hqf) ⟨harr, hT ▸ ty⟩ ry
        obtain ⟨-, i, rfl⟩ := relK_code_closure hv
        obtain ⟨-, j, rfl⟩ := relK_code_closure h2
        have := relK_code_eq hO hTW hEC hE hv h2
        rw [hO.value_eq]
        simp only [Result.Ok.injEq, Value.IntV.injEq]
        rw [Bool.eq_iff_iff, decide_eq_true_eq]
        exact eq_comm.trans this.symm
    · rw [hU] at hU'; cases hU'
      exact hel hx tv ty hv hy' rv ry
  · intro k A xs s' B ys t' m h1 h2
    obtain ⟨U, A', xs', hU, rfl, hx, hxs, hx'⟩ := hset h1
    obtain ⟨U', B', ys', hU', rfl, -, hys, hy'⟩ := hset h2
    rw [hU] at hU'; cases hU'
    exact ⟨A', xs', B', ys', rfl, rfl, subset_ext hO hx' hy' fun x hxm y hym x' y' rx ry =>
      hel hx (hxs x hxm).1 (hys y hym).1 (hxs x hxm).2 (hys y hym).2 rx ry⟩

/-- The value of an expression of `opTyped` is of the type, and its closures are type checked. -/
theorem opTyped_tcv {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {L : Link} {G : Graph} {P : Program} {C : Codes} {B : Int} {Γ : Id → Option (Expr × LK)}
    {vars : List Binding} {env' : Env} {CT : DCodes}
    (hE : EnvOk G O P (L.sig R).cmap C (L.sig R).kinds (CodeTy O R L) B Γ (.Env [] vars) env' CT)
    {Δ : Id → Option Ty} (hΔ : DeclV O R.program Δ vars)
    {a : Expr} {U : Ty} (h : opTyped R L Γ Δ a U = true) {f : Int} {v : Value}
    (hv : feval noGraph O R.program f (.Env [] vars) a = .Ok v) : TCV O R.program (erase U) v := by
  simp only [opTyped, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hfv, h⟩ := h
  split at h
  · next T hT =>
    have := (ebeq_iff_r (erase_erase _)).mp h
    have hv' := Inox.Truth.feval_sound_guarded hO hTW hv
    rw [← Inox.Semantics.eval_with_answer] at hv'
    have := eval_with_tcv hO O.answer (gtOk_of_instances_ok (lamGt_ok R a)) hT
      (opCtx_val hE hΔ a) (opCtx_bound hE hΔ hfv) (tys := []) tyAgree_nil hv'
    simp_all [erase_erase]
  · cases h

/-- The operands of `fkE` have, in the query, the values that `RelO` relates to their values: the
codes of function values at the type of their kind, and at the other kinds the values that they are
lowered to (`XRel`). The closures of the query that `fnVarOk` names have the parameters `fnParams`
(`hCan`), and the ordinary lowering is sound (`hLow`). -/
theorem fkE_rel {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hEC : O.ExtCoherent) {L : Link} {all : Bool} {D : List Data} {Sq : List Sig}
    {Γt : List (Id × Ty)} {G : Graph} {Pq : Program} {B : Int} {Γ : Id → Option (Expr × LK)}
    {vars : List Binding} {env' : Env}
    (hCan : ∀ y v, fnVarOk R L Γt y = true → lookup_var (env_vars env') y = .Ok v →
      ∀ h ps j, v = mkClo h ps j → ps = fnParams ps.length)
    (hσ : ∀ e' m v, 1 ≤ m → feval G O Pq m env' (lamSubW L all e') = .Ok v →
      feval G O Pq m env' e' = .Ok v)
    {a a' : Expr} {k : LK} {f : Int}
    (hLow : ∀ v, feval noGraph O R.program f (.Env [] vars) a = .Ok v →
      lowersCheck (L.sig R) 1000 Γ a (lamSubW L all a') k = true →
      Has (L.sig R).kinds (CodeTy O R L) k v ∧ ∃ v',
        VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k v v' (linkCT O (linkCd O R.program) R L) ∧
        ∃ B' : Int, ∀ m, B' ≤ m → feval G O Pq m env' (lamSubW L all a') = .Ok v')
    (hE : EnvOk G O Pq (L.sig R).cmap (codesT O R.program (linkCd O R.program)) (L.sig R).kinds (CodeTy O R L) B Γ
      (.Env [] vars) env' (linkCT O (linkCd O R.program) R L))
    {Δ : Id → Option Ty} (hΔ : DeclV O R.program Δ vars)
    (hk : fkE (L.sig R) R L all D Sq Γt Γ Δ a a' k = true) {v : Value}
    (hv : feval noGraph O R.program f (.Env [] vars) a = .Ok v) :
    ∃ v', RelO O R.program (kindTy R L) (XRel O R L) k v v' ∧
      ∃ N, ∀ m, N ≤ m → feval G O Pq m env' a' = .Ok v' := by
  simp only [fkE, Bool.and_eq_true] at hk
  obtain ⟨hk, hlc⟩ := hk
  obtain ⟨hh, v', hvk, B', hB'⟩ := hLow v hv hlc
  have hev : ∀ m, max B' 1 ≤ m → feval G O Pq m env' a' = .Ok v' := fun m hm =>
    hσ _ _ _ (le_trans (le_max_right _ _) hm) (hB' m (le_trans (le_max_left _ _) hm))
  refine ⟨v', ?_, _, hev⟩
  split at hk
  · next g n =>
    simp only [Bool.and_eq_true, fkE.fnTyOk] at hk
    obtain ⟨⟨-, hsh⟩, ⟨⟨harr, hext⟩, hqf⟩, hty⟩ := hk
    have hfp : FunPlain O R (kindTy R L (.fn g n)) v := ⟨harr, opTyped_tcv hO hTW hE hΔ hty hv⟩
    refine .inl ⟨rfl, ?_, (relK_of_funPlain (L := L) (k := .fn g n) hO hTW hEC rfl hext hfp).2⟩
    obtain ⟨ps, b, e, rfl⟩ := funPlain_closure hfp
    obtain ⟨j, qs, hr, rfl, hnd, hlen⟩ := hvk
    have hq : qs = fnParams qs.length :=
      closShape_clo (G := G) (Q := fun v => ∀ h ps j, v = mkClo h ps j → ps = fnParams ps.length)
        hCan hsh (hev _ (le_refl _)) g qs j rfl
    rw [← code_chain (k := .fn g n) (by simp [kindTy, Link.dTy]) (by simpa using hqf) hr]
    have : qs.length = n := by rw [← hlen, Inox.Simplified.param_ids_length]
    rw [hq, this]
    rfl
  · next g =>
    simp only [Bool.and_eq_true, fkE.fnTyOk] at hk
    exact .inl ⟨rfl, relK_of_vk hO hTW hEC hk.1.1.2 (by simpa using hk.1.2) ⟨hk.1.1.1, opTyped_tcv hO hTW hE hΔ hk.2 hv⟩ hvk⟩
  · next h1 h2 =>
    simp only [Bool.and_eq_true, Option.any_eq_true] at hk
    obtain ⟨-, U, hU, hx, hty⟩ := hk
    refine .inr ⟨?_, U, hU, hx, opTyped_tcv hO hTW hE hΔ hty hv, hh, hvk⟩
    cases k <;> first | rfl | exact absurd rfl (h1 _ _) | exact absurd rfl (h2 _)

/-- Where the function that the applications of the function values of a code call has a value of
the code and of the lowerings of arguments, the application has one: it is of one class with that
of the value that the function reads. -/
theorem app_link_ex {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hCC : ClassCd O R.program cd) (hTW : O.TypingWF R.program) {r : TermSteps} {L : Link}
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (hψr : ∀ p ∈ L.ψr, rappCheck R r L p.1 p.2 = true)
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true) (hwa : ∀ p ∈ L.wa, waCheck R r L p = true)
    (hK : ∀ c tps d tps' c', (L.sig R).ctors c tps = some c' →
      (L.sig R).ctors d tps' = some c' → c = d)
    {g : Id} {ks : List LK} {k : LK} (hk : (L.sig R).apps g = some (ks, k)) {w : Value}
    (hw : CodeTy O R L g w) {j : Int} {B : Value → Prop}
    (hjC : codesAt (linkCT O cd R L) g (codesT O R.program cd) j = some B) (hbj : B w) {xs xs' : List Value}
    (hxs : Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV xs))
    (hvr : VKs (L.sig R).cmap (codesT O R.program cd) ks xs xs' (linkCT O cd R L)) :
    ∃ gg, appGraph cd O R L (codesT O R.program cd) (dataOf r) g = some gg ∧
      (∀ ys ys', canonDs ys = canonDs ys' → gg ys = gg ys') ∧
      (∀ q, gg (.IntV j :: xs') = .Ok q → ∃ n v, apply O R.program true n w xs = .Ok v) ∧
      ((∀ n v, apply O R.program true n w xs ≠ .Ok v) → gg (.IntV j :: xs') = .Stuck) := by
  obtain ⟨T, hT, hwP, -⟩ := hw
  obtain ⟨hna, hk'⟩ := sig_apps_inv hk
  obtain ⟨Ts, U, rfl, hS, hTs⟩ := appTy_args hψ hψr hgt hwa hna hT
  have hks : ks = Ts.map (paramKind L.τ (L.ds R) L.fg (L.cg R)) := by
    simp only [hT, Option.bind_some, funKinds, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hk'
    exact hk'.1.symm
  subst hks
  suffices h : ∀ q, appFun cd O R (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L) L.τ L.τs
      L.μ (L.ds R) L.fg (L.cg R) (L.argTyped R) (L.argsW cd O R (codesT O R.program cd) Ts) Ts U
      (.IntV j :: xs') = .Ok q → ∃ n v, apply O R.program true n w xs = .Ok v from
    ⟨_, by simp only [appGraph, hT]; rfl, fun _ _ h => wrapF_congr (appFun_congr_canonD argsRel_argsW h),
      fun q hq => (wrapF_ok hq).elim h,
      fun hn => wrapF_stuck (appFun_stuck fun q hq => (h q hq).elim fun n h => h.elim (hn n))⟩
  intro q hq
  obtain ⟨hC, -⟩ := hCC
  obtain ⟨w0, r0, xs0, hb0, hvr0, hxs0, ⟨n0, ha0⟩, -⟩ := appFun_okA hq
  have hcl := cloSorts_spec hψ (cloSorts_ok L R)
  have hxa := args_of_has_fn hS hcl hgt hTs hxs
  have hargs := csames_of_vks (ds := L.ds R) hK hC hS rfl hxa.1 (args_of_argT hxs0)
    (fun T0 hT0 => argCase hgt (hTs T0 hT0)) (args_tcvs (args_of_argT hxa.2)) hvr hvr0
  -- the two function values are of one class
  have hf := hb0.csame hC
    ⟨by simpa only [Link.dTy, hT, Option.getD_some] using codeOf_codesAt hjC hbj, hwP.2⟩
  simp only [erase] at hf
  obtain ⟨m, b, hb, -⟩ := csame_apply hO hTW hf hargs ha0
  exact ⟨m, b, hb⟩

/-- Under partial functions, the applications of the graph of the link get stuck where the
function values that they answer do (`app_link_ex`). -/
theorem app_link_stuck {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hCC : ClassCd O R.program cd) {r : TermSteps} {L : Link}
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (hψr : ∀ p ∈ L.ψr, rappCheck R r L p.1 p.2 = true)
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true) (hwa : ∀ p ∈ L.wa, waCheck R r L p = true)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' →
      (L.sig R).cmap d tps' = some c' → c = d) :
    ∀ g' ks k, (L.sig R).apps g' = some (ks, k) → ∀ w, CodeTy O R L g' w → ∀ j B,
      codesAt (linkCT O cd R L) g' (codesT O R.program cd) j = some B → B w → ∀ xs xs',
        Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV xs) →
        VKs (L.sig R).cmap (codesT O R.program cd) ks xs xs' (linkCT O cd R L) → ∀ fuel,
          fapply noGraph O R.program fuel w xs = .Stuck →
            ∃ gg, appGraph cd O R L (codesT O R.program cd) (dataOf r) g' = some gg ∧
              gg (.IntV j :: xs') = .Stuck := by
  intro g' ks k hk w hcw j B hjC hbj xs xs' hxs hvr fuel hst
  obtain ⟨gg, hgg, -, -, hs⟩ := app_link_ex hO hCC hTW hψ hψr hgt hwa hK hk hcw hjC hbj hxs hvr
  exact ⟨gg, hgg, hs (Inox.Truth.fapply_stuck_no_apply hO hTW hst)⟩

/-- The applications of the code of an interpretation that there isn't (`stuckV`) get stuck. -/
theorem appGraph_stuckV {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hC : ClassCodes O R.program cd) {L : Link} {C : Codes} {D : List Data} {g : Id} {Ts : List Ty}
    {U T : Ty} (hT : L.appTy R g = some (.FunctionType Ts U)) (he : erase T = erase (L.dTy R g))
    (xs : List Value) : ∃ gg, appGraph cd O R L C D g = some gg ∧
      gg (.IntV (cd T (stuckV (compSorts R.ctors R.sorts) (erase T))) :: xs) = .Stuck := by
  refine ⟨_, by simp only [appGraph, hT]; rfl, wrapF_stuck (appFun_stuck fun q hq => ?_)⟩
  obtain ⟨w, r, xs0, hw, -, -, ⟨n, ha⟩, -, -, hS, -⟩ := appFun_okA hq
  exact typedCodeOf_stuckV hO hTW hC (by rw [he, Link.dTy, hT, Option.getD_some])
    (by simp only [erase]; rfl) hw (trl_of_forall hS) n r ha

/-- What the graph `G` answers of the applications of function values that the functions of `S.apps`
are called for: where it has a value of the code of a function value and of the lowerings of
arguments, the application has one in the program of the input, and the graph's is its lowering. -/
def AppsTruth (G : Graph) (O : Oracle) (Ps : Program) (C : Codes) (Cd : Id → Value → Prop)
    (S : LSig) (CT : DCodes) : Prop :=
  ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
    ∀ j B, codesAt CT g C j = some B → B w → ∀ xs xs', Has S.kinds Cd (.tuple ks) (.TupleV xs) →
      VKs S.cmap C ks xs xs' CT → ∃ gg, G g = some gg ∧
        (∀ ys ys', canonDs ys = canonDs ys' → gg ys = gg ys') ∧
        ∀ q, gg (.IntV j :: xs') = .Ok q →
          ∃ n v, apply O Ps true n w xs = .Ok v ∧ VK S.cmap C k v q CT

/-- The graph of the link answers the applications of function values so. -/
theorem appsTruth_link {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) (hCC : ClassCd O R.program cd) {r : TermSteps} {L : Link}
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.μ = true)
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (hψr : ∀ p ∈ L.ψr, rappCheck R r L p.1 p.2 = true)
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true) (hwa : ∀ p ∈ L.wa, waCheck R r L p = true)
    (hK : ∀ c tps d tps' c', (L.sig R).ctors c tps = some c' →
      (L.sig R).ctors d tps' = some c' → c = d)
    (hDE : DataFo L.τ (L.ds R) (L.sig R).kinds) :
    AppsTruth (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (codesT O R.program cd) (CodeTy O R L)
      (L.sig R) (linkCT O cd R L) := by
  intro g ks k hk w hw j B hj hb xs xs' hxs hvr
  obtain ⟨gg, hgg, hcong, hex, -⟩ :=
    app_link_ex hO hCC hTW hψ hψr hgt hwa hK hk hw hj hb hxs hvr
  refine ⟨gg, hgg, hcong, fun q hq => ?_⟩
  obtain ⟨n, v, hv⟩ := hex q hq
  obtain ⟨-, v', hv', gg', hgg', hq'⟩ :=
    app_link_sem hO hTW hCC rfl hdm hψ hψr hgt hwa hK hDE g ks k hk w hw j B hj hb xs xs' hxs hvr n v hv
  rw [hgg] at hgg'
  cases hgg'
  rw [hq] at hq'
  cases hq'
  exact ⟨n, v, hv, hv'⟩

/-- What the graph `G` answers of the constants of the uninterpreted functions of the link: the code
of the interpretation, a function value of the type of the function at its type arguments, whose
results, under total functions, are of the type of the result whatever the refinements of the
parameters (`ResultsRefined`); or, where the function has type arguments that it isn't interpreted
at, a code whose applications have no value. -/
def CodesTruth (G : Graph) (O : Oracle) (R : InputRead) (L : Link) (C : Codes) (CT : DCodes) :
    Prop :=
  ∀ f c g, (f, c) ∈ L.υ → L.ψ.lookup f = some g →
    ∀ f' tps T, R.unintTys.find? (·.1 == L.fn f) = some (f', tps, T) →
      ∃ gc j, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        ((∃ w B, CodeTy O R L g w ∧ codesAt CT g C j = some B ∧ B w ∧
            O.has_type R.program (.Env [] []) w
              (tyAt (tps.zip ((L.θs.lookup f).getD [])) T) = true ∧
            (R.total = true → ∀ ks k, (L.sig R).apps g = some (ks, k) → ∀ vs,
              Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) → ∀ n r,
                apply O R.program true n w vs = .Ok r →
                  ResultAt O R (tyAt (tps.zip ((L.θs.lookup f).getD [])) T) vs r)) ∨
          L.θs.lookup f ≠ none ∧ ∀ xs, ∃ gg, G g = some gg ∧ gg (.IntV j :: xs) = .Stuck)

/-- Arguments of the types of the parameters of the plain type of `T` are arguments of the types of
those of `T`. -/
theorem argOfs_plainTy {O : Oracle} {R : InputRead} {T U : Ty} {Ts : List Ty} {xs : List Value}
    (hT : isFnTy T = true) (h : plainTy T = .FunctionType Ts U)
    (hx : List.Forall₂ (ArgOf O R) xs Ts) : List.Forall₂ (ArgOf O R) xs (paramTys T) := by
  cases T <;> simp only [plainTy, reduceCtorEq, Ty.FunctionType.injEq] at h
  all_goals
    obtain ⟨rfl, -⟩ := h
    simp only [paramTys]
    split at hx
    · exact hx
    · exact argOfs_of_base hx

/-- The graph of the link answers the constants of the uninterpreted functions so. -/
theorem codesTruth_link {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) (hCC : ClassCd O R.program cd) {r : TermSteps} {L : Link}
    (hit : R.InterpsTyped O) (hυ : unintsCheck R r L = true)
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true) (hwa : ∀ p ∈ L.wa, waCheck R r L p = true) :
    CodesTruth (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R L (codesT O R.program cd) (linkCT O cd R L) := by
  intro f c g hm hg f' tps T hfd
  obtain ⟨⟨f1, tps1, T1, hfd1, htp0, htpθ, htot⟩, hvn, -⟩ := (unintsCheck_spec hυ).2 _ _ hm
  rw [hfd] at hfd1
  cases hfd1
  have hfm := List.mem_of_find?_eq_some hfd
  have hff : f' = L.fn f := by simpa using List.find?_some hfd
  subst hff
  have hgc := unint_graphAt (cd := cd) (O := O) hυ hwa hm
  obtain ⟨Ts, U, hxT, hgT, -, -, -, hL⟩ := appCheckL_spec (hψ _ (Inox.Lowered.mem_of_lookup hg))
  generalize hθ : (L.θs.lookup f).getD [] = θ at hgc htot ⊢
  have hlen : tps.length = θ.length ∧ L.xTy R f = some (plainTy (tyAt (tps.zip θ) T)) := by
    rcases hθs : L.θs.lookup f with _ | θ'
    · rw [hθs, Option.getD_none] at hθ
      subst hθ
      obtain ⟨rfl, hfn⟩ := htp0 hθs
      rw [hfn] at hfd
      exact ⟨rfl, by rw [xTy_fv (fvTy_unint hvn hfd)]; simp [tyAt_nil]⟩
    · rw [hθs, Option.getD_some] at hθ
      subst hθ
      obtain ⟨hl, hnv, hnf⟩ := htpθ θ' hθs
      exact ⟨hl.symm, by simp [Link.xTy, hnv, hnf, Link.unintAtTy, hθs, hfd]⟩
  have hty : R.unintTy (L.fn f) = T := by simp [InputRead.unintTy, hfd]
  have htps : R.unintTparams (L.fn f) = tps := by simp [InputRead.unintTparams, hfd]
  rw [hlen.2] at hxT
  have hpT := Option.some.inj hxT
  have happ : L.appTy R g = some (plainTy (tyAt (tps.zip θ) T)) := hgT.trans hxT.symm
  have hiT : interpTy R (L.fn f) θ = tyAt (tps.zip θ) T := by rw [interpTy, htps, hty]
  have hdT : erase (interpTy R (L.fn f) θ) = erase (L.dTy R g) := by
    rw [Link.dTy, happ, Option.getD_some, erase_plainTy, hiT]
  have hfn : isFnTy (tyAt (tps.zip θ) T) = true := by rw [← isFnTy_plainTy, hpT]; rfl
  refine ⟨_, _, hgc, rfl, ?_⟩
  have hun (hw : interpAt R (L.fn f) θ = stuckV (compSorts R.ctors R.sorts) (erase (interpTy R (L.fn f) θ))) (xs : List Value) :
      ∃ gg, appGraph cd O R L (codesT O R.program cd) (dataOf r) g = some gg ∧
        gg (.IntV (cd (interpTy R (L.fn f) θ) (interpAt R (L.fn f) θ)) :: xs) = .Stuck := by
    rw [hw]
    exact appGraph_stuckV hO hTW hCC.1 hgT hdT xs
  have hne (hw : ∀ i, lookup_interpretation R.interps (L.fn f) θ ≠ .Ok i) : L.θs.lookup f ≠ none := by
    intro hθs
    rw [hθs, Option.getD_none] at hθ
    subst hθ
    obtain ⟨rfl, -⟩ := htp0 hθs
    obtain ⟨ps0, b0, hmi0⟩ := hit.1 (L.fn f) _ hfm
    obtain ⟨i0, hl⟩ := lookup_interpretation_some hmi0
    exact hw _ hl
  cases hl : lookup_interpretation R.interps (L.fn f) θ with
  | Stuck => exact .inr ⟨hne (by simp [hl]), hun (by simp only [interpAt, hl, interpTy])⟩
  | OutOfFuel => exact .inr ⟨hne (by simp [hl]), hun (by simp only [interpAt, hl, interpTy])⟩
  | Ok i =>
    obtain ⟨hmi, ps, b, rfl⟩ := lookup_interpretation_mem hl
    have hw : interpAt R (L.fn f) θ = interpClosure (tyAt (tps.zip θ) T) ps b := by
      simp only [interpAt, hl, hty, htps]
    obtain ⟨hft, hht, hrr⟩ := hit.2 (L.fn f) tps T hfm θ ps b hmi hlen.1
    rw [← hw] at hft hht hrr
    obtain ⟨_, hBj, hBw⟩ := codesAt_cd (O := O) (cd := cd) hdT (interpAt R (L.fn f) θ)
    refine .inl ⟨interpAt R (L.fn f) θ, _, ?_, hBj, hBw, hht, fun ht ks k hk vs hHas n r ha => ?_⟩
    · refine codeTy_of_typed happ (funTyped_plain hO hft) fun E => ?_
      rw [erase_plainTy]
      exact has_type_erase_isFn hO hTW hfn htot hht E
    · simp only [Link.sig] at hk
      split at hk
      · cases hk
      next hna =>
      obtain ⟨hS, hArgs, -⟩ := hL (by simpa using hna)
      simp only [hgT, Option.bind_some, funKinds, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hk
      obtain ⟨rfl, -⟩ := hk
      exact hrr ht vs (argOfs_plainTy hfn hpT (args_of_argT (args_of_has_fn hS
        (cloSorts_spec hψ (cloSorts_ok L R)) hgt hArgs hHas).2)) n r ha

theorem isFunArrow_of_curried {T : Ty} (h : isCurried T = true) : isFunArrow T = true := by
  cases T with
  | FunctionType Ts U => rfl
  | _ => simp [isCurried] at h

theorem isFnTy_of_curried {T : Ty} (h : isCurried (plainTy T) = true) : isFnTy T = true := by
  cases T <;> simp [plainTy, isCurried] at h <;> rfl

theorem lookup_map_snd {f : Id → Ty → Ty} :
    ∀ (l : List (Id × Ty)) (x : Id),
      (l.map fun p => (p.1, f p.1 p.2)).lookup x = (l.lookup x).map (f x)
  | [], _ => rfl
  | (y, T) :: l, x => by
    by_cases h : x = y
    · subst h; simp
    · have hb : (x == y) = false := beq_false_of_ne h
      simp only [List.map_cons, List.lookup, hb]
      exact lookup_map_snd l x

/-- The value that `bind_all` gives a variable of `ps`, of what holds of the values and the types
that `f` gives the variables. -/
theorem bind_lookup_typedF {Q : Value → Ty → Prop} (f : Id → Ty → Ty) (ps : List (Id × Ty))
    (vs : List Value) (bs : List Binding) (hbs : bind_all (ps.map Prod.fst) vs = .Ok bs)
    (hvs : List.Forall₂ Q vs (ps.map fun p => f p.1 p.2)) (x : Id) (T : Ty)
    (hx : ps.lookup x = some T) : ∃ v, lookup_var bs x = .Ok v ∧ Q v (f x T) :=
  bind_lookup_typed (ps.map fun p => (p.1, f p.1 p.2)) vs bs (by rw [List.map_map]; exact hbs)
    (by rw [List.map_map]; exact hvs) x (f x T) (by rw [lookup_map_snd, hx]; rfl)

theorem plainTy_refIB (Ts : List Ty) (y : Id) {B : Ty} (p : Expr) (hB : intOrBool B = true) :
    plainTy (.FunctionType Ts (.RefinementType y B p)) = .FunctionType (Ts.map baseTy) B := by
  cases B <;> simp_all [intOrBool, plainTy, plainRes, baseTy, isFunArrow]

theorem plainTy_piIB (ps : List Param) (y : Id) {B : Ty} (p : Expr) (hB : intOrBool B = true) :
    plainTy (.PiType ps (.RefinementType y B p)) =
      .FunctionType ((param_types ps).map baseTy) B := by
  cases B <;> simp_all [intOrBool, plainTy, baseTy, isFunArrow]

/-- The lowering of an integer or a Boolean is itself. -/
theorem lower_intOrBool {cs : List Constructor} {ss : List ADTSort} {K : CMap}
    {τ τs : List (Id × Id)} {μ : List (Ty × Id)} {B : Ty} {r v : Value}
    (hB : intOrBool B = true) (hr : OfTy cs ss B r)
    (hv : v = lowerR cs ss cd K τ τs μ B r) : ((∃ i, r = .IntV i) ∨ ∃ b, r = .BoolV b) ∧ r = v := by
  subst hv
  cases B <;> simp only [intOrBool, Bool.false_eq_true] at hB <;> cases hr <;>
    simp [lowerR, canonD, lowC, lowerIn, wrapTy, lowerT, lowerV]

/-- The type of the curried variables of `Link.appRefs` without their refinements. -/
theorem plainTy_curried (Ts Ts' : List Ty) (y : Id) {B : Ty} (p : Expr)
    (hB : intOrBool B = true) :
    plainTy (.FunctionType Ts (.FunctionType Ts' (.RefinementType y B p))) =
      .FunctionType Ts (.FunctionType Ts' B) := by
  cases B <;> simp_all [intOrBool, plainTy, plainRes, baseTy, isFunArrow]

/-- The refinements of the results of the applications of the results of the applications of
the curried variables of function values hold where the variables of the query of those of
the input are the codes of their values, of their types. -/
theorem raOk_link2 {O : Oracle} (hO : O.Sound) {R : InputRead} (hCC : ClassCd O R.program cd) {r : TermSteps} {L : Link}
    {P : Program} (hTW : O.TypingWF R.program) {env : Env} {bs0 : List Binding}
    (_hK : ∀ c tps d tps' c', (L.sig R).ctors c tps = some c' →
      (L.sig R).ctors d tps' = some c' → c = d)
    (hz : ∀ x z g T', L.ρ.lookup x = some z → L.ψ.lookup x = some g →
      R.funTys.lookup x = some T' → R.vars.lookup x = some (plainTy T') →
      isFunArrow (plainTy T') = true → isFnTy T' = true → ∃ v,
        lookup_var (env_vars env) z = .Ok (.IntV (cd (L.xCodeTy R x) v)) ∧
        FunTypedE O R (tyEnv T' bs0) T' v) :
    RaOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O P (dataOf r) (sigsR r) env (L.appRefs2 R r) := by
  intro e he
  obtain ⟨⟨x, g0⟩, hm, he'⟩ := List.mem_filterMap.mp he
  simp only at he'
  split at he'
  swap
  · cases he'
  next T' Ts Ts' y B p T g1 z hfT hvT hg1 hzx =>
  split at he'
  swap
  · cases he'
  next hc =>
  simp only [Option.some.injEq] at he'
  subst he'
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne, ne_eq, Bool.or_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hU0, hB⟩, hcl⟩, hTT⟩, hTs⟩, hTs'⟩, hp⟩, hy1⟩, hy2⟩, hf1⟩, hf0⟩, hψ0⟩, hsg⟩ := hc
  have hTT' := Inox.Lowered.tyEq_eq _ _ _ hTT
  subst hTT'
  have hint : ∀ (l : List Ty), (∀ T ∈ l, (T matches .IntegerType) = true) →
      ∀ T ∈ l, T = .IntegerType := by
    intro l h T hT; have := h T hT; revert this; cases T <;> simp
  have hcur : isCurried (plainTy
      (.FunctionType Ts (.FunctionType Ts' (.RefinementType y B p)))) = true := by
    rw [plainTy_curried _ _ _ _ hB]
    simp only [isCurried, Bool.and_eq_true, List.all_eq_true]
    exact ⟨⟨fun T hT => by rw [hint Ts hTs T hT]; rfl,
      fun T hT => by rw [hint Ts' hTs' T hT]; rfl⟩, hB⟩
  obtain ⟨hv, hz0, hvt⟩ := hz x z g1 _ hzx hg1 hfT hvT (isFunArrow_of_curried hcur) (isFnTy_of_curried hcur)
  simp only [tyEnv, hcl, ↓reduceIte] at hvt
  generalize hUz : L.xCodeTy R x = Uz at hz0
  refine ⟨⟨_, hz0⟩, [], List.Forall₂.nil, ?_⟩
  simp only [List.append_nil]
  intro s hs hsn n vs v hvs hv' hlen w' hw' hch
  obtain ⟨sh, hsh, hshn, m, w0', ws, w, hws, hw, htr', w00, hw00, w01, hp01, htr⟩ := hch
  rw [show w01 = w00 from hp01] at htr
  rw [hz0] at hw00
  cases hw00
  obtain ⟨hlg0, hig0⟩ := ((hsg s hs).2.resolve_left (not_not.mpr hsn))
  obtain ⟨hlg1, hig1⟩ := ((hsg sh hsh).1.resolve_left (not_not.mpr hshn))
  have hvsI := hasVs_ints hvs (fun T hT => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hT
    have := hig0 q hq; revert this; cases q.2 <;> simp)
  have hwsI := hasVs_ints hws (fun T hT => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hT
    have := hig1 q hq; revert this; cases q.2 <;> simp)
  have hTsI := hint Ts hTs
  have hTsI' := hint Ts' hTs'
  -- the types of the function values whose applications call `g1` and `g0`
  have hxT : L.xTy R x = some (.FunctionType Ts (.FunctionType Ts' B)) := by
    rw [xTy_fv (fvTy_var hvT), plainTy_curried _ _ _ _ hB]
  have hg1T : L.appTy R g1 = some (.FunctionType Ts (.FunctionType Ts' B)) := by
    simp only [Link.appTy, hf1]; exact hxT
  have hg0T : L.appTy R g0 = some (.FunctionType Ts' B) := by
    unfold Link.appTy
    rw [List.find?_eq_none.mpr fun q hq he => hψ0 q hq (by simpa using he), hf0]
    simp [hxT, resTyOf]
  have hC : ClassCodes O R.program cd := hCC.1
  have hBe : erase B = B := by revert hB; cases B <;> simp [intOrBool, erase]
  have hTsE : erase_all Ts = Ts := erase_all_ibs fun T h => by rw [hint Ts hTs T h]; rfl
  have hTsE' : erase_all Ts' = Ts' := erase_all_ibs fun T h => by rw [hint Ts' hTs' T h]; rfl
  have hUe : erase Uz = .FunctionType Ts (.FunctionType Ts' B) := by
    rw [← hUz]
    simp only [Link.xCodeTy, hg1, Link.dTy, hg1T, Option.getD_some, erase, hTsE, hTsE', hBe]
  have hEe : erase (.FunctionType Ts (.FunctionType Ts' B)) =
      .FunctionType Ts (.FunctionType Ts' B) := by
    simp only [erase, hTsE, hTsE', hBe]
  have hEr : erase (.FunctionType Ts (.FunctionType Ts' (.RefinementType y B p))) =
      .FunctionType Ts (.FunctionType Ts' B) := by
    simp only [erase, hTsE, hTsE', hBe]
  have hE2 : erase (.FunctionType Ts' B) = .FunctionType Ts' B := by
    simp only [erase, hTsE', hBe]
  -- the application of the value of the variable
  obtain ⟨i, rfl⟩ := hwsI w0' List.mem_cons_self
  replace hw := hw.call_of_head (by intro _ _ _ h; cases h)
  rw [hshn] at hw
  have hm0 : ¬ m ≤ 0 := by
    intro h0; rw [fcallA, dite_eq_left h0] at hw; cases hw
  rw [fcall_graph (appGraph_app hg1T (Option.isNone_iff_eq_none.mp hU0)) hm0] at hw
  simp only [trV] at htr
  cases htr
  have hwsl : ws.length = Ts.length := by
    have := hws.length_eq
    simp only [List.length_cons, List.length_map] at this
    omega
  obtain ⟨hxs, hvk⟩ := ints_typed (cs := R.ctors) (ss := R.sorts) (K := (L.sig R).cmap)
    (C := (codesT O R.program cd)) (τ := L.τ) (fun a h => hwsI a (List.mem_cons_of_mem _ h)) hTsI hwsl
  have hib : ∀ (l : List Ty), (∀ T ∈ l, T = .IntegerType) → ∀ T ∈ l, intOrBool T = true := by
    intro l h T hT; rw [h T hT]; rfl
  obtain ⟨w1, r0, xs1, hbw1, hvk1, hxs1, ⟨n1, ha⟩, -, hW1⟩ := appFun_ok_fn hw
  have hcv : TypedCodeOf O R.program cd (.FunctionType Ts (.FunctionType Ts' B)) hv (cd Uz hv) :=
    typedCodeOf_cd (hUe.trans hEe.symm) (by
      have h := (funTyped_funPlain hO hvt).2; rw [hEr] at h; rw [hEe]; exact h)
  rw [args_ib_eq (hib Ts hTsI) hxs hxs1 hvk hvk1] at ha hW1
  have hibW : List.Forall₂ IBV Ts ws := by
    have := ibv_erase_of_ofTy (by rw [hTsE]; exact hib Ts hTsI) hxs
    rwa [hTsE] at this
  obtain ⟨n1, r0, ha⟩ := app_of_codeCS hO hTW hC hbw1 hcv hEe (trl_of_ibv hibW) ha
  obtain ⟨hr0, hth⟩ := (hvt.2.2 ws (args_of_intOrBool hxs (hib Ts hTsI))).answer hTW n1 r0 ha
  have hr0f : OfTy R.ctors R.sorts (.FunctionType Ts' (.RefinementType y B p)) r0 :=
    hr0
  obtain ⟨ps0, b0, e0, rfl⟩ : ∃ ps b e, r0 = .ClosureV ps b e := by
    cases hr0f; exact ⟨_, _, _, rfl⟩
  rw [appFun_app_classN hO hTW hCC hcv
    (fun xs0 hvr0 hxs0 => by
      rw [args_ib_eq (hib Ts hTsI) hxs (args_ofTy (args_of_argT hxs0)) hvk hvr0]
      exact relTs_of_trl (by rw [hTsE]; exact trl_of_ibv hibW))
    hvk (argsT_of_ib hxs (hib Ts hTsI)) (trs_self_ib (hib Ts hTsI) hibW) hW1 ha .fn
    fun _ hc => lowerR_clo hCC rfl hc] at hw
  simp only [lowerR, canonD, lowC, lowerIn, wrapTy, lowerT, Result.Ok.injEq] at hw
  subst hw
  -- the application of its result
  obtain ⟨c, as, rfl⟩ : ∃ c as, vs = c :: as := by
    cases vs with
    | nil => simp at hlen
    | cons c as => exact ⟨c, as, rfl⟩
  simp only [List.zip_cons_cons, List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hw'
  subst hw'
  obtain ⟨k, rfl⟩ := hvsI c List.mem_cons_self
  simp only [trV] at htr'
  cases htr'
  have hasl : as.length = Ts'.length := by simpa using hlen
  obtain ⟨hys, hvk'⟩ := ints_typed (cs := R.ctors) (ss := R.sorts) (K := (L.sig R).cmap)
    (C := (codesT O R.program cd)) (τ := L.τ) (fun a h => hvsI a (List.mem_cons_of_mem _ h))
    hTsI' hasl
  have ht0 := hth (have_types_intOrBool hO hTW hxs (hib Ts hTsI))
  (rw [(hTW.so hO).has_type] at ht0 <;> try twf)
  simp only [Bool.and_eq_true] at ht0
  have hf := ht0.1.2
  replace hv' := hv'.call_of_head (by intro _ _ _ h; cases h)
  rw [hsn] at hv'
  have hn0 : ¬ n ≤ 0 := by
    intro h0; rw [fcallA, dite_eq_left h0] at hv'; cases hv'
  rw [fcall_graph (appGraph_app hg0T (fnRes_ib hB)) hn0] at hv'
  obtain ⟨w2, r1, xs2, hbw2, hvk2, hxs2, ⟨fuel1, ha1⟩, hr1, -, hW2⟩ := appFun_ok hv'
  have hcr : TypedCodeOf O R.program cd (.FunctionType Ts' B) (.ClosureV ps0 b0 e0)
      (cd (.FunctionType Ts' B) (.ClosureV ps0 b0 e0)) := by
    refine typedCodeOf_cd rfl (funPlain_at hO hTW (T' := .FunctionType Ts' B)
      (T := .FunctionType Ts' (.RefinementType y B p)) rfl
      (hth (have_types_intOrBool hO hTW hxs (hib Ts hTsI))) rfl ?_).2
    simp only [erase, hBe]
  rw [args_ib_eq (hib Ts' hTsI') hys hxs2 hvk' hvk2] at ha1 hW2
  have hibA : List.Forall₂ IBV Ts' as := by
    have := ibv_erase_of_ofTy (by rw [hTsE']; exact hib Ts' hTsI') hys
    rwa [hTsE'] at this
  obtain ⟨fuel1, ha1⟩ := app_of_codeC hO hTW hC hbw2 hcr hE2 hB (trl_of_ibv hibA) ha1
  have ht1 := fht_typed hO hTW hf (have_types_intOrBool hO hTW hys (hib Ts' hTsI')) ha1
  rw [appFun_app hcr (hib Ts' hTsI')
    (det_codesC hO hTW hC hcr hE2 hB (trl_of_ibv hibA) ha1) hvk' (argsT_of_ib hys (hib Ts' hTsI')) (trs_self_ib (hib Ts' hTsI') hibA) hW2 ha1 hr1] at hv'
  obtain ⟨hIB, hvr⟩ := lower_intOrBool hB hr1 (Result.Ok.inj hv').symm
  subst hvr
  -- the refinement of the result
  obtain ⟨hw_hrh, hrh⟩ := (refHolds_of_has_type hO hTW _ ht1).1
  rw [(hTW.so hO).holds _ _ _ hw_hrh] at hrh
  simp only [decide_eq_true_eq, Bool.and_eq_true] at hrh
  obtain ⟨fuel, w0, hev, hw0⟩ := hrh
  refine ⟨fun q h => (by cases h), fun _ => eval_pevalEB_holds ?_ p hp hev hw0⟩
  intro x' w hx
  simp only [env_bind, env_vars] at hx
  rw [lookup_var] at hx
  split at hx
  · next hxy =>
    subst hxy
    simp only [Result.Ok.injEq] at hx
    subst hx
    refine ⟨?_, hIB⟩
    simp only [selValsA_nil, List.nil_append, List.zip_cons_cons, List.cons_append, List.lookup_cons]
    rw [show (x' == "$code") = false from by simpa using hy1]
    have hnone : ((Ts'.map fun _ => ("$arg" : Id)).zip as).lookup x' = none := by
      rcases h : ((Ts'.map fun _ => ("$arg" : Id)).zip as).lookup x' with _ | w
      · rfl
      · have := lookup_zip_mem h
        simp only [List.mem_map] at this
        obtain ⟨_, _, he⟩ := this
        exact absurd he.symm hy2
    rw [lookup_append_none hnone]
    simp
  · next hxy =>
    simp [lookup_var] at hx

theorem vk_int {K : CMap} {C : Codes} {τ : List (Id × Id)} {i : Int} {a : Value}
    (h : VK K C (paramKind τ ds fg cg .IntegerType) (.IntV i) a CT) : a = .IntV i := by
  simp only [paramKind, argK, valK, VK] at h
  exact h.2

theorem vks_ints0 {K : CMap} {C : Codes} {τ : List (Id × Id)} :
    ∀ {Ts : List Ty} {ws ws' : List Value}, (∀ T ∈ Ts, T = .IntegerType) →
      (∀ u ∈ ws, ∃ i, u = .IntV i) → VKs K C (argKs τ ds cg Ts) ws ws' CT → ws' = ws
  | [], [], [], _, _, _ => rfl
  | [], [], _ :: _, _, _, h => by simp [argKs, VKs] at h
  | [], _ :: _, _, _, _, h => by cases ‹List Value› <;> simp [argKs, VKs] at h
  | _ :: _, [], _, _, _, h => by cases ‹List Value› <;> simp [argKs, VKs] at h
  | _ :: _, _ :: _, [], _, _, h => by simp [argKs, VKs] at h
  | T :: Ts, w :: ws, w' :: ws', hT, hw, h => by
    simp only [argKs, VKs] at h
    rw [vks_ints0 (fun T h => hT T (List.mem_cons_of_mem _ h))
      (fun u h => hw u (List.mem_cons_of_mem _ h)) h.2]
    obtain ⟨i, rfl⟩ := hw w List.mem_cons_self
    have h1 := h.1
    rw [hT T List.mem_cons_self] at h1
    simp only [argK, valK, VK] at h1
    rw [h1.2]

/-- Integers are the only values of their normal forms. -/
theorem eq_ints_of_canonDs : ∀ {ws vs : List Value}, (∀ u ∈ ws, ∃ i, u = .IntV i) →
    canonDs ws = canonDs vs → vs = ws
  | [], [], _, _ => rfl
  | w :: ws, v :: vs, hw, h => by
    simp only [canonDs, List.cons.injEq] at h
    obtain ⟨i, rfl⟩ := hw w (.head _)
    rw [eq_int_of_canonD h.1, eq_ints_of_canonDs (fun u hu => hw u (.tail _ hu)) h.2]
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [canonDs] at h

/-- The lowered arguments of the integer parameters and of the tuples of integers are the
values of the arguments. -/
theorem vks_agree {cs : List Constructor} {ss : List ADTSort} {K : CMap} {C : Codes}
    {τ : List (Id × Id)} : ∀ {ps : List Param} {xs as : List Value},
    List.Forall₂ (fun x T => OfTy cs ss T x) xs ((param_types ps).map baseTy) →
    (∃ as'', canonDs as'' = canonDs as ∧
      VKs K C (((param_types ps).map baseTy).map (paramKind τ ds fg cg)) xs as'' CT) →
    (param_ids ps).Nodup → ∀ x0, (x0 ∈ intsP ps ∨ ∃ k, (tupsOf ps).lookup x0 = some k) →
      ((param_ids ps).zip as).lookup x0 = ((param_ids ps).zip xs).lookup x0
  | [], _, _, _, _, _, _, _ => by simp [param_ids]
  | .Param z T :: ps, x :: xs, as, .cons hx hxs, ⟨as'', hse, hvk⟩, hnd, x0, hx0 => by
    cases as'' with
    | nil => simp [param_types, VKs] at hvk
    | cons a'' as'' =>
    cases as with
    | nil => simp [canonDs] at hse
    | cons a as =>
    simp only [canonDs, List.cons.injEq] at hse
    obtain ⟨hse1, hse⟩ := hse
    simp only [param_types, List.map_cons, VKs] at hvk
    obtain ⟨hv1, hv2⟩ := hvk
    replace hv2 : ∃ as'', canonDs as'' = canonDs as ∧
        VKs K C (((param_types ps).map baseTy).map (paramKind τ ds fg cg)) xs as'' CT := ⟨_, hse, hv2⟩
    simp only [param_ids, List.nodup_cons] at hnd
    simp only [param_ids, List.zip_cons_cons, List.lookup_cons]
    by_cases hxz : x0 = z
    · subst hxz
      simp only [beq_self_eq_true, Option.some.injEq]
      generalize hB : baseTy T = B at hx hv1
      rcases hx0 with hm | ⟨k, hk⟩
      · obtain ⟨T', hm', hb'⟩ := mem_intsP.mp hm
        rcases List.mem_cons.mp hm' with he | hm'
        · cases he
          rw [hB] at hb'
          subst hb'
          cases hx with
          | int i =>
            obtain rfl := vk_int hv1
            rw [eq_int_of_canonD hse1]
        · exact absurd (Inox.Simplified.param_ids_mem hm') hnd.1
      · have ht : tupLen B = some k := by
          simp only [tupsOf, List.filterMap_cons, hB] at hk
          cases htl : tupLen B with
          | none =>
            rw [htl] at hk
            simp only [Option.map_none] at hk
            exact absurd (tupsOf_mem_ids (lookup_mem' hk)) hnd.1
          | some k' =>
            rw [htl] at hk
            simp only [Option.map_some, List.lookup_cons, beq_self_eq_true] at hk
            exact hk
        cases B <;> simp only [tupLen, reduceCtorEq] at ht
        next Ts =>
        split at ht
        · next hTs =>
          have hTs' : ∀ U ∈ Ts, U = .IntegerType := fun U hU => by
            have := List.all_eq_true.mp hTs U hU
            revert this; cases U <;> simp
          cases hx with
          | tuple hv =>
          obtain ⟨-, hwsI⟩ := ofTys_ints hv fun f U hm => by
            obtain ⟨U1, hU1, he⟩ := List.mem_map.mp hm
            simp only [Param.Param.injEq] at he
            obtain ⟨-, rfl⟩ := he
            exact hTs' U1 hU1
          simp only [paramKind, argK] at hv1
          obtain ⟨ws', rfl, hws⟩ := vk_tuple_inv hv1
          obtain rfl := vks_ints0 hTs' hwsI hws
          cases a <;> simp only [canonD, reduceCtorEq, Value.TupleV.injEq] at hse1
          rw [eq_ints_of_canonDs hwsI hse1]
        · cases ht
    · simp only [show (x0 == z) = false from by simpa using hxz]
      refine vks_agree hxs hv2 hnd.2 x0 ?_
      rcases hx0 with hm | ⟨k, hk⟩
      · obtain ⟨T', hm', hb'⟩ := mem_intsP.mp hm
        rcases List.mem_cons.mp hm' with he | hm'
        · cases he; exact absurd rfl hxz
        · exact .inl (mem_intsP.mpr ⟨T', hm', hb'⟩)
      · refine .inr ⟨k, ?_⟩
        simp only [tupsOf, List.filterMap_cons] at hk
        revert hk
        cases tupLen (baseTy T) <;>
          simp [List.lookup_cons, show (x0 == z) = false from by simpa using hxz] <;> exact id
  | .Param _ _ :: _, [], _, h, _, _, _, _ => by cases h

/-- The variable `z` of the query has a value, and the value down the path `zp` of selections from
it is the code of a function value of the type `T`, at a type that is `T` or that of the function
values that `g` applies, without refinements. -/
def FnAt (cd : Ty → Value → Int) (O : Oracle) (R : InputRead) (L : Link) (D : List Data)
    (E : List Binding) (env : Env) (g : Id) (T : Ty) (z : Id) (zp : List SelStep) : Prop :=
  (∃ w0, lookup_var (env_vars env) z = .Ok w0) ∧ ∀ w0 w1,
    lookup_var (env_vars env) z = .Ok w0 → SelPathV D zp w0 w1 →
    ∃ v U, w1 = .IntV (cd U v) ∧ (erase U = erase T ∨ erase U = erase (L.dTy R g)) ∧
      FunTypedE O R E T v

/-- A variable of the query whose value is the code of a function value is its value down the empty
path. -/
theorem fnAt_nil {O : Oracle} {R : InputRead} {L : Link} {D : List Data} {E : List Binding}
    {env : Env} {g : Id} {T : Ty} {z : Id}
    (h : ∃ v U, lookup_var (env_vars env) z = .Ok (.IntV (cd U v)) ∧
      (erase U = erase T ∨ erase U = erase (L.dTy R g)) ∧ FunTypedE O R E T v) :
    FnAt cd O R L D E env g T z [] := by
  obtain ⟨v, U, hz, hv⟩ := h
  refine ⟨⟨_, hz⟩, fun w0 w1 h0 hp => ?_⟩
  have hp' : w1 = w0 := hp
  subst hp'
  rw [hz] at h0
  cases h0
  exact ⟨v, U, rfl, hv⟩

/-- The refinement of the results of the applications of a function value of a dependent type of
parameters of `argOk` types (`Link.piRefM`) holds where its variable of the query is the code
of a value of the type: an application that has a value has that of the application of the value,
which is of the type of its result, where the refinements of the refined parameters hold. -/
theorem raOk_piRefM {O : Oracle} (hO : O.Sound) {R : InputRead} (hC : ClassCodes O R.program cd) {r : TermSteps} {L : Link}
    {P : Program} (hTW : O.TypingWF R.program) {env : Env} {bs0 : List Binding}
    (_hK : ∀ c tps d tps' c', (L.sig R).ctors c tps = some c' →
      (L.sig R).ctors d tps' = some c' → c = d)
    {g1 z : Id} {T : Ty} {zp : List SelStep} {e : AppRef} (he : L.piRefM R r g1 T z zp = some e)
    (hz : FnAt cd O R L (dataOf r) (tyEnv T bs0) env g1 T z zp)
    (ho : ∀ o z, L.ρ.lookup o = some z → R.vars.lookup o = some .IntegerType → ∃ i,
      lookup_var (env_vars env) z = .Ok (.IntV i) ∧ lookup_var bs0 o = .Ok (.IntV i)) :
    RaOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O P (dataOf r) (sigsR r) env [e] := by
  intro e' he'
  rw [List.mem_singleton] at he'
  subst he'
  unfold Link.piRefM at he
  split at he
  swap
  · cases he
  next ps0 y B p =>
  split at he
  swap
  · cases he
  next d p' hns hp' =>
  split at he
  swap
  · cases he
  next hc =>
  simp only [Option.some.injEq] at he
  subst he
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    bne_iff_ne, ne_eq, Bool.or_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB, hp⟩, hpv⟩, hy1⟩, hy2⟩, hcn⟩, hnd⟩, hysn⟩, hsnd⟩, hsna⟩, hf1⟩,
    hsg⟩ := hc
  have hbase := piNamesT_base (fun T h => argOkF_base h) hns
  obtain ⟨⟨w0z, hz0⟩, hzz⟩ := hz
  have hos := outerInts_spec (L := L) (R := R)
    (T := .PiType ps0 (.RefinementType y B p)) (avoid := "$code" :: param_ids ps0) ho
  generalize hOS : L.outerInts R (.PiType ps0 (.RefinementType y B p))
    ("$code" :: param_ids ps0) = os at hos hns hpv hsna ⊢
  have hon : ∀ o ∈ os.map (·.1), o ≠ "$code" ∧ o ∉ param_ids ps0 := by
    intro o ho'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ho'
    have := (hos q hq).1
    simp only [List.mem_cons, not_or] at this
    exact this
  generalize tyEnv (.PiType ps0 (.RefinementType y B p)) bs0 = E at hzz hos
  obtain ⟨ρo, hρo, hEo⟩ := outerV_of _ (fun q hq => (hos q hq).2)
  refine ⟨⟨_, hz0⟩, ρo, hρo, ?_⟩
  intro s hs hsn n vs v hvs hv' hlen w' hw' hch
  obtain ⟨w00, hw00, w01, hp01, htr'⟩ := hch
  obtain ⟨hv, Uz, hw01, hUz, hvt⟩ := hzz w00 w01 hw00 hp01
  subst hw01
  have hsg' := (hsg s hs).resolve_left (not_not.mpr hsn)
  obtain ⟨c, as, rfl, hc0⟩ : ∃ c as, vs = c :: as ∧ HasV (dataOf r) c .IntegerType := by
    unfold codeFirst at hsg'
    split at hsg'
    · next n0 rest hp =>
      rw [hp] at hvs
      cases hvs with
      | cons h1 _ => exact ⟨_, _, rfl, h1⟩
    · cases hsg'
  simp only [List.zip_cons_cons, List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hw'
  subst hw'
  obtain ⟨k, rfl⟩ := hasV_int hc0
  simp only [trV] at htr'
  cases htr'
  have hg0T : L.appTy R g1 = some (.FunctionType ((param_types ps0).map baseTy) B) := by
    rw [appAt_appTy hf1, plainTy_piIB _ _ _ hB]
  have hBe : erase B = B := by revert hB; cases B <;> simp [intOrBool, erase]
  have hUe : erase Uz = .FunctionType (erase_all (param_types ps0)) B := by
    rcases hUz with h | h <;> rw [h]
    · simp only [erase, Inox.QEquiv.erase_params_eq_all, hBe]
    · simp only [Link.dTy, hg0T, Option.getD_some, erase, erase_all_baseTy, hBe]
  replace hv' := hv'.call_of_head (by intro _ _ _ h; cases h)
  rw [hsn] at hv'
  have hn0 : ¬ n ≤ 0 := by
    intro h0; rw [fcallA, dite_eq_left h0] at hv'; cases hv'
  rw [fcall_graph (appGraph_app hg0T (fnRes_ib hB)) hn0] at hv'
  obtain ⟨w2, r1, xs2, hbw2, hvk2, hxs2A, ⟨fuel1, ha1⟩, hr1, hlow, hxs2S, -⟩ := appFun_okA hv'
  have hxs2 := args_ofTy (args_of_argT hxs2A)
  have hUb : erase (.FunctionType ((param_types ps0).map baseTy) B) =
      .FunctionType (erase_all (param_types ps0)) B := by
    simp only [erase, erase_all_baseTy, hBe]
  obtain ⟨fuel1, ha1⟩ := app_of_codeC hO hTW hC hbw2
    (typedCodeOf_cd (hUe.trans hUb.symm) (by
      have h := (funTyped_funPlain hO hvt).2
      simp only [erase, Inox.QEquiv.erase_params_eq_all, hBe] at h
      rw [hUb]; exact h)) hUb hB
    (by have := trl_of_forall2 hxs2S; rwa [erase_all_baseTy] at this) ha1
  have hys := ofTys_of_base hxs2
  have ht1 := ((hvt.2.2 xs2 (argOfs_of_base (args_of_argT hxs2A))).answer hTW fuel1 r1 ha1).2
  obtain ⟨hIB, hvr⟩ := lower_intOrBool hB hr1 hlow
  subst hvr
  -- the values of the arguments
  have hlen' : as.length = (param_ids ps0).length := by simpa using hlen
  have hTup := tup_args hxs2 hnd
  have hInt : ∀ x0 w, ((param_ids ps0).zip xs2).lookup x0 = some w →
      x0 ∈ intsP ps0 → ∃ i, w = .IntV i := fun x0 w h =>
    (args_shapeO hxs2 hnd x0 w h).1
  have hagr := vks_agree hxs2 hvk2 hnd
  simp only [List.zip_cons_cons]
  generalize hsl : selsOf (tupsOf ps0) = sl at hns hp' hpv hysn hsnd hsna ⊢
  generalize hρx : (("$code", Value.IntV (cd Uz hv)) :: (param_ids ps0).zip as) = ρx
  have hρxp : ∀ x0, x0 ≠ "$code" → ρx.lookup x0 = ((param_ids ps0).zip as).lookup x0 := by
    intro x0 h0
    rw [← hρx]
    simp [List.lookup_cons, show (x0 == "$code") = false from by simpa using h0]
  have hnc : ∀ x0, x0 ∈ param_ids ps0 → x0 ≠ "$code" := fun x0 h he => hcn (he ▸ h)
  generalize hl : selValsA sl ρx = l
  have hVk : ∀ e p, selV1 ρx e = some p → p.1 = e.1 := by
    intro ⟨a1, a2, a3⟩ p hp; exact (selV1_spec hp).1
  have hsel : ∀ n0, n0 ∈ sl.map (·.1) → ∃ z0 k0 j, (tupsOf ps0).lookup z0 = some k0 ∧ j < k0 ∧
      n0 = selNm z0 (j + 1) ∧ (n0, z0, j) ∈ sl := by
    intro n0 hn0
    obtain ⟨⟨n1, z1, j1⟩, hm, rfl⟩ := List.mem_map.mp hn0
    have hm' := hm
    rw [← hsl] at hm'
    obtain ⟨k1, hk1, hj1, rfl⟩ := mem_selsOf'.mp hm'
    exact ⟨z1, k1, j1, tupsOf_lookup hnd hk1, hj1, rfl, hm⟩
  have hl1 : ∀ z0 k0, (tupsOf ps0).lookup z0 = some k0 → ∀ ws,
      ((param_ids ps0).zip xs2).lookup z0 = some (.TupleV ws) → ∀ j, j < k0 →
      l.lookup (selNm z0 (j + 1)) = ws[j]? := by
    intro z0 k0 hk ws hws j hj
    rw [← hl, lookup_selVals hsnd (by rw [← hsl]; exact mem_selsOf'.mpr ⟨k0, lookup_mem' hk, hj, rfl⟩)]
    simp only [selV1]
    rw [hρxp z0 (hnc z0 (lookup_zip_mem hws)), hagr z0 (.inr ⟨k0, hk⟩), hws]
    simp [Option.map_map, Function.comp_def]
  have hl2 : ∀ x0, x0 ∉ sl.map (·.1) → l.lookup x0 = none := by
    intro x0 hx; rw [← hl]; exact lookup_filterMap_none hVk hx
  -- a component of a tuple argument is an integer, which `l` gives it
  have hlv : ∀ n0, n0 ∈ sl.map (·.1) → ∃ i, l.lookup n0 = some (.IntV i) := by
    intro n0 hn0
    obtain ⟨z0, k0, j, hk, hj, rfl, -⟩ := hsel n0 hn0
    obtain ⟨ws, hws, hwl, hwI⟩ := hTup z0 k0 hk
    obtain ⟨w, hw⟩ : ∃ w, ws[j]? = some w :=
      ⟨ws[j]'(by omega), List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨i, rfl⟩ := hwI w (List.mem_of_getElem? hw)
    exact ⟨i, by rw [hl1 z0 k0 hk ws hws j hj, hw]⟩
  -- the variables of the components in an environment of the tuples
  have hzE : ∀ (env1 : Env) (zq : List (Id × Nat)), (∀ zk ∈ zq, zk ∈ tupsOf ps0) →
      (∀ z0 ws, (∃ k0, (z0, k0) ∈ zq) → ((param_ids ps0).zip xs2).lookup z0 = some (.TupleV ws) →
        lookup_var (env_vars env1) z0 = .Ok (.TupleV ws)) →
      ∀ z0 k0, zq.lookup z0 = some k0 → ∃ ws,
        lookup_var (env_vars env1) z0 = .Ok (.TupleV ws) ∧
        ∀ i : Int, 1 ≤ i → i ≤ k0 →
          lookup_var (env_vars (.Env (env_types env1)
            (append_env (l.map fun xv => .Binding xv.1 xv.2) (env_vars env1))))
            (selNm z0 i.toNat) = nth ws i := by
    intro env1 zq hzq h1 z0 k0 hk
    have hm := lookup_mem' hk
    have hk' := tupsOf_lookup hnd (hzq _ hm)
    obtain ⟨ws, hws, hwl, -⟩ := hTup z0 k0 hk'
    refine ⟨ws, h1 z0 ws ⟨k0, hm⟩ hws, fun i i1 i2 => ?_⟩
    obtain ⟨w, hw, hn⟩ := nth_some ws i i1 (by rw [hwl]; exact i2)
    rw [hn]
    have hi : i.toNat = (i - 1).toNat + 1 := by omega
    rw [hi]
    simp only [env_vars]
    exact lookup_binds_some (by rw [hl1 z0 k0 hk' ws hws _ (by omega)]; exact hw)
  -- the predicate of the refined parameter, of the parameters `ys`, where there is one
  have hdx : ∀ q ys, piOkM R ps0 (sl.map (·.1)) (os.map (·.1)) ys q = true →
      (∀ y0 ∈ ys, ∃ w, ((param_ids ps0).zip xs2).lookup y0 = some w) →
      ∃ q', rwT (zsIn (tupsOf ps0) ys) (sl.map (·.1)) q = some q' ∧ ∃ b,
      pevalE ((l ++ ρx) ++ ρo) (inlineP R.funs q') = some (.BoolV b) ∧
      ∀ env', (∀ x0 w, x0 ∈ ys → ((param_ids ps0).zip xs2).lookup x0 = some w →
          lookup_var (env_vars env') x0 = .Ok w) →
        (∀ o, o ∉ param_ids ps0 → lookup_var (env_vars env') o = lookup_var E o) →
        ∀ fuel, 0 < fuel → eval O R.program true fuel env' q = .Ok (.BoolV b) := by
    intro q ys hq hys
    unfold piOkM at hq
    split at hq
    swap
    · cases hq
    next q' hq' =>
    refine ⟨q', hq', ?_⟩
    have hin : ∀ env', (∀ x0 w, x0 ∈ ys → ((param_ids ps0).zip xs2).lookup x0 = some w →
          lookup_var (env_vars env') x0 = .Ok w) →
        (∀ o, o ∉ param_ids ps0 → lookup_var (env_vars env') o = lookup_var E o) →
        ∀ x0 ∈ intsOf ps0 ys ++ (selsOf (zsIn (tupsOf ps0) ys)).map (·.1) ++
          os.map (·.1), ∃ j, ((l ++ ρx) ++ ρo).lookup x0 = some (.IntV j) ∧
            lookup_var (env_vars (.Env (env_types env')
              (append_env (l.map fun xv => .Binding xv.1 xv.2) (env_vars env')))) x0 =
              .Ok (.IntV j) := by
      intro env' h1 h2 x0 hx0
      simp only [List.mem_append] at hx0
      rcases hx0 with (hx0 | hx0) | hx0
      · -- an integer parameter
        simp only [intsOf, List.mem_filter, decide_eq_true_eq] at hx0
        obtain ⟨hx0, hnt⟩ := hx0
        obtain ⟨w, hw⟩ := hys x0 hx0
        obtain ⟨i, rfl⟩ := hInt x0 w hw hnt
        have hmem := lookup_zip_mem hw
        have hxs : x0 ∉ sl.map (·.1) := fun hm => (hsna x0 hm).1.2 hmem
        refine ⟨i, ?_, ?_⟩
        · rw [List.lookup_append, List.lookup_append, hl2 x0 hxs, hρxp x0 (hnc x0 hmem),
            hagr x0 (.inl hnt), hw]
          rfl
        · simp only [env_vars]
          rw [lookup_binds_none (hl2 x0 hxs)]
          exact h1 x0 _ hx0 hw
      · -- a component of a tuple
        obtain ⟨⟨n1, z1, j1⟩, hm, rfl⟩ := List.mem_map.mp hx0
        obtain ⟨k1, hk1, hj1, rfl⟩ := mem_selsOf'.mp hm
        simp only [zsIn, List.mem_filter] at hk1
        have hn : selNm z1 (j1 + 1) ∈ sl.map (·.1) := by
          rw [← hsl]
          exact List.mem_map.mpr ⟨_, mem_selsOf'.mpr ⟨k1, hk1.1, hj1, rfl⟩, rfl⟩
        obtain ⟨i, hi⟩ := hlv _ hn
        refine ⟨i, ?_, ?_⟩
        · rw [List.lookup_append, List.lookup_append, hi]; rfl
        · simp only [env_vars]; exact lookup_binds_some hi
      · -- an integer variable of the input
        obtain ⟨j, hj, hEj⟩ := hEo x0 hx0
        obtain ⟨h1', h2'⟩ := hon x0 hx0
        have hxs : x0 ∉ sl.map (·.1) := fun hm => (hsna x0 hm).2 hx0
        refine ⟨j, ?_, ?_⟩
        · rw [List.lookup_append, List.lookup_append, hl2 x0 hxs, hρxp x0 h1',
            lookup_zip_none h2']
          exact hj
        · simp only [env_vars]
          rw [lookup_binds_none (hl2 x0 hxs)]
          exact (h2 x0 h2').trans hEj
    have hall : ∀ env', (∀ x0 w, x0 ∈ ys → ((param_ids ps0).zip xs2).lookup x0 = some w →
          lookup_var (env_vars env') x0 = .Ok w) →
        (∀ o, o ∉ param_ids ps0 → lookup_var (env_vars env') o = lookup_var E o) →
        ∃ b, pevalE ((l ++ ρx) ++ ρo) (inlineP R.funs q') = some (.BoolV b) ∧
          ∀ fuel, 0 < fuel → eval O R.program true fuel env' q = .Ok (.BoolV b) := by
      intro env' h1 h2
      obtain ⟨b, hb, eb⟩ := pDomIn_eval (O := O) (cs := R.ctors) (ss := R.sorts)
        (is := R.interps) (eqs := if R.extEq then .ExtensionalEquality else .NoFunctionEquality)
        (ft := if R.total then .TotalFunctions else .PartialFunctions) (hin env' h1 h2) q' hq
      refine ⟨b, hb, fun fuel hf => ?_⟩
      rw [← eval_rwT (O := O) (P := R.program) (fuel := fuel) (env1 := env')
        (env2 := .Env (env_types env')
          (append_env (l.map fun xv => .Binding xv.1 xv.2) (env_vars env'))) rfl
        (fun x0 hx0 => by simp only [env_vars]; exact lookup_binds_none (hl2 x0 hx0))
        (hzE env' _ (fun zk hzk => (List.mem_filter.mp hzk).1)
          (fun z0 ws ⟨k0, hk0⟩ hws => h1 z0 _ (of_decide_eq_true (List.mem_filter.mp hk0).2)
            hws)) q q' hq']
      exact eb fuel hf
    obtain ⟨b, hb, -⟩ := hall (.Env [] (append_env
        (((param_ids ps0).zip xs2).map fun xv => .Binding xv.1 xv.2) E))
      (fun x0 w _ hw => by simpa [env_vars] using lookup_binds_some hw)
      (fun o ho' => by simpa [env_vars] using lookup_binds_none (lookup_zip_none ho'))
    refine ⟨b, hb, fun env' h1 h2 => ?_⟩
    obtain ⟨b', hb', eb'⟩ := hall env' h1 h2
    rw [hb] at hb'
    simp only [Option.some.injEq, Value.BoolV.injEq] at hb'
    subst hb'
    exact eb'
  have hsB : List.Forall₂ (fun a T => ArgT O R (L.argTyped R) a (baseTy T)) xs2 (param_types ps0) :=
    List.forall₂_map_right_iff.mp hxs2A
  obtain ⟨hds, hhv⟩ := piNamesT_spec hO hTW (A := ArgT O R (L.argTyped R))
    (fun T h => ⟨fun _ _ ha => has_type_argOkF hO hTW h ha, argOkF_base h⟩) hns hsB
    hnd (fun _ h => by cases h)
  have hdb : ∀ x0 q0 ys, (x0, q0, ys) ∈ d → ∃ q',
      rwT (zsIn (tupsOf ps0) ys) (sl.map (·.1)) q0 = some q' ∧ ∃ b,
      pevalE ((l ++ ρx) ++ ρo) (inlineP R.funs q') = some (.BoolV b) ∧
      ∀ env', (∀ x0 w, x0 ∈ ys → ((param_ids ps0).zip xs2).lookup x0 = some w →
          lookup_var (env_vars env') x0 = .Ok w) →
        (∀ o, o ∉ param_ids ps0 → lookup_var (env_vars env') o = lookup_var E o) →
        ∀ fuel, 0 < fuel → eval O R.program true fuel env' q0 = .Ok (.BoolV b) := by
    intro x0 q0 ys hm
    obtain ⟨hok, hys⟩ := hds x0 q0 ys hm
    exact hdx q0 ys hok (fun y0 h => (hys y0 h).resolve_left (by simp))
  refine ⟨?_, fun hprem => ?_⟩
  · intro q hq
    obtain rfl := andD_some hq
    rw [pevalE_and]
    apply pevalAnd_bool
    intro e he
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp he
    obtain ⟨⟨x0, q0, ys⟩, hm, hr⟩ := List.mem_filterMap.mp hq'
    obtain ⟨q'', hq'', b, hb, -⟩ := hdb x0 q0 ys hm
    simp only at hr
    rw [hq''] at hr
    cases hr
    exact ⟨b, hb⟩
  have key : ∀ X : List Expr, (∀ q, andD X = some q →
      pevalE ((l ++ ρx) ++ ρo) q = some (.BoolV true)) →
      ∀ e ∈ X, pevalE ((l ++ ρx) ++ ρo) e = some (.BoolV true) := fun X h e he =>
    pevalAnd_true (by rw [← pevalE_and]; exact h _ (andD_ne (List.ne_nil_of_mem he))) e he
  have hht : O.params_have_types R.program (.Env [] E) xs2 ps0 = true := by
    refine hhv E fun x0 q0 ys hm env' h1 h2 => ?_
    obtain ⟨q', hq', b, hb, eb⟩ := hdb x0 q0 ys hm
    have hbt := key _ hprem (inlineP R.funs q')
      (List.mem_map.mpr ⟨q', List.mem_filterMap.mpr ⟨(x0, q0, ys), hm, hq'⟩, rfl⟩)
    rw [hb] at hbt
    simp only [Option.some.injEq, Value.BoolV.injEq] at hbt
    subst hbt
    exact ⟨1, eb env' h1 h2 1 (by omega)⟩
  -- the refinement of the result
  obtain ⟨bs, hbs, htr⟩ := ht1 hht
  obtain ⟨hw_hrh, hrh⟩ := (refHolds_of_has_type hO hTW _ htr).1
  rw [(hTW.so hO).holds _ _ _ hw_hrh] at hrh
  simp only [decide_eq_true_eq, Bool.and_eq_true] at hrh
  obtain ⟨fuel, w0, hev, hw0⟩ := hrh
  generalize hE3 : env_bind (Env.Env [] (append_env bs E)) y r1 = env3 at hev
  have h3y : lookup_var (env_vars env3) y = .Ok r1 := by
    rw [← hE3]; simp [env_bind, env_vars, lookup_var]
  have h3o : ∀ o, o ≠ y → lookup_var (env_vars env3) o = lookup_var (append_env bs E) o := by
    intro o h1
    rw [← hE3]
    simp only [env_bind, env_vars]
    rw [lookup_var]
    split
    · next h => exact absurd (by simpa using h) h1
    · rfl
  have hbsz : ∀ x0 w, ((param_ids ps0).zip xs2).lookup x0 = some w →
      lookup_var bs x0 = .Ok w := by
    intro x0 w hw
    obtain ⟨w', hw'⟩ := bind_all_mem hbs (lookup_zip_mem hw)
    obtain ⟨hz', -, -⟩ := bind_all_lookup hbs hw'
    rw [hw] at hz'
    cases hz'
    exact hw'
  have h3p : ∀ x0 w, ((param_ids ps0).zip xs2).lookup x0 = some w →
      lookup_var (env_vars env3) x0 = .Ok w := by
    intro x0 w hw
    have hxy : x0 ≠ y := fun he => hy2 (he ▸ lookup_zip_mem hw)
    rw [h3o x0 hxy]
    exact lookup_append_env_ok (hbsz x0 w hw)
  let env4 : Env := .Env (env_types env3)
    (append_env (l.map fun xv => .Binding xv.1 xv.2) (env_vars env3))
  have hev4 : eval O R.program true fuel env4 p' = .Ok w0 := by
    rw [eval_rwT (env1 := env3) (env2 := env4) rfl
      (fun x0 hx0 => by simp only [env4, env_vars]; exact lookup_binds_none (hl2 x0 hx0))
      (hzE env3 (tupsOf ps0) (fun _ h => h) (fun z0 ws _ hws => h3p z0 _ hws)) p p' hp']
    exact hev
  refine eval_pevalA_holds p' hp ?_ hev4 hw0
  intro x' hx'v w hx
  by_cases hxs : x' ∈ sl.map (·.1)
  · obtain ⟨i, hi⟩ := hlv x' hxs
    have hx4 : lookup_var (env_vars env4) x' = .Ok (.IntV i) := by
      simp only [env4, env_vars]; exact lookup_binds_some hi
    rw [hx4] at hx
    cases hx
    exact ⟨by rw [List.lookup_append, List.lookup_append, hi]; rfl, .inl ⟨i, rfl⟩⟩
  have hx3 : lookup_var (env_vars env3) x' = .Ok w := by
    rw [← hx]; simp only [env4, env_vars]; exact (lookup_binds_none (hl2 x' hxs)).symm
  by_cases hxy : x' = y
  · subst hxy
    rw [h3y] at hx3
    cases hx3
    refine ⟨?_, hIB⟩
    rw [List.lookup_append, List.lookup_append, hl2 _ hxs, hρxp _ hy1, lookup_zip_none hy2]
    simp
  rw [h3o x' hxy] at hx3
  rcases lookup_append_env hx3 with hb | ⟨hnb, hE'⟩
  · obtain ⟨hzl, hmem, -⟩ := bind_all_lookup hbs hb
    rcases hpv x' hx'v with h | h | h | h
    · exact absurd h hxy
    · refine ⟨?_, .inl (hInt x' w hzl h)⟩
      rw [List.lookup_append, List.lookup_append, hl2 _ hxs, hρxp _ (hnc _ hmem),
        hagr x' (.inl h), hzl]
      rfl
    · exact absurd h hxs
    · exact absurd hmem (hon x' h).2
  · have hnp : x' ∉ param_ids ps0 := fun hmem => by
      obtain ⟨w', hw'⟩ := bind_all_mem hbs hmem
      exact hnb w' hw'
    rcases hpv x' hx'v with h | h | h | h
    · exact absurd h hxy
    · exact absurd (intsP_mem_ids h) hnp
    · exact absurd h hxs
    · obtain ⟨j, hj, hEj⟩ := hEo x' h
      rw [hEj] at hE'
      cases hE'
      refine ⟨?_, .inl ⟨j, rfl⟩⟩
      rw [List.lookup_append, List.lookup_append, hl2 _ hxs, hρxp _ (hon x' h).1,
        lookup_zip_none hnp]
      simp only [Option.none_or, List.lookup_cons, show (x' == y) = false from by simpa using hxy]
      exact hj

/-- What `raOk_fnRefM` asks of a result `v` of the function `g1` of the refinement `e` of
`Link.fnRefM`, at the code of the value `hv` of the variable and the arguments `as`: the
predicates of the parameters have values, and where they hold, the refinement holds of `v`. They
don't mention the first parameter, so that it may have any value `c`. -/
theorem fnRefM_res {O : Oracle} (hO : O.Sound) {R : InputRead} (hC : ClassCodes O R.program cd)
    {r : TermSteps} {L : Link} (hTW : O.TypingWF R.program) {bs0 : List Binding}
    {g1 z : Id} {T : Ty} {zp : List SelStep} {e : AppRef} (he : L.fnRefM R r g1 T z zp = some e)
    {hv : Value}
    (hvt : FunTypedE O R (tyEnv T bs0) T hv) {gh : List Value → Result Value}
    (hgh : appGraph cd O R L (codesT O R.program cd) (dataOf r) g1 = some gh) {c : Value} {as : List Value} {v : Value}
    {U : Ty} (hv' : gh (.IntV (cd U hv) :: as) = .Ok v)
    (hUz : erase U = erase T ∨ erase U = erase (L.dTy R g1)) (hlen : (c :: as).length = e.xs.length) :
    (∀ q, e.d = some q → ∃ b,
      pevalE ((selValsA e.sels (e.xs.zip (c :: as)) ++ e.xs.zip (c :: as)) ++ []) q =
        some (.BoolV b)) ∧
    ((∀ q, e.d = some q →
        pevalE ((selValsA e.sels (e.xs.zip (c :: as)) ++ e.xs.zip (c :: as)) ++ []) q =
          some (.BoolV true)) →
      pevalE ((selValsA e.sels (e.xs.zip (c :: as)) ++ e.xs.zip (c :: as)) ++ (e.y, v) :: [])
        e.p = some (.BoolV true)) := by
  unfold Link.fnRefM at he
  split at he
  swap
  · cases he
  next Ts y B p =>
  split at he
  swap
  · cases he
  next d hns =>
  split at he
  swap
  · cases he
  next hc =>
  simp only [Option.some.injEq] at he
  subst he
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    bne_iff_ne, ne_eq, Bool.or_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB, hcl⟩, hp⟩, hy1⟩, hy2⟩, hcn⟩, hnd⟩, hysn⟩, hsnd⟩, hsna⟩, hf1⟩,
    hsg⟩ := hc
  have hTs := fnPsAux_types 0 Ts
  generalize fnPsAux 0 Ts = ps0 at hns hy2 hcn hnd hysn hsnd hsna hTs hlen ⊢
  subst hTs
  have hbase := piNamesT_base (fun T h => argOkF_base h) hns
  simp only [tyEnv, hcl, ↓reduceIte] at hvt
  generalize hE0 : ([] : List Binding) = E at hvt
  generalize hρo0 : ([] : List (Id × Value)) = ρo
  have hg0T : L.appTy R g1 = some (.FunctionType ((param_types ps0).map baseTy) B) := by
    rw [appAt_appTy hf1, plainTy_refIB _ _ _ hB]
  have hBe : erase B = B := by revert hB; cases B <;> simp [intOrBool, erase]
  have hUe : erase U = .FunctionType (erase_all (param_types ps0)) B := by
    rcases hUz with h | h <;> rw [h]
    · simp only [erase, hBe]
    · simp only [Link.dTy, hg0T, Option.getD_some, erase, erase_all_baseTy, hBe]
  rw [appGraph_app hg0T (fnRes_ib hB), Option.some.injEq] at hgh
  subst hgh
  obtain ⟨w2, r1, xs2, hbw2, hvk2, hxs2A, ⟨fuel1, ha1⟩, hr1, hlow, hxs2S, -⟩ := appFun_okA hv'
  have hxs2 := args_ofTy (args_of_argT hxs2A)
  have hUb : erase (.FunctionType ((param_types ps0).map baseTy) B) =
      .FunctionType (erase_all (param_types ps0)) B := by
    simp only [erase, erase_all_baseTy, hBe]
  obtain ⟨fuel1, ha1⟩ := app_of_codeC hO hTW hC hbw2
    (typedCodeOf_cd (hUe.trans hUb.symm) (by
      have h := (funTyped_funPlain hO hvt).2
      simp only [erase, hBe] at h
      rw [hUb]; exact h)) hUb hB
    (by have := trl_of_forall2 hxs2S; rwa [erase_all_baseTy] at this) ha1
  have hys := ofTys_of_base hxs2
  have ht1 := ((hvt.2.2 xs2 (argOfs_of_base (args_of_argT hxs2A))).answer hTW fuel1 r1 ha1).2
  obtain ⟨hIB, hvr⟩ := lower_intOrBool hB hr1 hlow
  subst hvr
  -- the values of the arguments
  have hlen' : as.length = (param_ids ps0).length := by simpa using hlen
  have hTup := tup_args hxs2 hnd
  have hInt : ∀ x0 w, ((param_ids ps0).zip xs2).lookup x0 = some w →
      x0 ∈ intsP ps0 → ∃ i, w = .IntV i := fun x0 w h =>
    (args_shapeO hxs2 hnd x0 w h).1
  have hagr := vks_agree hxs2 hvk2 hnd
  simp only [List.zip_cons_cons]
  generalize hsl : selsOf (tupsOf ps0) = sl at hns hysn hsnd hsna ⊢
  generalize hρx : (("$code", c) :: (param_ids ps0).zip as) = ρx
  have hρxp : ∀ x0, x0 ≠ "$code" → ρx.lookup x0 = ((param_ids ps0).zip as).lookup x0 := by
    intro x0 h0
    rw [← hρx]
    simp [List.lookup_cons, show (x0 == "$code") = false from by simpa using h0]
  have hnc : ∀ x0, x0 ∈ param_ids ps0 → x0 ≠ "$code" := fun x0 h he => hcn (he ▸ h)
  generalize hl : selValsA sl ρx = l
  have hVk : ∀ e p, selV1 ρx e = some p → p.1 = e.1 := by
    intro ⟨a1, a2, a3⟩ p hp; exact (selV1_spec hp).1
  have hsel : ∀ n0, n0 ∈ sl.map (·.1) → ∃ z0 k0 j, (tupsOf ps0).lookup z0 = some k0 ∧ j < k0 ∧
      n0 = selNm z0 (j + 1) ∧ (n0, z0, j) ∈ sl := by
    intro n0 hn0
    obtain ⟨⟨n1, z1, j1⟩, hm, rfl⟩ := List.mem_map.mp hn0
    have hm' := hm
    rw [← hsl] at hm'
    obtain ⟨k1, hk1, hj1, rfl⟩ := mem_selsOf'.mp hm'
    exact ⟨z1, k1, j1, tupsOf_lookup hnd hk1, hj1, rfl, hm⟩
  have hl1 : ∀ z0 k0, (tupsOf ps0).lookup z0 = some k0 → ∀ ws,
      ((param_ids ps0).zip xs2).lookup z0 = some (.TupleV ws) → ∀ j, j < k0 →
      l.lookup (selNm z0 (j + 1)) = ws[j]? := by
    intro z0 k0 hk ws hws j hj
    rw [← hl, lookup_selVals hsnd (by rw [← hsl]; exact mem_selsOf'.mpr ⟨k0, lookup_mem' hk, hj, rfl⟩)]
    simp only [selV1]
    rw [hρxp z0 (hnc z0 (lookup_zip_mem hws)), hagr z0 (.inr ⟨k0, hk⟩), hws]
    simp [Option.map_map, Function.comp_def]
  have hl2 : ∀ x0, x0 ∉ sl.map (·.1) → l.lookup x0 = none := by
    intro x0 hx; rw [← hl]; exact lookup_filterMap_none hVk hx
  -- a component of a tuple argument is an integer, which `l` gives it
  have hlv : ∀ n0, n0 ∈ sl.map (·.1) → ∃ i, l.lookup n0 = some (.IntV i) := by
    intro n0 hn0
    obtain ⟨z0, k0, j, hk, hj, rfl, -⟩ := hsel n0 hn0
    obtain ⟨ws, hws, hwl, hwI⟩ := hTup z0 k0 hk
    obtain ⟨w, hw⟩ : ∃ w, ws[j]? = some w :=
      ⟨ws[j]'(by omega), List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨i, rfl⟩ := hwI w (List.mem_of_getElem? hw)
    exact ⟨i, by rw [hl1 z0 k0 hk ws hws j hj, hw]⟩
  -- the variables of the components in an environment of the tuples
  have hzE : ∀ (env1 : Env) (zq : List (Id × Nat)), (∀ zk ∈ zq, zk ∈ tupsOf ps0) →
      (∀ z0 ws, (∃ k0, (z0, k0) ∈ zq) → ((param_ids ps0).zip xs2).lookup z0 = some (.TupleV ws) →
        lookup_var (env_vars env1) z0 = .Ok (.TupleV ws)) →
      ∀ z0 k0, zq.lookup z0 = some k0 → ∃ ws,
        lookup_var (env_vars env1) z0 = .Ok (.TupleV ws) ∧
        ∀ i : Int, 1 ≤ i → i ≤ k0 →
          lookup_var (env_vars (.Env (env_types env1)
            (append_env (l.map fun xv => .Binding xv.1 xv.2) (env_vars env1))))
            (selNm z0 i.toNat) = nth ws i := by
    intro env1 zq hzq h1 z0 k0 hk
    have hm := lookup_mem' hk
    have hk' := tupsOf_lookup hnd (hzq _ hm)
    obtain ⟨ws, hws, hwl, -⟩ := hTup z0 k0 hk'
    refine ⟨ws, h1 z0 ws ⟨k0, hm⟩ hws, fun i i1 i2 => ?_⟩
    obtain ⟨w, hw, hn⟩ := nth_some ws i i1 (by rw [hwl]; exact i2)
    rw [hn]
    have hi : i.toNat = (i - 1).toNat + 1 := by omega
    rw [hi]
    simp only [env_vars]
    exact lookup_binds_some (by rw [hl1 z0 k0 hk' ws hws _ (by omega)]; exact hw)
  -- the predicate of the refined parameter, of the parameters `ys`, where there is one
  have hdx : ∀ q ys, piOkM R ps0 (sl.map (·.1)) [] ys q = true →
      (∀ y0 ∈ ys, ∃ w, ((param_ids ps0).zip xs2).lookup y0 = some w) →
      ∃ q', rwT (zsIn (tupsOf ps0) ys) (sl.map (·.1)) q = some q' ∧ ∃ b,
      pevalE ((l ++ ρx) ++ ρo) (inlineP R.funs q') = some (.BoolV b) ∧
      ∀ env', (∀ x0 w, x0 ∈ ys → ((param_ids ps0).zip xs2).lookup x0 = some w →
          lookup_var (env_vars env') x0 = .Ok w) →
        (∀ o, o ∉ param_ids ps0 → lookup_var (env_vars env') o = lookup_var E o) →
        ∀ fuel, 0 < fuel → eval O R.program true fuel env' q = .Ok (.BoolV b) := by
    intro q ys hq hys
    unfold piOkM at hq
    split at hq
    swap
    · cases hq
    next q' hq' =>
    refine ⟨q', hq', ?_⟩
    have hin : ∀ env', (∀ x0 w, x0 ∈ ys → ((param_ids ps0).zip xs2).lookup x0 = some w →
          lookup_var (env_vars env') x0 = .Ok w) →
        (∀ o, o ∉ param_ids ps0 → lookup_var (env_vars env') o = lookup_var E o) →
        ∀ x0 ∈ intsOf ps0 ys ++ (selsOf (zsIn (tupsOf ps0) ys)).map (·.1) ++
          [], ∃ j, ((l ++ ρx) ++ ρo).lookup x0 = some (.IntV j) ∧
            lookup_var (env_vars (.Env (env_types env')
              (append_env (l.map fun xv => .Binding xv.1 xv.2) (env_vars env')))) x0 =
              .Ok (.IntV j) := by
      intro env' h1 h2 x0 hx0
      simp only [List.mem_append] at hx0
      rcases hx0 with (hx0 | hx0) | hx0
      · -- an integer parameter
        simp only [intsOf, List.mem_filter, decide_eq_true_eq] at hx0
        obtain ⟨hx0, hnt⟩ := hx0
        obtain ⟨w, hw⟩ := hys x0 hx0
        obtain ⟨i, rfl⟩ := hInt x0 w hw hnt
        have hmem := lookup_zip_mem hw
        have hxs : x0 ∉ sl.map (·.1) := fun hm => (hsna x0 hm).2 hmem
        refine ⟨i, ?_, ?_⟩
        · rw [List.lookup_append, List.lookup_append, hl2 x0 hxs, hρxp x0 (hnc x0 hmem),
            hagr x0 (.inl hnt), hw]
          rfl
        · simp only [env_vars]
          rw [lookup_binds_none (hl2 x0 hxs)]
          exact h1 x0 _ hx0 hw
      · -- a component of a tuple
        obtain ⟨⟨n1, z1, j1⟩, hm, rfl⟩ := List.mem_map.mp hx0
        obtain ⟨k1, hk1, hj1, rfl⟩ := mem_selsOf'.mp hm
        simp only [zsIn, List.mem_filter] at hk1
        have hn : selNm z1 (j1 + 1) ∈ sl.map (·.1) := by
          rw [← hsl]
          exact List.mem_map.mpr ⟨_, mem_selsOf'.mpr ⟨k1, hk1.1, hj1, rfl⟩, rfl⟩
        obtain ⟨i, hi⟩ := hlv _ hn
        refine ⟨i, ?_, ?_⟩
        · rw [List.lookup_append, List.lookup_append, hi]; rfl
        · simp only [env_vars]; exact lookup_binds_some hi
      · simp at hx0
    have hall : ∀ env', (∀ x0 w, x0 ∈ ys → ((param_ids ps0).zip xs2).lookup x0 = some w →
          lookup_var (env_vars env') x0 = .Ok w) →
        (∀ o, o ∉ param_ids ps0 → lookup_var (env_vars env') o = lookup_var E o) →
        ∃ b, pevalE ((l ++ ρx) ++ ρo) (inlineP R.funs q') = some (.BoolV b) ∧
          ∀ fuel, 0 < fuel → eval O R.program true fuel env' q = .Ok (.BoolV b) := by
      intro env' h1 h2
      obtain ⟨b, hb, eb⟩ := pDomIn_eval (O := O) (cs := R.ctors) (ss := R.sorts)
        (is := R.interps) (eqs := if R.extEq then .ExtensionalEquality else .NoFunctionEquality)
        (ft := if R.total then .TotalFunctions else .PartialFunctions) (hin env' h1 h2) q' hq
      refine ⟨b, hb, fun fuel hf => ?_⟩
      rw [← eval_rwT (O := O) (P := R.program) (fuel := fuel) (env1 := env')
        (env2 := .Env (env_types env')
          (append_env (l.map fun xv => .Binding xv.1 xv.2) (env_vars env'))) rfl
        (fun x0 hx0 => by simp only [env_vars]; exact lookup_binds_none (hl2 x0 hx0))
        (hzE env' _ (fun zk hzk => (List.mem_filter.mp hzk).1)
          (fun z0 ws ⟨k0, hk0⟩ hws => h1 z0 _ (of_decide_eq_true (List.mem_filter.mp hk0).2)
            hws)) q q' hq']
      exact eb fuel hf
    obtain ⟨b, hb, -⟩ := hall (.Env [] (append_env
        (((param_ids ps0).zip xs2).map fun xv => .Binding xv.1 xv.2) E))
      (fun x0 w _ hw => by simpa [env_vars] using lookup_binds_some hw)
      (fun o ho' => by simpa [env_vars] using lookup_binds_none (lookup_zip_none ho'))
    refine ⟨b, hb, fun env' h1 h2 => ?_⟩
    obtain ⟨b', hb', eb'⟩ := hall env' h1 h2
    rw [hb] at hb'
    simp only [Option.some.injEq, Value.BoolV.injEq] at hb'
    subst hb'
    exact eb'
  have hsB : List.Forall₂ (fun a T => ArgT O R (L.argTyped R) a (baseTy T)) xs2 (param_types ps0) :=
    List.forall₂_map_right_iff.mp hxs2A
  obtain ⟨hds, hhv⟩ := piNamesT_spec1 hO hTW (A := ArgT O R (L.argTyped R))
    (fun T h => ⟨fun _ _ ha => has_type_argOkF hO hTW h ha, argOkF_base h⟩) hns hsB
    hnd
  have hdb : ∀ x0 q0 ys, (x0, q0, ys) ∈ d → ∃ q',
      rwT (zsIn (tupsOf ps0) (ys.take 1)) (sl.map (·.1)) q0 = some q' ∧ ∃ b,
      pevalE ((l ++ ρx) ++ ρo) (inlineP R.funs q') = some (.BoolV b) ∧
      ∀ w, ((param_ids ps0).zip xs2).lookup x0 = some w → ∀ fuel, 0 < fuel →
        eval O R.program true fuel (env_bind (.Env [] E) x0 w) q0 = .Ok (.BoolV b) := by
    intro x0 q0 ys hm
    obtain ⟨hok, hys1, w0, hw0⟩ := hds x0 q0 ys hm
    obtain ⟨q', hq', b, hb, eb⟩ := hdx q0 (ys.take 1) hok (fun y0 h => by
      rw [hys1, List.mem_singleton] at h
      subst h
      exact ⟨w0, hw0⟩)
    refine ⟨q', hq', b, hb, fun w hw fuel hf => eb _ (fun x1 w1 hx1 hw1 => ?_) (fun o ho => ?_) fuel hf⟩
    · rw [hys1, List.mem_singleton] at hx1
      subst hx1
      rw [hw] at hw1
      cases hw1
      simp [env_bind, env_vars, lookup_var]
    · have hox : o ≠ x0 := fun he => ho (he ▸ lookup_zip_mem hw)
      simp [env_bind, env_vars, lookup_var, hox]
  refine ⟨?_, fun hprem => ?_⟩
  · intro q hq
    obtain rfl := andD_some hq
    rw [pevalE_and]
    apply pevalAnd_bool
    intro e he
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp he
    obtain ⟨⟨x0, q0, ys⟩, hm, hr⟩ := List.mem_filterMap.mp hq'
    obtain ⟨q'', hq'', b, hb, -⟩ := hdb x0 q0 ys hm
    simp only at hr
    rw [hq''] at hr
    cases hr
    exact ⟨b, hb⟩
  have key : ∀ X : List Expr, (∀ q, andD X = some q →
      pevalE ((l ++ ρx) ++ ρo) q = some (.BoolV true)) →
      ∀ e ∈ X, pevalE ((l ++ ρx) ++ ρo) e = some (.BoolV true) := fun X h e he =>
    pevalAnd_true (by rw [← pevalE_and]; exact h _ (andD_ne (List.ne_nil_of_mem he))) e he
  have hht : O.have_types R.program (.Env [] E) xs2 (param_types ps0) = true := by
    refine hhv E fun x0 q0 ys hm w hw => ?_
    obtain ⟨q', hq', b, hb, eb⟩ := hdb x0 q0 ys hm
    have hbt := key _ hprem (inlineP R.funs q')
      (List.mem_map.mpr ⟨q', List.mem_filterMap.mpr ⟨(x0, q0, ys), hm, hq'⟩, rfl⟩)
    rw [hb] at hbt
    simp only [Option.some.injEq, Value.BoolV.injEq] at hbt
    subst hbt
    exact ⟨1, eb w hw 1 (by omega)⟩
  -- the refinement of the result
  obtain ⟨hw_hrh, hrh⟩ := (refHolds_of_has_type hO hTW _ (ht1 hht)).1
  rw [(hTW.so hO).holds _ _ _ hw_hrh] at hrh
  simp only [decide_eq_true_eq, Bool.and_eq_true] at hrh
  obtain ⟨fuel, w0, hev, hw0⟩ := hrh
  refine eval_pevalEB_holds ?_ p hp hev hw0
  intro x' w hx
  simp only [env_bind, env_vars] at hx
  rw [lookup_var] at hx
  split at hx
  · next hxy =>
    subst hxy
    simp only [Result.Ok.injEq] at hx
    subst hx
    refine ⟨?_, hIB⟩
    rw [List.lookup_append, List.lookup_append, hl2 _ hysn, hρxp _ hy1, lookup_zip_none hy2]
    simp
  · next hxy =>
    rw [← hE0] at hx
    simp [lookup_var] at hx

/-- The shape of the refinements of `Link.fnRefM`: of the calls of `g1`, whose first parameter,
the code, is the term down the path `zp` of selections from the variable `z` of the query, with no
other variables of the query, at a function that applies function values of the type `T` that the functions of the query of its name take codes first. -/
theorem fnRefM_shape {L : Link} {R : InputRead} {r : TermSteps} {g1 z : Id} {T : Ty}
    {zp : List SelStep} {e : AppRef} (he : L.fnRefM R r g1 T z zp = some e) :
    e.g = g1 ∧ e.xs = "$code" :: e.xs.tail ∧ e.x = "$code" ∧ e.hs = [] ∧ e.zp = zp ∧ e.z = z ∧
      e.os = [] ∧
      (∀ s ∈ sigsR r, s.name ≠ g1 ∨ codeFirst s = true) ∧
      (∃ Ts B, intOrBool B = true ∧ L.appTy R g1 = some (.FunctionType Ts B)) ∧
      isFunArrow (plainTy T) = true ∧ isFnTy T = true := by
  unfold Link.fnRefM at he
  split at he
  swap
  · cases he
  next Ts y B p =>
  split at he
  swap
  · cases he
  next d hns =>
  split at he
  swap
  · cases he
  next hc =>
  simp only [Option.some.injEq] at he
  subst he
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    bne_iff_ne, ne_eq, Bool.or_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hf1⟩, hsg⟩ := hc
  have hbase := piNamesT_base (fun T h => argOkF_base h) hns
  rw [fnPsAux_types] at hbase
  have hfun : isFunArrow (plainTy (.FunctionType Ts (.RefinementType y B p))) = true := by
    rw [plainTy_refIB _ _ _ hB]
    rfl
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun s hs => ?_,
    ⟨_, B, hB, by rw [appAt_appTy hf1, plainTy_refIB _ _ _ hB]⟩, hfun, rfl⟩
  rcases hsg s hs with h | h
  · exact .inl h
  · exact .inr h

/-- The refinement of the results of the applications of a function value of a type of
parameters of `argOk` types (`Link.fnRefM`) holds where its variable of the query is the code
of a value of the type: an application that has a value has that of the application of the value,
which is of the type of its result, where the refinements of the refined parameters hold. -/
theorem raOk_fnRefM {O : Oracle} (hO : O.Sound) {R : InputRead} (hC : ClassCodes O R.program cd) {r : TermSteps} {L : Link}
    {P : Program} (hTW : O.TypingWF R.program) {env : Env} {bs0 : List Binding}
    (_hK : ∀ c tps d tps' c', (L.sig R).ctors c tps = some c' →
      (L.sig R).ctors d tps' = some c' → c = d)
    {g1 z : Id} {T : Ty} {zp : List SelStep} {e : AppRef} (he : L.fnRefM R r g1 T z zp = some e)
    (hz : FnAt cd O R L (dataOf r) (tyEnv T bs0) env g1 T z zp) :
    RaOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O P (dataOf r) (sigsR r) env [e] := by
  intro e' he'
  rw [List.mem_singleton] at he'
  subst he'
  obtain ⟨⟨w0z, hz0⟩, hzz⟩ := hz
  obtain ⟨hg, hxs, hx, hhs, hzp, hz', hos, hsg, ⟨Ts, B, hB, hgT⟩, -⟩ := fnRefM_shape he
  refine ⟨⟨_, hz' ▸ hz0⟩, [], by rw [hos]; exact List.Forall₂.nil, ?_⟩
  intro s hs hsn n vs v hvs hv' hlen w' hw' hch
  rw [hhs, hzp] at hch
  obtain ⟨w00, hw00, w01, hp01, htr'⟩ := hch
  rw [hz'] at hw00
  obtain ⟨hv, Uz, hw01, hUz, hvt⟩ := hzz w00 w01 hw00 hp01
  subst hw01
  have hsg' := (hsg s hs).resolve_left (not_not.mpr (hsn.trans hg))
  obtain ⟨c, as, rfl, hc0⟩ : ∃ c as, vs = c :: as ∧ HasV (dataOf r) c .IntegerType := by
    unfold codeFirst at hsg'
    split at hsg'
    · next n0 rest hp =>
      rw [hp] at hvs
      cases hvs with
      | cons h1 _ => exact ⟨_, _, rfl, h1⟩
    · cases hsg'
  rw [hxs, hx] at hw'
  simp only [List.zip_cons_cons, List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hw'
  subst hw'
  obtain ⟨k, rfl⟩ := hasV_int hc0
  simp only [trV] at htr'
  cases htr'
  replace hv' := hv'.call_of_head (by intro _ _ _ h; cases h)
  rw [hsn, hg] at hv'
  have hn0 : ¬ n ≤ 0 := by
    intro h0; rw [fcallA, dite_eq_left h0] at hv'; cases hv'
  have hgh : appGraph cd O R L (codesT O R.program cd) (dataOf r) g1 =
      some (appFun cd O R (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L) L.τ L.τs L.μ (L.ds R) L.fg (L.cg R) (L.argTyped R) (L.argsW cd O R (codesT O R.program cd) Ts) Ts B) :=
    appGraph_app hgT (fnRes_ib hB)
  rw [fcall_graph hgh hn0] at hv'
  exact fnRefM_res hO hC hTW he hvt hgh hv' hUz hlen

/-- The refinements of the results of the applications of the variables of function values
hold where the variables of the query of those of the input are the codes of their values, of
their types. -/
theorem raOk_link1 {O : Oracle} (hO : O.Sound) {R : InputRead} (hC : ClassCodes O R.program cd) {r : TermSteps} {L : Link}
    {P : Program} (hTW : O.TypingWF R.program) {env : Env} {bs0 : List Binding}
    (hK : ∀ c tps d tps' c', (L.sig R).ctors c tps = some c' →
      (L.sig R).ctors d tps' = some c' → c = d)
    (hz : ∀ x z g T', L.ρ.lookup x = some z → L.ψ.lookup x = some g →
      R.funTys.lookup x = some T' → R.vars.lookup x = some (plainTy T') →
      isFunArrow (plainTy T') = true → isFnTy T' = true → ∃ v,
        lookup_var (env_vars env) z = .Ok (.IntV (cd (L.xCodeTy R x) v)) ∧
        FunTypedE O R (tyEnv T' bs0) T' v) :
    RaOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O P (dataOf r) (sigsR r) env (L.appRefs1 R r) := by
  intro e he
  obtain ⟨⟨x, g1⟩, hm, he'⟩ := List.mem_filterMap.mp he
  simp only at he'
  split at he'
  swap
  · cases he'
  next T' T z hfT hvT hzx =>
  split at he'
  swap
  · cases he'
  next hTT =>
  simp only [Bool.and_eq_true, beq_iff_eq] at hTT
  obtain ⟨hTT, hg1⟩ := hTT
  have hTT' := Inox.Lowered.tyEq_eq _ _ _ hTT
  subst hTT'
  have hpr := he'
  unfold Link.fnRefM at hpr
  split at hpr
  swap
  · cases hpr
  next Ts' y B p =>
  split at hpr
  swap
  · cases hpr
  next d hns =>
  split at hpr
  swap
  · cases hpr
  next hc =>
  simp only [Bool.and_eq_true] at hc
  have hB := hc.1.1.1.1.1.1.1.1.1.1.1
  have hbase := piNamesT_base (fun T h => argOkF_base h) hns
  rw [fnPsAux_types] at hbase
  have hfun : isFunArrow (plainTy (.FunctionType Ts' (.RefinementType y B p))) = true := by
    rw [plainTy_refIB _ _ _ hB]
    rfl
  obtain ⟨v, hz1, hz2⟩ := hz x z g1 _ hzx hg1 hfT hvT hfun rfl
  exact raOk_fnRefM hO hC hTW hK he'
    (fnAt_nil ⟨v, _, hz1, .inr (by simp only [Link.xCodeTy, hg1]), hz2⟩) e List.mem_cons_self

/-- The refinements of the results of the applications of the variables of function values
hold where the variables of the query of those of the input are the codes of their values, of
their types: an application that has a value has that of the application of the value of the
variable, which is of the type of its result. -/
theorem raOk_linkPi {O : Oracle} (hO : O.Sound) {R : InputRead} (hC : ClassCodes O R.program cd) {r : TermSteps} {L : Link}
    {P : Program} (hTW : O.TypingWF R.program) {env : Env} {bs0 : List Binding}
    (hK : ∀ c tps d tps' c', (L.sig R).ctors c tps = some c' →
      (L.sig R).ctors d tps' = some c' → c = d)
    (hz : ∀ x z g T', L.ρ.lookup x = some z → L.ψ.lookup x = some g →
      R.funTys.lookup x = some T' → R.vars.lookup x = some (plainTy T') →
      isFunArrow (plainTy T') = true → isFnTy T' = true → ∃ v,
        lookup_var (env_vars env) z = .Ok (.IntV (cd (L.xCodeTy R x) v)) ∧
        FunTypedE O R (tyEnv T' bs0) T' v)
    (ho : ∀ o z, L.ρ.lookup o = some z → R.vars.lookup o = some .IntegerType → ∃ i,
      lookup_var (env_vars env) z = .Ok (.IntV i) ∧ lookup_var bs0 o = .Ok (.IntV i))
    (hF : ∀ b z T0, L.ρ.lookup b = some z → R.vars.lookup b = some T0 →
      (smKind L.τ (L.ds R) T0).isNone = true → (wrapTy L.τ T0).isNone = true →
      isFunArrow T0 = false → ∀ p T' zp zp' g, pathTy R 1000 p = some T' →
      selPathOf R (L.sig R).cmap (dataOf r) 1000 p = some (b, zp) →
      L.tdPath (dataOf r) z T0 zp = some zp' →
      isArrow T' = true →
      FnAt cd O R L (dataOf r) (tyEnv T' bs0) env g T' z zp') :
    RaOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O P (dataOf r) (sigsR r) env (L.appRefsPi R r) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  swap
  · -- a function value down a path of selections of a variable of the input
    obtain ⟨⟨b, Tb⟩, -, he⟩ := List.mem_flatMap.mp he
    simp only at he
    split at he
    swap
    · cases he
    next z T0 hzb hbT =>
    split at he
    swap
    · cases he
    next hc =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨⟨hfun, hsk⟩, hw⟩ := hc
    obtain ⟨p, -, he2⟩ := List.mem_flatMap.mp he
    clear he
    split at he2
    swap
    · cases he2
    next T' b' zp hpt hsp =>
    split at he2
    swap
    · cases he2
    next hc =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨rfl, hft⟩ := hc
    split at he2
    swap
    · cases he2
    next zp' htd =>
    obtain ⟨g1, -, hge⟩ := List.mem_filterMap.mp he2
    have hA := hF b' z T0 hzb hbT hsk hw hfun p T' zp zp' g1 hpt hsp htd hft
    cases hpi : L.piRefM R r g1 T' z zp' with
    | some e' =>
      rw [hpi, Option.some_or] at hge
      cases hge
      exact raOk_piRefM hO hC hTW hK hpi hA ho e List.mem_cons_self
    | none =>
      rw [hpi, Option.none_or] at hge
      exact raOk_fnRefM hO hC hTW hK hge hA e List.mem_cons_self
  obtain ⟨⟨x, g1⟩, hm, he'⟩ := List.mem_filterMap.mp he
  simp only at he'
  split at he'
  swap
  · cases he'
  next T' T z hfT hvT hzx =>
  split at he'
  swap
  · cases he'
  next hTT =>
  simp only [Bool.and_eq_true, beq_iff_eq] at hTT
  obtain ⟨hTT, hg1⟩ := hTT
  have hTT' := Inox.Lowered.tyEq_eq _ _ _ hTT
  subst hTT'
  have hpr := he'
  unfold Link.piRefM at hpr
  split at hpr
  swap
  · cases hpr
  next ps0 y B p =>
  split at hpr
  swap
  · cases hpr
  next d p' hns _ =>
  split at hpr
  swap
  · cases hpr
  next hc =>
  simp only [Bool.and_eq_true] at hc
  have hB := hc.1.1.1.1.1.1.1.1.1.1.1
  have hbase := piNamesT_base (fun T h => argOkF_base h) hns
  have hfun : isFunArrow (plainTy (.PiType ps0 (.RefinementType y B p))) = true := by
    rw [plainTy_piIB _ _ _ hB]
    rfl
  obtain ⟨v, hz1, hz2⟩ := hz x z g1 _ hzx hg1 hfT hvT hfun rfl
  exact raOk_piRefM hO hC hTW hK he'
    (fnAt_nil ⟨v, _, hz1, .inr (by simp only [Link.xCodeTy, hg1]), hz2⟩) ho _ List.mem_cons_self

/-- The refinements of the results of the applications of the witnesses of quantifiers over
function values hold where their variables of the query are the codes of values of their types. -/
theorem raOk_linkW {O : Oracle} (hO : O.Sound) {R : InputRead} (hC : ClassCodes O R.program cd) {r : TermSteps} {L : Link}
    {P : Program} (hTW : O.TypingWF R.program) {env : Env} {bs0 : List Binding}
    (hK : ∀ c tps d tps' c', (L.sig R).ctors c tps = some c' →
      (L.sig R).ctors d tps' = some c' → c = d)
    (hw : ∀ x z T', L.ω.lookup x = some z → (L.wkeys R).lookup z = some T' →
      (L.pre z).isNone = true → adtWitOk R L z = true → closedIn 100 [] T' = true →
      isArrow T' = true →
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).any (·.1 == z) = true → ∃ v U,
        lookup_var (env_vars env) z = .Ok (.IntV (cd U v)) ∧ erase U = erase T' ∧
        FunTypedE O R (tyEnv T' bs0) T' v)
    (ho : ∀ o z, L.ρ.lookup o = some z → R.vars.lookup o = some .IntegerType → ∃ i,
      lookup_var (env_vars env) z = .Ok (.IntV i) ∧ lookup_var bs0 o = .Ok (.IntV i)) :
    RaOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O P (dataOf r) (sigsR r) env (L.appRefsW R r) := by
  intro e he
  obtain ⟨⟨x, g1⟩, hm, he'⟩ := List.mem_filterMap.mp he
  simp only at he'
  split at he'
  swap
  · cases he'
  next z hzx =>
  split at he'
  swap
  · cases he'
  next T' T hT' hxT =>
  split at he'
  swap
  · cases he'
  next hc =>
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨hpre, hadt⟩, hcl⟩, hft⟩, hTT⟩, hq⟩ := hc
  have hTT' := Inox.Lowered.tyEq_eq _ _ _ hTT
  subst hTT'
  obtain ⟨wv, wU, hw1, hw2, hw3⟩ := hw x z T' hzx hT' hpre hadt hcl hft hq
  have hwz : FnAt cd O R L (dataOf r) (tyEnv T' bs0) env g1 T' z [] :=
    fnAt_nil ⟨wv, wU, hw1, .inl hw2, hw3⟩
  cases hpi : L.piRefM R r g1 T' z [] with
  | some e' =>
    rw [hpi, Option.some_or] at he'
    cases he'
    exact raOk_piRefM hO hC hTW hK hpi hwz ho e List.mem_cons_self
  | none =>
    rw [hpi, Option.none_or] at he'
    exact raOk_fnRefM hO hC hTW hK he' hwz e List.mem_cons_self

/-- The refinements of the results of the applications of the variables of function values and
of the applications of their results hold where the variables of the query of those of the
input are the codes of their values, of their types. -/
theorem raOk_link {O : Oracle} (hO : O.Sound) {R : InputRead} (hCC : ClassCd O R.program cd) {r : TermSteps} {L : Link}
    {P : Program} (hTW : O.TypingWF R.program) {env : Env} {bs0 : List Binding}
    (hK : ∀ c tps d tps' c', (L.sig R).ctors c tps = some c' →
      (L.sig R).ctors d tps' = some c' → c = d)
    (ho : ∀ o z, L.ρ.lookup o = some z → R.vars.lookup o = some .IntegerType → ∃ i,
      lookup_var (env_vars env) z = .Ok (.IntV i) ∧ lookup_var bs0 o = .Ok (.IntV i))
    (hz : ∀ x z g T', L.ρ.lookup x = some z → L.ψ.lookup x = some g →
      R.funTys.lookup x = some T' → R.vars.lookup x = some (plainTy T') →
      isFunArrow (plainTy T') = true → isFnTy T' = true → ∃ v,
        lookup_var (env_vars env) z = .Ok (.IntV (cd (L.xCodeTy R x) v)) ∧
        FunTypedE O R (tyEnv T' bs0) T' v)
    (hw : ∀ x z T', L.ω.lookup x = some z → (L.wkeys R).lookup z = some T' →
      (L.pre z).isNone = true → adtWitOk R L z = true → closedIn 100 [] T' = true →
      isArrow T' = true →
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).any (·.1 == z) = true → ∃ v U,
        lookup_var (env_vars env) z = .Ok (.IntV (cd U v)) ∧ erase U = erase T' ∧
        FunTypedE O R (tyEnv T' bs0) T' v)
    (hF : ∀ b z T0, L.ρ.lookup b = some z → R.vars.lookup b = some T0 →
      (smKind L.τ (L.ds R) T0).isNone = true → (wrapTy L.τ T0).isNone = true →
      isFunArrow T0 = false → ∀ p T' zp zp' g, pathTy R 1000 p = some T' →
      selPathOf R (L.sig R).cmap (dataOf r) 1000 p = some (b, zp) →
      L.tdPath (dataOf r) z T0 zp = some zp' →
      isArrow T' = true →
      FnAt cd O R L (dataOf r) (tyEnv T' bs0) env g T' z zp') :
    RaOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O P (dataOf r) (sigsR r) env (L.appRefsC R r) := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact raOk_link1 hO hCC.1 hTW hK hz e h
      · exact raOk_linkPi hO hCC.1 hTW hK hz ho hF e h
    · exact raOk_link2 hO hCC hTW hK hz e h
  · exact raOk_linkW hO hCC.1 hTW hK hw ho e h

/-- The refinements of the results of the applications of the variables of function values
that the link lowers to closures (`Link.appRefsT`) hold where the variables of the query of those
of the input are the closures that apply the codes of their values, of their types, through the
functions of `fnT`, and the functions of the query that apply function values are dispatchers
(`AppSig`) in a typing of the function values that types these closures: a dispatcher's
application of a function value of the SMT value of such a closure has the SMT value of the
application of the closure, which is the result of the function of `fnT` at the code. -/
theorem raOk_linkT {O : Oracle} (hO : O.Sound) {R : InputRead} (hC : ClassCodes O R.program cd)
    {r : TermSteps} {L : Link} {P : Program} (hTW : O.TypingWF R.program) {env : Env}
    {bs0 : List Binding}
    (hD : ∀ s ∈ freeSigs r, s.app = true →
      Inox.Bridge.AppSig (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O P (dataOf r) s)
    (hTy : ∀ h ps j As B, (param_ids ps).Nodup → (param_ids ps).length = As.length →
      linkHs R r L As B h → Inox.Bridge.FunTyping.ok (Inox.Lowered.mkClo h ps j) As B)
    (hzT : ∀ x z h n T', L.ρ.lookup x = some z → L.ψ.lookup x = some h →
      L.fnT.lookup h = some n → R.funTys.lookup x = some T' →
      R.vars.lookup x = some (plainTy T') → isFunArrow (plainTy T') = true → isFnTy T' = true →
      ∃ v U, lookup_var (env_vars env) z =
          .Ok (Inox.Lowered.mkClo h (Inox.Lowered.fnParams n) (cd U v)) ∧
        erase U = erase (L.dTy R h) ∧ FunTypedE O R (tyEnv T' bs0) T' v) :
    RaOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O P (dataOf r) (sigsR r) env (L.appRefsT R r) := by
  intro e' he'
  obtain ⟨⟨x, h⟩, -, he'⟩ := List.mem_flatMap.mp he'
  simp only at he'
  split at he'
  swap
  · cases he'
  next n T' T z hn hfT hvT hzx =>
  split at he'
  swap
  · cases he'
  next hTT =>
  simp only [Bool.and_eq_true, beq_iff_eq] at hTT
  obtain ⟨hTT, hh⟩ := hTT
  have hTT' := Inox.Lowered.tyEq_eq _ _ _ hTT
  subst hTT'
  split at he'
  swap
  · cases he'
  next e hfe =>
  obtain ⟨s, hsm, rfl⟩ := List.mem_map.mp he'
  obtain ⟨-, hsall⟩ := List.mem_filter.mp hsm
  obtain ⟨-, hxs, hx, hhs, hzp, hz', hos, -, ⟨Ts, B0, hB0, hgT⟩, hfun, hfn⟩ := fnRefM_shape hfe
  obtain ⟨v0, Uz, hz0, hUz, hvt⟩ := hzT x z h n T' hzx hh hn hfT hvT hfun hfn
  refine ⟨⟨_, hz' ▸ hz0⟩, [], by show List.Forall₂ _ e.os []; rw [hos]; exact .nil, ?_⟩
  intro s' hs' hsn' m vs v hvs hres hlen w' hw' hch
  have hd0 := List.all_eq_true.mp hsall s' hs'
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at hd0
  have hd : dispOk R r L h n s' = true := hd0.resolve_left (not_not.mpr hsn')
  have hd' := hd
  unfold dispOk at hd
  simp only [Bool.and_eq_true] at hd
  obtain ⟨⟨⟨happ, hret⟩, hnoeq⟩, hd⟩ := hd
  have hsF : s' ∈ freeSigs r := by
    rcases List.mem_append.mp hs' with h0 | h0
    · exact absurd (List.all_eq_true.mp hnoeq s' h0) (by simp)
    · exact h0
  have hAS := hD s' hsF happ
  split at hd
  swap
  · cases hd
  next As B rest Ts0 U hps hapT =>
  simp only [Bool.and_eq_true, beq_iff_eq] at hd
  obtain ⟨⟨⟨hAn, hrn⟩, hBm⟩, hrs⟩ := hd
  -- the dispatchers give integers, so the result of the type of `x` is one
  have hB0I : B0 = .IntegerType := by
    have hBI : B = .IntegerType := by revert hBm; cases B <;> simp
    rw [hBI] at hrs
    rw [hgT] at hapT
    simp only [Option.some.injEq, Ty.FunctionType.injEq] at hapT
    obtain ⟨-, rfl⟩ := hapT
    cases B0 <;> simp only [intOrBool, Bool.false_eq_true] at hB0
    · rfl
    · exact absurd hrs (by simp [resOk, resTyOk, isConvTy, Inox.Lowered.tyEq]; intro _; rfl)
  subst hB0I
  rcases hres with ⟨-, hc⟩ | ⟨-, f, xs, rfl, hf⟩
  · exact absurd hc (hAS.no_call _ _ _ _)
  change (e.xs.zip (f :: xs)).lookup e.x = some w' at hw'
  rw [hxs, hx] at hw'
  simp only [List.zip_cons_cons, List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hw'
  subst hw'
  change ChainV _ _ _ _ _ _ e.z e.zp e.hs f at hch
  rw [hhs, hzp, hz'] at hch
  obtain ⟨w0, hw0, w01, hp01, htr⟩ := hch
  rw [show w01 = w0 from hp01] at htr
  rw [hz0] at hw0
  cases hw0
  have hvs0 := hvs
  rw [hps] at hvs0
  obtain ⟨hf1, hxs1⟩ := List.forall₂_cons.mp hvs0
  have hw0V : HasV (dataOf r) (Inox.Lowered.mkClo h (Inox.Lowered.fnParams n) (cd Uz v0))
      (.FunctionType As B) := by
    have hfr : FragTys (dataOf r) As ∧ FragTy (dataOf r) B := by
      cases f with
      | ClosureV ps b E => exact hf1.1
      | _ => simp [HasV] at hf1
    exact ⟨hfr, hTy _ _ _ _ _ (Inox.Lowered.fnParams_nodup n)
      (by rw [Inox.Lowered.fnParams_length]; exact hAn.symm) ⟨Ts0, U, hapT, by
        simp only [Link.fitsAt, resFits_of_resOk hrs, Bool.or_true]⟩⟩
  have hvs' : List.Forall₂ (HasV (dataOf r))
      (Inox.Lowered.mkClo h (Inox.Lowered.fnParams n) (cd Uz v0) :: xs) (s'.params.map Prod.snd) := by
    rw [hps]; exact .cons hw0V hxs1
  obtain ⟨m2, v2, ha2, htr2⟩ := hAS.2.2.2.2.1 m f xs v _ xs hvs hvs'
    (by simp only [List.map_cons, htr]) hf
  have hvI := hAS.2.2.2.1 m f xs v hvs hf
  have hv2I := hAS.2.2.2.1 m2 _ xs v2 hvs' ha2
  have hgh : appGraph cd O R L (codesT O R.program cd) (dataOf r) h =
      some (appFun cd O R (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L) L.τ L.τs L.μ (L.ds R) L.fg (L.cg R) (L.argTyped R) (L.argsW cd O R (codesT O R.program cd) Ts) Ts .IntegerType) :=
    appGraph_app hgT rfl
  have hm2 := Inox.Lowered.fapply_mkClo_fuel ha2
  rw [Inox.Lowered.fapply_mkClo hgh (Inox.Lowered.fnParams_nodup n) _
    (by rw [Inox.Lowered.fnParams_length, ← hrn]; exact hxs1.length_eq.symm) hm2] at ha2
  have hret' : s'.ret = .IntegerType := by
    revert hret; cases s'.ret <;> simp
  rw [hret'] at hvI hv2I
  obtain ⟨i, rfl⟩ := hasV_int hvI
  obtain ⟨i2, rfl⟩ := hasV_int hv2I
  simp only [trV] at htr2
  cases htr2
  exact fnRefM_res hO hC hTW hfe hvt hgh ha2 (.inr hUz) hlen

/-- The refinements of the fields of Logos, which the input gives the fields that they are
lowered from, are of the predicates of those fields at the type arguments of the instance that is
lowered (`RefCtors`, and `RefCtorsA` for the datatypes of `kd`), and the wrappers of type
parameters have no refinements. -/
def typedCheck (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  refCtorsCheck R.funs R.ctors R.sorts (L.sig R).ctors (dataOf r) (L.refinements R) (invLowFn R r L) L.μ &&
    refCtorsACheck R.funs R.ctors R.sorts (dataOf r) (L.sig R).ctors (L.refinements R) (invLowFnA R r L) L.kd &&
    L.τ.all fun (_, c) => (L.refinements R).all (·.1 != c)

theorem forall₂_mapP {P : Value → Ty → Prop} (g : Id → Value) : ∀ {Γ : List (Id × Ty)},
    (∀ p ∈ Γ, P (g p.1) p.2) → List.Forall₂ P ((Γ.map Prod.fst).map g) (Γ.map Prod.snd)
  | [], _ => .nil
  | p :: Γ, h => .cons (h p (by simp)) (forall₂_mapP g fun q hq => h q (by simp [hq]))

theorem forall₂_mapP_mem {P : Value → Ty → Prop} (g : Id → Value) : ∀ {Γ : List (Id × Ty)},
    List.Forall₂ P ((Γ.map Prod.fst).map g) (Γ.map Prod.snd) → ∀ p ∈ Γ, P (g p.1) p.2
  | [], _, p, hp => by simp at hp
  | q :: Γ, h, p, hp => by
    simp only [List.map_cons] at h
    cases h with
    | cons h1 h2 =>
      rcases List.mem_cons.mp hp with rfl | hp
      · exact h1
      · exact forall₂_mapP_mem g h2 p hp

mutual
theorem resolve_nil {O : Oracle} (hO : O.Sound) : ∀ T : Ty, O.resolve [] T = T
  | .TupleType ts => by rw [hO.resolve]; simp only [resolve_all_nil hO ts]
  | .SetType u => by rw [hO.resolve]; simp only [resolve_nil hO u]
  | .BagType u => by rw [hO.resolve]; simp only [resolve_nil hO u]
  | .MapType u w => by rw [hO.resolve]; simp only [resolve_nil hO u, resolve_nil hO w]
  | .FunctionType ts u => by
    rw [hO.resolve]; simp only [resolve_all_nil hO ts, resolve_nil hO u]
  | .ADTType s ts => by rw [hO.resolve]; simp only [resolve_all_nil hO ts]
  | .RefinementType x u p => by rw [hO.resolve]; simp only [resolve_nil hO u]
  | .PiType ps u => by
    rw [hO.resolve]; simp only [resolve_params_nil hO ps, resolve_nil hO u]
  | .SigmaType ps u => by
    rw [hO.resolve]; simp only [resolve_params_nil hO ps, resolve_nil hO u]
  | .TypeParameter x => by rw [hO.resolve]; rfl
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType => by rw [hO.resolve]
theorem resolve_all_nil {O : Oracle} (hO : O.Sound) : ∀ ts : List Ty, O.resolve_all [] ts = ts
  | [] => by rw [hO.resolve_all]
  | t :: ts => by rw [hO.resolve_all]; simp only [resolve_nil hO t, resolve_all_nil hO ts]
theorem resolve_params_nil {O : Oracle} (hO : O.Sound) :
    ∀ ps : List Param, O.resolve_params [] ps = ps
  | [] => by rw [hO.resolve_params]
  | .Param x t :: ps => by
    rw [hO.resolve_params]; simp only [resolve_nil hO t, resolve_params_nil hO ps]
end

section
variable {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes} {K : CMap}
  {D : List Data} {M : List (Ty × Id)} {Rf : List Refinement} {eqs : List Equation}
  {extra : List FunDef} {I : Id → Option Id}

mutual
/-- A value of the input of a type of tuples, where the type is lowered to a type of tuples of
Logos, is lowered to a value of that type in the program of Logos. -/
theorem lower_tup_typed (hO : O.Sound) (hTW : O.TypingWF (.Program fns cs ss is eqm ft)) (hTQ : O.TypingWF (programWithR D Rf eqs extra fe)) (hM : dataMapOk cs ss K D M = true)
    (hRC : RefCtors fns cs ss K D Rf I M)
    (hI : InvLow cd O (.Program fns cs ss is eqm ft) (programWithR D Rf eqs extra fe) K I) :
    ∀ {E' : Env} {T : Ty} {v : Value} {T' : Ty} {w : Value}, OfTy cs ss T v →
      HasNA O (.Program fns cs ss is eqm ft) T v →
      tupTyOk D M T T' = true → LowOf cd K v w →
      O.has_type (programWithR D Rf eqs extra fe) E' w T' = true
  | _, _, _, _, w, @OfTy.tuple _ _ Ts vs hvs, h, hT, hw => by
    obtain ⟨Ts0, Ts', he, rfl, hts, -⟩ := tupTyOk_tup hT
    cases he
    obtain ⟨ws, rfl, hws⟩ : ∃ ws, w = Value.TupleV ws ∧ LowOfs cd K vs ws := by
      cases hw with
      | tuple hws => exact ⟨_, rfl, hws⟩
      | other _ ht => exact absurd rfl (ht _)
    up_typing
    simp only [HasNA] at h
    rw [← map_paramTy Ts] at hts h
    exact lower_tups_typed hO hTW hTQ hM hRC hI hvs h hts hws
  | _, _, _, _, _, .int .., _, hT, _ | _, _, _, _, _, .bool .., _, hT, _ | _, _, _, _, _, .real .., _, hT, _
  | _, _, _, _, _, .bv .., _, hT, _ | _, _, _, _, _, .tparam .., _, hT, _ | _, _, _, _, _, .refine .., _, hT, _
  | _, _, _, _, _, .fn .., _, hT, _ | _, _, _, _, _, .pi .., _, hT, _ | _, _, _, _, _, .sigma .., _, hT, _ | _, _, _, _, _, .set .., _, hT, _ | _, _, _, _, _, .map .., _, hT, _
  | _, _, _, _, _, .adt .., _, hT, _ | _, _, _, _, _, .char .., _, hT, _ | _, _, _, _, _, .unit, _, hT, _ => by
    simp [tupTyOk] at hT
/-- `lower_tup_typed` of each component. -/
theorem lower_tups_typed (hO : O.Sound) (hTW : O.TypingWF (.Program fns cs ss is eqm ft)) (hTQ : O.TypingWF (programWithR D Rf eqs extra fe)) (hM : dataMapOk cs ss K D M = true)
    (hRC : RefCtors fns cs ss K D Rf I M)
    (hI : InvLow cd O (.Program fns cs ss is eqm ft) (programWithR D Rf eqs extra fe) K I) :
    ∀ {E' : Env} {fs : List Param} {vs : List Value} {Ts' : List Ty} {ws : List Value}, OfTys cs ss fs vs →
      HasNAs O (.Program fns cs ss is eqm ft) (fs.map paramTy) vs →
      tupTysOk D M (fs.map paramTy) Ts' = true → LowOfs cd K vs ws →
      O.have_types (programWithR D Rf eqs extra fe) E' ws Ts' = true
  | _, _, _, [], _, .nil, _, _, .nil => by
    rw [(hTW.so hO).have_types]; twf
  | _, _, _, _ :: _, _, .nil, _, h, _ => by simp [tupTysOk] at h
  | _, _, _, [], _, .cons _ _, _, h, _ => by simp [tupTysOk] at h
  | _, _, _, T' :: Ts', _, @OfTys.cons _ _ f T _ v _ hv hr, ht, h, .cons hw hws => by
    simp only [List.map_cons, paramTy, tupTysOk, Bool.and_eq_true, Bool.or_eq_true] at h
    up_typing
    simp only [List.map_cons, paramTy, HasNAs] at ht
    simp only [Bool.and_eq_true]
    refine ⟨?_, lower_tups_typed hO hTW hTQ hM hRC hI hr ht.2 h.2 hws⟩
    rcases h.1 with (h1 | h1) | ⟨h1a, h1b⟩
    · exact lower_typed hO hTW hTQ hM hRC hI (sizeOf v + 1) v (by omega)
        (sizeOf (env_types (Env.Env [] [])) + sizeOf T + 1) T T' (.Env [] []) _
        (by omega)
        (hasNA_has (fun Ts hT => by subst hT; simp [fieldTyOk] at h1)
          (by cases T <;> simp [fieldTyOk, isArrow] at h1 ⊢) ht.1)
        (by rw [show env_types (Env.Env [] []) = [] from rfl, resolve_nil hO]; exact h1) _ hw
    · exact lower_tup_typed hO hTW hTQ hM hRC hI hv ht.1 h1 hw
    · obtain ⟨ps, b, e, rfl⟩ := ofTy_arrow_clo hv h1a
      obtain rfl := intTy_of h1b
      cases hw with
      | clo U => up_typing; rfl
      | other h => exact absurd rfl (h ps b e)

end

/-- `conv_hasV` in the refined program of Logos. -/
theorem conv_typed {cd : Value → Int} (hO : O.Sound) (hTQ : O.TypingWF (programWithR D Rf eqs extra fe)) (_hM : dataMapOk cs ss K D M = true)
    (_hRC : RefCtors fns cs ss K D Rf I M) {T : Ty} {v : Value} {T' : Ty}
    (hv : OfTy cs ss T v) (h : convEq D M T T' = true) :
      O.has_type (programWithR D Rf eqs extra fe) (.Env [] []) (lowerV cd K v) T' = true := by
  cases hv <;> simp only [convEq, Bool.false_eq_true] at h
  · next c hc =>
    cases T' <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    rw [(hTQ.so hO).has_type] <;> try twf
    simp only [lowerV]
    simp
    rw [pow2_eq (by omega)]
    simpa using hc
  · obtain ⟨Ts0, Ts', he, rfl, hts, -⟩ := tupTyOk_tup h
    cases he
    cases Ts' <;> simp [tupTysOk] at hts
    up_typing
    simp only [lowerV]
    up_typing
  · next e s x hx _ _ =>
    cases T' <;> simp at h
    obtain ⟨⟨rfl, rfl⟩, hw⟩ := h
    rw [(hTQ.so hO).has_type] <;> try twf
    simp only [lowerV]
    simp
    rw [pow2_eq (by omega)]
    simpa using hx
  · next m =>
    cases T' <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    rw [(hTQ.so hO).has_type] <;> try twf
    simp only [lowerV]
    simp
    rw [pow2_eq (by omega)]
    cases m <;> decide

theorem params_of_have_types (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) :
    ∀ (fs : List (Id × Ty)) (ws : List Value) (E : Env),
      (∀ E, O.have_types P E ws (fs.map Prod.snd) = true) →
      O.params_have_types P E ws (fs.map fun f => .Param f.1 f.2) = true
  | [], [], _, _ => by (rw [(hTW.so hO).params_have_types] <;> (first | twf | rfl))
  | [], _ :: _, E, h => by
    have h := h E
    (rw [(hTW.so hO).have_types] at h <;> try twf); simp at h
  | _ :: _, [], E, h => by
    have h := h E
    (rw [(hTW.so hO).have_types] at h <;> try twf); simp at h
  | (x, t) :: fs, w :: ws, E, h => by
    have h1 := h E
    (rw [(hTW.so hO).have_types] at h1 <;> try twf)
    simp only [List.map_cons, Bool.and_eq_true] at h1
    have hr := params_of_have_types hO hTW fs ws (env_bind E x w) fun E' => by
      have h2 := h E'
      (rw [(hTW.so hO).have_types] at h2 <;> try twf)
      simp only [List.map_cons, Bool.and_eq_true] at h2
      exact h2.2
    have hw' : O.WFC (.params_have_types P E (w :: ws) (.Param x t :: fs.map fun f => .Param f.1 f.2)) :=
      hTW.wfc_params_cons (hTW.wf (q := .has_type P E w t) h1.1)
        (hTW.wf (q := .params_have_types P (env_bind E x w) ws _) hr)
    rw [List.map_cons, (hTW.so hO).params_have_types _ _ _ _ hw']
    simp only [Bool.and_eq_true]
    exact ⟨h1.1, hr⟩

/-- A tuple of the input whose type is lowered to the tuple datatype of the constructor `c` is
typed, wrapped by `c`, at that datatype in the program of Logos. -/
theorem td_typed (hO : O.Sound) (hTW : O.TypingWF (.Program fns cs ss is eqm ft))
    (hTQ : O.TypingWF (programWithR D Rf eqs extra fe)) (hM : dataMapOk cs ss K D M = true)
    (hRC : RefCtors fns cs ss K D Rf I M)
    (hI : InvLow cd O (.Program fns cs ss is eqm ft) (programWithR D Rf eqs extra fe) K I)
    {c : Id} {fs : List Id} {T : Ty} {v : Value} {T' : Ty} {w : Value} (hv : OfTy cs ss T v)
    (hna : HasNA O (.Program fns cs ss is eqm ft) T v) (hT : tdTyOk D M c T T' = true)
    (hR : Rf.all (·.1 != c) = true) (hw : LowOf cd K v w) (E : Env) :
    O.has_type (programWithR D Rf eqs extra fe) E (tdWrap (some (c, fs)) T w) T' = true := by
  obtain ⟨Ts, s, d, i, fs', rfl, rfl, hfc, hdn, hts⟩ := tdTyOk_spec hT
  cases hv with
  | tuple hvs =>
    obtain ⟨ws, rfl, hws⟩ : ∃ ws, w = Value.TupleV ws ∧ LowOfs cd K _ ws := by
      cases hw with
      | tuple hws => exact ⟨_, rfl, hws⟩
      | other _ ht => exact absurd rfl (ht _)
    have hn : ∀ f, Rf.find? (fun r => r.1 == c && r.2.1 == f) = none := fun f => by
      rw [List.find?_eq_none]
      intro x hx
      have := List.all_eq_true.mp hR x hx
      simp_all
    have hrp : refineParams Rf c fs' = fs'.map fun f => .Param f.1 f.2 := by
      simp only [refineParams, refineTy, hn]
    simp only [HasNA] at hna
    rw [← map_paramTy Ts] at hts hna
    have hvt := fun E' => lower_tups_typed (E' := E') hO hTW hTQ hM hRC hI hvs hna hts hws
    simp only [tdWrap]
    refine hTQ.up_has_type hO fun qa hqa => ?_
    simp only [Oracle.rhsWith, programWithR]
    rw [lookup_ctor_ofR Rf hfc]
    simp only [← hdn]
    rw [lookup_sort_of (findCtor_spec hfc).1]
    simp only [decide_true, Bool.true_and, Bool.and_true, hO.resolve_all, bind_types]
    refine hqa (.params_have_types _ _ _ _) ?_
    show O.params_have_types _ _ _ _ = true
    rw [hrp]
    exact params_of_have_types hO hTQ fs' _ _ hvt
end

/-- Characters of codes below `196608` are valid for Inox. -/
theorem valid_chars_of : ∀ {xs : List Int}, (∀ c ∈ xs, 0 ≤ c ∧ c < 196608) → valid_chars xs = true
  | [], _ => by unfold valid_chars; rfl
  | c :: xs, h => by
    unfold valid_chars
    have := h c (.head _)
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨this.1, by omega⟩, valid_chars_of fun d hd => h d (.tail _ hd)⟩

/-- A primitive value of the input is lowered to a value of its type in any program. -/
theorem prim_has_type {O : Oracle} (hO : O.Sound) {cs : List Constructor} {ss : List ADTSort}
    {P : Program} {E : Env} {T' T : Ty} {v : Value} (h : primEq T' T = true)
    (hv : OfTy cs ss T' v) : O.has_type P E (unsignedOf v) T = true := by
  cases T' <;> cases T <;> simp [primEq] at h
  all_goals cases hv
  all_goals (rw [hO.has_type] <;> try (first | twf | rfl))
  all_goals simp_all [unsignedOf]
  · next n d hq =>
    obtain ⟨q, rfl, rfl⟩ := hq
    refine ⟨by exact_mod_cast q.den_pos, ?_⟩
    have ha : Inox.Semantics.abs q.num = (q.num.natAbs : Int) := by
      unfold Inox.Semantics.abs; split <;> omega
    rw [ha, gcd_nat]
    exact_mod_cast q.reduced
  · next xs hw => exact valid_chars_of hw
  · next w x hw =>
    rw [pow2_eq (by omega)]
    exact hw.2.2

/-- A wrapper of an integer is of its datatype in a program of Logos where it has no
refinements. -/
theorem wrap_has_type {O : Oracle} (hO : O.Sound) {D : List Data} {Rf : List Refinement}
    {eqs : List Equation} {extra : List FunDef} {c s : Id}
    (hTQ : O.TypingWF (programWithR D Rf eqs extra fe)) (hw : wrapOk D c s = true)
    (hR : Rf.all (·.1 != c) = true) (i : Int) (E : Env) :
    O.has_type (programWithR D Rf eqs extra fe) E (.ADTV c [] [.IntV i]) (.ADTType s []) = true := by
  unfold wrapOk at hw
  split at hw
  · next d k f hf =>
    simp only [beq_iff_eq] at hw
    subst hw
    have hn : Rf.find? (fun r => r.1 == c && r.2.1 == f) = none := by
      rw [List.find?_eq_none]
      intro x hx
      have := List.all_eq_true.mp hR x hx
      simp_all
    up_typing
    simp only [programWithR]
    rw [lookup_ctor_ofR Rf hf, lookup_sort_of (findCtor_spec hf).1]
    simp only [refineParams, refineTy, hn, List.map_cons, List.map_nil]
    rw [hTQ.params_cons_up hO hO.int_typed (Oracle.TypingWF.params_up hTQ hO rfl)]
    simp [hO.resolve_all]
  · cases hw

theorem all_have_type_of {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {E : Env} {t : Ty} :
    ∀ {xs : List Value}, (∀ x ∈ xs, O.has_type P E x t = true) → O.all_have_type P E xs t = true
  | [], _ => by rw [(hTW.so hO).all_have_type]; twf
  | x :: xs, h => by
    up_typing
    simp only [h x (.head _), all_have_type_of hO hTW (fun y hy => h y (.tail _ hy)), Bool.and_self]

theorem map_has_type_of {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {E : Env} {t u : Ty} :
    ∀ {es : List MapEntry}, (∀ a b, MapEntry.MapEntry a b ∈ es →
      O.has_type P E a t = true ∧ O.has_type P E b u = true) → O.map_has_type P E es t u = true
  | [], _ => by rw [(hTW.so hO).map_has_type]; twf
  | .MapEntry a b :: es, h => by
    up_typing
    simp only [(h a b (.head _)).1, (h a b (.head _)).2,
      map_has_type_of hO hTW (fun a' b' hm => h a' b' (.tail _ hm)), Bool.and_self]

theorem all_have_type_mem {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {E : Env} {t : Ty} :
    ∀ {xs : List Value}, O.all_have_type P E xs t = true → ∀ x ∈ xs, O.has_type P E x t = true
  | [], _, _, hx => by cases hx
  | y :: ys, h, x, hx => by
    (rw [(hTW.so hO).all_have_type] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact all_have_type_mem hO hTW h.2 x hx

theorem map_has_type_mem {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {E : Env} {t u : Ty} :
    ∀ {es : List MapEntry}, O.map_has_type P E es t u = true → ∀ a b,
      MapEntry.MapEntry a b ∈ es → O.has_type P E a t = true ∧ O.has_type P E b u = true
  | [], _, _, _, hm => by cases hm
  | .MapEntry a' b' :: es, h, a, b, hm => by
    (rw [(hTW.so hO).map_has_type] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with he | hm
    · simp only [MapEntry.MapEntry.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨h.1.1, h.1.2⟩
    · exact map_has_type_mem hO hTW h.2 a b hm

mutual
/-- The kinds of `ekOf` are kinds of elements, where the datatypes of `ds` are of `E`. -/
theorem ekOf_elK {τ : List (Id × Id)} {ds : Insts} {E : Id → Bool} 
    (hdE : ∀ s Us e, ekOf τ ds (.ADTType s Us) = some e → elK E e = true) :
    ∀ {A : Ty} {e : LK}, ekOf τ ds A = some e → elK E e = true
  | .IntegerType, _, h | .BooleanType, _, h | .RealType, _, h | .StringType, _, h
  | .CharType, _, h | .UnitType, _, h | .RoundingModeType, _, h => by cases h; rfl
  | .BVType s w, _, h => by
    simp only [ekOf] at h
    split at h <;> cases h
    cases s <;> rfl
  | .FPType _ _, _, h => by
    simp only [ekOf] at h
    split at h <;> cases h
    rfl
  | .TypeParameter _, _, h => by
    obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  | .ADTType s Us, _, h => hdE s Us _ h
  | .RefinementType _ T _, _, h => ekOf_elK hdE (A := T) h
  | .TupleType Ts, _, h => by
    obtain ⟨ks, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [elK]; exact ekOfs_elKs hdE hk
  | .SetType A, _, h => by
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [elK]; exact ekOf_elK hdE (A := A) hk
  | .MapType A B, _, h => by
    simp only [ekOf] at h
    split at h <;> cases h
    next hk hw => simp only [elK, ekOf_elK hdE hk, ekOf_elK hdE hw, Bool.and_self]
  | .BagType _, _, h | .FunctionType _ _, _, h | .PropType, _, h
  | .PiType _ _, _, h | .SigmaType _ _, _, h => by simp [ekOf] at h
/-- `ekOf_elK` of each type. -/
theorem ekOfs_elKs {τ : List (Id × Id)} {ds : Insts} {E : Id → Bool} 
    (hdE : ∀ s Us e, ekOf τ ds (.ADTType s Us) = some e → elK E e = true) :
    ∀ {As : List Ty} {es : List LK}, ekOfs τ ds As = some es → elKs E es = true
  | [], _, h => by cases h; rfl
  | A :: As, _, h => by
    simp only [ekOfs] at h
    split at h <;> cases h
    next hk hks => simp only [elKs, ekOf_elK hdE hk, ekOfs_elKs hdE hks, Bool.and_self]
end

/-- Values that `f` takes to values related to them, by a relation that the equality of the
semantics follows, are distinct where these are. -/
theorem distinct_map {O : Oracle} (hO : O.Sound) {Ps P : Program} {Rr : Value → Value → Prop}
    (hq : EqOn O Ps P Rr) (hn : Inox.Lowered.NoClo Rr) (f : Value → Value) {fuel : Int} :
    ∀ {xs : List Value}, (∀ x ∈ xs, Rr x (f x)) → distinct_values O Ps fuel xs = .Ok true →
      distinct_values O P fuel (xs.map f) = .Ok true
  | [], _, _ => by simp only [distinct_values, List.map_nil]
  | x :: xs, h, hd => by
    have hx := h x (by simp)
    have hr : ∀ y ∈ xs, Rr y (f y) := fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, distinct_values, (hn hx).1, (hn hx).2, Bool.false_eq_true,
      dite_false] at hd ⊢
    rw [without_functions_eq fun y hy => (hn (hr y hy)).1] at hd
    rw [without_functions_eq (xs := xs.map f) fun y hy => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy; exact (hn (hr z hz)).2]
    split at hd
    · next b hb =>
      rw [Inox.Lowered.set_contains_pm hO hq hx (xs := xs) (xs' := xs.map f)
        ⟨fun y hy => ⟨f y, List.mem_map_of_mem hy, hr y hy⟩, fun y hy => by
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy; exact ⟨z, hz, hr z hz⟩⟩ hb]
      cases b
      · simp only [Bool.false_eq_true, dite_false] at hd ⊢
        exact distinct_map hO hq hn f hr hd
      · simp at hd
    all_goals cases hd

theorem map_keys_map (f g : Value → Value) : ∀ es : List MapEntry,
    map_keys (es.map fun e => .MapEntry (f (entryKey e)) (g (entryVal e))) = (map_keys es).map f
  | [] => rfl
  | .MapEntry a b :: es => by
    simp only [List.map_cons, map_keys]
    rw [map_keys_map f g es]
    rfl

theorem mem_map_keys {x : Value} : ∀ {es : List MapEntry}, x ∈ map_keys es →
    ∃ b, MapEntry.MapEntry x b ∈ es
  | [], h => by simp [map_keys] at h
  | .MapEntry a b :: es, h => by
    simp only [map_keys, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨b, .head _⟩
    · obtain ⟨b', hb⟩ := mem_map_keys h
      exact ⟨b', .tail _ hb⟩

section
variable {cd : Ty → Value → Int} {O : Oracle} (hO : O.Sound) {D : List Data} {Rf : List Refinement}
  {eqs : List Equation} {extra : List FunDef} {τ τs : List (Id × Id)} {ds : Insts} {E : Id → Bool}
  {M : List (Ty × Id)} {K : CMap} {P : Program} (hTW : O.TypingWF P)
  (hTQ : O.TypingWF (programWithR D Rf eqs extra fe)) {cs : List Constructor} {ss : List ADTSort}
  {fns : List FunDef} {I : Id → Option Id} {Cd : Id → Value → Prop} {C : Codes} {CT : DCodes}
  (hM : dataMapOk cs ss K D M = true) (hRC : RefCtors fns cs ss K D Rf I M)
  (hR : ∀ a c, (a, c) ∈ τ → Rf.all (·.1 != c) = true)
  (hD : DataHas cd Cd K C CT cs ss τ τs M ds) (hE : DataFo τ ds K.kinds)
  (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
  (hDt : ∀ s Us e, ekOf τ ds (.ADTType s Us) = some e → ekTyOk D τ τs M (.ADTType s Us) = true →
    ∀ x, OfTy cs ss (.ADTType s Us) x → O.has_type P (.Env [] []) x (.ADTType s Us) = true →
      O.has_type (programWithR D Rf eqs extra fe) (.Env [] [])
        (lowC cs ss cd K τ τs M (.ADTType s Us) x) (lowTy τs M (.ADTType s Us)) = true)
  (hQ : ∀ {e : LK}, elK E e = true →
    EqOn O P (programWithR D Rf eqs extra fe) fun a b => VH K.kinds Cd K C e a b CT)
  (hNC : ∀ {e : LK}, elK E e = true → Inox.Lowered.NoClo fun a b => VH K.kinds Cd K C e a b CT)
  (hdE : ∀ s Us e, ekOf τ ds (.ADTType s Us) = some e → elK E e = true)
include hO hTW hTQ hM hRC hR hD hE hK hDt hQ hNC hdE

mutual
/-- An element of the input of a kind of `ekOf` is of the type of its lowering in the program of
Logos: the elements of a set and the keys of a map are distinct, since the equality of the
semantics compares the elements of the input as it compares what they are lowered to (`hQ`). -/
theorem ek_has_type : ∀ {A : Ty} {e : LK}, ekTyOk D τ τs M A = true → ekOf τ ds A = some e →
    ∀ {x : Value}, OfTy cs ss A x → O.has_type P (.Env [] []) x A = true →
    O.has_type (programWithR D Rf eqs extra fe) (.Env [] []) (lowC cs ss cd K τ τs M A x)
      (lowTy τs M A) = true
  | .IntegerType, _, _, _, _, hx, _ | .BooleanType, _, _, _, _, hx, _ => by
    cases hx
    simp only [lowC, lowerIn, wrapTy, lowerT, lowerV, lowTy]
    (rw [(hTQ.so hO).has_type] <;> try twf)
    rfl
  | .RealType, _, _, _, _, hx, ht | .StringType, _, _, _, _, hx, ht => by
    cases hx
    simp only [lowC, lowerIn, wrapTy, lowerT, lowerV, lowTy]
    (rw [(hTW.so hO).has_type] at ht <;> try twf)
    (rw [(hTQ.so hO).has_type] <;> try twf)
    exact ht
  | .BVType sg w, _, _, he, _, hx, ht => by
    cases sg
    · cases hx
      simp only [lowC, lowerIn, wrapTy, lowerT, lowerV, lowTy]
      (rw [(hTW.so hO).has_type] at ht <;> try twf)
      (rw [(hTQ.so hO).has_type] <;> try twf)
      exact ht
    · cases hx with
      | bv hb =>
      simp only [lowC, lowerIn, wrapTy, lowerT, lowerV, lowTy]
      (rw [(hTQ.so hO).has_type] <;> try twf)
      simp
      rw [pow2_eq (by omega)]
      omega
  | .CharType, _, _, _, _, hx, _ => by
    have := conv_typed (cd := cd .CharType) hO hTQ hM hRC hx (T' := .BVType false 16) rfl
    cases hx
    simpa only [lowC, lowerIn, wrapTy, lowerT, lowTy] using this
  | .UnitType, _, hok, _, _, hx, _ => by
    cases hx
    simp only [lowC, lowerIn, wrapTy, lowerT, lowerV, lowTy]
    up_typing
    rw [(hTQ.so hO).have_types]; twf
  | .FPType a b, _, hok, _, _, hx, _ => by
    have := conv_typed (cd := cd (.FPType a b)) hO hTQ hM hRC hx (T' := .BVType false (a + b))
      (by simpa [ekTyOk, convEq] using hok)
    cases hx
    simpa only [lowC, lowerIn, wrapTy, lowerT, lowTy] using this
  | .RoundingModeType, _, _, _, _, hx, _ => by
    have := conv_typed (cd := cd .RoundingModeType) hO hTQ hM hRC hx (T' := .BVType false 3) rfl
    cases hx
    simpa only [lowC, lowerIn, wrapTy, lowerT, lowTy] using this
  | .TypeParameter a, _, hok, _, _, hx, _ => by
    simp only [ekTyOk] at hok
    split at hok
    · next c s hc hs =>
      simp only [Bool.and_eq_true] at hok
      cases hx with
      | tparam _ i =>
        simp only [lowC, lowerIn, wrapTy, hc, lowTy, hs]
        exact wrap_has_type hO hTQ hok.1.1 (hR a c (Inox.Lowered.mem_of_lookup hc)) i _
    · cases hok
  | .ADTType s Us, _, hok, he, _, hx, ht => hDt s Us _ he hok _ hx ht
  | .RefinementType z A p, _, hok, he, _, hx, ht => by
    simp only [ekTyOk] at hok
    simp only [ekOf] at he
    simp only [lowC, lowTy]
    cases hx with
    | refine hx => exact ek_has_type hok he hx ((Inox.Lowered.has_type_ref hO hTW).mp ht).1
  | .TupleType As, _, hok, he, _, hx, ht => by
    simp only [ekTyOk, Bool.and_eq_true] at hok
    simp only [ekOf] at he
    obtain ⟨es, hes, rfl⟩ := Option.map_eq_some_iff.mp he
    cases hx with
    | tuple hx =>
    simp only [lowC, lowTy]
    (rw [(hTW.so hO).has_type] at ht <;> try twf)
    up_typing
    exact eks_have_types hok.1 hes (forall_of_ofTys hx) ht
  | .SetType A, _, hok, he, _, hx, ht => by
    obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
    simp only [ekTyOk] at hok
    cases hx with
    | @set _ A' xs h =>
      simp only [lowC, lowTy]
      (rw [(hTW.so hO).has_type] at ht <;> try twf); up_typing
      simp only [Bool.and_eq_true] at ht ⊢
      refine ⟨by simp [env_types, resolve_empty hO], all_have_type_of hO hTQ fun y hy => ?_, ?_⟩
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
        exact ek_has_type (A := A) hok he' (h z hz) (all_have_type_mem hO hTW ht.2.1 z hz)
      · have h2 := ht.2.2
        simp only [decide_eq_true_eq] at h2 ⊢
        obtain ⟨f, hf⟩ := h2
        exact ⟨f, distinct_map hO (hQ (ekOf_elK hdE he')) (hNC (ekOf_elK hdE he')) _ (fun x hx =>
          ⟨ek_has hD he' (h x hx), ek_vk hD hE hK he' (rep_self (h x hx))⟩) hf⟩
  | .MapType A B, _, hok, he, _, hx, ht => by
    simp only [ekTyOk, Bool.and_eq_true] at hok
    obtain ⟨⟨hA, hB⟩, -⟩ := hok
    simp only [ekOf] at he
    split at he <;> cases he
    next kk ww hka hwb =>
    cases hx with
    | @map _ _ A' B' es d h1 h2 hd =>
      simp only [lowC, lowTy]
      (rw [(hTW.so hO).has_type] at ht <;> try twf); up_typing
      simp only [Bool.and_eq_true] at ht ⊢
      obtain ⟨_, htd, htm, htk⟩ := ht
      refine ⟨⟨by simp [env_types, resolve_empty hO], by simp [env_types, resolve_empty hO]⟩,
        ek_has_type hB hwb hd htd, map_has_type_of hO hTQ fun a b hm => ?_, ?_⟩
      · obtain ⟨en, hab, he⟩ := List.mem_map.mp hm
        cases en with
        | MapEntry a' b' =>
        simp only [entryKey, entryVal, MapEntry.MapEntry.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have := map_has_type_mem hO hTW htm a' b' hab
        exact ⟨ek_has_type hA hka (h1 a' b' hab) this.1, ek_has_type hB hwb (h2 a' b' hab) this.2⟩
      · rw [map_keys_map]
        simp only [decide_eq_true_eq] at htk ⊢
        obtain ⟨f, hf⟩ := htk
        exact ⟨f, distinct_map hO (hQ (ekOf_elK hdE hka)) (hNC (ekOf_elK hdE hka)) _ (fun x hx => by
          obtain ⟨b, hb⟩ := mem_map_keys hx
          exact ⟨ek_has hD hka (h1 x b hb), ek_vk hD hE hK hka (rep_self (h1 x b hb))⟩) hf⟩
  | .BagType _, _, _, he, _, _, _
  | .FunctionType _ _, _, _, he, _, _, _ | .PropType, _, _, he, _, _, _
  | .PiType _ _, _, _, he, _, _, _ | .SigmaType _ _, _, _, he, _, _, _ => by simp [ekOf] at he
/-- `ek_has_type` position by position. -/
theorem eks_have_types : ∀ {As : List Ty} {es : List LK}, ekTysOk D τ τs M As = true →
    ekOfs τ ds As = some es → ∀ {xs : List Value}, List.Forall₂ (fun x A => OfTy cs ss A x) xs As →
    O.have_types P (.Env [] []) xs As = true →
    O.have_types (programWithR D Rf eqs extra fe) (.Env [] []) (lowCs cs ss cd K τ τs M As xs)
      (lowTys τs M As) = true
  | [], _, _, _, _, .nil, _ => by
    simp only [lowCs, lowerVs, lowTys]
    rw [(hTQ.so hO).have_types]; twf
  | A :: As, _, hok, he, _, .cons hx hr, ht => by
    simp only [ekTysOk, Bool.and_eq_true] at hok
    simp only [ekOfs] at he
    split at he <;> cases he
    next h1 h2 =>
    simp only [lowCs, lowTys]
    (rw [(hTW.so hO).have_types] at ht <;> try twf)
    up_typing
    simp only [Bool.and_eq_true] at ht ⊢
    exact ⟨ek_has_type hok.1 h1 hx ht.1, eks_have_types hok.2 h2 hr ht.2⟩
end

/-- The value of the query of a variable of the input of a set or a map is of the type of the
variable of the query in the program of Logos. -/
theorem sm_has_type {T' T : Ty} (hT : smTyOk D τ τs ds M T' T = true) {v : Value}
    (hv : OfTy cs ss T' v) (ht : O.has_type P (.Env [] []) v T' = true) :
    O.has_type (programWithR D Rf eqs extra fe) (.Env [] []) (lowerQ cs ss cd K τ τs M ds T' v) T =
      true := by
  obtain ⟨k, hk, rfl, hok⟩ := smTyOk_spec hT
  simp only [lowerQ, hk, Option.isSome_some, ite_true]
  exact ek_has_type hO hTW hTQ hM hRC hR hD hE hK hDt hQ hNC hdE hok (smKind_ek hk) hv ht

end

theorem witV_has_type {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {E : Env} {v : Value} {T : Ty}
    (h : WitV v T) : O.has_type P E v T = true := witV_has hO hTW h

theorem awit_has {O : Oracle} (hO : O.Sound) {Q : Program} (hTW : O.TypingWF Q) {v : Value} {T : Ty}
    (h : AWitV O Q v T) : ∃ E, O.has_type Q E v T = true := by
  rcases h with h | ⟨s, tps, E, rfl, -, ht, -⟩ | ⟨-, vars, ht⟩
  · exact ⟨.Env [] [], witV_has_type hO hTW h⟩
  · exact ⟨E, ht⟩
  · exact ⟨_, ht⟩

/-- A witness of a type of function values is a closure. -/
theorem awit_clo {O : Oracle} (hO : O.Sound) {Q : Program} (hTW : O.TypingWF Q) {v : Value} {T : Ty}
    (hs : FnShape T) (h : AWitV O Q v T) : ∃ ps b e, v = .ClosureV ps b e := by
  rcases h with h | ⟨s, tps, E, rfl, -, ht⟩ | ⟨-, vars, ht⟩
  · rcases hs with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [WitV, WitV.WitV0, keptTy] at h
  · rcases hs with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  · cases v with
    | ClosureV ps b e => exact ⟨ps, b, e, rfl⟩
    | _ =>
      exfalso
      rcases hs with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> (rw [(hTW.so hO).has_type] at ht <;> try twf) <;> simp at ht

theorem resolve_awit {O : Oracle} (hO : O.Sound) {Q : Program} {v : Value} {T : Ty}
    (tys : List TypeBinding) (h : AWitV O Q v T) (hn : ∀ Ts, T ≠ .TupleType Ts) (hf : ¬ FnShape T) :
    O.resolve tys T = T := by
  rcases h with h | ⟨s, tps, E, rfl, hcl, -⟩ | ⟨hs, -⟩
  · unfold WitV at h
    split at h
    · exact absurd rfl (hn _)
    · have hk := h.1
      cases T <;> simp [keptTy] at hk <;> simp [hO.resolve]
  · exact resolve_closed hO tys (by simpa [closedTy] using hcl)
  · exact absurd hs hf

/-- The values of the types of `keptTy` are lowered to themselves. -/
theorem witV0_low {cd : Value → Int} {K : CMap} {v : Value} {T : Ty}
    (h : WitV.WitV0 v T) : lowerV cd K v = v := by
  obtain ⟨hk, h⟩ := h
  cases T with
  | BVType s w => cases s <;> cases v <;> simp_all [keptTy, lowerV]
  | _ => cases v <;> simp_all [keptTy, lowerV]

theorem witV0s_low {cd : Value → Int} {K : CMap} {vs : List Value} {Ts : List Ty}
    (h : List.Forall₂ WitV.WitV0 vs Ts) : lowerVs cd K vs = vs := by
  induction h with
  | nil => rfl
  | @cons v T _ _ hv _ ih =>
    simp [lowerVs, witV0_low hv, ih]

theorem witV0s_vrs {K : CMap} {C : Codes} {vs : List Value} {Ts : List Ty}
    (h : List.Forall₂ WitV.WitV0 vs Ts) : VRs K C vs vs := by
  induction h with
  | nil => exact .nil
  | cons hv _ ih => exact .cons (.prim (witV0_prim hv)) ih

theorem witV0s_noClo {vs : List Value} {Ts : List Ty} (h : List.Forall₂ WitV.WitV0 vs Ts) :
    any_contains_function vs = false := by
  induction h with
  | nil => rfl
  | @cons v T _ _ hv _ ih =>
    have : contains_function v = false := by
      have := witV0_prim hv
      cases v <;> simp_all [IsPrim, contains_function]
    simp [any_contains_function, this, ih]

/-- A witness, where the variable of the query of its type `T'` is of the type `T` (`linkCheck`),
is related to its lowering, which is of the type `T`: of a type of `fieldTyOk`, or a value of
`WitV` that it lowers to itself. -/
theorem awit_vh {cd : Ty → Value → Int} {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) {L : Link} {y : Id} {v : Value}
    {T' T : Ty} {K : CMap} {D : List Data} {Rf : List Refinement} {C : Codes}
    {I : Id → Option Id}
    (hM : dataMapOk R.ctors R.sorts K D L.μ = true) (hRC : RefCtors R.funs R.ctors R.sorts K D Rf I L.μ)
    (hC : ∀ T v, ∃ B, C (cd T v) = some B ∧ B v) (hw : AWitV O R.program v T')
    (hc : (witTyEq T' T || (fieldTyOk L.μ T' T && adtWitOk R L y) || witTupOk D T' T ||
      witFnTyOk (L.wg R) T' T) = true) {w : Value} (hvw : LowOf cd K v w) :
    VR K C v w ∧ HasV D w T ∧
      (fieldTyOk L.μ T' T = true ∨ T' = T ∧ WitV v T ∧ w = v ∨
        T = .IntegerType ∧ ∃ ps b e, v = .ClosureV ps b e) := by
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
  rcases hc with hc | hfn
  rotate_left
  · simp only [witFnTyOk, Bool.and_eq_true, Option.isSome_iff_exists] at hfn
    obtain ⟨hT, k, hk⟩ := hfn
    have hT : T = .IntegerType := by revert hT; cases T <;> simp
    subst hT
    obtain ⟨ps, b, e, rfl⟩ := awit_clo hO hTW (witFnKind_shape hk).1 hw
    cases hvw with
    | clo U =>
      obtain ⟨B, hB, hb⟩ := hC U (.ClosureV ps b e)
      exact ⟨.code hB hb, by simp [HasV], .inr (.inr ⟨rfl, ps, b, e, rfl⟩)⟩
    | other h => exact absurd rfl (h ps b e)
  rcases hc with (hc | ⟨hft, -⟩) | hc
  · obtain ⟨rfl, hT⟩ := witTyEq_eq hc
    have hw' : WitV v T' := by
      rcases hw with hw | ⟨_, _, _, h, -⟩ | ⟨⟨_, _, h⟩ | ⟨_, _, h⟩, -⟩
      · exact hw
      all_goals subst h; simp [keptTy] at hT
    have hw0 := (witV_kept hT).mp hw'
    have hp := witV0_prim hw0
    have hl : w = v := by
      rw [lowOf_noClo (fun _ => 0) hvw (by cases v <;> simp_all [IsPrim, contains_function])]
      exact witV0_low hw0
    subst hl
    exact ⟨.prim hp, kept_hasV hw0, .inr (.inl ⟨rfl, hw', rfl⟩)⟩
  · obtain ⟨E, ht⟩ := awit_has hO hTW hw
    obtain ⟨h1, h2⟩ := lower_vhL (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hM hRC hC
      (sizeOf v + 1) v (by omega) (sizeOf (env_types E) + sizeOf T' + 1) T' T E (by omega) ht
      (by rw [resolve_awit hO _ hw (fun Ts h => by subst h; simp [fieldTyOk] at hft)
        (by rintro (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;> simp [fieldTyOk] at hft)]; exact hft) w hvw
    exact ⟨h1, h2, .inl hft⟩
  · obtain ⟨rfl, Ts, rfl, hT, hf⟩ := witTupOk_spec hc
    have hw' : WitV v (.TupleType Ts) := by
      rcases hw with hw | ⟨_, _, _, h, -⟩ | ⟨⟨_, _, h⟩ | ⟨_, _, h⟩, -⟩
      · exact hw
      all_goals cases h
    obtain ⟨vs, rfl, hw'⟩ := witV_tuple hw'
    have hl : w = .TupleV vs := by
      rw [lowOf_noClo (fun _ => 0) hvw (by simp [contains_function, witV0s_noClo hw'])]
      simp [lowerV, witV0s_low hw']
    subst hl
    exact ⟨.tuple (witV0s_vrs hw'), tup_hasV hT hf hw', .inr (.inl ⟨rfl, hw', rfl⟩)⟩

/-- The fields of a value of a sort of `fnSort` are of the kinds of its fields: those of
`dataSorts` as `has_data_of_ofTy` gives them, and the function values as their codes, where
`FieldFns` gives their types. -/
theorem has_fn_fields {O : Oracle} {R : InputRead} {L : Link} {Cd : Id → Value → Prop}
    {S : List Id} {i : Id} {K : Id → List Ty → Option (Id × List LK)}
    (hS : S.all (plainSort R.ctors R.sorts S (L.ins R)) = true)
    (hi : L.rich i = false)
    (hK : ∀ c s fs, lookup_ctor R.ctors c = .Ok (.Constructor c ((L.ins R).sort s) fs) → s ∈ S →
      K c ((L.ins R).targs s) =
        some (s, (instFieldsA R.sorts (L.ins R) s fs).map (fieldKindOf (L.ins R).name)))
    (hA : ∀ s ∈ S, erase_all ((L.ins R).targs s) = (L.ins R).targs s) {tparams : List Id} {Us : List Ty}
    (hUs : R.total = true → erase_all Us = Us) :
    ∀ {fs : List Param} {vs : List Value},
      OfTys R.ctors R.sorts (Inox.Simplified.substParams (tparams.zip Us) fs) vs →
      List.Forall₂ (fun p w => match p with
        | .Param _ T0 => isArrow T0 = true →
          fnFieldOk R (tparams.zip (erase_all Us)) T0 = true →
          (R.total = true → erase_all Us = Us) →
          FunPlain O R (fnFieldTy (arrowAt (tparams.zip (erase_all Us)) T0)) w ∧
            ∀ E, O.has_type R.program (.Env [] E) w
              (erase (fnFieldTy (arrowAt (tparams.zip (erase_all Us)) T0))) = true) fs vs →
      (∀ f T0, Param.Param f T0 ∈ fs →
        plainField S (L.ins R) (Inox.Simplified.substTy (tparams.zip (erase_all Us)) T0) = true ∨
        isArrow T0 = true ∧
          fnFieldOk R (tparams.zip (erase_all Us)) T0 = true ∧
          ∃ g, L.fieldKind R i (.Param f T0) = .code g ∧
            ∀ w, FunPlain O R (fnFieldTy (arrowAt (tparams.zip (erase_all Us)) T0)) w →
              (∀ E, O.has_type R.program (.Env [] E) w
                (erase (fnFieldTy (arrowAt (tparams.zip (erase_all Us)) T0))) = true) →
              Cd g w) →
      Has K Cd (.tuple ((Inox.Simplified.substParams (tparams.zip (erase_all Us)) fs).map
        (L.fieldKind R i))) (.TupleV vs)
  | [], [], _, _, _ => by simpa [Inox.Simplified.substParams] using Has.tupleNil
  | .Param f T0 :: fs, w :: vs, hvs, .cons hw hws, hf => by
    simp only [Inox.Simplified.substParams] at hvs ⊢
    cases hvs with
    | cons hv hr =>
    simp only [List.map_cons]
    refine .tupleCons ?_ (has_fn_fields hS hi hK hA hUs hr hws fun g U hm => hf g U (by simp [hm]))
    rcases hf f T0 (by simp) with hp | ⟨harr, hok, g, hg, hcd⟩
    · rw [fieldKind_nfn L R hi (notRich_plain hS hp) (nfn_of_plainField hp), fieldKindOf, fieldKindOfTy_subst_erase]
      refine has_data_of_ofTy hS hK hv ?_
      rw [plainFieldE_subst]
      exact plainFieldE_of (A := L.ins R) hA hp
    · rw [fieldKind_subst L R harr, hg]
      exact .code (hcd w (hw harr hok hUs).1 (hw harr hok hUs).2)
  | [], _ :: _, hvs, _, _ => by cases hvs
  | .Param _ _ :: _, [], hvs, _, _ => by simp only [Inox.Simplified.substParams] at hvs; cases hvs

/-- A value of a sort of `fnSort`, where the function values of its fields are of their types, is
of the kind of its sort. -/
theorem has_fnSort {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true) {i s : Id} {Us : List Ty} {v : Value}
    (hfn : L.fnSort R i = true) (hi : L.instIs R i s Us = true)
    (hUs : R.total = true → erase_all Us = Us)
    (hv : OfTy R.ctors R.sorts (.ADTType s Us) v) (hF : FieldFns O R (.ADTType s Us) v) :
    Has (L.sig R).kinds (CodeTyE O R L) (.data i) v := by
  obtain ⟨hnm, rfl, htp⟩ := instIs_spec hi
  cases hv with
  | @adt c _ _ fs vs tparams inv eq hc hs hl hvs vtps he =>
  subst he
  have hfn0 := hfn
  unfold Link.fnSort at hfn
  simp only [Bool.and_eq_true, List.all_eq_true] at hfn
  obtain ⟨⟨⟨hS, hκS⟩, -⟩, hcs⟩ := hfn
  have hc' := hcs _ (lookup_ctor_mem hc).1
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at hc'
  obtain ⟨hκ, hfs⟩ := hc'
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hκ
  have hA : ∀ s ∈ L.dataSorts R, erase_all ((L.ins R).targs s) = (L.ins R).targs s := fun s hs =>
    (plainSort_spec (hS s hs)).choose_spec.choose_spec.choose_spec.2.2.1
  have hK := dataSorts_hK hS hκS
  have hif : L.instFields R i fs =
      Inox.Simplified.substParams (tparams.zip (erase_all Us)) fs := by
    rw [instFields_eq, instFieldsA_of (A := L.ins R) hs, htp]; rfl
  have hkc : (L.sig R).kinds c (erase_all Us) = some (i,
      (Inox.Simplified.substParams (tparams.zip (erase_all Us)) fs).map (L.fieldKind R i)) := by
    rw [← hif]
    simp [Link.sig, Link.ctorKinds, hc', hc, hnm, ← htp, Inox.Lowered.tysEqB_refl]
  refine .data hkc (has_fn_fields (List.all_eq_true.mpr hS)
    (by simpa using fnSort_notRich hfn0) hK hA hUs hvs
    (hF fs tparams inv eq hc hs) fun f T0 hm => ?_)
  have := hfs _ hm
  simp only [Bool.or_eq_true, Bool.and_eq_true, Link.instSub, hs] at this
  rw [← htp] at this
  rcases this with hp | ⟨⟨⟨harr, hok⟩, hk⟩, hty⟩
  · exact .inl hp
  refine .inr ⟨harr, hok, ?_⟩
  -- the field is matched with the function `g` that its applications call
  generalize hfk : L.fieldKind R i (.Param f T0) = k at hk
  cases k with
  | code g =>
    have hgT := fnSort_disp hψ hs harr hfk hty
    rw [← htp] at hgT
    exact ⟨g, rfl, fun w hw hwt => ⟨_, hgT, hw, hwt⟩⟩
  | _ => simp at hk

/-- A function value is lowered to its code at its type of function values. -/
theorem lowerT_arrow {cs : List Constructor} {ss : List ADTSort} {cd : Ty → Value → Int}
    {K : Id → List Ty → Option Id} {T : Ty} (hT : isArrow T = true) (ps : List Param) (b : Expr) (e : Env) :
    lowerT cs ss cd K T (.ClosureV ps b e) = .IntV (cd T (.ClosureV ps b e)) := by
  cases T <;> simp_all [isArrow, lowerT, lowerV]

/-- The type at which a field of function values is lowered, and the type of the function values
of the field at the instance, have one erasure. -/
theorem erase_fnField {tparams : List Id} {Us : List Ty} {T0 : Ty} (h : isArrow T0 = true) :
    erase (esubst (fun x => (tparams.zip Us).lookup x) T0) =
      erase (fnFieldTy (arrowAt (tparams.zip (erase_all Us)) T0)) := by
  rw [erase_fnFieldTy, arrowAt, ite_eq_left h]
  exact erase_esubst_zip tparams Us T0

/-- The kind of a field of function values: of their codes, or any value. -/
theorem fieldKind_arrow' {L : Link} {R : InputRead} {i f : Id} {T : Ty} (h : isArrow T = true) :
    L.fieldKind R i (.Param f T) = .any ∨ ∃ g, L.fieldKind R i (.Param f T) = .code g := by
  rw [fieldKind_arrow L R h]
  unfold Link.fieldKind0
  cases T <;> simp [isArrow] at h <;>
    (cases hψ : L.ψ.lookup (L.fieldKey i f) <;> cases hv : (R.fvTy (L.fieldKey i f)).isNone <;>
      simp [hψ, hv, isArrow, fieldKindOfTy])

/-- The fields of a value of a sort of `fnSort` respect the codes of the link: those without
function values, and the function values of a field of the codes of a dispatcher, lowered at
the type of the field, which has the erasure of the type of the dispatcher. -/
theorem df_fn_fields {cd : Ty → Value → Int} {R : InputRead} {L : Link} {i : Id} {tparams : List Id}
    {Us : List Ty} :
    ∀ {fs : List Param} {vs : List Value},
      List.Forall₂ (fun p v => match p with
        | .Param f T0 => contains_function v = false ∨ (isArrow T0 = true ∧
          ∀ g, L.fieldKind R i (.Param f T0) = .code g →
            erase (esubst (fun x => (tparams.zip Us).lookup x) T0) =
              erase (L.dTy R g))) fs vs →
      DFs (L.sig R).cmap (linkCT O cd R L)
        ((Inox.Simplified.substParams (tparams.zip (erase_all Us)) fs).map (L.fieldKind R i)) vs
        (lowerTs R.ctors R.sorts cd (L.sig R).ctors
          ((param_types fs).map (esubst fun x => (tparams.zip Us).lookup x)) vs)
  | [], [], _ => by simp [Inox.Simplified.substParams, param_types, lowerTs]; exact .nil
  | .Param f T0 :: fs, v :: vs, .cons hf hr => by
    simp only [Inox.Simplified.substParams, List.map_cons, param_types, lowerTs]
    refine .cons ?_ (df_fn_fields hr)
    rcases hf with hp | ⟨harr, hcode⟩
    · exact .noClo hp
    · rw [fieldKind_subst L R harr]
      rcases fieldKind_arrow' (L := L) (R := R) (i := i) (f := f) harr with hk | ⟨g, hk⟩
      · rw [hk]; exact .other (by simp) (by simp)
      · rw [hk]
        refine .code fun ps b env j hv' hj => ?_
        subst hv'
        have harr' : isArrow (esubst (fun x => (tparams.zip Us).lookup x) T0) = true := by
          cases T0 <;> simp_all [isArrow, esubst, erase, Inox.Local.tsubst]
        rw [lowerT_arrow harr'] at hj
        cases hj
        exact linkCT_ct (hcode g hk) _

/-- What holds of the values of the types of the fields of a constructor holds of its values. -/
theorem forall₂_of_ofTys {cs : List Constructor} {ss : List ADTSort} {σ : List (Id × Ty)}
    {Q : Param → Value → Prop} :
    ∀ {fs : List Param} {vs : List Value}, OfTys cs ss (Inox.Simplified.substParams σ fs) vs →
      (∀ f T0 v, Param.Param f T0 ∈ fs → OfTy cs ss (Inox.Simplified.substTy σ T0) v →
        Q (.Param f T0) v) → List.Forall₂ Q fs vs
  | [], [], _, _ => .nil
  | .Param f T0 :: fs, v :: vs, h, hQ => by
    simp only [Inox.Simplified.substParams] at h
    cases h with
    | cons hv hr =>
    exact .cons (hQ f T0 v (by simp) hv)
      (forall₂_of_ofTys hr fun g U w hm => hQ g U w (by simp [hm]))
  | [], _ :: _, h, _ => by cases h
  | .Param _ _ :: _, [], h, _ => by simp only [Inox.Simplified.substParams] at h; cases h

/-- `forall₂_of_ofTys`, where Inox types the values, and `P` holds of them. -/
theorem forall₂_of_params {O : Oracle} (hO : O.Sound) {Q : Program} (hTW : O.TypingWF Q)
    {θ : List TypeBinding} {P S : Param → Value → Prop} :
    ∀ {fs : List Param} {vs : List Value} {E : Env}, env_types E = θ →
      O.params_have_types Q E vs fs = true → List.Forall₂ P fs vs →
      (∀ f T0 v E', Param.Param f T0 ∈ fs → env_types E' = θ → O.has_type Q E' v T0 = true →
        P (.Param f T0) v → S (.Param f T0) v) → List.Forall₂ S fs vs
  | [], [], _, _, _, _, _ => .nil
  | .Param f T0 :: fs, v :: vs, E, hE, h, .cons hv hr, hS => by
    (rw [(hTW.so hO).params_have_types] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    exact .cons (hS f T0 v E (by simp) hE h.1 hv)
      (forall₂_of_params hO hTW (by rw [Inox.Simplified.env_types_bind]; exact hE) h.2 hr
        fun g U w E' hm => hS g U w E' (by simp [hm]))

/-- The fields of a value are of their kinds. -/
theorem has_tuple_fields {K : Id → List Ty → Option (Id × List LK)} {Cd : Id → Value → Prop}
    {σ : List (Id × Ty)} {k : Param → LK} :
    ∀ {fs : List Param} {vs : List Value},
      List.Forall₂ (fun p v => match p with
        | .Param f T0 => Has K Cd (k (.Param f (Inox.Simplified.substTy σ T0))) v) fs vs →
      Has K Cd (.tuple ((Inox.Simplified.substParams σ fs).map k)) (.TupleV vs)
  | [], [], _ => by simpa [Inox.Simplified.substParams] using Has.tupleNil
  | .Param _ _ :: _, _ :: _, .cons hv hr => by
    simp only [Inox.Simplified.substParams, List.map_cons]
    exact .tupleCons hv (has_tuple_fields hr)

/-- A value of the kind of a parameter of a primitive type is of that type. -/
theorem ofTy_of_has_scalar {L : Link} {R : InputRead} {Cd : Id → Value → Prop}
    {τ : List (Id × Id)} {ds : Insts} {fg cg : List (Ty × Id)} {T : Ty} {v : Value}
    (hT : basicTy T = true) (h : Has (L.sig R).kinds Cd (paramKind τ ds fg cg T) v) :
    OfTy R.ctors R.sorts T v := by
  have ha : argL [] (L.ins R) τ ds (fun _ => false) T = true := argL_basicTy hT
  have hk : valK τ ds T = valK τ (L.ds R) T := by
    cases T <;> first | (simp [basicTy] at hT; done) | simp only [valK]
  rw [argL_paramKind ha, hk] at h
  replace ha : argL [] (L.ins R) τ (L.ds R) (fun _ => false) T = true := argL_basicTy hT
  exact argL_ofTy (S := []) (dsIn_link L R) (richIn_link L R fun _ h => by cases h) rfl ha h

/-- Values of the kinds of parameters of primitive types are of those types. -/
theorem has_prims {L : Link} {R : InputRead} {Cd : Id → Value → Prop} {τ : List (Id × Id)}
    {ds : Insts} {fg cg : List (Ty × Id)} : ∀ {Ts : List Ty} {vs : List Value},
    Ts.all basicTy = true → Has (L.sig R).kinds Cd (.tuple (Ts.map (paramKind τ ds fg cg))) (.TupleV vs) →
    List.Forall₂ (fun v T => OfTy R.ctors R.sorts T v) vs Ts
  | [], [], _, _ => .nil
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | T :: Ts, v :: vs, hT, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hT
    simp only [List.map_cons] at h
    cases h with
    | tupleCons h1 h2 => exact .cons (ofTy_of_has_scalar hT.1 h1) (has_prims hT.2 h2)

/-- A value of a primitive type is an argument of it (`ArgOf`). -/
theorem argOf_scalar {O : Oracle} {R : InputRead} {T : Ty} {v : Value} (hT : basicTy T = true)
    (h : OfTy R.ctors R.sorts T v) : ArgOf O R v T := by
  exact ⟨h, (argL_tcv (P := R.program) (S := []) (A := {}) (τ := [])
    (ds := {}) (fo := fun _ => false) richIn_none rfl (by simp) T (argL_basicTy hT) h).1⟩

theorem argOfs_prims {O : Oracle} {R : InputRead} : ∀ {vs : List Value} {Ts : List Ty},
    Ts.all basicTy = true → List.Forall₂ (fun v T => OfTy R.ctors R.sorts T v) vs Ts →
    List.Forall₂ (ArgOf O R) vs Ts
  | [], [], _, .nil => .nil
  | _ :: _, _ :: _, hT, .cons h hr => by
    simp only [List.all_cons, Bool.and_eq_true] at hT
    exact .cons (argOf_scalar hT.1 h) (argOfs_prims hT.2 hr)

/-- What `gfInfo` reads of a function of the input. -/
theorem gfInfo_spec {R : InputRead} {f u : Id} {Ts : List Ty} {U : Ty}
    (hi : gfInfo R f = some (u, Ts, U)) :
    (∃ ps pts rt, lookup_fun R.funs f = .Ok (.FunDef f [] ps pts rt
      (.UninterpretedCall u [] (ps.map .Variable))) ∧ ps.Nodup) ∧
    (∃ u' T, R.unintTys.find? (·.1 == u) = some (u', [], T) ∧ unintSigTys T = some (Ts, U)) ∧
    Ts.all keptTy = true ∧ keptTy (baseTy U) = true := by
  unfold gfInfo at hi
  split at hi
  · rename_i f0 ps pts rt u0 es hl
    split at hi
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨rfl, hes⟩, hnd⟩ := hc
      rw [argsAreVars_eq hes] at hl
      split at hi
      · rename_i u' T hfd
        split at hi
        · rename_i Ts' U' hst
          split at hi
          · rename_i hc2
            simp only [Option.some.injEq, Prod.mk.injEq] at hi
            obtain ⟨rfl, rfl, rfl⟩ := hi
            simp only [Bool.and_eq_true] at hc2
            exact ⟨⟨ps, pts, rt, hl, hnd⟩, ⟨u', T, hfd, hst⟩, hc2.1.2, hc2.2⟩
          · cases hi
        · cases hi
      · cases hi
    · cases hi
  · cases hi

/-- What `gfCheck` checks of a function `f` of the input and the free function `g` of the query
that its calls are lowered to calls of. -/
theorem gfCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {f g : Id}
    (hc : gfCheck R r L (f, g) = true) :
    (∃ u Ts U, gfInfo R f = some (u, Ts, U) ∧ ∀ s ∈ freeSigs r, s.name = g →
      s.app = false ∧ s.fail = false ∧ s.params.map Prod.snd = Ts ∧ s.ret = baseTy U) ∧
    L.appTy R g = none ∧ (∀ p ∈ L.υ, p.2 ≠ g) ∧ (∀ m ∈ L.mg, m.h ≠ g ∧ m.c ≠ g) ∧
    (∀ p ∈ L.cs, p.1 ≠ g) ∧ (∀ q ∈ L.fps, q.1 ≠ g) ∧ L.lm.lookup g = none ∧
    L.lc.lookup g = none ∧ L.lf.lookup g = none ∧ (∀ t ∈ L.tysAll, t.1 ≠ g) ∧
    (∀ p ∈ L.φ, p.2 ≠ g) ∧ (∀ e ∈ r.equations, (sigOf e).name ≠ g) := by
  unfold gfCheck at hc
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none]
    at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hi, hT⟩, hυ⟩, hmg⟩, hcs⟩, hfps⟩, hlm⟩, hlc⟩, hlf⟩, htys⟩, hφ⟩, he⟩ := hc
  refine ⟨?_, hT, hυ, hmg, hcs, hfps, hlm, hlc, hlf, htys, hφ, he⟩
  revert hi
  rcases h : gfInfo R f with _ | ⟨u, Ts, U⟩
  · simp
  · intro hi
    refine ⟨u, Ts, U, rfl, fun s hs hn => ?_⟩
    simp only [List.all_eq_true] at hi
    have := hi s hs
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, Bool.not_eq_true'] at this
    rcases this with h1 | ⟨⟨⟨ha, hf⟩, hts⟩, hr⟩
    · exact absurd hn h1
    · exact ⟨ha, hf, Inox.Lowered.tysEqB_eq hts, Inox.Lowered.tyEq_eq _ _ _ hr⟩

theorem all_basicTy {Ts : List Ty} (h : Ts.all keptTy = true) : Ts.all basicTy = true :=
  List.all_eq_true.mpr fun T hT => basicTy_of_keptTy (List.all_eq_true.mp h T hT)

theorem has_primKs {L : Link} {R : InputRead} {Cd : Id → Value → Prop} {Ts : List Ty}
    {vs : List Value} (hT : Ts.all keptTy = true)
    (h : Has (L.sig R).kinds Cd (.tuple (Ts.map primK)) (.TupleV vs)) :
    List.Forall₂ (fun v T => OfTy R.ctors R.sorts T v) vs Ts := by
  rw [List.map_congr_left fun T h => primK_eq (τ := []) (ds := {}) (fg := []) (cg := [])
    (List.all_eq_true.mp hT T h)] at h
  exact has_prims (all_basicTy hT) h

/-- A value of a type of `keptTy` is of its kind. -/
theorem has_primK {K : Id → List Ty → Option (Id × List LK)} {Cd : Id → Value → Prop}
    {cs : List Constructor} {ss : List ADTSort} {T : Ty} {v : Value} (hT : keptTy T = true)
    (h : OfTy cs ss T v) : Has K Cd (primK T) v := by
  cases h with
  | int => exact .int _
  | bool => exact .bool _
  | real h => obtain ⟨q, rfl, rfl⟩ := h; exact .real (rat_canon q)
  | bv h => exact .bv h
  | str h => exact .str h
  | _ => simp [keptTy] at hT

/-- A value of a type of `keptTy` is a value of the query of that type. -/
theorem hasV_of_kept {D : List Data} {cs : List Constructor} {ss : List ADTSort} {T : Ty}
    {v : Value} (hT : keptTy T = true) (h : OfTy cs ss T v) : HasV D v T := by
  cases h <;> first | (simp [keptTy] at hT; done) | simp_all [HasV]

/-- The value of the uninterpreted function that the body of a function of `gfInfo` calls, at
arguments of the types of its parameters, in the semantics, is of the type that its result refines. -/
theorem gf_unint_ofTy_sem {O : Oracle} (_ : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hit : R.InterpsTyped O) {f u : Id} {Ts : List Ty} {U : Ty}
    (hi : gfInfo R f = some (u, Ts, U)) {vs : List Value}
    (hpr : List.Forall₂ (fun v T => OfTy R.ctors R.sorts T v) vs Ts) {fuel : Int} {v : Value}
    (hv : unintSem O R.program fuel u vs = .Ok v) : OfTy R.ctors R.sorts (baseTy U) v := by
  obtain ⟨-, ⟨u', T, hfd, hst⟩, hTs, -⟩ := gfInfo_spec hi
  have hff : u' = u := by simpa using List.find?_some hfd
  subst hff
  have hfm := List.mem_of_find?_eq_some hfd
  unfold unintSem at hv
  by_cases hpos : fuel ≤ 0
  · simp [hpos] at hv
  simp only [hpos, ite_false, InputRead.program] at hv
  split at hv
  · next f0 tps0 ps' b hl =>
    obtain ⟨hmi, ps'', b', hi'⟩ := lookup_interpretation_mem hl
    simp only [Interpretation.Interpretation.injEq] at hi'
    obtain ⟨h1, h2, rfl, rfl⟩ := hi'
    subst f0 tps0
    split at hv
    · next bs' hbs' =>
      have hft := (hit.2 u' [] _ hfm [] ps' b hmi rfl).1
      simp only [List.zip_nil_left, tyAt_nil] at hft
      have happ : apply O R.program true fuel (interpClosure T ps' b) vs = .Ok v := by
        rw [apply_interp hpos hbs']; exact hv
      unfold FunTyped at hft
      cases T <;> simp only [unintSigTys, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hst <;>
        obtain ⟨rfl, rfl⟩ := hst <;>
        exact ((hft.2.2 vs (argOfs_prims (all_basicTy hTs) hpr)).answer hTW fuel v happ).1
    · cases hv
    · cases hv
  · cases hv
  · cases hv

/-- The value of the uninterpreted function that the body of a function of `gfInfo` calls, at
arguments of the types of its parameters, is of the type that its result refines. -/
theorem gf_unint_ofTy {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hit : R.InterpsTyped O) {f u : Id} {Ts : List Ty} {U : Ty}
    (hi : gfInfo R f = some (u, Ts, U)) {vs : List Value}
    (hpr : List.Forall₂ (fun v T => OfTy R.ctors R.sorts T v) vs Ts) {fuel : Int} {v : Value}
    (hv : unintEval O R.program fuel u vs = .Ok v) : OfTy R.ctors R.sorts (baseTy U) v :=
  gf_unint_ofTy_sem hO hTW hit hi hpr (unintSem_of_eval hO hTW hv)

/-- `gfFn` answers arguments where the uninterpreted function has, in the semantics, a value of
the type that its result refines by that value. -/
theorem gfFn_eq_sem {O : Oracle} (hO : O.Sound) {R : InputRead} {u : Id} {U : Ty}
    {vs : List Value} {fuel : Int} {v : Value} (hv : unintSem O R.program fuel u vs = .Ok v)
    (hs : OfTy R.ctors R.sorts (baseTy U) v) : gfFn O R u U vs = .Ok v := by
  have h : ∃ v, (∃ fuel, unintSem O R.program fuel u vs = .Ok v) ∧
      OfTy R.ctors R.sorts (baseTy U) v := ⟨v, ⟨fuel, hv⟩, hs⟩
  unfold gfFn
  rw [dite_eq_left h]
  obtain ⟨⟨fuel', hv'⟩, -⟩ := h.choose_spec
  rw [unintSem_det hO hv' hv]

/-- `gfFn` answers arguments where the uninterpreted function has a value of the type that
its result refines by that value. -/
theorem gfFn_eq {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {u : Id} {U : Ty} {vs : List Value} {fuel : Int} {v : Value}
    (hv : unintEval O R.program fuel u vs = .Ok v)
    (hs : OfTy R.ctors R.sorts (baseTy U) v) : gfFn O R u U vs = .Ok v :=
  gfFn_eq_sem hO (unintSem_of_eval hO hTW hv) hs

/-- The graph answers a free function of `gf` that no other table answers by `gfFn`. -/
theorem gf_graph {O : Oracle} {R : InputRead} {L : Link} {C : Codes} {f g u : Id}
    {Ts : List Ty} {U : Ty}
    (hnd : (L.gf.map Prod.snd).Nodup) (hm : (f, g) ∈ L.gf) (hi : gfInfo R f = some (u, Ts, U))
    (hT : L.appTy R g = none)
    (hυ : ∀ p ∈ L.υ, p.2 ≠ g) (hmg : ∀ m ∈ L.mg, m.h ≠ g ∧ m.c ≠ g) (hcs : ∀ p ∈ L.cs, p.1 ≠ g)
    (hfp : ∀ q ∈ L.fps, q.1 ≠ g) (hl : L.lm.lookup g = none) (hlc : L.lc.lookup g = none)
    (hlf : L.lf.lookup g = none) (hty : ∀ t ∈ L.tysAll, t.1 ≠ g) :
    appGraph cd O R L C D g = some (gfFn O R u U) := by
  unfold appGraph
  rw [hT, List.find?_eq_none.mpr fun q hq he => hυ q hq (by simpa using he)]
  simp only [mergeGraph]
  have h1 : L.mg.any (·.h == g) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hmg m hm').1 (by simpa using he)
  have h2 : L.mg.any (·.c == g) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hmg m hm').2 (by simpa using he)
  have ht : L.tys.find? (·.1 == g) = none :=
    List.find?_eq_none.mpr fun q hq he => hty q (List.mem_append_left _ hq) (by simpa using he)
  have htD : L.tysD.find? (·.1 == g) = none :=
    List.find?_eq_none.mpr fun q hq he => hty _
      (List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩)) (by simpa using he)
  obtain ⟨q, hq⟩ : ∃ q, L.gf.find? (·.2 == g) = some q := by
    rcases h' : L.gf.find? (·.2 == g) with _ | q
    · exact absurd (List.find?_eq_none.mp h' _ hm) (by simp)
    · exact ⟨q, h'⟩
  have hq1 : q = (f, g) := eq_of_nodup_map hnd (List.mem_of_find?_eq_some hq) hm
    (by simpa using List.find?_some hq)
  subst hq1
  rw [ite_eq_right (by simp only [h1]; decide), ite_eq_right (by simp only [h2]; decide),
    List.find?_eq_none.mpr fun q hq he => hcs q hq (by simpa using he), hl,
    List.find?_eq_none.mpr fun q hq he => hfp q hq (by simpa using he), hlc, hlf]
  simp [typingGraph, ht, htD, gfGraph, hq, hi]

/-- `gfFn` is of the type of the free function of the query, and is the same SMT value at
arguments with the same SMT values. -/
theorem gfFn_ty {O : Oracle} {R : InputRead} {u : Id} {Ts : List Ty} {U : Ty} {D : List Data}
    (hD : DataOk D) (hTs : Ts.all keptTy = true) (hU : keptTy (baseTy U) = true) :
    ∀ vs v, List.Forall₂ (HasV D) vs Ts → gfFn O R u U vs = .Ok v → HasV D v (baseTy U) ∧
      ∀ vs' v', List.Forall₂ (HasV D) vs' Ts → vs.map (trV D) = vs'.map (trV D) →
        gfFn O R u U vs' = .Ok v' → trV D v = trV D v' := by
  have hs : ∀ vs v, gfFn O R u U vs = .Ok v → OfTy R.ctors R.sorts (baseTy U) v := by
    intro vs v h
    unfold gfFn at h
    split at h
    · next h' => cases h; exact h'.choose_spec.2
    · cases h
  have hq : ∀ {T : Ty}, keptTy T = true → plainQField [] T = true := by
    intro T h
    cases T with
    | IntegerType | BooleanType | RealType | StringType => rfl
    | BVType s w => cases s <;> exact h
    | _ => cases h
  have heq : ∀ {vs vs' : List Value} {Ts : List Ty}, Ts.all keptTy = true →
      List.Forall₂ (HasV D) vs Ts → List.Forall₂ (HasV D) vs' Ts →
      vs.map (trV D) = vs'.map (trV D) → vs = vs' := by
    intro vs vs' Ts hTs h1 h2 h
    induction h1 generalizing vs' with
    | nil => cases h2; rfl
    | @cons v T vs Ts hv _ ih =>
      cases h2 with
      | @cons v' _ vs' _ hv' r2 =>
        simp only [List.map_cons, List.cons.injEq] at h
        simp only [List.all_cons, Bool.and_eq_true] at hTs
        rw [trV_inj_plain hD (S := []) rfl v v' T (hq hTs.1) hv hv' h.1, ih hTs.2 r2 h.2]
  intro vs v hvs hv
  refine ⟨hasV_of_kept hU (hs _ _ hv), fun vs' v' hvs' he hv' => ?_⟩
  rw [← heq hTs hvs hvs' he, hv] at hv'
  cases hv'
  rfl

/-- An expression of any type that holds in the semantics holds in the truth evaluator of the
proofs, with some fuel, in programs of total and of partial functions
(`Complete.ftruth_of_detC_holds`). -/
theorem ftruth_of_holds {O : Oracle} (hO : O.Sound) (hR : O.Respects) {PW : Program}
    (hTW : O.TypingWF PW) {P : Program} {E : Env} {p : Expr} (hh : O.holds P E p = true) :
    ∃ n, ftruth noGraph O P n E p = .Ok true :=
  Inox.Complete.ftruth_of_detC_holds hO hR hTW (hTW.true_detC _ (by simp [Question.IsExt]) hh)

/-- An expression that holds in the semantics, of value `true`, has that value in the evaluator of
the proofs, with some fuel (`ftruth_of_holds`). -/
theorem feval_of_holds {O : Oracle} (hO : O.Sound) (hR : O.Respects) {R : InputRead}
    (hTW : O.TypingWF R.program) {E : Env} {p : Expr}
    {fuel : Int} (hh : O.holds R.program E p = true)
    (he : eval O R.program true fuel E p = .Ok (.BoolV true)) :
    ∃ n, feval noGraph O R.program n E p = .Ok (.BoolV true) := by
  obtain ⟨m, hm⟩ := ftruth_of_holds hO hR hTW hh
  have hv : ∃ v, feval noGraph O R.program m E p = .Ok v := by
    by_cases hpf : Inox.FMono.propForm p = false
    · rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hpf] at hm
      rcases hf : fevalA (asmC noGraph O R.program) noGraph O R.program m E p with v | _ | _ <;>
        rw [hf] at hm <;> try cases hm
      exact ⟨v, rfl⟩
    · exact ⟨_, Inox.FMono.feval_propForm (by simpa using hpf)⟩
  obtain ⟨v, hv⟩ := hv
  have hs := Inox.Truth.feval_sound_guarded hO hTW hv
  have := Inox.Bridge.eval_det hO (by rw [hs]; simp) (by rw [he]; simp) |>.symm.trans hs
  rw [he] at this
  cases this
  exact ⟨m, hv⟩

/-- The call of an uninterpreted function without type parameters is the application of its
interpretation, as a closure at any type `T` of the function. -/
theorem unintEval_apply {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (T : Ty) {f : Id} {fuel : Int} {vs : List Value} {v : Value}
    (hv : unintEval O R.program fuel f vs = .Ok v) :
    ∃ ps b, Interpretation.Interpretation f [] ps b ∈ R.interps ∧
      apply O R.program true fuel (interpClosure T ps b) vs = .Ok v := by
  unfold unintEval at hv
  by_cases hpos : fuel ≤ 0
  · simp [hpos] at hv
  simp only [hpos, ite_false, InputRead.program] at hv
  split at hv
  · next f0 tps0 ps' b hl =>
    obtain ⟨hmi, ps'', b', hi⟩ := lookup_interpretation_mem hl
    simp only [Interpretation.Interpretation.injEq] at hi
    obtain ⟨h1, h2, rfl, rfl⟩ := hi
    subst f0 tps0
    split at hv
    · next bs' hbs' =>
      exact ⟨ps', b, hmi,
        Inox.Truth.fapply_sound_guarded hO hTW (by rw [fapply_interp hpos hbs']; exact hv)⟩
    · cases hv
    · cases hv
  · cases hv
  · cases hv

/-- The result of a call of an uninterpreted function without type parameters, of any type
`PiType ps U`, at arguments that have the types of its parameters, has the type `U` of its
result, with the parameters bound to the arguments: its interpretation is of its type
(`InterpsTyped`). The premise on the arguments is all that the refinements of `U` need. -/
theorem unint_typed_of_args {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) (hit : R.InterpsTyped O) {f : Id} {ps : List Param} {U : Ty}
    (hfm : (f, [], Ty.PiType ps U) ∈ R.unintTys) {fuel : Int} {vs : List Value} {v : Value}
    (hargs : List.Forall₂ (ArgOf O R) vs (param_types ps))
    (hpt : O.params_have_types R.program (.Env [] []) vs ps = true)
    (hv : unintEval O R.program fuel f vs = .Ok v) :
    OfTy R.ctors R.sorts (baseTy U) v ∧ ∃ bs, bind_all (param_ids ps) vs = .Ok bs ∧
      O.has_type R.program (.Env [] (append_env bs [])) v U = true := by
  obtain ⟨ps', b, hmi, happ⟩ := unintEval_apply hO hTW (.PiType ps U) hv
  have hft := (hit.2 f [] _ hfm [] ps' b hmi rfl).1
  simp only [List.zip_nil_left, tyAt_nil] at hft
  unfold FunTyped FunTypedE at hft
  obtain ⟨hof, hty⟩ := (hft.2.2 vs hargs).answer hTW fuel v happ
  exact ⟨hof, hty hpt⟩

/-- `unint_typed_of_args` where the functions are total, whatever the refinements of the parameters
(`ResultsRefined`), or where the arguments have the types of the parameters. -/
theorem unint_typed {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) (hit : R.InterpsTyped O) {f : Id} {ps : List Param} {U : Ty}
    (hfm : (f, [], Ty.PiType ps U) ∈ R.unintTys) {fuel : Int} {vs : List Value} {v : Value}
    (hargs : List.Forall₂ (ArgOf O R) vs (param_types ps))
    (hpt : R.total = true ∨ O.params_have_types R.program (.Env [] []) vs ps = true)
    (hv : unintEval O R.program fuel f vs = .Ok v) :
    ∃ bs, bind_all (param_ids ps) vs = .Ok bs ∧
      O.has_type R.program (.Env [] (append_env bs [])) v U = true := by
  rcases hpt with htot | hpt
  · obtain ⟨ps', b, hmi, happ⟩ := unintEval_apply hO hTW (.PiType ps U) hv
    have hrr := (hit.2 f [] _ hfm [] ps' b hmi rfl).2.2 htot
    simp only [List.zip_nil_left, tyAt_nil] at hrr
    obtain ⟨bs, hbs⟩ := Inox.Simplified.bind_of_length (param_ids ps) vs (by
      rw [hargs.length_eq, param_types_len, Inox.Simplified.param_ids_length])
    exact ⟨bs, hbs, hrr vs hargs fuel v happ bs hbs⟩
  · exact (unint_typed_of_args hO hTW hit hfm hargs hpt hv).2

/-- The refinements of the results of the uninterpreted functions of `refsOf` hold of the
results of their interpretations, with some fuel, where their arguments are of the kinds of the
parameters of the functions that applications of their codes call. -/
theorem ref_holds {O : Oracle} (hO : O.Sound) (hR : O.Respects) {R : InputRead} (hTW : O.TypingWF R.program) {r : TermSteps} {L : Link}
    {Cd : Id → Value → Prop} (hit : R.InterpsTyped O) (hυ : unintsCheck R r L = true)
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true) :
    ∀ f xs y pred, (L.refsOf R).lookup f = some (xs, y, pred) → ∀ c g ks k,
      (L.sig R).unints f = some (c, g) → (L.sig R).apps g = some (ks, k) → ∀ fuel vs v,
      Has (L.sig R).kinds Cd (.tuple ks) (.TupleV vs) →
      unintEval O R.program fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval noGraph O R.program fuel0 (.Env [] (.Binding y v :: bs)) pred =
          .Ok (.BoolV true) ∧
        ∀ f' ps U, R.unintTys.find? (·.1 == f) = some (f', [], .PiType ps U) →
          OfTy R.ctors R.sorts (baseTy U) v := by
  intro f xs y pred hr c g ks k hu hg fuel vs v hHas hv
  obtain ⟨f', ps, B, hfd, rfl, hpt, hbe⟩ := refsOf_spec hr
  simp only [Link.sig] at hu
  split at hu
  · next c0 g0 hc hgψ _ =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hu
    obtain ⟨rfl, rfl⟩ := hu
    have hm := Inox.Lowered.mem_of_lookup hc
    obtain ⟨-, hvn, -⟩ := (unintsCheck_spec hυ).2 _ _ hm
    have hff : f' = f := by simpa using List.find?_some hfd
    subst hff
    have hfm := List.mem_of_find?_eq_some hfd
    obtain ⟨Ts, U, hxT, hgT, -⟩ := appCheckL_spec (hψ _ (Inox.Lowered.mem_of_lookup hgψ))
    rw [xTy_fv (fvTy_unint hvn hfd), plainTy_pi_base (fun T h => by
      exact baseTy_basicTy (List.all_eq_true.mp hpt T h))] at hxT
    simp only [Option.some.injEq, Ty.FunctionType.injEq] at hxT
    obtain ⟨rfl, rfl⟩ := hxT
    obtain ⟨-, hg⟩ := sig_apps_inv hg
    simp only [hgT, Option.bind_some, funKinds, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hg
    obtain ⟨rfl, -⟩ := hg
    have hpr := has_prims hpt hHas
    obtain ⟨hof, bs, hbs, ht⟩ := unint_typed_of_args hO hTW hit hfm (argOfs_prims hpt hpr)
      (params_have_types_arg hO hTW hpr fun T hT =>
        argTyOk_basicTy (List.all_eq_true.mp hpt T hT)) hv
    obtain ⟨hw_hh, hh⟩ := (refHolds_of_has_type hO hTW _ ht).1
    have hh0 := hh
    rw [(hTW.so hO).holds _ _ _ hw_hh] at hh
    simp only [decide_eq_true_eq, Bool.and_eq_true] at hh
    obtain ⟨fuel0, w0, he, hw0⟩ := hh
    obtain rfl := holds_bool (by
      simp only [InputRead.program] at he
      exact boolExpr_eval hO hbe he) hw0
    obtain ⟨fuel1, hp1⟩ := feval_of_holds hO hR hTW hh0 he
    refine ⟨fuel1, bs, hbs, by simpa [env_bind, append_env_nil] using hp1,
      fun f'' ps'' U'' hfd'' => by
        rw [hfd] at hfd''
        cases hfd''
        exact hof⟩
  · cases hu

/-- A function that the link lowers calls of is one that `φ` matches the name of. -/
theorem funs_name {L : Link} {R : InputRead} {f g : Id} {o : Option (List Ty)} {ks : List LK} {k : LK}
    (h : (L.sig R).funs f o = some (g, ks, k)) : ∃ n, L.nameAt f o = some n ∧ (n, g) ∈ L.φ := by
  simp only [Link.sig] at h
  split at h
  · next n hn =>
    split at h
    · next g0 _ _ h1 _ =>
      cases (Prod.mk.inj (Option.some.inj h)).1
      exact ⟨n, hn, Inox.Lowered.mem_of_lookup h1⟩
    · cases h
  · cases h

theorem rfuns_funs {L : Link} {R : InputRead} {f : Id} {x : Id × List LK × LK}
    {o : Option (List Ty)} (h : (L.sig R).rfuns f o = some x) : (L.sig R).funs f o = some x ∧
      ∃ h g, L.nameAt f o = some h ∧ (h, g) ∈ L.φ := by
  simp only [Link.sig] at h ⊢
  split at h
  · next hn =>
    split at h
    · next g ks k _ h1 h2 =>
      exact ⟨by simp only [h1, h2]; exact h, _, g, hn, Inox.Lowered.mem_of_lookup h1⟩
    · cases h
  · cases h

/-- A value of a sort of `dataKind`, at the type arguments of the instance that is matched, is of
the kind of the values of the sort. -/
theorem has_dataKind {L : Link} {R : InputRead} {Cd : Id → Value → Prop} {i s : Id} {Us : List Ty}
    {v : Value} (hdk : L.dataKind R i = true)
    (hi : L.instIs R i s Us = true)
    (hv : OfTy R.ctors R.sorts (.ADTType s Us) v) : Has (L.sig R).kinds Cd (.data i) v := by
  simp only [Link.dataKind, Bool.and_eq_true, List.all_eq_true] at hdk
  obtain ⟨⟨hsS, hS⟩, hκc⟩ := hdk
  have hK := dataSorts_hK hS hκc
  obtain ⟨hnm, hsrt, htp⟩ := instIs_spec hi
  have h := has_data_of_ofTy (Cd := Cd) (List.all_eq_true.mpr hS) hK hv
    (by simpa [PlainFieldE, Link.ins, hnm, hsrt, ← htp] using hsS)
  simpa [fieldKindOfTy, Link.ins, hnm] using h

section HasData
variable {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
  {S : List Id} {A : Insts} {K : Id → List Ty → Option (Id × List LK)}
  {Cd : Id → Value → Prop}

/-- The induction hypothesis of `has_data_of_has_type`. -/
def HdIH (O : Oracle) (Pin : Program) (S : List Id) (A : Insts)
    (K : Id → List Ty → Option (Id × List LK)) (Cd : Id → Value → Prop) (n : Nat) : Prop :=
  ∀ v, sizeOf v < n → ∀ (m : Nat) (T : Ty) (E : Env), sizeOf (env_types E) + sizeOf T < m →
    O.has_type Pin E v T = true → PlainFieldE S A (O.resolve (env_types E) T) →
    Has K Cd (fieldKindOfTy A.name (O.resolve (env_types E) T)) v

theorem hd_fields (hO : O.Sound) {Pin : Program} (hTW : O.TypingWF Pin) {n : Nat} (ih : HdIH O Pin S A K Cd n)
    {tps : List Id} {args : List Ty} {tenv : List TypeBinding} :
    ∀ (fs : List Param) (vs : List Value) (E : Env),
      env_types E = bind_types tps args tenv → (∀ v ∈ vs, sizeOf v < n) →
      (∀ f T, Param.Param f T ∈ fs →
        PlainFieldE S A (Inox.Simplified.substTy (tps.zip (erase_all (O.resolve_all tenv args))) T)) →
      O.params_have_types Pin E vs fs = true →
      Has K Cd (.tuple ((substParams (tps.zip (erase_all (O.resolve_all tenv args))) fs).map
        (fieldKindOf A.name))) (.TupleV vs)
  | [], [], _, _, _, _, _ => by simpa [substParams] using Has.tupleNil
  | [], _ :: _, _, _, _, _, h => by (rw [(hTW.so hO).params_have_types] at h <;> try twf); simp at h
  | .Param _ _ :: _, [], _, _, _, _, h => by (rw [(hTW.so hO).params_have_types] at h <;> try twf); simp at h
  | .Param f T :: fs, v :: vs, E, henv, hsz, hfs, h => by
    (rw [(hTW.so hO).params_have_types] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    obtain ⟨hv, hvs⟩ := h
    have hrest := hd_fields hO hTW ih fs vs (env_bind E f v)
      (by rw [Inox.Simplified.env_types_bind]; exact henv)
      (fun w hw => hsz w (by simp [hw])) (fun g U hm => hfs g U (by simp [hm])) hvs
    have hp := hfs f T (by simp)
    have hres : O.resolve (env_types E) T =
        Inox.Simplified.substTy (tps.zip (O.resolve_all tenv args)) T := by
      rw [henv]; exact resolve_inst hO tps args tenv T
    have hP : PlainFieldE S A (O.resolve (env_types E) T) := by
      rw [hres, plainFieldE_subst]; exact hp
    have h1 := ih v (hsz v (by simp)) (sizeOf (env_types E) + sizeOf T + 1) T E (by omega) hv hP
    rw [hres, ← fieldKindOfTy_subst_erase] at h1
    simp only [substParams, List.map_cons, fieldKindOf]
    exact .tupleCons h1 hrest

/-- A value of a field type of the sorts `S`, at their type arguments `A`, is of the kind of the
field, from its typing, where the constructors of those sorts are of their fields' kinds in
`K`. -/
theorem has_data_of_has_type (hO : O.Sound) (hTW : O.TypingWF (.Program fns cs ss is eqm ft)) (hS : S.all (plainSort cs ss S A) = true)
    (hK : ∀ c s fs, lookup_ctor cs c = .Ok (.Constructor c (A.sort s) fs) → s ∈ S →
      K c (A.targs s) = some (s, (instFieldsA ss A s fs).map (fieldKindOf A.name))) :
    ∀ n, HdIH O (.Program fns cs ss is eqm ft) S A K Cd n
  | 0, _, h, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, _, 0, _, _, hm, _, _ => absurd hm (Nat.not_lt_zero _)
  | n + 1, v, hsz, m + 1, T, E, hm, h, hP => by
    rw [hO.resolve] at hP ⊢
    cases T with
    | IntegerType =>
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      cases v <;> simp at h
      exact .int _
    | BooleanType =>
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      cases v <;> simp at h
      exact .bool _
    | TypeParameter a =>
      simp only at hP ⊢
      split at hP
      · next b u uenv hl =>
        have hs := lookup_type_size2 hl
        (rw [(hTW.so hO).has_type] at h <;> try twf)
        simp only [hl] at h
        exact has_data_of_has_type hO hTW hS hK (n + 1) v hsz m u (.Env uenv [])
          (by
            have : sizeOf (Ty.TypeParameter a) = 1 + sizeOf a := rfl
            show sizeOf uenv + sizeOf u < m
            omega) h hP
      · exact hP.elim
    | RefinementType y U p =>
      simp only [PlainFieldE, fieldKindOfTy] at hP ⊢
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      simp only [Bool.and_eq_true] at h
      exact has_data_of_has_type hO hTW hS hK (n + 1) v hsz m U E
        (by simp only [Ty.RefinementType.sizeOf_spec] at hm; omega) h.1 hP
    | ADTType s args =>
      simp only [PlainFieldE, fieldKindOfTy] at hP ⊢
      obtain ⟨hsS, hso, hA⟩ := hP
      (rw [(hTW.so hO).has_type] at h <;> try twf)
      generalize A.name s (erase_all (O.resolve_all (env_types E) args)) = i at hsS hso hA ⊢
      subst hso
      cases v with
      | ADTV c tps vs =>
        simp only at h
        split at h
        · next c0 s2 fields hlc =>
          split at h
          · next s3 tparams inv eq hls =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨⟨rfl, rfl⟩, hpv, -⟩ := h
            obtain ⟨_, _, _, hk⟩ := lookup_ctor_mem hlc
            cases hk
            have hc := hK c i fields hlc hsS
            obtain ⟨tparams', inv', eq', hls', -, -, hcs, -⟩ :=
              plainSort_spec (List.all_eq_true.mp hS i hsS)
            rw [hls] at hls'
            cases hls'
            rw [instFieldsA_of hls, ← hA] at hc
            have hvs : ∀ w ∈ vs, sizeOf w < n := fun w hw => by
              have := List.sizeOf_lt_of_mem hw
              simp only [Value.ADTV.sizeOf_spec] at hsz
              omega
            refine .data hc (hd_fields hO hTW (has_data_of_has_type hO hTW hS hK n)
              fields vs (.Env (bind_types tparams args (env_types E)) []) rfl hvs ?_ hpv)
            intro f T hm
            have hf := hcs _ _ _ (lookup_ctor_mem hlc).1 rfl
            have := List.all_eq_true.mp hf _ (substParams_mem (σ := tparams.zip (A.targs i)) hm)
            rw [hA]
            exact plainFieldE_of (fun s hs =>
              (plainSort_spec (List.all_eq_true.mp hS s hs)).choose_spec.choose_spec.choose_spec.2.2.1)
              this
          · cases h
        · cases h
      | _ => simp at h
    | _ => simp [PlainFieldE] at hP
end HasData

/-- What `dsorts` says of a sort at type arguments: their instance is one of `dataKind`. -/
theorem dsorts_spec {L : Link} {R : InputRead} {s : Id} {tps : List Ty}
    (hd : (L.sig R).dsorts s (erase_all tps) = true) :
    L.dataKind R (L.nm s (erase_all tps)) = true ∧
      L.instIs R (L.nm s (erase_all tps)) s tps = true := by
  simp only [Link.sig, Link.dataArg, erase_all_erase_all] at hd
  split at hd
  · next h => simpa [Link.instIs, erase_all_erase_all] using h
  · simp at hd

/-- A value of the type of an instance of `dataKind` is of the kind of the instance, from its
typing. -/
theorem dataKind_has {O : Oracle} (hO : O.Sound) {L : Link} {R : InputRead} (hTW : O.TypingWF R.program)
    {Cd : Id → Value → Prop} {i s : Id} {tps : List Ty} {E : Env} {v : Value}
    (hdk : L.dataKind R i = true) (hi : L.instIs R i s tps = true)
    (hcl : closedTys tps = true) (ht : O.has_type R.program E v (.ADTType s tps) = true) :
    Has (L.sig R).kinds Cd (.data i) v := by
  simp only [Link.dataKind, Bool.and_eq_true, List.all_eq_true] at hdk
  obtain ⟨⟨hsS, hS⟩, hκc⟩ := hdk
  have hK := dataSorts_hK hS hκc
  obtain ⟨hnm, hsrt, htp⟩ := instIs_spec hi
  simp only [InputRead.program] at ht
  have h := has_data_of_has_type (Cd := Cd) hO hTW (List.all_eq_true.mpr hS) hK
    (sizeOf v + 1) v (by omega) (sizeOf (env_types E) + sizeOf (Ty.ADTType s tps) + 1)
    (.ADTType s tps) E (by omega) ht (by
      rw [resolve_closed hO _ (t := .ADTType s tps) (by simpa [closedTy] using hcl)]
      simpa [PlainFieldE, Link.ins, hnm, hsrt, ← htp] using hsS)
  rw [resolve_closed hO _ (t := .ADTType s tps) (by simpa [closedTy] using hcl)] at h
  simpa [fieldKindOfTy, Link.ins, hnm] using h

/-- A witness of a sort of `dsorts` is of the datatype of the instance, from its typing. -/
theorem dsorts_has {O : Oracle} (hO : O.Sound) {L : Link} {R : InputRead} (hTW : O.TypingWF R.program)
    {Cd : Id → Value → Prop} {s : Id} {tps : List Ty} {E : Env} {v : Value}
    (hd : (L.sig R).dsorts s (erase_all tps) = true)
    (hcl : closedTys tps = true) (ht : O.has_type R.program E v (.ADTType s tps) = true) :
    Has (L.sig R).kinds Cd (.data ((L.sig R).instOf s (erase_all tps))) v :=
  dataKind_has hO hTW (dsorts_spec hd).1 (dsorts_spec hd).2 hcl ht

/-- The kind of a field of a type of `plainField S A` is of a value without function values. -/
theorem noCloK_plainField {S : List Id} {A : Insts}
    (hA : ∀ s ∈ S, erase_all (A.targs s) = A.targs s) :
    ∀ {T : Ty}, plainField S A T = true → NoCloK (· ∈ S) (fieldKindOfTy A.name T)
  | .IntegerType, _ => .int
  | .BooleanType, _ => .bool
  | .ADTType s _, h => .data (plainFieldE_of hA h).1
  | .RefinementType _ T _, h => by
    simp only [plainField] at h; simpa only [fieldKindOfTy] using noCloK_plainField hA h
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h | .BVType _ _, h
  | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h | .TupleType _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .PropType, h
  | .PiType _ _, h | .SigmaType _ _, h => by simp [plainField] at h

/-- The fields of the constructors of the sorts of `dataSorts` are of kinds without function
values. -/
theorem dataSorts_kinds_noClo {L : Link} {R : InputRead}
    (hS : ∀ x ∈ L.dataSorts R, plainSort R.ctors R.sorts (L.dataSorts R) (L.ins R) x = true) :
    ∀ c s0 tps ks, (L.sig R).kinds c tps = some (s0, ks) → s0 ∈ L.dataSorts R →
      ∀ k ∈ ks, NoCloK (· ∈ L.dataSorts R) k := by
  intro c s0 tps ks hk hs0 k hk'
  obtain ⟨fs, hc, hnm, rfl, rfl⟩ := link_kinds_inv hk
  obtain ⟨hmem, _⟩ := lookup_ctor_mem hc
  obtain ⟨tparams, inv, eq, hls, -, -, hcs, -⟩ := plainSort_spec (hS _ hs0)
  rw [instFields_eq, instFieldsA_of hls] at hk'
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk'
  obtain ⟨f, T⟩ := p
  have hpf := List.all_eq_true.mp (hcs _ _ _ hmem rfl) _ hp
  rw [fieldKind_nfn L R (plainSort_rich (hS _ hs0)) (notRich_plain (List.all_eq_true.mpr hS) hpf)
    (nfn_of_plainField hpf)]
  exact noCloK_plainField (A := L.ins R) (fun s hs =>
    (plainSort_spec (hS s hs)).choose_spec.choose_spec.choose_spec.2.2.1) hpf

/-- The kind of a field of a type of `PlainFieldE S A` is of a value without function values. -/
theorem noCloK_plainFieldE {S : List Id} {A : Insts} :
    ∀ {T : Ty}, PlainFieldE S A T → NoCloK (· ∈ S) (fieldKindOfTy A.name T)
  | .IntegerType, _ => .int
  | .BooleanType, _ => .bool
  | .ADTType _ _, h => .data h.1
  | .RefinementType _ T _, h => by
    simpa only [fieldKindOfTy] using noCloK_plainFieldE (T := T) h
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h | .BVType _ _, h
  | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h | .TupleType _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .PropType, h
  | .PiType _ _, h | .SigmaType _ _, h => h.elim

/-- A value of an instance of `dataKind` has no function values in it. -/
theorem dataKind_noClo {L : Link} {R : InputRead} {Cd : Id → Value → Prop} {i : Id} {v : Value}
    (hdk : L.dataKind R i = true) (h : Has (L.sig R).kinds Cd (.data i) v) :
    contains_function v = false := by
  simp only [Link.dataKind, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hdk
  obtain ⟨⟨hsS, hS⟩, -⟩ := hdk
  exact has_noClo (dataSorts_kinds_noClo hS) h (.data hsS)

/-- A value of a sort of `dsorts`, at closed type arguments, has no function values in it. -/
theorem dsorts_noCloT {O : Oracle} (hO : O.Sound) {L : Link} {R : InputRead}
    (hTW : O.TypingWF R.program) {s : Id} {tps : List Ty} {E : Env} {v : Value}
    (hd : (L.sig R).dsorts s (erase_all tps) = true) (hcl : closedTys tps = true)
    (ht : O.has_type R.program E v (.ADTType s tps) = true) : contains_function v = false :=
  dataKind_noClo (dsorts_spec hd).1
    (dataKind_has (Cd := fun _ _ => True) hO hTW (dsorts_spec hd).1 (dsorts_spec hd).2 hcl ht)

/-- The variables of the query that witness function values are of their types of `wkeys` in
the link codes. -/
theorem keysIn_link {cd : Ty → Value → Int} {R : InputRead} {L : Link}
    (hnd : ((L.wkeys R).map Prod.fst).Nodup) :
    ∀ e ∈ Link.exs R, KeysIn (linkCT O cd R L) (witKeysP R.program (L.wg R) L.ω e) := by
  intro e he k hk _
  have hm : k ∈ L.wkeys R := List.mem_flatMap.mpr ⟨e, he, hk⟩
  exact lookup_nodup hnd hm

/-- `keysIn_link` where the query also witnesses the parameters `ωg` gives, of the integers. -/
theorem keysIn_linkG {cd : Ty → Value → Int} {R : InputRead} {L : Link}
    (hnd : ((L.wkeys R).map Prod.fst).Nodup) (hgk : ∀ k ∈ L.gkeys R, ¬ CodedShape k.2) :
    ∀ e ∈ Link.exs R, KeysIn (linkCT O cd R L) (witKeysP R.program (L.wg R) (L.ω ++ L.ωg) e) := by
  intro e he k hk hF
  rcases witKeysC_app R.funs (L.wg R) L.ω L.ωg e k hk hF with h | h
  · exact lookup_nodup hnd (List.mem_flatMap.mpr ⟨e, he, h⟩)
  · exact absurd hF (hgk k (List.mem_flatMap.mpr ⟨e, he, h⟩))

/-- A function value is lowered to its code at its type. -/
theorem lowerT_fnShape {cs : List Constructor} {ss : List ADTSort} {cd : Ty → Value → Int}
    {K : Id → List Ty → Option Id} {T : Ty} (h : FnShape T) (ps : List Param) (b : Expr) (e : Env) :
    lowerT cs ss cd K T (.ClosureV ps b e) = .IntV (cd T (.ClosureV ps b e)) := by
  rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  · rw [lowerT]
  · rw [lowerT]
    · rw [lowerV]
    all_goals simp

/-- A function value is lowered to a code, whatever the type. -/
theorem lowerT_closure (cs : List Constructor) (ss : List ADTSort) (cd : Ty → Value → Int)
    (K : Id → List Ty → Option Id) (T : Ty) (ps : List Param) (b : Expr) (e : Env) :
    ∃ j, lowerT cs ss cd K T (.ClosureV ps b e) = .IntV j := by
  have h := lowerT_low cs ss cd K T (.ClosureV ps b e)
  generalize lowerT cs ss cd K T (.ClosureV ps b e) = w at h ⊢
  cases h with
  | clo U => exact ⟨_, rfl⟩
  | other h => exact absurd rfl (h ps b e)

/-- An integer is lowered to itself. -/
theorem lowerT_int (cs : List Constructor) (ss : List ADTSort) (cd : Ty → Value → Int)
    (K : Id → List Ty → Option Id) (T : Ty) (n : Int) : lowerT cs ss cd K T (.IntV n) = .IntV n := by
  have h := lowerT_low cs ss cd K T (.IntV n)
  generalize lowerT cs ss cd K T (.IntV n) = w at h ⊢
  cases h
  rfl

/-- A witness of a function value, of a type of `wkeys`, lowered to its code at that type, is a
code that the dispatcher of the type takes. -/
theorem df_witFn {cd : Ty → Value → Int} {R : InputRead} {L : Link} {K : Id → List Ty → Option Id}
    {y : Id} {v : Value} {T : Ty} {g : Id} (hT : (linkCT O cd R L).wk.lookup y = some T)
    (hg : witFnKind (L.wg R) T = some (.code g)) :
    DF (L.sig R).cmap (linkCT O cd R L) (.code g) v (lowerT R.ctors R.sorts cd K (L.witCodeTy R y) v) := by
  have hT' : (L.wkeys R).lookup y = some T := hT
  obtain ⟨hS, -, g', hgg, hf⟩ := witFnKind_shape hg
  cases hgg
  obtain ⟨Ts, U, hap, her, -⟩ := fnTyGraph_wg hf
  refine .code fun ps b env j hv hj => ?_
  subst hv
  simp only [Link.witCodeTy, hT', Option.getD_some, lowerT_fnShape hS, Value.IntV.injEq] at hj
  subst hj
  exact linkCT_ct (by simp only [Link.dTy, hap, Option.getD_some]; exact her.symm) _

theorem kindOfTy_nc : ∀ T : Ty, (∀ h, kindOfTy T ≠ .code h) ∧ ∀ s, kindOfTy T ≠ .data s
  | .RefinementType _ T _ => by simpa only [kindOfTy] using kindOfTy_nc T
  | .BVType s _ => by cases s <;> simp [kindOfTy]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .TupleType _
  | .SetType _ | .BagType _ | .MapType _ _ | .FunctionType _ _ | .ADTType _ _ | .PropType
  | .PiType _ _ | .SigmaType _ _ => by simp [kindOfTy]

theorem varKindOfTy_nc (T : Ty) :
    (∀ h, varKindOfTy T ≠ .code h) ∧ ∀ s, varKindOfTy T ≠ .data s := by
  cases T <;> first | (simp [varKindOfTy]; done) | exact kindOfTy_nc _

/-- The kinds of the types that `fieldTyOk` lowers are plain. -/
theorem fieldTyOk_plain {M : List (Ty × Id)} : ∀ {T T' : Ty}, fieldTyOk M T T' = true →
    (kindOfTy T).plain = true
  | .RefinementType _ T _, _, h => by
    rw [fieldTyOk] at h; rw [kindOfTy]; exact fieldTyOk_plain h
  | .IntegerType, _, _ | .BooleanType, _, _ | .RealType, _, _ | .ADTType _ _, _, _ => rfl
  | .StringType, _, _ | .TypeParameter _, _, _ | .TupleType _, _, _ | .SetType _, _, _
  | .BagType _, _, _ | .MapType _ _, _, _ | .FunctionType _ _, _, _ | .PropType, _, _
  | .PiType _ _, _, _ | .SigmaType _ _, _, _ => rfl
  | .BVType s _, T', h => by
    cases s <;> first | rfl | (cases T' <;> simp [fieldTyOk] at h)
  | .UnitType, T', h | .CharType, T', h | .FPType _ _, T', h
  | .RoundingModeType, T', h => by cases T' <;> simp [fieldTyOk] at h

theorem fieldTyOk_varPlain {M : List (Ty × Id)} {T T' : Ty} (h : fieldTyOk M T T' = true) :
    (varKindOfTy T).plain = true := by
  cases T with
  | BVType s _ => cases s <;> rfl
  | _ => exact fieldTyOk_plain h

/-- A value of a sort of `fnSort`, of type arguments that erase to those of its instance, is
lowered at its type to a value that respects the codes of the link. -/
theorem df_fnSort {cd : Ty → Value → Int} {R : InputRead} {r : TermSteps} {L : Link}
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true) {i s : Id} {Us : List Ty} {v : Value}
    (hfn : L.fnSort R i = true) (hi : L.instIs R i s Us = true)
    (hv : OfTy R.ctors R.sorts (.ADTType s Us) v) :
    DF (L.sig R).cmap (linkCT O cd R L) (.data i) v
      (lowerT R.ctors R.sorts cd (L.sig R).ctors (.ADTType s Us) v) := by
  obtain ⟨hnm, rfl, htp⟩ := instIs_spec hi
  cases hv with
  | @adt c _ _ fs vs tparams inv eq hc hs hl hvs vtps he =>
  subst he
  unfold Link.fnSort at hfn
  simp only [Bool.and_eq_true, List.all_eq_true] at hfn
  obtain ⟨⟨⟨hS, hκS⟩, -⟩, hcs⟩ := hfn
  have hc' := hcs _ (lookup_ctor_mem hc).1
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at hc'
  obtain ⟨hκ, hfs⟩ := hc'
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hκ
  have hA : ∀ s ∈ L.dataSorts R, erase_all ((L.ins R).targs s) = (L.ins R).targs s := fun s hs =>
    (plainSort_spec (hS s hs)).choose_spec.choose_spec.choose_spec.2.2.1
  have hK := dataSorts_hK hS hκS
  have hif : L.instFields R i fs =
      Inox.Simplified.substParams (tparams.zip (erase_all Us)) fs := by
    rw [instFields_eq, instFieldsA_of (A := L.ins R) hs, htp]; rfl
  have hkc : (L.sig R).kinds c (erase_all Us) = some (i,
      (Inox.Simplified.substParams (tparams.zip (erase_all Us)) fs).map (L.fieldKind R i)) := by
    rw [← hif]
    simp [Link.sig, Link.ctorKinds, hc', hc, hnm, ← htp, Inox.Lowered.tysEqB_refl]
  have hct : ctorTys R.ctors R.sorts (L.srt i) Us c =
      some ((param_types fs).map (esubst fun x => (tparams.zip Us).lookup x)) := by
    simp [ctorTys, hc, hs, hl]
  simp only [lowerT, hct]
  refine .data (ks := (Inox.Simplified.substParams (tparams.zip (erase_all Us)) fs).map
    (L.fieldKind R i)) hkc
    (df_fn_fields (forall₂_of_ofTys hvs fun f T0 w hm hw => ?_))
  have := hfs _ hm
  simp only [Bool.or_eq_true, Bool.and_eq_true, Link.instSub, hs] at this
  rw [← htp] at this
  rcases this with hp | ⟨⟨⟨harr, -⟩, hk⟩, hty⟩
  · left
    have hpe : PlainFieldE (L.dataSorts R) (L.ins R)
        (Inox.Simplified.substTy (tparams.zip Us) T0) := by
      rw [plainFieldE_subst]; exact plainFieldE_of (A := L.ins R) hA hp
    exact has_noClo (dataSorts_kinds_noClo hS)
      (has_data_of_ofTy (Cd := fun _ _ => True) (List.all_eq_true.mpr hS) hK hw hpe)
      (noCloK_plainFieldE hpe)
  right
  refine ⟨harr, fun g hfk => ?_⟩
  rw [erase_fnField harr, htp]
  simp [Link.dTy, fnSort_disp hψ hs harr hfk hty]

/-- A value of the datatype `s` is a value of a constructor of `s`, of fields of the types of its
parameters, where the type parameters of the sort are bound to the type arguments. -/
theorem has_type_adt_lk {O : Oracle} (hO : O.Sound) {fns cs ss is eqs ft}
    (hTW : O.TypingWF (.Program fns cs ss is eqs ft)) {E : Env} {v : Value} {s : Id}
    {tps : List Ty} (h : O.has_type (.Program fns cs ss is eqs ft) E v (.ADTType s tps) = true) :
    ∃ c vtps vs fs s3 tparams inv eq, v = .ADTV c vtps vs ∧
      vtps = erase_all (O.resolve_all (env_types E) tps) ∧
      lookup_ctor cs c = .Ok (.Constructor c s fs) ∧
      lookup_sort ss s = .Ok (.Sort s3 tparams inv eq) ∧
      O.params_have_types (.Program fns cs ss is eqs ft)
        (.Env (bind_types tparams tps (env_types E)) []) vs fs = true := by
  (rw [(hTW.so hO).has_type] at h <;> try twf)
  cases v with
  | ADTV c vtps vs =>
    simp only at h
    split at h
    · next c' s2 fs hc =>
      split at h
      · next s' tparams inv eq hs =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hs2, hvt⟩, hp, -⟩ := h
        subst hs2
        obtain ⟨_, _, _, hk⟩ := lookup_ctor_mem hc
        cases hk
        exact ⟨c, vtps, vs, fs, s', tparams, inv, eq, rfl, hvt, hc, hs, hp⟩
      · simp at h
    · simp at h
  | _ => simp at h

/-- `has_fnSort` and `df_fnSort`, from the typing of the value at closed type arguments. -/
theorem fnSort_of_has_type {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) {r : TermSteps} {L : Link}
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true) {i s : Id} {Us : List Ty}
    {vars : List Binding} {v : Value}
    (hfn : L.fnSort R i = true) (hi : L.instIs R i s Us = true)
    (hcl : Us.all (closedIn 100 []) = true) (hUs : R.total = true → erase_all Us = Us)
    (ht : O.has_type R.program (.Env [] vars) v (.ADTType s Us) = true) :
    Has (L.sig R).kinds (CodeTyE O R L) (.data i) v ∧ ∀ cd : Ty → Value → Int,
      DF (L.sig R).cmap (linkCT O cd R L) (.data i) v
        (lowerT R.ctors R.sorts cd (L.sig R).ctors (.ADTType s Us) v) := by
  have hF := fieldFns_of_has_type hO hTW
    (fun U hU => pair_closed (List.all_eq_true.mp hcl U hU)) ht
  obtain ⟨hnm, rfl, htp⟩ := instIs_spec hi
  have hTW' : O.TypingWF (.Program R.funs R.ctors R.sorts R.interps
      (if R.extEq then .ExtensionalEquality else .NoFunctionEquality)
      (if R.total then .TotalFunctions else .PartialFunctions)) := hTW
  have ht' : O.has_type (.Program R.funs R.ctors R.sorts R.interps
      (if R.extEq then .ExtensionalEquality else .NoFunctionEquality)
      (if R.total then .TotalFunctions else .PartialFunctions))
      (.Env [] vars) v (.ADTType (L.srt i) Us) = true := ht
  have hfn0 := hfn
  unfold Link.fnSort at hfn
  simp only [Bool.and_eq_true, List.all_eq_true] at hfn
  obtain ⟨⟨⟨hS, hκS⟩, hsrt⟩, hcs⟩ := hfn
  obtain ⟨c, vtps, vs, fs, s3, tparams, inv, eq, rfl, hvt, hc, hs, hpv⟩ :=
    has_type_adt_lk hO hTW' ht'
  simp only [env_types, resolve_all_empty hO] at hvt
  subst hvt
  have hs3 : s3 = L.srt i := by
    rw [hs] at hsrt
    simp only [Bool.and_eq_true, beq_iff_eq] at hsrt
    exact hsrt.1.1.1.2
  rw [hs3] at hs
  have hri : L.rich i = false := by simpa using fnSort_notRich hfn0
  have hc' := hcs _ (lookup_ctor_mem hc).1
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at hc'
  obtain ⟨hκ, hfs⟩ := hc'
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hκ
  have hA : ∀ s ∈ L.dataSorts R, erase_all ((L.ins R).targs s) = (L.ins R).targs s := fun s hs =>
    (plainSort_spec (hS s hs)).choose_spec.choose_spec.choose_spec.2.2.1
  have hK := dataSorts_hK hS hκS
  have hif : L.instFields R i fs =
      Inox.Simplified.substParams (tparams.zip (erase_all Us)) fs := by
    rw [instFields_eq, instFieldsA_of (A := L.ins R) hs, htp]; rfl
  have hkc : (L.sig R).kinds c (erase_all Us) = some (i,
      (Inox.Simplified.substParams (tparams.zip (erase_all Us)) fs).map (L.fieldKind R i)) := by
    rw [← hif]
    simp [Link.sig, Link.ctorKinds, hc', hc, hnm, ← htp, Inox.Lowered.tysEqB_refl]
  have hl : tparams.length = Us.length := by
    rw [hs] at hsrt
    simp only [Bool.and_eq_true, beq_iff_eq] at hsrt
    rw [hsrt.1.2, ← htp, erase_all_length]
  have hct : ctorTys R.ctors R.sorts (L.srt i) Us c =
      some ((param_types fs).map (esubst fun x => (tparams.zip Us).lookup x)) := by
    simp [ctorTys, hc, hs, hl]
  -- each field is of its kind, and has no function values or is one of the dispatcher of the kind
  have key := forall₂_of_params (S := fun p w => match p with
      | .Param f T0 => Has (L.sig R).kinds (CodeTyE O R L) (L.fieldKind R i
          (.Param f (Inox.Simplified.substTy (tparams.zip (erase_all Us)) T0))) w ∧
        (contains_function w = false ∨ (isArrow T0 = true ∧
          ∀ g, L.fieldKind R i (.Param f T0) = .code g →
            erase (esubst (fun x => (tparams.zip Us).lookup x) T0) = erase (L.dTy R g))))
    hO hTW' (θ := bind_types tparams Us []) (by simp [env_types]) hpv
    (hF fs tparams inv eq hc hs) fun f T0 w E hm hE hw hFw => by
      have := hfs _ hm
      simp only [Bool.or_eq_true, Bool.and_eq_true, Link.instSub, hs] at this
      rw [← htp] at this
      dsimp only
      rcases this with hp | ⟨⟨⟨harr, hok⟩, hk⟩, hty⟩
      · have hn := nfn_of_plainField hp
        have hres : O.resolve (env_types E) T0 = Inox.Simplified.substTy (tparams.zip Us) T0 := by
          rw [hE, resolve_inst hO tparams Us [] T0, resolve_all_empty hO]
        have hP : PlainFieldE (L.dataSorts R) (L.ins R) (O.resolve (env_types E) T0) := by
          rw [hres, plainFieldE_subst]; exact plainFieldE_of (A := L.ins R) hA hp
        have hd : ∀ Cd : Id → Value → Prop, Has (L.sig R).kinds Cd (fieldKindOfTy L.nm
            (O.resolve (env_types E) T0)) w := fun Cd =>
          has_data_of_has_type (Cd := Cd) hO hTW' (List.all_eq_true.mpr hS) hK (sizeOf w + 1) w
            (by omega) (sizeOf (env_types E) + sizeOf T0 + 1) T0 E (by omega) hw hP
        refine ⟨?_, .inl (has_noClo (dataSorts_kinds_noClo hS) (hd fun _ _ => True)
          (noCloK_plainFieldE hP))⟩
        have h1 := hd (CodeTyE O R L)
        rw [hres, ← fieldKindOfTy_subst_erase] at h1
        rw [fieldKind_nfn L R hri (notRich_plain (List.all_eq_true.mpr hS) hp) hn, fieldKindOf]
        exact h1
      · have hdisp : ∀ g, L.fieldKind R i (.Param f T0) = .code g →
            L.appTy R g = some (fnFieldTy (arrowAt (tparams.zip (erase_all Us)) T0)) :=
          fun g hfk => by rw [fnSort_disp hψ hs harr hfk hty, ← htp]
        rw [fieldKind_subst L R harr]
        refine ⟨?_, .inr ⟨harr, fun g hg => ?_⟩⟩
        · generalize hfk : L.fieldKind R i (.Param f T0) = k at hk
          cases k with
          | code g =>
            obtain ⟨h1, h2⟩ := hFw harr hok hUs
            exact .code ⟨_, hdisp g hfk, h1, h2⟩
          | _ => simp at hk
        · rw [erase_fnField harr]
          simp [Link.dTy, hdisp g hg]
  refine ⟨.data hkc (has_tuple_fields (key.imp fun p w h => ?_)), fun cd => ?_⟩
  · cases p; exact h.1
  · simp only [lowerT, hct]
    refine .data (ks := (Inox.Simplified.substParams (tparams.zip (erase_all Us)) fs).map
      (L.fieldKind R i)) hkc (df_fn_fields (key.imp fun p w h => ?_))
    cases p; exact h.2

/-- The instance that `dataWitI` gives is the one of `witDK`, where that gives one. -/
theorem witDK_or {R : InputRead} {L : Link} {e : Expr} {s : Id} {tps : List Ty} {i : Id}
    (h : dataWitI (L.sig R) s tps = some i) :
    (forallDK (L.witDK R) e s tps).or (dataWitI (L.sig R) s tps) = some i := by
  cases hd : forallDK (L.witDK R) e s tps with
  | none => simpa using h
  | some j =>
    have hi : i = L.nm s (erase_all tps) := by
      simp only [dataWitI] at h
      split at h <;> cases h
      rfl
    have hj : j = L.nm s (erase_all tps) := by
      cases e <;> simp only [forallDK, reduceCtorEq] at hd
      simp only [Link.witDK] at hd
      split at hd <;> cases hd
      rfl
    simp [hi, hj]

/-- The values of the sorts of `witDK` are of the kinds of their sorts, and respect the codes of
the link where they are lowered at their types. -/
theorem witDK_of_has_type {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) {r : TermSteps} {L : Link}
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true) {i s : Id} {tps : List Ty}
    {vars : List Binding} {v : Value}
    (hd : L.witDK R s tps = some i) (hcl : closedTys tps = true)
    (ht : O.has_type R.program (.Env [] vars) v (.ADTType s tps) = true) :
    Has (L.sig R).kinds (CodeTyE O R L) (.data i) v ∧ ∀ cd : Ty → Value → Int,
      DF (L.sig R).cmap (linkCT O cd R L) (.data i) v
        (lowerT R.ctors R.sorts cd (L.sig R).ctors (.ADTType s tps) v) := by
  unfold Link.witDK at hd
  simp only at hd
  split at hd
  swap
  · cases hd
  rename_i hc
  cases hd
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
  rcases hc with ⟨hi, hd | ⟨⟨hfn, hcl'⟩, hUs⟩⟩
  · have hh := fun Cd => dataKind_has (Cd := Cd) hO hTW hd hi hcl ht
    exact ⟨hh _, fun _ => .noClo (dataKind_noClo hd (hh fun _ _ => True))⟩
  · exact fnSort_of_has_type hO hTW hψ hfn hi hcl'
      (fun h => tysEqB_eq (by simpa [h] using hUs)) ht

/-- A function value of a type of `FnPlainAt` whose function `compFn` gives is of the type of the
function values that it applies (`CodeTyE`), and is lowered to a code that it takes. -/
theorem compFn_codeTy {O : Oracle} {L : Link} {R : InputRead} {T : Ty} {g : Id} {w : Value}
    (h : L.compFn R T = some g) (hF : FnPlainAt O R T w) :
    CodeTyE O R L g w ∧ (FnShape T → ∀ cd : Ty → Value → Int, DF (L.sig R).cmap (linkCT O cd R L) (.code g) w
      (lowerT R.ctors R.sorts cd (L.sig R).ctors T w)) := by
  obtain ⟨Ts, U, ha, he, ht⟩ := compFn_spec h
  obtain ⟨h1, h2⟩ := hF Ts U he ht
  refine ⟨⟨_, ha, h1, fun E => by rw [he]; exact h2 E⟩, fun hS cd => ?_⟩
  refine .code fun ps b env j hv hj => ?_
  subst hv
  simp only [lowerT_fnShape hS, Value.IntV.injEq] at hj
  subst hj
  exact linkCT_ct (by simp only [Link.dTy, ha, Option.getD_some]; exact he.symm) _

mutual
/-- A component of a tuple of a type of `compKind` is of its kind, and relates to the value it
is lowered to as its kind does. -/
theorem comp_has_vk {O : Oracle} {L : Link} {R : InputRead} {Cd : Id → Value → Prop}
    {C : Codes} {CT : DCodes} {cd : Ty → Value → Int}
    (hCd : ∀ g v, Cd g v → ∃ ps b e, v = .ClosureV ps b e)
    (hcf : ∀ T g w, L.compFn R T = some g → FnPlainAt O R T w → FnShape T →
      Cd g w ∧ DF (L.sig R).cmap CT (.code g) w (lowerT R.ctors R.sorts cd (L.sig R).ctors T w)) :
    ∀ {T : Ty} {v : Value} {k : LK}, OfTy R.ctors R.sorts T v → CompFn O R T v →
      compKind (L.dataArg R) (L.compFn R) T = some k →
      VR (L.sig R).cmap C v (lowerT R.ctors R.sorts cd (L.sig R).ctors T v) →
        Has (L.sig R).kinds Cd k v ∧ VK (L.sig R).cmap C k v (lowerT R.ctors R.sorts cd (L.sig R).ctors T v) CT
  | _, _, _, .int _, _, hk, h => by
    simp only [compKind, Option.some.injEq] at hk; subst hk; exact ⟨.int _, ⟨_, rfl⟩, vr_prim h rfl⟩
  | _, _, _, .bool _, _, hk, h => by
    simp only [compKind, Option.some.injEq] at hk; subst hk; exact ⟨.bool _, ⟨_, rfl⟩, vr_prim h rfl⟩
  | _, _, _, .real hr, _, hk, h => by
    simp only [compKind, Option.some.injEq] at hk
    subst hk
    obtain ⟨q, rfl, rfl⟩ := hr
    exact ⟨.real (rat_canon q), ⟨_, _, rfl⟩, vr_prim h rfl⟩
  | _, _, _, @OfTy.adt _ _ c s tps fs vs tparams inv eq hc hs hl hvs vtps he, _, hk, h => by
    simp only [compKind] at hk
    obtain ⟨i, hd, rfl⟩ := Option.map_eq_some_iff.mp hk
    have hd := dataArg_spec hd
    have hh := has_dataKind (Cd := Cd) hd.1 hd.2 (OfTy.adt hc hs hl hvs he)
    exact ⟨hh, vk_of_vr_df (sig_plain L R) hCd (dataKind_notRich hd.1) h hh (.noClo (dataKind_noClo hd.1 hh))⟩
  | _, _, _, @OfTy.tuple _ _ Ts vs hvs, hF, hk, h => by
    simp only [compKind] at hk
    obtain ⟨ks, hks, rfl⟩ := Option.map_eq_some_iff.mp hk
    simp only [lowerT] at h ⊢
    generalize hws : lowerTs R.ctors R.sorts cd (L.sig R).ctors Ts vs = ws at h ⊢
    cases h with
    | prim hp => cases hp
    | tuple hr =>
    subst hws
    simp only [CompFn] at hF
    rw [← map_paramTy Ts] at hks hF hr ⊢
    exact comps_has_vk hCd hcf hvs hF hks hr
  | _, _, _, .fn, hF, hk, h => by
    simp only [compKind] at hk
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hk
    obtain ⟨h1, h2⟩ := hcf _ g _ hg hF (.inl ⟨_, _, rfl⟩)
    exact ⟨.code h1, vk_of_vr_df (sig_plain L R) hCd rfl h (.code h1) h2⟩
  | _, _, _, .pi, hF, hk, h => by
    simp only [compKind] at hk
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hk
    obtain ⟨h1, h2⟩ := hcf _ g _ hg hF (.inr ⟨_, _, rfl⟩)
    exact ⟨.code h1, vk_of_vr_df (sig_plain L R) hCd rfl h (.code h1) h2⟩
  | _, _, _, .bv .., _, hk, _ | _, _, _, .tparam .., _, hk, _ | _, _, _, .refine .., _, hk, _
  | _, _, _, .sigma .., _, hk, _
  | _, _, _, .set .., _, hk, _ | _, _, _, .map .., _, hk, _ | _, _, _, .char .., _, hk, _
  | _, _, _, .unit, _, hk, _ => by
    simp [compKind] at hk
/-- `comp_has_vk` of each component. -/
theorem comps_has_vk {O : Oracle} {L : Link} {R : InputRead} {Cd : Id → Value → Prop}
    {C : Codes} {CT : DCodes} {cd : Ty → Value → Int}
    (hCd : ∀ g v, Cd g v → ∃ ps b e, v = .ClosureV ps b e)
    (hcf : ∀ T g w, L.compFn R T = some g → FnPlainAt O R T w → FnShape T →
      Cd g w ∧ DF (L.sig R).cmap CT (.code g) w (lowerT R.ctors R.sorts cd (L.sig R).ctors T w)) :
    ∀ {fs : List Param} {vs : List Value} {ks : List LK},
      OfTys R.ctors R.sorts fs vs → CompFns O R (fs.map paramTy) vs →
      compKinds (L.dataArg R) (L.compFn R) (fs.map paramTy) = some ks →
      VRs (L.sig R).cmap C vs (lowerTs R.ctors R.sorts cd (L.sig R).ctors (fs.map paramTy) vs) →
      Has (L.sig R).kinds Cd (.tuple ks) (.TupleV vs) ∧
        VK (L.sig R).cmap C (.tuple ks) (.TupleV vs)
          (.TupleV (lowerTs R.ctors R.sorts cd (L.sig R).ctors (fs.map paramTy) vs)) CT
  | _, _, _, .nil, _, hk, _ => by
    simp only [List.map_nil, compKinds, Option.some.injEq] at hk
    subst hk
    exact ⟨.tupleNil, by simp [lowerTs, lowerVs, VK, VKs]⟩
  | _, _, _, .cons hv hr, hF, hk, h => by
    simp only [List.map_cons, paramTy, compKinds] at hk
    simp only [List.map_cons, paramTy, CompFns] at hF
    simp only [List.map_cons, paramTy, lowerTs] at h ⊢
    cases h with
    | cons h1 hs =>
    split at hk
    · next k ks' h1' h2' =>
      cases hk
      obtain ⟨ha, va⟩ := comp_has_vk hCd hcf hv hF.1 h1' h1
      obtain ⟨hb, vb⟩ := comps_has_vk hCd hcf hr hF.2 h2' hs
      refine ⟨.tupleCons ha hb, ?_⟩
      simp only [VK, VKs] at vb ⊢
      exact ⟨va, vb⟩
    · cases hk
end

/-- The integer variables of the query that the link gives any value: the skolems of the
quantifiers of the input that hold, which no variable of the input is lowered to and which are no
witnesses. -/
def cxVars (R : InputRead) (L : Link) (Γt : List (Id × Ty)) : List Id :=
  (Γt.map Prod.fst).filter fun y => L.pre y == none && ((L.wkeys R).lookup y).isNone &&
    (Γt.lookup y matches some .IntegerType) && (L.lc.lookup y).isNone && L.sd.all (·.2.1 != y)

open Eo SmtEval Smtm Inox.Fresh Inox.Extend in
/-- The base clauses are true in the models that agree with the values `bs` of the variables of
the query but for any integer value of one of `cxVars`. -/
def SkolemsFree (G : Graph) (O : Oracle) (P : Program) (R : InputRead) (r : TermSteps)
    (L : Link) (bs : List Binding) : Prop :=
  ∀ y ∈ cxVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query), ∀ M, model_wf M →
    Agrees G O P (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) M → ∀ i,
    ∀ t ∈ r.base, __smtx_model_eval (Inox.Fresh.setConst (nm y) .Int M (.Numeral i))
      (__eo_to_smt t) = .Boolean true

theorem setPredsOf_spec {R : InputRead} {x y : Id} {e : Expr} (h : (x, y, e) ∈ setPredsOf R) :
    Expr.Forall [.Param y .IntegerType] (.Implies (.ElementOfSet (.Variable y) (.Variable x)) e)
      ∈ R.query ∧ x ≠ y ∧ pShape e = true ∧ pBoolT e = true ∧ (∀ z ∈ pVars e, z = y) ∧
      R.vars.lookup x = some (.SetType .IntegerType) := by
  simp only [setPredsOf, List.mem_filterMap] at h
  obtain ⟨qq, hq, hs⟩ := h
  split at hs
  · split at hs
    · next hl =>
      simp only [Bool.and_true, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq,
        Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hs
      obtain ⟨⟨⟨⟨⟨rfl, hxy⟩, hsh⟩, hbt⟩, hv⟩, rfl, rfl, rfl⟩ := hs
      exact ⟨hq, hxy, hsh, hbt, hv, hl⟩
    · simp at hs
  · cases hs

/-- The proposition whose negation holds fails. -/
theorem ftruth_propNot_true {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env}
    {a : Expr} (h : ftruth G O P n env (.PropNot a) = .Ok true) :
    ftruth G O P n env a = .Ok false := by
  rw [ftruthA] at h
  cases hb : ftruthA (asmC G O P) G O P n env a with
  | Ok b => rw [hb] at h; cases b <;> simp_all
  | Stuck => rw [hb] at h; cases h
  | OutOfFuel => rw [hb] at h; cases h

theorem conjNegs_false {G : Graph} {O : Oracle} {P : Program} {m : Int} {env : Env} :
    ∀ {n : Nat} {q e : Expr}, ftruth G O P m env q = .Ok true → e ∈ conjNegs n q →
      ∃ ps b, e = .Forall ps b ∧ ftruth G O P m env (.Forall ps b) = .Ok false
  | 0, _, _, _, h => by simp [conjNegs] at h
  | n + 1, q, e, hq, h => by
    simp only [conjNegs] at h
    split at h
    · next qs =>
      obtain ⟨a, ha, he⟩ := List.mem_flatMap.mp h
      rw [ftruthA] at hq
      exact conjNegs_false (ftruth_all_mem hq a ha) he
    · next ps b =>
      simp only [List.mem_singleton] at h
      subst h
      exact ⟨ps, b, rfl, ftruth_propNot_true hq⟩
    · simp at h

open Classical in
/-- Where the members of the set `x` are constrained, `(forall ((y Int)) (=> (member y x) e))`,
each integer member satisfies the predicate `e` of `y`. -/
theorem setForall_members {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {P : Program} {n : Int}
    {bs : List Binding} {x y : Id} {e : Expr} (hxy : x ≠ y) (hshape : pShape e = true)
    (hbt : pBoolT e = true) (hvars : ∀ z ∈ pVars e, z = y) {A : Ty} {xs : List Value}
    (hx : lookup_var bs x = .Ok (.SetV A xs)) (hints : ∀ w ∈ xs, ∃ a, w = .IntV a)
    (h : ftruth noGraph O P n (.Env [] bs) (.Forall [.Param y .IntegerType]
      (.Implies (.ElementOfSet (.Variable y) (.Variable x)) e)) = .Ok true) :
    ∀ i, .IntV i ∈ xs → pevalE [(y, .IntV i)] e = some (.BoolV true) := by
  intro i hw
  have hty : O.params_have_types P
      (capture (.Env [] bs) (.Forall [.Param y .IntegerType] (.BooleanLiteral true))) [.IntV i]
      [.Param y .IntegerType] = true := by
    rw [(Inox.Bridge.pht_one hO P _ y .IntegerType [.IntV i] (fun _ => by wf_leaf))]
    refine ⟨.IntV i, rfl, ?_⟩
    (rw [hO.has_type] <;> (first | twf | rfl))
  -- the instances at integers never get stuck: the members of the set are integers, and the
  -- predicate is well typed
  have hns : ∀ m, finstance noGraph O P m (.Env [] bs) [.Param y .IntegerType] [.IntV i]
      (.Implies (.ElementOfSet (.Variable y) (.Variable x)) e) ≠ .Stuck := by
    intro m hm
    simp only [finstanceA, param_ids, bind_all, append_env] at hm
    have hy : lookup_var (env_vars (Env.Env [] (Binding.Binding y (.IntV i) :: bs))) y =
        .Ok (.IntV i) := by simp [env_vars, lookup_var]
    have hints' : ∀ ws : List Value, (∀ w ∈ ws, ∃ a, w = .IntV a) →
        ∃ is : List Int, ws = is.map Value.IntV := by
      intro ws
      induction ws with
      | nil => exact fun _ => ⟨[], rfl⟩
      | cons w ws ih =>
        intro hw
        obtain ⟨a, rfl⟩ := hw w (by simp)
        obtain ⟨is, his⟩ := ih fun w h => hw w (by simp [h])
        exact ⟨a :: is, by simp [his]⟩
    obtain ⟨is, his⟩ := hints' xs hints
    rw [his] at hx
    have hxl : lookup_var (Binding.Binding y (Value.IntV i) :: bs) x = .Ok (.SetV A (is.map Value.IntV)) := by
      simp only [lookup_var, hxy, dite_false]; exact hx
    rw [fevalA] at hm
    simp only [feval_boolA, fevalA, feval_setA, env_vars, lookup_var, dite_true, hxl, set_elems,
      set_contains_ints hO] at hm
    split at hm
    · obtain ⟨b, hb⟩ := pBoolT_eval (A := asmC noGraph O P) (G := noGraph) (O := O) (P := P)
        (fuel := m) hy hbt hvars
      simp [hb] at hm
    · cases hm
  obtain ⟨fuel, hi⟩ := forall_true hO h [.IntV i] hty fun _ _ ⟨m, hm⟩ => hns m hm
  simp only [ftinstanceA, param_ids, bind_all, append_env] at hi
  replace hi := Inox.Truth.feval_sound_guarded hO hTW
    (Inox.FMono.ftruth_bool hi (fun _ hv => feval_implies_bool hv))
  have hxl : lookup_var (Binding.Binding y (Value.IntV i) :: bs) x = .Ok (.SetV A xs) := by
    simp only [lookup_var, hxy, dite_false]; exact hx
  have hy : eval O P true fuel (.Env [] (Binding.Binding y (Value.IntV i) :: bs)) (.Variable y) =
      .Ok (.IntV i) := by
    rw [eval]; simp [env_vars, lookup_var]
  have hxs : eval_set O P true fuel (.Env [] (Binding.Binding y (Value.IntV i) :: bs)) (.Variable x) =
      .Ok (.SetV A xs) := by
    rw [eval_set, eval]; simp only [env_vars, hxl]
  have hm : eval_bool O P true fuel (.Env [] (Binding.Binding y (Value.IntV i) :: bs))
      (.ElementOfSet (.Variable y) (.Variable x)) = O.set_contains P fuel xs (.IntV i) := by
    rw [eval_bool, eval]; simp only [hy, hxs, set_elems]
    cases O.set_contains P fuel xs (.IntV i) <;> rfl
  rw [eval] at hi
  rw [hm] at hi
  cases hc : O.set_contains P fuel xs (.IntV i) with
  | Stuck => rw [hc] at hi; cases hi
  | OutOfFuel => rw [hc] at hi; cases hi
  | Ok b =>
    rw [hc] at hi
    have hb' := set_contains_ok (D := []) hO P (.IntV i) xs b (fun w hw c hc => by
      obtain ⟨a, rfl⟩ := hints w hw
      have h1 : O.value_eq P fuel (.IntV a) (.IntV i) = .Ok (decide (a = i)) := by
        rw [hO.value_eq]; simp
      rw [h1] at hc
      cases hc
      simp [trV]) hc
    have hin : trV [] (.IntV i) ∈ xs.map (trV []) := List.mem_map.mpr ⟨_, hw, rfl⟩
    simp only [hin, decide_true] at hb'
    subst hb'
    simp only [dite_true] at hi
    split at hi
    · next c hc =>
      cases hi
      have he : eval O P true fuel (.Env [] (Binding.Binding y (Value.IntV i) :: bs)) e =
          .Ok (.BoolV true) := by
        simp only [eval_bool] at hc
        split at hc
        · next v hv =>
          split at hc
          · cases hc; exact hv
          · cases hc
        · cases hc
        · cases hc
      refine (eval_pevalV e hshape (fun z hz w hw' => ?_) _ he).1
      have := hvars z hz
      subst this
      simp only [env_vars, lookup_var, dite_true, Result.Ok.injEq] at hw'
      subst hw'
      exact ⟨by simp, i, rfl⟩
    · cases hi
    · cases hi

open Eo SmtEval Smtm in
/-- What the clauses of the typings read of the script `r`: the definitions among its base clauses
and those of its fresh symbols, and the terms of these and of its facts. -/
def typedScan (R : InputRead) (r : TermSteps) (L : Link) : Inox.TypedTerms.Scan :=
  let Cs := (Inox.Extend.extend r.base r.fresh).map __eo_to_smt
  Inox.TypedTerms.scanOf Cs (Cs ++ r.facts.map __eo_to_smt) []
    ((L.plainSorts R).contains ·)

open Eo SmtEval Smtm in
/-- The typed terms of the query of `r`, which the link `L` gives it from the input `R`: its
variables, and the terms of constructors without fields that typing symbols are called on. -/
def typedRefs (R : InputRead) (r : TermSteps) (L : Link) : List Inox.TypedTerms.TRef :=
  Inox.TypedTerms.queryRefs R.total (dataOf r) R.ctors R.sorts (L.sig R).cmap
    (Inox.TypedTerms.qVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)) R.query
    ((r.typingCalls.map __eo_to_smt).filterMap fun
      | .eq _ (.Apply _ t) => some t
      | _ => none).eraseDups

open Eo SmtEval Smtm in
/-- How many steps the clauses of the typings take from the terms `rs`: as many as their types are
deep, and as the script has selections and definitions to follow. They end where no step gives a
new term. -/
def typedDepth (sc : Inox.TypedTerms.Scan) (rs : List Inox.TypedTerms.TRef) : Nat :=
  (rs.map fun r => tyDepth r.T).foldr max 0 + sc.sels.length + sc.defs.length + sc.subs.length

open Eo SmtEval Smtm in
/-- The link that `linkCheckAt` holds of where `linkCheck` holds of `L`: `L`, without the
refinements of the results of calls or with them. -/
def Link.accepted (L : Link) (R : InputRead) (r : TermSteps) : Link :=
  if (L.refsOf R).isEmpty || linkCheckAt R r { L with ur := [] } then { L with ur := [] }
  else L.withRefs R r

theorem accepted_cases (L : Link) (R : InputRead) (r : TermSteps) :
    L.accepted R r = { L with ur := [] } ∨ L.accepted R r = L.withRefs R r := by
  unfold Link.accepted; split
  · exact .inl rfl
  · exact .inr rfl

theorem linkCheckAt_accepted {R : InputRead} {r : TermSteps} {L : Link}
    (h : linkCheck R r L = true) : linkCheckAt R r (L.accepted R r) = true := by
  unfold linkCheck at h
  unfold Link.accepted
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  split
  · next hc =>
    rcases h with h | h
    · exact h
    · rcases Bool.or_eq_true_iff.mp hc with hc | hc
      · rw [h.1] at hc; cases hc
      · exact hc
  · next hc =>
    rcases h with h | h
    · exact absurd (Bool.or_eq_true_iff.mpr (.inr h)) hc
    · exact h.2

open Eo SmtEval Smtm in
/-- What a predicate that evaluates to true gives of the terms that its variables have: its
translation at them. The lowering is that of the link that the check accepts. -/
def linkPredEval (R : InputRead) (r : TermSteps) (L : Link) : Inox.TypedTerms.PredTr :=
  Inox.TypedTerms.predTr (Inox.TypedTerms.linkPred R r (L.accepted R r))

open Eo SmtEval Smtm in
/-- The clauses that the types of the variables of the input give of the terms of the query
(`Inox.TypedTerms.typingClauses`): the calls of the typing symbols, the predicates of the
refinements and the invariants of the datatypes. -/
def typedVarsX (R : InputRead) (r : TermSteps) (L : Link) : List SmtTerm :=
  Inox.TypedTerms.typingClauses (dataOf r) R.ctors R.sorts (L.sig R).cmap
    (fun t => Inox.TypedTerms.typingLeaf (dataOf r) (sigsR r) L.tys (L.fnKindOk R) t ++
      (Inox.TypedTerms.predLeaf (linkPredEval R r L) t ++
        Inox.TypedTerms.invLeaf R.sorts (linkPredEval R r L) t))
    (typedDepth (typedScan R r L) (typedRefs R r L)) (typedScan R r L) (typedRefs R r L)

/-- The values of the types of the input whose lowerings are of the datatypes of the query are
lowered to values that the program of the query gives the types of the datatypes, up to their SMT
values: what the refinements of the fields of a datatype ask of a value of the query is what those
of the input ask of the value that it is the lowering of. -/
def LinkTyped (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link) : Prop :=
  ∀ Tin T v v' w CT, fieldTyOk L.μ Tin T = true →
    O.has_type R.program (.Env [] []) v Tin = true →
    VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) (kindOfTy Tin) v v' CT → trV (dataOf r) v' = trV (dataOf r) w →
    HasV (dataOf r) w T → ∃ u, trV (dataOf r) u = trV (dataOf r) w ∧ HasV (dataOf r) u T ∧
      ∀ env, O.has_type (linkProgram R r L) env u T = true

/-- What the link `L` gives of the query of the input `R` in the graph `G`. -/
structure LinkTruth (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link) (G : Graph) :
    Prop where
  /-- an expression that holds in the program of the input has lowerings that hold in the program
  of the query -/
  truth : Inox.TypedTerms.LowerTruth G O R.program (linkProgram R r L)
    (codesT O R.program (linkCd O R.program)) (CodeTy O R L) ((L.accepted R r).sig R)
    (linkCT O (linkCd O R.program) R L)
  typed : LinkTyped O R r L
  /-- the applications of function values that the query has as calls are those of the input -/
  apps : AppsTruth G O R.program (codesT O R.program (linkCd O R.program)) (CodeTy O R L) (L.sig R)
    (linkCT O (linkCd O R.program) R L)
  /-- the constants of the uninterpreted functions are the codes of their interpretations -/
  codes : CodesTruth G O R L (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L)

/-- What holds in the program of an input holds in the evaluator of the proofs, under total and under
partial functions. -/
theorem holdsEval_program {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) {R : InputRead}
    (hTW : O.TypingWF R.program) : Inox.TypedTerms.HoldsEval O R.program := fun _ _ h =>
  ftruth_of_holds hO hRsp hTW h

open Eo SmtEval Smtm Inox.Fresh Inox.Extend in
/-- The translations of the predicates of the input hold where the predicates evaluate to true, in
the models that agree with the evaluation. -/
theorem linkPredEval_ok {G : Graph} {O : Oracle} (hO : O.Sound)
    {R : InputRead} {r : TermSteps} {L : Link}
    (hTW : O.TypingWF R.program) (hty : Inox.Extend.LogosTyping) (hsrc : sourceCheck r = true)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {env : Env} {M : SmtModel} (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M) :
    Inox.TypedTerms.PredEvalOk (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M (linkPredEval R r L) := by
  have hFo := foData_of_source hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  have hS := sigOk_of_check (dataOk_of_check hsrc.1.1.1.1) hFo hsrc.1.1.1.2
  unfold linkPredEval
  have hR : L.refinements R = (L.accepted R r).refinements R := by
    rcases accepted_cases L R r with h | h <;> rw [h]
    · rfl
    · exact (withRefs_refinements _).symm
  have hpl := Inox.TypedTerms.linkPred_plain (R := R) (r := r) (L := L.accepted R r)
    (P := linkProgram R r L) (by rw [← hR]; rfl)
  have hc : (L.sig R).cmap = ((L.accepted R r).sig R).cmap := by
    rcases accepted_cases L R r with h | h <;> rw [h] <;> rfl
  rw [hc]
  exact Inox.TypedTerms.linkPred_ok (L := L.accepted R r) hO hTW hty hS hFo hP.data
    hpl.1 hpl.2 (fun m => call_ty' hO hty hS hP m) hL.truth
    (fun _ T _ hT hf ht => codeTy_of_typed (by
      rcases accepted_cases L R r with h | h <;> rw [h] at hT <;> exact hT) hf ht) hw hM

open Eo SmtEval Smtm Inox.Fresh Inox.Extend in
/-- The translations of the predicates of the input hold where the predicates do, in the models that
agree with the evaluation. -/
theorem linkPredEval_holds {G : Graph} {O : Oracle} (hO : O.Sound) (hRsp : O.Respects)
    {R : InputRead} {r : TermSteps} {L : Link}
    (hTW : O.TypingWF R.program) (hty : Inox.Extend.LogosTyping) (hsrc : sourceCheck r = true)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {env : Env} {M : SmtModel} (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M) :
    Inox.TypedTerms.PredOk (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M (linkPredEval R r L) :=
  fun tenv ctx bs p hc hp => linkPredEval_ok hO hTW hty hsrc hP hL hM hw tenv ctx bs p hc
    (holdsEval_program hO hRsp hTW _ _ hp)

open Eo SmtEval Smtm Inox.Fresh Inox.Extend in
/-- The clauses of `typedVarsX` hold in the models of the base clauses and definitions of the script
that agree with the evaluation, where the graph interprets the typing symbols by `typingGS`, the
query holds where the input does (`LinkTruth`) and the variables are lowerings of values of their
types. -/
theorem typedVarsX_hold {G : Graph} {O : Oracle} (hO : O.Sound) (hRsp : O.Respects)
    {R : InputRead} {r : TermSteps} {L : Link}
    (hTW : O.TypingWF R.program) (hty : Inox.Extend.LogosTyping) (hsrc : sourceCheck r = true)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' →
      (L.sig R).cmap d tps' = some c' → c = d)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hV : Inox.TypedTerms.QueryTyped (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env
      (Inox.TypedTerms.qVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
      R.query)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    (hsat : Inox.Satisfies M (Inox.Extend.extend r.base r.fresh)) :
    ∀ c ∈ typedVarsX R r L, __smtx_model_eval M c = SmtValue.Boolean true := by
  have hFo := foData_of_source hsrc
  have hsrc' := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  have hD := dataOk_of_check hsrc.1.1.1.1
  have hS := sigOk_of_check hD hFo hsrc.1.1.1.2
  have hpr := linkPredEval_holds hO hRsp hTW hty hsrc' hP hL hM hsat.1
  exact Inox.TypedTerms.typingClauses_sound hO hTW hD hK hty hsat.1
    (.append (Inox.TypedTerms.typingLeaf_ok hTW (codesAtTy_link hO hTW) (fun g g0 k T h => ⟨_, hG g g0 k T h,
      fun _ hv => typingGS_of hv⟩) (hM.1 1))
      (.append (Inox.TypedTerms.predLeaf_ok hO hTW hpr) (Inox.TypedTerms.invLeaf_ok hO hTW hpr)))
    (fun c hc => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
      exact hsat.2 t ht)
    (fun _ h => absurd h List.not_mem_nil) (foCtors_plain (plainSorts_ok L R)) (anyFields_link L R)
    (Inox.TypedTerms.queryRefs_hold hO hTW
      (fun h => by simp [partialFns, h]) hV hM.2.1 _) _

open Eo SmtEval Smtm in
/-- What the conclusions of typings read (`Inox.TypedTerms.build`). -/
def linkBuild (R : InputRead) (r : TermSteps) (L : Link) : Inox.TypedTerms.BuildSig :=
  { data := dataOf r, funs := R.funs, ctors := R.ctors, sorts := R.sorts, names := (L.sig R).cmap,
    sigs := sigsR r, tys := L.tys, fk := fkOf false R.program, pr := linkPredEval R r L,
    allC := fun T => (fnTyGraph (L.cg R) T).isNone,
    cmp := Inox.TypedTerms.cmpTy (Inox.TypedTerms.cmpSorts R.ctors R.sorts) Inox.TypedTerms.cmpDepth }

open Eo SmtEval Smtm in
/-- The clauses that conclude that the terms `ks` are of the types of the typing symbols of the
query, from their unfolded typings (`Inox.TypedTerms.buildClauses`). -/
def builtX (R : InputRead) (r : TermSteps) (L : Link) (ks : List SmtTerm) : List SmtTerm :=
  Inox.TypedTerms.buildClauses (linkBuild R r L) 12 ks

open Eo SmtEval Smtm Inox.Fresh Inox.Extend in
/-- The clauses of `builtX` hold in the models that agree with the evaluation, where the graph
interprets the typing symbols by `typingGS`. -/
theorem builtX_hold {G : Graph} {O : Oracle} (hO : O.Sound)
    {R : InputRead} {r : TermSteps} {L : Link}
    (hTW : O.TypingWF R.program) (hty : Inox.Extend.LogosTyping) (hsrc : sourceCheck r = true)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M)
    (ks : List SmtTerm) :
    ∀ c ∈ builtX R r L ks, __smtx_model_eval M c = SmtValue.Boolean true := by
  have hpr := linkPredEval_ok hO hTW hty hsrc hP hL hM hw
  have hFo := foData_of_source hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  exact Inox.TypedTerms.buildClauses_sound (c := linkBuild R r L) hO hTW hty hw
    (sigOk_of_check (dataOk_of_check hsrc.1.1.1.1) hFo hsrc.1.1.1.2) (fkOf_ok false _) hpr (Inox.TypedTerms.cmpTy_ok hO hTW)
      hG fnCodes_le (fun _ h => fnCodes_none h)
    (hM.1 1) 12 ks

open Eo SmtEval Smtm in
/-- The conditions under which the value of the term `z` may not be one that the program of the query
gives the type `T`, in several ways, each with a condition that holds then: none where `T` reaches
no refined field (`Inox.TypedTerms.plainNames`), and those under which it is not the lowering of a value of a type of the input that is lowered to `T`
(`Inox.TypedTerms.build`). -/
def linkAlts (R : InputRead) (r : TermSteps) (L : Link) (T : Ty) (z : SmtTerm) :
    List (List SmtTerm) :=
  let ns := Inox.TypedTerms.plainNames (L.refinements R) (dataOf r)
  (if fieldDataN ns (dataOf r) && fieldTyN ns T then [[]] else []) ++
  (L.μ.map (·.1)).flatMap fun Tin =>
    if fieldTyOk L.μ Tin T then Inox.TypedTerms.build (linkBuild R r L) 12 false [] [] z
      (kindOfTy Tin) Tin T
    else []

open Eo SmtEval Smtm Inox.Fresh Inox.Extend in
/-- One of the conditions of `linkAlts` holds, or the program of the query gives the type `T` to a
value of the value of the term. -/
theorem linkAlts_hold {G : Graph} {O : Oracle} (hO : O.Sound)
    {R : InputRead} {r : TermSteps} {L : Link}
    (hTW : O.TypingWF R.program) (hty : Inox.Extend.LogosTyping) (hsrc : sourceCheck r = true)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M)
    {T : Ty} {z : SmtTerm} {w : Value} (hFT : FragTy (dataOf r) T)
    (hwT : HasV (dataOf r) w T) (hwn : NodupV (dataOf r) w)
    (hz : __smtx_model_eval M z = trV (dataOf r) w) :
    ∀ A ∈ linkAlts R r L T z, (∃ g ∈ A, __smtx_model_eval M g = SmtValue.Boolean true) ∨
      ∃ u, trV (dataOf r) u = trV (dataOf r) w ∧ HasV (dataOf r) u T ∧
        ∀ env', O.has_type (linkProgram R r L) env' u T = true := by
  have hpr := linkPredEval_ok hO hTW hty hsrc hP hL hM hw
  have hsrc' := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc'
  intro A hA
  rcases List.mem_append.mp hA with hA | hA
  · split at hA
    · next hf =>
      simp only [Bool.and_eq_true] at hf
      exact .inr ⟨w, rfl, hwT, fun env' => Inox.TypedTerms.typed_plainOn hO hTW
        (dataOk_of_check hsrc'.1.1.1.1) hf.1 hP.data Inox.TypedTerms.plainOn_programWithR _ _ _ env'
        (Nat.lt_succ_self _) hf.2 hFT hwT hwn⟩
    · cases hA
  obtain ⟨Tin, -, hA⟩ := List.mem_flatMap.mp hA
  split at hA
  · next hf =>
    refine (Inox.TypedTerms.build_ok (c := linkBuild R r L) hO hTW hty hw
      (dataOk_of_check hsrc'.1.1.1.1) (fkOf_ok false _) hpr (Inox.TypedTerms.cmpTy_ok hO hTW)
      hG fnCodes_le (hM.1 1) 12 _ [] [] [] z
      _ Tin T A
      trivial ⟨w, hwT, hz⟩ hA).imp_right fun ⟨v, v', he, _, hT, hr⟩ => ?_
    exact hL.typed Tin T v v' w _ hf hT hr (he.symm.trans hz) hwT
  · cases hA

/-- The signatures of a script that `sourceCheck` accepts are those of the program of the query that
a link gives, in a graph of its free symbols. -/
theorem progTy_of_source {G : Graph} {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}
    (hsrc : sourceCheck r = true) (hG : ∀ e ∈ r.equations, G (sigOf e).name = none)
    (hU : FreeOk G O (linkProgram R r L) (dataOf r) (sigsR r) (freeSigs r)) :
    ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L) := by
  have hFo := foData_of_source hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  exact progTy_of_checkR (O := O) (L.refinements R) (dataOk_of_check hsrc.1.1.1.1) hFo
    hsrc.1.1.1.2 hsrc.1.1.2 hG hU (freeSigs_prop r) (freeSigs_safe r)

open Eo SmtEval Smtm Inox.Fresh Inox.Extend in
/-- The facts that the check doesn't cover hold in the models that agree with the evaluation of
the values that a solution of the input is lowered to, in the graph of the function values of the
input, for a matching of names that the check holds of: a trusted assumption, which holds where
the check covers every fact. The values are those at which the base clauses hold whatever the
values of `cxVars` (`SkolemsFree`). -/
def InputTrustedWith (O : Oracle) (R : InputRead) (r : TermSteps) (L0 : Link) (X : List SmtTerm) : Prop :=
  let cd : Ty → Value → Int := linkCd O R.program
  ∀ L, linkCheckAt R r L = true → ∀ bs,
    SkolemsFree (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) R r L0 bs →
    FactsHoldExcept (Inox.Rules.RulesGood (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
      (linkProgram R r L0) (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r)
    (Inox.Rules.coveredMix r (reachedCoveredT r (L0.refinements R) (resultRefsOf R r L0) L0.fnT.isEmpty (appRefsOf R r L0)
      [] [] (witFlag R r L0) X))
    (extend r.base r.fresh) r.facts

/-- The environment of the variables of the query, whose values are `g`, is related to that of the
variables of the input by the context of the link. -/
private theorem noInput_env {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link}
    {vs : List Value} {bs bs' : List Binding} {g : Id → Value}
    {Pq : Program} (hC : Ctors R.program Pq (L.sig R))
    (hlink : linkCheckAt R r L = true) (hLp0 : linkProgram R r L0 = linkProgram R r L)
    (hFb0 : freeBodies R r L0 = freeBodies R r L)
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs)
    (hff : List.Forall₂ (fun v T => FieldFns O R T v) vs (R.vars.map Prod.snd))
    (hg : ∀ x T y, R.vars.lookup x = some T → L.pre y = some x →
      ∃ v, lookup_var bs x = .Ok v ∧
        ((OfTy R.ctors R.sorts T v ∧ isFnTy T = false) ∨ (FunPlain O R T v ∧ ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true)) ∧
        g y = if isFunArrow T then L.fnVal x (cd (L.xCodeTy R x) v)
          else tdWrap (L.td.lookup y) T (lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ (L.ds R) T v))
    (hl' : ∀ y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst,
      lookup_var bs' y = .Ok (g y))
    (hDH : DataHas cd (CodeTy O R L) (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L)
      R.ctors R.sorts L.τ L.τs L.μ (L.ds R))
    (hpd : ∀ x T, R.vars.lookup x = some T → isFunArrow T = false →
      smKind L.τ (L.ds R) T = none →
      (isPrimTy T || isDataTy T || isTupTy T || isConvTy T) = true) :
    EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
      (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) 0
      (L.ctx R) (Env.Env [] bs) (Env.Env [] bs') (linkCT O cd R L) := by
  unfold linkCheckAt linkCheckWith qArms at hlink
  rw [← hLp0, ← hFb0] at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hvars⟩, hρ⟩, -⟩, -⟩, -⟩, -⟩, hdm⟩, hrm⟩, hψ⟩, -⟩, -⟩,
    -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hlink

  intro x y k hx
  have hx' := hx
  unfold Link.ctx at hx'
  split at hx'
  · next y0 T h1 h2 =>
    have hc := hρ (x, y0) (Inox.Lowered.mem_of_lookup h1)
    split at hx'
    · next hft =>
      obtain ⟨gn, hgn, hyk⟩ := Option.map_eq_some_iff.mp hx'
      simp only [Prod.mk.injEq] at hyk
      obtain ⟨rfl, rfl⟩ := hyk
      simp only [hx, ctxVar, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
      obtain ⟨hpre, y1, hy1, hy⟩ := hc
      obtain ⟨v, hv1, hv2, hgv⟩ := hg x T y0 h2 hpre
      simp only [hft, ↓reduceIte] at hgv
      have hl := hl' y0 (List.mem_map.mpr ⟨y1, hy1, hy⟩)
      have hft' := (funTyped_ofE hv2 hft).1
      obtain ⟨Ts, U, hxT, hgT, -⟩ :=
        appCheckL_spec (hψ (x, gn) (Inox.Lowered.mem_of_lookup hgn))
      rw [xTy_fv (fvTy_var h2)] at hxT
      cases hxT
      obtain ⟨ps, b, e, rfl⟩ := funPlain_closure hft'
      cases hT : L.fnT.lookup gn with
      | none =>
        simp only [Link.fnVal, hgn, hT] at hgv
        refine ⟨_, hv1, .code (codeTy_of_typed hgT (funTyped_ofE hv2 hft).1 (funTyped_ofE hv2 hft).2), .IntV (cd (L.xCodeTy R x) _),
          let ⟨_, hB0, hb0⟩ := codesAt_cd (O := O) (T := L.xCodeTy R x)
            (by simp [Link.xCodeTy, hgn]) _
          vk_code_of hB0 hb0,
          fun _ _ => ?_⟩
        simp only [fevalA, env_vars, hl, hgv]
      | some m =>
        simp only [Link.fnVal, hgn, hT] at hgv
        obtain ⟨B0, hB0, hb0⟩ := codesAt_cd (O := O) (cd := cd) (R := R) (L := L) (h := gn)
          (T := L.xCodeTy R x) (by simp [Link.xCodeTy, hgn]) (.ClosureV ps b e)
        refine ⟨_, hv1, .fn (codeTy_of_typed hgT (funTyped_ofE hv2 hft).1 (funTyped_ofE hv2 hft).2), _,
          ⟨cd (L.xCodeTy R x) _, _, .mk hB0 hb0, rfl,
            Inox.Lowered.fnParams_nodup m,
            Inox.Lowered.fnParams_length m⟩, fun _ _ => ?_⟩
        simp only [fevalA, env_vars, hl, hgv]
    · next hft =>
     cases hsk : smKind L.τ (L.ds R) T with
     | some k0 =>
      simp only [hsk] at hx'
      cases hx'
      simp only [hx, ctxVar, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
      obtain ⟨hpre, y1, hy1, hy⟩ := hc
      obtain ⟨v, hv1, hv2, hgv⟩ := hg x T y0 h2 hpre
      replace hv2 := hv2.imp_right And.left
      simp only [hft, Bool.false_eq_true, ↓reduceIte] at hgv
      rw [tdWrap_of_ne (fun Ts hT => by subst hT; simp [smKind] at hsk)] at hgv
      have hv2 := typed_of_sm (τ := L.τ) (ds := L.ds R) hv2 (by simp [hsk])
      have hl := hl' y0 (List.mem_map.mpr ⟨y1, hy1, hy⟩)
      obtain ⟨hh, hvk⟩ := sm_env (τs := L.τs) (M := L.μ) (CT := linkCT O cd R L) hDH (dataFo_link L R) hC.ctorInj hsk hv2
      exact ⟨v, hv1, hh, _, hvk, fun _ _ => by simp only [fevalA, env_vars, hl, hgv]⟩
     | none =>
     simp only [hsk] at hx'
     split at hx'
     · next c hw =>
      cases hx'
      simp only [hx, ctxVar, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
      obtain ⟨hpre, y1, hy1, hy⟩ := hc
      obtain ⟨v, hv1, hv2, hgv⟩ := hg x T y0 h2 hpre
      replace hv2 := hv2.imp_right And.left
      simp only [hft, Bool.false_eq_true, ↓reduceIte] at hgv
      have hv2 := typed_of_not_fun' hv2 (hpd x T h2 (by simpa using hft) hsk)
      rw [lowerQ_none _ _ _ _ _ _ _ hsk] at hgv
      have hl := hl' y0 (List.mem_map.mpr ⟨y1, hy1, hy⟩)
      cases T <;> simp [wrapTy] at hw
      obtain ⟨c, hw, rfl⟩ := hw
      rw [tdWrap_of_ne (fun _ h => by cases h)] at hgv
      cases hv2 with
      | tparam _ i =>
        simp only [lowerIn, wrapTy, hw, Option.map_some] at hgv
        refine ⟨_, hv1, .wrap i, _, ⟨i, [], rfl, rfl⟩, fun _ _ => ?_⟩
        simp only [fevalA, env_vars, hl, hgv]
     · next hw =>
      have hyk : L.ctxD R y0 T = (y, k) := Option.some.inj hx'
      have hyv : ctxVar y = some y0 := by
        rw [show y = (L.ctxD R y0 T).1 by rw [hyk]]; exact ctxVar_ctxD L R y0 T
      simp only [hx, hyv, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
      obtain ⟨hpre, y1, hy1, hy⟩ := hc
      obtain ⟨v, hv1, hv2, hgv⟩ := hg x T y0 h2 hpre
      replace hv2 := hv2.imp_right And.left
      simp only [hft, Bool.false_eq_true, ↓reduceIte] at hgv
      have hv2 := typed_of_not_fun' hv2 (hpd x T h2 (by simpa using hft) hsk)
      rw [lowerQ_none _ _ _ _ _ _ _ hsk] at hgv
      have hc' := hvars y1 hy1
      rw [hy, hpre] at hc'
      simp only [h2, Bool.and_eq_true] at hc'
      have hl := hl' y0 (List.mem_map.mpr ⟨y1, hy1, hy⟩)
      cases htd : L.td.lookup y0 with
      | some cf =>
        -- a variable of a type of tuples lowered to the construction of a datatype
        obtain ⟨c, fs⟩ := cf
        simp only [htd] at hc' hgv
        obtain ⟨Ts, ks, rfl, hks, hcD⟩ := ctxD_td hc'.1 htd
        rw [hcD] at hyk
        cases hyk
        have htd1 : tdTyOk (dataOf r) L.μ c (.TupleType Ts) y1.2 = true := by
          have := hc'.1
          simp only [Link.tdOk, Bool.and_eq_true] at this
          exact this.1
        have hlw := lowerT_low R.ctors R.sorts cd (L.sig R).ctors (.TupleType Ts) v
        obtain ⟨_, vs0, ws0, -, rfl, hwe, hvr0, -⟩ :=
          lower_tdL (K := (L.sig R).cmap) (fs := fs) hdm (codesT_code (O := O) (P := R.program) cd) hv2 htd1 hlw
        obtain ⟨v', hv1', hF⟩ := bind_lookup_typed R.vars vs bs hbs hff x _ h2
        rw [hv1] at hv1'
        cases hv1'
        have hF' : CompFn O R (.TupleType Ts) (.TupleV vs0) := by
          cases hv2; simpa only [FieldFns, CompFn] using hF
        obtain ⟨hh, hvk⟩ := comp_has_vk (L := L) (R := R) (Cd := CodeTy O R L)
          (CT := linkCT O cd R L) (cd := cd) (fun _ _ h => codeTy_clo h)
          (fun _ _ _ hg hw hS => (compFn_codeTy hg hw).imp (CodeTyE.codeTy _ _) fun h => h hS cd)
          (T := .TupleType Ts) hv2 hF'
          (by simp only [compKind, hks]; rfl) hvr0
        rw [hwe] at hvk
        simp only [VK] at hvk
        refine ⟨_, hv1, .tupd hh, .ADTV c [] ws0, ⟨rfl, hvk⟩, fun _ _ => ?_⟩
        simp only [fevalA, env_vars, hl, hgv, lowerIn_none hw, hwe, tdWrap]
      | none =>
      simp only [htd, tdWrap_none, Bool.and_eq_true, Bool.or_eq_true] at hc' hgv
      refine ⟨v, hv1, ?_⟩
      have hlv : lookup_var (env_vars (Env.Env [] bs')) y0 =
          .Ok (lowerT R.ctors R.sorts cd (L.sig R).ctors T v) := by
        rw [← lowerIn_none hw, ← hgv]; exact hl
      have hlw := lowerT_low R.ctors R.sorts cd (L.sig R).ctors T v
      have hlv' : contains_function v = false →
          lowerT R.ctors R.sorts cd (L.sig R).ctors T v = lowerV (cd T) (L.sig R).ctors v :=
        fun h => lowerT_noClo _ h
      have hk := has_of_typed (K := (L.sig R).kinds) (Cd := CodeTy O R L) hv2
        (nfn_of_prim' (hpd x T h2 (by simpa using hft) hsk))
        (bpf_of_prim' (hpd x T h2 (by simpa using hft) hsk))
      have hvr : isSignedTy T = false → isConvTy T = false →
          VR (L.sig R).cmap (codesT O R.program cd) v (lowerT R.ctors R.sorts cd (L.sig R).ctors T v) := by
        intro hs hcf
        rcases hc'.1 with (((((hp | hd) | hfn) | hwr) | hsm) | htu) | hcv
        · have hTp := primEq_prim hp
          have hu : lowerT R.ctors R.sorts cd (L.sig R).ctors T v = v := by
            rw [lowerT_base (by cases T <;> simp [isPrimTy] at hTp ⊢)
              (by cases T <;> simp [isPrimTy] at hTp ⊢) (by cases T <;> simp [isPrimTy] at hTp ⊢)
              (by cases T <;> simp [isPrimTy] at hTp ⊢) (by cases T <;> simp [isPrimTy] at hTp ⊢),
              lowerV_prim (K := (L.sig R).cmap) hTp hv2]
            cases hv2 <;>
              first | rfl | (simp [isSignedTy] at hs; subst hs; rfl) | simp [isPrimTy] at hTp
          rw [hu]
          exact .prim (prim_of_kind hTp hk)
        · exact (lower_tyL (K := (L.sig R).cmap) hdm (codesT_code (O := O) (P := R.program) cd) hv2 hd hlw).1
        · revert hfn; simp [hft]
        · simp [hw] at hwr
        · simp [smTyOk, hsk] at hsm
        · exact (lower_tupL (K := (L.sig R).cmap) hdm (codesT_code (O := O) (P := R.program) cd) hv2 htu hlw).1
        · simp [convEq_conv hcv] at hcf
      rcases ctxD_cases L R y0 T with he | ⟨i, s, Us, rfl, hdk, hi, he⟩ |
        ⟨Ts, ks, rfl, hks, -, he⟩ | ⟨i, s, Us, x0, B, p0, rfl, hB, hdk, hi, he⟩ |
        ⟨_, _, _, _, -, -, htd', -⟩
      rotate_right
      · simp [htd] at htd'
      · rw [he] at hyk
        unfold ctxOf at hyk
        split at hyk
        · next hs =>
          cases hyk
          cases hv2 <;> simp [isSignedTy] at hs
          subst hs
          rename_i hbits
          refine ⟨.bv hbits, _, ⟨⟨_, rfl⟩, rfl⟩, fun _ _ => ?_⟩
          simp only [fevalA, hlv, hlv' rfl, lowerV]
        · next hs =>
          cases hyk
          refine ⟨has_var_of_typed hv2 (nfn_of_prim' (hpd x T h2 (by simpa using hft) hsk))
        (bpf_of_prim' (hpd x T h2 (by simpa using hft) hsk)),
            lowerT R.ctors R.sorts cd (L.sig R).ctors T v, ?_, fun _ _ => by simp only [fevalA, hlv]⟩
          cases hcf : isConvTy T
          · have hkp : (varKindOfTy T).plain = true := by
              rcases hc'.1 with (((((hp | hd) | hfn) | hwr) | hsm) | htu) | hcv
              · have hTp := primEq_prim hp
                cases T <;> first | rfl | simp [isPrimTy] at hTp
              · exact fieldTyOk_varPlain hd
              · revert hfn; simp [hft]
              · simp [hw] at hwr
              · simp [smTyOk, hsk] at hsm
              · obtain ⟨_, _, rfl, -⟩ := tupTyOk_tup htu; rfl
              · simp [convEq_conv hcv] at hcf
            exact vk_of_vr_df (Cd := CodeTy O R L) (sig_plain L R)
              (fun _ _ h => codeTy_clo h) (plainIn_of_plain hkp (varKindOfTy_nc T).2)
              (hvr (by simpa using hs) hcf)
              (has_var_of_typed hv2 (nfn_of_prim' (hpd x T h2 (by simpa using hft) hsk))
                (bpf_of_prim' (hpd x T h2 (by simpa using hft) hsk)))
              (.other (varKindOfTy_nc T).1 (varKindOfTy_nc T).2)
          · cases hv2 <;> simp [isConvTy] at hcf
            · rw [hlv' rfl]; exact ⟨_, rfl, rfl⟩
            · rw [hlv' rfl]; exact ⟨rfl, rfl⟩
            · rw [hlv' rfl]; exact ⟨_, rfl, rfl⟩
            · rw [hlv' rfl]; exact ⟨_, rfl, rfl⟩
      · rw [he] at hyk
        cases hyk
        rcases Bool.or_eq_true_iff.mp hdk with hdk | hfn
        swap
        · -- a variable of a sort with fields of function values
          obtain ⟨v', hv1', hF⟩ := bind_lookup_typed R.vars vs bs hbs hff x _ h2
          rw [hv1] at hv1'
          cases hv1'
          obtain ⟨hfn, hUs⟩ := Bool.and_eq_true_iff.mp hfn
          exact ⟨has_cd_mono CodeTyE.codeTy
              (has_fnSort hψ hfn hi (fun ht => tysEqB_eq (by simpa [ht] using hUs)) hv2 hF), lowerT R.ctors R.sorts cd (L.sig R).ctors _ v,
            vk_of_vr_df (Cd := CodeTy O R L) (sig_plain L R)
              (fun _ _ h => codeTy_clo h) (fnSort_notRich hfn) (hvr rfl rfl)
              (has_cd_mono CodeTyE.codeTy
                (has_fnSort hψ hfn hi (fun ht => tysEqB_eq (by simpa [ht] using hUs)) hv2 hF))
              (df_fnSort hψ hfn hi hv2),
            fun _ _ => by simp only [fevalA, hlv]⟩
        have hd := has_dataKind (Cd := CodeTy O R L) hdk hi hv2
        exact ⟨hd, lowerT R.ctors R.sorts cd (L.sig R).ctors _ v,
          vk_of_vr_df (Cd := CodeTy O R L) (sig_plain L R)
              (fun _ _ h => codeTy_clo h) (dataKind_notRich hdk) (hvr rfl rfl) hd
            (.noClo (dataKind_noClo hdk hd)),
          fun _ _ => by simp only [fevalA, hlv]⟩
      · -- a variable of a type of tuples, of the kinds of its components
        rw [he] at hyk
        cases hyk
        obtain ⟨v', hv1', hF⟩ := bind_lookup_typed R.vars vs bs hbs hff x _ h2
        rw [hv1] at hv1'
        cases hv1'
        have hF' : CompFn O R (.TupleType Ts) v := by
          cases hv2; simpa only [FieldFns, CompFn] using hF
        obtain ⟨hh, hvk⟩ := comp_has_vk (L := L) (R := R) (Cd := CodeTy O R L)
          (CT := linkCT O cd R L) (cd := cd) (fun _ _ h => codeTy_clo h)
          (fun _ _ _ hg hw hS => (compFn_codeTy hg hw).imp (CodeTyE.codeTy _ _) fun h => h hS cd)
          (T := .TupleType Ts) hv2 hF' (by simp only [compKind, hks]; rfl) (hvr rfl rfl)
        exact ⟨hh, lowerT R.ctors R.sorts cd (L.sig R).ctors _ v, hvk, fun _ _ => by simp only [fevalA, hlv]⟩
      · -- a variable of a refinement of a datatype
        rw [he] at hyk
        cases hyk
        have hv3 := ofTy_baseTy hv2
        rw [baseTy, hB] at hv3
        have hd := has_dataKind (Cd := CodeTy O R L) hdk hi hv3
        exact ⟨hd, lowerT R.ctors R.sorts cd (L.sig R).ctors _ v,
          vk_of_vr_df (Cd := CodeTy O R L) (sig_plain L R)
              (fun _ _ h => codeTy_clo h) (dataKind_notRich hdk) (hvr rfl rfl) hd (.noClo (dataKind_noClo hdk hd)),
          fun _ _ => by simp only [fevalA, hlv]⟩
  · cases hx'
/-- The values of the variables of the query are of the types of the query in the data of the
input. -/
private theorem noInput_hasV {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link}
    {bs : List Binding} {AW AWg : List (Id × Value)} {sk : Id → Int} (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hsrc : sourceCheck r = true) (hlink : linkCheckAt R r L = true)
    (hinst : ‹FunTyping› = mkTyping (linkHs R r L0)) (hLap : L0.appTy R = L.appTy R)
    (hLμ : L0.μ = L.μ) (hLτ : L0.τ = L.τ) (hLτs : L0.τs = L.τs) (hLed : L0.ds R = L.ds R)
    (hLfg : L0.fg = L.fg) (hLna : L0.na = L.na)
    (hlen : ∀ y ps b h, L.lm.lookup y = some (ps, b, h) → L.fnT.lookup h = some ps.length)
    (hg : ∀ x T y, R.vars.lookup x = some T → L.pre y = some x →
      ∃ v, lookup_var bs x = .Ok v ∧
        ((OfTy R.ctors R.sorts T v ∧ isFnTy T = false) ∨ (FunPlain O R T v ∧ ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true)) ∧
        queryVal O cd R r L bs AW AWg sk y = if isFunArrow T then L.fnVal x (cd (L.xCodeTy R x) v)
          else tdWrap (L.td.lookup y) T (lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ (L.ds R) T v))
    (hpd : ∀ x T, R.vars.lookup x = some T → isFunArrow T = false →
      smKind L.τ (L.ds R) T = none →
      (isPrimTy T || isDataTy T || isTupTy T || isConvTy T) = true)
    {I : Id → Option Id}
    (hRCw : RefCtors R.funs R.ctors R.sorts (L.sig R).ctors (dataOf r) (L.refinements R) I L.μ)
    (hnd' : (List.map Prod.fst (L.wkeys R)).Nodup)
    (hAWty : ∀ p ∈ AW, ∃ T, (p.1, T) ∈ L.wkeys R ∧ AWitV O R.program p.2 T)
    (hAWadt : ∀ y, adtWitOk R L y = true → ∃ v, (y, v) ∈ AW) :
    List.Forall₂ (HasV (dataOf r))
      (((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst).map
        (queryVal O cd R r L bs AW AWg sk))
      ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd) := by
  unfold linkCheckAt linkCheckWith qArms at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hvars⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hdm⟩, hrm⟩, -⟩, -⟩, -⟩,
    -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hlmc⟩, -⟩, -⟩, -⟩, -⟩ := hlink

  refine forall₂_map (queryVal O cd R r L bs AW AWg sk) fun p hp => ?_
  have hc := hvars p hp
  split at hc
  · next x hpre =>
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hT, _⟩ := hc
    split at hT
    · next T' hx =>
      obtain ⟨v, _, hv, hgv⟩ := hg x T' p.1 hx hpre
      replace hv := hv.imp_right And.left
      rw [hgv]
      cases htd : L.td.lookup p.1 with
      | some cf =>
        -- a tuple lowered to the construction of a datatype
        obtain ⟨c, fs⟩ := cf
        simp only [htd] at hT
        have htd1 : tdTyOk (dataOf r) L.μ c T' p.2 = true := by
          simp only [Link.tdOk, Bool.and_eq_true] at hT; exact hT.1
        obtain ⟨Ts, -, -, -, -, rfl, -⟩ := tdTyOk_spec htd1
        have hnf : isFunArrow (.TupleType Ts) = false := rfl
        simp only [hnf, Bool.false_eq_true, ↓reduceIte]
        rw [lowerQ_none _ _ _ _ _ _ _ rfl, lowerIn_none rfl]
        obtain ⟨_, _, _, -, -, -, -, hH⟩ := lower_tdL (K := (L.sig R).cmap) (C := codesT O R.program cd) (fs := fs) hdm
          (codesT_code (O := O) (P := R.program) cd) (typed_of_not_fun' hv rfl) htd1
          (lowerT_low R.ctors R.sorts cd (L.sig R).ctors (.TupleType Ts) _)
        exact hH
      | none =>
      simp only [htd, tdWrap_none] at hT ⊢
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hT
      rcases hT with (((((hT | hT) | ⟨hft, hT⟩) | hT) | hT) | hT) | hT
      · have hpT : (isPrimTy T' || isDataTy T') = true := by simp [primEq_prim hT]
        simp only [not_fun_of_prim hpT, Bool.false_eq_true, ↓reduceIte]
        have hv := typed_of_not_fun hv hpT
        have hw : wrapTy L.τ T' = none := by cases T' <;> first | rfl | simp [primEq] at hT
        rw [lowerQ_none _ _ _ _ _ _ _ (by cases T' <;> first | rfl | simp [primEq] at hT), lowerIn_none hw,
          lowerT_noClo (cd T') (by cases hv <;> first | rfl | simp [primEq] at hT),
          lowerV_prim (K := (L.sig R).cmap) (primEq_prim hT) hv]
        exact hasV_query hT hv
      · simp only [not_fun_of_field hT, Bool.false_eq_true, ↓reduceIte]
        have hv := typed_of_not_fun' hv (hpd x T' hx (not_fun_of_field hT)
          (smKind_field hdm hT))
        have hw : wrapTy L.τ T' = none := by cases T' <;> first | rfl | simp [fieldTyOk] at hT
        rw [lowerQ_none _ _ _ _ _ _ _ (smKind_field hdm hT), lowerIn_none hw]
        exact (lower_tyL (K := (L.sig R).cmap) (C := (codesT O R.program cd)) hdm (codesT_code (O := O) (P := R.program) cd) hv hT (lowerT_low _ _ _ _ _ _)).2
      · simp only [hft, ↓reduceIte]
        rcases hT with ⟨hT, hfc⟩ | hTy
        · rw [fnVal_code hfc]
          obtain ⟨y, T⟩ := p
          cases T <;> simp at hT
          simp [HasV]
        · -- a typed function variable: the closure that calls the graph of its applications
          obtain ⟨hk, As, B, h, Ts, U, hpT, hh, hn, hT, hres⟩ := typedVar_spec hTy
          rw [fnVal_typed hh hn]
          obtain ⟨y, T⟩ := p
          simp only at hpT hk ⊢
          subst hpT
          rw [hinst]
          exact ⟨fragTy_of_kind (foData_of_source hsrc) hk, h, _, _, rfl,
            ⟨Ts, U, by rw [hLap]; exact hT, by
              rw [fitsAt_congr hLμ hLτ hLτs hLed hLfg hLap hLna]; exact hres⟩,
            Inox.Lowered.fnParams_nodup _, Inox.Lowered.fnParams_length _⟩
      · split at hT
        · next c s hw hT2 =>
          cases T' <;> simp [wrapTy] at hw
          next a =>
          obtain ⟨c, hw, rfl⟩ := hw
          have hpT : (isPrimTy (.TypeParameter a) || isDataTy (.TypeParameter a)) = true := rfl
          simp only [not_fun_of_prim hpT, Bool.false_eq_true, ↓reduceIte]
          cases typed_of_not_fun hv hpT with
          | tparam _ i =>
            rw [lowerQ_none _ _ _ _ _ _ _ rfl]
            simp only [lowerIn, wrapTy, hw, Option.map_some]
            rw [hT2]
            exact wrapOk_hasV hT i
        · cases hT
      · have hsk : (smKind L.τ (L.ds R) T').isSome = true := by
          simp only [smTyOk, Bool.and_eq_true] at hT; exact hT.1.1
        have hnf : isFunArrow T' = false := by revert hsk; cases T' <;> simp [smKind, isFunArrow]
        simp only [hnf, Bool.false_eq_true, ↓reduceIte]
        exact sm_hasV (foData_of_source hsrc)
          (dataHasV_link hdm (foData_of_source hsrc) hrm) hT (typed_of_sm hv hsk)
      · simp only [not_fun_of_tup hT, Bool.false_eq_true, ↓reduceIte]
        rw [lowerQ_none _ _ _ _ _ _ _ (smKind_tup hT), lowerIn_none (wrapTy_tup hT)]
        exact (lower_tupL (K := (L.sig R).cmap) (C := codesT O R.program cd) hdm (codesT_code (O := O) (P := R.program) cd)
          (typed_of_not_fun' hv (tup_of_tupTyOk hT)) hT (lowerT_low _ _ _ _ _ _)).2
      · have hcT := convEq_conv hT
        have hnf : isFunArrow T' = false := by revert hcT; cases T' <;> simp [isConvTy, isFunArrow]
        simp only [hnf, Bool.false_eq_true, ↓reduceIte]
        rw [lowerQ_none _ _ _ _ _ _ _ (by revert hcT; cases T' <;> simp [isConvTy, smKind]),
          lowerIn_none (by revert hcT; cases T' <;> simp [isConvTy, wrapTy])]
        have hv' := typed_of_not_fun' hv (by simp [hcT])
        rw [lowerT_noClo (cd T') (by revert hcT; cases hv' <;> simp [isConvTy, contains_function])]
        exact conv_hasV (K := (L.sig R).cmap) (C := codesT O R.program cd) hdm (codesT_code (O := O) (P := R.program) cd T') hv' hT
    · cases hT
  · next hpre =>
    obtain ⟨y, T⟩ := p
    simp only at hc hpre ⊢
    simp only [queryVal, hpre]
    cases hA : AW.lookup y with
    | some v =>
      obtain ⟨T', hT', hw⟩ := hAWty (y, v) (Inox.Lowered.mem_of_lookup hA)
      rw [lookup_nodup hnd' hT'] at hc
      exact (awit_vh (K := (L.sig R).cmap) (cd := cd) (C := codesT O R.program cd) hO hTW hdm hRCw (codesT_code (O := O) (P := R.program) cd) hw hc
        (lowerT_low _ _ _ _ _ _)).2.1
    | none =>
      cases hK : (L.wkeys R).lookup y with
      | none =>
        rw [hK] at hc
        dsimp only at hc
        split at hc
        · -- a variable that names the closures of a lambda
          next hls =>
          obtain ⟨hk, As, B, ps, b, h, Ts, U, rfl, hl, hn, hT, hres⟩ := lamVar_spec hc
          obtain ⟨⟨As', B', hΓ⟩, -⟩ := lamFree_spec (hlmc _ (Inox.Lowered.mem_of_lookup hl))
          have hlen' := hlen _ _ _ _ hl
          rw [hn] at hlen'
          simp only [hΓ, hl]
          rw [hinst, ← Option.some.inj hlen']
          exact ⟨fragTy_of_kind (foData_of_source hsrc) hk, h, _, _, rfl,
            ⟨Ts, U, by rw [hLap]; exact hT, by
              rw [fitsAt_congr hLμ hLτ hLτs hLed hLfg hLap hLna]; exact hres⟩,
            Inox.Lowered.fnParams_nodup _, Inox.Lowered.fnParams_length _⟩
        · next hls =>
          have hln : L.lm.lookup y = none := by revert hls; cases L.lm.lookup y <;> simp
          split at hc
          · next hΓ =>
            have hT : T = .IntegerType := by revert hc; cases T <;> simp
            subst hT
            simp only [hΓ]
            split
            · simp [HasV]
            · obtain ⟨i, hi⟩ := sdElem_getD L bs y (sk y)
              rw [hi]; simp [HasV]
          · next hΓ =>
            have hT : T = .SetType .IntegerType := by
              simp only [Bool.and_eq_true] at hc; revert hc; cases T <;> simp
              next A => cases A <;> simp
            subst hT
            simp only [hΓ]
            obtain ⟨is, -, hi⟩ := sdRest_getD L bs y
            rw [hi]
            refine ⟨rfl, ⟨trivial, .inl ⟨trivial, .inl trivial⟩⟩, hasVall_iff.mpr fun v hv => ?_⟩
            obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
            simp [HasV]
          · next hΓ hΓs =>
            have hT : T = .BooleanType := by revert hc; cases T <;> simp
            subst hT
            simp only [hln]
            split
            · exact absurd ‹_› hΓ
            · exact absurd ‹_› hΓs
            · simp [HasV]
            · simp [HasV]
      | some T' =>
        rw [hK] at hc
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
        rcases hc with ((hc | ⟨-, hok⟩) | hc) | hc
        rotate_right
        · simp only [witFnTyOk, Bool.and_eq_true, Option.isSome_iff_exists] at hc
          obtain ⟨hT, k, hk⟩ := hc
          have hT : T = .IntegerType := by revert hT; cases T <;> simp
          subst hT
          obtain ⟨⟨_, _, rfl⟩ | ⟨_, _, rfl⟩, -⟩ := witFnKind_shape hk <;> simp [hk, HasV]
        · obtain ⟨rfl, hT⟩ := witTyEq_eq hc
          have h := kept_hasV (D := dataOf r)
            (dfltW_witV0 (b := !negated (queryOf r.tuples (appIds r) r.query) y) hT)
          cases T' <;> simp [keptTy] at hT <;> exact h
        · obtain ⟨v, hv⟩ := hAWadt y hok
          obtain ⟨b, hb, -⟩ := lookup_of_mem hv
          simp only [hA] at hb
          cases hb
        · obtain ⟨rfl, Ts, rfl, hT, hf⟩ := witTupOk_spec hc
          simp only [dfltT]
          exact tup_hasV hT hf (tup_dflt hT)
/-- The values of the variables of the query are of their types in the program of Logos. -/
private theorem noInput_typed {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link}
    {bs : List Binding} {AW AWg : List (Id × Value)} {sk : Id → Int} (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L0))
    (htyped : typedCheck R r L0 = true) (hlink : linkCheckAt R r L = true)
    (hLc : (L0.sig R).ctors = (L.sig R).ctors) (hLrefs : L0.refinements R = L.refinements R)
    (hLμ : L0.μ = L.μ) (hLτ : L0.τ = L.τ) (_hLτs : L0.τs = L.τs) (_hLed : L0.ds R = L.ds R)
    (_hLfg : L0.fg = L.fg) (hLkd : L0.kd = L.kd)
    (hLfnT : L0.fnT = L.fnT)
    (hLp0 : linkProgram R r L0 = linkProgram R r L)
    (hFb0 : freeBodies R r L0 = freeBodies R r L)
    (hg2 : ∀ x T y, R.vars.lookup x = some T → L.pre y = some x →
      ∃ v, lookup_var bs x = .Ok v ∧ ((OfTy R.ctors R.sorts T v ∧
          HasNA O R.program T v ∧ isFnTy T = false) ∨
        (FunPlain O R T v ∧ ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true)) ∧
        queryVal O cd R r L bs AW AWg sk y = if isFunArrow T then L.fnVal x (cd (L.xCodeTy R x) v)
          else tdWrap (L.td.lookup y) T (lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ (L.ds R) T v))
    (hDH : DataHas cd (CodeTy O R L) (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L)
      R.ctors R.sorts L.τ L.τs L.μ (L.ds R))
    (hC : Ctors R.program (linkProgram R r L0) (L.sig R))
    (hRCw : RefCtors R.funs R.ctors R.sorts (L.sig R).ctors (dataOf r) (L.refinements R) (invLowFn R r L0) L.μ)
    (hIL : InvLow cd O R.program (programWithR (dataOf r) (L.refinements R) r.equations
      (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) (L.sig R).ctors
      (invLowFn R r L0))
    (hDo : DataOk (dataOf r)) (hFo : FoData (dataOf r))
    (hILA : L.kdOk R = true → InvLowA O R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ L.kdom R.program
      (programWithR (dataOf r) (L.refinements R) r.equations
        (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) (invLowFnA R r L0))
    (hnd' : (List.map Prod.fst (L.wkeys R)).Nodup)
    (hAWty : ∀ p ∈ AW, ∃ T, (p.1, T) ∈ L.wkeys R ∧ AWitV O R.program p.2 T)
    (hAWadt : ∀ y, adtWitOk R L y = true → ∃ v, (y, v) ∈ AW) :
    List.Forall₂
      (fun v T => (L0.fnT = [] ∨ ∀ As B, T ≠ .FunctionType As B) →
        O.has_type (linkProgram R r L0) (Env.Env [] []) v T = true)
      (((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst).map
        (queryVal O cd R r L bs AW AWg sk))
      ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd) := by
  unfold linkCheckAt linkCheckWith qArms at hlink
  rw [← hLp0, ← hFb0] at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hvars⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hdm⟩, hrm⟩, -⟩, -⟩, -⟩,
    -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, htdc⟩ := hlink

  have ht := htyped
  simp only [typedCheck, Bool.and_eq_true, List.all_eq_true] at ht
  obtain ⟨⟨hrc, hrcA⟩, hwr⟩ := ht
  rw [hLc, hLrefs, hLμ] at hrc
  rw [hLc, hLrefs, hLkd] at hrcA
  rw [hLτ, hLrefs] at hwr
  have hRCA := refCtorsA_of (dom := L.kdom) hrcA fun _ _ h => kdom_mem h
  have hRC := refCtors_of (K := (L.sig R).cmap) hrc
  clear hrc
  have hTQm : O.TypingWF (programWithR (dataOf r) (L.refinements R) r.equations
      (freeDefs (freeSigs r) (freeBodies R r L0))) := by
    rw [← hLrefs]; exact hTQ
  refine forall₂_mapP (queryVal O cd R r L bs AW AWg sk) fun p hp hcond => ?_
  have hc := hvars p hp
  split at hc
  · next x hpre =>
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hT, _⟩ := hc
    split at hT
    · next T' hx =>
      obtain ⟨v, _, hv, hgv⟩ := hg2 x T' p.1 hx hpre
      replace hv := hv.imp_right And.left
      rw [hgv]
      cases htd : L.td.lookup p.1 with
      | some cf =>
        -- a tuple lowered to the construction of a datatype
        obtain ⟨c, fs⟩ := cf
        simp only [htd] at hT
        have htd1 : tdTyOk (dataOf r) L.μ c T' p.2 = true := by
          simp only [Link.tdOk, Bool.and_eq_true] at hT; exact hT.1
        obtain ⟨Ts, -, -, -, -, rfl, -⟩ := tdTyOk_spec htd1
        have hnf : isFunArrow (.TupleType Ts) = false := rfl
        simp only [hnf, Bool.false_eq_true, ↓reduceIte]
        rw [lowerQ_none _ _ _ _ _ _ _ rfl, lowerIn_none rfl]
        have hm := htdc.2 _ (Inox.Lowered.mem_of_lookup htd)
        rcases hv with ⟨ho, ht, -⟩ | hf
        · show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
            (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) _ _ _ = true
          rw [hLrefs]
          exact td_typed hO hTW hTQm hdm hRC hIL ho ht htd1 (List.all_eq_true.mpr hm.2)
            (lowerT_low _ _ _ _ _ _) _
        · simp [FunPlain, isArrow] at hf
      | none =>
      simp only [htd, tdWrap_none] at hT ⊢
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hT
      rcases hT with (((((hT | hT) | ⟨hft, hT⟩) | hT) | hT) | hT) | hT
      · have hpT : (isPrimTy T' || isDataTy T') = true := by simp [primEq_prim hT]
        simp only [not_fun_of_prim hpT, Bool.false_eq_true, ↓reduceIte]
        have hv := typed_of_not_fun (hv.imp_left (And.imp_right And.right)) hpT
        have hw : wrapTy L.τ T' = none := by cases T' <;> first | rfl | simp [primEq] at hT
        rw [lowerQ_none _ _ _ _ _ _ _ (by cases T' <;> first | rfl | simp [primEq] at hT), lowerIn_none hw,
          lowerT_noClo (cd T') (by cases hv <;> first | rfl | simp [primEq] at hT),
          lowerV_prim (K := (L.sig R).cmap) (primEq_prim hT) hv]
        exact prim_has_type hO hT hv
      · simp only [not_fun_of_field hT, Bool.false_eq_true, ↓reduceIte]
        have hw : wrapTy L.τ T' = none := by cases T' <;> first | rfl | simp [fieldTyOk] at hT
        rw [lowerQ_none _ _ _ _ _ _ _ (smKind_field hdm hT), lowerIn_none hw]
        rcases hv with ⟨-, ht, -⟩ | hf
        · show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
            (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) _ _ _ = true
          rw [hLrefs]
          exact lower_typed (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hTQm hdm hRC hIL
            (sizeOf v + 1) v (by omega) (sizeOf (env_types (Env.Env [] [])) + sizeOf T' + 1)
            T' p.2 (.Env [] []) (.Env [] []) (by omega)
            (hasNA_has (fun Ts hTs => by subst hTs; simp [fieldTyOk] at hT)
              (by cases T' <;> simp [fieldTyOk, isArrow] at hT ⊢) ht)
            (by rw [show env_types (Env.Env [] []) = [] from rfl, resolve_nil hO]; exact hT)
            _ (lowerT_low _ _ _ _ _ _)
        · cases T' <;> simp [FunPlain, isArrow] at hf <;> simp [fieldTyOk] at hT
      · simp only [hft, ↓reduceIte]
        rcases hT with ⟨hT, hfc⟩ | hTy
        · rw [fnVal_code hfc]
          obtain ⟨y, T⟩ := p
          cases T <;> simp at hT
          (rw [(hTW.so hO).has_type] <;> (first | twf | rfl))
        · -- typed function variables are only in links that the theorem doesn't type
          exfalso
          obtain ⟨-, As, B, h, -, -, hpT, hh, hn, -⟩ := typedVar_spec hTy
          rcases hcond with h0 | h0
          · rw [hLfnT] at h0
            rw [h0] at hn
            cases hn
          · exact h0 As B hpT
      · split at hT
        · next c s hw hT2 =>
          cases T' <;> simp [wrapTy] at hw
          next a =>
          obtain ⟨c, hw, rfl⟩ := hw
          have hpT : (isPrimTy (.TypeParameter a) || isDataTy (.TypeParameter a)) = true := rfl
          simp only [not_fun_of_prim hpT, Bool.false_eq_true, ↓reduceIte]
          cases typed_of_not_fun (hv.imp_left (And.imp_right And.right)) hpT with
          | tparam _ i =>
            rw [lowerQ_none _ _ _ _ _ _ _ rfl]
            simp only [lowerIn, wrapTy, hw, Option.map_some]
            rw [hT2]
            show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
              (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) _ _ _ = true
            rw [hLrefs]
            exact wrap_has_type hO hTQm hT (List.all_eq_true.mpr (hwr (a, c)
              (Inox.Lowered.mem_of_lookup hw))) i _
        · cases hT
      · have hsk : (smKind L.τ (L.ds R) T').isSome = true := by
          simp only [smTyOk, Bool.and_eq_true] at hT; exact hT.1.1
        have hnf : isFunArrow T' = false := by revert hsk; cases T' <;> simp [smKind, isFunArrow]
        simp only [hnf, Bool.false_eq_true, ↓reduceIte]
        rcases hv with ⟨ho, ht, -⟩ | hf
        · show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
            (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) _ _ _ = true
          have hP : linkProgram R r L0 = programWithR (dataOf r) (L.refinements R) r.equations
              (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality := by
            unfold linkProgram; rw [hLrefs]
          rw [hLrefs]
          refine sm_has_type (K := (L.sig R).cmap) hO hTW hTQm hdm hRC
            (fun a c hm => List.all_eq_true.mpr (hwr (a, c) hm)) hDH
            (E := (L.sig R).eqSorts) (dataFo_link L R) hC.ctorInj ?_
            (fun h => hP ▸ Inox.Lowered.vh_eqOn (K := (L.sig R).cmap) hO hC.ctorInj hC.eqKinds hC.eqSrc hC.noEq h)
            (fun h => Inox.Lowered.vh_noClo (K := (L.sig R).cmap) hC.eqKinds h)
            ?_ hT ho
            (hasNA_has (fun Ts hTs => by subst hTs; simp [smKind] at hsk)
              (by revert hsk; cases T' <;> simp [smKind, isArrow]) ht)
          · intro s Us e he hok x hx htx
            simp only [ekOf] at he
            split at he
            · next hr =>
              obtain ⟨hd, hrI, hkd, -⟩ := richAt_spec hr
              simp only [lowC, hrI, ite_true]
              exact lowA_typed (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hTQm hDo hFo
                (dataTyA_link hrm) (kAs_link hkd) hRCA
                (fun c s h hw i env' => by
                  obtain ⟨a, ha⟩ := h
                  exact wrap_has_type hO hTQm hw (List.all_eq_true.mpr (hwr (a, c)
                    (Inox.Lowered.mem_of_lookup ha))) i env')
                (hILA hkd) (sizeOf x + 1) x (Nat.lt_succ_self _) (.ADTType s Us) _ _ htx _
                (by rw [show env_types (Env.Env [] []) = [] from rfl, resolve_nil hO])
                hx ⟨_, kA_kdom hd⟩ hok
            · next hr =>
              split at he
              · next hc =>
                simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
                obtain ⟨rfl, hs⟩ := hc
                have hs : L.elemData R s = true := hs
                have hft := (elemData_spec hs).2.2
                have hlow : lowC R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ (.ADTType s []) x =
                    lowerT R.ctors R.sorts cd (L.sig R).ctors (.ADTType s []) x := by
                  simp only [lowC, richIn_field hdm hft, Bool.false_eq_true, ite_false]
                  rw [unCanon_self (valTy_fieldTy hdm hx hft), lowerIn_none rfl]
                rw [hlow]
                exact lower_typed (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hTQm hdm hRC hIL
                  (sizeOf x + 1) x (by omega)
                  (sizeOf (env_types (Env.Env [] [])) + sizeOf (Ty.ADTType s []) + 1)
                  (.ADTType s []) _ (.Env [] []) (.Env [] []) (by omega) htx
                  (by rw [show env_types (Env.Env [] []) = [] from rfl, resolve_nil hO]
                      exact hft) _ (lowerT_low _ _ _ _ _ _)
              · cases he
          · intro s Us e he
            simp only [ekOf] at he
            split at he
            · next hr => cases he; exact (richAt_spec hr).2.2.2
            · split at he
              · next hc =>
                simp only [Bool.and_eq_true] at hc
                cases he; exact (elemData_spec hc.2).2.1
              · cases he
        · revert hsk hf; cases T' <;> simp [smKind, FunPlain, isArrow]
      · simp only [not_fun_of_tup hT, Bool.false_eq_true, ↓reduceIte]
        rw [lowerQ_none _ _ _ _ _ _ _ (smKind_tup hT), lowerIn_none (wrapTy_tup hT)]
        rcases hv with ⟨ho, ht, -⟩ | hf
        · show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
            (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) _ _ _ = true
          rw [hLrefs]
          exact lower_tup_typed hO hTW hTQm hdm hRC hIL ho ht hT (lowerT_low _ _ _ _ _ _)
        · obtain ⟨_, _, rfl, -⟩ := tupTyOk_tup hT
          simp [FunPlain, isArrow] at hf
      · have hcT := convEq_conv hT
        have hnf : isFunArrow T' = false := by revert hcT; cases T' <;> simp [isConvTy, isFunArrow]
        simp only [hnf, Bool.false_eq_true, ↓reduceIte]
        rw [lowerQ_none _ _ _ _ _ _ _ (by revert hcT; cases T' <;> simp [isConvTy, smKind]),
          lowerIn_none (by revert hcT; cases T' <;> simp [isConvTy, wrapTy])]
        rcases hv with ⟨ho, -, -⟩ | hf
        · show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
            (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) _ _ _ = true
          rw [hLrefs, lowerT_noClo (cd T') (by revert hcT; cases ho <;> simp [isConvTy, contains_function])]
          exact conv_typed hO hTQm hdm hRC ho hT
        · revert hcT hf; cases T' <;> simp [isConvTy, FunPlain, isArrow]
    · cases hT
  · next hpre =>
    obtain ⟨y, T⟩ := p
    simp only at hc hpre ⊢
    simp only [queryVal, hpre]
    cases hA : AW.lookup y with
    | some v =>
      obtain ⟨T', hT', hw⟩ := hAWty (y, v) (Inox.Lowered.mem_of_lookup hA)
      rw [lookup_nodup hnd' hT'] at hc
      obtain ⟨-, -, hft⟩ := awit_vh (K := (L.sig R).cmap) (cd := cd) (C := codesT O R.program cd) hO hTW hdm hRCw (codesT_code (O := O) (P := R.program) cd) hw hc
        (lowerT_low R.ctors R.sorts cd _ (L.witCodeTy R y) v)
      rcases hft with hft | ⟨rfl, hw', hlv⟩ | ⟨rfl, ps, b, e, rfl⟩
      · obtain ⟨E, ht⟩ := awit_has hO hTW hw
        show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
          (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) _ _ _ = true
        rw [hLrefs]
        exact lower_typed (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hTQm hdm hRC hIL
          (sizeOf v + 1) v (by omega) (sizeOf (env_types E) + sizeOf T' + 1)
          T' T E (.Env [] []) (by omega) ht
          (by rw [resolve_awit hO _ hw (fun Ts h => by subst h; simp [fieldTyOk] at hft)
                (by rintro (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;> simp [fieldTyOk] at hft)]
              exact hft) _ (lowerT_low _ _ _ _ _ _)
      · show O.has_type _ _ (lowerT R.ctors R.sorts cd (L.sig R).ctors (L.witCodeTy R y) v) _ = true
        rw [hlv]
        exact witV_has_type hO hTQ hw'
      · obtain ⟨j, hj⟩ := lowerT_closure R.ctors R.sorts cd (L.sig R).ctors (L.witCodeTy R y) ps b e
        show O.has_type _ _ (lowerT R.ctors R.sorts cd (L.sig R).ctors (L.witCodeTy R y)
          (.ClosureV ps b e)) _ = true
        rw [hj]
        (rw [(hTW.so hO).has_type] <;> (first | twf | rfl))
    | none =>
      cases hK : (L.wkeys R).lookup y with
      | none =>
        rw [hK] at hc
        dsimp only at hc
        split at hc
        · -- a lambda's closures are function-typed, which the condition excludes
          exfalso
          obtain ⟨-, As, B, ps, b, h, Ts, U, hTe, -, hn, -, -⟩ := lamVar_spec hc
          rcases hcond with h0 | hne
          · rw [hLfnT] at h0
            rw [h0] at hn
            cases hn
          · exact hne As B hTe
        · next hls =>
          have hln : L.lm.lookup y = none := by revert hls; cases L.lm.lookup y <;> simp
          simp only [hln]
          split at hc
          · next hΓ =>
            have hT : T = .IntegerType := by revert hc; cases T <;> simp
            subst hT
            simp only [hΓ]
            split
            · rw [(hTW.so hO).has_type] <;> (first | twf | rfl)
            · obtain ⟨i, hi⟩ := sdElem_getD L bs y (sk y)
              rw [hi]
              rw [(hTW.so hO).has_type] <;> (first | twf | rfl)
          · next hΓ =>
            have hT : T = .SetType .IntegerType := by
              simp only [Bool.and_eq_true] at hc; revert hc; cases T <;> simp
              next A => cases A <;> simp
            subst hT
            simp only [hΓ]
            obtain ⟨is, hn, hi⟩ := sdRest_getD L bs y
            rw [hi]
            exact has_type_intSet hO hTQ _ hn
          · next hΓ hΓs =>
            have hT : T = .BooleanType := by revert hc; cases T <;> simp
            subst hT
            split
            all_goals first | (exfalso; exact hΓ ‹_›) | (exfalso; exact hΓs ‹_›) | (rw [(hTW.so hO).has_type] <;> (first | twf | rfl))
      | some T' =>
        rw [hK] at hc
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
        rcases hc with ((hc | ⟨-, hok⟩) | hc) | hc
        rotate_right
        · simp only [witFnTyOk, Bool.and_eq_true, Option.isSome_iff_exists] at hc
          obtain ⟨hT, k, hk⟩ := hc
          have hT : T = .IntegerType := by revert hT; cases T <;> simp
          subst hT
          obtain ⟨⟨_, _, rfl⟩ | ⟨_, _, rfl⟩, -⟩ := witFnKind_shape hk <;> simp only [hk,
            Option.isSome_some, ite_true] <;> (rw [(hTW.so hO).has_type] <;> (first | twf | rfl))
        · obtain ⟨rfl, hT⟩ := witTyEq_eq hc
          have h := witV_has hO hTQ (E := .Env [] []) ((witV_kept hT).mpr
            (dfltW_witV0 (b := !negated (queryOf r.tuples (appIds r) r.query) y) hT))
          cases T' <;> simp [keptTy] at hT <;> exact h
        · obtain ⟨v, hv⟩ := hAWadt y hok
          obtain ⟨b, hb, -⟩ := lookup_of_mem hv
          simp only [hA] at hb
          cases hb
        · obtain ⟨rfl, Ts, rfl, hT, -⟩ := witTupOk_spec hc
          simp only [dfltT]
          exact witV_has hO hTQ (show WitV (.TupleV (Ts.map dflt)) (.TupleType Ts) from tup_dflt hT)
/-- The free functions of the program have bodies that the graph of the applications gives. -/
private theorem noInput_bodies {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link}
    (hsrc : sourceCheck r = true) (hlink : linkCheckAt R r L = true)
    (hLp0 : linkProgram R r L0 = linkProgram R r L)
    (hFb0 : freeBodies R r L0 = freeBodies R r L)
    (hGsome : ∀ g', appGraph cd O R L (codesT O R.program cd) (dataOf r) g' ≠ none →
      (∀ p ∈ L.gf, p.2 ≠ g') →
      (∃ x, (x, g') ∈ L.ψ) ∨ (∃ x, (x, g') ∈ L.ψr) ∨ (∃ f, (f, g') ∈ L.υ) ∨
        (∃ m ∈ L.mg, m.h = g' ∨ m.c = g') ∨ (∃ c ∈ L.cs, c.1 = g') ∨
        (∃ q ∈ L.fps, q.1 = g') ∨ (∃ p ∈ L.gt ++ L.wa, p.1 = g') ∨
        (∃ p ∈ L.lm ++ L.lc ++ L.lf, p.1 = g') ∨ ∃ t ∈ L.tysAll, t.1 = g')
    (hlcN : ∀ p ∈ L.lc, ∀ s ∈ freeSigs r, s.name ≠ p.1)
    (hlfc : ∀ p ∈ L.lf, lfCheck R r L p = true) :
    (freeBodies R r L0).length = (freeSigs r).length ∧
      ∀ p ∈ (freeSigs r).zip (freeBodies R r L0), p.1.app = false → p.1.fail = false →
        (appGraph cd O R L (codesT O R.program cd) (dataOf r) p.1.name = none ∧
          HasTy (dataOf r) (sigsR r) p.1.params (splitRefs p.2).2 p.1.ret) ∨
        GraphTy (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (dataOf r) p.1 := by
  unfold linkCheckAt linkCheckWith qArms at hlink
  rw [← hLp0, ← hFb0] at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hfree⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hdm⟩, hrm⟩, hψ⟩, hψr⟩,
    hυ⟩, -⟩, -⟩, -⟩, -⟩, hmgc⟩, ⟨hcsc, hfpc⟩⟩, -⟩, hlmc⟩, hgtc⟩, hwac⟩, ⟨-, htypc⟩⟩, -⟩ := hlink
  have htysA : ∀ t ∈ L.tysAll, tysCheck R r L t = true := by
    have h := htypc
    unfold typFnsCheck at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact h.2.2.1
  have htys : ∀ t ∈ L.tys, tysCheck R r L t = true := fun t ht =>
    htysA t (List.mem_append_left _ ht)
  have hgfnd : (L.gf.map Prod.snd).Nodup ∧ ∀ p ∈ L.gf, gfCheck R r L p = true := by
    have h := htypc
    unfold typFnsCheck at h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact h.2.2.2
  have hU := unintsCheck_spec hυ
  refine ⟨by simp [freeBodies], fun p hp hpA hpF => ?_⟩
  have hsrc' := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc'
  have hF := foData_of_check hsrc'.1.1.1.1
  have hD := dataOk_of_check hsrc'.1.1.1.1
  by_cases ha : ((L.sig R).apps p.1.name).isSome = true
  · -- a function that applications of function values call
    right
    obtain ⟨⟨ks, k⟩, hk⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨hna, hk'⟩ := sig_apps_inv hk
    obtain ⟨T, hT, _⟩ := Option.bind_eq_some_iff.mp hk'
    have hnd := (sigOk_of_check hD hF hsrc'.1.1.1.2).nodup
    rw [sigsR, List.map_append] at hnd
    rcases appTy_cases hT with ⟨x, hf, -⟩ | ⟨-, x, -, hf, -⟩ | ⟨-, -, hgl⟩ | ⟨-, -, -, hwl⟩
    rotate_right
    · -- a function of the query that the certificate states applies function values
      obtain ⟨Ts, U, hTU, -, hfw, -⟩ := waCheck_spec (hwac _ (Inox.Lowered.mem_of_lookup hwl))
      simp only at hTU
      subst hTU
      obtain ⟨-, -, hres, hSD, ⟨Ts', hps, hTs'⟩, -⟩ :=
        waFree_spec (hfw _ (List.of_mem_zip hp).1 rfl).2 rfl
      exact appGraph_ty hD (foData_of_source hsrc) hT hSD hps
        (fun T hT0 => qArg_plain (hTs' T hT0)) hdm hrm (resTo_ty hres)
    rotate_right
    · exact absurd rfl ((gtCheck_names (hgtc _ (Inox.Lowered.mem_of_lookup hgl))).2.2 _
        (List.of_mem_zip hp).1)
    · obtain ⟨Ts, U, hxT, hgT, -, -, -, -, hSD, hsig⟩ :=
        appCheck_spec (appCheckL_plain (hψ _ (List.mem_of_find?_eq_some hf))
          (List.of_mem_zip hp).1 (by simp))
      obtain ⟨s, hs, hsn, hsr, hsc, Ts', hsp, hTs'⟩ := hsig.resolve_right fun h =>
        h.1 _ (List.of_mem_zip hp).1 (by simp)
      simp only at hgT hsn hsr hsc
      have hps : p.1 = s :=
        eq_of_nodup_map (List.nodup_append.mp hnd).2.1 (List.of_mem_zip hp).1 hs hsn.symm
      have hr : resOk (dataOf r) L.μ L.τ L.τs (L.ds R) R.fo U s.ret = true ∨
          (∃ Ts1 U1, U = .FunctionType Ts1 U1) ∧ s.ret = .IntegerType ∧ fnRes L.fg U = none := by
        cases hrc : L.resCode p.1.name with
        | none => exact .inl (hsr hrc)
        | some g0 =>
          have hl : L.ψr.lookup x = some g0 := by simpa [Link.resCode, hf] using hrc
          refine .inr ⟨?_, hsc g0 hrc, rappCheck_fnRes (hψr _ (Inox.Lowered.mem_of_lookup hl)) hxT⟩
          obtain ⟨Ts0, Ts1, U1, hxT', -⟩ :=
            rappCheck_spec (hψr _ (Inox.Lowered.mem_of_lookup hl))
          rw [hxT] at hxT'
          simp only [Option.some.injEq, Ty.FunctionType.injEq] at hxT'
          exact ⟨Ts1, U1, hxT'.2⟩
      rw [hps] at hgT ⊢
      exact appGraph_ty hD (foData_of_source hsrc) hgT hSD hsp hTs' hdm hrm hr
    · obtain ⟨Ts0, Ts1, U1, -, hgT, -, -, -, -, -, hSD, s, hs, hsn, hsr, Ts', hsp,
        hTs'⟩ :=
        rappCheck_spec (hψr _ (List.mem_of_find?_eq_some hf))
      have hps : p.1 = s :=
        eq_of_nodup_map (List.nodup_append.mp hnd).2.1 (List.of_mem_zip hp).1 hs hsn.symm
      rw [hps] at hgT ⊢
      exact appGraph_ty hD (foData_of_source hsrc) hgT hSD hsp hTs' hdm hrm (resTo_ty hsr)
  by_cases hu : L.υ.any (·.2 == p.1.name) = true
  · -- a function of no parameters that gives the code of an interpretation
    right
    obtain ⟨⟨f, c⟩, hm, hc⟩ := List.any_eq_true.mp hu
    simp only [beq_iff_eq] at hc
    subst hc
    obtain ⟨-, -, -, -, -, hψc, hψrc, s, hs, hsn, hsp, hsr⟩ := hU.2 _ _ hm
    have hps : p.1 = s := by
      have hnd := (sigOk_of_check hD hF hsrc'.1.1.1.2).nodup
      rw [sigsR, List.map_append] at hnd
      exact eq_of_nodup_map (List.nodup_append.mp hnd).2.1 (List.of_mem_zip hp).1 hs hsn.symm
    have hT : L.appTy R p.1.name = none := appTy_none hψc hψrc (wa_not_unint hwac hm)
    obtain ⟨q, hq⟩ : ∃ q, L.υ.find? (·.2 == p.1.name) = some q := by
      rcases h' : L.υ.find? (·.2 == p.1.name) with _ | q
      · exact absurd (List.find?_eq_none.mp h' _ hm) (by simp)
      · exact ⟨q, h'⟩
    refine ⟨_, by simp only [appGraph, hT, hq]; rfl, fun vs v _ hv => ?_⟩
    cases hv
    rw [hps, hsr]
    exact ⟨trivial, fun vs' v' _ _ hv' => by cases hv'; rfl⟩
  by_cases hmg : L.mg.any (fun m => m.h == p.1.name || m.c == p.1.name) = true
  · -- a free function that a function that merges maps calls
    right
    obtain ⟨m, hm, hc⟩ := List.any_eq_true.mp hmg
    obtain ⟨-, ⟨-, -, -, -, -, -, -, -, -, -, -, hmk, -, sh, hsh, hshn, hshp, hshr⟩,
      ⟨sc, hsc, hscn, hscp, hscr⟩, -, hTh, hTc, hυm, hmc, -, -⟩ := mergeCheck_spec (hmgc _ hm)
    have hnd := (sigOk_of_check hD hF hsrc'.1.1.1.2).nodup
    rw [sigsR, List.map_append] at hnd
    simp only [Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with hc | hc
    · have hps : p.1 = sh :=
        eq_of_nodup_map (List.nodup_append.mp hnd).2.1 (List.of_mem_zip hp).1 hsh
          (hshn.trans hc).symm
      rw [hps]
      exact Inox.MergeFn.mergeG_ty hD hmk
        (by rw [hshn]; exact merge_graphH hm hTh fun q hq => (hυm q hq).1)
        hshp hshr
    · have hps : p.1 = sc :=
        eq_of_nodup_map (List.nodup_append.mp hnd).2.1 (List.of_mem_zip hp).1 hsc
          (hscn.trans hc).symm
      rw [hps]
      have hGc := merge_graphC (cd := cd) (O := O) (C := (codesT O R.program cd)) (D := dataOf r) hm hTc
        (fun q hq => (hυm q hq).2) hmc
      refine ⟨_, (by rw [hscn]; exact hGc), fun vs v _ hv => ?_⟩
      cases hv
      rw [hscr]
      exact ⟨trivial, fun vs' v' _ _ hv' => by cases hv'; rfl⟩
  by_cases hcs : L.cs.any (·.1 == p.1.name) = true
  · -- a free function that constant maps are lowered to calls of
    right
    obtain ⟨⟨g0, K, V⟩, hc0⟩ : ∃ c0, L.cs.find? (·.1 == p.1.name) = some c0 := by
      rcases h' : L.cs.find? (·.1 == p.1.name) with _ | c0
      · obtain ⟨c, hc, he⟩ := List.any_eq_true.mp hcs
        exact absurd he (by simpa using List.find?_eq_none.mp h' _ hc)
      · exact ⟨c0, h'⟩
    have hm0 := List.mem_of_find?_eq_some hc0
    have he0 : g0 = p.1.name := by simpa using List.find?_some hc0
    obtain ⟨⟨s, hs, hsn, hsp, hsr⟩, hk, hT, hυc, hmc, -, -⟩ := constCheck_spec (hcsc _ hm0)
    have hnd := (sigOk_of_check hD hF hsrc'.1.1.1.2).nodup
    rw [sigsR, List.map_append] at hnd
    have hps : p.1 = s :=
      eq_of_nodup_map (List.nodup_append.mp hnd).2.1 (List.of_mem_zip hp).1 hs
        (hsn.trans he0).symm
    rw [← he0] at hc0
    rw [hps]
    refine ⟨_, by rw [hsn]; exact const_graph hc0 hT hυc hmc, ?_⟩
    rw [hsp, hsr]
    intro vs v hvs hv
    match vs, hvs with
    | [v0], .cons h0 .nil =>
      simp only [Inox.Lowered.constG] at hv
      cases hv
      have hfr := fragTy_of_kind hF hk
      refine ⟨⟨erase_frag hfr.1, erase_frag hfr.2.1, hfr.1, hfr.2.1, hfr.2.2, h0, by simp [HasEs]⟩,
        fun vs' v' hvs' heq hv' => ?_⟩
      match vs', hvs' with
      | [v1], .cons _ .nil =>
        simp only [Inox.Lowered.constG] at hv'
        cases hv'
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at heq
        simp only [trV, trEs, heq]
  by_cases hfps : L.fps.any (·.1 == p.1.name) = true
  · -- a free function that an operation on floating-point numbers is lowered to calls of
    right
    obtain ⟨q, hq0⟩ : ∃ q, L.fps.find? (·.1 == p.1.name) = some q := by
      rcases h' : L.fps.find? (·.1 == p.1.name) with _ | q
      · obtain ⟨c, hc, he⟩ := List.any_eq_true.mp hfps
        exact absurd he (by simpa using List.find?_eq_none.mp h' _ hc)
      · exact ⟨q, h'⟩
    have hm0 := List.mem_of_find?_eq_some hq0
    have he0 : q.1 = p.1.name := by simpa using List.find?_some hq0
    obtain ⟨⟨s, hs, hsn, -, -, hsp, hsr⟩, hT, hυc, hmc, hcs0, hlm, -, -⟩ :=
      fpCheck_spec (g := q.1) (o := q.2) (hfpc _ hm0)
    have hnd := (sigOk_of_check hD hF hsrc'.1.1.1.2).nodup
    rw [sigsR, List.map_append] at hnd
    have hps : p.1 = s :=
      eq_of_nodup_map (List.nodup_append.mp hnd).2.1 (List.of_mem_zip hp).1 hs
        (hsn.trans he0).symm
    rw [← he0] at hq0
    rw [hps]
    refine ⟨_, by rw [hsn]; exact fp_graph hq0 hT hυc hmc hcs0 hlm, ?_⟩
    rw [hsp, hsr]
    intro vs v hvs hv
    refine ⟨fpFn_ret_ty hv, fun vs' v' hvs' heq hv' => ?_⟩
    rw [bv_args_eq (fpFn_params_bv q.2) hvs hvs' heq, hv'] at hv
    cases hv
    rfl
  by_cases hty : L.tysAll.any (·.1 == p.1.name) = true
  · -- a typing symbol
    right
    obtain ⟨c, hc, he⟩ := List.any_eq_true.mp hty
    obtain ⟨env, k, T, hm0, hG⟩ := typingAll_graph (cd := cd) (O := O) (C := codesT O R.program cd)
      (D := dataOf r) htysA ⟨c, hc, by simpa using he⟩
    obtain ⟨A, hA, hr, -, -⟩ := (tysCheck_spec (htysA _ hm0)).1 p.1 (List.of_mem_zip hp).1 rfl
    exact graphTy_typingGS hG hA hr
  by_cases hgfc : L.gf.any (·.2 == p.1.name) = true
  · -- a free function answered by the uninterpreted function that a function of the input calls
    right
    obtain ⟨⟨f, g⟩, hm, he⟩ := List.any_eq_true.mp hgfc
    simp only [beq_iff_eq] at he
    subst he
    obtain ⟨⟨u, Ts, U, hi, hsig⟩, hT, hυc, hmc, hcs0, hfp0, hlm0, hlc0, hlf0, hty0, -, -⟩ :=
      gfCheck_spec (hgfnd.2 _ hm)
    obtain ⟨-, -, hps, hret⟩ := hsig p.1 (List.of_mem_zip hp).1 rfl
    obtain ⟨-, -, hTs, hU⟩ := gfInfo_spec hi
    refine ⟨_, gf_graph (cd := cd) (O := O) (C := codesT O R.program cd) (D := dataOf r) hgfnd.1 hm hi hT
      hυc hmc hcs0 hfp0 hlm0 hlc0 hlf0 hty0, ?_⟩
    rw [hps, hret]
    exact gfFn_ty hD hTs hU
  by_cases hlf : L.lf.any (·.1 == p.1.name) = true
  · -- a free function of the query that the certificate lifts a lambda to
    right
    obtain ⟨q0, hq0, he⟩ := List.any_eq_true.mp hlf
    simp only [beq_iff_eq] at he
    obtain ⟨⟨ps0, b0, h0⟩, hlk, hm0⟩ := lookup_of_mem hq0
    rw [he] at hlk hm0
    obtain ⟨hs, hTn, hυc, hmc, hcsc', -, -, hlmn, hlcn, hfpc, hψn, -⟩ :=
      lfCheck_spec (hlfc _ hm0)
    obtain ⟨-, -, hret, hpar, hS⟩ := hs p.1 (List.of_mem_zip hp).1 rfl
    have hl2 : (L.lc.lookup p.1.name <|> L.lf.lookup p.1.name) = some (ps0, b0, h0) := by
      rw [hlcn, hlk]; rfl
    refine ⟨_, lf_graph (cd := cd) (O := O) (C := codesT O R.program cd) (D := dataOf r) hl2 hTn hυc hmc
      hcsc' hlmn hfpc, fun vs v hvs hv => ?_⟩
    cases hv
    refine ⟨by rw [hret]; trivial, fun vs' v' hvs' heq hv' => ?_⟩
    cases hv'
    have hpl : ∀ T ∈ p.1.params.map Prod.snd, plainQField (plainDatas (dataOf r)) T = true := by
      intro T hT
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hT
      exact hpar q hq
    rw [trVs_inj_plain hD hS vs vs' _ hpl (hasVs_iff.mpr hvs) (hasVs_iff.mpr hvs') heq]
  left
  refine ⟨?_, ?_⟩
  · by_contra hne
    rcases hGsome _ hne (fun q hq hqe => hgfc (List.any_eq_true.mpr ⟨q, hq, by simp [hqe]⟩)) with ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨f', hf'⟩ | hf' | ⟨c, hc, he⟩ |
      ⟨q', hq', hqe'⟩ | ⟨t, ht, hte⟩ | ⟨q, hq, hqe⟩ | ⟨t, ht, hte⟩
    rotate_right
    rotate_right
    rotate_right
    · rcases List.mem_append.mp ht with ht | ht
      · exact (gtCheck_names (hgtc _ ht)).2.2 _ (List.of_mem_zip hp).1 hte.symm
      · exact ha (by rw [← hte]; exact wa_apps hwac ht (List.of_mem_zip hp).1 hte.symm)
    · rcases List.mem_append.mp hq with hq | hq
      · rcases List.mem_append.mp hq with hq | hq
        · exact (lamFree_spec (hlmc q hq)).2.2.2.2.2.2.2.2.2.1 _ (List.of_mem_zip hp).1 hqe.symm
        · exact hlcN q hq _ (List.of_mem_zip hp).1 hqe.symm
      · exact hlf (List.any_eq_true.mpr ⟨q, hq, by simp [hqe]⟩)
    · exact hty (List.any_eq_true.mpr ⟨t, ht, by simp [hte]⟩)
    · obtain ⟨Ts, U, -, hgT, -, -, hna, -⟩ := appCheckL_spec (hψ _ hx)
      apply ha
      rw [sig_apps (hna _ (List.of_mem_zip hp).1 rfl), hgT]
      rfl
    · obtain ⟨-, Ts, U, -, hgT, -⟩ := rappCheck_spec (hψr _ hx)
      apply ha
      rw [sig_apps (rappCheck_na (hψr _ hx)), hgT]
      rfl
    · exact hu (List.any_eq_true.mpr ⟨_, hf', by simp⟩)
    · obtain ⟨m, hm, he⟩ := hf'
      exact hmg (List.any_eq_true.mpr ⟨m, hm, by rcases he with he | he <;> simp [he]⟩)
    · exact hcs (List.any_eq_true.mpr ⟨c, hc, by simp [he]⟩)
    · exact hfps (List.any_eq_true.mpr ⟨q', hq', by simp [hqe']⟩)
  · have h := hfree p hp
    simp only [hpA, hpF, Bool.false_eq_true, ↓reduceIte, ha, hu, hmg, hcs, hfps, hlf, Bool.false_or,
      Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h.1
    rw [kind_spec hk]
    exact infer_sound hD hF _ _ _ k (h.2.trans hk)
/-- The refinements of the fields of the constructors of the datatypes of `ns` in the program are
predicates of `PureExpr` on their variables. -/
def ProgPure (ns : List Id) (D : List Data) : Program → Prop
  | .Program _ cs _ _ _ _ => ∀ c d i fs ps, findCtor D c = some (d, i, fs) → ns.contains d.name = true →
      lookup_ctor cs c = .Ok (.Constructor c d.name ps) →
      ∀ x y T q, Param.Param x (.RefinementType y T q) ∈ ps → Inox.Typing.PureExpr y q

theorem progPure_programWithR {D : List Data} {R : List Refinement} {eqs : List Equation}
    {extra : List FunDef} {fe : FunctionEquality} {ns : List Id} (hsd : simpleDataN ns D = true)
    (hR : R.all (fun r => Inox.Input.pureExprCheck r.2.2.1 r.2.2.2) = true) :
    ProgPure ns D (programWithR D R eqs extra fe) := by
  simp only [programWithR, ProgPure]
  intro c d i fs ps hc hn hl x y T q hm
  rw [lookup_ctor_ofR R hc] at hl
  cases hl
  obtain ⟨hd, hi⟩ := findCtor_spec hc
  have hmem : (c, fs) ∈ d.ctors := List.mem_of_getElem? hi
  simp only [refineParams, List.mem_map] at hm
  obtain ⟨f, hf, he⟩ := hm
  simp only [Param.Param.injEq] at he
  obtain ⟨_, he⟩ := he
  unfold refineTy at he
  split at he
  · next r0 c0 f0 y0 q0 hfind =>
    cases he
    have hrm := List.mem_of_find?_eq_some hfind
    exact Inox.Input.pureExprCheck_sound (List.all_eq_true.mp hR _ hrm)
  · have := simpleTyN_field hsd hd hn hmem hf
    rw [he] at this
    simp [simpleTyN] at this

theorem has_type_propV_false {O : Oracle} {P : Program} {env : Env} {t : Expr} {e : Env}
    {ns : List Id} {T : Ty} (hs : simpleTyN ns T = true) :
    O.Det (.has_type P env (.PropV t e) T) false := by
  cases T <;> simp only [simpleTyN] at hs <;> (try cases hs) <;>
    exact Oracle.Det.leaf fun _ _ => rfl

theorem pht_wf_r {ns : List Id} {O : Oracle} (hO : O.Sound) {P : Program} {D : List Data} {k : Nat}
    (ih : ∀ u T env, sizeOf u < k → simpleTyN ns T = true → FragTy D T → O.WF (.has_type P env u T)) :
    ∀ (vs : List Value) (ps : List Param) (fs : List (Id × Ty)) (env : Env),
      List.Forall₂ FieldParam ps fs →
      (∀ x y T q, Param.Param x (.RefinementType y T q) ∈ ps → Inox.Typing.PureExpr y q) →
      (∀ v ∈ vs, sizeOf v < k) → (∀ f ∈ fs, simpleTyN ns f.2 = true ∧ FragTy D f.2) →
      O.WF (.params_have_types P env vs ps)
  | [], [], _, _, _, _, _, _ => by wf_leaf
  | [], _ :: _, _, _, _, _, _, _ => by wf_leaf
  | _ :: _, [], _, _, _, _, _, _ => by wf_leaf
  | v :: vs, .Param x T :: ps, f :: fs, env, .cons hp hF, hpure, hv, hf => by
    obtain ⟨hf1, hf2⟩ := hf f (.head _)
    obtain ⟨β, h1⟩ := ih v f.2 env (hv v (.head _)) hf1 hf2
    have hT : O.WF (.has_type P env v T) := by
      obtain ⟨_, hT | ⟨y, q, rfl⟩⟩ := hp
      · subst hT; exact ⟨β, h1⟩
      · refine wf_refinement h1 fun hβ => ?_
        cases env with
        | Env t bs =>
          refine Inox.Typing.holds_pure_wf hO (hpure x y f.2 q (.head _)) (fun t' e he => ?_) t bs
          subst he hβ
          exact absurd (Oracle.Det.functional _ _ _ h1 (has_type_propV_false hf1)) (by simp)
    obtain ⟨β', h1'⟩ := hT
    exact wf_params_cons h1' fun _ => pht_wf_r hO ih vs ps fs _ hF
      (fun x y T q h => hpure x y T q (.tail _ h)) (fun w hw => hv w (.tail _ hw))
      (fun g hg => hf g (.tail _ hg))

/-- The typing of values of a type of `simpleTy`, in datatypes whose fields are of such types and
refined by predicates of `PureExpr`, is well-founded. -/
theorem has_type_wf_r {ns : List Id} {O : Oracle} (hO : O.Sound) {D : List Data} (hD : DataOk D)
    (hsd : simpleDataN ns D = true) {P : Program} (hPD : ProgData D P) (hpu : ProgPure ns D P) :
    ∀ (k : Nat) (u : Value) (T : Ty) (env : Env), sizeOf u < k → simpleTyN ns T = true →
      FragTy D T → O.WF (.has_type P env u T)
  | 0, _, _, _, h, _, _ => by omega
  | k + 1, u, T, env, hk, hs, hT => by
    cases T <;> simp only [simpleTyN, List.isEmpty_iff, Bool.and_eq_true, decide_eq_true_eq] at hs <;>
      try (first | (obtain ⟨rfl, hs⟩ := hs) | cases hs)
    · wf_leaf
    · wf_leaf
    · wf_leaf
    · wf_leaf
    · wf_leaf
    · rename_i Ts
      cases u
      case TupleV vs =>
        exact wf_tuple_of (ht_wf (has_type_wf_r hO hD hsd hPD hpu k) vs Ts env (tup_sizes hk)
          (tup_fieldsN hs hT))
      all_goals wf_leaf
    · rename_i s
      cases u
      case ADTV c tps vs =>
        have hv : ∀ v ∈ vs, sizeOf v < k := fun v hv => by
          have := List.sizeOf_lt_of_mem hv
          simp only [Value.ADTV.sizeOf_spec] at hk
          omega
        cases P with
        | Program fns cs ss is eq _ =>
        apply wf_adt
        intro c1 s2 fields s3 tparams inv eqf hl hsort hss _
        obtain ⟨d, i, fs, hc⟩ := hPD.2 c _ hl
        obtain ⟨⟨ps, hlc, hF⟩, hls⟩ := hPD.1 c d i fs hc
        obtain ⟨hd, hi⟩ := findCtor_spec hc
        have hmem : (c, fs) ∈ d.ctors := List.mem_of_getElem? hi
        rw [hlc] at hl
        cases hl
        have hn : ns.contains d.name = true := hss ▸ hs
        have hf : ∀ f ∈ fs, simpleTyN ns f.2 = true ∧ FragTy D f.2 := fun f hf =>
          ⟨simpleTyN_field hsd hd hn hmem hf, hD.fields d hd _ hmem f hf⟩
        have hpc := hpu c d i fs _ hc hn hlc
        obtain ⟨w, hw⟩ := pht_wf_r hO (has_type_wf_r hO hD hsd hPD hpu k) vs _ fs
          (.Env (bind_types tparams _ (env_types _)) []) hF hpc hv hf
        refine ⟨w, hw, fun _ f hf' => ?_⟩
        by_cases hsn : s = d.name
        · subst hsn; rw [hls] at hsort; cases hsort; cases hf'
        · exact absurd ‹s = d.name› hsn
      all_goals wf_leaf

/-- The typing of the sorts of `qdOf` in the program of Logos is well-founded. -/
theorem qdOf_wf {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L L0 : Link}
    (hD : DataOk (dataOf r)) (hL : L0.refinements R = L.refinements R) :
    ∀ s, qdOf R r L s = true → ∀ env v,
      O.WF (.has_type (linkProgram R r L0) env v (.ADTType s [])) := by
  intro s hs env v
  simp only [qdOf, Bool.and_eq_true] at hs
  obtain ⟨⟨⟨hR, hsd⟩, hn⟩, hf⟩ := hs
  have hpu : ProgPure (simpleNames (dataOf r)) (dataOf r) (linkProgram R r L0) :=
    progPure_programWithR hsd (hL ▸ hR)
  have hPD : ProgData (dataOf r) (linkProgram R r L0) := progData_programWithR _ _ _ _ _
  exact has_type_wf_r hO hD hsd hPD hpu (sizeOf v + 1) v _ env (Nat.lt_succ_self _)
    (by simp only [simpleTyN, List.isEmpty_nil, Bool.true_and]; exact hn)
    (by simp only [FragTy]; exact hf)

/-- The typing of the values of the datatypes that wrap the integers of the type parameters is
well-founded. -/
theorem wraps_wf {O : Oracle} (hO : O.Sound) {R : InputRead} {L : Link} {D : List Data}
    {Q : Program} (hPD : ProgData D Q) (hwl : wrapLinkCheck L Q = true) :
    ∀ a c s', (L.sig R).wraps a = some (c, s') → ∀ E v,
      O.WF (.has_type Q E v (.ADTType s' [])) := by
  intro a c s' hw E v
  simp only [Link.sig] at hw
  cases hτ : L.τ.lookup a with
  | none => simp [hτ] at hw
  | some c0 =>
    cases hτs : L.τs.lookup a with
    | none => simp [hτ, hτs] at hw
    | some s0 =>
      simp only [hτ, hτs, Option.some.injEq, Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      have hwc := List.all_eq_true.mp hwl (a, _) (Inox.Lowered.mem_of_lookup hτ)
      simp only [hτs] at hwc
      exact wrap_wf hO hPD hwc E v

/-! ## The typing symbols as guards of quantifiers

A quantifier over a refined type is guarded in the query by the call of the typing symbol of its
type. Where the graph answers that symbol by `typingGS`, the call is the guard that `GuardOk` asks
for (`guardOk_typing`), and every typing symbol of a link that the check accepts is one
(`guardsOk_link`). -/
section GuardTyping

/-- A call of a function that the graph answers, at the value of a variable, is the answer at the
value. -/
theorem feval_graph_call {A : Asm} {G : Graph} {O : Oracle} {P : Program} {f x : Id}
    {g : List Value → Result Value} (hG : G f = some g) {n : Int} (hn : ¬n ≤ 0)
    (tys : List TypeBinding) (vars : List Binding) (u : Value) :
    fevalA A G O P n (.Env tys (.Binding x u :: vars)) (.FunctionInvocation f [] [.Variable x]) =
      g [u] := by
  have hl : lookup_var (.Binding x u :: vars) x = .Ok u := by simp [lookup_var]
  simp only [fevalA, feval_listA, env_vars, hl]
  unfold fcallA
  simp only [dite_eq_right hn, hG]

/-- Without fuel, a call is out of fuel. -/
theorem feval_call_nofuel {A : Asm} {G : Graph} {O : Oracle} {P : Program} {f x : Id}
    {n : Int} (hn : n ≤ 0) (tys : List TypeBinding) (vars : List Binding) (u : Value) :
    fevalA A G O P n (.Env tys (.Binding x u :: vars)) (.FunctionInvocation f [] [.Variable x]) =
      .OutOfFuel := by
  have hl : lookup_var (.Binding x u :: vars) x = .Ok u := by simp [lookup_var]
  simp only [fevalA, feval_listA, env_vars, hl]
  unfold fcallA
  simp only [dite_eq_left hn]

mutual
/-- The kinds whose values have the SMT values of their lowerings by `lowerT`: no function values that
are lowered to closures, and no tuples that are lowered to constructions. -/
def _root_.Inox.Lowered.LK.lowOk : LK → Bool
  | .fn _ _ | .tupd _ _ => false
  | .tuple ks => lowOks ks
  | _ => true
/-- `LK.lowOk` of each kind. -/
def lowOks : List LK → Bool
  | [] => true
  | k :: ks => k.lowOk && lowOks ks
end

theorem lowOks_eq : ∀ ks : List LK, lowOks ks = ks.all LK.lowOk
  | [] => rfl
  | k :: ks => by simp only [lowOks, List.all_cons, lowOks_eq ks]

theorem lowOk_of_plain {k : LK} (h : k.plain = true) : k.lowOk = true := by
  cases k <;> first | rfl | simp [LK.plain] at h

mutual
theorem kA_low {τ : List (Id × Id)} {dom : Id → List Ty → Bool} {nm : Id → List Ty → Id}
    {cg : Ty → Option Id} : ∀ {T : Ty} {k : LK}, kA τ dom nm cg T = some k → k.lowOk = true
  | .IntegerType, _, h | .BooleanType, _, h | .RealType, _, h | .StringType, _, h | .CharType, _, h
  | .UnitType, _, h | .RoundingModeType, _, h => by cases h; rfl
  | .BVType s w, _, h => by
    simp only [kA] at h
    split at h <;> cases h
    cases s <;> rfl
  | .FPType _ _, _, h | .ADTType _ _, _, h => by
    simp only [kA] at h
    split at h <;> cases h
    rfl
  | .TypeParameter _, _, h | .FunctionType _ _, _, h | .SetType _, _, h => by
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  | .RefinementType _ T _, _, h => kA_low (T := T) h
  | .TupleType Ts, _, h => by
    obtain ⟨_, h', rfl⟩ := Option.map_eq_some_iff.mp h; exact kAs_low h'
  | .MapType _ _, _, h => by
    simp only [kA] at h
    split at h <;> cases h
    rfl
  | .BagType _, _, h | .PropType, _, h | .PiType _ _, _, h | .SigmaType _ _, _, h => by
    simp [kA] at h
theorem kAs_low {τ : List (Id × Id)} {dom : Id → List Ty → Bool} {nm : Id → List Ty → Id}
    {cg : Ty → Option Id} : ∀ {Ts : List Ty} {ks : List LK}, kAs τ dom nm cg Ts = some ks →
      lowOks ks = true
  | [], _, h => by cases h; rfl
  | T :: Ts, _, h => by
    simp only [kAs] at h
    split at h <;> cases h
    next h1 h2 => simp only [lowOks, kA_low h1, kAs_low h2, Bool.and_self]
end

/-- The fields of the constructors of the link are of the kinds of `LK.lowOk`. -/
theorem sig_low (L : Link) (R : InputRead) :
    ∀ c s tps ks, (L.sig R).cmap.kinds c tps = some (s, ks) → ks.all LK.lowOk = true := by
  intro c s tps ks hc
  obtain ⟨fs, -, -, -, rfl⟩ := link_kinds_inv hc
  simp only [List.all_map, List.all_eq_true, Function.comp_apply]
  rintro ⟨f, T⟩ -
  have h0 : (L.fieldKind0 R s (.Param f T)).lowOk = true := by
    simp only [Link.fieldKind0]
    repeat' split
    all_goals first | rfl | exact lowOk_of_plain (fieldKindOfTy_plain _ T)
  simp only [Link.fieldKind]
  split
  · cases hk : kA L.τ (fun _ _ => true) (fun s tps => L.nm s (erase_all tps)) (fun _ => none) T with
    | none => exact h0
    | some k => exact kA_low hk
  · split
    · split <;> rfl
    · exact h0

/-- A primitive value of the query is lowered at a kind of `LK.lowOk` to one of its SMT value. -/
theorem trV_low_prim {K : CMap} {C : Codes} {CT : DCodes} {D : List Data} {k : LK} {v v1 : Value} {T : Ty}
    (hk : k.lowOk = true) (h : VK K C k v v1 CT) (hp : Inox.Encoded.IsPrim v = true) (hv : HasV D v T) :
    trV D v = trV D v1 := by
  by_cases hs : Sub k .any = true
  · rw [vk_prim_eq h hp hs]
  · cases k
    case char | unit | fp | rm | wrap =>
      simp only [VK] at h
      cases v <;> simp at h; cases T <;> simp [HasV] at hv
    case sbv => simp only [VK] at h; obtain ⟨_, rfl, rfl⟩ := h; simp [trV]
    case tuple => cases v <;> first | (simp [Inox.Encoded.IsPrim] at hp; done) | simp [VK] at h
    case fn | tupd => simp [LK.lowOk] at hk
    all_goals exact absurd rfl hs

/-- A construction is lowered at a kind of `LK.lowOk` to a construction of fields that are lowered at
such kinds. -/
theorem vk_plain_adt {K : CMap} {C : Codes} {CT : DCodes}
    (hT : ∀ c s tps ks, K.kinds c tps = some (s, ks) → ks.all LK.lowOk = true) {k : LK}
    (hk : k.lowOk = true) {c : Id} {tps : List Ty} {vs : List Value} {v' : Value}
    (h : VK K C k (.ADTV c tps vs) v' CT) : ∃ c' tps' vs' ks, v' = .ADTV c' tps' vs' ∧
      (∃ θ, K c θ = some c') ∧ ks.all LK.lowOk = true ∧ VKs K C ks vs vs' CT := by
  have hd : ∀ {s : Id}, VK K C (.data s) (.ADTV c tps vs) v' CT → ∃ c' tps' vs' ks,
      v' = .ADTV c' tps' vs' ∧ (∃ θ, K c θ = some c') ∧ ks.all LK.lowOk = true ∧ VKs K C ks vs vs' CT := by
    intro s h
    obtain ⟨c', tps', _, ks, vs', rfl, hc, hks, hvs⟩ := vk_adt_iff.mp h
    exact ⟨_, _, _, _, rfl, ⟨_, hc⟩, hT _ _ _ _ hks, hvs⟩
  cases k <;> simp only [LK.lowOk, Bool.false_eq_true] at hk
  case data => exact hd h
  case any =>
    cases (h : AnyR K C (VKw K C CT) _ _) with
    | prim hp => simp [Inox.Encoded.IsPrim] at hp
    | adt hc hs =>
      exact ⟨_, _, _, _, rfl, ⟨_, hc⟩, List.all_eq_true.mpr fun k hk => by
        rw [List.eq_of_mem_replicate hk]; rfl, anyRs_vks hs⟩
    | @kind k _ _ hc h =>
      replace h := vk_iff_vkw.mpr h
      cases k <;> simp only [LK.coll, Bool.false_eq_true] at hc
      · exact hd h
      · simp [VK] at h
      · simp [VK] at h
  case code => obtain ⟨_, _, _, _, _, h, -⟩ := vk_code_clo h; cases h
  all_goals simp [VK, Inox.Encoded.IsPrim] at h

/-- A tuple is lowered at a kind of `LK.lowOk` to one of components that are lowered at such
kinds. -/
theorem vk_plain_tuple {K : CMap} {C : Codes} {CT : DCodes} {k : LK} (hk : k.lowOk = true)
    {vs : List Value} {v' : Value} (h : VK K C k (.TupleV vs) v' CT) :
    ∃ vs' ks, v' = .TupleV vs' ∧ ks.all LK.lowOk = true ∧ VKs K C ks vs vs' CT := by
  cases k <;> simp only [LK.lowOk, Bool.false_eq_true] at hk
  case data => cases vk_data.mp h
  case tuple ks =>
    cases v' <;> simp only [VK] at h
    exact ⟨_, _, rfl, by rw [← lowOks_eq]; exact hk, h⟩
  case any =>
    cases (h : AnyR K C (VKw K C CT) _ _) with
    | prim hp => simp [Inox.Encoded.IsPrim] at hp
    | tuple hs =>
      exact ⟨_, _, rfl, List.all_eq_true.mpr fun k hk => by
        rw [List.eq_of_mem_replicate hk]; rfl, anyRs_vks hs⟩
    | @kind k _ _ hc h =>
      replace h := vk_iff_vkw.mpr h
      cases k <;> simp only [LK.coll, Bool.false_eq_true] at hc
      · cases vk_data.mp h
      · simp [VK] at h
      · simp [VK] at h
  case code => obtain ⟨_, _, _, _, _, h, -⟩ := vk_code_clo h; cases h
  all_goals simp [VK, Inox.Encoded.IsPrim] at h

/-- A closure is lowered at a kind of `LK.lowOk` to one of its codes. -/
theorem vk_plain_clo {K : CMap} {C : Codes} {CT : DCodes} {k : LK} (hk : k.lowOk = true)
    {ps : List Param} {b : Expr} {e : Env} {v' : Value} (h : VK K C k (.ClosureV ps b e) v' CT) :
    ∃ j B, v' = .IntV j ∧ C j = some B ∧ B (.ClosureV ps b e) := by
  cases k <;> simp only [LK.lowOk, Bool.false_eq_true] at hk
  case data => cases vk_data.mp h
  case any =>
    cases (h : AnyR K C (VKw K C CT) _ _) with
    | prim hp => simp [Inox.Encoded.IsPrim] at hp
    | code hj hb => exact ⟨_, _, rfl, hj, hb⟩
    | @kind k _ _ hc h =>
      replace h := vk_iff_vkw.mpr h
      cases k <;> simp only [LK.coll, Bool.false_eq_true] at hc
      · cases vk_data.mp h
      · simp [VK] at h
      · simp [VK] at h
  case code =>
    obtain ⟨_, _, _, _, _, h', rfl, hj, hb⟩ := vk_code_clo h
    simp only [Value.ClosureV.injEq] at h'
    obtain ⟨rfl, rfl, rfl⟩ := h'
    obtain ⟨B', hj', hb'⟩ := codesAt_le _ _ _ _ _ _ hj hb
    exact ⟨_, B', rfl, hj', hb'⟩
  all_goals simp [VK, Inox.Encoded.IsPrim] at h

/-- The constructors of `D` that a constructor of the input is lowered to at the type arguments of
different instances are of different datatypes. -/
def InstApart (K : Id → List Ty → Option Id) (D : List Data) : Prop :=
  ∀ c θ θ' c1 c2 r1 r2, K c θ = some c1 → K c θ' = some c2 → findCtor D c1 = some r1 →
    findCtor D c2 = some r2 → r1.1.name = r2.1.name → c1 = c2

/-- The instances of a link are apart, by its check. -/
theorem instApart_link {R : InputRead} {r : TermSteps} {L : Link}
    (hκ : ∀ p ∈ L.κ, ∀ q ∈ L.κ,
      ((!(L.κ.lookup p.1 == L.κ.lookup q.1) || p.1.1 == q.1.1) &&
        (p.1.1 != q.1.1 || ctorsApart (dataOf r) (L.κ.lookup p.1) (L.κ.lookup q.1))) = true) :
    InstApart (L.sig R).ctors (dataOf r) := by
  intro c θ θ' c1 c2 r1 r2 h1 h2 hc1 hc2 hn
  change L.ctorAt R c θ = some c1 at h1
  change L.ctorAt R c θ' = some c2 at h2
  unfold Link.ctorAt at h1 h2
  cases hl : lookup_ctor R.ctors c <;> simp only [hl, reduceCtorEq] at h1 h2
  rename_i x
  cases x
  simp only at h1 h2
  have hk := hκ _ (mem_of_lookupB h1) _ (mem_of_lookupB h2)
  simp only [h1, h2, Bool.and_eq_true, bne_self_eq_false, Bool.false_or] at hk
  exact ctorsApart_spec hk.2 hc1 hc2 hn

/-- A construction that has the SMT value of one of a constructor of `D` is of that constructor, and
their fields have the same SMT values. -/
theorem trV_adt_ctor {D : List Data} (hD : DataOk D) {c c' : Id} {tps tps' : List Ty}
    {xs ys : List Value} {r : Data × Nat × List (Id × Ty)} (hc' : findCtor D c' = some r)
    (h : trV D (.ADTV c tps xs) = trV D (.ADTV c' tps' ys)) :
    c = c' ∧ (xs.length = ys.length → xs.map (trV D) = ys.map (trV D)) := by
  obtain ⟨d', i', fs'⟩ := r
  cases hc : findCtor D c with
  | none =>
    simp only [trV, hc, hc', trVs_eq] at h
    have hh := congrArg Smtm.__smtx_apply_head_value h
    rw [head_applyVs] at hh
    simp [Smtm.__smtx_apply_head_value] at hh
  | some r =>
    obtain ⟨d, i, fs⟩ := r
    simp only [trV, hc, hc', trVs_eq] at h
    have hh := congrArg Smtm.__smtx_apply_head_value h
    rw [head_applyVs, head_applyVs] at hh
    simp only [Smtm.__smtx_apply_head_value, Smtm.SmtValue.DtCons.injEq] at hh
    obtain ⟨hn, _, rfl⟩ := hh
    have hdd := data_eq_of_name hD.nodup (findCtor_spec hc).1 (findCtor_spec hc').1 (nm_inj hn)
    subst hdd
    have h1 := (findCtor_spec hc).2
    rw [(findCtor_spec hc').2] at h1
    cases h1
    exact ⟨rfl, fun hl => (applyVs_inj _ _ _ _ (by simpa using hl) h).2⟩

theorem vrs_length {K : CMap} {C : Codes} : ∀ {vs vs' : List Value}, VRs K C vs vs' →
    vs.length = vs'.length
  | _, _, .nil => rfl
  | _, _, .cons _ hs => by simp [vrs_length hs]

/-- A tuple that has the SMT value of one of a type of tuples has components of the same SMT
values. -/
theorem trV_tuple_eq {D : List Data} (hD : DataOk D) {xs ys : List Value} {Ts : List Ty}
    (hy : HasV D (.TupleV ys) (.TupleType Ts)) (h : trV D (.TupleV xs) = trV D (.TupleV ys))
    (hl : xs.length = ys.length) : xs.map (trV D) = ys.map (trV D) := by
  simp only [HasV] at hy
  obtain ⟨⟨-, hd⟩, hvs⟩ := hy
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hd
  rw [trV_tuple hD hd (hasVs_iff.mp hvs)] at h
  simp only [trV] at h
  split at h
  · rw [trVs_eq] at h
    exact (applyVs_inj _ _ _ _ (by simpa using hl) h).2
  · have hh := congrArg Smtm.__smtx_apply_head_value h
    rw [head_applyVs] at hh
    simp [Smtm.__smtx_apply_head_value] at hh

mutual
/-- A value `v1` that `v` relates to at a kind of `LK.lowOk`, and that has the SMT value of a value
`w` of the type `T` of a lowering `v2` of `v`, has the SMT value of a lowering of `v`: the type
gives the instance of each datatype, which the kind doesn't where it is `any`. -/
theorem vk_low {K : CMap} {CT : DCodes} {P : Program} {cd : Ty → Value → Int} {D : List Data}
    (hD : DataOk D) (hKD : InstApart K D)
    (hT : ∀ c s tps ks, K.kinds c tps = some (s, ks) → ks.all LK.lowOk = true) :
    ∀ {v v1 v2 w : Value} {k : LK} {T : Ty}, k.lowOk = true → VK K (codesT O P cd) k v v1 CT →
      VR K (codesT O P cd) v v2 → LowOf (allCd O P cd) K v v2 → HasV D v2 T → HasV D w T →
      trV D v1 = trV D w → ∃ u, LowOf (allCd O P cd) K v u ∧ trV D u = trV D v1
  | _, _, _, _, k, _, hk, h, .prim hp, hl, h2, _, _ => ⟨_, hl, trV_low_prim hk h hp h2⟩
  | _, _, _, w, _, T, hk, h, .adt hK2 hs', hl, h2, hw, he => by
    obtain ⟨c', tps', vs', ks, rfl, ⟨θ, hK⟩, hks, hs⟩ := vk_plain_adt hT hk h
    cases T <;> try no_hasV h2
    rename_i s args
    cases args with
    | cons _ _ => simp [HasV] at h2
    | nil =>
    obtain ⟨cw, ws, dw, iw, fw, rfl, hcw, hdw, hws⟩ := hasV_data hw
    obtain ⟨c2, vs2, d2, i2, f2, h2', hc2, hd2, hvs2⟩ := hasV_data h2
    cases hl with
    | adt hl =>
      cases h2'
      obtain ⟨rfl, hm⟩ := trV_adt_ctor hD hcw he
      obtain rfl := hKD _ _ _ _ _ _ _ hK hK2 hcw hc2 (hdw.trans hd2.symm)
      rw [hcw] at hc2
      cases hc2
      obtain ⟨us, hus, he'⟩ := vks_low hD hKD hT hks hs hs' hl (hasVs_iff.mpr hvs2)
        (hasVs_iff.mpr hws) (hm (by
          rw [hws.length_eq, ← hvs2.length_eq, ← vrs_length hs',
            ← (Inox.Lowered.vks_length hs).1]))
      refine ⟨_, .adt hus, ?_⟩
      simp only [hcw, trV, trVs_eq]
      rw [he']
    | other _ _ ha => exact absurd rfl (ha _ _ _)
  | _, _, _, w, _, T, hk, h, .tuple hs', hl, h2, hw, he => by
    obtain ⟨vs', ks, rfl, hks, hs⟩ := vk_plain_tuple hk h
    cases T <;> try no_hasV h2
    rename_i Ts
    obtain ⟨ws, rfl, hws⟩ := hasV_tuple hw
    obtain ⟨vs2, h2', hvs2⟩ := hasV_tuple h2
    cases h2'
    cases hl with
    | tuple hl =>
      have hlen : vs'.length = ws.length := by
        rw [hws.length_eq, ← hvs2.length_eq, ← vrs_length hs',
            ← (Inox.Lowered.vks_length hs).1]
      obtain ⟨us, hus, he'⟩ := vks_low hD hKD hT hks hs hs' hl (hasVs_iff.mpr hvs2)
        (hasVs_iff.mpr hws) (trV_tuple_eq hD hw he hlen)
      refine ⟨_, .tuple hus, ?_⟩
      simp only [trV, trVl_eq, trVs_eq]
      rw [he']
    | other _ ht _ => exact absurd rfl (ht _)
  | _, _, _, _, _, _, hk, h, .code _ _, _, _, _, _ => by
    obtain ⟨j, B, rfl, hj, hb⟩ := vk_plain_clo hk h
    cases hj
    obtain ⟨T, hT⟩ := hb
    exact ⟨_, .clo (.BVType true _), congrArg (fun i => trV D (.IntV i)) (allCd_of hT)⟩
  | _, v1, _, _, k, _, hk, h, .prop _ _ _ _, hl, _, _, _ => by
    have hv : ∃ p e, v1 = .PropV p e := by
      cases k <;> simp only [LK.lowOk, Bool.false_eq_true] at hk
      case data => cases vk_data.mp h
      case any =>
        cases vk_any.mp h with
        | prim hp => simp [Inox.Encoded.IsPrim] at hp
        | prop => exact ⟨_, _, rfl⟩
        | @kind k _ _ hc h =>
          cases k <;> simp only [LK.coll, Bool.false_eq_true] at hc
          · cases vk_data.mp h
          · simp [VK] at h
          · simp [VK] at h
      case code => obtain ⟨_, _, _, _, _, h, -⟩ := vk_code_clo h; cases h
      all_goals simp [VK, Inox.Encoded.IsPrim] at h
    obtain ⟨p, e, rfl⟩ := hv
    exact ⟨_, hl, by simp [trV]⟩
/-- `vk_low`, member by member. -/
theorem vks_low {K : CMap} {CT : DCodes} {P : Program} {cd : Ty → Value → Int} {D : List Data}
    (hD : DataOk D) (hKD : InstApart K D)
    (hT : ∀ c s tps ks, K.kinds c tps = some (s, ks) → ks.all LK.lowOk = true) :
    ∀ {vs vs1 vs2 ws : List Value} {ks : List LK} {Ts : List Ty}, ks.all LK.lowOk = true →
      VKs K (codesT O P cd) ks vs vs1 CT → VRs K (codesT O P cd) vs vs2 →
      LowOfs (allCd O P cd) K vs vs2 → HasVs D vs2 Ts → HasVs D ws Ts →
      vs1.map (trV D) = ws.map (trV D) →
        ∃ us, LowOfs (allCd O P cd) K vs us ∧ us.map (trV D) = vs1.map (trV D)
  | _, vs1, _, _, ks, _, _, h, .nil, _, _, _, _ => by
    cases ks <;> cases vs1 <;> simp only [VKs] at h
    exact ⟨[], .nil, rfl⟩
  | _, vs1, _, ws, ks, Ts, hk, h, .cons h' hs', .cons hl hls, h2, hw, he => by
    cases ks <;> cases vs1 <;> simp only [VKs] at h
    cases ws with
    | nil => simp at he
    | cons w ws =>
    cases Ts with
    | nil => simp [HasVs] at h2
    | cons T Ts =>
    simp only [HasVs] at h2 hw
    simp only [List.map_cons, List.cons.injEq] at he
    simp only [List.all_cons, Bool.and_eq_true] at hk
    obtain ⟨u, hu, he1⟩ := vk_low hD hKD hT hk.1 h.1 h' hl h2.1 hw.1 he.1
    obtain ⟨us, hus, hes⟩ := vks_low hD hKD hT hk.2 h.2 hs' hls h2.2 hw.2 he.2
    exact ⟨u :: us, .cons hu hus, by simp only [List.map_cons, he1, hes]⟩
end

/-- The conditions that `guardOkN` accepts are true, where those that `guardOk` accepts are. -/
theorem guardOkN_sound {G : Graph} {O : Oracle} {P : Program} {env : Env} {R : InputRead}
    {r : TermSteps} {L : Link}
    (hb : ∀ g', guardOk R r L g' = true →
      ∃ N : Int, ∀ m, N ≤ m → feval G O P m env g' = .Ok (.BoolV true)) :
    ∀ n g', guardOkN R r L n g' = true →
      ∃ N : Int, ∀ m, N ≤ m → feval G O P m env g' = .Ok (.BoolV true)
  | 0, g', h => hb g' h
  | n + 1, g', h => by
    simp only [guardOkN, Bool.or_eq_true] at h
    rcases h with h | h
    · exact hb g' h
    · split at h
      · obtain ⟨N, hN⟩ := guardOkN_sound hb n _ h
        exact ⟨N, fun m hm => feval_ite_ok (t := true) (by rw [fevalA]) (hN m hm)⟩
      · next gs =>
        have hall : ∀ gs : List Expr, (∀ g ∈ gs, guardOkN R r L n g = true) →
            ∃ N : Int, ∀ m, N ≤ m → feval_andA (asmC G O P) G O P m env gs = .Ok (.BoolV true) := by
          intro gs
          induction gs with
          | nil => exact fun _ => ⟨0, fun m _ => by simp [feval_andA]⟩
          | cons g gs ih =>
            intro hg
            obtain ⟨N1, h1⟩ := guardOkN_sound hb n g (hg g List.mem_cons_self)
            obtain ⟨N2, h2⟩ := ih fun x hx => hg x (List.mem_cons_of_mem _ hx)
            refine ⟨max N1 N2, fun m hm => ?_⟩
            simp only [feval_andA, feval_boolA, h1 m (le_trans (le_max_left _ _) hm), ↓reduceDIte]
            exact h2 m (le_trans (le_max_right _ _) hm)
        obtain ⟨N, hN⟩ := hall gs (by simpa only [List.all_eq_true] using h)
        exact ⟨N, fun m hm => by rw [fevalA]; exact hN m hm⟩
      · cases h

open Classical in
/-- The call of a typing symbol that the graph answers by `typingGS` is a guard of `GuardOk`,
where the lowerings of the values of the type of the input are typed in the program `P` of the
query at the type `T`, up to their SMT values (`hlow`). -/
theorem guardOk_typing {G : Graph} {O : Oracle} {P : Program} {D : List Data} {Ps : Program}
    {K : CMap} {C : Codes} {env0 : Env} {k : LK} {Tin : Ty} {f : Id}
    (hG : G f = some (typingGS D O Ps K C env0 k Tin))
    (hk : k.noFn = true)
    {T : Ty} (hlow : ∀ v v', LTyped O Ps K C env0 k Tin v v' → ∀ w, trV D v' = trV D w →
      HasV D w T → ∃ u, trV D u = trV D w ∧ HasV D u T ∧ ∀ env', O.has_type P env' u T = true)
    (env : Env) (x : Id) :
    Inox.Bridge.GuardOk G O P D env x T (.FunctionInvocation f [] [.Variable x]) := by
  refine ⟨fun u _ => ?_, fun u n huT h => ?_⟩
  · refine ⟨1, decide (∃ v', trV D v' = trV D u ∧ TypingAt O Ps K C env0 k Tin v'), ?_⟩
    rw [feval_graph_call hG (by decide)]
    rfl
  · have hn : ¬n ≤ 0 := by
      intro hn
      rw [feval_call_nofuel hn] at h
      cases h
    rw [feval_graph_call hG hn] at h
    obtain ⟨v', hv', k', hkk, v, hT⟩ := typingGS_true h
    rw [like_eq hk hkk] at hT
    exact hlow v v' hT u hv' huT

/-- A value of the type `Tin` of the input whose lowering is the type `T` of the query (`fieldTyOk`)
and one that relates to it at a plain kind have the SMT value of a lowering of the value (`vk_low`), which
is of `T` and typed in the program of Logos. -/
theorem typed_lower_vk {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    {K : CMap} {D : List Data} {M : List (Ty × Id)} {Rf : List Refinement}
    {I : Id → Option Id} {eqs : List Equation} {extra : List FunDef}
    {fe : FunctionEquality} {cd : Ty → Value → Int} {Tin T : Ty} {k : LK} {CT : DCodes}
    (hT : ∀ c s tps ks, K.kinds c tps = some (s, ks) → ks.all LK.lowOk = true)
    (hD : DataOk D) (hKD : InstApart K D) (hk : k.plain = true)
    (hO : O.Sound) (hTW : O.TypingWF (.Program fns cs ss is eqm ft))
    (hTQ : O.TypingWF (programWithR D Rf eqs extra fe)) (hM : dataMapOk cs ss K D M = true)
    (hRC : RefCtors fns cs ss K D Rf I M)
    (hI : InvLow (allCd O (.Program fns cs ss is eqm ft) cd) O (.Program fns cs ss is eqm ft) (programWithR D Rf eqs extra fe) K I)
    (hf : fieldTyOk M Tin T = true) {v v' : Value}
    (ht : O.has_type (.Program fns cs ss is eqm ft) (.Env [] []) v Tin = true)
    (hr : VK K (codesT O (.Program fns cs ss is eqm ft) cd) k v v' CT) : ∀ w, trV D v' = trV D w → HasV D w T →
      ∃ u, trV D u = trV D w ∧ HasV D u T ∧
        ∀ env', O.has_type (programWithR D Rf eqs extra fe) env' u T = true := by
  intro w hw hwT
  have hf' : fieldTyOk M (O.resolve (env_types (Env.Env [] [])) Tin) T = true := by
    rw [show env_types (Env.Env [] []) = [] from rfl, resolve_nil hO]; exact hf
  have hvh := lower_vhL hO hTW hM hRC (codesT_all (O := O) (P := .Program fns cs ss is eqm ft) cd) (sizeOf v + 1) v (by omega)
    (sizeOf (env_types (Env.Env [] [])) + sizeOf Tin + 1) Tin T (.Env [] []) (by omega) ht hf'
  have hl := lowerT_low cs ss (allCd O (.Program fns cs ss is eqm ft) cd) K Tin v
  obtain ⟨u, hu, htr⟩ := vk_low hD hKD hT (lowOk_of_plain hk) hr (hvh _ hl).1 hl (hvh _ hl).2 hwT hw
  refine ⟨u, htr.trans hw, (hvh u hu).2, fun env' => ?_⟩
  exact lower_typed hO hTW hTQ hM hRC hI (sizeOf v + 1) v (by omega)
    (sizeOf (env_types (Env.Env [] [])) + sizeOf Tin + 1) Tin T (.Env [] []) env' (by omega) ht hf' u hu

/-- The lowering hypothesis of `guardOk_typing`, for the typing symbol of a type `Tin` of the
input whose lowering is the sort `T` of the parameter (`fieldTyOk`), of a plain kind: a value of
`Tin` and its lowering by the typing symbol have the SMT value of a lowering of the value
(`vk_low`), which is of `T` and typed in the program of Logos. -/
theorem hlow_lower {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    {K : CMap} {D : List Data} {M : List (Ty × Id)} {Rf : List Refinement}
    {I : Id → Option Id} {eqs : List Equation} {extra : List FunDef}
    {fe : FunctionEquality} {cd : Ty → Value → Int} {k : LK} {Tin T : Ty}
    (hT : ∀ c s tps ks, K.kinds c tps = some (s, ks) → ks.all LK.lowOk = true)
    (hD : DataOk D) (hKD : InstApart K D) (hO : O.Sound) (hTW : O.TypingWF (.Program fns cs ss is eqm ft))
    (hTQ : O.TypingWF (programWithR D Rf eqs extra fe)) (hM : dataMapOk cs ss K D M = true)
    (hRC : RefCtors fns cs ss K D Rf I M)
    (hI : InvLow (allCd O (.Program fns cs ss is eqm ft) cd) O (.Program fns cs ss is eqm ft) (programWithR D Rf eqs extra fe) K I)
    (hk : k.plain = true) (hf : fieldTyOk M Tin T = true) :
    ∀ v v', LTyped O (.Program fns cs ss is eqm ft) K (codesT O (.Program fns cs ss is eqm ft) cd) (.Env [] []) k Tin v v' → ∀ w,
      trV D v' = trV D w → HasV D w T → ∃ u, trV D u = trV D w ∧ HasV D u T ∧
        ∀ env', O.has_type (programWithR D Rf eqs extra fe) env' u T = true := by
  exact fun v v' ⟨ht, hvk⟩ => typed_lower_vk hT hD hKD hk hO hTW hTQ hM hRC hI hf ht hvk

/-- The typing symbols of a link that the check accepts are guards of `GuardOk` in its graph, at
the program of the query: the graph answers each by the typing of its type (`typing_graph`), and
the lowerings of the values of that type are typed in the program (`typed_lower_vr`). -/
theorem guardsOk_link {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link} {cd : Ty → Value → Int}
    (hO : O.Sound) (hTW : O.TypingWF R.program) (hTQ : O.TypingWF (linkProgram R r L0))
    (hDo : DataOk (dataOf r)) (hFo : FoData (dataOf r)) (hlink : linkCheckAt R r L = true)
    (hLrefs : L0.refinements R = L.refinements R)
    (hLp0 : linkProgram R r L0 = linkProgram R r L)
    (hFb0 : freeBodies R r L0 = freeBodies R r L)
    (hRC : RefCtors R.funs R.ctors R.sorts (L.sig R).ctors (dataOf r) (L.refinements R)
      (invLowFn R r L0) L.μ)
    (hIL : InvLow (allCd O R.program cd) O R.program (programWithR (dataOf r) (L.refinements R) r.equations
      (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) (L.sig R).ctors
      (invLowFn R r L0))
    (env : Env) :
    GuardsOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) (sigsR r)
      env L.guardSyms := by
  unfold linkCheckAt linkCheckWith qArms at hlink
  rw [← hLp0, ← hFb0] at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hκ⟩, -⟩, -⟩, hdm⟩, hrm⟩, -⟩, -⟩,
    -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, ⟨-, -⟩⟩, -⟩, -⟩, -⟩, -⟩, ⟨-, htypc⟩⟩, -⟩ := hlink
  have htysA : ∀ t ∈ L.tysAll, tysCheck R r L t = true := by
    have h := htypc
    unfold typFnsCheck at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact h.2.2.1
  have htys : ∀ t ∈ L.tys, tysCheck R r L t = true := fun t ht =>
    htysA t (List.mem_append_left _ ht)
  have hTQm : O.TypingWF (programWithR (dataOf r) (L.refinements R) r.equations
      (freeDefs (freeSigs r) (freeBodies R r L0))) := by
    rw [← hLrefs]; exact hTQ
  intro s hs hc y A hp x
  obtain ⟨⟨g0, k, T⟩, ht0, hkn⟩ : ∃ t, L.tys.find? (·.1 == s.name) = some t ∧
      t.2.1.noFn = true := by
    unfold Link.guardSyms at hc
    simp only [List.contains_iff_mem, List.mem_filter, Option.any_eq_true] at hc
    exact hc.2
  have hm0 := List.mem_of_find?_eq_some ht0
  have he0 : g0 = s.name := by simpa using List.find?_some ht0
  subst he0
  have hck := htys _ hm0
  obtain ⟨-, hT, hυc, hmc, hcs0, hfp0, hlm0, hlc0, hlf0, -, heq⟩ := tysCheck_spec hck
  have hsf : s ∈ freeSigs r := by
    rcases List.mem_append.mp hs with hs' | hs'
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs'
      exact absurd rfl (heq e he)
    · exact hs'
  obtain ⟨A', hA', hf⟩ := tysCheck_field hck hkn hsf rfl
  rw [hp] at hA'
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hA'
  subst hA'
  have hG := typing_graph (cd := cd) (O := O) (C := codesT O R.program cd) (D := dataOf r) ht0
    hT hυc hmc hcs0 hfp0 hlm0 hlc0 hlf0
  refine guardOk_typing hG hkn ?_ env x
  intro v v' hv w hw hwT
  rcases hf with ⟨hkp, hf⟩ | ⟨hks, hf⟩ | hf | hf
  rotate_left
  · -- the sort of a type of sets or maps
    simp only [collSym, Bool.and_eq_true, List.all_eq_true] at hf
    obtain ⟨hsm, ⟨hwr, hpf⟩, hmp⟩ := hf
    obtain ⟨k0, hk0, rfl, hok⟩ := smTyOk_spec hsm
    cases hk0.symm.trans (smKindIs_eq hks)
    have hQ : linkProgram R r L0 = programWithR (dataOf r) (L.refinements R) r.equations
        (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality := by
      rw [← hLrefs]; rfl
    have hW : ∀ c s, (∃ a, L.τ.lookup a = some c) → wrapOk (dataOf r) c s = true → ∀ i env',
        O.has_type (linkProgram R r L0) env' (.ADTV c [] [.IntV i]) (.ADTType s []) = true := by
      rintro c s ⟨a, hc⟩ hwo i env'
      rw [hQ]
      exact wrap_has_type hO hTQm hwo
        (List.all_eq_true.mpr (hwr _ (Inox.Typing.mem_of_lookup' hc))) i env'
    have hDt : ∀ s, L.elemData R s = true → ∀ v v' w,
        O.has_type R.program (.Env [] []) v (.ADTType s []) = true →
        VK (L.sig R).cmap (codesT O R.program cd) (.data s) v v' →
        trV (dataOf r) v' = trV (dataOf r) w →
        HasV (dataOf r) w (.ADTType (lowData L.μ s []) []) →
        ∃ u, TypedAs (dataOf r) O (linkProgram R r L0) (.ADTType (lowData L.μ s []) []) w u := by
      intro s hs v v' w hv hr ht hw
      rw [hQ]
      unfold Link.elemData at hs
      rw [Bool.and_eq_true] at hs
      exact typed_lower_vk (fns := R.funs) (is := R.interps) (eqm := _) (sig_low L R) hDo
        (instApart_link (fun p hp q hq => Bool.and_eq_true_iff.mpr (hκ p hp q hq))) rfl hO hTW
        hTQm hdm hRC hIL hs.2 hv hr w ht hw
    exact ek_guard (E := .Env [] []) hO hTW hTQ hDo hFo (progData_programWithR _ _ _ _ _)
      (hQ ▸ plainFields_spec hpf) hW hDt (fun _ _ h => (richAt_spec h).2.1)
      (smKind_ek hk0) hok hmp hv.1
      (vk_mono (CT' := DCodes.all) (fnCodes_le T)
        (fun g => by simpa only [codesAt_all] using fnCodes_le T) hv.2) hw hwT
  · -- a sort of tuples of primitive values: `w` itself, which any program types
    obtain ⟨_, -, -, -, -, hk'⟩ := tupSym_spec hf
    exact ⟨w, rfl, hwT, (tup_self (F := fun _ _ => none) (Cd := fun _ _ => False)
      (K := (L.sig R).cmap) (C := fun _ => none) (CT := DCodes.all) hO hTQ hk' hwT).2.2.2⟩
  · -- the wrapper of a type parameter: the wrapper of the integer that `v` is
    unfold wrapSymOk at hf
    split at hf
    · next c s' =>
      simp only [Bool.and_eq_true] at hf
      obtain ⟨hwo, hR⟩ := hf
      obtain ⟨-, i, tps, rfl, rfl⟩ := hv
      refine ⟨.ADTV c [] [.IntV i], (show trV (dataOf r) (.ADTV c [] [.IntV i]) =
        trV (dataOf r) (.ADTV c tps [.IntV i]) by simp [trV]).trans hw, wrapOk_hasV hwo i, fun env' => ?_⟩
      show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
        (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) _ _ _ = true
      rw [hLrefs]
      exact wrap_has_type hO hTQm hwo hR i env'
    · cases hf
  rcases hf with hf | rfl
  · obtain ⟨u, hu1, hu2, hu3⟩ := hlow_lower (fns := R.funs) (is := R.interps) (eqm := _)
      (K := (L.sig R).cmap) (sig_low L R) hDo (instApart_link (fun p hp q hq => Bool.and_eq_true_iff.mpr (hκ p hp q hq))) hO hTW hTQm hdm hRC hIL
      hkp hf v v' ⟨hv.1, vk_mono (CT' := DCodes.all) (fnCodes_le T)
        (fun g => by simpa only [codesAt_all] using fnCodes_le T) hv.2⟩ w hw hwT
    refine ⟨u, hu1, hu2, fun env' => ?_⟩
    show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
      (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) _ _ _ = true
    rw [hLrefs]
    exact hu3 env'
  · -- the codes of function values: every integer is of the type of integers
    obtain ⟨i, rfl⟩ := hasV_int hwT
    refine ⟨.IntV i, rfl, hwT, fun env' => ?_⟩
    rw [hO.has_type _ _ _ _ (by wf_leaf)]
    rfl

theorem fieldTyOk_kept {M : List (Ty × Id)} {T : Ty} (h : keptTy T = true) :
    fieldTyOk M T T = true := by
  cases T <;> simp [keptTy] at h <;> try rfl
  case BVType s w => cases s <;> simp_all [fieldTyOk]

/-- What `guardedSort` gives of a type: the sort is what the type is lowered to (`fieldTyOk`), and
the values of the type are of a type of `keptTy` or of a datatype without function values. -/
theorem guardedSort_spec {S : LSig} {μ : List (Ty × Id)} {qd : Id → Bool} {O : Oracle}
    {Ps : Program} (hO : O.Sound) (hTW : O.TypingWF Ps) :
    ∀ {T T' : Ty} {k : LK}, guardedSort S μ qd T = some (T', k) → fieldTyOk μ T T' = true ∧
      ∀ {E : Env} {v : Value}, O.has_type Ps E v T = true → ∃ U, O.has_type Ps E v U = true ∧
        ((keptTy U = true ∧ T' = U ∧ k = primK U) ∨
          ∃ s Ts s', U = .ADTType s Ts ∧ T' = .ADTType s' [] ∧ 
            k = .data (S.instOf s (erase_all Ts)) ∧ S.dsorts s (erase_all Ts) = true ∧
            closedTys Ts = true ∧ qd s' = true)
  | .ADTType s Ts, _, _, h => by
    simp only [guardedSort] at h
    split at h
    · next hc =>
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨U, s'⟩, hf, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hq := List.find?_some hf
      simp only [Bool.and_eq_true] at hq
      refine ⟨?_, fun hv => ⟨_, hv, .inr ⟨s, Ts, s', rfl, rfl, rfl, hc.1, hc.2, hq.2⟩⟩⟩
      simp only [fieldTyOk, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      exact ⟨_, List.mem_of_find?_eq_some hf, hq.1, rfl⟩
    · cases h
  | .RefinementType x U p, _, _, h => by
    simp only [guardedSort] at h
    obtain ⟨h1, h2⟩ := guardedSort_spec hO hTW h
    refine ⟨by simpa [fieldTyOk] using h1, fun hv => h2 ?_⟩
    have hv' := hv
    rw [(hTW.so hO).has_type _ _ _ _ (hTW.wf (q := .has_type _ _ _ _) hv)] at hv'
    simp only [Bool.and_eq_true] at hv'
    exact hv'.1
  | .IntegerType, _, _, h | .BooleanType, _, _, h | .RealType, _, _, h
  | .StringType, _, _, h | .CharType, _, _, h | .UnitType, _, _, h | .BVType _ _, _, _, h
  | .TupleType _, _, _, h | .SetType _, _, _, h | .BagType _, _, _, h | .MapType _ _, _, _, h
  | .FunctionType _ _, _, _, h | .PropType, _, _, h | .PiType _ _, _, _, h
  | .SigmaType _ _, _, _, h | .TypeParameter _, _, _, h | .FPType _ _, _, _, h
  | .RoundingModeType, _, _, h => by
    simp only [guardedSort] at h
    split at h
    · next hk =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fieldTyOk_kept hk, fun hv => ⟨_, hv, .inl ⟨hk, rfl, rfl⟩⟩⟩
    · cases h

theorem fieldDataN_of_simple {ns : List Id} {D : List Data} (h : simpleDataN ns D = true) :
    fieldDataN ns D = true := by
  simp only [simpleDataN, fieldDataN, List.all_eq_true, Bool.or_eq_true] at h ⊢
  exact fun d hd => (h d hd).imp id fun h c hc f hf => fieldTyN_of_simple (h c hc f hf)

/-- The sorts that `guardedSort` gives. -/
theorem guardedSort_cases {S : LSig} {μ : List (Ty × Id)} {qd : Id → Bool} :
    ∀ {T T' : Ty} {k : LK}, guardedSort S μ qd T = some (T', k) →
      keptTy T' = true ∨ ∃ s', T' = .ADTType s' [] ∧ qd s' = true
  | T, T', k, h => by
    unfold guardedSort at h
    split at h
    · split at h
      · obtain ⟨⟨U, s'⟩, hf, he⟩ := Option.map_eq_some_iff.mp h
        cases he
        have hq := List.find?_some hf
        simp only [Bool.and_eq_true] at hq
        exact .inr ⟨s', rfl, hq.2⟩
      · cases h
    · exact guardedSort_cases h
    · split at h
      · next hk => cases h; exact .inl hk
      · cases h

/-- Every integer stands for a function value of a type of `Link.qfn`: one that has it as its code, or
the default one. -/
theorem qfn_code {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {L : Link} {cd : Ty → Value → Int} {T : Ty} {g : Id} (hg : L.qfn R T = some g) (E : Env) (i : Int)
    (hE : env_types E = []) : ∃ u, O.has_type R.program E u T = true ∧
      Has (L.sig R).kinds (CodeTy O R L) (.code g) u ∧
      VK (L.sig R).cmap (codesT O R.program cd) (.code g) u (.IntV i) (linkCT O cd R L) := by
  unfold Link.qfn at hg
  obtain ⟨hc, hg⟩ := Option.ite_none_right_eq_some.mp hg
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨hP, hfn⟩, hT⟩, hq⟩, hty⟩, hd⟩ := hc
  replace hT := Inox.Lowered.tyEq_eq _ _ _ hT
  have harr : isArrow T = true := by cases T <;> simp [isArrow] at hfn ⊢
  obtain ⟨Ts, U, hgT, he, -⟩ := fnTyGraph_cg hg
  have hdT : erase (L.dTy R g) = erase T := by rw [Link.dTy, hgT, Option.getD_some, he]
  obtain ⟨u, hu, htc⟩ := codeOf_total (O := O) (P := R.program) (cd := cd) hd i
  have hfp : FunPlain O R T u := ⟨harr, htc⟩
  have hht := fun E => has_type_of_funPlain hO hTW hP hty hfp E
  obtain ⟨ps, b, e, rfl⟩ := funPlain_closure hfp
  cases E with
  | Env tys vars =>
  simp only [env_types] at hE
  subst hE
  refine ⟨_, by simpa only [hT] using hht vars, .code (codeTy_of_typed hgT
    (funPlain_erase hfp rfl he) fun E => by rw [he]; exact hht E), ?_⟩
  have hct : (linkCT O cd R L).ct g i (.ClosureV ps b e) = true := by
    simp only [linkCT, decide_eq_true_eq, hdT]
    exact (codeOf_erase hdT.symm hu).imp (fun ⟨T', h, hc⟩ => ⟨T', h.trans hdT, hc⟩)
      fun h => ⟨hq, h⟩
  obtain ⟨_, hB, hb⟩ := codesAt_mk (C := codesT O R.program cd) (j := i) rfl ⟨T, hu⟩ hct
  exact vk_code_of hB hb

/-- The parameters of the quantifiers that `lowerForallG` lowers are of `GuardUp`: where the graph
answers a typing symbol by `typingGS`, a value `w` of the sort of the parameter at which it is
`true` has the SMT value of a lowering of a value of the type of the parameter, and is that
lowering, as the values of the sort are given by their SMT values (`trV_inj_plain`). -/
theorem guardUp_link {G : Graph} {O : Oracle} {R : InputRead} {r : TermSteps} {L L0 : Link}
    {cd : Ty → Value → Int} {Cd : Id → Value → Prop} {CT : DCodes} {I : Id → Option Id}
    (hO : O.Sound) (hTW : O.TypingWF R.program) (hD : DataOk (dataOf r))
    (hKD : InstApart (L.sig R).ctors (dataOf r))
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.μ = true)
    (hRC : RefCtors R.funs R.ctors R.sorts (L.sig R).ctors (dataOf r) (L.refinements R) I L.μ)
    (hLrefs : L0.refinements R = L.refinements R)
    (hTys : ∀ g g0 k T, L.tys.find? (·.1 == g) = some (g0, k, T) →
      G g = some (typingGS (dataOf r) O R.program (L.sig R).cmap
        (L.fnCodes O cd R (codesT O R.program cd) T) (.Env [] []) k T))
    (hTc : ∀ t ∈ L.tys, tysCheck R r L t = true)
    {up : Value → Value} {M : List (Id × List Ty × Id)}
    (hU : UpOk G O R.program (linkProgram R r L0) (L.sig R) (codesT O R.program cd) Cd up M CT)
    (hWF : ∀ s Ts s', (s, Ts, s') ∈ M → ∀ E v,
      O.WF (.has_type (linkProgram R r L0) E v (.ADTType s' [])))
    (hWW : ∀ a c s', (L.sig R).wraps a = some (c, s') → ∀ E v,
      O.WF (.has_type (linkProgram R r L0) E v (.ADTType s' [])))
    (hCd : Cd = CodeTy O R L) (hCT : CT = linkCT O cd R L) {γ : List (Id × Id)} :
    ∀ x T p k g, guardedParam (L.sig R) M L.tys L.μ (guardedSorts R r L) γ x T = some (p, k, g) →
      ∃ T', p = .Param x T' ∧
        GuardUp G O R.program (linkProgram R r L0) (L.sig R) (codesT O R.program cd) Cd CT g T T' k := by
  intro x T p k g h
  simp only [guardedParam] at h
  split at h
  case h_2 =>
    split at h
    case h_1 y g0 hγ =>
      -- a parameter of a type of sets or maps
      have hq := List.find?_some hγ
      simp only [Bool.and_eq_true] at hq
      split at h
      case isFalse => cases h
      case isTrue hcl =>
      obtain ⟨⟨T', k0⟩, hs, he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact ⟨T', rfl, guardUp_coll hO hTW hD (progData_programWithR _ _ _ _ _) (resolve_nil hO)
        (fun g1 k1 T1 hf => hTys _ _ _ _ hf) hq.2 hcl hs⟩
    -- a parameter without a guard
    obtain ⟨⟨p0, k0⟩, hd, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨T', rfl, hk⟩ : ∃ T', p0 = .Param x T' ∧
        (leafTy T = some (T', k0) ∨
          (∃ s Ts s', T = .ADTType s Ts ∧ T' = .ADTType s' [] ∧
            k0 = .data ((L.sig R).instOf s (erase_all Ts)) ∧ (s, Ts, s') ∈ M) ∨
          (∃ a c s', T = .TypeParameter a ∧ T' = .ADTType s' [] ∧ k0 = .wrap (a, c) ∧
            (L.sig R).wraps a = some (c, s')) ∨
          ∃ g, T' = .IntegerType ∧ k0 = .code g ∧ (L.sig R).qfn T = some g) := by
      rcases dataParam_spec hd with ⟨T', h1, h2⟩ | ⟨s, Ts, s', h1, h2, h3, h4⟩ |
        ⟨a, c, s', h1, h2, h3, h4⟩ | ⟨g, h2, h3, h4⟩
      · exact ⟨_, h2, .inl h1⟩
      · exact ⟨_, h2, .inr (.inl ⟨s, Ts, s', h1, rfl, h3, h4⟩)⟩
      · exact ⟨_, h2, .inr (.inr (.inl ⟨a, c, s', h1, rfl, h3, h4⟩))⟩
      · exact ⟨_, h2, .inr (.inr (.inr ⟨g, rfl, h3, h4⟩))⟩
    have hp := fun {E : Env} (E' : Env) (hE : env_types E = []) (w : Value) =>
      data_param_up hO hTW hU hWF hWW hk E' hE w
    refine ⟨T', rfl, fun E' w => ⟨(hp (E := .Env [] []) E' rfl w).1, fun hw => ?_⟩⟩
    exact ⟨true, rfl, fun _ E hE => (hp E' hE w).2 hw⟩
  case h_1 y g0 hγ =>
  have hq := List.find?_some hγ
  simp only [Bool.and_eq_true] at hq
  have hg := hq.2
  split at h
  case isFalse => cases h
  case isTrue hcl =>
  obtain ⟨⟨T', k0⟩, hs, he⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  rcases Option.or_eq_some_iff.mp hs with hs | ⟨-, hs⟩
  case inr =>
    -- a parameter of a type of function values
    unfold guardedFn at hs
    split at hs
    case isFalse => cases hs
    case isTrue hfn =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    unfold tyGuard at hg
    split at hg
    case h_2 => cases hg
    case h_1 g1 k1 T1 hf =>
    simp only [Bool.and_eq_true] at hg
    obtain ⟨⟨hnf, hpl⟩, hTT⟩ := hg
    cases Inox.Lowered.tyEq_eq _ _ _ hTT
    refine ⟨.IntegerType, rfl, fun E' w => ?_⟩
    have hwf : O.WF (.has_type (linkProgram R r L0) E' w .IntegerType) := by wf_leaf
    refine ⟨hwf, fun hw => ⟨_, ⟨_, hTys _ _ _ _ hf, rfl⟩, fun hb E hE => ?_⟩⟩
    rw [hO.has_type _ _ _ _ hwf] at hw
    cases w <;> simp at hw
    next j =>
    obtain ⟨v', htr, k2, hlk, v, ht, hvk⟩ :=
      typingGS_true (congrArg (fun b => Result.Ok (Value.BoolV b)) hb)
    cases like_eq hnf hlk
    obtain ⟨hp, ps, b, e, rfl⟩ := has_type_fn_clo hO hTW hfn ht
    obtain ⟨j', B, rfl, hj, hB⟩ := vk_plain_clo (lowOk_of_plain hpl) hvk
    obtain ⟨B', hj', hB'⟩ := fnCodes_le T _ _ _ hj hB
    obtain rfl : j' = j := by simpa only [trV, Smtm.SmtValue.Numeral.injEq] using htr
    cases E with
    | Env tys vars =>
    simp only [env_types] at hE
    subst hE
    have ht' : O.has_type R.program (.Env [] vars) (.ClosureV ps b e) T = true := by
      have := hTW.respecting _ _ (sq_has_type_closedDep (P := R.program) (v := .ClosureV ps b e)
        (tys := []) (E := []) (E' := vars) hcl)
      simp only [Oracle.answer] at this
      rw [← this]; exact ht
    refine ⟨_, ht', ?_⟩
    cases hgf : (L.sig R).gfn T with
    | none => exact ⟨.any _, vk_any.mpr (.code hj' hB')⟩
    | some g =>
    simp only [Link.sig] at hgf
    split at hgf
    · cases hgf
    next hTot =>
    obtain ⟨Ts, U, hgT, he, -⟩ := fnTyGraph_cg hgf
    have hS : L.StandsFor O cd R T (.ClosureV ps b e) j' := by
      unfold Link.fnCodes at hj
      rw [ite_eq_left (by rw [hgf]; rfl)] at hj
      cases hj; exact hB
    subst hCd hCT
    obtain ⟨B2, hj2, hb2⟩ := codesAt_mk (CT := linkCT O cd R L) (h := g) hj' hB' (by
      simp only [linkCT, decide_eq_true_eq]
      exact standsFor_erase (by rw [Link.dTy, hgT, Option.getD_some, he]) hS)
    exact ⟨.code (codeTy_of_typed hgT (funPlain_erase hp rfl (he.trans (erase_baseTy T)))
      fun E => by rw [he]; exact has_type_erase_isFn hO hTW hfn (by simpa using hTot) ht E),
      vk_code_of hj2 hb2⟩
  rcases Option.or_eq_some_iff.mp hs with hs | ⟨-, hs⟩
  case inr =>
    -- a parameter of a type of tuples
    refine ⟨T', rfl, guardUp_tup hO hTW hD (progData_programWithR _ _ _ _ _)
      (fun g1 k1 T1 hf => hTys _ _ _ _ hf) hg hcl ?_ hs
      (fun v v' hq => trV_inj_plain hD (S := []) (by simp) v v' T' hq)⟩
    unfold tyGuard at hg
    split at hg
    case h_2 => cases hg
    case h_1 g1 k1 T1 hf =>
    simp only [Bool.and_eq_true] at hg
    cases Inox.Lowered.tyEq_eq _ _ _ hg.2
    exact tysCheck_tup (hTc _ (List.mem_of_find?_eq_some hf)) hg.1.1 hg.1.2 hs
  unfold tyGuard at hg
  split at hg
  case h_2 => cases hg
  case h_1 g1 k1 T1 hf =>
  simp only [Bool.and_eq_true] at hg
  obtain ⟨⟨hnf, hpl⟩, hTT⟩ := hg
  cases Inox.Lowered.tyEq_eq _ _ _ hTT
  obtain ⟨hfT, hbase⟩ := guardedSort_spec hO hTW hs
  have hG := hTys _ _ _ _ hf
  -- the values of a sort of the query, and their typing
  have hqs : ∀ s', guardedSorts R r L s' = true → plainQField (plainDatas (dataOf r)) (.ADTType s' []) = true ∧
      (plainDatas (dataOf r)).all (plainData (dataOf r) (plainDatas (dataOf r))) = true ∧
      (∀ E v, O.WF (.has_type (linkProgram R r L0) E v (.ADTType s' []))) ∧
      ∀ E v, O.has_type (linkProgram R r L0) E v (.ADTType s' []) = true →
        HasV (dataOf r) v (.ADTType s' []) := by
    intro s' hs'
    simp only [guardedSorts, Bool.and_eq_true] at hs'
    obtain ⟨⟨hqd, hpc⟩, hpa⟩ := hs'
    have hwf := qdOf_wf hO hD hLrefs s' hqd
    refine ⟨by simpa [plainQField] using hpc, hpa, hwf, fun E v hv => ?_⟩
    simp only [qdOf, Bool.and_eq_true] at hqd
    obtain ⟨⟨⟨-, hsd⟩, hn⟩, hfd⟩ := hqd
    exact hasV_of_has_type_k hO hD (fieldDataN_of_simple hsd) (progData_programWithR _ _ _ _ _)
      (sizeOf v + 1) v _ E (Nat.lt_succ_self _)
      (by simp only [fieldTyN, List.isEmpty_nil, Bool.true_and]; exact hn)
      (by simp only [FragTy]; exact hfd) (hwf E v) hv
  -- where the guard holds of a value `w` of the sort, `w` is the lowering of a value of `T`
  have hlow : ∀ w, HasV (dataOf r) w T' →
      (∀ u, HasV (dataOf r) u T' → trV (dataOf r) u = trV (dataOf r) w → u = w) →
      typingGS (dataOf r) O R.program (L.sig R).cmap (L.fnCodes O cd R (codesT O R.program cd) T)
        (.Env [] []) k1 T [w] =
        .Ok (.BoolV true) → ∀ E, env_types E = [] → ∃ v, O.has_type R.program E v T = true ∧
          VR (L.sig R).cmap (codesT O R.program cd) v w := by
    intro w _ hinj hb E hE
    obtain ⟨v', htr, k2, hlk, v, ht, hvk⟩ := typingGS_true hb
    cases like_eq hnf hlk
    have hf' : fieldTyOk L.μ (O.resolve (env_types (Env.Env [] [])) T) T' = true := by
      rw [show env_types (Env.Env [] []) = [] from rfl, resolve_nil hO]; exact hfT
    have hvh := lower_vhL (K := (L.sig R).cmap) (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hdm hRC
      (codesT_all (O := O) (P := R.program) cd) (sizeOf v + 1) v (by omega)
      (sizeOf (env_types (Env.Env [] [])) + sizeOf T + 1) T T' (.Env [] []) (by omega) ht hf'
    have hl := lowerT_low R.ctors R.sorts (allCd O R.program cd) (L.sig R).ctors T v
    obtain ⟨u, hu, htu⟩ := vk_low hD hKD (sig_low L R) (lowOk_of_plain hpl)
      (vk_mono (CT' := DCodes.all) (fnCodes_le T)
        (fun g => by simpa only [codesAt_all] using fnCodes_le T) hvk) (hvh _ hl).1 hl
      (hvh _ hl).2 (by assumption) htr
    obtain ⟨hvu, huT⟩ := hvh u hu
    cases hinj u huT (htu.trans htr)
    refine ⟨v, ?_, hvu⟩
    cases E with
    | Env tys vars =>
    simp only [env_types] at hE
    subst hE
    have := hTW.respecting _ _ (sq_has_type_closedDep (P := R.program) (v := v) (tys := [])
      (E := []) (E' := vars) hcl)
    simp only [Oracle.answer] at this
    rw [← this]; exact ht
  -- the kind of `v`
  have hkind : ∀ w v E, O.has_type R.program E v T = true → VR (L.sig R).cmap (codesT O R.program cd) v w →
      Has (L.sig R).kinds Cd k0 v ∧ VK (L.sig R).cmap (codesT O R.program cd) k0 v w CT := by
    intro w v E hv hvr
    obtain ⟨U, hvU, h⟩ := hbase hv
    rcases h with ⟨hk, rfl, rfl⟩ | ⟨s, Ts, s', rfl, rfl, rfl, hds, hct, -⟩
    · have hv0 := witV0_of_has hO hk hvU
      cases vr_prim hvr (witV0_prim hv0)
      exact ⟨kept_has hv0, vk_self (primK_sub _) (kept_has (K := (L.sig R).kinds) (Cd := CodeTy O R L) hv0)⟩
    · exact ⟨dsorts_has hO hTW hds hct hvU,
        vk_of_vr_df (Cd := Cd) (sig_plain L R)
          (fun g w h => codeTy_clo (O := O) (R := R) (L := L) (g := g) (by rw [← hCd]; exact h))
          (dsorts_notRich hds)
          hvr (dsorts_has hO hTW hds hct hvU)
          (.noClo (dsorts_noCloT hO hTW hds hct hvU))⟩
  -- where a value of the sort is given by its SMT value
  have hfin : ∀ (E' : Env) w, O.WF (.has_type (linkProgram R r L0) E' w T') →
      (O.has_type (linkProgram R r L0) E' w T' = true → HasV (dataOf r) w T' ∧
        ∀ u, HasV (dataOf r) u T' → trV (dataOf r) u = trV (dataOf r) w → u = w) →
      O.WF (.has_type (linkProgram R r L0) E' w T') ∧
      (O.has_type (linkProgram R r L0) E' w T' = true → ∃ bb, GuardVal G (some g0) w bb ∧
        (bb = true → ∀ E, env_types E = [] → ∃ u, O.has_type R.program E u T = true ∧
          Has (L.sig R).kinds Cd k0 u ∧ VK (L.sig R).cmap (codesT O R.program cd) k0 u w CT)) := by
    intro E' w hwf hw
    refine ⟨hwf, fun hwt => ?_⟩
    obtain ⟨hwV, hinj⟩ := hw hwt
    refine ⟨_, ⟨_, hG, rfl⟩, fun hb E hE => ?_⟩
    obtain ⟨v, hv, hvr⟩ := hlow w hwV hinj (congrArg (fun b => Result.Ok (Value.BoolV b)) hb) E hE
    exact ⟨v, hv, hkind w v E hv hvr⟩
  refine ⟨T', rfl, fun E' w => ?_⟩
  -- the sort, from the kind that `guardedSort` gives
  rcases guardedSort_cases hs with hk | ⟨s', rfl, hs'⟩
  · refine hfin E' w (kept_wf hk) fun hw => ?_
    have hw0 := witV0_of_has hO hk hw
    exact ⟨kept_hasV hw0, fun u hu he => trV_inj_plain hD (S := []) (by simp) _ _ _
      (kept_plainQ hk) hu (kept_hasV hw0) he⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hqs s' hs'
    exact hfin E' w (h3 E' w) fun hw => ⟨h4 E' w hw, fun u hu he =>
      trV_inj_plain hD h2 _ _ _ h1 hu (h4 E' w hw) he⟩

/-- `LinkTyped`, of a link that the check accepts. -/
theorem linkTyped_link {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link}
    (hDo : DataOk (dataOf r)) (hO : O.Sound) (hTW : O.TypingWF R.program) (hTQ : O.TypingWF (linkProgram R r L0))
    (hlink : linkCheckAt R r L = true)
    (hLrefs : L0.refinements R = L.refinements R)
    (hLp0 : linkProgram R r L0 = linkProgram R r L)
    (hFb0 : freeBodies R r L0 = freeBodies R r L) (hLc : (L0.sig R).ctors = (L.sig R).ctors)
    (hLμ : L0.μ = L.μ)
    (hRC : RefCtors R.funs R.ctors R.sorts (L.sig R).ctors (dataOf r) (L.refinements R)
      (invLowFn R r L0) L.μ)
    (hIL : InvLow (allCd O R.program (linkCd O R.program)) O R.program (programWithR (dataOf r) (L.refinements R)
      r.equations (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) (L.sig R).ctors
      (invLowFn R r L0)) : LinkTyped O R r L0 := by
  unfold linkCheckAt linkCheckWith qArms at hlink
  rw [← hLp0, ← hFb0] at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hκ⟩, -⟩, -⟩, hdm⟩, hrm⟩, -⟩, -⟩,
    -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, ⟨-, -⟩⟩, -⟩, -⟩, -⟩, -⟩, ⟨-, -⟩⟩, -⟩ := hlink
  have hTQm : O.TypingWF (programWithR (dataOf r) (L.refinements R) r.equations
      (freeDefs (freeSigs r) (freeBodies R r L0))) := by
    rw [← hLrefs]; exact hTQ
  intro Tin T v v' w CT hf ht hr hw hwT
  have hKD : InstApart (L.sig R).ctors (dataOf r) := instApart_link
    (fun p hp q hq => Bool.and_eq_true_iff.mpr (hκ p hp q hq))
  rw [← hLc] at hdm hRC hIL hKD
  have h := typed_lower_vk (K := (L0.sig R).cmap) (sig_low L0 R) hDo hKD
    (fieldTyOk_plain hf) hO hTW hTQm hdm hRC hIL (hLμ ▸ hf) ht hr w hw hwT
  rw [← hLrefs] at h
  exact h

end GuardTyping

open Eo SmtEval Smtm in
/-- A model of the query that a solution of the input gives, through the link `L0`: the
graph `G` of the functions that no equation defines and the values `vs` of the variables of the
query, which make it true (`SolutionQ`), with what the script half asks of them
(`no_solutionQ_of_reachedTrAt`): the functions are of their types and refinements, the
applications and witnesses that the query names are of their values, and the facts that the check
doesn't cover hold. -/
def LinkModelWith (O : Oracle) (R : InputRead) (r : TermSteps) (L0 : Link) (X : List SmtTerm) (G : Graph)
    (vs : List Value) : Prop :=
  (∀ e ∈ r.equations, G (sigOf e).name = none) ∧
  FreeOk G O (linkProgram R r L0) (dataOf r) (sigsR r) (freeSigs r) ∧
  RrOk G O (linkProgram R r L0) (dataOf r) (sigsR r) (resultRefsOf R r L0) ∧
  (∀ env, GuardsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) env L0.guardSyms) ∧
  ((resultRefsOf R r L0 ≠ [] ∨ ([] : List Equation) ≠ []) → NoApp (sigsR r)) ∧
  (L0.fnT.isEmpty = true → List.Forall₂ (fun v T => O.DetC QEquiv.SQ (.has_type
      (linkProgram R r L0) (Env.Env [] []) v T) true) vs
      ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd)) ∧
  (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
    RaOk G O (linkProgram R r L0) (dataOf r) (sigsR r) (Env.Env [] bs) (appRefsOf R r L0)) ∧
  (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → witFlag R r L0 = true →
    WitsV G O (linkProgram R r L0) (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) ∧
  (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
    ∀ M, Agrees G O (linkProgram R r L0) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) M →
    Inox.Satisfies M (Inox.Extend.extend r.base r.fresh) →
    ∀ c ∈ X, __smtx_model_eval M c = SmtValue.Boolean true) ∧
  (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
    FactsHoldExcept (Inox.Rules.RulesGood G O (linkProgram R r L0)
      (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r)
      (Inox.Rules.coveredMix r (reachedCoveredT r (L0.refinements R) (resultRefsOf R r L0)
        L0.fnT.isEmpty (appRefsOf R r L0) [] [] (witFlag R r L0) X))
      (Inox.Extend.extend r.base r.fresh) r.facts) ∧
  SolutionQ G O (linkProgram R r L0) (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (queryOf r.tuples (appIds r) r.query) vs

/-- Whether a table of the link `L` names the function `g`: the graph of the link model
(`appGraph`) answers the calls of no other function. -/
def Link.answers (L : Link) (g : Id) : Bool :=
  L.ψ.any (·.2 == g) || L.ψr.any (·.2 == g) || L.υ.any (·.2 == g) ||
    L.mg.any (fun m => m.h == g || m.c == g) || L.cs.any (·.1 == g) || L.fps.any (·.1 == g) ||
    (L.gt ++ L.wa).any (·.1 == g) || (L.lm ++ L.lc ++ L.lf).any (·.1 == g) ||
    L.tysAll.any (·.1 == g) || L.gf.any (·.2 == g)

theorem Link.answers_of {L : Link} {g : Id}
    (h : (∃ x, (x, g) ∈ L.ψ) ∨ (∃ x, (x, g) ∈ L.ψr) ∨ (∃ f, (f, g) ∈ L.υ) ∨
      (∃ m ∈ L.mg, m.h = g ∨ m.c = g) ∨ (∃ c ∈ L.cs, c.1 = g) ∨
      (∃ q ∈ L.fps, q.1 = g) ∨ (∃ p ∈ L.gt ++ L.wa, p.1 = g) ∨
      (∃ p ∈ L.lm ++ L.lc ++ L.lf, p.1 = g) ∨ ∃ t ∈ L.tysAll, t.1 = g) :
    L.answers g = true := by
  simp only [Link.answers, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
  rcases h with ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨f, hf⟩ | ⟨m, hm, he⟩ | ⟨c, hc, he⟩ | ⟨q, hq, he⟩ |
      ⟨p, hp, he⟩ | ⟨p, hp, he⟩ | ⟨t, ht, he⟩
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl ⟨_, hx, rfl⟩))))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨_, hx, rfl⟩))))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨_, hf, rfl⟩)))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨m, hm, by simpa using he⟩))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inr ⟨c, hc, he⟩)))))
  · exact .inl (.inl (.inl (.inl (.inr ⟨q, hq, he⟩))))
  · exact .inl (.inl (.inl (.inr ⟨p, hp, he⟩)))
  · exact .inl (.inl (.inr ⟨p, hp, he⟩))
  · exact .inl (.inr ⟨t, ht, he⟩)

theorem Link.answers_of_gf {L : Link} {g : Id} {p : Id × Id} (hp : p ∈ L.gf) (he : p.2 = g) :
    L.answers g = true := by
  simp only [Link.answers, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
  exact .inr ⟨p, hp, he⟩

/-- The sort of the values of the type `T` that a lambda captures, where `T` is one, is of
`dataKind` at its type arguments. -/
def Link.capData (L : Link) (R : InputRead) : Ty → Bool
  | .ADTType s Us =>
    L.dataKind R (L.nm s (erase_all Us)) && L.instIs R (L.nm s (erase_all Us)) s Us
  | .RefinementType _ T _ => L.capData R T
  | _ => true

section CapKinds
variable {L : Link} {R : InputRead}

/-- The kind of a set: of sets, or any value. -/
theorem valK_set (τ : List (Id × Id)) (ds : Insts) (A : Ty) :
    valK τ ds (.SetType A) = .any ∨ ∃ B k, valK τ ds (.SetType A) = .mset B k := by
  rw [valK, ekOf]
  cases ekOf τ ds A with
  | none => exact .inl rfl
  | some k => exact .inr ⟨_, _, rfl⟩

/-- The kind of a map: of maps, or any value. -/
theorem valK_map (τ : List (Id × Id)) (ds : Insts) (A B : Ty) :
    valK τ ds (.MapType A B) = .any ∨ ∃ A' B' k w, valK τ ds (.MapType A B) = .mmap A' B' k w := by
  rw [valK, ekOf]
  split
  · exact .inr ⟨_, _, _, _, rfl⟩
  · exact .inl rfl

theorem eqKind_set {E : Id → Bool} {τ : List (Id × Id)} {ds : Insts} {A : Ty} :
    eqKind E (valK τ ds (.SetType A)) = false := by
  rcases valK_set τ ds A with h | ⟨_, _, h⟩ <;> rw [h] <;> rfl

theorem eqKind_map {E : Id → Bool} {τ : List (Id × Id)} {ds : Insts} {A B : Ty} :
    eqKind E (valK τ ds (.MapType A B)) = false := by
  rcases valK_map τ ds A B with h | ⟨_, _, _, _, h⟩ <;> rw [h] <;> rfl

/-- A value of the type of a variable that a lambda captures is of the kind of the variable. -/
theorem has_capKind {E : Id → Bool} {Cd : Id → Value → Prop} :
    ∀ {T : Ty} {v : Value}, OfTy R.ctors R.sorts T v →
      eqKind E (valK L.τ (L.ds R) T) = true → L.capData R T = true →
      Has (L.sig R).kinds Cd (valK L.τ (L.ds R) T) v
  | _, _, .int _, _, _ => .int _
  | _, _, .bool _, _, _ => .bool _
  | _, _, .real h, _, _ => by obtain ⟨q, rfl, rfl⟩ := h; exact .real (rat_canon q)
  | _, _, .str h, _, _ => .str h
  | _, _, .adt hc hs hl hvs he, _, hd => by
    simp only [Link.capData, Bool.and_eq_true] at hd
    exact has_dataKind hd.1 hd.2 (.adt hc hs hl hvs he)
  | _, _, .refine hv, hk, hd => by
    rw [valK] at hk ⊢
    exact has_capKind hv hk (by simpa only [Link.capData] using hd)
  | .BVType s w, _, .bv h, hk, _ => by
    cases s with
    | true => simp [valK, eqKind] at hk
    | false => exact .bv h
  | _, _, .set _ _ _, h, _ => by rw [eqKind_set] at h; cases h
  | _, _, .map _ _ _ _ _ _, h, _ => by rw [eqKind_map] at h; cases h
  | _, _, .tparam _ _, h, _ => by
    simp only [valK] at h
    split at h <;> simp [eqKind] at h
  | _, _, .char _, h, _ | _, _, .unit, h, _ | _, _, .fp _ _ _, h, _
  | _, _, .rm _, h, _ | _, _, .fn, h, _ | _, _, .pi, h, _
  | _, _, .tuple _, h, _ | _, _, .sigma _, h, _ | _, _, .bag _, h, _ | _, _, .prop, h, _ => by
    simp [valK, eqKind] at h

theorem capData_kind {s : Id} : ∀ {T : Ty}, L.capData R T = true →
    valK L.τ (L.ds R) T = .data s →
    L.dataKind R s = true
  | .ADTType _ _, h, hk => by
    simp only [Link.capData, Bool.and_eq_true] at h
    cases hk
    exact h.1
  | .RefinementType _ T _, h, hk => by
    rw [valK] at hk
    exact capData_kind (T := T) (by simpa only [Link.capData] using h) hk
  | .SetType A, _, h => by
    rcases valK_set L.τ (L.ds R) A with h' | ⟨_, _, h'⟩ <;> rw [h'] at h <;> cases h
  | .MapType A B, _, h => by
    rcases valK_map L.τ (L.ds R) A B with h' | ⟨_, _, _, _, h'⟩ <;> rw [h'] at h <;> cases h
  | .BVType _ _, _, h | .TypeParameter _, _, h => by
    simp only [valK] at h
    split at h <;> simp at h
  | .IntegerType, _, h | .BooleanType, _, h | .UnitType, _, h | .CharType, _, h
  | .RealType, _, h | .StringType, _, h | .FPType _ _, _, h
  | .RoundingModeType, _, h | .TupleType _, _, h
  | .BagType _, _, h | .FunctionType _ _, _, h | .PropType, _, h
  | .PiType _ _, _, h | .SigmaType _ _, _, h => by simp [valK] at h

/-- The kind of a type is plain, where the lowering keeps the equality of its values. -/
theorem kindOfTy_plain_of_eqKind {E : Id → Bool} {τ : List (Id × Id)} {ds : Insts} :
    ∀ {T : Ty}, eqKind E (valK τ ds T) = true → (kindOfTy T).plain = true
  | .RefinementType _ T _, h => by
    rw [valK] at h; rw [kindOfTy]; exact kindOfTy_plain_of_eqKind h
  | .IntegerType, _ | .BooleanType, _ | .RealType, _ | .ADTType _ _, _ => rfl
  | .StringType, _ | .TypeParameter _, _ | .TupleType _, _ | .SetType _, _
  | .BagType _, _ | .MapType _ _, _ | .FunctionType _ _, _ | .PropType, _
  | .PiType _ _, _ | .SigmaType _ _, _ => rfl
  | .BVType s _, h => by
    cases s with
    | true => simp [valK, eqKind] at h
    | false => rfl
  | .UnitType, h | .CharType, h | .FPType _ _, h | .RoundingModeType, h => by
    simp [valK, eqKind] at h

/-- The types of the variables that lambdas capture, of kinds whose equality the lowering keeps:
none is of functions, sets, maps, tuples or type parameters, and the query has its variables
without conversions. -/
theorem eqKind_ty {E : Id → Bool} {T : Ty} (hk : eqKind E (valK L.τ (L.ds R) T) = true)
    (hd : L.capData R T = true) (y : Id) :
    isFunArrow T = false ∧ isArrow T = false ∧ (∀ Ts, T ≠ .TupleType Ts) ∧
      smKind L.τ (L.ds R) T = none ∧ wrapTy L.τ T = none ∧
      (L.ctxD R y T).1 = .Variable y ∧ (L.ctxD R y T).2.plain = true := by
  cases T with
  | BVType s w =>
    cases s with
    | true => simp [valK, eqKind] at hk
    | false => simp [isFunArrow, isArrow, smKind, wrapTy, Link.ctxD, ctxOf, isSignedTy, varKindOfTy,
        LK.plain]
  | ADTType s Us =>
    have hr : (L.ds R).rich s Us = false := by
      by_contra h
      have h1 := richAt_rich (Bool.eq_true_of_not_eq_false h)
      simp only [Link.capData, Bool.and_eq_true] at hd
      simpa [h1] using dataKind_notRich hd.1
    refine ⟨rfl, rfl, by simp, by simp [smKind, hr], rfl, ?_⟩
    unfold Link.ctxD
    dsimp only
    split <;> exact ⟨rfl, rfl⟩
  | RefinementType x B p =>
    have h0 : (ctxOf y (.RefinementType x B p)).1 = .Variable y ∧
        (ctxOf y (.RefinementType x B p)).2.plain = true :=
      ⟨rfl, kindOfTy_plain_of_eqKind (T := B) hk⟩
    refine ⟨rfl, rfl, by simp, rfl, rfl, ?_⟩
    unfold Link.ctxD
    dsimp only
    split
    · split
      · exact ⟨rfl, rfl⟩
      · exact h0
    · exact h0
  | StringType | IntegerType | BooleanType | RealType =>
    exact ⟨rfl, rfl, by simp, rfl, rfl, rfl, rfl⟩
  | SetType A => rw [eqKind_set] at hk; cases hk
  | MapType A B => rw [eqKind_map] at hk; cases hk
  | _ =>
    simp only [valK] at hk
    revert hk
    repeat' split
    all_goals simp [eqKind]

theorem eqKind_plain {E : Id → Bool} {k : LK} (h : eqKind E k = true) : k.plain = true := by
  cases k <;> first | rfl | cases h

theorem lamK_of {E : Id → Bool} {k : LK} (h : eqKind E k = true) : lamK E k = true := by
  cases k <;> first | exact h | cases h

/-- A value of a datatype of a variable that a lambda captures is lowered at the kind of the datatype
to what it is up to the names of the constructors: it has no function values in it. -/
theorem vk_capData {Cd : Id → Value → Prop} (hCd : ∀ g v, Cd g v → ∃ ps b e, v = .ClosureV ps b e)
    {T : Ty} {v v' : Value} {C : Codes} {CT : DCodes} (hd : L.capData R T = true)
    (hh : Has (L.sig R).kinds Cd (valK L.τ (L.ds R) T) v) (h : VR (L.sig R).cmap C v v') :
    ∀ s, valK L.τ (L.ds R) T = .data s → VK (L.sig R).cmap C (.data s) v v' CT := by
  intro s hs
  rw [hs] at hh
  exact vk_of_vr_df (sig_plain L R) hCd (dataKind_notRich (capData_kind hd hs)) h hh
    (.noClo (dataKind_noClo (capData_kind hd hs) hh))

/-- The kind of a variable of the type `T` in the context is that of its values, for the datatypes
that lambdas capture. -/
theorem ctxD_capData {T : Ty} {s : Id} (hd : L.capData R T = true)
    (hk : valK L.τ (L.ds R) T = .data s) (y : Id) : (L.ctxD R y T).2 = .data s := by
  have hb : ∀ {T : Ty}, L.capData R T = true → valK L.τ (L.ds R) T = .data s →
      ∃ s0 Us, baseTy T = .ADTType s0 Us ∧ s = L.nm s0 (erase_all Us) ∧ L.dataKind R s = true ∧
        L.instIs R s s0 Us = true := by
    intro T
    induction T using baseTy.induct with
    | case1 x U p ih =>
      intro h1 h2
      rw [valK] at h2
      exact ih (by simpa only [Link.capData] using h1) h2
    | case2 T hT =>
      intro h1 h2
      cases T with
      | ADTType s0 Us =>
        simp only [Link.capData, Bool.and_eq_true] at h1
        rw [valK] at h2
        cases h2
        exact ⟨_, _, rfl, rfl, h1.1, h1.2⟩
      | RefinementType x B p => exact absurd rfl (hT x B p)
      | SetType A => rcases valK_set L.τ (L.ds R) A with h' | ⟨_, _, h'⟩ <;> rw [h'] at h2 <;> cases h2
      | MapType A B =>
        rcases valK_map L.τ (L.ds R) A B with h' | ⟨_, _, _, _, h'⟩ <;> rw [h'] at h2 <;> cases h2
      | _ =>
        simp only [valK] at h2
        revert h2
        repeat' split
        all_goals simp
  obtain ⟨s0, Us, h1, rfl, h2, h3⟩ := hb hd hk
  unfold Link.ctxD
  cases T with
  | ADTType s1 Us1 =>
    cases h1
    simp [h2, h3]
  | RefinementType x B p =>
    rw [baseTy] at h1
    simp [h1, h2, h3]
  | _ => cases h1

/-- A value of the kind of a variable that a lambda captures relates to its lowering at this kind. -/
theorem vk_cap {E : Id → Bool} {Cd : Id → Value → Prop} {T : Ty} {v v' : Value}
    {C : Codes} {CT : DCodes} (hk : eqKind E (valK L.τ (L.ds R) T) = true)
    (hh : Has (L.sig R).kinds Cd (valK L.τ (L.ds R) T) v)
    (hs : ∀ s, valK L.τ (L.ds R) T = .data s → VK (L.sig R).cmap C (.data s) v v' CT)
    (h : VK (L.sig R).cmap C .any v v' CT) :
    VK (L.sig R).cmap C (valK L.τ (L.ds R) T) v v' CT := by
  by_cases hs' : ∃ s, valK L.τ (L.ds R) T = .data s
  · obtain ⟨s, hs'⟩ := hs'
    rw [hs']
    exact hs s hs'
  · have hp : (valK L.τ (L.ds R) T).primLike = true := by
      revert hk hs'
      cases valK L.τ (L.ds R) T <;> simp [eqKind, LK.primLike]
    rw [any_prim h (has_primLike hp hh)]; exact vk_primLike hp hh
end CapKinds

/-- Whether the rules about lambdas know the value of the variable `x` that a lambda of the link
captures: a function value, or a value of a type whose equality the lowering keeps. -/
def Link.capOk (L : Link) (R : InputRead) (x : Id) : Bool :=
  match L.ψ.lookup x with
  | some _ => true
  | none => eqKind (L.sig R).injSorts (valK L.τ (L.ds R) (L.ltTy x)) && L.capData R (L.ltTy x)

/-- The code of the closures of the lambda of `ps` and `b` of the link, which `h` applies, whose
captured variables `xs` the query passes as `ws`. -/
noncomputable def Link.lcCode (O : Oracle) (cd : Ty → Value → Int) (R : InputRead) (L : Link) (ps : List Param)
    (b : Expr) (h : Id) (xs : List Id) (ws : List Value) : Int :=
  cd (L.dTy R h) (.ClosureV ps b (.Env []
    (capEnv ps b xs (decArgs (xs.map (L.dec O cd R)) ws))))

/-- The values of the witnesses of the parameters of quantifiers, of the types that the check of the
link gives the variables of the query that witness them, are lowered as the query has them, and
only those of primitive types, tuples or function values may have no value. -/
theorem aw_values {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {L : Link} {C : Codes} {AW : List (Id × Value)} {D : List Data}
    {Rf : List Refinement} {I : Id → Option Id} {V : List (Id × Ty)}
    (hM : dataMapOk R.ctors R.sorts (L.sig R).ctors D L.μ = true)
    (hRC : RefCtors R.funs R.ctors R.sorts (L.sig R).ctors D Rf I L.μ)
    (hC : ∀ T v, ∃ B, C (cd T v) = some B ∧ B v)
    (hw : ∀ p ∈ V, ∀ T', (L.wkeys R).lookup p.1 = some T' →
      (witTyEq T' p.2 || (fieldTyOk L.μ T' p.2 && adtWitOk R L p.1) || witTupOk D T' p.2 ||
        witFnTyOk (L.wg R) T' p.2) = true)
    (hnd : ((L.wkeys R).map Prod.fst).Nodup)
    (hAWty : ∀ p ∈ AW, ∃ T, (p.1, T) ∈ L.wkeys R ∧ AWitV O R.program p.2 T)
    (hAWadt : ∀ y, adtWitOk R L y = true → ∃ v, (y, v) ∈ AW) :
    (∀ y T v, AW.lookup y = some v → (L.wkeys R).lookup y = some T → y ∈ V.map Prod.fst →
      AWitV O R.program v T ∧ VR (L.sig R).cmap C v
        (lowerT R.ctors R.sorts cd (L.sig R).ctors T v)) ∧
    ∀ y T, AW.lookup y = none → (L.wkeys R).lookup y = some T → y ∈ V.map Prod.fst →
      keptTy T = true ∨ (∃ Ts, T = .TupleType Ts) ∨ ∃ k, witFnKind (L.wg R) T = some k := by
  refine ⟨fun y T v hA hT hy => ?_, fun y T hA hT hy => ?_⟩
  · obtain ⟨T1, hT1, hwv⟩ := hAWty _ (Inox.Lowered.mem_of_lookup hA)
    have hTT := lookup_nodup hnd hT1
    simp only at hTT hwv
    rw [hT] at hTT
    cases hTT
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    exact ⟨hwv, (awit_vh hO hTW hM hRC hC hwv (hw p hp _ hT) (lowerT_low _ _ _ _ _ _)).1⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    have hc := hw p hp _ hT
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with ((hc | ⟨-, hok⟩) | hc) | hc
    · obtain ⟨h1, h2⟩ := witTyEq_eq hc
      exact .inl (h1 ▸ h2)
    · obtain ⟨v, hv⟩ := hAWadt _ hok
      obtain ⟨b, hb, -⟩ := lookup_of_mem hv
      rw [hA] at hb
      cases hb
    · obtain ⟨h1, Ts, h2, -⟩ := witTupOk_spec hc
      exact .inr (.inl ⟨Ts, h1.trans h2⟩)
    · simp only [witFnTyOk, Bool.and_eq_true, Option.isSome_iff_exists] at hc
      exact .inr (.inr hc.2)

/-- The value of the variable of the query of a variable of the input that a lambda captures, of a
kind whose equality the lowering keeps, is the lowering of the value of that of the input. -/
theorem laVal_pre_vr {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {G : Graph}
    {Pq : Program} {C : Codes} {Cd : Id → Value → Prop} {CT : DCodes} {bs bs' : List Binding}
    {AW AWg AW' : List (Id × Value)} {sk : Id → Int} {B0 : Int}
    (hl' : ∀ y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst,
      lookup_var bs' y = .Ok (queryVal O cd R r L bs AW AWg sk y))
    (hEnv : EnvOk G O Pq (L.sig R).cmap C (L.sig R).kinds Cd B0
      (L.ctx R) (Env.Env [] bs) (Env.Env [] bs') CT)
    (hρ : ∀ x y k, L.ctx R x = some (.Variable y, k) → L.pre y = some x ∧
      y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst)
    {q : Id × Id} {T : Ty} {E : Id → Bool} (hTk : R.vars.lookup q.1 = some T)
    (hek : eqKind E (valK L.τ (L.ds R) T) = true) (hcd : L.capData R T = true)
    (hψq : L.ψ.lookup q.1 = none)
    (hpq : L.pre q.2 = some q.1) {w : Value} (hw : lookup_var bs q.1 = .Ok w) :
    VK (L.sig R).cmap C .any w (laVal cd R r L bs AW' q) CT ∧
      ∀ s, valK L.τ (L.ds R) T = .data s →
        VK (L.sig R).cmap C (.data s) w (laVal cd R r L bs AW' q) CT := by
  obtain ⟨hf, -, hnt, hsm, hwr, -⟩ := eqKind_ty (L := L) (R := R) hek hcd q.2
  obtain ⟨y, hy⟩ : ∃ y, L.ρ.lookup q.1 = some y := by
    unfold Link.pre at hpq
    obtain ⟨z, hz, hz1⟩ := Option.map_eq_some_iff.mp hpq
    obtain ⟨y, hy, -⟩ := lookup_of_mem (List.mem_of_find?_eq_some hz)
    exact ⟨y, by rw [← hz1]; exact hy⟩
  obtain ⟨-, -, -, -, -, hv1, hv2⟩ := eqKind_ty (L := L) (R := R) hek hcd y
  have hctx : L.ctx R q.1 = some (.Variable y, (L.ctxD R y T).2) := by
    simp only [Link.ctx, hy, hTk, hf, hsm, hwr, Bool.false_eq_true, ite_false]
    rw [← hv1]
  obtain ⟨hpy, hym⟩ := hρ _ _ _ hctx
  obtain ⟨w', hw', -, v', hvk, hev⟩ := hEnv _ _ _ hctx
  simp only [env_vars] at hw'
  rw [hw] at hw'; cases hw'
  have hev := hev (max B0 1) (le_max_left _ _)
  simp only [fevalA, env_vars] at hev
  rw [hl' y hym] at hev
  have hval : ∀ z, L.pre z = some q.1 → queryVal O cd R r L bs AW AWg sk z =
      lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ (L.ds R) T w := by
    intro z hz
    simp only [queryVal, hz, hTk, hw, hf, Bool.false_eq_true, ite_false, tdWrap_of_ne hnt]
  have hvr : VK (L.sig R).cmap C .any w v' CT ∧ ∀ s, valK L.τ (L.ds R) T = .data s →
      VK (L.sig R).cmap C (.data s) w v' CT := ⟨vk_sub (by
    revert hv2; cases (L.ctxD R y T).2 <;> simp [LK.plain, Inox.Lowered.Sub]) hvk, fun s hs => by
      rwa [ctxD_capData hcd hs y] at hvk⟩
  rwa [← Result.Ok.inj hev, hval y hpy, ← hval _ hpq,
    queryVal_laVal_pre (AW' := AW') hψq hpq] at hvr

/-- The value `laVal` that the query passes for a variable `q.1` that a lambda captures and that is
no function value is the lowering of a value of the kind of the variable, where the variable is of
`Link.capOk`: that of a witness, or of a variable of the input, whose lowering is `hpre`. -/
theorem laVal_has {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L : Link}
    {C : Codes} {Cd : Id → Value → Prop} (hCd : ∀ g v, Cd g v → ∃ ps b e, v = .ClosureV ps b e)
    {CT : DCodes} {bs : List Binding} {AW AW' : List (Id × Value)}
    (hTW : O.TypingWF R.program)
    (hbsT : ∀ x y T, R.vars.lookup x = some T → L.pre y = some x → isArrow T = false → ∃ v,
      lookup_var bs x = .Ok v ∧ OfTy R.ctors R.sorts T v)
    (hAWv : ∀ y T v, AW.lookup y = some v → (L.wkeys R).lookup y = some T →
      y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst →
      AWitV O R.program v T ∧ VR (L.sig R).cmap C v
        (lowerT R.ctors R.sorts cd (L.sig R).ctors T v))
    (hAWd : ∀ y T, AW.lookup y = none → (L.wkeys R).lookup y = some T →
      y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst →
      keptTy T = true ∨ (∃ Ts, T = .TupleType Ts) ∨ ∃ k, witFnKind (L.wg R) T = some k)
    (hAWw : ∀ y T, (L.wkeys R).lookup y = some T → AW'.lookup y = AW.lookup y)
    {q : Id × Id} (hq : LaOk R r L q) (hcg : L.capG R q.1 = none)
    (hng : L.ωg.any (·.2 == q.2) = false) (hco : L.capOk R q.1 = true)
    (hpre : ∀ w, L.pre q.2 = some q.1 → lookup_var bs q.1 = .Ok w →
      L.capData R (L.ltTy q.1) = true →
      VK (L.sig R).cmap C .any w (laVal cd R r L bs AW' q) CT ∧
        ∀ s, valK L.τ (L.ds R) (L.ltTy q.1) = .data s →
          VK (L.sig R).cmap C (.data s) w (laVal cd R r L bs AW' q) CT) (c : Id) :
    ∃ w, (L.sig R).lamKind c q.1 = valK L.τ (L.ds R) (L.ltTy q.1) ∧
      eqKind (L.sig R).injSorts (valK L.τ (L.ds R) (L.ltTy q.1)) = true ∧
      Has (L.sig R).kinds Cd (valK L.τ (L.ds R) (L.ltTy q.1)) w ∧
      VK (L.sig R).cmap C (valK L.τ (L.ds R) (L.ltTy q.1)) w (laVal cd R r L bs AW' q) CT := by
  have hψq := Link.capG_none hcg
  rcases hq with ⟨-, -, hw1⟩ | ⟨_, _, _, h, -⟩
  swap
  · rw [hψq] at h; cases h
  simp only [Link.capOk, hψq, Bool.and_eq_true] at hco
  obtain ⟨hek, hcd⟩ := hco
  have hk : (L.sig R).lamKind c q.1 = valK L.τ (L.ds R) (L.ltTy q.1) := by
    simp only [Link.sig, hcg, Link.ltTy]
    cases L.lt.lookup q.1 <;> rfl
  generalize L.ltTy q.1 = T0 at hw1 hek hcd hk hpre ⊢
  suffices h : ∃ w, Has (L.sig R).kinds Cd (valK L.τ (L.ds R) T0) w ∧
      VK (L.sig R).cmap C .any w (laVal cd R r L bs AW' q) CT ∧
        ∀ s, valK L.τ (L.ds R) T0 = .data s →
          VK (L.sig R).cmap C (.data s) w (laVal cd R r L bs AW' q) CT by
    obtain ⟨w, h, h1, h2⟩ := h
    exact ⟨w, hk, hek, h, vk_cap hek h h2 h1⟩
  rcases hw1 with ⟨hpq, hAB⟩ | ⟨hpq, hTk, T, hTq⟩
  · rcases hAB with ⟨-, hwq, T, hTq⟩ | ⟨⟨q', hq', hqe⟩, -⟩
    swap
    · simp only [List.any_eq_false, beq_iff_eq] at hng
      exact absurd hqe (hng q' hq')
    have hm : q.2 ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map
        Prod.fst := List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hTq, rfl⟩
    have hct : L.witCodeTy R q.2 = T0 := by simp [Link.witCodeTy, hwq]
    cases hA : AW.lookup q.2 with
    | some v =>
      obtain ⟨hw, hr⟩ := hAWv _ _ _ hA hwq hm
      have hlw : laVal cd R r L bs AW' q = lowerT R.ctors R.sorts cd (L.sig R).ctors T0 v := by
        simp only [laVal, hψq, hpq, hAWw _ _ hwq, hA, hct, Option.isSome_none,
          Bool.false_eq_true, ite_false]
      suffices hh : Has (L.sig R).kinds Cd (valK L.τ (L.ds R) T0) v by
        rw [hlw]
        exact ⟨v, hh, vk_any_of_vr hr, vk_capData hCd hcd hh hr⟩
      rcases hw with hw | ⟨s, tps, E, rfl, hcl, ht, -⟩ | ⟨⟨_, _, rfl⟩ | ⟨_, _, rfl⟩, -⟩
      · have hk0 : keptTy T0 = true := by
          cases T0 <;> cases v <;> first | exact hw.1 | simp [valK, eqKind] at hek
        rw [valK_kept hk0]
        exact kept_has ((witV_kept hk0).mp hw)
      · simp only [Link.capData, Bool.and_eq_true] at hcd
        exact dataKind_has hO hTW hcd.1 hcd.2 hcl ht
      · simp [valK, eqKind] at hek
      · simp [valK, eqKind] at hek
    | none =>
      have hlw := laVal.eq_def cd R r L bs AW' q
      simp only [hψq, hpq, hAWw _ _ hwq, hA, hwq, Option.isSome_none, Bool.false_eq_true,
        ite_false] at hlw
      rcases hAWd _ _ hA hwq hm with hk0 | ⟨Ts, rfl⟩ | ⟨k, hk0⟩
      · have hw0 : WitV.WitV0 (laVal cd R r L bs AW' q) T0 := by
          rw [hlw]
          cases T0 <;>
            exact dfltW_witV0 (b := !negated (queryOf r.tuples (appIds r) r.query) q.2) hk0
        have hh : Has (L.sig R).kinds Cd (valK L.τ (L.ds R) T0) (laVal cd R r L bs AW' q) := by
          rw [valK_kept hk0]; exact kept_has hw0
        have hvr : VR (L.sig R).cmap C (laVal cd R r L bs AW' q) (laVal cd R r L bs AW' q) :=
          .prim (witV0_prim hw0)
        exact ⟨_, hh, vk_any_of_vr hvr, vk_capData hCd hcd hh hvr⟩
      · simp [valK, eqKind] at hek
      · obtain ⟨⟨_, _, rfl⟩ | ⟨_, _, rfl⟩, -⟩ := witFnKind_shape hk0 <;>
          simp [valK, eqKind] at hek
  · obtain ⟨hf, hna, -⟩ := eqKind_ty (L := L) (R := R) hek hcd q.2
    obtain ⟨w, hw, hwT⟩ := hbsT _ _ _ hTk hpq hna
    exact ⟨w, has_capKind hwT hek hcd, hpre w hpq hw hcd⟩

/-- The variables of the query that name lambdas of the link have the codes of closures of these
lambdas, or the closures that apply these codes, as `val` gives them (`Inox.Lowered.LamVar`), where
the variables that they capture are free in them, and the query has the variables that these are
read from. -/
theorem lamVar_link {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L : Link} {G : Graph}
    {Pq : Program} {bs bs' : List Binding} {AW AWg : List (Id × Value)}
    {sk : Id → Int} {B0 : Int}
    (hl' : ∀ y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst,
      lookup_var bs' y = .Ok (queryVal O cd R r L bs AW AWg sk y))
    (hEnv : EnvOk G O Pq (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B0
      (L.ctx R) (Env.Env [] bs) (Env.Env [] bs') (linkCT O cd R L))
    (hTW : O.TypingWF R.program)
    (hbsT : ∀ x y T, R.vars.lookup x = some T → L.pre y = some x → isArrow T = false → ∃ v,
      lookup_var bs x = .Ok v ∧ OfTy R.ctors R.sorts T v)
    (hρ : ∀ x y k, L.ctx R x = some (.Variable y, k) → L.pre y = some x ∧
      y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst)
    (hAWv : ∀ y T v, AW.lookup y = some v → (L.wkeys R).lookup y = some T →
      y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst →
      AWitV O R.program v T ∧ VR (L.sig R).cmap (codesT O R.program cd) v
        (lowerT R.ctors R.sorts cd (L.sig R).ctors T v))
    (hAWd : ∀ y T, AW.lookup y = none → (L.wkeys R).lookup y = some T →
      y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst →
      keptTy T = true ∨ (∃ Ts, T = .TupleType Ts) ∨ ∃ k, witFnKind (L.wg R) T = some k)
    (hAWw : ∀ y T, (L.wkeys R).lookup y = some T →
      (AW ++ AWg).lookup y = AW.lookup y)
    (hLamC : ValuesOk (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L) G O R.program)
    {c h : Id} {ps : List Param} {b : Expr} {k : LK} {val : Int → Value}
    (hlk : (L.sig R).lams c = some (ps, b, k)) (hld : L.ld.lookup c = none)
    (hcd : ∀ v, Has (L.sig R).kinds (CodeTy O R L) k v → CodeTy O R L h v)
    (hdec : ∀ i e, VK (L.sig R).cmap (codesT O R.program cd) k (.ClosureV ps b e) (val i) (linkCT O cd R L) →
      ∃ B, codesAt (linkCT O cd R L) h (codesT O R.program cd) i = some B ∧ B (.ClosureV ps b e))
    (hgr : G c = some fun ws =>
      .Ok (val (L.lcCode O cd R ps b h (((L.la.lookup c).getD []).map Prod.fst) ws)))
    (hqc : lookup_var bs' c = .Ok (val (L.lcCode O cd R ps b h (((L.la.lookup c).getD []).map Prod.fst)
      (((L.la.lookup c).getD []).map (laVal cd R r L bs (AW ++ AWg))))))
    (hwit : ∀ p ∈ (L.la.lookup c).getD [], LaOk R r L p)
    (hnd : (((L.la.lookup c).getD []).map Prod.fst).Nodup)
    (hfr : ∀ p ∈ (L.la.lookup c).getD [], occurs_free p.1 (.Lambda ps b) = true ∧
      L.ωg.any (·.2 == p.2) = false ∧ L.capOk R p.1 = true) :
    LamVar (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) ((L.sig R).lamKind c) val
      (L.lcCode O cd R ps b h (((L.la.lookup c).getD []).map Prod.fst)) bs' c ps b h
      ((L.la.lookup c).getD []) := by
  generalize has : (L.la.lookup c).getD [] = as at *
  -- the captured variables have values in the input, of which the query has the lowerings
  have hval : ∀ p ∈ as, ∃ w, lookup_var bs' p.2 = .Ok (laVal cd R r L bs (AW ++ AWg) p) ∧
      LamArgV (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L) c p.1 w
        (laVal cd R r L bs (AW ++ AWg) p) := by
    intro q hq
    rcases hwit q hq with ⟨hcg, -, hw1⟩ |
      ⟨g0, -, -, hψq, -, -, hpq, ⟨T, hT, hfT⟩, T', hTq⟩
    · have hψq := Link.capG_none hcg
      obtain ⟨hng, hco⟩ := (hfr q hq).2
      -- the query has the value of the variable, and the lowering of that of the input
      have hl : lookup_var bs' q.2 = .Ok (laVal cd R r L bs (AW ++ AWg) q) := by
        rcases hw1 with ⟨hpq, ⟨-, hwq, T, hTq⟩ | ⟨⟨q', hq', hqe⟩, -⟩⟩ | ⟨hpq, hTk, T, hTq⟩
        · rw [hl' q.2 (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hTq, rfl⟩),
            queryVal_laVal_wit hψq hpq hwq (hAWw _ _ hwq)]
        · simp only [List.any_eq_false, beq_iff_eq] at hng
          exact absurd hqe (hng q' hq')
        · rw [hl' q.2 (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hTq, rfl⟩),
            queryVal_laVal_pre (AW' := AW ++ AWg) hψq hpq]
      obtain ⟨w, hk, hek, h2, h3⟩ := laVal_has (Cd := CodeTy O R L) hO (fun _ _ h => codeTy_clo h) hTW hbsT hAWv hAWd hAWw
        (hwit q hq) hcg hng hco (fun w hpq hw hcd => by
        have hTk : R.vars.lookup q.1 = some (L.ltTy q.1) := by
          rcases hw1 with ⟨h, -⟩ | ⟨-, h, -⟩
          · rw [hpq] at h; cases h
          · exact h
        simp only [Link.capOk, hψq, Bool.and_eq_true] at hco
        exact laVal_pre_vr hl' hEnv hρ hTk hco.1 hcd hψq hpq hw) c
      exact ⟨w, hl, by rw [hk]; exact lamK_of hek, by rw [hk]; exact h2,
        by rw [hk]; exact h3⟩
    · have hl := hl' q.2 (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hTq, rfl⟩)
      obtain ⟨y, hy⟩ : ∃ y, L.ρ.lookup q.1 = some y := by
        unfold Link.pre at hpq
        obtain ⟨z, hz, hz1⟩ := Option.map_eq_some_iff.mp hpq
        obtain ⟨y, hy, -⟩ := lookup_of_mem (List.mem_of_find?_eq_some hz)
        exact ⟨y, by rw [← hz1]; exact hy⟩
      have hk : (L.sig R).lamKind c q.1 = match L.fnT.lookup g0 with
          | some n => .fn g0 n
          | none => .code g0 := by
        simp only [Link.sig, Link.capG_some hψq]
        cases L.fnT.lookup g0 <;> rfl
      have hctx : L.ctx R q.1 = some (.Variable y, (L.sig R).lamKind c q.1) := by
        rw [hk]
        simp only [Link.ctx, hy, hT, hfT, hψq, ite_true, Option.map_some]
        cases L.fnT.lookup g0 <;> rfl
      obtain ⟨hpy, hym⟩ := hρ _ _ _ hctx
      obtain ⟨w, hw, hhas, v', hvk, hev⟩ := hEnv _ _ _ hctx
      have hev := hev (max B0 1) (le_max_left _ _)
      simp only [env_vars] at hw
      have hqv : ∀ z, L.pre z = some q.1 → queryVal O cd R r L bs AW AWg sk z =
          laVal cd R r L bs (AW ++ AWg) q := by
        intro z hz
        simp only [queryVal, hz, hT, hw, hfT, ite_true, hψq, laVal, Option.isSome_some]
      have hv' : v' = laVal cd R r L bs (AW ++ AWg) q := by
        have h1 := hev
        simp only [fevalA, env_vars] at h1
        rw [hl' y hym, hqv y hpy] at h1
        exact (Result.Ok.inj h1).symm
      subst hv'
      refine ⟨w, by rw [hl, hqv _ hpq], ?_, hhas, hvk⟩
      rw [hk]
      cases L.fnT.lookup g0 <;> rfl
  have : Nonempty Value := ⟨.UnitV⟩
  choose! wf hwf using hval
  -- the closure of the captured values
  have hF2 := forall₂_of_map (P := fun p w => w = wf p) wf as fun _ _ => rfl
  have hlu : ∀ p ∈ as, lookup_var (capEnv ps b (as.map Prod.fst) (as.map wf)) p.1 =
      .Ok (wf p) := by
    intro p hp
    obtain ⟨w, rfl, hw⟩ := lookup_zipB hF2 hnd p hp
    rw [capEnv, Inox.Canon.lookup_sort_trim (hfr p hp).1]
    exact hw
  have hds : (L.sig R).lamDefs c = [] := by simp only [Link.sig, hld, Option.getD_none]
  have hcap : capture (.Env [] (capEnv ps b (as.map Prod.fst) (as.map wf))) (.Lambda ps b) =
      .Env [] (capEnv ps b (as.map Prod.fst) (as.map wf)) :=
    Inox.FMono.capture_idem (.Env [] (zipB (as.map Prod.fst) (as.map wf))) (.Lambda ps b)
  have hla : (L.sig R).lamArgs c = as := has
  obtain ⟨hhas, v', hvk, gc, hgc, hgv⟩ := hLamC.lam c ps b k ⟨_, _, hlk, .inl rfl⟩
    (.Env [] (capEnv ps b (as.map Prod.fst) (as.map wf)))
    (as.map (laVal cd R r L bs (AW ++ AWg)))
    (by rw [hla]; exact forall₂_of_map _ as fun p hp => ⟨wf p, hlu p hp, (hwf p hp).2⟩) 0 _
    (by rw [hds, Inox.Lowered.letsE, List.foldr_nil, fevalA, hcap])
  rw [hgr] at hgc
  cases hgc
  cases hgv
  obtain ⟨B, hj, hB⟩ := hdec _ _ hvk
  exact ⟨_, as.map (laVal cd R r L bs (AW ++ AWg)), B, hqc, hj, hB, hcd _ hhas,
    forall₂_of_map _ as fun p hp => ⟨_, hlu p hp, (hwf p hp).1, (hwf p hp).2.2⟩⟩

/-- The function values of the lambdas of `S` with the lets of `LSig.lamDefs` around them
(`letsFn`), in the values of the variables that they capture: the lets can be moved into the lambda,
and, whether they have values or not, the function values are of the kind of the lambda, and the graph
of the constant of the lambda gives their lowerings. -/
def LiftOk (CT : DCodes) (S : LSig) (C : Codes) (Cd : Id → Value → Prop) (G : Graph) (O : Oracle)
    (Ps : Program) : Prop :=
  ∀ c ps b k, S.lams c = some (ps, b, k) → letsIn ps (S.lamDefs c) = true ∧
    ∀ vs ws, List.Forall₂ (fun p v => ∃ w, lookup_var vs p.1 = .Ok w ∧
        LamArgV CT S C Cd c p.1 w v) (S.lamArgs c) ws →
    Has S.kinds Cd k (letsFn O Ps (S.lamDefs c) ps b vs) ∧
      ∃ v', VK S.cmap C k (letsFn O Ps (S.lamDefs c) ps b vs) v' CT ∧
        ∃ gc, G c = some gc ∧ gc ws = .Ok v'

/-- What the link theorem gives of the lambdas of the link: the link `L` is `L0` with or without
its refinements of results, at some values `inBs` of the input, the lowering of the expressions of
the input by `L` is right in the graph `G` (`Inox.Lowered.LinkSim`), the variables of the query that
stand for those of the input have the values that these are lowered to, and the variables of the query that name lambdas of `Link.lc`
have the codes of closures of these (`Inox.Lowered.LamVar`), and those that name lambdas of
`Link.lm` the closures that apply such codes, at the values `vs` of the variables of the query. -/
structure LamsLinked (O : Oracle) (R : InputRead) (r : TermSteps) (L0 L : Link) (G : Graph)
    (vs : List Value) : Prop where
  link : ∃ Bs, L = Link.withInBs { L0 with ur := [] } Bs ∨ L = (L0.withRefs R r).withInBs Bs
  sim : LinkSim G O (linkProgram R r L0) R.program (L.sig R) (codesT O R.program (linkCd O R.program))
    (CodeTy O R L) (linkCT O (linkCd O R.program) R L)
  lifts : LiftOk (linkCT O (linkCd O R.program) R L) (L.sig R) (codesT O R.program (linkCd O R.program))
    (CodeTy O R L) G O R.program
  env : ∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
    ∃ bsI B0, EnvOk G O (linkProgram R r L0) (L.sig R).cmap (codesT O R.program (linkCd O R.program)) (L.sig R).kinds
      (CodeTy O R L) B0 (L.ctx R) (.Env [] bsI) (.Env [] bs) (linkCT O (linkCd O R.program) R L)
  vars : ∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
    ∀ c ps b h, L.lc.lookup c = some (ps, b, h) →
      (∀ p ∈ (L.la.lookup c).getD [], occurs_free p.1 (.Lambda ps b) = true ∧
        L.ωg.any (·.2 == p.2) = false ∧ L.capOk R p.1 = true) →
      LamVar (L.sig R) (codesT O R.program (linkCd O R.program)) (CodeTy O R L) (linkCT O (linkCd O R.program) R L) ((L.sig R).lamKind c)
        .IntV (L.lcCode O (linkCd O R.program) R ps b h (((L.la.lookup c).getD []).map Prod.fst)) bs c ps b h
        ((L.la.lookup c).getD [])
  varsFn : ∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
    ∀ c ps b h, L.lm.lookup c = some (ps, b, h) →
      (∀ p ∈ (L.la.lookup c).getD [], occurs_free p.1 (.Lambda ps b) = true ∧
        L.ωg.any (·.2 == p.2) = false ∧ L.capOk R p.1 = true) →
      LamVar (L.sig R) (codesT O R.program (linkCd O R.program)) (CodeTy O R L) (linkCT O (linkCd O R.program) R L) ((L.sig R).lamKind c)
        (mkClo h (Inox.Lowered.fnParams ps.length))
        (L.lcCode O (linkCd O R.program) R ps b h (((L.la.lookup c).getD []).map Prod.fst)) bs c ps b h
        ((L.la.lookup c).getD [])

/-- What a solution of the input gives of the query, without the facts that the check doesn't
cover: the
graph `G` is that of a link `L` that `linkCheckAt` accepts, and at the values `bs` of the
variables of the query, the base clauses hold whatever the values of `cxVars` (`SkolemsFree`). -/
def LinkModelBase (O : Oracle) (R : InputRead) (r : TermSteps) (L0 : Link) (G : Graph)
    (vs : List Value) : Prop :=
  (∀ e ∈ r.equations, G (sigOf e).name = none) ∧
  FreeOk G O (linkProgram R r L0) (dataOf r) (sigsR r) (freeSigs r) ∧
  RrOk G O (linkProgram R r L0) (dataOf r) (sigsR r) (resultRefsOf R r L0) ∧
  (∀ env, GuardsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) env L0.guardSyms) ∧
  ((resultRefsOf R r L0 ≠ [] ∨ ([] : List Equation) ≠ []) → NoApp (sigsR r)) ∧
  (L0.fnT.isEmpty = true → List.Forall₂ (fun v T => O.DetC QEquiv.SQ (.has_type
      (linkProgram R r L0) (Env.Env [] []) v T) true) vs
      ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd)) ∧
  (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
    RaOk G O (linkProgram R r L0) (dataOf r) (sigsR r) (Env.Env [] bs) (appRefsOf R r L0)) ∧
  (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → witFlag R r L0 = true →
    WitsV G O (linkProgram R r L0) (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) ∧
  (∃ L, linkCheckAt R r L = true ∧
    G = appGraph (linkCd O R.program) O R L (codesT O R.program (linkCd O R.program)) (dataOf r) ∧
    Inox.Rules.TysGraph G (dataOf r) O R.program (L0.sig R).cmap
      (L0.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L0.tys ∧
    LinkTruth O R r L0 G ∧
    (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
      Inox.TypedTerms.QueryTyped (dataOf r) O R.program (L0.sig R).cmap
        (codesT O R.program (linkCd O R.program))
        (linkCT O (linkCd O R.program) R L0) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs)
        (Inox.TypedTerms.qVars R L0 (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
        R.query) ∧
    LamsLinked O R r L0 L G vs) ∧
  (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
    SkolemsFree G O (linkProgram R r L0) R r L0 bs) ∧
  SolutionQ G O (linkProgram R r L0) (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
    (queryOf r.tuples (appIds r) r.query) vs

/-! ## Witnesses with failures at the link

The query reads two function variables of the input as closures `mkClo h ps j` of the codes `j` of
their values, which the function `h` of the graph applies by the function value of the code, and
variables of the input at which these differ (`Link.dw`, `WitFIn`) as the lowerings of their values.
At the kinds of the parameters and at results of a kind whose equality the lowering keeps
(`witFOk`), the closures differ there as `WitVF` asks (`witF_apps`). -/

/-- The graph of the link answers the applications of the function values that the function `h` is
called for exactly where these have values. -/
theorem appsBoth_link {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) (hCC : ClassCd O R.program cd) {r : TermSteps} {L : Link}
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.μ = true)
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (hψr : ∀ p ∈ L.ψr, rappCheck R r L p.1 p.2 = true)
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true) (hwa : ∀ p ∈ L.wa, waCheck R r L p = true)
    (hK : ∀ c tps d tps' c', (L.sig R).ctors c tps = some c' →
      (L.sig R).ctors d tps' = some c' → c = d)
    (hDE : DataFo L.τ (L.ds R) (L.sig R).kinds)
    {h : Id} {ks : List LK} {k : LK} (hk : (L.sig R).apps h = some (ks, k)) :
    AppsBoth (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (L.sig R).cmap (L.sig R).kinds
      (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) h ks k := by
  intro w hw j B hj hb xs xs' hxs hvr
  obtain ⟨gg, hgg, -, hex⟩ := app_link_ex hO hCC hTW hψ hψr hgt hwa hK hk hw hj hb hxs hvr
  refine ⟨gg, hgg, hex.1, fun n v hv => ?_⟩
  obtain ⟨hv1, v', hv', gg', hgg', hq'⟩ :=
    app_link_sem hO hTW hCC rfl hdm hψ hψr hgt hwa hK hDE h ks k hk w hw j B hj hb xs xs' hxs hvr n v hv
  rw [hgg] at hgg'
  cases hgg'
  exact ⟨hv1, v', hv', hq'⟩

/-- The values of the variables of `witArgsOk` are of the kinds `ks`, and those of the variables of
the query are their lowerings. -/
theorem witArgsOk_spec {R : InputRead} {L : Link} {G : Graph} {O : Oracle} {P : Program}
    {K : CMap} {C : Codes} {T : Id → List Ty → Option (Id × List LK)}
    {Cd : Id → Value → Prop} {CT : DCodes} {bs bs' : List Binding}
    (hEnv : EnvOk G O P K C T Cd 0 (L.ctx R) (Env.Env [] bs) (Env.Env [] bs') CT) :
    ∀ {ks : List LK} {ys : List Id} {xs : List Value}, witArgsOk (L.ctx R) ks ys = true →
      List.Forall₂ (fun y x => lookup_var bs y = .Ok x) ys xs →
      ∃ xs', List.Forall₂ (fun y x => lookup_var bs' y = .Ok x) ys xs' ∧ xs'.length = ks.length ∧
        Has T Cd (.tuple ks) (.TupleV xs) ∧ VKs K C ks xs xs' CT
  | [], [], _, _, h => by cases h; exact ⟨[], .nil, rfl, .tupleNil, by simp [VKs]⟩
  | k :: ks, y :: ys, _, hc, h => by
    cases h with
    | @cons _ x _ xs hx hxs =>
    simp only [witArgsOk, Bool.and_eq_true] at hc
    obtain ⟨hc1, hc2⟩ := hc
    obtain ⟨xs', h1, h2, h3, h4⟩ := witArgsOk_spec hEnv hc2 hxs
    split at hc1
    · next y' k' hy =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc1
      obtain ⟨rfl, hs⟩ := hc1
      obtain ⟨v, hv, hk, v', hvk, hf⟩ := hEnv _ _ _ hy
      simp only [env_vars] at hv
      rw [hx] at hv
      cases hv
      have hf0 := hf 0 (le_refl _)
      simp only [fevalA, env_vars] at hf0
      exact ⟨v' :: xs', .cons hf0 h1, by simp [h2], .tupleCons (has_sub hs hk) h3, by
        simp only [VKs]; exact ⟨vk_sub hs hvk, h4⟩⟩
    · cases hc1
  | [], _ :: _, _, hc, _ | _ :: _, [], _, hc, _ => by simp [witArgsOk] at hc

/-- The query reads, at the values `bs'` of its variables, the expressions of function values that
the link lowers to variables (`sideLow`) at the values `bs` of the variables of the input: each such
variable is the lowering of the value of its expression, a closure of the parameters `fnParams`, with
the code of this value (`sideCode`). -/
def SideRead (cd : Ty → Value → Int) (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link)
    (bs bs' : List Binding) : Prop :=
  (∀ {e : Expr} {y h : Id} {n : Nat},
    lowersCheck (L.sig R) 1000 (L.ctx R) e (lamSub L (.Variable y)) (.fn h n) = true →
    sideCode R L h n e y = true →
    fnVarOk R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) y = true →
    ∀ (fuel : Int) v, feval noGraph O R.program fuel (.Env [] bs) e = .Ok v →
      ∃ v', lookup_var bs' y = .Ok v' ∧ Has (L.sig R).kinds (CodeTy O R L) (.fn h n) v ∧
        VK (L.sig R).cmap (codesT O R.program cd) (.fn h n) v v' (linkCT O cd R L) ∧
        (L.qfTy (erase (L.dTy R h)) = true → ∃ ps, v' = mkClo h ps (cd (L.dTy R h) v))) ∧
  ∀ {y : Id} {v : Value},
    fnVarOk R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) y = true →
    lookup_var bs' y = .Ok v → ∀ h ps j, v = mkClo h ps j → ps = fnParams ps.length

/-- The lowerings of the variables that a lambda captures have the values that stand for theirs. -/
theorem capArgs_eval {S : LSig} {G : Graph} {O : Oracle} {P : Program} {C : Codes}
    {Cd : Id → Value → Prop} {CT : DCodes} {Γ : Id → Option (Expr × LK)} {bs bs' : List Binding}
    (hEnv : EnvOk G O P S.cmap C S.kinds Cd 0 Γ (Env.Env [] bs) (Env.Env [] bs') CT) {c : Id} :
    ∀ {l : List (Id × Id)} {as : List Expr}, List.Forall₂ (CapArg S c Γ) l as →
      ∃ vs, List.Forall₂ (fun p v => ∃ w, lookup_var (env_vars (Env.Env [] bs)) p.1 = .Ok w ∧
          Inox.Lowered.LamArgV CT S C Cd c p.1 w v) l vs ∧
        ∀ f : Int, 0 ≤ f → feval_list G O P f (Env.Env [] bs') as = .Ok vs
  | [], [], .nil => ⟨[], .nil, fun f _ => by simp [feval_listA]⟩
  | p :: l, a :: as, .cons ⟨hK, hk⟩ hr => by
    obtain ⟨vs, h1, h2⟩ := capArgs_eval hEnv hr
    obtain ⟨w, hw, hH, w', hv, he⟩ := hEnv _ _ _ hk
    refine ⟨w' :: vs, .cons ⟨w, hw, hK, hH, hv⟩ h1, fun f hfB => ?_⟩
    simp only [feval_listA, he f hfB, h2 f hfB]

/-- The closure that a function value of the dispatcher `h` is lowered to, of the parameters
`fnParams`, has the code of the function value at the type of `h`: where an integer that is no code
stands for a function value of this type too, this is so of a closure with the code of the value. -/
theorem vk_fn_code {O : Oracle} {R : InputRead} {L : Link} (hCC : ClassCd O R.program cd) {h : Id}
    {n : Nat} {v v' : Value} (hc : ∃ ps b e, v = .ClosureV ps b e)
    (hv : VK (L.sig R).cmap (codesT O R.program cd) (.fn h n) v v' (linkCT O cd R L))
    (hq : L.qfTy (erase (L.dTy R h)) = true → ∃ ps, v' = mkClo h ps (cd (L.dTy R h) v))
    (hp : ∀ h ps j, v' = mkClo h ps j → ps = fnParams ps.length) :
    v' = mkClo h (fnParams n) (cd (L.dTy R h) v) := by
  obtain ⟨ps, b, e, rfl⟩ := hc
  obtain ⟨j, qs, B, hj, hB, rfl, -, hl⟩ := vk_fn_inv hv
  have hqs := hp h qs j rfl
  rw [Inox.Simplified.param_ids_length] at hl
  rw [hl] at hqs
  have hct := (codesAt_inv hj hB).2
  simp only [linkCT, decide_eq_true_eq] at hct
  have he : j = cd (L.dTy R h) (.ClosureV ps b e) := by
    rcases hct with ⟨T, hT, rfl⟩ | ⟨hqf, -⟩
    · obtain ⟨-, c, hcd, -⟩ := hCC
      rw [hcd]
      simp only [hT]
    · obtain ⟨ps', he⟩ := hq hqf
      exact mkClo_inj he
  rw [hqs, he]

/-- A witness of `witFOk` is one at the values that the link gives the variables of the query,
where those of the input are where the expressions of `Link.dw` differ. -/
theorem witFOk_sound {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) (hCC : ClassCd O R.program cd) {r : TermSteps} {L : Link}
    {Pq : Program} (hD : DataOk (dataOf r)) (hF : FoData (dataOf r)) (hPD : ProgData (dataOf r) Pq)
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).cmap (dataOf r) L.μ = true)
    (hrm : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kd = true)
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (hψr : ∀ p ∈ L.ψr, rappCheck R r L p.1 p.2 = true)
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true) (hwa : ∀ p ∈ L.wa, waCheck R r L p = true)
    (hC : Ctors R.program Pq (L.sig R)) {bs bs' : List Binding}
    (hEnv : EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq (L.sig R).cmap (codesT O R.program cd)
      (L.sig R).kinds (CodeTy O R L) 0 (L.ctx R) (Env.Env [] bs) (Env.Env [] bs') (linkCT O cd R L))
    (hdw : ∀ p ∈ L.dw, DiffAt O R.program R.total bs p)
    (hcd : ∀ {T : Ty} {a b : Value}, CSame O R.program (erase T) a b → cd T a = cd T b)
    (hS : SideRead cd O R r L bs bs') {w : WitF} (h : witFOk R r L w = true) :
    ∃ ca cb cs, lookup_var bs' w.2.2.1.1 = .Ok ca ∧ lookup_var bs' w.2.2.2.1.1 = .Ok cb ∧
      List.Forall₂ (fun q c => lookup_var bs' q.1 = .Ok c) w.2.2.2.2 cs ∧
      (trV (dataOf r) ca ≠ trV (dataOf r) cb →
        ((Fails (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq ca cs ∧
          ¬Fails (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq cb cs) ∨
        (¬Fails (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq ca cs ∧
          Fails (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq cb cs) ∨
        ∃ n x m y, fapply (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq n ca cs = .Ok x ∧
          fapply (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq m cb cs = .Ok y ∧
          trV (dataOf r) x ≠ trV (dataOf r) y) ∧
        (R.total = true → ∃ n x m y,
          fapply (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq n ca cs = .Ok x ∧
          fapply (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq m cb cs = .Ok y ∧
          trV (dataOf r) x ≠ trV (dataOf r) y)) := by
  unfold witFOk at h
  dsimp only at h
  split at h
  rotate_left
  · cases h
  next g hg =>
  split at h
  rotate_left
  · cases h
  next ks k Ts U ha hT =>
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, sideLow] at h
  obtain ⟨⟨⟨⟨hE, hU⟩, hr⟩, hargs⟩, ⟨f1, f2, ys, Tw⟩, hm, ⟨⟨hys, hTw⟩, ⟨hy1, hc1⟩, hl1⟩, ⟨hy2, hc2⟩, hl2⟩ := h
  simp only at hys hTw hl1 hl2 hc1 hc2
  subst hys
  obtain ⟨fl, fv, gv, xs, hf, hg, hxs, hd⟩ := hdw _ hm
  simp only at hf hg hxs
  -- the two function values and their closures, and the arguments
  obtain ⟨fv', hfl', hfk, hfv, hfq⟩ := hS.1 hl1 hc1 hy1 fl fv hf
  obtain ⟨gv', hgl', hgk, hgv, hgq⟩ := hS.1 hl2 hc2 hy2 fl gv hg
  have hclo : ∀ {v : Value}, Has (L.sig R).kinds (CodeTy O R L) (.fn g ks.length) v →
      ∃ ps b e, v = .ClosureV ps b e := by
    intro v hk
    cases hk with
    | fn hc => obtain ⟨T, -, hP, -⟩ := hc; exact funPlain_closure hP
  have hfc := hclo hfk
  have hgc := hclo hgk
  obtain ⟨xs', hxs', hlen, hxk, hxv⟩ := witArgsOk_spec hEnv hargs hxs
  -- the values that the graph answers are of the type of the results of the query
  have hret : ∀ {h : Id} {Ts : List Ty} {U : Ty}, L.appTy R h = some (.FunctionType Ts U) →
      resOk (dataOf r) L.μ L.τ L.τs (L.ds R) R.fo U w.2.1.ret = true → ∀ gg vs v,
      appGraph cd O R L (codesT O R.program cd) (dataOf r) h = some gg → gg vs = .Ok v →
      HasV (dataOf r) v w.2.1.ret := by
    intro h Ts U hT hr gg vs v hg hv
    simp only [appGraph, hT, fnRes_resOk hr, wrapF, Option.some.injEq] at hg
    subst hg
    exact appFun_ty hdm hF (dataHasV_link hdm hF hrm) hr vs v hv
  refine ⟨fv', gv', xs', hfl', hgl', List.forall₂_map_left_iff.mp hxs', fun hne => ?_⟩
  -- function values of one class have one code, so that their closures are equal
  replace hd := hd.resolve_right fun hc => hne <| by
    have he : cd (L.dTy R g) fv = cd (L.dTy R g) gv := hcd <| by
      rw [Link.dTy, hT, Option.getD_some, ← Inox.Lowered.tyEq_eq _ _ _ hTw]
      exact hc
    rw [vk_fn_code hCC hfc hfv hfq (hS.2 hy1 hfl'), vk_fn_code hCC hgc hgv hgq (hS.2 hy2 hgl'), he]
  have hA := appsBoth_link hO hTW hCC hdm hψ hψr hgt hwa hC.ctorInj (dataFo_link L R) ha
  exact witF_apps hO hD hPD hA hA (eqK_link hO hC _ hE)
      (eqTy_of_check hD hU) (hret hT hr) (hret hT hr) rfl rfl hfc hgc hfk hgk hfv hgv
      hlen hxk hxv hd

/-- The sorts of `clSorts` are kept only where no sort of the input has an equality of its own. -/
theorem link_clSrc {L : Link} {R : InputRead} {s : Id} (hs : (L.sig R).clSorts s = true) :
    R.sorts.all (fun | .Sort _ _ _ eq => eq.isNone) = true := by
  have e2 : (L.sig R).clSorts = fun s => (L.eqList R).contains s || (L.clList R).contains s := rfl
  rw [e2] at hs
  rcases Bool.or_eq_true_iff.mp hs with hs | hs
  · exact (keptList_spec (chk := elK) hs).1
  · exact (keptList_spec
      (chk := fun F => clK (L.eqList R).contains fun s => (L.eqList R).contains s || F s) hs).1

/-- The fields of the datatypes of `eqSorts` are of kinds of `elK`. -/
theorem link_eqKinds {L : Link} {R : InputRead} {c s : Id} {tps : List Ty} {ks : List LK}
    (hk : (L.sig R).kinds c tps = some (s, ks)) (hs : (L.sig R).eqSorts s = true) :
    elKs (L.sig R).eqSorts ks = true := by
  have e1 : (L.sig R).eqSorts = (L.eqList R).contains := rfl
  rw [e1] at hs ⊢
  rw [elKs_eq_all]
  exact kinds_all hk hs (keptList_spec (chk := elK) hs).2

/-- The checks of the link on constructors and fields are sound for the program of the query. -/
private theorem ctors_link {R : InputRead} {r : TermSteps} {L L0 : Link}
    (hLrefs : L0.refinements R = L.refinements R)
    (hctors : ∀ p ∈ L.κ, (match L.κ.lookup p.1 with
      | some c' => ctorCheck (L.sig R) R.ctors R.sorts
          ((dataOf r).flatMap (ctorsOfDataR (L.refinements R)))
          ((dataOf r).map fun d => .Sort d.name [] none none) p.1.2 p.1.1 c'
      | none => true) = true)
    (hκ : ∀ p ∈ L.κ, ∀ q ∈ L.κ,
      ((!(L.κ.lookup p.1 == L.κ.lookup q.1) || p.1.1 == q.1.1) &&
        (p.1.1 != q.1.1 || ctorsApart (dataOf r) (L.κ.lookup p.1) (L.κ.lookup q.1))) = true)
    (hσ : ∀ p ∈ L.σ, ∀ q ∈ L.σ,
      (!(p.1.1 == q.1.1 && (L.sig R).fields p.1.1 p.1.2 == (L.sig R).fields p.1.1 q.1.2) ||
        p.1.2 == q.1.2) = true)
    (hfk : ∀ p ∈ L.κ, (match lookup_ctor R.ctors p.1.1 with
      | .Ok (.Constructor _ _ fs) =>
        (L.instFields R p.1.2 fs).all
          (fieldKindOk ((L.sig R).fieldKinds p.1.2) (L.fieldKind R p.1.2))
      | _ => true) = true)
    (htdc : ∀ t ∈ L.td, tdCtorCheck ((dataOf r).flatMap (ctorsOfDataR (L.refinements R)))
      ((dataOf r).map fun d => .Sort d.name [] none none) t.2.1 t.2.2 = true) :
    Ctors R.program (linkProgram R r L0) (L.sig R) := by
  have nosrc : ∀ {c}, R.sorts.all (fun | .Sort _ _ _ eq => eq.isNone) = true →
      sort_equality R.program c = none := fun {c} h => by
    simp only [sort_equality, InputRead.program]
    split
    · split
      · next h2 => simpa using List.all_eq_true.mp h _ (Inox.Simplified.lookup_sort_mem h2)
      · rfl
    · rfl
  refine
    { ctor := fun c θ c' hc => ?_, ctorInj := fun c θ d θ' c' hc hd => ?_,
      ctor1 := fun c c' hc θ => ?_, fieldInj := fun i f g f' hf hg => ?_,
      field1 := fun f f' hf i => ?_, targs := fun c s θ ks hk => ?_,
      kinds := fun c s θ ks hk => ?_, inv := fun c p fs B hv => ?_,
      noEq := sortEq_programWithR _ _ _ _, elFields := fun c s θ ks hk hs => link_eqKinds hk hs,
      eqSrc := fun c s θ ks hk hs => nosrc (link_clSrc ((link_clKinds L R).2.1 _ hs)),
      eqCl := (link_clKinds L R).2.1, clFields := (link_clKinds L R).2.2,
      clSrc := fun c s θ ks hk hs => nosrc (link_clSrc hs),
      partialP := fun _ => by simp [linkProgram, programWithR, partialFns],
      totalP := fun h => by simp [Link.sig] at h; simp [InputRead.program, partialFns, h],
      noInv := fun hp c θ c' hc hi => ?_, tctor := fun c fs h => ?_ }
  · have hc0 := hc
    simp only [Link.sig, Link.ctorAt] at hc0
    split at hc0
    swap
    · cases hc0
    next c0 s fs h1 =>
    obtain ⟨_, _, _, he⟩ := lookup_ctor_mem h1
    cases he
    have hk := hctors ((c, L.nm s θ), c') (mem_of_lookupB hc0)
    simp only [hc0] at hk
    unfold ctorCheck at hk
    rw [h1] at hk
    split at hk
    · next c0 s fs c1 s' fs' h1' h2 =>
      cases h1'
      simp only [Bool.and_eq_true, beq_iff_eq] at hk
      obtain ⟨⟨⟨-, rfl⟩, hs'⟩, hfs⟩ := hk
      rw [← hLrefs] at h2
      refine ⟨L.nm s θ, fs, fs', ⟨s, h1⟩, ctorOf_of h2 hs'.1, fieldsOk_of hfs, fun s'' ks hks => ?_⟩
      obtain ⟨fs2, h1', hnm, -⟩ := link_kinds_inv hks
      rw [h1] at h1'
      simp only [Result.Ok.injEq, Constructor.Constructor.injEq, true_and] at h1'
      rw [h1'.1, hnm]
    · cases hk
  · simp only [Link.sig, Link.ctorAt] at hc hd
    split at hc
    swap
    · cases hc
    split at hd
    swap
    · cases hd
    have hk := (Bool.and_eq_true_iff.mp (hκ _ (mem_of_lookupB hc) _ (mem_of_lookupB hd))).1
    simpa [hc, hd] using hk
  · simp only [Link.sig] at hc
    split at hc
    · next h1 =>
      split at hc
      · next h2 => simp only [Link.sig, Link.ctorAt, h1, nm_oneInst h2]; exact hc
      · cases hc
    · cases hc
  · have hf0 : L.σ.lookup (i, f) = some f' := hf
    have hg0 : L.σ.lookup (i, g) = some f' := hg
    have hk := hσ _ (mem_of_lookupB hf0) _ (mem_of_lookupB hg0)
    simpa [Link.sig, hf0, hg0] using hk
  · simp only [Link.sig] at hf ⊢
    split at hf
    swap
    · cases hf
    split at hf
    swap
    · cases hf
    next hall =>
    cases hf
    have hall := List.all_eq_true.mp hall
    constructor
    · rcases h : L.σ.lookup (i, f) with _ | g'
      · exact .inr rfl
      · have := hall _ (mem_of_lookupB h)
        simp only [beq_self_eq_true, Bool.true_beq, beq_iff_eq, Bool.and_eq_true, bne_self_eq_false,
          Bool.false_or] at this
        refine .inl ⟨by rw [this.1], fun k hk => ?_⟩
        have hk : L.fieldKindAt R i f = some k := hk
        simpa [hk] using this.2
    · intro g h
      simpa using (Bool.and_eq_true_iff.mp (hall _ (mem_of_lookupB h))).1
  · obtain ⟨-, -, -, rfl, -⟩ := link_kinds_inv hk
    rfl
  · obtain ⟨fs, h2, hnm, rfl, rfl⟩ := link_kinds_inv hk
    obtain ⟨c', h1⟩ := link_kinds_κ hk
    have hf := hfk ((c, s), c') (mem_of_lookupB h1)
    simp only [h2] at hf
    exact ⟨fs, ⟨_, h2⟩, fieldKinds_instFields (fieldKinds_of hf)⟩
  · simp only [Link.sig] at hv
    split at hv
    · next c0 s fs0 h1 =>
      split at hv
      · next s0 tps inv eq h2 =>
        split at hv
        · next g tps' p0 _ _ B0 h3 =>
          split at hv
          · next hg =>
            subst hg
            simp only [Option.some.injEq, Prod.mk.injEq] at hv
            obtain ⟨rfl, rfl, rfl⟩ := hv
            exact ⟨_, _, _, _, _, _, c0, s, s0, tps, eq, g, tps', rfl, h1, h2, ⟨_, _, h3⟩⟩
          · cases hv
        · cases hv
      · cases hv
    · cases hv
  · simp only [Link.sig, Link.ctorAt] at hc
    split at hc
    swap
    · cases hc
    have hk := hctors _ (mem_of_lookupB hc)
    simp only [hc] at hk
    exact ctorCheck_ctorOf hk hp hi
  · simp only [Link.sig, Option.map_eq_some_iff] at h
    obtain ⟨⟨y, c1, fs1⟩, hf, hfs⟩ := h
    have hc1 := List.find?_some hf
    simp only [beq_iff_eq] at hc1 hfs
    subst hc1 hfs
    have hm := htdc _ (List.mem_of_find?_eq_some hf)
    rw [← hLrefs] at hm
    exact tdCtorCheck_sound hm

/-- Every value `v` paired with a non-function variable type `T` in `Γ` is determined by the
oracle to have type `T` in program `P` under the empty environment. -/
def NonFunTyped (O : Oracle) (P : Program) (Γ : List (Id × Ty)) (vs : List Value) : Prop :=
  List.Forall₂ (fun v T => (∀ As B, T ≠ .FunctionType As B) →
    O.DetC QEquiv.SQ (.has_type P (Env.Env [] []) v T) true) vs (Γ.map Prod.snd)

set_option maxHeartbeats 1600000 in
/-- The core of `input_link_model_base`, retaining
the full `(L0.fnT = [] ∨ ∀ As B, T ≠ .FunctionType As B)` typing conclusion from `noInput_typed`. -/
private theorem input_link_model_base_core {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) (_hRsp : O.Respects)
    (hty : Inox.Extend.LogosTyping) {r : TermSteps} (hsrc : sourceCheck r = true)
    {R : InputRead} {L0 : Link}
    (hplain : plainCheck r = true)
    (hlink : linkCheck R r L0 = true) (htyped : typedCheck R r L0 = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L0 = true) (hinst : ‹FunTyping› = mkTyping (linkHs R r L0))
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L0)) :
    ∀ vs, WitFIn O R L0 vs → InputSolution O R vs → ∃ G vs',
      (∀ e ∈ r.equations, G (sigOf e).name = none) ∧
      FreeOk G O (linkProgram R r L0) (dataOf r) (sigsR r) (freeSigs r) ∧
      RrOk G O (linkProgram R r L0) (dataOf r) (sigsR r) (resultRefsOf R r L0) ∧
      (∀ env, GuardsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) env L0.guardSyms) ∧
      ((resultRefsOf R r L0 ≠ [] ∨ ([] : List Equation) ≠ []) → NoApp (sigsR r)) ∧
      List.Forall₂ (fun v T => (L0.fnT = [] ∨ ∀ As B, T ≠ .FunctionType As B) →
          O.DetC QEquiv.SQ (.has_type (linkProgram R r L0) (Env.Env [] []) v T) true) vs'
          ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd) ∧
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs' = .Ok bs →
        RaOk G O (linkProgram R r L0) (dataOf r) (sigsR r) (Env.Env [] bs) (appRefsOf R r L0)) ∧
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs' = .Ok bs → witFlag R r L0 = true →
        WitsV G O (linkProgram R r L0) (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) ∧
      (∃ L, linkCheckAt R r L = true ∧
        G = appGraph (linkCd O R.program) O R L (codesT O R.program (linkCd O R.program)) (dataOf r) ∧
    Inox.Rules.TysGraph G (dataOf r) O R.program (L0.sig R).cmap
      (L0.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L0.tys ∧
    LinkTruth O R r L0 G ∧
    (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs' = .Ok bs →
      Inox.TypedTerms.QueryTyped (dataOf r) O R.program (L0.sig R).cmap
        (codesT O R.program (linkCd O R.program))
        (linkCT O (linkCd O R.program) R L0) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs)
        (Inox.TypedTerms.qVars R L0 (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
        R.query) ∧
    LamsLinked O R r L0 L G vs') ∧
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs' = .Ok bs →
        SkolemsFree G O (linkProgram R r L0) R r L0 bs) ∧
      SolutionQ G O (linkProgram R r L0) (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
        (queryOf r.tuples (appIds r) r.query) vs' ∧
      (∀ g, L0.answers g = false → G g = none) := by
  intro vs hWI hSolIn
  obtain ⟨hvsT, bs, hbs, hsol⟩ := id hSolIn
  have hvsO := hvsT
  have hff := fieldFns_vars hO hTW hft R.vars vs (fun _ h => h) hvsT
  let cd : Ty → Value → Int := linkCd O R.program
  have hCC : ClassCd O R.program cd := classCd_link
  have hvsE := erased_vars (E0 := fun _ => R.bindsOf vs) hO hTW hft R.vars vs (fun _ h => h) hvsT
  replace hvsT := closed_vars hO hTW _ vs hvsT
  have hvsC := hvsT
  replace hvsT := funTyped_vars hO hTW hft R.vars vs (fun _ h => h) hvsT
  have hvsI0 := typed_vars hO hTW hft (fun T hc => by simp [tyEnv, hc]) R.vars vs (fun _ h => h)
    hvsT
  have hvsI := typed_vars_erased hvsI0 hvsE
  have hvs := hvsI0.imp fun {_ _} h => h.imp_left (And.imp_right And.right)
  have hvsN := hvsI.imp fun {_ _} h => h.imp_left (And.imp_right And.right)
  -- the link that the check holds of: `L0`, or it with refinements of
  -- results of calls assumed, which differ in nothing else
  obtain ⟨L, hlink, hLrefs, hLc, hLμ, hLτ, hLrr, hLur, hLar, hLp0, hFb0, hLcx, hLρ, hLfnT, hLap, hLlm,
      hLla, hLlc, hLtys, hLL, hLA, hLτs, hLed, hLfg, hLna⟩ : ∃ L,
      linkCheckAt R r L = true ∧
      L0.refinements R = L.refinements R ∧
      (L0.sig R).ctors = (L.sig R).ctors ∧ L0.μ = L.μ ∧
      L0.τ = L.τ ∧ L0.resultRefs R r = L.resultRefs R r ∧
      (L.ur = [] ∨ L.ur = L.refsOf R) ∧ L0.appRefs R r = L.appRefs R r ∧
      linkProgram R r L0 = linkProgram R r L ∧ freeBodies R r L0 = freeBodies R r L ∧
      cxVars R L0 (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) = cxVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) ∧
      L0.ρ = L.ρ ∧ L0.fnT = L.fnT ∧ L0.appTy R = L.appTy R ∧ L0.lm = L.lm ∧ L0.la = L.la ∧
      L0.lc = L.lc ∧ L0.tys = L.tys ∧
      (L = Link.withInBs { L0 with ur := [] } bs ∨ L = (L0.withRefs R r).withInBs bs) ∧
      (L0.accepted R r).sig R = L.sig R ∧
      L0.τs = L.τs ∧ L0.ds R = L.ds R ∧ L0.fg = L.fg ∧ L0.na = L.na := by
    have h := linkCheckAt_accepted hlink
    rcases accepted_cases L0 R r with hA | hA <;> rw [hA] at h
    · exact ⟨Link.withInBs { L0 with ur := [] } bs, (linkCheckAt_inBs R r _ bs).trans h, rfl, rfl,
        rfl, rfl, rfl, .inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inl rfl,
        (congrArg (fun l => Link.sig l R) hA).trans rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨(L0.withRefs R r).withInBs bs, (linkCheckAt_inBs R r _ bs).trans h,
        (withRefs_refinements (R := R) (r := r) L0).symm,
        (withRefs_ctors (R := R) (r := r) L0).symm, rfl, rfl,
        (withRefs_resultRefs (R := R) (r := r) L0).symm, .inr (withRefs_ur (R := R) (r := r) L0),
        (withRefs_appRefs (R := R) (r := r) L0).symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, .inr rfl, (congrArg (fun l => Link.sig l R) hA).trans rfl, rfl, rfl, rfl, rfl⟩
  -- the solution that the graph reads the types of the typing symbols at (`Link.tysD`)
  have hinBs : L.inBs = bs := by rcases hLL with rfl | rfl <;> rfl
  have hLdw : L.dw = L0.dw := by rcases hLL with rfl | rfl <;> rfl
  have hLkd : L0.kd = L.kd := by rcases hLL with rfl | rfl <;> rfl
  have hVO : ∀ x T0, R.vars.lookup x = some T0 →
      ∃ v, lookup_var bs x = .Ok v ∧ O.has_type R.program (.Env [] bs) v (R.tyOf x T0) = true := by
    intro x T0 hx
    obtain ⟨v, hv, hvT⟩ := bind_lookup_typedF R.tyOf R.vars vs bs hbs hvsO x T0 hx
    rw [bindsOf_eq hbs] at hvT
    refine ⟨v, hv, ?_⟩
    rcases hvT with ⟨-, h, -⟩ | ⟨h, -⟩ <;> exact h
  have hlinkL := hlink
  unfold linkCheckAt linkCheckWith qArms at hlink
  rw [← hLp0, ← hFb0] at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdl, hfree⟩, hprim⟩, hq⟩, hfuns⟩, hvars⟩, hρ⟩, hctors⟩, hκ⟩, hσ⟩,
    hfk⟩, hdm⟩, hrm⟩, hψ⟩, hψr⟩, hυ⟩, hnd⟩, hwk⟩, hwl⟩, hrfuns⟩, hmgc⟩, ⟨hcsc, hfpc⟩⟩, hinvb⟩,
    hlmc⟩,
    hgtc⟩, hwac⟩, ⟨hheld, htyp⟩⟩, ⟨hgnd, hgk⟩, htdc⟩ := hlink
  have hBI : InvsBool O R.program := invsBool_sound hO hinvb
  have hIH : InvsHeld O R.program := invsHeld_of_heldOk hheld
  have hRH : RefsHeld O R.program (heldSet R.funs) := refsHeld_of_heldOk hheld
  have hF : Funs R.program (linkProgram R r L0) (L.sig R) := by
    intro f o g ks k hf
    obtain ⟨h, hn, hm⟩ := funs_name hf
    obtain ⟨hfn, hθ⟩ := nameAt_spec hn
    have hc := hfuns (h, g) hm
    simp only [hfn, hθ, hf] at hc
    unfold funCheck at hc
    split at hc
    · next f0 tp ps _ _ b g1 tp' ps' _ _ b' hb hb' =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hnd⟩, hl1⟩, hl2⟩, hl⟩ := hc
      exact ⟨tp, ps, ps', b, b', ⟨_, _, hb⟩, ⟨_, _, hb'⟩, hnd, hl1, hl2, funBodyCheck_sound hl (paramsCtx_fresh _ _ _)⟩
    · cases hc
  have hFb : Funs R.program (linkProgram R r L0) (L.sig R).base := by
    intro f o g ks k hf
    obtain ⟨-, h, g0, hn, hm⟩ := rfuns_funs (L := L) (R := R) hf
    obtain ⟨hfn, hθ⟩ := nameAt_spec hn
    have hc := hrfuns (h, g0) hm
    simp only [hfn, hθ, show (L.sig R).rfuns f o = some (g, ks, k) from hf] at hc
    unfold funCheck at hc
    split at hc
    · next f0 tp ps _ _ b g1 tp' ps' _ _ b' hb hb' =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hnd⟩, hl1⟩, hl2⟩, hl⟩ := hc
      exact ⟨tp, ps, ps', b, b', ⟨_, _, hb⟩, ⟨_, _, hb'⟩, hnd, hl1, hl2, funBodyCheck_sound hl (paramsCtx_fresh _ _ _)⟩
    · cases hc
  clear hrfuns
  have hC : Ctors R.program (linkProgram R r L0) (L.sig R) :=
    ctors_link hLrefs hctors (fun p hp q hq => Bool.and_eq_true_iff.mpr (hκ p hp q hq))
      hσ hfk fun t ht => (htdc t ht).1
  -- the function values of the variables of the input, by their codes, and the graph of the
  -- functions that their applications call
  have hU := unintsCheck_spec hυ
  -- the closed lambdas that the link names by constants
  have hlc : ∀ p ∈ L.lm, lamCheck R L p = true := by
    intro p hp
    have h := hfnT
    simp only [fnTCheck, Bool.and_eq_true, List.all_eq_true] at h
    have h' := h.1.1.1 p (hLlm ▸ hp)
    obtain ⟨c0, ps0, b0, h0⟩ := p
    simp only [lamCheck] at h' ⊢
    rw [hLfnT, hLap, hLla] at h'
    rcases hLL with rfl | rfl <;> exact h'
  -- the lambdas whose closures' codes the link names by constants
  have hlcc : ∀ p ∈ L.lc, lcCheck R r L p = true := by
    intro p hp
    have h := hfnT
    simp only [fnTCheck, Bool.and_eq_true, List.all_eq_true] at h
    have h' := h.1.1.2 p (hLlc ▸ hp)
    rcases hLL with rfl | rfl <;> exact h'
  -- the lambdas that the certificate lifts to functions of the query
  have hlfc : ∀ p ∈ L.lf, lfCheck R r L p = true := by
    intro p hp
    have h := hfnT
    simp only [fnTCheck, Bool.and_eq_true, List.all_eq_true] at h
    rcases hLL with rfl | rfl <;> exact h.1.2.2.1 p hp
  have hGsome : ∀ g', appGraph cd O R L (codesT O R.program cd) (dataOf r) g' ≠ none →
      (∀ p ∈ L.gf, p.2 ≠ g') →
      (∃ x, (x, g') ∈ L.ψ) ∨ (∃ x, (x, g') ∈ L.ψr) ∨ (∃ f, (f, g') ∈ L.υ) ∨
        (∃ m ∈ L.mg, m.h = g' ∨ m.c = g') ∨ (∃ c ∈ L.cs, c.1 = g') ∨
        (∃ q ∈ L.fps, q.1 = g') ∨ (∃ p ∈ L.gt ++ L.wa, p.1 = g') ∨
        (∃ p ∈ L.lm ++ L.lc ++ L.lf, p.1 = g') ∨ ∃ t ∈ L.tysAll, t.1 = g' := by
    intro g' h hgfn
    unfold appGraph at h
    split at h
    · next Ts U hT =>
      rcases appTy_cases hT with ⟨x, hf, -⟩ | ⟨-, x, -, hf, -⟩ | ⟨-, -, hgl⟩ | ⟨-, -, -, hwl⟩
      · exact .inl ⟨x, List.mem_of_find?_eq_some hf⟩
      · exact .inr (.inl ⟨x, List.mem_of_find?_eq_some hf⟩)
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, List.mem_append_left _
          (Inox.Lowered.mem_of_lookup hgl), rfl⟩))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, List.mem_append_right _
          (Inox.Lowered.mem_of_lookup hwl), rfl⟩))))))
    · split at h
      · next f c hf =>
        have hm := List.mem_of_find?_eq_some hf
        have he := List.find?_some hf
        simp only [beq_iff_eq] at he
        subst he
        exact .inr (.inr (.inl ⟨f, hm⟩))
      · simp only [mergeGraph] at h
        split at h
        · next hm =>
          obtain ⟨m, hm, he⟩ := List.any_eq_true.mp hm
          exact .inr (.inr (.inr (.inl ⟨m, hm, .inl (by simpa using he)⟩)))
        · split at h
          · next hm =>
            obtain ⟨m, hm, he⟩ := List.any_eq_true.mp hm
            exact .inr (.inr (.inr (.inl ⟨m, hm, .inr (by simpa using he)⟩)))
          · split at h
            · next c K V hc =>
              exact .inr (.inr (.inr (.inr (.inl ⟨_, List.mem_of_find?_eq_some hc,
                by simpa using List.find?_some hc⟩))))
            · cases hl : L.lm.lookup g' with
              | none =>
                cases hq : L.fps.find? (·.1 == g') with
                | none =>
                  cases hc : L.lc.lookup g' with
                  | none =>
                    cases hcf : L.lf.lookup g' with
                    | none =>
                      cases ht : L.tys.find? (·.1 == g') with
                      | none =>
                        cases htD : L.tysD.find? (·.1 == g') with
                        | none =>
                          have hgn : L.gf.find? (·.2 == g') = none :=
                            List.find?_eq_none.mpr fun q' hq' he => hgfn q' hq' (by simpa using he)
                          simp [hl, hq, hc, hcf, ht, htD, typingGraph, gfGraph, hgn] at h
                        | some t =>
                          exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_,
                            List.mem_append_right _ (List.mem_map.mpr
                              ⟨t, List.mem_of_find?_eq_some htD, rfl⟩),
                            by simpa using List.find?_some htD⟩)))))))
                      | some t =>
                        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨t,
                          List.mem_append_left _ (List.mem_of_find?_eq_some ht),
                          by simpa using List.find?_some ht⟩)))))))
                    | some p =>
                      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨(g', p),
                        List.mem_append_right _ (Inox.Lowered.mem_of_lookup hcf), rfl⟩)))))))
                  | some p =>
                    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨(g', p),
                      List.mem_append_left _ (List.mem_append_right _
                        (Inox.Lowered.mem_of_lookup hc)), rfl⟩)))))))
                | some q =>
                  exact .inr (.inr (.inr (.inr (.inr (.inl ⟨q, List.mem_of_find?_eq_some hq,
                    by simpa using List.find?_some hq⟩)))))
              | some p =>
                exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨(g', p),
                  List.mem_append_left _ (List.mem_append_left _
                    (Inox.Lowered.mem_of_lookup hl)), rfl⟩)))))))
  -- the typing symbols of the link
  have htysA : ∀ t ∈ L.tysAll, tysCheck R r L t = true := by
    have h := htyp
    unfold typFnsCheck at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact h.2.2.1
  have htys : ∀ t ∈ L.tys, tysCheck R r L t = true := fun t ht =>
    htysA t (List.mem_append_left _ ht)
  -- the free functions answered by uninterpreted functions of the link
  have hgfnd : (L.gf.map Prod.snd).Nodup ∧ ∀ p ∈ L.gf, gfCheck R r L p = true := by
    have h := htyp
    unfold typFnsCheck at h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact h.2.2.2
  have hgfφ : ∀ f g', (f, g') ∈ L.φ → ∀ p ∈ L.gf, p.2 ≠ g' := fun f g' hm p hp he =>
    (gfCheck_spec (hgfnd.2 p hp)).2.2.2.2.2.2.2.2.2.2.1 _ hm he.symm
  have hgfe : ∀ e ∈ r.equations, ∀ p ∈ L.gf, p.2 ≠ (sigOf e).name := fun e he p hp hpe =>
    (gfCheck_spec (hgfnd.2 p hp)).2.2.2.2.2.2.2.2.2.2.2 e he hpe.symm
  have hgfs : ∀ s ∈ freeSigs r, (s.app = true ∨ s.fail = true) → ∀ p ∈ L.gf, p.2 ≠ s.name :=
    fun s hs hsa p hp hpe => by
      obtain ⟨⟨_, _, _, _, hsig⟩, -⟩ := gfCheck_spec (hgfnd.2 p hp)
      obtain ⟨h1, h2, -⟩ := hsig s hs hpe.symm
      rcases hsa with h | h
      · rw [h] at h1; cases h1
      · rw [h] at h2; cases h2
  have hGf : ∀ f o g' ks k, (L.sig R).funs f o = some (g', ks, k) →
      appGraph cd O R L (codesT O R.program cd) (dataOf r) g' = none := by
    intro f o g' ks k hf
    by_contra hne
    obtain ⟨n, -, h1⟩ := funs_name hf
    rcases hGsome _ hne (hgfφ _ _ h1) with
      ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨f', hf'⟩ | hf' | hcs' | hfp' |
      ⟨t, ht, hte⟩ | ⟨p, hp, hpe⟩ | ⟨⟨ty, tk, tT⟩, hty, htye⟩
    rotate_right
    rotate_right
    rotate_right
    · exact (gtwa_names hgtc hwac ht).1 _ h1 hte.symm
    · subst hpe
      rcases List.mem_append.mp hp with hp | hp
      · rcases List.mem_append.mp hp with hp | hp
        · exact (lamFree_spec (hlmc p hp)).2.2.2.2.2.2.2.1 _ h1 rfl
        · obtain ⟨c0, ps0, b0, h0⟩ := p
          exact (lcCheck_spec (hlcc _ hp)).2.2.2.2.2.2.2.1 _ h1 rfl
      · obtain ⟨c0, ps0, b0, h0⟩ := p
        exact (lfCheck_spec (hlfc _ hp)).2.2.2.2.2.1 _ h1 rfl
    · exact (tysCheck_spec (htysA _ hty)).2.2.2.2.2.2.2.2.2.1 _ h1
        htye.symm
    · obtain ⟨-, -, -, -, -, hφ, -⟩ := appCheckL_spec (hψ _ hx)
      exact hφ _ h1 rfl
    · obtain ⟨-, -, -, -, -, -, -, -, hφ, -⟩ := rappCheck_spec (hψr _ hx)
      exact hφ _ h1 rfl
    · exact (hU.2 _ _ hf').2.2.2.2.1 _ h1 rfl
    · obtain ⟨m, hm, hmg⟩ := hf'
      have := (mergeCheck_spec (hmgc _ hm)).2.2.2.2.2.2.2.2.1 _ h1
      rcases hmg with hmg | hmg
      exacts [this.1 hmg.symm, this.2 hmg.symm]
    · obtain ⟨⟨c, K, V⟩, hm, hc⟩ := hcs'
      simp only at hc
      subst hc
      exact (constCheck_spec (hcsc _ hm)).2.2.2.2.2.1 _ h1 rfl
    · obtain ⟨⟨q1, o⟩, hq, hqe⟩ := hfp'
      simp only at hqe
      subst hqe
      exact (fpCheck_spec (hfpc _ hq)).2.2.2.2.2.2.1 _ h1 rfl
  have hGe : ∀ e ∈ r.equations,
      appGraph cd O R L (codesT O R.program cd) (dataOf r) (sigOf e).name = none := by
    intro e he
    by_contra hne
    rcases hGsome _ hne (hgfe e he) with
      ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨f', hf'⟩ | hf' | ⟨⟨c, K, V⟩, hm, hc⟩ |
      ⟨⟨q1, o⟩, hq, hqe⟩ | ⟨t, ht, hte⟩ | ⟨p, hp, hpe⟩ | ⟨⟨ty, tk, tT⟩, hty, htye⟩
    rotate_right
    rotate_right
    rotate_right
    · exact (gtwa_names hgtc hwac ht).2.1 e he hte.symm
    · rcases List.mem_append.mp hp with hp | hp
      · rcases List.mem_append.mp hp with hp | hp
        · exact (lamFree_spec (hlmc p hp)).2.2.2.2.2.2.2.2.1 e he hpe.symm
        · obtain ⟨c0, ps0, b0, h0⟩ := p
          exact (lcCheck_spec (hlcc _ hp)).2.2.2.2.2.2.2.2.1 e he hpe.symm
      · obtain ⟨c0, ps0, b0, h0⟩ := p
        exact (lfCheck_spec (hlfc _ hp)).2.2.2.2.2.2.1 e he hpe.symm
    · exact (tysCheck_spec (htysA _ hty)).2.2.2.2.2.2.2.2.2.2 e he htye.symm
    · obtain ⟨-, -, -, -, heq, -⟩ := appCheckL_spec (hψ _ hx)
      exact heq e he rfl
    · obtain ⟨-, -, -, -, -, -, -, heq, -⟩ := rappCheck_spec (hψr _ hx)
      exact heq e he rfl
    · exact (hU.2 _ _ hf').2.2.2.1 e he rfl
    · obtain ⟨m, hm, hmg⟩ := hf'
      have := (mergeCheck_spec (hmgc _ hm)).2.2.2.2.2.2.2.2.2 e he
      rcases hmg with hmg | hmg
      exacts [this.1 hmg.symm, this.2 hmg.symm]
    · simp only at hc
      subst hc
      exact (constCheck_spec (hcsc _ hm)).2.2.2.2.2.2 e he rfl
    · simp only at hqe
      subst hqe
      exact (fpCheck_spec (hfpc _ hq)).2.2.2.2.2.2.2 e he rfl
  -- the applications of the function values of the codes have the values that the graph
  -- gives them
  have hApp := app_link (cd := cd) (CT := linkCT O cd R L) hO hTW hCC rfl hdm hψ hψr hgtc hwac
    hC.ctorInj (dataFo_link L R)
  have hAppS := app_link_stuck (cd := cd) hO hTW hCC hψ hψr hgtc hwac hC.ctorInj
  have hAppsT : AppsTruth (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (codesT O R.program cd)
      (CodeTy O R L0) (L0.sig R) (linkCT O cd R L0) := by
    have h := appsTruth_link (cd := cd) hO hTW hCC hdm hψ hψr hgtc hwac hC.ctorInj (dataFo_link L R)
    rcases hLL with rfl | rfl <;> exact h
  have hCodesT : CodesTruth (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R L0 (codesT O R.program cd)
      (linkCT O cd R L0) := by
    have h := codesTruth_link (cd := cd) hO hTW hCC hit hυ hψ hgtc hwac
    rcases hLL with rfl | rfl <;> exact h
  -- the values of the input of sorts that the values of the query of their datatypes are
  -- lowered from
  -- the counterexamples of quantifiers over function values that the graphs of `wa` apply are
  -- function values of the types of those graphs
  have hCgW : ∀ U g, witFnKind (L.wg R) U = some (.code g) → ∀ vars v,
      O.has_type R.program (.Env [] vars) v U = true → CodeTy O R L g v := by
    intro U g hk vars v ht
    obtain ⟨hs, -, g', hg', hf⟩ := witFnKind_shape hk
    cases hg'
    obtain ⟨Ts, W, happ, he, -, hP, -⟩ := fnTyGraph_wg hf
    exact codeTy_of_typed happ (funPlain_at hO hTW (isArrow_of hs) ht rfl he)
      fun E => by rw [he]; exact has_type_erase_fn hO hTW hs (fun h => by rw [hP] at h; cases h) ht E
  -- the typing functions of the link
  have htyp' := htyp
  simp only [typFnsCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq]
    at htyp'
  rw [← hLp0] at htyp'
  obtain ⟨htf, htfe, -⟩ := htyp'
  have hGtyp : ∀ T g s', (T, g, s') ∈ L.typFns → appGraph cd O R L (codesT O R.program cd) (dataOf r) g = none := by
    intro T g s' hm
    obtain ⟨e, he, hn⟩ := htfe _ hm
    have hn' : (sigOf e).name = g := hn
    rw [← hn']
    exact hGe e he
  have hUp : UpOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (linkProgram R r L0) (L.sig R)
      (codesT O R.program cd) (CodeTy O R L) (upV L L.targs)
      (if dataLinkCheck R L (linkProgram R r L0) L.sortPairs then L.sortPairs else [])
      (linkCT O cd R L) := by
    refine ⟨fun v hv => upV_prim hv, fun v' s Ts s' E E' hm hE h => ?_,
      fun v' a c s' E' hw h => ?_, fun vs => by simp [upV],
      fun v' T g s' E tenv hm h => ?_, fun v' T g s' E E' hm hE h hf => ?_,
      fun T g hg E i hE => qfn_code hO hTW hg E i hE⟩
    · have hc := List.all_eq_true.mp hdl _ hm
      simp only [Bool.and_eq_true] at hc
      obtain ⟨a1, a2, a3, a4⟩ := up_typed (C := (codesT O R.program cd)) (Cd := CodeTy O R L) hO hTW hTQ hdl
        (sizeOf v' + 1) v' (by omega) s Ts s' E E' Ts hm
        (by rw [hE]; exact resolve_argTys hO [] hc.1.1) h
      exact ⟨a1, a3, a2⟩
    · simp only [Link.sig] at hw
      split at hw
      · next c0 s0 h1 h2 =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        have hc := List.all_eq_true.mp hwl _ (Inox.Lowered.mem_of_lookup h1)
        simp only [h2] at hc
        exact wrap_typed hO hTQ hc h
      · cases hw
    · simp only [Link.sig] at hm
      exact typing_total hO hTQ htf hGtyp (sizeOf v' + 1) v' (by omega) T g s' E tenv hm h
    · simp only [Link.sig] at hm
      have hc := List.all_eq_true.mp htf _ hm
      simp only [typFnEntryOk] at hc
      cases T with
      | ADTType s Ts =>
        simp only [Bool.and_eq_true] at hc
        obtain ⟨a1, a2, a3, a4⟩ := up_guarded (C := codesT O R.program cd) (Cd := CodeTy O R L) hO hTW hTQ hdl htf hGtyp
          (sizeOf v' + 1) v' (by omega) s Ts g s' E E' Ts hm
          (by rw [hE]; exact resolve_argTys hO [] hc.1.1.1.1.1) h hf
        exact ⟨a1, a3, a2⟩
      | _ => simp at hc
  have hInl0 : ∀ f ps b, (L.sig R).inl f = some (ps, b) →
      ∃ tparams, FunIn f tparams ps b R.program := by
    intro f ps b h
    simp only [Link.sig] at h
    split at h
    · next f0 tps ps0 _ _ b0 hl =>
      split at h
      · next he =>
        subst he
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨tps, _, _, hl⟩
      · cases h
    · cases h
  have hInl : ∀ f ps b, (L.sig R).inl f = some (ps, b) →
      ∃ tparams, FunIn f tparams ps b R.program ∧
        ∀ ts, (L.sig R).inlT f = some ts → ts = tparams := by
    intro f ps b h
    obtain ⟨tparams, hf⟩ := hInl0 f ps b h
    refine ⟨tparams, hf, fun ts ht => ?_⟩
    obtain ⟨_, _, hf'⟩ : ∃ pts r, lookup_fun R.funs f = .Ok (.FunDef f tparams ps pts r b) := hf
    simp only [Link.sig, hf'] at ht
    simpa using ht.symm
  -- the values of the variables of the query: those of the variables of the input, as Logos
  -- reads them, and the codes of the function values
  -- and the values of the witnesses of the quantifiers that are false
  let AW := (Link.exs R).flatMap (witsC O R.program (L.wg R) L.ω (Env.Env [] bs))
  let AWg := (Link.exs R).flatMap (witsC O R.program (L.wg R) L.ωg (Env.Env [] bs))
  let gS : (Id → Int) → Id → Value := queryVal O cd R r L bs AW AWg
  have key : ∀ sk : Id → Int, ∃ bs',
      bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst)
        (((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst).map (gS sk)) = .Ok bs' ∧
      EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap
        (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) 0 (L.ctx R) (Env.Env [] bs) (Env.Env [] bs')
        (linkCT O cd R L) ∧
      (∀ y ∈ ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst), lookup_var bs' y = .Ok (gS sk y)) ∧
      List.Forall₂ (HasV (dataOf r)) (((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst).map (gS sk))
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd) ∧
      List.Forall₂ (fun v T => (L0.fnT = [] ∨ ∀ As B, T ≠ .FunctionType As B) →
          O.has_type (linkProgram R r L0) (Env.Env [] []) v T = true)
        (((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst).map (gS sk))
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd) ∧
      RaOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) (sigsR r)
        (Env.Env [] bs') (appRefsOf R r L0) ∧
      (∀ q ∈ queryOf r.tuples (appIds r) r.query, ∃ n, feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
        (linkProgram R r L0) n (Env.Env [] bs') q = .Ok (.BoolV true) ∨
        Inox.Bridge.hasFnEq (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q = true ∧
        Inox.Bridge.QH (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) (sigsR r) n
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs') q) ∧
      FreeOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) (sigsR r)
        (freeSigs r) ∧
      RrOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) (sigsR r)
        (resultRefsOf R r L0) ∧
      (∀ env, GuardsOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
        (dataOf r) (sigsR r) env L0.guardSyms) ∧
      Inox.TypedTerms.QueryTyped (dataOf r) O R.program (L.sig R).cmap
        (codesT O R.program cd) (linkCT O cd R L)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs')
        (Inox.TypedTerms.qVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
        R.query ∧
      Inox.TypedTerms.LowerTruth (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
        (linkProgram R r L0) (codesT O R.program cd) (CodeTy O R L)
        (L.sig R) (linkCT O cd R L) ∧
      LinkTyped O R r L0 ∧ SideRead cd O R r L bs bs' ∧
      LinkSim (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) R.program
        (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) ∧
      LiftOk (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L)
        (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program ∧
      (∃ bsI B0, EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap
        (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B0 (L.ctx R) (.Env [] bsI) (.Env [] bs')
        (linkCT O cd R L)) ∧
      (∀ c ps b h, L.lc.lookup c = some (ps, b, h) →
        (∀ p ∈ (L.la.lookup c).getD [], occurs_free p.1 (.Lambda ps b) = true ∧
          L.ωg.any (·.2 == p.2) = false ∧ L.capOk R p.1 = true) →
        LamVar (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) ((L.sig R).lamKind c)
          .IntV (L.lcCode O cd R ps b h (((L.la.lookup c).getD []).map Prod.fst)) bs' c ps b h
          ((L.la.lookup c).getD [])) ∧
      (∀ c ps b h, L.lm.lookup c = some (ps, b, h) →
        (∀ p ∈ (L.la.lookup c).getD [], occurs_free p.1 (.Lambda ps b) = true ∧
          L.ωg.any (·.2 == p.2) = false ∧ L.capOk R p.1 = true) →
        LamVar (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) ((L.sig R).lamKind c)
          (mkClo h (Inox.Lowered.fnParams ps.length))
          (L.lcCode O cd R ps b h (((L.la.lookup c).getD []).map Prod.fst)) bs' c ps b h
          ((L.la.lookup c).getD [])) := by
    intro sk
    let g : Id → Value := queryVal O cd R r L bs AW AWg sk
    have hg : ∀ x T y, R.vars.lookup x = some T → L.pre y = some x →
        ∃ v, lookup_var bs x = .Ok v ∧
          ((OfTy R.ctors R.sorts T v ∧ isFnTy T = false) ∨ (FunPlain O R T v ∧ ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true)) ∧
          g y = if isFunArrow T then L.fnVal x (cd (L.xCodeTy R x) v)
            else tdWrap (L.td.lookup y) T (lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ (L.ds R) T v) := by
      intro x T y hx hy
      obtain ⟨v, hv1, hv2⟩ := bind_lookup_typed R.vars vs bs hbs hvsN x T hx
      exact ⟨v, hv1, hv2, by simp only [g, queryVal, hy, hx, hv1]⟩
    -- the values of the datatypes of the elements of the sets and the maps of the variables
    have hDH : DataHas cd (CodeTy O R L) (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L)
        R.ctors R.sorts L.τ L.τs L.μ (L.ds R) := dataHas_link hC.ctorInj hdm
    have hpd : ∀ x T, R.vars.lookup x = some T → isFunArrow T = false →
        smKind L.τ (L.ds R) T = none →
        (isPrimTy T || isDataTy T || isTupTy T || isConvTy T) = true := by
      intro x T hx hf hs
      have := hprim _ (Inox.Lowered.mem_of_lookup hx)
      simp only [hf, hs, Bool.or_false, Option.isSome_none] at this
      exact this
    obtain ⟨bs', hbs', hl'⟩ := bind_map g ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst)
    have hEnv := noInput_env hC hlinkL hLp0 hFb0 hbs hff hg hl' hDH hpd
    have hUnG : ∀ f c g θ, L.υ.lookup f = some c → L.ψ.lookup f = some g →
        (L.θs.lookup f).getD [] = θ → ∀ fuel vs res,
        unintEvalAt O R.program fuel (L.fn f) θ vs = .Ok res →
        ∃ w j B, CodeTy O R L g w ∧ codesAt (linkCT O cd R L) g (codesT O R.program cd) j = some B ∧ B w ∧
          fapply noGraph O R.program fuel w vs = .Ok res ∧
          ∃ gc, appGraph cd O R L (codesT O R.program cd) (dataOf r) c = some gc ∧ gc [] = .Ok (.IntV j) ∧
            j = cd (interpTy R (L.fn f) θ) (interpAt R (L.fn f) θ) := by
      intro f c0 g θ hc hg hθ fuel vs r hr
      have hm := Inox.Lowered.mem_of_lookup hc
      obtain ⟨⟨f', tps, T, hfd, htp0, htpθ, htot⟩, hvn, -, -, -, hψc, hψrc, -⟩ := hU.2 _ _ hm
      have hfm := List.mem_of_find?_eq_some hfd
      have hff : f' = L.fn f := by simpa using List.find?_some hfd
      subst hff
      -- the type of the function at `θ`, which applications of its function values have
      have hlen : tps.length = θ.length ∧ L.xTy R f = some (plainTy (tyAt (tps.zip θ) T)) := by
        rcases hθs : L.θs.lookup f with _ | θ'
        · rw [hθs, Option.getD_none] at hθ
          subst hθ
          obtain ⟨rfl, hfn⟩ := htp0 hθs
          rw [hfn] at hfd
          exact ⟨rfl, by rw [xTy_fv (fvTy_unint hvn hfd)]; simp [tyAt_nil]⟩
        · rw [hθs, Option.getD_some] at hθ
          subst hθ
          obtain ⟨hl, hnv, hnf⟩ := htpθ θ' hθs
          exact ⟨hl.symm, by simp [Link.xTy, hnv, hnf, Link.unintAtTy, hθs, hfd]⟩
      unfold unintEvalAt at hr
      by_cases hpos : fuel ≤ 0
      · simp [hpos] at hr
      simp only [hpos, ite_false, InputRead.program] at hr
      split at hr
      · next f0 tps0 ps b hl =>
        obtain ⟨hmi, ps', b', hi⟩ := lookup_interpretation_mem hl
        simp only [Interpretation.Interpretation.injEq] at hi
        obtain ⟨h1, h2, rfl, rfl⟩ := hi
        subst f0 tps0
        split at hr
        · next bs hbs =>
          have hty : R.unintTy (L.fn f) = T := by simp [InputRead.unintTy, hfd]
          have htps : R.unintTparams (L.fn f) = tps := by simp [InputRead.unintTparams, hfd]
          have hw : interpAt R (L.fn f) θ = interpClosure (tyAt (tps.zip θ) T) ps b := by
            simp only [interpAt, hl, hty, htps]
          have hft := (hit.2 (L.fn f) tps T hfm θ ps b hmi hlen.1).1
          have hht := (hit.2 (L.fn f) tps T hfm θ ps b hmi hlen.1).2.1
          have happ : L.appTy R g = some (plainTy (tyAt (tps.zip θ) T)) := by
            obtain ⟨Ts, U, hxT, hgT, -⟩ := appCheckL_spec (hψ _ (Inox.Lowered.mem_of_lookup hg))
            rw [hlen.2] at hxT
            exact hgT.trans hxT.symm
          have hdT : erase (interpTy R (L.fn f) θ) = erase (L.dTy R g) := by
            rw [Link.dTy, happ, Option.getD_some, erase_plainTy, interpTy, htps, hty]
          obtain ⟨B0, hB0, hb0⟩ := codesAt_cd (O := O) (cd := cd) hdT (interpAt R (L.fn f) θ)
          refine ⟨interpAt R (L.fn f) θ, cd (interpTy R (L.fn f) θ) (interpAt R (L.fn f) θ), B0, ?_, hB0, hb0, ?_, ?_⟩
          · obtain ⟨Ts, U, hxT, hgT, -⟩ := appCheckL_spec (hψ _ (Inox.Lowered.mem_of_lookup hg))
            rw [hlen.2] at hxT
            rw [hw]
            refine codeTy_of_typed (hgT.trans hxT.symm) (funTyped_plain hO hft) fun E => ?_
            have hfn : isFnTy (tyAt (tps.zip θ) T) = true := by
              rw [← isFnTy_plainTy, Option.some.inj hxT]; rfl
            rw [erase_plainTy]
            exact has_type_erase_isFn hO hTW hfn (fun ht => by
              have := htot ht; rwa [hθ] at this) hht E
          · rw [hw, fapply_interp hpos hbs]; exact hr
          · have hT : L.appTy R c0 = none := appTy_none hψc hψrc (wa_not_unint hwac hm)
            obtain ⟨q, hq⟩ : ∃ q, L.υ.find? (·.2 == c0) = some q := by
              rcases h' : L.υ.find? (·.2 == c0) with _ | q
              · exact absurd (List.find?_eq_none.mp h' _ hm) (by simp)
              · exact ⟨q, h'⟩
            have hq1 : q = (f, c0) := by
              have hqm := List.mem_of_find?_eq_some hq
              have hqe : q.2 = c0 := by simpa using List.find?_some hq
              exact eq_of_nodup_map hU.1 hqm hm hqe
            subst hq1
            exact ⟨_, by simp only [appGraph, hT, hq, hθ]; rfl, rfl, rfl⟩
        · cases hr
        · cases hr
      · cases hr
      · cases hr
    -- under partial functions, an uninterpreted call that gets stuck is lowered to an
    -- application of its code that gets stuck
    have hUnGS : ∀ f c g θ, L.υ.lookup f = some c → L.ψ.lookup f = some g →
        (L.θs.lookup f).getD [] = θ →
        ∃ gc, appGraph cd O R L (codesT O R.program cd) (dataOf r) c = some gc ∧
          gc [] = .Ok (.IntV (cd (interpTy R (L.fn f) θ) (interpAt R (L.fn f) θ))) ∧
          ∀ fuel vs, unintEvalAt O R.program fuel (L.fn f) θ vs = .Stuck → ∀ ks k vs',
            (L.sig R).apps g = some (ks, k) →
            Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) →
            VKs (L.sig R).cmap (codesT O R.program cd) ks vs vs' (linkCT O cd R L) →
            ∃ gg, appGraph cd O R L (codesT O R.program cd) (dataOf r) g = some gg ∧
              gg (.IntV (cd (interpTy R (L.fn f) θ) (interpAt R (L.fn f) θ)) :: vs') = .Stuck := by
      intro f c0 g θ hc hg hθ
      have hm := Inox.Lowered.mem_of_lookup hc
      obtain ⟨⟨f', tps, T, hfd, htp0, htpθ, htot⟩, hvn, -, -, -, hψc, hψrc, -⟩ := hU.2 _ _ hm
      have hfm := List.mem_of_find?_eq_some hfd
      have hff : f' = L.fn f := by simpa using List.find?_some hfd
      subst hff
      have hlen : tps.length = θ.length ∧ L.xTy R f = some (plainTy (tyAt (tps.zip θ) T)) := by
        rcases hθs : L.θs.lookup f with _ | θ'
        · rw [hθs, Option.getD_none] at hθ
          subst hθ
          obtain ⟨rfl, hfn⟩ := htp0 hθs
          rw [hfn] at hfd
          exact ⟨rfl, by rw [xTy_fv (fvTy_unint hvn hfd)]; simp [tyAt_nil]⟩
        · rw [hθs, Option.getD_some] at hθ
          subst hθ
          obtain ⟨hl, hnv, hnf⟩ := htpθ θ' hθs
          exact ⟨hl.symm, by simp [Link.xTy, hnv, hnf, Link.unintAtTy, hθs, hfd]⟩
      have hGc : appGraph cd O R L (codesT O R.program cd) (dataOf r) c0 =
          some fun _ => .Ok (.IntV (cd (interpTy R (L.fn f) θ) (interpAt R (L.fn f) θ))) := by
        have hT : L.appTy R c0 = none := appTy_none hψc hψrc (wa_not_unint hwac hm)
        obtain ⟨q, hq⟩ : ∃ q, L.υ.find? (·.2 == c0) = some q := by
          rcases h' : L.υ.find? (·.2 == c0) with _ | q
          · exact absurd (List.find?_eq_none.mp h' _ hm) (by simp)
          · exact ⟨q, h'⟩
        have hq1 : q = (f, c0) := by
          have hqm := List.mem_of_find?_eq_some hq
          have hqe : q.2 = c0 := by simpa using List.find?_some hq
          exact eq_of_nodup_map hU.1 hqm hm hqe
        subst hq1
        simp only [appGraph, hT, hq, hθ]
      have hty : R.unintTy (L.fn f) = T := by simp [InputRead.unintTy, hfd]
      have htps : R.unintTparams (L.fn f) = tps := by simp [InputRead.unintTparams, hfd]
      obtain ⟨Ts, U, hxT, hgT, -⟩ := appCheckL_spec (hψ _ (Inox.Lowered.mem_of_lookup hg))
      rw [hlen.2] at hxT
      have happ : L.appTy R g = some (plainTy (tyAt (tps.zip θ) T)) := hgT.trans hxT.symm
      have hdT : erase (interpTy R (L.fn f) θ) = erase (L.dTy R g) := by
        rw [Link.dTy, happ, Option.getD_some, erase_plainTy, interpTy, htps, hty]
      have hdF : ∃ As B, erase (interpTy R (L.fn f) θ) = .FunctionType As B := by
        rw [hdT, Link.dTy, hgT, Option.getD_some]; exact ⟨_, _, rfl⟩
      refine ⟨_, hGc, rfl, fun fuel vs hst ks k vs' hk hHas hvks => ?_⟩
      unfold unintEvalAt at hst
      by_cases hpos : fuel ≤ 0
      · simp [hpos] at hst
      simp only [hpos, ite_false, InputRead.program] at hst
      cases hl : lookup_interpretation R.interps (L.fn f) θ with
      | Ok i =>
        rw [hl] at hst
        obtain ⟨hmi, ps, b, rfl⟩ := lookup_interpretation_mem hl
        have hw : interpAt R (L.fn f) θ = interpClosure (tyAt (tps.zip θ) T) ps b := by
          simp only [interpAt, hl, hty, htps]
        have hft := (hit.2 (L.fn f) tps T hfm θ ps b hmi hlen.1).1
        have hht := (hit.2 (L.fn f) tps T hfm θ ps b hmi hlen.1).2.1
        have hcd : CodeTy O R L g (interpAt R (L.fn f) θ) := by
          rw [hw]
          refine codeTy_of_typed happ (funTyped_plain hO hft) fun E => ?_
          have hfn : isFnTy (tyAt (tps.zip θ) T) = true := by
            rw [← isFnTy_plainTy, Option.some.inj hxT]; rfl
          rw [erase_plainTy]
          exact has_type_erase_isFn hO hTW hfn (fun ht => by
            have := htot ht; rwa [hθ] at this) hht E
        have hfa : fapply noGraph O R.program fuel (interpAt R (L.fn f) θ) vs = .Stuck := by
          rw [hw]
          simp only at hst
          split at hst
          · next bs hbs => rw [fapply_interp hpos hbs]; exact hst
          · next hbs => exact fapply_interp_stuck hpos hbs
          · cases hst
        obtain ⟨B, hj, hb⟩ := codesAt_cd (O := O) (cd := cd) hdT (interpAt R (L.fn f) θ)
        exact hAppS g ks k hk _ hcd _ B hj hb vs vs' hHas hvks fuel hfa
      | Stuck =>
        have hw : interpAt R (L.fn f) θ = stuckV (compSorts R.ctors R.sorts) (erase (interpTy R (L.fn f) θ)) := by
          simp only [interpAt, hl, interpTy]
        rw [hw]
        exact appGraph_stuckV hO hTW hCC.1 hgT hdT vs'
      | OutOfFuel =>
        have hw : interpAt R (L.fn f) θ = stuckV (compSorts R.ctors R.sorts) (erase (interpTy R (L.fn f) θ)) := by
          simp only [interpAt, hl, interpTy]
        rw [hw]
        exact appGraph_stuckV hO hTW hCC.1 hgT hdT vs'
    have hUn : ∀ f c g, (L.sig R).unints f = some (c, g) → ∀ fuel vs res,
        unintEval O R.program fuel f vs = .Ok res →
        ∃ w j B, CodeTy O R L g w ∧ codesAt (linkCT O cd R L) g (codesT O R.program cd) j = some B ∧ B w ∧
          fapply noGraph O R.program fuel w vs = .Ok res ∧
          ∃ gc, appGraph cd O R L (codesT O R.program cd) (dataOf r) c = some gc ∧ gc [] = .Ok (.IntV j) ∧
          (∀ t, (L.sig R).utyp f = some t →
            ∃ gt, appGraph cd O R L (codesT O R.program cd) (dataOf r) t = some gt ∧
              gt [.IntV j] = .Ok (.BoolV true)) ∧
          ∀ t, (L.sig R).restyp f t = true → ∀ ks k, (L.sig R).apps g = some (ks, k) →
            Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) →
            ∀ v', VK (L.sig R).cmap (codesT O R.program cd) k res v' (linkCT O cd R L) →
            ∃ gt, appGraph cd O R L (codesT O R.program cd) (dataOf r) t = some gt ∧
              gt [v'] = .Ok (.BoolV true) := by
      intro f c g h fuel vs r hr
      simp only [Link.sig] at h
      split at h
      · next c0 g0 hc hg hp =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hfn, hθ⟩ := plainFn_spec hp
        obtain ⟨w, j, B, h1, h2, h3, h4, gc, h5, h6, hj⟩ :=
          hUnG f c0 g0 [] hc hg (by rw [hθ]; rfl) fuel vs r
            (by rw [hfn, unintEval_at]; exact hr)
        rw [hfn] at hj
        refine ⟨w, j, B, h1, h2, h3, h4, gc, h5, h6, fun t ht => ?_,
          fun t ht ks k hk hHas v' hv' => restyp_graph hO hTW hit hgtc hψ hυ htys hc hg
            ht hk hHas hr hv'⟩
        rw [hj]
        exact utyp_graph hO hTW hit htys ht
      · cases h
    have hUnT : ∀ f θ c g, (L.sig R).unintsT f θ = some (c, g) → ∀ fuel vs res,
        unintEvalAt O R.program fuel f θ vs = .Ok res →
        ∃ w j B, CodeTy O R L g w ∧ codesAt (linkCT O cd R L) g (codesT O R.program cd) j = some B ∧ B w ∧
          fapply noGraph O R.program fuel w vs = .Ok res ∧
          ∃ gc, appGraph cd O R L (codesT O R.program cd) (dataOf r) c = some gc ∧ gc [] = .Ok (.IntV j) := by
      intro f θ c g h fuel vs r hr
      simp only [Link.sig] at h
      split at h
      · next n hn =>
        obtain ⟨rfl, hθ⟩ := fkey_spec hn
        split at h
        · next c0 g0 hc hg =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨w, j, B, h1, h2, h3, h4, gc, h5, h6, -⟩ :=
            hUnG n c0 g0 θ hc hg (by rw [hθ]; rfl) fuel vs r hr
          exact ⟨w, j, B, h1, h2, h3, h4, gc, h5, h6⟩
        · cases h
      · cases h
    -- the functions of the input whose calls the graph answers by the values of the
    -- uninterpreted functions that their bodies call
    have hGF : ∀ f g ks k, (L.sig R).gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
        Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) →
        fcall noGraph O R.program fuel f tps tenv vs = .Ok v →
        Has (L.sig R).kinds (CodeTy O R L) k v ∧
          ∃ gg, appGraph cd O R L (codesT O R.program cd) (dataOf r) g = some gg ∧ gg vs = .Ok v := by
      intro f g ks k h fuel tps tenv vs v hHas hv
      simp only [Link.sig] at h
      split at h
      · rename_i g0 u Ts U hl hi
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨⟨ps, pts, rt, hfl, hnd⟩, -, hTs, hU⟩ := gfInfo_spec hi
        have hpr := has_primKs hTs hHas
        obtain ⟨-, bs, hbs, hb⟩ := fcall_inv (G := noGraph) rfl
          (show FunIn f [] ps (.UninterpretedCall u [] (ps.map .Variable)) R.program from
            ⟨pts, rt, hfl⟩) hv
        rw [feval_unint hO (Inox.Subst.feval_vars (Inox.Lowered.bind_lookups hnd hbs))] at hb
        have hsv := gf_unint_ofTy hO hTW hit hi hpr hb
        have hm := Inox.Lowered.mem_of_lookup hl
        obtain ⟨-, hT, hυc, hmc, hcs0, hfp0, hlm0, hlc0, hlf0, hty0, -, -⟩ :=
          gfCheck_spec (hgfnd.2 _ hm)
        exact ⟨has_primK hU hsv, _, gf_graph hgfnd.1 hm hi hT hυc hmc hcs0 hfp0 hlm0 hlc0 hlf0 hty0,
          gfFn_eq hO hTW hb hsv⟩
      · cases h
    -- the same of the calls of these functions in the semantics
    have hGFs0 : ∀ f g ks k, (L.sig R).gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
        Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) →
        call O R.program true fuel f tps tenv vs = .Ok v →
          Has (L.sig R).kinds (CodeTy O R L) k v ∧
          ∃ gg, appGraph cd O R L (codesT O R.program cd) (dataOf r) g = some gg ∧ gg vs = .Ok v := by
      intro f g ks k h fuel tps tenv vs v hHas hv
      simp only [Link.sig] at h
      split at h
      · rename_i g0 u Ts U hl hi
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨⟨ps, pts, rt, hfl, hnd⟩, -, hTs, hU⟩ := gfInfo_spec hi
        have hpr := has_primKs hTs hHas
        obtain ⟨-, bs, hbs, hb⟩ := call_inv_sem
          (show FunIn f [] ps (.UninterpretedCall u [] (ps.map .Variable)) R.program from
            ⟨pts, rt, hfl⟩) hv
        rw [eval_unint_sem hO (eval_vars_sem (Inox.Lowered.bind_lookups hnd hbs))] at hb
        have hsv := gf_unint_ofTy_sem hO hTW hit hi hpr hb
        have hm := Inox.Lowered.mem_of_lookup hl
        obtain ⟨-, hT, hυc, hmc, hcs0, hfp0, hlm0, hlc0, hlf0, hty0, -, -⟩ :=
          gfCheck_spec (hgfnd.2 _ hm)
        exact ⟨has_primK hU hsv, _, gf_graph hgfnd.1 hm hi hT hυc hmc hcs0 hfp0 hlm0 hlc0 hlf0 hty0,
          gfFn_eq_sem hO hb hsv⟩
      · cases h
    have hGFs : SemCalls (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (L.sig R) (codesT O R.program cd)
        (CodeTy O R L) (linkCT O cd R L) :=
      ⟨hGFs0, app_link_sem (cd := cd) (CT := linkCT O cd R L) hO hTW hCC rfl hdm hψ hψr hgtc hwac
        hC.ctorInj (dataFo_link L R)⟩
    -- the typing symbols of refinements are answered by the typing of their types
    have hTI : ∀ t T b0 rs, (L.sig R).tysI t = some T → refChainB T = some (b0, rs) →
        ∃ gt, appGraph cd O R L (codesT O R.program cd) (dataOf r) t = some gt ∧
          ∀ v, WitV.WitV0 v b0 → ∃ b, gt [v] = .Ok (.BoolV b) ∧
            (b = true → O.has_type R.program (.Env [] []) v T = true) := by
      intro t T b0 rs h hrs
      obtain ⟨t0, hf⟩ := tysKept_spec h hrs
      refine ⟨_, tysGraph_appGraph (cd := cd) (D := dataOf r) (O := O) (C := codesT O R.program cd) htys
        t t0 (primK b0) T hf, fun v hv => ⟨_, rfl, fun hb => ?_⟩⟩
      have hb := @of_decide_eq_true _ (Classical.propDecidable _) hb
      obtain ⟨v', htr, hat⟩ := hb
      obtain ⟨u, hut, huk⟩ := (typingAt_iff (show (primK b0).noFn = true by cases b0 <;> rfl)).mp hat
      have hu := witV0_of_has hO (refChainB_kept hrs) (refChain_types hO hTW T b0 rs hrs hut).1
      obtain rfl : v' = u := vk_primLike_eq (primK_primLike b0) huk
      obtain rfl := trV_inj_kept hu hv htr
      exact hut
    -- the closed lambdas that the link names by constants
    have hlc : ∀ p ∈ L.lm, lamCheck R L p = true := by
      intro p hp
      have h := hfnT
      simp only [fnTCheck, Bool.and_eq_true, List.all_eq_true] at h
      have h' := h.1.1.1 p (hLlm ▸ hp)
      obtain ⟨c0, ps0, b0, h0⟩ := p
      simp only [lamCheck] at h' ⊢
      rw [hLfnT, hLap, hLla] at h'
      rcases hLL with rfl | rfl <;> exact h'
    -- the lambdas that are those of their constants up to the names of the variables they bind
    have hlrc : ∀ p ∈ L.lr, lrCheck R L p = true := by
      have h := hfnT
      simp only [fnTCheck, Bool.and_eq_true, List.all_eq_true] at h
      rcases hLL with rfl | rfl <;> exact h.1.2.2.2
    have hLams : ∀ c ps0 b0 k, (L.sig R).lams c = some (ps0, b0, k) →
        letsIn ps0 ((L.sig R).lamDefs c) = true ∧ ∀ vs ws,
        List.Forall₂ (fun p v => ∃ w, lookup_var vs p.1 = .Ok w ∧
          LamArgV (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L) c p.1 w v)
          ((L.sig R).lamArgs c) ws →
        ∃ (h0 : Id) (Ts : List Ty) (U : Ty) (vs2 : List Binding),
          (L.lm.lookup c <|> (L.lc.lookup c <|> L.lf.lookup c)) = some (ps0, b0, h0) ∧
          L.appTy R h0 = some (.FunctionType Ts U) ∧
          LamWf R (L.laCtx R ((L.la.lookup c).getD []))
            (letsE ((L.sig R).lamDefs c) (.Lambda ps0 b0)) (.FunctionType Ts U) ∧
          LamWf R (L.laCtx R ((L.la.lookup c).getD [])) (.Lambda ps0 (letsE ((L.sig R).lamDefs c) b0)) (.FunctionType Ts U) ∧
          (∀ p ∈ L.laCtx R ((L.la.lookup c).getD []), ∃ a, lookup_var vs p.1 = .Ok a) ∧
          EnvRel (fun T a b => TCV O R.program T a ∧
            chainCodeT O R.program T a = chainCodeT O R.program T b) (L.laCtx R ((L.la.lookup c).getD [])) vs vs2 ∧
          ∀ f, FunPlain O R (.FunctionType Ts U) f →
            cd (.FunctionType Ts U) f = cd (.FunctionType Ts U)
              (letsFn O R.program ((L.sig R).lamDefs c) ps0 b0 vs2) →
            Has (L.sig R).kinds (CodeTy O R L) k f ∧
            ∃ v', (VK (L.sig R).cmap (codesT O R.program cd) k f v' (linkCT O cd R L) ∧
              ∃ gc, appGraph cd O R L (codesT O R.program cd) (dataOf r) c = some gc ∧ gc ws = .Ok v') ∧
              ∀ h n, k = .fn h n → ∃ qs, v' = mkClo h qs (cd (L.dTy R h) f) := by
      intro c ps0 b0 k hl
      -- a lambda of the link, whose closures `W` makes of their codes
      obtain ⟨h0, W, hlk0, hmem, hok, hgr, hHas, hVK, hW⟩ : ∃ (h0 : Id) (W : Int → Value),
          (L.lm.lookup c <|> (L.lc.lookup c <|> L.lf.lookup c)) = some (ps0, b0, h0) ∧
          (c, ps0, b0, h0) ∈ L.lm ++ (L.lc ++ L.lf) ∧ LamTOk R L c ps0 b0 h0 ∧
          appGraph cd O R L (codesT O R.program cd) (dataOf r) c = some (fun ws =>
            .Ok (W (cd (L.dTy R h0) (letsFn O R.program ((L.ld.lookup c).getD []) ps0 b0
              (zipB (((L.la.lookup c).getD []).map Prod.fst)
                (decArgs (L.decs O cd R ((L.la.lookup c).getD [])) ws)))))) ∧
          (∀ v, CodeTy O R L h0 v → Has (L.sig R).kinds (CodeTy O R L) k v) ∧
          (∀ ps b e j B, codesAt (linkCT O cd R L) h0 (codesT O R.program cd) j = some B → B (.ClosureV ps b e) →
            VK (L.sig R).cmap (codesT O R.program cd) k (.ClosureV ps b e) (W j) (linkCT O cd R L)) ∧
          ∀ h n, k = .fn h n → h = h0 ∧ ∃ qs, ∀ j, W j = mkClo h qs j := by
        simp only [Link.sig] at hl
        cases hlk : L.lm.lookup c with
        | some q =>
          obtain ⟨ps, b, h⟩ := q
          rw [hlk] at hl
          obtain ⟨rfl, rfl, rfl⟩ : ps = ps0 ∧ b = b0 ∧ LK.fn h ps.length = k := by
            simpa using hl
          have hmem := Inox.Lowered.mem_of_lookup hlk
          obtain ⟨-, -, -, hTn, hυc, hmc, hcsc', -, -, -, hwit, hnd⟩ := lamFree_spec (hlmc _ hmem)
          obtain ⟨hld, hok⟩ := lamTOk_of_lm hwit hnd (hlc _ hmem)
          refine ⟨h, mkClo h (Inox.Lowered.fnParams ps.length), rfl, List.mem_append_left _ hmem, hok, ?_,
            fun _ h => .fn h, fun ps b e j B hj hb =>
            ⟨j, _, .mk hj hb, rfl, Inox.Lowered.fnParams_nodup _,
              Inox.Lowered.fnParams_length _⟩, fun _ _ he => by cases he; exact ⟨rfl, _, fun _ => rfl⟩⟩
          rw [lam_graph hlk hTn hυc hmc hcsc', hld]
          simp only [Option.getD_none, letsFn_nil hO]
          rfl
        | none =>
          rw [hlk] at hl
          obtain ⟨⟨ps, b, h⟩, hl', he⟩ : ∃ q, (L.lc.lookup c <|> L.lf.lookup c) = some q ∧
              (q.1, q.2.1, LK.code q.2.2) = (ps0, b0, k) := Option.map_eq_some_iff.mp hl
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
          cases hlk2 : L.lc.lookup c with
          | some q =>
            obtain rfl : q = (ps, b, h) := by simpa [hlk2] using hl'
            have hmem := Inox.Lowered.mem_of_lookup hlk2
            obtain ⟨-, -, -, hTn, hυc, hmc, hcsc', -, -, -, hlmn, hfpc, -⟩ :=
              lcCheck_spec (hlcc _ hmem)
            exact ⟨h, _, rfl, List.mem_append_right _ (List.mem_append_left _ hmem),
              lamTOk_of_lc (hlcc _ hmem), lf_graph hl' hTn hυc hmc hcsc' hlmn hfpc,
              fun _ h => .code h, fun _ _ _ _ _ hj hb => Inox.Lowered.vk_code_of hj hb, fun _ _ he => by cases he⟩
          | none =>
            have hlf : L.lf.lookup c = some (ps, b, h) := by simpa [hlk2] using hl'
            have hmem := Inox.Lowered.mem_of_lookup hlf
            obtain ⟨-, hTn, hυc, hmc, hcsc', -, -, hlmn, -, hfpc, -⟩ :=
              lfCheck_spec (hlfc _ hmem)
            exact ⟨h, _, hlf, List.mem_append_right _ (List.mem_append_right _ hmem),
              lamTOk_of_lf (hlfc _ hmem), lf_graph hl' hTn hυc hmc hcsc' hlmn hfpc,
              fun _ h => .code h, fun _ _ _ _ _ hj hb => Inox.Lowered.vk_code_of hj hb, fun _ _ he => by cases he⟩
      obtain ⟨hwit, hnd, hds, Ts, U, hT, hwf, hwf'⟩ := hok
      refine ⟨hds, fun vs ws hws => ?_⟩
      have hCapI := capInj_link hC
      replace hws : List.Forall₂ (fun p v => ∃ w, lookup_var vs p.1 = .Ok w ∧
        LamArgV (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L) c p.1 w v)
          ((L.la.lookup c).getD []) ws := hws
      generalize has : (L.la.lookup c).getD [] = as at hws hwit hnd hgr hwf hwf' ⊢
      -- the values decoded from the codes of the captured values have the codes of these
      have hdec := lamArgs_dec (O := O) (cd := cd) (Cd := CodeTy O R L)
        (fun _ _ h => codeTy_clo h) (fun _ _ h => codeTy_tcv h) hCapI hws
      have hrel : EnvRel (fun T a b => TCV O R.program T a ∧
          chainCodeT O R.program T a = chainCodeT O R.program T b) (L.laCtx R as) vs
          (zipB (as.map Prod.fst) (decArgs (L.decs O cd R as) ws)) := by
        intro x T hx
        obtain ⟨p, hp, rfl, hTp⟩ := ibVarTy_map hx
        obtain ⟨d, ⟨u, hu, hc⟩, hd⟩ := lookup_zipB hdec hnd p hp
        refine .inl ⟨u, d, hu, hd, ?_⟩
        rcases hc with ⟨hn, hk, rfl⟩ | ⟨g, hs, hcd, j, hcu, hcv⟩
        · rcases hwit p hp with ⟨-, hlT⟩ | ⟨g', _, _, hg', -⟩
          · obtain ⟨T0, hT0⟩ := Option.isSome_iff_exists.mp hlT
            obtain rfl : T = T0 := by rw [← hTp, hT0]; rfl
            exact ⟨lamArg_tcv hn hT0 hk, rfl⟩
          · rw [hn] at hg'; cases hg'
        · rcases hwit p hp with ⟨hn', -⟩ | ⟨g', Ts', U', hg', hA, hlt⟩
          · rw [hs] at hn'; cases hn'
          · have hgg : g = g' := Option.some.inj (hs.symm.trans hg')
            subst hgg
            obtain ⟨T0, hAT, hfu, -⟩ := hcd
            rw [hA] at hAT
            cases hAT
            obtain rfl : T = .FunctionType Ts' U' := by rw [← hTp, hlt]; rfl
            refine ⟨hfu.2, ?_⟩
            -- the two function values that the code stands for are of one class
            have hcl := hcu.csame hCC.1 hcv
            simp only [Link.dTy, hA, Option.getD_some] at hcl
            exact chainCodeT_eq hcl
      refine ⟨h0, Ts, U, _, hlk0, hT, hwf, hwf', fun p hp => ?_, hrel, fun f hf hcf => ?_⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        obtain ⟨_, u, h, _⟩ := forall₂_mem hws q hq
        exact ⟨u, h⟩
      · have hdT : L.dTy R h0 = .FunctionType Ts U := by simp only [Link.dTy, hT, Option.getD_some]
        have hcd := codeTy_lam hO hTW hT hf hmem
        obtain ⟨ps1, b1, e1, rfl⟩ := codeTy_clo hcd
        obtain ⟨B0, hB0, hb0⟩ := codesAt_cd (O := O) (cd := cd) (R := R) (L := L) (h := h0)
          (T := L.dTy R h0) rfl (.ClosureV ps1 b1 e1)
        rw [hdT, hcf] at hB0
        refine ⟨hHas _ hcd, _, ⟨hVK _ _ _ _ _ hB0 hb0, _, hgr, by rw [hdT]; rfl⟩, fun h n hk => ?_⟩
        obtain ⟨rfl, qs, hq⟩ := hW h n hk
        exact ⟨qs, by rw [hq, hdT, hcf]⟩
    have hLift : LiftOk (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L)
        (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program := by
      intro c ps0 b0 k hl
      obtain ⟨hds, h⟩ := hLams c ps0 b0 k hl
      refine ⟨hds, fun vs ws hws => ?_⟩
      obtain ⟨_, Ts, U, vs2, -, -, hwf, hwf', hb, hrel, h⟩ := h vs ws hws
      obtain ⟨hf, hc⟩ := lamWf_letsFn hO hTW hwf hwf' hb hrel
      obtain ⟨h1, v', h2, -⟩ := h _ hf hc
      exact ⟨h1, v', h2⟩
    -- the closures of lambdas, those that apply them with their codes
    have hLam' : ∀ c ps b k, (L.sig R).NamesLam c ps b k → ∀ env,
        ∀ ws, List.Forall₂ (fun p v => ∃ w, lookup_var (env_vars env) p.1 = .Ok w ∧
            LamArgV (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L) c p.1 w v)
          ((L.sig R).lamArgs c) ws →
        ∀ fuel v, feval noGraph O R.program fuel env (letsE ((L.sig R).lamDefs c) (.Lambda ps b)) =
            .Ok v →
        Has (L.sig R).kinds (CodeTy O R L) k v ∧
          ∃ v', (VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L) ∧
            ∃ gc, appGraph cd O R L (codesT O R.program cd) (dataOf r) c = some gc ∧
              gc ws = .Ok v') ∧
            ∀ h n, k = .fn h n → ∃ qs, v' = mkClo h qs (cd (L.dTy R h) v) := by
      rintro c ps1 b1 k ⟨ps0, b0, hl, hren⟩ env ws hws fuel v hv
      obtain ⟨tys, vs⟩ := env
      obtain ⟨h0, Ts, U, vs2, hlk0, hT, hwf, hwf', hb, hrel, h⟩ := (hLams c ps0 b0 k hl).2 vs ws hws
      rcases hren with hren | hren
      · cases hren
        obtain ⟨hf, m, v', hv', hc⟩ := lamWf_val hO hTW hwf hb hrel
          (Inox.Truth.feval_sound_guarded hO hTW hv)
        exact h _ hf (by rw [letsFn_eq hO hv']; exact hc)
      -- the closure is that of the lambda of the constant over the same captured values, up to the
      -- names of the variables that they bind
      obtain ⟨q, hqf, he⟩ := List.mem_map.mp hren
      obtain ⟨hq, hqc⟩ := List.mem_filter.mp hqf
      clear hqf
      obtain ⟨c', q⟩ := q
      obtain rfl : c' = c := by simpa using hqc
      obtain rfl : q = (ps1, b1) := he
      obtain ⟨hld, hsc1, ha, Ts1, U1, hT1, hwf1⟩ := lrCheck_spec (hlrc _ hq) hlk0
      obtain ⟨rfl, rfl⟩ : Ts1 = Ts ∧ U1 = U := by
        have := hT1.symm.trans hT
        simpa using this
      have hds : (L.sig R).lamDefs c' = [] := by simp only [Link.sig, hld, Option.getD_none]
      rw [hds] at hwf hv h
      simp only [letsE, List.foldr_nil] at hwf hv
      have hev := Inox.Truth.feval_sound_guarded hO hTW hv
      obtain rfl : Value.ClosureV ps1 b1 (capture (.Env tys vs) (.Lambda ps1 b1)) = v := by
        simpa only [eval, Result.Ok.injEq] using hev
      have clo : ∀ ps b, eval O R.program true 0 (.Env [] vs) (.Lambda ps b) =
          .Ok (.ClosureV ps b (capture (.Env [] vs) (.Lambda ps b))) := fun ps b => by
        simp only [eval]
      have hf := (lamWf_val hO hTW hwf1 hb hrel hev).1
      have hf1 := (lamWf_val hO hTW hwf1 hb hrel (clo ps1 b1)).1
      obtain ⟨hf0, m, v', hv', hc⟩ := lamWf_val hO hTW hwf hb hrel (clo ps0 b0)
      refine h _ hf ?_
      rw [letsFn_eq hO (ds := []) hv']
      refine Eq.trans (chainCodeT_eq (.trans
        (.step ⟨tr_self_of_funPlain hf, tr_self_of_funPlain hf1, .inr (ev_lam_tys hsc1 tys [] _)⟩)
        (.step ⟨tr_self_of_funPlain hf1, tr_self_of_funPlain hf0, .inr
          (Inox.Alpha.lamAlpha_ev ha fun x h1 h0 => (Inox.Canon.lookup_sort_trim h1 vs).trans
            (Inox.Canon.lookup_sort_trim h0 vs).symm)⟩))) hc
    have hLam : LamOk (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L)
        (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program := by
      intro c ps b k hl env ws hws fuel v hv
      obtain ⟨h1, v', h2, -⟩ := hLam' c ps b k hl env ws hws fuel v hv
      exact ⟨h1, v', h2⟩
    have hLamC : ValuesOk (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L)
        (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program := ⟨hLam, valKinds_graph hO hTW htys⟩
    have hfacts' : ∀ n : Int, ∀ f ∈ R.facts, f.Holds O R.program n (Env.Env [] bs) := by
      intro n f hf
      rcases List.mem_append.mp hf with hf | hf
      · obtain ⟨p, _, hpf⟩ := List.mem_filterMap.mp hf
        obtain ⟨T, hT, hpf⟩ := Option.bind_eq_some_iff.mp hpf
        split at hpf
        · cases hpf
        · next hft =>
          cases hpf
          obtain ⟨v, hv1, hv2⟩ := bind_lookup_typed R.vars vs bs hbs hvs p.1 T hT
          refine ⟨v, hv1, ?_⟩
          cases hsk : smKind L.τ (L.ds R) T with
          | some _ => exact typed_of_sm (τ := L.τ) (ds := L.ds R) hv2 (by simp [hsk])
          | none => exact typed_of_not_fun' hv2 (hpd p.1 T hT (by simpa using hft) hsk)
      · obtain ⟨p, _, hpf⟩ := List.mem_filterMap.mp hf
        obtain ⟨T, hT, hpf⟩ := Option.bind_eq_some_iff.mp hpf
        split at hpf
        · next hpT =>
          cases hpf
          obtain ⟨v, hv1, hv2⟩ := bind_lookup_typed R.vars vs bs hbs hvs p.1 T hT
          exact ⟨v, hv1, primValue_of_typed hpT (typed_of_not_fun hv2 (by simp [hpT]))⟩
        · cases hpf
    -- the constraints of the input after their steps hold too, which the query may assume
    have hFin : ∀ e ∈ R.final, ∃ m,
        ftruth noGraph O R.program m (.Env [] bs) e = .Ok true := by
      intro e he
      obtain ⟨e0, he0, hfe⟩ := List.mem_map.mp he
      obtain ⟨n1, hn1⟩ := hsol e0 he0
      have := finalOf_refines hO hTW R e0 _ _ _ (hfacts' n1) hn1
      rwa [hfe] at this
    have hRCw : RefCtors R.funs R.ctors R.sorts (L.sig R).ctors (dataOf r) (L.refinements R)
        (invLowFn R r L0) L.μ := by
      have ht := htyped
      simp only [typedCheck, Bool.and_eq_true, List.all_eq_true] at ht
      obtain ⟨⟨hrc, -⟩, -⟩ := ht
      rw [hLc, hLrefs, hLμ] at hrc
      exact refCtors_of (K := (L.sig R).cmap) hrc
    -- the variables of the query that witness parameters of sorts have witnesses
    have hAWadt : ∀ y, adtWitOk R L y = true → ∃ v, (y, v) ∈ AW := by
      intro y hy
      simp only [adtWitOk, List.any_eq_true] at hy
      obtain ⟨q, hq, e, he, hqy⟩ := hy
      obtain ⟨N, hN⟩ := hFin _ hq
      obtain ⟨ps, body, rfl, hF⟩ := conjNegs_false hN he
      obtain ⟨hp, -⟩ := witness_spec hO (forall_false hO hF)
      simp only [List.any_eq_true, beq_iff_eq] at hqy
      obtain ⟨⟨y', T⟩, hm, rfl⟩ := hqy
      obtain ⟨v, hv⟩ := named_of_keys hO hTW (L.wg R) L.ω hp (List.mem_map.mpr ⟨_, hm, rfl⟩)
      refine ⟨v, List.mem_flatMap.mpr ⟨.Forall ps body, ?_, ?_⟩⟩
      · exact List.mem_flatMap.mpr ⟨_, hq, conjNegs_topEx he⟩
      · simp only [witsC, wits, List.mem_append]
        exact .inl hv
    have hAWsub : List.Sublist (AW.map Prod.fst) ((L.wkeys R).map Prod.fst) :=
      flatMap_sub fun e _ => witsC_sub O (L.wg R) L.ω _ e
    have hnd' := of_decide_eq_true hnd
    have hwkN : ((L.wkeys R).map Prod.fst).Nodup := hnd'
    have hgkF : ∀ k ∈ L.gkeys R, ¬ CodedShape k.2 := by
      rintro ⟨y, T⟩ hk ((⟨_, _, hT⟩ | ⟨_, _, hT⟩) | ⟨_, _, hT⟩) <;> (simp only at hT; subst hT; simpa using hgk _ hk)
    have hAWnd : (AW.map Prod.fst).Nodup := hAWsub.nodup hnd'
    have hAWty : ∀ p ∈ AW, ∃ T, (p.1, T) ∈ L.wkeys R ∧ AWitV O R.program p.2 T := by
      intro p hp
      obtain ⟨e, he, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨T, hT, hw⟩ := witsC_ty hO hTW (L.wg R) L.ω _ e rfl p hp
      exact ⟨T, List.mem_flatMap.mpr ⟨e, he, hT⟩, hw.toFalse⟩
    have hAWnone : ∀ y, (L.wkeys R).lookup y = none → AW.lookup y = none := by
      intro y hy
      cases hA : AW.lookup y with
      | none => rfl
      | some v =>
        have hm : y ∈ (L.wkeys R).map Prod.fst :=
          hAWsub.subset (List.mem_map.mpr ⟨(y, v), Inox.Lowered.mem_of_lookup hA, rfl⟩)
        obtain ⟨⟨y', T⟩, hm', hy'⟩ := List.mem_map.mp hm
        simp only at hy'
        subst hy'
        obtain ⟨b, hb, _⟩ := lookup_of_mem hm'
        simp only at hb
        rw [hb] at hy
        cases hy
    -- the witnesses that the query leaves out
    have hgnd' := of_decide_eq_true hgnd
    rw [List.map_append] at hgnd'
    have hAWgsub : List.Sublist (AWg.map Prod.fst) ((L.gkeys R).map Prod.fst) :=
      flatMap_sub fun e _ => witsC_sub O (L.wg R) L.ωg _ e
    have hAWgnd : (AWg.map Prod.fst).Nodup := hAWgsub.nodup (List.nodup_append.mp hgnd').2.1
    have hAWgty : ∀ p ∈ AWg, ∃ T, (p.1, T) ∈ L.gkeys R ∧ AWitV O R.program p.2 T := by
      intro p hp
      obtain ⟨e, he, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨T, hT, hw⟩ := witsC_ty hO hTW (L.wg R) L.ωg _ e rfl p hp
      exact ⟨T, List.mem_flatMap.mpr ⟨e, he, hT⟩, hw.toFalse⟩
    have hAWgnone : ∀ y, (L.gkeys R).lookup y = none → AWg.lookup y = none := by
      intro y hy
      cases hA : AWg.lookup y with
      | none => rfl
      | some v =>
        have hm : y ∈ (L.gkeys R).map Prod.fst :=
          hAWgsub.subset (List.mem_map.mpr ⟨(y, v), Inox.Lowered.mem_of_lookup hA, rfl⟩)
        obtain ⟨⟨y', T⟩, hm', hy'⟩ := List.mem_map.mp hm
        simp only at hy'
        subst hy'
        obtain ⟨b, hb, _⟩ := lookup_of_mem hm'
        simp only at hb
        rw [hb] at hy
        cases hy
    have hwg : ∀ y T, (L.wkeys R).lookup y = some T → (L.gkeys R).lookup y = none := by
      intro y T hy
      cases hG : (L.gkeys R).lookup y with
      | none => rfl
      | some U =>
        exact absurd rfl ((List.nodup_append.mp hgnd').2.2 _
          (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hy, rfl⟩) _
          (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hG, rfl⟩))
    have hAWw : ∀ y T, (L.wkeys R).lookup y = some T →
        awVal cd R L (AW ++ AWg) y = awVal cd R L AW y := by
      intro y T hy
      simp only [awVal, List.lookup_append, hAWgnone y (hwg y T hy), Option.or_none]
    have hlen : ∀ y ps b h, L.lm.lookup y = some (ps, b, h) →
        L.fnT.lookup h = some ps.length := by
      intro y ps b h hl
      have h' := hlc _ (Inox.Lowered.mem_of_lookup hl)
      simp only [lamCheck, Bool.and_eq_true, beq_iff_eq] at h'
      exact h'.1.2
    have hvs' := noInput_hasV (AW := AW) (sk := sk) hO hTW hsrc hlinkL hinst hLap hLμ hLτ hLτs hLed hLfg hLna hlen hg hpd hRCw hnd' hAWty
      hAWadt
    -- the values of the variables of the query are of their types in the program of Logos
    have hg2 : ∀ x T y, R.vars.lookup x = some T → L.pre y = some x →
        ∃ v, lookup_var bs x = .Ok v ∧ ((OfTy R.ctors R.sorts T v ∧
          HasNA O R.program T v ∧ isFnTy T = false) ∨
        (FunPlain O R T v ∧ ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true)) ∧
          g y = if isFunArrow T then L.fnVal x (cd (L.xCodeTy R x) v)
            else tdWrap (L.td.lookup y) T (lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ (L.ds R) T v) := by
      intro x T y hx hy
      obtain ⟨v, hv1, hv2⟩ := bind_lookup_typed R.vars vs bs hbs hvsI x T hx
      exact ⟨v, hv1, hv2, by simp only [g, queryVal, hy, hx, hv1]⟩
    -- the refinements of results of calls that the lowering assumes hold, and the functions
    -- whose bodies assume none are lowered without them
    have hRef : ∀ f xs y pred, (L.sig R).urefs.lookup f = some (xs, y, pred) → ∀ c g ks k,
        (L.sig R).unints f = some (c, g) → (L.sig R).apps g = some (ks, k) → ∀ fuel vs v,
        Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) →
        unintEval O R.program fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
          feval noGraph O R.program fuel0 (.Env [] (.Binding y v :: bs)) pred =
            .Ok (.BoolV true) ∧
          ∀ t, (L.sig R).rtyp f = some t → Inox.Encoded.IsPrim v = true ∧
            ∃ gt, appGraph cd O R L (codesT O R.program cd) (dataOf r) t = some gt ∧
              gt [v] = .Ok (.BoolV true) := by
      intro f xs y pred hr
      rw [show (L.sig R).urefs = L.ur from rfl] at hr
      rcases hLur with h0 | h0
      · rw [h0] at hr; cases hr
      · rw [h0] at hr
        intro c g ks k hu hg fuel vs v hHas hv
        have hr' := hr
        obtain ⟨fuel0, bs, hbs, hp, hof⟩ := ref_holds hO _hRsp hTW hit hυ hψ f xs y pred hr c g ks k
          hu hg fuel vs v hHas hv
        refine ⟨fuel0, bs, hbs, hp, fun t ht => ?_⟩
        obtain ⟨f', ps, B, hfd, -⟩ := refsOf_spec hr'
        exact rtyp_graph hO hTW htys hfd ht (hof _ _ _ hfd)
    -- under partial functions, the graph gets stuck where the applications and the calls of
    -- uninterpreted functions of the input do
    have hPS : Inox.Lowered.PartialOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
        (linkProgram R r L0) (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) := by
      intro hp
      have hpt : R.total = false := by
        cases ht : R.total
        · rfl
        · simp [InputRead.program, partialFns, ht] at hp
      refine ⟨by simp [Link.sig, hpt], hAppS, fun f c g h => ?_, fun f θ c g h => ?_⟩
      · simp only [Link.sig] at h
        split at h
        · next c0 g0 hc hg hp =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hfn, hθ⟩ := plainFn_spec hp
          obtain ⟨gc, hgc, hgcv, hS⟩ := hUnGS f c0 g0 [] hc hg (by rw [hθ]; rfl)
          rw [hfn] at hgcv hS
          exact ⟨gc, _, hgc, hgcv, fun t ht => utyp_graph hO hTW hit htys ht,
            fun fuel vs hst => hS fuel vs (by rw [unintEval_at]; exact hst)⟩
        · cases h
      · simp only [Link.sig] at h
        split at h
        · next n hn =>
          obtain ⟨rfl, hθ⟩ := fkey_spec hn
          split at h
          · next c0 g0 hc hg =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨gc, hgc, hgcv, hS⟩ := hUnGS n c0 g0 θ hc hg (by rw [hθ]; rfl)
            exact ⟨gc, _, hgc, hgcv, hS⟩
          · cases h
        · cases h
    have hBase : (L.sig R).urefs ≠ [] →
        BaseSound (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (linkProgram R r L0)
          (codesT O R.program cd) (CodeTy O R L)
          (L.sig R) (linkCT O cd R L) := fun _ =>
      base_sound hO hTW hFb hC (fun f o g ks k h => hGf f o g ks k (rfuns_funs h).1) hApp hUn hUnT hGF hLamC hInl hPS
    have hMerge : Inox.Lowered.MapsOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
        (linkProgram R r L0) (L.sig R) := by
      refine ⟨fun g kk h => ?_, fun g h => ?_, fun g o h => ?_⟩
      rotate_right
      · -- a free function that an operation on floating-point numbers is lowered to calls of
        simp only [Link.sig] at h
        cases hq : L.fps.find? (·.1 == g) with
        | none => simp [hq] at h
        | some q =>
          simp [hq] at h
          subst h
          have he0 : q.1 = g := by simpa using List.find?_some hq
          obtain ⟨-, hT, hυc, hmc, hcs0, hlm, -, -⟩ := fpCheck_spec (g := q.1) (o := q.2)
            (hfpc _ (List.mem_of_find?_eq_some hq))
          rw [he0] at hT hυc hmc hcs0 hlm
          exact Inox.Lowered.fpOk_graph (fp_graph hq hT hυc hmc hcs0 hlm)
      swap
      · -- a free function that constant maps are lowered to calls of
        obtain ⟨c0, hc0⟩ : ∃ c0, L.cs.find? (·.1 == g) = some c0 := by
          rcases h' : L.cs.find? (·.1 == g) with _ | c0
          · obtain ⟨c, hc, he⟩ := List.any_eq_true.mp h
            exact absurd he (by simpa using List.find?_eq_none.mp h' _ hc)
          · exact ⟨c0, h'⟩
        have he0 : c0.1 = g := by simpa using List.find?_some hc0
        obtain ⟨-, -, hT, hυc, hmc, -, -⟩ := constCheck_spec (g := c0.1) (K := c0.2.1)
          (V := c0.2.2) (hcsc _ (List.mem_of_find?_eq_some hc0))
        rw [he0] at hT hυc hmc
        exact Inox.Lowered.constOk_graph (const_graph hc0 hT hυc hmc)
      simp only [Link.sig, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨m, hm, hg, hkm⟩ := h
      subst hg
      obtain ⟨⟨e, he, hen⟩, ⟨p1, p2, p3, x, hfun, hx1, hx2, hx3, h12, h13, h23, -, hcs, -⟩, -, -,
        hTh, hTc, hυm, hmc, -, -⟩ := mergeCheck_spec (hmgc _ hm)
      have hmk := Inox.MergeFn.mergeKeyP_of_match hkm hcs
      have hne := hC.noEq
      rw [hLp0] at hne ⊢
      exact Inox.MergeFn.merge_ok hO hTW hne hfun (hen ▸ hGe e he)
        (merge_graphH hm hTh fun q hq => (hυm q hq).1)
        (merge_graphC hm hTc (fun q hq => (hυm q hq).2) hmc) rfl
        hx1 hx2 hx3 h12 h13 h23
        (fun env w hw => by
          unfold linkProgram programWithR at hw
          exact Inox.MergeFn.keyV_of_has_type_mergeKey hO hmk
            (fun t x h => lookup_sort_noEq h) env w hw)
        (fun env w => by
          unfold linkProgram programWithR
          exact Inox.MergeFn.wf_mergeKey hO hmk (fun t x h => lookup_sort_noEq h) env w)
    -- the functions that the invariants of the sorts of the input are lowered to hold of the
    -- lowerings of their values
    have hIL : InvLow (allCd O R.program cd) O R.program (programWithR (dataOf r) (L.refinements R) r.equations
        (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) (L.sig R).ctors
        (invLowFn R r L0) := by
      have hsrc2 := hsrc
      simp only [sourceCheck, Bool.and_eq_true] at hsrc2
      obtain ⟨⟨⟨⟨hD', hS'⟩, hE'⟩, -⟩, -⟩ := hsrc2
      have hFo := foData_of_check hD'
      have hDo := dataOk_of_check hD'
      have hEq : ∀ e ∈ funEqs r, EqBody (appGraph cd O R L (codesT O R.program cd) (dataOf r))
          (programWithR (dataOf r) (L0.refinements R) r.equations
            (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) (dataOf r) (sigsR r) e :=
        fun e he => by
          obtain ⟨he, hp⟩ := List.mem_filter.mp he
          simp only [Bool.not_eq_true'] at hp
          exact eqBody_of_checkR _ (U := freeSigs r) hDo hFo hS' he
            (eqCheck_of_P (List.all_eq_true.mp hE' e he) hp) (hGe e he)
      have hI0 : invLowFn R r L0 = invLowFn R r L := by
        rcases hLL with rfl | rfl <;> rfl
      have := invLow_sound (C := codesT O R.program cd) (Cd := CodeTy O R L) (cd := allCd O R.program cd) hO hTW hBI hIH hF hC
        hGf hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS rfl (sigOk_of_check hDo hFo hS') hEq hdm
        (hLrefs ▸ hRCw) (codesT_all (O := O) (P := R.program) cd)
        (fun _ _ _ _ hd ht hvr => vk_of_vr_df (Cd := CodeTy O R L) (sig_plain L R)
              (fun _ _ h => codeTy_clo h) (dsorts_notRich (tps := []) hd)
          hvr (dsorts_has (tps := []) hO hTW hd rfl ht)
          (.noClo (dsorts_noCloT (tps := []) hO hTW hd rfl ht)))
        (fun _ _ _ hd ht => dsorts_has (tps := []) hO hTW hd rfl ht)
      rw [hI0, ← hLrefs]
      exact this
    -- as do those of the lowerings of the values of the sorts lowered along the types of their fields
    have hILA : L.kdOk R = true → InvLowA O R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ L.kdom
        R.program (programWithR (dataOf r) (L.refinements R) r.equations
          (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) (invLowFnA R r L0) := by
      intro hkd
      have hsrc2 := hsrc
      simp only [sourceCheck, Bool.and_eq_true] at hsrc2
      obtain ⟨⟨⟨⟨hD', hS'⟩, hE'⟩, -⟩, -⟩ := hsrc2
      have hFo := foData_of_check hD'
      have hDo := dataOk_of_check hD'
      have hEq : ∀ e ∈ funEqs r, EqBody (appGraph cd O R L (codesT O R.program cd) (dataOf r))
          (programWithR (dataOf r) (L0.refinements R) r.equations
            (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) (dataOf r) (sigsR r) e :=
        fun e he => by
          obtain ⟨he, hp⟩ := List.mem_filter.mp he
          simp only [Bool.not_eq_true'] at hp
          exact eqBody_of_checkR _ (U := freeSigs r) hDo hFo hS' he
            (eqCheck_of_P (List.all_eq_true.mp hE' e he) hp) (hGe e he)
      have hI0 : invLowFnA R r L0 = invLowFnA R r L := by
        rcases hLL with rfl | rfl <;> rfl
      rw [hI0, ← hLrefs]
      intro s g hg hd T E w hw hres hof E1 y
      obtain ⟨E2, hw2⟩ := has_type_adt_resolved hO hTW _ T E w (Nat.lt_succ_self _) hw hres
      exact invLowW_sound (C := codesT O R.program cd) (Cd := CodeTy O R L) hO hTW hBI hIH hF hC
        hGf hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS rfl (sigOk_of_check hDo hFo hS') hEq
        s g hg E2 w _ hw2 (kdom_has hkd hd hof) (kdom_vk hC.ctorInj hkd hd (rep_self hof))
        (fun B hB => tyEq_eq _ _ _ hB ▸ kdom_hasV hFo hrm hkd hd (rep_self hof)) E1 y
    have hvsT' := noInput_typed (AW := AW) (sk := sk) hO hTW hTQ htyped hlinkL hLc hLrefs hLμ hLτ hLτs hLed hLfg hLkd hLfnT hLp0
      hFb0 hg2 hDH hC hRCw (invLow_of_all hIL)
      (dataOk_of_check (by simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) (foData_of_source hsrc) hILA hnd' hAWty hAWadt
    have hbodies := noInput_bodies hsrc hlinkL hLp0 hFb0 hGsome (fun p hp => by
      obtain ⟨c0, ps0, b0, h0⟩ := p
      exact (lcCheck_spec (hlcc _ hp)).2.2.2.2.2.2.2.2.2.1) hlfc
    have hRr : RrOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) (sigsR r)
        (resultRefsOf R r L0) := by
      unfold resultRefsOf
      rw [hLrr]
      exact rrOk_link hCC.1 hO hTW hit hυ hwac hψ hC.ctorInj
    have hsrc' := hsrc
    simp only [sourceCheck, Bool.and_eq_true] at hsrc'
    have hfo := hfnT
    simp only [fnTCheck, Bool.and_eq_true, List.isEmpty_iff] at hfo
    -- the functions that apply function values are dispatchers in the typing of the link
    have hDisp : ∀ s ∈ freeSigs r, s.app = true →
        AppSig (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) s := by
      intro s hs hsA
      have hD := dataOk_of_check hsrc'.1.1.1.1
      have hF := foData_of_check hsrc'.1.1.1.1
      obtain ⟨b, hp⟩ := exists_zip_left hbodies.1.symm hs
      have h : appSigOk r L s = true := by
        have h0 := hfree _ hp
        cases hsF : s.fail
        · simpa [hsF, hsA] using h0
        · simp [hsF, failSigOk, hsA] at h0
      simp only [appSigOk, Bool.and_eq_true, Bool.not_eq_true',
        List.any_eq_false, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨hnψ, hnψr⟩, hnυ⟩, hnmg⟩, hncs⟩, hnfp⟩, hSD, hps⟩ := h
      split at hps
      · next As B As' hps0 =>
        simp only [Bool.and_eq_true, List.all_eq_true] at hps
        obtain ⟨⟨hAA, hB⟩, hAs⟩ := hps
        cases Inox.Lowered.tysEqB_eq hAA
        cases tyEq_eq _ _ _ hB
        rw [hinst]
        let : FunTyping := mkTyping (linkHs R r L0)
        refine appSig_mk hO (by unfold linkProgram programWithR; rfl) hsA hps0 ?_
          (noFun_app (L0.refinements R) hD hF (freeBodies R r L0) hsrc'.1.1.1.2 hs (by simp [hsA])
            .NoFunctionEquality) ?_ ?_
        · rcases hg : appGraph cd O R L (codesT O R.program cd) (dataOf r) s.name with _ | g
          · rfl
          exfalso
          rcases hGsome _ (by rw [hg]; simp) (hgfs s hs (.inl hsA)) with
            ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨f', hf'⟩ | ⟨m, hm, he⟩ |
            ⟨c, hc, he⟩ | ⟨q', hq', hqe'⟩ | ⟨t, ht, hte⟩ | ⟨q, hq, hqe⟩ | ⟨⟨ty, tk, tT⟩, hty, htye⟩
          rotate_right
          rotate_right
          rotate_right
          · exact absurd ((gtwa_names hgtc hwac ht).2.2 _ hs hte.symm).1 (by simp [hsA])
          · rcases List.mem_append.mp hq with hq | hq
            · rcases List.mem_append.mp hq with hq | hq
              · exact (lamFree_spec (hlmc q hq)).2.2.2.2.2.2.2.2.2.1 _ hs hqe.symm
              · obtain ⟨c0, ps0, b0, h0⟩ := q
                exact (lcCheck_spec (hlcc _ hq)).2.2.2.2.2.2.2.2.2.1 _ hs hqe.symm
            · obtain ⟨c0, ps0, b0, h0⟩ := q
              exact absurd ((lfCheck_spec (hlfc _ hq)).1 _ hs hqe.symm).1 (by simp [hsA])
          · obtain ⟨-, -, -, happ, -⟩ := (tysCheck_spec (htysA _ hty)).1 s hs htye.symm
            exact absurd happ (by simp [hsA])
          · exact hnψ _ hx rfl
          · exact hnψr _ hx rfl
          · exact hnυ _ hf' rfl
          · exact hnmg m hm (by rcases he with he | he <;> simp [he])
          · exact hncs c hc he
          · exact hnfp q' hq' hqe'
        · rintro h ⟨Ts, U, hT, hres⟩
          rw [hLap] at hT
          refine ⟨_, by simp only [appGraph, hT]; rfl, fun j vs v hfr _ hv => ?_⟩
          rw [fitsAt_congr hLμ hLτ hLτs hLed hLfg hLap hLna] at hres
          rcases Bool.or_eq_true_iff.mp hres with hna | hres
          · -- the graph whose results the link doesn't lower is of no dispatcher's type
            exact absurd rfl (naFits_spec hna (List.mem_append_right _ hs) hsA)
          rcases resFits_spec hres with hres | ⟨As1, B1, h1, Ts1, U1, hB1, hU, hT1, hres1⟩
          · rw [fnRes_resOk hres] at hv
            simp only [wrapF] at hv
            exact appFun_ty hdm (foData_of_source hsrc) (dataHasV_link hdm (foData_of_source hsrc) hrm)
              hres _ v hv
          · obtain ⟨A2, B2, rfl, -, -⟩ := fnRes_spec hU
            rw [hB1] at hfr ⊢
            rw [hU] at hv
            simp only [wrapF] at hv
            split at hv
            · next i hi =>
              cases hv
              exact ⟨hfr, h1, _, _, rfl, ⟨Ts1, U1, by rw [hLap]; exact hT1, by
                  rw [fitsAt_congr hLμ hLτ hLτs hLed hLfg hLap hLna]; exact hres1⟩,
                Inox.Lowered.fnParams_nodup _, Inox.Lowered.fnParams_length _⟩
            · next hni =>
              obtain ⟨i, rfl⟩ := appFun_fn _ _ hv
              exact absurd hv (hni i)
        · rintro h ⟨Ts, U, hT, -⟩ g hg j vs vs' h1 h2 he
          rw [hLap] at hT
          simp only [appGraph, hT, Option.some.injEq] at hg
          subst hg
          exact wrapF_congr (appFun_congr argsRel_argsW (sameArgs_of_trV (fun v v' A hA => trV_inj_plain hD hSD v v' A hA)
            (fun A hA' => by
              have := hAs A hA'
              revert this
              cases A <;> simp) h1 h2 he))
      · cases hps
    -- the refinements of the results of the applications of the results of the applications of
    -- the curried variables
    have hRa : RaOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) (sigsR r)
        (Env.Env [] bs') (appRefsOf R r L0) := by
      unfold appRefsOf
      rw [hLar]
      show RaOk _ _ _ _ _ _ ((L.appRefsC R r ++ L.appRefsT R r).filter _)
      rw [List.filter_append]
      refine raOk_append ?_ (raOk_filter ?_)
      swap
      · refine raOk_linkT (bs0 := R.bindsOf vs) hO hCC.1 hTW (fun s hs ha => ?_)
          (fun h ps j As B hnd hlen hH => ?_) ?_
        · -- the functions of the query that apply function values are dispatchers
          exact hDisp s hs ha
        · -- the typing of the link types the closures that call the functions of `fnT`
          obtain ⟨Ts, U, h1, h2⟩ := hH
          rw [hinst]
          exact ⟨h, ps, j, rfl, ⟨Ts, U, by rw [hLap]; exact h1, by
            rw [fitsAt_congr hLμ hLτ hLτs hLed hLfg hLap hLna]; exact h2⟩,
            hnd, hlen⟩
        · -- a variable of the input that the link lowers to a closure is that of the code of
          -- its value
          intro x z h n T' hzx hh hn hfT hvT hfun hfn
          have hctx : L.ctx R x = some (.Variable z, .fn h n) := by
            simp [Link.ctx, hzx, hvT, hfun, hh, hn]
          have hc := hρ (x, z) (Inox.Lowered.mem_of_lookup hzx)
          simp only [hctx, ctxVar, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
          obtain ⟨hpre, y1, hy1, hy⟩ := hc
          obtain ⟨v, hv1, -, hgv⟩ := hg x _ z hvT hpre
          simp only [hfun, ↓reduceIte, fnVal_typed hh hn] at hgv
          have hl := hl' z (List.mem_map.mpr ⟨y1, hy1, hy⟩)
          obtain ⟨v', hv1', hv2'⟩ := bind_lookup_typed
            (Q := fun v T => (OfTy R.ctors R.sorts (sigPlain T) v ∧
              O.has_type R.program (Env.Env [] (tyEnv T (R.bindsOf vs))) v T = true ∧
              isFnTy T = false) ∨
                FunTypedE O R (tyEnv T (R.bindsOf vs)) T v)
            (R.vars.map fun p => (p.1, R.tyOf p.1 p.2)) vs bs (by rw [List.map_map]; exact hbs)
            (by simpa using hvsT) x (R.tyOf x (plainTy T'))
            (by rw [lookup_map_snd, hvT]; rfl)
          rw [hv1] at hv1'
          cases hv1'
          have htT : R.tyOf x (plainTy T') = T' := by simp [InputRead.tyOf, hfT]
          rw [htT] at hv2'
          refine ⟨v, L.xCodeTy R x, ?_, by simp only [Link.xCodeTy, hh], hv2'.resolve_left fun h => by simp [hfn] at h⟩
          show lookup_var bs' z = _
          rw [hl, hgv]
      by_cases hfE : L.fnT = []
      swap
      · have hnil : (L.appRefsC R r).filter (fun e => (sigsR r).any (·.name == e.g)) = [] := by
          have h := hfnT
          simp only [fnTCheck, Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true] at h
          rcases h.2 with ⟨h, -⟩ | ⟨h, -⟩
          · exact absurd (hLfnT ▸ h) hfE
          · rw [show L.appRefsC R r = L0.appRefsC R r by rcases hLL with rfl | rfl <;> rfl]
            exact h
        rw [hnil]
        intro e he
        cases he
      refine raOk_filter ?_
      refine raOk_link (bs0 := R.bindsOf vs) hO hCC hTW hC.ctorInj ?_ ?_ ?_ ?_
      · -- an integer variable of the input has its value in the query
        intro o z hzo hoT
        have hc := hρ (o, z) (Inox.Lowered.mem_of_lookup hzo)
        have hsk : smKind L.τ (L.ds R) .IntegerType = none := rfl
        have hw : wrapTy L.τ .IntegerType = none := rfl
        obtain ⟨y, k, hyk⟩ : ∃ y k, L.ctxD R z .IntegerType = (y, k) := ⟨_, _, rfl⟩
        have hctx : L.ctx R o = some (y, k) := by
          simp [Link.ctx, hzo, hoT, isFunArrow, hsk, hw, hyk]
        have hyv : ctxVar y = some z := by
          rw [show y = (L.ctxD R z .IntegerType).1 by rw [hyk]]; exact ctxVar_ctxD L R z _
        simp only [hctx, hyv, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
        obtain ⟨hpre, y1, hy1, hy⟩ := hc
        obtain ⟨v, hv1, hv2, hgv⟩ := hg o _ z hoT hpre
        replace hv2 := hv2.imp_right And.left
        have hl := hl' z (List.mem_map.mpr ⟨y1, hy1, hy⟩)
        simp only [isFunArrow, Bool.false_eq_true, ↓reduceIte] at hgv
        rw [lowerQ_none _ _ _ _ _ _ _ hsk, lowerIn_none hw, tdWrap_of_ne (fun _ h => by cases h)] at hgv
        rw [bindsOf_eq hbs]
        rcases hv2 with ⟨hv2, -⟩ | hv2
        · cases hv2 with
          | int i =>
            refine ⟨i, ?_, hv1⟩
            show lookup_var bs' z = _
            rw [hl, hgv]
            simp [lowerT, lowerV]
        · simp [FunPlain, isArrow] at hv2
      intro x z g1 T' hzx hg1 hfT hvT hfun hfn
      have hctx : L.ctx R x = some (.Variable z, .code g1) := by
        simp [Link.ctx, hzx, hvT, hfun, hg1, hfE]
      have hc := hρ (x, z) (Inox.Lowered.mem_of_lookup hzx)
      simp only [hctx, ctxVar, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
      obtain ⟨hpre, y1, hy1, hy⟩ := hc
      obtain ⟨v, hv1, -, hgv⟩ := hg x _ z hvT hpre
      simp only [hfun, ↓reduceIte, fnVal_code (L := L) (x := x) (by simp [hfE])] at hgv
      have hl := hl' z (List.mem_map.mpr ⟨y1, hy1, hy⟩)
      obtain ⟨v', hv1', hv2'⟩ := bind_lookup_typed
        (Q := fun v T => (OfTy R.ctors R.sorts (sigPlain T) v ∧
          O.has_type R.program (Env.Env [] (tyEnv T (R.bindsOf vs))) v T = true ∧
          isFnTy T = false) ∨
            FunTypedE O R (tyEnv T (R.bindsOf vs)) T v)
        (R.vars.map fun p => (p.1, R.tyOf p.1 p.2)) vs bs (by rw [List.map_map]; exact hbs)
        (by simpa using hvsT) x (R.tyOf x (plainTy T'))
        (by rw [lookup_map_snd, hvT]; rfl)
      rw [hv1] at hv1'
      cases hv1'
      have htT : R.tyOf x (plainTy T') = T' := by simp [InputRead.tyOf, hfT]
      rw [htT] at hv2'
      refine ⟨v, ?_, hv2'.resolve_left fun h => by simp [hfn] at h⟩
      show lookup_var bs' z = _
      rw [hl, hgv]
      -- a witness of a negated quantifier of a constraint over function values is the code of
      -- its witness, which is of its type
      intro x z T' hzx hT' hpre hadt hcl hft hq
      simp only [adtWitOk, List.any_eq_true] at hadt
      obtain ⟨q, hq', e, he, hqy⟩ := hadt
      obtain ⟨N, hN⟩ := hFin _ hq'
      obtain ⟨ps, body, rfl, hF⟩ := conjNegs_false hN he
      obtain ⟨hp, -⟩ := witness_spec hO (forall_false hO hF)
      simp only [List.any_eq_true, beq_iff_eq] at hqy
      obtain ⟨⟨y', Tk⟩, hm, hy'⟩ := hqy
      simp only at hy'
      subst hy'
      obtain ⟨v, hv⟩ := named_of_keys hO hTW (L.wg R) L.ω hp (List.mem_map.mpr ⟨_, hm, rfl⟩)
      obtain ⟨T0, E', hk, ht⟩ := named_typed hO hTW (L.wg R) L.ω hp hv
      have hex : Expr.Forall ps body ∈ Link.exs R :=
        List.mem_flatMap.mpr ⟨_, hq', conjNegs_topEx he⟩
      have hAWm : (y', v) ∈ AW := by
        refine List.mem_flatMap.mpr ⟨.Forall ps body, hex, ?_⟩
        simp only [witsC, wits, List.mem_append]
        exact .inl hv
      have hAWl : AW.lookup y' = some v := lookup_nodup hAWnd hAWm
      have hwk : (y', witTy (baseTy T0)) ∈ L.wkeys R := by
        refine List.mem_flatMap.mpr ⟨.Forall ps body, hex, ?_⟩
        simp only [witKeysC, witKeys, List.mem_append]
        exact .inl hk
      have hTe : T' = witTy (baseTy T0) := by
        have := lookup_nodup hnd' hwk
        rw [hT'] at this
        exact Option.some.inj this
      subst hTe
      have hb := has_type_base hO hTW T0 ht
      have hwb : witTy (baseTy T0) = baseTy T0 := by
        revert hft
        generalize baseTy T0 = B
        unfold witTy
        split <;> simp [isArrow]
      rw [hwb] at hcl hft ⊢
      have hft' := funTyped_of_has_type hO hTW hft (has_type_closed hO hTW hcl hb)
      have hte : tyEnv (baseTy T0) (R.bindsOf vs) = [] := by simp [tyEnv, hcl]
      rw [hte]
      refine ⟨v, L.witCodeTy R y', ?_, by simp only [Link.witCodeTy, hT', Option.getD_some, hwb], hft'⟩
      have hclo : ∃ qs b e, v = .ClosureV qs b e := by
        revert hft'
        cases baseTy T0 <;> simp only [FunTypedE]
        all_goals first
          | (intro h; obtain ⟨-, ⟨qs, b, e, h1, -⟩, -⟩ := h; exact ⟨qs, b, e, h1⟩)
          | (intro h; exact h.2.elim)
      obtain ⟨qs, b, e, rfl⟩ := hclo
      have hl := hl' y' (by simpa using hq)
      show lookup_var bs' y' = _
      rw [hl]
      have hpn : L.pre y' = none := by simpa using hpre
      have hS : FnShape (L.witCodeTy R y') := by
        simp only [Link.witCodeTy, hT', Option.getD_some, hwb]
        revert hft
        cases baseTy T0 <;> simp [isArrow, FnShape]
      simp only [g, queryVal, hpn, hAWl, lowerT_fnShape hS]
      -- a function value down a path of selections of a variable of the input that the link
      -- lowers plainly is the code of the value of the path, of its type
      intro b z T0 hzb hbT hsk hw hfun p T' zp zp' g1 hpt hsp htd hfO
      have hsk' : smKind L.τ (L.ds R) T0 = none := Option.isNone_iff_eq_none.mp hsk
      have hw' : wrapTy L.τ T0 = none := Option.isNone_iff_eq_none.mp hw
      obtain ⟨y, k, hyk⟩ : ∃ y k, L.ctxD R z T0 = (y, k) := ⟨_, _, rfl⟩
      have hctx : L.ctx R b = some (y, k) := by
        simp [Link.ctx, hzb, hbT, hfun, hsk', hw', hyk]
      have hyv : ctxVar y = some z := by
        rw [show y = (L.ctxD R z T0).1 by rw [hyk]]; exact ctxVar_ctxD L R z _
      have hc := hρ (b, z) (Inox.Lowered.mem_of_lookup hzb)
      simp only [hctx, hyv, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
      obtain ⟨hpre, y1, hy1, hy⟩ := hc
      obtain ⟨v, hv1, hv2, hgv⟩ := hg b _ z hbT hpre
      have hl := hl' z (List.mem_map.mpr ⟨y1, hy1, hy⟩)
      simp only [hfun, Bool.false_eq_true, ↓reduceIte] at hgv
      rw [lowerQ_none _ _ _ _ _ _ _ hsk', lowerIn_none hw'] at hgv
      -- the path of selections from the value of `z`, which the link may lower to the
      -- construction of its tuple datatype, is that from the lowered value
      have hzp : ∀ w1, SelPathV (dataOf r) zp' (tdWrap (L.td.lookup z) T0
          (lowerT R.ctors R.sorts cd (L.sig R).ctors T0 v)) w1 → SelPathV (dataOf r) zp (lowerT R.ctors R.sorts cd (L.sig R).ctors T0 v) w1 := by
        intro w1 hp
        unfold Link.tdPath at htd
        split at htd
        · next hn => rw [hn, tdWrap_none] at hp; cases htd; exact hp
        · next c fs hn =>
          split at htd
          · next Ts j ps d i fs' _ =>
            cases htd
            rcases hv2 with ⟨hv, -⟩ | hv
            · cases hv
              simp only [hn, lowerT, tdWrap] at hp ⊢
              exact selPathV_adt_tup hp
            · simp [FunPlain, isArrow] at hv
          · cases htd
      have hzv := hl.trans (congrArg Result.Ok hgv)
      have hDr := dataOk_of_check hsrc'.1.1.1.1
      obtain ⟨-, c, hcdE, -⟩ := hCC
      obtain ⟨-, δp, hdp⟩ := pathTy_some hpt
      obtain ⟨bv, T1, hbv, hbT1, hlow⟩ := selPath_low (K := (L.sig R).cmap) (c := c) hO hTW hDr hC.ctorInj hVO 1000 p T' δp b
        zp hdp hsp
      rw [hv1] at hbv
      cases hbv
      rw [hbT] at hbT1
      cases hbT1
      obtain ⟨hcl, u, hu, huT⟩ := pathTy_eval hO hTW hVO 1000 p T' hpt
      have hft' := funTyped_of_has_type hO hTW hfO huT
      have hte : tyEnv T' (R.bindsOf vs) = [] := by simp [tyEnv, hcl]
      rw [hte]
      refine ⟨⟨_, hzv⟩, fun w0 w1 h0 hp => ?_⟩
      change lookup_var bs' z = _ at h0
      rw [hzv] at h0
      cases h0
      replace hp := hzp w1 hp
      rw [hcdE, lowerT_congr (K := (L.sig R).cmap) (erase_tyOf hft hbT).symm] at hp
      have hw1 := hlow u hu w1 hp
      refine ⟨u, T', ?_, .inl rfl, hft'⟩
      rw [hw1, hcdE]
      have hclo : ∃ qs b e, u = .ClosureV qs b e := by
        revert hft'
        cases T' <;> simp only [FunTypedE]
        all_goals first
          | (intro h; obtain ⟨-, ⟨qs, b, e, h1, -⟩, -⟩ := h; exact ⟨qs, b, e, h1⟩)
          | (intro h; exact h.2.elim)
      obtain ⟨qs, b, e, rfl⟩ := hclo
      cases T' <;> first
        | exact (hft'.2 : False).elim
        | simp only [lowerT, lowerV]
    -- the functions that say where applications of function values fail do so in that typing
    have hFailS : ∀ s ∈ freeSigs r, s.fail = true →
        FailSig (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) s := by
      intro s hs hsF
      have hD := dataOk_of_check hsrc'.1.1.1.1
      have hF := foData_of_check hsrc'.1.1.1.1
      obtain ⟨b, hp⟩ := exists_zip_left hbodies.1.symm hs
      have h : failSigOk r L s = true := by simpa [hsF] using hfree _ hp
      simp only [failSigOk, Bool.and_eq_true, Bool.not_eq_true',
        List.any_eq_false, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hret, hsA⟩, hnψ⟩, hnψr⟩, hnυ⟩, hnmg⟩, hncs⟩, hnfp⟩, hSD, hps⟩ := h
      split at hps
      · next As B As' hps0 =>
        simp only [Bool.and_eq_true, List.all_eq_true] at hps
        obtain ⟨hAA, hAs⟩ := hps
        cases Inox.Lowered.tysEqB_eq hAA
        rw [hinst]
        let : FunTyping := mkTyping (linkHs R r L0)
        refine failSig_mk (B := B) (by revert hret; cases s.ret <;> simp) ?_
          (noFun_app (L0.refinements R) hD hF (freeBodies R r L0) hsrc'.1.1.1.2 hs (by simp [hsF])
            .NoFunctionEquality) hsA hps0 ?_ ?_
        · rcases hg : appGraph cd O R L (codesT O R.program cd) (dataOf r) s.name with _ | g
          · rfl
          exfalso
          rcases hGsome _ (by rw [hg]; simp) (hgfs s hs (.inr hsF)) with
            ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨f', hf'⟩ | ⟨m, hm, he⟩ |
            ⟨c, hc, he⟩ | ⟨q', hq', hqe'⟩ | ⟨t, ht, hte⟩ | ⟨q, hq, hqe⟩ | ⟨⟨ty, tk, tT⟩, hty, htye⟩
          rotate_right
          rotate_right
          rotate_right
          · exact absurd ((gtwa_names hgtc hwac ht).2.2 _ hs hte.symm).2 (by simp [hsF])
          · rcases List.mem_append.mp hq with hq | hq
            · rcases List.mem_append.mp hq with hq | hq
              · exact (lamFree_spec (hlmc q hq)).2.2.2.2.2.2.2.2.2.1 _ hs hqe.symm
              · obtain ⟨c0, ps0, b0, h0⟩ := q
                exact (lcCheck_spec (hlcc _ hq)).2.2.2.2.2.2.2.2.2.1 _ hs hqe.symm
            · obtain ⟨c0, ps0, b0, h0⟩ := q
              exact absurd ((lfCheck_spec (hlfc _ hq)).1 _ hs hqe.symm).2.1 (by simp [hsF])
          · obtain ⟨-, -, -, -, hfl⟩ := (tysCheck_spec (htysA _ hty)).1 s hs htye.symm
            exact absurd hfl (by simp [hsF])
          · exact hnψ _ hx rfl
          · exact hnψr _ hx rfl
          · exact hnυ _ hf' rfl
          · exact hnmg m hm (by rcases he with he | he <;> simp [he])
          · exact hncs c hc he
          · exact hnfp q' hq' hqe'
        · rintro h ⟨Ts, U, hT, -⟩
          rw [hLap] at hT
          exact ⟨_, by simp only [appGraph, hT]; rfl⟩
        · rintro h ⟨Ts, U, hT, -⟩ g hg j vs vs' h1 h2 he
          rw [hLap] at hT
          simp only [appGraph, hT, Option.some.injEq] at hg
          subst hg
          exact wrapF_congr (appFun_congr argsRel_argsW (sameArgs_of_trV (fun v v' A hA => trV_inj_plain hD hSD v v' A hA)
            (fun A hA' => by
              have := hAs A hA'
              revert this
              cases A <;> simp) h1 h2 he))
      · cases hps
    -- the variables of the query that typing symbols type are lowerings of values of their types
    have hTV : Inox.TypedTerms.QueryTyped (dataOf r) O R.program (L.sig R).cmap
        (codesT O R.program cd) (linkCT O cd R L)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs')
        (Inox.TypedTerms.qVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
        R.query :=
      Inox.TypedTerms.queryTyped_of_env hSolIn hbs hEnv fun q A hA =>
        have hmq := Inox.Lowered.mem_of_lookup hA
        ⟨_, hl' q (List.mem_map.mpr ⟨_, hmq, rfl⟩), forall₂_mapP_mem g hvs' _ hmq⟩
    have hSim : LinkSim (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
        R.program (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) := by
      refine ⟨fun {Γ e e' k} h {B env env'} hE _ fuel v hv => ?_, hApp, eqK_link hO hC, hLamC⟩
      obtain ⟨h1, v', h2, B', -, h3⟩ := lowers_eval0 hO hTW hF hC hGf hApp hUn hUnT hGF hLamC
        hInl hRef hMerge hBase hPS rfl fuel.toNat h B _ _ hE fuel
        (Int.self_le_toNat fuel) _ hv
      exact ⟨h1, v', h2, max fuel B', h3⟩
    have hAWi : ∀ y v, AW.lookup y = some v → (L.wkeys R).lookup y = some .IntegerType →
        ∃ i, v = .IntV i := by
      intro y v hy hT
      obtain ⟨T, hT', hwv⟩ := hAWty _ (Inox.Lowered.mem_of_lookup hy)
      have hTT := lookup_nodup hnd' hT'
      simp only at hTT
      rw [hT] at hTT
      cases hTT
      rcases hwv with hwv | ⟨s, tps, E, hs, -⟩ | ⟨⟨_, _, hfs⟩ | ⟨_, _, hfs⟩, -⟩
      · obtain ⟨-, hw0⟩ := (witV_kept rfl).mp hwv
        cases v <;> first | exact ⟨_, rfl⟩ | simp at hw0
      · cases hs
      · cases hfs
      · cases hfs
    have hwpre : ∀ y T, (L.wkeys R).lookup y = some T → L.pre y = none := fun y T h => by
      have hk := hwk _ (Inox.Lowered.mem_of_lookup h)
      simp only [beq_iff_eq] at hk
      exact hk.1
    obtain ⟨hAWv, hAWd⟩ := aw_values (cd := cd) (C := codesT O R.program cd) hO hTW hdm hRCw
      (codesT_code cd) (V := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (fun p hp T' hT => by
        have hc := hvars _ hp
        simpa only [hwpre _ _ hT, hT] using hc) hnd' hAWty hAWadt
    have hLVal := fun {c h : Id} {ps : List Param} {b : Expr} {k : LK} {val : Int → Value} =>
      lamVar_link (c := c) (h := h) (ps := ps) (b := b) (k := k) (val := val) hO hl' hEnv hTW
        (fun x y T hx hy hT => by
          obtain ⟨v, hv1, hv2, -⟩ := hg x _ y hx hy
          rcases hv2 with ⟨hv2, -⟩ | ⟨hv2, -⟩
          · exact ⟨v, hv1, hv2⟩
          · exact absurd hv2.1 (by simp [hT]))
        (fun x y k hctx => by
          obtain ⟨z, hz⟩ : ∃ z, L.ρ.lookup x = some z := by
            cases hz : L.ρ.lookup x with
            | none => simp [Link.ctx, hz] at hctx
            | some z => exact ⟨z, rfl⟩
          have hc := hρ (x, z) (Inox.Lowered.mem_of_lookup hz)
          simp only [hctx, ctxVar, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
          obtain ⟨hpre, y1, hy1, hy⟩ := hc
          exact ⟨hpre, List.mem_map.mpr ⟨y1, hy1, hy⟩⟩)
        hAWv hAWd
        (fun y T hy => by simp only [List.lookup_append, hAWgnone y (hwg y T hy), Option.or_none])
        hLamC
    have hLV : ∀ c ps b h, L.lc.lookup c = some (ps, b, h) →
        (∀ p ∈ (L.la.lookup c).getD [], occurs_free p.1 (.Lambda ps b) = true ∧
          L.ωg.any (·.2 == p.2) = false ∧ L.capOk R p.1 = true) →
        LamVar (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) ((L.sig R).lamKind c)
          .IntV (L.lcCode O cd R ps b h (((L.la.lookup c).getD []).map Prod.fst)) bs' c ps b h
          ((L.la.lookup c).getD []) := by
      intro c ps b h hlk hfr
      obtain ⟨hΓ, hpre, hnw, hTn, hυc, hmc, hcsc', -, -, -, hlmn, hfpc, hwit, hnd, hld, -⟩ :=
        lcCheck_spec (hlcc _ (Inox.Lowered.mem_of_lookup hlk))
      refine hLVal (c := c) (h := h) (ps := ps) (b := b) (k := .code h) (val := .IntV)
        (by simp [Link.sig, hlmn, hlk]) hld
        (fun v hv => by cases hv; assumption)
        (fun i v hv => ?_) ?_ ?_ hwit hnd hfr
      · obtain ⟨_, _, _, j, B, hc, he, hj, hB⟩ := Inox.Lowered.vk_code_clo hv
        cases he
        rw [← hc] at hB
        exact ⟨B, hj, hB⟩
      · rw [lc_graph hO (ps := ps) (b := b) (h := h) (by simp [hlk]) hTn hυc hmc hcsc' hlmn hfpc hld]
        simp only [Link.lcCode, List.map_map]; rfl
      · refine (hl' c (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hΓ, rfl⟩)).trans ?_
        show Result.Ok (queryVal _ _ _ _ _ _ _ _ _ c) = _
        simp only [queryVal, hpre, hAWnone c hnw, hnw, hΓ, hlk, Link.lcCode, List.map_map]; rfl
    have hLVF : ∀ c ps b h, L.lm.lookup c = some (ps, b, h) →
        (∀ p ∈ (L.la.lookup c).getD [], occurs_free p.1 (.Lambda ps b) = true ∧
          L.ωg.any (·.2 == p.2) = false ∧ L.capOk R p.1 = true) →
        LamVar (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) ((L.sig R).lamKind c)
          (mkClo h (Inox.Lowered.fnParams ps.length))
          (L.lcCode O cd R ps b h (((L.la.lookup c).getD []).map Prod.fst)) bs' c ps b h
          ((L.la.lookup c).getD []) := by
      intro c ps b h hlk hfr
      obtain ⟨⟨As, B0, hΓ⟩, hpre, hnw, hTn, hυc, hmc, hcsc', -, -, -, hwit, hnd⟩ :=
        lamFree_spec (hlmc _ (Inox.Lowered.mem_of_lookup hlk))
      refine hLVal (c := c) (h := h) (ps := ps) (b := b) (k := .fn h ps.length)
        (val := mkClo h (Inox.Lowered.fnParams ps.length)) (by simp [Link.sig, hlk])
        (lamTOk_of_lm hwit hnd (hlc _ (Inox.Lowered.mem_of_lookup hlk))).1
        (fun v hv => by cases hv; assumption)
        (fun i v hv => ?_) ?_ ?_ hwit hnd hfr
      · simp only [VK] at hv
        obtain ⟨j, qs, hvr, he, -, -⟩ := hv
        obtain rfl := (mkClo_code he).2
        cases hvr with
        | mk hj hb => exact ⟨_, hj, hb⟩
      · rw [lam_graph hlk hTn hυc hmc hcsc']
        simp only [Link.lcCode, List.map_map]; rfl
      · refine (hl' c (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hΓ, rfl⟩)).trans ?_
        show Result.Ok (queryVal _ _ _ _ _ _ _ _ _ c) = _
        simp only [queryVal, hpre, hAWnone c hnw, hnw, hΓ, hlk, Link.lcCode, List.map_map]; rfl
    -- an expression of the query whose substitution of the lambdas holds, holds
    have hσX : ∀ (all : Bool) (bsX : List Binding), (all = true → ∀ y T, (L.gkeys R).lookup y = some T →
          lookup_var bsX y = .Ok (awVal cd R L (AW ++ AWg) y)) → (∀ y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map
        Prod.fst, lookup_var bsX y = .Ok (g y)) → ∀ e' m v, 1 ≤ m → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
        (linkProgram R r L0) m (Env.Env [] bsX) (lamSubW L all e') = .Ok v →
        feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
          (linkProgram R r L0) m (Env.Env [] bsX) e' = .Ok v := by
      intro all bs' hga hl' e' m v hm1 h1
      unfold lamSubW at h1
      split at h1
      · next hsc =>
        refine (Inox.Subst.feval_substC_eq hO (by omega : 0 < m) hsc ?_).trans h1
        intro c hc
        obtain ⟨⟨c', ps', b', h'⟩, hp, rfl⟩ := List.mem_map.mp hc
        obtain ⟨hp, hng⟩ := List.mem_filter.mp hp
        simp only [Bool.or_eq_true, List.all_eq_true, Bool.not_eq_true', List.any_eq_false,
          beq_iff_eq] at hng
        have hF : ∀ (fv : Id × Id → Value) (l : List (Id × Id)),
            (∀ q ∈ l, lookup_var bs' q.2 = .Ok (fv q)) →
            List.Forall₂ (fun a u => lookup_var bs' a = .Ok u) (l.map Prod.snd) (l.map fv) := by
          intro fv l hl
          induction l with
          | nil => exact .nil
          | cons q l ih => exact .cons (hl q (.head _)) (ih fun q' h => hl q' (.tail _ h))
        -- the witnesses and the variables of the input that the closures capture have their
        -- values in the query
        have hgv : ∀ {as : List (Id × Id)}, (∀ q ∈ as, LaOk R r L q) →
            (all = true ∨ ∀ q ∈ as, ∀ q' ∈ L.ωg, ¬ q'.2 = q.2) →
            ∀ q ∈ as, lookup_var bs' q.2 = .Ok (laVal cd R r L bs (AW ++ AWg) q) := by
          intro as hwit hng q hq
          rcases hwit q hq with ⟨hψq, -, ⟨hpn, ⟨hpq, hwq, T, hTq⟩ | ⟨⟨q', hq', hqe⟩, hgq⟩⟩ |
              ⟨hpq, hTk, T, hTq⟩⟩ |
            ⟨g0, -, -, hψq, -, -, hpq, ⟨T, hT, hfT⟩, T', hTq⟩
          · have hl := hl' q.2 (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hTq, rfl⟩)
            rw [hl]
            exact congrArg _ (queryVal_laVal_wit (Link.capG_none hψq) hpq hwq (by
              rw [List.lookup_append, hAWgnone q.2 (hwg q.2 _ hwq), Option.or_none]))
          · rcases hng with hall | hng
            · rw [laVal_none (Link.capG_none hψq) hpn fun T hT => by rw [hwg _ _ hT] at hgq; cases hgq]
              exact hga hall _ _ hgq
            · exact absurd hqe (hng q hq q' hq')
          · have hl := hl' q.2 (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hTq, rfl⟩)
            rw [hl]
            exact congrArg _ (queryVal_laVal_pre (Link.capG_none hψq) hpq)
          · have hl := hl' q.2 (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hTq, rfl⟩)
            obtain ⟨v, hv1, -⟩ := bind_lookup_typed R.vars vs bs hbs hvs q.1 T hT
            rw [hl]
            simp only [g, queryVal, hpq, hT, hv1, hfT, ite_true, hψq, laVal, Option.isSome_some]
        rcases List.mem_append.mp hp with hp | hp
        · obtain ⟨⟨ps, b, h⟩, hlk, -⟩ := lookup_of_mem hp
          simp only at hlk
          obtain ⟨⟨As, B, hΓ⟩, hpre, hnw, hTn, hυc, hmc, hcsc', -, -, -, hwit, -⟩ :=
            lamFree_spec (hlmc _ hp)
          refine ⟨_, _, _, lam_graph hlk hTn hυc hmc hcsc',
            hF (laVal cd R r L bs (AW ++ AWg)) _ (hgv hwit hng), rfl, ?_⟩
          have hl := hl' c' (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hΓ, rfl⟩)
          simp only [g, queryVal, hpre, hAWnone c' hnw, hnw, hΓ, hlk] at hl
          exact hl
        · obtain ⟨⟨ps, b, h⟩, hlk, -⟩ := lookup_of_mem hp
          simp only at hlk
          obtain ⟨hΓ, hpre, hnw, hTn, hυc, hmc, hcsc', -, -, -, hlmn, hfpc, hwit, -, hld, -⟩ :=
            lcCheck_spec (hlcc _ hp)
          refine ⟨_, _, _, lc_graph hO (show (L.lc.lookup c' <|> L.lf.lookup c') = some (ps, b, h) by rw [hlk]; rfl) hTn hυc hmc hcsc' hlmn hfpc hld,
            hF (laVal cd R r L bs (AW ++ AWg)) _ (hgv hwit hng), rfl, ?_⟩
          have hl := hl' c' (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hΓ, rfl⟩)
          simp only [g, queryVal, hpre, hAWnone c' hnw, hnw, hΓ, hlk] at hl
          exact hl
      · exact h1
    have hσ : ∀ e' m v, 1 ≤ m → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
        (linkProgram R r L0) m (Env.Env [] bs') (lamSub L e') = .Ok v →
        feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
          (linkProgram R r L0) m (Env.Env [] bs') e' = .Ok v := hσX false bs' (fun h => by cases h) hl'
    -- the closures that name function values in the query have the parameters `fnParams`
    have hCanX : ∀ bsX : List Binding, (∀ y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map
          Prod.fst, lookup_var bsX y = .Ok (g y)) →
        ∀ y v, fnVarOk R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) y = true → lookup_var bsX y = .Ok v →
        ∀ h ps j, v = mkClo h ps j → ps = fnParams ps.length := by
      intro bsX hlX y v hy hv h ps j he
      simp only [fnVarOk, Bool.and_eq_true] at hy
      obtain ⟨hyt, hy⟩ := hy
      obtain ⟨T, hyt⟩ := Option.isSome_iff_exists.mp hyt
      rw [hlX y (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hyt, rfl⟩)] at hv
      have hv : g y = v := by injection hv
      subst hv
      have hmk : ∀ h' n j', mkClo h' (fnParams n) j' = mkClo h ps j → ps = fnParams ps.length := by
        intro h' n j' he
        have : fnParams n = ps := by
          simp only [mkClo, Value.ClosureV.injEq] at he; exact he.1
        subst this
        rw [← Inox.Simplified.param_ids_length, fnParams_length]
      split at hy
      · next x hpre =>
        obtain ⟨Tx, hTx, hft⟩ := (Option.any_eq_true _ _).mp hy
        obtain ⟨w, hw, -⟩ := bind_lookup_typed R.vars vs bs hbs hvs x Tx hTx
        simp only [g, queryVal, hpre, hTx, hw, hft, ite_true] at he
        unfold Link.fnVal at he
        split at he
        · split at he
          · exact hmk _ _ _ he
          · simp [mkClo] at he
        · simp [mkClo] at he
      · next hpre =>
        obtain ⟨⟨ps0, b0, h0⟩, hlm⟩ := Option.isSome_iff_exists.mp hy
        obtain ⟨⟨As, B, hΓ⟩, -, hnw, -⟩ := lamFree_spec (hlmc _ (Inox.Lowered.mem_of_lookup hlm))
        simp only [g, queryVal, hpre, hAWnone y hnw, hnw, hΓ, hlm] at he
        exact hmk _ _ _ he
    -- the variables of the query that expressions of function values of the input are lowered to
    have hSide : SideRead cd O R r L bs bs' :=
      ⟨@fun e y h n hlc hsc hyo fuel v hv => by
        obtain ⟨h1, v', h2, B', -, h3⟩ := lowers_eval0 hO hTW hF hC hGf hApp hUn hUnT hGF
          hLamC hInl hRef hMerge hBase hPS rfl fuel.toNat
          ((lowers_sound _ 1000).1 _ _ _ _ hlc) _ _ _ hEnv fuel (Int.self_le_toNat fuel) _ hv
        have h4 := hσ _ _ _ (le_max_right (max fuel B') 1) (h3 _ (le_max_left _ _))
        simp only [fevalA, env_vars] at h4
        refine ⟨v', h4, h1, h2, fun hqf => ?_⟩
        unfold sideCode at hsc
        rw [show L.qfTy (erase ((L.appTy R h).getD .UnitType)) = true from hqf] at hsc
        simp only [Bool.not_true, Bool.false_or] at hsc
        split at hsc
        · next x =>
          -- the variable of the query for a variable of the input
          simp only [Bool.and_eq_true, beq_iff_eq] at hsc
          obtain ⟨⟨hpre, hψx⟩, hTx⟩ := hsc
          obtain ⟨Tx, hTx, hft⟩ := (Option.any_eq_true _ _).mp hTx
          simp only [fevalA, env_vars] at hv
          simp only [fnVarOk, Bool.and_eq_true] at hyo
          obtain ⟨T, hyt⟩ := Option.isSome_iff_exists.mp hyo.1
          have hl := h4.symm.trans
            (hl' y (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hyt, rfl⟩))
          replace hl : v' = g y := by injection hl
          simp only [g, queryVal, hpre, hTx, hv, hft, ite_true] at hl
          obtain ⟨j, qs, -, he, -⟩ := h2
          rw [he] at hl ⊢
          unfold Link.fnVal at hl
          simp only [hψx, Link.xCodeTy] at hl
          split at hl
          · exact ⟨_, hl⟩
          · simp [mkClo] at hl
        · next c args _ _ =>
          -- the call of the constant of a lambda
          have hls : lamSub L (.Variable y) = .FunctionInvocation c [] args := by assumption
          simp only [Bool.and_eq_true] at hsc
          obtain ⟨hlo, hca⟩ := hsc
          obtain ⟨ps, b, hnl, rfl⟩ := sideLam_spec hlo
          obtain ⟨ws, hws, hwe⟩ := capArgs_eval hEnv (Inox.Lowered.capsEq_spec hca)
          obtain ⟨-, v'', ⟨-, gc, hgc, hgv⟩, hq⟩ := hLam' c ps b _ hnl _ ws hws _ _ hv
          have h5 := hσ (.Variable y) 1 v'' (by omega) (by
            rw [hls]
            simp only [fevalA, hwe 1 (by omega)]
            rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
            exact hgv)
          simp only [fevalA, env_vars] at h5
          rw [h4] at h5
          cases h5
          exact hq h n rfl
        · exact absurd hsc Bool.false_ne_true, fun hy hv => hCanX bs' hl' _ _ hy hv⟩
    refine ⟨bs', hbs', hEnv, hl', hvs', hvsT', hRa, ?_,
      freeOk_of_bodiesApp _ (dataOk_of_check hsrc'.1.1.1.1) (foData_of_check hsrc'.1.1.1.1)
        hsrc'.1.1.1.2 hbodies hDisp hFailS (freeSigs_ord hfo.1.2.1), hRr, (fun env => by
        have hty0 : L0.guardSyms = L.guardSyms := by rcases hLL with rfl | rfl <;> rfl
        rw [hty0]
        exact guardsOk_link hO hTW hTQ (dataOk_of_check hsrc'.1.1.1.1) (foData_of_check hsrc'.1.1.1.1) hlinkL hLrefs hLp0 hFb0 hRCw hIL env),
        hTV, Inox.TypedTerms.lowerTruth_of hO hTW hF hC hGf hApp hUn hUnT hGF hLamC hInl hRef
          hMerge hBase hPS,
        linkTyped_link (dataOk_of_check hsrc'.1.1.1.1) hO hTW hTQ hlinkL hLrefs hLp0 hFb0 hLc hLμ
          hRCw hIL, hSide, hSim, hLift, ⟨_, _, hEnv⟩, hLV, hLVF⟩
    intro q' hq'
    obtain ⟨Nt0, hNt0⟩ := fuel_all _ (typings_hold hO hTW hBI hIH hbs hvsI0)
    have hNt : ∀ e ∈ typings R ++ R.final, ∃ m,
        ftruth noGraph O R.program m (.Env [] bs) e = .Ok true := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact ⟨Nt0, Inox.FMono.ftruth_of_bool (hNt0 e he Nt0 (Int.le_refl _))⟩
      · exact hFin e he
    -- the witnesses are the values of the variables of the query that witness them
    have hW : ∀ e ∈ Link.exs R, ∀ p ∈ witsC O R.program (L.wg R) L.ω (Env.Env [] bs) e,
        WitL (L.sig R).cmap (codesT O R.program cd) (Env.Env [] bs') p (L.wg R) L.ω (linkCT O cd R L)
          (fun s tps => (forallDK (L.witDK R) e s tps).or (dataWitI (L.sig R) s tps)) := by
      intro e he p hp
      have hpA : p ∈ AW := List.mem_flatMap.mpr ⟨e, he, hp⟩
      obtain ⟨T, hT, hwv0⟩ := witsC_ty hO hTW (L.wg R) L.ω _ e rfl p hp
      have hT : (p.1, T) ∈ L.wkeys R := List.mem_flatMap.mpr ⟨e, he, hT⟩
      have hwv := hwv0.toFalse
      have hk := hwk _ hT
      simp only [beq_iff_eq, List.any_eq_true] at hk
      obtain ⟨hpre, y1, hy1, hy⟩ := hk
      have hl := hl' p.1 (List.mem_map.mpr ⟨y1, hy1, hy⟩)
      simp only [g, queryVal, hpre, lookup_nodup hAWnd hpA] at hl
      obtain ⟨y, Tq⟩ := y1
      simp only at hy
      subst hy
      have hc := hvars _ hy1
      simp only [hpre, lookup_nodup hnd' hT] at hc
      have hvr := (awit_vh (K := (L.sig R).cmap) (cd := cd) (C := codesT O R.program cd) hO hTW hdm hRCw
        (codesT_code (O := O) (P := R.program) cd) hwv hc
        (lowerT_low R.ctors R.sorts cd (L.sig R).ctors (L.witCodeTy R p.1) p.2)).1
      refine ⟨_, by simpa only [env_vars] using hl, vk_any_of_vr hvr,
        .inr ⟨fun T' g' hT' hg => ?_, fun s tps i hT' hd hcl => ?_⟩⟩
      · have hTe : (L.wkeys R).lookup p.1 = some T' := hT'
        rw [lookup_nodup hnd' hT] at hTe
        cases hTe
        exact vk_of_vr_df (Cd := fun _ w => ∃ ps b e, w = .ClosureV ps b e) (sig_plain L R)
          (fun _ _ h => h) rfl hvr (.code (awit_clo hO hTW (witFnKind_shape hg).1 hwv))
          (df_witFn hT' hg)
      have hTe : (L.wkeys R).lookup p.1 = some (.ADTType s tps) := hT'
      have hwt : L.witCodeTy R p.1 = .ADTType s tps := by simp [Link.witCodeTy, hTe]
      rw [lookup_nodup hnd' hT] at hTe
      cases hTe
      rw [hwt] at hvr ⊢
      rcases hwv0 with hw | ⟨s0, tps0, E, hs0, -, ht, hE⟩ | ⟨hs, -⟩
      · simp [WitV, WitV.WitV0, keptTy] at hw
      · cases hs0
        rcases Option.or_eq_some_iff.mp hd with hd | ⟨-, hd⟩
        swap
        · -- a value of a sort of `dsorts` is of its type whatever the type parameters are
          by_cases hds : dataWit (L.sig R) s tps = true
          swap
          · simp [dataWitI, hds] at hd
          rw [dataWitI_eq hds] at hd
          cases hd
          simp only [dataWit, Bool.and_eq_true] at hds
          exact vk_of_vr_df (Cd := CodeTy O R L) (sig_plain L R) (fun _ _ h => codeTy_clo h)
            (dsorts_notRich hds.1) hvr (dsorts_has hO hTW hds.1 hcl ht) (.noClo (dsorts_noCloT hO hTW hds.1 hcl ht))
        cases e <;> simp only [forallDK, reduceCtorEq] at hd
        obtain ⟨tys, vars⟩ := E
        obtain rfl : tys = [] := hE ⟨_, _, rfl⟩
        obtain ⟨hh, hdf⟩ := witDK_of_has_type hO hTW hψ hd hcl ht
        exact vk_of_vr_df (sig_plain L R)
          (fun g w h => codeTy_clo (CodeTyE.codeTy g w h)) (witDK_notRich hd) hvr hh (hdf cd)
      · rcases hs with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    have hLS : ∀ e', (∃ B' : Int, ∀ f, B' ≤ f → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
        (linkProgram R r L0) f (Env.Env [] bs') (lamSub L e') = .Ok (.BoolV true)) →
        ∃ N : Int, ∀ m, N ≤ m → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
          (linkProgram R r L0) m (Env.Env [] bs') e' = .Ok (.BoolV true) := by
      intro e' ⟨B', hB'⟩
      exact ⟨max B' 1, fun m hm => hσ e' m _ (le_trans (le_max_right _ _) hm)
        (hB' m (le_trans (le_max_left _ _) hm))⟩
    -- the conjunct that the constraints of the input are lowered to, under the typings
    have hLow : Inox.Lowered.LowSound (L.sig R) (L.ctx R) O R.program (Env.Env [] bs)
        (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs') := by
      intro e e' h fuel b hv
      obtain ⟨-, v', hvk, B', -, hev⟩ := lowers_eval0 hO hTW hF hC hGf hApp hUn hUnT hGF hLamC hInl
        hRef hMerge hBase hPS rfl fuel.toNat h _ _ _ hEnv fuel
        (Int.self_le_toNat fuel) _ hv
      rw [show v' = .BoolV b from any_prim hvk rfl] at hev
      exact ⟨max fuel B', hev⟩
    have hCS := Inox.Lowered.truthSound_of_truth hO hTW hF hC hGf hApp hUn hUnT hGF hLamC hInl hRef
      hMerge hBase hPS hEnv (tyOk_nil _ _)
    have hbl : ∀ e, boolExpr R.funs e = true → ∀ fuel,
        ftruth noGraph O R.program fuel (Env.Env [] bs) e = .Ok true →
        feval noGraph O R.program fuel (Env.Env [] bs) e = .Ok (.BoolV true) :=
      fun e he _ hf0 => Inox.FMono.ftruth_bool hf0 fun v hv =>
        boolExpr_eval hO he (Inox.Truth.feval_sound_guarded hO hTW hv)
    have hFS := falseSound_of hO hTW hF hC hGf hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase
      hPS rfl hCgW
      (fun s tps i vars v hd hcl ht =>
        has_cd_mono CodeTyE.codeTy (witDK_of_has_type hO hTW hψ hd hcl ht).1)
      (X := Link.exs R) rfl hEnv (fun e he p hp => (hW e he p hp).mono fun _ _ _ h => by simp [h])
      (keysIn_link hwkN)
    have hX : ∀ c ∈ (lowerInputs R).head?, ∀ e, (e = c ∨ ∃ es, c = .PropAnd es ∧ e ∈ es) →
        Inox.Lowered.NegIn (Link.exs R) e := by
      intro c hc e he
      rw [lowerInputs_head] at hc
      have hcR := List.mem_of_mem_head? hc
      refine ⟨fun qs b h => ?_, fun f tps es h => ?_⟩ <;>
      · subst h
        refine List.mem_flatMap.mpr ⟨c, hcR, ?_⟩
        rcases he with rfl | ⟨es, rfl, he⟩
        · simp [topEx]
        · simp only [topEx, List.mem_flatMap]
          exact ⟨_, he, by simp [topEx]⟩
    have hDS := dataTruthSound_of hO hTW hF hC hGf hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase
      hPS rfl (upOk_sub hUp (M' := lowM R r L) fun m hm => by
        unfold lowM at hm
        rw [← hLp0] at hm
        exact (List.mem_filter.mp hm).1)
      (fun s Ts s' hm => qdOf_wf hO (dataOk_of_check (by
        simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hLrefs s'
        (by unfold lowM at hm; simpa using (List.mem_filter.mp hm).2))
      (wraps_wf hO (progData_programWithR _ _ _ _ _) hwl)
      rfl hEnv
    -- the lowerings of quantifiers that `lowerHolds` leaves to `rfm`
    let RfOk (rfm : LSig → (Id → Option (Expr × LK)) → List Param → Expr → List Id → Option Expr) : Prop :=
      ∀ (Γ : Id → Option (Expr × LK)) (B : Int) (env env' : Env), env_types env = [] →
        EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap
          (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B Γ env env' (linkCT O cd R L) →
        Inox.Lowered.RefTruthSound (rfm (L.sig R)) Γ O R.program env
          (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) env'
    have hRfR : RfOk (fun S => lowerForallR S L.lamCode 1000) := fun Γ B env env' h1 h2 =>
      refTruthSound_of hO hTW hF hC hGf hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase
        hPS h1 h2
    have hIn : ∀ rfm, RfOk rfm → ∀ f tps es ps qs b tparams fuel, (L.sig R).inl f = some (ps, .Forall qs b) →
        (L.sig R).inlT f = some tparams → TysAt (L.sig R).tenv tps tps →
        ftruth noGraph O R.program fuel (Env.Env [] bs) (.FunctionInvocation f tps es) = .Ok true →
        ∃ E m, ftruth noGraph O R.program m E (.Forall qs b) = .Ok true ∧
          Inox.Lowered.TruthSound ((L.sig R).at (tparams.zip tps)) (inlineCtx (L.ctx R) ps es) O
            R.program E (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs') ∧
          (((L.sig R).at (tparams.zip tps)).tenv = [] →
            Inox.Lowered.DataTruthSound ((L.sig R).at (tparams.zip tps)) (lowM R r L)
              (inlineCtx (L.ctx R) ps es) O R.program E (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs') ∧
            Inox.Lowered.RefTruthSound (rfm ((L.sig R).at (tparams.zip tps)))
              (inlineCtx (L.ctx R) ps es) O R.program E (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs')) ∧
          Inox.Lowered.LowSound ((L.sig R).at (tparams.zip tps)) (inlineCtx (L.ctx R) ps es) O
            R.program E (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs') ∧
          (∀ e, boolExpr R.funs e = true → ∀ fuel,
            ftruth noGraph O R.program fuel E e = .Ok true →
            feval noGraph O R.program fuel E e = .Ok (.BoolV true)) := by
      intro rfm hrfm f tps es ps qs b tparams fuel hf ht hθ he
      obtain ⟨bs2, m, hE2, hTy2, hb⟩ := Inox.Lowered.inline_env hInl hO hf ht hθ
        (by simp [Inox.FMono.propForm]) hEnv (tyOk_nil _ _) he
      refine ⟨_, m, hb, ?_, ?_, ?_, ?_⟩
      · exact Inox.Lowered.truthSound_at hO hTW hF hC hGf hApp hUn hUnT hGF hLamC
          hInl hRef hMerge hBase hPS hE2 hTy2
      · intro hz
        have hz' : tparams.zip tps = [] := hz
        have hbt : bind_types tparams tps (env_types (Env.Env [] bs)) = [] := by
          cases tparams with
          | nil => simp [bind_types]
          | cons _ _ => cases tps with
            | nil => simp [bind_types]
            | cons _ _ => simp at hz'
        rw [hbt] at hE2 ⊢
        rw [hz', Inox.Lowered.LSig.at_self _ rfl]
        refine ⟨?_, ?_⟩
        · have hUp' := (upOk_sub hUp (M' := lowM R r L) fun m hm => by
              unfold lowM at hm
              rw [← hLp0] at hm
              exact (List.mem_filter.mp hm).1)
          have hQd : ∀ s Ts s', (s, Ts, s') ∈ lowM R r L → ∀ E v,
              O.WF (.has_type (linkProgram R r L0) E v (.ADTType s' [])) := (fun s Ts s' hm => qdOf_wf hO (dataOk_of_check (by
              simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hLrefs s'
              (by unfold lowM at hm; simpa using (List.mem_filter.mp hm).2))
          exact dataTruthSound_of hO hTW hF hC hGf hApp hUn hUnT hGF hLamC
            hInl hRef hMerge hBase hPS rfl hUp' hQd
            (wraps_wf hO (progData_programWithR _ _ _ _ _) hwl) rfl hE2
        · exact hrfm _ _ _ _ rfl hE2
      · intro e e' h fuel b0 hv
        obtain ⟨-, v', hvk, B', -, hev⟩ := Inox.Lowered.lowers_eval hO hTW hF hC hGf hApp hUn
          hUnT hGF hLamC hInl hRef hMerge hBase hPS fuel.toNat h _ _ _ hE2 hTy2
          fuel (Int.self_le_toNat fuel) _ hv
        rw [show v' = .BoolV b0 from any_prim hvk rfl] at hev
        exact ⟨max fuel B', hev⟩
      · exact fun e he _ hf0 => Inox.FMono.ftruth_bool hf0 fun v hv =>
          boolExpr_eval hO he (Inox.Truth.feval_sound_guarded hO hTW hv)
    have hLowC : ∀ rf rc q' c', RefTruthSound rf (L.ctx R) O R.program (Env.Env [] bs)
          (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs') →
        Inox.Lowered.CallRefSound rc (L.sig R) (L.ctx R) O R.program (Env.Env [] bs)
          (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs') →
        Inox.Lowered.lowerC (L.sig R) L.lamCode (lowM R r L) rf rc
          (Link.binders (R.final.headD (.BooleanLiteral true)) q') (boolExpr R.funs)
          (fun qs Γ => wctxK (L.witDK R) Γ (L.wg R) L.ω qs) 1000 (L.ctx R) (typings R) (lowerInputs R) = some c' →
        ∃ N : Int, ∀ m, N ≤ m → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') c' = .Ok (.BoolV true) := by
        intro rf rc q' c' hRT hRC hc'
        obtain ⟨m, hm⟩ := Inox.Lowered.lowerC_eval hO hLow hCS hDS hRT hRC
          hbl hFS hX hc'
          (fun p hp => hFin p (List.mem_of_mem_head? (by rwa [lowerInputs_head] at hp))) fun p hp => by
          rcases List.mem_append.mp hp with hp | hp
          · exact ⟨Nt0, hNt0 p hp Nt0 (Int.le_refl _)⟩
          · obtain ⟨hpt, hpb⟩ := lowerInputs_tail hp
            obtain ⟨f0, hf0⟩ := hFin p (List.mem_of_mem_tail hpt)
            exact ⟨f0, hbl p hpb f0 hf0⟩
        exact ⟨m, hm⟩
    have hLowF : ∀ q', lowerOk R L (lowM R r L) q' = true → ∃ N : Int, ∀ m, N ≤ m →
        feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') q' =
          .Ok (.BoolV true) := by
      intro q' hlowC
      simp only [lowerOk] at hlowC
      split at hlowC
      · next c' hc' =>
        cases Inox.Lowered.exprEq_eq _ _ _ hlowC
        exact hLS q' (hLowC _ _ _ _ (Inox.Lowered.splitRf_sound hO (fun h => Bool.eq_false_iff.mpr fun hp => by simp [(hPS hp).1] at h) hCS (fun _ => hDS)
          (hRfR _ _ _ _ rfl hEnv) hLow hTW hbl)
          (Inox.Lowered.callRc_sound hO (fun h => Bool.eq_false_iff.mpr fun hp => by simp [(hPS hp).1] at h) hTW (hIn _ hRfR)) hc')
      · cases hlowC
    have hLowW : ∀ q', lowerOkW R r L (lowM R r L) q' = true → ∃ N : Int, ∀ m, N ≤ m →
        feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') q' =
          .Ok (.BoolV true) := by
      intro q' hlowW
      have hTG := tysGraph_appGraph (cd := cd) (D := dataOf r) (O := O) (C := codesT O R.program cd) htys
      have hBy : ∀ rfm, RfOk rfm → lowerOkWBy rfm R L (lowM R r L) q' = true →
          ∃ N : Int, ∀ m, N ≤ m → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
            (linkProgram R r L0) m (Env.Env [] bs') q' = .Ok (.BoolV true) := by
        intro rfm hrfm hlowC
        simp only [lowerOkWBy] at hlowC
        split at hlowC
        · next c' hc' =>
          refine hLS q' (weakOk_true hO (fun g hs => ?_) 4 c' _ hlowC
            (hLowC _ _ _ _ (Inox.Lowered.splitRf_sound hO (fun h => Bool.eq_false_iff.mpr fun hp => by simp [(hPS hp).1] at h) hCS (fun _ => hDS)
              (hrfm _ _ _ _ rfl hEnv) hLow hTW hbl)
              (Inox.Lowered.callRc_sound hO (fun h => Bool.eq_false_iff.mpr fun hp => by simp [(hPS hp).1] at h) hTW (hIn _ hrfm)) hc'))
          obtain ⟨⟨g0, k, T⟩, hf⟩ := Option.isSome_iff_exists.mp hs
          exact ⟨_, hTG g g0 k T hf, fun v => ⟨_, rfl⟩⟩
        · cases hlowC
      simp only [lowerOkW, Bool.or_eq_true, Bool.and_eq_true] at hlowW
      rcases hlowW with h | ⟨-, h⟩
      · exact hBy _ hRfR h
      · refine hBy _ (fun Γ B env env' h1 h2 => refTruthSound_or ?_ (hRfR Γ B env env' h1 h2)) h
        exact refTruthSoundG_of hO hTW hF hC hGf hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase
          hPS
          (guardUp_link hO hTW (dataOk_of_check (by
            simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) (instApart_link (fun p hp q hq => Bool.and_eq_true_iff.mpr (hκ p hp q hq))) hdm hRCw hLrefs hTG htys
            (upOk_sub hUp (M' := lowM R r L) fun m hm => by
              unfold lowM at hm
              rw [← hLp0] at hm
              exact (List.mem_filter.mp hm).1)
            (fun s Ts s' hm => qdOf_wf hO (dataOk_of_check (by
              simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hLrefs s'
              (by unfold lowM at hm; simpa using (List.mem_filter.mp hm).2))
            (wraps_wf hO (progData_programWithR _ _ _ _ _) hwl) rfl rfl)
          h1 h2
    -- a witness of a parameter of closed type of a negated quantifier is a value of that type, and is
    -- lowered to the variable of the query that witnesses it
    have hWit : ∀ y T, (y, T) ∈ L.wkeys R → adtWitOk R L y = true → closedIn 100 [] T = true →
        ∃ v, O.has_type R.program (.Env [] []) v T = true ∧
          EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap
            (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) 0 (L.witCtx R y T)
            (.Env [] (append_env [.Binding y v] bs)) (.Env [] bs') (linkCT O cd R L) := by
      intro y T hyw hadt hcl
      simp only [adtWitOk, List.any_eq_true] at hadt
      obtain ⟨q1, hq1, e1, he1, hqy⟩ := hadt
      obtain ⟨N1, hN1⟩ := hFin _ hq1
      obtain ⟨ps, body, rfl, hF1⟩ := conjNegs_false hN1 he1
      obtain ⟨hp1, -⟩ := witness_spec hO (forall_false hO hF1)
      simp only [List.any_eq_true, beq_iff_eq] at hqy
      obtain ⟨⟨y', Tk⟩, hm, hy'⟩ := hqy
      simp only at hy'
      subst hy'
      obtain ⟨v, hv⟩ := named_of_keys hO hTW (L.wg R) L.ω hp1 (List.mem_map.mpr ⟨_, hm, rfl⟩)
      obtain ⟨T0, E0, hk, -⟩ := named_typed hO hTW (L.wg R) L.ω hp1 hv
      have hex1 : Expr.Forall ps body ∈ Link.exs R :=
        List.mem_flatMap.mpr ⟨_, hq1, conjNegs_topEx he1⟩
      have hpw : (y', v) ∈ witsC O R.program (L.wg R) L.ω (Env.Env [] bs) (.Forall ps body) := by
        simp only [witsC, wits, List.mem_append]
        exact .inl hv
      have hTe : ∀ U, (y', U) ∈ L.wkeys R → U = T := fun U hU => by
        have h1 := lookup_nodup hnd' hU
        rw [lookup_nodup hnd' hyw] at h1
        exact (Option.some.inj h1).symm
      have hTb : T = witTy (baseTy T0) := by
        refine (hTe _ (List.mem_flatMap.mpr ⟨.Forall ps body, hex1, ?_⟩)).symm
        simp only [witKeysC, witKeys, List.mem_append]
        exact .inl hk
      obtain ⟨U, hU, hw⟩ := witsC_ty hO hTW (L.wg R) L.ω _ _ rfl _ hpw
      obtain rfl := hTe U (List.mem_flatMap.mpr ⟨.Forall ps body, hex1, hU⟩)
      have hvT : O.has_type R.program (.Env [] []) v U = true := by
        rcases hw with h | ⟨s, tps, E, -, -, ht, hE⟩ | ⟨-, vars, ht⟩
        · exact witV_has_type hO hTW h
        · obtain ⟨tys, vars⟩ := E
          obtain rfl : tys = [] := hE ⟨_, _, rfl⟩
          exact has_type_closed hO hTW hcl ht
        · exact has_type_closed hO hTW hcl ht
      have hTT : baseTy U = U := by rw [hTb]; exact baseTy_witTy _
      refine ⟨v, hvT, envOk_wctxK hO hTW hCgW
        (fun s tps i vars v hd hcl ht =>
        has_cd_mono CodeTyE.codeTy (witDK_of_has_type hO hTW hψ hd hcl ht).1)
        (ps := [.Param y' U]) (vs := [v]) (bs := [.Binding y' v]) (E := .Env [] []) rfl hEnv
        (params_have_types_single hTW hvT) (by simp [param_ids, bind_all])
        (fun p1 hp1' => by rw [named_single hp1']; exact (hW _ hex1 _ hpw).mono fun _ _ _ h => by simp [forallDK, h])
        fun x V z k hx hwv hk => ?_⟩
      simp only [List.mem_singleton, Param.Param.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      obtain rfl : z = x := by
        unfold witVar at hwv
        simp only [List.lookup, beq_self_eq_true] at hwv
        split at hwv
        · rename_i h1 _; cases hwv; cases h1; rfl
        · rename_i h1 _
          obtain ⟨_, -, h2⟩ := Option.map_eq_some_iff.mp hwv
          cases h1; cases h2; rfl
        · cases hwv
      rw [hTT]
      exact lookup_nodup hnd' hyw
    -- the assumptions of the typings of the variables hold
    have hAsm : ∀ a, typedAsm R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) a = true → ∃ N : Int, ∀ m, N ≤ m →
        feval_boolA (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
          (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') a =
          .Ok true := by
      intro a ha
      have hTG := tysGraph_appGraph (cd := cd) (D := dataOf r) (O := O) (C := codesT O R.program cd) htys
      -- the values of the variables of the input, of their types
      have hTy : ∀ x T, R.vars.lookup x = some T → ∃ v, lookup_var bs x = .Ok v ∧
          (closedIn 100 [] (R.tyOf x T) = true →
            O.has_type R.program (Env.Env [] []) v (R.tyOf x T) = true) := by
        intro x T hxT
        obtain ⟨w, hw1, hw2⟩ := bind_lookup_typed
          (Q := fun v T => (OfTy R.ctors R.sorts (sigPlain T) v ∧
            O.has_type R.program (Env.Env [] (tyEnv T (R.bindsOf vs))) v T = true ∧
            isFnTy T = false) ∨
              (O.has_type R.program (Env.Env [] (tyEnv T (R.bindsOf vs))) v T = true ∧
                isFnTy T = true))
          (R.vars.map fun p => (p.1, R.tyOf p.1 p.2)) vs bs (by rw [List.map_map]; exact hbs)
          (by simpa using hvsC) x (R.tyOf x T)
          (by rw [lookup_map_snd, hxT]; rfl)
        refine ⟨w, hw1, fun hcl => ?_⟩
        rcases hw2 with ⟨-, h, -⟩ | ⟨h, -⟩ <;>
          (unfold tyEnv at h; rw [ite_eq_left hcl] at h; exact h)
      rcases typedAsm_spec ha with ⟨g, q, rfl, hqg⟩ | ⟨g, e, rfl, hpa | hwa | hda⟩ |
        ⟨x, T, hxT, hcl, hun⟩ | hset
      · -- the typing symbol of a variable, called at its lowering
        obtain ⟨x, T, k, k', g0, hxT, hctx, hf, hfn, hkk, hkT⟩ : ∃ x T k k' g0,
            R.vars.lookup x = some T ∧ L.ctx R x = some (.Variable q, k) ∧
            L.tys.find? (·.1 == g) = some (g0, k', R.tyOf x T) ∧
            closedIn 100 [] (R.tyOf x T) = true ∧ symKind k' k = true ∧
            L.fnKindOk R (R.tyOf x T) k = true := by
          rcases hqg.imp_left typedVars_spec with
            (⟨x, T, k, k', g0, hxT, -, hcl, hctx, hkk, hf, hkT⟩ | hfa) | hfa
          · exact ⟨x, T, k, k', g0, hxT, hctx, hf, hcl, hkk, hkT⟩
          all_goals
            obtain ⟨x, T, k, k', g0, hxT, -, hcl, hctx, hkk, hf, hkT⟩ := fnTypedAsm_spec hfa
            exact ⟨x, T, k, k', g0, hxT, hctx, hf, hcl, hkk, hkT⟩
        obtain ⟨v0, hv0, -, v', hvk, hfe⟩ := hEnv x _ _ hctx
        obtain ⟨w, hw, hty⟩ := hTy x T hxT
        simp only [env_vars] at hv0
        rw [hv0] at hw
        cases hw
        have hty0 : O.has_type R.program (Env.Env [] []) v0 (R.tyOf x T) = true := hty hfn
        refine ⟨1, fun m hm => typingSym_call hTG hf (by omega) (hfe m (by omega))
          ((vk_of_symKind hkk ((codesAtTy_link hO hTW).vk hkT hty0 hvk)).imp fun _ h => ⟨h.1, v0, hty0, h.2⟩)⟩
      · -- the typing symbol of the type of a path of the input, called at its lowering
        obtain ⟨g0, k, T, p, k', hf, hpT, hl, hkk, hkT⟩ := pathTypedIn_spec hpa
        obtain ⟨-, u, hu, hut⟩ := pathTy_eval hO hTW hVO 1000 p T hpT
        obtain ⟨-, u', hvku, B', -, hev⟩ := lowers_eval0 hO hTW hF hC hGf hApp hUn hUnT hGF
          hLamC hInl hRef hMerge hBase hPS rfl 0
          (Inox.Lowered.lower_lowers 1000 hl) _ _ _ hEnv 0 (le_refl _) _ (hu _ _ 0)
        exact ⟨max (max 0 B') 1, fun m hm => typingSym_call hTG hf (by omega)
          (hev m (by omega)) ((vk_of_symKind hkk
            ((codesAtTy_link hO hTW).vk hkT hut hvku)).imp fun _ h => ⟨h.1, _, hut, h.2⟩)⟩
      · -- the typing symbol of the type of a path of a witness, called at its lowering: the witness
        -- is a value of its closed type
        obtain ⟨y, T1, hyw, hadt, hcl1, hpa⟩ := witTypedAsm_spec hwa
        obtain ⟨g0, k, T, p, k', hf, hpT, hl, hkk, hkT⟩ := pathTypedIn_spec hpa
        obtain ⟨v, hv1, hEnvW⟩ := hWit y T1 hyw hadt hcl1
        obtain ⟨-, u, hu, hut⟩ := pathTy_eval (R := R.only y T1)
          (bs := append_env [.Binding y v] bs) hO hTW (fun x T0 hxT => by
            obtain ⟨rfl, rfl⟩ : x = y ∧ T0 = T1 := by
              simp only [InputRead.only, List.lookup] at hxT
              split at hxT
              · next h => exact ⟨by simpa using h, by simpa using hxT.symm⟩
              · cases hxT
            exact ⟨v, lookup_single_append _ _ _,
              has_type_open (E := append_env [.Binding x v] bs) hTW hcl1 hv1⟩) 1000 p T hpT
        obtain ⟨-, u', hvku, B', -, hev⟩ := lowers_eval0 hO hTW hF hC hGf hApp hUn hUnT hGF
          hLamC hInl hRef hMerge hBase hPS rfl 0
          (Inox.Lowered.lower_lowers 1000 hl) _ _ _ hEnvW 0 (le_refl _) _ (hu _ _ 0)
        exact ⟨max (max 0 B') 1, fun m hm => typingSym_call hTG hf (by omega)
          (hev m (by omega)) ((vk_of_symKind hkk
            ((codesAtTy_link hO hTW).vk hkT hut hvku)).imp fun _ h => ⟨h.1, _, hut, h.2⟩)⟩
      · -- the typing symbol of the type of a path of the input that mentions variables, which the
        -- graph reads at their values
        obtain ⟨h0, g0, k, T, δ, p, k', hf, hpT, hl, hkk, hkT⟩ := depTypedAsm_spec hda
        obtain ⟨u, hu, hut⟩ := depTy_eval hO hTW hVO 1000 p T δ hpT
        obtain ⟨-, u', hvku, B', -, hev⟩ := lowers_eval0 hO hTW hF hC hGf hApp hUn hUnT hGF
          hLamC hInl hRef hMerge hBase hPS rfl 0
          (Inox.Lowered.lower_lowers 1000 hl) _ _ _ hEnv 0 (le_refl _) _ (hu _ _ 0)
        have hG := typingD_graph (cd := cd) (O := O) (C := codesT O R.program cd) (D := dataOf r) htysA h0 hf
        rw [hinBs] at hG
        exact ⟨max (max 0 B') 1, fun m hm => typingGS_call hG (by omega)
          (hev m (by omega)) ((vk_of_symKind hkk
            ((codesAtTy_link hO hTW).vk hkT hut hvku)).imp fun _ h => ⟨h.1, _, hut, h.2⟩)⟩
      · -- the unfolded typing of a variable
        obtain ⟨v0, hv0, hty⟩ := hTy x T hxT
        have hty1 : O.has_type R.program (Env.Env [] []) v0 (R.tyOf x T) = true := hty hcl
        refine unfTypingOk_holds hO hTW (codesAtTy_link hO hTW) hTG hRH hBI hIH hEnv (fun hl B bs env' hE fuel v hv => ?_)
          40 _ _ none a hun v0 [] (fun A m => by simp only [fevalA, env_vars, hv0]) hty1
          (fun _ _ h => by cases h)
        obtain ⟨h1, v', h2, B', -, h3⟩ := lowers_eval0 hO hTW hF hC hGf hApp hUn hUnT hGF
          hLamC hInl hRef hMerge hBase hPS rfl fuel.toNat hl _ _ _ hE
          fuel (Int.self_le_toNat fuel) _ hv
        exact ⟨h1, v', h2, B', h3⟩
      · -- the unfolded typing of a variable of a set of integers
        obtain ⟨q, B0, B1, e, rest, b, x, T, U, rfl, hne, hΓe, hΓr, hpe, hpr, hwe, hwr, hlce, -,
          ⟨e0, hfe0⟩, ⟨e1, r1, hfr⟩, hxT, hU, hUi, hctx, hcs⟩ := setTypingAsm_spec hset
        obtain ⟨v0, hv0, hty⟩ := hTy x T hxT
        have hty1 : O.has_type R.program (Env.Env [] []) v0 (.SetType U) = true := by
          rw [← hU]
          exact hty (closed_tyOf hft hxT (by rw [hU]; rfl) (by rw [hU]; simp))
        obtain ⟨Bv, xs, rfl, hBv, hxs, fd, hfd⟩ := (Inox.Lowered.has_type_set hO hTW).mp hty1
        obtain ⟨v1, hv1, -, v', hvk, hfq⟩ := hEnv x _ _ hctx
        simp only [env_vars] at hv1
        rw [hv0] at hv1
        cases hv1
        have hvk' := Inox.Lowered.vk_all hvk
        cases v'
        case SetV Bq xs' =>
          obtain ⟨is0, isq, rfl, rfl, hisq⟩ := pm_int hvk'
          have hnd : is0.Nodup := by
            rw [distinct_ints hO fd is0] at hfd
            simpa using hfd
          have hsd : sdInts bs x = is0 := sdInts_eq hv0 hnd
          have hVar : ∀ m y, fevalA (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
              (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs')
              (.Variable y) = lookup_var bs' y := fun _ _ => by rw [fevalA]; rfl
          have hq : lookup_var bs' q = .Ok (.SetV Bq (isq.map .IntV)) := by
            rw [← hVar 0 q]; exact hfq 0 (le_refl _)
          by_cases h0 : is0 = []
          · refine ⟨0, fun m _ => setAsm_eval hO hq (fun h => absurd ?_ h)⟩
            exact List.eq_nil_iff_forall_not_mem.mpr fun k hk => by
              have := (hisq k).mpr hk; simp [h0] at this
          obtain ⟨i0, is, rfl⟩ : ∃ i0 is, is0 = i0 :: is := by
            cases is0 with
            | nil => exact absurd rfl h0
            | cons i0 is => exact ⟨i0, is, rfl⟩
          have hle : lookup_var bs' e = .Ok (.IntV i0) := by
            rw [hl' e (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hΓe, rfl⟩)]
            simp [g, queryVal, hpe, hAWnone e hwe, hwe, hΓe, hlce, sdElem_some hfe0 hsd]
          have hlr : lookup_var bs' rest = .Ok (.SetV .IntegerType (is.map .IntV)) := by
            rw [hl' rest (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hΓr, rfl⟩)]
            simp [g, queryVal, hpr, hAWnone rest hwr, hwr, hΓr, sdRest_some hfr hsd]
          have hints : ∀ w ∈ (i0 :: is).map Value.IntV, ∃ a, w = .IntV a := fun w hw => by
            obtain ⟨a, -, rfl⟩ := List.mem_map.mp hw
            exact ⟨a, rfl⟩
          -- the conjuncts of the body hold
          have hconj : ∀ c ∈ conjsOf b, ∃ N : Int, ∀ m, N ≤ m →
              feval_boolA (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
                (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
                (Env.Env [] bs') c = .Ok true := by
            intro c hc
            rcases hcs c hc with hrt | ⟨y, p, hp, rfl⟩ | ⟨g', g0, T', rfl, hfg, hT'⟩
            · -- the predicate of a refinement of the type of the elements, at the element
              have htu : O.has_type R.program (Env.Env [] []) (.IntV i0) U = true :=
                hxs _ List.mem_cons_self
              unfold refTypingAt at hrt
              simp only [Bool.and_eq_true] at hrt
              obtain ⟨hheld, hrt⟩ := hrt
              obtain ⟨r0, hr0, hlc⟩ := List.any_eq_true.mp hrt
              obtain ⟨-, f0, w, hf0, hw⟩ := refs_spec hO hTW hRH 100 U htu
                (fun r hr => List.all_eq_true.mp hheld r hr) r0 hr0
              obtain ⟨hh, w', rw', B'', -, hm⟩ := lowers_eval0 hO hTW hF hC hGf hApp hUn hUnT hGF
                hLamC hInl hRef hMerge hBase hPS rfl f0.toNat
                ((lowers_sound _ 1000).1 _ _ _ _ hlc) _ _ _
                (envOk_letIn (B := 0) (Γ := fun _ => none) (env := Env.Env [] []) (x := r0.1)
                  (fun _ _ _ h => by cases h) (.int i0) ⟨⟨_, rfl⟩, rfl⟩
                  (fun f _ => by rw [hVar]; exact hle)) f0
                (Int.self_le_toNat f0) _ hf0
              have hnp : ∀ a b, w ≠ .PropV a b := fun a b h => by
                subst h
                cases Inox.Lowered.has_primLike rfl hh
              rw [holds_true hnp hw] at rw'
              rw [vk_primLike_eq rfl rw'] at hm
              exact ⟨max f0 B'', fun m hm' => by simp [feval_boolA, hm m hm']⟩
            · -- a constraint of the input on the members of the set, at the element
              obtain ⟨hqm, hxy, hsh, hbt, hpv, -⟩ := setPredsOf_spec hp
              obtain ⟨n, hn⟩ := hsol _ hqm
              have hpe := setForall_members hO hTW hxy hsh hbt hpv hv0 hints hn i0 (by simp)
              rw [← peval_eq_pevalE, ← peval_pRen (z := e) p hsh hpv] at hpe
              refine ⟨0, fun m _ => ?_⟩
              have hv := fpeval_sound (A := asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
                (linkProgram R r L0)) (G := appGraph cd O R L (codesT O R.program cd) (dataOf r))
                (P := linkProgram R r L0) (fuel := m) (env := Env.Env [] bs') hO hle _ hpe
              simp [feval_boolA, hv]
            · -- the typing symbol of the type of the set, or of the set of its refined members,
              -- at the rest
              have hmemis : ∀ i ∈ is, Value.IntV i ∈ (i0 :: is).map Value.IntV := fun i hi => by
                simp [hi]
              have hdis : distinct_values O R.program 0 (is.map .IntV) = .Ok true := by
                rw [distinct_ints hO 0 is]
                simpa using (List.nodup_cons.mp hnd).2
              have hrt : O.has_type R.program (Env.Env [] []) (.SetV Bv (is.map .IntV)) T' = true := by
                rcases hT' with rfl | ⟨rfl, z, y, p, hp, rfl⟩
                · refine (Inox.Lowered.has_type_set hO hTW).mpr ⟨Bv, _, rfl, hBv, fun w hw => ?_, 0, hdis⟩
                  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
                  exact hxs _ (hmemis i hi)
                · obtain ⟨hqm, hxy, hsh, hbt, hpv, -⟩ := setPredsOf_spec hp
                  obtain ⟨n, hn⟩ := hsol _ hqm
                  refine (Inox.Lowered.has_type_set hO hTW).mpr ⟨Bv, _, rfl,
                    hBv.trans (erase_resolve_ref hO z _).symm, fun w hw => ?_, 0, hdis⟩
                  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
                  have hpe := setForall_members hO hTW hxy hsh hbt hpv hv0 hints hn i (hmemis i hi)
                  rw [← peval_eq_pevalE, ← peval_pRen (z := z) p hsh hpv] at hpe
                  refine (Inox.Lowered.has_type_ref hO hTW).mpr ⟨hO.int_typed,
                    hTW.holds_of_eval_true hO (fuel := 0) ?_⟩
                  exact peval_sound hO (by simp [env_bind, env_vars, lookup_var]) _ hpe
              refine ⟨1, fun m hm => typingSym_call hTG hfg (by omega) (by rw [hVar]; exact hlr)
                (typingAt_of ⟨_, hrt, show VK (L.sig R).cmap _ (.mset (some .IntegerType) .int)
                  (.SetV Bv (is.map .IntV)) (.SetV .IntegerType (is.map .IntV)) from
                    pm_int_refl is⟩)⟩
          obtain ⟨N, hN⟩ := fuel_all (Q := fun m c => feval_boolA
            (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
            (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
            (Env.Env [] bs') c = .Ok true) (conjsOf b) hconj
          refine ⟨max N 0, fun m hm => setAsm_eval hO hq fun _ => ⟨i0, is, fun k => by rw [← hisq]; simp, hle, hlr, ?_⟩⟩
          by_cases hA : ∃ cs, b = .And cs
          · obtain ⟨cs, rfl⟩ := hA
            rw [fevalA]
            exact feval_andA_true fun c hc => hN c hc m (by omega)
          · exact fevalA_of_boolA (hN b (by rw [conjsOf_not_and hA]; exact List.mem_singleton_self _)
              m (by omega))
        all_goals exact (hvk' : False).elim
    -- an expression of the query that a constraint entails
    -- the guards of quantifiers that are the typings of their parameters
    have hTk : ∀ env2, TypGuardsOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
        R.program (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) 0 env2 (typGuards R L) :=
      fun env2 => typGuards_ok hO hTW (codesAtTy_link hO hTW)
        (tysGraph_appGraph (cd := cd) (D := dataOf r) (O := O) (C := codesT O R.program cd) htys) hRH hBI hIH
        fun hl B bs env' hE fuel v hv => by
          obtain ⟨h1, v', h2, B', -, h3⟩ := lowers_eval0 hO hTW hF hC hGf hApp hUn hUnT hGF
            hLamC hInl hRef hMerge hBase hPS rfl fuel.toNat hl _ _ _ hE
            fuel (Int.self_le_toNat fuel) _ hv
          exact ⟨h1, v', h2, B', h3⟩
    -- the operands of extensional equalities, memberships and inclusions
    have hOpX : ∀ (all : Bool) (bsX : List Binding), (all = true → ∀ y T, (L.gkeys R).lookup y = some T →
          lookup_var bsX y = .Ok (awVal cd R L (AW ++ AWg) y)) →
        (∀ y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst,
          lookup_var bsX y = .Ok (g y)) → ∀ B (Γ : Id → Option (Expr × LK)) Δ vars a a' k f v, 0 ≤ f →
        EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap
          (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B Γ (Env.Env [] vars) (Env.Env [] bsX)
          (linkCT O cd R L) → DeclV O R.program Δ vars →
        fkE (L.sig R) R L all (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) Γ Δ a a' k = true →
        feval noGraph O R.program f (Env.Env [] vars) a = .Ok v →
        ∃ v', RelO O R.program (kindTy R L) (XRel O R L) k v v' ∧ ∃ N : Int, ∀ m, N ≤ m →
          feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
            (Env.Env [] bsX) a' = .Ok v' := by
      intro all bsX hga hlX B Γ Δ vars a a' k f v h0 hE hΔ hk hv
      exact fkE_rel hO hTW hEC (hCanX bsX hlX) (hσX all bsX hga hlX)
        (fun v hv hlc => by
          obtain ⟨h1, v', h2, B', -, h3⟩ := lowers_eval0 hO hTW hF hC hGf hApp hUn hUnT hGF
            hLamC hInl hRef hMerge hBase hPS rfl f.toNat
            ((lowers_sound _ 1000).1 _ _ _ _ hlc) _ _ _ hE f (Int.self_le_toNat f) _ hv
          exact ⟨h1, v', h2, max f B', h3⟩) hE hΔ hk hv
    have hDecl : DeclV O R.program R.declTys bs := declV_input hO hTW hSolIn hbs
    have hHoldF : ∀ q', (R.final.any fun q => holdsCheck (L.sig R) R.sorted (qdOf R r L) (typGuards R L)
        (if dataLinkCheck R L (linkProgram R r L0) L.sortPairs then L.sortPairs else []) (L.ctx R)
        (typings R ++ R.final) (L.wg R) L.ω (Link.exs R) 1000 q (lamSub L q')) = true →
        ∃ N : Int, ∀ m, N ≤ m → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
          (linkProgram R r L0) m (Env.Env [] bs') q' = .Ok (.BoolV true) := by
      intro q' hq'
      obtain ⟨q, hqf, hqq⟩ := List.any_eq_true.mp hq'
      obtain ⟨q0, hq0, hfq⟩ := List.mem_map.mp hqf
      obtain ⟨n, hn0⟩ := hsol q0 hq0
      obtain ⟨n', hn⟩ := finalOf_refines hO hTW R q0 _ _ _ (hfacts' n) hn0
      rw [hfq] at hn
      have hqN := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left n' 0) q _).ok hn
      obtain ⟨B', hB'⟩ := holds_sound hO hTW hTQ hF hC hGf hApp hUn hUnT hGF hLamC hInl
        hRef hMerge hBase hPS rfl (Pc := R.sorted) ⟨rfl, rfl⟩
        (fun _ _ _ _ hd hcl ht => ⟨dsorts_has hO hTW hd hcl ht, dsorts_noCloT hO hTW hd hcl ht⟩) hBI hIH hRH hGFs hTI hUp rfl hCgW hEnv (fun e he p hp => (hW e he p hp).mono fun _ _ _ h => witDK_or h) (keysIn_link hwkN)
          (qdOf_wf hO (dataOk_of_check (by
            simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hLrefs) (hTk _)
            1000 q (lamSub L q')
        (max n' 0)
        (le_max_right _ _) hNt
        hqq hqN
      exact hLS q' ⟨_, hB'⟩
    -- an expression of the query that a proposition of the input is lowered to
    have hPlowF : ∀ q', plowOk R r L q' = true → ∃ N : Int, ∀ m, N ≤ m →
        PHe (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs') m q' := by
      intro q' hplow
      unfold plowOk plowR at hplow
      rw [← hLp0] at hplow
      simp only [Bool.and_eq_true, List.any_eq_true] at hplow
      obtain ⟨hshape, q, hqR, hpq, hlow⟩ := hplow
      obtain ⟨f0, hf0⟩ := hsol q hqR
      have hf := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left f0 0) q _).ok hf0
      have hB : ∀ f0 : Int, ∀ e e', holdsCheck (L.sig R) R.sorted (qdOf R r L) (typGuards R L)
            (if dataLinkCheck R L (linkProgram R r L0) L.sortPairs = true then L.sortPairs else [])
            (L.ctx R) (typings R ++ R.final) (L.wg R) L.ω (Link.exs R) 1000 e (lamSub L e') = true →
          ftruthA (asmC noGraph O R.program) noGraph O R.program (max f0 0) (Env.Env [] bs) e =
            .Ok true →
          ∃ N : Int, ∀ m, N ≤ m →
            feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') e' =
              .Ok (.BoolV true) := by
        intro f0 e e' hH he
        exact hLS e' (holds_sound hO hTW hTQ hF hC hGf hApp hUn hUnT hGF hLamC hInl
          hRef hMerge hBase hPS rfl (Pc := R.sorted) ⟨rfl, rfl⟩
          (fun _ _ _ _ hd hcl ht => ⟨dsorts_has hO hTW hd hcl ht, dsorts_noCloT hO hTW hd hcl ht⟩) hBI hIH hRH hGFs hTI hUp rfl hCgW hEnv (fun e he p hp => (hW e he p hp).mono fun _ _ _ h => witDK_or h) (keysIn_link hwkN)
          (qdOf_wf hO (dataOk_of_check (by
            simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hLrefs) (hTk _)
          1000 e (lamSub L e') (max f0 0) (le_max_right _ _) hNt hH he)
      -- the Boolean expressions are lowered soundly
      have hVal : ∀ (E' : Env) B (Γ : Id → Option (Expr × LK)) env e e' k fuel v,
          EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds
            (CodeTy O R L) B Γ env E' (linkCT O cd R L) →
          Inox.Lowered.lowersCheck (L.sig R) 1000 Γ e e' k = true →
          feval noGraph O R.program fuel env e = .Ok v →
          Has (L.sig R).kinds (CodeTy O R L) k v ∧
            ∃ v', VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L) ∧ ∃ B' : Int, ∀ m, B' ≤ m →
              feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m E' e' = .Ok v' := by
        intro E' B Γ env e e' k fuel v hEo hlc hev
        obtain ⟨hh, v', rv, B', -, hm⟩ := Inox.Lowered.lowers_eval0 hO hTW hF hC hGf hApp hUn hUnT hGF
          hLamC hInl hRef hMerge hBase hPS rfl fuel.toNat ((Inox.Lowered.lowers_sound _ 1000).1 _ _ _ _ hlc)
          _ env _ hEo fuel (Int.self_le_toNat fuel) _ hev
        exact ⟨hh, v', rv, max fuel B', hm⟩
      have hLow : ∀ (E' : Env) B (Γ : Id → Option (Expr × LK)) env e e' fuel r', 0 ≤ fuel →
          env_types env = [] →
          EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds
            (CodeTy O R L) B Γ env E' (linkCT O cd R L) →
          Inox.Lowered.lowersCheck (L.sig R) 1000 Γ e e' .prim = true →
          ftruth noGraph O R.program fuel env e = .Ok r' →
          ∃ B' : Int, ∀ m, B' ≤ m → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m E' e' = .Ok (.BoolV r') := by
        intro E' B Γ env e e' fuel r' _ _ hEo hlc he
        obtain ⟨v, hev, hvt⟩ := Inox.Closures.ftruth_vt he
        obtain ⟨hh, v', rv, B', hm⟩ := hVal E' B Γ env e e' _ fuel v hEo hlc hev
        obtain rfl := vt_prim_bool hh hvt
        rw [Inox.Lowered.vk_primLike_eq rfl rv] at hm
        exact ⟨B', hm⟩
      -- the negated quantifiers are lowered to expressions that don't hold
      have hHF : ∀ e e', (R.extEq && (Link.exs R).any (Inox.Lowered.exprEq 1000 e) &&
            falseQ (L.sig R) R L (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (typGuards R L) (L.wg R) (L.ω ++ L.ωg) 1000 (L.ctx R) R.declTys e e' &&
            (L.gkeys R).all fun (y, _) => !occurs_free y e') = true →
          ftruthA (asmC noGraph O R.program) noGraph O R.program (max f0 0) (Env.Env [] bs) e =
            .Ok false →
          ∃ N, ∀ m, N ≤ m → NF O (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) (dataOf r)
            (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs') m e' := by
        intro e e' hq hh
        simp only [Bool.and_eq_true, List.any_eq_true] at hq
        obtain ⟨⟨⟨hx, e0, he0, hee⟩, hq⟩, hfr⟩ := hq
        have hE : IsExt R.program := by simp [IsExt, InputRead.program, hx]
        -- the witnesses that the query leaves out, bound after the variables of the query, which
        -- the expressions of the query don't read
        obtain ⟨gb, hgb, hlg⟩ := bind_map (awVal cd R L (AW ++ AWg)) ((L.gkeys R).map Prod.fst)
        have hgkΓ : ∀ y ∈ (L.gkeys R).map Prod.fst, y ∉ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst := by
          intro y hy hyq
          obtain ⟨⟨y', T⟩, hyT, rfl⟩ := List.mem_map.mp hy
          have h1 := hgk _ hyT
          simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at h1
          obtain ⟨⟨y'', T'⟩, hm, he⟩ := List.mem_map.mp hyq
          exact h1.2 _ hm he
        have hlgo : ∀ y ∈ (L.gkeys R).map Prod.fst,
            lookup_var (bs' ++ gb) y = .Ok (awVal cd R L (AW ++ AWg) y) := by
          intro y hy
          rw [lookup_app_stuck (lookup_stuck_of_bind hbs' (hgkΓ y hy))]
          exact hlg y hy
        have hag : ∀ e, (∀ z, occurs_free z e = true → z ∉ (L.gkeys R).map Prod.fst) →
            Inox.Local.Agree e (bs' ++ gb) bs' := by
          intro e he z hz
          cases h : lookup_var bs' z with
          | Ok v => exact lookup_app_ok h
          | Stuck => rw [lookup_app_stuck h, lookup_stuck_of_bind hgb (he z hz)]
          | OutOfFuel => exact absurd h (Inox.Equivalent.lookup_not_oof _ _)
        have hagB : ∀ e, (∀ z, occurs_free z e = true → ∃ w, lookup_var bs' z = .Ok w) →
            Inox.Local.Agree e bs' (bs' ++ gb) := by
          intro e he z hz
          obtain ⟨w, hw⟩ := he z hz
          rw [hw, lookup_app_ok hw]
        have hEnvG : EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap
            (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) 0 (L.ctx R) (Env.Env [] bs)
            (Env.Env [] (bs' ++ gb)) (linkCT O cd R L) := by
          intro x y k hx
          obtain ⟨v, h1, h2, v', h3, h4⟩ := hEnv x y k hx
          obtain ⟨z, hz⟩ := ctx_target hx
          refine ⟨v, h1, h2, v', h3, fun f hf => ?_⟩
          rw [← Inox.FLocal.feval_local (hagB y fun z' hz' => ?_)]
          · exact h4 f hf
          · rw [ctxVar_free hz hz']
            exact ctxVar_bound hz (h4 f hf)
        have hlG : ∀ y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst,
            lookup_var (bs' ++ gb) y = .Ok (g y) := fun y hy => lookup_app_ok (hl' y hy)
        have hWG : ∀ e ∈ Link.exs R, ∀ p ∈ witsC O R.program (L.wg R) (L.ω ++ L.ωg) (Env.Env [] bs) e,
            WitL (L.sig R).cmap (codesT O R.program cd) (Env.Env [] (bs' ++ gb)) p (L.wg R) (L.ω ++ L.ωg)
              (linkCT O cd R L) (dataWitI (L.sig R)) := by
          intro e he p hp
          rcases witsC_app O R.program (L.wg R) L.ω L.ωg _ e p hp with hp | hp
          · obtain ⟨v', h1, h2, h3⟩ := (hW e he p hp).mono
              (dk' := dataWitI (L.sig R)) fun s tps i h => witDK_or h
            exact ⟨v', lookup_app_ok h1, h2, h3⟩
          · have hpA : p ∈ AWg := List.mem_flatMap.mpr ⟨e, he, hp⟩
            obtain ⟨T, hT, hwv⟩ := hAWgty p hpA
            have hTI := hgk _ hT
            have hTI' : T = .IntegerType := by
              have := hTI.1; revert this; cases T <;> simp
            subst hTI'
            have hk : p.1 ∈ (L.gkeys R).map Prod.fst := List.mem_map.mpr ⟨_, hT, rfl⟩
            have hgn : (L.gkeys R).lookup p.1 ≠ none := by
              obtain ⟨b, hb, -⟩ := lookup_of_mem hT
              simp [hb]
            have hwn : (L.wkeys R).lookup p.1 = none := by
              cases hw : (L.wkeys R).lookup p.1 with
              | none => rfl
              | some U => exact absurd (hwg _ _ hw) hgn
            have hv : awVal cd R L (AW ++ AWg) p.1 = p.2 := by
              rcases hwv with hwv | ⟨s, tps, E, hs, -⟩ | hwv
              · obtain ⟨y, w⟩ := p
                cases w <;> simp [WitV, WitV.WitV0, keptTy] at hwv
                simp only [awVal, List.lookup_append, hAWnone _ hwn, Option.none_or,
                  lookup_nodup hAWgnd hpA, lowerT_int]
              · cases hs
              · obtain ⟨⟨_, _, hfs⟩ | ⟨_, _, hfs⟩, -⟩ := hwv <;> cases hfs
            refine witL_of_eq ?_ ?_
            · simp only [env_vars]; rw [hlgo _ hk, hv]
            · rcases hwv with hwv | ⟨s, tps, E, hs, -⟩ | hwv
              · obtain ⟨y, w⟩ := p
                cases w <;> simp [WitV, WitV.WitV0, keptTy] at hwv
                rfl
              · cases hs
              · obtain ⟨⟨_, _, hfs⟩ | ⟨_, _, hfs⟩, -⟩ := hwv <;> cases hfs
        have hga : true = true → ∀ y T, (L.gkeys R).lookup y = some T →
            lookup_var (bs' ++ gb) y = .Ok (awVal cd R L (AW ++ AWg) y) := fun _ y T hT =>
          hlgo y (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hT, rfl⟩)
        obtain rfl := Inox.Lowered.exprEq_eq _ _ _ hee
        obtain ⟨N, hN⟩ := falseQ_sound hO hEC hTW hE hCgW
          (fun _ _ _ _ hd hcl ht => ⟨dsorts_has hO hTW hd hcl ht, dsorts_noCloT hO hTW hd hcl ht⟩)
          (hTk _) (hLow _) (fun B Γ vars => hVal _ B Γ (.Env [] vars)) (hσX true (bs' ++ gb) hga hlG) (fun B Γ Δ vars a a' k f v h0 hE hΔ h hv =>
            hOpX true (bs' ++ gb) hga hlG B Γ Δ vars a a' k f v h0 hE hΔ h hv)
          (extX_link hO hTW hEC hE hC) (extS_link hO hTW hEC hE hC) rfl 1000 _ _ bs _ e' (max f0 0)
          (le_max_right _ _) hEnvG hDecl hq hh (fun p hp => hWG _ he0 p (by
            cases e <;> first | simpa [witsC] using hp | simp [wits] at hp)) (by
            have := keysIn_linkG (O := O) (cd := cd) hwkN hgkF _ he0
            cases e <;> first
              | simpa [witKeysP, InputRead.program, witKeysC] using this
              | exact fun k hk _ => by simp [witKeys] at hk)
        refine ⟨N, fun m hm => nf_local (hN m hm) (hag e' fun z hz hzg => ?_)⟩
        obtain ⟨⟨y, T⟩, hyT, rfl⟩ := List.mem_map.mp hzg
        have := List.all_eq_true.mp hfr _ hyT
        simp [hz] at this
      -- a context and its environment, outside bindings those of the input
      let Inv : LetCtx → Env → Prop := fun c E => ∃ vs, E = .Env [] vs ∧
        (∃ B', EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap
          (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B' c.Γ (.Env [] vs) (Env.Env [] bs') (linkCT O cd R L)) ∧
        DeclV O R.program c.Δ vs ∧ (c.top = true → vs = bs)
      have hBI' : ∀ c E, Inv c E → ∀ f0 : Int, ∀ e e',
          (if c.top = true then
            holdsCheck (L.sig R) R.sorted (qdOf R r L) (typGuards R L)
              (if dataLinkCheck R L (linkProgram R r L0) L.sortPairs = true then L.sortPairs else [])
              (L.ctx R) (typings R ++ R.final) (L.wg R) L.ω (Link.exs R) 1000 e (lamSub L e')
            else lowersCheck (L.sig R) 1000 c.Γ e (lamSub L e') .prim) = true →
          ftruthA (asmC noGraph O R.program) noGraph O R.program (max f0 0) E e = .Ok true →
          ∃ N : Int, ∀ m, N ≤ m →
            feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') e' =
              .Ok (.BoolV true) := by
        rintro c _ ⟨vs, rfl, ⟨B1, hE1⟩, -, ht⟩ f0 e e' hq hh
        split at hq
        · next hct =>
          obtain rfl := ht hct
          exact hB f0 e e' hq hh
        · exact hLS e' (hLow _ _ _ _ e (lamSub L e') _ true (le_max_right _ _) rfl hE1 hq hh)
      obtain ⟨N, hN⟩ := (plow_sound (Rel := RelO O R.program (kindTy R L) (XRel O R L))
        (X := letCtx (L.sig R)) (Inv := Inv)
        (fun c E ⟨vs, hE1, ⟨B1, hE2⟩, hD, _⟩ e e' k hk v hv => by
          subst hE1
          have hk' := hk.elim id id
          simp only [Bool.and_eq_true] at hk'
          exact fkR_relK hO (fun a v h hv => hOpX false bs' (fun h => by cases h) hl' B1 c.Γ c.Δ
            vs a e' k (max f0 0) v (le_max_right _ _) hE2 hD h hv) hk'.2 hv)
        (fun c E hI => hBI' c E hI f0)
        (fun c E hI a a' ha hh => by
          obtain ⟨m, hm⟩ := (Inox.FMono.asmC_as_iff hO).mp hh
          exact hBI' c E hI m a a' ha
            ((Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left m 0) a _).ok hm))
        (fun _ k v w v' w' a b a' b' m hf hf' hv hw h ha hb => by
          simp only [Bool.and_eq_true] at hf
          have hE : IsExt R.program := by simp [IsExt, InputRead.program, hf.1]
          exact extP_kind (L := L) hO hTW hEC hE (extX_link hO hTW hEC hE hC)
            (fkR_kind hf.2) hv hw h ha hb)
        (fun _ k k' v w v' w' a b a' b' m hf hf' hc hv hw h ha hb => by
          simp only [Bool.and_eq_true] at hf hf'
          have hE : IsExt R.program := by simp [IsExt, InputRead.program, hf.1]
          exact extN_kind hO hTW hEC hE (extX_link hO hTW hEC hE hC)
            (fkR_kind hf.2) (fkR_kind hf'.2) hc hv hw h ha hb)
        (fun _ e he v hv => boolExpr_eval hO he (Inox.Truth.feval_sound_guarded hO hTW hv))
        (fun c E ⟨vs, hE1, ⟨B1, hE2⟩, _, ht⟩ e e' hq hh => by
          subst hE1
          simp only [Bool.or_eq_true] at hq
          rcases hq with hq | hq
          · -- a Boolean expression that doesn't hold, lowered as the other constraints
            obtain ⟨B', hm⟩ := hLow _ _ _ _ e (lamSub L e') _ false (le_max_right _ _) rfl hE2 hq hh
            exact ⟨max B' 1, fun m hm' => nf_of_false (hσ _ _ _ (le_trans (le_max_right _ _) hm')
              (hm m (le_trans (le_max_left _ _) hm')))⟩
          · simp only [Bool.and_eq_true, and_assoc] at hq
            obtain rfl := ht hq.1
            exact hHF e e' (by simpa only [Bool.and_eq_true, and_assoc] using hq.2) hh)
        hO
        (fun _ k a a' v v' A xs s' m hfk hv hs => by
          have hfx := hfk.elim id id
          simp only [Bool.and_eq_true] at hfx
          exact (extS_link hO hTW hEC (by simp [IsExt, InputRead.program, hfx.1]) hC).mem _ _ _ _ _ _ _ hv hs)
        (fun _ k a a' A xs s' B ys t' m hfk h1 h2 => by
          have hfx := hfk.elim id id
          simp only [Bool.and_eq_true] at hfx
          exact (extS_link hO hTW hEC (by simp [IsExt, InputRead.program, hfx.1]) hC).sub _ _ _ _ _ _ _ _ h1 h2)
        Inox.FLocal.asmC_local
        (guardOkN_sound (fun g' hg => by
          -- a guard that a typing or a final constraint entails
          unfold guardOk at hg
          rw [← hLp0] at hg
          simp only [Bool.or_eq_true, List.any_eq_true] at hg
          rcases hg with hg | ⟨e, he, hH⟩
          · -- an assumption of the typings of the variables
            obtain ⟨Na, hNa⟩ := hAsm g' hg
            exact ⟨Na, fun m hm => feval_boolA_true (hNa m hm)⟩
          obtain ⟨m0, hm0⟩ := hNt e he
          exact hLS g' (holds_sound hO hTW hTQ hF hC hGf hApp hUn hUnT hGF hLamC hInl
              hRef hMerge hBase hPS rfl (Pc := R.sorted) ⟨rfl, rfl⟩
              (fun _ _ _ _ hd hcl ht => ⟨dsorts_has hO hTW hd hcl ht, dsorts_noCloT hO hTW hd hcl ht⟩) hBI hIH hRH hGFs hTI hUp rfl hCgW hEnv (fun e he p hp => (hW e he p hp).mono fun _ _ _ h => witDK_or h) (keysIn_link hwkN)
              (qdOf_wf hO (dataOk_of_check (by
                simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hLrefs) (hTk _)
              1000 e (lamSub L g') (max m0 0) (le_max_right _ _) hNt hH
              ((Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left m0 0) e _).ok hm0))) 4)
        (fun c E x v c' w ⟨vs, hE1, ⟨B1, hE2⟩, hD, _⟩ hc hw => by
          subst hE1
          obtain ⟨h1, h2, h3⟩ := envOk_bind
            (fun e' k hl => hVal _ B1 c.Γ (.Env [] vs) v e' k _ w hE2 hl hw) hE2 hD hc
          exact ⟨_, rfl, h2, h3, fun h => by rw [h1] at h; cases h⟩)
        1000 _ _ ⟨bs, rfl, ⟨0, hEnv⟩, hDecl, fun _ => rfl⟩).1 q q' hlow hf
      exact ⟨N, fun m hm => ⟨(hN m hm).1, fun hfe => (hN m hm).2 hfe (by
        simp only [hfe, Bool.false_or, Bool.not_false, Bool.true_and, Bool.or_eq_true,
          Bool.and_eq_true] at hshape
        exact hshape.elim (·.1) id)⟩⟩
    have hPHq : ∀ q', (∃ N : Int, ∀ m, N ≤ m →
        PHe (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs') m q') →
        ∃ n, feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) n
            (Env.Env [] bs') q' = .Ok (.BoolV true) ∨
          Inox.Bridge.hasFnEq (dataOf r) (sigsR r)
            (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q' = true ∧
          QH (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) (sigsR r) n
            (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs') q' := by
      intro q' ⟨N, hN⟩
      cases hfe : Inox.Bridge.hasFnEq (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q'
      · exact ⟨N, .inl ((hN N (le_refl _)).2 hfe)⟩
      · exact ⟨N, .inr ⟨rfl, (hN N (le_refl _)).1⟩⟩
    -- the assumptions of the typings hold, whatever is under them
    have hOk : ∀ b, (lowerOkW R r L (lowM R r L) b || (R.final.any fun q => holdsCheck (L.sig R) R.sorted (qdOf R r L) (typGuards R L)
          (if dataLinkCheck R L (linkProgram R r L0) L.sortPairs then L.sortPairs else []) (L.ctx R)
          (typings R ++ R.final) (L.wg R) L.ω (Link.exs R) 1000 q (lamSub L b)) || plowOk R r L b) = true →
        ∃ N : Int, ∀ m, N ≤ m → PHe (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
          (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
          (Env.Env [] bs') m b := by
      intro b h
      simp only [Bool.or_eq_true] at h
      rcases h with (h | h) | h
      · exact (hLowW b h).imp fun _ h m hm => phe_of_eval (h m hm)
      · exact (hHoldF b h).imp fun _ h m hm => phe_of_eval (h m hm)
      · exact hPlowF b h
    have hq1 := hq q' hq'
    simp only [Bool.or_eq_true, List.any_eq_true] at hq1
    rcases hq1 with (((hlowC | hlit) | ⟨q, hqf, hqq⟩) | hplow) | hasm
    pick_goal 5
    · -- the conjunct that the constraints are lowered to, under assumptions of typings
      rcases hasm with hasm | hasm
      · exact hPHq q' (typedAsmsOk_holds hAsm hOk 4 q' hasm)
      · obtain ⟨k, -, hok⟩ := List.any_eq_true.mp hasm
        obtain ⟨N, hN⟩ := hOk _ hok
        obtain ⟨N', hN'⟩ := ev_all (Q := fun m e => feval (appGraph cd O R L (codesT O R.program cd)
            (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') e = .Ok (.BoolV true)) _
          fun e he => (hAsm (iteTrue e) (stripGuards_hd (hd := fun e => typedAsm R L
              (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (iteTrue e)) _ _ _ he)).imp fun _ h m hm =>
            fevalA_of_boolA (iteTrue_true (h m hm))
        exact hPHq q' ⟨max N N', fun m hm => guardStrip_phe (hd := fun e => typedAsm R L
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (iteTrue e)) (k + 1) q'
          (hN' _ (le_trans (le_max_right N N') hm)) (hN _ (le_trans (le_max_left N N') hm))⟩
    · obtain ⟨N, hN⟩ := hLowF q' hlowC
      exact ⟨N, .inl (hN N (le_refl _))⟩
    pick_goal 3
    · -- an expression of the query that a proposition of the input is lowered to
      exact hPHq q' (hPlowF q' hplow)
    by_cases hnr : ∃ y y', q' = .Equals (.Variable y) (.Variable y')
    · -- a variable of the query equal to itself
      obtain ⟨y, y', rfl⟩ := hnr
      simp only [litOk, Bool.and_eq_true, beq_iff_eq] at hlit
      obtain ⟨rfl, hyT⟩ := hlit
      split at hyT
      · cases hyT
      · cases hyT
      next T hns hm =>
      have hmm := Inox.Lowered.mem_of_lookup hm
      refine hPHq _ ⟨0, fun m _ => varEq_holds hO (dataOk_of_check hsrc'.1.1.1.1)
        (foData_of_check hsrc'.1.1.1.1) (progData_programWithR _ _ _ _ _) ?_ hm
        (fun As B h => hns As B (h ▸ rfl)) (hl' y (List.mem_map.mpr ⟨_, hmm, rfl⟩))
        (forall₂_mapP_mem g hvs' _ hmm)⟩
      simp only [plainCheck, Bool.and_eq_true, List.all_eq_true] at hplain
      exact hplain.1.2 _ hq'
    replace hnr : ∀ y y', q' ≠ .Equals (.Variable y) (.Variable y') :=
      fun y y' h => hnr ⟨y, y', h⟩
    all_goals refine Exists.imp (fun _ h => Or.inl h) ?_
    · -- an expression that the solver assumed of its own
      have hlv : ∀ y, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).any (·.1 == y) = true →
          L.pre y = none → (L.wkeys R).lookup y = none →
          ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y matches some .BooleanType) = true →
          (.Variable y ∈ queryOf r.tuples (appIds r) r.query ∨
            .Not (.Variable y) ∈ queryOf r.tuples (appIds r) r.query) →
          lookup_var (env_vars (Env.Env [] bs')) y =
            .Ok (.BoolV (!negated (queryOf r.tuples (appIds r) r.query) y)) := by
        intro y hy hpre hnw hyb hyq
        have hyb : (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y = some .BooleanType := by
          revert hyb
          cases (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y with
          | none => simp
          | some T => cases T <;> simp
        obtain ⟨p, hp, hpy⟩ := List.any_eq_true.mp hy
        have hl := hl' y (List.mem_map.mpr ⟨p, hp, beq_iff_eq.mp hpy⟩)
        simp only [g, queryVal, hpre, hAWnone y hnw, hnw, hyb] at hl
        simp only [env_vars, hl]
      unfold litOk at hlit
      split at hlit
      · exact ⟨0, by simp only [fevalA]⟩
      · next y =>
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
          Option.isNone_iff_eq_none] at hlit
        obtain ⟨⟨⟨⟨hpre, hnw⟩, hy⟩, hn⟩, hyb⟩ := hlit
        exact ⟨0, by simp only [fevalA, hlv y hy hpre hnw hyb (.inl hq'), hn, Bool.not_false]⟩
      · next y =>
        simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hlit
        obtain ⟨⟨⟨hpre, hnw⟩, hy⟩, hyb⟩ := hlit
        have hn : negated (queryOf r.tuples (appIds r) r.query) y = true :=
          List.any_eq_true.mpr ⟨_, hq', by simp⟩
        exact ⟨0, by
          simp only [fevalA, feval_boolA, hlv y hy hpre hnw hyb (.inr hq'), hn, Bool.not_true,
            Bool.not_false]⟩
      · exact absurd rfl (hnr _ _)
      · cases hlit
    obtain ⟨q0, hq0, hfq⟩ := List.mem_map.mp hqf
    obtain ⟨n, hn0⟩ := hsol q0 hq0
    obtain ⟨n', hn⟩ := finalOf_refines hO hTW R q0 _ _ _ (hfacts' n) hn0
    rw [hfq] at hn
    have hqN := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left n' 0) q _).ok hn
    suffices hsub : ∃ B' : Int, ∀ f, B' ≤ f → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
        (linkProgram R r L0) f (Env.Env [] bs') (lamSub L q') = .Ok (.BoolV true) by
      obtain ⟨N, hN⟩ := hLS q' hsub
      exact ⟨N, hN N (le_refl _)⟩
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hqq
    rcases hqq with hqq | ⟨hNR, hqq⟩
    · obtain ⟨B', hB'⟩ := holds_sound hO hTW hTQ hF hC hGf hApp hUn hUnT hGF hLamC hInl
        hRef hMerge hBase hPS rfl (Pc := R.sorted) ⟨rfl, rfl⟩
        (fun _ _ _ _ hd hcl ht => ⟨dsorts_has hO hTW hd hcl ht, dsorts_noCloT hO hTW hd hcl ht⟩) hBI hIH hRH hGFs hTI hUp rfl hCgW hEnv (fun e he p hp => (hW e he p hp).mono fun _ _ _ h => witDK_or h) (keysIn_link hwkN)
          (qdOf_wf hO (dataOk_of_check (by
            simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hLrefs) (hTk _)
            1000 q (lamSub L q')
        (max n' 0)
        (le_max_right _ _) hNt
        hqq hqN
      exact ⟨_, hB'⟩
    · -- the skolems of the quantifiers of the input that hold are integers
      have hSk : ∀ y T, (skolemVars L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)).lookup y = some T →
          (uwitKind (L.sig R).instOf T).isSome = true → ∃ v, lookup_var (env_vars (Env.Env [] bs')) y = .Ok v ∧
            UWitV O (linkProgram R r L0) v T := by
        intro y T hy _
        obtain ⟨hm, hpT⟩ := List.mem_filter.mp (Inox.Lowered.mem_of_lookup hy)
        simp only [Bool.and_eq_true] at hpT
        have hT : T = .IntegerType := by revert hpT; cases T <;> simp
        subst hT
        have ht := forall₂_mapP_mem g hvsT' _ hm (.inr fun _ _ h => by cases h)
        simp only at ht
        refine ⟨g y, by simpa only [env_vars] using hl' y (List.mem_map.mpr ⟨_, hm, rfl⟩), .inl ?_⟩
        (rw [(hTW.so hO).has_type] at ht <;> try twf)
        revert ht
        cases g y <;> simp [WitV, WitV.WitV0, keptTy]
      obtain ⟨B', hB'⟩ := lets_sound hO hTW hF hC hGf hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS rfl hNR hTI hUp
        hSk 1000 _ [] [] _ q (lamSub L q') (max n' 0) (le_max_right _ _) rfl hEnv
        (by simp) (by simp) hqq hqN
      exact ⟨_, hB'⟩
  obtain ⟨bs0, hbs0, hEnvI, hl0, hvs0, hvsT0, hRa0, hsol0, hFree, hRr, hGd, hTV0, hTr0, hTy0, hSide0,
    hSim0, hLift0, hEnv0, hLV0, hLVF0⟩ := key fun _ => 0
  -- the graph answers only the functions that the tables of the link name
  have hAnsN : ∀ g, L0.answers g = false → appGraph cd O R L (codesT O R.program cd) (dataOf r) g = none := by
    intro g hg
    rcases hgn : appGraph cd O R L (codesT O R.program cd) (dataOf r) g with _ | _
    · rfl
    exfalso
    have hT : L0.answers g = true := by
      by_cases hgf : ∃ p ∈ L.gf, p.2 = g
      · obtain ⟨p, hp, he⟩ := hgf
        rcases hLL with rfl | rfl <;> exact Link.answers_of_gf hp he
      · have hgf' : ∀ p ∈ L.gf, p.2 ≠ g := fun p hp he => hgf ⟨p, hp, he⟩
        rcases hLL with rfl | rfl <;> exact Link.answers_of (hGsome g (by rw [hgn]; simp) hgf')
    rw [hg] at hT
    cases hT
  have hLcm : (L0.sig R).cmap = (L.sig R).cmap := by rcases hLL with rfl | rfl <;> rfl
  refine ⟨_, _, hGe, hFree, hRr, hGd, fun hne => ?_, List.Forall₂.imp (fun _ _ k hc =>
      hTQ.det hO (q := .has_type _ _ _ _) (k hc)) hvsT0,
    fun bs hb => by rw [hbs0] at hb; cases hb; exact hRa0,
    fun bs hb hwf => ?_, ⟨L, hlinkL, rfl, by
      have hFC : L0.fnCodes O (linkCd O R.program) R = L.fnCodes O cd R := by
        rcases hLL with rfl | rfl <;> rfl
      rw [hLcm, hLtys, hFC]; exact tysGraph_appGraph htys, by
      have hCT : linkCT O (linkCd O R.program) R L0 = linkCT O cd R L := by
        rcases hLL with rfl | rfl <;> rfl
      have hCd : CodeTy O R L0 = CodeTy O R L := by rcases hLL with rfl | rfl <;> rfl
      have hSg : (L0.accepted R r).sig R = L.sig R := hLA
      exact ⟨by rw [hCT, hCd, hSg]; exact hTr0, hTy0, hAppsT, hCodesT⟩, fun bs hb => by
      rw [hbs0] at hb; cases hb
      have hTVeq : ∀ Γ, Inox.TypedTerms.qVars R L0 Γ = Inox.TypedTerms.qVars R L Γ := by
        rcases hLL with rfl | rfl <;> exact fun _ => rfl
      have hCT : linkCT O (linkCd O R.program) R L0 = linkCT O cd R L := by
        rcases hLL with rfl | rfl <;> rfl
      rw [hLcm, hTVeq, hCT]; exact hTV0,
      ⟨_, hLL⟩, hSim0, hLift0, fun bs hb => by rw [hbs0] at hb; cases hb; exact hEnv0,
      fun bs hb => by rw [hbs0] at hb; cases hb; exact hLV0,
      fun bs hb => by rw [hbs0] at hb; cases hb; exact hLVF0⟩, fun bs hb => ?_, ⟨hvs0, bs0, hbs0, fun q hq => (hsol0 q hq).imp fun _ h =>
      h.imp Inox.FMono.ftruth_of_bool fun h => ⟨h.1, by
        simp only [plainCheck, Bool.and_eq_true, List.all_eq_true] at hplain
        exact hplain.1.2 q hq, h.2⟩⟩, hAnsN⟩
  · -- the refinements of results ask that no function applies function values
    have h := hfnT
    simp only [fnTCheck, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff] at h
    rcases h.2 with ⟨-, ha⟩ | ⟨ha, hr0⟩
    · exact sigsR_app ha
    · exfalso
      rcases hne with hne | hne
      · exact hne hr0
      · exact hne rfl
  · -- the variables of the witnesses that two function values differ are those of definitions that
    -- the check takes, whose arguments are where the functions differ, and whose variable is true
    rw [hbs0] at hb
    cases hb
    have hwL : witsAt R r L = true := by
      simp only [witFlag, Bool.and_eq_true] at hwf
      rcases hLL with rfl | rfl <;> rw [witsAt_inBs]
      · exact hwf.1
      · exact hwf.2
    simp only [witsAt, Bool.and_eq_true, List.all_eq_true] at hwL
    -- the witnesses whose definitions are steps
    have hwF : ∀ {w : WitF}, witFOk R r L w = true → _ := fun {w} h =>
      witFOk_sound hO hTW hCC (dataOk_of_check (by
          simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1))
        (foData_of_source hsrc) (progData_programWithR _ _ _ _ _) hdm hrm hψ hψr hgtc hwac hC hEnvI
        (by rw [hLdw]; exact hWI bs hbs) (fun h => chainCodeT_eq h) hSide0 h
    refine ⟨fun a ha => ?_, fun w hw => ?_, fun w hw => ?_⟩
    · -- the applications that the constraints of the query need have values, as these hold
      simp only [appOksOf, List.mem_flatMap] at ha
      obtain ⟨q, hq, ha⟩ := ha
      obtain ⟨⟨f, cs⟩, hfc, hp⟩ := List.mem_filterMap.mp ha
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hp
      obtain ⟨T, -, s, -, rfl⟩ := hp
      obtain ⟨n, hn⟩ := hsol0 q hq
      obtain ⟨cf, x, h1, h2⟩ := query_apps (hn.imp id (fun h => h.2)) (f, cs) hfc
      exact ⟨cf, h1, n, x, h2⟩
    · -- the witnesses with failures
      obtain ⟨ca, cb, cs, h1, h2, h3, h4⟩ := hwF (hwL.1 w hw)
      exact ⟨ca, cb, cs, h1, h2, h3, fun h => (h4 h).1⟩
    · -- the witnesses without failures
      have hw' := hwL.2 w hw
      obtain ⟨ca, cb, cs, h1, h2, h3, h4⟩ := hwF hw'.2
      exact ⟨ca, cb, cs, h1, h2, h3, fun h => (h4 h).2 hw'.1⟩
  rw [hbs0] at hb
  cases hb
  refine fun y hy M hwf hA i t ht => ?_
  -- the base clauses hold at any value of a skolem, as the link holds at it
  have hAWnone : ∀ y, (L.wkeys R).lookup y = none → AW.lookup y = none := by
    intro y hy
    cases hA : AW.lookup y with
    | none => rfl
    | some v =>
      have hm : y ∈ (L.wkeys R).map Prod.fst :=
        (flatMap_sub fun e _ => witsC_sub O (L.wg R) L.ω _ e).subset
          (List.mem_map.mpr ⟨(y, v), Inox.Lowered.mem_of_lookup hA, rfl⟩)
      obtain ⟨⟨y', T⟩, hm', hy'⟩ := List.mem_map.mp hm
      simp only at hy'
      subst hy'
      obtain ⟨b, hb, _⟩ := lookup_of_mem hm'
      simp only at hb
      rw [hb] at hy
      cases hy
  rw [hLcx] at hy
  simp only [cxVars, List.mem_filter, Bool.and_eq_true, beq_iff_eq,
    Option.isNone_iff_eq_none] at hy
  obtain ⟨hyΓ, ⟨⟨⟨hpre, hnw⟩, hyI⟩, hylc⟩, hysd⟩ := hy
  have hsdy : sdElem L bs y = none := by
    unfold sdElem
    rw [List.findSome?_eq_none_iff]
    intro p hp
    have := List.all_eq_true.mp hysd p hp
    simp only [bne_iff_ne, ne_eq] at this
    simp [this]
  have hyI' : (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y = some .IntegerType := by
    revert hyI
    cases (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y with
    | none => simp
    | some T => cases T <;> simp
  let sk1 : Id → Int := Function.update (fun _ => 0) y i
  obtain ⟨bs1, hbs1, -, hl1, hvs1, -, -, hsol1, -⟩ := key sk1
  have hsrc2 := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc2
  have hΓv := varsFresh_of_check (foData_of_source hsrc) hsrc2.1.2
  refine base_true_of_solutionQR hO hty hsrc hplain hGe hFree hvs1 hbs1 hsol1
    (Inox.Fresh.wf_setConst hwf (v := .Numeral i) rfl rfl)
    ⟨fun m => (hA.1 m).of_same fun s' hs' ws => ?_, fun x T hx w hw => ?_⟩ t ht
  · rw [applyAll_setConst, eval_uconst_setConst M _ (fun ⟨h1, _⟩ =>
      hΓv.fresh (y, .IntegerType) (Inox.Lowered.mem_of_lookup hyI') s' hs' (nm_inj h1).symm)]
  · have hxm : x ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst :=
      List.mem_map.mpr ⟨(x, T), Inox.Lowered.mem_of_lookup hx, rfl⟩
    simp only [env_vars] at hw
    rw [hl1 x hxm] at hw
    cases hw
    by_cases hxy : x = y
    · subst hxy
      rw [hyI'] at hx
      cases hx
      have hg1 : gS sk1 x = .IntV i := by
        simp only [gS, queryVal, sk1, hpre, hAWnone x hnw, hnw, hyI', hylc, hsdy,
          Option.getD_none, Function.update_self]
      rw [hg1]
      exact Inox.Fresh.eval_setConst_self M _
    · rw [eval_uconst_setConst M _ (fun ⟨h1, _⟩ => hxy (nm_inj h1))]
      have hg1 : gS sk1 x = gS (fun _ => 0) x := by
        simp only [gS, queryVal, sk1, Function.update_of_ne hxy]
      rw [hg1]
      exact hA.2.1 x T hx _ (by simpa only [env_vars] using hl0 x hxm)

/-- The input half without trusting the facts: a solution of the input gives a base model of
the query (`LinkModelBase`) where the link check holds, whose graph also answers the calls of no function that the
tables of the link don't name (`Link.answers`), such as a function of the query that no equation
defines and whose body is that of the function of the input matched with it. -/
theorem input_link_model_base_free {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects)
    (hty : Inox.Extend.LogosTyping) {r : TermSteps} (hsrc : sourceCheck r = true)
    {R : InputRead} {L0 : Link}
    (hplain : plainCheck r = true)
    (hlink : linkCheck R r L0 = true) (htyped : typedCheck R r L0 = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L0 = true) (hinst : ‹FunTyping› = mkTyping (linkHs R r L0))
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L0)) :
    ∀ vs, WitFIn O R L0 vs → InputSolution O R vs → ∃ G vs', LinkModelBase O R r L0 G vs' ∧
      (∀ g, L0.answers g = false → G g = none) := by
  intro vs hWI hsol
  obtain ⟨G, vs', hG, hU, hRr, hGd, hNA, hT, hRa, hWv, hL, hSS, hS, hAns⟩ :=
    input_link_model_base_core hO hEC hRsp hty hsrc hplain hlink htyped hft hfnT hinst hit hTW hTQ vs hWI hsol
  exact ⟨G, vs', ⟨hG, hU, hRr, hGd, hNA,
    fun ht => hT.imp fun _ _ k => k (.inl (List.isEmpty_iff.mp ht)),
    hRa, hWv, hL, hSS, hS⟩, hAns⟩

/-- The input half without trusting the facts: a solution of the input gives a base model of
the query (`LinkModelBase`) where the link check holds. -/
theorem input_link_model_base {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects)
    (hty : Inox.Extend.LogosTyping) {r : TermSteps} (hsrc : sourceCheck r = true)
    {R : InputRead} {L0 : Link}
    (hplain : plainCheck r = true)
    (hlink : linkCheck R r L0 = true) (htyped : typedCheck R r L0 = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L0 = true) (hinst : ‹FunTyping› = mkTyping (linkHs R r L0))
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L0)) :
    ∀ vs, WitFIn O R L0 vs → InputSolution O R vs → ∃ G vs', LinkModelBase O R r L0 G vs' := by
  intro vs hWI hsol
  obtain ⟨G, vs', h, -⟩ :=
    input_link_model_base_free hO hEC hRsp hty hsrc hplain hlink htyped hft hfnT hinst hit hTW hTQ vs hWI hsol
  exact ⟨G, vs', h⟩

/-- The constructors that a link matches with one of the query are the same. -/
theorem ctorInj_link {R : InputRead} {r : TermSteps} {L : Link}
    (hlink : linkCheck R r L = true) :
    ∀ c θ d θ' c', (L.sig R).cmap c θ = some c' → (L.sig R).cmap d θ' = some c' → c = d := by
  have hlink := linkCheckAt_accepted hlink
  have hc : (L.sig R).ctors = ((L.accepted R r).sig R).ctors := by
    rcases accepted_cases L R r with h | h <;> rw [h] <;> rfl
  change ∀ c θ d θ' c', (L.sig R).ctors c θ = some c' → (L.sig R).ctors d θ' = some c' → c = d
  rw [hc]
  generalize L.accepted R r = L at hlink
  unfold linkCheckAt linkCheckWith qArms at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hκ⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩,
    -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hlink
  intro c θ d θ' c' hc hd
  change L.ctorAt R c θ = some c' at hc
  change L.ctorAt R d θ' = some c' at hd
  unfold Link.ctorAt at hc hd
  split at hc
  swap
  · cases hc
  split at hd
  swap
  · cases hd
  have hk := (hκ _ (mem_of_lookupB hc) _ (mem_of_lookupB hd)).1
  simp only [hc, hd] at hk
  simpa using hk

/-- The input half: a solution of the input gives a model of the query (`LinkModelWith`), where the
link check holds, and the facts that the check doesn't cover are trusted (`InputTrustedWith`). -/
theorem input_link_model {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects)
    (hty : Inox.Extend.LogosTyping) {r : TermSteps} (hsrc : sourceCheck r = true)
    {R : InputRead} {L0 : Link}
    (hplain : plainCheck r = true)
    {X : List Smtm.SmtTerm} (htrustF : InputTrustedWith O R r L0 X) (hX : X ⊆ typedVarsX R r L0)
    (hlink : linkCheck R r L0 = true) (htyped : typedCheck R r L0 = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L0 = true) (hinst : ‹FunTyping› = mkTyping (linkHs R r L0))
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L0)) :
    ∀ vs, WitFIn O R L0 vs → InputSolution O R vs → ∃ G vs', LinkModelWith O R r L0 X G vs' := by
  intro vs hWI hsol
  obtain ⟨_, vs', hG, hU, hRr, hGd, hNA, hT, hRa, hWv, ⟨L, hlinkL, rfl, hTysG, hTr, hTVs, -⟩, hSS, hS⟩ :=
    input_link_model_base hO hEC hRsp hty hsrc hplain hlink htyped hft hfnT hinst hit hTW hTQ vs hWI hsol
  exact ⟨_, vs', hG, hU, hRr, hGd, hNA, hT, hRa, hWv,
    fun bs hbs M hM hsat c hc => typedVarsX_hold hO hRsp hTW hty hsrc (ctorInj_link hlink)
      (progTy_of_source hsrc hG hU) hTysG hTr (hTVs bs hbs) hM hsat c (hX hc),
    fun bs hbs => htrustF L hlinkL bs (hSS bs hbs), hS⟩

/-- `no_input_solution_at`, where the facts that the check doesn't cover are trusted
(`InputTrustedWith`): the input half (`input_link_model`) composed with the script half
(`no_solutionQ_of_reachedTrAt`). -/
theorem no_input_solution_atTr {O : Oracle} (sound : LogosSound) (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects)
    (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    {gs : List String} (hr : termSteps checked tups fns gs = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} {L0 : Link}
    (hapart : apart (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r = true)
    (hplain : plainCheck r = true)
    {X : List Smtm.SmtTerm} (htrustF : InputTrustedWith O R r L0 X) (hX : X ⊆ typedVarsX R r L0)
    (hlink : linkCheck R r L0 = true) (htyped : typedCheck R r L0 = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L0 = true) (hinst : ‹FunTyping› = mkTyping (linkHs R r L0))
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L0))
    (hgL : ∀ g ∈ r.guards, g ∈ L0.guardSyms) :
    ∀ vs, WitFIn O R L0 vs → ¬ InputSolution O R vs := by
  intro vs hWI hsol
  obtain ⟨G, vs', hG, hU, hRr, hGd, hNA, hT, hRa, hWv, hXs, hF, hS⟩ :=
    input_link_model hO hEC hRsp hty hsrc hplain htrustF hX hlink
      htyped hft hfnT hinst hit hTW hTQ vs hWI hsol
  exact no_solutionQ_of_reachedTrAtL_nfX (Rf := L0.refinements R) (Rr := resultRefsOf R r L0)
    (typed := L0.fnT.isEmpty) (Ra := appRefsOf R r L0) (Ls := []) (Lc := []) (wit := witFlag R r L0)
    (X := X) sound hO
    hTQ hty hAccept hr hcheck htrust hsrc hapart (by simp [propsOk, hplain]) hG hU hRr hNA
    (fun h => (h (by simp [lamEqClauses])).elim) codesFresh_nil
    (fun env => guardsOk_mono (hGd env) hgL) vs'
    (fun ht => (hT ht).imp fun _ T h (_ : ∀ As B, T ≠ .FunctionType As B) => h) hRa
    (fun _ _ _ h => by cases h) (fun _ _ h => absurd rfl h) (fun _ _ h => absurd rfl h)
    (fun _ _ _ h => by simp [lamEnvs, lamEnvsFrom] at h) hWv hXs hF hS

section Interps
variable (R : InputRead) (is : List Interpretation)
theorem wkeys_interps (L : Link) : L.wkeys { R with interps := is } = L.wkeys R := rfl
theorem dlc_interps (L : Link) (P : Program) (M : List (Id × List Ty × Id)) :
    dataLinkCheck { R with interps := is } L P M = dataLinkCheck R L P M := rfl
theorem refs_interps (L : Link) : L.refinements { R with interps := is } = L.refinements R := by
  simp only [Link.refinements, Link.instIds]
theorem fb_interps (r : TermSteps) (L : Link) :
    freeBodies { R with interps := is } r L = freeBodies R r L := rfl
theorem lp_interps (r : TermSteps) (L : Link) :
    linkProgram { R with interps := is } r L = linkProgram R r L := by
  unfold linkProgram; rw [refs_interps, fb_interps]
theorem final_interps : InputRead.final { R with interps := is } = R.final := rfl
theorem typings_interps : typings { R with interps := is } = typings R := rfl
theorem exs_interps : Link.exs { R with interps := is } = Link.exs R := rfl
theorem falseQ_interps (S : LSig) (L : Link) (D : List Data) (Sq : List Sig)
    (Γt : List (Id × Ty)) (τok : TypGuards) (cg : List (Ty × Id)) (ω : List (Id × Id)) :
    falseQ S { R with interps := is } L D Sq Γt τok cg ω = falseQ S R L D Sq Γt τok cg ω := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    funext Γ Δ e b'
    unfold falseQ
    simp only [ih]
    rfl
mutual
theorem argN_interps (L : Link) : ∀ T : Ty, L.argN { R with interps := is } T = L.argN R T
  | .RefinementType _ T _ => by simp only [Link.argN, argN_interps L T]
  | .TupleType Ts => by simp only [Link.argN, argNs_interps L Ts]
  | .SetType E => by simp only [Link.argN, argN_interps L E]; rfl
  | .MapType A B => by simp only [Link.argN, argN_interps L B]; rfl
  | .FunctionType _ _ | .ADTType _ _ | .IntegerType | .BooleanType | .UnitType | .CharType
  | .RealType | .StringType | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _
  | .BagType _ | .PropType | .PiType _ _ | .SigmaType _ _ => by simp only [Link.argN]; rfl
theorem argNs_interps (L : Link) : ∀ Ts : List Ty,
    L.argNs { R with interps := is } Ts = L.argNs R Ts
  | [] => by simp only [Link.argNs]
  | T :: Ts => by simp only [Link.argNs, argN_interps L T, argNs_interps L Ts]
end
theorem argC_interps (L : Link) : L.argC { R with interps := is } = L.argC R := by
  funext T; simp only [Link.argC, argN_interps]
theorem app_interps (r : TermSteps) (L : Link) (x g : Id) :
    appCheckL { R with interps := is } r L x g = appCheckL R r L x g := by
  unfold appCheckL appCheckT appCheck
  simp only [argC_interps]
  rfl
theorem rapp_interps (r : TermSteps) (L : Link) :
    rappCheck { R with interps := is } r L = rappCheck R r L := by
  funext x g; unfold rappCheck; simp only [argC_interps]; rfl
theorem gt_interps (r : TermSteps) (L : Link) :
    gtCheck { R with interps := is } r L = gtCheck R r L := by
  funext p; unfold gtCheck; simp only [argC_interps]; rfl
theorem wa_interps (r : TermSteps) (L : Link) :
    waCheck { R with interps := is } r L = waCheck R r L := by
  funext p; unfold waCheck; simp only [argC_interps]; rfl
theorem unints_interps (r : TermSteps) (L : Link) :
    unintsCheck { R with interps := is } r L = unintsCheck R r L := rfl
end Interps

theorem sig_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    L.sig { R with interps := is } = L.sig R := rfl

theorem invLowFn_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    invLowFn { R with interps := is } r L = invLowFn R r L := rfl

theorem invLowFnA_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    invLowFnA { R with interps := is } r L = invLowFnA R r L := rfl

theorem refsOf_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    L.refsOf { R with interps := is } = L.refsOf R := rfl

theorem rfreeOf_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) :
    ∀ n L, Link.rfreeOf { R with interps := is } r n L = Link.rfreeOf R r n L
  | 0, _ => rfl
  | n + 1, L => by
    simp only [Link.rfreeOf, sig_interps, fb_interps, rfreeOf_interps R is r n]

theorem withRefs_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    L.withRefs { R with interps := is } r = L.withRefs R r := by
  simp only [Link.withRefs, refsOf_interps, rfreeOf_interps]

theorem ctx_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    L.ctx { R with interps := is } = L.ctx R := rfl

theorem unfTypingOk_interps (R : InputRead) (is : List Interpretation) (L : Link)
    (Γ : Id → Option (Expr × LK)) :
    ∀ (n : Nat) (es : Expr) (T : Ty) (κ : Option (Id × List Param)) (a : Expr),
      unfTypingOk { R with interps := is } L Γ n es T κ a = unfTypingOk R L Γ n es T κ a
  | 0, _, _, _, _ => rfl
  | n + 1, es, T, κ, a => by
    have ih : unfTypingOk { R with interps := is } L Γ n = unfTypingOk R L Γ n := by
      funext es T κ a; exact unfTypingOk_interps R is L Γ n es T κ a
    unfold unfTypingOk
    simp only [ih]
    unfold leafTypingOk testAt refTypingOk plainOk InputRead.sorted
    rfl

theorem typGuards_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    typGuards { R with interps := is } L = typGuards R L := by
  funext Γ x T g; exact unfTypingOk_interps R is L Γ 40 _ T none g

theorem depTy_interps (R : InputRead) (is : List Interpretation) :
    ∀ n p, depTy { R with interps := is } n p = depTy R n p
  | 0, _ => rfl
  | n + 1, p => by
    unfold depTy
    simp only [depTy_interps R is n]
    rfl

theorem pathTy_interps (R : InputRead) (is : List Interpretation) (n : Nat) (p : Expr) :
    pathTy { R with interps := is } n p = pathTy R n p := by
  simp only [pathTy, depTy_interps]

theorem pathsTo_interps (R : InputRead) (is : List Interpretation) (L : Link) (S : LSig)
    (Γ : Id → Option (Expr × LK)) :
    ∀ n e, pathsTo { R with interps := is } L S Γ n e = pathsTo R L S Γ n e
  | 0, _ => rfl
  | n + 1, e => by
    have h : pathSels { R with interps := is } = pathSels R := by
      funext p; simp only [pathSels, depTy_interps]
    unfold pathsTo
    simp only [pathsTo_interps R is L S Γ n, h]

theorem pathTypedIn_interps (R : InputRead) (is : List Interpretation) (ok : Ty → LK → Bool) (L : Link) (S : LSig)
    (Γ : Id → Option (Expr × LK)) :
    pathTypedIn { R with interps := is } ok L S Γ = pathTypedIn R ok L S Γ := by
  funext g e
  simp only [pathTypedIn, pathsTo_interps, pathTy_interps]

theorem pathTypedAsm_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    pathTypedAsm { R with interps := is } L = pathTypedAsm R L := by
  funext g e
  exact congrFun (congrFun (pathTypedIn_interps R is (L.fnKindOk R) L _ _) g) e

theorem witTypedAsm_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    witTypedAsm { R with interps := is } L = witTypedAsm R L := by
  funext g e
  have h : ∀ y T, pathTypedIn (InputRead.only { R with interps := is } y T)
      (L.fnKindOk { R with interps := is }) L = pathTypedIn (R.only y T) (L.fnKindOk R) L :=
    fun y T => by funext S Γ; exact pathTypedIn_interps (R.only y T) is (L.fnKindOk R) L S Γ
  simp only [witTypedAsm, h]
  rfl

theorem depTypedAsm_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    depTypedAsm { R with interps := is } L = depTypedAsm R L := by
  funext g e
  simp only [depTypedAsm, pathsTo_interps, depTy_interps]
  rfl

theorem typedAsm_interps (R : InputRead) (is : List Interpretation) (L : Link) (Γs : List (Id × Ty)) :
    typedAsm { R with interps := is } L Γs = typedAsm R L Γs := by
  funext a
  unfold typedAsm
  simp only [unfTypingOk_interps, pathTypedAsm_interps, witTypedAsm_interps, depTypedAsm_interps]
  unfold fnTypedAsm setTypingAsm refTypingAt
  rfl

theorem typedAsmsOk_interps (R : InputRead) (is : List Interpretation) (L : Link)
    (Γs : List (Id × Ty)) (ok : Expr → Bool) (n : Nat) :
    typedAsmsOk { R with interps := is } L Γs ok n = typedAsmsOk R L Γs ok n := by
  induction n with
  | zero => funext q; rfl
  | succ n ih =>
    funext q
    cases q <;> simp only [typedAsmsOk, typedAsm_interps, ih]

theorem strippedOk_interps (R : InputRead) (is : List Interpretation) (L : Link)
    (Γs : List (Id × Ty)) (ok : Expr → Bool) :
    strippedOk { R with interps := is } L Γs ok = strippedOk R L Γs ok := by
  funext q; simp only [strippedOk, typedAsm_interps]

theorem lowerOk_interps (R : InputRead) (is : List Interpretation) (L : Link)
    (M : List (Id × List Ty × Id)) :
    lowerOk { R with interps := is } L M = lowerOk R L M := rfl

theorem lowerOkW_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (M : List (Id × List Ty × Id)) :
    lowerOkW { R with interps := is } r L M = lowerOkW R r L M := rfl

theorem lowM_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    lowM { R with interps := is } r L = lowM R r L := rfl

theorem guardOk_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    guardOk { R with interps := is } r L = guardOk R r L := by
  funext q'
  unfold guardOk
  simp only [sig_interps, ctx_interps, dlc_interps, lp_interps, final_interps,
    typings_interps, exs_interps, typGuards_interps, typedAsm_interps]
  rfl

theorem guardOkN_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    ∀ n, guardOkN { R with interps := is } r L n = guardOkN R r L n
  | 0 => by funext g; simp only [guardOkN, guardOk_interps]
  | n + 1 => by funext g; simp only [guardOkN, guardOk_interps, guardOkN_interps R is r L n]

theorem plowR_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    plowR { R with interps := is } r L = plowR R r L := by
  funext q q'
  unfold plowR
  simp only [sig_interps, ctx_interps, dlc_interps, lp_interps, final_interps,
    typings_interps, exs_interps, falseQ_interps, typGuards_interps, guardOkN_interps]
  rfl

theorem plowOk_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    plowOk { R with interps := is } r L = plowOk R r L := by
  funext q'
  unfold plowOk
  simp only [plowR_interps]

theorem linkCheckAt_interps (R : InputRead) (is : List Interpretation) (r : TermSteps)
    (L : Link) : linkCheckAt { R with interps := is } r L = linkCheckAt R r L := by
  unfold linkCheckAt linkCheckWith qArms
  simp only [sig_interps, ctx_interps, wkeys_interps, dlc_interps, lp_interps,
    fb_interps, final_interps, typings_interps, exs_interps, typGuards_interps, refs_interps, app_interps,
    instFields_interps, unints_interps, fieldKind_interps, typedAsmsOk_interps, strippedOk_interps,
    lowerOk_interps, lowerOkW_interps, plowOk_interps, lowM_interps,
    rapp_interps, gt_interps, wa_interps]
  repeat' refine congrArg₂ Bool.and ?_ ?_
  all_goals rfl

theorem accepted_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    L.accepted { R with interps := is } r = L.accepted R r := by
  simp only [Link.accepted, refsOf_interps, linkCheckAt_interps, withRefs_interps]

theorem linkPredEval_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    linkPredEval { R with interps := is } r L = linkPredEval R r L := by
  simp only [linkPredEval, accepted_interps]; rfl

theorem typedVarsX_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    typedVarsX { R with interps := is } r L = typedVarsX R r L := by
  simp only [typedVarsX, linkPredEval_interps]; rfl

theorem builtX_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    builtX { R with interps := is } r L = builtX R r L := by
  unfold builtX linkBuild
  rw [linkPredEval_interps]
  rfl

theorem linkAlts_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    linkAlts { R with interps := is } r L = linkAlts R r L := by
  unfold linkAlts linkBuild
  rw [linkPredEval_interps, refs_interps]
  rfl

theorem witFOk_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    witFOk { R with interps := is } r L = witFOk R r L :=
  rfl

theorem witFlag_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    witFlag { R with interps := is } r L = witFlag R r L := by
  simp only [witFlag, witsAt, withRefs_interps, witFOk_interps]

theorem pathsFrom_interps (R : InputRead) (is : List Interpretation) :
    ∀ n p, pathsFrom { R with interps := is } n p = pathsFrom R n p
  | 0, _ => rfl
  | n + 1, p => by
    have h : pathsFrom { R with interps := is } n = pathsFrom R n :=
      funext (pathsFrom_interps R is n)
    simp only [pathsFrom, pathSels, depTy_interps, h]

theorem selPathOf_interps (R : InputRead) (is : List Interpretation) (K : CMap)
    (D : List Data) : ∀ n p, selPathOf { R with interps := is } K D n p = selPathOf R K D n p
  | 0, _ => rfl
  | n + 1, p => by
    unfold selPathOf
    simp only [selPathOf_interps R is K D n, depTy_interps]

theorem appRefsPath_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    L.appRefsPath { R with interps := is } r = L.appRefsPath R r := by
  simp only [Link.appRefsPath, pathsFrom_interps, pathTy_interps, selPathOf_interps]
  rfl

theorem appRefsC_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    L.appRefsC { R with interps := is } r = L.appRefsC R r := by
  simp only [Link.appRefsC, Link.appRefsPi, appRefsPath_interps]
  rfl

theorem appRefsOf_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    appRefsOf { R with interps := is } r L = appRefsOf R r L := by
  simp only [appRefsOf, Link.appRefs, appRefsC_interps]
  rfl

theorem fnTCheck_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    fnTCheck { R with interps := is } r L = fnTCheck R r L := by
  simp only [fnTCheck, appRefsC_interps]
  rfl

/-- `no_input_solution`, of an input with any interpretations of its uninterpreted functions. -/
theorem no_input_solution_at {O : Oracle} (sound : LogosSound) (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects)
    (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} {L0 : Link}
    (hreached : reachedCheckU r (L0.refinements R) (resultRefsOf R r L0) L0.fnT.isEmpty
      (appRefsOf R r L0) [] [] (witFlag R r L0) = true) (hplain : plainCheck r = true)
    (hlink : linkCheck R r L0 = true) (htyped : typedCheck R r L0 = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L0 = true) (hinst : ‹FunTyping› = mkTyping (linkHs R r L0))
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L0)) :
    ∀ vs, WitFIn O R L0 vs → ¬ InputSolution O R vs := by
  simp only [reachedCheckU, Bool.and_eq_true] at hreached
  exact no_input_solution_atTr sound hO hEC hRsp hty hAccept hr hcheck htrust hsrc hreached.1.1 hplain
    (X := []) (fun _ _ _ _ => factsHoldExcept_of_all (Inox.Rules.all_coveredMix hreached.2)) (List.nil_subset _)
    hlink htyped hft hfnT hinst hit hTW hTQ
    (guards_sub_steps hr _)

/-- The input has no solution: where `reachedCheckU` holds of a
certificate, with the refinements of the fields of the input, and its input is lowered to the
program and the query that Logos reads from it (`linkCheck`), no values of the variables of the
input, of their types, make all its constraints evaluate to `true` in its program, whatever
the interpretations of its uninterpreted functions. -/
theorem no_input_solution {O : Oracle} (sound : LogosSound) (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects)
    (hty : Inox.Extend.LogosTyping) {certificate : Logos.Sexp} {checked : Checked} {r : TermSteps}
    (hAccept : accept certificate = .ok checked) {tups : List SmtEval.native_String} {fns : FnHints}
    (hr : termSteps checked tups fns = .ok r)
    (hcheck : r.check = true) (htrust : r.TrustedHold) (hsrc : sourceCheck r = true)
    {R : InputRead} (L : Link)
    (hreached : reachedCheckU r (L.refinements R) (resultRefsOf R r L) L.fnT.isEmpty
      (appRefsOf R r L) [] [] (witFlag R r L) = true) (hplain : plainCheck r = true)
    {sk gd ps : Bool} (_hR : readInput certificate sk gd ps = .ok R)
    (hlink : linkCheck R r L = true) (htyped : typedCheck R r L = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L = true) (hinst : ‹FunTyping› = mkTyping (linkHs R r L))
    (hTQ : O.TypingWF (linkProgram R r L)) :
    ∀ (is : List Interpretation), InputRead.InterpsTyped O { R with interps := is } →
      O.TypingWF { R with interps := is }.program →
      ∀ vs, WitFIn O { R with interps := is } L vs →
        ¬ InputSolution O { R with interps := is } vs := by
  intro is hit hTW
  have e1 : reachedCheckU r (L.refinements { R with interps := is })
      (resultRefsOf { R with interps := is } r L) L.fnT.isEmpty (appRefsOf { R with interps := is } r L)
      [] [] (witFlag { R with interps := is } r L) =
      reachedCheckU r (L.refinements R) (resultRefsOf R r L) L.fnT.isEmpty (appRefsOf R r L) [] []
        (witFlag R r L) := by
    rw [refs_interps, witFlag_interps, appRefsOf_interps]
    rfl
  have e2 : linkCheck { R with interps := is } r L = linkCheck R r L := by
    unfold linkCheck
    simp only [withRefs_interps, refsOf_interps, linkCheckAt_interps]
  have e3 : InputRead.funTysOk { R with interps := is } = R.funTysOk := rfl
  have e4 : typedCheck { R with interps := is } r L = typedCheck R r L := by
    unfold typedCheck
    simp only [sig_interps, refs_interps, invLowFn_interps, invLowFnA_interps]
  exact no_input_solution_at sound hO hEC hRsp hty hAccept hr hcheck htrust hsrc (R := { R with interps := is })
    (by rw [e1]; exact hreached) hplain (by rw [e2]; exact hlink) (by rw [e4]; exact htyped)
    (by rw [e3]; exact hft) (by rw [fnTCheck_interps]; exact hfnT) hinst hit hTW (by rw [lp_interps]; exact hTQ)

end Inox.Joined
