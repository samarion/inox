/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Truth
public import Inox.ExprEqRefl
public import Inox.Joined.DfltPer
public import Inox.Joined.LinkRich
public import Inox.Joined.LinkPreds
public import Inox.Joined.FnLink
public import Inox.Joined.KindTyped
public import Inox.Joined.FnResults
public import Inox.Joined.LowTyped
public import Inox.Joined.RichGuard
public import Inox.Joined.ArgLow
public import Inox.Joined.EraseKinds
public import Inox.Bridge.Complete
public import Inox.Joined.ChainLower
public import Inox.Joined.ClassLower
public import Inox.Joined.SameTrV
public import Inox.Joined.ClassExt
public import Inox.Joined.DiffInput
public import Inox.Joined.Down
public import Inox.Joined.Fails
public import Inox.Joined.ForallData
public import Inox.Joined.ForallRef
public import Inox.Lowered.CapInj
public import Inox.Lowered.ConjunctsSound
public import Inox.Lowered.SplitSound
public import Inox.Joined.InvLow
public import Inox.Joined.PerSelf
public import Inox.Joined.Held
public import Inox.Joined.Mk
public import Inox.Joined.LamRen
public import Inox.Joined.PathTy
public import Inox.Joined.Parts
public import Inox.Joined.InBs
public import Inox.Joined.LetVals
public import Inox.Joined.ScopedTyping
public import Inox.Joined.IbValues
public import Inox.Joined.Admissible
public import Inox.Joined.LamTCongr
public import Inox.Joined.LamInstances
public import Inox.Joined.LamHasType
public import Inox.Joined.FnArgs
public import Inox.Joined.FnTyErase
public import Inox.Joined.FnSorts
public import Inox.Joined.FnClo
public import Inox.Joined.PropCodes
public import Inox.Joined.CollParams
public import Inox.Joined.GuardElem
public import Inox.Joined.GuardFn
public import Inox.Joined.GuardLink
public import Inox.Joined.TypingGraphTy
public import Inox.Joined.QueryGuards
public import Inox.Joined.ForallTyped
public import Inox.Joined.ForallProps
public import Inox.Joined.SetGuard
public import Inox.Joined.ElemGuard
public import Inox.Joined.TupleGuard
public import Inox.Reached.Sound
public import Inox.Rules.TypingFacts
public import Inox.TypedTerms.Linked
public import Inox.TypedTerms.Witnessed
public import Inox.TypedTerms.Compared
public import Inox.TypedTerms.PredLinked
public import Inox.TypedTerms.Build
public import Inox.TypedTerms.Values
public import Inox.TypedTerms.Witness
public import Inox.Bridge.Complete
public import Inox.Joined.FalseSound
public import Inox.Joined.WitVals
public import Inox.Joined.TruthVals
public import Inox.Joined.PiDepSound
public import Inox.Joined.WitFns
public import Inox.Joined.SameTrV
public import Inox.Joined.TupleSel
public import Inox.Joined.TypeOfBridge
public import Inox.Joined.ExtKinds
public import Inox.Joined.WitLink
public import Inox.Joined.KindClasses
public import Inox.Joined.LamSim
public import Inox.Joined.LinkCodes
public import Inox.Joined.ParamSyms
public import Inox.Joined.LemmaLow
import all Inox.FEval
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping] [ByResults]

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

/-- The code of a function value at a type of the erasure of that of a dispatcher is one of its
codes. -/
theorem codesAt_cd {O : Oracle} {cd : Ty → Value → Int} {R : InputRead} {L : Link} {CT : DCodes}
    (hCT : L.Takes R cd CT) {h : Id} {T : Ty} (hT : erase T = erase (L.dTy R h)) (v : Value) :
    ∃ B, codesAt CT h (codesT O R.program cd) (cd T v) = some B ∧ B v :=
  let ⟨_, hj, hb⟩ := codesT_code cd T v
  codesAt_mk hj hb (hCT _ _ v hT)

/-- The codes of the function values of the input in the link: the classes of values related
to themselves at the erasure of the type at which they are taken (`chainCodeT`). -/
noncomputable def linkCd (O : Oracle) (P : Program) : Ty → Value → Int :=
  fun T => chainCodeT O P (erase T)

/-- Each function value has one code at each dispatcher of the link of whose type the query
quantifies over no function values, and the datatypes of `Link.oneList` hold function values of these
only. -/
theorem oneCode_link {O : Oracle} {cd : Ty → Value → Int} {R : InputRead} {L : Link}
    (hC : ClassCd O R.program cd) :
    Inox.Lowered.Own.OneCode (L.oneAt R) (L.oneList R).contains (L.sig R).cmap
      (codesT O R.program cd) (linkCT O cd R L) := by
  obtain ⟨-, c, rfl, -⟩ := hC
  have key : ∀ {h j v B}, L.oneAt R h = true → codesAt (linkCT O (fun T => c (erase T)) R L) h
      (codesT O R.program fun T => c (erase T)) j = some B → B v → c (erase (L.dTy R h)) v = j := by
    intro h j v B hq hB hv
    have hqf : L.qfTy (erase (L.dTy R h)) = false := by simpa [Link.oneAt] using hq
    simp only [codesAt, codesT, Option.map_some, Option.some.injEq] at hB
    subst hB
    have := hv.2
    simp only [linkCT, hqf, Bool.false_eq_true, false_and, or_false, decide_eq_true_eq] at this
    obtain ⟨T, hT, h⟩ := this
    rwa [hT] at h
  refine ⟨fun h hq v j j' B B' h1 h2 h3 h4 => (key hq h1 h2).symm.trans (key hq h3 h4),
    fun c s tps ks hk hs => ?_⟩
  rw [Inox.Lowered.Own.codesIns_eq_all]
  exact kinds_all hk hs (keptList_spec (chk := Inox.Lowered.Own.codesIn (L.oneAt R)) hs).2

/-- The function values inside the values of any kind are of some dispatcher. -/
theorem codesIn_all : ∀ k : LK, Inox.Lowered.Own.codesIn (fun _ => true) (fun _ => true) k = true
  | .mset _ e => by simp only [Inox.Lowered.Own.codesIn, codesIn_all e]
  | .mmap _ _ k w => by simp only [Inox.Lowered.Own.codesIn, codesIn_all k, codesIn_all w, Bool.and_self]
  | .tuple ks | .tupd _ ks => by simp only [Inox.Lowered.Own.codesIn, codesIns_all ks]
  | .code _ | .fn _ _ | .data _ | .any | .prim | .int | .bool | .real | .str | .char | .unit | .rm
  | .bv _ _ | .sbv _ | .fp _ _ | .wrap _ | .truth => by simp only [Inox.Lowered.Own.codesIn]
where
  /-- `codesIn_all` of each kind. -/
  codesIns_all : ∀ ks : List LK,
      Inox.Lowered.Own.codesIns (fun _ => true) (fun _ => true) ks = true
    | [] => rfl
    | k :: ks => by simp only [Inox.Lowered.Own.codesIns, codesIn_all k, codesIns_all ks, Bool.and_self]

/-- Each function value has one code of its own at each dispatcher of the link, whatever the query
quantifies over. -/
theorem oneCode_own {O : Oracle} {cd : Ty → Value → Int} {R : InputRead} {L : Link}
    (hC : ClassCd O R.program cd) :
    Inox.Lowered.Own.OneCode (fun _ => true) (fun _ => true) (L.sig R).cmap (codesT O R.program cd)
      (ownCT cd R L) := by
  obtain ⟨-, c, rfl, -⟩ := hC
  have key : ∀ {h j v B}, codesAt (ownCT (fun T => c (erase T)) R L) h
      (codesT O R.program fun T => c (erase T)) j = some B → B v → c (erase (L.dTy R h)) v = j := by
    intro h j v B hB hv
    simp only [codesAt, codesT, Option.map_some, Option.some.injEq] at hB
    subst hB
    have := hv.2
    simp only [ownCT, decide_eq_true_eq] at this
    obtain ⟨T, hT, h⟩ := this
    rwa [hT] at h
  refine ⟨fun h _ v j j' B B' h1 h2 h3 h4 => (key h1 h2).symm.trans (key h3 h4), fun _ _ _ _ _ _ => ?_⟩
  exact codesIn_all.codesIns_all _

theorem classCd_link {O : Oracle} {P : Program} : ClassCd O P (linkCd O P) := classCd_chain

/-- The type at which the code of the function value of the variable `x` of the input is taken:
that of its dispatcher, or its own where the query applies no dispatcher to it. -/
def Link.xCodeTy (L : Link) (R : InputRead) (x : Id) : Ty :=
  match L.ψ.lookup x with
  | some g => L.dTy R g
  | none => (R.vars.lookup x).getD .UnitType

/-- The type of the uninterpreted function `f` that definitions call. -/
def InputRead.unintTy (R : InputRead) (f : Id) : Ty :=
  ((R.unintTys.find? (·.1 == f)).map (·.2.2)).getD .UnitType

/-- The type parameters of the uninterpreted function `f` that definitions call. -/
def InputRead.unintTparams (R : InputRead) (f : Id) : List Id :=
  ((R.unintTys.find? (·.1 == f)).map (·.2.1)).getD []

/-- The type of the interpretation of the uninterpreted function `f` at the type arguments `θ`,
at which its code is taken. -/
def interpTy (R : InputRead) (f : Id) (θ : List Ty) : Ty :=
  tyAt ((R.unintTparams f).zip θ) (R.unintTy f)

/-- What the classes by results need of the link: the semantics gives its types to the values of the
classes (`ResultsOk`), these are the values of the types of the functions that apply function values,
and the relation of the classes speaks of the types of the variables that lambdas capture. -/
class PerLink (O : Oracle) (R : InputRead) (L : Link) : Prop where
  res : ByResults.on → ResultsOk O R.program
  app : ByResults.on → ∀ g T, L.appTy R g = some T →
    toldTy true true R.ctors R.sorts (erase T) = true ∧ perTy R.program (erase T) = true
  tight : ByResults.on → ∀ g T, L.appTy R g = some T → R.loose T = false
  cap : ByResults.on → ∀ c x T, L.laTy R c x = some T → perTy R.program (erase T) = true
  var : ByResults.on → ∀ x T, R.vars.lookup x = some T → (L.fk R T).isSome = true →
    toldTy true true R.ctors R.sorts (erase T) = true ∧
      (R.tyOf x T = erase T ∨ isFnTy (R.tyOf x T) = true ∧ totalFnTy (R.tyOf x T) = true)
  tot : ByResults.on → R.total = true
  quant : L.qt = true → ByResults.on
  mono : ByResults.on → ∀ f θ, L.θs.lookup f = some θ →
    L.qfTy (erase (interpTy R (L.fn f) θ)) = false
  qtOn : ByResults.on → L.qt = true

/-- The value `w` is a function value of the type of those whose applications call `g`: a closure
whose body type checks (`FunPlain`), of the erasure of the type as Inox types it where `g` is of
`Link.clTyped`, that the classes speak of. -/
def CodeTy (O : Oracle) (R : InputRead) (L : Link) : Vals where
  code g w := ∃ T, L.appTy R g = some T ∧ FunPlain O R T w ∧
    (L.clTyped R g = true → ∀ E, O.has_type R.program (.Env [] E) w (erase T) = true) ∧
    (ByResults.on → PerS O R.program (erase T) w w)

open Classical in
/-- A value of the kind `k`, with codes of `Cd` that `CT` accepts, that is lowered to `v` up to the
equality of the semantics, as sets and maps are up to the order of their entries, and `()` where
there is none. -/
noncomputable def decodeK (K : CMap) (C : Codes) (Cd : Vals) (CT : DCodes) (k : LK)
    (v : Value) : Value :=
  if h : ∃ u v', Has K.kinds Cd k u ∧ VK K C k u v' CT ∧ canonD v' = canonD v then h.choose
  else .UnitV

/-- The value of the variable `x` that the lambda `c` captures, from the one that the query passes: a
function value of its code, where `capG` reads `x` as one, and otherwise a value of the type of
`Link.lt` that is lowered to it. -/
noncomputable def Link.dec (L : Link) (O : Oracle) (cd : Ty → Value → Int) (R : InputRead) (c x : Id) :
    Value → Value :=
  match L.capG R c x with
  | some g => fun
    | .IntV j => decodeT O R.program cd (L.dTy R g) j
    | .ClosureV _ (.FunctionInvocation _ _ (.IntegerLiteral j :: _)) _ =>
      decodeT O R.program cd (L.dTy R g) j
    | _ => .UnitV
  | none => decodeK (L.sig R).cmap (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L)
      (argK L.τ (L.ds R) (L.cg R) (L.ltTy c x))

/-- `Link.dec` of each variable that the lambda `c` captures. -/
noncomputable def Link.decs (L : Link) (O : Oracle) (cd : Ty → Value → Int) (R : InputRead)
    (c : Id) (as : List (Id × Id)) : List (Value → Value) :=
  as.map fun p => L.dec O cd R c p.1

/-- The values `ws` of the variables that a lambda captures, as the query passes them, decoded. -/
def decArgs : List (Value → Value) → List Value → List Value
  | f :: fs, w :: ws => f w :: decArgs fs ws
  | _, _ => []

/-- Values that the equality of the semantics finds the same are decoded alike. -/
theorem dec_congr {L : Link} {O : Oracle} {cd : Ty → Value → Int} {R : InputRead} {c x : Id}
    {v v' : Value} (h : canonD v = canonD v') : L.dec O cd R c x v = L.dec O cd R c x v' := by
  unfold Link.dec
  cases L.capG R c x with
  | some g =>
    cases v <;> cases v' <;> simp only [canonD, reduceCtorEq] at h <;> first | rfl | (cases h; rfl)
  | none =>
    simp only [decodeK]
    generalize canonD v = c at h ⊢
    subst h
    rfl

theorem decArgs_congr {L : Link} {O : Oracle} {cd : Ty → Value → Int} {R : InputRead} {c : Id} :
    ∀ {as : List (Id × Id)} {ws ws' : List Value}, canonDs ws = canonDs ws' →
      decArgs (L.decs O cd R c as) ws = decArgs (L.decs O cd R c as) ws'
  | [], [], [], _ | [], [], _ :: _, _ | [], _ :: _, [], _ | [], _ :: _, _ :: _, _
  | _ :: _, [], [], _ => rfl
  | p :: as, w :: ws, w' :: ws', h => by
    simp only [canonDs, List.cons.injEq] at h
    simp only [Link.decs, List.map_cons, decArgs, dec_congr h.1]
    exact congrArg _ (decArgs_congr h.2)
  | _ :: _, [], _ :: _, h | _ :: _, _ :: _, [], h => by simp [canonDs] at h

/-- The type at which the function values of the witness `y` are coded: the type of the
parameter it witnesses (`wkeys`). -/
def Link.witCodeTy (L : Link) (R : InputRead) (y : Id) : Ty :=
  ((L.wkeys R).lookup y).getD .UnitType

/-- The value of the query of the value `v` of a variable that witnesses a parameter of the type `T`: the
values of the types of elements that `Link.wits` gives a kind are lowered through their elements
(`lowC`), or along the type where they may have function values inside (`lowA`), and the others as
`lowerT` has them. -/
noncomputable def witLow (cd : Ty → Value → Int) (R : InputRead) (L : Link) (T : Ty) (v : Value) : Value :=
  if ((L.wits R).ek T).isSome then
    if (ekOf L.τ (L.witDs R) T).isSome then lowC R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ T v
    else lowA R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ T v
  else lowerT R.ctors R.sorts cd (L.sig R).ctors T v

theorem witLow_some {cd : Ty → Value → Int} {R : InputRead} {L : Link} {T : Ty} {k : LK}
    (h : (L.wits R).ek T = some k) (he : ekOf L.τ (L.witDs R) T = some k) (v : Value) :
    witLow cd R L T v = lowC R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ T v := by
  simp [witLow, h, he]

theorem witLow_fn {cd : Ty → Value → Int} {R : InputRead} {L : Link} {T : Ty} {k : LK}
    (h : (L.wits R).ek T = some k) (he : ekOf L.τ (L.witDs R) T = none) (v : Value) :
    witLow cd R L T v = lowA R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ T v := by
  simp [witLow, h, he]

theorem witLow_none {cd : Ty → Value → Int} {R : InputRead} {L : Link} {T : Ty}
    (h : (L.wits R).ek T = none) (v : Value) :
    witLow cd R L T v = lowerT R.ctors R.sorts cd (L.sig R).ctors T v := by
  simp [witLow, h]

/-- The value of a witness of a quantifier of the integers: the witness `AW`, or `0`. -/
noncomputable def awVal (cd : Ty → Value → Int) (R : InputRead) (L : Link) (AW : List (Id × Value))
    (y : Id) : Value :=
  match AW.lookup y with
  | some v => witLow cd R L (L.witCodeTy R y) v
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
          (lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ (L.ds R) (L.fk R) T v)
      | _, _ => .UnitV
    | none => match AW.lookup p.2 with
      | some v => witLow cd R L (L.witCodeTy R p.2) v
      | none => match (L.wkeys R).lookup p.2 with
        | some .IntegerType => .IntV 0
        | some (.TupleType Ts) => dfltT (.TupleType Ts)
        | some T => if (witFnKind (L.wits R) T).isSome then .IntV 0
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
  exact (congrArg List.dedup h2).trans hn.dedup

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
    (AW AWg : List (Id × Value)) (WD : Id → Option Bool) (sk : Id → Int) (y : Id) : Value :=
  match L.pre y with
  | some x => match R.vars.lookup x, lookup_var bs x with
    | some T, .Ok v =>
      if isFunArrow T then L.fnVal x (cd (L.xCodeTy R x) v)
      else tdWrap (L.td.lookup y) T (lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ (L.ds R) (L.fk R) T v)
    | _, _ => .UnitV
  | none => match AW.lookup y with
    | some v => witLow cd R L (L.witCodeTy R y) v
    | none => match (L.wkeys R).lookup y with
      | some .IntegerType => .IntV 0
      | some (.TupleType Ts) => dfltT (.TupleType Ts)
      | some T => if (witFnKind (L.wits R) T).isSome then .IntV 0
        else dfltW (!negated (queryOf r.tuples (appIds r) r.query) y) T
      | none => match (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y with
        | some .IntegerType => match L.lc.lookup y with
          | some (ps, b, h) =>
            let as := (L.la.lookup y).getD []
            .IntV (cd (L.dTy R h) (.ClosureV ps b (.Env []
              (capEnv ps b (as.map Prod.fst) (decArgs (L.decs O cd R y as)
                (as.map fun p => laVal cd R r L bs (AW ++ AWg) p))))))
          | none => (sdElem L bs y).getD (.IntV (sk y))
        | some (.SetType .IntegerType) => (sdRest L bs y).getD (.SetV .IntegerType [])
        | some (.FunctionType _ _) => match L.lm.lookup y with
          | some (ps, b, h) =>
            let as := (L.la.lookup y).getD []
            mkClo h (Inox.Lowered.fnParams ps.length) (cd (L.dTy R h) (.ClosureV ps b (.Env []
              (capEnv ps b (as.map Prod.fst) (decArgs (L.decs O cd R y as)
                (as.map fun p => laVal cd R r L bs (AW ++ AWg) p))))))
          | none => .BoolV (!negated (queryOf r.tuples (appIds r) r.query) y)
        | _ => .BoolV ((WD y).getD (!negated (queryOf r.tuples (appIds r) r.query) y))

/-- The variable `p.2` of a witness that stands for the variable `p.1` that a lambda captures has
the value `laVal` in the query. -/
theorem queryVal_laVal_wit {cd : Ty → Value → Int} {R : InputRead} {r : TermSteps} {L : Link}
    {bs : List Binding} {AW AWg AW' : List (Id × Value)} {WD : Id → Option Bool} {sk : Id → Int}
    {p : Id × Id} {T : Ty} (hψ : L.ψ.lookup p.1 = none) (hp : L.pre p.2 = none)
    (hT : (L.wkeys R).lookup p.2 = some T) (hA : AW'.lookup p.2 = AW.lookup p.2) :
    queryVal O cd R r L bs AW AWg WD sk p.2 = laVal cd R r L bs AW' p := by
  rw [queryVal.eq_def, laVal.eq_def]
  simp only [hψ, hp, hT, hA, Option.isSome_none, Bool.false_eq_true, ite_false]
  cases AW.lookup p.2 with
  | some v => rfl
  | none => cases T <;> rfl

/-- The variable `p.2` that the variable `p.1` of the input that a lambda captures is matched with
has the value `laVal` in the query. -/
theorem queryVal_laVal_pre {cd : Ty → Value → Int} {R : InputRead} {r : TermSteps} {L : Link}
    {bs : List Binding} {AW AWg AW' : List (Id × Value)} {WD : Id → Option Bool} {sk : Id → Int}
    {p : Id × Id} (hψ : L.ψ.lookup p.1 = none) (hp : L.pre p.2 = some p.1) :
    queryVal O cd R r L bs AW AWg WD sk p.2 = laVal cd R r L bs AW' p := by
  rw [queryVal.eq_def, laVal.eq_def]
  simp only [hψ, hp, Option.isSome_none, Bool.false_eq_true, ite_false]

/-! ## Applications of function values over datatypes -/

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

/-- `CodeTy` of a function value that Inox types in every environment. -/
theorem codeTy_of_typed {O : Oracle} {R : InputRead} {L : Link} [PerLink O R L] {g : Id} {w : Value} {T : Ty}
    (hT : L.appTy R g = some T) (h : FunPlain O R T w)
    (ht : R.loose T = false → ∀ E, O.has_type R.program (.Env [] E) w (erase T) = true) :
    CodeTy O R L g w :=
  ⟨T, hT, h, fun hc => ht (clTyped_loose hc hT), fun on =>
    (((PerLink.res (L := L) on).told _ (PerLink.app (O := O) on _ _ hT).1 [] w).1
      (ht (PerLink.tight (O := O) on _ _ hT) [])).2 on⟩

/-- An argument `x` of a parameter of the type `T` of a function value, that, where `T` is a type of
function values of `H`, Inox gives the erasure of `T` in any environment of variables, and that the
classes speak of. -/
def ArgT (O : Oracle) (R : InputRead) (H : Ty → Bool) (x : Value) (T : Ty) : Prop :=
  ArgOf O R x T ∧ (isFnTy T = true → H T = true →
    ∀ E, O.has_type R.program (.Env [] E) x (erase T) = true) ∧
    (ByResults.on → PerS O R.program (erase T) x x)

theorem args_of_argT {O : Oracle} {R : InputRead} {H : Ty → Bool} {xs : List Value} {Ts : List Ty}
    (h : List.Forall₂ (ArgT O R H) xs Ts) : List.Forall₂ (ArgOf O R) xs Ts :=
  h.imp fun _ _ h => h.1

/-- Arguments of the erasures of the types of parameters are arguments of the parameters. -/
theorem argTs_of_erase {O : Oracle} {R : InputRead} {H : Ty → Bool}
    (hH : ∀ T, H T = true → H (erase T) = true) : ∀ {xs : List Value} {Ts : List Ty},
    List.Forall₂ (ArgT O R H) xs (erase_all Ts) → List.Forall₂ (ArgT O R H) xs Ts
  | [], [], _ => .nil
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | _ :: _, T :: _, .cons h hs =>
    .cons ⟨argOf_of_erase h.1, fun hf hT E => by
      simpa only [erase_erase] using h.2.1 (isFnTy_erase hf) (hH T hT) E,
      by simpa only [erase_erase] using h.2.2⟩ (argTs_of_erase hH hs)

/-- `Link.argTyped` doesn't read the refinements of a type. -/
theorem argTyped_erase {L : Link} {R : InputRead} {T : Ty} (h : L.argTyped R T = true) :
    L.argTyped R (erase T) = true := by
  simpa only [Link.argTyped, fnTyGraph, erase_erase] using h

section
variable {O : Oracle} {R : InputRead} {L : Link} {S : List Id}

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

/-- A value of the kind of a field of a type of `plainField` is related with itself by results, where
those of the kinds of the sorts of `S` are. -/
theorem clo_field_per (hS : L.CloSorts R S) {k : LK} {v : Value}
    (hv : (∀ i, k = .data i → i ∈ S →
        OfTy R.ctors R.sorts (.ADTType (L.srt i) (L.instTargs R i)) v ∧
        TCV O R.program (.ADTType (L.srt i) (L.instTargs R i)) v) ∧
      (∀ i σ fs, k = .tuple ((Inox.Simplified.substParams σ fs).map (L.fieldKind R i)) →
        L.rich i = false → (∀ f T, Param.Param f T ∈ fs → L.CloField R S i σ f T) →
          ∃ vs, v = .TupleV vs ∧ OfTys R.ctors R.sorts (Inox.Simplified.substParams σ fs) vs ∧
            TCVL O R.program (erase_all ((param_types fs).map (esubst fun x => σ.lookup x))) vs) ∧
      (k = .int → ∃ n, v = .IntV n) ∧ (k = .bool → ∃ b, v = .BoolV b))
    (h1 : ∀ i, k = .data i → i ∈ S → perTy R.program (.ADTType (L.srt i) (L.instTargs R i)) = true →
      PerS O R.program (.ADTType (L.srt i) (L.instTargs R i)) v v) :
    ∀ T, plainField S (L.ins R) T = true → k = fieldKindOfTy L.nm T →
      perTy R.program (erase T) = true → PerS O R.program (erase T) v v
  | .IntegerType, hp, hk, _ | .BooleanType, hp, hk, _ =>
    perT_self_fo (by simp only [erase, FoTy, foTy]) (clo_field_val hS hv.1 hv.2.2.1 hv.2.2.2 _ hp hk).2
  | .ADTType s Us, hp, hk, ht => by
    simp only [plainField, List.contains_iff_mem, Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨⟨hm, hs⟩, hU⟩ := hp
    have hU := tysEqB_eq hU
    obtain ⟨_, _, _, _, he, _⟩ := hS _ hm
    have heU : erase_all Us = Us := by rw [hU]; exact he
    simp only [fieldKindOfTy, heU] at hk
    have := h1 _ hk hm
    simp only [Link.ins] at hs hU
    rw [hs, ← hU] at this
    simp only [erase, heU] at ht ⊢
    exact this ht
  | .RefinementType x T p, hp, hk, ht => by
    rw [erase_refinement] at ht ⊢
    exact clo_field_per hS hv h1 T (by simpa only [plainField] using hp)
      (by simpa only [fieldKindOfTy] using hk) ht
  | .UnitType, hp, _, _ | .CharType, hp, _, _ | .RealType, hp, _, _ | .StringType, hp, _, _
  | .BVType _ _, hp, _, _ | .FPType _ _, hp, _, _ | .RoundingModeType, hp, _, _ | .TypeParameter _, hp, _, _
  | .TupleType _, hp, _, _ | .SetType _, hp, _, _ | .BagType _, hp, _, _ | .MapType _ _, hp, _, _
  | .FunctionType _ _, hp, _, _ | .PropType, hp, _, _ | .PiType _ _, hp, _, _
  | .SigmaType _ _, hp, _, _ => by simp [plainField] at hp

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
        · rw [hg] at hk
          subst hk
          cases hv with
          | code hc =>
          obtain ⟨U', hU', hfp, -, -⟩ := hc
          rw [hU] at hU'
          cases hU'
          obtain ⟨ps, b, e, rfl⟩ := funPlain_closure hfp
          exact ⟨ofTy_closure (isFnTy_arrowAt σ T ▸ harr), he ▸ hfp.2⟩
      exact ⟨v :: _, rfl, by simp only [Inox.Simplified.substParams]; exact .cons key.1 hofs,
        by simp only [param_types, List.map_cons, erase_all]; exact .cons key.2 htc⟩
  | @data i c tps ks vs hc _ _ ih =>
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

/-- The values of the kinds of the sorts of `S` (`CloSorts`), of types that the relation of the classes
by results speaks of, are related with themselves. -/
theorem clo_per (on : ByResults.on) (hS : L.CloSorts R S) {k : LK} {v : Value}
    (h : Has (L.sig R).kinds (CodeTy O R L) k v) :
    (∀ i, k = .data i → i ∈ S → perTy R.program (.ADTType (L.srt i) (L.instTargs R i)) = true →
      PerS O R.program (.ADTType (L.srt i) (L.instTargs R i)) v v) ∧
    ∀ i σ fs, k = .tuple ((Inox.Simplified.substParams σ fs).map (L.fieldKind R i)) →
      L.rich i = false → (∀ f T, Param.Param f T ∈ fs → L.CloField R S i σ f T) →
        perTys R.program (erase_all ((param_types fs).map (esubst fun x => σ.lookup x))) = true →
          ∃ vs, v = .TupleV vs ∧ PerL (fnSpec O R.program)
            (erase_all ((param_types fs).map (esubst fun x => σ.lookup x))) vs vs := by
  have h0 := h
  induction h with
  | tupleNil =>
    refine ⟨by simp, fun i σ fs h _ _ _ => ?_⟩
    cases fs with
    | nil => exact ⟨[], rfl, by simp only [param_types, List.map_nil, erase_all, PerL]⟩
    | cons p _ => cases p; simp [Inox.Simplified.substParams] at h
  | @tupleCons k ks v vs hv hr ih1 ihr =>
    refine ⟨by simp, fun i σ fs h hri hp hpt => ?_⟩
    cases fs with
    | nil => simp [Inox.Simplified.substParams] at h
    | cons p fs =>
      obtain ⟨f, T⟩ := p
      simp only [Inox.Simplified.substParams, List.map_cons, LK.tuple.injEq, List.cons.injEq] at h
      obtain ⟨hk, hks⟩ := h
      simp only [param_types, List.map_cons, erase_all, perTys, Bool.and_eq_true] at hpt
      obtain ⟨ws, hws, hpl⟩ := (ihr hr).2 i σ fs (by rw [hks]) hri (fun g U hm => hp g U (by simp [hm])) hpt.2
      cases hws
      have key : PerS O R.program (erase (esubst (fun x => σ.lookup x) T)) v v := by
        rcases hp f T (by simp) with ⟨hpf, he⟩ | ⟨harr, g, U, hg, hU, he⟩
        · rw [fieldKind_nfn L R hri (clo_notRich hS hpf) (nfn_of_plainField hpf), fieldKindOf] at hk
          rw [← he] at hpt ⊢
          exact clo_field_per hS (clo_of_has hS hv) (ih1 hv).1 _ hpf hk hpt.1
        · rw [hg] at hk
          subst hk
          cases hv with
          | code hc =>
          obtain ⟨U', hU', -, -, hs⟩ := hc
          rw [hU] at hU'
          cases hU'
          exact he ▸ hs on
      exact ⟨v :: _, rfl, by
        simp only [param_types, List.map_cons, erase_all, PerL]; exact ⟨key, hpl⟩⟩
  | @data i c tps ks vs hc hr _ ih =>
    refine ⟨fun s0 hs0 hm hp => ?_, by simp⟩
    cases hs0
    obtain ⟨-, ht⟩ := (clo_of_has hS h0).1 _ rfl hm
    cases hf : foTy (pSs R.program) (foSorts (pCs R.program) (pSs R.program))
      (.ADTType (L.srt i) (L.instTargs R i))
    swap
    · exact perT_self_fo hf ht
    obtain ⟨fs, hl, -, rfl, rfl⟩ := link_kinds_inv hc
    obtain ⟨hmem, _, _, hk⟩ := Inox.Simplified.lookup_ctor_mem hl
    cases hk
    obtain ⟨tparams, inv, hls, hlen, herase, hri, hcs⟩ := hS i hm
    replace ih := ih hr
    rw [instFields_eq, instFieldsA_of hls] at ih
    have hF : ctorTys R.ctors R.sorts (L.srt i) (L.instTargs R i) c = some ((param_types fs).map
        (esubst fun x => (tparams.zip (L.instTargs R i)).lookup x)) := by
      simp [ctorTys, hl, hls, hlen]
    obtain ⟨ws, hws, hpl⟩ := ih.2 _ _ _ rfl hri (hcs _ _ hmem)
      (perTys_iff.2 fun F hF' => (perTy_rk_adt hp hf hF F hF').1)
    cases hws
    exact perT_adt_intro hp hF ht ht hpl
  | _ => exact ⟨by simp, by simp⟩

end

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
  obtain ⟨T'', hT'', hfp, -, -⟩ := hc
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
  | .PiType qs B, ha, x, h => by
    simp only [Link.argN, Option.isSome_iff_exists] at ha
    obtain ⟨g, hg⟩ := ha
    simp only [argK, hg] at h
    obtain ⟨⟨ps, b, e, rfl⟩, ht⟩ := cg_of_has hg h
    exact ⟨.pi, ht⟩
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
    rcases ha with ha | ⟨hkf, hd⟩
    swap
    · -- a datatype whose values are lowered along the types of its fields
      have hA := kindsF_link hkf
      have hk : kA L.τ L.kfdom L.nmE (L.cgFn R) (.ADTType s Us) = some (.data (L.nmE s Us)) := by
        simp only [kA, hd, ite_true]
      have hcg : ∀ {T : Ty} {g : Id} {v : Value}, L.cgFn R T = some g → CodeTy O R L g v →
          (∃ ps b e, v = .ClosureV ps b e) ∧ TCV O R.program (erase T) v := fun hg hc =>
        cg_of_has (Option.filter_eq_some_iff.mp hg).1 (.code hc)
      have ho := kA_ofTy hA (fun _ _ _ hg hc => (hcg hg hc).1) _ x _ (Nat.lt_succ_self _) hk h
      exact ⟨ho, kA_tcv (P := R.program) hA (fun _ _ _ hg hc => by
        have := (hcg hg hc).2
        rwa [erase_erase] at this) _ x _ (Nat.lt_succ_self _) hk h ho⟩
    obtain ⟨i, he, hs, hU, hn⟩ := cloArg_spec hcl ha
    cases he
    simp only [erase, hU]
    exact (clo_of_has hcl h).1 i (by simp only [argK, valK, hU]; exact congrArg LK.data hn) hs
  | .IntegerType, ha, x, h | .BooleanType, ha, x, h | .UnitType, ha, x, h | .CharType, ha, x, h
  | .RealType, ha, x, h | .StringType, ha, x, h | .FPType _ _, ha, x, h
  | .RoundingModeType, ha, x, h | .BVType _ _, ha, x, h | .TypeParameter _, ha, x, h
  | .BagType _, ha, x, h | .PropType, ha, x, h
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

omit [FunTyping] in
/-- The function values of the kind of a dispatcher of codes are ones that the classes speak of. -/
theorem cg_per {T : Ty} {g : Id} (hg : fnTyGraph (L.cg R) T = some g) {x : Value}
    (h : Has (L.sig R).kinds (CodeTy O R L) (.code g) x) (on : ByResults.on) :
    PerS O R.program (erase T) x x := by
  cases h with
  | code hc =>
  obtain ⟨T'', hT'', -, -, hs⟩ := hc
  obtain ⟨Ts', U', hT', he, -⟩ := fnTyGraph_cg hg
  rw [hT'] at hT''
  cases hT''
  exact he ▸ hs on

/-- `CVals` at erased types, position by position. -/
theorem vals_erase {O : Oracle} {P : Program} : ∀ {Ts : List Ty} {vs : List Value},
    CVals O P (erase_all Ts) vs → List.Forall₂ (fun A v => CVal O P (erase A) v) Ts vs
  | [], [], _ => .nil
  | [], _ :: _, h => by simp only [erase_all] at h; cases h.1
  | _ :: _, [], h => by simp only [erase_all] at h; cases h.1
  | _ :: _, _ :: _, h => by
    simp only [erase_all] at h
    exact .cons (vals_cons h).1 (vals_erase (vals_cons h).2)

/-- The parts of values that the classes speak of are ones that they speak of (`PartsH`). -/
theorem partsH_val {O : Oracle} {P : Program} {T : Id → List Ty → Option (Id × List LK)}
    {τ : List (Id × Id)} {dom : Id → List Ty → Bool} {nm : Id → List Ty → Id} {cg : Ty → Option Id}
    (hT : KindsA (pCs P) (pSs P) T τ dom nm cg) :
    PartsH (pCs P) (pSs P) dom fun A v => CVal O P (erase A) v where
  refine h := by rwa [erase_refinement] at h
  sigma h := by rwa [← erase_bareTy, bareTy] at h
  tuple h := by
    simp only [erase] at h
    obtain ⟨_, e, h⟩ := val_tuple h
    cases e; exact vals_erase h
  set h := by
    simp only [erase] at h
    obtain ⟨_, _, e, h, -⟩ := val_set h
    cases e; exact h
  map h := by
    simp only [erase] at h
    obtain ⟨_, _, _, _, e, h, hd, -⟩ := val_map h
    cases e; exact ⟨h, hd⟩
  adt {s tps c t vs} hd h := by
    simp only [erase] at h
    obtain ⟨_, _, Fs, e, hF, hf, -⟩ := val_adt h
    cases e
    unfold ctorTys at hF
    split at hF
    · next c' s' fs s2 tparams inv eq hc hs =>
      split at hF <;> cases hF
      next hq =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hq
      obtain ⟨rfl, -⟩ := hq
      obtain ⟨_, _, he⟩ := (Inox.Simplified.lookup_ctor_mem hc).2
      cases he
      obtain rfl := lookup_sort_name hs
      exact vals_erase (by rw [erase_fieldsAt hT hd hc hs]; exact hf)
    · cases hF

/-- `fnK_has` for the values that the classes speak of. -/
theorem fnK_has_val {O : Oracle} {R : InputRead} {L : Link} {T : Ty} {k : LK} (h : L.fnK R T = some k)
    {Cd : Vals}
    (hC : ∀ F g ps b e, L.cgFn R (erase F) = some g →
      CVal O R.program (erase F) (.ClosureV ps b e) → Cd g (.ClosureV ps b e))
    (hCd : HasData R.ctors R.sorts Cd) {x : Value} (hx : OfTy R.ctors R.sorts T x) (ht : CVal O R.program (erase T) x) :
    Has (L.sig R).kinds Cd k x := by
  obtain ⟨hk, h1, -⟩ := fnK_spec h
  have hA := kindsF_link hk
  exact kA_hasH (H := fun A v => CVal O R.program (erase A) v) (partsH_val (P := R.program) hA) hA hC hCd _ x _
    (Nat.lt_succ_self _) hx ht h1

/-- The function values of a type with a graph that the classes speak of are of `CodeTy`. -/
theorem codeTy_cgFn {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) {L : Link}
    {T : Ty} {g : Id} (hk : L.kfIn R = false) (h : L.cgFn R T = some g) {v : Value}
    (hv : CVal O R.program (erase T) v) : CodeTy O R L g v := by
  obtain ⟨T', hT', hp, ht⟩ := cgFn_code hO hTW hk h hv.1
  refine ⟨T', hT', hp, ht, fun on => ?_⟩
  obtain ⟨hg, -⟩ := Option.filter_eq_some_iff.mp h
  obtain ⟨Ts, U, hT, he, -⟩ := fnTyGraph_cg hg
  rw [hT] at hT'
  cases hT'
  rw [he]
  exact hv.2 on

omit [FunTyping] in
/-- A value of the kind of a type of `argP`, that the relation of results speaks of, is related with
itself: it has no function values inside. -/
theorem argP_per
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true)
    {T : Ty} (ha : L.argP R T = true) {x : Value}
    (h : Has (L.sig R).kinds (CodeTy O R L) (argK L.τ (L.ds R) (L.cg R) T) x)
    (hp : perTy R.program (erase T) = true) : PerS O R.program (erase T) x x := by
  rw [argL_argK ha] at h
  have h0 := argL_tcv (O := O) (P := R.program) (richIn_link L R fun _ h => h) hS (fun _ h => h) T ha
    (argL_ofTy (dsIn_link L R) (richIn_link L R fun _ h => h) hS ha h)
  exact perS_foV _ _ _ (Nat.lt_succ_self _) h0.2 hp h0.1

mutual
/-- A value of the kind of a type of `argN` is one that the classes speak of, where the relation of
these classes speaks of the type. -/
theorem argN_val
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true)
    (hcl : L.CloSorts R (L.cloSorts R)) : ∀ {T : Ty}, L.argN R T = true →
      (ByResults.on → perTy R.program (erase T) = true) → ∀ {x : Value},
      Has (L.sig R).kinds (CodeTy O R L) (argK L.τ (L.ds R) (L.cg R) T) x →
        CVal O R.program (erase T) x
  | .FunctionType As B, ha, _, x, h => by
    refine ⟨(argN_of_has hS hcl ha h).2, ?_⟩
    simp only [Link.argN, Option.isSome_iff_exists] at ha
    obtain ⟨g, hg⟩ := ha
    simp only [argK, hg] at h
    exact cg_per hg h
  | .PiType qs B, ha, _, x, h => by
    refine ⟨(argN_of_has hS hcl ha h).2, ?_⟩
    simp only [Link.argN, Option.isSome_iff_exists] at ha
    obtain ⟨g, hg⟩ := ha
    simp only [argK, hg] at h
    exact cg_per hg h
  | .RefinementType _ T _, ha, hp, x, h => by
    simp only [Link.argN] at ha
    simp only [argK] at h
    rw [erase_refinement] at hp ⊢
    exact argN_val hS hcl ha hp h
  | .TupleType Ts, ha, hp, x, h => by
    simp only [Link.argN] at ha
    simp only [argK] at h
    obtain ⟨vs, rfl⟩ := has_tuple_inv h
    simp only [erase, perTy] at hp ⊢
    obtain ⟨h1, h2⟩ := argNs_val hS hcl ha hp h
    refine ⟨.tuple h1, fun on => ?_⟩
    exact perT_tuple.2 ⟨vs, vs, rfl, rfl, h2 on⟩
  | .ADTType s Us, ha, hp, x, h => by
    have ho := argN_of_has hS hcl ha h
    refine ⟨ho.2, fun on => ?_⟩
    have ha0 := ha
    simp only [Link.argN, Bool.or_eq_true, Bool.and_eq_true] at ha
    rcases ha with ha | ⟨ha | ⟨hkf, hd⟩, -⟩
    · exact argP_per hS ha h (hp on)
    · obtain ⟨i, he, hs, hU, hn⟩ := cloArg_spec hcl ha
      cases he
      simp only [erase, hU] at hp ⊢
      exact (clo_per on hcl h).1 i (by simp only [argK, valK, hU]; exact congrArg LK.data hn) hs (hp on)
    · -- a datatype whose values are lowered along the types of its fields
      have hk : kA L.τ L.kfdom L.nmE (L.cgFn R) (.ADTType s Us) = some (.data (L.nmE s Us)) := by
        simp only [kA, hd, ite_true]
      exact kA_per (P := R.program) (kindsF_link hkf) (fun F g v hg hc => by
        have := cg_per (Option.filter_eq_some_iff.mp hg).1 (.code hc) on
        rwa [erase_erase] at this) _ x _ (Nat.lt_succ_self _) hk h ho.1 (hp on)
  | .MapType A B, ha, hp, x, h => by
    have ho := argN_of_has hS hcl ha h
    refine ⟨ho.2, fun on => ?_⟩
    have hp := hp on
    simp only [Link.argN, Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none] at ha
    rcases ha with ha | ⟨⟨⟨⟨he, -⟩, -⟩, hb⟩, -⟩
    · exact argP_per hS ha h hp
    simp only [erase] at hp ⊢
    have ht := ho.2
    simp only [erase] at ht
    cases hf : foTy (pSs R.program) (foSorts (pCs R.program) (pSs R.program)) (.MapType (erase A) (erase B))
    swap
    · exact perT_self_fo hf ht
    have hV := (perTy_rk_map hp hf).2.1
    simp only [argK, he, Option.getD_none] at h
    cases h with
    | mmap hk hw hd _ _ _ =>
    exact perS_map hp ht ((argN_val hS hcl hb (fun _ => hV) hd).2 on) fun a b hm =>
      (argN_val hS hcl hb (fun _ => hV) (hw a b hm)).2 on
  | .SetType E, ha, hp, x, h
  | .IntegerType, ha, hp, x, h | .BooleanType, ha, hp, x, h | .UnitType, ha, hp, x, h
  | .CharType, ha, hp, x, h | .RealType, ha, hp, x, h | .StringType, ha, hp, x, h
  | .FPType _ _, ha, hp, x, h | .RoundingModeType, ha, hp, x, h | .BVType _ _, ha, hp, x, h
  | .TypeParameter _, ha, hp, x, h | .BagType _, ha, hp, x, h | .PropType, ha, hp, x, h => by
    have ht := (argN_of_has hS hcl ha h).2
    refine ⟨ht, fun on => perT_self_fo ?_ ht⟩
    simpa only [erase, perTy, FoTy] using hp on
  | .SigmaType _ _, ha, hp, x, h => by
    simp only [Link.argN] at ha
    exact ⟨(argP_of_has hS ha h).2, fun on => argP_per hS ha h (hp on)⟩
/-- `argN_val` position by position. -/
theorem argNs_val
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true)
    (hcl : L.CloSorts R (L.cloSorts R)) : ∀ {Ts : List Ty}, L.argNs R Ts = true →
      (ByResults.on → perTys R.program (erase_all Ts) = true) → ∀ {xs : List Value},
      Has (L.sig R).kinds (CodeTy O R L) (.tuple (argKs L.τ (L.ds R) (L.cg R) Ts)) (.TupleV xs) →
        CVals O R.program (erase_all Ts) xs
  | [], _, _, [], _ => by simp only [erase_all]; exact ⟨.nil, fun _ => by simp only [PerL]⟩
  | [], _, _, _ :: _, h => by cases h
  | T :: Ts, ha, hp, xs, h => by
    simp only [Link.argNs, Bool.and_eq_true] at ha
    simp only [argKs] at h
    simp only [erase_all, perTys, Bool.and_eq_true] at hp ⊢
    cases h with
    | tupleCons h1 hr =>
    have a := argN_val hS hcl ha.1 (fun on => (hp on).1) h1
    have b := argNs_val hS hcl ha.2 (fun on => (hp on).2) hr
    refine ⟨.cons a.1 b.1, fun on => ?_⟩
    simp only [PerL]
    exact ⟨a.2 on, b.2 on⟩
end

end

/-- Closures are values of each type of function values, as `OfTy` types them. -/
theorem ofTy_arrow {cs : List Constructor} {ss : List ADTSort} {T : Ty} (h : isArrow T = true)
    {ps : List Param} {b : Expr} {e : Env} : OfTy cs ss T (.ClosureV ps b e) := by
  unfold isArrow at h
  split at h
  · exact .fn
  · exact .pi
  · cases h

/-- The values of a type of function values are closures. -/
theorem closure_of_arrow {cs : List Constructor} {ss : List ADTSort} {T : Ty} (h : isArrow T = true)
    {v : Value} (hv : OfTy cs ss T v) : ∃ ps b e, v = .ClosureV ps b e := by
  unfold isArrow at h
  split at h
  · cases hv; exact ⟨_, _, _, rfl⟩
  · cases hv; exact ⟨_, _, _, rfl⟩
  · cases h

/-- The relation of the classes by results speaks of the types of the parameters of the function values
that a function of the link applies. -/
theorem argTys_per {O : Oracle} {R : InputRead} {L : Link} [PerLink O R L] {g : Id} {Ts : List Ty} {U : Ty}
    (hT : L.appTy R g = some (.FunctionType Ts U)) (on : ByResults.on) :
    perTys R.program (erase_all Ts) = true := by
  have h := (PerLink.app (O := O) on _ _ hT).2
  simp only [erase, perTy, Bool.and_eq_true] at h
  exact h.1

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
      (ByResults.on → perTys R.program (erase_all Ts) = true) →
      Has (L.sig R).kinds (CodeTy O R L) (.tuple (Ts.map (paramKind L.τ (L.ds R) L.fg (L.cg R)))) (.TupleV xs) →
      List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts ∧
        List.Forall₂ (ArgT O R (L.argTyped R)) xs Ts
  | [], [], _, _, _ => ⟨.nil, .nil⟩
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | T :: Ts, x :: xs, hT, hp, h => by
    simp only [List.map_cons] at h
    simp only [erase_all, perTys, Bool.and_eq_true] at hp
    cases h with
    | tupleCons h1 hr =>
      obtain ⟨ih1, ih2⟩ :=
        args_of_has_fn hS hcl hgt (fun U hU => hT U (List.mem_cons_of_mem _ hU)) (fun on => (hp on).2) hr
      rcases hT T List.mem_cons_self with ha | hf | hc
      · simp only [Link.argC, Bool.and_eq_true, Bool.not_eq_true'] at ha
        rw [paramKind_argK ha.1] at h1
        have h0 := argN_of_has hS hcl ha.2 h1
        exact ⟨.cons h0.1 ih1, .cons ⟨h0, (fun hf => by rw [ha.1] at hf; cases hf),
          (argN_val hS hcl ha.2 (fun on => (hp on).1) h1).2⟩ ih2⟩
      · obtain ⟨⟨g, hg⟩, har⟩ := fnArg_spec hf
        obtain ⟨n, hn⟩ := paramKind_arrow (τ := L.τ) (ds := L.ds R) (fg := L.fg) (cg := L.cg R) har
        simp only [hn, hg] at h1
        cases h1 with
        | fn hc =>
        obtain ⟨T'', hT'', hfp, hty, hs⟩ := hc
        obtain ⟨T', hT', he, hgc⟩ := fnTyGraph_gt hgt hg
        rw [hT'] at hT''
        cases hT''
        obtain ⟨Ts', U', hpT, -⟩ := gtCheck_spec hgc
        simp only at hpT
        subst hpT
        obtain ⟨ps, b, e, rfl⟩ := funPlain_closure hfp
        exact ⟨.cons (ofTy_arrow har) ih1, .cons ⟨⟨ofTy_arrow har, he ▸ hfp.2⟩, fun _ hH E => by
          rw [← he]; exact hty (by simpa only [Link.argTyped, hg] using hH) E, fun on => he ▸ hs on⟩ ih2⟩
      · obtain ⟨⟨g, hg⟩, har⟩ := fnArg_spec hc
        obtain ⟨n, hn⟩ := paramKind_arrow (τ := L.τ) (ds := L.ds R) (fg := L.fg) (cg := L.cg R) har
        cases hfg : fnTyGraph L.fg T with
        | some g' =>
          simp only [hn, hfg] at h1
          cases h1 with
          | fn hc =>
          obtain ⟨T'', hT'', hfp, hty, hs⟩ := hc
          obtain ⟨T', hT', he, hgc⟩ := fnTyGraph_gt hgt hfg
          rw [hT'] at hT''
          cases hT''
          obtain ⟨Ts', U', hpT, -⟩ := gtCheck_spec hgc
          simp only at hpT
          subst hpT
          obtain ⟨ps, b, e, rfl⟩ := funPlain_closure hfp
          exact ⟨.cons (ofTy_arrow har) ih1, .cons ⟨⟨ofTy_arrow har, he ▸ hfp.2⟩, fun _ hH E => by
            rw [← he]; exact hty (by simpa only [Link.argTyped, hfg] using hH) E, fun on => he ▸ hs on⟩ ih2⟩
        | none =>
          simp only [hn, hfg, hg] at h1
          cases h1 with
          | code hc =>
          obtain ⟨T'', hT'', hfp, hty, hs⟩ := hc
          obtain ⟨Ts', U', hT', he, -⟩ := fnTyGraph_cg hg
          rw [hT'] at hT''
          cases hT''
          obtain ⟨ps, b, e, rfl⟩ := funPlain_closure hfp
          exact ⟨.cons (ofTy_arrow har) ih1, .cons ⟨⟨ofTy_arrow har, he ▸ hfp.2⟩, fun _ hH E => by
            rw [← he]; exact hty (by simpa only [Link.argTyped, hfg, hg] using hH) E, fun on => he ▸ hs on⟩ ih2⟩

/-- The types of the parameters of an application that `appCheckL` accepts, as
`csames_of_vks` asks: function types of a dispatcher of the same erasure, or types of values
without function values. -/
theorem argCase {L : Link} {R : InputRead} {r : TermSteps}
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true) {T : Ty}
    (hT : L.argC R T = true ∨ fnArg L.fg T = true ∨
      fnArg (L.cg R) T = true) :
    (∃ h, isArrow T = true ∧
      (paramKind L.τ (L.ds R) L.fg (L.cg R) T = .code h ∨ ∃ n, paramKind L.τ (L.ds R) L.fg (L.cg R) T = .fn h n) ∧
      erase (L.dTy R h) = erase T) ∨ L.argC R T = true := by
  have viaFg : isArrow T = true → ∀ g, fnTyGraph L.fg T = some g →
      ∃ h, isArrow T = true ∧
        (paramKind L.τ (L.ds R) L.fg (L.cg R) T = .code h ∨
          ∃ n, paramKind L.τ (L.ds R) L.fg (L.cg R) T = .fn h n) ∧
        erase (L.dTy R h) = erase T := by
    intro har g hg
    obtain ⟨T', hT', he, -⟩ := fnTyGraph_gt hgt hg
    obtain ⟨n, hn⟩ := paramKind_arrow (τ := L.τ) (ds := L.ds R) (fg := L.fg) (cg := L.cg R) har
    exact ⟨g, har, .inr ⟨n, by simp only [hn, hg]⟩, by
      simp only [Link.dTy, hT', Option.getD_some]; exact he⟩
  rcases hT with ha | hf | hc
  · exact .inr ha
  · obtain ⟨⟨g, hg⟩, har⟩ := fnArg_spec hf
    exact .inl (viaFg har g hg)
  · obtain ⟨⟨g, hg⟩, har⟩ := fnArg_spec hc
    cases hfg : fnTyGraph L.fg T with
    | some g' => exact .inl (viaFg har g' hfg)
    | none =>
      obtain ⟨Ts', U', hT', he, -⟩ := fnTyGraph_cg hg
      obtain ⟨n, hn⟩ := paramKind_arrow (τ := L.τ) (ds := L.ds R) (fg := L.fg) (cg := L.cg R) har
      exact .inl ⟨g, har, .inl (by simp only [hn, hfg, hg]), by
        simp only [Link.dTy, hT', Option.getD_some]; exact he⟩

/-- Arguments of `ArgT` are values that the classes speak of. -/
theorem args_vals {O : Oracle} {R : InputRead} {H : Ty → Bool} {xs : List Value} {Ts : List Ty}
    (h : List.Forall₂ (ArgT O R H) xs Ts) :
    List.Forall₂ (fun v T => CVal O R.program (erase T) v) xs Ts :=
  h.imp fun _ _ h => ⟨h.1.2, h.2.2⟩

/-- Arguments of `ArgT` are of their erased types, with every oracle. -/
theorem args_self {O : Oracle} {R : InputRead} {H : Ty → Bool} {xs : List Value} {Ts : List Ty}
    (h : List.Forall₂ (ArgT O R H) xs Ts) :
    List.Forall₂ (fun v T => SelfT O R.program (erase T) v) xs Ts :=
  (args_vals h).imp fun _ _ h => h.selfT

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
        List.Forall₂ (fun x T => SelfT O R.program (erase T) x) xs Ts ∧
        (∃ w n, TypedCodeAt O R.program cd CT.df (.FunctionType Ts U) w j ∧
          apply O R.program true n w xs = .Ok r) ∧ OfTy R.ctors R.sorts U r ∧
        W xs xs' then
      .Ok (lowerR R.ctors R.sorts cd K.name τ τs μ ds U h.choose)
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
  refine dite_choose_congr (α := Value) (f := fun r => Result.Ok (lowerR R.ctors R.sorts cd K.name τ τs μ ds U r)) ?_ _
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
      refine dite_choose_congr (α := Value) (f := fun r => Result.Ok (lowerR R.ctors R.sorts cd K.name τ τs μ ds U r)) (fun r => ?_) _
      rw [h.2]
      exact ⟨fun ⟨xs, h1, h2, h3, h4, h5, h6⟩ => ⟨xs, h1, h2, h3, h4, h5, hW _ _ _ (.inr h.2) h6⟩,
        fun ⟨xs, h1, h2, h3, h4, h5, h6⟩ => ⟨xs, h1, h2, h3, h4, h5, hW _ _ _ (.inr h.2.symm) h6⟩⟩
    · have hy : ¬ ∃ j, y = .IntV j := fun ⟨j, hj⟩ => hx ⟨j, eq_int_of_canonD (hj ▸ h.1.symm)⟩
      have hs : ∀ {z : Value} {zs : List Value}, (¬ ∃ j, z = .IntV j) →
          appFun cd O R K C CT τ τs μ ds fg cg H W Ts U (z :: zs) = .Stuck := fun {z zs} hz => by
        cases z <;> first | exact absurd ⟨_, rfl⟩ hz | rfl
      rw [hs hx, hs hy]
  | [], _ :: _, h | _ :: _, [], h => by simp [canonDs] at h

/-- The closure of the interpretation of the uninterpreted function `f` without type
arguments, if it has one, and otherwise a function value whose applications get stuck. -/
noncomputable def interpOf (R : InputRead) (f : Id) : Value :=
  match lookup_interpretation R.interps f [] with
  | .Ok (.Interpretation _ _ ps b) => interpClosure (R.unintTy f) ps b
  | _ => stuckV R.ctors R.sorts (erase (R.unintTy f))

/-- The closure of the interpretation of the uninterpreted function `f` at the type arguments
`θ`, if it has one, and a function value without results otherwise. -/
noncomputable def interpAt (R : InputRead) (f : Id) (θ : List Ty) : Value :=
  match lookup_interpretation R.interps f θ with
  | .Ok (.Interpretation _ _ ps b) =>
    interpClosure (tyAt ((R.unintTparams f).zip θ) (R.unintTy f)) ps b
  | _ => stuckV R.ctors R.sorts (erase (tyAt ((R.unintTparams f).zip θ) (R.unintTy f)))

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
            (decArgs (L.decs O cd R g ((L.la.lookup g).getD [])) ws))))))
      | none => match L.fps.find? (·.1 == g) with
        | some q => some q.2.graph
        | none => match L.lc.lookup g <|> L.lf.lookup g with
          | some (ps, b, h) => some fun ws =>
            .Ok (.IntV (cd (L.dTy R h) (letsFn O R.program ((L.ld.lookup g).getD []) ps b
              (zipB (((L.la.lookup g).getD []).map Prod.fst)
                (decArgs (L.decs O cd R g ((L.la.lookup g).getD [])) ws)))))
          | none => none

/-- The graph of the typing symbols of the query: the typing of the lowered values of their type
at their kind, up to the SMT values of the datatypes of the query (`typingGS`), where the
variables that the type mentions (`Link.tysD`) have their values in the solution of the input that
the link carries (`depEnv`). -/
noncomputable def typingGraph (cd : Ty → Value → Int) (O : Oracle) (R : InputRead) (L : Link) (C : Codes) (D : List Data)
    (g : Id) : Option (List Value → Result Value) :=
  match L.tys.find? (·.1 == g) with
  | some (_, k, T) =>
    some (typingGB (L.mngC O cd R g) D O R.program (L.sig R).cmap (L.fnCodes O cd R C T) (.Env [] []) k T)
  | none => (L.tysD.find? (·.1 == g)).map fun (_, k, T, δ) =>
    typingGS D O R.program (L.sig R).cmap (L.fnCodes O cd R C T) (.Env [] (depEnv O R L.inBs δ)) k T

/-- A value of an uninterpreted function in the evaluator of the proofs is its value in the
semantics. -/
theorem unintSem_of_eval {O : Oracle} (hO : O.Sound) {Ps : Program} (hTW : O.TypingWF Ps)
    {n : Int} {u : Id} {vs : List Value} {v : Value} (h : unintEval noGraph O Ps n u vs = .Ok v) :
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

/-- A call of a function, in the semantics, has the value of its body where its parameters are the
arguments. -/
theorem call_of_sem {O : Oracle} {g : Bool} {Q : Program} {f : Id} {tparams params : List Id}
    {body : Expr} (h : FunIn f tparams params body Q) {fuel : Int} (hf : 0 < fuel) {tps : List Ty}
    {tenv : List TypeBinding} {vs : List Value} {bs : List Binding}
    (hbs : bind_all params vs = .Ok bs) :
    call O Q g fuel f tps tenv vs =
      eval O Q g (fuel - 1) (Env.Env (bind_types tparams tps tenv) bs) body := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  obtain ⟨_, _, h⟩ : ∃ pts r, lookup_fun fns f = .Ok (.FunDef f tparams params pts r body) := h
  rw [call, dite_eq_right_of_eq_false (eq_false (by omega : ¬ fuel ≤ 0))]
  simp only [h, hbs]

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

open Classical in
/-- The graph of the free functions of the query that say where the applications of the codes of
function values fail: whether the graph of the function that applies these codes has no answer. -/
noncomputable def nfGraph (cd : Ty → Value → Int) (O : Oracle) (R : InputRead) (L : Link) (C : Codes)
    (f : Id) : Option (List Value → Result Value) :=
  (L.nf.find? (·.1 == f)).bind fun p => match L.appTy R p.2 with
    | some (.FunctionType Ts U) => some fun vs => .Ok (.BoolV (decide ¬ ∃ a, wrapF (fnRes L.fg U)
        (appFun cd O R (L.sig R).cmap C (linkCT O cd R L) L.τ L.τs L.μ (L.ds R) L.fg (L.cg R)
          (L.argTyped R) (L.argsW cd O R C Ts) Ts U) vs = .Ok a))
    | _ => none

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
    | none => (((mergeGraph O cd R L g).or (typingGraph cd O R L C D g)).or (gfGraph O R L g)).or
        (nfGraph cd O R L C g)

/-- The graph of the applications whose results no graph applies. -/
theorem appGraph_app {O : Oracle} {R : InputRead} {L : Link} {C : Codes} {D : List Data} {g : Id}
    {Ts : List Ty} {U : Ty} (hT : L.appTy R g = some (.FunctionType Ts U))
    (hU : fnRes L.fg U = none) :
    appGraph cd O R L C D g =
      some (appFun cd O R (L.sig R).cmap C (linkCT O cd R L) L.τ L.τs L.μ (L.ds R) L.fg (L.cg R) (L.argTyped R)
        (L.argsW cd O R C Ts) Ts U) := by
  simp only [appGraph, hT, hU, wrapF]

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

/-- The parameters of a type of function values of the types `Ts`, from the position `i`: of the
variables of their refinements, and of `$arg` and their positions otherwise. -/
def fnPsAux : Nat → List Ty → List Param
  | _, [] => []
  | i, T :: Ts => .Param (match T with
      | .RefinementType x _ _ => x
      | _ => "$arg" ++ toString i) T :: fnPsAux (i + 1) Ts

/-- The function `g` applies function values of the type `T` without its refinements and dependency
(`plainTy`). -/
def Link.appAt (L : Link) (R : InputRead) (g : Id) (T : Ty) : Bool :=
  (L.appTy R g).any (tyEq 100 · (plainTy T))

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
    (((L.wkeys R).lookup z).bind (witGraph (L.wg R))).map (x, ·)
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
      (ctxL (Γ.map fun p => .Param p.1 (erase p.2))) e = some (erase T) ∧
      (ByResults.on → sameB R.program (instL gt) (ctxL (Γ.map fun p => .Param p.1 (erase p.2))) e = true)

/-- Where the classes go by results, an expression of `LamWf` has the same results in environments of
values of one class. -/
theorem evalSame_of_lamWf {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hR : ByResults.on → ResultsOk O R.program) {Γ : List (Id × Ty)} {X : List Id} {e : Expr} {T : Ty}
    {gt : List Instance} (hgt : instances_ok R.program gt gt = true) (hc : lamClosedIn X [] e = true)
    (hT : tcE R.ctors R.sorts (instL gt) [] (ctxL (Γ.map fun p => .Param p.1 (erase p.2))) e =
      some (erase T))
    (hs : ByResults.on → sameB R.program (instL gt) (ctxL (Γ.map fun p => .Param p.1 (erase p.2))) e = true)
    (on : ByResults.on) :
    EvalSame O R.program (ctxL (Γ.map fun p => .Param p.1 (erase p.2))) e (erase T) :=
  evalSame_of_check on hO hTW ((hR on).adm _) (gtOk_of_instances_ok hgt) hc hT (hs on)

theorem lamWfB_spec {R : InputRead} {Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    (h : lamWfB R Γ e T = true) : LamWf R Γ e T := by
  simp only [lamWfB, Bool.and_eq_true] at h
  obtain ⟨⟨hc, hs⟩, h⟩ := h
  refine ⟨hc, _, lamGt_ok R e, ?_, fun on => (sameB_defs _ _).trans (by simpa [on] using hs)⟩
  split at h
  · next U hU => rw [hU, (ebeq_iff_r (erase_erase T)).mp h]
  · cases h

/-- The types that the body of the lambda `c` gives the variables `as` that it captures. -/
def Link.laCtx (L : Link) (R : InputRead) (c : Id) (as : List (Id × Id)) : List (Id × Ty) :=
  as.map fun p => (p.1, (L.laTy R c p.1).getD .IntegerType)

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
      lamWfB R (L.laCtx R c ((L.la.lookup c).getD [])) (.Lambda ps b) (.FunctionType Ts U)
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
    as.all (laCheck R r L c) &&
    decide (as.map Prod.fst).Nodup &&
    (L.ld.lookup c).isNone &&
    (L.fnT.lookup h).isNone &&
    match L.appTy R h with
    | some (.FunctionType Ts U) =>
      Inox.Lowered.tysEqB (erase_all (param_types ps)) (erase_all Ts) &&
      R.extOk (.FunctionType Ts U) &&
      lamWfB R (L.laCtx R c as) (.Lambda ps b) (.FunctionType Ts U)
    | _ => false

theorem lcCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {c : Id} {ps : List Param}
    {b : Expr} {h : Id} (hc : lcCheck R r L (c, ps, b, h) = true) :
    (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup c = some .IntegerType ∧ L.pre c = none ∧
    (L.wkeys R).lookup c = none ∧ L.appTy R c = none ∧ (∀ p ∈ L.υ, p.2 ≠ c) ∧
    (∀ m ∈ L.mg, m.h ≠ c ∧ m.c ≠ c) ∧ (∀ p ∈ L.cs, p.1 ≠ c) ∧ (∀ p ∈ L.φ, p.2 ≠ c) ∧
    (∀ e ∈ r.equations, (sigOf e).name ≠ c) ∧ (∀ s ∈ freeSigs r, s.name ≠ c) ∧
    L.lm.lookup c = none ∧ (∀ q ∈ L.fps, q.1 ≠ c) ∧
    (∀ p ∈ (L.la.lookup c).getD [], LaOk R r L c p) ∧
    (((L.la.lookup c).getD []).map Prod.fst).Nodup ∧
    L.ld.lookup c = none ∧
    L.fnT.lookup h = none ∧ ∃ Ts U, L.appTy R h = some (.FunctionType Ts U) ∧
      Inox.Lowered.tysEqB (erase_all (param_types ps)) (erase_all Ts) = true ∧
      R.extOk (.FunctionType Ts U) = true ∧
      LamWf R (L.laCtx R c ((L.la.lookup c).getD [])) (.Lambda ps b) (.FunctionType Ts U) := by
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
function of the query of that name is of arguments that the graph reads up to the equality of the
semantics (`qArg`) to an integer and neither applies function values nor says where applications fail, `c` names nothing else of the link, the variables that
the lambda captures are of the types of `laTy`, and the lambda is as in `lcCheck`, with the lets
of `ld` around it, which can be moved into it (`letsIn`). -/
def lfCheck (R : InputRead) (r : TermSteps) (L : Link) : Id × List Param × Expr × Id → Bool
  | (c, ps, b, h) =>
    let as := (L.la.lookup c).getD []
    let ds := (L.ld.lookup c).getD []
    (freeSigs r).all (fun s => s.name != c || !s.app && !s.fail && (s.ret matches .IntegerType) &&
      s.params.all (fun p => qArg (foDatas (dataOf r)) p.2) &&
      (foDatas (dataOf r)).all (foData (dataOf r) (foDatas (dataOf r)))) &&
    (L.appTy R c).isNone &&
    L.υ.all (·.2 != c) && L.mg.all (fun m => m.h != c && m.c != c) &&
    L.cs.all (·.1 != c) && L.φ.all (·.2 != c) && r.equations.all (fun e => (sigOf e).name != c) &&
    (L.lm.lookup c).isNone && (L.lc.lookup c).isNone && L.fps.all (·.1 != c) &&
    as.all (fun p => (L.laTy R c p.1).isSome) &&
    decide (as.map Prod.fst).Nodup &&
    letsIn ps ds &&
    (L.fnT.lookup h).isNone &&
    match L.appTy R h with
    | some (.FunctionType Ts U) =>
      Inox.Lowered.tysEqB (erase_all (param_types ps)) (erase_all Ts) &&
      R.extOk (.FunctionType Ts U) &&
      lamWfB R (L.laCtx R c as) (Inox.Lowered.letsE ds (.Lambda ps b)) (.FunctionType Ts U) &&
      lamWfB R (L.laCtx R c as) (.Lambda ps (Inox.Lowered.letsE ds b)) (.FunctionType Ts U)
    | _ => false

/-- A variable that the lambda `c` of the link captures: one that `capG` doesn't read as a function
value, or a function value of `laTy`. -/
def LaW (R : InputRead) (L : Link) (c : Id) (p : Id × Id) : Prop :=
  L.capG R c p.1 = none ∧ (L.laTy R c p.1).isSome = true ∨ ∃ g Ts U, L.capG R c p.1 = some g ∧
    L.appTy R g = some (.FunctionType Ts U) ∧ L.laTy R c p.1 = some (.FunctionType Ts U)

theorem laW_of_laOk {R : InputRead} {r : TermSteps} {L : Link} {c : Id} {p : Id × Id}
    (h : LaOk R r L c p) : LaW R L c p := by
  rcases h with ⟨hn, hl, -⟩ | ⟨g, Ts, U, -, hg, -, hA, hl, -⟩ | ⟨g, Ts, U, hg, hA, hl, -⟩
  · exact .inl ⟨hn, hl⟩
  · exact .inr ⟨g, Ts, U, hg, hA, hl⟩
  · exact .inr ⟨g, Ts, U, Link.capG_some hg, hA, hl⟩

/-- A variable that `laTy` gives a type is as `LaW` asks. -/
theorem laW_of_laTy {R : InputRead} {L : Link} {c : Id} {p : Id × Id} (h : (L.laTy R c p.1).isSome = true) :
    LaW R L c p := by
  cases hg : L.capG R c p.1 with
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
  (∀ p ∈ (L.la.lookup c).getD [], LaW R L c p) ∧
  (((L.la.lookup c).getD []).map Prod.fst).Nodup ∧
  letsIn ps ((L.ld.lookup c).getD []) = true ∧
  ∃ Ts U, L.appTy R h = some (.FunctionType Ts U) ∧
    LamWf R (L.laCtx R c ((L.la.lookup c).getD []))
      (Inox.Lowered.letsE ((L.ld.lookup c).getD []) (.Lambda ps b)) (.FunctionType Ts U) ∧
    LamWf R (L.laCtx R c ((L.la.lookup c).getD []))
      (.Lambda ps (Inox.Lowered.letsE ((L.ld.lookup c).getD []) b)) (.FunctionType Ts U)

theorem lamTOk_of_lm {R : InputRead} {r : TermSteps} {L : Link} {c : Id} {ps : List Param}
    {b : Expr} {h : Id} (hla : ∀ p ∈ (L.la.lookup c).getD [], LaOk R r L c p)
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
      (∀ p ∈ s.params, qArg (foDatas (dataOf r)) p.2 = true) ∧
      (foDatas (dataOf r)).all (foData (dataOf r) (foDatas (dataOf r))) = true) ∧
    L.appTy R c = none ∧ (∀ p ∈ L.υ, p.2 ≠ c) ∧
    (∀ m ∈ L.mg, m.h ≠ c ∧ m.c ≠ c) ∧ (∀ p ∈ L.cs, p.1 ≠ c) ∧ (∀ p ∈ L.φ, p.2 ≠ c) ∧
    (∀ e ∈ r.equations, (sigOf e).name ≠ c) ∧
    L.lm.lookup c = none ∧ L.lc.lookup c = none ∧ (∀ q ∈ L.fps, q.1 ≠ c) ∧
    (∀ p ∈ (L.la.lookup c).getD [], (L.laTy R c p.1).isSome = true) ∧
    (((L.la.lookup c).getD []).map Prod.fst).Nodup ∧
    letsIn ps ((L.ld.lookup c).getD []) = true ∧
    L.fnT.lookup h = none ∧ ∃ Ts U, L.appTy R h = some (.FunctionType Ts U) ∧
      Inox.Lowered.tysEqB (erase_all (param_types ps)) (erase_all Ts) = true ∧
      R.extOk (.FunctionType Ts U) = true ∧
      LamWf R (L.laCtx R c ((L.la.lookup c).getD []))
        (Inox.Lowered.letsE ((L.ld.lookup c).getD []) (.Lambda ps b)) (.FunctionType Ts U) ∧
      LamWf R (L.laCtx R c ((L.la.lookup c).getD []))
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
    | some (.FunctionType Ts U) => lamWfB R (L.laCtx R c as) (.Lambda ps b) (.FunctionType Ts U)
    | _ => false

theorem lrCheck_spec {R : InputRead} {L : Link} {c h : Id} {ps ps0 : List Param} {b b0 : Expr}
    (hc : lrCheck R L (c, ps, b) = true)
    (hl : (L.lm.lookup c <|> (L.lc.lookup c <|> L.lf.lookup c)) = some (ps0, b0, h)) :
    L.ld.lookup c = none ∧ lamClosedIn (((L.la.lookup c).getD []).map Prod.fst) ps b = true ∧
      Inox.Alpha.lamAlpha ps b ps0 b0 = true ∧
      ∃ Ts U, L.appTy R h = some (.FunctionType Ts U) ∧
        LamWf R (L.laCtx R c ((L.la.lookup c).getD [])) (.Lambda ps b) (.FunctionType Ts U) := by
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

/-- The lambdas that the link names by constants (`Link.lm`, `Link.lc`), those that the certificate
lifts to functions of the query (`Link.lf`) and those up to the names of their variables
(`Link.lr`) are lambdas of the input, and the query has no orders of function values. -/
def fnTCheck (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  (L.lm.all (lamCheck R L) && L.lc.all (lcCheck R r L)) &&
    (r.fns.ords.isEmpty && (L.lf.all (lfCheck R r L) && L.lr.all (lrCheck R L)))

section Refs
variable (R : InputRead) (r : TermSteps) (L : Link) (bs : List Binding)
  (u : List (Id × List Id × Id × Expr)) (f : List Id)

/-! What a link assumes of the results of calls (`Link.ur`, `Link.rf`) and the solution that it
carries (`Link.inBs`) don't matter for the checks of its lambdas. -/

theorem laTy_refs : ({ L with ur := u, rf := f } : Link).laTy R = L.laTy R := by
  have h : ({ L with ur := u, rf := f } : Link).capTy R = L.capTy R := by
    funext T; simp only [Link.capTy, argN_refs]; rfl
  funext c x; unfold Link.laTy; simp only [h]; rfl

theorem laCheck_refs : laCheck R r { L with ur := u, rf := f } = laCheck R r L := by
  funext c p; unfold laCheck; simp only [laTy_refs]; rfl

theorem lamCheck_inBs : lamCheck R (L.withInBs bs) = lamCheck R L := by
  funext p; unfold lamCheck; simp only [Link.laCtx, laTy_inBs]; rfl

theorem lamCheck_refs : lamCheck R { L with ur := u, rf := f } = lamCheck R L := by
  funext p; unfold lamCheck; simp only [Link.laCtx, laTy_refs]; rfl

theorem lcCheck_inBs : lcCheck R r (L.withInBs bs) = lcCheck R r L := by
  funext p; unfold lcCheck; simp only [Link.laCtx, laTy_inBs, laCheck_inBs, wkeys_inBs]; rfl

theorem lcCheck_refs : lcCheck R r { L with ur := u, rf := f } = lcCheck R r L := by
  funext p; unfold lcCheck; simp only [Link.laCtx, laTy_refs, laCheck_refs]; rfl

theorem lfCheck_inBs : lfCheck R r (L.withInBs bs) = lfCheck R r L := by
  funext p; unfold lfCheck; simp only [Link.laCtx, laTy_inBs]; rfl

theorem lfCheck_refs : lfCheck R r { L with ur := u, rf := f } = lfCheck R r L := by
  funext p; unfold lfCheck; simp only [Link.laCtx, laTy_refs]; rfl

theorem lrCheck_inBs : lrCheck R (L.withInBs bs) = lrCheck R L := by
  funext p; unfold lrCheck; simp only [Link.laCtx, laTy_inBs]; rfl

theorem lrCheck_refs : lrCheck R { L with ur := u, rf := f } = lrCheck R L := by
  funext p; unfold lrCheck; simp only [Link.laCtx, laTy_refs]; rfl

end Refs

/-- The types of the graphs that the link applies typed function variables through (`fnT`): the
graph `h` gives values of type `B` when it is the graph of the applications of a function
variable whose results the query has as values of `B` (`Link.fitsAt`). The typing of function values that the
link theorem picks (`mkTyping`) types the closures that call these graphs. -/
def linkHs (R : InputRead) (r : TermSteps) (L : Link) (_As : List Ty) (B : Ty) (h : Id) : Prop :=
  ∃ Ts U, L.appTy R h = some (.FunctionType Ts U) ∧ L.fitsAt R r h B U = true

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
    (hDs : DataHasV cd K R.ctors R.sorts D τ τs M ds) (hLs : LowHasV cd K R.ctors R.sorts D τ τs M ds)
    (hU : resOk D M τ τs ds fo U T' = true) (vs : List Value) (v : Value)
    {W : List Value → List Value → Prop}
    (h : appFun cd O R K C CT τ τs M ds fg cg H W Ts U vs = .Ok v) : HasV D v T' := by
  unfold appFun at h
  split at h
  · split at h
    · next hh =>
      cases h
      obtain ⟨_, _, _, _, _, hr, -⟩ := hh.choose_spec
      exact resOk_lower hM hF hDs hLs hU hr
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
      simp [lowerR, Insts.lowOf, lowerD, canonD, lowC, lowerIn, wrapTy, lowerT]
    · cases h
  · cases h

/-- `appFun_ok`, with the arguments of the types of the parameters as `ArgT` asks: function
values among them are of their types as Inox types them. -/
theorem appFun_okA {O : Oracle} {R : InputRead} {K : CMap}
    {C : Codes} {τ τs : List (Id × Id)} {μ : List (Ty × Id)} {Ts : List Ty} {U : Ty} {j : Int}
    {xs' : List Value} {v : Value}
    {W : List Value → List Value → Prop}
    (h : appFun cd O R K C CT τ τs μ ds fg cg H W Ts U (.IntV j :: xs') = .Ok v) :
    ∃ w r xs, TypedCodeAt O R.program cd CT.df (.FunctionType Ts U) w j ∧ (∃ xs'', canonDs xs'' = canonDs xs' ∧ VKs K C (Ts.map (paramKind τ ds fg cg)) xs xs'' CT) ∧
      List.Forall₂ (ArgT O R H) xs Ts ∧
      (∃ n, apply O R.program true n w xs = .Ok r) ∧ OfTy R.ctors R.sorts U r ∧
      v = lowerR R.ctors R.sorts cd K τ τs μ ds U r ∧
      List.Forall₂ (fun x T => SelfT O R.program (erase T) x) xs Ts ∧ W xs xs' := by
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
    {xs xs' : List Value} {n : Int} {r : Value} (hw : TypedCodeAt O R.program cd CT.df (.FunctionType Ts U) w j)
    (hdet : ∀ w0 xs0 n0 r0, TypedCodeOf O R.program cd (.FunctionType Ts U) w0 j →
      (∃ xs'', canonDs xs'' = canonDs xs' ∧ VKs K C (Ts.map (paramKind τ ds fg cg)) xs0 xs'' CT) →
      List.Forall₂ (ArgT O R H) xs0 Ts →
      apply O R.program true n0 w0 xs0 = .Ok r0 →
        lowerR R.ctors R.sorts cd K τ τs μ ds U r0 = lowerR R.ctors R.sorts cd K τ τs μ ds U r)
    (hvr : VKs K C (Ts.map (paramKind τ ds fg cg)) xs xs' CT)
    (hxs : List.Forall₂ (ArgT O R H) xs Ts)
    (hxsS : List.Forall₂ (fun x T => SelfT O R.program (erase T) x) xs Ts)
    {W : List Value → List Value → Prop} (hW : W xs xs')
    (ha : apply O R.program true n w xs = .Ok r) (hr : OfTy R.ctors R.sorts U r) :
    appFun cd O R K C CT τ τs μ ds fg cg H W Ts U (.IntV j :: xs') = .Ok (lowerR R.ctors R.sorts cd K τ τs μ ds U r) := by
  have h : ∃ r, ∃ xs, (∃ xs'', canonDs xs'' = canonDs xs' ∧ VKs K C (Ts.map (paramKind τ ds fg cg)) xs xs'' CT) ∧
      List.Forall₂ (ArgT O R H) xs Ts ∧
      List.Forall₂ (fun x T => SelfT O R.program (erase T) x) xs Ts ∧
      (∃ w n, TypedCodeAt O R.program cd CT.df (.FunctionType Ts U) w j ∧ apply O R.program true n w xs = .Ok r) ∧ OfTy R.ctors R.sorts U r ∧ W xs xs' :=
    ⟨r, xs, ⟨xs', rfl, hvr⟩, hxs, hxsS, ⟨w, n, hw, ha⟩, hr, hW⟩
  simp only [appFun]
  rw [dite_eq_left_of_eq_true (eq_true h)]
  obtain ⟨xs0, hvr0, hxs0, -, ⟨w0, m, hb0, hm⟩, _⟩ := h.choose_spec
  rw [hdet w0 xs0 m _ hb0.typed hvr0 hxs0 hm]

theorem mkClo_inj {h : Id} {ps ps' : List Param} {j j' : Int} (he : mkClo h ps j = mkClo h ps' j') :
    j = j' := by
  simp only [mkClo, Value.ClosureV.injEq, Expr.FunctionInvocation.injEq, List.cons.injEq,
    Expr.IntegerLiteral.injEq] at he
  exact he.2.1.2.2.1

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
    (tu : CVal O R.program (erase (L.dTy R h)) u) (tw : CVal O R.program (erase (L.dTy R h)) w) :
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
    {C : Codes} {CT CT' : DCodes} (hrp : C.Plain)
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true)
    {T : Ty} (hT : L.argP R T = true) {x y a b : Value} (hx : OfTy R.ctors R.sorts T x)
    (hy : OfTy R.ctors R.sorts T y)
    (h1 : VK (L.sig R).cmap C (argK L.τ (L.ds R) (L.cg R) T) x a CT)
    (h2 : VK (L.sig R).cmap C (argK L.τ (L.ds R) (L.cg R) T) y b CT')
    (hc : canonD a = canonD b) (sx : ByResults.on → PerS O R.program (erase T) x x)
    (sy : ByResults.on → PerS O R.program (erase T) y y) : CSame O R.program (erase T) x y := by
  rw [argL_argK hT] at h1 h2
  have hR : RichIn (L.ds R) (pCs R.program) (pSs R.program) (L.sig R).cmap.kinds (L.foE R) R.fo :=
    richIn_link L R fun _ h => h
  exact argL_csame (P := R.program) (dsIn_link L R) hrp hR
    (fun i h => Bool.or_eq_true_iff.mpr (.inl h)) hK (foCtors_link hS) hS (fun _ h => h) hT hx hy h1 h2 hc sx sy

/-- Function values at a kind of a dispatcher that are lowered at the codes of the link to
values of the same normal form are of one class. -/
theorem fn_csame {cd : Ty → Value → Int} (hC : ClassCodes O R.program cd) {K : CMap} {k : LK} {g : Id}
    (hk : k = .code g ∨ ∃ n, k = .fn g n) {x y a b : Value} (ha : VK K (codesT O R.program cd) k x a (linkCT O cd R L))
    (hb : VK K (codesT O R.program cd) k y b (linkCT O cd R L)) (hc : canonD a = canonD b) (hx : ∃ ps b e, x = .ClosureV ps b e)
    (hy : ∃ ps b e, y = .ClosureV ps b e) (tx : CVal O R.program (erase (L.dTy R g)) x)
    (ty : CVal O R.program (erase (L.dTy R g)) y) :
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
    {k : LK} {U : Ty} (hk : L.classOk R k U = true) {x y a b : Value} (hx : CVal O R.program U x)
    (hy : CVal O R.program U y) (ha : VK (L.sig R).cmap (codesT O R.program cd) k x a (linkCT O cd R L))
    (hb : VK (L.sig R).cmap (codesT O R.program cd) k y b (linkCT O cd R L)) (hc : canonD a = canonD b) :
    CSame O R.program U x y := by
  refine ck_csame (fun _ _ _ => instAt_ok) codesT_plain hK (link_kindsFn L R) (foCtors_link hS)
    (fun {k Ts U x y a b} hf tx ty h1 h2 hc => ?_) _ (Nat.lt_succ_self _) hk hx hy ha hb hc
  have hclo : ∀ {v : Value}, CVal O R.program (.FunctionType Ts U) v → ∃ ps b e, v = .ClosureV ps b e :=
    fun hv => by
      cases hv.1 with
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
    ∀ {T : Ty}, L.argN R T = true → ∀ {x y a b : Value}, OfTy R.ctors R.sorts T x ∧ CVal O R.program (erase T) x →
      OfTy R.ctors R.sorts T y ∧ CVal O R.program (erase T) y →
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
  | .PiType qs B, hT, x, y, a, b, hx, hy, h1, h2, hc => by
    simp only [Link.argN, Option.isSome_iff_exists] at hT
    obtain ⟨g, hg⟩ := hT
    simp only [argK, hg] at h1 h2
    obtain ⟨Ts', U', hT', he, -⟩ := fnTyGraph_cg hg
    have hdT : erase (L.dTy R g) = erase (.PiType qs B) := by simp [Link.dTy, hT', he]
    have hclo : ∀ {v : Value}, OfTy R.ctors R.sorts (.PiType qs B) v →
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
      obtain ⟨_, he, tx⟩ := val_tuple hx'
      cases he
      obtain ⟨_, he, ty⟩ := val_tuple hy'
      cases he
      cases a <;> simp only [VK] at h1
      cases b <;> simp only [VK] at h2
      simp only [canonD, Value.TupleV.injEq] at hc
      exact csame_tuple (argNs_csame hK hC hS hT (forall_of_ofTys hx) tx (forall_of_ofTys hy) ty
        h1 h2 hc)
  | .SetType E, hT, x, y, a, b, hx, hy, h1, h2, hc => by
    simp only [Link.argN, Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none] at hT
    rcases hT with hT | ⟨⟨he, -⟩, hk⟩
    · exact argP_csame hK codesT_plain hS hT hx.1 hy.1 h1 h2 hc hx.2.2 hy.2.2
    simp only [argK, he, Option.getD_none] at h1 h2
    simp only [erase] at hx hy ⊢
    exact classOk_csame hK hC hS (by simp only [Link.classOk, ck, Bool.or_eq_true]; exact .inl hk)
      hx.2 hy.2 h1 h2 hc
  | .MapType A B, hT, x, y, a, b, hx, hy, h1, h2, hc => by
    simp only [Link.argN, Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none] at hT
    rcases hT with hT | ⟨⟨⟨⟨he, ha⟩, hkt⟩, -⟩, hk⟩
    · exact argP_csame hK codesT_plain hS hT hx.1 hy.1 h1 h2 hc hx.2.2 hy.2.2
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
    · exact argP_csame hK codesT_plain hS hT hx.1 hy.1 h1 h2 hc hx.2.2 hy.2.2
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
  | .SigmaType _ _, hT, x, y, a, b, hx, hy, h1, h2, hc => by
    simp only [Link.argN] at hT
    exact argP_csame hK codesT_plain hS hT hx.1 hy.1 h1 h2 hc hx.2.2 hy.2.2
/-- `argN_csame` position by position. -/
theorem argNs_csame
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' →
      (L.sig R).cmap d tps' = some c' → c = d)
    {cd : Ty → Value → Int} (hC : ClassCodes O R.program cd)
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true) :
    ∀ {Ts : List Ty}, L.argNs R Ts = true → ∀ {xs ys as bs : List Value},
      List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) xs Ts → CVals O R.program (erase_all Ts) xs →
      List.Forall₂ (fun x T => OfTy R.ctors R.sorts T x) ys Ts → CVals O R.program (erase_all Ts) ys →
      VKs (L.sig R).cmap (codesT O R.program cd) (argKs L.τ (L.ds R) (L.cg R) Ts) xs as (linkCT O cd R L) →
      VKs (L.sig R).cmap (codesT O R.program cd) (argKs L.τ (L.ds R) (L.cg R) Ts) ys bs (linkCT O cd R L) →
      canonDs as = canonDs bs → RelTs (CSame O R.program) (erase_all Ts) xs ys
  | [], _, _, _, _, _, .nil, _, .nil, _, _, _, _ => by simp only [erase_all]; trivial
  | T :: Ts, hT, x :: xs, y :: ys, as, bs, .cons hx hxs, tx, .cons hy hys, ty, h1, h2, hc => by
    simp only [Link.argNs, Bool.and_eq_true] at hT
    simp only [erase_all] at tx ty ⊢
    simp only [argKs] at h1 h2
    obtain ⟨tx, txs⟩ := vals_cons tx
    obtain ⟨ty, tys⟩ := vals_cons ty
    cases as <;> simp only [VKs] at h1
    cases bs <;> simp only [VKs] at h2
    simp only [canonDs, List.cons.injEq] at hc
    exact ⟨argN_csame hK hC hS hT.1 ⟨hx, tx⟩ ⟨hy, ty⟩ h1.1 h2.1 hc.1,
      argNs_csame hK hC hS hT.2 hxs txs hys tys h1.2 h2.2 hc.2⟩
end
end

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
      List.Forall₂ (ArgT O R H) xs0 Ts →
      (∀ T ∈ Ts, (∃ h, isArrow T = true ∧
          (paramKind L.τ (L.ds R) fg (L.cg R) T = .code h ∨ ∃ n, paramKind L.τ (L.ds R) fg (L.cg R) T = .fn h n) ∧
          erase (L.dTy R h) = erase T) ∨ L.argC R T = true) →
      List.Forall₂ (fun v T => CVal O R.program (erase T) v) xs Ts →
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
      rcases hT T List.mem_cons_self with ⟨g, har, hk, hdT⟩ | ha
      · exact .symm (hdT ▸ fn_csame hC hk h1.1 h2.1 hse.1.symm (closure_of_arrow har h)
          (closure_of_arrow har h0.1.1) (by rw [hdT]; exact hs) (by rw [hdT]; exact ⟨h0.1.2, h0.2.2⟩))
      · simp only [Link.argC, Bool.and_eq_true, Bool.not_eq_true'] at ha
        rw [paramKind_argK ha.1] at h1 h2
        exact .symm (argN_csame hK hC hS ha.2 ⟨h, hs⟩ ⟨h0.1.1, h0.1.2, h0.2.2⟩ h1.1 h2.1 hse.1.symm)

theorem appGraph_ty {O : Oracle} {R : InputRead} {L : Link} {D : List Data} (hD : DataOk D)
    (hF : FoData D)
    {C : Codes} {s : Sig} {Ts Ts' : List Ty} {U : Ty} {SD : List Id}
    (hT : L.appTy R s.name = some (.FunctionType Ts U)) (hSD : SD.all (foData D SD) = true)
    (hp : s.params.map Prod.snd = .IntegerType :: Ts') (hTs' : ∀ T ∈ Ts', qArg SD T = true)
    (hM : dataMapOk R.ctors R.sorts (L.sig R).ctors D L.μ = true)
    (hrm : richMapOk R.ctors R.sorts (L.sig R).ctors D L.τ L.τs L.μ L.kd = true)
    (hrf : richMapOk R.ctors R.sorts (L.sig R).ctors D L.τ L.τs L.μ L.kf = true)
    (hr : resOk D L.μ L.τ L.τs (L.ds R) R.fo U s.ret = true ∨
      (∃ Ts1 U1, U = .FunctionType Ts1 U1) ∧ s.ret = .IntegerType ∧ fnRes L.fg U = none) :
    GraphTy (appGraph cd O R L C D) D s := by
  refine ⟨appFun cd O R (L.sig R).cmap C (linkCT O cd R L) L.τ L.τs L.μ (L.ds R) L.fg (L.cg R) (L.argTyped R) (L.argsW cd O R C Ts) Ts U,
    appGraph_app hT (hr.elim fnRes_resOk (·.2.2)), fun vs v hvs hv => ⟨?_, ?_⟩⟩
  · rcases hr with hr | ⟨⟨Ts1, U1, rfl⟩, hsr, -⟩
    · exact appFun_ty hM hF (dataHasV_link hM hF hrm) (lowHasV_link hF hrf) hr vs v hv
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
    (hw : TypedCodeAt O R.program cd CT.df (.FunctionType Ts U) w j)
    (hargs : ∀ xs0, (∃ xs'', canonDs xs'' = canonDs xs' ∧
        VKs K (codesT O R.program cd) (Ts.map (paramKind τ ds fg cg)) xs0 xs'' CT) →
      List.Forall₂ (ArgT O R H) xs0 Ts → RelTs (CSame O R.program) (erase_all Ts) xs0 xs)
    (hvr : VKs K (codesT O R.program cd) (Ts.map (paramKind τ ds fg cg)) xs xs' CT)
    (hxs : List.Forall₂ (ArgT O R H) xs Ts)
    (hxsS : List.Forall₂ (fun x T => SelfT O R.program (erase T) x) xs Ts)
    {W : List Value → List Value → Prop} (hW : W xs xs')
    (ha : apply O R.program true n w xs = .Ok r) (hr : OfTy R.ctors R.sorts U r)
    (hres : ∀ r0, CSame O R.program (erase U) r0 r →
      lowerR R.ctors R.sorts cd K τ τs μ ds U r0 = lowerR R.ctors R.sorts cd K τ τs μ ds U r) :
    appFun cd O R K (codesT O R.program cd) CT τ τs μ ds fg cg H W Ts U (.IntV j :: xs') =
      .Ok (lowerR R.ctors R.sorts cd K τ τs μ ds U r) :=
  appFun_appL hw (fun w0 xs0 n0 r0 hb0 hvr0 hxs0 hm => by
    have hfs := hb0.csame hC.1 hw.typed
    simp only [erase] at hfs
    obtain ⟨m, b, hb, hab⟩ := csame_apply hO hTW hfs (hargs xs0 hvr0 hxs0) hm
    have := Inox.Bridge.apply_ok_unique hO hb ha
    subst this
    exact hres _ hab) hvr hxs hxsS hW ha hr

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
      (foDatas (dataOf r)).all (foData (dataOf r) (foDatas (dataOf r))) = true ∧
      ((∃ s ∈ freeSigs r, s.name = g ∧
        (L.resCode g = none → resOk (dataOf r) L.μ L.τ L.τs (L.ds R) R.fo U s.ret = true) ∧
        (∀ g0, L.resCode g = some g0 → s.ret = .IntegerType ∧
          (∃ Ts1 U1, U = .FunctionType Ts1 U1) ∧ fnRes L.fg U = none ∧ L.appTy R g0 = some U) ∧
        ∃ Ts', s.params.map Prod.snd = .IntegerType :: Ts' ∧
          ∀ T ∈ Ts', qArg (foDatas (dataOf r)) T = true) ∨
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
          refine .inl ⟨s, hs', hn, fun h0 => ?_, fun g0 h0 => ?_,
            Ts', hps, fun T hT => List.all_eq_true.mp hp T hT⟩
          · rcases resTo_spec hr with ⟨-, h⟩ | ⟨g0, _, _, hc, -⟩
            · exact h
            · rw [h0] at hc; cases hc
          · rcases resTo_spec hr with ⟨hc, -⟩ | ⟨g1, Ts1, U1, hc, hU, hI, hf, ha⟩
            · rw [h0] at hc; cases hc
            · rw [h0] at hc; cases hc
              exact ⟨hI, ⟨Ts1, U1, hU⟩, hf, ha⟩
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
      (foDatas (dataOf r)).all (foData (dataOf r) (foDatas (dataOf r))) = true ∧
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
        (foDatas (dataOf r)).all (foData (dataOf r) (foDatas (dataOf r))) = true ∧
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
      (foDatas (dataOf r)).all (foData (dataOf r) (foDatas (dataOf r))) = true ∧
      ∃ s ∈ freeSigs r, s.name = g ∧ L.resTo R r g U s.ret = true ∧ ∃ Ts',
        s.params.map Prod.snd = .IntegerType :: Ts' ∧
          ∀ T ∈ Ts', qArg (foDatas (dataOf r)) T = true := by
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
        R.fnOk (tyAt (tps.zip ((L.θs.lookup f).getD [])) T) = true) ∧
      R.vars.lookup f = none ∧
      (L.ψ.lookup f).isSome ∧
      (∀ e ∈ r.equations, (sigOf e).name ≠ c) ∧ (∀ p ∈ L.φ, p.2 ≠ c) ∧
      (∀ p ∈ L.ψ, p.2 ≠ c) ∧ ((∀ p ∈ L.ψr, p.2 ≠ c) ∧ ∀ p ∈ L.gt, p.1 ≠ c) ∧
      ∃ s ∈ freeSigs r, s.name = c ∧ s.params = [] ∧ s.ret = .IntegerType := by
  unfold unintsCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1.1, fun f c hm => ?_⟩
  have h2 := h.2 _ hm
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true,
    Option.any_eq_true, beq_iff_eq, List.isEmpty_iff] at h2
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f', tps, T⟩, hfd, htps, htot⟩, hv⟩, hψ⟩, he⟩, hφ⟩, hψ'⟩, hψr⟩, hgt⟩, s, hs,
    ⟨hn, hp⟩, hr⟩ := h2
  refine ⟨⟨f', tps, T, hfd, fun h0 => by simpa [h0] using htps,
    fun θ h0 => by simpa [h0, and_assoc] using htps, htot⟩,
    Option.isNone_iff_eq_none.mp hv, hψ,
    fun e he' => he _ (List.mem_map_of_mem he'), hφ, hψ', ⟨hψr, hgt⟩, s, hs, hn, hp,
    ?_⟩
  revert hr; cases s.ret <;> simp

/-- What `guardSortsOk` checks of the parameters of an uninterpreted function of refined results. -/
theorem guardSortsOk_spec {R : InputRead} {r : TermSteps} {L : Link} (h : unintsCheck R r L = true)
    (ht : R.total = false) {f f' : Id} {tps : List Id} {ps : List Param} {U : Ty}
    {x : List Id × Id × Expr} (hf : L.ur.lookup f = some x)
    (hfd : R.unintTys.find? (·.1 == f) = some (f', tps, .PiType ps U)) :
    (plainDatas (dataOf r)).all (plainData (dataOf r) (plainDatas (dataOf r))) = true ∧
      ∀ T ∈ param_types ps, ((((L.freePar R T = true ∨ L.fnPar R T = true) ∨
        collTy R.funs R.ctors R.sorts T = true) ∨ L.decDeep R T = true) ∨
          ∃ A, parSort (dataOf r) (plainDatas (dataOf r)) L.μ L.τ T = some A) ∧
        deepParOk R r L T = true := by
  unfold unintsCheck at h
  simp only [Bool.and_eq_true] at h
  have hg := h.1.2
  unfold guardSortsOk at hg
  simp only [ht, Bool.false_or, Bool.and_eq_true] at hg
  have h2 := List.all_eq_true.mp hg.2 _ (Inox.Lowered.mem_of_lookup hf)
  simp only [hfd, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Option.isSome_iff_exists] at h2
  exact ⟨hg.1, fun T hT => (h2 T hT).symm⟩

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

/-- The functions that constant maps are lowered to calls of evaluate to the constant map of their
argument. -/
theorem constOk_link {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {C : Codes}
    {P : Program} (hc : ∀ c ∈ L.cs, constCheck R r L c = true) {g : Id}
    (h : L.cs.any (·.1 == g) = true) :
    Inox.Lowered.ConstOk (appGraph cd O R L C D) O P g := by
  obtain ⟨c0, hc0⟩ : ∃ c0, L.cs.find? (·.1 == g) = some c0 := by
    rcases h' : L.cs.find? (·.1 == g) with _ | c0
    · obtain ⟨c, hc, he⟩ := List.any_eq_true.mp h
      exact absurd he (by simpa using List.find?_eq_none.mp h' _ hc)
    · exact ⟨c0, h'⟩
  have he0 : c0.1 = g := by simpa using List.find?_some hc0
  obtain ⟨-, -, hT, hυc, hmc, -, -⟩ := constCheck_spec (g := c0.1) (K := c0.2.1)
    (V := c0.2.2) (hc _ (List.mem_of_find?_eq_some hc0))
  rw [he0] at hT hυc hmc
  exact Inox.Lowered.constOk_graph (const_graph hc0 hT hυc hmc)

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
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, -⟩, hT⟩, hυ⟩, hmg⟩, hcs⟩, hfps⟩, hlm⟩, hlc⟩, hlf⟩, hφ⟩, he⟩, -⟩ := hc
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

/-- The parameter of a typing symbol that says of what type the lowerings that it holds of are
(`Link.symTy`) is of that type. -/
theorem tysCheck_symTy {R : InputRead} {r : TermSteps} {L : Link} {g : Id} {k : LK} {T A : Ty}
    (hc : tysCheck R r L (g, k, T) = true) (hA : L.symTy R T = some A) :
    ∀ s ∈ freeSigs r, s.name = g → s.params.map Prod.snd = [A] := by
  intro s hs hn
  unfold tysCheck at hc
  have h := (Bool.and_eq_true_iff.mp hc).2
  simp only [hA, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  exact Inox.Lowered.tysEqB_eq ((h s hs).resolve_left fun h => h hn)

/-- The parameter sort of a typing symbol of `symSortOk` lowers its type, at a plain kind, or is the
integers of the codes of the values of a type of functions, or is the sort of a type of elements
(`elemSym`), or of tuples of primitive values, or a wrapper's, or one without refined fields
(`plainSym`). -/
theorem symSortOk_field {R : InputRead} {r : TermSteps} {L : Link} {g : Id} {k : LK} {T : Ty}
    (hc : symSortOk R r L (g, k, T) = true) {s} (hs : s ∈ freeSigs r) (hn : s.name = g) :
    ∃ A, s.params.map Prod.snd = [A] ∧
      (k.plain = true ∧ (fieldTyOk L.μ T A = true ∨ A = .IntegerType) ∨
        ekIs L.τ (L.ds R) T k = true ∧ elemSym R r L T A = true ∨
        tupSym (dataOf r) T A = true ∨ wrapSymOk R r L k A = true ∨
        plainSym R r L T A = true) := by
  simp only [symSortOk, List.all_eq_true] at hc
  have h := hc s hs
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with h | hm
  · exact absurd hn h
  · revert hm
    match s.params.map Prod.snd with
    | [A] =>
      intro hm
      refine ⟨A, rfl, ?_⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hm
      rcases hm with (((⟨hk, hm | ⟨-, hm⟩⟩ | hm) | ⟨-, hm⟩) | hm) | ⟨-, hm | hm⟩
      · exact .inl ⟨hk, .inl hm⟩
      · exact .inl ⟨hk, .inr (by cases A <;> simp_all)⟩
      · exact .inr (.inl hm)
      · exact .inr (.inr (.inl hm))
      · exact .inr (.inr (.inr (.inl hm)))
      · exact .inr (.inr (.inr (.inr hm)))
      · exact .inr (.inr (.inl hm))
    | [] => simp
    | _ :: _ :: _ => simp

/-- The sort of the parameter of a typing symbol of a type of tuples that the check accepts, at a
plain kind. -/
theorem tysCheck_tup {R : InputRead} {r : TermSteps} {L : Link} {g : Id} {k k' : LK} {T T' : Ty}
    (hc : tysCheck R r L (g, k, T) = true) (hpl : k.plain = true)
    (ht : guardedTup T = some (T', k')) : tupSym (dataOf r) T T' = true := by
  unfold tysCheck at hc
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hc
  obtain ⟨s, hs, hn⟩ := hc.1.1.1.1.1.1.1.1.1.1.1.2
  have h := hc.1.1.1.1.1.1.1.1.1.1.1.1 s hs
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, hpl, ht, Bool.not_true,
    Option.isNone_some, Bool.false_eq_true, false_or] at h
  rcases h with h | ⟨-, hm⟩
  · exact absurd hn h
  · revert hm
    match s.params.map Prod.snd with
    | [A] =>
      intro hm
      obtain ⟨_, hg, -⟩ := tupSym_spec hm
      cases hg.symm.trans ht
      exact hm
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
      some (typingGB (L.mngC O cd R g) D O R.program (L.sig R).cmap (L.fnCodes O cd R C T) (.Env [] []) k T) :=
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
    ∃ opn env k T, (g, k, T) ∈ L.tysAll ∧ (∀ A, opn.ty = some A → L.symTy R T = some A) ∧
      appGraph cd O R L C D g = some (typingGB opn D O R.program (L.sig R).cmap
        (L.fnCodes O cd R C T) env k T) := by
  cases h0 : L.tys.find? (·.1 == g) with
  | some t =>
    obtain ⟨g0, k, T⟩ := t
    have hm := List.mem_append_left (L.tysD.map fun t => (t.1, t.2.1, t.2.2.1))
      (List.mem_of_find?_eq_some h0)
    have he : g0 = g := by simpa using List.find?_some h0
    subst he
    obtain ⟨-, hT, hυ, hmg, hcs, hfp, hl, hlc, hlf, -, -⟩ := tysCheck_spec (htys _ hm)
    exact ⟨L.mngC O cd R g0, _, k, T, hm, fun _ h => mng_ty h0 h, typing_graph h0 hT hυ hmg hcs hfp hl hlc hlf⟩
  | none =>
    cases h1 : L.tysD.find? (·.1 == g) with
    | some t =>
      obtain ⟨g0, k, T, δ⟩ := t
      have he : g0 = g := by simpa using List.find?_some h1
      subst he
      exact ⟨⟨true, none, .all⟩, _, k, T, List.mem_append_right _
        (List.mem_map.mpr ⟨_, List.mem_of_find?_eq_some h1, rfl⟩), (fun _ h => by cases h),
        (typingD_graph htys h0 h1).trans (congrArg some typingGB_open.symm)⟩
    | none =>
      obtain ⟨t, ht, he⟩ := hg
      rcases List.mem_append.mp ht with ht | ht
      · exact absurd he (by simpa using List.find?_eq_none.mp h0 _ ht)
      · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
        exact absurd he (by simpa using List.find?_eq_none.mp h1 _ ht')

/-- The functions that the graph always answers (`Link.total`) never get stuck. -/
theorem answersNS_of_total {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {C : Codes}
    (hcs : ∀ c ∈ L.cs, constCheck R r L c = true) (htys : ∀ t ∈ L.tysAll, tysCheck R r L t = true)
    (hnd : ((freeSigs r).map Sig.name).Nodup) {s : Sig} (hs : s ∈ freeSigs r)
    (h : L.total s.name = true) : AnswersNS (appGraph cd O R L C D) D s := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · obtain ⟨c0, hc0⟩ : ∃ c, L.cs.find? (·.1 == s.name) = some c := by
      rcases h' : L.cs.find? (·.1 == s.name) with _ | c0
      · obtain ⟨c, hc, he⟩ := List.any_eq_true.mp h
        exact absurd he (by simpa using List.find?_eq_none.mp h' _ hc)
      · exact ⟨c0, h'⟩
    have he0 : c0.1 = s.name := by simpa using List.find?_some hc0
    obtain ⟨g0, K, V⟩ := c0
    obtain ⟨⟨s', hs', hsn, hsp, -⟩, -, hT, hυ, hm, -, -⟩ :=
      constCheck_spec (hcs _ (List.mem_of_find?_eq_some hc0))
    obtain rfl : s = s' := eq_of_nodup_map hnd hs hs' (he0.symm.trans hsn.symm)
    simp only at he0
    subst he0
    refine ⟨_, const_graph hc0 hT hυ hm, fun vs hvs => ?_⟩
    rw [hsp] at hvs
    match vs, hvs with
    | [_], .cons _ .nil => simp [Inox.Lowered.constG]
  · obtain ⟨c, hc, he⟩ := List.any_eq_true.mp h
    obtain ⟨_, env, k, T, hm0, -, hG⟩ := typingAll_graph (cd := cd) (O := O) (C := C)
      (D := D) htys ⟨c, hc, by simpa using he⟩
    obtain ⟨A, hA, -⟩ := (tysCheck_spec (htys _ hm0)).1 s hs rfl
    refine ⟨_, hG, fun vs hvs => ?_⟩
    rw [hA] at hvs
    match vs, hvs with
    | [_], .cons _ .nil => simp [typingGB]

/-- The graph of a link whose typing symbols `tysCheck` accepts interprets them by `typingGB`. -/
theorem tysGraph_appGraph {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {C : Codes}
    (htys : ∀ t ∈ L.tys, tysCheck R r L t = true) :
    Inox.Rules.TysGraph (L.mngC O cd R) (appGraph cd O R L C D) D O R.program (L.sig R).cmap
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
      generalize hV : (if (!R.total || totalFnTy T) = true then erase T else T) = V at he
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
          obtain ⟨ps0, b0, hmi0⟩ := hit.2.1 f' _ hfm
          obtain ⟨i0, hl⟩ := lookup_interpretation_some hmi0
          obtain ⟨hmi, ps', b', rfl⟩ := lookup_interpretation_mem hl
          have hty : R.unintTy f' = T := by simp [InputRead.unintTy, hfd]
          have hw : interpAt R f' [] = interpClosure T ps' b' := by
            rw [interpAt_nil]; simp only [interpOf, hl, hty]
          have hit2 := (hit.2.2 f' [] T hfm [] ps' b' hmi rfl).2.1
          simp only [List.zip_nil_left, tyAt_nil] at hit2
          have hT : interpTy R f' [] = T := by
            simp only [interpTy, List.zip_nil_right, tyAt_nil, hty]
          rw [hT, hw]
          simp only [typingGB, Result.Ok.injEq, Value.BoolV.injEq, decide_eq_true_eq]
          have hVT : erase U = erase T ∧
              O.has_type R.program (.Env [] []) (interpClosure T ps' b') U = true := by
            subst hV
            split
            · next htot =>
              exact ⟨erase_erase T, has_type_erase_isFn hO hTW hfn
                (fun ht => by simpa [ht] using htot) hit2 []⟩
            · exact ⟨rfl, hit2⟩
          have hfU : isFnTy U = true := by
            rw [← isFnTy_erase_eq, hVT.1, isFnTy_erase_eq]; exact hfn
          refine holds_self (holdsC_fn hfU
            (.inl (typingAt_of ⟨interpClosure T ps' b', hVT.2, ?_⟩)))
          obtain ⟨B, hB, hb⟩ := fnCodes_code (O := O) (cd := cd) (L := L) (T' := T)
            hVT.1.symm (interpClosure T ps' b')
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
    {T1 : Ty} (harr : isFnTy T1 = true) (hk : L.fieldKind R i (.Param f T1) = .code g)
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
      generalize hfk : L.fieldKind R s (.Param f
        (Inox.Simplified.substTy (tps.zip (L.instTargs R s)) T)) = k at hk
      cases k with
      | code g => exact ⟨g, _, rfl, fnSort_disp hψ hsl (isFnTy_arrowAt _ T ▸ harr) hfk hty, by rw [erase_fnFieldTy]; rfl⟩
      | _ => simp at hk
  · cases h

/-- Inox types the arguments of `ArgT` of the types of `argAsIs` as they are. -/
theorem has_type_argAsIs {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {H : Ty → Bool} {vars : List Binding} {a : Value} {T : Ty}
    (h : argAsIs H R.ctors R.sorts T = true) (ha : ArgT O R H a T) : O.has_type R.program (.Env [] vars) a T = true := by
  simp only [argAsIs, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨⟨hf, he⟩, hH⟩
  · exact has_type_arg hO hTW ha.1.1 h
  · have h1 := ha.2.1 (by cases T <;> simp_all [isFnTy]) hH vars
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
    (hit : R.InterpsTyped O) {r : TermSteps} {L : Link} [PerLink O R L]
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true)
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (hυ : unintsCheck R r L = true)
    (htys : ∀ t ∈ L.tys, tysCheck R r L t = true) {f c g t : Id} (hu : L.υ.lookup f = some c)
    (hg : L.ψ.lookup f = some g)
    (ht : L.restypOf R f t = true) {ks : List LK} {k : LK}
    (hk : (L.sig R).apps g = some (ks, k)) {vs : List Value}
    (hHas : Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs)) {fuel : Int} {v : Value}
    (hv : unintEval noGraph O R.program fuel f vs = .Ok v) {v' : Value}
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
      have hT0 : Ts0 = erase_all Ts := by
        cases T <;> simp only [unintSigTys, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hst
        all_goals
          obtain ⟨rfl, rfl⟩ := hst
          simp only [plainTy, Option.some.injEq, Ty.FunctionType.injEq] at hxT
          first | exact hxT.1.symm | exact hxT.1.symm.trans (erase_params_types _)
      subst hT0
      simp only [hgT, Option.bind_some, funKinds, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hk hks
      obtain ⟨rfl, rfl⟩ := hk
      obtain ⟨-, rfl⟩ := hks
      have hargs := argTs_of_erase (H := L.argTyped R) (fun _ => argTyped_erase)
        (args_of_has_fn hS (cloSorts_spec hψ (cloSorts_ok L R)) hgt hArgs
          (argTys_per (O := O) hgT) hHas).2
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
            have hft := (hit.2.2 f' [] _ hfm [] ps' b hmi rfl).1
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
      simp only [typingGB, Result.Ok.injEq, Value.BoolV.injEq, decide_eq_true_eq]
      exact holds_self (holdsC_of ⟨a, hl, v, hvT', ha⟩)
    · cases ht
  · cases ht

/-- The graph answers the typing symbols of the link at every value with a Boolean. -/
theorem typs_graph {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {C : Codes}
    (htys : ∀ t ∈ L.tysAll, tysCheck R r L t = true) :
    TypBoolOk (L.sig R) (appGraph cd O R L C D) := by
  intro t ht
  obtain ⟨t', ht', he⟩ := List.any_eq_true.mp ht
  obtain ⟨opn, env, k, T, -, -, hG⟩ := typingAll_graph (cd := cd) (D := D) (O := O) (C := C) htys
    ⟨t', ht', by simpa using he⟩
  exact ⟨_, hG, fun v => ⟨_, rfl⟩⟩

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
        simp only [typingGB, Result.Ok.injEq, Value.BoolV.injEq, decide_eq_true_eq]
        exact holds_self (holdsC_of ⟨a, hl, v, hvT, ha⟩)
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
            obtain ⟨T', hT', -, hty, -⟩ := hcd
            rw [hT] at hT'
            cases hT'
            have hvT := hty hgc []
            rw [← Inox.Lowered.tyEq_eq _ _ _ he] at hvT
            obtain ⟨a, hl, ha⟩ := vk_of_symKind hkk ((codesAtTy_link hO hTW).vk hkT hvT hvk)
            simp only [typingGB, Result.Ok.injEq, Value.BoolV.injEq, decide_eq_true_eq]
            exact holds_self (holdsC_of ⟨a, hl, v, hvT, ha⟩)
          · cases hk
        · cases hk
      · cases hk
  · cases hk

/-- The typing symbol of the type that the result of an uninterpreted function refines
(`Link.rtypOf`) holds of what its results, values of that type, are lowered to. -/
theorem rtyp_graph {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {r : TermSteps} {L : Link} (htys : ∀ t ∈ L.tys, tysCheck R r L t = true) {f f' g t : Id}
    {ps : List Param} {U : Ty} (hfd : R.unintTys.find? (·.1 == f) = some (f', [], .PiType ps U))
    (hg : L.ψ.lookup f = some g) {ks : List LK} {k : LK} (hk : (L.sig R).apps g = some (ks, k))
    (ht : L.rtypOf R f = some t) {v : Value} (hv : OfTy R.ctors R.sorts (baseTy U) v) :
    ∃ gt, appGraph cd O R L (codesT O R.program cd) D t = some gt ∧
      ∀ v', VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L) →
        gt [v'] = .Ok (.BoolV true) := by
  obtain ⟨-, hk⟩ := sig_apps_inv hk
  unfold Link.rtypOf at ht
  rw [hfd, hg] at ht
  simp only at ht
  split at ht
  · next ks1 k1 hks =>
    obtain ⟨T, hT, hfk⟩ := Option.bind_eq_some_iff.mp hks
    simp only [hT, Option.bind_some, hfk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk
    obtain ⟨-, rfl⟩ := hk
    split at ht
    · next hat =>
      obtain ⟨⟨t1, k2, T1⟩, -, he⟩ := List.exists_of_findSome?_eq_some ht
      simp only at he
      split at he
      · next t0 k' U' hf =>
        split at he
        · next hc =>
          cases he
          simp only [Bool.and_eq_true] at hc
          obtain ⟨⟨hkk, hU⟩, hkT⟩ := hc
          refine ⟨_, tysGraph_appGraph (cd := cd) (D := D) (O := O) (C := codesT O R.program cd) htys
            _ _ _ _ hf, fun v' hvk => ?_⟩
          have hUe := Inox.Lowered.tyEq_eq _ _ _ hU
          subst hUe
          have hvT := has_type_arg (vars := []) hO hTW hv hat
          obtain ⟨a, hl, ha⟩ := vk_of_symKind hkk ((codesAtTy_link hO hTW).vk hkT hvT hvk)
          simp only [typingGB, Result.Ok.injEq, Value.BoolV.injEq, decide_eq_true_eq]
          exact holds_self (holdsC_of ⟨a, hl, v, hvT, ha⟩)
        · cases he
      · cases he
    · cases ht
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
  have h3 := List.all_eq_true.mp hR.2 (x, T) hm
  simp only [hf, Bool.false_or] at h3
  unfold InputRead.tyOf at hf hs ⊢
  simp only at h1
  cases hl : R.funTys.lookup x with
  | none => exact (varClosed_spec h3).1
  | some T' =>
    rw [hl, Option.getD_some] at hf hs
    rw [Option.getD_some]
    simp only [hl, Bool.and_eq_true] at h1
    by_cases hS : ∃ A, T' = .SetType A
    · obtain ⟨A, rfl⟩ := hS
      simpa using h1.2
    by_cases hr : ∃ y B p, T' = .RefinementType y B p
    · obtain ⟨y, B, p, rfl⟩ := hr
      simpa using h1.2
    have he := Inox.Lowered.tyEq_eq 100 _ _ h1.1
    rw [(varTy_of_not_sigma hs (fun A h => hS ⟨A, h⟩) fun y B p h => hr ⟨y, B, p, h⟩).1] at he
    have hp : plainTy T' = T' := by cases T' <;> first | rfl | cases hf
    rw [← hp, he]
    exact (varClosed_spec h3).1

/-- What `Link.typedVars` says of the variables of the query that it types: a variable of no
function type, or one of a closed type of function values (`fnTypedAsm`). -/
theorem typedVars_spec {R : InputRead} {L : Link} {q g : Id} (h : (q, g) ∈ L.typedVars R) :
    (∃ x T T' k k' g0, R.vars.lookup x = some T ∧ isFnTy (R.tyOf x T) = false ∧
      closedIn 100 [] (R.tyOf x T) = true ∧
      L.ctx R x = some (.Variable q, k) ∧ symKind k' k = true ∧
      L.tys.find? (·.1 == g) = some (g0, k', T') ∧ tyAlpha T' (R.tyOf x T) = true ∧
      L.fnKindOk R T' k = true) ∨ fnTypedAsm R L g q = true := by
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
            exact ⟨x, T, T', k, k', g0, hT, by simpa using hnf, h3, hctx, h1, hf, h2, h4⟩
          · cases hx
        · cases hx
      · cases hx
  · cases hx

/-- What `fnTypedAsm` says: `q` is the lowering of a function variable of the input, of a closed
function type, whose typing symbol is `g`. -/
theorem fnTypedAsm_spec {R : InputRead} {L : Link} {g q : Id} (h : fnTypedAsm R L g q = true) :
    ∃ x T T' k k' g0, R.vars.lookup x = some T ∧ isFnTy (R.tyOf x T) = true ∧
      closedIn 100 [] (R.tyOf x T) = true ∧ L.ctx R x = some (.Variable q, k) ∧
      symKind k' k = true ∧ L.tys.find? (·.1 == g) = some (g0, k', T') ∧
      tyAlpha T' (R.tyOf x T) = true ∧ L.fnKindOk R T' k = true := by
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
      exact ⟨x, T, T', k, k', g0, hT, hf, hc, hq, hk, hfd, hty, hkT⟩
    · cases hm
  · cases hx

/-- The invariant of a datatype holds of a value of the datatype: its call at an expression of
that value is `true`. -/
theorem inv_call_holds {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hBI : InvsBool O R.program) (hIH : InvsOn noGraph O R.program) {bs : List Binding} {e : Expr}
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
      obtain ⟨N, hN⟩ := hIH _ _ _ _ _ hs _ _ _ _ _ hN
      refine ⟨N, fun m hm => ?_⟩
      have hcall := (Inox.FMono.fcall_mono_all hO (G := noGraph) (O := O)
        (P := .Program R.funs R.ctors R.sorts R.interps
          (if R.extEq then .ExtensionalEquality else .NoFunctionEquality)
          (if R.total then .TotalFunctions else .PartialFunctions)) hm f tps
        [] [.ADTV c tps0 vs]).ok hN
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

/-- An implication holds where its condition is true and its conclusion holds. -/
theorem phe_implies {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {Γ : List (Id × Ty)} {env : Env} {m : Int} {a q' : Expr}
    (ha : feval G O P m env a = .Ok (.BoolV true)) (h : PHe G O P D S Γ env m q') :
    PHe G O P D S Γ env m (.Implies a q') :=
  ⟨.impR h.1, fun hf => feval_implies_ok ha (h.2 (by
    simp only [hasFnEq, Bool.or_eq_false_iff] at hf; exact hf.2))⟩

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
      unfTypingOk R L (L.ctx R) L.parts 40 (.Variable x) (R.tyOf x T) none a = true) ∨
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
        ∃ g g0, c = .FunctionInvocation g [] [.Variable rest] ∧
          L.tys.find? (·.1 == g) = some (g0, .mset (some .IntegerType) .int, .SetType U) := by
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
          rcases this with h1 | h2
          · exact .inl h1
          · refine .inr ?_
            split at h2
            · next g rest' =>
              simp only [Bool.and_eq_true, beq_iff_eq] at h2
              obtain ⟨rfl, h2⟩ := h2
              split at h2
              · next g0 T' hf =>
                obtain rfl := Inox.Lowered.tyEq_eq _ _ _ h2
                exact ⟨g, g0, rfl, hf⟩
              · cases h2
            · cases h2
        · cases h
      · cases h
    · cases h
  · cases h

/-- The call of a function that the graph answers with the typing of a type at an expression whose
value is the lowering of a value of the type is `true`. -/
theorem typingGB_call {opn : Mng} {A : Asm} {G : Graph} {O : Oracle} {P Ps : Program} {D : List Data}
    {K : CMap} {C : Codes} {g : Id} {k : LK} {T : Ty} {env0 : Env}
    (hg : G g = some (typingGB opn D O Ps K C env0 k T)) {e : Expr} {env : Env} {w : Value} {n : Int}
    (hn : 0 < n) (he : fevalA A G O P n env e = .Ok w) (hw : TypingAtC O Ps K C opn.ct env0 k T w) :
    feval_boolA A G O P n env (.FunctionInvocation g [] [e]) = .Ok true := by
  have hn' : ¬ n ≤ 0 := by omega
  rw [feval_boolA, fevalA, feval_listA, he, feval_listA]
  simp only
  rw [fcallA]
  simp only [hn', dite_false, hg, Inox.Joined.typingGB_of (D := D) hw]

/-- The call of a typing symbol of the graph at an expression whose value is the lowering of a
value of its type, at a kind like that of the symbol, is `true`. -/
theorem typingSym_call {opn : Id → Inox.Joined.Mng} {A : Asm} {G : Graph} {O : Oracle} {P Ps : Program} {D : List Data}
    {K : CMap} {C : Ty → Codes} {tys : List (Id × LK × Ty)}
    (hG : Inox.Rules.TysGraph opn G D O Ps K C tys) {g g0 : Id} {k : LK} {T : Ty}
    (hf : tys.find? (·.1 == g) = some (g0, k, T)) {e : Expr} {env : Env} {w : Value} {n : Int}
    (hn : 0 < n) (he : fevalA A G O P n env e = .Ok w)
    (hw : TypingAtC O Ps K (C T) (opn g).ct (.Env [] []) k T w) :
    feval_boolA A G O P n env (.FunctionInvocation g [] [e]) = .Ok true :=
  typingGB_call (hG g g0 k T hf) hn he hw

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
  {C : Codes} {Cd : Vals} {CT : DCodes} {bs : List Binding} {env' : Env} {B0 : Int}

/-- What a value that the lowering relates gives for the expressions that `Lowers` lowers. -/
def LowerEval (G : Graph) (O : Oracle) (P : Program) (R : InputRead) (L : Link) (C : Codes)
    (Cd : Vals) (CT : DCodes) : Prop :=
  ∀ {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK}, Lowers (L.sig R) Γ e e' k →
    ∀ (B : Int) (bs : List Binding) (env' : Env),
      EnvOk G O P (L.sig R).cmap C (L.sig R).kinds Cd B Γ (Env.Env [] bs) env' CT →
      ∀ (fuel : Int) (v : Value), feval noGraph O R.program fuel (Env.Env [] bs) e = .Ok v →
        Has (L.sig R).kinds Cd k v ∧ ∃ v', VK (L.sig R).cmap C k v v' CT ∧
          ∃ B' : Int, ∀ f', max fuel B' ≤ f' → feval G O P f' env' e' = .Ok v'

/-- The assumption `c` of `leafTypingOk` holds where `es` has a value of the type `T`. -/
theorem leafTypingOk_holds (hO : O.Sound) (hTW : O.TypingWF R.program)
    {CF : Ty → Codes} (hCF : CodesAtTy O R.program (L.sig R).cmap C CT CF (L.fnKindOk R))
    {opn : Id → Inox.Joined.Mng} (hop : ∀ g, (opn g).ct = CT)
    (hTG : Inox.Rules.TysGraph opn G D O R.program (L.sig R).cmap CF L.tys)
    {fn : Bool} (hRH : RefsOn noGraph O R.program (fun _ => true) fn) (hBI : InvsBool O R.program)
    (hIH : InvsOn noGraph O R.program)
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
        have htu0 := (tyAlpha_has_type hTW hT [] u).trans (has_type_closed hO hTW hcl htu)
        obtain ⟨-, u', hvku, B', hev⟩ :=
          hLE (Inox.Lowered.lower_lowers 1000 hl) _ _ _ hEnv 0 _ (hu _ 0)
        exact ⟨max (max 0 B') 1, fun m hm => typingSym_call hTG hf (by omega)
          (hev m (by omega))
          (by rw [hop]; exact (vk_of_symKind hk (hCF.vk hkT htu0 hvku)).imp fun _ h => ⟨h.1, _, htu0, h.2⟩)⟩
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
    split at hrt
    · next e'' k2 hl =>
      obtain ⟨r0, hr0, hlc⟩ := List.any_eq_true.mp hrt
      obtain ⟨hhas, u', hvku, B', hev⟩ :=
        hLE (Inox.Lowered.lower_lowers 1000 hl) _ _ _ hEnv 0 _ (hu _ 0)
      obtain ⟨-, f0, w, hf0, hw⟩ := refs_spec hO hTW hRH 100 T htu
        (fun _ _ => rfl) r0 hr0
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

/-- An expression of the query that a Boolean expression of the input is lowered to has the value
of that expression. -/
theorem lowersB_eval
    (hEnv : EnvOk G O P (L.sig R).cmap C (L.sig R).kinds Cd B0 Γ (Env.Env [] bs) env' CT)
    (hLE : LowerEval G O P R L C Cd CT) {e g : Expr} {b : Bool}
    (h : lowersCheck (L.sig R) 1000 Γ e g .prim = true)
    (hv : ∀ n, fevalA (asmC noGraph O R.program) noGraph O R.program n (Env.Env [] bs) e =
      .Ok (.BoolV b)) :
    ∃ N : Int, ∀ m, N ≤ m → feval_boolA (asmC G O P) G O P m env' g = .Ok b := by
  obtain ⟨-, b', hvkb, B', hev⟩ := hLE ((lowers_sound _ 1000).1 _ _ _ _ h) _ _ _ hEnv 0 _ (hv 0)
  rw [show b' = .BoolV b from hvkb.2] at hev
  exact ⟨max 0 B', fun m hm => by simp [feval_boolA, hev m hm]⟩

/-- The typing of a set or a map that isn't empty where it is made of its parts. -/
theorem partIte_holds {g g' b : Expr} {b0 : Bool}
    (h1 : ∃ N : Int, ∀ m, N ≤ m → feval_boolA (asmC G O P) G O P m env' g = .Ok b0)
    (h2 : b0 = false → (∃ N : Int, ∀ m, N ≤ m → feval_boolA (asmC G O P) G O P m env' g' = .Ok true) ∧
      ∀ c ∈ conjsOf b, ∃ N : Int, ∀ m, N ≤ m → feval_boolA (asmC G O P) G O P m env' c = .Ok true) :
    ∃ N : Int, ∀ m, N ≤ m → feval_boolA (asmC G O P) G O P m env'
      (.IfExpr g (.BooleanLiteral true) (.Assume g' b)) = .Ok true := by
  obtain ⟨N1, h1⟩ := h1
  cases b0 with
  | true =>
    refine ⟨N1, fun m hm => ?_⟩
    rw [feval_boolA, fevalA, h1 m hm]
    simp [fevalA]
  | false =>
    obtain ⟨⟨N2, h2⟩, hc⟩ := h2 rfl
    obtain ⟨N, hN⟩ := fuel_all (Q := fun m c =>
      feval_boolA (asmC G O P) G O P m env' c = .Ok true) (conjsOf b) hc
    refine ⟨max N1 (max N2 N), fun m hm => ?_⟩
    have hb : fevalA (asmC G O P) G O P m env' b = .Ok (.BoolV true) := by
      by_cases hA : ∃ cs, b = .And cs
      · obtain ⟨cs, rfl⟩ := hA
        rw [fevalA]
        exact feval_andA_true fun c hc => hN c hc m (by omega)
      · exact fevalA_of_boolA (hN b (by rw [conjsOf_not_and hA]; exact List.mem_singleton_self _)
          m (by omega))
    rw [feval_boolA, fevalA, h1 m (by omega)]
    simp only [Bool.false_eq_true, dite_false]
    rw [fevalA, h2 m (by omega)]
    simp [hb]

/-- What the query compares by the normal forms of what the values of the kinds of `clK` are lowered
to (`partLow`): each function value has one code at each dispatcher of whose type the query
quantifies over no function values, and the program of the query has no equality of its own. -/
structure OneLow (O : Oracle) (P : Program) (R : InputRead) (L : Link) (C : Codes) (CT : DCodes) :
    Prop where
  inj : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' → (L.sig R).cmap d tps' = some c' → c = d
  noEq : ∀ c, sort_equality P c = none
  plain : C.Plain
  one : Inox.Lowered.Own.OneCode (L.oneAt R) (L.oneList R).contains (L.sig R).cmap C CT

/-- What an expression whose value doesn't depend on the evaluator is lowered to. -/
theorem lowsK_eval
    (hEnv : EnvOk G O P (L.sig R).cmap C (L.sig R).kinds Cd B0 Γ (Env.Env [] bs) env' CT)
    (hLE : LowerEval G O P R L C Cd CT) {e g : Expr} {k : LK} {v : Value}
    (h : lowersCheck (L.sig R) 1000 Γ e g k = true)
    (hv : ∀ (A : Asm) (n : Int), fevalA A noGraph O R.program n (Env.Env [] bs) e = .Ok v) :
    Has (L.sig R).kinds Cd k v ∧ ∃ v', VK (L.sig R).cmap C k v v' CT ∧
      ∃ N : Int, ∀ m, N ≤ m → feval G O P m env' g = .Ok v' := by
  obtain ⟨hh, v', hvk, B', hev⟩ := hLE ((lowers_sound _ 1000).1 _ _ _ _ h) _ _ _ hEnv 0 _ (hv _ 0)
  exact ⟨hh, v', hvk, max 0 B', fun m hm => hev m hm⟩

/-- `lowsK_eval` without representatives of quotients. -/
theorem lowsK_own (hr : C.Plain)
    (hEnv : EnvOk G O P (L.sig R).cmap C (L.sig R).kinds Cd B0 Γ (Env.Env [] bs) env' CT)
    (hLE : LowerEval G O P R L C Cd CT) {e g : Expr} {k : LK} {v : Value}
    (h : lowersCheck (L.sig R) 1000 Γ e g k = true)
    (hv : ∀ (A : Asm) (n : Int), fevalA A noGraph O R.program n (Env.Env [] bs) e = .Ok v) :
    Has (L.sig R).kinds Cd k v ∧ ∃ v', Inox.Lowered.Own.VK (L.sig R).cmap C k v v' CT ∧
      ∃ N : Int, ∀ m, N ≤ m → feval G O P m env' g = .Ok v' :=
  let ⟨hh, v', hvk, hev⟩ := lowsK_eval hEnv hLE h hv
  ⟨hh, v', (vk_own hr).mp hvk, hev⟩

/-- The set `v` has an element, or the map `v` an entry. -/
def HasParts : Value → Prop
  | .SetV _ xs => xs ≠ []
  | .MapV _ _ es _ => es ≠ []
  | _ => True

/-- The conditions of `partLowOf` hold: the first is `true` where the set or map is empty, and the
second holds, where `chk` says what is lowered to what and `one` of which kinds the function values
have one code each, at the codes that `CT` takes. -/
theorem partLowOf_holds (hO : O.Sound)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' → (L.sig R).cmap d tps' = some c' → c = d)
    (hne : ∀ c, sort_equality P c = none) {J H : Id → Bool}
    (hC : Inox.Lowered.Own.OneCode J H (L.sig R).cmap C CT)
    {chk : Expr → Expr → LK → Bool} {one : LK → Bool}
    (hone : ∀ k, one k = true → Inox.Lowered.Own.codesIn J H k = true)
    (hchk : ∀ {e g : Expr} {k : LK} {v : Value}, chk e g k = true →
      (∀ (A : Asm) (n : Int), fevalA A noGraph O R.program n (Env.Env [] bs) e = .Ok v) →
      Has (L.sig R).kinds Cd k v ∧ ∃ v', Inox.Lowered.Own.VK (L.sig R).cmap C k v v' CT ∧
        ∃ N : Int, ∀ m, N ≤ m → feval G O P m env' g = .Ok v')
    {d : PartDef} {g g' : Expr} (h : partLowOf R L Γ chk one d g g' = true) {v : Value} (hb : PartBinds bs v d)
    (hu : ∀ (A : Asm) (n : Int), fevalA A noGraph O R.program n (Env.Env [] bs) d.path = .Ok v) :
    ∃ b0, (∃ N : Int, ∀ m, N ≤ m → feval_boolA (asmC G O P) G O P m env' g = .Ok b0) ∧
      (b0 = false → HasParts v ∧
        ∃ N : Int, ∀ m, N ≤ m → feval_boolA (asmC G O P) G O P m env' g' = .Ok true) := by
  have hvar : ∀ {x w}, lookup_var bs x = .Ok w → ∀ (A : Asm) (n : Int),
      fevalA A noGraph O R.program n (Env.Env [] bs) (.Variable x) = .Ok w := fun h A n => by
    rw [fevalA]; exact h
  have hE := link_elKinds L R
  have hF := link_clKinds L R
  unfold partLowOf at h
  split at h
  · next p e rest U q V q' s r =>
    obtain ⟨hr, B, xs, rfl, hx⟩ := hb
    split at h
    · next A ke e' hΓ hs =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨hq, hk⟩, h1⟩, h2⟩, h3⟩, h4⟩ := h
      obtain ⟨hh, a, hva, N1, he1⟩ := hchk h1 hu
      refine ⟨_, ⟨N1, fun m hm => by
        rw [feval_boolA, Inox.Lowered.Own.set_empty_query hO hva (he1 m hm)]⟩, fun hb0 => ?_⟩
      have hne' : xs ≠ [] := by simpa using hb0
      refine ⟨hne', ?_⟩
      obtain ⟨x, xs', rfl⟩ := List.exists_cons_of_ne_nil hne'
      obtain ⟨-, a2, hva2, N2, he2⟩ := hchk h2 hu
      obtain ⟨-, b, hvb, N3, he3⟩ := hchk h3 (hvar hr)
      obtain ⟨-, x', hvx, N4, he4⟩ := hchk h4 (hvar (hx x xs' rfl))
      refine ⟨max (max N1 N2) (max N3 N4), fun m hm => ?_⟩
      rw [feval_boolA, Inox.Lowered.Own.set_parts_query hO hK hE hF hC hne hk (hone _ hq) hh (.head _)
        hva2 hvb hvx hs (he2 m (by omega)) (he3 m (by omega)) (he4 m (by omega))]
    · cases h
  · next p k w dv rest K V q δ K' V' q' r k' w' =>
    obtain ⟨hr, k0, v0, es, δ0, rfl, hδ, hx⟩ := hb
    split at h
    · next A B kk kw hΓ =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨hq, hk⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
      obtain ⟨hh, a, hva, N1, he1⟩ := hchk h1 hu
      obtain ⟨-, d', hvd, N6, he6⟩ := hchk h6 (hvar hδ)
      obtain ⟨b0, hb0, hem⟩ := Inox.Lowered.Own.map_empty_query (V1 := K') (V2 := V') hO hK hE hF hC
        hne hk (hone _ hq) hh hva hvd
      refine ⟨b0, ⟨max N1 N6, fun m hm => by
        rw [feval_boolA, hem (he1 m (by omega)) (he6 m (by omega))]⟩, fun hb => ?_⟩
      have hne' : es ≠ [] := fun he => by rw [hb0 he] at hb; cases hb
      refine ⟨hne', ?_⟩
      obtain ⟨⟨a0, b1⟩, es', rfl⟩ := List.exists_cons_of_ne_nil hne'
      obtain ⟨ha0, hb1⟩ := hx a0 b1 es' rfl
      obtain ⟨-, a2, hva2, N2, he2⟩ := hchk h2 hu
      obtain ⟨-, b, hvb, N3, he3⟩ := hchk h3 (hvar hr)
      obtain ⟨-, x', hvx, N4, he4⟩ := hchk h4 (hvar ha0)
      obtain ⟨-, y', hvy, N5, he5⟩ := hchk h5 (hvar hb1)
      refine ⟨max (max N1 N2) (max N3 (max N4 N5)), fun m hm => ?_⟩
      rw [feval_boolA, Inox.Lowered.Own.map_parts_query hO hK hE hF hC hne hk (hone _ hq) hh hva2 hvb hvx hvy
        (he2 m (by omega)) (he3 m (by omega)) (he4 m (by omega)) (he5 m (by omega))]
    · cases h
  · cases h

/-- The function values inside the values of the variables of the context have one code each: the
values are lowered to the codes of the function values themselves. -/
def OwnEnv (G : Graph) (O : Oracle) (P : Program) (R : InputRead) (L : Link) (C : Codes) (Cd : Vals)
    (B0 : Int) (Γ : Id → Option (Expr × LK)) (env env' : Env) : Prop :=
  ∃ CT, Inox.Lowered.Own.OneCode (fun _ => true) (fun _ => true) (L.sig R).cmap C CT ∧
    EnvOk G O P (L.sig R).cmap C (L.sig R).kinds Cd B0 Γ env env' CT

/-- The conditions of `partLow` hold: the first is `true` where the set or map is empty, and the
second holds. -/
theorem partLow_holds (hO : O.Sound) (hOne : OneLow O P R L C CT)
    (hOwn : OwnEnv G O P R L C Cd B0 Γ (Env.Env [] bs) env')
    (hEnv : EnvOk G O P (L.sig R).cmap C (L.sig R).kinds Cd B0 Γ (Env.Env [] bs) env' CT)
    (hLE : LowerEval G O P R L C Cd CT) {d : PartDef} {g g' : Expr}
    (h : partLow R L Γ d g g' = true) {v : Value} (hb : PartBinds bs v d)
    (hu : ∀ (A : Asm) (n : Int), fevalA A noGraph O R.program n (Env.Env [] bs) d.path = .Ok v) :
    ∃ b0, (∃ N : Int, ∀ m, N ≤ m → feval_boolA (asmC G O P) G O P m env' g = .Ok b0) ∧
      (b0 = false → HasParts v ∧
        ∃ N : Int, ∀ m, N ≤ m → feval_boolA (asmC G O P) G O P m env' g' = .Ok true) := by
  simp only [partLow, Bool.or_eq_true] at h
  rcases h with h | h
  · exact partLowOf_holds hO hOne.inj hOne.noEq hOne.one (fun _ h => h)
      (fun h hv => lowsK_own hOne.plain hEnv hLE h hv) h hb hu
  · obtain ⟨CT', hC, hE⟩ := hOwn
    refine partLowOf_holds (Cd := Cd) hO hOne.inj hOne.noEq hC (fun k _ => codesIn_all k) (fun h hv => ?_) h hb hu
    unfold ctxLow at h
    split at h
    · next x =>
      obtain ⟨⟨q', k'⟩, hx, h⟩ := (Option.any_eq_true _ _).mp h
      simp only [Bool.and_eq_true] at h
      obtain rfl := Inox.Lowered.exprEq_eq _ _ _ h.1
      obtain rfl := LK.eqB_eq _ _ h.2
      obtain ⟨w, hw, hh, v', hvk, hev⟩ := hE x _ _ hx
      have hv0 := hv (asmC G O P) 0
      rw [fevalA, hw] at hv0
      cases hv0
      exact ⟨hh, v', (vk_own hOne.plain).mp hvk, B0, hev⟩
    · cases h

/-- The conditions of a typing unfolded at the parts of a set or a map hold: the first is `true` where
the set or map is empty, and the second holds. -/
theorem partEqs_holds (hO : O.Sound) (hOne : OneLow O P R L C CT)
    (hOwn : OwnEnv G O P R L C Cd B0 Γ (Env.Env [] bs) env')
    (hEnv : EnvOk G O P (L.sig R).cmap C (L.sig R).kinds Cd B0 Γ (Env.Env [] bs) env' CT)
    (hLE : LowerEval G O P R L C Cd CT) {d : PartDef} {g g' : Expr}
    (h : partEqs R L Γ d g g' = true) {v : Value} (hd : PartAt O R bs d)
    (hu : ∀ (A : Asm) (n : Int), fevalA A noGraph O R.program n (Env.Env [] bs) d.path = .Ok v) :
    ∃ b0, (∃ N : Int, ∀ m, N ≤ m → feval_boolA (asmC G O P) G O P m env' g = .Ok b0) ∧
      (b0 = false → HasParts v ∧
        ∃ N : Int, ∀ m, N ≤ m → feval_boolA (asmC G O P) G O P m env' g' = .Ok true) := by
  obtain ⟨hofv, hb⟩ := hd v hu
  simp only [partEqs, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨hfo, h⟩ | h
  swap
  · exact partLow_holds hO hOne hOwn hEnv hLE h hb hu
  split at h
  · next p e rest U =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hr, B, xs, rfl, hx⟩ := hb
    simp only [PartDef.ty, erase, foTy] at hfo
    refine ⟨_, lowersB_eval hEnv hLE h.1 fun n => set_empty_eval (P := R.program) hO (hu _ n),
      fun h0 => ?_⟩
    have hne : xs ≠ [] := by simpa using h0
    refine ⟨hne, ?_⟩
    obtain ⟨x, xs', rfl⟩ := List.exists_cons_of_ne_nil hne
    exact lowersB_eval hEnv hLE h.2 fun n => set_parts_eval (P := R.program) hO hfo (hu _ n)
      hofv (.head _) (hx x xs' rfl) hr
  · next p k w dv rest K V =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hr, k0, v0, es, δ, rfl, hδ, hx⟩ := hb
    simp only [PartDef.ty, erase, foTy, Bool.and_eq_true] at hfo
    refine ⟨_, lowersB_eval hEnv hLE h.1 fun n =>
      map_empty_eval (P := R.program) hO hfo.1 hfo.2 (hu _ n) hofv hδ, fun h0 => ?_⟩
    have hne : es ≠ [] := by
      rintro rfl
      exact absurd (canonD_map_iff.mpr ⟨rfl, fun _ => rfl⟩) (@of_decide_eq_false _ (_) h0)
    refine ⟨hne, ?_⟩
    obtain ⟨⟨a, b'⟩, es', rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨ha, hb'⟩ := hx a b' es' rfl
    exact lowersB_eval hEnv hLE h.2 fun n =>
      map_parts_eval (P := R.program) hO hfo.1 hfo.2 (hu _ n) hofv ha hb' hr

/-- An assumption of `partGuard` holds where the path of the definition has a value of the type `T`
and the variables of the definition its parts. -/
theorem partGuard_holds (hO : O.Sound) (hTW : O.TypingWF R.program) (hOne : OneLow O P R L C CT)
    (hOwn : OwnEnv G O P R L C Cd B0 Γ (Env.Env [] bs) env')
    (hEnv : EnvOk G O P (L.sig R).cmap C (L.sig R).kinds Cd B0 Γ (Env.Env [] bs) env' CT)
    (hLE : LowerEval G O P R L C Cd CT) {rec : Expr → Ty → Expr → Bool} {T : Ty} {d : PartDef}
    {a : Expr} (hd : PartAt O R bs d) (h : partGuard R L Γ rec T d a = true)
    (hrec : ∀ e U c, rec e U c = true → ∀ (w : Value) (bsE : List Binding),
      (∀ (A : Asm) (n : Int), fevalA A noGraph O R.program n (Env.Env [] bs) e = .Ok w) →
      O.has_type R.program (Env.Env [] bsE) w U = true →
      ∃ N : Int, ∀ m, N ≤ m → feval_boolA (asmC G O P) G O P m env' c = .Ok true)
    {v : Value} {bsE : List Binding}
    (hu : ∀ (A : Asm) (n : Int), fevalA A noGraph O R.program n (Env.Env [] bs) d.path = .Ok v)
    (hty : O.has_type R.program (Env.Env [] bsE) v T = true) :
    ∃ N : Int, ∀ m, N ≤ m → feval_boolA (asmC G O P) G O P m env' a = .Ok true := by
  obtain ⟨-, hb⟩ := hd v hu
  have hvar : ∀ {x w}, lookup_var bs x = .Ok w → ∀ (A : Asm) (n : Int),
      fevalA A noGraph O R.program n (Env.Env [] bs) (.Variable x) = .Ok w := fun h A n => by
    rw [fevalA]; exact h
  unfold partGuard at h
  split at h
  · next p e rest U W =>
    split at h
    · next g g' b =>
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
      obtain ⟨hg, hcs⟩ := h
      obtain ⟨hr, B, xs, rfl, hx⟩ := hb
      obtain ⟨_, _, he, -, hxs, -⟩ := (Inox.Lowered.has_type_set hO hTW).mp hty
      cases he
      obtain ⟨b0, h0, h1⟩ := partEqs_holds hO hOne hOwn hEnv hLE hg hd hu
      refine partIte_holds h0 fun hb0 => ?_
      obtain ⟨hne, h2⟩ := h1 hb0
      obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hne
      refine ⟨h2, fun c hc => ?_⟩
      rcases hcs c hc with h | h
      · exact hrec _ _ _ h x bsE (hvar (hx x xs rfl)) (hxs x (.head _))
      · exact hrec _ _ _ h _ bsE (hvar hr) hty
    · cases h
  · next p k w dv rest K V A B =>
    obtain ⟨hr, k0, v0, es, δ, rfl, hδ, hx⟩ := hb
    obtain ⟨_, _, _, _, he, -, -, hdT, hes, -⟩ := (Inox.Lowered.has_type_map hO hTW).mp hty
    cases he
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · exact hrec _ _ _ h δ bsE (hvar hδ) hdT
    · split at h
      · next g g' b =>
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
        obtain ⟨hg, hcs⟩ := h
        obtain ⟨b0, h0, h1⟩ := partEqs_holds hO hOne hOwn hEnv hLE hg hd hu
        refine partIte_holds h0 fun hb0 => ?_
        obtain ⟨hne, h2⟩ := h1 hb0
        obtain ⟨⟨a, b'⟩, es, rfl⟩ := List.exists_cons_of_ne_nil hne
        obtain ⟨ha, hb'⟩ := hx a b' es rfl
        refine ⟨h2, fun c hc => ?_⟩
        rcases hcs c hc with (h | h) | h
        · exact hrec _ _ _ h a bsE (hvar ha) (hes a b' (.head _)).1
        · exact hrec _ _ _ h b' bsE (hvar hb') (hes a b' (.head _)).2
        · exact hrec _ _ _ h _ bsE (hvar hr) hty
      · cases h
  · cases h

/-- An assumption of `unfTypingOk` holds where `es` has a value of the type `T`, of the
constructor of `κ` where there is one. -/
theorem unfTypingOk_holds (hO : O.Sound) (hTW : O.TypingWF R.program)
    {CF : Ty → Codes} (hCF : CodesAtTy O R.program (L.sig R).cmap C CT CF (L.fnKindOk R))
    {opn : Id → Inox.Joined.Mng} (hop : ∀ g, (opn g).ct = CT)
    (hTG : Inox.Rules.TysGraph opn G D O R.program (L.sig R).cmap CF L.tys)
    {fn : Bool} (hRH : RefsOn noGraph O R.program (fun _ => true) fn) (hBI : InvsBool O R.program)
    (hIH : InvsOn noGraph O R.program)
    (hEnv : EnvOk G O P (L.sig R).cmap C (L.sig R).kinds Cd B0 Γ (Env.Env [] bs) env' CT)
    (hLE : LowerEval G O P R L C Cd CT) {ps : List PartDef}
    (hPA : ∀ d ∈ ps, PartAt O R bs d ∧ OneLow O P R L C CT ∧
      OwnEnv G O P R L C Cd B0 Γ (Env.Env [] bs) env') :
    ∀ (n : Nat) (es : Expr) (T : Ty) (κ : Option (Id × List Param)) (a : Expr), unfTypingOk R L Γ ps n es T κ a = true →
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
    replace h := (Bool.and_eq_true_iff.mp h).2
    simp only [Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    rotate_left 3
    · -- unfolded at the parts of a set or a map
      obtain ⟨d, hd, h⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true] at h
      obtain rfl := Inox.Lowered.exprEq_eq _ _ _ h.1
      refine partGuard_holds hO hTW (hPA d hd).2.1 (hPA d hd).2.2 hEnv hLE (hPA d hd).1 h.2 (fun e U c hc w bsE' hw hwt => ?_) hu hty
      exact ih e U none c hc w bsE' hw hwt (fun _ _ h => by cases h)
    · exact leafTypingOk_holds hO hTW hCF hop hTG hRH hBI hIH hEnv hLE h hu hty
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
      · next Ps U =>
        obtain ⟨i, -, hi⟩ := List.any_eq_true.mp h
        split at hi
        · next V hV =>
          obtain ⟨vs, rfl, hvs⟩ := (has_type_sigma hO hTW).mp hty
          obtain ⟨u, hn, ht⟩ := sigma_comp (a := es) (k := 1) (f := fun
              | .TupleSelect _ j => match nth vs j with
                | .Ok w => w
                | _ => .UnitV
              | _ => .UnitV) hvs
            (fun m w hw => by simp only [nth_succ_of_getElem? vs m w hw]) hV
          exact ih _ V none a hi u _ (fun A m => by
            simp only [fevalA, hu A m, nth_succ_of_getElem? vs i u hn]) ht (fun _ _ h => by cases h)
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
        obtain ⟨⟨sel, T0⟩, -, hp⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp h).2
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

/-- A proposition of `typingP` holds where `es` has a value of the type `T`, of the constructor of
`κ` where there is one, where the propositions that the calls of the invariants of datatypes are
lowered to (`invLeafP`) hold where those of the input do (`hinv`). -/
theorem typingP_holds (hO : O.Sound) (hTW : O.TypingWF R.program)
    {CF : Ty → Codes} (hCF : CodesAtTy O R.program (L.sig R).cmap C CT CF (L.fnKindOk R))
    {opn : Id → Inox.Joined.Mng} (hop : ∀ g, (opn g).ct = CT)
    (hTG : Inox.Rules.TysGraph opn G D O R.program (L.sig R).cmap CF L.tys)
    {fn : Bool} (hRH : RefsOn noGraph O R.program (fun _ => true) fn) (hBI : InvsBool O R.program)
    (hIH : InvsOn noGraph O R.program)
    (hEnv : EnvOk G O P (L.sig R).cmap C (L.sig R).kinds Cd B0 Γ (Env.Env [] bs) env' CT)
    (hLE : LowerEval G O P R L C Cd CT)
    (hinv : ∀ es T a, invLeafP R L Γ es T a = true → ∀ (v : Value) (bsE : List Binding),
      (∀ (A : Asm) (n : Int), fevalA A noGraph O R.program n (Env.Env [] bs) es = .Ok v) →
      O.has_type R.program (Env.Env [] bsE) v T = true →
      EvAt (fun m => ftruth G O P m env' a) true) :
    ∀ (n : Nat) (es : Expr) (T : Ty) (κ : Option (Id × List Param)) (a : Expr),
      typingP R L Γ n es T κ a = true →
      ∀ (v : Value) (bsE : List Binding),
      (∀ (A : Asm) (n : Int), fevalA A noGraph O R.program n (Env.Env [] bs) es = .Ok v) →
      O.has_type R.program (Env.Env [] bsE) v T = true →
      (∀ cI fs, κ = some (cI, fs) → ∃ vtps vs s, v = .ADTV cI vtps vs ∧
        lookup_ctor R.ctors cI = .Ok (.Constructor cI s fs)) →
      EvAt (fun m => ftruth G O P m env' a) true := by
  intro n
  induction n with
  | zero => intro es T κ a h; cases h
  | succ n ih =>
    intro es T κ a h v bsE hu hty hκ
    unfold typingP at h
    simp only [Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    · -- an assumption of `unfTypingOk`, a Boolean expression
      obtain ⟨N, hN⟩ := unfTypingOk_holds hO hTW hCF hop hTG hRH hBI hIH hEnv hLE (ps := [])
        (fun _ h => by cases h) 40 es T κ a (Bool.and_eq_true_iff.mp h).2 v bsE hu hty hκ
      exact ⟨N, fun m hm => ftruth_of_boolA (hN m hm)⟩
    · -- the lowering of the call of the invariant of the datatype
      exact hinv es T a h v bsE hu hty
    · split at h
      · next as =>
        obtain ⟨N, hN⟩ := fuel_all (Q := fun m c => ftruth G O P m env' c = .Ok true) as
          fun c hc => ih es T κ c (List.all_eq_true.mp h c hc) v bsE hu hty hκ
        refine ⟨N, fun m hm => ?_⟩
        beta_reduce
        rw [ftruthA]
        exact ftruth_allA_of fun c hc => hN c hc m hm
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
            have h1' := ftruth_of_boolA (h1 m (by omega))
            have h2' := h2 m (by omega)
            beta_reduce at h2' ⊢
            rw [ftruthA, h1']
            cases b <;> simpa using h2'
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
      · next Ps U =>
        obtain ⟨i, -, hi⟩ := List.any_eq_true.mp h
        split at hi
        · next V hV =>
          obtain ⟨vs, rfl, hvs⟩ := (has_type_sigma hO hTW).mp hty
          obtain ⟨u, hn, ht⟩ := sigma_comp (a := es) (k := 1) (f := fun
              | .TupleSelect _ j => match nth vs j with
                | .Ok w => w
                | _ => .UnitV
              | _ => .UnitV) hvs
            (fun m w hw => by simp only [nth_succ_of_getElem? vs m w hw]) hV
          exact ih _ V none a hi u _ (fun A m => by
            simp only [fevalA, hu A m, nth_succ_of_getElem? vs i u hn]) ht (fun _ _ h => by cases h)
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
        obtain ⟨⟨sel, T0⟩, -, hp⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp h).2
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
    {opn : Id → Inox.Joined.Mng} (hop : ∀ g, (opn g).ct = CT)
    (hTG : Inox.Rules.TysGraph opn G D O R.program (L.sig R).cmap CF L.tys)
    {fn : Bool} (hRH : RefsOn noGraph O R.program (fun _ => true) fn) (hBI : InvsBool O R.program)
    (hIH : InvsOn noGraph O R.program) (hLE : LowerEval G O P R L C Cd CT)
    (hWA : ∀ g e, witTypedAsm R L g e = true → ∃ N : Int, ∀ m, N ≤ m →
      feval_boolA (asmC G O P) G O P m env' (.FunctionInvocation g [] [e]) = .Ok true) :
    TypGuardsOk G O P R.program (L.sig R) C Cd CT B0 env' (typGuards R L) := by
  intro Γ x T g h vars hEnv v bsE hv ht
  rcases Bool.or_eq_true_iff.mp h with h | h
  swap
  · split at h
    · exact hWA _ _ h
    · cases h
  exact unfTypingOk_holds hO hTW hCF hop hTG hRH hBI hIH hEnv hLE (ps := []) (fun _ h => by cases h) 40 _ T none g h v bsE
    (fun A m => by simp only [fevalA, env_vars, hv]) ht (fun _ _ h => by cases h)

end Unfolded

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
          (decArgs (L.decs O cd R c ((L.la.lookup c).getD [])) ws)))))) := by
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

/-- The second of related environments has values of the variables of which the first has. -/
theorem envRel_bound {R : Ty → Value → Value → Prop} {Γ : List (Id × Ty)} {vs1 vs2 : List Binding}
    (h : EnvRel R Γ vs1 vs2) (hb : ∀ p ∈ Γ, ∃ a, lookup_var vs1 p.1 = .Ok a) :
    ∀ p ∈ Γ, ∃ a, lookup_var vs2 p.1 = .Ok a := by
  intro p hp
  obtain ⟨T, hT⟩ : ∃ T, ibVarTy Γ p.1 = some T := by
    clear h hb
    induction Γ with
    | nil => cases hp
    | cons q Γ ih =>
      simp only [ibVarTy]
      split
      · exact ⟨_, rfl⟩
      · next hne => exact ih ((List.mem_cons.mp hp).resolve_left fun e => hne (e ▸ rfl))
  rcases h _ _ hT with ⟨_, a, _, h2, _⟩ | ⟨h1, _⟩
  · exact ⟨a, h2⟩
  · obtain ⟨a, ha⟩ := hb p hp
    rw [h1] at ha; cases ha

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
    (hR : ByResults.on → ResultsOk O R.program)
    {Γ : List (Id × Ty)} {e : Expr} {Ts : List Ty} {U : Ty}
    (hw : LamWf R Γ e (.FunctionType Ts U)) {vs1 vs2 : List Binding}
    (hb : ∀ p ∈ Γ, ∃ a, lookup_var vs1 p.1 = .Ok a)
    (hv : EnvRel (fun T a b => SelfT O R.program T a ∧
      chainCodeT O R.program T a = chainCodeT O R.program T b) Γ vs1 vs2)
    {tys : List TypeBinding} {n : Int} {v : Value}
    (h : eval O R.program true n (.Env tys vs1) e = .Ok v) :
    (FunPlain O R (.FunctionType Ts U) v ∧
      (ByResults.on → PerS O R.program (erase (.FunctionType Ts U)) v v)) ∧ ∃ m v', eval O R.program true m (.Env [] vs2) e = .Ok v' ∧
      linkCd O R.program (.FunctionType Ts U) v = linkCd O R.program (.FunctionType Ts U) v' := by
  obtain ⟨hc, gt, hgt, hT, hs⟩ := hw
  obtain ⟨ht, m, v', hv', he⟩ := (let_val (P := R.program) hO hTW (gtOk_of_instances_ok hgt) hc hT
    (evalSame_of_lamWf hO hTW hR hgt hc hT hs)
    (ctxBound_erase (ctxBound_captured hc hb))
    (ctxBound_erase (ctxBound_captured hc (envRel_bound hv hb))) (envRel_erase hv)).1 h
  rw [erase_erase] at ht he
  exact ⟨⟨⟨rfl, ht.tcv⟩, ht.per⟩, m, v', hv', he⟩

/-- The function value of a type-checked lambda with lets around it (`letsFn`) is of its type, and
has one code in environments of values of the same codes. -/
theorem lamWf_letsFn {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hR : ByResults.on → ResultsOk O R.program)
    {Γ : List (Id × Ty)} {ds : List (Id × Expr)} {ps : List Param} {b : Expr} {Ts : List Ty} {U : Ty}
    (hw : LamWf R Γ (Inox.Lowered.letsE ds (.Lambda ps b)) (.FunctionType Ts U))
    (hw' : LamWf R Γ (.Lambda ps (Inox.Lowered.letsE ds b)) (.FunctionType Ts U))
    {vs1 vs2 : List Binding} (hb : ∀ p ∈ Γ, ∃ a, lookup_var vs1 p.1 = .Ok a)
    (hv : EnvRel (fun T a b => SelfT O R.program T a ∧
      chainCodeT O R.program T a = chainCodeT O R.program T b) Γ vs1 vs2) :
    (FunPlain O R (.FunctionType Ts U) (letsFn O R.program ds ps b vs1) ∧
      (ByResults.on → PerS O R.program (erase (.FunctionType Ts U)) (letsFn O R.program ds ps b vs1)
        (letsFn O R.program ds ps b vs1))) ∧
      linkCd O R.program (.FunctionType Ts U) (letsFn O R.program ds ps b vs1) =
        linkCd O R.program (.FunctionType Ts U) (letsFn O R.program ds ps b vs2) := by
  obtain ⟨hc, gt, hgt, hT, hs⟩ := hw
  obtain ⟨hc', gt', hgt', hT', hs'⟩ := hw'
  obtain ⟨ht, he⟩ := letsFn_code (P := R.program) hO hTW (gtOk_of_instances_ok hgt)
    (gtOk_of_instances_ok hgt') hc hT hc' hT' (evalSame_of_lamWf hO hTW hR hgt hc hT hs)
    (evalSame_of_lamWf hO hTW hR hgt' hc' hT' hs') (ctxBound_erase (ctxBound_captured hc hb))
    (ctxBound_erase (ctxBound_captured hc' hb))
    (ctxBound_erase (ctxBound_captured hc (envRel_bound hv hb)))
    (ctxBound_erase (ctxBound_captured hc' (envRel_bound hv hb))) (envRel_erase hv)
  rw [erase_erase] at ht he
  exact ⟨⟨⟨rfl, ht.tcv⟩, ht.per⟩, he⟩

/-- `CodeTy` of a closure of a lambda of the link. -/
theorem codeTy_lam {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {L : Link} {c h : Id} {ps : List Param} {b : Expr} {T : Ty} {w : Value}
    (hT : L.appTy R h = some T)
    (hv : FunPlain O R T w ∧ (ByResults.on → PerS O R.program (erase T) w w))
    (hl : (c, ps, b, h) ∈ L.lm ++ (L.lc ++ L.lf)) : CodeTy O R L h w := by
  obtain ⟨hv, hs⟩ := hv
  refine ⟨_, hT, hv, fun hc E => ?_, hs⟩
  rcases clTyped_spec hc with ⟨hP, T', hT', hTU⟩ | ⟨-, hc⟩
  · obtain rfl : T = T' := Option.some.inj (hT.symm.trans hT')
    exact has_type_of_funPlain hO hTW hP hTU hv E
  · exact absurd rfl (hc _ hl)

/-- `CodeTy`, whatever the dispatcher `g` is: Inox gives `w` its type in every environment, unless the
function values of this type needn't terminate (`InputRead.loose`). -/
def CodeTyE (O : Oracle) (R : InputRead) (L : Link) : Vals where
  code g w := ∃ T, L.appTy R g = some T ∧ FunPlain O R T w ∧
    (R.loose T = false → ∀ E, O.has_type R.program (.Env [] E) w (erase T) = true)

theorem CodeTyE.codeTy {O : Oracle} {R : InputRead} {L : Link} [PerLink O R L] (g : Id) (w : Value) :
    CodeTyE O R L g w → CodeTy O R L g w :=
  fun ⟨_, hT, h1, h2⟩ => codeTy_of_typed hT h1 h2

/-- `Has` is monotone in the predicate of the function values. -/
theorem has_cd_mono
    {Tk : Id → List Ty → Option (Id × List LK)}
    {Cd1 Cd2 : Vals}
    (h : ∀ g w, Cd1 g w → Cd2 g w) (hd : ∀ v, Cd1.data v → Cd2.data v) :
    ∀ {k v}, Inox.Lowered.Has Tk Cd1 k v → Inox.Lowered.Has Tk Cd2 k v := by
  intro k v hv
  induction hv with
  | int n => exact .int n
  | prim hp => exact .prim hp
  | any x => exact .any x
  | tupleNil => exact .tupleNil
  | tupleCons _ _ ih1 ih2 => exact .tupleCons ih1 ih2
  | data hc _ hv ih => exact .data hc ih (hd _ hv)
  | code hc => exact .code (h _ _ hc)
  | wrap i => exact .wrap i
  | tupd _ ih => exact .tupd ih
  | bool b => exact .bool b
  | truth p env => exact .truth p env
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

/-- The classes speak of the function values of `CodeTy`. -/
theorem codeTy_val {O : Oracle} {R : InputRead} {L : Link} {g : Id} {w : Value}
    (h : CodeTy O R L g w) : CVal O R.program (erase (L.dTy R g)) w := by
  obtain ⟨T, hT, hp, -, hs⟩ := h
  have h : CVal O R.program (erase T) w := ⟨hp.2, hs⟩
  simpa only [Link.dTy, hT, Option.getD_some] using h

/-- The function values of `CodeTy` are closures. -/
theorem codeTy_clo {O : Oracle} {R : InputRead} {L : Link} {g : Id} {w : Value}
    (h : CodeTy O R L g w) : ∃ ps b e, w = .ClosureV ps b e :=
  funPlain_closure h.choose_spec.2.1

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

/-- The type that `Link.laTy` gives a variable that `Link.capG` doesn't read as a function value is
the integers, or one of `Link.argN`. -/
theorem laTy_argN {R : InputRead} {L : Link} {c x : Id} {T : Ty} (hg : L.capG R c x = none)
    (hT : L.laTy R c x = some T) : T = L.ltTy c x ∧ (T = .IntegerType ∨
      (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true ∧
        L.argN R T = true) := by
  simp only [Link.laTy, hg] at hT
  cases hl : L.lt.lookup (c, x) with
  | none =>
    simp only [hl, Option.some.injEq] at hT
    subst hT
    exact ⟨by simp [Link.ltTy, hl], .inl rfl⟩
  | some T' =>
    simp only [hl] at hT
    split at hT
    · next hc =>
      cases hT
      exact ⟨by simp [Link.ltTy, hl], .inr (by simpa only [Link.capTy, Bool.and_eq_true] using hc)⟩
    · cases hT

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

/-- Values of the kinds of `eqKindT` that are lowered to the same value are equal. -/
theorem capInj_link {R : InputRead} {L : Link} {Ps P : Program} (hC : Ctors Ps P (L.sig R)) :
    Inox.Lowered.CapInj (L.sig R) := by
  refine ⟨hC.ctorInj, fun c s tps ks hc hs => ?_, hC.targs⟩
  have e : (L.sig R).injSorts = (L.injList R).contains := rfl
  rw [e] at hs ⊢
  exact kinds_all hc hs (keptList_spec (chk := eqKind) hs).2

/-- The decoded values of the variables that a lambda of the link captures, with the values of
the variables: values of one class, as one value of the query, or one code, stands for both. -/
theorem lamArgs_dec {R : InputRead} {L : Link} [PerLink O R L] {c : Id} {vars : List Binding}
    {cd : Ty → Value → Int} (hC : ClassCodes O R.program cd)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' → (L.sig R).cmap d tps' = some c' → c = d)
    (hcl : L.CloSorts R (L.cloSorts R)) :
    ∀ {as : List (Id × Id)} {ws : List Value}, (∀ p ∈ as, LaW R L c p) →
      List.Forall₂ (fun p v => ∃ w, lookup_var vars p.1 = .Ok w ∧
        Inox.Lowered.LamArgV (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L) c
          p.1 w v) as ws →
      List.Forall₂ (fun p d => ∃ u, lookup_var vars p.1 = .Ok u ∧
          (L.capG R c p.1 = none ∧ (∃ T, L.laTy R c p.1 = some T ∧ CVal O R.program (erase T) u ∧
              CSame O R.program (erase T) u d) ∨
            ∃ g, L.capG R c p.1 = some g ∧ CodeTy O R L g u ∧ ∃ j,
              TypedCodeOf O R.program cd (L.dTy R g) u j ∧
                TypedCodeOf O R.program cd (L.dTy R g) d j))
        as (decArgs (L.decs O cd R c as) ws)
  | [], [], _, .nil => by simp [decArgs, Link.decs]
  | p :: as, v :: ws, hw, .cons ⟨w, hlw, hH, hvk⟩ hr => by
    refine .cons ⟨w, hlw, ?_⟩
      (lamArgs_dec hC hK hcl (fun q hq => hw q (List.mem_cons_of_mem _ hq)) hr)
    have hp := hw p List.mem_cons_self
    cases hs : L.capG R c p.1 with
    | none =>
      obtain ⟨T, hT⟩ : ∃ T, L.laTy R c p.1 = some T := by
        rcases hp with ⟨-, h⟩ | ⟨g, _, _, hg, -⟩
        · exact Option.isSome_iff_exists.mp h
        · rw [hs] at hg; cases hg
      obtain ⟨rfl, hTN⟩ := laTy_argN hs hT
      have hk : (L.sig R).lamKind c p.1 = argK L.τ (L.ds R) (L.cg R) (L.ltTy c p.1) := by
        simp only [Link.sig, hs]
      rw [hk] at hH hvk
      have hex : ∃ u v', Has (L.sig R).cmap.kinds (CodeTy O R L)
          (argK L.τ (L.ds R) (L.cg R) (L.ltTy c p.1)) u ∧
          VK (L.sig R).cmap (codesT O R.program cd) (argK L.τ (L.ds R) (L.cg R) (L.ltTy c p.1))
            u v' (linkCT O cd R L) ∧ canonD v' = canonD v := ⟨w, v, hH, hvk, rfl⟩
      obtain ⟨v', hd⟩ := hex.choose_spec
      refine .inl ⟨rfl, _, hT, ?_⟩
      simp only [Link.dec, hs, decodeK, dite_eq_left hex]
      generalize hex.choose = d at hd
      rcases hTN with hI | ⟨hS, hN⟩
      · rw [hI] at hH hvk hd ⊢
        cases hH with | int i =>
        obtain ⟨hHd, hvd, hce⟩ := hd
        cases hHd with | int i' =>
        cases vk_primLike_eq rfl hvk
        cases vk_primLike_eq rfl hvd
        simp only [canonD, Value.IntV.injEq] at hce
        subst hce
        have ht : ∀ i, CVal O R.program .IntegerType (.IntV i) := fun _ =>
          val_fo (by simp [FoTy, foTy]) (.base rfl)
        exact ⟨ht _, .step (cstep_self (ht _).selfT)⟩
      · have hp := fun on => PerLink.cap (O := O) on _ _ _ hT
        have h1 := argN_val hS hcl hN hp hH
        exact ⟨h1, argN_csame hK hC hS hN ⟨(argN_of_has hS hcl hN hH).1, h1⟩
          ⟨(argN_of_has hS hcl hN hd.1).1, argN_val hS hcl hN hp hd.1⟩ hvk hd.2.1 hd.2.2.symm⟩
    | some g =>
      -- the code of a function value, in either reading
      have hcode : CodeTy O R L g w ∧ ∃ j B,
          codesAt (linkCT O cd R L) g (codesT O R.program cd) j = some B ∧ B w ∧
          L.dec O cd R c p.1 v = decodeT O R.program cd (L.dTy R g) j := by
        cases hn : L.fnT.lookup g with
        | none =>
          have hk : (L.sig R).lamKind c p.1 = .code g := by simp only [Link.sig, hs, hn]
          rw [hk] at hH hvk
          cases hH with | code hcd =>
          obtain ⟨ps, b, e, rfl⟩ := codeTy_clo hcd
          obtain ⟨_, _, _, j, B, h, rfl, hj, hb⟩ := Inox.Lowered.vk_code_clo hvk
          cases h
          exact ⟨hcd, j, B, hj, hb, by simp only [Link.dec, hs]⟩
        | some n =>
          have hk : (L.sig R).lamKind c p.1 = .fn g n := by simp only [Link.sig, hs, hn]
          rw [hk] at hH hvk
          cases hH with | fn hcd =>
          obtain ⟨ps, b, e, rfl⟩ := codeTy_clo hcd
          simp only [VK] at hvk
          obtain ⟨j, qs, hvr, rfl, -, -⟩ := hvk
          cases hvr with
          | mk hj hb => exact ⟨hcd, j, _, hj, hb, by simp only [Link.dec, hs, mkClo]⟩
      obtain ⟨hcd, j, B, hj, hb, hd⟩ := hcode
      have hu : TypedCodeOf O R.program cd (L.dTy R g) w j := ⟨codeOf_codesAt hj hb, codeTy_val hcd⟩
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
          (decArgs (L.decs O cd R c ((L.la.lookup c).getD [])) ws))))) := by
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
          (decArgs (L.decs O cd R c ((L.la.lookup c).getD [])) ws)))))) := by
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
  have h := has_data_of_ofTy (Cd := CodeTy O R L) (List.all_eq_true.mpr hS) hK (fun _ _ _ _ _ _ => trivial) hx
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
  have h := List.all_eq_true.mp (fnSorts_ok L R) i (by simpa [Link.fnSort] using h)
  unfold Link.fnSortOk at h
  have h := (Bool.and_eq_true_iff.mp h).1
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
theorem dataHas_link {O : Oracle} {R : InputRead} {L : Link} {D : List Data} {CT : DCodes}
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' →
      (L.sig R).cmap d tps' = some c' → c = d)
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors D L.μ = true) :
    DataHas cd (CodeTy O R L) (L.sig R).cmap (codesT O R.program cd) CT R.ctors R.sorts
      L.τ L.τs L.μ (L.ds R) :=
  dataHas_of (K := (L.sig R).cmap) hdm (P := fun s => !L.rich s) (codesT_code _) codesT_plain (sig_plain L R)
    (fun _ _ h => codeTy_clo h)
    (fun _ hs => (elemData_spec hs).2.2) (fun _ hs => dataKind_notRich (elemData_spec hs).1.1)
    (fun _ hs _ hx => elemData_has hs hx) (fun _ hs _ hx => elemData_noClo hs hx)
    fun _ _ hs => ⟨fun _ hx => rich_has hs (fun _ _ _ _ _ _ => trivial) hx, fun _ hy => rich_vk hK codesT_plain hs hy⟩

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

/-- A value of a sort of `dataKind`, at the type arguments of the instance that is matched, is of
the kind of the values of the sort. -/
theorem has_dataKind {L : Link} {R : InputRead} {Cd : Vals} {i s : Id} {Us : List Ty}
    {v : Value} (hdk : L.dataKind R i = true)
    (hi : L.instIs R i s Us = true) (hCd : HasData R.ctors R.sorts Cd)
    (hv : OfTy R.ctors R.sorts (.ADTType s Us) v) : Has (L.sig R).kinds Cd (.data i) v := by
  simp only [Link.dataKind, Bool.and_eq_true, List.all_eq_true] at hdk
  obtain ⟨⟨hsS, hS⟩, hκc⟩ := hdk
  have hK := dataSorts_hK hS hκc
  obtain ⟨hnm, hsrt, htp⟩ := instIs_spec hi
  have h := has_data_of_ofTy (Cd := Cd) (List.all_eq_true.mpr hS) hK hCd hv
    (by simpa [PlainFieldE, Link.ins, hnm, hsrt, ← htp] using hsS)
  simpa [fieldKindOfTy, Link.ins, hnm] using h

/-- A value of an instance of `dataKind` has no function values in it. -/
theorem dataKind_noClo {L : Link} {R : InputRead} {Cd : Vals} {i : Id} {v : Value}
    (hdk : L.dataKind R i = true) (h : Has (L.sig R).kinds Cd (.data i) v) :
    contains_function v = false := by
  simp only [Link.dataKind, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hdk
  obtain ⟨⟨hsS, hS⟩, -⟩ := hdk
  exact has_noClo (dataSorts_kinds_noClo hS) h (.data hsS)

/-- A value of a sort of `fnSort` that Inox types, at type arguments that mention no variable, is of the
kind of its sort, and lowered at its type to a value that respects the codes of the link. -/
theorem fnSort_of_has_type {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) {r : TermSteps} {L : Link}
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true) {i s : Id} {Us : List Ty}
    {vars : List Binding} {v : Value} {n : Nat}
    (hfn : L.fnSort R i = true) (hi : L.instIs R i s Us = true)
    (hcl : ∀ U ∈ Us, closedIn n [] U = true) (hUs : R.total = true → R.looseArgs = false → erase_all Us = Us)
    (ht : O.has_type R.program (.Env [] vars) v (.ADTType s Us) = true) :
    Has (L.sig R).kinds (CodeTyE O R L) (.data i) v ∧ ∀ (cd : Ty → Value → Int) (CT : DCodes),
      L.Takes R cd CT → ∀ T : Ty, erase T = erase (.ADTType s Us) → DF (L.sig R).cmap CT (.data i) v
        (lowerT R.ctors R.sorts cd (L.sig R).ctors T v) := by
  have h := has_fnSorts (Cd := CodeTyE O R L) (fnSort_dataSorts hfn) (fnFam_ok L R i)
    (fun hs ha hk hty => fnSort_disp hψ hs ha hk hty)
    (fnStep_typed (Cd := CodeTyE O R L) hO hTW (fnSort_dataSorts hfn) (fun _ _ _ _ _ _ _ => trivial) fun _ _ _ h1 h2 h3 => ⟨_, h1, h2, h3⟩) _
    (Nat.lt_succ_self _) (T := .ADTType s Us) (fnFam_self hfn) rfl hi
    ⟨closedAt_of (n := n + 1) (by simpa only [closedIn, List.all_eq_true] using hcl),
      fun h ha => by rw [erase_adt, hUs h ha], _, ht⟩
  exact h

/-- What the results of function values whose applications call a function of Logos satisfy at their
type `U`, and their components at theirs: they are of the type, and Inox types them, or the functions
of Logos that apply the function values inside of them whose function values Inox types are of types
of `typedTy`, where functions are partial. -/
def ResTy (O : Oracle) (R : InputRead) (L : Link) (U : Ty) (v : Value) : Prop :=
  CVal O R.program (erase U) v ∧
    ((∀ E, O.has_type R.program (.Env [] E) v (erase U) = true) ∨
      ∀ g ∈ L.compGs R U, L.clTyped R g = true →
        R.total = false ∧ ∃ T, L.appTy R g = some T ∧ typedTy R.ctors R.sorts (erase T) = true)

/-- The functions that apply the function values inside of a component of a tuple. -/
theorem compGs_tuple {L : Link} {R : InputRead} {Ts : List Ty} {T : Ty} {g : Id} (hT : T ∈ Ts)
    (h : g ∈ L.compGs R T) : g ∈ L.compGs R (.TupleType Ts) := by
  simp only [Link.compGs, List.mem_append, tyGs, collFn, kindGs] at h ⊢
  refine h.imp (tysGs_mem hT) fun h => ?_
  split at h
  · next hc => simp only [collFns_mem hT hc, ↓reduceIte]; exact kindsGs_mem hT h
  · cases h

theorem resTys_of {O : Oracle} {R : InputRead} {L : Link} : ∀ {Ts : List Ty} {vs : List Value},
    CVals O R.program (erase_all Ts) vs →
      ((∀ E, List.Forall₂ (fun v t => O.has_type R.program (.Env [] E) v t = true) vs (erase_all Ts)) ∨
        ∀ T ∈ Ts, ∀ g ∈ L.compGs R T, L.clTyped R g = true →
          R.total = false ∧ ∃ T, L.appTy R g = some T ∧ typedTy R.ctors R.sorts (erase T) = true) →
      List.Forall₂ (fun v T => ResTy O R L T v) vs Ts
  | [], _, h, _ => by simp only [erase_all] at h; cases h.1; exact .nil
  | T :: Ts, [], h, _ => by simp only [erase_all] at h; cases h.1
  | T :: Ts, _ :: _, h, h2 => by
    simp only [erase_all] at h h2
    obtain ⟨h, hs⟩ := vals_cons h
    refine .cons ⟨h, h2.imp (fun h E => ?_) fun h => h T (.head _)⟩
      (resTys_of hs (h2.imp (fun h E => ?_) fun h T hT => h T (.tail _ hT)))
    · cases h E with | cons h _ => exact h
    · cases h E with | cons _ h => exact h

/-- A function value of `ResTy` is one of the function of Logos that applies it. -/
theorem codeTy_of_resTy {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {L : Link} {g : Id} {T U : Ty} {v : Value} (hT : L.appTy R g = some T) (ha : isArrow T = true)
    (he : erase T = erase U) (h : CVal O R.program (erase U) v)
    (h2 : (∀ E, O.has_type R.program (.Env [] E) v (erase U) = true) ∨ (L.clTyped R g = true →
      R.total = false ∧ ∃ T, L.appTy R g = some T ∧ typedTy R.ctors R.sorts (erase T) = true)) :
    CodeTy O R L g v := by
  have hp : FunPlain O R T v := ⟨ha, he ▸ h.1⟩
  refine ⟨T, hT, hp, fun hc => ?_, he ▸ h.2⟩
  rcases h2 with h2 | h2
  · rw [he]; exact h2
  · obtain ⟨hR, T', hT', ht⟩ := h2 hc
    obtain rfl : T = T' := Option.some.inj (hT.symm.trans hT')
    exact has_type_of_funPlain hO hTW hR ht hp

theorem isArrow_of_fnFieldOk {R : InputRead} {σ : List (Id × Ty)} {T : Ty}
    (h : fnFieldOk R σ T = true) : isArrow (fnFieldTy (arrowAt σ T)) = true := by
  simp only [fnFieldOk, Bool.and_eq_true] at h
  revert h
  cases fnFieldTy (arrowAt σ T) <;> simp [isArrow]

/-- The results of function values are as `resOk_vk` asks. -/
theorem resTyped_link {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {r : TermSteps} {L : Link} [PerLink O R L] (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true) :
    ResTyped cd (CodeTy O R L) (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L) R.ctors
      R.sorts (L.cg R) (L.resData R) (ResTy O R L) where
  tup := fun {Ts vs} ⟨h1, h2⟩ => by
    simp only [erase] at h1 h2
    obtain ⟨xs, hx, h1⟩ := val_tuple h1
    cases hx
    refine resTys_of h1 (h2.imp (fun h E => ?_) fun h T hT g hg => h g (compGs_tuple hT hg))
    obtain ⟨xs, hx, h⟩ := (Inox.Lowered.has_type_tuple hO hTW).mp (h E)
    cases hx
    exact h
  ref := fun ⟨h1, h2⟩ => by
    rw [erase_refinement] at h1 h2
    exact ⟨h1, h2⟩
  fn := fun {T g ps b e} ha hg ⟨h1, h2⟩ => by
    obtain ⟨Ts', U', hT', he, -⟩ := fnTyGraph_cg hg
    refine ⟨codeTy_of_resTy hO hTW hT' rfl he h1 (h2.imp id fun h => h g ?_),
      codesAt_cd (linkCT_takes (O := O)) (by simp only [Link.dTy, hT', Option.getD_some]; exact he.symm) _⟩
    cases T <;> simp only [isArrow, Bool.false_eq_true] at ha <;> simp [Link.compGs, tyGs, hg]
  dat := fun {s Us i v} hc hv ⟨h1, h2⟩ => by
    have hCd : ∀ g v, CodeTy O R L g v → ∃ ps b e, v = .ClosureV ps b e := fun _ _ h => codeTy_clo h
    obtain ⟨hi, hdk | ⟨hfn, hcl⟩⟩ := resData_spec hc
    · have hh := has_dataKind (Cd := CodeTy O R L) hdk hi (fun _ _ _ _ _ _ => trivial) hv
      exact ⟨hh, fun hr => vk_of_vr_df codesT_plain (sig_plain L R) hCd (dataKind_notRich hdk) hr hh (.noClo (dataKind_noClo hdk hh))⟩
    · have ⟨hh, hdf⟩ : Has (L.sig R).kinds (CodeTy O R L) (.data i) v ∧
          DF (L.sig R).cmap (linkCT O cd R L) (.data i) v
            (lowerT R.ctors R.sorts cd (L.sig R).ctors (.ADTType s Us) v) := by
        rcases h2 with h2 | h2
        · rw [erase_adt] at h2
          obtain ⟨hnm, hsrt, htp⟩ := instIs_spec hi
          have h := fnSort_of_has_type hO hTW hψ hfn (Us := erase_all Us)
            (by unfold Link.instIs; rw [erase_all_erase_all, hnm, hsrt, ← htp]; simp [Inox.Lowered.tysEqB_refl])
            (List.all_eq_true.mp hcl) (fun _ _ => erase_all_erase_all _) (h2 [])
          exact ⟨has_cd_mono CodeTyE.codeTy (fun _ h => h) h.1, h.2 cd _ linkCT_takes _ (by simp only [erase_adt, erase_all_erase_all])⟩
        · have h := has_fnSorts (Cd := CodeTy O R L) (fnSort_dataSorts hfn) (fnFam_ok L R i)
            (fun hs ha hk hty => fnSort_disp hψ hs ha hk hty)
            (fnStep_val (fnSort_dataSorts hfn) (fun j hj g hg σ T0 w hok hT hw =>
              codeTy_of_resTy hO hTW hT (isArrow_of_fnFieldOk hok) rfl hw (.inr (h2 g (by
                obtain ⟨hnm, -, -⟩ := instIs_spec hi
                refine List.mem_append_left _ ?_
                simp only [tyGs, Link.fieldGs, hnm, hfn, Bool.not_true, Bool.false_eq_true,
                  ↓reduceIte, List.mem_flatMap]
                exact ⟨j, hj, hg⟩)))) (fun _ _ _ _ _ _ => trivial)) _
            (Nat.lt_succ_self _) (T := .ADTType s Us) (fnFam_self hfn) rfl hi ⟨h1, _, rfl, hv⟩
          exact ⟨h.1, h.2 cd _ linkCT_takes _ rfl⟩
      exact ⟨hh, fun hr => vk_of_vr_df codesT_plain (sig_plain L R) hCd (fnSort_notRich hfn) hr hh hdf⟩

/-- The function values of a type with a graph are related to their codes by the kind of the graph. -/
theorem cgFn_vk {O : Oracle} {R : InputRead} {L : Link} (F : Ty) (g : Id)
    (ps : List Param) (b : Expr) (e : Env) (h : L.cgFn R (erase F) = some g) :
    VK (L.sig R).cmap (codesT O R.program cd) (.code g) (.ClosureV ps b e)
      (.IntV (cd F (.ClosureV ps b e))) (linkCT O cd R L) := by
  obtain ⟨_, hB0, hb0⟩ := codesAt_cd (linkCT_takes (O := O)) (cd := cd) (R := R) (L := L) (h := g)
    (T := F) (cgFn_dTy h) (.ClosureV ps b e)
  exact vk_code_of hB0 hb0

/-- The values of the types that `Link.fnK` gives a kind are of the kind, where Inox types them, or the
functions of Logos that apply the function values inside of them whose function values Inox types are
of types of `typedTy`, where functions are partial. -/
theorem fnK_code {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) {L : Link}
    {T : Ty} {k : LK} (h : L.fnK R T = some k) {x : Value} (hx : OfTy R.ctors R.sorts T x)
    (ht : CVal O R.program (erase T) x)
    (h2 : TyAt O R T x ∨ ∀ g ∈ kindGs (L.cg R) (L.kfGs R) T, L.clTyped R g = true →
      R.total = false ∧ ∃ T, L.appTy R g = some T ∧ typedTy R.ctors R.sorts (erase T) = true) :
    Has (L.sig R).kinds (CodeTy O R L) k x := by
  cases hk : L.kfIn R with
  | false =>
    exact fnK_has_val h (fun _ _ _ _ _ h ht => codeTy_cgFn hO hTW hk h (by rwa [erase_erase]))
      (fun _ _ _ _ _ _ => trivial) hx ht
  | true =>
    obtain ⟨hkf, h1, -⟩ := fnK_spec h
    refine kA_hasH ((partsH_innerAt hO hTW hk hkf).and (partsH_val (P := R.program) (kindsF_link hkf)))
      (kindsF_link hkf) (fun F g ps b e hg hv => ?_)
      (fun _ _ _ _ _ _ => trivial) _ x _ (Nat.lt_succ_self _) hx ⟨⟨ht.1, h2⟩, ht⟩ h1
    obtain ⟨⟨-, hv2⟩, hv⟩ := hv
    obtain ⟨hg, -⟩ := Option.filter_eq_some_iff.mp hg
    obtain ⟨Ts, U, hT, he, -⟩ := fnTyGraph_cg hg
    rw [erase_erase] at he
    refine codeTy_of_resTy hO hTW hT rfl he hv ?_
    by_cases hc : L.clTyped R g = true
    · have hF : isFnTy F = true := by rw [← isFnTy_erase_eq, ← he]; rfl
      refine hv2.imp (fun h => h.has_type_fn hO hTW hF ?_) fun h => h g (kindGs_fn hF hg)
      rw [← loose_erase he]; exact clTyped_loose hc hT
    · exact .inr fun h => absurd h hc

/-- The values that Inox gives a type of `Link.gk` are ones that the classes speak of. -/
theorem gk_val {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) {L : Link}
    [PerLink O R L] {T : Ty} {k : LK} (h : L.gk R T = some k) {E : List Binding} {v : Value}
    (ht : O.has_type R.program (.Env [] E) v T = true) : CVal O R.program (erase T) v := by
  have htc := tcv_of_clTy hO hTW (gk_spec h).1 ht
  refine ⟨htc, fun on => ?_⟩
  unfold Link.gk at h
  obtain ⟨hc, -⟩ := Option.ite_none_right_eq_some.mp h
  simp only [Bool.and_eq_true, Bool.or_eq_true, PerLink.qtOn (O := O) (R := R) (L := L) on, Bool.not_true,
    Bool.false_eq_true, false_or] at hc
  rcases hc.2 with hf | ⟨he, hT⟩
  · exact (val_fo (P := R.program) hf htc).2 on
  · rw [Inox.Lowered.tyEq_eq _ _ _ he]
    exact (((PerLink.res (L := L) on).told _ hT _ v).1 ht).2 on

/-- The values that Inox gives a type `T'` are of the kind of the type `T` of the same erasure that they
are lowered along, where `Link.innerTy` holds. -/
theorem innerTy_has {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {L : Link} [PerLink O R L] {T' T : Ty} {k : LK} (hf : L.fnK R T = some k) (hi : L.innerTy R T' T = true)
    (he : erase T' = erase T) {x : Value} {E : List Binding} (hc : CVal O R.program (erase T) x)
    (ht : O.has_type R.program (.Env [] E) x T' = true) :
    Has (L.sig R).kinds (CodeTy O R L) k x := by
  simp only [Link.innerTy, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.and_eq_true,
    Option.any_eq_true] at hi
  rcases hi with (hk | hi) | hi
  · exact fnK_has_val hf (fun _ _ _ _ _ h ht => codeTy_cgFn hO hTW hk h (by rwa [erase_erase]))
      (fun _ _ _ _ _ _ => trivial) (ofTy_of_tcv hc.1) hc
  · exact fnK_code hO hTW hf (ofTy_of_tcv hc.1) hc (.inl ⟨E, T', he, hi, ht⟩)
  · exact fnK_code hO hTW hf (ofTy_of_tcv hc.1) hc
      (.inr fun g hg hcl => (hi g hg).resolve_left (by simp [hcl]))

/-- The values that Inox gives a type that is lowered along itself (`Link.gk`) are of its kind. -/
theorem gk_has {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) {L : Link}
    [PerLink O R L] {T : Ty} {k : LK} (h : L.gk R T = some k) {x : Value} {E : List Binding}
    (ht : O.has_type R.program (.Env [] E) x T = true) :
    Has (L.sig R).kinds (CodeTy O R L) k x :=
  innerTy_has hO hTW (gk_spec h).2.2.1 (gk_inner h) rfl (gk_val hO hTW h ht) ht

/-- The results of function values that are lowered along their types are as `resOk_vk` asks. -/
theorem lowRes_link {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {L : Link} (hK : ∀ c tps d tps' c', (L.sig R).ctors c tps = some c' →
      (L.sig R).ctors d tps' = some c' → c = d) :
    LowRes cd (CodeTy O R L) (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L) R.ctors
      R.sorts L.τ L.τs L.μ (L.ds R) (ResTy O R L) where
  has hk hr hp := fnK_code hO hTW (lowK_spec hk) hr hp.1 (hp.2.imp (fun h => tyAt_erase (h [])) fun h g hg =>
    h g (by simp only [Link.compGs, lowK_coll hk, ite_true, List.mem_append]; exact .inr hg))
  vk hk hr hw he := fnK_vk_right hK (lowK_spec hk) cgFn_vk (rep_self hr) (rep_self hw) he

set_option maxHeartbeats 400000 in
/-- Inox types the results `v` of a function value of `CodeTy`, where a function `g` that applies such
results, or function values inside of them (`Link.resSrc`), is of `Link.resIn`: it types the function
value and its arguments. -/
theorem has_type_res {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {L : Link} {g g' : Id} {w v : Value} {Ts : List Ty} {U : Ty} {xs : List Value} {n : Int}
    (hT : L.appTy R g' = some (.FunctionType Ts U))
    (hw : L.clTyped R g' = true →
      ∀ E, O.has_type R.program (.Env [] E) w (erase (.FunctionType Ts U)) = true)
    (hs : L.resSrc R g g' = true) (hm : g' ∈ L.resGs)
    (hxs : List.Forall₂ (ArgT O R (L.argTyped R)) xs Ts)
    (hv : apply O R.program true n w xs = .Ok v) (h : L.resIn R (L.typedGs R) g = true)
    (E : List Binding) : O.has_type R.program (.Env [] E) v (erase U) = true := by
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
  exact apply_has_type_tw hO hTW hwt (have_types_argAsIs hO hTW hTs hxs) hv

/-- A result `v` of a function value of `CodeTy` is one of a function `g` that applies such results
(`Link.resSrc`). -/
theorem codeTy_res {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {L : Link} {g g' : Id} {w v : Value} {Ts : List Ty} {U T : Ty} {xs : List Value} {n : Int}
    (hT : L.appTy R g' = some (.FunctionType Ts U))
    (hw : L.clTyped R g' = true →
      ∀ E, O.has_type R.program (.Env [] E) w (erase (.FunctionType Ts U)) = true)
    (hs : L.resSrc R g g' = true) (hm : g' ∈ L.resGs)
    (hxs : List.Forall₂ (ArgT O R (L.argTyped R)) xs Ts)
    (hv : apply O R.program true n w xs = .Ok v) (hgT : L.appTy R g = some T)
    (he : erase T = erase U) (hp : FunPlain O R T v)
    (hr : ByResults.on → PerS O R.program (erase T) v v) : CodeTy O R L g v := by
  refine ⟨T, hgT, hp, fun h => ?_, hr⟩
  rcases clTyped_spec h with ⟨hP, T', hT', hTU⟩ | ⟨h, -⟩
  · obtain rfl : T = T' := Option.some.inj (hgT.symm.trans hT')
    exact has_type_of_funPlain hO hTW hP hTU hp
  · rw [he]; exact has_type_res hO hTW hT hw hs hm hxs hv h

/-- The classes speak of the values of the applications of function values that they speak of to
arguments that they speak of. -/
theorem apply_per_self {O : Oracle} (hO : O.Sound) {R : InputRead}
    {H : Ty → Bool} {w v : Value} {Ts : List Ty} {U : Ty} {xs : List Value} {n : Int}
    (hs : ByResults.on → PerS O R.program (erase (.FunctionType Ts U)) w w)
    (hxs : List.Forall₂ (ArgT O R H) xs Ts) (hv : apply O R.program true n w xs = .Ok v)
    (on : ByResults.on) : PerS O R.program (erase U) v v := by
  have hw := hs on
  simp only [erase] at hw
  replace hw := perT_fn hw
  have hx : PerL (fnSpec O R.program) (erase_all Ts) xs xs :=
    (vals_iff_forall₂.2 (by
      have := args_vals hxs
      clear hs hw hv hxs
      induction this with
      | nil => simp only [erase_all]; exact .nil
      | cons h _ ih => simp only [erase_all]; exact .cons h ih)).2 on
  obtain ⟨m, r, hr, h⟩ := (hw.2.2 xs xs hx).2.1 n v hv
  obtain rfl := Inox.Bridge.apply_ok_unique hO hr hv
  exact h

/-- A result `v` of a function value of `CodeTy` that is none, and its components, are of `ResTy`. -/
theorem resTy_res {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {L : Link} {g' : Id} {w v : Value} {Ts : List Ty} {U : Ty} {xs : List Value} {n : Int}
    (hT : L.appTy R g' = some (.FunctionType Ts U))
    (hw : L.clTyped R g' = true →
      ∀ E, O.has_type R.program (.Env [] E) w (erase (.FunctionType Ts U)) = true)
    (hU : isFnTy U = false) (hm : g' ∈ L.resGs)
    (hxs : List.Forall₂ (ArgT O R (L.argTyped R)) xs Ts)
    (hv : apply O R.program true n w xs = .Ok v) (hp : CVal O R.program (erase U) v) :
    ResTy O R L U v := by
  refine ⟨hp, ?_⟩
  by_cases h : ∃ g ∈ L.compGs R U, L.resIn R (L.typedGs R) g = true
  · obtain ⟨g, hg, h⟩ := h
    exact .inl (has_type_res hO hTW hT hw (by simp [Link.resSrc, hT, hU, hg]) hm hxs hv h)
  · exact .inr fun g hg hc => (clTyped_spec hc).resolve_right fun h' => h ⟨g, hg, h'.1⟩

/-- The function that the applications of the function values of a code call answers the code and
the lowerings of arguments with the lowering of the value of the application, where it has one. -/
theorem app_link_sem {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) (hCC : ClassCd O R.program cd) {r : TermSteps} {L : Link} [PerLink O R L]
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
  intro g' ks k hk w ⟨T, hT, hw, hwT, hwS⟩ j B hjC hbj xs xs' hxs hvr fuel v hv
  subst hCT
  have hcl := cloSorts_spec hψ (cloSorts_ok L R)
  have hC : ClassCodes O R.program cd := hCC.1
  -- with the link codes, the code stands for the function value at the function's type
  have hjw : TypedCodeAt O R.program cd (linkCT O cd R L).df T w j := by
    have hs := standsFor_codesAt hjC hbj
    simp only [Link.dTy, hT, Option.getD_some] at hs
    exact ⟨hs, hw.2, hwS⟩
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
    have hxa := args_of_has_fn hS hcl hgt hTs (argTys_per (O := O) hT) hxs
    have hnf : fnRes L.fg U = none := fnRes_resOk hU
    rw [resKindF_none hnf]
    have h0 := (funPlain_res hO hw (args_of_argT hxa.2)).answer hTW fuel v hv |>.1
    have hr : OfTy R.ctors R.sorts U v := by rw [← baseTy_of_resOk hU]; exact h0
    obtain ⟨hk1, hk2⟩ := resOk_vk (K := (L.sig R).cmap) (D := dataOf r) hdm
      (codesT_code _) (resTyped_link hO hTW hψ) codesT_plain (lowRes_link hO hTW hK) (dataHas_link hK hdm) hDE hK hU hr
      (resTy_res hO hTW hT hwT (isFnTy_resOk hU) (appTy_resGs hT) hxa.2 hv
        ⟨((funPlain_res hO hw (args_of_argT hxa.2)).answer hTW fuel v hv).2,
          apply_per_self hO hwS hxa.2 hv⟩)
    exact ⟨hk1, _, hk2, appFun cd O R (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L) L.τ L.τs L.μ (L.ds R) L.fg (L.cg R) (L.argTyped R) (L.argsW cd O R (codesT O R.program cd) Ts) Ts U,
      appGraph_app hT hnf, appFun_app_classN hO hTW hCC hjw
        (fun xs0 hvr0 hxs0 => csames_of_vks (ds := L.ds R) hK hC hS rfl hxa.1 hxs0
          (fun T0 hT0 => argCase hgt (hTs T0 hT0)) (args_vals hxa.2) hvr hvr0)
        hvr hxa.2 (args_self hxa.2)
        ⟨hxs, _, rfl, hvr⟩ hv hr
        fun _ hc => resOk_csame (K := (L.sig R).cmap) (D := dataOf r) (M := L.μ) hCC hdm (fun _ h => h)
          (fun hk _ hc => fnK_csame hCC hK (cgFn_vk (O := O)) (lowK_spec hk) hc) hU hr hc⟩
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
    have hxa := args_of_has_fn hS hcl hgt hTs (argTys_per (O := O) hT) hxs
    obtain ⟨hr1, hrT⟩ := (funPlain_res hO hw (args_of_argT hxa.2)).answer hTW fuel v hv
    have hr1' : OfTy R.ctors R.sorts (.FunctionType As B') v := hr1
    cases hr1' with
    | @fn _ _ ps b e =>
    have hm : g' ∈ L.resGs := by
      rcases hmem with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · exact mem_resGs.mpr (.inl (List.mem_map_of_mem hp))
      · exact mem_resGs.mpr (.inr (.inl (List.mem_map_of_mem hp)))
    have hcd : CodeTy O R L h (.ClosureV ps b e) :=
      codeTy_res hO hTW hT hwT (by simp [Link.resSrc, hT, hU]) hm hxa.2 hv hTh heTh
        ⟨rfl, heTh ▸ hrT⟩ (heTh ▸ apply_per_self hO hwS hxa.2 hv)
    obtain ⟨Bh, hBh, hbh⟩ := codesAt_cd (linkCT_takes (O := O)) (O := O) (cd := cd) (R := R) (L := L) (h := h)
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
      (fun xs0 hvr0 hxs0 => csames_of_vks (ds := L.ds R) hK hC hS rfl hxa.1 hxs0
        (fun T0 hT0 => argCase hgt (hTs T0 hT0))
        (args_vals hxa.2) hvr hvr0) hvr
      hxa.2
      (args_self hxa.2) ⟨hxs, _, rfl, hvr⟩ hv .fn fun _ hc => lowerR_clo hCC rfl hc]
    simp [lowerR, Insts.lowOf, lowerD, canonD, lowC, lowerIn, wrapTy, lowerT]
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
    obtain ⟨hxs1, hxa⟩ := args_of_has_fn hS hcl hgt hTs (argTys_per (O := O) hT) hxs
    obtain ⟨hr1, hrT⟩ := (funPlain_res hO hw (args_of_argT hxa)).answer hTW fuel v hv
    have hr1' : OfTy R.ctors R.sorts (.FunctionType Ts1 U1) v := hr1
    cases hr1' with
    | @fn _ _ ps b e =>
    have hcd : CodeTy O R L g0 (.ClosureV ps b e) :=
      codeTy_res hO hTW hT hwT (by simp [Link.resSrc, hrc])
        hm
        hxa hv hgT0 rfl ⟨rfl, hrT⟩ (apply_per_self hO hwS hxa hv)
    refine ⟨.code hcd, .IntV (cd (.FunctionType Ts1 U1) (.ClosureV ps b e)), ?_,
      appFun cd O R (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L) L.τ L.τs L.μ (L.ds R) L.fg (L.cg R) (L.argTyped R) (L.argsW cd O R (codesT O R.program cd) Ts) Ts (.FunctionType Ts1 U1),
      appGraph_app hT hnf, ?_⟩
    · let ⟨_, hB0, hb0⟩ := codesAt_cd (linkCT_takes (O := O)) (O := O) (cd := cd) (R := R) (L := L) (h := g0)
        (T := .FunctionType Ts1 U1) (by simp [Link.dTy, hgT0]) (.ClosureV ps b e)
      exact vk_code_of hB0 hb0
    rw [appFun_app_classN hO hTW hCC hjw
      (fun xs0 hvr0 hxs0 => csames_of_vks (ds := L.ds R) hK hC hS rfl hxs1 hxs0
        (fun T0 hT0 => argCase hgt (hTs T0 hT0))
        (args_vals hxa) hvr hvr0) hvr
      hxa
      (args_self hxa) ⟨hxs, _, rfl, hvr⟩ hv .fn fun _ hc => lowerR_clo hCC rfl hc]
    simp [lowerR, Insts.lowOf, lowerD, canonD, lowC, lowerIn, wrapTy, lowerT]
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
      exact clsC Ts Ts1 U1 g0 hTU hrc hgT0 hnf hS hTs (mem_resGs.mpr (.inr (.inr (.inl
        (List.mem_map_of_mem (f := Prod.fst) (Inox.Lowered.mem_of_lookup hl))))))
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
      obtain ⟨Tsc, Uc, hxc, -, -, -, -, -, -, hsig⟩ :=
        appCheck_spec (appCheckL_res (hψ _ (List.mem_of_find?_eq_some hf)) hrc)
      rw [hx] at hxc
      cases hxc
      have hsig' := hsig.resolve_right fun h => by
        rw [hrc] at h; exact absurd h.2.1 (by simp)
      obtain ⟨s, -, -, -, hUc, -⟩ := hsig'
      obtain ⟨-, ⟨Ts1, U1, rfl⟩, hnf, hgT0⟩ := hUc g0 hrc
      exact clsC Ts Ts1 U1 g0 rfl hrc hgT0 hnf hS hTs
        (mem_resGs.mpr (.inl (List.mem_map.mpr ⟨_, List.mem_of_find?_eq_some hf, rfl⟩)))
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
theorem app_link {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) (hCC : ClassCd O R.program cd) {r : TermSteps} {L : Link} [PerLink O R L]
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

omit [FunTyping] in
/-- A value of a kind that tells its type is one that the classes speak of, where the relation of the
classes speaks of the type. -/
theorem val_of_has {O : Oracle} {R : InputRead} {L : Link}
    (hS : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true)
    {k : LK} {v : Value} (h : Has (L.sig R).kinds (CodeTy O R L) k v) (on : ByResults.on) :
    (∀ T, kindVTy R L k = some T → perTy R.program (erase T) = true → PerS O R.program (erase T) v v) ∧
    ∀ ks, k = .tuple ks → ∃ vs, v = .TupleV vs ∧ ∀ Ts, kindVTysOf (L.appTy R) (fun s =>
      if plainField (L.plainSorts R) (L.ins R) (.ADTType (L.srt s) (L.instTargs R s)) then
          some (.ADTType (L.srt s) (L.instTargs R s)) else none) ks =
        some Ts → perTys R.program (erase_all Ts) = true →
          PerL (fnSpec O R.program) (erase_all Ts) vs vs := by
  have hfn : ∀ g v T, CodeTy O R L g v → L.appTy R g = some T → PerS O R.program (erase T) v v := by
    intro g v T ⟨T', hT', _, _, hs⟩ hT
    rw [hT] at hT'
    cases hT'
    exact hs on
  have h0 := h
  induction h with
  | tupleNil =>
    have hn : PerL (fnSpec O R.program) (erase_all []) [] [] := by simp only [erase_all, PerL]
    refine ⟨fun T hT _ => ?_, fun ks hk => ?_⟩
    · simp only [kindVTy, kindVTyOf, kindVTysOf, Option.map_some, Option.some.injEq] at hT
      subst hT
      simp only [erase]
      exact perT_tuple.2 ⟨_, _, rfl, rfl, hn⟩
    · cases hk
      exact ⟨[], rfl, fun Ts hTs _ => by
        simp only [kindVTysOf, Option.some.injEq] at hTs; subst hTs; exact hn⟩
  | @tupleCons k ks v vs hv hr ih1 ihr =>
    have hc : ∀ Ts, kindVTysOf (L.appTy R) (fun s =>
        if plainField (L.plainSorts R) (L.ins R) (.ADTType (L.srt s) (L.instTargs R s)) then
          some (.ADTType (L.srt s) (L.instTargs R s)) else none)
          (k :: ks) = some Ts → perTys R.program (erase_all Ts) = true →
            PerL (fnSpec O R.program) (erase_all Ts) (v :: vs) (v :: vs) := by
      intro Ts hTs hp
      simp only [kindVTysOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hTs
      obtain ⟨T, hT, Us, hUs, rfl⟩ := hTs
      obtain ⟨vs', he, h2⟩ := (ihr hr).2 ks rfl
      cases he
      rw [erase_all_cons] at hp ⊢
      simp only [perTys, Bool.and_eq_true] at hp
      simp only [PerL]
      exact ⟨(ih1 hv).1 T hT hp.1, h2 Us hUs hp.2⟩
    refine ⟨fun T hT hp => ?_, fun ks' hk => ?_⟩
    · simp only [kindVTy, kindVTyOf, Option.map_eq_some_iff] at hT
      obtain ⟨Ts, hTs, rfl⟩ := hT
      simp only [erase, perTy] at hp
      simp only [erase]
      exact perT_tuple.2 ⟨_, _, rfl, rfl, hc Ts hTs hp⟩
    · cases hk
      exact ⟨_, rfl, hc⟩
  | code hcd =>
    exact ⟨fun T hT _ => hfn _ _ T hcd hT, fun _ h => by cases h⟩
  | fn hcd =>
    exact ⟨fun T hT _ => hfn _ _ T hcd hT, fun _ h => by cases h⟩
  | @data s c tps ks vs hc _ _ =>
    refine ⟨fun T hT hp => ?_, fun _ h => by cases h⟩
    simp only [kindVTy, kindVTyOf] at hT
    split at hT
    · next hs =>
      cases hT
      obtain ⟨_, _, hnm, htps, -⟩ := link_kinds_inv hc
      have hs' : s ∈ L.plainSorts R := by
        simp only [plainField, Bool.and_eq_true, List.contains_iff_mem, Link.ins, ← htps, hnm] at hs
        exact hs.1.1
      have ht := argL_tcv (O := O) (P := R.program) (τ := []) (ds := {}) (fo := fun _ => false) richIn_none
        hS (by simp) _ (by simpa only [plainField, argL, Bool.false_and, Bool.or_false] using hs)
        ((ofTy_of_has hS h0).1 s rfl hs')
      exact perS_foV _ _ _ (Nat.lt_succ_self _) ht.2 hp ht.1
    · cases hT
  | _ =>
    refine ⟨fun T hT hp => perT_self_fo ?_ ((tcv_of_has hS h0).1 T hT), fun _ h => by cases h⟩
    simp only [kindVTy, kindVTyOf] at hT
    first
    | (simp at hT; done)
    | (cases hT; simpa only [erase, perTy, FoTy] using hp)
    | (split at hT <;> first | (cases hT; done) | (cases hT; simpa only [erase, perTy, FoTy] using hp))

/-- The variables of `opCtx` have values. -/
theorem opCtx_lookup {O : Oracle} {R : InputRead} {L : Link}
    {G : Graph} {P : Program} {C : Codes} {B : Int} {Γ : Id → Option (Expr × LK)}
    {vars : List Binding} {env' : Env} {CT : DCodes}
    (hE : EnvOk G O P (L.sig R).cmap C (L.sig R).kinds (CodeTy O R L) B Γ (.Env [] vars) env' CT)
    {Δ : Id → Option Ty} (hΔ : DeclV O R.program Δ vars) {e : Expr} {x : Id} {T : Ty}
    (hT : ibVarTy (opCtx R L Γ Δ e) x = some T) : ∃ a, lookup_var vars x = .Ok a := by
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

/-- The variables of an operand are bound to values. -/
theorem opCtx_bound {O : Oracle} {R : InputRead} {L : Link}
    {G : Graph} {P : Program} {C : Codes} {B : Int} {Γ : Id → Option (Expr × LK)}
    {vars : List Binding} {env' : Env} {CT : DCodes}
    (hE : EnvOk G O P (L.sig R).cmap C (L.sig R).kinds (CodeTy O R L) B Γ (.Env [] vars) env' CT)
    {Δ : Id → Option Ty} (hΔ : DeclV O R.program Δ vars) {e : Expr}
    (h : ∀ x ∈ fvE e, (ibVarTy (opCtx R L Γ Δ e) x).isSome = true) :
    CtxBound (opCtx R L Γ Δ e) vars e := by
  refine fun x hx => ⟨fun hs => ?_, fun _ => h x (fvE_sound _ hx)⟩
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hs
  exact opCtx_lookup hE hΔ hT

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

/-- The type of `opCtx` for a variable is that of its kind, where this tells one. -/
theorem opCtx_kind {R : InputRead} {L : Link} {Γ : Id → Option (Expr × LK)} {Δ : Id → Option Ty}
    {e : Expr} {x : Id} {T V : Ty} (hx : ibVarTy (opCtx R L Γ Δ e) x = some T)
    (hV : ((Γ x).bind fun p => kindVTy R L p.2) = some V) : T = V := by
  have hp := ibVarTy_pair hx
  simp only [opCtx, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq] at hp
  obtain ⟨y, -, U, hU, rfl, rfl⟩ := hp
  rw [hV] at hU
  exact (Option.some.inj hU).symm

/-- The variables of an operand of `opSame` have values of one class each. -/
theorem opCtx_same {O : Oracle} {R : InputRead} {L : Link}
    {G : Graph} {P : Program} {C : Codes} {B : Int} {Γ : Id → Option (Expr × LK)}
    {vars : List Binding} {env' : Env} {CT : DCodes}
    (hE : EnvOk G O P (L.sig R).cmap C (L.sig R).kinds (CodeTy O R L) B Γ (.Env [] vars) env' CT)
    {Δ : Id → Option Ty} (hΔ : DeclV O R.program Δ vars) {e : Expr} (h : opSame R L Γ Δ e = true) :
    EnvSame O R.program (opCtx R L Γ Δ e) vars vars := by
  intro x T hx
  have hm : x ∈ fvE e := by
    obtain ⟨p, hp, rfl⟩ := ibVarTy_mem hx
    simp only [opCtx, List.mem_filterMap, Option.map_eq_some_iff] at hp
    obtain ⟨y, hy, U, -, rfl⟩ := hp
    exact List.mem_eraseDups.mp hy
  simp only [opSame, Bool.and_eq_true] at h
  have h1 := List.all_eq_true.mp h.1.1 x hm
  simp only [hx, Option.any_some, Bool.or_eq_true, Bool.and_eq_true] at h1
  obtain ⟨a, ha⟩ := opCtx_lookup hE hΔ hx
  refine .inl ⟨a, a, ha, ha, .step (cstep_self (CVal.selfT ?_))⟩
  have ht := opCtx_val hE hΔ e x T a hx ha
  rcases h1 with h1 | ⟨h1, h2⟩
  · exact val_fo (P := R.program) (T := erase T) h1 ht
  · refine ⟨ht, fun on => ?_⟩
    obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp h1
    obtain ⟨⟨z, k⟩, hΓ, hU⟩ := Option.bind_eq_some_iff.mp hV
    obtain ⟨u, hu, hH, -⟩ := hE _ _ _ hΓ
    simp only [env_vars] at hu
    rw [ha] at hu
    cases hu
    obtain rfl : T = V := opCtx_kind hx hV
    exact (val_of_has (plainSorts_ok L R) hH on).1 _ hU ((perTy_defs _).trans h2)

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
    (hr : Own.CodeR (codesAt (linkCT O (linkCd O R.program) R L) g (codesT O R.program (linkCd O R.program)))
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
    {L : Link} {g : Id} {v v' : Value}
    (hext : extTy R.program (erase (kindTy R L (.code g))) = true)
    (hq : L.qfTy (erase (kindTy R L (.code g))) = false)
    (hR : ByResults.on → ResTold O R.program)
    (harr : isArrow (kindTy R L (.code g)) = true) (hfp : CVal O R.program (erase (kindTy R L (.code g))) v)
    (hvk : VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) (.code g) v v'
      (linkCT O (linkCd O R.program) R L)) :
    RelK O R.program (kindTy R L) (.code g) v v' := by
  refine ⟨?_, (relK_of_funPlain (L := L) (k := .code g) hO hTW hR rfl hext ⟨harr, hfp.1⟩ hfp).2⟩
  obtain ⟨ps, b, e, rfl⟩ := funPlain_closure (O := O) (R := R) ⟨harr, hfp.1⟩
  obtain ⟨_, _, _, j, _, -, rfl, -⟩ := vk_code_clo hvk
  rw [← code_chain (k := .code g) (by simp [kindTy, Link.dTy]) hq hvk]
  rfl

/-- How the link relates the operands of extensional equalities that aren't function values to
their values in the query: as the ordinary lowering, at a kind and a type of `xOk`. -/
def XRel (O : Oracle) (R : InputRead) (L : Link) (k : LK) (v v' : Value) : Prop :=
  ∃ U, xTy R L k = some U ∧ xOk R L k (erase U) = true ∧ CVal O R.program (erase U) v ∧
    Has (L.sig R).kinds (CodeTy O R L) k v ∧
    VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k v v' (linkCT O (linkCd O R.program) R L)

/-- Function values of a type of `xFn` are extensionally equal exactly when their codes are equal. -/
theorem xFn_ext {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hEC : O.ExtCoherent) (hE : IsExt R.program) {L : Link} {g : Id} {U : Ty} {v w v' w' : Value}
    (hR : ByResults.on → ResTold O R.program) (hg : xFn R L g U = true)
    (tv : CVal O R.program U v) (tw : CVal O R.program U w)
    (rv : VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) (.code g) v v'
      (linkCT O (linkCd O R.program) R L))
    (rw' : VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) (.code g) w w'
      (linkCT O (linkCd O R.program) R L)) :
    ∃ i j : Int, v' = .IntV i ∧ w' = .IntV j ∧ (O.ext_equal R.program v w = true ↔ i = j) := by
  simp only [xFn, Bool.and_eq_true] at hg
  obtain ⟨⟨⟨harr, hext⟩, hq⟩, hT⟩ := hg
  replace hq : L.qfTy (erase (kindTy R L (.code g))) = false := by simpa using hq
  obtain rfl := Inox.Lowered.tyEq_eq _ _ _ hT
  have h1 := relK_of_vk hO hTW hext hq hR harr tv rv
  have h2 := relK_of_vk hO hTW hext hq hR harr tw rw'
  obtain ⟨-, i, rfl⟩ := relK_code_closure h1
  obtain ⟨-, j, rfl⟩ := relK_code_closure h2
  exact ⟨i, j, rfl, rfl, relK_code_eq hO hTW hEC hE h1 h2⟩

/-- Values related by `XRel` are extensionally equal exactly when their values in the query are
equal. -/
theorem extX_link {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hR : ByResults.on → ResTold O R.program)
    (hEC : O.ExtCoherent) (hE : IsExt R.program) {L : Link} {Pq : Program}
    (hC : Ctors R.program Pq (L.sig R))
    (hKp : KeepsEq O R.program Pq (L.sig R).kinds (CodeTy O R L) (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) (L.sig R).eqSorts (L.sig R).clSorts) :
    ExtX O R.program Pq (XRel O R L) := by
  rintro k v w v' w' m ⟨U, hU, hx, tv, hv, rv⟩ ⟨U', hU', -, tw, hw, rw'⟩
  rw [hU] at hU'
  cases hU'
  exact xk_ext hO hEC (E := (L.sig R).eqSorts) hC.eqKinds.1 (fun _ _ _ h => xDt_ok h)
      (fun _ _ _ _ => by rw [codesT_plain]) (fun c d tps tps' c' => hC.ctorInj c tps d tps' c') hC.noEq
    (fun k hk => eq_kept hO hKp (eqLK_mono hC.eqCl hk))
    (fun _ _ _ _ _ _ => xFn_ext hO hTW hEC hE hR) _ k _ v w v' w' m (Nat.lt_succ_self _) hx tv tw hv hw rv rw'

/-- The query finds what values are lowered to in what sets of them are lowered to where they are
extensionally equal to an element, and the inclusions of these sets alike. -/
theorem extS_link {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hR : ByResults.on → ResTold O R.program)
    (hEC : O.ExtCoherent) (hE : IsExt R.program) {L : Link} {Pq : Program}
    (hC : Ctors R.program Pq (L.sig R))
    (hKp : KeepsEq O R.program Pq (L.sig R).kinds (CodeTy O R L) (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) (L.sig R).eqSorts (L.sig R).clSorts) :
    ExtS O R.program Pq (RelO O R.program (kindTy R L) (XRel O R L)) := by
  have hEq : ∀ k, eqLK (L.sig R).eqSorts (L.sig R).eqSorts k = true → ∀ {m : Int}
      {a a' b b' : Value} {r : Bool}, VH (L.sig R).kinds (CodeTy O R L) (L.sig R).cmap
        (codesT O R.program (linkCd O R.program)) k a a' (linkCT O (linkCd O R.program) R L) →
      VH (L.sig R).kinds (CodeTy O R L) (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k b b'
        (linkCT O (linkCd O R.program) R L) → O.value_eq R.program m a b = .Ok r →
      O.value_eq Pq m a' b' = .Ok r := fun k hk =>
    eq_kept hO hKp (eqLK_mono hC.eqCl hk)
  -- a set of an operand, its elements, and what they are lowered to
  have hset : ∀ {k : LK} {A : Ty} {xs : List Value} {s' : Value},
      RelO O R.program (kindTy R L) (XRel O R L) (.mset none k) (.SetV A xs) s' →
      ∃ U A' xs', xTy R L k = some U ∧ s' = .SetV A' xs' ∧
        xOk R L (.mset none k) (.SetType (erase U)) = true ∧
        (∀ x ∈ xs, CVal O R.program (erase U) x ∧ Has (L.sig R).kinds (CodeTy O R L) k x) ∧
        Pm (fun x x' => VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k x x'
          (linkCT O (linkCd O R.program) R L)) xs xs' := by
    intro k A xs s' h
    obtain ⟨U0, hU, hx, tv, hv, rv⟩ := relO_x h rfl
    simp only [xTy, xTyOf, Option.map_eq_some_iff] at hU
    obtain ⟨U, hU, rfl⟩ := hU
    simp only [erase] at hx tv
    obtain ⟨_, _, he, tx, -⟩ := val_set tv
    cases he
    cases s' <;> simp only [VK] at rv
    cases hv with
    | mset hv _ _ => exact ⟨U, _, _, hU, rfl, hx, fun x hm => ⟨tx x hm, hv x hm⟩, rv⟩
  have hel : ∀ {k : LK} {U : Ty} {v w v' w' : Value} {m : Int},
      xOk R L (.mset none k) (.SetType (erase U)) = true →
      CVal O R.program (erase U) v → CVal O R.program (erase U) w →
      Has (L.sig R).kinds (CodeTy O R L) k v → Has (L.sig R).kinds (CodeTy O R L) k w →
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k v v' (linkCT O (linkCd O R.program) R L) →
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k w w' (linkCT O (linkCd O R.program) R L) →
      O.value_eq Pq m w' v' = .Ok (O.ext_equal R.program v w) := fun hx tv tw hv hw rv rw' =>
    (xk_ext_elem hO hEC hC.eqKinds.1 (fun _ _ _ h => xDt_ok h)
      (fun _ _ _ _ => by rw [codesT_plain]) (fun c d tps tps' c' => hC.ctorInj c tps d tps' c') hC.noEq hEq
      (fun g U v w v' w' => xFn_ext hO hTW hEC hE hR) hx tv tw hv hw rv rw').2.1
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
            (by simpa only [foTy] using h.2) (tcv_valTy ty.1)
          rw [this] at hcl; cases hcl
        simp only [xFn, Bool.and_eq_true] at hg
        obtain ⟨⟨⟨harr, hext⟩, hqf⟩, hT⟩ := hg
        have hT := Inox.Lowered.tyEq_eq _ _ _ hT
        have h2 := relK_of_vk hO hTW hext (by simpa using hqf) hR harr (hT ▸ ty) ry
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
    (hR : ByResults.on → ResultsOk O R.program)
    {L : Link} {G : Graph} {P : Program} {C : Codes} {B : Int} {Γ : Id → Option (Expr × LK)}
    {vars : List Binding} {env' : Env} {CT : DCodes}
    (hE : EnvOk G O P (L.sig R).cmap C (L.sig R).kinds (CodeTy O R L) B Γ (.Env [] vars) env' CT)
    {Δ : Id → Option Ty} (hΔ : DeclV O R.program Δ vars)
    {a : Expr} {U : Ty} (h : opTyped R L Γ Δ a U = true) {f : Int} {v : Value}
    (hv : feval noGraph O R.program f (.Env [] vars) a = .Ok v) : CVal O R.program (erase U) v := by
  simp only [opTyped, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hfv, hs⟩, h⟩ := h
  split at h
  rotate_left
  · cases h
  next T hT =>
  have he : T = erase U := (ebeq_iff_r (erase_erase _)).mp h
  have hGT := gtOk_of_instances_ok (lamGt_ok R a)
  have h0 := Inox.Truth.feval_sound_guarded hO hTW hv
  have hv' := h0
  rw [← Inox.Semantics.eval_with_answer] at hv'
  have ht := eval_with_tcv hO O.answer hGT hT
    (opCtx_val hE hΔ a) (opCtx_bound hE hΔ hfv) (tys := []) tyAgree_nil hv'
  rw [he, erase_erase] at ht
  refine ⟨ht, fun on => ?_⟩
  have hs : opSame R L Γ Δ a = true := by simpa [on] using hs
  have hB : CtxBound (opCtx R L Γ Δ a) vars (.Lambda [] a) := fun x hx =>
    opCtx_bound hE hΔ hfv x (by simpa [occurs_free, occurs_free_params, mem_id, param_ids] using hx)
  have hE' := opCtx_same hE hΔ hs
  simp only [opSame, Bool.and_eq_true] at hs
  replace hs := (⟨hs.1, (sameB_defs _ _).trans hs.2⟩ : _ ∧ sameB R.program _ _ _ = true)
  obtain ⟨_, _, _, hc⟩ := evalSame_of_check on hO hTW ((hR on).adm _) hGT hs.1.2 hT hs.2 [] [] vars vars
    hB hB hE' f v h0
  rw [he, erase_erase] at hc
  exact (csame_val hc).1.2 on

/-- The operands of `fkE` have, in the query, the values that `RelO` relates to their values: the
codes of function values at the type of their kind, and at the other kinds the values that they are
lowered to (`XRel`). The closures of the query that `fnVarOk` names have the parameters `fnParams`
(`hCan`), and the ordinary lowering is sound (`hLow`). -/
theorem fkE_rel {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hR : ByResults.on → ResultsOk O R.program)
    {L : Link} {all : Bool} {D : List Data} {Sq : List Sig}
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
    have hfp := opTyped_tcv hO hTW hR hE hΔ hty hv
    refine .inl ⟨rfl, ?_, (relK_of_funPlain (L := L) (k := .fn g n) hO hTW (fun on => (hR on).told)
      rfl hext ⟨harr, hfp.1⟩ hfp).2⟩
    obtain ⟨ps, b, e, rfl⟩ := funPlain_closure (O := O) (R := R) ⟨harr, hfp.1⟩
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
    exact .inl ⟨rfl, relK_of_vk hO hTW hk.1.1.2 (by simpa using hk.1.2) (fun on => (hR on).told) hk.1.1.1
      (opTyped_tcv hO hTW hR hE hΔ hk.2 hv) hvk⟩
  · next h1 h2 =>
    simp only [Bool.and_eq_true, Option.any_eq_true] at hk
    obtain ⟨-, U, hU, hx, hty⟩ := hk
    refine .inr ⟨?_, U, hU, hx, opTyped_tcv hO hTW hR hE hΔ hty hv, hh, hvk⟩
    cases k <;> first | rfl | exact absurd rfl (h1 _ _) | exact absurd rfl (h2 _)

/-- Where the function that the applications of the function values of a code call has a value of
the code and of the lowerings of arguments, the application has one: it is of one class with that
of the value that the function reads. -/
theorem app_link_ex {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hCC : ClassCd O R.program cd) (hTW : O.TypingWF R.program) {r : TermSteps} {L : Link} [PerLink O R L]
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
  obtain ⟨T, hT, hwP, -, hwS⟩ := hw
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
  have hxa := args_of_has_fn hS hcl hgt hTs (argTys_per (O := O) hT) hxs
  have hargs := csames_of_vks (ds := L.ds R) hK hC hS rfl hxa.1 hxs0
    (fun T0 hT0 => argCase hgt (hTs T0 hT0)) (args_vals hxa.2) hvr hvr0
  -- the two function values are of one class
  have hf := hb0.typed.csame hC
    ⟨by simpa only [Link.dTy, hT, Option.getD_some] using codeOf_codesAt hjC hbj, hwP.2, hwS⟩
  simp only [erase] at hf
  obtain ⟨m, b, hb, -⟩ := csame_apply hO hTW hf hargs ha0
  exact ⟨m, b, hb⟩

/-- Under partial functions, the applications of the graph of the link get stuck where the
function values that they answer do (`app_link_ex`). -/
theorem app_link_stuck {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hCC : ClassCd O R.program cd) {r : TermSteps} {L : Link} [PerLink O R L]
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
    (off : ByResults.on → L.qfTy (erase T) = false) (xs : List Value) : ∃ gg, appGraph cd O R L C D g = some gg ∧
      gg (.IntV (cd T (stuckV R.ctors R.sorts (erase T))) :: xs) = .Stuck := by
  refine ⟨_, by simp only [appGraph, hT]; rfl, wrapF_stuck (appFun_stuck fun q hq => ?_)⟩
  obtain ⟨w, r, xs0, hw, -, -, ⟨n, ha⟩, -, -, hS, -⟩ := appFun_okA hq
  have hE : erase T = erase (.FunctionType Ts U) := by rw [he, Link.dTy, hT, Option.getD_some]
  exact typedCodeAt_stuckV hO hTW hC hE (fun on h => by simp [linkCT, ← hE, off on] at h)
    (by simp only [erase]; rfl) hw (trl_of_forall hS) n r ha

/-- What the graph `G` answers of the applications of function values that the functions of `S.apps`
are called for: where it has a value of the code of a function value and of the lowerings of
arguments, the application has one in the program of the input, and the graph's is its lowering. -/
def AppsTruth (G : Graph) (O : Oracle) (Ps : Program) (C : Codes) (Cd : Vals)
    (S : LSig) (CT : DCodes) : Prop :=
  ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
    ∀ j B, codesAt CT g C j = some B → B w → ∀ xs xs', Has S.kinds Cd (.tuple ks) (.TupleV xs) →
      VKs S.cmap C ks xs xs' CT → ∃ gg, G g = some gg ∧
        (∀ ys ys', canonDs ys = canonDs ys' → gg ys = gg ys') ∧
        ∀ q, gg (.IntV j :: xs') = .Ok q →
          ∃ n v, apply O Ps true n w xs = .Ok v ∧ VK S.cmap C k v q CT

/-- The graph of the link answers the applications of function values so. -/
theorem appsTruth_link {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) (hCC : ClassCd O R.program cd) {r : TermSteps} {L : Link} [PerLink O R L]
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

/-- What the graph `G` answers of the constants of the uninterpreted functions of the link, which are
of the input: the code
of the interpretation, a function value of the type of the function at its type arguments,
and whose applications are the calls of the function; or, where the function has type arguments that it isn't interpreted
at, a code whose applications have no value. -/
def CodesTruth (G : Graph) (O : Oracle) (R : InputRead) (L : Link) (C : Codes) (CT : DCodes) :
    Prop :=
  ∀ f c g, (f, c) ∈ L.υ → L.ψ.lookup f = some g →
    (∃ x, R.unintTys.find? (·.1 == L.fn f) = some x) ∧
    ∀ f' tps T, R.unintTys.find? (·.1 == L.fn f) = some (f', tps, T) →
      ∃ gc j, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        ((∃ w B, CodeTy O R L g w ∧ codesAt CT g C j = some B ∧ B w ∧
            O.has_type R.program (.Env [] []) w
              (tyAt (tps.zip ((L.θs.lookup f).getD [])) T) = true ∧
            R.InterpOf (tyAt (tps.zip ((L.θs.lookup f).getD [])) T) w ∧
            -- the code is that of the interpretation, whose applications are the calls of `f`
            ∀ n vs r, fapply noGraph O R.program n w vs = .Ok r →
              unintEvalAt noGraph O R.program n (L.fn f) ((L.θs.lookup f).getD []) vs = .Ok r) ∨
          L.θs.lookup f ≠ none ∧ ∀ xs, ∃ gg, G g = some gg ∧ gg (.IntV j :: xs) = .Stuck)

/-- Arguments of the types of the parameters of the plain type of `T` are arguments of the types of
those of `T`. -/
theorem argOfs_plainTy {O : Oracle} {R : InputRead} {T U : Ty} {Ts : List Ty} {xs : List Value}
    (hT : isFnTy T = true) (h : plainTy T = .FunctionType Ts U)
    (hx : List.Forall₂ (ArgOf O R) xs Ts) : List.Forall₂ (ArgOf O R) xs (paramTys T) := by
  cases T <;> simp only [plainTy, reduceCtorEq, Ty.FunctionType.injEq] at h
  · obtain ⟨rfl, -⟩ := h
    exact argOfs_of_erase hx
  · obtain ⟨rfl, -⟩ := h
    rw [erase_params_types] at hx
    exact argOfs_of_erase hx

/-- Values of the kinds of the parameters of a function that applies function values are arguments of
those of its type. -/
theorem appArgs_link {O : Oracle} (hO : O.SoundRest) {R : InputRead} {r : TermSteps} {L : Link} [PerLink O R L]
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (hψr : ∀ p ∈ L.ψr, rappCheck R r L p.1 p.2 = true)
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true) (hwa : ∀ p ∈ L.wa, waCheck R r L p = true)
    (g : Id) (ks : List LK) (k : LK) (v : Value) (vs : List Value)
    (hk : (L.sig R).apps g = some (ks, k)) (hv : CodeTy O R L g v)
    (hvs : Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs)) :
    ArgsOfClo O R.program v vs := by
  obtain ⟨T, hT, hp, -⟩ := hv
  obtain ⟨hna, hk'⟩ := sig_apps_inv hk
  obtain ⟨Ts, U, rfl, hS, hTs⟩ := appTy_args hψ hψr hgt hwa hna hT
  have hks : ks = Ts.map (paramKind L.τ (L.ds R) L.fg (L.cg R)) := by
    simp only [hT, Option.bind_some, funKinds, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hk'
    exact hk'.1.symm
  subst hks
  exact argsOfClo_of hO hp
    (args_of_argT (args_of_has_fn hS (cloSorts_spec hψ (cloSorts_ok L R)) hgt hTs (argTys_per (O := O) hT) hvs).2)

/-- The graph of the link answers the constants of the uninterpreted functions so. -/
theorem codesTruth_link {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) (hCC : ClassCd O R.program cd) {r : TermSteps} {L : Link} [PerLink O R L]
    (hit : R.InterpsTyped O) (hυ : unintsCheck R r L = true)
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (hwa : ∀ p ∈ L.wa, waCheck R r L p = true) :
    CodesTruth (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R L (codesT O R.program cd) (linkCT O cd R L) := by
  intro f c g hm hg
  refine ⟨?_, ?_⟩
  · obtain ⟨⟨f1, tps1, T1, hfd1, -⟩, -⟩ := (unintsCheck_spec hυ).2 _ _ hm
    exact ⟨_, hfd1⟩
  intro f' tps T hfd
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
  have hne (hw : ∀ i, lookup_interpretation R.interps (L.fn f) θ ≠ .Ok i) : L.θs.lookup f ≠ none := by
    intro hθs
    rw [hθs, Option.getD_none] at hθ
    subst hθ
    obtain ⟨rfl, -⟩ := htp0 hθs
    obtain ⟨ps0, b0, hmi0⟩ := hit.2.1 (L.fn f) _ hfm
    obtain ⟨i0, hl⟩ := lookup_interpretation_some hmi0
    exact hw _ hl
  have hun (hn : L.θs.lookup f ≠ none) (hw : interpAt R (L.fn f) θ = stuckV R.ctors R.sorts (erase (interpTy R (L.fn f) θ))) (xs : List Value) :
      ∃ gg, appGraph cd O R L (codesT O R.program cd) (dataOf r) g = some gg ∧
        gg (.IntV (cd (interpTy R (L.fn f) θ) (interpAt R (L.fn f) θ)) :: xs) = .Stuck := by
    rw [hw]
    obtain ⟨θ', hθs⟩ := Option.ne_none_iff_exists'.mp hn
    rw [hθs, Option.getD_some] at hθ
    subst hθ
    exact appGraph_stuckV hO hTW hCC.1 hgT hdT
      (fun on => PerLink.mono (O := O) (R := R) on _ _ hθs) xs
  cases hl : lookup_interpretation R.interps (L.fn f) θ with
  | Stuck => exact .inr ⟨hne (by simp [hl]), hun (hne (by simp [hl])) (by simp only [interpAt, hl, interpTy])⟩
  | OutOfFuel => exact .inr ⟨hne (by simp [hl]), hun (hne (by simp [hl])) (by simp only [interpAt, hl, interpTy])⟩
  | Ok i =>
    obtain ⟨hmi, ps, b, rfl⟩ := lookup_interpretation_mem hl
    have hw : interpAt R (L.fn f) θ = interpClosure (tyAt (tps.zip θ) T) ps b := by
      simp only [interpAt, hl, hty, htps]
    obtain ⟨hft, hht, -⟩ := hit.2.2 (L.fn f) tps T hfm θ ps b hmi hlen.1
    rw [← hw] at hft hht
    obtain ⟨_, hBj, hBw⟩ := codesAt_cd (linkCT_takes (O := O)) (O := O) (cd := cd) hdT (interpAt R (L.fn f) θ)
    refine .inl ⟨interpAt R (L.fn f) θ, _, ?_, hBj, hBw, hht,
      ⟨L.fn f, tps, T, θ, ps, b, hfm, hmi, hlen.1, rfl, hw⟩, fun n vs r hv => ?_⟩
    · refine codeTy_of_typed happ (funTyped_plain hO hft) fun hlo E => ?_
      rw [erase_plainTy]
      exact has_type_erase_isFn hO hTW hfn (fnOk_spec htot
        ((loose_erase (erase_plainTy _)).symm.trans hlo)) hht E
    · rw [hw] at hv
      by_cases hpos : n ≤ 0
      · simp [interpClosure, fapplyA, hpos] at hv
      cases hb : bind_all ps vs with
      | Ok bs =>
        rw [fapply_interp hpos hb] at hv
        unfold unintEvalAt
        simp only [hpos, ite_false, InputRead.program, hl, hb]
        exact hv
      | Stuck => rw [fapply_interp_stuck hpos hb] at hv; cases hv
      | OutOfFuel => simp [interpClosure, fapplyA, hpos, param_ids_interpParams, hb] at hv

/-- The value that `bind_all` gives a variable of `ps`, of what holds of the values and the types
that `f` gives the variables. -/
theorem bind_lookup_typedF {Q : Value → Ty → Prop} (f : Id → Ty → Ty) (ps : List (Id × Ty))
    (vs : List Value) (bs : List Binding) (hbs : bind_all (ps.map Prod.fst) vs = .Ok bs)
    (hvs : List.Forall₂ Q vs (ps.map fun p => f p.1 p.2)) (x : Id) (T : Ty)
    (hx : ps.lookup x = some T) : ∃ v, lookup_var bs x = .Ok v ∧ Q v (f x T) :=
  bind_lookup_typed (ps.map fun p => (p.1, f p.1 p.2)) vs bs (by rw [List.map_map]; exact hbs)
    (by rw [List.map_map]; exact hvs) x (f x T) (by rw [lookup_map_snd, hx]; rfl)

/-- The refinements of the fields of Logos, which the input gives the fields that they are
lowered from, are of the predicates of those fields at the type arguments of the instance that is
lowered (`RefCtors`, and `RefCtorsA` for the datatypes of `kd` and of `kf`), and the wrappers of type
parameters have no refinements. -/
def typedCheck (R : InputRead) (r : TermSteps) (L : Link) : Bool :=
  refCtorsCheck R.funs R.ctors R.sorts (L.sig R).ctors (dataOf r) (L.refinements R) (invLowFn R r L) L.μ &&
    (refCtorsACheck R.funs R.ctors R.sorts (dataOf r) (L.sig R).ctors (L.refinements R) (invLowFnA R r L) L.kd &&
      refCtorsACheck R.funs R.ctors R.sorts (dataOf r) (L.sig R).ctors (L.refinements R) (invLowFnA R r L) L.kf) &&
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

/-- A construction of `c`, whose fields have no refinements, of values of the types of its fields is
typed in the program of Logos. -/
theorem td_has_type (hO : O.Sound) (hTQ : O.TypingWF (programWithR D Rf eqs extra fe)) {c : Id}
    {d : Data} {i : Nat} {fs' : List (Id × Ty)} (hfc : findCtor D c = some (d, i, fs'))
    (hR : Rf.all (·.1 != c) = true) {ws : List Value}
    (hvt : ∀ E', O.have_types (programWithR D Rf eqs extra fe) E' ws (fs'.map Prod.snd) = true)
    (E : Env) : O.has_type (programWithR D Rf eqs extra fe) E (.ADTV c [] ws) (.ADTType d.name []) =
      true := by
  have hrp : refineParams Rf c fs' = fs'.map fun f => .Param f.1 f.2 := refineParams_plain hR fs'
  refine hTQ.up_has_type hO fun qa hqa => ?_
  simp only [Oracle.rhsWith, programWithR]
  rw [lookup_ctor_ofR Rf hfc]
  simp only
  rw [lookup_sort_of (findCtor_spec hfc).1]
  simp only [decide_true, Bool.true_and, Bool.and_true, hO.resolve_all, bind_types]
  refine hqa (.params_have_types _ _ _ _) ?_
  show O.params_have_types _ _ _ _ = true
  rw [hrp]
  exact params_of_have_types hO hTQ fs' _ _ hvt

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
    simp only [HasNA] at hna
    rw [← map_paramTy Ts] at hts hna
    have hvt := fun E' => lower_tups_typed (E' := E') hO hTW hTQ hM hRC hI hvs hna hts hws
    simp only [tdWrap]
    rw [← hdn]
    exact td_has_type hO hTQ hfc hR hvt E
end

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
  · next xs hw => exact Inox.TypedTerms.valid_chars_of hw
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

/-- Values that `f` takes to values related to them, by a relation that the equality of the
semantics follows, are distinct where these are. -/
theorem distinct_map {O : Oracle} (hO : O.Sound) {Ps P : Program} {Rr : Value → Value → Prop}
    (hq : ElRel O Ps P Rr) (hn : Inox.Lowered.NoClo Rr) (f : Value → Value) {fuel : Int} :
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
      rw [hq.contains hO hx (xs := xs) (xs' := xs.map f)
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
  {fns : List FunDef} {I : Id → Option Id} {Cd : Vals} {C : Codes} {CT : DCodes}
  (hM : dataMapOk cs ss K D M = true) (hRC : RefCtors fns cs ss K D Rf I M)
  (hR : ∀ a c, (a, c) ∈ τ → Rf.all (·.1 != c) = true)
  (hD : DataHas cd Cd K C CT cs ss τ τs M ds) (hE : DataFo τ ds K.kinds)
  (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
  {vars : List Binding} (hDt : ∀ s Us e, ekOf τ ds (.ADTType s Us) = some e → ekTyOk D τ τs M (.ADTType s Us) = true →
    ∀ x, OfTy cs ss (.ADTType s Us) x → O.has_type P (.Env [] vars) x (.ADTType s Us) = true →
      O.has_type (programWithR D Rf eqs extra fe) (.Env [] [])
        (lowC cs ss cd K τ τs M (.ADTType s Us) x) (lowTy τs M (.ADTType s Us)) = true)
  (hrp : C.Plain)
  (hQ : ∀ {e : LK}, elK E e = true →
    ElRel O P (programWithR D Rf eqs extra fe) fun a b => VH K.kinds Cd K C e a b CT)
  (hNC : ∀ {e : LK}, elK E e = true → Inox.Lowered.NoClo fun a b => VH K.kinds Cd K C e a b CT)
  (hdE : ∀ s Us e, ekOf τ ds (.ADTType s Us) = some e → elK E e = true)
include hO hTW hTQ hM hRC hR hD hE hK hDt hrp hQ hNC hdE

mutual
/-- An element of the input of a kind of `ekOf` is of the type of its lowering in the program of
Logos: the elements of a set and the keys of a map are distinct, since the equality of the
semantics compares the elements of the input as it compares what they are lowered to (`hQ`). -/
theorem ek_has_type : ∀ {A : Ty} {e : LK}, ekTyOk D τ τs M A = true → ekOf τ ds A = some e →
    ∀ {x : Value}, OfTy cs ss A x → O.has_type P (.Env [] vars) x A = true →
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
          ⟨ek_has hD he' (h x hx), ek_vk hrp hD hE hK he' (rep_self (h x hx))⟩) hf⟩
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
          exact ⟨ek_has hD hka (h1 x b hb), ek_vk hrp hD hE hK hka (rep_self (h1 x b hb))⟩) hf⟩
  | .BagType _, _, _, he, _, _, _
  | .FunctionType _ _, _, _, he, _, _, _ | .PropType, _, _, he, _, _, _
  | .PiType _ _, _, _, he, _, _, _ | .SigmaType _ _, _, _, he, _, _, _ => by simp [ekOf] at he
/-- `ek_has_type` position by position. -/
theorem eks_have_types : ∀ {As : List Ty} {es : List LK}, ekTysOk D τ τs M As = true →
    ekOfs τ ds As = some es → ∀ {xs : List Value}, List.Forall₂ (fun x A => OfTy cs ss A x) xs As →
    O.have_types P (.Env [] vars) xs As = true →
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
theorem sm_has_type {fk : Ty → Option LK} {T' T : Ty} (hT : smTyOk D τ τs ds M T' T = true) {v : Value}
    (hv : OfTy cs ss T' v) (ht : O.has_type P (.Env [] vars) v T' = true) :
    O.has_type (programWithR D Rf eqs extra fe) (.Env [] []) (lowerQ cs ss cd K τ τs M ds fk T' v) T =
      true := by
  obtain ⟨k, hk, rfl, hok⟩ := smTyOk_spec hT
  simp only [lowerQ, hk, Option.isSome_some, ite_true]
  exact ek_has_type hO hTW hTQ hM hRC hR hD hE hK hDt hrp hQ hNC hdE hok (smKind_ek hk) hv ht

end

theorem witV_has_type {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {E : Env} {v : Value} {T : Ty}
    (h : WitV v T) : O.has_type P E v T = true := witV_has hO hTW h

theorem awit_has {O : Oracle} (hO : O.Sound) {Q : Program} (hTW : O.TypingWF Q) {ek : Ty → Option LK}
    {v : Value} {T : Ty} (h : AWitV O Q ek v T) : ∃ E, O.has_type Q E v T = true := by
  rcases h with h | ⟨s, tps, E, rfl, -, ht, -⟩ | ⟨-, vars, ht⟩ | ⟨k, hk⟩ | ⟨-, vars, ht⟩
  · exact ⟨.Env [] [], witV_has_type hO hTW h⟩
  · exact ⟨E, ht⟩
  · exact ⟨_, ht⟩
  · exact ⟨.Env [] [], collV_has_type hO hTW hk⟩
  · exact ⟨_, ht⟩

/-- A witness of a type of function values is of it, in an environment without variables of types. -/
theorem awit_fn_has {O : Oracle} {Q : Program} {cg : Wits} {v : Value} {T : Ty} (hS : FnShape T)
    (hek : cg.ek T = none) (h : AWitV O Q cg.ek v T) :
    ∃ vars, O.has_type Q (.Env [] vars) v T = true := by
  rcases h with h | ⟨s, tps, E, rfl, -, ht, -⟩ | ⟨-, vars, ht⟩ | ⟨k, hk⟩ | ⟨h, -⟩
  · rcases hS with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [WitV, WitV.WitV0, keptTy] at h
  · rcases hS with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  · exact ⟨vars, ht⟩
  · rcases hS with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases v <;> simp [CollV] at hk
  · rw [hek] at h; cases h

/-- A witness of a type of elements that `cg` gives a kind is of it, in an environment without
variables of types. -/
theorem awit_el {O : Oracle} (hO : O.Sound) {Q : Program} (hTW : O.TypingWF Q) {cg : Wits} {v : Value}
    {T : Ty} {k : LK} (hk : cg.ek T = some k) (h : AWitV O Q cg.ek v T) :
    ∃ vars, O.has_type Q (.Env [] vars) v T = true := by
  rcases h with h | ⟨s, tps, E, rfl, hcl, -⟩ | ⟨-, vars, ht⟩ | ⟨k, hk⟩ | ⟨-, vars, ht⟩
  · exact ⟨[], witV_has_type hO hTW h⟩
  · rw [(cg.ek_wit _ (by simp [witKindT, ewitKind, hcl])).1] at hk
    cases hk
  · exact ⟨_, ht⟩
  · exact ⟨[], collV_has_type hO hTW hk⟩
  · exact ⟨_, ht⟩

/-- A witness of a type of function values is a closure. -/
theorem awit_clo {O : Oracle} (hO : O.Sound) {Q : Program} (hTW : O.TypingWF Q) {ek : Ty → Option LK}
    {v : Value} {T : Ty} (hs : FnShape T) (h : AWitV O Q ek v T) : ∃ ps b e, v = .ClosureV ps b e := by
  have hcl : ∀ {vars}, O.has_type Q (.Env [] vars) v T = true → ∃ ps b e, v = .ClosureV ps b e := by
    intro vars ht
    cases v with
    | ClosureV ps b e => exact ⟨ps, b, e, rfl⟩
    | _ =>
      exfalso
      rcases hs with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> (rw [(hTW.so hO).has_type] at ht <;> try twf) <;> simp at ht
  rcases h with h | ⟨s, tps, E, rfl, -, ht⟩ | ⟨-, vars, ht⟩ | ⟨k, hk⟩ | ⟨-, vars, ht⟩
  · rcases hs with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [WitV, WitV.WitV0, keptTy] at h
  · rcases hs with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  · exact hcl ht
  · exfalso
    rcases hs with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases v <;> simp [CollV] at hk
  · exact hcl ht

theorem resolve_awit {O : Oracle} (hO : O.Sound) {Q : Program} {ek : Ty → Option LK} {v : Value}
    {T : Ty} (tys : List TypeBinding) (h : AWitV O Q ek v T) (hek : ek T = none) (hn : ∀ Ts, T ≠ .TupleType Ts) (hf : ¬ FnShape T)
    (hc : ∀ k, ¬ CollV v T k) : O.resolve tys T = T := by
  rcases h with h | ⟨s, tps, E, rfl, hcl, -⟩ | ⟨hs, -⟩ | ⟨k, hk⟩ | ⟨hk, -⟩
  · unfold WitV at h
    split at h
    · exact absurd rfl (hn _)
    · have hk := h.1
      cases T <;> simp [keptTy] at hk <;> simp [hO.resolve]
  · exact resolve_closed hO tys (by simpa [closedTy] using hcl)
  · exact absurd hs hf
  · exact absurd hk (hc k)
  · rw [hek] at hk; cases hk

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
`WitV` that it lowers to itself, or a set or a map of primitive values, which is related to it by its
members or its lookups. -/
theorem awit_vh {cd : Ty → Value → Int} {CT : DCodes} {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) {L : Link} {y : Id} {v : Value}
    {T' T : Ty} {K : CMap} {D : List Data} {Rf : List Refinement} {C : Codes}
    {I : Id → Option Id}
    (hM : dataMapOk R.ctors R.sorts K D L.μ = true) (hRC : RefCtors R.funs R.ctors R.sorts K D Rf I L.μ)
    (hC : ∀ T v, ∃ B, C (cd T v) = some B ∧ B v) (hrep : OwnReps R.ctors L.μ C) (hw : AWitV O R.program (L.wits R).ek v T')
    (hek : (L.wits R).ek T' = none)
    (hc : (witTyEq T' T || (fieldTyOk L.μ T' T && adtWitOk R L y) || witTupOk D T' T ||
      witFnTyOk (L.wits R) T' T || (witCollOk T' T && adtWitOk R L y)) = true) {w : Value} (hvw : LowOf cd K v w) :
    (VR K C v w ∨ VK K C .any v w CT ∧ ∃ U k, CollV v U k) ∧ HasV D w T ∧
      (fieldTyOk L.μ T' T = true ∨
        (T' = T ∧ ∀ {P : Program}, O.TypingWF P → ∀ E, O.has_type P E w T = true) ∨
        T = .IntegerType ∧ ∃ ps b e, v = .ClosureV ps b e) := by
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
  rcases hc with hc | hcl
  rotate_left
  · obtain ⟨hcl, -⟩ := hcl
    simp only [witCollOk, Bool.and_eq_true] at hcl
    obtain ⟨hs, he⟩ := hcl
    cases Inox.Lowered.tyEq_eq _ _ _ he
    obtain ⟨k, hk⟩ : ∃ k, CollV v T' k := by
      rcases hw with hw | ⟨_, _, _, rfl, -⟩ | ⟨⟨_, _, rfl⟩ | ⟨_, _, rfl⟩, -⟩ | hk | ⟨hk, -⟩
      · revert hs; cases T' <;> simp <;> simp [WitV, WitV.WitV0, keptTy] at hw
      · simp at hs
      · simp at hs
      · simp at hs
      · exact hk
      · rw [hek] at hk; cases hk
    have hl := lowOf_noClo (fun _ => 0) hvw (collV_noClo hk)
    subst hl
    obtain ⟨h1, h2, h3⟩ := collV_low (cd := fun _ => 0) (CT := CT) (K := K) (C := C) (D := D) hk
    exact ⟨.inr ⟨collV_any hk h1, _, _, hk⟩, h2, .inr (.inl ⟨rfl, fun hP E => collV_has_type hO hP h3⟩)⟩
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
      exact ⟨.inl (.code hB hb), by simp [HasV], .inr (.inr ⟨rfl, ps, b, e, rfl⟩)⟩
    | other h => exact absurd rfl (h ps b e)
  rcases hc with (hc | ⟨hft, -⟩) | hc
  · obtain ⟨rfl, hT⟩ := witTyEq_eq hc
    have hw' : WitV v T' := awit_witV (fun U h => ((L.wits R).ek_wit U h).1) hw hT
    have hw0 := (witV_kept hT).mp hw'
    have hp := witV0_prim hw0
    have hl : w = v := by
      rw [lowOf_noClo (fun _ => 0) hvw (by cases v <;> simp_all [IsPrim, contains_function])]
      exact witV0_low hw0
    subst hl
    exact ⟨.inl (.prim hp), kept_hasV hw0, .inr (.inl ⟨rfl, fun hP _ => witV_has_type hO hP hw'⟩)⟩
  · obtain ⟨E, ht⟩ := awit_has hO hTW hw
    obtain ⟨h1, h2⟩ := lower_vhL (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hM hRC hC hrep
      (sizeOf v + 1) v (by omega) (sizeOf (env_types E) + sizeOf T' + 1) T' T E (by omega) ht
      (by rw [resolve_awit hO _ hw hek (fun Ts h => by subst h; simp [fieldTyOk] at hft)
        (by rintro (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;> simp [fieldTyOk] at hft)
        (fun k hk => by
          rcases collV_cases hk with ⟨_, _, _, _, -, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, -, rfl, -⟩ <;>
            simp [fieldTyOk] at hft)]; exact hft) w hvw
    exact ⟨.inl h1, h2, .inl hft⟩
  · obtain ⟨rfl, Ts, rfl, hT, hf⟩ := witTupOk_spec hc
    have hw' : WitV v (.TupleType Ts) := by
      rcases hw with hw | ⟨_, _, _, h, -⟩ | ⟨⟨_, _, h⟩ | ⟨_, _, h⟩, -⟩ | ⟨_, h⟩ | ⟨h, -⟩
      · exact hw
      rotate_right
      · rw [hek] at h; cases h
      rotate_right
      · cases v <;> simp [CollV] at h
      all_goals cases h
    obtain ⟨vs, rfl, hw'⟩ := witV_tuple hw'
    have hl : w = .TupleV vs := by
      rw [lowOf_noClo (fun _ => 0) hvw (by simp [contains_function, witV0s_noClo hw'])]
      simp [lowerV, witV0s_low hw']
    subst hl
    exact ⟨.inl (.tuple (witV0s_vrs hw')), tup_hasV hT hf hw', .inr (.inl ⟨rfl, fun hP _ => witV_has_type hO hP hw'⟩)⟩

/-- A value of the kind of a parameter of a primitive type is of that type. -/
theorem ofTy_of_has_scalar {L : Link} {R : InputRead} {Cd : Vals}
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
theorem has_prims {L : Link} {R : InputRead} {Cd : Vals} {τ : List (Id × Id)}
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
      (.UninterpretedCall u [] (ps.map .Variable))) ∧ ps.Nodup ∧ Ts.length = ps.length) ∧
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
            exact ⟨⟨ps, pts, rt, hl, hnd, by simpa using hc2.1.1⟩, ⟨u', T, hfd, hst⟩, hc2.1.2, hc2.2⟩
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

theorem has_primKs {L : Link} {R : InputRead} {Cd : Vals} {Ts : List Ty}
    {vs : List Value} (hT : Ts.all keptTy = true)
    (h : Has (L.sig R).kinds Cd (.tuple (Ts.map primK)) (.TupleV vs)) :
    List.Forall₂ (fun v T => OfTy R.ctors R.sorts T v) vs Ts := by
  rw [List.map_congr_left fun T h => primK_eq (τ := []) (ds := {}) (fg := []) (cg := [])
    (List.all_eq_true.mp hT T h)] at h
  exact has_prims (all_basicTy hT) h

/-- A value of a type of `keptTy` is of its kind. -/
theorem has_primK {K : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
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
      have hft := (hit.2.2 u' [] _ hfm [] ps' b hmi rfl).1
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
    (hv : unintEval noGraph O R.program fuel u vs = .Ok v) : OfTy R.ctors R.sorts (baseTy U) v :=
  gf_unint_ofTy_sem hO hTW hit hi hpr (unintSem_of_eval hO hTW hv)

/-- Where the evaluator of the proofs gets stuck on an uninterpreted function, the function has
no value in the semantics, whatever the fuel. -/
theorem unintSem_ne_of_stuck {O : Oracle} (hO : O.Sound) {Ps : Program} (hTW : O.TypingWF Ps)
    {n : Int} {u : Id} {vs : List Value} (h : unintEval noGraph O Ps n u vs = .Stuck) (m : Int)
    (v : Value) : unintSem O Ps m u vs ≠ .Ok v := by
  intro hv
  have hn : ¬ n ≤ 0 := by intro h0; simp [unintEval, h0] at h
  have hm : ¬ m ≤ 0 := by intro h0; simp [unintSem, h0] at hv
  unfold unintEval at h
  unfold unintSem at hv
  simp only [hn, hm, ite_false] at h hv
  cases Ps with
  | Program fs cs ss is eq fe =>
  simp only at h hv
  split at hv
  · next f0 tps ps b hl =>
    split at hv
    · next bs hbs =>
      simp only [hl, hbs] at h
      refine Inox.Truth.fapply_stuck_no_apply (P := .Program fs cs ss is eq fe)
        (f := .ClosureV [] b (.Env [] bs)) (vs := [])
        (n := n) hO hTW ?_ m v ?_
      · rw [fapplyA]
        simpa [hn, param_ids, bind_all, append_env] using h
      · rw [apply]
        simpa [hm, param_ids, bind_all, append_env] using hv
    · cases hv
    · cases hv
  · cases hv
  · cases hv

/-- A call of a function of `gfInfo` that the evaluator of the proofs gets stuck on, with
arguments of the types of its parameters, has no value: `gfFn` is stuck there. -/
theorem gfFn_stuck {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {f u : Id} {Ts : List Ty} {U : Ty} (hi : gfInfo R f = some (u, Ts, U)) {vs : List Value}
    (hpr : List.Forall₂ (fun v T => OfTy R.ctors R.sorts T v) vs Ts) {fuel : Int}
    {tps : List Ty} {tenv : List TypeBinding}
    (hs : fcall noGraph O R.program fuel f tps tenv vs = .Stuck) :
    gfFn O R u U vs = .Stuck := by
  obtain ⟨⟨ps, pts, rt, hfl, hnd, hlen⟩, -, -, -⟩ := gfInfo_spec hi
  obtain ⟨-, hb | ⟨bs, hbs, hb⟩⟩ := Inox.Lowered.fcall_stuck_inv (G := noGraph) rfl
    (show FunIn f [] ps (.UninterpretedCall u [] (ps.map .Variable)) R.program from
      ⟨pts, rt, hfl⟩) hs
  · obtain ⟨bs, hbs⟩ := Inox.Typing.bind_all_of_length ps vs (hpr.length_eq.trans hlen)
    rw [hbs] at hb; cases hb
  · rw [feval_unint hO (Inox.Subst.feval_vars (Inox.Lowered.bind_lookups hnd hbs))] at hb
    unfold gfFn
    rw [dite_eq_right]
    rintro ⟨v, ⟨m, hv⟩, -⟩
    exact unintSem_ne_of_stuck hO hTW hb m v hv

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
    (hv : unintEval noGraph O R.program fuel u vs = .Ok v)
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

/-- The graph `G` answers the calls of the functions of the query that the functions of the input
of `gf` are lowered to calls of only where these have values. -/
def GfsTruth (G : Graph) (O : Oracle) (R : InputRead) (L : Link) : Prop :=
  ∀ f g ks k, (L.sig R).gfuns f = some (g, ks, k) → ∃ gg, G g = some gg ∧
    ∀ tps tenv vs q, vs.length = ks.length → gg vs = .Ok q →
      ∃ n, call O R.program true n f tps tenv vs = .Ok q

/-- The graph of the link answers these calls so. -/
theorem gfsTruth_link {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L : Link}
    {C : Codes} {D : List Data}
    (hgf : (L.gf.map Prod.snd).Nodup ∧ ∀ p ∈ L.gf, gfCheck R r L p = true) :
    GfsTruth (appGraph cd O R L C D) O R L := by
  intro f g ks k h
  simp only [Link.sig] at h
  split at h
  · rename_i g0 u Ts U hl hi
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨⟨ps, pts, rt, hfl, hnd, hlen⟩, -, -, -⟩ := gfInfo_spec hi
    have hm := Inox.Lowered.mem_of_lookup hl
    obtain ⟨-, hT, hυc, hmc, hcs0, hfp0, hlm0, hlc0, hlf0, hty0, -, -⟩ :=
      gfCheck_spec (hgf.2 _ hm)
    refine ⟨_, gf_graph hgf.1 hm hi hT hυc hmc hcs0 hfp0 hlm0 hlc0 hlf0 hty0,
      fun tps tenv vs q hvs hq => ?_⟩
    unfold gfFn at hq
    split at hq
    · next hex =>
      injection hq with hq
      obtain ⟨⟨n, hn⟩, -⟩ := hex.choose_spec
      rw [hq] at hn
      have hpos : ¬ n ≤ 0 := fun h0 => by simp [unintSem, h0] at hn
      obtain ⟨bs, hbs⟩ := bind_all_ok' (ids := ps) (vs := vs) (by simp at hvs; omega)
      refine ⟨n + 1, ?_⟩
      rw [call_of_sem (show FunIn f [] ps (.UninterpretedCall u [] (ps.map .Variable)) R.program from
        ⟨pts, rt, hfl⟩) (by omega) hbs, show n + 1 - 1 = n by omega,
        eval_unint_sem hO (eval_vars_sem (Inox.Lowered.bind_lookups hnd hbs))]
      exact hn
    · cases hq
  · cases h

/-- What `nfCheck` checks of the function `f` of the failures of the applications that `g` makes. -/
theorem nfCheck_spec {R : InputRead} {r : TermSteps} {L : Link} {f g : Id}
    (hc : nfCheck R r L (f, g) = true) :
    (foDatas (dataOf r)).all (foData (dataOf r) (foDatas (dataOf r))) = true ∧
    (∃ Ts U, L.appTy R g = some (.FunctionType Ts U)) ∧ (∀ s ∈ freeSigs r, s.name = f →
      s.app = false ∧ s.fail = false ∧ s.ret = .BooleanType ∧
        ∃ Ts', s.params.map Prod.snd = .IntegerType :: Ts' ∧
          ∀ T ∈ Ts', qArg (foDatas (dataOf r)) T = true) ∧
    L.appTy R f = none ∧ (∀ p ∈ L.υ, p.2 ≠ f) ∧ (∀ m ∈ L.mg, m.h ≠ f ∧ m.c ≠ f) ∧
    (∀ p ∈ L.cs, p.1 ≠ f) ∧ (∀ q ∈ L.fps, q.1 ≠ f) ∧ L.lm.lookup f = none ∧
    L.lc.lookup f = none ∧ L.lf.lookup f = none ∧ (∀ t ∈ L.tysAll, t.1 ≠ f) ∧
    (∀ p ∈ L.gf, p.2 ≠ f) ∧ (∀ p ∈ L.φ, p.2 ≠ f) ∧ (∀ e ∈ r.equations, (sigOf e).name ≠ f) := by
  unfold nfCheck at hc
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hSD, hg⟩, hs⟩, hT⟩, hυ⟩, hmg⟩, hcs⟩, hfps⟩, hlm⟩, hlc⟩, hlf⟩, htys⟩, hgf⟩, hφ⟩, he⟩ := hc
  simp only [List.all_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true] at hυ hmg hcs hfps htys hgf hφ he
  refine ⟨hSD, ?_, fun s hs0 hn => ?_, hT, hυ, hmg, hcs, hfps, hlm, hlc, hlf, htys, hgf, hφ, he⟩
  · split at hg
    · next Ts U h => exact ⟨Ts, U, h⟩
    · cases hg
  · have := List.all_eq_true.mp hs s hs0
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, Bool.not_eq_true'] at this
    rcases this with h1 | ⟨⟨⟨ha, hf⟩, hr⟩, hp⟩
    · exact absurd hn h1
    · refine ⟨ha, hf, ?_, ?_⟩
      · revert hr
        cases s.ret <;> simp
      · split at hp
        · next Ts h => exact ⟨Ts, h, List.all_eq_true.mp hp⟩
        · cases hp

/-- The graph answers a function of `nf` that no other table answers by whether the graph of the
applications has no answer. -/
theorem nf_graph {O : Oracle} {R : InputRead} {L : Link} {C : Codes} {D : List Data} {f g : Id}
    (hnd : (L.nf.map Prod.fst).Nodup) (hm : (f, g) ∈ L.nf) {Ts : List Ty} {U : Ty}
    (hTg : L.appTy R g = some (.FunctionType Ts U)) (hT : L.appTy R f = none)
    (hυ : ∀ p ∈ L.υ, p.2 ≠ f) (hmg : ∀ m ∈ L.mg, m.h ≠ f ∧ m.c ≠ f) (hcs : ∀ p ∈ L.cs, p.1 ≠ f)
    (hfp : ∀ q ∈ L.fps, q.1 ≠ f) (hl : L.lm.lookup f = none) (hlc : L.lc.lookup f = none)
    (hlf : L.lf.lookup f = none) (hty : ∀ t ∈ L.tysAll, t.1 ≠ f) (hgf : ∀ p ∈ L.gf, p.2 ≠ f) :
    ∃ gg ff, appGraph cd O R L C D g = some gg ∧ appGraph cd O R L C D f = some ff ∧
      (gg = wrapF (fnRes L.fg U) (appFun cd O R (L.sig R).cmap C (linkCT O cd R L) L.τ L.τs L.μ
        (L.ds R) L.fg (L.cg R) (L.argTyped R) (L.argsW cd O R C Ts) Ts U)) ∧
      ∀ vs, ∃ b, ff vs = .Ok (.BoolV b) ∧ (b = true ↔ ¬ ∃ a, gg vs = .Ok a) := by
  classical
  have h1 : L.mg.any (·.h == f) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hmg m hm').1 (by simpa using he)
  have h2 : L.mg.any (·.c == f) = false :=
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨m, hm', he⟩ := List.any_eq_true.mp h
      exact (hmg m hm').2 (by simpa using he)
  have ht : L.tys.find? (·.1 == f) = none :=
    List.find?_eq_none.mpr fun q hq he => hty q (List.mem_append_left _ hq) (by simpa using he)
  have htD : L.tysD.find? (·.1 == f) = none :=
    List.find?_eq_none.mpr fun q hq he => hty _
      (List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩)) (by simpa using he)
  have hg0 : L.gf.find? (·.2 == f) = none :=
    List.find?_eq_none.mpr fun q hq he => hgf q hq (by simpa using he)
  obtain ⟨q, hq⟩ : ∃ q, L.nf.find? (·.1 == f) = some q := by
    rcases h' : L.nf.find? (·.1 == f) with _ | q
    · exact absurd (List.find?_eq_none.mp h' _ hm) (by simp)
    · exact ⟨q, h'⟩
  have hq1 : q = (f, g) := eq_of_nodup_map hnd (List.mem_of_find?_eq_some hq) hm
    (by simpa using List.find?_some hq)
  subst hq1
  refine ⟨_, _, by simp only [appGraph, hTg], ?_, rfl, fun vs => ⟨_, rfl, decide_eq_true_iff⟩⟩
  unfold appGraph
  rw [hT, List.find?_eq_none.mpr fun q hq he => hυ q hq (by simpa using he)]
  simp only [mergeGraph]
  rw [ite_eq_right (by simp only [h1]; decide), ite_eq_right (by simp only [h2]; decide),
    List.find?_eq_none.mpr fun q hq he => hcs q hq (by simpa using he), hl,
    List.find?_eq_none.mpr fun q hq he => hfp q hq (by simpa using he), hlc, hlf]
  simp [typingGraph, ht, htD, gfGraph, hg0, nfGraph, hq, hTg]

/-- The graph answers the function `f` everywhere, by whether its answer for `g` is none. -/
def NoAnswer (G : Graph) (f g : Id) : Prop :=
  ∃ gg ff, G g = some gg ∧ G f = some ff ∧
    ∀ vs, ∃ b, ff vs = .Ok (.BoolV b) ∧ (b = true ↔ ¬ ∃ a, gg vs = .Ok a)

/-- `nf_graph` of a function that `nfCheck` accepts. -/
theorem nf_graph_check {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {C : Codes}
    {D : List Data} {f g : Id} (hnd : (L.nf.map Prod.fst).Nodup) (hm : (f, g) ∈ L.nf)
    (hc : nfCheck R r L (f, g) = true) :
    ∃ gg ff Ts U, appGraph cd O R L C D g = some gg ∧ appGraph cd O R L C D f = some ff ∧
      (gg = wrapF (fnRes L.fg U) (appFun cd O R (L.sig R).cmap C (linkCT O cd R L) L.τ L.τs L.μ
        (L.ds R) L.fg (L.cg R) (L.argTyped R) (L.argsW cd O R C Ts) Ts U)) ∧
      ∀ vs, ∃ b, ff vs = .Ok (.BoolV b) ∧ (b = true ↔ ¬ ∃ a, gg vs = .Ok a) := by
  obtain ⟨-, ⟨Ts, U, hTg⟩, -, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -, -⟩ := nfCheck_spec hc
  obtain ⟨gg, ff, ha, hb, hw, hd⟩ :=
    nf_graph (cd := cd) (O := O) (C := C) (D := D) hnd hm hTg h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact ⟨gg, ff, Ts, U, ha, hb, hw, hd⟩

/-- A function of `nf` is one of Booleans that is the same SMT value at arguments with the same SMT
values. -/
theorem nf_ty {O : Oracle} {R : InputRead} {r : TermSteps} (hsrc : DataOk (dataOf r)) {L : Link}
    {C : Codes} {s : Sig} (hs : s ∈ freeSigs r) {g : Id}
    (hnd : (L.nf.map Prod.fst).Nodup) (hm : (s.name, g) ∈ L.nf)
    (hc : nfCheck R r L (s.name, g) = true) :
    GraphTy (appGraph cd O R L C (dataOf r)) (dataOf r) s := by
  obtain ⟨hSD, -, hsig, -⟩ := nfCheck_spec hc
  obtain ⟨-, -, hret, Ts', hps, hTs'⟩ := hsig s hs rfl
  obtain ⟨gg, ff, Ts, U, -, hf, hw, hd⟩ :=
    nf_graph_check (cd := cd) (O := O) (C := C) (D := dataOf r) hnd hm hc
  refine ⟨ff, hf, fun vs v hvs hv => ?_⟩
  obtain ⟨b, hb, hbi⟩ := hd vs
  rw [hb] at hv
  cases hv
  refine ⟨by rw [hret]; trivial, fun vs' v' hvs' he hv' => ?_⟩
  obtain ⟨b', hb', hbi'⟩ := hd vs'
  rw [hb'] at hv'
  cases hv'
  rw [hps] at hvs hvs'
  have := trVs_canonDs hsrc hSD vs vs' (.IntegerType :: Ts') (fun T hT' => by
    rcases List.mem_cons.mp hT' with rfl | h
    · rfl
    · exact hTs' T h) (hasVs_iff.mpr hvs) (hasVs_iff.mpr hvs') he
  have hgg : gg vs = gg vs' := by
    rw [hw]
    exact wrapF_congr (appFun_congr_canonD argsRel_argsW this)
  have : b = b' := Bool.eq_iff_iff.mpr (by rw [hbi, hbi', hgg])
  rw [this]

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
    (hv : unintEval noGraph O R.program fuel f vs = .Ok v) :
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
`PiType ps U`, at arguments of the erased types of its parameters: it is of the erased type of its
result, and where the arguments have the types of the parameters, it has the type `U`, with the
parameters bound to the arguments. -/
theorem unint_answer {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) (hit : R.InterpsTyped O) {f : Id} {ps : List Param} {U : Ty}
    (hfm : (f, [], Ty.PiType ps U) ∈ R.unintTys) {fuel : Int} {vs : List Value} {v : Value}
    (hargs : List.Forall₂ (ArgOf O R) vs (param_types ps))
    (hv : unintEval noGraph O R.program fuel f vs = .Ok v) :
    OfTy R.ctors R.sorts (baseTy U) v ∧
      (O.params_have_types R.program (.Env [] []) vs ps = true → ∃ bs,
        bind_all (param_ids ps) vs = .Ok bs ∧
          O.has_type R.program (.Env [] (append_env bs [])) v U = true) := by
  obtain ⟨ps', b, hmi, happ⟩ := unintEval_apply hO hTW (.PiType ps U) hv
  have hft := (hit.2.2 f [] _ hfm [] ps' b hmi rfl).1
  simp only [List.zip_nil_left, tyAt_nil] at hft
  unfold FunTyped FunTypedE at hft
  obtain ⟨hof, hty⟩ := (hft.2.2 vs hargs).answer hTW fuel v happ
  exact ⟨hof, hty⟩

/-- The typed result of `unint_answer` where the functions are total, whatever the refinements of the parameters
(`ResultsRefined`), or where the arguments have the types of the parameters. -/
theorem unint_typed {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) (hit : R.InterpsTyped O) {f : Id} {ps : List Param} {U : Ty}
    (hfm : (f, [], Ty.PiType ps U) ∈ R.unintTys) {fuel : Int} {vs : List Value} {v : Value}
    (hargs : List.Forall₂ (ArgOf O R) vs (param_types ps))
    (hpt : R.total = true ∨ O.params_have_types R.program (.Env [] []) vs ps = true)
    (hv : unintEval noGraph O R.program fuel f vs = .Ok v) :
    ∃ bs, bind_all (param_ids ps) vs = .Ok bs ∧
      O.has_type R.program (.Env [] (append_env bs [])) v U = true := by
  rcases hpt with htot | hpt
  · obtain ⟨ps', b, hmi, happ⟩ := unintEval_apply hO hTW (.PiType ps U) hv
    have hrr := (hit.2.2 f [] _ hfm [] ps' b hmi rfl).2.2 htot
    simp only [List.zip_nil_left, tyAt_nil] at hrr
    obtain ⟨bs, hbs⟩ := Inox.Simplified.bind_of_length (param_ids ps) vs (by
      rw [hargs.length_eq, param_types_len, Inox.Simplified.param_ids_length])
    exact ⟨bs, hbs, hrr vs hargs fuel v happ bs hbs⟩
  · exact (unint_answer hO hTW hit hfm hargs hv).2 hpt

theorem param_ids_types_length : ∀ ps : List Param, (param_ids ps).length = (param_types ps).length
  | [] => rfl
  | .Param _ _ :: ps => by simp [param_ids, param_types, param_ids_types_length ps]

/-- The arguments of parameters of types of `argL` are of them, whatever the refinements. -/
theorem argOfs_argL {O : Oracle} {R : InputRead} {S : List Id} {A : Insts}
    {τ : List (Id × Id)} {ds : Insts} {fo : Ty → Bool}
    {Tk : Id → List Ty → Option (Id × List LK)}
    {E : Id → Bool} (hR : RichIn ds R.ctors R.sorts Tk E fo)
    (hS : S.all (plainSort R.ctors R.sorts S A) = true)
    (hfo : ∀ T, fo T = true → FoTy R.program (erase T)) {vs : List Value} {Ts : List Ty} (hT : ∀ T ∈ Ts, argL S A τ ds fo T = true)
    (h : List.Forall₂ (fun v T => OfTy R.ctors R.sorts T v) vs Ts) :
    List.Forall₂ (ArgOf O R) vs Ts :=
  Inox.Bridge.forall₂_imp_mem2 h fun _ _ T hm hv =>
    ⟨hv, (argL_tcv (O := O) (P := R.program) hR hS hfo T (hT T hm) hv).1⟩

/-- The refinements of the results of the uninterpreted functions of `refsOf` hold of the
results of their interpretations, with some fuel, where their arguments are of the kinds of the
parameters of the functions that applications of their codes call, and, where the parameters have
refinements, where the typing symbols of these are `true` at the lowered arguments. -/
theorem ref_holds {O : Oracle} (hO : O.Sound) (hR : O.Respects) {R : InputRead} (hTW : O.TypingWF R.program) (hCC : ClassCodes O R.program cd)
    {r : TermSteps} {L : Link} [PerLink O R L] (hgtc : ∀ p ∈ L.gt, gtCheck R r L p = true)
    (hcl : L.CloSorts R (L.cloSorts R)) (hit : R.InterpsTyped O) (hυ : unintsCheck R r L = true)
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (hD : DataOk (dataOf r)) (hFo : FoData (dataOf r))
    (hM : dataMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.μ = true)
    (hK : ∀ c tps d tps' c', (L.sig R).ctors c tps = some c' →
      (L.sig R).ctors d tps' = some c' → c = d)
    (hur : L.ur = L.refsOf R) {G : Graph}
    (hG : ∀ f c g, (L.sig R).unints f = some (c, g) → ∀ ts, L.uguardOf R f = some ts →
      ∀ t, some t ∈ ts → ∀ g k T, L.tys.find? (·.1 == t) = some (g, k, T) →
        G t = some (typingGB (L.mngC O cd R t) (dataOf r) O R.program (L.sig R).cmap
          (L.fnCodes O cd R (codesT O R.program cd) T) (.Env [] []) k T)) :
    ∀ f xs y pred, (L.refsOf R).lookup f = some (xs, y, pred) → ∀ c g ks k,
      (L.sig R).unints f = some (c, g) → (L.sig R).apps g = some (ks, k) → ∀ fuel vs v,
      Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) →
      unintEval noGraph O R.program fuel f vs = .Ok v → ∃ bs, bind_all xs vs = .Ok bs ∧
        (L.uguardOf R f = none → ∃ fuel0,
          feval noGraph O R.program fuel0 (.Env [] (.Binding y v :: bs)) pred =
            .Ok (.BoolV true)) ∧
        (∀ f' ps U, R.unintTys.find? (·.1 == f) = some (f', [], .PiType ps U) →
          OfTy R.ctors R.sorts (baseTy U) v) ∧
        ∀ ts, L.uguardOf R f = some ts → ∀ vs', VKs (L.sig R).cmap (codesT O R.program cd) ks vs vs'
          (linkCT O cd R L) → ∃ gs,
          Inox.Lowered.GuardVals G ts vs' gs ∧ (gs.all id = true → ∃ fuel0,
            feval noGraph O R.program fuel0 (.Env [] (.Binding y v :: bs)) pred =
              .Ok (.BoolV true)) := by
  intro f xs y pred hr c g ks k hu hg fuel vs v hHas hv
  obtain ⟨f', ps, B, hfd, rfl, hpt, hbe⟩ := refsOf_spec hr
  have hu0 := hu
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
    obtain ⟨hbase, hsy⟩ := hpt
    rw [xTy_fv (fvTy_unint hvn hfd)] at hxT
    have hTs : Ts = (param_types ps).map erase := by
      simp only [plainTy, Option.some.injEq, Ty.FunctionType.injEq] at hxT
      rw [← hxT.1, erase_params_types, erase_all_eq_map]
    have hks : Ts.map (paramKind L.τ (L.ds R) L.fg (L.cg R)) =
        (param_types ps).map (L.parKind R) := by rw [hTs, List.map_map]; rfl
    obtain ⟨-, hg⟩ := sig_apps_inv hg
    simp only [hgT, Option.bind_some, funKinds, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hg
    obtain ⟨rfl, -⟩ := hg
    rw [hks] at hHas
    have hargT : List.Forall₂ (ArgT O R (L.argTyped R)) vs ((param_types ps).map erase) := by
      refine (args_of_has_fn (plainSorts_ok L R) hcl hgtc (fun T hT => ?_) (hTs ▸ argTys_per (O := O) hgT) (by
        rw [List.map_map]; exact hHas)).2
      obtain ⟨T0, hT0, rfl⟩ := List.mem_map.mp hT
      exact refPar_arg (hbase T0 hT0)
    have hargs : List.Forall₂ (ArgOf O R) vs (param_types ps) :=
      argOfs_of_erase (by rw [erase_all_eq_map]; exact args_of_argT hargT)
    obtain ⟨bs, hbs⟩ : ∃ bs, bind_all (param_ids ps) vs = .Ok bs := by
      refine Inox.Bridge.bind_all_ok ?_
      have h1 := hargs.length_eq
      rw [h1]
      exact (param_ids_types_length ps)
    have hof := (unint_answer hO hTW hit hfm hargs hv).1
    have hargP : List.Forall₂ (fun v T => ArgOf O R v (erase T) ∧ (isFnTy T = true →
        L.argTyped R (erase T) = true → ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true))
          vs (param_types ps) :=
      (List.forall₂_map_right_iff.mp hargT).imp fun v T h => ⟨h.1, fun hf ha E => by
        rw [← erase_erase T]; exact h.2.1 (by rw [isFnTy_erase_eq]; exact hf) ha E⟩
    -- the refinement holds where the arguments are of the types of the parameters, and in total mode
    have hheld : (R.total = true ∨ O.params_have_types R.program (.Env [] []) vs ps = true) →
        ∃ fuel0, feval noGraph O R.program fuel0 (.Env [] (.Binding y v :: bs)) pred =
          .Ok (.BoolV true) := by
      intro hpht
      obtain ⟨bs2, hbs2, ht⟩ := unint_typed hO hTW hit hfm hargs hpht hv
      rw [hbs] at hbs2
      cases hbs2
      obtain ⟨hw_hh, hh⟩ := (refHolds_of_has_type hO hTW _ ht).1
      have hh0 := hh
      rw [(hTW.so hO).holds _ _ _ hw_hh] at hh
      simp only [decide_eq_true_eq, Bool.and_eq_true] at hh
      obtain ⟨fuel0, w0, he, hw0⟩ := hh
      obtain rfl := holds_bool (by
        simp only [InputRead.program] at he
        exact boolExpr_eval hO hbe he) hw0
      obtain ⟨fuel1, hp1⟩ := feval_of_holds hO hR hTW hh0 he
      exact ⟨fuel1, by simpa [env_bind, append_env_nil] using hp1⟩
    refine ⟨bs, hbs, fun hug => ?_, fun f'' ps'' U'' hfd'' => ?_, fun ts hts vs' hvs' => ?_⟩
    · simp only [Link.uguardOf, hfd] at hug
      split at hug
      · next hall =>
        rcases Bool.or_eq_true _ _ ▸ hall with htot | hall
        · exact hheld (.inl htot)
        · exact hheld (.inr (params_free (L := L) hO hTW hargP (List.all_eq_true.mp hall)))
      · next hall =>
        rcases hsy with (htot | hsy) | hsy
        · simp [htot] at hall
        · simp [List.all_eq_true.mpr hsy] at hall
        · rw [hug] at hsy; cases hsy
    · rw [hfd] at hfd''
      cases hfd''
      exact hof
    · obtain ⟨htot, hts'⟩ : R.total = false ∧ L.paramSyms R (param_types ps) = some ts := by
        have := hts
        simp only [Link.uguardOf, hfd] at this
        split at this
        · cases this
        · next hn => exact ⟨by revert hn; cases R.total <;> simp, this⟩
      obtain ⟨hQ, hsorts⟩ := guardSortsOk_spec hυ htot (hur ▸ hr) hfd
      have hsorts' : ∀ T ∈ param_types ps, L.decTy R T = true → L.freePar R T = false →
          collTy R.funs R.ctors R.sorts T = true ∨
            ∃ A, parSort (dataOf r) (plainDatas (dataOf r)) L.μ L.τ T = some A := fun T hT h1 h2 => by
        rcases (hsorts T hT).1 with (((h | h) | h) | h) | h
        · rw [h] at h2; cases h2
        · simp only [Link.decTy, Bool.and_eq_true] at h1
          have := argL_isFnTy h1.1
          rw [fnPar_isFnTy h] at this; cases this
        · exact .inl h
        · simp only [Link.decDeep, h1, Bool.not_true, Bool.false_and, Bool.false_eq_true] at h
        · exact .inr h
      have : NotByResults := ⟨fun on => by rw [PerLink.tot (O := O) (L := L) on] at htot; cases htot⟩
      have hDk : RkData O R.program (dataOf r) (L.sig R).cmap (rkIn (L.rkInsts R (dataOf r))) :=
        rkFix_ok (P := R.program) (fun h => by
          obtain ⟨fs, hl, -, hθ, -⟩ := link_kinds_inv h
          exact ⟨hθ, _, _, (Inox.Simplified.lookup_ctor_mem hl).1⟩) _ _
      obtain ⟨gs, hgs, hgt⟩ := params_of_syms hO hTW hCC hD hQ hM hK hDk hts'
        hsorts' (fun T hT hdd t A hs hty => by
          have h := (hsorts T hT).2
          simp only [deepParOk, hdd, hs, hty, Bool.not_true, Bool.false_or, Option.any_some, deepSort,
            Bool.and_eq_true] at h
          exact ⟨h.1.1.1, h.1.1.2, fragTy_of_kind hFo h.1.2, h.2⟩) hargP (hks ▸ hvs')
        fun t ht g k T hf => ⟨opn_uguard hfd hts ht hf, hG f' _ _ hu0 ts hts t ht g k T hf⟩
      exact ⟨gs, hgs, fun h => hheld (.inr (hgt h []))⟩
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
    {Cd : Vals} (hCd : Cd.Typed O R.program) {i s : Id} {tps : List Ty} {E : Env} {v : Value}
    (hdk : L.dataKind R i = true) (hi : L.instIs R i s tps = true)
    (hcl : closedTys tps = true) (ht : O.has_type R.program E v (.ADTType s tps) = true) :
    Has (L.sig R).kinds Cd (.data i) v := by
  simp only [Link.dataKind, Bool.and_eq_true, List.all_eq_true] at hdk
  obtain ⟨⟨hsS, hS⟩, hκc⟩ := hdk
  have hK := dataSorts_hK hS hκc
  obtain ⟨hnm, hsrt, htp⟩ := instIs_spec hi
  simp only [InputRead.program] at ht
  have h := has_data_of_has_type (Cd := Cd) hO hTW (List.all_eq_true.mpr hS) hK hCd
    (sizeOf v + 1) v (by omega) (sizeOf (env_types E) + sizeOf (Ty.ADTType s tps) + 1)
    (.ADTType s tps) E (by omega) ht (by
      rw [resolve_closed hO _ (t := .ADTType s tps) (by simpa [closedTy] using hcl)]
      simpa [PlainFieldE, Link.ins, hnm, hsrt, ← htp] using hsS)
  rw [resolve_closed hO _ (t := .ADTType s tps) (by simpa [closedTy] using hcl)] at h
  simpa [fieldKindOfTy, Link.ins, hnm] using h

/-- A witness of a sort of `dsorts` is of the datatype of the instance, from its typing. -/
theorem dsorts_has {O : Oracle} (hO : O.Sound) {L : Link} {R : InputRead} (hTW : O.TypingWF R.program)
    {Cd : Vals} (hCd : Cd.Typed O R.program) {s : Id} {tps : List Ty} {E : Env} {v : Value}
    (hd : (L.sig R).dsorts s (erase_all tps) = true)
    (hcl : closedTys tps = true) (ht : O.has_type R.program E v (.ADTType s tps) = true) :
    Has (L.sig R).kinds Cd (.data ((L.sig R).instOf s (erase_all tps))) v :=
  dataKind_has hO hTW hCd (dsorts_spec hd).1 (dsorts_spec hd).2 hcl ht

/-- A value of a sort of `dsorts`, at closed type arguments, has no function values in it. -/
theorem dsorts_noCloT {O : Oracle} (hO : O.Sound) {L : Link} {R : InputRead}
    (hTW : O.TypingWF R.program) {s : Id} {tps : List Ty} {E : Env} {v : Value}
    (hd : (L.sig R).dsorts s (erase_all tps) = true) (hcl : closedTys tps = true)
    (ht : O.has_type R.program E v (.ADTType s tps) = true) : contains_function v = false :=
  dataKind_noClo (dsorts_spec hd).1
    (dataKind_has (Cd := { code := fun _ _ => True }) hO hTW
      (fun _ _ _ _ _ _ _ => trivial) (dsorts_spec hd).1 (dsorts_spec hd).2 hcl ht)

theorem witData_spec {R : InputRead} {L : Link} {s : Id} (h : L.witData R s = true) :
    L.elemData R s = true ∧ tcvTy R.sorts (tcvSorts R.ctors R.sorts) (.ADTType s []) = true := by
  simpa only [Link.witData, Bool.and_eq_true] using h

/-- The values that Inox gives a type of elements that `Link.wits` gives a kind are of it for
`OfTy`. -/
theorem witEl_ofTy {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) {L : Link}
    {T : Ty} {k : LK} (hk : (L.wits R).ek T = some k) {vars : List Binding} {v : Value}
    (ht : O.has_type R.program (.Env [] vars) v T = true) : OfTy R.ctors R.sorts T v := by
  rcases Link.wits_ek hk with hk | ⟨-, hk⟩
  · exact ek_ofTy (P := R.program) hO hTW linkInsts_wit.name_nil (fun _ _ _ he _ _ ht => linkInsts_wit.ofTy hO hTW
      (fun _ hs => (witData_spec hs).2) he ht) hk ht
  · exact ofTy_of_tcv (tcv_of_clTy hO hTW (gk_spec hk).1 ht)

/-- The kind relates them to what the query has for them. -/
theorem witEl_vk {O : Oracle} {R : InputRead} {L : Link} {P : Program} {D : List Data}
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors D L.μ = true) (hC : Ctors R.program P (L.sig R))
    {T : Ty} {k : LK} (hk : (L.wits R).ek T = some k) {v : Value} (hv : OfTy R.ctors R.sorts T v) :
    VK (L.sig R).cmap (codesT O R.program cd) k v (witLow cd R L T v) (linkCT O cd R L) := by
  rcases Link.wits_ek hk with he | ⟨he, hg⟩
  rotate_right
  · rw [witLow_fn hk he]
    refine fnK_vk hC.ctorInj (gk_spec hg).2.2.1 (fun F g ps b e h => ?_) (rep_self hv)
    obtain ⟨_, hB0, hb0⟩ := codesAt_cd (linkCT_takes (O := O)) (O := O) (cd := cd) (R := R) (L := L) (h := g)
      (T := F) (cgFn_dTy h) (.ClosureV ps b e)
    exact vk_code_of hB0 hb0
  rw [witLow_some hk he]
  have hD : DataHas cd (CodeTy O R L) (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L)
      R.ctors R.sorts L.τ L.τs L.μ (L.witDs R) := fun _ _ _ he =>
    dataHas_link hC.ctorInj hdm _ _ _ (linkInsts_wit.ds he)
  exact ek_vk codesT_plain hD
    ⟨(L.sig R).eqSorts, fun _ _ _ he => elK_foK (linkInsts_wit.elK _ _ _ he), ElCtors.fo hC.eqKinds⟩
    hC.ctorInj he (rep_self hv)

/-- They are of the kind. -/
theorem witEl_has {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program) {L : Link}
    [PerLink O R L]
    {P : Program} {D : List Data} {cd : Ty → Value → Int}
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors D L.μ = true) (hC : Ctors R.program P (L.sig R))
    {T : Ty} {k : LK} (hk : (L.wits R).ek T = some k) {vars : List Binding} {v : Value}
    (ht : O.has_type R.program (.Env [] vars) v T = true) :
    Has (L.sig R).kinds (CodeTy O R L) k v := by
  rcases Link.wits_ek hk with he | ⟨-, hg⟩
  · exact ek_has (cd := cd) (K := (L.sig R).cmap) (C := codesT O R.program cd) (CT := linkCT O cd R L)
      (fun _ _ _ he => dataHas_link hC.ctorInj hdm _ _ _ (linkInsts_wit.ds he)) he (witEl_ofTy hO hTW hk ht)
  · exact gk_has hO hTW hg ht

/-- The variables of the query that witness function values are of their types of `wkeys` in
the link codes. -/
theorem keysIn_link {cd : Ty → Value → Int} {R : InputRead} {L : Link}
    (hnd : ((L.wkeys R).map Prod.fst).Nodup) :
    ∀ e ∈ Link.exs R, KeysIn (linkCT O cd R L) (L.wits R) (witKeysP R.program (L.wits R) L.ω e) := by
  intro e he k hk
  have hm : k ∈ L.wkeys R := List.mem_flatMap.mpr ⟨e, he, hk⟩
  exact ⟨fun _ => lookup_nodup hnd hm, .of (lookup_nodup hnd hm)⟩

/-- `keysIn_link` where the query also witnesses the parameters `ωg` gives, of the integers. -/
theorem keysIn_linkG {cd : Ty → Value → Int} {R : InputRead} {L : Link}
    (hnd : ((L.wkeys R).map Prod.fst).Nodup) (hgk : ∀ k ∈ L.gkeys R, k.2 = .IntegerType)
    (hgw : ∀ k ∈ L.gkeys R, (L.wkeys R).lookup k.1 = none) :
    ∀ e ∈ Link.exs R, KeysIn (linkCT O cd R L) (L.wits R)
      (witKeysP R.program (L.wits R) (L.ω ++ L.ωg) e) := by
  intro e he k hk
  rcases witKeysC_app R.funs (L.wits R) L.ω L.ωg e k hk with h | h
  · exact keysIn_link hnd e he k h
  · have hm : k ∈ L.gkeys R := List.mem_flatMap.mpr ⟨e, he, h⟩
    refine ⟨fun hF => ?_, fun _ T hT => ?_⟩
    · rw [hgk k hm] at hF
      rcases hF with ((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩) | h
      · cases h
      · cases h
      · cases h
      · rw [((L.wits R).ek_wit _ rfl).1] at h; cases h
    · have hT' : (L.wkeys R).lookup k.1 = some T := hT
      rw [hgw k hm] at hT'; cases hT'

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

/-- The integers that witness the parameters that no variable of the query stands for are their own
lowerings. -/
theorem witLow_unit {cd : Ty → Value → Int} {R : InputRead} {L : Link} (n : Int) :
    witLow cd R L .UnitType (.IntV n) = .IntV n := by
  unfold witLow
  split
  · split
    · simp only [lowC, lowerIn, wrapTy, lowerT_int]
    · simp [lowA, lowerV]
  · exact lowerT_int ..

/-- A witness of a function value, of a type of `wkeys`, lowered to its code at that type, is a
code that the dispatcher of the type takes. -/
theorem df_witFn {cd : Ty → Value → Int} {R : InputRead} {L : Link} {K : Id → List Ty → Option Id}
    {y : Id} {v : Value} {T : Ty} {g : Id} (hT : (linkCT O cd R L).wk.lookup y = some T)
    (hg : witFnKind (L.wits R) T = some (.code g)) :
    DF (L.sig R).cmap (linkCT O cd R L) (.code g) v (lowerT R.ctors R.sorts cd K (L.witCodeTy R y) v) := by
  have hT' : (L.wkeys R).lookup y = some T := hT
  obtain ⟨hS, -, g', hgg, hf⟩ := witFnKind_shape hg
  cases hgg
  obtain ⟨Ts, U, hap, her, -⟩ := witGraph_wg hf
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

/-- The instance that `witDK` gives is the one of `witInst`. -/
theorem witDK_inst {R : InputRead} {L : Link} {e : Expr} {s : Id} {tps : List Ty} {i : Id}
    (hd : exDK (L.witDK R) e s tps = some i) :
    witInst (L.sig R) (exDK (L.witDK R) e) s tps = some i := by
  unfold witInst
  cases h : dataWitI (L.sig R) s tps with
  | none => simpa using hd
  | some j =>
    have hj : j = L.nm s (erase_all tps) := by
      simp only [dataWitI] at h
      split at h <;> cases h
      rfl
    have hi : i = L.nm s (erase_all tps) := by
      unfold exDK at hd
      split at hd
      · cases hd
      · simp only [Link.witDK] at hd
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
  · have hh := fun Cd hCd => dataKind_has (Cd := Cd) hO hTW hCd hd hi hcl ht
    exact ⟨hh _ (fun _ _ _ _ _ _ _ => trivial), fun _ =>
      .noClo (dataKind_noClo hd (hh { code := fun _ _ => True } (fun _ _ _ _ _ _ _ => trivial)))⟩
  · have h := fnSort_of_has_type hO hTW hψ hfn hi (List.all_eq_true.mp hcl')
      (fun h ha => tysEqB_eq (by simpa [h, ha] using hUs)) ht
    exact ⟨h.1, fun cd => h.2 cd _ linkCT_takes _ rfl⟩

/-- A function value of a type of `FnPlainAt` whose function `compFn` gives is of the type of the
function values that it applies (`CodeTyE`), and is lowered to a code that it takes. -/
theorem compFn_codeTy {O : Oracle} {L : Link} {R : InputRead} {T : Ty} {g : Id} {w : Value}
    (h : L.compFn R T = some g) (hF : FnPlainAt O R T w) :
    CodeTyE O R L g w ∧ (FnShape T → ∀ (cd : Ty → Value → Int) (CT : DCodes), L.Takes R cd CT →
      DF (L.sig R).cmap CT (.code g) w (lowerT R.ctors R.sorts cd (L.sig R).ctors T w)) := by
  obtain ⟨Ts, U, ha, he⟩ := compFn_spec h
  obtain ⟨h1, h2⟩ := hF Ts U he
  refine ⟨⟨_, ha, h1, fun hlo E => by rw [he]; exact h2 ((loose_erase he).symm.trans hlo) E⟩, fun hS cd CT hCT => ?_⟩
  refine .code fun ps b env j hv hj => ?_
  subst hv
  simp only [lowerT_fnShape hS, Value.IntV.injEq] at hj
  subst hj
  exact hCT _ _ _ (by simp only [Link.dTy, ha, Option.getD_some]; exact he.symm)

mutual
/-- A component of a tuple of a type of `compKind` is of its kind, and relates to the value it
is lowered to as its kind does. -/
theorem comp_has_vk {O : Oracle} {L : Link} {R : InputRead} {Cd : Vals}
    {C : Codes} {CT : DCodes} {cd : Ty → Value → Int}
    (hrp : C.Plain) (hCd : ∀ g v, Cd g v → ∃ ps b e, v = .ClosureV ps b e)
    (hcf : ∀ T g w, L.compFn R T = some g → FnPlainAt O R T w → FnShape T →
      Cd g w ∧ DF (L.sig R).cmap CT (.code g) w (lowerT R.ctors R.sorts cd (L.sig R).ctors T w))
    (hCdD : HasData R.ctors R.sorts Cd) :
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
    exact ⟨.real (rat_canon q), ⟨_, _, rfl, rat_canon q⟩, vr_prim h rfl⟩
  | _, _, _, @OfTy.adt _ _ c s tps fs vs tparams inv eq hc hs hl hvs vtps he, _, hk, h => by
    simp only [compKind] at hk
    obtain ⟨i, hd, rfl⟩ := Option.map_eq_some_iff.mp hk
    have hd := dataArg_spec hd
    have hh := has_dataKind (Cd := Cd) hd.1 hd.2 hCdD (OfTy.adt hc hs hl hvs he)
    exact ⟨hh, vk_of_vr_df hrp (sig_plain L R) hCd (dataKind_notRich hd.1) h hh (.noClo (dataKind_noClo hd.1 hh))⟩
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
    exact comps_has_vk hrp hCd hcf hCdD hvs hF hks hr
  | _, _, _, .fn, hF, hk, h => by
    simp only [compKind] at hk
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hk
    obtain ⟨h1, h2⟩ := hcf _ g _ hg hF (.inl ⟨_, _, rfl⟩)
    exact ⟨.code h1, vk_of_vr_df hrp (sig_plain L R) hCd rfl h (.code h1) h2⟩
  | _, _, _, .pi, hF, hk, h => by
    simp only [compKind] at hk
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hk
    obtain ⟨h1, h2⟩ := hcf _ g _ hg hF (.inr ⟨_, _, rfl⟩)
    exact ⟨.code h1, vk_of_vr_df hrp (sig_plain L R) hCd rfl h (.code h1) h2⟩
  | _, _, _, .str hs, _, hk, h => by
    simp only [compKind, Option.some.injEq] at hk; subst hk; exact ⟨.str hs, ⟨_, rfl, hs⟩, vr_prim h rfl⟩
  | .BVType false _, _, _, .bv hb, _, hk, h => by
    simp only [compKind, Option.some.injEq] at hk
    subst hk
    exact ⟨.bv hb, ⟨_, rfl, hb⟩, vr_prim h rfl⟩
  | _, _, _, .refine ho, hF, hk, h => by
    simp only [compKind] at hk
    simp only [CompFn] at hF
    simp only [lowerT] at h ⊢
    exact comp_has_vk hrp hCd hcf hCdD ho hF hk h
  | .BVType true _, _, _, .bv .., _, hk, _ | _, _, _, .tparam .., _, hk, _
  | _, _, _, .sigma .., _, hk, _
  | _, _, _, .set .., _, hk, _ | _, _, _, .map .., _, hk, _ | _, _, _, .char .., _, hk, _
  | _, _, _, .unit, _, hk, _ => by
    simp [compKind] at hk
/-- `comp_has_vk` of each component. -/
theorem comps_has_vk {O : Oracle} {L : Link} {R : InputRead} {Cd : Vals}
    {C : Codes} {CT : DCodes} {cd : Ty → Value → Int}
    (hrp : C.Plain) (hCd : ∀ g v, Cd g v → ∃ ps b e, v = .ClosureV ps b e)
    (hcf : ∀ T g w, L.compFn R T = some g → FnPlainAt O R T w → FnShape T →
      Cd g w ∧ DF (L.sig R).cmap CT (.code g) w (lowerT R.ctors R.sorts cd (L.sig R).ctors T w))
    (hCdD : HasData R.ctors R.sorts Cd) :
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
      obtain ⟨ha, va⟩ := comp_has_vk hrp hCd hcf hCdD hv hF.1 h1' h1
      obtain ⟨hb, vb⟩ := comps_has_vk hrp hCd hcf hCdD hr hF.2 h2' hs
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

open Eo SmtEval Smtm in
/-- What the clauses of the typings read of the script `r`: the definitions among its base clauses
and those of its fresh symbols, and the terms of these and of its facts. -/
def typedScan (R : InputRead) (r : TermSteps) (L : Link) : Inox.TypedTerms.Scan :=
  let Cs := (Inox.Extend.extend r.base r.fresh).map __eo_to_smt
  Inox.TypedTerms.scanOf Cs (Cs ++ r.facts.map __eo_to_smt) []
    ((L.plainSorts R).contains ·)

/-- The graph `G` answers the typing symbols of the types that mention variables (`Link.tysD`) by the
typing of these where the variables of the input have the values `E`, and others, such as those of the
query that witness parameters of quantifiers, some values `W`. -/
def DepGraph (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link) (G : Graph)
    (E : List Binding) : Prop :=
  ∃ W, ∀ g g0 k T δ, L.tys.find? (·.1 == g) = none → L.tysD.find? (·.1 == g) = some (g0, k, T, δ) →
    G g = some (typingGS (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program)) T)
      (.Env [] (depEnv O R (E ++ W) δ)) k T)

open Eo SmtEval Smtm in
/-- The typed terms of the query of `r`, which the link `L` gives it from the input `R`: its
variables, and the terms of constructors without fields that typing symbols are called on. -/
def typedRefs (R : InputRead) (r : TermSteps) (L : Link) : List Inox.TypedTerms.TRef :=
  Inox.TypedTerms.queryRefs R.total (dataOf r) R.ctors R.sorts (L.sig R).cmap
    (Inox.TypedTerms.qVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)) R.query
        (Inox.TypedTerms.witGroups R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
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
  if (L.refsOf R).isEmpty || lemsCheck R r { L with ur := [] } && linkCheckAt R r { L with ur := [] }
  then { L with ur := [] }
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
    · exact h.2
    · simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
      rcases hc with hc | hc
      · rw [h.1] at hc; cases hc
      · exact hc.2
  · next hc =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, not_or] at hc
    rcases h with h | h
    · exact absurd h hc.2
    · exact h.2.2

/-- The lemmas of the link that the check accepts are lowered to those of the query. -/
theorem lemsCheck_accepted {R : InputRead} {r : TermSteps} {L : Link}
    (h : linkCheck R r L = true) : lemsCheck R r (L.accepted R r) = true := by
  unfold linkCheck at h
  unfold Link.accepted
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  split
  · next hc =>
    rcases h with h | h
    · exact h.1
    · simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
      rcases hc with hc | hc
      · rw [h.1] at hc; cases hc
      · exact hc.1
  · next hc =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, not_or] at hc
    rcases h with h | h
    · exact absurd h hc.2
    · exact h.2.1

theorem lemsCheck_inBs (R : InputRead) (r : TermSteps) (L : Link) (bs : List Binding) :
    lemsCheck R r (L.withInBs bs) = lemsCheck R r L := by
  unfold lemsCheck Link.lemPairs Link.lemLow Link.lemU Link.predPairs
  simp only [sig_inBs, freeBodies_inBs]
  rfl

open Eo SmtEval Smtm in
/-- What a predicate that evaluates to true gives of the terms that its variables have: its
translation at them. The lowering is that of the link that the check accepts, which the code finds once
where it names this function rather than for each predicate: hence the inlining, before the compiler adds
the parameters of the predicates to it. -/
@[macro_inline] def linkPredEval (R : InputRead) (r : TermSteps) (L : Link) : Inox.TypedTerms.PredTr :=
  Inox.TypedTerms.predTr (Inox.TypedTerms.linkPred R r (L.accepted R r))

/-- The kind `k` is one of the values of the primitive type `T`, which are lowered to themselves. -/
def primKindTy (k : LK) : Ty → Bool
  | .RefinementType _ T _ => primKindTy k T
  | .IntegerType => (k matches .int | .prim)
  | .BooleanType => (k matches .bool | .prim)
  | .RealType => (k matches .real | .prim)
  | .StringType => (k matches .str | .prim)
  | .BVType s w => (k matches .prim) || match k with
    | .bv s' w' => s == s' && w == w' && decide (0 < w)
    | _ => false
  | _ => false

/-- The values of the type `T` of the input have lowerings of the kind `k` and of the type `A` of the
query: `A` is the sort of a type of scalars or of datatypes, or of tuples of such types and of types
of function values, or `T` is a type of function values, which are lowered to codes, of the
dispatcher of `k` if it is one. -/
def Link.lowTy (L : Link) (R : InputRead) (D : List Data) (T : Ty) (k : LK) (A : Ty) : Bool :=
  (fieldTyOk L.μ T A || tupTyOk D L.μ T A) && ((k matches .any) || primKindTy k T) ||
    isFnTy T && tyBeq A .IntegerType && match k with
      | .any => true
      | .code g => tyEq 100 (erase T) (erase (L.dTy R g))
      | _ => false

/-- The sort `s` at the type arguments `θ` is of `dsorts`, and none whose values are lowered along the
types of their fields (`Link.rich`). -/
def Link.plainInst (L : Link) (R : InputRead) (s : Id) (θ : List Ty) : Bool :=
  (L.sig R).dsorts s θ && !L.rich ((L.sig R).instOf s θ)

/-- The kind `k` is that of the instance by `inst` of a sort of `ds`, those of the datatypes without
function values, that is the type `T`, or that `T` refines. -/
def dataKindTy (ds : Id → List Ty → Bool) (inst : Id → List Ty → Id) (k : LK) : Ty → Bool
  | .RefinementType _ T _ => dataKindTy ds inst k T
  | .ADTType s Us => (match k with
      | .data i => i == inst s (erase_all Us)
      | _ => false) && ds s (erase_all Us) && closedTys Us
  | _ => false

/-- The lowerings, at the kind `k'` of a typing symbol, of the values of the type `T` of the input have the SMT
values of lowerings at the kind `k` that are of the type `A` of the query (`Inox.TypedTerms.UpOk`). -/
def Link.upTy (L : Link) (R : InputRead) (T : Ty) (k' k : LK) (A : Ty) : Bool :=
  k'.plain && (fieldTyOk L.μ T A && ((k matches .any) || primKindTy k T ||
      dataKindTy (L.plainInst R) (L.sig R).instOf k T) ||
    isFnTy T && tyBeq A .IntegerType && (k matches .any))

/-- What the link gives of the values of the types of the input whose lowerings are of the types of
the query. -/
structure LinkTyped (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link) : Prop where
  /-- The values of the types of the input whose lowerings are of the datatypes of the query are
  lowered to values that the program of the query gives the types of the datatypes, up to their SMT
  values: what the refinements of the fields of a datatype ask of a value of the query is what those
  of the input ask of the value that it is the lowering of. -/
  up : ∀ Tin T v v' w CT, fieldTyOk L.μ Tin T = true →
    O.has_type R.program (.Env [] []) v Tin = true →
    VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) (kindOfTy Tin) v v' CT → trV (dataOf r) v' = trV (dataOf r) w →
    HasV (dataOf r) w T → ∃ u, trV (dataOf r) u = trV (dataOf r) w ∧ HasV (dataOf r) u T ∧
      ∀ env, O.has_type (linkProgram R r L) env u T = true
  /-- the values of the types that `Link.lowTy` accepts have lowerings -/
  low : Inox.TypedTerms.LowOk (dataOf r) O R.program (L.sig R).cmap
    (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L)
    (L.lowTy R (dataOf r))
  /-- the values of the types that `Link.upTy` accepts have lowerings of the SMT values of those that
  their typing symbols hold of -/
  syms : Inox.TypedTerms.UpOk (dataOf r) O R.program (L.sig R).cmap
    (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) (L.upTy R)
  /-- the lowering keeps apart the values of the kinds that `eqKindT` accepts -/
  inj : Inox.Lowered.CapInj (L.sig R)

/-- The fields of the datatypes of `eqSorts` are of kinds of `elK`. -/
theorem link_eqKinds {L : Link} {R : InputRead} {c s : Id} {tps : List Ty} {ks : List LK}
    (hk : (L.sig R).kinds c tps = some (s, ks)) (hs : (L.sig R).eqSorts s = true) :
    elKs (L.sig R).eqSorts ks = true := by
  have e1 : (L.sig R).eqSorts = (L.eqList R).contains := rfl
  rw [e1] at hs ⊢
  rw [elKs_eq_all]
  exact kinds_all hk hs (keptList_spec (chk := elK) hs).2

/-- The types of the keys and of the values of the constant maps that calls of the function `g` of the
query are, where no other table of the graph answers `g` (`const_graph`). -/
def Link.mapConsts (L : Link) (R : InputRead) (g : Id) : Option (Ty × Ty) :=
  if (L.appTy R g).isNone && L.υ.all (·.2 != g) && L.mg.all (fun m => m.h != g && m.c != g) then
    (L.cs.find? (·.1 == g)).map (·.2)
  else none

theorem mapConsts_graph {O : Oracle} {R : InputRead} {L : Link} {C : Codes} {D : List Data} {g : Id}
    {K V : Ty} (h : L.mapConsts R g = some (K, V)) :
    appGraph cd O R L C D g = some (Inox.Lowered.constG K V) := by
  unfold Link.mapConsts at h
  split at h
  · next hc =>
    obtain ⟨c, hf, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none] at hc
    rw [const_graph hf hc.1.1 hc.1.2 hc.2, he]
  · cases h

/-- Under partial functions, where the converse of the lowering with the signature without lemmas
has what `BackExtra` gives, the calls of the lemmas of the query that return come from calls of the
lemmas of the input that hold, from some fuel on (`BackExtra.lem`). -/
def LemsBack (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link) (G : Graph) : Prop :=
  partialFns R.program = true →
  BackExtra G O R.program (linkProgram R r L) ((L.accepted R r).sig R).lemSig
    (codesT O R.program (linkCd O R.program)) (CodeTy O R L) (linkCT O (linkCd O R.program) R L) →
  ∀ f g ks, ((L.accepted R r).sig R).lemmas f = some (g, ks) → ∀ tps tps' tenv tenv' vs vs',
    Has ((L.accepted R r).sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) →
    VKs ((L.accepted R r).sig R).cmap (codesT O R.program (linkCd O R.program)) ks vs vs'
      (linkCT O (linkCd O R.program) R L) →
    ∀ m q, fcall G O (linkProgram R r L) m g tps' tenv' vs' = .Ok q → ∃ N, ∀ n, N ≤ n →
      Inox.FMono.leafT (fcall noGraph O R.program n f tps tenv vs) (fun t penv =>
        if n ≤ 0 then .OutOfFuel else if Inox.FMono.propForm t then
          ftruth noGraph O R.program (n - 1) penv t else .Stuck) = .Ok true

/-- What the link `L` gives of the query of the input `R` in the graph `G`. -/
structure LinkTruth (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link) (G : Graph) :
    Prop where
  /-- an expression that holds in the program of the input has lowerings that hold in the program
  of the query -/
  truth : Inox.TypedTerms.LowerTruth noGraph G O R.program (linkProgram R r L)
    (codesT O R.program (linkCd O R.program)) (CodeTy O R L) ((L.accepted R r).sig R)
    (linkCT O (linkCd O R.program) R L)
  typed : LinkTyped O R r L
  /-- the applications of function values that the query has as calls are those of the input -/
  apps : AppsTruth G O R.program (codesT O R.program (linkCd O R.program)) (CodeTy O R L) (L.sig R)
    (linkCT O (linkCd O R.program) R L)
  /-- the functions of `Link.nf` say where the applications of codes fail -/
  fails : ∀ p ∈ L.nf, nfCheck R r L p = true ∧ NoAnswer G p.1 p.2
  /-- the constants of the uninterpreted functions are the codes of their interpretations -/
  codes : CodesTruth G O R L (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L)
  /-- the calls of the functions that `gf` lowers calls of functions of the input to have values
  only where these do -/
  gfs : GfsTruth G O R L
  /-- the contracts of the functions of the input hold, and the interpretations are of their types -/
  interps : R.InterpsTyped O
  /-- the calls of the functions of constant maps are these -/
  consts : ∀ g K V, L.mapConsts R g = some (K, V) → G g = some (Inox.Lowered.constG K V)
  /-- the arguments of the applications of function values are of the types that these give their
  parameters, without their refinements -/
  args : ∀ g ks k v vs, (L.sig R).apps g = some (ks, k) → CodeTy O R L g v →
    Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) → ArgsOfClo O R.program v vs
  /-- the calls of the lemmas of the query come from calls of the lemmas of the input that hold -/
  lems : LemsBack O R r L G

/-- What holds in the program of an input holds in the evaluator of the proofs, under total and under
partial functions. -/
theorem holdsEval_program {O : Oracle} (hO : O.Sound) (hRsp : O.Respects) {R : InputRead}
    (hTW : O.TypingWF R.program) : Inox.TypedTerms.HoldsEval noGraph O R.program := fun _ _ h =>
  ftruth_of_holds hO hRsp hTW h

open Eo SmtEval Smtm Inox.Fresh Inox.Extend in
/-- The translations of the predicates of the input hold where the predicates evaluate to true, in
the models that agree with the evaluation. -/
theorem linkPredEval_ok {G : Graph} {O : Oracle} (hO : O.Sound)
    {R : InputRead} {r : TermSteps} {L : Link} [PerLink O R L]
    (hTW : O.TypingWF R.program) (hty : Inox.Extend.LogosTyping) (hsrc : sourceCheck r = true)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {env : Env} {M : SmtModel} (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M) :
    Inox.TypedTerms.PredEvalOk noGraph (dataOf r) O R.program (L.sig R).cmap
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
    hpl.1 hpl.2 (fun m => call_ty' hO hty hS hP m)
    (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => by rw [codesT_plain]) hL.truth
    (fun _ T _ hT hf ht => codeTy_of_typed (by
      rcases accepted_cases L R r with h | h <;> rw [h] at hT <;> exact hT) hf ht) hw hM

open Eo SmtEval Smtm Inox.Fresh Inox.Extend in
/-- The translations of the predicates of the input hold where the predicates do, in the models that
agree with the evaluation. -/
theorem linkPredEval_holds {G : Graph} {O : Oracle} (hO : O.Sound) (hRsp : O.Respects)
    {R : InputRead} {r : TermSteps} {L : Link} [PerLink O R L]
    (hTW : O.TypingWF R.program) (hty : Inox.Extend.LogosTyping) (hsrc : sourceCheck r = true)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {env : Env} {M : SmtModel} (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M) :
    Inox.TypedTerms.PredOk (dataOf r) O R.program (L.sig R).cmap
      (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) M (linkPredEval R r L) :=
  fun tenv ctx bs p hc hp => linkPredEval_ok hO hTW hty hsrc hP hL hM hw tenv ctx bs p hc
    (holdsEval_program hO hRsp hTW _ _ hp)

/-- The typing symbol `g` of a type of function values holds only of those of the type (`Link.opn`),
at the codes that the dispatcher of the kind `k` applies as such. -/
def Link.fnSym (L : Link) (R : InputRead) (g : Id) (k : LK) : Bool :=
  !L.opn R g && match L.tys.find? (·.1 == g), k with
    | some (_, .any, T), .code h => (fnTyGraph (L.cg R) T).isSome &&
      (L.appTy R h).any fun T' => tyEq 100 (erase T') (erase T)
    | _, _ => false

open Eo SmtEval Smtm in
/-- What is known of the values of the terms of the query, where the calls `J` have values where their
guards hold (`Inox.TypedTerms.valT`). -/
def linkVals (R : InputRead) (r : TermSteps) (L : Link) (J : List (SmtTerm × SmtTerm)) :
    Inox.TypedTerms.ValSig :=
  Inox.TypedTerms.queryVals (dataOf r) (sigsR r) (L.mapConsts R)
    (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) J

open Eo SmtEval Smtm in
/-- The terms have the values that `linkVals` says in the model, for all calls that have values. -/
def ValsHold (G : Graph) (O : Oracle) (R : InputRead) (r : TermSteps) (L : Link) (M : SmtModel) :
    Prop :=
  ∀ J, Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M J →
    Inox.TypedTerms.ValsOk (dataOf r) M (linkVals R r L J).vals

open Eo SmtEval Smtm Inox.Fresh Inox.Extend in
theorem valsHold {G : Graph} {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L : Link}
    (hty : Inox.Extend.LogosTyping) (hsrc : sourceCheck r = true)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L)) (hL : LinkTruth O R r L G)
    {env : Env} {M : SmtModel} (hw : model_wf M)
    (hC : ∀ m, CallsOk G O (linkProgram R r L) (dataOf r) (sigsR r) m M)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    (hB : ∀ x T, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some T →
      ∃ v, lookup_var (env_vars env) x = .Ok v) : ValsHold G O R r L M := by
  have hFo := foData_of_source hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  exact fun J hJ => Inox.TypedTerms.queryVals_ok hO hty
    (sigOk_of_check (dataOk_of_check hsrc.1.1.1.1) hFo hsrc.1.1.1.2) hFo hP hw hC hEnv hV hB hJ
    hL.consts

open Eo SmtEval Smtm in
/-- What the conclusions of typings read (`Inox.TypedTerms.build`), given what `V` knows of the values
of the terms. -/
def linkBuild (R : InputRead) (r : TermSteps) (L : Link) (V : Inox.TypedTerms.ValSig) :
    Inox.TypedTerms.BuildSig :=
  { data := dataOf r, funs := R.funs, ctors := R.ctors, sorts := R.sorts, names := (L.sig R).cmap,
    sigs := sigsR r, tys := L.tys, fk := fkOf false R.program, pr := linkPredEval R r L,
    allC := fun T => (fnTyGraph (L.cg R) T).isNone,
    typed := L.symTy R,
    cmp := Inox.TypedTerms.cmpTy true (Inox.TypedTerms.cmpSorts true R.ctors R.sorts)
      Inox.TypedTerms.cmpDepth,
    key := fun tenv U k => Inox.TypedTerms.cmpTy false (Inox.TypedTerms.cmpSorts false R.ctors R.sorts)
      Inox.TypedTerms.cmpDepth tenv U && foK (L.sig R).eqSorts k,
    consts := L.mapConsts R, up := L.upTy R, fnSym := L.fnSym R, vals := V.vals }

/-- The keys of maps that the conclusions of typings read are as `KeyOk` asks. -/
theorem linkBuild_key {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L : Link}
    {V : Inox.TypedTerms.ValSig}
    (hTW : O.TypingWF R.program) {C : Codes} (hrp : C.Plain)
    (hK : ∀ c tps d tps' c', (L.sig R).ctors c tps = some c' →
      (L.sig R).ctors d tps' = some c' → c = d) :
    Inox.TypedTerms.KeyOk O R.program (L.sig R).cmap C (linkBuild R r L V).key := by
  intro tenv U k h
  simp only [linkBuild, Bool.and_eq_true] at h
  have hF := fun bs a => Inox.TypedTerms.foTy_ok hO hTW h.1 (bs := bs) (a := a)
  exact ⟨hF, fun bs a b ha hb => Inox.TypedTerms.cmpTy_ok hO hTW tenv U h.1 bs a b ha hb
    (foV_noClo (hF bs a ha)) (foV_noClo (hF bs b hb)),
    fun CT => vk_keepsD hrp hK (ElCtors.fo ⟨link_kindsFn L R, fun _ _ _ _ => link_eqKinds⟩) h.2⟩

/-- A code of a function value, for a dispatcher. -/
theorem codesAt_some {CT : DCodes} {g : Id} {C : Codes} {j : Int} {B : Value → Prop}
    (h : C j = some B) : codesAt CT g C j = some fun v => B v ∧ CT.ct g j v = true := by
  simp only [codesAt, h, Option.map_some]

/-- A closure is lowered to one of its codes, at the kind of all values. -/
theorem vk_any_clo {K : CMap} {C : Codes} {CT : DCodes} {ps : List Param} {b : Expr} {e : Env}
    {v' : Value} (h : VK K C .any (.ClosureV ps b e) v' CT) :
    ∃ j B, C j = some B ∧ B (.ClosureV ps b e) ∧ v' = .IntV j := by
  cases vk_any.mp h with
  | prim hp => simp [IsPrim] at hp
  | code hj hb => exact ⟨_, _, hj, hb, rfl⟩
  | @kind k _ _ hc r =>
    cases k <;> simp only [LK.coll, Bool.false_eq_true] at hc
    case data => cases vk_data.mp r
    all_goals exact r.elim

/-- The typing symbols of function values are as `FnSymOk` asks. -/
theorem linkBuild_fnSym {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L : Link}
    (hTW : O.TypingWF R.program) {V : Inox.TypedTerms.ValSig} :
    Inox.TypedTerms.FnSymOk (linkBuild R r L V) O R.program (codesT O R.program (linkCd O R.program))
      (linkCT O (linkCd O R.program) R L)
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) (L.mng R) := by
  intro g g0 k' T k hf hs
  simp only [linkBuild] at hf hs
  simp only [Link.fnSym, hf, Bool.and_eq_true, Bool.not_eq_true'] at hs
  obtain ⟨hop, hs⟩ := hs
  split at hs
  swap
  · cases hs
  next h heq =>
  cases heq
  rw [Bool.and_eq_true] at hs
  obtain ⟨hg, ha⟩ := hs
  refine ⟨hop, fun k'' v v' hk ht hv => ?_⟩
  cases k'' <;> try (simp [LK.like, LK.eqB] at hk; done)
  obtain ⟨g1, hg1⟩ := Option.isSome_iff_exists.mp hg
  obtain ⟨-, ps, b, e, rfl⟩ := has_type_fn_clo hO hTW (isFnTy_of_graph hg1) ht
  obtain ⟨T', hT', he⟩ := (Option.any_eq_true ..).mp ha
  have he := Inox.Lowered.tyEq_eq _ _ _ he
  obtain ⟨j, B, hj, hb, rfl⟩ := vk_any_clo hv
  unfold Link.fnCodes at hj
  rw [ite_eq_left hg] at hj
  cases hj
  obtain ⟨B', hB', hb'⟩ := (fnCodes_le T).le j _ _ (by
    unfold Link.fnCodes; rw [ite_eq_left hg]) hb
  refine ⟨j, rfl, vk_code_of (codesAt_some hB') ⟨hb', ?_⟩⟩
  have hc := standsFor_erase (T' := L.dTy R h) (by rw [Link.dTy, hT', Option.getD_some, he]) hb
  simpa only [linkCT, decide_eq_true_eq, Link.StandsFor] using hc

open Eo SmtEval Smtm in
/-- The conditions under which the value of the term `z` may not be one that the program of the query
gives the type `T`, in several ways, each with a condition that holds then: none where `T` reaches
no refined field (`Inox.TypedTerms.plainNames`), and those under which it is not the lowering of a value of a type of the input that is lowered to `T`
(`Inox.TypedTerms.build`). -/
def linkAlts (R : InputRead) (r : TermSteps) (L : Link) (V : Inox.TypedTerms.ValSig) (T : Ty)
    (z : SmtTerm) : List (List SmtTerm) :=
  let ns := Inox.TypedTerms.plainNames (L.refinements R) (dataOf r)
  (if fieldDataN ns (dataOf r) && fieldTyN ns T then [[]] else []) ++
  (L.μ.map (·.1)).flatMap fun Tin =>
    if fieldTyOk L.μ Tin T then Inox.TypedTerms.build (linkBuild R r L V) 12 false [] [] z
      (kindOfTy Tin) Tin T
    else []

open Eo SmtEval Smtm Inox.Fresh Inox.Extend in
/-- One of the conditions of `linkAlts` holds, or the program of the query gives the type `T` to a
value of the value of the term. -/
theorem linkAlts_hold {G : Graph} {O : Oracle} (hO : O.Sound)
    {R : InputRead} {r : TermSteps} {L : Link} [PerLink O R L]
    (hTW : O.TypingWF R.program) (hty : Inox.Extend.LogosTyping) (hsrc : sourceCheck r = true)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L))
    {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph (L.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L.tys)
    (hL : LinkTruth O R r L G)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M) (hw : model_wf M)
    {V : Inox.TypedTerms.ValSig} (hvals : Inox.TypedTerms.ValsOk (dataOf r) M V.vals)
    {T : Ty} {z : SmtTerm} {w : Value} (hFT : FragTy (dataOf r) T)
    (hwT : HasV (dataOf r) w T) (hwn : NodupV (dataOf r) w)
    (hz : __smtx_model_eval M z = trV (dataOf r) w) :
    ∀ A ∈ linkAlts R r L V T z, (∃ g ∈ A, __smtx_model_eval M g = SmtValue.Boolean true) ∨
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
    refine (Inox.TypedTerms.build_ok (c := linkBuild R r L V) hO hTW hty hw
      (dataOk_of_check hsrc'.1.1.1.1) codesT_plain (fkOf_ok false _) hpr (fun _ _ _ _ h => by cases h)
      (Inox.TypedTerms.cmpTy_ok hO hTW)
      (linkBuild_key hO hTW codesT_plain hL.typed.inj.1) hL.typed.syms hvals hG fnCodes_le (linkBuild_fnSym hO hTW) hL.consts (hM.1 1)
      (fun _ _ h => absurd h List.not_mem_nil) 12 _ [] [] [] z _ Tin T A
      trivial ⟨w, hwT, hz⟩ hA).imp_right fun ⟨v, v', he, _, hT, hr⟩ => ?_
    exact hL.typed.up Tin T v v' w _ hf hT hr (he.symm.trans hz) hwT
  · cases hA

/-- `linkCheck` accepts a tuple without functions that the query names by a datatype by `tdOk`. -/
private theorem tdOk_of_not_fk {L : Link} {R : InputRead} {D : List Data} {c : Id} {T' T : Ty}
    (hk : L.fk R T' = none) (h : (L.tdOk R D c T' T || L.tdFnOk R D c T' T) = true) :
    L.tdOk R D c T' T = true := by
  simpa [Link.tdFnOk, hk] using h

/-- The environment of the variables of the query, whose values are `g`, is related to that of the
variables of the input by the context of the link. -/
private theorem noInput_env {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link} [PerLink O R L]
    {vs : List Value} {bs bs' : List Binding} {g : Id → Value}
    {CT : DCodes} (hCT : L.Takes R cd CT)
    {Pq : Program} (hC : Ctors R.program Pq (L.sig R))
    (hlink : linkCheckAt R r L = true) (hLp0 : linkProgram R r L0 = linkProgram R r L)
    (hFb0 : freeBodies R r L0 = freeBodies R r L)
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs)
    (hff : List.Forall₂ (fun v T => FieldFns O R T v) vs (R.vars.map Prod.snd))
    (hg : ∀ x T y, R.vars.lookup x = some T → L.pre y = some x →
      ∃ v, lookup_var bs x = .Ok v ∧
        ((OfTy R.ctors R.sorts T v ∧ isFnTy T = false) ∨ (FunPlain O R T v ∧ (R.loose T = false → ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true))) ∧
        g y = if isFunArrow T then L.fnVal x (cd (L.xCodeTy R x) v)
          else tdWrap (L.td.lookup y) T (lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ (L.ds R) (L.fk R) T v))
    (hl' : ∀ y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst,
      lookup_var bs' y = .Ok (g y))
    (hDH : DataHas cd (CodeTy O R L) (L.sig R).cmap (codesT O R.program cd) CT
      R.ctors R.sorts L.τ L.τs L.μ (L.ds R))
    (hpd : ∀ x T, R.vars.lookup x = some T → isFunArrow T = false →
      smKind L.τ (L.ds R) T = none → L.fk R T = none →
      (isPrimTy T || isDataTy T || isTupTy T || isConvTy T) = true)
    (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hfkT : ∀ x T k v, R.vars.lookup x = some T → L.fk R T = some k → lookup_var bs x = .Ok v →
      CVal O R.program (erase T) v ∧ Has (L.sig R).kinds (CodeTy O R L) k v) :
    EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
      (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) 0
      (L.ctx R) (Env.Env [] bs) (Env.Env [] bs') CT := by
  unfold linkCheckAt linkCheckWith qArms at hlink
  rw [← hLp0, ← hFb0] at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hvars⟩, hρ⟩, -⟩, -⟩, -⟩, -⟩, hdm⟩, ⟨hrm, hrmF⟩⟩, hψ⟩, -⟩, -⟩,
    -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hlink

  intro x y k hx
  have hx' := hx
  unfold Link.ctx at hx'
  split at hx'
  · next y0 T h1 h2 =>
    have hc := hρ (x, y0) (Inox.Lowered.mem_of_lookup h1)
    split at hx'
    · next hft =>
      split at hx'
      · next gn hgn =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hx'
        obtain ⟨rfl, rfl⟩ := hx'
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
            let ⟨_, hB0, hb0⟩ := codesAt_cd hCT (O := O) (T := L.xCodeTy R x)
              (by simp [Link.xCodeTy, hgn]) _
            vk_code_of hB0 hb0,
            fun _ _ => ?_⟩
          simp only [fevalA, env_vars, hl, hgv]
        | some m =>
          simp only [Link.fnVal, hgn, hT] at hgv
          obtain ⟨B0, hB0, hb0⟩ := codesAt_cd hCT (O := O) (cd := cd) (R := R) (L := L) (h := gn)
            (T := L.xCodeTy R x) (by simp [Link.xCodeTy, hgn]) (.ClosureV ps b e)
          refine ⟨_, hv1, .fn (codeTy_of_typed hgT (funTyped_ofE hv2 hft).1 (funTyped_ofE hv2 hft).2), _,
            ⟨cd (L.xCodeTy R x) _, _, .mk hB0 hb0, rfl,
              Inox.Lowered.fnParams_nodup m,
              Inox.Lowered.fnParams_length m⟩, fun _ _ => ?_⟩
          simp only [fevalA, env_vars, hl, hgv]
      · next hgn =>
        -- a function value that `ψ` has no function for, of the code at the graph of its type
        obtain ⟨gn, hcg, hyk⟩ := Option.map_eq_some_iff.mp hx'
        cases hyk
        simp only [hx, ctxVar, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
        obtain ⟨hpre, y1, hy1, hy⟩ := hc
        obtain ⟨v, hv1, hv2, hgv⟩ := hg x T y0 h2 hpre
        simp only [hft, ↓reduceIte] at hgv
        have hl := hl' y0 (List.mem_map.mpr ⟨y1, hy1, hy⟩)
        obtain ⟨hp, ht⟩ := funTyped_ofE hv2 hft
        obtain ⟨Ts, U, hT, he, -⟩ := fnTyGraph_cg hcg
        obtain ⟨ps, b, e, rfl⟩ := funPlain_closure hp
        have hX : L.xCodeTy R x = T := by simp [Link.xCodeTy, hgn, h2]
        obtain ⟨_, hB0, hb0⟩ := codesAt_cd hCT (O := O) (cd := cd) (R := R) (L := L) (h := gn) (T := T)
          (by rw [Link.dTy, hT, Option.getD_some, he]) (.ClosureV ps b e)
        refine ⟨_, hv1, .code (codeTy_of_typed hT ⟨rfl, by rw [he]; exact hp.2⟩
          (fun hlo => by rw [he]; exact ht ((loose_erase he).symm.trans hlo))), .IntV (cd T (.ClosureV ps b e)), vk_code_of hB0 hb0, fun _ _ => ?_⟩
        simp only [fevalA, env_vars, hl, hgv, Link.fnVal, hgn, hX]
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
      obtain ⟨hh, hvk⟩ := sm_env (τs := L.τs) (M := L.μ) (CT := CT) (fk := L.fk R) codesT_plain hDH (dataFo_link L R) hC.ctorInj hsk hv2
      exact ⟨v, hv1, hh, _, hvk, fun _ _ => by simp only [fevalA, env_vars, hl, hgv]⟩
     | none =>
     simp only [hsk] at hx'
     cases hfk : L.fk R T with
     | some k0 =>
      -- a variable whose values have function values inside, lowered along its type
      simp only [hfk] at hx'
      cases hx'
      obtain ⟨hal, -, -, hfn⟩ := fk_spec hfk
      obtain ⟨har, -⟩ := alongTy_cases hal
      simp only [hx, ctxVar, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
      obtain ⟨hpre, y1, hy1, hy⟩ := hc
      obtain ⟨v, hv1, hv2, hgv⟩ := hg x T y0 h2 hpre
      have hv2 := typed_of_fk hv2 hfk
      have hl := hl' y0 (List.mem_map.mpr ⟨y1, hy1, hy⟩)
      simp only [hft, Bool.false_eq_true, ↓reduceIte] at hgv
      have hc' := hvars y1 hy1
      rw [hy, hpre] at hc'
      simp only [h2, Bool.and_eq_true] at hc'
      have hvkA := fnK_vk hC.ctorInj (O := O) (τs := L.τs) (cd := cd) (CT := CT) hfn
        (fun F g ps b e h => by
          obtain ⟨_, hB0, hb0⟩ := codesAt_cd hCT (O := O) (cd := cd) (R := R) (L := L) (h := g)
            (T := F) (cgFn_dTy h) (.ClosureV ps b e)
          exact vk_code_of hB0 hb0) (rep_self hv2)
      have hhA := (hfkT x T _ v h2 hfk hv1).2
      simp only [lowerQ, hsk, hfk, Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
        ite_false, ite_true] at hgv
      cases htd : L.td.lookup y0 with
      | some cf =>
        -- a tuple that the query names by a datatype
        obtain ⟨c, fs⟩ := cf
        simp only [htd, Bool.or_eq_true] at hc'
        rcases hc'.1 with htdo | htdo
        · have htd1 : tdTyOk (dataOf r) L.μ c T y1.2 = true := by
            simp only [Link.tdOk, Bool.and_eq_true] at htdo
            exact htdo.1
          rw [alongTy_td hdm htd1] at hal
          cases hal
        obtain ⟨Ts, _, d, i, fs', rfl, -, hk1, -, -, -⟩ := tdFnOk_spec htdo
        obtain ⟨-, ks, rfl, -⟩ := fk_tuple hfk
        obtain ⟨vs0, rfl, -⟩ := ofTy_tuple hv2
        simp only [lowA] at hvkA hgv
        rw [htd] at hgv
        simp only [VK] at hvkA
        refine ⟨_, hv1, by simp only [Link.ctxF, htd]; exact .tupd hhA,
          .ADTV c [] (lowAs R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ Ts vs0), ?_, fun _ _ => ?_⟩
        · simp only [Link.ctxF, htd]
          exact ⟨rfl, hvkA⟩
        · simp only [fevalA, env_vars, hl, hgv, tdWrap]
      | none =>
      rw [htd, tdWrap_none] at hgv
      refine ⟨v, hv1, ?_, lowA R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ T v, ?_,
        fun _ _ => by simp only [fevalA, env_vars, hl, hgv]⟩
      · simpa only [Link.ctxF, htd] using hhA
      · simpa only [Link.ctxF, htd] using hvkA
     | none =>
     simp only [hfk] at hx'
     split at hx'
     · next c hw =>
      cases hx'
      simp only [hx, ctxVar, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc
      obtain ⟨hpre, y1, hy1, hy⟩ := hc
      obtain ⟨v, hv1, hv2, hgv⟩ := hg x T y0 h2 hpre
      replace hv2 := hv2.imp_right And.left
      simp only [hft, Bool.false_eq_true, ↓reduceIte] at hgv
      have hv2 := typed_of_not_fun' hv2 (hpd x T h2 (by simpa using hft) hsk hfk)
      rw [lowerQ_none _ _ _ _ _ _ _ hsk hfk] at hgv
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
      have hv2 := typed_of_not_fun' hv2 (hpd x T h2 (by simpa using hft) hsk hfk)
      rw [lowerQ_none _ _ _ _ _ _ _ hsk hfk] at hgv
      have hc' := hvars y1 hy1
      rw [hy, hpre] at hc'
      simp only [h2, Bool.and_eq_true] at hc'
      have hl := hl' y0 (List.mem_map.mpr ⟨y1, hy1, hy⟩)
      cases htd : L.td.lookup y0 with
      | some cf =>
        -- a variable of a type of tuples lowered to the construction of a datatype
        obtain ⟨c, fs⟩ := cf
        simp only [htd] at hc' hgv
        have hc' := And.intro (tdOk_of_not_fk hfk hc'.1) hc'.2
        obtain ⟨Ts, ks, rfl, hks, hcD⟩ := ctxD_td hc'.1 htd
        rw [hcD] at hyk
        cases hyk
        have htd1 : tdTyOk (dataOf r) L.μ c (.TupleType Ts) y1.2 = true := by
          have := hc'.1
          simp only [Link.tdOk, Bool.and_eq_true] at this
          exact this.1
        have hlw := lowerT_low R.ctors R.sorts cd (L.sig R).ctors (.TupleType Ts) v
        obtain ⟨_, vs0, ws0, -, rfl, hwe, hvr0, -⟩ :=
          lower_tdL (K := (L.sig R).cmap) (fs := fs) hdm (codesT_code (O := O) (P := R.program) cd) (ownReps_plain codesT_plain) hv2 htd1 hlw
        obtain ⟨v', hv1', hF⟩ := bind_lookup_typed R.vars vs bs hbs hff x _ h2
        rw [hv1] at hv1'
        cases hv1'
        have hF' : CompFn O R (.TupleType Ts) (.TupleV vs0) := by
          cases hv2; simpa only [FieldFns, CompFn] using hF
        obtain ⟨hh, hvk⟩ := comp_has_vk (L := L) (R := R) (Cd := CodeTy O R L)
          (CT := CT) (cd := cd) codesT_plain (fun _ _ h => codeTy_clo h)
          (fun _ _ _ hg hw hS => (compFn_codeTy hg hw).imp (CodeTyE.codeTy _ _) fun h => h hS cd CT hCT)
          (fun _ _ _ _ _ _ => trivial) (T := .TupleType Ts) hv2 hF'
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
        (nfn_of_prim' (hpd x T h2 (by simpa using hft) hsk hfk))
        (bpf_of_prim' (hpd x T h2 (by simpa using hft) hsk hfk))
      have hvr : isSignedTy T = false → isConvTy T = false →
          VR (L.sig R).cmap (codesT O R.program cd) v (lowerT R.ctors R.sorts cd (L.sig R).ctors T v) := by
        intro hs hcf
        rcases hc'.1 with ((((((hp | hd) | hfn) | hwr) | hsm) | htu) | hcv) | hfk'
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
        · exact (lower_tyL (K := (L.sig R).cmap) hdm (codesT_code (O := O) (P := R.program) cd) (ownReps_plain codesT_plain) hv2 hd hlw).1
        · revert hfn; simp [hft]
        · simp [hw] at hwr
        · simp [smTyOk, hsk] at hsm
        · exact (lower_tupL (K := (L.sig R).cmap) hdm (codesT_code (O := O) (P := R.program) cd) (ownReps_plain codesT_plain) hv2 htu hlw).1
        · simp [convEq_conv hcv] at hcf
        · simp [fnTyOk, hfk] at hfk'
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
          refine ⟨.bv hbits, _, ⟨⟨_, rfl, hbits⟩, rfl⟩, fun _ _ => ?_⟩
          simp only [fevalA, hlv, hlv' rfl, lowerV]
        · next hs =>
          cases hyk
          refine ⟨has_var_of_typed hv2 (nfn_of_prim' (hpd x T h2 (by simpa using hft) hsk hfk))
        (bpf_of_prim' (hpd x T h2 (by simpa using hft) hsk hfk)),
            lowerT R.ctors R.sorts cd (L.sig R).ctors T v, ?_, fun _ _ => by simp only [fevalA, hlv]⟩
          cases hcf : isConvTy T
          · have hkp : (varKindOfTy T).plain = true := by
              rcases hc'.1 with ((((((hp | hd) | hfn) | hwr) | hsm) | htu) | hcv) | hfk'
              · have hTp := primEq_prim hp
                cases T <;> first | rfl | simp [isPrimTy] at hTp
              · exact fieldTyOk_varPlain hd
              · revert hfn; simp [hft]
              · simp [hw] at hwr
              · simp [smTyOk, hsk] at hsm
              · obtain ⟨_, _, rfl, -⟩ := tupTyOk_tup htu; rfl
              · simp [convEq_conv hcv] at hcf
              · simp [fnTyOk, hfk] at hfk'
            exact vk_of_vr_df codesT_plain (Cd := CodeTy O R L) (sig_plain L R)
              (fun _ _ h => codeTy_clo h) (plainIn_of_plain hkp (varKindOfTy_nc T).2)
              (hvr (by simpa using hs) hcf)
              (has_var_of_typed hv2 (nfn_of_prim' (hpd x T h2 (by simpa using hft) hsk hfk))
                (bpf_of_prim' (hpd x T h2 (by simpa using hft) hsk hfk)))
              (.other (varKindOfTy_nc T).1 (varKindOfTy_nc T).2)
          · cases hv2 <;> simp [isConvTy] at hcf
            · have e : (2 : Int) ^ (16 : Int).toNat = 65536 := by decide
              rw [hlv' rfl]; exact ⟨_, rfl, rfl, by rw [BvOk, e]; omega⟩
            · rw [hlv' rfl]; exact ⟨rfl, rfl⟩
            · rw [hlv' rfl]; exact ⟨_, rfl, rfl, by assumption, by assumption⟩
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
          obtain ⟨hcl, E, ht⟩ := fieldFns_adt hF
          have h := fnSort_of_has_type hO hTW hψ hfn hi hcl
            (fun ht ha => tysEqB_eq (by simpa [ht, ha] using hUs)) ht
          have hh := has_cd_mono CodeTyE.codeTy (fun _ h => h) h.1
          exact ⟨hh, lowerT R.ctors R.sorts cd (L.sig R).ctors _ v,
            vk_of_vr_df codesT_plain (Cd := CodeTy O R L) (sig_plain L R)
              (fun _ _ h => codeTy_clo h) (fnSort_notRich hfn) (hvr rfl rfl) hh (h.2 cd CT hCT _ rfl),
            fun _ _ => by simp only [fevalA, hlv]⟩
        have hd := has_dataKind (Cd := CodeTy O R L) hdk hi (fun _ _ _ _ _ _ => trivial) hv2
        exact ⟨hd, lowerT R.ctors R.sorts cd (L.sig R).ctors _ v,
          vk_of_vr_df codesT_plain (Cd := CodeTy O R L) (sig_plain L R)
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
          (CT := CT) (cd := cd) codesT_plain (fun _ _ h => codeTy_clo h)
          (fun _ _ _ hg hw hS => (compFn_codeTy hg hw).imp (CodeTyE.codeTy _ _) fun h => h hS cd CT hCT)
          (fun _ _ _ _ _ _ => trivial) (T := .TupleType Ts) hv2 hF' (by simp only [compKind, hks]; rfl) (hvr rfl rfl)
        exact ⟨hh, lowerT R.ctors R.sorts cd (L.sig R).ctors _ v, hvk, fun _ _ => by simp only [fevalA, hlv]⟩
      · -- a variable of a refinement of a datatype
        rw [he] at hyk
        cases hyk
        have hv3 := ofTy_baseTy hv2
        rw [baseTy, hB] at hv3
        have hd := has_dataKind (Cd := CodeTy O R L) hdk hi (fun _ _ _ _ _ _ => trivial) hv3
        exact ⟨hd, lowerT R.ctors R.sorts cd (L.sig R).ctors _ v,
          vk_of_vr_df codesT_plain (Cd := CodeTy O R L) (sig_plain L R)
              (fun _ _ h => codeTy_clo h) (dataKind_notRich hdk) (hvr rfl rfl) hd (.noClo (dataKind_noClo hdk hd)),
          fun _ _ => by simp only [fevalA, hlv]⟩
  · cases hx'
/-- The values of the variables of the query are of the types of the query in the data of the
input. -/
private theorem noInput_hasV {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link}
    {bs : List Binding} {AW AWg : List (Id × Value)} {WD : Id → Option Bool} {sk : Id → Int} (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hsrc : sourceCheck r = true) (hlink : linkCheckAt R r L = true)
    (hinst : ‹FunTyping› = mkTyping (linkHs R r L0)) (hLap : L0.appTy R = L.appTy R)
    (hLμ : L0.μ = L.μ) (hLτ : L0.τ = L.τ) (hLτs : L0.τs = L.τs) (hLed : L0.ds R = L.ds R)
    (hLfg : L0.fg = L.fg) (hLna : L0.na = L.na)
    (hlen : ∀ y ps b h, L.lm.lookup y = some (ps, b, h) → L.fnT.lookup h = some ps.length)
    (hg : ∀ x T y, R.vars.lookup x = some T → L.pre y = some x →
      ∃ v, lookup_var bs x = .Ok v ∧
        ((OfTy R.ctors R.sorts T v ∧ isFnTy T = false) ∨ (FunPlain O R T v ∧ (R.loose T = false → ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true))) ∧
        queryVal O cd R r L bs AW AWg WD sk y = if isFunArrow T then L.fnVal x (cd (L.xCodeTy R x) v)
          else tdWrap (L.td.lookup y) T (lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ (L.ds R) (L.fk R) T v))
    (hpd : ∀ x T, R.vars.lookup x = some T → isFunArrow T = false →
      smKind L.τ (L.ds R) T = none → L.fk R T = none →
      (isPrimTy T || isDataTy T || isTupTy T || isConvTy T) = true)
    {I : Id → Option Id}
    (hRCw : RefCtors R.funs R.ctors R.sorts (L.sig R).ctors (dataOf r) (L.refinements R) I L.μ)
    (hnd' : (List.map Prod.fst (L.wkeys R)).Nodup)
    (hAWty : ∀ p ∈ AW, ∃ T, (p.1, T) ∈ L.wkeys R ∧ AWitV O R.program (L.wits R).ek p.2 T)
    (hAWadt : ∀ y, adtWitOk R L y = true → ∃ v, (y, v) ∈ AW) :
    List.Forall₂ (HasV (dataOf r))
      (((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst).map
        (queryVal O cd R r L bs AW AWg WD sk))
      ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd) := by
  unfold linkCheckAt linkCheckWith qArms at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hvars⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hdm⟩, ⟨hrm, hrmF⟩⟩, -⟩, -⟩, -⟩,
    -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hlmc⟩, -⟩, -⟩, -⟩, -⟩ := hlink

  refine forall₂_map (queryVal O cd R r L bs AW AWg WD sk) fun p hp => ?_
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
        simp only [htd, Bool.or_eq_true] at hT
        rcases hT with hT | hT
        swap
        · obtain ⟨Ts, k, d, i, fs', rfl, hpT, hk, hfc, hfT, hok⟩ := tdFnOk_spec hT
          obtain ⟨-, hsk, -, -⟩ := fk_spec hk
          obtain ⟨hkf, ks, -, hks⟩ := fk_tuple hk
          have ho := typed_of_fk (B := True) (hv.imp_right fun h => ⟨h, trivial⟩) hk
          obtain ⟨vs0, rfl, hvs⟩ := ofTy_tuple ho
          have hnf : isFunArrow (.TupleType Ts) = false := rfl
          simp only [hnf, Bool.false_eq_true, ↓reduceIte]
          simp only [lowerQ, hsk, hk, Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
            ite_false, ite_true, lowA, tdWrap]
          rw [hpT]
          exact hasV_adt hfc (hfT ▸ fk_tuple_hasVs (foData_of_source hsrc) hrmF hkf hvs hks hok)
        have htd1 : tdTyOk (dataOf r) L.μ c T' p.2 = true := by
          simp only [Link.tdOk, Bool.and_eq_true] at hT; exact hT.1
        obtain ⟨Ts, -, -, -, -, rfl, -⟩ := tdTyOk_spec htd1
        have hnf : isFunArrow (.TupleType Ts) = false := rfl
        simp only [hnf, Bool.false_eq_true, ↓reduceIte]
        rw [lowerQ_none _ _ _ _ _ _ _ rfl (fk_none (alongTy_td hdm htd1)), lowerIn_none rfl]
        obtain ⟨_, _, _, -, -, -, -, hH⟩ := lower_tdL (K := (L.sig R).cmap) (C := codesT O R.program cd) (fs := fs) hdm
          (codesT_code (O := O) (P := R.program) cd) (ownReps_plain codesT_plain)
          (typed_of_not_fun' hv rfl) htd1
          (lowerT_low R.ctors R.sorts cd (L.sig R).ctors (.TupleType Ts) _)
        exact hH
      | none =>
      simp only [htd, tdWrap_none] at hT ⊢
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hT
      rcases hT with ((((((hT | hT) | ⟨hft, hT⟩) | hT) | hT) | hT) | hT) | hT
      · have hpT : (isPrimTy T' || isDataTy T') = true := by simp [primEq_prim hT]
        simp only [not_fun_of_prim hpT, Bool.false_eq_true, ↓reduceIte]
        have hv := typed_of_not_fun hv hpT
        have hw : wrapTy L.τ T' = none := by cases T' <;> first | rfl | simp [primEq] at hT
        rw [lowerQ_none _ _ _ _ _ _ _ (by cases T' <;> first | rfl | simp [primEq] at hT)
          (fk_none (by cases T' <;> first | rfl | simp [primEq] at hT)), lowerIn_none hw,
          lowerT_noClo (cd T') (by cases hv <;> first | rfl | simp [primEq] at hT),
          lowerV_prim (K := (L.sig R).cmap) (primEq_prim hT) hv]
        exact hasV_query hT hv
      · simp only [not_fun_of_field hT, Bool.false_eq_true, ↓reduceIte]
        have hv := typed_of_not_fun' hv (hpd x T' hx (not_fun_of_field hT)
          (smKind_field hdm hT) (fk_none (alongTy_field hdm hT)))
        have hw : wrapTy L.τ T' = none := by cases T' <;> first | rfl | simp [fieldTyOk] at hT
        rw [lowerQ_none _ _ _ _ _ _ _ (smKind_field hdm hT) (fk_none (alongTy_field hdm hT)), lowerIn_none hw]
        exact (lower_tyL (K := (L.sig R).cmap) (C := (codesT O R.program cd)) hdm (codesT_code (O := O) (P := R.program) cd) (ownReps_plain codesT_plain) hv hT (lowerT_low _ _ _ _ _ _)).2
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
            rw [lowerQ_none _ _ _ _ _ _ _ rfl (fk_none rfl)]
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
        rw [lowerQ_none _ _ _ _ _ _ _ (smKind_tup hT) (fk_none (alongTy_tup hdm hT)), lowerIn_none (wrapTy_tup hT)]
        exact (lower_tupL (K := (L.sig R).cmap) (C := codesT O R.program cd) hdm (codesT_code (O := O) (P := R.program) cd) (ownReps_plain codesT_plain)
          (typed_of_not_fun' hv (tup_of_tupTyOk hT)) hT (lowerT_low _ _ _ _ _ _)).2
      · have hcT := convEq_conv hT
        have hnf : isFunArrow T' = false := by revert hcT; cases T' <;> simp [isConvTy, isFunArrow]
        simp only [hnf, Bool.false_eq_true, ↓reduceIte]
        rw [lowerQ_none _ _ _ _ _ _ _ (by revert hcT; cases T' <;> simp [isConvTy, smKind])
            (fk_none (by revert hcT; cases T' <;> simp [isConvTy, alongTy])),
          lowerIn_none (by revert hcT; cases T' <;> simp [isConvTy, wrapTy])]
        have hv' := typed_of_not_fun' hv (by simp [hcT])
        rw [lowerT_noClo (cd T') (by revert hcT; cases hv' <;> simp [isConvTy, contains_function])]
        exact conv_hasV (K := (L.sig R).cmap) (C := codesT O R.program cd) hdm (codesT_code (O := O) (P := R.program) cd T') (ownReps_plain codesT_plain) hv' hT
      · obtain ⟨k, hk, hT2, hok⟩ := fnTyOk_spec hT
        obtain ⟨hal, hsk, -, hfn⟩ := fk_spec hk
        simp only [(alongTy_cases hal).2.1, Bool.false_eq_true, ↓reduceIte]
        simp only [lowerQ, hsk, hk, Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
          ite_false, ite_true]
        rw [hT2]
        exact fnK_hasV (foData_of_source hsrc) hrmF hfn hok (rep_self (typed_of_fk
          (A := isFnTy T' = false) (B := True) (hv.imp_right fun h => ⟨h, trivial⟩) hk))
    · cases hT
  · next hpre =>
    obtain ⟨y, T⟩ := p
    simp only at hc hpre ⊢
    simp only [queryVal, hpre]
    cases hA : AW.lookup y with
    | some v =>
      obtain ⟨T', hT', hw⟩ := hAWty (y, v) (Inox.Lowered.mem_of_lookup hA)
      rw [lookup_nodup hnd' hT'] at hc
      rcases witTyOk_cases hc with ⟨hek, hc⟩ | ⟨k, hek, hlt, hok, -⟩
      · rw [show L.witCodeTy R y = T' by simp [Link.witCodeTy, lookup_nodup hnd' hT']]
        dsimp only
        rw [witLow_none hek]
        exact (awit_vh (K := (L.sig R).cmap) (cd := cd) (CT := linkCT O cd R L) (C := codesT O R.program cd) hO hTW hdm hRCw (codesT_code (O := O) (P := R.program) cd) (ownReps_plain codesT_plain) hw hek hc
          (lowerT_low _ _ _ _ _ _)).2.1
      · obtain ⟨vars, ht⟩ := awit_el hO hTW hek hw
        rw [show L.witCodeTy R y = T' by simp [Link.witCodeTy, lookup_nodup hnd' hT']]
        dsimp only
        rw [← hlt]
        rcases Link.wits_ek hek with he | ⟨he, hgk⟩
        · rw [witLow_some hek he]
          exact ek_hasV (foData_of_source hsrc)
            (fun _ _ _ he => dataHasV_link hdm (foData_of_source hsrc) hrm _ _ _ (linkInsts_wit.ds he))
            he hok (rep_self (witEl_ofTy hO hTW hek ht))
        · rw [witLow_fn hek he]
          exact fnK_hasV (foData_of_source hsrc) hrmF (gk_spec hgk).2.2.1 hok
            (rep_self (witEl_ofTy hO hTW hek ht))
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
        rcases witTyOk_cases hc with ⟨-, hc⟩ | ⟨_, -, -, -, hok⟩
        rotate_right
        · obtain ⟨v, hv⟩ := hAWadt y hok
          obtain ⟨b, hb, -⟩ := lookup_of_mem hv
          simp only [hA] at hb
          cases hb
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
        rcases hc with hc | ⟨-, hok⟩
        rotate_right
        · obtain ⟨v, hv⟩ := hAWadt y hok
          obtain ⟨b, hb, -⟩ := lookup_of_mem hv
          simp only [hA] at hb
          cases hb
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

/-- The values of the datatypes of the link, whose typing Inox gives, are lowered to values that the
program of Logos types. -/
theorem elems_typed {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}
    {cd : Ty → Value → Int} {eqs : List Equation} {extra : List FunDef} {fe : FunctionEquality}
    {I : Id → Option Id} {IA : Id → Option Id}
    (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (programWithR (dataOf r) (L.refinements R) eqs extra fe))
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.μ = true)
    (hRC : RefCtors R.funs R.ctors R.sorts (L.sig R).ctors (dataOf r) (L.refinements R) I L.μ)
    (hIL : InvLow cd O R.program (programWithR (dataOf r) (L.refinements R) eqs extra fe)
      (L.sig R).ctors I)
    (hDo : DataOk (dataOf r)) (hFo : FoData (dataOf r))
    (hrm : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kd = true)
    (hRCA : RefCtorsA R.funs R.ctors R.sorts (dataOf r) (L.sig R).ctors (L.refinements R) IA L.kdom)
    (hwr : ∀ a c, (a, c) ∈ L.τ → (L.refinements R).all (·.1 != c) = true)
    (hILA : L.kdOk R = true → InvLowA O R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ L.kdom
      (OfTy R.ctors R.sorts) R.program (programWithR (dataOf r) (L.refinements R) eqs extra fe) IA)
    {s : Id} {Us : List Ty} {e : LK} (he : ekOf L.τ (L.ds R) (.ADTType s Us) = some e)
    (hok : ekTyOk (dataOf r) L.τ L.τs L.μ (.ADTType s Us) = true) {vars : List Binding} {x : Value}
    (hx : OfTy R.ctors R.sorts (.ADTType s Us) x)
    (htx : O.has_type R.program (.Env [] vars) x (.ADTType s Us) = true) :
    O.has_type (programWithR (dataOf r) (L.refinements R) eqs extra fe) (.Env [] [])
      (lowC R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ (.ADTType s Us) x)
      (lowTy L.τs L.μ (.ADTType s Us)) = true := by
  simp only [ekOf] at he
  split at he
  · next hr =>
    obtain ⟨hd, hrI, hkd, -⟩ := richAt_spec hr
    simp only [lowC, hrI, ite_true]
    exact lowA_typed (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hTQ hDo hFo
      (dataTyA_link hrm) (kAs_link hkd) hRCA
      (fun c s h hw i env' => by
        obtain ⟨a, ha⟩ := h
        exact wrap_has_type hO hTQ hw (hwr a c
          (Inox.Lowered.mem_of_lookup ha)) i env')
      (hILA hkd) partsH_ofTy (sizeOf x + 1) x (Nat.lt_succ_self _) (.ADTType s Us) _ _ htx _
      (by rw [show env_types (Env.Env [] vars) = [] from rfl, resolve_nil hO])
      hx hx ⟨_, kA_kdom hd⟩ hok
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
      exact lower_typed (K := (L.sig R).cmap) (cd := cd) (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hTQ hdm hRC hIL
        (sizeOf x + 1) x (by omega)
        (sizeOf (env_types (Env.Env [] vars)) + sizeOf (Ty.ADTType s []) + 1)
        (.ADTType s []) _ (.Env [] vars) (.Env [] []) (by omega) htx
        (by rw [show env_types (Env.Env [] vars) = [] from rfl, resolve_nil hO]
            exact hft) _ (lowerT_low _ _ _ _ _ _)
    · cases he

/-- The values of the variables of the query are of their types in the program of Logos. -/
private theorem noInput_typed {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link} [PerLink O R L]
    {bs : List Binding} {AW AWg : List (Id × Value)} {WD : Id → Option Bool} {sk : Id → Int} (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L0))
    (htyped : typedCheck R r L0 = true) (hlink : linkCheckAt R r L = true)
    (hLc : (L0.sig R).ctors = (L.sig R).ctors) (hLrefs : L0.refinements R = L.refinements R)
    (hLμ : L0.μ = L.μ) (hLτ : L0.τ = L.τ) (_hLτs : L0.τs = L.τs) (_hLed : L0.ds R = L.ds R)
    (_hLfg : L0.fg = L.fg) (hLkd : L0.kd = L.kd) (hLkf : L0.kf = L.kf)
    (hLfnT : L0.fnT = L.fnT)
    (hLp0 : linkProgram R r L0 = linkProgram R r L)
    (hFb0 : freeBodies R r L0 = freeBodies R r L)
    (hg2 : ∀ x T y, R.vars.lookup x = some T → L.pre y = some x →
      ∃ v, lookup_var bs x = .Ok v ∧ ((OfTy R.ctors R.sorts T v ∧
          HasNA O R.program T v ∧ isFnTy T = false) ∨
        (FunPlain O R T v ∧ (R.loose T = false → ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true))) ∧
        queryVal O cd R r L bs AW AWg WD sk y = if isFunArrow T then L.fnVal x (cd (L.xCodeTy R x) v)
          else tdWrap (L.td.lookup y) T (lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ (L.ds R) (L.fk R) T v))
    (hDH : DataHas cd (CodeTy O R L) (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L)
      R.ctors R.sorts L.τ L.τs L.μ (L.ds R))
    (hC : Ctors R.program (linkProgram R r L0) (L.sig R))
    (hKp : KeepsEq O R.program (linkProgram R r L0) (L.sig R).kinds (CodeTy O R L) (L.sig R).cmap
      (codesT O R.program cd) (linkCT O cd R L) (L.sig R).eqSorts (L.sig R).clSorts)
    (hRCw : RefCtors R.funs R.ctors R.sorts (L.sig R).ctors (dataOf r) (L.refinements R) (invLowFn R r L0) L.μ)
    (hIL : InvLow cd O R.program (programWithR (dataOf r) (L.refinements R) r.equations
      (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) (L.sig R).ctors
      (invLowFn R r L0))
    (hfkT : ∀ x T k v, R.vars.lookup x = some T → L.fk R T = some k → lookup_var bs x = .Ok v →
      CVal O R.program (erase T) v ∧ Has (L.sig R).kinds (CodeTy O R L) k v)
    (hDo : DataOk (dataOf r)) (hFo : FoData (dataOf r))
    (hILA : L.kdOk R = true → InvLowA O R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ L.kdom
      (OfTy R.ctors R.sorts) R.program
      (programWithR (dataOf r) (L.refinements R) r.equations
        (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) (invLowFnA R r L0))
    (hILF : L.kfOk R = true → InvLowA O R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ L.kfdom
      (fun A v => CVal O R.program (erase A) v) R.program
      (programWithR (dataOf r) (L.refinements R) r.equations
        (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) (invLowFnA R r L0))
    (hnd' : (List.map Prod.fst (L.wkeys R)).Nodup)
    (hAWty : ∀ p ∈ AW, ∃ T, (p.1, T) ∈ L.wkeys R ∧ AWitV O R.program (L.wits R).ek p.2 T)
    (hAWadt : ∀ y, adtWitOk R L y = true → ∃ v, (y, v) ∈ AW) :
    List.Forall₂
      (fun v T => (L0.fnT = [] ∨ ∀ As B, T ≠ .FunctionType As B) →
        O.has_type (linkProgram R r L0) (Env.Env [] []) v T = true)
      (((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst).map
        (queryVal O cd R r L bs AW AWg WD sk))
      ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd) := by
  unfold linkCheckAt linkCheckWith qArms at hlink
  rw [← hLp0, ← hFb0] at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hvars⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hdm⟩, ⟨hrm, hrmF⟩⟩, -⟩, -⟩, -⟩,
    -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, htdc⟩ := hlink

  have ht := htyped
  simp only [typedCheck, Bool.and_eq_true, List.all_eq_true] at ht
  obtain ⟨⟨hrc, ⟨hrcA, hrcF⟩⟩, hwr⟩ := ht
  rw [hLc, hLrefs, hLμ] at hrc
  rw [hLc, hLrefs, hLkd] at hrcA
  rw [hLc, hLrefs, hLkf] at hrcF
  rw [hLτ, hLrefs] at hwr
  have hRCA := refCtorsA_of (dom := L.kdom) hrcA fun _ _ h => kdom_mem h
  have hRCF := refCtorsA_of (dom := L.kfdom) hrcF fun _ _ h => kfdom_mem h
  have hRC := refCtors_of (K := (L.sig R).cmap) hrc
  clear hrc
  have hTQm : O.TypingWF (programWithR (dataOf r) (L.refinements R) r.equations
      (freeDefs (freeSigs r) (freeBodies R r L0))) := by
    rw [← hLrefs]; exact hTQ
  refine forall₂_mapP (queryVal O cd R r L bs AW AWg WD sk) fun p hp hcond => ?_
  have hc := hvars p hp
  split at hc
  · next x hpre =>
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hT, _⟩ := hc
    split at hT
    · next T' hx =>
      obtain ⟨v, hv1, hv, hgv⟩ := hg2 x T' p.1 hx hpre
      replace hv := hv.imp_right And.left
      rw [hgv]
      cases htd : L.td.lookup p.1 with
      | some cf =>
        -- a tuple lowered to the construction of a datatype
        obtain ⟨c, fs⟩ := cf
        simp only [htd, Bool.or_eq_true] at hT
        have hm := htdc.2 _ (Inox.Lowered.mem_of_lookup htd)
        rcases hT with hT | hT
        swap
        · obtain ⟨Ts, k, d, i, fs', rfl, hpT, hk, hfc, hfT, hok⟩ := tdFnOk_spec hT
          obtain ⟨-, hsk, -, -⟩ := fk_spec hk
          obtain ⟨hkf, ks, -, hks⟩ := fk_tuple hk
          have hnf : isFunArrow (.TupleType Ts) = false := rfl
          simp only [hnf, Bool.false_eq_true, ↓reduceIte]
          simp only [lowerQ, hsk, hk, Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
            ite_false, ite_true]
          rcases hv with ⟨ho, ht, -⟩ | hf
          swap
          · simp [FunPlain, isArrow] at hf
          obtain ⟨vs0, rfl, hvs⟩ := ofTy_tuple ho
          simp only [HasNA] at ht
          simp only [lowA, tdWrap]
          show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
            (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) _ _ _ = true
          rw [hLrefs, hpT]
          refine td_has_type hO hTQm hfc (List.all_eq_true.mpr hm.2) (fun E' => ?_) _
          rw [hfT]
          have hH := partsH_val (O := O) (P := R.program) (kindsF_link hkf)
          exact (Inox.Lowered.have_types_iff hO hTQm).mpr (kAs_typedNA hO hTQm (fun T v k h1 h2 hv hh ht E' =>
            lowA_typed (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hTQm hDo hFo
              (dataTyF_link hrmF) (kFs_link hkf) hRCF
              (fun c s h hw i env' => by
                obtain ⟨a, ha⟩ := h
                exact wrap_has_type hO hTQm hw (List.all_eq_true.mpr (hwr (a, c)
                  (Inox.Lowered.mem_of_lookup ha))) i env')
              (hILF hkf) hH (sizeOf v + 1) v (Nat.lt_succ_self _) T _ _ ht _
              (by rw [show env_types (Env.Env [] []) = [] from rfl, resolve_nil hO]) hv hh ⟨_, h1⟩ h2)
            hH E' hks hok hvs (hH.tuple (hfkT x _ _ _ hx hk hv1).1) ht)
        have htd1 : tdTyOk (dataOf r) L.μ c T' p.2 = true := by
          simp only [Link.tdOk, Bool.and_eq_true] at hT; exact hT.1
        obtain ⟨Ts, -, -, -, -, rfl, -⟩ := tdTyOk_spec htd1
        have hnf : isFunArrow (.TupleType Ts) = false := rfl
        simp only [hnf, Bool.false_eq_true, ↓reduceIte]
        rw [lowerQ_none _ _ _ _ _ _ _ rfl (fk_none (alongTy_td hdm htd1)), lowerIn_none rfl]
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
      rcases hT with ((((((hT | hT) | ⟨hft, hT⟩) | hT) | hT) | hT) | hT) | hT
      · have hpT : (isPrimTy T' || isDataTy T') = true := by simp [primEq_prim hT]
        simp only [not_fun_of_prim hpT, Bool.false_eq_true, ↓reduceIte]
        have hv := typed_of_not_fun (hv.imp_left (And.imp_right And.right)) hpT
        have hw : wrapTy L.τ T' = none := by cases T' <;> first | rfl | simp [primEq] at hT
        rw [lowerQ_none _ _ _ _ _ _ _ (by cases T' <;> first | rfl | simp [primEq] at hT)
          (fk_none (by cases T' <;> first | rfl | simp [primEq] at hT)), lowerIn_none hw,
          lowerT_noClo (cd T') (by cases hv <;> first | rfl | simp [primEq] at hT),
          lowerV_prim (K := (L.sig R).cmap) (primEq_prim hT) hv]
        exact prim_has_type hO hT hv
      · simp only [not_fun_of_field hT, Bool.false_eq_true, ↓reduceIte]
        have hw : wrapTy L.τ T' = none := by cases T' <;> first | rfl | simp [fieldTyOk] at hT
        rw [lowerQ_none _ _ _ _ _ _ _ (smKind_field hdm hT) (fk_none (alongTy_field hdm hT)), lowerIn_none hw]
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
            rw [lowerQ_none _ _ _ _ _ _ _ rfl (fk_none rfl)]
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
            codesT_plain (fun h => hP ▸ hKp.el (elK_clK hC.eqCl h))
            (fun h _ _ h1 => ⟨foV_noClo (has_foV hC.eqKinds.fo h1.1 (elK_foK h)),
              (hKp.el (elK_clK hC.eqCl h)).clo h1⟩)
            ?_ hT ho
            (hasNA_has (fun Ts hTs => by subst hTs; simp [smKind] at hsk)
              (by revert hsk; cases T' <;> simp [smKind, isArrow]) ht)
          · intro s Us e he hok x hx htx
            exact elems_typed hO hTW hTQm hdm hRC hIL hDo hFo hrm hRCA
              (fun a c hm => List.all_eq_true.mpr (hwr (a, c) hm)) hILA he hok hx htx
          · exact fun _ _ _ he => linkInsts_ds.elK _ _ _ he
        · revert hsk hf; cases T' <;> simp [smKind, FunPlain, isArrow]
      · simp only [not_fun_of_tup hT, Bool.false_eq_true, ↓reduceIte]
        rw [lowerQ_none _ _ _ _ _ _ _ (smKind_tup hT) (fk_none (alongTy_tup hdm hT)), lowerIn_none (wrapTy_tup hT)]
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
        rw [lowerQ_none _ _ _ _ _ _ _ (by revert hcT; cases T' <;> simp [isConvTy, smKind])
            (fk_none (by revert hcT; cases T' <;> simp [isConvTy, alongTy])),
          lowerIn_none (by revert hcT; cases T' <;> simp [isConvTy, wrapTy])]
        rcases hv with ⟨ho, -, -⟩ | hf
        · show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
            (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) _ _ _ = true
          rw [hLrefs, lowerT_noClo (cd T') (by revert hcT; cases ho <;> simp [isConvTy, contains_function])]
          exact conv_typed hO hTQm hdm hRC ho hT
        · revert hcT hf; cases T' <;> simp [isConvTy, FunPlain, isArrow]
      · obtain ⟨k, hk, hT2, hok⟩ := fnTyOk_spec hT
        obtain ⟨hal, hsk, -, hfn⟩ := fk_spec hk
        obtain ⟨har, hnf, -⟩ := alongTy_cases hal
        simp only [hnf, Bool.false_eq_true, ↓reduceIte]
        simp only [lowerQ, hsk, hk, Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
          ite_false, ite_true]
        rw [hT2]
        rcases hv with ⟨ho, ht, -⟩ | hf
        · show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
            (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) _ _ _ = true
          rw [hLrefs]
          obtain ⟨hkf, hkA, -⟩ := fnK_spec hfn
          exact kA_typedNA hO hTQm (fun T v k h1 h2 hv hh ht E' =>
            lowA_typed (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hTQm hDo hFo
              (dataTyF_link hrmF) (kFs_link hkf) hRCF
              (fun c s h hw i env' => by
                obtain ⟨a, ha⟩ := h
                exact wrap_has_type hO hTQm hw (List.all_eq_true.mpr (hwr (a, c)
                  (Inox.Lowered.mem_of_lookup ha))) i env')
              (hILF hkf) (partsH_val (P := R.program) (kindsF_link hkf)) (sizeOf v + 1) v (Nat.lt_succ_self _) T _ _ ht _
              (by rw [show env_types (Env.Env [] []) = [] from rfl, resolve_nil hO]) hv hh ⟨_, h1⟩ h2)
            (partsH_val (P := R.program) (kindsF_link hkf)) _ hkA hok ho (hfkT x T' _ v hx hk hv1).1 ht
        · simp [FunPlain, har] at hf
    · cases hT
  · next hpre =>
    obtain ⟨y, T⟩ := p
    simp only at hc hpre ⊢
    simp only [queryVal, hpre]
    cases hA : AW.lookup y with
    | some v =>
      obtain ⟨T', hT', hw⟩ := hAWty (y, v) (Inox.Lowered.mem_of_lookup hA)
      rw [lookup_nodup hnd' hT'] at hc
      rw [show L.witCodeTy R y = T' by simp [Link.witCodeTy, lookup_nodup hnd' hT']]
      dsimp only
      rcases witTyOk_cases hc with ⟨hek, hc⟩ | ⟨k, hek, hlt, hok, -⟩
      rotate_right
      · obtain ⟨vars, ht⟩ := awit_el hO hTW hek hw
        rw [← hlt]
        show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
          (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) _ _ _ = true
        have hP : linkProgram R r L0 = programWithR (dataOf r) (L.refinements R) r.equations
            (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality := by
          unfold linkProgram; rw [hLrefs]
        rw [hLrefs]
        rcases Link.wits_ek hek with he | ⟨he, hgk⟩
        rotate_right
        · obtain ⟨-, -, hfk, -⟩ := gk_spec hgk
          obtain ⟨hkf, hkA, -⟩ := fnK_spec hfk
          rw [witLow_fn hek he]
          exact lowA_typed (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hTQm hDo hFo
            (dataTyF_link hrmF) (kFs_link hkf) hRCF
            (fun c s h hw i env' => by
              obtain ⟨a, ha⟩ := h
              exact wrap_has_type hO hTQm hw (List.all_eq_true.mpr (hwr (a, c)
                (Inox.Lowered.mem_of_lookup ha))) i env')
            (hILF hkf) (partsH_val (P := R.program) (kindsF_link hkf)) (sizeOf v + 1) v
            (Nat.lt_succ_self _) T' _ _ ht T'
            (by rw [show env_types (Env.Env [] vars) = [] from rfl, resolve_nil hO])
            (witEl_ofTy hO hTW hek ht) (gk_val hO hTW hgk ht) ⟨_, hkA⟩ hok
        rw [witLow_some hek he]
        exact ek_has_type (K := (L.sig R).cmap) (ds := L.witDs R) hO hTW hTQm hdm hRC
          (fun a c hm => List.all_eq_true.mpr (hwr (a, c) hm))
          (fun _ _ _ he => hDH _ _ _ (linkInsts_wit.ds he)) (E := (L.sig R).eqSorts)
          ⟨(L.sig R).eqSorts, fun _ _ _ he => elK_foK (linkInsts_wit.elK _ _ _ he),
            ElCtors.fo hC.eqKinds⟩ hC.ctorInj
          (fun s Us e he hok x hx htx => elems_typed hO hTW hTQm hdm hRC hIL hDo hFo hrm hRCA
            (fun a c hm => List.all_eq_true.mpr (hwr (a, c) hm)) hILA (linkInsts_wit.ds he) hok hx htx)
          codesT_plain (fun h => hP ▸ hKp.el (elK_clK hC.clKinds.2.1 h))
          (fun h _ _ h1 => ⟨foV_noClo (has_foV hC.eqKinds.fo h1.1 (elK_foK h)),
            (hKp.el (elK_clK hC.clKinds.2.1 h)).clo h1⟩)
          linkInsts_wit.elK hok he (witEl_ofTy hO hTW hek ht) ht
      rw [witLow_none hek]
      obtain ⟨-, -, hft⟩ := awit_vh (K := (L.sig R).cmap) (cd := cd) (CT := linkCT O cd R L) (C := codesT O R.program cd) hO hTW hdm hRCw (codesT_code (O := O) (P := R.program) cd) (ownReps_plain codesT_plain) hw hek hc
        (lowerT_low R.ctors R.sorts cd _ T' v)
      rcases hft with hft | ⟨rfl, hty⟩ | ⟨rfl, ps, b, e, rfl⟩
      · obtain ⟨E, ht⟩ := awit_has hO hTW hw
        show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
          (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) _ _ _ = true
        rw [hLrefs]
        exact lower_typed (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hTQm hdm hRC hIL
          (sizeOf v + 1) v (by omega) (sizeOf (env_types E) + sizeOf T' + 1)
          T' T E (.Env [] []) (by omega) ht
          (by rw [resolve_awit hO _ hw hek (fun Ts h => by subst h; simp [fieldTyOk] at hft)
                (by rintro (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;> simp [fieldTyOk] at hft)
        (fun k hk => by
          rcases collV_cases hk with ⟨_, _, _, _, -, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, -, rfl, -⟩ <;>
            simp [fieldTyOk] at hft)]
              exact hft) _ (lowerT_low _ _ _ _ _ _)
      · show O.has_type _ _ (lowerT R.ctors R.sorts cd (L.sig R).ctors T' v) _ = true
        exact hty hTQ _
      · obtain ⟨j, hj⟩ := lowerT_closure R.ctors R.sorts cd (L.sig R).ctors T' ps b e
        show O.has_type _ _ (lowerT R.ctors R.sorts cd (L.sig R).ctors T'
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
        rcases witTyOk_cases hc with ⟨-, hc⟩ | ⟨_, -, -, -, hok⟩
        rotate_right
        · obtain ⟨v, hv⟩ := hAWadt y hok
          obtain ⟨b, hb, -⟩ := lookup_of_mem hv
          simp only [hA] at hb
          cases hb
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
        rcases hc with hc | ⟨-, hok⟩
        rotate_right
        · obtain ⟨v, hv⟩ := hAWadt y hok
          obtain ⟨b, hb, -⟩ := lookup_of_mem hv
          simp only [hA] at hb
          cases hb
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
set_option maxHeartbeats 1000000 in
/-- The free functions of the program have bodies that the graph of the applications gives. -/
private theorem noInput_bodies {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link}
    (hsrc : sourceCheck r = true) (hlink : linkCheckAt R r L = true)
    (hLp0 : linkProgram R r L0 = linkProgram R r L)
    (hFb0 : freeBodies R r L0 = freeBodies R r L)
    (hGsome : ∀ g', appGraph cd O R L (codesT O R.program cd) (dataOf r) g' ≠ none →
      L.own g' = false →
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
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hfree⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hdm⟩, ⟨hrm, hrmF⟩⟩, hψ⟩, hψr⟩,
    hυ⟩, -⟩, -⟩, -⟩, -⟩, hmgc⟩, ⟨hcsc, hfpc⟩⟩, -⟩, hlmc⟩, hgtc⟩, hwac⟩, htypc⟩, -⟩ := hlink
  have htysA : ∀ t ∈ L.tysAll, tysCheck R r L t = true := by
    have h := htypc
    unfold typFnsCheck at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact h.2.2.1
  have htys : ∀ t ∈ L.tys, tysCheck R r L t = true := fun t ht =>
    htysA t (List.mem_append_left _ ht)
  have hown : ((L.gf.map Prod.snd).Nodup ∧ ∀ p ∈ L.gf, gfCheck R r L p = true) ∧
      (L.nf.map Prod.fst).Nodup ∧ ∀ p ∈ L.nf, nfCheck R r L p = true := by
    have h := htypc
    unfold typFnsCheck at h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact h.2.2.2
  obtain ⟨hgfnd, hnfnd⟩ := hown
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
        hTs' hdm hrm hrmF (resTo_ty hres)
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
          obtain ⟨hI, hU1, hnf, -⟩ := hsc g0 hrc
          exact .inr ⟨hU1, hI, hnf⟩
      rw [hps] at hgT ⊢
      exact appGraph_ty hD (foData_of_source hsrc) hgT hSD hsp hTs' hdm hrm hrmF hr
    · obtain ⟨Ts0, Ts1, U1, -, hgT, -, -, -, -, -, hSD, s, hs, hsn, hsr, Ts', hsp,
        hTs'⟩ :=
        rappCheck_spec (hψr _ (List.mem_of_find?_eq_some hf))
      have hps : p.1 = s :=
        eq_of_nodup_map (List.nodup_append.mp hnd).2.1 (List.of_mem_zip hp).1 hs hsn.symm
      rw [hps] at hgT ⊢
      exact appGraph_ty hD (foData_of_source hsrc) hgT hSD hsp hTs' hdm hrm hrmF (resTo_ty hsr)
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
    obtain ⟨_, env, k, T, hm0, hsT, hG⟩ := typingAll_graph (cd := cd) (O := O) (C := codesT O R.program cd)
      (D := dataOf r) htysA ⟨c, hc, by simpa using he⟩
    obtain ⟨A, hA, hr, -, -⟩ := (tysCheck_spec (htysA _ hm0)).1 p.1 (List.of_mem_zip hp).1 rfl
    exact graphTy_typingGB hG hA hr fun A' hA' => by
      have h := tysCheck_symTy (htysA _ hm0) (hsT A' hA') p.1 (List.of_mem_zip hp).1 rfl
      rw [hA] at h; cases h; rfl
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
  by_cases hnfc : L.nf.any (·.1 == p.1.name) = true
  · -- a free function that says where the applications of codes fail
    right
    obtain ⟨⟨f, g⟩, hm, he⟩ := List.any_eq_true.mp hnfc
    simp only [beq_iff_eq] at he
    subst he
    exact nf_ty hD (List.of_mem_zip hp).1 hnfnd.1 hm (hnfnd.2 _ hm)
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
    have hpl : ∀ T ∈ p.1.params.map Prod.snd, qArg (foDatas (dataOf r)) T = true := by
      intro T hT
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hT
      exact hpar q hq
    rw [decArgs_congr (trVs_canonDs hD hS vs vs' _ hpl (hasVs_iff.mpr hvs) (hasVs_iff.mpr hvs')
      heq)]
  left
  refine ⟨?_, ?_⟩
  · by_contra hne
    rcases hGsome _ hne (by simp only [Link.own, hgfc, hnfc, Bool.or_false]) with ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨f', hf'⟩ | hf' | ⟨c, hc, he⟩ |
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
  · have h := (hfree p hp).2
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
    {extra : List FunDef} {fe : FunctionEquality} {ns : List Id} (h : wfDatas R D ns = true) :
    ProgPure ns D (programWithR D R eqs extra fe) := by
  simp only [wfDatas, Bool.and_eq_true] at h
  obtain ⟨hsd, hR⟩ := h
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
    have hr0 := List.find?_some hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hr0
    obtain ⟨rfl, -⟩ := hr0
    have hp := List.all_eq_true.mp hR d hd
    simp only [hn, Bool.not_true, Bool.false_or, pureData, List.all_eq_true] at hp
    exact Inox.Input.pureExprCheck_sound (by simpa using hp _ hmem _ hrm)
  · have := fieldTyN_field hsd hd hn hmem hf
    rw [he] at this
    simp [fieldTyN] at this

theorem has_type_propV_false {O : Oracle} {P : Program} {env : Env} {t : Expr} {e : Env}
    {ns : List Id} {T : Ty} (hs : fieldTyN ns T = true) :
    O.Det (.has_type P env (.PropV t e) T) false := by
  cases T <;> simp only [fieldTyN] at hs <;> (try cases hs) <;>
    exact Oracle.Det.leaf fun _ _ => rfl

theorem pht_wf_r {ns : List Id} {O : Oracle} (hO : O.Sound) {P : Program} {D : List Data} {k : Nat}
    (ih : ∀ u T env, sizeOf u < k → fieldTyN ns T = true → FragTy D T → O.WF (.has_type P env u T)) :
    ∀ (vs : List Value) (ps : List Param) (fs : List (Id × Ty)) (env : Env),
      List.Forall₂ FieldParam ps fs →
      (∀ x y T q, Param.Param x (.RefinementType y T q) ∈ ps → Inox.Typing.PureExpr y q) →
      (∀ v ∈ vs, sizeOf v < k) → (∀ f ∈ fs, fieldTyN ns f.2 = true ∧ FragTy D f.2) →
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

/-- The typing of values of a type of `fieldTyN`, in datatypes whose fields are of such types and
refined by predicates of `PureExpr`, is well-founded. -/
theorem has_type_wf_r {ns : List Id} {O : Oracle} (hO : O.Sound) {D : List Data} (hD : DataOk D)
    (hsd : fieldDataN ns D = true) {P : Program} (hPD : ProgData D P) (hpu : ProgPure ns D P) :
    ∀ (k : Nat) (u : Value) (T : Ty) (env : Env), sizeOf u < k → fieldTyN ns T = true →
      FragTy D T → O.WF (.has_type P env u T)
  | 0, _, _, _, h, _, _ => by omega
  | k + 1, u, T, env, hk, hs, hT => by
    cases T <;> simp only [fieldTyN, List.isEmpty_iff, Bool.and_eq_true, decide_eq_true_eq] at hs <;>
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
    · rename_i A
      simp only [FragTy] at hT
      cases u
      case SetV B xs =>
        have hxs := wf_all_have_type_mem (P := P) (env := env) (t := A) xs fun v hv =>
          has_type_wf_r hO hD hsd hPD hpu k v A env (by
            have := List.sizeOf_lt_of_mem hv
            simp only [Value.SetV.sizeOf_spec] at hk
            omega) hs hT.1
        wf_of [hxs]
      all_goals wf_leaf
    · rename_i A B hsA hsB
      simp only [FragTy] at hT
      cases u
      case MapV A' B' xs d =>
        simp only [Value.MapV.sizeOf_spec] at hk
        have hxs := wf_map_has_type_mem (P := P) (env := env) (t := A) (u := B) xs fun e he => by
          have := List.sizeOf_lt_of_mem he
          obtain ⟨a, b⟩ := e
          simp only [MapEntry.MapEntry.sizeOf_spec] at this
          exact ⟨has_type_wf_r hO hD hsd hPD hpu k _ A env (by simp only [entKey]; omega) hsA hT.1,
            has_type_wf_r hO hD hsd hPD hpu k _ B env (by simp only [entVal]; omega) hsB hT.2.1⟩
        have hd := has_type_wf_r hO hD hsd hPD hpu k d B env (by omega) hsB hT.2.1
        wf_of [hd, hxs]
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
        have hf : ∀ f ∈ fs, fieldTyN ns f.2 = true ∧ FragTy D f.2 := fun f hf =>
          ⟨fieldTyN_field hsd hd hn hmem hf, hD.fields d hd _ hmem f hf⟩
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
  obtain ⟨⟨hw, hn⟩, hf⟩ := hs
  have hsd := (Bool.and_eq_true_iff.mp hw).1
  have hpu : ProgPure (wfNames (L.refinements R) (dataOf r)) (dataOf r) (linkProgram R r L0) :=
    by unfold linkProgram; rw [hL]; exact progPure_programWithR hw
  have hPD : ProgData (dataOf r) (linkProgram R r L0) := progData_programWithR _ _ _ _ _
  exact has_type_wf_r hO hD hsd hPD hpu (sizeOf v + 1) v _ env (Nat.lt_succ_self _)
    (by simp only [fieldTyN, List.isEmpty_nil, Bool.true_and]; exact hn)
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
  | .fn _ _ | .tupd _ _ | .truth => false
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
  | .TypeParameter _, _, h | .FunctionType _ _, _, h | .PiType _ _, _, h | .SetType _, _, h => by
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  | .RefinementType _ T _, _, h => kA_low (T := T) h
  | .TupleType Ts, _, h => by
    obtain ⟨_, h', rfl⟩ := Option.map_eq_some_iff.mp h; exact kAs_low h'
  | .MapType _ _, _, h => by
    simp only [kA] at h
    split at h <;> cases h
    rfl
  | .SigmaType ps U, _, h => by
    rw [kA_sigma] at h
    obtain ⟨_, h', rfl⟩ := Option.map_eq_some_iff.mp h; exact kAs_low h'
  | .BagType _, _, h | .PropType, _, h => by simp [kA] at h
termination_by T => 2 * sizeOf T
decreasing_by all_goals sigma_dec
theorem kAs_low {τ : List (Id × Id)} {dom : Id → List Ty → Bool} {nm : Id → List Ty → Id}
    {cg : Ty → Option Id} : ∀ {Ts : List Ty} {ks : List LK}, kAs τ dom nm cg Ts = some ks →
      lowOks ks = true
  | [], _, h => by cases h; rfl
  | T :: Ts, _, h => by
    simp only [kAs] at h
    split at h <;> cases h
    next h1 h2 => simp only [lowOks, kA_low h1, kAs_low h2, Bool.and_self]
termination_by Ts => 2 * sizeOf Ts - 1
decreasing_by all_goals sigma_dec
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
  · split
    · exact h0
    · cases hk : kA L.τ (fun _ _ => true) (fun s tps => L.nm s (erase_all tps))
          (fnTyGraph (L.cg R)) T with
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
    case sbv => simp only [VK] at h; obtain ⟨_, rfl, rfl, -⟩ := h; simp [trV]
    case tuple => cases v <;> first | (simp [Inox.Encoded.IsPrim] at hp; done) | simp [VK] at h
    case fn | tupd | truth => simp [LK.lowOk] at hk
    all_goals exact absurd rfl hs

/-- A construction is lowered at a kind of `LK.lowOk` to a construction of fields that are lowered at
such kinds. -/
theorem vk_plain_adt {K : CMap} {C : Codes} {CT : DCodes}
    (hT : ∀ c s tps ks, K.kinds c tps = some (s, ks) → ks.all LK.lowOk = true) {k : LK}
    (hk : k.lowOk = true) {c : Id} {tps : List Ty} {vs : List Value} {v' : Value}
    (h : VK K C k (.ADTV c tps vs) v' CT) : ∃ c' tps' vs' ks, v' = .ADTV c' tps' vs' ∧
      (∃ θ, K c θ = some c') ∧ ks.all LK.lowOk = true ∧ VKs K C ks (C.rep c tps vs) vs' CT := by
  have hd : ∀ {s : Id}, VK K C (.data s) (.ADTV c tps vs) v' CT → ∃ c' tps' vs' ks,
      v' = .ADTV c' tps' vs' ∧ (∃ θ, K c θ = some c') ∧ ks.all LK.lowOk = true ∧ VKs K C ks (C.rep c tps vs) vs' CT := by
    intro s h
    obtain ⟨c', tps', _, ks, vs', rfl, hc, hks, hvs⟩ := vk_adt_iff.mp h
    exact ⟨_, _, _, _, rfl, ⟨_, hc⟩, hT _ _ _ _ hks, hvs⟩
  cases k <;> simp only [LK.lowOk, Bool.false_eq_true] at hk
  case data => exact hd h
  case any =>
    cases vk_any.mp h with
    | prim hp => simp [Inox.Encoded.IsPrim] at hp
    | adt hc hs =>
      exact ⟨_, _, _, _, rfl, ⟨_, hc⟩, List.all_eq_true.mpr fun k hk => by
        rw [List.eq_of_mem_replicate hk]; rfl, anyRs_vks hs⟩
    | @kind k _ _ hc h =>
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
    cases vk_any.mp h with
    | prim hp => simp [Inox.Encoded.IsPrim] at hp
    | tuple hs =>
      exact ⟨_, _, rfl, List.all_eq_true.mpr fun k hk => by
        rw [List.eq_of_mem_replicate hk]; rfl, anyRs_vks hs⟩
    | @kind k _ _ hc h =>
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
    cases vk_any.mp h with
    | prim hp => simp [Inox.Encoded.IsPrim] at hp
    | code hj hb => exact ⟨_, _, rfl, hj, hb⟩
    | @kind k _ _ hc h =>
      cases k <;> simp only [LK.coll, Bool.false_eq_true] at hc
      · cases vk_data.mp h
      · simp [VK] at h
      · simp [VK] at h
  case code =>
    obtain ⟨_, _, _, _, _, h', rfl, hj, hb⟩ := vk_code_clo h
    simp only [Value.ClosureV.injEq] at h'
    obtain ⟨rfl, rfl, rfl⟩ := h'
    obtain ⟨B', hj', hb'⟩ := (codesAt_le _ _ _).le _ _ _ hj hb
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

theorem vrs_length {K : CMap} {C : Codes} : ∀ {vs vs' : List Value}, VRs K C vs vs' →
    vs.length = vs'.length
  | _, _, .nil => rfl
  | _, _, .cons _ hs => by simp [vrs_length hs]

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
    {K : CMap} {C : Codes} {env0 : Env} {k : LK} {Tin : Ty} {f : Id} {opn : Mng}
    (hG : G f = some (typingGB opn D O Ps K C env0 k Tin))
    (hk : k.noFn = true)
    {T : Ty} (hlow : ∀ v v', (O.has_type Ps env0 v Tin = true ∨ isFnTy Tin = true) →
      VK K C k v v' → ∀ w, trV D v' = trV D w →
      HasV D w T → ∃ u, trV D u = trV D w ∧ HasV D u T ∧ ∀ env', O.has_type P env' u T = true)
    (env : Env) (x : Id) :
    Inox.Bridge.GuardOk G O P D env x T (.FunctionInvocation f [] [.Variable x]) := by
  refine ⟨fun u _ => ?_, fun u n huT h => ?_⟩
  · refine ⟨1, decide (∃ v', trV D v' = trV D u ∧
      opn.Holds O Ps K C env0 k Tin v' ∧ TyKept D opn.ty (opn.HoldsC O Ps K C env0 k Tin) u), ?_⟩
    rw [feval_graph_call hG (by decide)]
    rfl
  · have hn : ¬n ≤ 0 := by
      intro hn
      rw [feval_call_nofuel hn] at h
      cases h
    rw [feval_graph_call hG hn] at h
    obtain ⟨v', hv', k', hkk, v, hT, hvk⟩ := typingGB_true_or h
    rw [like_eq hk hkk] at hvk
    exact hlow v v' (hT.imp_right And.left) hvk u hv' huT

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
  have hvh := lower_vhL hO hTW hM hRC (codesT_all (O := O) (P := .Program fns cs ss is eqm ft) cd)
      (ownReps_plain codesT_plain) (sizeOf v + 1) v (by omega)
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
    (hC : Ctors R.program (linkProgram R r L0) (L.sig R))
    (hRCA : RefCtorsA R.funs R.ctors R.sorts (dataOf r) (L.sig R).ctors (L.refinements R)
      (invLowFnA R r L0) L.kdom)
    (hILA : L.kdOk R = true → InvLowA O R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ L.kdom
      (OfTy R.ctors R.sorts) R.program
      (programWithR (dataOf r) (L.refinements R) r.equations
        (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) (invLowFnA R r L0))
    (env : Env) :
    GuardsOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) (sigsR r)
      env (L.guardSyms R r) := by
  unfold linkCheckAt linkCheckWith qArms at hlink
  rw [← hLp0, ← hFb0] at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hκ⟩, -⟩, -⟩, hdm⟩, ⟨hrm, hrmF⟩⟩, -⟩, -⟩,
    -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, ⟨-, -⟩⟩, -⟩, -⟩, -⟩, -⟩, htypc⟩, -⟩ := hlink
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
  obtain ⟨⟨g0, k, T⟩, ht0, hkn, hso⟩ : ∃ t, L.tys.find? (·.1 == s.name) = some t ∧
      t.2.1.noFn = true ∧ symSortOk R r L t = true := by
    unfold Link.guardSyms at hc
    simp only [List.contains_iff_mem, List.mem_filter, Option.any_eq_true, Bool.and_eq_true] at hc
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
  obtain ⟨A', hA', hf⟩ := symSortOk_field hso hsf rfl
  rw [hp] at hA'
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hA'
  subst hA'
  have hG := typing_graph (cd := cd) (O := O) (C := codesT O R.program cd) (D := dataOf r) ht0
    hT hυc hmc hcs0 hfp0 hlm0 hlc0 hlf0
  refine guardOk_typing hG hkn ?_ env x
  intro v v' hvt hv w hw hwT
  rcases hf with ⟨hkp, hf⟩ | ⟨hks, hf⟩ | hf | hf | hf
  rotate_left
  · -- the sort of a type of elements
    simp only [elemSym, Bool.and_eq_true, List.all_eq_true] at hf
    obtain ⟨⟨⟨⟨-, htl⟩, hok⟩, -⟩, ⟨⟨hwr, hpf⟩, hmf⟩, hmp⟩ := hf
    cases Inox.Lowered.tyEq_eq _ _ _ htl
    have hk0 := ekIs_eq hks
    have hnf : ¬isFnTy T = true := by simp [ekOf_isFnTy hk0]
    have hQ : linkProgram R r L0 = programWithR (dataOf r) (L.refinements R) r.equations
        (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality := by
      rw [← hLrefs]; rfl
    have hW : ∀ c s, (∃ a, L.τ.lookup a = some c) → wrapOk (dataOf r) c s = true → ∀ i env',
        O.has_type (linkProgram R r L0) env' (.ADTV c [] [.IntV i]) (.ADTType s []) = true := by
      rintro c s ⟨a, hc⟩ hwo i env'
      rw [hQ]
      exact wrap_has_type hO hTQm hwo
        (List.all_eq_true.mpr (hwr _ (Inox.Typing.mem_of_lookup' hc))) i env'
    have hDt : ∀ s, L.ds R s = true → ∀ v v' w,
        O.has_type R.program (.Env [] []) v (.ADTType s []) = true →
        VK (L.sig R).cmap (codesT O R.program cd) (.data s) v v' →
        trV (dataOf r) v' = trV (dataOf r) w →
        HasV (dataOf r) w (.ADTType (lowData L.μ s []) []) →
        ∃ u, TypedAs (dataOf r) O (linkProgram R r L0) (.ADTType (lowData L.μ s []) []) w u := by
      intro s hs v v' w hv hr ht hw
      rw [hQ]
      exact typed_lower_vk (fns := R.funs) (is := R.interps) (eqm := _) (sig_low L R) hDo
        (instApart_link (fun p hp q hq => Bool.and_eq_true_iff.mpr (hκ p hp q hq))) rfl hO hTW
        hTQm hdm hRC hIL (elemData_spec hs).2.2 hv hr w ht hw
    have hRt := rich_guard (cd := cd) (C := codesT O R.program cd) (CT := DCodes.all) (L := L)
      (R := R) (r := r) (P := linkProgram R r L0) hO hTW codesT_plain hDo hFo hC.ctorInj
      hrm hmf fun s Us hd hkd v hv hof hok env' => by
        rw [hQ]
        exact lowA_typed (cd := cd) (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hTQm hDo hFo
          (dataTyA_link hrm) (kAs_link hkd) hRCA (fun c s h hw i env' => hQ ▸ hW c s h hw i env')
          (hILA hkd) partsH_ofTy (sizeOf v + 1) v (Nat.lt_succ_self _) (.ADTType s Us) (.Env [] []) env' hv _
          (by rw [show env_types (Env.Env [] []) = [] from rfl, resolve_nil hO])
          hof hof ⟨_, kA_kdom hd⟩ hok
    exact ek_guard (E := .Env [] []) hO hTW hTQ hDo hFo (progData_programWithR _ _ _ _ _)
      (hQ ▸ plainFields_spec hpf) hW hDt (fun _ _ h => (richAt_spec h).2.1) hRt
      hk0 hok hmp (hvt.resolve_right hnf)
      (vk_mono (CT' := DCodes.all) (fnCodes_le T)
        (fun g => by simpa only [codesAt_all] using fnCodes_le T) hv) hw hwT
  · -- a sort of tuples of primitive values: `w` itself, which any program types
    obtain ⟨_, -, -, -, -, hk'⟩ := tupSym_spec hf
    exact ⟨w, rfl, hwT, (tup_self (F := fun _ _ => none) (Cd := { code := fun _ _ => False })
      (K := (L.sig R).cmap) (C := { code := fun _ => none }) (CT := DCodes.all) hO hTQ hk' hwT).2.2.2⟩
  · -- the wrapper of a type parameter: the wrapper of the integer that `v` is
    unfold wrapSymOk at hf
    split at hf
    · next c s' =>
      simp only [Bool.and_eq_true] at hf
      obtain ⟨hwo, hR⟩ := hf
      obtain ⟨i, tps, rfl, rfl⟩ := hv
      refine ⟨.ADTV c [] [.IntV i], (show trV (dataOf r) (.ADTV c [] [.IntV i]) =
        trV (dataOf r) (.ADTV c tps [.IntV i]) by simp [trV]).trans hw, wrapOk_hasV hwo i, fun env' => ?_⟩
      show O.has_type (programWithR (dataOf r) (L0.refinements R) r.equations
        (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality) _ _ _ = true
      rw [hLrefs]
      exact wrap_has_type hO hTQm hwo hR i env'
    · cases hf
  · -- a sort without refined fields: the program types all its values
    simp only [plainSym, Bool.and_eq_true] at hf
    obtain ⟨-, hpf, hfo⟩ := hf
    have hfo := foInB_spec hfo
    have hQ : linkProgram R r L0 = programWithR (dataOf r) (L.refinements R) r.equations
        (freeDefs (freeSigs r) (freeBodies R r L0)) .NoFunctionEquality := by
      rw [← hLrefs]; rfl
    exact hasV_typed hO hTQ hDo (progData_programWithR _ _ _ _ _) (hQ ▸ plainFields_spec hpf) _ w A
      (Nat.lt_succ_self _) hwT hfo.1 hfo.2
  rcases hf with hf | rfl
  · obtain ⟨u, hu1, hu2, hu3⟩ := hlow_lower (fns := R.funs) (is := R.interps) (eqm := _)
      (K := (L.sig R).cmap) (sig_low L R) hDo (instApart_link (fun p hp q hq => Bool.and_eq_true_iff.mpr (hκ p hp q hq))) hO hTW hTQm hdm hRC hIL
      hkp hf v v' ⟨hvt.resolve_right (by rw [fieldTyOk_isFnTy hf]; exact Bool.false_ne_true), vk_mono (CT' := DCodes.all) (fnCodes_le T)
        (fun g => by simpa only [codesAt_all] using fnCodes_le T) hv⟩ w hw hwT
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

/-- Every integer stands for a function value of a type of `Link.qfn`: one that has it as its code, or
the default one. -/
theorem qfn_code {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {L : Link} [PerLink O R L] {cd : Ty → Value → Int} {T : Ty} {g : Id} (hg : L.qfn R T = some g) (E : Env) (i : Int)
    (hE : env_types E = []) : ∃ u, O.has_type R.program E u T = true ∧
      Has (L.sig R).kinds (CodeTy O R L) (.code g) u ∧
      VK (L.sig R).cmap (codesT O R.program cd) (.code g) u (.IntV i) (linkCT O cd R L) := by
  unfold Link.qfn at hg
  obtain ⟨hc, hg⟩ := Option.ite_none_right_eq_some.mp hg
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hfn, hT⟩, hq⟩, hty⟩, hd⟩ := hc
  replace hT := Inox.Lowered.tyEq_eq _ _ _ hT
  have harr : isArrow T = true := by cases T <;> simp [isArrow] at hfn ⊢
  obtain ⟨Ts, U, hgT, he, -⟩ := fnTyGraph_cg hg
  have hdT : erase (L.dTy R g) = erase T := by rw [Link.dTy, hgT, Option.getD_some, he]
  obtain ⟨u, hu, htc⟩ := codeOf_total (O := O) (P := R.program) (cd := cd) (fun on =>
    ⟨he ▸ (PerLink.app (O := O) (L := L) on _ _ hgT).2, dfltPer_of hO hTW⟩) hd i
  have hfp : FunPlain O R T u := ⟨harr, htc.1⟩
  have hht : ∀ E, O.has_type R.program (.Env [] E) u (erase T) = true := fun E => by
    split at hty
    · have on := PerLink.quant (O := O) (R := R) hty
      exact ((PerLink.res (L := L) on).told _ (he ▸ (PerLink.app (O := O) (L := L) on _ _ hgT).1)
        E u).2 htc
    · next hP => exact has_type_of_funPlain hO hTW (by simpa using hP) hty hfp E
  obtain ⟨ps, b, e, rfl⟩ := funPlain_closure hfp
  cases E with
  | Env tys vars =>
  simp only [env_types] at hE
  subst hE
  refine ⟨_, by simpa only [hT] using hht vars, .code (codeTy_of_typed hgT
    (funPlain_erase hfp rfl he) fun _ E => by rw [he]; exact hht E), ?_⟩
  have hct : (linkCT O cd R L).ct g i (.ClosureV ps b e) = true := by
    simp only [linkCT, decide_eq_true_eq, hdT]
    exact (codeOf_erase hdT.symm hu).imp (fun ⟨T', h, hc⟩ => ⟨T', h.trans hdT, hc⟩)
      fun h => ⟨hq, h⟩
  obtain ⟨_, hB, hb⟩ := codesAt_mk (C := codesT O R.program cd) (j := i) rfl ⟨T, hu⟩ hct
  exact vk_code_of hB hb

/-- Every integer stands for a function value of the types of `Link.ontoFn`. -/
theorem fnOnto_link {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {L : Link} [PerLink O R L] {cd : Ty → Value → Int} :
    FnOnto (L.sig R).cmap (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) (L.cgFn R)
      (L.ontoFn R) := by
  intro F g hg hf i
  obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.mp hf
  have h1 := (Option.filter_eq_some_iff.mp hg).1
  have h2 := hg'
  unfold Link.qfn at h2
  obtain ⟨-, h2⟩ := Option.ite_none_right_eq_some.mp h2
  rw [h1] at h2
  cases h2
  obtain ⟨u, -, ht, hu⟩ := qfn_code (cd := cd) hO hTW hg' (.Env [] []) i rfl
  cases ht with | code ht => exact ⟨u, ht, hu⟩

/-- The typing of the values of the types of `Link.sortTyped` has an answer in the program of the query. -/
theorem sortTyped_wf {O : Oracle} {R : InputRead} {r : TermSteps} {L L0 : Link} (hO : O.Sound)
    (hD : DataOk (dataOf r)) (hLrefs : L0.refinements R = L.refinements R) {T : Ty}
    (h : L.sortTyped R r T = true) (E : Env) (w : Value) :
    O.WF (.has_type (linkProgram R r L0) E w (lowTy L.τs L.μ T)) := by
  simp only [Link.sortTyped, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hok, hn⟩, hwd⟩, hfo⟩ := h
  have hpu : ProgPure (wfNames (L.refinements R) (dataOf r)) (dataOf r) (linkProgram R r L0) :=
    by unfold linkProgram; rw [hLrefs]; exact progPure_programWithR hwd
  exact has_type_wf_r hO hD (Bool.and_eq_true_iff.mp hwd).1 (progData_programWithR _ _ _ _ _) hpu
    (sizeOf w + 1) w (lowTy L.τs L.μ T) E (Nat.lt_succ_self _) hn (ek_frag (foData_of_foDataCheck hD hfo) hok)

/-- `GuardUp` of a parameter of a type of elements that `Link.guardElem` accepts. -/
theorem guardUp_elem {G : Graph} {O : Oracle} {R : InputRead} {r : TermSteps} {L L0 : Link} [PerLink O R L]
    {cd : Ty → Value → Int}
    (hO : O.Sound) (hTW : O.TypingWF R.program) (hTQ : O.TypingWF (linkProgram R r L0))
    (hD : DataOk (dataOf r))
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.μ = true)
    (hC : Ctors R.program (linkProgram R r L0) (L.sig R))
    (hrm : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kd = true)
    (hrmF : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kf = true)
    (hLrefs : L0.refinements R = L.refinements R) {up : Value → Value}
    (hU : UpOk G O R.program (linkProgram R r L0) (L.sig R) (codesT O R.program cd) (CodeTy O R L) up
      (lowM R r L) (linkCT O cd R L)) {T T' : Ty} {k : LK} {g : Id}
    (h : L.guardElem R r T = some (T', k)) (hcl : closedIn 100 [] T = true)
    {m : Mng} (hty : m.ty = L.symTy R T) (hct : m.ct = linkCT O cd R L)
    (hG : G g = some (typingGB m (dataOf r) O R.program (L.sig R).cmap
      (L.fnCodes O cd R (codesT O R.program cd) T) (.Env [] []) k T)) :
    GuardUp G O R.program (linkProgram R r L0) (L.sig R) (codesT O R.program cd) (CodeTy O R L)
      (linkCT O cd R L) (some g) T T' k := by
  have hgs : L.guardSort R r T = true := by
    unfold Link.guardElem at h
    split at h
    · obtain ⟨h, -⟩ := Option.ite_none_right_eq_some.mp h
      exact (Bool.and_eq_true_iff.mp h).1
    · split at h
      · obtain ⟨h, -⟩ := Option.ite_none_right_eq_some.mp h
        exact (Bool.and_eq_true_iff.mp h).1
      · cases h
  simp only [Link.guardSort, Bool.and_eq_true] at hgs
  obtain ⟨hst, hsy⟩ := hgs
  have hwf := sortTyped_wf (L0 := L0) hO hD hLrefs hst
  simp only [Link.sortTyped, Bool.and_eq_true] at hst
  obtain ⟨⟨⟨hok, hn⟩, hwd⟩, hfo⟩ := hst
  have hsd := (Bool.and_eq_true_iff.mp hwd).1
  obtain ⟨A, hA, he⟩ := (Option.any_eq_true _ _).mp hsy
  obtain rfl := Inox.Lowered.tyEq_eq _ _ _ he
  have hF := foData_of_foDataCheck hD hfo
  have hPD : ProgData (dataOf r) (linkProgram R r L0) := progData_programWithR _ _ _ _ _
  unfold Link.guardElem at h
  split at h
  · next k0 hk =>
    obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.mp h
    cases h
    exact guardUp_ek hO hTW hTQ hD hF hPD (fnCodes_le T).rep.symm codesT_plain
      (fun _ _ _ he _ _ ht => linkInsts_wit.ofTy hO hTW (fun _ hs => (witData_spec hs).2) he ht)
      (linkInsts_wit.dataOnto hO hTQ hC.ctorInj hrm hU codesT_plain fun _ => trivial) linkInsts_wit.name_nil foA_spec hC.eqKinds linkInsts_wit.elK hC.ctorInj
      (fun _ _ _ he => dataHas_link hC.ctorInj hdm _ _ _ (linkInsts_wit.ds he))
      hsd hk hok (Bool.and_eq_true_iff.mp hc).2 hn hwf hcl (hty.trans hA) hG
  · split at h
    · next k0 hk =>
      obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.mp h
      cases h
      have hfn := fnOnto_link (L := L) (cd := cd) hO hTW
      exact guardUp_fn hO hTW hTQ hD hF hPD hfn
        (dataOnto_kf hO hTQ codesT_plain (fun _ => trivial) hC.ctorInj hrmF hfn (fnK_spec (gk_spec hk).2.2.1).1 hU)
        (fun _ _ h => (ontoKf_spec h).2.1) hC.ctorInj
        hsd hk (fun ht => gk_has hO hTW hk ht) hok
        (Bool.and_eq_true_iff.mp hc).2 hn hwf hcl (hty.trans hA) hct hG
    · cases h

/-- `GuardUp` of a parameter of a type that needs no guard (`Link.freeElem`). -/
theorem guardUp_free_link {G : Graph} {O : Oracle} {R : InputRead} {r : TermSteps} {L L0 : Link}
    [PerLink O R L]
    {cd : Ty → Value → Int}
    (hO : O.Sound) (hTW : O.TypingWF R.program) (hTQ : O.TypingWF (linkProgram R r L0))
    (hD : DataOk (dataOf r)) (hC : Ctors R.program (linkProgram R r L0) (L.sig R))
    (hrmF : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kf = true)
    (hLrefs : L0.refinements R = L.refinements R) {up : Value → Value}
    (hU : UpOk G O R.program (linkProgram R r L0) (L.sig R) (codesT O R.program cd) (CodeTy O R L) up
      (lowM R r L) (linkCT O cd R L)) {T T' : Ty} {k : LK} (h : L.freeElem R r T = some (T', k)) :
    GuardUp G O R.program (linkProgram R r L0) (L.sig R) (codesT O R.program cd) (CodeTy O R L)
      (linkCT O cd R L) none T T' k := by
  have h' := h
  unfold Link.freeElem at h'
  obtain ⟨hc, h'⟩ := Option.ite_none_right_eq_some.mp h'
  obtain ⟨k0, hk, -⟩ := Option.map_eq_some_iff.mp h'
  simp only [Bool.and_eq_true] at hc
  have hfn := fnOnto_link (L := L) (cd := cd) hO hTW
  exact guardUp_free hO hTW hTQ codesT_plain hfn (dataOnto_kf hO hTQ codesT_plain (fun _ => trivial) hC.ctorInj hrmF hfn (fnK_spec hk).1 hU)
    hC.ctorInj (fun _ _ => codeTy_clo) (fun F g v hg hc => by rw [cgFn_dTy hg]; exact codeTy_tcv hc) h
    (sortTyped_wf hO hD hLrefs hc.1.2)

/-- The parameters of the quantifiers that `lowerForallG` lowers are of `GuardUp`: where the graph
answers a typing symbol by `typingGS`, a value `w` of the sort of the parameter at which it is
`true` has the SMT value of a lowering of a value of the type of the parameter, and is that
lowering, as the values of the sort are given by their SMT values (`trV_inj_plain`). -/
theorem guardUp_link {G : Graph} {O : Oracle} {R : InputRead} {r : TermSteps} {L L0 : Link} [PerLink O R L]
    {cd : Ty → Value → Int} {Cd : Vals} {CT : DCodes}
    (hO : O.Sound) (hTW : O.TypingWF R.program) (hTQ : O.TypingWF (linkProgram R r L0))
    (hD : DataOk (dataOf r))
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.μ = true)
    (hC : Ctors R.program (linkProgram R r L0) (L.sig R))
    (hrm : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kd = true)
    (hrmF : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kf = true)
    (hLrefs : L0.refinements R = L.refinements R)
    (hTys : ∀ g g0 k T, L.tys.find? (·.1 == g) = some (g0, k, T) →
      G g = some (typingGB (L.mngC O cd R g) (dataOf r) O R.program (L.sig R).cmap
        (L.fnCodes O cd R (codesT O R.program cd) T) (.Env [] []) k T))
    (hTc : ∀ t ∈ L.tys, tysCheck R r L t = true)
    {up : Value → Value}
    (hU : UpOk G O R.program (linkProgram R r L0) (L.sig R) (codesT O R.program cd) Cd up (lowM R r L) CT)
    (hWF : ∀ s Ts s', (s, Ts, s') ∈ lowM R r L → ∀ E v,
      O.WF (.has_type (linkProgram R r L0) E v (.ADTType s' [])))
    (hWW : ∀ a c s', (L.sig R).wraps a = some (c, s') → ∀ E v,
      O.WF (.has_type (linkProgram R r L0) E v (.ADTType s' [])))
    (hCd : Cd = CodeTy O R L) (hCT : CT = linkCT O cd R L) {γ : List (Id × Id)} :
    ∀ x T p k g, guardedParam (L.sig R) (lowM R r L) L.tys (L.guardElem R r) (L.freeElem R r) γ x T = some (p, k, g) →
      ∃ T', p = .Param x T' ∧
        GuardUp G O R.program (linkProgram R r L0) (L.sig R) (codesT O R.program cd) Cd CT g T T' k := by
  intro x T p k g h
  simp only [guardedParam] at h
  split at h
  case h_1 y g0 T' k0 hγ he =>
    -- a parameter of a type of elements
    split at h
    case isFalse => cases h
    case isTrue hcl =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hq := List.find?_some hγ
    simp only [Bool.and_eq_true] at hq
    have hg := hq.2
    unfold elemGuard at hg
    rw [he] at hg
    split at hg
    case h_2 => cases hg
    case h_1 g1 k1 T1 _ k2 hf he' =>
    cases he'
    simp only [Bool.and_eq_true] at hg
    cases Inox.Lowered.tyEq_eq _ _ _ hg.2
    cases LK.eqB_eq _ _ hg.1
    subst hCd hCT
    exact ⟨_, rfl, guardUp_elem hO hTW hTQ hD hdm hC hrm hrmF hLrefs hU he hcl
      (by simp only [Link.mngC, Link.mng, hf, Option.bind_some]) rfl (hTys _ _ _ _ hf)⟩
  split at h
  case h_2 =>
    -- a parameter without a guard
    obtain ⟨⟨p0, k0⟩, hd, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rcases Option.or_eq_some_iff.mp hd with hd | ⟨-, hd⟩
    case inr =>
      obtain ⟨⟨T', k1⟩, hf, he⟩ := Option.map_eq_some_iff.mp hd
      cases he
      subst hCd hCT
      exact ⟨T', rfl, guardUp_free_link hO hTW hTQ hD hC hrmF hLrefs hU hf⟩
    obtain ⟨T', rfl, hk⟩ : ∃ T', p0 = .Param x T' ∧
        (leafTy T = some (T', k0) ∨
          (∃ s Ts s', T = .ADTType s Ts ∧ T' = .ADTType s' [] ∧
            k0 = .data ((L.sig R).instOf s (erase_all Ts)) ∧ (s, Ts, s') ∈ lowM R r L) ∨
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
    exact ⟨true, rfl, fun _ E hE => ((hp E' hE w).2 hw).imp fun u h =>
      ⟨hTW.not_false (q := .has_type R.program E u T) h.1, h.2.1, h.2.2, fun _ => h.1⟩⟩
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
    obtain ⟨v', htr, k2, hlk, v, ht0, hvk⟩ :=
      typingGB_true_or (congrArg (fun b => Result.Ok (Value.BoolV b)) hb)
    cases like_eq hnf hlk
    obtain ⟨⟨T1, hT1, hp⟩, ps, b, e, rfl⟩ := open_fn_clo hO hTW hfn ht0
    obtain ⟨j', B, rfl, hj, hB⟩ := vk_plain_clo (lowOk_of_plain hpl) hvk
    obtain ⟨B', hj', hB'⟩ := (fnCodes_le T).le _ _ _ hj hB
    obtain rfl : j' = j := by simpa only [trV, Smtm.SmtValue.Numeral.injEq] using htr
    cases E with
    | Env tys vars =>
    simp only [env_types] at hE
    subst hE
    have ht' : ¬O.DetC QEquiv.SQ (.has_type R.program (.Env [] vars) (.ClosureV ps b e) T)
        false := fun hf =>
      (ht0.elim (fun h => hTW.not_false
          (q := .has_type R.program (.Env [] []) (.ClosureV ps b e) T) h)
        fun h => h.2.2) (hf.inv hTW.rhs_sq (Inox.QEquiv.sq_equivalence.symm
          (sq_has_type_closed (P := R.program) (v := .ClosureV ps b e) (tys := []) (E := [])
            (E' := vars) hcl)))
    refine ⟨_, ht', ?_⟩
    cases hgf : (L.sig R).gfn T with
    | none => exact ⟨.any _, vk_any.mpr (.code hj' hB'), fun h => by rw [hfn] at h; cases h⟩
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
    exact ⟨.code (codeTy_of_typed hgT (funPlain_erase hp rfl (he.trans hT1.symm))
      fun hlo E => by
        rw [he]
        exact ht0.elim (fun h => has_type_erase_isFn hO hTW hfn (fnOk_spec (by simpa using hTot)
          ((loose_erase he).symm.trans hlo)) h E)
          fun h => has_type_erase_env hTW h.2.1),
      vk_code_of hj2 hb2, fun h => by rw [hfn] at h; cases h⟩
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
  exact tysCheck_tup (hTc _ (List.mem_of_find?_eq_some hf)) hg.1.2 hs

/-- The lowerings of a value of a type of tuples, from those of the values of the types of its
components. -/
theorem lowers_tup {O : Oracle} (hO : O.Sound) {P PW : Program} (hTW : O.TypingWF PW) {D : List Data}
    {M : List (Ty × Id)} {K : CMap} {C : Codes}
    (hf : ∀ T A, fieldTyOk M T A = true → ∀ E v, O.has_type P (.Env [] E) v T = true →
      ∃ w, HasV D w A ∧ VR K C v w)
    (hc : ∀ T, isFnTy T = true → ∀ E v, O.has_type P (.Env [] E) v T = true →
      ∃ w, HasV D w .IntegerType ∧ VR K C v w) :
    ∀ (n : Nat) (T A : Ty), sizeOf T < n → tupTyOk D M T A = true → ∀ E v,
      O.has_type P (.Env [] E) v T = true → ∃ w, HasV D w A ∧ VR K C v w
  | 0, _, _, h, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, T, A, hn, h, E, v, ht => by
    obtain ⟨Ts, As, rfl, rfl, hts, hfind⟩ := tupTyOk_tup h
    obtain ⟨vs, rfl, hvs⟩ := (has_type_tuple hO hTW).mp ht
    have key : ∀ {vs : List Value} {Ts As : List Ty}, (∀ T ∈ Ts, sizeOf T < n) →
        tupTysOk D M Ts As = true →
        List.Forall₂ (fun v t => O.has_type P (.Env [] E) v t = true) vs Ts →
        ∃ ws, HasVs D ws As ∧ VRs K C vs ws := by
      intro vs Ts
      induction Ts generalizing vs with
      | nil =>
        intro As _ h hv
        cases As with
        | nil => cases hv; exact ⟨[], trivial, .nil⟩
        | cons => simp [tupTysOk] at h
      | cons T Ts ih =>
        intro As hs h hv
        cases As with
        | nil => simp [tupTysOk] at h
        | cons A As =>
          simp only [tupTysOk, Bool.and_eq_true, Bool.or_eq_true] at h
          cases hv with
          | cons hv hvs =>
          obtain ⟨ws, h1, h2⟩ := ih (fun T hT => hs T (List.mem_cons_of_mem _ hT)) h.2 hvs
          obtain ⟨w, h3, h4⟩ : ∃ w, HasV D w A ∧ VR K C _ w := by
            rcases h.1 with (h | h) | ⟨h, hA⟩
            · exact hf _ _ h E _ hv
            · exact lowers_tup hO hTW hf hc n _ _ (hs _ List.mem_cons_self) h E _ hv
            · have hT : isFnTy T = true := by cases T <;> simp [isArrow] at h <;> rfl
              cases A <;> simp at hA
              exact hc _ hT E _ hv
          exact ⟨w :: ws, ⟨h3, h1⟩, .cons h4 h2⟩
    obtain ⟨ws, h1, h2⟩ := key (fun T hT => by
      have := List.sizeOf_lt_of_mem hT
      simp only [Ty.TupleType.sizeOf_spec] at hn
      omega) hts hvs
    refine ⟨.TupleV ws, ?_, .tuple h2⟩
    simp only [HasV, FragTy]
    exact ⟨⟨hasVs_fragTys h1, hfind⟩, h1⟩

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
/-- A lowering of a value of a type of primitive values is of the kinds of its values. -/
theorem primKindTy_vk {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {K : CMap}
    {C : Codes} {CT : DCodes} {k : LK} {v w : Value} : ∀ {T : Ty}, primKindTy k T = true →
    ∀ {E : Env}, O.has_type P E v T = true → VR K C v w → VK K C k v w CT := by
  intro T hk
  fun_induction primKindTy k T
  case case1 ih =>
    intro E ht hr
    exact ih hk ((has_type_ref hO hTW).mp ht).1 hr
  all_goals
    intro E ht hr
    first
      | exact absurd hk Bool.false_ne_true
      | (rw [(hTW.so hO).has_type] at ht <;> try twf
         cases v <;> simp at ht <;> cases hr <;> cases k <;> simp_all [VK, IsPrim] <;> first
           | exact ht
           | exact Inox.Lowered.valid_chars_mem ht
           | exact ⟨by omega, ht.2.1, by rw [← pow2_eq (by omega), ← ht.1.2]; exact ht.2.2⟩)

/-- A lowering of a value of a type of `dataKindTy` is one at the kind. -/
theorem dataKindTy_vk {O : Oracle} (hO : O.Sound) {R : InputRead} {L : Link}
    (hTW : O.TypingWF R.program) {C : Codes} (hrp : C.Plain) {CT : DCodes} {k : LK} {v w : Value} :
    ∀ {T : Ty}, dataKindTy (L.plainInst R) (L.sig R).instOf k T = true → ∀ {E : Env},
      O.has_type R.program E v T = true →
      VR (L.sig R).cmap C v w → VK (L.sig R).cmap C k v w CT
  | .RefinementType _ T _, h, _, ht, hr => by
    rw [dataKindTy] at h
    exact dataKindTy_vk hO hTW hrp h ((has_type_ref hO hTW).mp ht).1 hr
  | .ADTType s Us, h, _, ht, hr => by
    simp only [dataKindTy, Link.plainInst, Bool.and_eq_true] at h
    obtain ⟨⟨hk, hd, hri⟩, hcl⟩ := h
    split at hk
    · simp only [beq_iff_eq] at hk
      subst hk
      exact vk_of_vr_df hrp (Cd := { code := fun _ _ => False }) (sig_plain L R)
        (fun _ _ h => h.elim) hri hr (dsorts_has hO hTW (fun _ _ _ _ _ _ _ => trivial) hd hcl ht)
        (.noClo (dsorts_noCloT hO hTW hd hcl ht))
    · cases hk
  | .IntegerType, h, _, _, _ | .BooleanType, h, _, _, _ | .RealType, h, _, _, _
  | .StringType, h, _, _, _ | .BVType _ _, h, _, _, _ | .UnitType, h, _, _, _ | .CharType, h, _, _, _
  | .FPType _ _, h, _, _, _ | .RoundingModeType, h, _, _, _ | .TypeParameter _, h, _, _, _
  | .BagType _, h, _, _, _ | .MapType _ _, h, _, _, _ | .FunctionType _ _, h, _, _, _
  | .TupleType _, h, _, _, _ | .SetType _, h, _, _, _ | .PropType, h, _, _, _ | .PiType _ _, h, _, _, _
  | .SigmaType _ _, h, _, _, _ => by simp [dataKindTy] at h

/-- The values of the types that `Link.upTy` accepts have lowerings of the type of the query, of the SMT
values of those at the kinds of their typing symbols. -/
theorem upTy_ok {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {cd : Ty → Value → Int} {r : TermSteps} {L : Link} {Rf : List Refinement} {I : Id → Option Id}
    {CT : DCodes} (hD : DataOk (dataOf r)) (hKD : InstApart (L.sig R).ctors (dataOf r))
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.μ = true)
    (hRC : RefCtors R.funs R.ctors R.sorts (L.sig R).ctors (dataOf r) Rf I L.μ) :
    Inox.TypedTerms.UpOk (dataOf r) O R.program (L.sig R).cmap (codesT O R.program cd) CT
      (L.upTy R) := by
  intro T k' k A h bs v v' ht hr w hw hvw
  simp only [Link.upTy, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨hp, ⟨hf, hk⟩ | ⟨⟨hfn, hA⟩, hk⟩⟩ := h
  all_goals replace hp := lowOk_of_plain hp
  · have hvh := lower_vhL (K := (L.sig R).cmap) (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hdm hRC
      (codesT_all (O := O) (P := R.program) cd) (ownReps_plain codesT_plain) (sizeOf v + 1) v (by omega)
      (sizeOf (env_types (Env.Env [] bs)) + sizeOf T + 1) T A (.Env [] bs) (by omega) ht
      (by rw [show env_types (Env.Env [] bs) = [] from rfl, resolve_nil hO]; exact hf)
    have hl := lowerT_low R.ctors R.sorts (allCd O R.program cd) (L.sig R).ctors T v
    obtain ⟨u, hu, htr⟩ := vk_low (K := (L.sig R).cmap) hD hKD (sig_low L R)
      hp hr (hvh _ hl).1
      hl (hvh _ hl).2 hw hvw
    obtain ⟨h1, h2⟩ := hvh u hu
    have key : ∀ CT, VK (L.sig R).cmap (codesT O R.program cd) k v u CT := fun CT => by
      rcases hk with (hk | hk) | hk
      · cases k <;> simp at hk
        exact vk_any_of_vr h1
      · exact primKindTy_vk hO hTW hk ht h1
      · exact dataKindTy_vk hO hTW codesT_plain hk ht h1
    exact ⟨u, htr, h2, key _, key _⟩
  · obtain ⟨-, ps, b, e, rfl⟩ := has_type_fn_clo hO hTW hfn ht
    obtain ⟨j, B, rfl, hB, hb⟩ := vk_plain_clo hp hr
    cases k <;> simp at hk
    obtain rfl := tyBeq_eq _ _ hA
    exact ⟨_, rfl, by simp [HasV], vk_any_of_vr (.code hB hb), vk_any_of_vr (.code hB hb)⟩

/-- The values of the types that `Link.lowTy` accepts have lowerings of the kind and the type. -/
theorem lowTy_ok {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {cd : Ty → Value → Int} {r : TermSteps} {L : Link} {K : CMap} {Rf : List Refinement}
    {I : Id → Option Id}
    (hdm : dataMapOk R.ctors R.sorts K (dataOf r) L.μ = true)
    (hRC : RefCtors R.funs R.ctors R.sorts K (dataOf r) Rf I L.μ) :
    Inox.TypedTerms.LowOk (dataOf r) O R.program K (codesT O R.program cd) (linkCT O cd R L)
      (L.lowTy R (dataOf r)) := by
  have hf : ∀ T A, fieldTyOk L.μ T A = true → ∀ E v, O.has_type R.program (.Env [] E) v T = true →
      ∃ w, HasV (dataOf r) w A ∧ VR K (codesT O R.program cd) v w := by
    intro T A h E v ht
    have hvh := lower_vhL (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hdm hRC
      (codesT_all (O := O) (P := R.program) cd) (ownReps_plain codesT_plain) (sizeOf v + 1) v (by omega)
      (sizeOf (env_types (Env.Env [] E)) + sizeOf T + 1) T A (.Env [] E) (by omega) ht
      (by rw [show env_types (Env.Env [] E) = [] from rfl, resolve_nil hO]; exact h)
    obtain ⟨h1, h2⟩ := hvh _ (lowerT_low R.ctors R.sorts (allCd O R.program cd) K T v)
    exact ⟨_, h2, h1⟩
  have hc : ∀ T, isFnTy T = true → ∀ E v, O.has_type R.program (.Env [] E) v T = true →
      HasV (dataOf r) (.IntV (cd T v)) .IntegerType ∧
        VR K (codesT O R.program cd) v (.IntV (cd T v)) := by
    intro T h E v ht
    obtain ⟨-, ps, b, e, rfl⟩ := has_type_fn_clo hO hTW h ht
    obtain ⟨B, hB, hb⟩ := codesT_code (O := O) (P := R.program) cd T (.ClosureV ps b e)
    exact ⟨by simp [HasV], .code hB hb⟩
  intro T k A h E v ht
  unfold Link.lowTy at h
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h with ⟨h, hk⟩ | ⟨⟨hfn, hA⟩, hk⟩
  · obtain ⟨w, h1, h2⟩ : ∃ w, HasV (dataOf r) w A ∧ VR K (codesT O R.program cd) v w := by
      rcases h with h | h
      · exact hf T A h E v ht
      · exact lowers_tup hO hTW hf (fun T h E v ht => ⟨_, hc T h E v ht⟩) _ T A
          (Nat.lt_succ_self _) h E v ht
    refine ⟨w, h1, ?_⟩
    rw [Bool.or_eq_true] at hk
    rcases hk with hk | hk
    · cases k <;> simp at hk
      exact ⟨vk_any_of_vr h2, vk_any_of_vr h2⟩
    · exact ⟨primKindTy_vk hO hTW hk ht h2, primKindTy_vk hO hTW hk ht h2⟩
  · cases tyBeq_eq _ _ hA
    obtain ⟨h1, h2⟩ := hc T hfn E v ht
    refine ⟨_, h1, ?_⟩
    split at hk
    · exact ⟨vk_any_of_vr h2, vk_any_of_vr h2⟩
    · obtain ⟨-, ps, b, e, rfl⟩ := has_type_fn_clo hO hTW hfn ht
      obtain ⟨B, hB, hb⟩ := codesT_code (O := O) (P := R.program) cd T (.ClosureV ps b e)
      exact ⟨vk_code_of (codesAt_some hB) ⟨hb, rfl⟩,
        vk_code_of (codesAt_some hB) ⟨hb, linkCT_ct (Inox.Lowered.tyEq_eq _ _ _ hk) _⟩⟩
    · cases hk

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
      (invLowFn R r L0)) (hI : Inox.Lowered.CapInj (L0.sig R)) : LinkTyped O R r L0 := by
  unfold linkCheckAt linkCheckWith qArms at hlink
  rw [← hLp0, ← hFb0] at hlink
  simp only [Bool.and_eq_true, List.all_eq_true] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hκ⟩, -⟩, -⟩, hdm⟩, ⟨hrm, hrmF⟩⟩, -⟩, -⟩,
    -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, ⟨-, -⟩⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hlink
  have hTQm : O.TypingWF (programWithR (dataOf r) (L.refinements R) r.equations
      (freeDefs (freeSigs r) (freeBodies R r L0))) := by
    rw [← hLrefs]; exact hTQ
  have hKD : InstApart (L.sig R).ctors (dataOf r) := instApart_link
    (fun p hp q hq => Bool.and_eq_true_iff.mpr (hκ p hp q hq))
  rw [← hLc] at hdm hRC hIL hKD
  refine ⟨?_, lowTy_ok (K := (L0.sig R).cmap) hO hTW (hLμ ▸ hdm) (hLμ ▸ hRC),
    upTy_ok hO hTW hDo hKD (hLμ ▸ hdm) (hLμ ▸ hRC), hI⟩
  intro Tin T v v' w CT hf ht hr hw hwT
  have h := typed_lower_vk (K := (L0.sig R).cmap) (sig_low L0 R) hDo hKD
    (fieldTyOk_plain hf) hO hTW hTQm hdm hRC hIL (hLμ ▸ hf) ht hr w hw hwT
  rw [← hLrefs] at h
  exact h

end GuardTyping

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

theorem Link.answers_of_own {L : Link} {g : Id} (h : L.own g = true) : L.answers g = true := by
  simp only [Link.answers, h, Bool.or_true]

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
theorem has_capKind {E : Id → Bool} {Cd : Vals} (hCd : HasData R.ctors R.sorts Cd) :
    ∀ {T : Ty} {v : Value}, OfTy R.ctors R.sorts T v →
      eqKind E (valK L.τ (L.ds R) T) = true → L.capData R T = true →
      Has (L.sig R).kinds Cd (valK L.τ (L.ds R) T) v
  | _, _, .int _, _, _ => .int _
  | _, _, .bool _, _, _ => .bool _
  | _, _, .real h, _, _ => by obtain ⟨q, rfl, rfl⟩ := h; exact .real (rat_canon q)
  | _, _, .str h, _, _ => .str h
  | _, _, .adt hc hs hl hvs he, _, hd => by
    simp only [Link.capData, Bool.and_eq_true] at hd
    exact has_dataKind hd.1 hd.2 hCd (.adt hc hs hl hvs he)
  | _, _, .refine hv, hk, hd => by
    rw [valK] at hk ⊢
    exact has_capKind hCd hv hk (by simpa only [Link.capData] using hd)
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

/-- `Link.fk` gives no kind to a type whose equality the lowering keeps. -/
theorem fk_none_of_eqKind {E : Id → Bool} {T : Ty} (hk : eqKind E (valK L.τ (L.ds R) T) = true)
    (hd : L.capData R T = true) : L.fk R T = none := by
  cases T with
  | ADTType s Us =>
    rcases hf : L.fk R (.ADTType s Us) with _ | k
    · rfl
    · simp only [Link.capData, Bool.and_eq_true] at hd
      simpa [fk_rich hf] using dataKind_notRich hd.1
  | SetType A => rw [eqKind_set] at hk; cases hk
  | MapType A B => rw [eqKind_map] at hk; cases hk
  | TupleType Ts => exact absurd rfl ((eqKind_ty (L := L) (R := R) hk hd "").2.2.1 Ts)
  | _ => exact fk_none rfl

theorem eqKind_plain {E : Id → Bool} {k : LK} (h : eqKind E k = true) : k.plain = true := by
  cases k <;> first | rfl | cases h

/-- A type whose equality the lowering keeps has no function values, sets or maps in it, so that its
values are of the kind of `valK` as arguments, too. -/
theorem argK_of_eqKind {E : Id → Bool} {τ : List (Id × Id)} {ds : Insts} {cg : List (Ty × Id)} :
    ∀ {T : Ty}, eqKind E (valK τ ds T) = true → argK τ ds cg T = valK τ ds T
  | .RefinementType _ T _, h => by
    simp only [valK] at h; simp only [argK, valK]; exact argK_of_eqKind h
  | .SetType _, h => by rw [eqKind_set] at h; cases h
  | .MapType _ _, h => by rw [eqKind_map] at h; cases h
  | .FunctionType _ _, h | .PiType _ _, h | .TupleType _, h => by simp [valK, eqKind] at h
  | .IntegerType, _ | .BooleanType, _ | .RealType, _ | .ADTType _ _, _ | .StringType, _
  | .TypeParameter _, _ | .BagType _, _ | .PropType, _ | .SigmaType _ _, _
  | .BVType _ _, _ | .UnitType, _ | .CharType, _ | .FPType _ _, _ | .RoundingModeType, _ => rfl

theorem argK_kept {τ : List (Id × Id)} {ds : Insts} {cg : List (Ty × Id)} {T : Ty}
    (h : keptTy T = true) : argK τ ds cg T = primK T := by
  rw [← valK_kept (τ := τ) (ds := ds) h]
  cases T <;> first | rfl | simp [keptTy] at h

/-- A tuple of values of `keptTy` is of the kind of its type, and is lowered to itself. -/
theorem kept_tuple {K : CMap} {C : Codes} {Cd : Vals} {CT : DCodes}
    {τ : List (Id × Id)} {ds : Insts} {cg : List (Ty × Id)} {vs : List Value} {Ts : List Ty}
    (hT : Ts.all keptTy = true) (h : List.Forall₂ WitV.WitV0 vs Ts) :
    Has K.kinds Cd (argK τ ds cg (.TupleType Ts)) (.TupleV vs) ∧
      VK K C (argK τ ds cg (.TupleType Ts)) (.TupleV vs) (.TupleV vs) CT := by
  simp only [argK, VK]
  induction h with
  | nil => exact ⟨.tupleNil, by simp only [argKs, VKs]⟩
  | @cons v T vs Ts hv _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hT
    obtain ⟨h1, h2⟩ := ih hT.2
    simp only [argKs, argK_kept hT.1, VKs]
    have hh : Has K.kinds Cd (primK T) v := kept_has hv
    exact ⟨.tupleCons hh h1, vk_primLike (primK_primLike T) hh, h2⟩

/-- A value of a datatype of a variable that a lambda captures is lowered at the kind of the datatype
to what it is up to the names of the constructors: it has no function values in it. -/
theorem vk_capData {Cd : Vals} (hCd : ∀ g v, Cd g v → ∃ ps b e, v = .ClosureV ps b e)
    {T : Ty} {v v' : Value} {C : Codes} {CT : DCodes} (hrp : C.Plain) (hd : L.capData R T = true)
    (hh : Has (L.sig R).kinds Cd (valK L.τ (L.ds R) T) v) (h : VR (L.sig R).cmap C v v') :
    ∀ s, valK L.τ (L.ds R) T = .data s → VK (L.sig R).cmap C (.data s) v v' CT := by
  intro s hs
  rw [hs] at hh
  exact vk_of_vr_df hrp (sig_plain L R) hCd (dataKind_notRich (capData_kind hd hs)) h hh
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
theorem vk_cap {E : Id → Bool} {Cd : Vals} {T : Ty} {v v' : Value}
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

/-- Whether the rules about lambdas know that the query passes, for the variable `q.1` that the lambda
`c` of the link captures, the lowering of a value of its type by `q.2`: `q.1` is a function value (a
variable of the input, or one that `capG` reads as one, as a witness of a quantifier), a
variable of the input that is lowered to `q.2` at the kind of its values, or of a type whose equality
the lowering keeps, or a witness of tuples of such values. -/
def Link.capOk (L : Link) (R : InputRead) (c : Id) (q : Id × Id) : Bool :=
  match L.ψ.lookup q.1 with
  | some _ => true
  | none => (L.capG R c q.1).isSome ||
    (eqKind (L.sig R).injSorts (valK L.τ (L.ds R) (L.ltTy c q.1)) &&
      L.capData R (L.ltTy c q.1) ||
    match L.pre q.2 with
      | none => match L.ltTy c q.1 with
        | .TupleType Ts => Ts.all keptTy
        | _ => false
      | some _ => match L.ctx R q.1 with
        | some (a, k) =>
          match Inox.Lowered.capAt a k (argK L.τ (L.ds R) (L.cg R) (L.ltTy c q.1)) with
          | some (.Variable y) => y == q.2
          | _ => false
        | none => false)

/-- The code of the closures of the lambda of `ps` and `b` of the link, which `h` applies, whose
captured variables `xs` the query passes as `ws`. -/
noncomputable def Link.lcCode (O : Oracle) (cd : Ty → Value → Int) (R : InputRead) (L : Link) (c : Id) (ps : List Param)
    (b : Expr) (h : Id) (xs : List Id) (ws : List Value) : Int :=
  cd (L.dTy R h) (.ClosureV ps b (.Env []
    (capEnv ps b xs (decArgs (xs.map (L.dec O cd R c)) ws))))

/-- The value `v` of a variable of the query that witnesses a parameter of the type `T`, and what the
query has for it. -/
def AwOk (O : Oracle) (cd : Ty → Value → Int) (R : InputRead) (L : Link) (C : Codes) (CT : DCodes)
    (T : Ty) (v : Value) : Prop :=
  AWitV O R.program (L.wits R).ek v T ∧
    ((L.wits R).ek T = none →
      VK (L.sig R).cmap C .any v (lowerT R.ctors R.sorts cd (L.sig R).ctors T v) CT ∧
        (VR (L.sig R).cmap C v (lowerT R.ctors R.sorts cd (L.sig R).ctors T v) ∨
          ∃ U k, CollV v U k)) ∧
    ∀ k, (L.wits R).ek T = some k → OfTy R.ctors R.sorts T v ∧
      VK (L.sig R).cmap C k v (witLow cd R L T v) CT

/-- The values of the witnesses of the parameters of quantifiers, of the types that the check of the
link gives the variables of the query that witness them, are lowered as the query has them, and
only those of primitive types, tuples or function values may have no value. -/
theorem aw_values {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {L : Link} {C : Codes} {CT : DCodes} {AW : List (Id × Value)} {D : List Data}
    {Rf : List Refinement} {I : Id → Option Id} {V : List (Id × Ty)}
    (hM : dataMapOk R.ctors R.sorts (L.sig R).ctors D L.μ = true)
    (hRC : RefCtors R.funs R.ctors R.sorts (L.sig R).ctors D Rf I L.μ)
    (hC : ∀ T v, ∃ B, C (cd T v) = some B ∧ B v) (hrep : OwnReps R.ctors L.μ C)
    (hw : ∀ p ∈ V, ∀ T', (L.wkeys R).lookup p.1 = some T' →
      witTyOk D R L p.1 T' p.2 = true)
    (hEl : ∀ T k v, (L.wits R).ek T = some k → OfTy R.ctors R.sorts T v →
      VK (L.sig R).cmap C k v (witLow cd R L T v) CT)
    (hnd : ((L.wkeys R).map Prod.fst).Nodup)
    (hAWty : ∀ p ∈ AW, ∃ T, (p.1, T) ∈ L.wkeys R ∧ AWitV O R.program (L.wits R).ek p.2 T)
    (hAWadt : ∀ y, adtWitOk R L y = true → ∃ v, (y, v) ∈ AW) :
    (∀ y T v, AW.lookup y = some v → (L.wkeys R).lookup y = some T → y ∈ V.map Prod.fst →
      AwOk O cd R L C CT T v) ∧
    ∀ y T, AW.lookup y = none → (L.wkeys R).lookup y = some T → y ∈ V.map Prod.fst →
      keptTy T = true ∨ (∃ Ts, T = .TupleType Ts) ∨ ∃ k, witFnKind (L.wits R) T = some k := by
  refine ⟨fun y T v hA hT hy => ?_, fun y T hA hT hy => ?_⟩
  · obtain ⟨T1, hT1, hwv⟩ := hAWty _ (Inox.Lowered.mem_of_lookup hA)
    have hTT := lookup_nodup hnd hT1
    simp only at hTT hwv
    rw [hT] at hTT
    cases hTT
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    refine ⟨hwv, fun hek => ?_, fun k hek => ?_⟩
    · rcases witTyOk_cases (hw p hp _ hT) with ⟨-, hc⟩ | ⟨k, hk, -⟩
      · have hv := (awit_vh (K := (L.sig R).cmap) (CT := CT) hO hTW hM hRC hC hrep hwv hek hc
          (lowerT_low R.ctors R.sorts _ _ T v)).1
        exact ⟨hv.elim vk_any_of_vr And.left, hv.imp_right And.right⟩
      · rw [hek] at hk; cases hk
    · obtain ⟨vars, ht⟩ := awit_el hO hTW hek hwv
      have hof := witEl_ofTy hO hTW hek ht
      exact ⟨hof, hEl _ _ _ hek hof⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    rcases witTyOk_cases (hw p hp _ hT) with ⟨-, hc⟩ | ⟨_, -, -, -, hok⟩
    rotate_right
    · obtain ⟨v, hv⟩ := hAWadt _ hok
      obtain ⟨b, hb, -⟩ := lookup_of_mem hv
      rw [hA] at hb
      cases hb
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with (((hc | ⟨-, hok⟩) | hc) | hc) | ⟨-, hok⟩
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
    · obtain ⟨v, hv⟩ := hAWadt _ hok
      obtain ⟨b, hb, -⟩ := lookup_of_mem hv
      rw [hA] at hb
      cases hb

/-- The value of the variable of the query of a variable of the input that a lambda captures, of a
kind whose equality the lowering keeps, is the lowering of the value of that of the input. -/
theorem laVal_pre_vr {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {G : Graph}
    {Pq : Program} {C : Codes} {Cd : Vals} {CT : DCodes} {bs bs' : List Binding}
    {AW AWg AW' : List (Id × Value)} {WD : Id → Option Bool} {sk : Id → Int} {B0 : Int}
    (hl' : ∀ y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst,
      lookup_var bs' y = .Ok (queryVal O cd R r L bs AW AWg WD sk y))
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
    simp only [Link.ctx, hy, hTk, hf, hsm, fk_none_of_eqKind hek hcd, hwr, Bool.false_eq_true, ite_false]
    rw [← hv1]
  obtain ⟨hpy, hym⟩ := hρ _ _ _ hctx
  obtain ⟨w', hw', -, v', hvk, hev⟩ := hEnv _ _ _ hctx
  simp only [env_vars] at hw'
  rw [hw] at hw'; cases hw'
  have hev := hev (max B0 1) (le_max_left _ _)
  simp only [fevalA, env_vars] at hev
  rw [hl' y hym] at hev
  have hval : ∀ z, L.pre z = some q.1 → queryVal O cd R r L bs AW AWg WD sk z =
      lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ (L.ds R) (L.fk R) T w := by
    intro z hz
    simp only [queryVal, hz, hTk, hw, hf, Bool.false_eq_true, ite_false, tdWrap_of_ne hnt]
  have hvr : VK (L.sig R).cmap C .any w v' CT ∧ ∀ s, valK L.τ (L.ds R) T = .data s →
      VK (L.sig R).cmap C (.data s) w v' CT := ⟨vk_sub (by
    revert hv2; cases (L.ctxD R y T).2 <;> simp [LK.plain, Inox.Lowered.Sub]) hvk, fun s hs => by
      rwa [ctxD_capData hcd hs y] at hvk⟩
  rwa [← Result.Ok.inj hev, hval y hpy, ← hval _ hpq,
    queryVal_laVal_pre (AW' := AW') hψq hpq] at hvr

/-- A type of elements whose equality the lowering keeps is of a kind of values that are lowered to
related ones. -/
theorem ekOf_sub_any {E : Id → Bool} {τ : List (Id × Id)} {ds ds' : Insts} :
    ∀ {T : Ty} {k : LK}, eqKind E (valK τ ds T) = true → ekOf τ ds' T = some k →
      Inox.Lowered.Sub k .any = true
  | .RefinementType _ T _, _, h, hk => by
    simp only [valK] at h; simp only [ekOf] at hk; exact ekOf_sub_any h hk
  | .SetType _, _, h, _ => by rw [eqKind_set] at h; cases h
  | .MapType _ _, _, h, _ => by rw [eqKind_map] at h; cases h
  | .IntegerType, _, _, hk | .BooleanType, _, _, hk | .RealType, _, _, hk
  | .StringType, _, _, hk => by cases hk; rfl
  | .BVType s w, _, h, hk => by
    simp only [ekOf] at hk
    split at hk <;> cases hk
    cases s
    · rfl
    · simp [valK, eqKind] at h
  | .TypeParameter a, _, h, _ => by
    simp only [valK] at h
    split at h <;> simp [eqKind] at h
  | .ADTType _ _, _, _, hk => by
    simp only [ekOf] at hk
    split at hk
    · cases hk; rfl
    · split at hk <;> cases hk
      rfl
  | .FunctionType _ _, _, h, _ | .TupleType _, _, h, _ | .UnitType, _, h, _ | .CharType, _, h, _
  | .FPType _ _, _, h, _ | .RoundingModeType, _, h, _ => by simp [valK, eqKind] at h
  | .BagType _, _, _, hk | .PropType, _, _, hk | .PiType _ _, _, _, hk
  | .SigmaType _ _, _, _, hk => by simp [ekOf] at hk

theorem eqKind_sub_any {E : Id → Bool} {k : LK} (h : eqKind E k = true) :
    Inox.Lowered.Sub k .any = true := by
  cases k <;> first | rfl | (simp [eqKind] at h)

/-- The kind along a type (`kA`) whose values have an equality that the lowering keeps is that of its
values, where both give the instances of the datatypes the same names. -/
theorem kA_eqKind {E : Id → Bool} {τ : List (Id × Id)} {ds : Insts} {dom : Id → List Ty → Bool}
    {nm : Id → List Ty → Id} {cg : Ty → Option Id} (hn : ∀ s Us, nm s Us = ds.name s (erase_all Us)) :
    ∀ {T : Ty} {k : LK}, eqKind E (valK τ ds T) = true → kA τ dom nm cg T = some k → k = valK τ ds T
  | .RefinementType _ T _, _, h, hk => by
    simp only [valK] at h ⊢; simp only [kA] at hk; exact kA_eqKind hn h hk
  | .SetType _, _, h, _ => by rw [eqKind_set] at h; cases h
  | .MapType _ _, _, h, _ => by rw [eqKind_map] at h; cases h
  | .IntegerType, _, _, hk | .BooleanType, _, _, hk | .RealType, _, _, hk
  | .StringType, _, _, hk => by cases hk; rfl
  | .BVType s w, _, _, hk => by
    simp only [kA] at hk
    split at hk <;> cases hk
    rfl
  | .TypeParameter a, _, h, _ => by
    simp only [valK] at h
    split at h <;> simp [eqKind] at h
  | .ADTType s Us, _, _, hk => by
    simp only [kA] at hk
    split at hk <;> cases hk
    simp only [valK, hn]
  | .FunctionType _ _, _, h, _ | .TupleType _, _, h, _ | .UnitType, _, h, _ | .CharType, _, h, _
  | .FPType _ _, _, h, _ | .RoundingModeType, _, h, _ => by simp [valK, eqKind] at h
  | .PiType _ _, _, h, _ | .SigmaType _ _, _, h, _ => by simp [valK, eqKind] at h
  | .BagType _, _, _, hk | .PropType, _, _, hk => by simp [kA] at hk

/-- The kind of the elements of a datatype is the kind of its values, where both give its instances
the same names. -/
theorem ekOf_data {τ : List (Id × Id)} {ds ds' : Insts} (hn : ds.name = ds'.name)
    (hd : ∀ s, ds' s = true → ds'.name s [] = s) :
    ∀ {T : Ty} {k : LK} {s : Id}, valK τ ds T = .data s → ekOf τ ds' T = some k → k = .data s
  | .RefinementType _ T _, _, _, h, hk => by
    simp only [valK] at h; simp only [ekOf] at hk; exact ekOf_data hn hd (T := T) h hk
  | .ADTType s Us, _, _, h, hk => by
    simp only [valK, hn] at h
    simp only [ekOf] at hk
    split at hk
    · cases hk; exact h
    · split at hk
      · next hc =>
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
        obtain ⟨rfl, hs⟩ := hc
        cases hk
        rwa [erase_all, hd s hs] at h
      · cases hk
  | .BVType s _, _, _, h, _ => by cases s <;> simp [valK] at h
  | .SetType A, _, _, h, _ => by
    simp only [valK, ekOf] at h
    cases hA : ekOf τ ds A <;> simp [hA] at h
  | .MapType A B, _, _, h, _ => by
    simp only [valK, ekOf] at h
    split at h <;> simp at h
  | .TypeParameter a, _, _, h, _ => by simp only [valK] at h; split at h <;> cases h
  | .IntegerType, _, _, h, _ | .BooleanType, _, _, h, _ | .RealType, _, _, h, _
  | .StringType, _, _, h, _
  | .FunctionType _ _, _, _, h, _ | .TupleType _, _, _, h, _ | .UnitType, _, _, h, _
  | .CharType, _, _, h, _ | .FPType _ _, _, _, h, _ | .RoundingModeType, _, _, h, _
  | .BagType _, _, _, h, _ | .PropType, _, _, h, _ | .PiType _ _, _, _, h, _
  | .SigmaType _ _, _, _, h, _ => by simp [valK] at h

/-- The value `laVal` that the query passes for a variable `q.1` that a lambda captures and that is
no function value is the lowering of a value of the kind of the variable, where the lowering keeps
the equality of the values of its type: that of a witness, or of a variable of the input, whose
lowering is `hpre`. -/
theorem laVal_has {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L : Link}
    {C : Codes} {Cd : Vals} (hrp : C.Plain) (hCdD : HasData R.ctors R.sorts Cd)
    (hCdT : Cd.Typed O R.program) (hCd : ∀ g v, Cd g v → ∃ ps b e, v = .ClosureV ps b e)
    {CT : DCodes} {bs : List Binding} {AW AW' : List (Id × Value)}
    (hTW : O.TypingWF R.program)
    (hbsT : ∀ x y T, R.vars.lookup x = some T → L.pre y = some x → isArrow T = false → ∃ v,
      lookup_var bs x = .Ok v ∧ OfTy R.ctors R.sorts T v)
    (hAWv : ∀ y T v, AW.lookup y = some v → (L.wkeys R).lookup y = some T →
      y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst →
      AwOk O cd R L C CT T v)
    (hAWd : ∀ y T, AW.lookup y = none → (L.wkeys R).lookup y = some T →
      y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst →
      keptTy T = true ∨ (∃ Ts, T = .TupleType Ts) ∨ ∃ k, witFnKind (L.wits R) T = some k)
    (hAWw : ∀ y T, (L.wkeys R).lookup y = some T → AW'.lookup y = AW.lookup y)
    {q : Id × Id} (hq : LaOk R r L c q) (hcg : L.capG R c q.1 = none)
    (hng : L.ωg.any (·.2 == q.2) = false)
    (hek : eqKind (L.sig R).injSorts (valK L.τ (L.ds R) (L.ltTy c q.1)) = true)
    (hcd : L.capData R (L.ltTy c q.1) = true)
    (hpre : ∀ w, L.pre q.2 = some q.1 → lookup_var bs q.1 = .Ok w →
      L.capData R (L.ltTy c q.1) = true →
      VK (L.sig R).cmap C .any w (laVal cd R r L bs AW' q) CT ∧
        ∀ s, valK L.τ (L.ds R) (L.ltTy c q.1) = .data s →
          VK (L.sig R).cmap C (.data s) w (laVal cd R r L bs AW' q) CT) :
    ∃ w, Has (L.sig R).kinds Cd (valK L.τ (L.ds R) (L.ltTy c q.1)) w ∧
      VK (L.sig R).cmap C (valK L.τ (L.ds R) (L.ltTy c q.1)) w (laVal cd R r L bs AW' q) CT := by
  have hψq := Link.capG_none hcg
  rcases hq with ⟨-, -, hw1⟩ | ⟨_, _, _, -, h, -⟩ | ⟨_, _, _, h, -⟩
  rotate_left
  · rw [hcg] at h; cases h
  · rw [hψq] at h; cases h
  generalize L.ltTy c q.1 = T0 at hw1 hek hcd hpre ⊢
  suffices h : ∃ w, Has (L.sig R).kinds Cd (valK L.τ (L.ds R) T0) w ∧
      VK (L.sig R).cmap C .any w (laVal cd R r L bs AW' q) CT ∧
        ∀ s, valK L.τ (L.ds R) T0 = .data s →
          VK (L.sig R).cmap C (.data s) w (laVal cd R r L bs AW' q) CT by
    obtain ⟨w, h, h1, h2⟩ := h
    exact ⟨w, h, vk_cap hek h h2 h1⟩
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
      obtain ⟨hw, hr, he⟩ := hAWv _ _ _ hA hwq hm
      have hlw : laVal cd R r L bs AW' q = witLow cd R L T0 v := by
        simp only [laVal, hψq, hpq, hAWw _ _ hwq, hA, hct, Option.isSome_none,
          Bool.false_eq_true, ite_false]
      cases hek0 : (L.wits R).ek T0 with
      | some k =>
        obtain ⟨hof, hvk⟩ := he k hek0
        rw [hlw]
        have hk0 : Inox.Lowered.Sub k .any = true ∧
            ∀ s, valK L.τ (L.ds R) T0 = .data s → k = .data s := by
          rcases Link.wits_ek hek0 with he | ⟨-, hgk⟩
          · exact ⟨ekOf_sub_any hek he, fun s hs =>
              ekOf_data (ds := L.ds R) (ds' := L.witDs R) rfl linkInsts_wit.name_nil hs he⟩
          · have h := (fnK_spec (gk_spec hgk).2.2.1).2.1
            replace h := kA_eqKind (ds := L.ds R) (fun _ _ => rfl) hek h
            exact ⟨h ▸ eqKind_sub_any hek, fun s hs => h.trans hs⟩
        exact ⟨v, has_capKind hCdD hof hek hcd, vk_sub hk0.1 hvk, fun s hs => hk0.2 s hs ▸ hvk⟩
      | none =>
      suffices hh : Has (L.sig R).kinds Cd (valK L.τ (L.ds R) T0) v by
        rw [hlw, witLow_none hek0]
        refine ⟨v, hh, (hr hek0).1, (hr hek0).2.elim (vk_capData hCd hrp hcd hh)
          fun ⟨U, k, hcv⟩ s hs => ?_⟩
        rw [hs] at hh
        rcases collV_cases hcv with ⟨_, _, _, _, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, rfl, -⟩ <;> cases hh
      rcases hw with hw | ⟨s, tps, E, rfl, hcl, ht, -⟩ | ⟨⟨_, _, rfl⟩ | ⟨_, _, rfl⟩, -⟩ | ⟨_, hcv⟩ | ⟨h, -⟩
      rotate_right
      · rw [hek0] at h; cases h
      · have hk0 : keptTy T0 = true := by
          cases T0 <;> cases v <;> first | exact hw.1 | simp [valK, eqKind] at hek
        rw [valK_kept hk0]
        exact kept_has ((witV_kept hk0).mp hw)
      · simp only [Link.capData, Bool.and_eq_true] at hcd
        exact dataKind_has hO hTW hCdT hcd.1 hcd.2 hcl ht
      · simp [valK, eqKind] at hek
      · simp [valK, eqKind] at hek
      · rcases collV_cases hcv with ⟨_, _, E, _, -, rfl, -⟩ | ⟨_, _, _, _, E, F, _, _, -, rfl, -⟩
        · cases h : ekOf L.τ (L.ds R) E <;> simp [valK, ekOf, h, eqKind] at hek
        · cases h : ekOf L.τ (L.ds R) E <;> cases h' : ekOf L.τ (L.ds R) F <;>
            simp [valK, ekOf, h, h', eqKind] at hek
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
        exact ⟨_, hh, vk_any_of_vr hvr, vk_capData hCd hrp hcd hh hvr⟩
      · simp [valK, eqKind] at hek
      · obtain ⟨⟨_, _, rfl⟩ | ⟨_, _, rfl⟩, -⟩ := witFnKind_shape hk0 <;>
          simp [valK, eqKind] at hek
  · obtain ⟨hf, hna, -⟩ := eqKind_ty (L := L) (R := R) hek hcd q.2
    obtain ⟨w, hw, hwT⟩ := hbsT _ _ _ hTk hpq hna
    exact ⟨w, has_capKind hCdD hwT hek hcd, hpre w hpq hw hcd⟩

theorem witKinds_kept : ∀ {Ts : List Ty}, Ts.all keptTy = true → (witKinds Ts).isSome = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨k, hk⟩ := witKind_kept h.1
    obtain ⟨ks, hks⟩ := Option.isSome_iff_exists.mp (witKinds_kept h.2)
    have hb : baseTy T = T := by have := h.1; cases T <;> simp [keptTy] at this <;> rfl
    simp only [witKinds, hb, hk, hks, Option.isSome_some]

/-- The value `laVal` that the query passes for a witness of a type of tuples of values of `keptTy`
that a lambda captures is a tuple of such values. -/
theorem laVal_tuple {R : InputRead} {r : TermSteps} {L : Link} {C : Codes} {CT : DCodes} {bs : List Binding}
    {AW AW' : List (Id × Value)}
    (hAWv : ∀ y T v, AW.lookup y = some v → (L.wkeys R).lookup y = some T →
      y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst →
      AwOk O cd R L C CT T v)
    (hAWw : ∀ y T, (L.wkeys R).lookup y = some T → AW'.lookup y = AW.lookup y)
    {q : Id × Id} (hq : LaOk R r L c q) (hψq : L.ψ.lookup q.1 = none) (hpq : L.pre q.2 = none)
    (hng : L.ωg.any (·.2 == q.2) = false) {Ts : List Ty} (hT : L.ltTy c q.1 = .TupleType Ts)
    (hTs : Ts.all keptTy = true) :
    ∃ vs, laVal cd R r L bs AW' q = .TupleV vs ∧ List.Forall₂ WitV.WitV0 vs Ts := by
  rcases hq with ⟨-, -, ⟨-, ⟨-, hwq, T, hTq⟩ | ⟨⟨q', hq', hqe⟩, -⟩⟩ | ⟨h, -⟩⟩ |
    ⟨_, _, _, -, -, -, -, -, -, -, h, -⟩ | ⟨_, _, _, h, -⟩
  · have hm : q.2 ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map
        Prod.fst := List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hTq, rfl⟩
    rw [hT] at hwq
    have hct : L.witCodeTy R q.2 = .TupleType Ts := by simp [Link.witCodeTy, hwq]
    cases hA : AW.lookup q.2 with
    | some v =>
      obtain ⟨hw, hr, -⟩ := hAWv _ _ _ hA hwq hm
      have hek : (L.wits R).ek (.TupleType Ts) = none :=
        ((L.wits R).ek_wit _ (by simp [witKindT, witKinds_kept hTs])).1
      replace hr := (hr hek).1
      obtain ⟨vs, rfl, hvs⟩ : ∃ vs, v = .TupleV vs ∧ List.Forall₂ WitV.WitV0 vs Ts := by
        rcases hw with hw | ⟨_, _, _, h, -⟩ | ⟨⟨_, _, h⟩ | ⟨_, _, h⟩, -⟩ | ⟨_, h⟩ | ⟨h, -⟩
        · exact witV_tuple hw
        · cases h
        · cases h
        · cases h
        · simp [CollV] at h
        · rw [hek] at h; cases h
      refine ⟨vs, ?_, hvs⟩
      have hlw : laVal cd R r L bs AW' q =
          lowerT R.ctors R.sorts cd (L.sig R).ctors (.TupleType Ts) (.TupleV vs) := by
        rw [← witLow_none hek]
        simp only [laVal, hψq, hpq, hAWw _ _ hwq, hA, hct, Option.isSome_none,
          Bool.false_eq_true, ite_false]
      rw [hlw]
      simp only [lowerT] at hr ⊢
      clear hlw hA hwq hct hT hw hek
      generalize lowerTs R.ctors R.sorts cd (L.sig R).ctors Ts vs = ws at hr ⊢
      rename' hr => hr0
      cases vk_any.mp hr0 with
      | tuple hr =>
        congr 1
        clear hr0
        induction hvs generalizing ws with
        | nil => cases hr; rfl
        | cons hv _ ih =>
          simp only [List.all_cons, Bool.and_eq_true] at hTs
          cases hr with
          | cons h1 h2 => rw [ih hTs.2 _ h2, any_prim (vk_any.mpr h1) (witV0_prim hv)]
      | prim _ => rfl
      | @kind k _ _ hk h =>
        cases k <;> simp only [LK.coll, Bool.false_eq_true] at hk
        · cases vk_data.mp h
        · simp [VK] at h
        · simp [VK] at h
    | none =>
      refine ⟨Ts.map dflt, ?_, tup_dflt (List.all_eq_true.mp hTs)⟩
      have hlw := laVal.eq_def cd R r L bs AW' q
      simp only [hψq, hpq, hAWw _ _ hwq, hA, hwq, Option.isSome_none, Bool.false_eq_true,
        ite_false] at hlw
      exact hlw
  · simp only [List.any_eq_false, beq_iff_eq] at hng
    exact absurd hqe (hng q' hq')
  · rw [hpq] at h; cases h
  · rw [hT] at h; simp [witFnKind] at h
  · rw [hψq] at h; cases h

/-- The value `laVal` that the query passes for a witness of function values that a lambda captures is
the code of a function value of its type: the witness, or, where the quantifier has none, one that
`0` is the code of. -/
theorem laVal_fnWit {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {r : TermSteps} {L : Link} [PerLink O R L] {bs : List Binding} {AW AW' : List (Id × Value)}
    (hAWv : ∀ y T v, AW.lookup y = some v → (L.wkeys R).lookup y = some T →
      y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst →
      AwOk O cd R L (codesT O R.program cd) (linkCT O cd R L) T v)
    (hAWw : ∀ y T, (L.wkeys R).lookup y = some T → AW'.lookup y = AW.lookup y)
    (hAWadt : ∀ y, adtWitOk R L y = true → ∃ v, (y, v) ∈ AW)
    (hW : WitsOk O R.program (L.wits R) (L.sig R).kinds (CodeTy O R L))
    {q : Id × Id} {T : Ty} {g : Id} (hψq : L.ψ.lookup q.1 = none) (hpq : L.pre q.2 = none)
    (hwq : (L.wkeys R).lookup q.2 = some T) (hk : witFnKind (L.wits R) T = some (.code g))
    (hd : adtWitOk R L q.2 = true ∨ L.qfn R T = some g)
    (hm : q.2 ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) :
    ∃ w, Has (L.sig R).kinds (CodeTy O R L) (.code g) w ∧
      VK (L.sig R).cmap (codesT O R.program cd) (.code g) w (laVal cd R r L bs AW' q)
        (linkCT O cd R L) := by
  have hS := (witFnKind_shape hk).1
  have hlw := laVal.eq_def cd R r L bs AW' q
  cases hA : AW.lookup q.2 with
  | some v =>
    obtain ⟨hwv, hr, -⟩ := hAWv _ _ _ hA hwq hm
    have hek : (L.wits R).ek T = none := by
      rcases hS with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact (L.wits R).ek_fn _ _
      · exact (L.wits R).ek_pi _ _
    have hct : L.witCodeTy R q.2 = T := by simp [Link.witCodeTy, hwq]
    obtain ⟨ps, b, e, hv⟩ := awit_clo hO hTW hS hwv
    have hvr := (hr hek).2.resolve_right fun ⟨_, _, h⟩ => by rw [hv] at h; simp [CollV] at h
    simp only [hψq, hpq, hAWw _ _ hwq, hA, hct, Option.isSome_none, Bool.false_eq_true,
      ite_false, witLow_none hek] at hlw
    have hdf := df_witFn (cd := cd) (K := (L.sig R).ctors) (O := O) (v := v) hwq hk
    rw [hct] at hdf
    refine ⟨v, .code ?_, ?_⟩
    · obtain ⟨vars, ht⟩ := awit_fn_has hS hek hwv
      exact hW.fns T g hk vars v ht
    · rw [hlw]
      exact vk_of_vr_df codesT_plain (Cd := { code := fun _ w => ∃ ps b e, w = .ClosureV ps b e })
        (sig_plain L R) (fun _ _ h => h) rfl hvr (.code ⟨ps, b, e, hv⟩) hdf
  | none =>
    rcases hd with hd | hd
    · obtain ⟨v, hv⟩ := hAWadt _ hd
      obtain ⟨b, hb, -⟩ := lookup_of_mem hv
      rw [hA] at hb
      cases hb
    · obtain ⟨u, -, hH, hV⟩ := qfn_code (cd := cd) hO hTW hd (.Env [] []) 0 rfl
      have h0 : laVal cd R r L bs AW' q = .IntV 0 := by
        simp only [hψq, hpq, hAWw _ _ hwq, hA, hwq, Option.isSome_none, Bool.false_eq_true,
          ite_false] at hlw
        rw [hlw]
        rcases hS with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [hk]
      exact ⟨u, hH, h0 ▸ hV⟩

/-- The variables of the query that name lambdas of the link have the codes of closures of these
lambdas, or the closures that apply these codes, as `val` gives them (`Inox.Lowered.LamVar`), where
the variables that they capture are free in them, and the query has the variables that these are
read from. -/
theorem lamVar_link {O : Oracle} (hO : O.Sound) {R : InputRead} {r : TermSteps} {L : Link} [PerLink O R L] {G : Graph}
    {Pq : Program} {bs bs' : List Binding} {AW AWg : List (Id × Value)} {WD : Id → Option Bool}
    {sk : Id → Int} {B0 : Int}
    (hl' : ∀ y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst,
      lookup_var bs' y = .Ok (queryVal O cd R r L bs AW AWg WD sk y))
    (hEnv : EnvOk G O Pq (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B0
      (L.ctx R) (Env.Env [] bs) (Env.Env [] bs') (linkCT O cd R L))
    (hTW : O.TypingWF R.program)
    (hbsT : ∀ x y T, R.vars.lookup x = some T → L.pre y = some x → isArrow T = false → ∃ v,
      lookup_var bs x = .Ok v ∧ OfTy R.ctors R.sorts T v)
    (hρ : ∀ x y k, L.ctx R x = some (.Variable y, k) → L.pre y = some x ∧
      y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst)
    (hAWv : ∀ y T v, AW.lookup y = some v → (L.wkeys R).lookup y = some T →
      y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst →
      AwOk O cd R L (codesT O R.program cd) (linkCT O cd R L) T v)
    (hAWd : ∀ y T, AW.lookup y = none → (L.wkeys R).lookup y = some T →
      y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst →
      keptTy T = true ∨ (∃ Ts, T = .TupleType Ts) ∨ ∃ k, witFnKind (L.wits R) T = some k)
    (hAWadt : ∀ y, adtWitOk R L y = true → ∃ v, (y, v) ∈ AW)
    (hW : WitsOk O R.program (L.wits R) (L.sig R).kinds (CodeTy O R L))
    (hAWw : ∀ y T, (L.wkeys R).lookup y = some T →
      (AW ++ AWg).lookup y = AW.lookup y)
    (hLamC : ValuesOk (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L) noGraph G O R.program)
    {c h : Id} {ps : List Param} {b : Expr} {k : LK} {val : Int → Value}
    (hlk : (L.sig R).lams c = some (ps, b, k)) (hld : L.ld.lookup c = none)
    (hcd : ∀ v, Has (L.sig R).kinds (CodeTy O R L) k v → CodeTy O R L h v)
    (hdec : ∀ i e, VK (L.sig R).cmap (codesT O R.program cd) k (.ClosureV ps b e) (val i) (linkCT O cd R L) →
      ∃ B, codesAt (linkCT O cd R L) h (codesT O R.program cd) i = some B ∧ B (.ClosureV ps b e))
    (hgr : G c = some fun ws =>
      .Ok (val (L.lcCode O cd R c ps b h (((L.la.lookup c).getD []).map Prod.fst) ws)))
    (hqc : lookup_var bs' c = .Ok (val (L.lcCode O cd R c ps b h (((L.la.lookup c).getD []).map Prod.fst)
      (((L.la.lookup c).getD []).map (laVal cd R r L bs (AW ++ AWg))))))
    (hwit : ∀ p ∈ (L.la.lookup c).getD [], LaOk R r L c p)
    (hnd : (((L.la.lookup c).getD []).map Prod.fst).Nodup)
    (hfr : ∀ p ∈ (L.la.lookup c).getD [], occurs_free p.1 (.Lambda ps b) = true ∧
      L.ωg.any (·.2 == p.2) = false ∧ L.capOk R c p = true) :
    LamVar (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) ((L.sig R).lamKind c) val
      (L.lcCode O cd R c ps b h (((L.la.lookup c).getD []).map Prod.fst)) bs' c ps b h
      ((L.la.lookup c).getD []) := by
  generalize has : (L.la.lookup c).getD [] = as at *
  -- the captured variables have values in the input, of which the query has the lowerings
  have hval : ∀ p ∈ as, ∃ w, lookup_var bs' p.2 = .Ok (laVal cd R r L bs (AW ++ AWg) p) ∧
      LamArgV (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L) c p.1 w
        (laVal cd R r L bs (AW ++ AWg) p) := by
    intro q hq
    rcases hwit q hq with ⟨hcg, -, hw1⟩ |
      ⟨g0, -, -, hψq, hcg, hf, -, -, hpq, hwq, hk, hd, T', hTq⟩ |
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
      have hk : (L.sig R).lamKind c q.1 = argK L.τ (L.ds R) (L.cg R) (L.ltTy c q.1) := by
        simp only [Link.sig, hcg]
      simp only [LamArgV, hk]
      simp only [Link.capOk, hψq, hcg, Option.isSome_none, Bool.false_or, Bool.or_eq_true,
        Bool.and_eq_true] at hco
      rcases hco with ⟨hek, hcd⟩ | hco
      · obtain ⟨w, h2, h3⟩ := laVal_has (Cd := CodeTy O R L) hO codesT_plain (fun _ _ _ _ _ _ => trivial)
          (fun _ _ _ _ _ _ _ => trivial) (fun _ _ h => codeTy_clo h) hTW hbsT hAWv hAWd hAWw
          (hwit q hq) hcg hng hek hcd (fun w hpq hw hcd => by
          have hTk : R.vars.lookup q.1 = some (L.ltTy c q.1) := by
            rcases hw1 with ⟨h, -⟩ | ⟨-, h, -⟩
            · rw [hpq] at h; cases h
            · exact h
          exact laVal_pre_vr hl' hEnv hρ hTk hek hcd hψq hpq hw)
        rw [argK_of_eqKind hek]
        exact ⟨w, hl, h2, h3⟩
      split at hco
      · next hpq =>
        split at hco
        · next Ts hT =>
          obtain ⟨vs, hv, hvs⟩ := laVal_tuple (bs := bs) hAWv hAWw (hwit q hq) hψq hpq hng hT hco
          rw [hv] at hl
          rw [hT, hv]
          exact ⟨.TupleV vs, hl, kept_tuple (K := (L.sig R).cmap) hco hvs⟩
        · cases hco
      split at hco
      swap
      · cases hco
      next a k hctx =>
      split at hco
      swap
      · cases hco
      next y hca =>
      obtain rfl : y = q.2 := by simpa using hco
      obtain ⟨w, -, hH, v', hvk, hev⟩ := hEnv _ _ _ hctx
      have hev := hev (max B0 1) (le_max_left _ _)
      rcases Inox.Lowered.capAt_spec hca with ⟨rfl, rfl⟩ | ⟨n, hkn, rfl, rfl⟩
      · simp only [fevalA, env_vars] at hev
        rw [hl] at hev
        rw [Result.Ok.inj hev]
        exact ⟨w, by rw [hl, Result.Ok.inj hev], hH, hvk⟩
      · cases hH with
        | bv hb =>
          rw [vk_prim_eq hvk rfl] at hev
          obtain ⟨w', x', he, hev⟩ := Inox.Lowered.toSigned_inv hev
          cases he
          simp only [fevalA, env_vars] at hev
          rw [hl] at hev
          rw [hkn, Result.Ok.inj hev]
          exact ⟨_, by rw [hl, Result.Ok.inj hev], .sbv hb, _, rfl, rfl, hb⟩
    · have hm : q.2 ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst :=
        List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hTq, rfl⟩
      have hl : lookup_var bs' q.2 = .Ok (laVal cd R r L bs (AW ++ AWg) q) := by
        rw [hl' q.2 hm, queryVal_laVal_wit hψq hpq hwq (hAWw _ _ hwq)]
      obtain ⟨w, hH, hV⟩ := laVal_fnWit (bs := bs) hO hTW hAWv hAWw hAWadt hW hψq hpq hwq hk hd hm
      have hk : (L.sig R).lamKind c q.1 = .code g0 := by simp only [Link.sig, hcg, hf]
      simp only [LamArgV, hk]
      exact ⟨w, hl, hH, hV⟩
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
        simp only [Link.ctx, hy, hT, hfT, hψq, ite_true]
        cases L.fnT.lookup g0 <;> rfl
      obtain ⟨hpy, hym⟩ := hρ _ _ _ hctx
      obtain ⟨w, hw, hhas, v', hvk, hev⟩ := hEnv _ _ _ hctx
      have hev := hev (max B0 1) (le_max_left _ _)
      simp only [env_vars] at hw
      have hqv : ∀ z, L.pre z = some q.1 → queryVal O cd R r L bs AW AWg WD sk z =
          laVal cd R r L bs (AW ++ AWg) q := by
        intro z hz
        simp only [queryVal, hz, hT, hw, hfT, ite_true, hψq, laVal, Option.isSome_some]
      have hv' : v' = laVal cd R r L bs (AW ++ AWg) q := by
        have h1 := hev
        simp only [fevalA, env_vars] at h1
        rw [hl' y hym, hqv y hpy] at h1
        exact (Result.Ok.inj h1).symm
      subst hv'
      exact ⟨w, by rw [hl, hqv _ hpq], hhas, hvk⟩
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
    forall₂_of_map _ as fun p hp => ⟨_, hlu p hp, (hwf p hp).1, (hwf p hp).2⟩⟩

/-- The function values of the lambdas of `S` with the lets of `LSig.lamDefs` around them
(`letsFn`), in the values of the variables that they capture: the lets can be moved into the lambda,
and, whether they have values or not, the function values are of the kind of the lambda, and the graph
of the constant of the lambda gives their lowerings. -/
def LiftOk (CT : DCodes) (S : LSig) (C : Codes) (Cd : Vals) (G : Graph) (O : Oracle)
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
  sim : LinkSim noGraph G O (linkProgram R r L0) R.program (L.sig R) (codesT O R.program (linkCd O R.program))
    (CodeTy O R L) (linkCT O (linkCd O R.program) R L)
  apps : ∀ h ks k, (L.sig R).apps h = some (ks, k) →
    AppsBoth G O R.program (L.sig R).cmap (L.sig R).kinds (codesT O R.program (linkCd O R.program))
      (CodeTy O R L) (linkCT O (linkCd O R.program) R L) h ks k
  lifts : LiftOk (linkCT O (linkCd O R.program) R L) (L.sig R) (codesT O R.program (linkCd O R.program))
    (CodeTy O R L) G O R.program
  env : ∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
    ∃ bsI B0, EnvOk G O (linkProgram R r L0) (L.sig R).cmap (codesT O R.program (linkCd O R.program)) (L.sig R).kinds
      (CodeTy O R L) B0 (L.ctx R) (.Env [] bsI) (.Env [] bs) (linkCT O (linkCd O R.program) R L)
  vars : ∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
    ∀ c ps b h, L.lc.lookup c = some (ps, b, h) →
      (∀ p ∈ (L.la.lookup c).getD [], occurs_free p.1 (.Lambda ps b) = true ∧
        L.ωg.any (·.2 == p.2) = false ∧ L.capOk R c p = true) →
      LamVar (L.sig R) (codesT O R.program (linkCd O R.program)) (CodeTy O R L) (linkCT O (linkCd O R.program) R L) ((L.sig R).lamKind c)
        .IntV (L.lcCode O (linkCd O R.program) R c ps b h (((L.la.lookup c).getD []).map Prod.fst)) bs c ps b h
        ((L.la.lookup c).getD [])
  varsFn : ∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
    ∀ c ps b h, L.lm.lookup c = some (ps, b, h) →
      (∀ p ∈ (L.la.lookup c).getD [], occurs_free p.1 (.Lambda ps b) = true ∧
        L.ωg.any (·.2 == p.2) = false ∧ L.capOk R c p = true) →
      LamVar (L.sig R) (codesT O R.program (linkCd O R.program)) (CodeTy O R L) (linkCT O (linkCd O R.program) R L) ((L.sig R).lamKind c)
        (mkClo h (Inox.Lowered.fnParams ps.length))
        (L.lcCode O (linkCd O R.program) R c ps b h (((L.la.lookup c).getD []).map Prod.fst)) bs c ps b h
        ((L.la.lookup c).getD [])


/-- A proposition under assumptions has no applications of the function values of the query at
Boolean literals that `boolAppsT` reads. -/
theorem boolAppsT_of_pchain {q : Expr} (h : pchain q = true) : Inox.Bridge.boolAppsT q = [] := by
  cases q <;> simp_all [pchain, Inox.FMono.propForm, Inox.Bridge.boolAppsT, Inox.Bridge.boolApps]

/-- What a solution of the input gives of the query, without the facts that the check doesn't
cover: the
graph `G` is that of a link `L` that `linkCheckAt` accepts, and at the values `bs` of the
variables of the query, the base clauses hold whatever the values of `cxVars` (`SkolemsFree`). -/
def LinkModelBase (O : Oracle) (R : InputRead) (r : TermSteps) (L0 : Link) (G : Graph)
    (vs : List Value) : Prop :=
  (∀ e ∈ r.equations, G (sigOf e).name = none) ∧
  FreeOk G O (linkProgram R r L0) (dataOf r) (sigsR r) (freeSigs r) ∧
  (∀ env, GuardsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) env (L0.guardSyms R r)) ∧
  (L0.fnT.isEmpty = true → List.Forall₂ (fun v T => O.DetC QEquiv.SQ (.has_type
      (linkProgram R r L0) (Env.Env [] []) v T) true) vs
      ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd)) ∧
  (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs → witFlag R r L0 = true →
    WitsV G O (linkProgram R r L0) (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) ∧
  (∃ L, linkCheckAt R r L = true ∧
    G = appGraph (linkCd O R.program) O R L (codesT O R.program (linkCd O R.program)) (dataOf r) ∧
    Inox.Rules.TysGraph (L0.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L0.sig R).cmap
      (L0.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L0.tys ∧
    LinkTruth O R r L0 G ∧
    (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs = .Ok bs →
      Inox.TypedTerms.QueryTyped (dataOf r) O R.program (L0.sig R).cmap
        (codesT O R.program (linkCd O R.program))
        (linkCT O (linkCd O R.program) R L0) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs)
        (Inox.TypedTerms.qVars R L0 (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
        R.query (R.CallsTyped O L0.outer)
        (Inox.TypedTerms.witGroups R L0 (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
        (DepGraph O R r L0 G)) ∧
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
    (hTW : O.TypingWF R.program) (hCC : ClassCd O R.program cd) {r : TermSteps} {L : Link} [PerLink O R L]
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
    {Cd : Vals} {CT : DCodes} {bs bs' : List Binding}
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
the code of this value (`sideCode`), or this code, where the query has the codes (`codeLow`). -/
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
  (∀ {y : Id} {v : Value},
    fnVarOk R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) y = true →
    lookup_var bs' y = .Ok v → ∀ h ps j, v = mkClo h ps j → ps = fnParams ps.length) ∧
  ∀ {e : Expr} {y h : Id}, codeLow R r L h e y = true →
    ∀ (fuel : Int) v, feval noGraph O R.program fuel (.Env [] bs) e = .Ok v →
      ∃ v', lookup_var bs' y = .Ok v' ∧ Has (L.sig R).kinds (CodeTy O R L) (.code h) v ∧
        VK (L.sig R).cmap (codesT O R.program cd) (.code h) v v' (linkCT O cd R L) ∧
        v' = .IntV (cd (L.dTy R h) v)

/-- The lowerings of the variables that a lambda captures have the values that stand for theirs. -/
theorem capArgs_eval {S : LSig} {G : Graph} {O : Oracle} {P : Program} {C : Codes}
    {Cd : Vals} {CT : DCodes} {Γ : Id → Option (Expr × LK)} {bs bs' : List Binding}
    (hEnv : EnvOk G O P S.cmap C S.kinds Cd 0 Γ (Env.Env [] bs) (Env.Env [] bs') CT) {c : Id} :
    ∀ {l : List (Id × Id)} {as : List Expr}, List.Forall₂ (CapArg S c Γ) l as →
      ∃ vs, List.Forall₂ (fun p v => ∃ w, lookup_var (env_vars (Env.Env [] bs)) p.1 = .Ok w ∧
          Inox.Lowered.LamArgV CT S C Cd c p.1 w v) l vs ∧
        ∀ f : Int, 0 ≤ f → feval_list G O P f (Env.Env [] bs') as = .Ok vs
  | [], [], .nil => ⟨[], .nil, fun f _ => by simp [feval_listA]⟩
  | p :: l, a :: as, .cons ⟨a0, k0, hk, ha⟩ hr => by
    obtain ⟨vs, h1, h2⟩ := capArgs_eval hEnv hr
    obtain ⟨w, hw, hH, w', hv, he⟩ := hEnv _ _ _ hk
    rcases capAt_spec ha with ⟨rfl, rfl⟩ | ⟨n, hK, rfl, rfl⟩
    · exact ⟨w' :: vs, .cons ⟨w, hw, hH, hv⟩ h1, fun f hfB => by
        simp only [feval_listA, he f hfB, h2 f hfB]⟩
    · cases hH with
      | @bv _ _ x hb =>
        rw [vk_prim_eq hv rfl] at he
        refine ⟨.BVV false n x :: vs, .cons ⟨_, hw, ?_⟩ h1, fun f hfB => by
          simp only [feval_listA, unsigned_of he f hfB, h2 f hfB]⟩
        rw [LamArgV, show S.lamKind c _ = _ from hK]
        exact ⟨.sbv hb, _, rfl, rfl, hb⟩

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

theorem ansTy_spec {L : Link} {R : InputRead} {r : TermSteps} {U T' : Ty}
    (h : L.ansTy R r U T' = true) :
    resOk (dataOf r) L.μ L.τ L.τs (L.ds R) R.fo U T' = true ∨
      (∃ Ts1 U1, U = .FunctionType Ts1 U1) ∧ T' = .IntegerType ∧ fnRes L.fg U = none := by
  simp only [Link.ansTy, Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  refine h.imp id fun ⟨⟨h1, h2⟩, h3⟩ => ?_
  cases U <;> cases T' <;> simp at h1 h2; exact ⟨⟨_, _, rfl⟩, rfl, h3⟩

/-- The values that the graph answers are of the type that `Link.ansTy` allows. -/
theorem appGraph_ans {O : Oracle} {R : InputRead} {L : Link} {C : Codes} {r : TermSteps}
    (hF : FoData (dataOf r))
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).cmap (dataOf r) L.μ = true)
    (hrm : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kd = true)
    (hrf : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kf = true)
    {h : Id} {Ts : List Ty} {U T' : Ty} (hT : L.appTy R h = some (.FunctionType Ts U))
    (hr : L.ansTy R r U T' = true) (gg : List Value → Result Value) (vs : List Value) (v : Value)
    (hg : appGraph cd O R L C (dataOf r) h = some gg) (hv : gg vs = .Ok v) :
    HasV (dataOf r) v T' := by
  have hr := ansTy_spec hr
  rw [appGraph_app hT (hr.elim fnRes_resOk (·.2.2)), Option.some.injEq] at hg
  subst hg
  rcases hr with hr | ⟨⟨Ts1, U1, rfl⟩, rfl, -⟩
  · exact appFun_ty hdm hF (dataHasV_link hdm hF hrm) (lowHasV_link hF hrf) hr vs v hv
  · obtain ⟨i, rfl⟩ := appFun_fn vs v hv
    simp [HasV]

/-- Results that `Link.injTy` takes are of one class where they are lowered to one SMT value. -/
theorem injTy_resInj {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) {R : InputRead}
    (hTW : O.TypingWF R.program) (hC : ClassCodes O R.program cd)
    {r : TermSteps} {L : Link} {Pq : Program} (hD : DataOk (dataOf r)) (hPD : ProgData (dataOf r) Pq)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' →
      (L.sig R).cmap d tps' = some c' → c = d)
    (hKp : KeepsEq O R.program Pq (L.sig R).kinds (CodeTy O R L) (L.sig R).cmap
      (codesT O R.program cd) (linkCT O cd R L) (L.sig R).eqSorts (L.sig R).clSorts)
    {k : LK} {U T' : Ty} (h : L.injTy R r k U T' = true) :
    ResInj O R.program (L.sig R).cmap (L.sig R).kinds (codesT O R.program cd) (CodeTy O R L)
      (linkCT O cd R L) (dataOf r) k U (HasV (dataOf r) · T') := by
  simp only [Link.injTy, Bool.and_eq_true, Bool.or_eq_true] at h
  have hT' := eqTy_of_check hD h.1.2
  have hE : IsExt R.program := by simp [IsExt, InputRead.program, h.1.1]
  rcases h.2 with ⟨hk, hU⟩ | ⟨hS, hk⟩
  · exact resInj_eqK hO hTW hEC hE hD hPD (eqK_link hO hKp _ hk) hU hT'
  · intro a c x y _ _ ta tc vx vy tx ty he
    exact classOk_csame hK hC hS hk ta tc vx vy ((trV_canonD_eq hD hT' tx ty).1 he)

/-- A witness of `witFOk` is one at the values that the link gives the variables of the query,
where those of the input are where the expressions of `Link.dw` differ. -/
theorem witFOk_sound {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) {R : InputRead}
    (hTW : O.TypingWF R.program) (hCC : ClassCd O R.program cd) {r : TermSteps} {L : Link} [PerLink O R L]
    {Pq : Program} (hD : DataOk (dataOf r)) (hF : FoData (dataOf r)) (hPD : ProgData (dataOf r) Pq)
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).cmap (dataOf r) L.μ = true)
    (hrm : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kd = true)
    (hrf : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kf = true)
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (hψr : ∀ p ∈ L.ψr, rappCheck R r L p.1 p.2 = true)
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true) (hwa : ∀ p ∈ L.wa, waCheck R r L p = true)
    (hC : Ctors R.program Pq (L.sig R))
    (hKp : KeepsEq O R.program Pq (L.sig R).kinds (CodeTy O R L) (L.sig R).cmap
      (codesT O R.program cd) (linkCT O cd R L) (L.sig R).eqSorts (L.sig R).clSorts)
    {bs bs' : List Binding}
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
  obtain ⟨⟨⟨hinj, hr⟩, hargs⟩, ⟨f1, f2, ys, Tw⟩, hm, ⟨⟨hys, hTw⟩, ⟨hy1, hc1⟩, hl1⟩, ⟨hy2, hc2⟩, hl2⟩ := h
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
  have hret := appGraph_ans hF hdm hrm hrf (C := codesT O R.program cd) (cd := cd) (O := O) hT hr
  refine ⟨fv', gv', xs', hfl', hgl', List.forall₂_map_left_iff.mp hxs', fun hne => ?_⟩
  -- the results are of the type of the graph
  replace hd := hd.imp_left fun ⟨Ts0, U0, h0, h⟩ => by
    rw [Inox.Lowered.tyEq_eq _ _ _ hTw] at h0
    simp only [erase, Ty.FunctionType.injEq] at h0
    exact h0.2 ▸ h
  -- function values of one class have one code, so that their closures are equal
  replace hd := hd.resolve_right fun hc => hne <| by
    have he : cd (L.dTy R g) fv = cd (L.dTy R g) gv := hcd <| by
      rw [Link.dTy, hT, Option.getD_some, ← Inox.Lowered.tyEq_eq _ _ _ hTw]
      exact hc
    rw [vk_fn_code hCC hfc hfv hfq (hS.2.1 hy1 hfl'), vk_fn_code hCC hgc hgv hgq (hS.2.1 hy2 hgl'), he]
  have hA := appsBoth_link hO hTW hCC hdm hψ hψr hgt hwa hC.ctorInj (dataFo_link L R) ha
  have hinj' := injTy_resInj hO hEC hTW hCC.1 hD hPD hC.ctorInj hKp hinj
  exact witF_apps hA hA hinj' hret hret rfl rfl hfc hgc hfk hgk hfv hgv
      hlen hxk hxv hd

/-- A witness of `witCOk` is one at the values that the link gives the variables of the query, where
those of the input are where the expressions of `Link.dw` differ: the graph answers the call with the
code of one of the two function values and not that with the other, or it answers both, as it does
where functions are total, with different values. -/
theorem witCOk_sound {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) {R : InputRead}
    (hTW : O.TypingWF R.program) (hCC : ClassCd O R.program cd) {r : TermSteps} {L : Link} [PerLink O R L]
    {Pq : Program} (hD : DataOk (dataOf r)) (hF : FoData (dataOf r)) (hPD : ProgData (dataOf r) Pq)
    (hdm : dataMapOk R.ctors R.sorts (L.sig R).cmap (dataOf r) L.μ = true)
    (hrm : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kd = true)
    (hrf : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kf = true)
    (hψ : ∀ p ∈ L.ψ, appCheckL R r L p.1 p.2 = true)
    (hψr : ∀ p ∈ L.ψr, rappCheck R r L p.1 p.2 = true)
    (hgt : ∀ p ∈ L.gt, gtCheck R r L p = true) (hwa : ∀ p ∈ L.wa, waCheck R r L p = true)
    (hC : Ctors R.program Pq (L.sig R))
    (hKp : KeepsEq O R.program Pq (L.sig R).kinds (CodeTy O R L) (L.sig R).cmap
      (codesT O R.program cd) (linkCT O cd R L) (L.sig R).eqSorts (L.sig R).clSorts)
    {bs bs' : List Binding}
    (hEnv : EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O Pq (L.sig R).cmap (codesT O R.program cd)
      (L.sig R).kinds (CodeTy O R L) 0 (L.ctx R) (Env.Env [] bs) (Env.Env [] bs') (linkCT O cd R L))
    (hdw : ∀ p ∈ L.dw, DiffAt O R.program R.total bs p)
    (hcd : ∀ {T : Ty} {a b : Value}, CSame O R.program (erase T) a b → cd T a = cd T b)
    (hS : SideRead cd O R r L bs bs') {w : WitF} (h : witCOk R r L w = true) :
    ∃ ca cb cs, lookup_var bs' w.2.2.1.1 = .Ok ca ∧ lookup_var bs' w.2.2.2.1.1 = .Ok cb ∧
      List.Forall₂ (fun q c => lookup_var bs' q.1 = .Ok c) w.2.2.2.2 cs ∧
      (trV (dataOf r) ca ≠ trV (dataOf r) cb →
        ∃ gg, appGraph cd O R L (codesT O R.program cd) (dataOf r) w.2.1.name = some gg ∧
          (((¬∃ x, gg (ca :: cs) = .Ok x) ∧ ∃ y, gg (cb :: cs) = .Ok y) ∨
            ((∃ x, gg (ca :: cs) = .Ok x) ∧ ¬∃ y, gg (cb :: cs) = .Ok y) ∨
            ∃ x y, gg (ca :: cs) = .Ok x ∧ gg (cb :: cs) = .Ok y ∧
              trV (dataOf r) x ≠ trV (dataOf r) y) ∧
          (R.total = true → ∃ x y, gg (ca :: cs) = .Ok x ∧ gg (cb :: cs) = .Ok y ∧
            trV (dataOf r) x ≠ trV (dataOf r) y)) := by
  unfold witCOk at h
  dsimp only at h
  split at h
  rotate_left
  · cases h
  next ks k Ts U ha hT =>
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at h
  obtain ⟨⟨⟨hinj, hr⟩, hargs⟩, ⟨f1, f2, ys, Tw⟩, hm, ⟨⟨hys, hTw⟩, hl1⟩, hl2⟩ := h
  simp only at hys hTw hl1 hl2
  subst hys
  obtain ⟨fl, fv, gv, xs, hf, hg, hxs, hd⟩ := hdw _ hm
  simp only at hf hg hxs
  -- the two function values and their codes, and the arguments
  obtain ⟨fv', hfl', hfk, hfv, hfc⟩ := hS.2.2 hl1 fl fv hf
  obtain ⟨gv', hgl', hgk, hgv, hgc⟩ := hS.2.2 hl2 fl gv hg
  obtain ⟨xs', hxs', -, hxk, hxv⟩ := witArgsOk_spec hEnv hargs hxs
  refine ⟨fv', gv', xs', hfl', hgl', List.forall₂_map_left_iff.mp hxs', fun hne => ?_⟩
  -- the results are of the type of the graph
  replace hd := hd.imp_left fun ⟨Ts0, U0, h0, h⟩ => by
    rw [Inox.Lowered.tyEq_eq _ _ _ hTw] at h0
    simp only [erase, Ty.FunctionType.injEq] at h0
    exact h0.2 ▸ h
  -- function values of one class have one code
  replace hd := hd.resolve_right fun hc => hne <| by
    have he : cd (L.dTy R w.2.1.name) fv = cd (L.dTy R w.2.1.name) gv := hcd <| by
      rw [Link.dTy, hT, Option.getD_some, ← Inox.Lowered.tyEq_eq _ _ _ hTw]
      exact hc
    rw [hfc, hgc, he]
  -- the values that the graph answers are of the type of the results of the query
  have hret := appGraph_ans hF hdm hrm hrf (C := codesT O R.program cd) (cd := cd) (O := O) hT hr
  have hinj' := injTy_resInj hO hEC hTW hCC.1 hD hPD hC.ctorInj hKp hinj
  exact witC_apps
    (appsBoth_link hO hTW hCC hdm hψ hψr hgt hwa hC.ctorInj (dataFo_link L R) ha)
    hinj' hret hfk hgk hfv hgv hxk hxv hd

/-- A function that the graph answers is called with its answer. -/
theorem fcall_of_graph {G : Graph} {O : Oracle} {P : Program} {f : Id}
    {gg : List Value → Result Value} (hg : G f = some gg) {vs : List Value} {v : Value}
    (hv : gg vs = .Ok v) : fcall G O P 1 f [] [] vs = .Ok v := by
  rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hg]
  exact hv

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
  refine
    { ctor := fun c θ c' hc => ?_, ctorInj := fun c θ d θ' c' hc hd => ?_,
      ctor1 := fun c c' hc θ => ?_, fieldInj := fun i f g f' hf hg => ?_,
      field1 := fun f f' hf i => ?_, targs := fun c s θ ks hk => ?_,
      kinds := fun c s θ ks hk => ?_, inv := fun c p fs B hv => ?_,
      noEq := sortEq_programWithR _ _ _ _, elFields := fun c s θ ks hk hs => link_eqKinds hk hs,
      eqCl := (link_clKinds L R).2.1, clFields := (link_clKinds L R).2.2,
      partialP := fun _ => by simp [linkProgram, programWithR, partialFns],
      totalP := fun h => by simp [Link.sig] at h; simp [InputRead.program, partialFns, h],
      quotF := fun _ _ _ h => by simp [Link.sig] at h,
      noInv := fun hp c θ c' hc hi => ?_, tctor := fun c fs h => ?_, shapes := shapesAll_link R L }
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

theorem nfCheck_congr (R : InputRead) (r : TermSteps) {L L' : Link} (h : L'.appTy R = L.appTy R)
    (h1 : L'.υ = L.υ ∧ L'.mg = L.mg ∧ L'.cs = L.cs ∧ L'.fps = L.fps ∧ L'.lm = L.lm ∧ L'.lc = L.lc ∧
      L'.lf = L.lf ∧ L'.tysAll = L.tysAll ∧ L'.gf = L.gf ∧ L'.φ = L.φ) :
    nfCheck R r L' = nfCheck R r L := by
  funext ⟨f, g⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h1
  simp only [nfCheck, h, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

/-- The variables of the query that witness the parameters of quantifiers, with the values of the
witnesses where the variables of the input have the values `bs`. -/
noncomputable def Link.witBs (O : Oracle) (R : InputRead) (L : Link) (bs : List Binding) :
    List Binding :=
  ((Link.exs R).flatMap (witsC noGraph O R.program (L.wits R) L.ω (Env.Env [] bs))).map
    fun p => .Binding p.1 p.2

theorem lookup_witBs {l : List (Id × Value)} (hn : (l.map Prod.fst).Nodup) {y : Id} {v : Value}
    (h : (y, v) ∈ l) : lookup_var (l.map fun p => .Binding p.1 p.2) y = .Ok v := by
  induction l with
  | nil => cases h
  | cons p l ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.map_cons, lookup_var]
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have hne : y ≠ p.1 := fun he => hn.1 (he ▸ List.mem_map.mpr ⟨_, h, rfl⟩)
      rw [dite_eq_right hne]
      exact ih hn.2 h

theorem lookup_bound_append {vs ws : List Binding} {xs : List Id} {us : List Value} {y : Id}
    (hb : bind_all xs us = .Ok vs) (h : y ∉ xs) :
    lookup_var (vs ++ ws) y = lookup_var ws y := by
  induction xs generalizing us vs with
  | nil =>
    cases us with
    | nil => simp only [bind_all, Result.Ok.injEq] at hb; subst hb; rfl
    | cons _ _ => simp [bind_all] at hb
  | cons x xs ih =>
    cases us with
    | nil => simp [bind_all] at hb
    | cons u us =>
      simp only [bind_all] at hb
      split at hb
      · next bs hbs =>
        cases hb
        simp only [List.mem_cons, not_or] at h
        simp only [List.cons_append, lookup_var]
        rw [dite_eq_right h.1]
        exact ih hbs h.2
      · cases hb
      · cases hb

/-- The functions of the failures of the applications of codes are those of the link of the graph. -/
theorem nf_noAnswer {O : Oracle} {R : InputRead} {r : TermSteps} {L0 L : Link} {C : Codes}
    {D : List Data} {bs : List Binding}
    (hLL : L = { L0 with ur := [] }.withInBs bs ∨ L = (L0.withRefs R r).withInBs bs)
    (hnf : (L.nf.map Prod.fst).Nodup ∧ ∀ p ∈ L.nf, nfCheck R r L p = true) :
    ∀ p ∈ L0.nf, nfCheck R r L0 p = true ∧ NoAnswer (appGraph cd O R L C D) p.1 p.2 := by
  intro p hp
  have h : nfCheck R r L = nfCheck R r L0 ∧ L.nf = L0.nf := by
    rcases hLL with rfl | rfl <;>
      exact ⟨nfCheck_congr R r rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  rw [← h.2] at hp
  obtain ⟨gg, ff, _, _, h1, h2, -, h3⟩ :=
    nf_graph_check (cd := cd) (O := O) (C := C) (D := D) hnf.1 hp (hnf.2 p hp)
  exact ⟨h.1 ▸ hnf.2 p hp, gg, ff, h1, h2, h3⟩

theorem dataWit_congr {S S' : LSig} (hs : S.dsorts = S'.dsorts) (hi : S.instOf = S'.instOf) :
    (dataWit S, S.instOf) = (dataWit S', S'.instOf) := by
  refine Prod.ext (funext₂ fun s tps => ?_) hi
  simp only [dataWit, hs]

/-- The witnesses of the query are the same for a link with other refinements of results. -/
theorem witGroups_refs (R : InputRead) (L : Link) (ur : List (Id × List Id × Id × Expr))
    (rf : List Id) (Γ : List (Id × Ty)) :
    Inox.TypedTerms.witGroups R { L with ur := ur, rf := rf } Γ = Inox.TypedTerms.witGroups R L Γ := by
  refine Inox.TypedTerms.witGroups_congr (L := { L with ur := ur, rf := rf }) (L' := L)
    (dataWit_congr ?_ ?_) ?_ ?_ ?_
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-- The witnesses of the query are the same for a link with another solution of the input. -/
theorem witGroups_inBs (R : InputRead) (L : Link) (bs : List Binding) (Γ : List (Id × Ty)) :
    Inox.TypedTerms.witGroups R (L.withInBs bs) Γ = Inox.TypedTerms.witGroups R L Γ := by
  refine Inox.TypedTerms.witGroups_congr (L := L.withInBs bs) (L' := L)
    (dataWit_congr ?_ ?_) ?_ ?_ ?_
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

set_option maxHeartbeats 8000000 in
/-- The core of `input_link_model_base`, retaining
the full `(L0.fnT = [] ∨ ∀ As B, T ≠ .FunctionType As B)` typing conclusion from `noInput_typed`. -/
private theorem input_link_model_base_core {O : Oracle} (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects)
    (hty : Inox.Extend.LogosTyping) {r : TermSteps} (hsrc : sourceCheck r = true)
    {R : InputRead} {L0 : Link} [PerLink O R L0]
    (hplain : predsCheckP (linkQuants R r L0) r = true)
    (hlink : linkCheck R r L0 = true) (htyped : typedCheck R r L0 = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L0 = true) (hinst : ‹FunTyping› = mkTyping (linkHs R r L0))
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L0)) :
    ∀ vs, WitFIn O R L0 vs → InputSolution O R vs → ∃ G vs',
      (∀ e ∈ r.equations, G (sigOf e).name = none) ∧
      FreeOk G O (linkProgram R r L0) (dataOf r) (sigsR r) (freeSigs r) ∧
      (∀ env, GuardsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) env (L0.guardSyms R r)) ∧
      List.Forall₂ (fun v T => (L0.fnT = [] ∨ ∀ As B, T ≠ .FunctionType As B) →
          O.DetC QEquiv.SQ (.has_type (linkProgram R r L0) (Env.Env [] []) v T) true) vs'
          ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd) ∧
      (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs' = .Ok bs → witFlag R r L0 = true →
        WitsV G O (linkProgram R r L0) (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs) r) ∧
      (∃ L, linkCheckAt R r L = true ∧
        G = appGraph (linkCd O R.program) O R L (codesT O R.program (linkCd O R.program)) (dataOf r) ∧
    Inox.Rules.TysGraph (L0.mngC O (linkCd O R.program) R) G (dataOf r) O R.program (L0.sig R).cmap
      (L0.fnCodes O (linkCd O R.program) R (codesT O R.program (linkCd O R.program))) L0.tys ∧
    LinkTruth O R r L0 G ∧
    (∀ bs, bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs' = .Ok bs →
      Inox.TypedTerms.QueryTyped (dataOf r) O R.program (L0.sig R).cmap
        (codesT O R.program (linkCd O R.program))
        (linkCT O (linkCd O R.program) R L0) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs)
        (Inox.TypedTerms.qVars R L0 (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
        R.query (R.CallsTyped O L0.outer)
        (Inox.TypedTerms.witGroups R L0 (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
        (DepGraph O R r L0 G)) ∧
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
  obtain ⟨L, hlink, hLrefs, hLc, hLμ, hLτ, hLur, hLp0, hFb0, hLcx, hLρ, hLfnT, hLap, hLlm,
      hLla, hLlc, hLtys, hLL, hLA, hLτs, hLed, hLfg, hLna, hLlem⟩ : ∃ L,
      linkCheckAt R r L = true ∧
      L0.refinements R = L.refinements R ∧
      (L0.sig R).ctors = (L.sig R).ctors ∧ L0.μ = L.μ ∧
      L0.τ = L.τ ∧
      (L.ur = [] ∨ L.ur = L.refsOf R) ∧
      linkProgram R r L0 = linkProgram R r L ∧ freeBodies R r L0 = freeBodies R r L ∧
      cxVars R L0 (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) = cxVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) ∧
      L0.ρ = L.ρ ∧ L0.fnT = L.fnT ∧ L0.appTy R = L.appTy R ∧ L0.lm = L.lm ∧ L0.la = L.la ∧
      L0.lc = L.lc ∧ L0.tys = L.tys ∧
      (L = Link.withInBs { L0 with ur := [] } (bs ++ L0.witBs O R bs) ∨
        L = (L0.withRefs R r).withInBs (bs ++ L0.witBs O R bs)) ∧
      (L0.accepted R r).sig R = L.sig R ∧
      L0.τs = L.τs ∧ L0.ds R = L.ds R ∧ L0.fg = L.fg ∧ L0.na = L.na ∧ lemsCheck R r L = true := by
    have h := linkCheckAt_accepted hlink
    have hl := lemsCheck_accepted hlink
    rcases accepted_cases L0 R r with hA | hA <;> rw [hA] at h hl
    · exact ⟨Link.withInBs { L0 with ur := [] } (bs ++ L0.witBs O R bs), (linkCheckAt_inBs R r _ _).trans h, rfl, rfl,
        rfl, rfl, .inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inl rfl,
        (congrArg (fun l => Link.sig l R) hA).trans (sig_inBs R _ _).symm, rfl,
        ((ds_inBs R _ _).trans (ds_refs ..)).symm, rfl, rfl, (lemsCheck_inBs R r _ _).trans hl⟩
    · exact ⟨(L0.withRefs R r).withInBs (bs ++ L0.witBs O R bs), (linkCheckAt_inBs R r _ _).trans h,
        (withRefs_refinements (R := R) (r := r) L0).symm,
        (withRefs_ctors (R := R) (r := r) L0).symm, rfl, rfl,
        .inr ((withRefs_ur (R := R) (r := r) L0).trans (refsOf_inBs R _ _).symm),
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, .inr rfl, (congrArg (fun l => Link.sig l R) hA).trans (sig_inBs R _ _).symm, rfl,
        ((ds_inBs R _ _).trans (ds_withRefs ..)).symm, rfl, rfl, (lemsCheck_inBs R r _ _).trans hl⟩
  -- the solution that the graph reads the types of the typing symbols at (`Link.tysD`)
  have hinBs : L.inBs = bs ++ L.witBs O R bs := by rcases hLL with rfl | rfl <;> rfl
  have : PerLink O R L := by
    have hla : L.laTy R = L0.laTy R := by
      rcases hLL with rfl | rfl <;> rw [laTy_inBs] <;> exact laTy_refs R L0 _ _
    have hcap := PerLink.cap (O := O) (R := R) (L := L0)
    rw [← hla] at hcap
    rcases hLL with rfl | rfl <;>
      exact ⟨PerLink.res (R := R) (L := L0), PerLink.app (O := O) (R := R) (L := L0),
        PerLink.tight (O := O) (R := R) (L := L0), hcap,
        PerLink.var (O := O) (R := R) (L := L0), PerLink.tot (O := O) (R := R) (L := L0),
        PerLink.quant (O := O) (R := R) (L := L0),
        PerLink.mono (O := O) (R := R) (L := L0), PerLink.qtOn (O := O) (R := R) (L := L0)⟩
  have hLdw : L.dw = L0.dw := by rcases hLL with rfl | rfl <;> rfl
  have hLkd : L0.kd = L.kd := by rcases hLL with rfl | rfl <;> rfl
  have hLkf : L0.kf = L.kf := by rcases hLL with rfl | rfl <;> rfl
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
    hfk⟩, hdm⟩, ⟨hrm, hrmF⟩⟩, hψ⟩, hψr⟩, hυ⟩, hnd⟩, hwk⟩, hwl⟩, hrfuns⟩, hmgc⟩, ⟨hcsc, hfpc⟩⟩, hinvb⟩,
    hlmc⟩,
    hgtc⟩, hwac⟩, htyp⟩, ⟨hgnd, hgk⟩, htdc⟩ := hlink
  have hBI : InvsBool O R.program := invsBool_sound hO hinvb
  have hD : Decides O R.program := decides hO hRsp hTW _
  have hIH : InvsOn noGraph O R.program := invsOn_noGraph (invsHeld hO hD)
  have hRH : ∀ {ok}, RefsOn noGraph O R.program ok (!(L.sig R).hasQuots) :=
    refsOn_noGraph hO hTW (refsHeld hO hD)
  have hTr : TruthOn noGraph O R.program (truthOk (L.sig R)) := truthOn_noGraph
  have hF : Funs noGraph O R.program (linkProgram R r L0) (L.sig R) := by
    intro f o g ks k hf
    obtain ⟨h, hn, hm⟩ := funs_name hf
    obtain ⟨hfn, hθ⟩ := nameAt_spec hn
    have hc := hfuns (h, g) hm
    simp only [hfn, hθ, hf] at hc
    exact fun _ => funCheck_sound hO hc fun _ => rfl
  have hFb : Funs noGraph O R.program (linkProgram R r L0) (L.sig R).base := by
    intro f o g ks k hf
    obtain ⟨-, h, g0, hn, hm⟩ := rfuns_funs (L := L) (R := R) hf
    obtain ⟨hfn, hθ⟩ := nameAt_spec hn
    have hc := hrfuns (h, g0) hm
    simp only [hfn, hθ, show (L.sig R).rfuns f o = some (g, ks, k) from hf] at hc
    exact fun _ => funCheck_sound hO hc fun _ => rfl
  clear hrfuns
  have hC : Ctors R.program (linkProgram R r L0) (L.sig R) :=
    ctors_link hLrefs hctors (fun p hp q hq => Bool.and_eq_true_iff.mpr (hκ p hp q hq))
      hσ hfk fun t ht => (htdc t ht).1
  have hAB := fun h ks k (hk : (L.sig R).apps h = some (ks, k)) =>
    appsBoth_link hO hTW classCd_link hdm hψ hψr hgtc hwac hC.ctorInj (dataFo_link L R) hk
  have hEqS := link_noOwnEq L R
  have hKp : KeepsEq O R.program (linkProgram R r L0) (L.sig R).kinds (CodeTy O R L) (L.sig R).cmap
      (codesT O R.program cd) (linkCT O cd R L) (L.sig R).eqSorts (L.sig R).clSorts :=
    keepsEq_plain (K := (L.sig R).cmap) hO hC.ctorInj hC.eqKinds hC.clKinds hEqS hC.noEq codesT_plain codeTy_clo
  -- the function values of the variables of the input, by their codes, and the graph of the
  -- functions that their applications call
  have hU := unintsCheck_spec hυ
  -- the closed lambdas that the link names by constants
  have hlc : ∀ p ∈ L.lm, lamCheck R L p = true := by
    intro p hp
    have h := hfnT
    simp only [fnTCheck, Bool.and_eq_true, List.all_eq_true] at h
    have h' := h.1.1 p (hLlm ▸ hp)
    rcases hLL with rfl | rfl
    · exact (congrFun ((lamCheck_inBs R _ _).trans (lamCheck_refs R L0 [] L0.rf)) p).trans h'
    · exact (congrFun ((lamCheck_inBs R _ _).trans (lamCheck_refs R L0 _ _)) p).trans h'
  -- the lambdas whose closures' codes the link names by constants
  have hlcc : ∀ p ∈ L.lc, lcCheck R r L p = true := by
    intro p hp
    have h := hfnT
    simp only [fnTCheck, Bool.and_eq_true, List.all_eq_true] at h
    have h' := h.1.2 p (hLlc ▸ hp)
    rcases hLL with rfl | rfl
    · exact (congrFun ((lcCheck_inBs R r _ _).trans (lcCheck_refs R r L0 [] L0.rf)) p).trans h'
    · exact (congrFun ((lcCheck_inBs R r _ _).trans (lcCheck_refs R r L0 _ _)) p).trans h'
  -- the lambdas that the certificate lifts to functions of the query
  have hlfc : ∀ p ∈ L.lf, lfCheck R r L p = true := by
    intro p hp
    have h := hfnT
    simp only [fnTCheck, Bool.and_eq_true, List.all_eq_true] at h
    rcases hLL with rfl | rfl
    · exact (congrFun ((lfCheck_inBs R r _ _).trans (lfCheck_refs R r L0 [] L0.rf)) p).trans
        (h.2.2.1 p hp)
    · exact (congrFun ((lfCheck_inBs R r _ _).trans (lfCheck_refs R r L0 _ _)) p).trans
        (h.2.2.1 p hp)
  have hGsome : ∀ g', appGraph cd O R L (codesT O R.program cd) (dataOf r) g' ≠ none →
      L.own g' = false →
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
                            List.find?_eq_none.mpr fun q' hq' he =>
                              (Link.own_false hgfn).1 q' hq' (by simpa using he)
                          have hnn : L.nf.find? (·.1 == g') = none :=
                            List.find?_eq_none.mpr fun q' hq' he =>
                              (Link.own_false hgfn).2 q' hq' (by simpa using he)
                          simp [hl, hq, hc, hcf, ht, htD, typingGraph, gfGraph, hgn, nfGraph, hnn] at h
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
  -- the graph answers only the functions that the tables of the link name
  have hAnsL : ∀ g, L.answers g = false →
      appGraph cd O R L (codesT O R.program cd) (dataOf r) g = none := by
    intro g hg
    rcases hgn : appGraph cd O R L (codesT O R.program cd) (dataOf r) g with _ | _
    · rfl
    exfalso
    have hT : L.answers g = true := by
      cases hgf : L.own g
      · exact Link.answers_of (hGsome g (by rw [hgn]; simp) hgf)
      · exact Link.answers_of_own hgf
    rw [hg] at hT
    cases hT
  have hAnsN : ∀ g, L0.answers g = false →
      appGraph cd O R L (codesT O R.program cd) (dataOf r) g = none := by
    rcases hLL with rfl | rfl <;> exact hAnsL
  -- the typing symbols of the link
  have htysA : ∀ t ∈ L.tysAll, tysCheck R r L t = true := by
    have h := htyp
    unfold typFnsCheck at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact h.2.2.1
  have htys : ∀ t ∈ L.tys, tysCheck R r L t = true := fun t ht =>
    htysA t (List.mem_append_left _ ht)
  -- the free functions answered by uninterpreted functions of the link
  have hown : ((L.gf.map Prod.snd).Nodup ∧ ∀ p ∈ L.gf, gfCheck R r L p = true) ∧
      (L.nf.map Prod.fst).Nodup ∧ ∀ p ∈ L.nf, nfCheck R r L p = true := by
    have h := htyp
    unfold typFnsCheck at h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact h.2.2.2
  obtain ⟨hgfnd, hnfnd⟩ := hown
  have hownF : ∀ g', (∀ p ∈ L.gf, p.2 ≠ g') → (∀ p ∈ L.nf, p.1 ≠ g') → L.own g' = false :=
    fun g' h1 h2 => by
      simp only [Link.own, Bool.or_eq_false_iff, List.any_eq_false, beq_iff_eq]
      exact ⟨h1, h2⟩
  have hgfφ : ∀ f g', (f, g') ∈ L.φ → L.own g' = false := fun f g' hm => hownF _
    (fun p hp he => (gfCheck_spec (hgfnd.2 p hp)).2.2.2.2.2.2.2.2.2.2.1 _ hm he.symm)
    fun p hp he => (nfCheck_spec (hnfnd.2 p hp)).2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hm he.symm
  have hgfe : ∀ e ∈ r.equations, L.own (sigOf e).name = false := fun e he => hownF _
    (fun p hp hpe => (gfCheck_spec (hgfnd.2 p hp)).2.2.2.2.2.2.2.2.2.2.2 e he hpe.symm)
    fun p hp hpe => (nfCheck_spec (hnfnd.2 p hp)).2.2.2.2.2.2.2.2.2.2.2.2.2.2 e he hpe.symm
  have hgfs : ∀ s ∈ freeSigs r, (s.app = true ∨ s.fail = true) → L.own s.name = false :=
    fun s hs hsa => hownF _ (fun p hp hpe => by
      obtain ⟨⟨_, _, _, _, hsig⟩, -⟩ := gfCheck_spec (hgfnd.2 p hp)
      obtain ⟨h1, h2, -⟩ := hsig s hs hpe.symm
      rcases hsa with h | h
      · rw [h] at h1; cases h1
      · rw [h] at h2; cases h2) fun p hp hpe => by
      obtain ⟨h1, h2, -⟩ := (nfCheck_spec (hnfnd.2 p hp)).2.2.1 s hs hpe.symm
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
  have hGn : ∀ f o g' ks k, (L.sig R).funs f o = some (g', ks, k) → noGraph f = none →
      appGraph cd O R L (codesT O R.program cd) (dataOf r) g' = none :=
    fun f o g' ks k h _ => hGf f o g' ks k h
  -- the signature that the bodies of lemmas are lowered with
  have hSrcL : Source noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
      (linkProgram R r L0) (L.sig R).lemSig (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) :=
    source_none hO hC.lemSig hEqS codesT_plain codeTy_clo (fun _ => trivial)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      fun _ h env => closedTrue_holds h env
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
  have hGfsT : GfsTruth (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R L0 := by
    have h := gfsTruth_link (cd := cd) (C := codesT O R.program cd) (D := dataOf r) hO (r := r)
      (L := L) hgfnd
    rcases hLL with rfl | rfl <;> exact h
  have hCodesT : CodesTruth (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R L0 (codesT O R.program cd)
      (linkCT O cd R L0) := by
    have h := codesTruth_link (cd := cd) hO hTW hCC hit hυ hψ hwac
    rcases hLL with rfl | rfl <;> exact h
  have hConstsT : ∀ g, (L0.sig R).consts g = true → Inox.Lowered.ConstOk
      (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) g := by
    have h := fun g => constOk_link (cd := cd) (O := O) (C := codesT O R.program cd)
      (D := dataOf r) (P := linkProgram R r L0) (g := g) hcsc
    rcases hLL with rfl | rfl <;> exact h
  -- the values of the input of sorts that the values of the query of their datatypes are
  -- lowered from
  -- the counterexamples of quantifiers over function values that the graphs of `wa` apply are
  -- function values of the types of those graphs
  have hCgW : WitsOk O R.program (L.wits R) (L.sig R).kinds (CodeTy O R L) := by
    refine ⟨fun U g hk vars v ht => ?_, fun U k hk vars v ht =>
      witEl_has (cd := cd) hO hTW hdm hC hk ht, fun s tps i hd hcl vars v ht =>
      has_cd_mono CodeTyE.codeTy (fun _ h => h) (witDK_of_has_type hO hTW hψ hd hcl ht).1⟩
    obtain ⟨hs, -, g', hg', hf⟩ := witFnKind_shape hk
    cases hg'
    obtain ⟨Ts, W, happ, he, hP, -⟩ := witGraph_wg hf
    exact codeTy_of_typed happ (funPlain_at hO hTW (isArrow_of hs) ht rfl he)
      fun hlo E => by
        rw [he]
        exact has_type_erase_fn hO hTW hs (fun h => totalFnTy_shape hs
          (hP ((loose_erase he).symm.trans hlo) h)) ht E
  -- the typing functions of the link
  have htyp' := htyp
  simp only [typFnsCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq]
    at htyp'
  rw [← hLp0] at htyp'
  obtain ⟨htf, ⟨htfe, hinvs⟩, -⟩ := htyp'
  have hGtyp : ∀ T g s', (T, g, s') ∈ L.typFns → appGraph cd O R L (codesT O R.program cd) (dataOf r) g = none := by
    intro T g s' hm
    obtain ⟨e, he, hn⟩ := htfe _ hm
    have hn' : (sigOf e).name = g := hn
    rw [← hn']
    exact hGe e he
  have hUp : UpOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (linkProgram R r L0) (L.sig R)
      (codesT O R.program cd) (CodeTy O R L) (upV L L.targs)
      (keptPairs R L (linkProgram R r L0) L.sortPairs)
      (linkCT O cd R L) := by
    refine ⟨fun v hv => upV_prim hv, fun v' s Ts s' E E' hm hE h => ?_,
      fun v' a c s' E' hw h => ?_, fun vs => by simp [upV],
      fun v' T g s' E tenv hm h => ?_, fun v' T g s' E E' hm hE h hf => ?_,
      fun v' s Ts f s' E E' hm hE h => ?_, shapesAll_link R L,
      fun T g hg E i hE => qfn_code hO hTW hg E i hE⟩
    · have hc := List.all_eq_true.mp hdl _ hm
      simp only [Bool.and_eq_true, dataPairOk, dataEntry] at hc
      obtain ⟨a1, a2, a3, a4⟩ := up_typed (C := (codesT O R.program cd)) (Cd := CodeTy O R L) hO hTW hTQ hdl
        (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => rfl)
        (sizeOf v' + 1) v' (by omega) s Ts s' E E' Ts hm
        (by rw [hE]; exact resolve_argTys hO [] hc.1.1.1) h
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
          (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => rfl)
          (sizeOf v' + 1) v' (by omega) s Ts g s' E E' Ts hm
          (by rw [hE]; exact resolve_argTys hO [] hc.1.1.1.1.1) h hf
        exact ⟨a1, a3, a2⟩
      | _ => simp at hc
    · obtain ⟨a1, a2, a3⟩ := up_inv (C := codesT O R.program cd) (Cd := CodeTy O R L) hO hTW hTQ hdl
        (fun _ => trivial) (fun _ _ _ => rfl)
        (hinvs _ hm) hE h
      exact ⟨a1, a3, a2⟩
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
  let AW := (Link.exs R).flatMap (witsC noGraph O R.program (L.wits R) L.ω (Env.Env [] bs))
  let AWg := (Link.exs R).flatMap (witsC noGraph O R.program (L.wits R) L.ωg (Env.Env [] bs))
  -- and the values of the variables for the truth of quantifiers
  let WD := truthVal O R r L (Env.Env [] bs)
  let gS : (Id → Int) → Id → Value := queryVal O cd R r L bs AW AWg WD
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
      (∀ q ∈ queryOf r.tuples (appIds r) r.query, (∃ n, feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
        (linkProgram R r L0) n (Env.Env [] bs') q = .Ok (.BoolV true) ∨
        Inox.Bridge.hasFnEq (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q = true ∧
        Inox.Bridge.QH (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) (sigsR r) n
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs') q) ∨
        (inferQ (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) q).isNone ∧
          Inox.Bridge.boolAppsT q = [] ∧ ∃ n, ftruth (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
            (linkProgram R r L0) n (Env.Env [] bs') q = .Ok true) ∧
      FreeOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) (sigsR r)
        (freeSigs r) ∧
      (∀ env, GuardsOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
        (dataOf r) (sigsR r) env (L0.guardSyms R r)) ∧
      Inox.TypedTerms.QueryTyped (dataOf r) O R.program (L.sig R).cmap
        (codesT O R.program cd) (linkCT O cd R L)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs')
        (Inox.TypedTerms.qVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
        R.query (R.CallsTyped O L.outer)
        (Inox.TypedTerms.witGroups R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
        (DepGraph O R r L (appGraph cd O R L (codesT O R.program cd) (dataOf r))) ∧
      Inox.TypedTerms.LowerTruth noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
        (linkProgram R r L0) (codesT O R.program cd) (CodeTy O R L)
        (L.sig R) (linkCT O cd R L) ∧
      (partialFns R.program = true →
        BackExtra (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
          (linkProgram R r L0) (L.sig R).lemSig (codesT O R.program cd) (CodeTy O R L)
          (linkCT O cd R L) →
        ∀ f g ks, (L.sig R).lemmas f = some (g, ks) → ∀ tps tps' tenv tenv' vs vs',
          Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) →
          VKs (L.sig R).cmap (codesT O R.program cd) ks vs vs' (linkCT O cd R L) →
          ∀ m q, fcall (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
            m g tps' tenv' vs' = .Ok q → ∃ N, ∀ n, N ≤ n →
            Inox.FMono.leafT (fcall noGraph O R.program n f tps tenv vs) (fun t penv =>
              if n ≤ 0 then .OutOfFuel else if Inox.FMono.propForm t then
                ftruth noGraph O R.program (n - 1) penv t else .Stuck) = .Ok true) ∧
      LinkTyped O R r L0 ∧ SideRead cd O R r L bs bs' ∧
      LinkSim noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) R.program
        (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) ∧
      LiftOk (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L)
        (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program ∧
      (∃ bsI B0, EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap
        (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B0 (L.ctx R) (.Env [] bsI) (.Env [] bs')
        (linkCT O cd R L)) ∧
      (∀ c ps b h, L.lc.lookup c = some (ps, b, h) →
        (∀ p ∈ (L.la.lookup c).getD [], occurs_free p.1 (.Lambda ps b) = true ∧
          L.ωg.any (·.2 == p.2) = false ∧ L.capOk R c p = true) →
        LamVar (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) ((L.sig R).lamKind c)
          .IntV (L.lcCode O cd R c ps b h (((L.la.lookup c).getD []).map Prod.fst)) bs' c ps b h
          ((L.la.lookup c).getD [])) ∧
      (∀ c ps b h, L.lm.lookup c = some (ps, b, h) →
        (∀ p ∈ (L.la.lookup c).getD [], occurs_free p.1 (.Lambda ps b) = true ∧
          L.ωg.any (·.2 == p.2) = false ∧ L.capOk R c p = true) →
        LamVar (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) ((L.sig R).lamKind c)
          (mkClo h (Inox.Lowered.fnParams ps.length))
          (L.lcCode O cd R c ps b h (((L.la.lookup c).getD []).map Prod.fst)) bs' c ps b h
          ((L.la.lookup c).getD [])) := by
    intro sk
    let g : Id → Value := queryVal O cd R r L bs AW AWg WD sk
    have hg : ∀ x T y, R.vars.lookup x = some T → L.pre y = some x →
        ∃ v, lookup_var bs x = .Ok v ∧
          ((OfTy R.ctors R.sorts T v ∧ isFnTy T = false) ∨ (FunPlain O R T v ∧ (R.loose T = false → ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true))) ∧
          g y = if isFunArrow T then L.fnVal x (cd (L.xCodeTy R x) v)
            else tdWrap (L.td.lookup y) T (lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ (L.ds R) (L.fk R) T v) := by
      intro x T y hx hy
      obtain ⟨v, hv1, hv2⟩ := bind_lookup_typed R.vars vs bs hbs hvsN x T hx
      exact ⟨v, hv1, hv2, by simp only [g, queryVal, hy, hx, hv1]⟩
    -- the values of the datatypes of the elements of the sets and the maps of the variables
    have hDH : DataHas cd (CodeTy O R L) (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L)
        R.ctors R.sorts L.τ L.τs L.μ (L.ds R) := dataHas_link hC.ctorInj hdm
    have hpd : ∀ x T, R.vars.lookup x = some T → isFunArrow T = false →
        smKind L.τ (L.ds R) T = none → L.fk R T = none →
        (isPrimTy T || isDataTy T || isTupTy T || isConvTy T) = true := by
      intro x T hx hf hs hk
      have := (hprim _ (Inox.Lowered.mem_of_lookup hx)).1
      simp only [hf, hs, hk, Bool.or_false, Option.isSome_none] at this
      exact this
    obtain ⟨bs', hbs', hl'⟩ := bind_map g ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst)
    have hfkT : ∀ x T k v, R.vars.lookup x = some T → L.fk R T = some k → lookup_var bs x = .Ok v →
        CVal O R.program (erase T) v ∧ Has (L.sig R).kinds (CodeTy O R L) k v := by
      intro x T k v hx hk hv
      have he := (hprim _ (Inox.Lowered.mem_of_lookup hx)).2
      simp only [hk, Option.isNone_some, Bool.false_or, Bool.and_eq_true] at he
      obtain ⟨he, hi⟩ := he
      have he := Inox.Lowered.tyEq_eq _ _ _ he
      obtain ⟨v', hv', ht⟩ := hVO x T hx
      rw [hv] at hv'; cases hv'
      have hsy : ByResults.on → PerS O R.program (erase T) v v := fun on => by
        obtain ⟨h1, h2⟩ := PerLink.var (O := O) (R := R) (L := L) on x T hx (by rw [hk]; rfl)
        have ht' : O.has_type R.program (.Env [] bs) v (erase T) = true := by
          rcases h2 with h2 | ⟨h2, h3⟩
          · rwa [h2] at ht
          · rw [← he]; exact has_type_erase_isFn hO hTW h2 (fun _ => h3) ht bs
        exact (((PerLink.res (L := L) on).told _ h1 _ v).1 ht').2 on
      have hc : CVal O R.program (erase T) v := ⟨he ▸ tcv_of_clTy hO hTW
        (by rw [← clTy_erase, he, clTy_erase]; exact (fk_spec hk).2.2.1) ht, hsy⟩
      exact ⟨hc, innerTy_has hO hTW (fk_spec hk).2.2.2 hi he hc ht⟩
    have hEnv := noInput_env linkCT_takes hC hlinkL hLp0 hFb0 hbs hff hg hl' hDH hpd hO hTW hfkT
    have hEnvO := noInput_env ownCT_takes hC hlinkL hLp0 hFb0 hbs hff hg hl' (dataHas_link hC.ctorInj hdm)
      hpd hO hTW hfkT
    -- an uninterpreted function that has an interpretation at the type arguments that the link
    -- gives it is answered by the code of that interpretation
    have hUnI : ∀ f c g θ, L.υ.lookup f = some c → L.ψ.lookup f = some g →
        (L.θs.lookup f).getD [] = θ → ∀ {f0 tps0 ps b},
        lookup_interpretation R.interps (L.fn f) θ = .Ok (.Interpretation f0 tps0 ps b) →
        ∃ T, interpAt R (L.fn f) θ = interpClosure T ps b ∧ CodeTy O R L g (interpAt R (L.fn f) θ) ∧
          ∃ B, codesAt (linkCT O cd R L) g (codesT O R.program cd)
              (cd (interpTy R (L.fn f) θ) (interpAt R (L.fn f) θ)) = some B ∧ B (interpAt R (L.fn f) θ) ∧
            ∃ gc, appGraph cd O R L (codesT O R.program cd) (dataOf r) c = some gc ∧
              gc [] = .Ok (.IntV (cd (interpTy R (L.fn f) θ) (interpAt R (L.fn f) θ))) := by
      intro f c0 g θ hc hg hθ f0 tps0 ps b hl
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
      obtain ⟨hmi, ps', b', hi⟩ := lookup_interpretation_mem hl
      simp only [Interpretation.Interpretation.injEq] at hi
      obtain ⟨h1, h2, rfl, rfl⟩ := hi
      subst f0 tps0
      have hty : R.unintTy (L.fn f) = T := by simp [InputRead.unintTy, hfd]
      have htps : R.unintTparams (L.fn f) = tps := by simp [InputRead.unintTparams, hfd]
      have hw : interpAt R (L.fn f) θ = interpClosure (tyAt (tps.zip θ) T) ps b := by
        simp only [interpAt, hl, hty, htps]
      have hft := (hit.2.2 (L.fn f) tps T hfm θ ps b hmi hlen.1).1
      have hht := (hit.2.2 (L.fn f) tps T hfm θ ps b hmi hlen.1).2.1
      have happ : L.appTy R g = some (plainTy (tyAt (tps.zip θ) T)) := by
        obtain ⟨Ts, U, hxT, hgT, -⟩ := appCheckL_spec (hψ _ (Inox.Lowered.mem_of_lookup hg))
        rw [hlen.2] at hxT
        exact hgT.trans hxT.symm
      have hdT : erase (interpTy R (L.fn f) θ) = erase (L.dTy R g) := by
        rw [Link.dTy, happ, Option.getD_some, erase_plainTy, interpTy, htps, hty]
      obtain ⟨B0, hB0, hb0⟩ := codesAt_cd (linkCT_takes (O := O)) (O := O) (cd := cd) hdT (interpAt R (L.fn f) θ)
      refine ⟨tyAt (tps.zip θ) T, hw, ?_, B0, hB0, hb0, ?_⟩
      · obtain ⟨Ts, U, hxT, hgT, -⟩ := appCheckL_spec (hψ _ (Inox.Lowered.mem_of_lookup hg))
        rw [hlen.2] at hxT
        rw [hw]
        refine codeTy_of_typed (hgT.trans hxT.symm) (funTyped_plain hO hft) fun hlo E => ?_
        have hfn : isFnTy (tyAt (tps.zip θ) T) = true := by
          rw [← isFnTy_plainTy, Option.some.inj hxT]; rfl
        rw [erase_plainTy]
        exact has_type_erase_isFn hO hTW hfn (fnOk_spec (by rwa [hθ] at htot)
          ((loose_erase (erase_plainTy _)).symm.trans hlo)) hht E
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
        exact ⟨_, by simp only [appGraph, hT, hq, hθ]; rfl, rfl⟩
    have hUnG : ∀ f c g θ, L.υ.lookup f = some c → L.ψ.lookup f = some g →
        (L.θs.lookup f).getD [] = θ → ∀ fuel vs res,
        unintEvalAt noGraph O R.program fuel (L.fn f) θ vs = .Ok res →
        ∃ w j B, CodeTy O R L g w ∧ codesAt (linkCT O cd R L) g (codesT O R.program cd) j = some B ∧ B w ∧
          fapply noGraph O R.program fuel w vs = .Ok res ∧
          ∃ gc, appGraph cd O R L (codesT O R.program cd) (dataOf r) c = some gc ∧ gc [] = .Ok (.IntV j) ∧
            j = cd (interpTy R (L.fn f) θ) (interpAt R (L.fn f) θ) := by
      intro f c g θ hc hg hθ fuel vs r hr
      unfold unintEvalAt at hr
      by_cases hpos : fuel ≤ 0
      · simp [hpos] at hr
      simp only [hpos, ite_false, InputRead.program] at hr
      split at hr
      · next f0 tps0 ps b hl =>
        obtain ⟨T, hw, hcd, B, hB, hb, gc, hgc, hgcv⟩ := hUnI f c g θ hc hg hθ hl
        split at hr
        · next bs hbs =>
          exact ⟨_, _, B, hcd, hB, hb, by rw [hw, fapply_interp hpos hbs]; exact hr, gc, hgc, hgcv, rfl⟩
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
          ∀ fuel vs, unintEvalAt noGraph O R.program fuel (L.fn f) θ vs = .Stuck → ∀ ks k vs',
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
      have hne (hw : ∀ i, lookup_interpretation R.interps (L.fn f) θ ≠ .Ok i) : L.θs.lookup f ≠ none := by
        intro hθs
        rw [hθs, Option.getD_none] at hθ
        subst hθ
        obtain ⟨rfl, -⟩ := htp0 hθs
        obtain ⟨ps0, b0, hmi0⟩ := hit.2.1 (L.fn f) _ hfm
        obtain ⟨i0, hl⟩ := lookup_interpretation_some hmi0
        exact hw _ hl
      have hoff (hw : ∀ i, lookup_interpretation R.interps (L.fn f) θ ≠ .Ok i) (on : ByResults.on) :
          L.qfTy (erase (interpTy R (L.fn f) θ)) = false := by
        obtain ⟨θ', hθs⟩ := Option.ne_none_iff_exists'.mp (hne hw)
        rw [hθs, Option.getD_some] at hθ
        subst hθ
        exact PerLink.mono (O := O) (R := R) on _ _ hθs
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
        have hft := (hit.2.2 (L.fn f) tps T hfm θ ps b hmi hlen.1).1
        have hht := (hit.2.2 (L.fn f) tps T hfm θ ps b hmi hlen.1).2.1
        have hcd : CodeTy O R L g (interpAt R (L.fn f) θ) := by
          rw [hw]
          refine codeTy_of_typed happ (funTyped_plain hO hft) fun hlo E => ?_
          have hfn : isFnTy (tyAt (tps.zip θ) T) = true := by
            rw [← isFnTy_plainTy, Option.some.inj hxT]; rfl
          rw [erase_plainTy]
          exact has_type_erase_isFn hO hTW hfn (fnOk_spec (by rwa [hθ] at htot)
            ((loose_erase (erase_plainTy _)).symm.trans hlo)) hht E
        have hfa : fapply noGraph O R.program fuel (interpAt R (L.fn f) θ) vs = .Stuck := by
          rw [hw]
          simp only at hst
          split at hst
          · next bs hbs => rw [fapply_interp hpos hbs]; exact hst
          · next hbs => exact fapply_interp_stuck hpos hbs
          · cases hst
        obtain ⟨B, hj, hb⟩ := codesAt_cd (linkCT_takes (O := O)) (O := O) (cd := cd) hdT (interpAt R (L.fn f) θ)
        exact hAppS g ks k hk _ hcd _ B hj hb vs vs' hHas hvks fuel hfa
      | Stuck =>
        have hw : interpAt R (L.fn f) θ = stuckV R.ctors R.sorts (erase (interpTy R (L.fn f) θ)) := by
          simp only [interpAt, hl, interpTy]
        rw [hw]
        exact appGraph_stuckV hO hTW hCC.1 hgT hdT (hoff (by simp [hl])) vs'
      | OutOfFuel =>
        have hw : interpAt R (L.fn f) θ = stuckV R.ctors R.sorts (erase (interpTy R (L.fn f) θ)) := by
          simp only [interpAt, hl, interpTy]
        rw [hw]
        exact appGraph_stuckV hO hTW hCC.1 hgT hdT (hoff (by simp [hl])) vs'
    have hUn : ∀ f c g, (L.sig R).unints f = some (c, g) → ∀ fuel vs res,
        unintEval noGraph O R.program fuel f vs = .Ok res →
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
        unintEvalAt noGraph O R.program fuel f θ vs = .Ok res →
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
        obtain ⟨⟨ps, pts, rt, hfl, hnd, -⟩, -, hTs, hU⟩ := gfInfo_spec hi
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
        obtain ⟨⟨ps, pts, rt, hfl, hnd, -⟩, -, hTs, hU⟩ := gfInfo_spec hi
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
    have hAppSem := app_link_sem (cd := cd) (CT := linkCT O cd R L) hO hTW hCC rfl hdm hψ hψr hgtc hwac
      hC.ctorInj (dataFo_link L R)
    have hGFs : SemCalls (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (L.sig R) (codesT O R.program cd)
        (CodeTy O R L) (linkCT O cd R L) :=
      ⟨hGFs0, hAppSem, fun f g hfg => by
          obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hfg
          obtain rfl : q.1 = f := by simpa using List.find?_some hq
          have hm := List.mem_of_find?_eq_some hq
          obtain ⟨gg, ff, -, -, h1, h2, -, h3⟩ := nf_graph_check (cd := cd) (O := O)
            (C := codesT O R.program cd) (D := dataOf r) hnfnd.1 hm (hnfnd.2 _ hm)
          refine ⟨gg, ff, h1, h2, fun vs v hv => ?_⟩
          obtain ⟨b, hb, hbi⟩ := h3 vs
          cases b with
          | false => exact hb
          | true => exact absurd ⟨v, hv⟩ (hbi.mp rfl),
        fun u c g ks k h hk fuel vs vs' v hHas hvks hv => by
        simp only [Link.sig] at h
        split at h
        · next c0 g0 hc hg hθ =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          unfold unintSem at hv
          by_cases hpos : fuel ≤ 0
          · simp [hpos] at hv
          simp only [hpos, ite_false, InputRead.program] at hv
          split at hv
          · next f0 tps0 ps b hl =>
            obtain ⟨T, hw, hcd, B, hB, hb, gc, hgc, hgcv⟩ :=
              hUnI u _ _ [] hc hg (by rw [(plainFn_spec hθ).2]; rfl)
                (by rw [(plainFn_spec hθ).1]; exact hl)
            split at hv
            · next bs hbs =>
              obtain ⟨hkr, r', rr, gg, hgg, hggv⟩ := hAppSem _ ks k hk _ hcd _ B hB hb vs vs' hHas hvks
                fuel v (by rw [hw, apply_interp hpos hbs]; exact hv)
              exact ⟨hkr, r', rr, _, gc, hgc, hgcv, gg, hgg, hggv⟩
            · cases hv
            · cases hv
          · cases hv
          · cases hv
        · cases h⟩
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
      obtain ⟨u, hut, huk⟩ := (typingAt_iff (show (primK b0).noFn = true by cases b0 <;> rfl)).mp
        (hat.1.resolve_right fun ⟨_, _, _, _, ho, _⟩ => absurd ho.1 (by simp [refChainB_isFnTy hrs]))
      have hu := witV0_of_has hO (refChainB_kept hrs) (refChain_types hO hTW T b0 rs hrs hut).1
      obtain rfl : v' = u := vk_primLike_eq (primK_primLike b0) huk
      obtain rfl := trV_inj_kept hu hv htr
      exact hut
    -- the closed lambdas that the link names by constants
    have hlc : ∀ p ∈ L.lm, lamCheck R L p = true := by
      intro p hp
      have h := hfnT
      simp only [fnTCheck, Bool.and_eq_true, List.all_eq_true] at h
      have h' := h.1.1 p (hLlm ▸ hp)
      rcases hLL with rfl | rfl
      · exact (congrFun ((lamCheck_inBs R _ _).trans (lamCheck_refs R L0 [] L0.rf)) p).trans h'
      · exact (congrFun ((lamCheck_inBs R _ _).trans (lamCheck_refs R L0 _ _)) p).trans h'
    -- the lambdas that are those of their constants up to the names of the variables they bind
    have hlrc : ∀ p ∈ L.lr, lrCheck R L p = true := by
      have h := hfnT
      simp only [fnTCheck, Bool.and_eq_true, List.all_eq_true] at h
      rcases hLL with rfl | rfl
      · exact fun p hp =>
          (congrFun ((lrCheck_inBs R _ _).trans (lrCheck_refs R L0 [] L0.rf)) p).trans (h.2.2.2 p hp)
      · exact fun p hp =>
          (congrFun ((lrCheck_inBs R _ _).trans (lrCheck_refs R L0 _ _)) p).trans (h.2.2.2 p hp)
    have hLams : ∀ c ps0 b0 k, (L.sig R).lams c = some (ps0, b0, k) →
        letsIn ps0 ((L.sig R).lamDefs c) = true ∧ ∀ vs ws,
        List.Forall₂ (fun p v => ∃ w, lookup_var vs p.1 = .Ok w ∧
          LamArgV (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L) c p.1 w v)
          ((L.sig R).lamArgs c) ws →
        ∃ (h0 : Id) (Ts : List Ty) (U : Ty) (vs2 : List Binding),
          (L.lm.lookup c <|> (L.lc.lookup c <|> L.lf.lookup c)) = some (ps0, b0, h0) ∧
          L.appTy R h0 = some (.FunctionType Ts U) ∧
          LamWf R (L.laCtx R c ((L.la.lookup c).getD []))
            (letsE ((L.sig R).lamDefs c) (.Lambda ps0 b0)) (.FunctionType Ts U) ∧
          LamWf R (L.laCtx R c ((L.la.lookup c).getD [])) (.Lambda ps0 (letsE ((L.sig R).lamDefs c) b0)) (.FunctionType Ts U) ∧
          (∀ p ∈ L.laCtx R c ((L.la.lookup c).getD []), ∃ a, lookup_var vs p.1 = .Ok a) ∧
          EnvRel (fun T a b => SelfT O R.program T a ∧
            chainCodeT O R.program T a = chainCodeT O R.program T b) (L.laCtx R c ((L.la.lookup c).getD [])) vs vs2 ∧
          ∀ f, FunPlain O R (.FunctionType Ts U) f ∧
              (ByResults.on → PerS O R.program (erase (.FunctionType Ts U)) f f) →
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
                (decArgs (L.decs O cd R c ((L.la.lookup c).getD [])) ws)))))) ∧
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
      replace hws : List.Forall₂ (fun p v => ∃ w, lookup_var vs p.1 = .Ok w ∧
        LamArgV (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L) c p.1 w v)
          ((L.la.lookup c).getD []) ws := hws
      generalize has : (L.la.lookup c).getD [] = as at hws hwit hnd hgr hwf hwf' ⊢
      -- the values decoded from the codes of the captured values have the codes of these
      have hdec := lamArgs_dec (O := O) (cd := cd) hCC.1 hC.ctorInj
        (cloSorts_spec hψ (cloSorts_ok L R)) hwit hws
      have hrel : EnvRel (fun T a b => SelfT O R.program T a ∧
          chainCodeT O R.program T a = chainCodeT O R.program T b) (L.laCtx R c as) vs
          (zipB (as.map Prod.fst) (decArgs (L.decs O cd R c as) ws)) := by
        intro x T hx
        obtain ⟨p, hp, rfl, hTp⟩ := ibVarTy_map hx
        obtain ⟨d, ⟨u, hu, hc⟩, hd⟩ := lookup_zipB hdec hnd p hp
        refine .inl ⟨u, d, hu, hd, ?_⟩
        rcases hc with ⟨-, T0, hT0, htc, hcs⟩ | ⟨g, hs, hcd, j, hcu, hcv⟩
        · obtain rfl : T = T0 := by rw [← hTp, hT0]; rfl
          exact ⟨htc.selfT, chainCodeT_eq hcs⟩
        · rcases hwit p hp with ⟨hn', -⟩ | ⟨g', Ts', U', hg', hA, hlt⟩
          · rw [hs] at hn'; cases hn'
          · have hgg : g = g' := Option.some.inj (hs.symm.trans hg')
            subst hgg
            obtain ⟨T0, hAT, hfu, -, hsu⟩ := hcd
            rw [hA] at hAT
            cases hAT
            obtain rfl : T = .FunctionType Ts' U' := by rw [← hTp, hlt]; rfl
            refine ⟨CVal.selfT ⟨hfu.2, hsu⟩, ?_⟩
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
        obtain ⟨B0, hB0, hb0⟩ := codesAt_cd (linkCT_takes (O := O)) (O := O) (cd := cd) (R := R) (L := L) (h := h0)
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
      obtain ⟨hf, hc⟩ := lamWf_letsFn hO hTW (PerLink.res (L := L)) hwf hwf' hb hrel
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
        obtain ⟨hf, m, v', hv', hc⟩ := lamWf_val hO hTW (PerLink.res (L := L)) hwf hb hrel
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
      have hf := (lamWf_val hO hTW (PerLink.res (L := L)) hwf1 hb hrel hev).1
      have hf1 := (lamWf_val hO hTW (PerLink.res (L := L)) hwf1 hb hrel (clo ps1 b1)).1
      obtain ⟨hf0, m, v', hv', hc⟩ := lamWf_val hO hTW (PerLink.res (L := L)) hwf hb hrel (clo ps0 b0)
      refine h _ hf ?_
      rw [letsFn_eq hO (ds := []) hv']
      refine Eq.trans (chainCodeT_eq (.trans
        (.step ⟨CVal.selfT ⟨hf.1.2, hf.2⟩, CVal.selfT ⟨hf1.1.2, hf1.2⟩, .inr (ev_lam_tys hsc1 tys [] _)⟩)
        (.step ⟨CVal.selfT ⟨hf1.1.2, hf1.2⟩, CVal.selfT ⟨hf0.1.2, hf0.2⟩, .inr
          (Inox.Alpha.lamAlpha_ev ha fun x h1 h0 => (Inox.Canon.lookup_sort_trim h1 vs).trans
            (Inox.Canon.lookup_sort_trim h0 vs).symm)⟩))) hc
    have hLam : LamOk (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L)
        noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program := by
      intro c ps b k hl env ws hws fuel v hv
      obtain ⟨h1, v', h2, -⟩ := hLam' c ps b k hl env ws hws fuel v hv
      exact ⟨h1, v', h2⟩
    have hLamC : ValuesOk (linkCT O cd R L) (L.sig R) (codesT O R.program cd) (CodeTy O R L)
        noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program := ⟨hLam, valKinds_graph hO hTW htys, typs_graph htysA⟩
    have hfacts' : ∀ n : Int, ∀ f ∈ R.facts, f.Holds O R.program n (Env.Env [] bs) := by
      intro n f hf
      rcases List.mem_append.mp hf with hf | hf
      · exact varFacts_hold hO hTW hvsO hbs n f hf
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
          | none =>
            cases hfk : L.fk R T with
            | some _ => exact typed_of_fk (B := True) (hv2.imp_right fun h => ⟨h, trivial⟩) hfk
            | none => exact typed_of_not_fun' hv2 (hpd p.1 T hT (by simpa using hft) hsk hfk)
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
      obtain ⟨n2, hn2⟩ := finalOf_refines hO hRsp R hTW e0 _ _ _ (hfacts' n1) (ctx_hold hO hTW hvsO hbs) hn1
      rw [← hfe]
      exact inlineCalls_truth hO hRsp hTW _ hn2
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
      obtain ⟨v, hv⟩ := named_of_keys hO hTW (L.wits R) L.ω hp (List.mem_map.mpr ⟨_, hm, rfl⟩)
      refine ⟨v, List.mem_flatMap.mpr ⟨.Forall ps body, ?_, ?_⟩⟩
      · exact mem_exs hq (conjNegs_topEx he)
      · simp only [witsC, wits, List.mem_append]
        exact .inl hv
    have hAWsub : List.Sublist (AW.map Prod.fst) ((L.wkeys R).map Prod.fst) :=
      flatMap_sub fun e _ => witsC_sub O (L.wits R) L.ω _ e
    have hnd' := of_decide_eq_true hnd
    have hwkN : ((L.wkeys R).map Prod.fst).Nodup := hnd'
    have hgkF : ∀ k ∈ L.gkeys R, k.2 = .IntegerType := by
      rintro ⟨y, T⟩ hk
      have := (hgk _ hk).1
      revert this; cases T <;> simp
    have hAWnd : (AW.map Prod.fst).Nodup := hAWsub.nodup hnd'
    have hAWty : ∀ p ∈ AW, ∃ T, (p.1, T) ∈ L.wkeys R ∧ AWitV O R.program (L.wits R).ek p.2 T := by
      intro p hp
      obtain ⟨e, he, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨T, hT, hw⟩ := witsC_ty hO hTW (L.wits R) L.ω _ e rfl p hp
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
      flatMap_sub fun e _ => witsC_sub O (L.wits R) L.ωg _ e
    have hAWgnd : (AWg.map Prod.fst).Nodup := hAWgsub.nodup (List.nodup_append.mp hgnd').2.1
    have hAWgty : ∀ p ∈ AWg, ∃ T, (p.1, T) ∈ L.gkeys R ∧ AWitV O R.program (L.wits R).ek p.2 T := by
      intro p hp
      obtain ⟨e, he, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨T, hT, hw⟩ := witsC_ty hO hTW (L.wits R) L.ωg _ e rfl p hp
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
    have hgwN : ∀ k ∈ L.gkeys R, (L.wkeys R).lookup k.1 = none := by
      intro k hk
      cases hw : (L.wkeys R).lookup k.1 with
      | none => rfl
      | some U =>
        obtain ⟨b, hb, -⟩ := lookup_of_mem hk
        have := hwg _ _ hw
        rw [hb] at this; cases this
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
        (FunPlain O R T v ∧ (R.loose T = false → ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true))) ∧
          g y = if isFunArrow T then L.fnVal x (cd (L.xCodeTy R x) v)
            else tdWrap (L.td.lookup y) T (lowerQ R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ (L.ds R) (L.fk R) T v) := by
      intro x T y hx hy
      obtain ⟨v, hv1, hv2⟩ := bind_lookup_typed R.vars vs bs hbs hvsI x T hx
      exact ⟨v, hv1, hv2, by simp only [g, queryVal, hy, hx, hv1]⟩
    -- the refinements of results of calls that the lowering assumes hold, and the functions
    -- whose bodies assume none are lowered without them
    have hRef : Inox.Lowered.RefsOk noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
        (codesT O R.program cd) (CodeTy O R L) (L.sig R) (linkCT O cd R L) := by
      have hDc : dataCheck (dataOf r) = true := by
        have hsrc2 := hsrc
        simp only [sourceCheck, Bool.and_eq_true] at hsrc2
        exact hsrc2.1.1.1.1
      have hDo := dataOk_of_check hDc
      intro f xs y pred hr
      rw [show (L.sig R).urefs = L.ur from rfl] at hr
      rcases hLur with h0 | h0
      · rw [h0] at hr; cases hr
      · rw [h0] at hr
        intro c g ks k hu hg
        refine ⟨fun ts hts => uguard_total hts fun t _ g k T hf =>
          ⟨_, _, _, tysGraph_appGraph htys t g k T hf⟩, fun fuel vs v hHas hv => ?_⟩
        obtain ⟨bs, hbs, hp, hof, hgd⟩ := ref_holds (cd := cd) hO hRsp hTW hCC.1 hgtc
          (cloSorts_spec hψ (cloSorts_ok L R)) hit hυ
          hψ hDo (foData_of_check hDc) hdm hC.ctorInj h0
          (fun _ _ _ _ _ _ t _ g k T hf => tysGraph_appGraph htys t g k T hf)
          f xs y pred hr c g ks k hu hg fuel vs v hHas hv
        refine ⟨bs, hbs, hp, fun t ht => ?_, hgd⟩
        obtain ⟨f', ps, B, hfd, -⟩ := refsOf_spec hr
        have hψg : L.ψ.lookup f = some g := by
          simp only [Link.sig] at hu
          split at hu
          · next hg' _ => cases hu; exact hg'
          · cases hu
        exact rtyp_graph hO hTW htys hfd hψg hg ht (hof _ _ _ hfd)
    -- under partial functions, the graph gets stuck where the applications and the calls of
    -- uninterpreted functions of the input do
    have hPS : Inox.Lowered.PartialOk noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
        (linkProgram R r L0) (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) := by
      intro hp
      have hpt : R.total = false := by
        cases ht : R.total
        · rfl
        · simp [InputRead.program, partialFns, ht] at hp
      refine ⟨by simp [Link.sig, hpt], hAppS, fun f c g h => ?_, fun f θ c g h => ?_, ?_⟩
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
      · intro f g ks k h fuel tps tenv vs hHas hs
        simp only [Link.sig] at h
        split at h
        · rename_i g0 u Ts U hl hi
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have hm := Inox.Lowered.mem_of_lookup hl
          obtain ⟨-, hT, hυc, hmc, hcs0, hfp0, hlm0, hlc0, hlf0, hty0, -, -⟩ :=
            gfCheck_spec (hgfnd.2 _ hm)
          exact ⟨_, gf_graph hgfnd.1 hm hi hT hυc hmc hcs0 hfp0 hlm0 hlc0 hlf0 hty0,
            gfFn_stuck hO hTW hi (has_primKs (gfInfo_spec hi).2.2.1 hHas) hs⟩
        · cases h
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
        exact constOk_link hcsc h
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
    -- the lemmas of the input, whose bodies are lowered to those of the query
    have hSrc : Source noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
        (linkProgram R r L0) (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) := by
      have hValL : ∀ (E' : Env) B (Γ : Id → Option (Expr × LK)) env e e' k fuel v,
          EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
            (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B Γ env E'
            (linkCT O cd R L) →
          Inox.Lowered.lowersCheck (L.sig R).lemSig 1000 Γ e e' k = true →
          feval noGraph O R.program fuel env e = .Ok v →
          Has (L.sig R).kinds (CodeTy O R L) k v ∧
            ∃ v', VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L) ∧
              ∃ B' : Int, ∀ m, B' ≤ m →
                feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
                  m E' e' = .Ok v' := by
        intro E' B Γ env e e' k fuel v hEo hlc hev
        obtain ⟨hh, v', rv, B', hm⟩ := Inox.Lowered.lowers_eval0_lemSig hO hTW hC hApp hUn hUnT
          hGF hLamC hInl hMerge hPS hSrcL rfl fuel.toNat
          ((Inox.Lowered.lowers_sound _ 1000).1 _ _ _ _ hlc) _ env _ hEo fuel
          (Int.self_le_toNat fuel) _ hev
        exact ⟨hh, v', rv, max fuel B', hm⟩
      refine { hSrcL with ans := fun _ _ _ _ _ _ _ h => (by cases h), lem := ?_ }
      intro f g ks hfl vs vs' hHas hvrs tps tps' tenv tenv' n rr h m hm
      have hmem : (f, g, ks) ∈ L.lemPairs R := by
        simp only [Link.sig, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hfl
        obtain ⟨g0, hg0, ⟨ks0, U0⟩, hks, he⟩ := hfl
        cases he
        exact List.mem_filterMap.mpr ⟨(f, g), Inox.Lowered.mem_of_lookup hg0, by simp [hks]⟩
      have hlc := hLlem
      unfold lemsCheck at hlc
      rw [← hFb0] at hlc
      simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
        List.isEmpty_iff] at hlc
      rcases hlc with hlc | ⟨⟨hlp, -⟩, hpp⟩
      · simp [Link.lemPairs, hlc] at hmem
      have hok := qLow_okU (S := (L.sig R).lemSig) (prs := L.predPairs R)
        (U := L.lemU R) (Di := fun _ p => (L.sig R).lemSig.holdsP p) (Ps := R.funs)
        (Pqs := r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L0))
        (Itop := fun _ _ => True) (leaf := npLeaf (L.sig R).lemSig) (Gq := fun _ _ => false) hO
        (fun p hp => (hpp p hp).1) (fun _ _ => rfl)
        (fun p hp => by
          obtain ⟨e, he, hen⟩ := (hpp p hp).2
          rw [← beq_iff_eq.mp hen]
          exact hGe e he)
        (fun γ env env' hI b e e' hl f hf => by
          obtain ⟨B, hEo⟩ := hI.2
          have hLw := (Inox.Lowered.lowers_sound _ 1000).1 _ _ _ _ (npLeaf_pqLeaf hl)
          have hSat : ∀ S : Inox.Lowered.LSig, S.at S.tenv = S := fun S => by cases S; rfl
          rw [← hSat (L.sig R).lemSig] at hLw
          exact Inox.Lowered.lowers_truth_lemSig hO hTW hC hApp hUn hUnT hGF hLamC hInl hMerge hPS
            hSrcL (Θ := (L.sig R).tenv) hLw hEo (tyOk_nil _ _) hf)
        (fun _ _ _ _ _ h => by simp at h) hValL
        (fun γ env env' hI e γb body h => unfoldQ_ok (fun _ _ => rfl) hValL γ env env' hI e γb body
          (lemU_unfoldQ h))
      exact lemmaPairs_sound hO hok (fun p hp => (hlp p hp).1) (fun _ _ => rfl)
        (fun p hp => by
          obtain ⟨e, he, hen⟩ := (hlp p hp).2
          rw [← beq_iff_eq.mp hen]
          exact hGe e he) hmem hHas hvrs tps tps' tenv tenv' h hm
    -- the calls of the lemmas of the query come from calls of the lemmas of the input that hold,
    -- by the converse of the lowering of their bodies
    have hLemB : partialFns R.program = true →
        BackExtra (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
          (linkProgram R r L0) (L.sig R).lemSig (codesT O R.program cd) (CodeTy O R L)
          (linkCT O cd R L) →
        ∀ f g ks, (L.sig R).lemmas f = some (g, ks) → ∀ tps tps' tenv tenv' vs vs',
          Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) →
          VKs (L.sig R).cmap (codesT O R.program cd) ks vs vs' (linkCT O cd R L) →
          ∀ m q, fcall (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
            m g tps' tenv' vs' = .Ok q → ∃ N, ∀ n, N ≤ n →
            Inox.FMono.leafT (fcall noGraph O R.program n f tps tenv vs) (fun t penv =>
              if n ≤ 0 then .OutOfFuel else if Inox.FMono.propForm t then
                ftruth noGraph O R.program (n - 1) penv t else .Stuck) = .Ok true := by
      intro hpS hX f g ks hfl tps tps' tenv tenv' vs vs' hHas hvrs m q h
      have hValL : ∀ (E' : Env) B (Γ : Id → Option (Expr × LK)) env e e' k fuel v,
          EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
            (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B Γ env E'
            (linkCT O cd R L) →
          Inox.Lowered.lowersCheck (L.sig R).lemSig 1000 Γ e e' k = true →
          feval noGraph O R.program fuel env e = .Ok v →
          Has (L.sig R).kinds (CodeTy O R L) k v ∧
            ∃ v', VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L) ∧
              ∃ B' : Int, ∀ m, B' ≤ m →
                feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
                  m E' e' = .Ok v' := by
        intro E' B Γ env e e' k fuel v hEo hlc hev
        obtain ⟨hh, v', rv, B', hm⟩ := Inox.Lowered.lowers_eval0_lemSig hO hTW hC hApp hUn hUnT
          hGF hLamC hInl hMerge hPS hSrcL rfl fuel.toNat
          ((Inox.Lowered.lowers_sound _ 1000).1 _ _ _ _ hlc) _ env _ hEo fuel
          (Int.self_le_toNat fuel) _ hev
        exact ⟨hh, v', rv, max fuel B', hm⟩
      have hmem : (f, g, ks) ∈ L.lemPairs R := by
        simp only [Link.sig, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hfl
        obtain ⟨g0, hg0, ⟨ks0, U0⟩, hks, he⟩ := hfl
        cases he
        exact List.mem_filterMap.mpr ⟨(f, g), Inox.Lowered.mem_of_lookup hg0, by simp [hks]⟩
      have hlc := hLlem
      unfold lemsCheck at hlc
      rw [← hFb0] at hlc
      simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
        List.isEmpty_iff] at hlc
      rcases hlc with hlc | ⟨⟨hlp, -⟩, hpp⟩
      · simp [Link.lemPairs, hlc] at hmem
      have hok := qLow_okU (S := (L.sig R).lemSig) (prs := L.predPairs R)
        (U := L.lemU R) (Di := fun _ p => (L.sig R).lemSig.holdsP p) (Ps := R.funs)
        (Pqs := r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L0))
        (Itop := fun _ _ => True) (leaf := npLeaf (L.sig R).lemSig) (Gq := fun _ _ => false) hO
        (fun p hp => (hpp p hp).1) (fun _ _ => rfl)
        (fun p hp => by
          obtain ⟨e, he, hen⟩ := (hpp p hp).2
          rw [← beq_iff_eq.mp hen]
          exact hGe e he)
        (fun γ env env' hI b e e' hl f hf => by
          obtain ⟨B, hEo⟩ := hI.2
          have hLw := (Inox.Lowered.lowers_sound _ 1000).1 _ _ _ _ (npLeaf_pqLeaf hl)
          have hSat : ∀ S : Inox.Lowered.LSig, S.at S.tenv = S := fun S => by cases S; rfl
          rw [← hSat (L.sig R).lemSig] at hLw
          exact Inox.Lowered.lowers_truth_lemSig hO hTW hC hApp hUn hUnT hGF hLamC hInl hMerge hPS
            hSrcL (Θ := (L.sig R).tenv) hLw hEo (tyOk_nil _ _) hf)
        (fun _ _ _ _ _ h => by simp at h) hValL
        (fun γ env env' hI e γb body h => unfoldQ_ok (fun _ _ => rfl) hValL γ env env' hI e γb body
          (lemU_unfoldQ h))
      have H := backHyps_lemSig hO hTW hC hApp hUn hUnT hGF hLamC hInl hMerge hPS hpS hSrcL hX
      exact lemLow_lem_back hO H hok (fun p hp => (hpp p hp).1)
        (fun p hp => by
          obtain ⟨e, he, hen⟩ := (hpp p hp).2
          rw [← beq_iff_eq.mp hen]
          exact hGe e he) (fun p hp => (hlp p hp).1)
        (fun p hp => by
          obtain ⟨e, he, hen⟩ := (hlp p hp).2
          rw [← beq_iff_eq.mp hen]
          exact hGe e he) hmem hHas hvrs tps tps' tenv tenv' h
    have hBase : (L.sig R).urefs ≠ [] →
        BaseSound noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (linkProgram R r L0)
          (codesT O R.program cd) (CodeTy O R L)
          (L.sig R) (linkCT O cd R L) := fun _ =>
      base_sound hO hTW hFb hC (fun f o g ks k h _ => hGf f o g ks k (rfuns_funs h).1) (hSrc.base fun f o x h => (rfuns_funs h).1) hApp hUn hUnT hGF hLamC hInl hPS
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
        hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS rfl (sigOk_of_check hDo hFo hS') hEq
        (fun {T B E v u w'} hv hB hu hw => by
          cases repV_det hu (repV_own v)
          exact lower_vhL (fns := R.funs) (is := R.interps) (eqm := _) hO hTW hdm (hLrefs ▸ hRCw)
            (codesT_all (O := O) (P := R.program) cd) (ownReps_plain codesT_plain) _ v
            (Nat.lt_succ_self _) _ T B E (Nat.lt_succ_self _) hv hB w' hw)
        (fun _ _ _ _ hd ht hvr => vk_of_vr_df codesT_plain (Cd := CodeTy O R L) (sig_plain L R)
              (fun _ _ h => codeTy_clo h) (dsorts_notRich (tps := []) hd)
          hvr (dsorts_has (tps := []) hO hTW (fun _ _ _ _ _ _ _ => trivial) hd rfl ht)
          (.noClo (dsorts_noCloT (tps := []) hO hTW hd rfl ht)))
        (fun _ _ _ hd ht => dsorts_has (tps := []) hO hTW (fun _ _ _ _ _ _ _ => trivial) hd rfl ht)
      rw [hI0, ← hLrefs]
      exact invLow_of_own (K := (L.sig R).cmap) this
    -- as do those of the lowerings of the values of the sorts lowered along the types of their fields
    have hILA : L.kdOk R = true → InvLowA O R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ L.kdom
        (OfTy R.ctors R.sorts) R.program (programWithR (dataOf r) (L.refinements R) r.equations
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
      intro s g hg hd T E w hw hres hof _ E1 y
      obtain ⟨E2, hw2⟩ := has_type_adt_resolved hO hTW _ T E w (Nat.lt_succ_self _) hw hres
      exact invLowW_sound (C := codesT O R.program cd) (Cd := CodeTy O R L) hO hTW hBI hIH hF hC
        hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS rfl (sigOk_of_check hDo hFo hS') hEq
        s g hg E2 w _ hw2 (kdom_has hkd hd (fun _ _ _ _ _ _ => trivial) hof) (kdom_vk hC.ctorInj codesT_plain hkd hd (rep_self hof))
        (fun B hB => tyEq_eq _ _ _ hB ▸ kdom_hasV hFo hrm hkd hd (rep_self hof)) E1 y
    have hRCA : RefCtorsA R.funs R.ctors R.sorts (dataOf r) (L.sig R).ctors (L.refinements R)
        (invLowFnA R r L0) L.kdom := by
      have ht := htyped
      simp only [typedCheck, Bool.and_eq_true] at ht
      have h := ht.1.2.1
      rw [hLc, hLrefs, hLkd] at h
      exact refCtorsA_of (dom := L.kdom) h fun _ _ h => kdom_mem h
    -- and those with function values in their fields
    have hILF : L.kfOk R = true → InvLowA O R.ctors R.sorts cd (L.sig R).ctors L.τ L.τs L.μ L.kfdom
        (fun A v => CVal O R.program (erase A) v) R.program (programWithR (dataOf r) (L.refinements R) r.equations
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
      intro s g hg hd T E w hw hres hof hcv E1 y
      obtain ⟨E2, hw2⟩ := has_type_adt_resolved hO hTW _ T E w (Nat.lt_succ_self _) hw hres
      have hw2 := has_type_adt_env hTW hw2 (.Env [] [])
      exact invLowW_sound (C := codesT O R.program cd) (Cd := CodeTy O R L) hO hTW hBI hIH hF hC
        hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS rfl (sigOk_of_check hDo hFo hS') hEq
        s g hg (.Env [] []) w _ hw2 (fnK_code hO hTW (fnK_kfdom hkd hd) hof hcv
          (.inl ⟨[], .ADTType s [], rfl, rfl, hw2⟩))
        (fnK_vk hC.ctorInj (fnK_kfdom hkd hd) (fun F g ps b e h => by
          obtain ⟨_, hB0, hb0⟩ := codesAt_cd (linkCT_takes (O := O)) (O := O) (cd := cd) (R := R) (L := L) (h := g)
            (T := F) (cgFn_dTy h) (.ClosureV ps b e)
          exact vk_code_of hB0 hb0) (rep_self hof))
        (fun B hB => tyEq_eq _ _ _ hB ▸ fnK_hasV hFo hrmF (fnK_kfdom hkd hd)
          (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hrmF _ (kfdom_mem hd))).1 (rep_self hof)) E1 y
    have hvsT' := noInput_typed (AW := AW) (sk := sk) hO hTW hTQ htyped hlinkL hLc hLrefs hLμ hLτ hLτs hLed hLfg hLkd hLkf hLfnT hLp0
      hFb0 hg2 hDH hC hKp hRCw (invLow_of_all hIL) hfkT
      (dataOk_of_check (by simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) (foData_of_source hsrc) hILA hILF hnd' hAWty hAWadt
    have hbodies := noInput_bodies hsrc hlinkL hLp0 hFb0 hGsome (fun p hp => by
      obtain ⟨c0, ps0, b0, h0⟩ := p
      exact (lcCheck_spec (hlcc _ hp)).2.2.2.2.2.2.2.2.2.1) hlfc
    -- the functions that are marked so have bodies that can't get stuck, or the graph answers them
    have hSafe : ∀ p ∈ (freeSigs r).zip (freeBodies R r L0), p.1.safe = true →
        (p.1.app = false ∧ p.1.fail = false ∧
          appGraph cd O R L (codesT O R.program cd) (dataOf r) p.1.name = none ∧
          (splitRefs p.2).1 = [] ∧
          HasTy (dataOf r) (sigsR r) p.1.params (splitRefs p.2).2 p.1.ret ∧
          safeB (dataOf r) (sigsR r) p.1.params (splitRefs p.2).2 = true) ∨
          AnswersNS (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (dataOf r) p.1 := by
      intro p hp hs
      have h := (hfree p hp).1
      simp only [hs, Bool.not_true, Bool.false_or, safeFree] at h
      rcases Bool.or_eq_true_iff.mp h with ht | h
      · right
        have hsrc' := hsrc
        simp only [sourceCheck, Bool.and_eq_true] at hsrc'
        have hnd := (sigOk_of_check (dataOk_of_check hsrc'.1.1.1.1) (foData_of_check hsrc'.1.1.1.1)
          hsrc'.1.1.1.2).nodup
        rw [sigsR, List.map_append] at hnd
        exact answersNS_of_total hcsc htysA (List.nodup_append.mp hnd).2.1 (List.of_mem_zip hp).1 ht
      left
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨hA, hFl⟩, hAn⟩, hr⟩, hk⟩, hi⟩, hsb⟩ := h
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk
      have hsrc' := hsrc
      simp only [sourceCheck, Bool.and_eq_true] at hsrc'
      refine ⟨hA, hFl, hAnsL _ hAn, hr, ?_, hsb⟩
      rw [kind_spec hk]
      exact infer_sound (dataOk_of_check hsrc'.1.1.1.1) (foData_of_check hsrc'.1.1.1.1) _ _ _ k
        (hi.trans hk)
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
        have h0 := (hfree _ hp).2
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
        have hGs := hGsome
        rw [hinst] at hGs
        rw [hinst]
        let : FunTyping := mkTyping (linkHs R r L0)
        refine appSig_mk hO (by unfold linkProgram programWithR; rfl) hsA hps0 ?_
          (noFun_app (L0.refinements R) hD hF (freeBodies R r L0) hsrc'.1.1.1.2 hs (by simp [hsA])
            .NoFunctionEquality) ?_ ?_
        · rcases hg : appGraph cd O R L (codesT O R.program cd) (dataOf r) s.name with _ | g
          · rfl
          exfalso
          rcases hGs _ (fun h0 => Option.some_ne_none g (hg.symm.trans h0)) (hgfs s hs (.inl hsA)) with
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
              (lowHasV_link (foData_of_source hsrc) hrmF) hres _ v hv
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
          obtain ⟨vs1, hs1, hc1⟩ := sameArgs_of_trV (fun v v' A hA h1 h2 he =>
            (trV_canonD hD h1 h2 (foV_qArg hD hSD v A hA h1)
              (foV_qArg hD hSD v' A hA h2)).mp he)
            (fun A hA' => by
              have := hAs A hA'
              revert this
              cases A <;> simp) h1 h2 he
          exact wrapF_congr ((appFun_congr argsRel_argsW hs1).trans (appFun_congr_canonD argsRel_argsW
            (show canonDs (.IntV j :: vs1) = canonDs (.IntV j :: vs') by simp only [canonDs, hc1])))
      · cases hps
    -- the functions that say where applications of function values fail do so in that typing
    have hFailS : ∀ s ∈ freeSigs r, s.fail = true →
        FailSig (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) s := by
      intro s hs hsF
      have hD := dataOk_of_check hsrc'.1.1.1.1
      have hF := foData_of_check hsrc'.1.1.1.1
      obtain ⟨b, hp⟩ := exists_zip_left hbodies.1.symm hs
      have h : failSigOk r L s = true := by
        simpa [hsF] using (hfree _ hp).2
      simp only [failSigOk, Bool.and_eq_true, Bool.not_eq_true',
        List.any_eq_false, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hret, hsA⟩, hnψ⟩, hnψr⟩, hnυ⟩, hnmg⟩, hncs⟩, hnfp⟩, hSD, hps⟩ := h
      split at hps
      · next As B As' hps0 =>
        simp only [Bool.and_eq_true, List.all_eq_true] at hps
        obtain ⟨hAA, hAs⟩ := hps
        cases Inox.Lowered.tysEqB_eq hAA
        have hGs := hGsome
        rw [hinst] at hGs
        rw [hinst]
        let : FunTyping := mkTyping (linkHs R r L0)
        refine failSig_mk (B := B) (by revert hret; cases s.ret <;> simp) ?_
          (noFun_app (L0.refinements R) hD hF (freeBodies R r L0) hsrc'.1.1.1.2 hs (by simp [hsF])
            .NoFunctionEquality) hsA hps0 ?_ ?_
        · rcases hg : appGraph cd O R L (codesT O R.program cd) (dataOf r) s.name with _ | g
          · rfl
          exfalso
          rcases hGs _ (fun h0 => Option.some_ne_none g (hg.symm.trans h0)) (hgfs s hs (.inr hsF)) with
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
          obtain ⟨vs1, hs1, hc1⟩ := sameArgs_of_trV (fun v v' A hA h1 h2 he =>
            (trV_canonD hD h1 h2 (foV_qArg hD hSD v A hA h1)
              (foV_qArg hD hSD v' A hA h2)).mp he)
            (fun A hA' => by
              have := hAs A hA'
              revert this
              cases A <;> simp) h1 h2 he
          exact wrapF_congr ((appFun_congr argsRel_argsW hs1).trans (appFun_congr_canonD argsRel_argsW
            (show canonDs (.IntV j :: vs1) = canonDs (.IntV j :: vs') by simp only [canonDs, hc1])))
      · cases hps
    -- the witnesses are the values of the variables of the query that witness them
    have hW : ∀ e ∈ Link.exs R, ∀ p ∈ witsC noGraph O R.program (L.wits R) L.ω (Env.Env [] bs) e,
        WitL (L.sig R).cmap (codesT O R.program cd) (Env.Env [] bs') p (L.wits R) L.ω (linkCT O cd R L)
          (witInst (L.sig R) (exDK (L.witDK R) e)) := by
      intro e he p hp
      have hpA : p ∈ AW := List.mem_flatMap.mpr ⟨e, he, hp⟩
      obtain ⟨T, hT, hwv0⟩ := witsC_ty hO hTW (L.wits R) L.ω _ e rfl p hp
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
      have hwkT : (linkCT O cd R L).wk.lookup p.1 = some T := lookup_nodup hnd' hT
      have hct : L.witCodeTy R p.1 = T := by simp [Link.witCodeTy, lookup_nodup hnd' hT]
      rw [hct] at hl
      rcases witTyOk_cases hc with ⟨hek, hc⟩ | ⟨k0, hek, -⟩
      rotate_right
      · obtain ⟨vars, ht⟩ := awit_el hO hTW hek hwv
        refine ⟨_, by simpa only [env_vars] using hl, fun T' k hT' hk => ?_, fun hn => ?_⟩
        · rw [hwkT] at hT'; cases hT'
          rw [hek] at hk; cases hk
          exact witEl_vk (cd := cd) hdm hC hek (witEl_ofTy hO hTW hek ht)
        · rw [hn T hwkT] at hek; cases hek
      rw [witLow_none hek] at hl
      have hvr0 := (awit_vh (K := (L.sig R).cmap) (cd := cd) (CT := linkCT O cd R L) (C := codesT O R.program cd) hO hTW hdm hRCw
        (codesT_code (O := O) (P := R.program) cd) (ownReps_plain codesT_plain) hwv hek hc
        (lowerT_low R.ctors R.sorts cd (L.sig R).ctors T p.2)).1
      refine ⟨_, by simpa only [env_vars] using hl, fun T' k hT' hk => (by
          rw [hwkT] at hT'; cases hT'; rw [hek] at hk; cases hk), fun _ => ⟨hvr0.elim vk_any_of_vr And.left,
        .inr ⟨fun T' g' hT' hg => ?_, fun s tps i hT' hd hcl => ?_, fun U k hcv =>
          collV_lowT hcv⟩⟩⟩
      · have hTe : (L.wkeys R).lookup p.1 = some T' := hT'
        rw [lookup_nodup hnd' hT] at hTe
        cases hTe
        have hvr := hvr0.resolve_right fun ⟨_, _, _, h⟩ => by
          obtain ⟨_, _, _, h'⟩ := awit_clo hO hTW (witFnKind_shape hg).1 hwv
          rw [h'] at h; simp [CollV] at h
        exact vk_of_vr_df codesT_plain
          (Cd := { code := fun _ w => ∃ ps b e, w = .ClosureV ps b e }) (sig_plain L R)
          (fun _ _ h => h) rfl hvr (.code (awit_clo hO hTW (witFnKind_shape hg).1 hwv))
          (by have := df_witFn (K := (L.sig R).ctors) hT' hg (v := p.2); rwa [hct] at this)
      have hTe : (L.wkeys R).lookup p.1 = some (.ADTType s tps) := hT'
      rw [lookup_nodup hnd' hT] at hTe
      cases hTe
      have hvr := hvr0.resolve_right fun ⟨_, _, _, h⟩ => by
        obtain ⟨E, ht⟩ := awit_has hO hTW hwv
        exact collV_not_adt hO hTW h ht
      rcases hwv0 with hw | ⟨s0, tps0, E, hs0, -, ht, hE⟩ | ⟨hs, -⟩ | ⟨_, hk⟩ | ⟨hk, -⟩
      · simp [WitV, WitV.WitV0, keptTy] at hw
      · cases hs0
        rcases Option.or_eq_some_iff.mp hd with hd | ⟨-, hd⟩
        · -- a value of a sort of `dsorts` is of its type whatever the type parameters are
          by_cases hds : dataWit (L.sig R) s tps = true
          swap
          · simp [dataWitI, hds] at hd
          rw [dataWitI_eq hds] at hd
          cases hd
          simp only [dataWit, Bool.and_eq_true] at hds
          exact vk_of_vr_df codesT_plain (Cd := CodeTy O R L) (sig_plain L R) (fun _ _ h => codeTy_clo h)
            (dsorts_notRich hds.1) hvr (dsorts_has hO hTW (fun _ _ _ _ _ _ _ => trivial) hds.1 hcl ht) (.noClo (dsorts_noCloT hO hTW hds.1 hcl ht))
        unfold exDK at hd
        split at hd
        · cases hd
        next hne =>
        obtain ⟨tys, vars⟩ := E
        obtain rfl : tys = [] := hE fun f tps es he => by
          cases tps with
          | nil => rfl
          | cons T Ts => exact absurd he (hne f T Ts es)
        obtain ⟨hh, hdf⟩ := witDK_of_has_type hO hTW hψ hd hcl ht
        exact vk_of_vr_df codesT_plain (sig_plain L R)
          (fun g w h => codeTy_clo (CodeTyE.codeTy g w h)) (witDK_notRich hd) hvr hh (hdf cd)
      · rcases hs with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      · cases p.2 <;> simp [CollV] at hk
      · rw [hek] at hk; cases hk
    -- the variables of the query that typing symbols type are lowerings of values of their types
    have hTV : Inox.TypedTerms.QueryTyped (dataOf r) O R.program (L.sig R).cmap
        (codesT O R.program cd) (linkCT O cd R L)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs')
        (Inox.TypedTerms.qVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
        R.query (R.CallsTyped O L.outer)
        (Inox.TypedTerms.witGroups R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
        (DepGraph O R r L (appGraph cd O R L (codesT O R.program cd) (dataOf r))) := by
      have hV : ∀ q A, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup q = some A →
          ∃ w, lookup_var bs' q = .Ok w ∧ HasV (dataOf r) w A := fun q A hA =>
        have hmq := Inox.Lowered.mem_of_lookup hA
        ⟨_, hl' q (List.mem_map.mpr ⟨_, hmq, rfl⟩), forall₂_mapP_mem g hvs' _ hmq⟩
      have hin := Inox.TypedTerms.inputVars_typed hSolIn hbs
      refine ⟨⟨bs, Inox.TypedTerms.qVarsTyped_low hEnv hin hV, ?_, ?_, ⟨L.witBs O R bs, fun g g0 k T δ h0 hf => by
          rw [← hinBs]; exact typingD_graph htysA h0 hf⟩⟩, fun w hw => ?_⟩
      · have h := (hWI bs hbs).2.2
        rcases hLL with rfl | rfl <;> exact h
      · obtain ⟨-, bs0, hbs0, hq⟩ := hSolIn
        rw [hbs] at hbs0; cases hbs0
        exact hq
      · obtain ⟨ps, hps, rfl⟩ := List.mem_map.mp hw
        obtain ⟨q, hq, hps⟩ := List.mem_flatMap.mp hps
        obtain ⟨e, he, hpe⟩ := List.mem_filterMap.mp hps
        obtain ⟨N, hN⟩ := hFin q hq
        obtain ⟨ps', body, rfl, hF⟩ := conjNegs_false hN he
        cases hpe
        obtain ⟨hp, -⟩ := witness_spec hO (forall_false hO hF)
        have hex := mem_exs hq (conjNegs_topEx he)
        exact Inox.TypedTerms.witGroup_typed hO hTW hCgW
          (fun _ _ _ _ hd hcl ht =>
            ⟨dsorts_has hO hTW (fun _ _ _ _ _ _ _ => trivial) hd hcl ht, dsorts_noCloT hO hTW hd hcl ht⟩) hEnv hin hV
          ((Inox.Local.pht_capture_iff hO hTW).mp hp)
          (fun p hp => (hW _ hex p (by
            simp only [witsC, wits, List.mem_append]; exact .inl hp)))
          ((keysIn_link hwkN _ hex).mono fun k hk => by
            simp only [witKeysP, witKeysC, witKeys, List.mem_append]; exact .inl hk)
    -- the application that a call of an uninterpreted function is lowered to is answered only where
    -- the call has a value
    have hUnR : AppRefl noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
          (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) →
        UnintRefl noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (L.sig R)
          (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) := by
      intro hAR
      have key : ∀ f c g θ, L.υ.lookup f = some c → L.ψ.lookup f = some g →
          (L.θs.lookup f).getD [] = θ →
          ∃ gc j, appGraph cd O R L (codesT O R.program cd) (dataOf r) c = some gc ∧
            gc [] = .Ok (.IntV j) ∧ ∀ ks k, (L.sig R).apps g = some (ks, k) →
            ∀ vs vs', Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) →
            VKs (L.sig R).cmap (codesT O R.program cd) ks vs vs' (linkCT O cd R L) →
            ∃ gg, appGraph cd O R L (codesT O R.program cd) (dataOf r) g = some gg ∧
              ∀ v, gg (.IntV j :: vs') = .Ok v →
                ∃ n u, unintEvalAt noGraph O R.program n (L.fn f) θ vs = .Ok u := by
        intro f c g θ hc hg hθ
        obtain ⟨gc, hgc, hgcv, hS⟩ := hUnGS f c g θ hc hg hθ
        refine ⟨gc, _, hgc, hgcv, fun ks k hk vs vs' hH hV => ?_⟩
        have stuck : unintEvalAt noGraph O R.program 1 (L.fn f) θ vs = .Stuck →
            ∃ gg, appGraph cd O R L (codesT O R.program cd) (dataOf r) g = some gg ∧
              ∀ v, gg (.IntV (cd (interpTy R (L.fn f) θ) (interpAt R (L.fn f) θ)) :: vs') = .Ok v →
                ∃ n u, unintEvalAt noGraph O R.program n (L.fn f) θ vs = .Ok u := fun hst => by
          obtain ⟨gg, hgg, hs⟩ := hS 1 vs hst ks k vs' hk hH hV
          exact ⟨gg, hgg, fun v hv => by rw [hs] at hv; cases hv⟩
        rcases hl : lookup_interpretation R.interps (L.fn f) θ with i | _ | _
        · obtain ⟨f0, tps0, ps, b⟩ := i
          obtain ⟨T, hw, hcd, B, hB, hb, -⟩ := hUnI f c g θ hc hg hθ hl
          obtain ⟨gg, hgg, h⟩ := hAR g ks k hk _ hcd (.IntV _)
            (fun _ _ _ _ => ⟨_, B, rfl, hB, hb⟩) vs vs' hH hV
          refine ⟨gg, hgg, fun v hv => ?_⟩
          obtain ⟨n, u, hu⟩ := h v hv
          have hpos : ¬ n ≤ 0 := fun hn => by
            simp only [hw, interpClosure] at hu
            rw [fapplyA, dite_eq_left hn] at hu; cases hu
          refine ⟨n, u, ?_⟩
          rw [hw] at hu
          simp only [unintEvalAt, hpos, ite_false, InputRead.program, hl]
          rcases hbs : bind_all ps vs with bs | _ | _
          · rw [fapply_interp hpos hbs] at hu; exact hu
          · rw [fapply_interp_stuck hpos hbs] at hu; cases hu
          · exact absurd hbs (bind_all_ne_oof ps vs)
        · exact stuck (by simp [unintEvalAt, InputRead.program, hl])
        · exact absurd hl (lookup_interpretation_ne_oof _ _ _)
      rintro f θ c g (⟨rfl, h⟩ | h)
      · simp only [Link.sig] at h
        split at h
        · next c0 g0 hc hg hp =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hfn, hθ⟩ := plainFn_spec hp
          have := key f c0 g0 [] hc hg (by rw [hθ]; rfl)
          rwa [hfn] at this
        · cases h
      · simp only [Link.sig] at h
        split at h
        · next n hn =>
          obtain ⟨rfl, hθ⟩ := fkey_spec hn
          split at h
          · next c0 g0 hc hg =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact key n c0 g0 θ hc hg (by rw [hθ]; rfl)
          · cases h
        · cases h
    have hSim : LinkSim noGraph (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
        R.program (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) := by
      refine ⟨fun {Γ e e' k} h {B env env'} hE _ fuel v hv => ?_, hApp, eqK_link hO hKp, hLamC,
        fun h B env env' hE hTy fuel v hv => ?_,
        fun hN _ _ _ _ _ h _ _ _ hE hTy _ hs => lowers_stuckV hO hC hN hSrc hLamC hMerge h hE hTy hs,
        fun hAR f θ c g hf => hUnR hAR f θ c g hf⟩
      swap
      · obtain ⟨h1, v', h2, B', -, h3⟩ := lowers_eval hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC
          hInl hRef hMerge hBase hPS fuel.toNat h B _ _ hE hTy fuel (Int.self_le_toNat fuel) _ hv
        exact ⟨h1, v', h2, max fuel B', h3⟩
      obtain ⟨h1, v', h2, B', -, h3⟩ := lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC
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
      obtain ⟨-, hw0⟩ := (witV_kept rfl).mp (awit_witV (fun U h => ((L.wits R).ek_wit U h).1) hwv rfl)
      cases v <;> first | exact ⟨_, rfl⟩ | simp at hw0
    have hwpre : ∀ y T, (L.wkeys R).lookup y = some T → L.pre y = none := fun y T h => by
      have hk := hwk _ (Inox.Lowered.mem_of_lookup h)
      simp only [beq_iff_eq] at hk
      exact hk.1
    obtain ⟨hAWv, hAWd⟩ := aw_values (cd := cd) (CT := linkCT O cd R L) (C := codesT O R.program cd) hO hTW hdm hRCw
      (codesT_code cd) (ownReps_plain codesT_plain) (V := varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (fun p hp T' hT => by
        have hc := hvars _ hp
        simpa only [hwpre _ _ hT, hT] using hc)
      (fun T k v hk hv => witEl_vk (cd := cd) (O := O) hdm hC hk hv) hnd' hAWty hAWadt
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
        hAWv hAWd hAWadt hCgW
        (fun y T hy => by simp only [List.lookup_append, hAWgnone y (hwg y T hy), Option.or_none])
        hLamC
    have hLV : ∀ c ps b h, L.lc.lookup c = some (ps, b, h) →
        (∀ p ∈ (L.la.lookup c).getD [], occurs_free p.1 (.Lambda ps b) = true ∧
          L.ωg.any (·.2 == p.2) = false ∧ L.capOk R c p = true) →
        LamVar (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) ((L.sig R).lamKind c)
          .IntV (L.lcCode O cd R c ps b h (((L.la.lookup c).getD []).map Prod.fst)) bs' c ps b h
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
        show Result.Ok (queryVal _ _ _ _ _ _ _ _ _ _ c) = _
        simp only [queryVal, hpre, hAWnone c hnw, hnw, hΓ, hlk, Link.lcCode, List.map_map]; rfl
    have hLVF : ∀ c ps b h, L.lm.lookup c = some (ps, b, h) →
        (∀ p ∈ (L.la.lookup c).getD [], occurs_free p.1 (.Lambda ps b) = true ∧
          L.ωg.any (·.2 == p.2) = false ∧ L.capOk R c p = true) →
        LamVar (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) ((L.sig R).lamKind c)
          (mkClo h (Inox.Lowered.fnParams ps.length))
          (L.lcCode O cd R c ps b h (((L.la.lookup c).getD []).map Prod.fst)) bs' c ps b h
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
        show Result.Ok (queryVal _ _ _ _ _ _ _ _ _ _ c) = _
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
        have hgv : ∀ {c : Id} {as : List (Id × Id)}, (∀ q ∈ as, LaOk R r L c q) →
            (all = true ∨ ∀ q ∈ as, ∀ q' ∈ L.ωg, ¬ q'.2 = q.2) →
            ∀ q ∈ as, lookup_var bs' q.2 = .Ok (laVal cd R r L bs (AW ++ AWg) q) := by
          intro c as hwit hng q hq
          rcases hwit q hq with ⟨hψq, -, ⟨hpn, ⟨hpq, hwq, T, hTq⟩ | ⟨⟨q', hq', hqe⟩, hgq⟩⟩ |
              ⟨hpq, hTk, T, hTq⟩⟩ |
            ⟨g0, -, -, hψq, -, -, -, -, hpq, hwq, -, -, T, hTq⟩ |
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
            rw [hl]
            exact congrArg _ (queryVal_laVal_wit hψq hpq hwq (by
              rw [List.lookup_append, hAWgnone q.2 (hwg q.2 _ hwq), Option.or_none]))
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
        obtain ⟨h1, v', h2, B', -, h3⟩ := lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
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
        · exact absurd hsc Bool.false_ne_true, fun hy hv => hCanX bs' hl' _ _ hy hv,
      @fun e y h hc fuel v hv => by
        unfold codeLow at hc
        obtain ⟨hlc, hsc⟩ := Bool.and_eq_true_iff.mp hc
        obtain ⟨h1, v', h2, B', -, h3⟩ := lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
          hLamC hInl hRef hMerge hBase hPS rfl fuel.toNat
          ((lowers_sound _ 1000).1 _ _ _ _ hlc) _ _ _ hEnv fuel (Int.self_le_toNat fuel) _ hv
        have h4 := hσ _ _ _ (le_max_right (max fuel B') 1) (h3 _ (le_max_left _ _))
        simp only [fevalA, env_vars] at h4
        refine ⟨v', h4, h1, h2, ?_⟩
        obtain ⟨ps, b, e', j, B, rfl, rfl, hj, hB⟩ := vk_code_clo h2
        rcases standsFor_codesAt hj hB with ⟨T, hT, rfl⟩ | ⟨hqf, -⟩
        · obtain ⟨-, c, hcd, -⟩ := hCC
          rw [hcd]
          simp only [hT]
        · -- the variable of the query for a variable of the input
          rw [show L.qfTy (erase ((L.appTy R h).getD .UnitType)) = true from hqf] at hsc
          simp only [Bool.not_true, Bool.false_or] at hsc
          split at hsc
          · next x =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hsc
            obtain ⟨⟨⟨hpre, hψx⟩, hyo⟩, hTx⟩ := hsc
            obtain ⟨Tx, hTx, hft⟩ := (Option.any_eq_true _ _).mp hTx
            simp only [fevalA, env_vars] at hv
            obtain ⟨T, hyt⟩ := Option.isSome_iff_exists.mp hyo
            have hl := h4.symm.trans
              (hl' y (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hyt, rfl⟩))
            replace hl : Value.IntV j = g y := by injection hl
            simp only [g, queryVal, hpre, hTx, hv, hft, ite_true] at hl
            unfold Link.fnVal at hl
            simp only [hψx, Link.xCodeTy] at hl
            split at hl
            · simp [mkClo] at hl
            · exact hl
          · cases hsc⟩
    refine ⟨bs', hbs', hEnv, hl', hvs', hvsT', ?_,
      freeOk_of_bodiesApp _ (dataOk_of_check hsrc'.1.1.1.1) (foData_of_check hsrc'.1.1.1.1)
        hsrc'.1.1.1.2 hbodies hDisp hFailS (freeSigs_ord hfo.2.1) hSafe, (fun env => by
        have hty0 : L0.guardSyms R r = L.guardSyms R r := by rcases hLL with rfl | rfl <;> rfl
        rw [hty0]
        exact guardsOk_link hO hTW hTQ (dataOk_of_check hsrc'.1.1.1.1) (foData_of_check hsrc'.1.1.1.1) hlinkL hLrefs hLp0 hFb0 hRCw hIL hC hRCA hILA env),
        hTV, Inox.TypedTerms.lowerTruth_of hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef
          hMerge hBase hPS,
        hLemB,
        linkTyped_link (dataOk_of_check hsrc'.1.1.1.1) hO hTW hTQ hlinkL hLrefs hLp0 hFb0 hLc hLμ
          hRCw hIL (by rcases hLL with rfl | rfl <;> exact ⟨(capInj_link hC).1, (capInj_link hC).2⟩), hSide, hSim, hLift, ⟨_, _, hEnv⟩, hLV, hLVF⟩
    intro q' hq'
    obtain ⟨Nt0, hNt0⟩ := fuel_all _ (typings_hold hO hTW hBI hIH hbs hvsI0)
    obtain ⟨Np0, hNp0⟩ := fuel_all _ (pathTypings_hold hO hTW (refsHeld hO hD) hVO)
    have hNt : ∀ e ∈ R.heldFacts, ∃ m,
        ftruth noGraph O R.program m (.Env [] bs) e = .Ok true := by
      intro e he
      simp only [InputRead.heldFacts, List.mem_append] at he
      rcases he with (he | he) | he
      · exact ⟨Nt0, Inox.FMono.ftruth_of_bool (hNt0 e he Nt0 (Int.le_refl _))⟩
      · exact ⟨Np0, Inox.FMono.ftruth_of_bool (hNp0 e he Np0 (Int.le_refl _))⟩
      · exact hFin e he
    have hLS : ∀ e', (∃ B' : Int, ∀ f, B' ≤ f → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
        (linkProgram R r L0) f (Env.Env [] bs') (lamSub L e') = .Ok (.BoolV true)) →
        ∃ N : Int, ∀ m, N ≤ m → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
          (linkProgram R r L0) m (Env.Env [] bs') e' = .Ok (.BoolV true) := by
      intro e' ⟨B', hB'⟩
      exact ⟨max B' 1, fun m hm => hσ e' m _ (le_trans (le_max_right _ _) hm)
        (hB' m (le_trans (le_max_left _ _) hm))⟩
    -- the conjunct that the constraints of the input are lowered to, under the typings
    have hLow : Inox.Lowered.LowSound noGraph (L.sig R) (L.ctx R) O R.program (Env.Env [] bs)
        (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs') := by
      intro e e' h fuel b hv
      obtain ⟨-, v', hvk, B', -, hev⟩ := lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl
        hRef hMerge hBase hPS rfl fuel.toNat h _ _ _ hEnv fuel
        (Int.self_le_toNat fuel) _ hv
      rw [show v' = .BoolV b from any_prim hvk rfl] at hev
      exact ⟨max fuel B', hev⟩
    have hCS := Inox.Lowered.truthSound_of_truth hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef
      hMerge hBase hPS hEnv (tyOk_nil _ _)
    have hBxR : BoolsOk (boolExpr R.funs) noGraph O R.program := fun _ he _ _ _ hv =>
      boolExpr_eval hO he (Inox.Truth.feval_sound_guarded hO hTW hv)
    have hbl : ∀ e, boolExpr R.funs e = true → ∀ fuel,
        ftruth noGraph O R.program fuel (Env.Env [] bs) e = .Ok true →
        feval noGraph O R.program fuel (Env.Env [] bs) e = .Ok (.BoolV true) :=
      fun e he fuel hf0 => Inox.FMono.ftruth_bool hf0 fun v hv => hBxR e he fuel _ v hv
    have hFS := falseSound_of hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase
      hPS rfl hCgW
      (fun s tps i vars v hd hcl ht =>
        has_cd_mono CodeTyE.codeTy (fun _ h => h) (witDK_of_has_type hO hTW hψ hd hcl ht).1)
      (X := Link.exs R) rfl hEnv (fun e he p hp => (hW e he p hp).mono fun _ _ _ h => witDK_inst h)
      (keysIn_link hwkN)
    have hX : ∀ c ∈ (lowerInputs R).head?, ∀ e, (e = c ∨ ∃ es, c = .PropAnd es ∧ e ∈ es) →
        Inox.Lowered.NegIn (Link.exs R) e := by
      intro c hc e he
      rw [lowerInputs_head] at hc
      have hcR := List.mem_of_mem_head? hc
      refine ⟨fun qs b h => ?_, fun f tps es h => ?_⟩ <;>
      · subst h
        refine mem_exs hcR ?_
        rcases he with rfl | ⟨es, rfl, he⟩
        · simp [topEx]
        · simp only [topEx, List.mem_flatMap]
          exact ⟨_, he, by simp [topEx]⟩
    have hDS := dataTruthSound_of hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase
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
        Inox.Lowered.RefTruthSound noGraph (rfm (L.sig R)) Γ O R.program env
          (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) env'
    have hRfR : ∀ qbs, RfOk (fun S => lowerForallR S L.lamCode qbs 1000) := fun _ Γ B env env' h1 h2 =>
      refTruthSound_of hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase
        hPS hTr h1 h2
    have hIn : ∀ rfm, RfOk rfm → ∀ f tps es ps qs b tparams fuel, (L.sig R).inl f = some (ps, .Forall qs b) →
        (L.sig R).inlT f = some tparams → TysAt (L.sig R).tenv tps tps →
        ftruth noGraph O R.program fuel (Env.Env [] bs) (.FunctionInvocation f tps es) = .Ok true →
        ∃ E m, ftruth noGraph O R.program m E (.Forall qs b) = .Ok true ∧
          Inox.Lowered.TruthSound noGraph ((L.sig R).at (tparams.zip tps)) (inlineCtx (L.ctx R) ps es) O
            R.program E (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs') ∧
          (((L.sig R).at (tparams.zip tps)).tenv = [] →
            Inox.Lowered.DataTruthSound noGraph ((L.sig R).at (tparams.zip tps)) (lowM R r L)
              (inlineCtx (L.ctx R) ps es) O R.program E (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs') ∧
            Inox.Lowered.RefTruthSound noGraph (rfm ((L.sig R).at (tparams.zip tps)))
              (inlineCtx (L.ctx R) ps es) O R.program E (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs')) ∧
          Inox.Lowered.LowSound noGraph ((L.sig R).at (tparams.zip tps)) (inlineCtx (L.ctx R) ps es) O
            R.program E (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs') := by
      intro rfm hrfm f tps es ps qs b tparams fuel hf ht hθ he
      obtain ⟨bs2, m, hE2, hTy2, hb⟩ := Inox.Lowered.inline_env hInl (fun _ _ _ _ => rfl) hO hf ht hθ
        (by simp [Inox.FMono.propForm]) hEnv (tyOk_nil _ _) he
      refine ⟨_, m, hb, ?_, ?_, ?_⟩
      · exact Inox.Lowered.truthSound_at hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC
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
          exact dataTruthSound_of hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC
            hInl hRef hMerge hBase hPS rfl hUp' hQd
            (wraps_wf hO (progData_programWithR _ _ _ _ _) hwl) rfl hE2
        · exact hrfm _ _ _ _ rfl hE2
      · intro e e' h fuel b0 hv
        obtain ⟨-, v', hvk, B', -, hev⟩ := Inox.Lowered.lowers_eval hO hTW hF hC hGn hSrc hApp hUn
          hUnT hGF hLamC hInl hRef hMerge hBase hPS fuel.toNat h _ _ _ hE2 hTy2
          fuel (Int.self_le_toNat fuel) _ hv
        rw [show v' = .BoolV b0 from any_prim hvk rfl] at hev
        exact ⟨max fuel B', hev⟩
    -- constraints whose first one holds, with the negated quantifiers in it witnessed, and whose
    -- typings and other ones are true
    let ConsOk (gs cs : List Expr) : Prop :=
      (∀ c ∈ cs.head?, ∀ e, (e = c ∨ ∃ es, c = .PropAnd es ∧ e ∈ es) →
        Inox.Lowered.NegIn (Link.exs R) e) ∧
      (∀ c ∈ cs.head?, ∃ fuel, ftruth noGraph O R.program fuel (Env.Env [] bs) c = .Ok true) ∧
      ∀ p ∈ gs ++ cs.tail, ∃ fuel,
        feval noGraph O R.program fuel (Env.Env [] bs) p = .Ok (.BoolV true)
    have hInC : ConsOk (typings R) (lowerInputs R) := by
      refine ⟨hX, fun p hp => hFin p (List.mem_of_mem_head? (by rwa [lowerInputs_head] at hp)),
        fun p hp => ?_⟩
      rcases List.mem_append.mp hp with hp | hp
      · exact ⟨Nt0, hNt0 p hp Nt0 (Int.le_refl _)⟩
      · obtain ⟨hpt, hpb⟩ := lowerInputs_tail hp
        obtain ⟨f0, hf0⟩ := hFin p (List.mem_of_mem_tail hpt)
        exact ⟨f0, hbl p hpb f0 hf0⟩
    have hLowC : ∀ rf rc bn gs cs c', RefTruthSound noGraph rf (L.ctx R) O R.program (Env.Env [] bs)
          (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs') →
        Inox.Lowered.CallRefSound noGraph rc (L.sig R) (L.ctx R) O R.program (Env.Env [] bs)
          (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) (Env.Env [] bs') →
        ConsOk gs cs →
        Inox.Lowered.lowerC (L.sig R) L.lamCode (lowM R r L) rf rc bn (boolExpr R.funs)
          (fun qs Γ => wctxK (L.witDK R) Γ (L.wits R) L.ω qs) 1000 (L.ctx R) gs cs = some c' →
        ∃ N : Int, ∀ m, N ≤ m → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') c' = .Ok (.BoolV true) :=
      fun rf rc bn gs cs c' hRT hRC hcs hc' =>
        Inox.Lowered.lowerC_eval hO hLow hCS hDS hRT hRC hbl hFS hcs.1 hc' hcs.2.1 hcs.2.2
    have hLowF : ∀ q', lowerOk R L (lowM R r L) q' = true → ∃ N : Int, ∀ m, N ≤ m →
        feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') q' =
          .Ok (.BoolV true) := by
      intro q' hlowC
      simp only [lowerOk] at hlowC
      split at hlowC
      · next c' hc' =>
        cases Inox.Lowered.exprEq_eq _ _ _ hlowC
        exact hLS q' (hLowC _ _ _ _ _ _ (Inox.Lowered.splitRf_sound hO (fun h => Bool.eq_false_iff.mpr fun hp => by simp [(hPS hp).1] at h) hCS (fun _ => hDS)
          (hRfR _ _ _ _ _ rfl hEnv) hLow hTW hBxR)
          (Inox.Lowered.callRc_sound hO (fun h => Bool.eq_false_iff.mpr fun hp => by simp [(hPS hp).1] at h) hTW (hIn _ (hRfR _)) hBxR) hInC hc')
      · cases hlowC
    have hLowQ : ∀ gs cs q', ConsOk gs cs → lowerConsW R r L (lowM R r L) gs cs q' = true → ∃ N : Int, ∀ m, N ≤ m →
        feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') q' =
          .Ok (.BoolV true) := by
      intro gs cs q' hcs hlowW
      have hTG := tysGraph_appGraph (cd := cd) (D := dataOf r) (O := O) (C := codesT O R.program cd) htys
      have hBy : ∀ rfm, RfOk rfm → lowerConsWBy rfm R L (lowM R r L) gs cs q' = true →
          ∃ N : Int, ∀ m, N ≤ m → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
            (linkProgram R r L0) m (Env.Env [] bs') q' = .Ok (.BoolV true) := by
        intro rfm hrfm hlowC
        simp only [lowerConsWBy] at hlowC
        split at hlowC
        · next c' hc' =>
          refine hLS q' (weakOk_true hO (fun g hs => ?_) 4 c' _ hlowC
            (hLowC _ _ _ _ _ _ (Inox.Lowered.splitRf_sound hO (fun h => Bool.eq_false_iff.mpr fun hp => by simp [(hPS hp).1] at h) hCS (fun _ => hDS)
              (hrfm _ _ _ _ rfl hEnv) hLow hTW hBxR)
              (Inox.Lowered.callRc_sound hO (fun h => Bool.eq_false_iff.mpr fun hp => by simp [(hPS hp).1] at h) hTW (hIn _ hrfm) hBxR) hcs hc'))
          obtain ⟨⟨g0, k, T⟩, hf⟩ := Option.isSome_iff_exists.mp hs
          exact ⟨_, hTG g g0 k T hf, fun v => ⟨_, rfl⟩⟩
        · cases hlowC
      simp only [lowerConsW, Bool.or_eq_true] at hlowW
      rcases hlowW with h | h
      · exact hBy _ (hRfR _) h
      · refine hBy _ (fun Γ B env env' h1 h2 => refTruthSound_or ?_ (hRfR _ Γ B env env' h1 h2)) h
        exact refTruthSoundG_of hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase
          hPS
          (guardUp_link hO hTW hTQ (dataOk_of_check (by
            simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hdm hC hrm hrmF hLrefs hTG htys
            (upOk_sub hUp (M' := lowM R r L) fun m hm => by
              unfold lowM at hm
              rw [← hLp0] at hm
              exact (List.mem_filter.mp hm).1)
            (fun s Ts s' hm => qdOf_wf hO (dataOk_of_check (by
              simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hLrefs s'
              (by unfold lowM at hm; simpa using (List.mem_filter.mp hm).2))
            (wraps_wf hO (progData_programWithR _ _ _ _ _) hwl) rfl rfl)
          h1 h2
    have hLowW : ∀ q', lowerOkW R r L (lowM R r L) q' = true → ∃ N : Int, ∀ m, N ≤ m →
        feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') q' =
          .Ok (.BoolV true) := fun q' h => hLowQ _ _ q' hInC h
    -- a quantifier that holds, anywhere in a proposition of the input
    have hLowE : ∀ e q', lowerQuant R r L (lowM R r L) e q' = true →
        (∃ fuel, ftruth noGraph O R.program fuel (Env.Env [] bs) e = .Ok true) →
        ∃ N : Int, ∀ m, N ≤ m →
          feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') q' =
            .Ok (.BoolV true) := by
      intro e q' h he
      simp only [lowerQuant, Bool.and_eq_true] at h
      obtain ⟨hs, h⟩ := h
      refine hLowQ [] [e] q' ⟨?_, ?_, ?_⟩ h
      · intro c hc e' he'
        simp only [List.head?_cons, Option.mem_some_iff] at hc
        subst hc
        rcases he' with rfl | ⟨es, rfl, -⟩
        · exact ⟨fun _ _ h => (by subst h; simp at hs), fun _ _ _ h => (by subst h; simp at hs)⟩
        · simp at hs
      · intro c hc
        simp only [List.head?_cons, Option.mem_some_iff] at hc
        exact hc ▸ he
      · simp
    -- a witness of a parameter of closed type of a negated quantifier is a value of that type, and is
    -- lowered to the variable of the query that witnesses it
    have hWit : ∀ bsX, EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
          (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) 0 (L.ctx R) (.Env [] bs)
          (.Env [] bsX) (linkCT O cd R L) →
        (∀ e ∈ Link.exs R, ∀ p ∈ witsC noGraph O R.program (L.wits R) L.ω (Env.Env [] bs) e,
          WitL (L.sig R).cmap (codesT O R.program cd) (Env.Env [] bsX) p (L.wits R) L.ω (linkCT O cd R L)
            (witInst (L.sig R) (exDK (L.witDK R) e))) → ∀ y T, (y, T) ∈ L.wkeys R → adtWitOk R L y = true → closedIn 100 [] T = true →
        ∃ v, (y, v) ∈ AW ∧ O.has_type R.program (.Env [] []) v T = true ∧
          EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap
            (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) 0 (L.witCtx R y T)
            (.Env [] (append_env [.Binding y v] bs)) (.Env [] bsX) (linkCT O cd R L) := by
      intro bsX hEnvX hWX y T hyw hadt hcl
      simp only [adtWitOk, List.any_eq_true] at hadt
      obtain ⟨q1, hq1, e1, he1, hqy⟩ := hadt
      obtain ⟨N1, hN1⟩ := hFin _ hq1
      obtain ⟨ps, body, rfl, hF1⟩ := conjNegs_false hN1 he1
      obtain ⟨hp1, -⟩ := witness_spec hO (forall_false hO hF1)
      simp only [List.any_eq_true, beq_iff_eq] at hqy
      obtain ⟨⟨y', Tk⟩, hm, hy'⟩ := hqy
      simp only at hy'
      subst hy'
      obtain ⟨v, hv⟩ := named_of_keys hO hTW (L.wits R) L.ω hp1 (List.mem_map.mpr ⟨_, hm, rfl⟩)
      obtain ⟨T0, E0, hk, -⟩ := named_typed hO hTW (L.wits R) L.ω hp1 hv
      have hex1 : Expr.Forall ps body ∈ Link.exs R :=
        mem_exs hq1 (conjNegs_topEx he1)
      have hpw : (y', v) ∈ witsC noGraph O R.program (L.wits R) L.ω (Env.Env [] bs) (.Forall ps body) := by
        simp only [witsC, wits, List.mem_append]
        exact .inl hv
      have hTe : ∀ U, (y', U) ∈ L.wkeys R → U = T := fun U hU => by
        have h1 := lookup_nodup hnd' hU
        rw [lookup_nodup hnd' hyw] at h1
        exact (Option.some.inj h1).symm
      have hTb : T = witKeyTy (baseTy T0) := by
        refine (hTe _ (List.mem_flatMap.mpr ⟨.Forall ps body, hex1, ?_⟩)).symm
        simp only [witKeysC, witKeys, List.mem_append]
        exact .inl hk
      obtain ⟨U, hU, hw⟩ := witsC_ty hO hTW (L.wits R) L.ω _ _ rfl _ hpw
      obtain rfl := hTe U (List.mem_flatMap.mpr ⟨.Forall ps body, hex1, hU⟩)
      have hvT : O.has_type R.program (.Env [] []) v U = true := by
        rcases hw with h | ⟨s, tps, E, -, -, ht, hE⟩ | ⟨-, vars, ht⟩ | ⟨_, hk⟩ | ⟨-, vars, ht⟩
        · exact witV_has_type hO hTW h
        · obtain ⟨tys, vars⟩ := E
          obtain rfl : tys = [] := hE (fun _ _ _ h => by cases h)
          exact has_type_closed hO hTW hcl ht
        · exact has_type_closed hO hTW hcl ht
        · exact collV_has_type hO hTW hk
        · exact has_type_closed hO hTW hcl ht
      have hTT : baseTy U = U := by
        rw [hTb]; unfold witKeyTy
        split
        · exact baseTy_witTy _
        · exact baseTy_baseTy _
      refine ⟨v, List.mem_flatMap.mpr ⟨_, hex1, hpw⟩, hvT, envOk_wctxK hO hTW hCgW
        (fun s tps i vars v hd hcl ht =>
        has_cd_mono CodeTyE.codeTy (fun _ h => h) (witDK_of_has_type hO hTW hψ hd hcl ht).1)
        (ps := [.Param y' U]) (vs := [v]) (bs := [.Binding y' v]) (E := .Env [] []) rfl hEnvX
        (params_have_types_single hTW hvT) (by simp [param_ids, bind_all])
        (fun p1 hp1' => by rw [named_single hp1']; exact (hWX _ hex1 _ hpw).mono fun _ _ _ h => witDK_inst (e := .Forall _ _) h)
        fun x V z k hx hwv => ?_⟩
      simp only [List.mem_singleton, Param.Param.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      obtain rfl : x = z := by simpa [List.lookup] using (witVar_cases hwv).1
      rw [hTT]
      have hlk := lookup_nodup hnd' hyw
      exact ⟨fun _ => hlk, .of hlk⟩
    -- and so the typing symbols of the types of the paths of witnesses hold of these, which the graph
    -- reads where the types mention them
    have hWA : ∀ bsX, EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
          (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) 0 (L.ctx R) (.Env [] bs)
          (.Env [] bsX) (linkCT O cd R L) →
        (∀ e ∈ Link.exs R, ∀ p ∈ witsC noGraph O R.program (L.wits R) L.ω (Env.Env [] bs) e,
          WitL (L.sig R).cmap (codesT O R.program cd) (Env.Env [] bsX) p (L.wits R) L.ω (linkCT O cd R L)
            (witInst (L.sig R) (exDK (L.witDK R) e))) →
        ∀ g e, witTypedAsm R L g e = true → ∃ N : Int, ∀ m, N ≤ m →
          feval_boolA (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
            (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bsX)
            (.FunctionInvocation g [] [e]) = .Ok true := by
      intro bsX hEnvX hWX g e hwa
      have hTG := tysGraph_appGraph (cd := cd) (D := dataOf r) (O := O) (C := codesT O R.program cd) htys
      obtain ⟨y, T1, hyw, hadt, hcl1, hpa⟩ := witTypedAsm_spec hwa
      obtain ⟨v, hvA, hv1, hEnvW⟩ := hWit bsX hEnvX hWX y T1 hyw hadt hcl1
      have hVW : ∀ E : List Binding, lookup_var E y = .Ok v →
          ∀ x T0, (R.only y T1).vars.lookup x = some T0 → ∃ v, lookup_var E x = .Ok v ∧
            O.has_type R.program (.Env [] E) v ((R.only y T1).tyOf x T0) = true := by
        intro E hE x T0 hxT
        obtain ⟨rfl, rfl⟩ : x = y ∧ T0 = T1 := by
          simp only [InputRead.only, List.lookup] at hxT
          split at hxT
          · next h => exact ⟨by simpa using h, by simpa using hxT.symm⟩
          · cases hxT
        exact ⟨v, hE, has_type_open (E := E) hTW hcl1 hv1⟩
      rcases hpa with hpa | ⟨hyv, hpa⟩
      · obtain ⟨g0, k, T, p, k', hf, hpT, hl, hkk, hkT⟩ := pathTypedIn_spec hpa
        obtain ⟨-, u, hu, hut⟩ := pathTy_eval (R := R.only y T1)
          (bs := append_env [.Binding y v] bs) hO hTW (hVW _ (lookup_single_append _ _ _)) 1000 p T hpT
        obtain ⟨-, u', hvku, B', -, hev⟩ := lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
          hLamC hInl hRef hMerge hBase hPS rfl 0
          (Inox.Lowered.lower_lowers 1000 hl) _ _ _ hEnvW 0 (le_refl _) _ (hu _ _ 0)
        exact ⟨max (max 0 B') 1, fun m hm => typingSym_call hTG hf (by omega)
          (hev m (by omega)) ((vk_of_symKind hkk
            ((codesAtTy_link hO hTW).vk hkT hut hvku)).imp fun _ h => ⟨h.1, _, hut, h.2⟩)⟩
      · obtain ⟨h0, g0, k, T, δ, p, k', hf, hpT, hl, hkk, hkT⟩ := depTypedIn_spec hpa
        have hyE : lookup_var (bs ++ L.witBs O R bs) y = .Ok v := by
          rw [lookup_bound_append hbs fun h => ?_]
          · exact lookup_witBs hAWnd hvA
          · obtain ⟨⟨_, _⟩, hm, rfl⟩ := List.mem_map.mp h
            obtain ⟨_, hb, -⟩ := lookup_of_mem hm
            rw [hb] at hyv; cases hyv
        obtain ⟨u, hu, hut⟩ := depTy_eval (R := R.only y T1) (bs := append_env [.Binding y v] bs) hO hTW
          (hVW _ (lookup_single_append _ _ _)) 1000 p T δ hpT
        obtain ⟨u2, hu2, hut2⟩ := depTy_eval (R := R.only y T1) (bs := bs ++ L.witBs O R bs) hO hTW
          (hVW _ hyE) 1000 p T δ hpT
        obtain rfl : u = u2 := by
          have h1 := hu ⟨fun _ _ _ => none, fun _ _ => none⟩ (fun _ => none) 0
          have h2 := hu2 ⟨fun _ _ _ => none, fun _ _ => none⟩ (fun _ => none) 0
          rw [pathOn_eval (xs := [y]) (bs := bs ++ L.witBs O R bs) (fun x hx => by
            cases List.mem_singleton.mp hx
            rw [hyE]; exact lookup_single_append _ _ _) p (depTy_pathOn 1000 p T δ hpT)] at h1
          exact Result.Ok.inj (h1.symm.trans h2)
        obtain ⟨-, u', hvku, B', -, hev⟩ := lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
          hLamC hInl hRef hMerge hBase hPS rfl 0
          (Inox.Lowered.lower_lowers 1000 hl) _ _ _ hEnvW 0 (le_refl _) _ (hu _ _ 0)
        have hG := typingD_graph (cd := cd) (O := O) (C := codesT O R.program cd) (D := dataOf r) htysA h0 hf
        rw [hinBs, ← typingGB_open] at hG
        exact ⟨max (max 0 B') 1, fun m hm => typingGB_call hG (by omega)
          (hev m (by omega)) ((vk_of_symKind hkk
            ((codesAtTy_link hO hTW).vk hkT hut hvku)).imp fun _ h => ⟨h.1, _, hut2, vk_all h.2⟩)⟩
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
        obtain ⟨x, T, T', k, k', g0, hxT, hctx, hf, hal, hfn, hkk, hkT⟩ : ∃ x T T' k k' g0,
            R.vars.lookup x = some T ∧ L.ctx R x = some (.Variable q, k) ∧
            L.tys.find? (·.1 == g) = some (g0, k', T') ∧ tyAlpha T' (R.tyOf x T) = true ∧
            closedIn 100 [] (R.tyOf x T) = true ∧ symKind k' k = true ∧
            L.fnKindOk R T' k = true := by
          rcases hqg.imp_left typedVars_spec with
            (⟨x, T, T', k, k', g0, hxT, -, hcl, hctx, hkk, hf, hal, hkT⟩ | hfa) | hfa
          · exact ⟨x, T, T', k, k', g0, hxT, hctx, hf, hal, hcl, hkk, hkT⟩
          all_goals
            obtain ⟨x, T, T', k, k', g0, hxT, -, hcl, hctx, hkk, hf, hal, hkT⟩ := fnTypedAsm_spec hfa
            exact ⟨x, T, T', k, k', g0, hxT, hctx, hf, hal, hcl, hkk, hkT⟩
        obtain ⟨v0, hv0, -, v', hvk, hfe⟩ := hEnv x _ _ hctx
        obtain ⟨w, hw, hty⟩ := hTy x T hxT
        simp only [env_vars] at hv0
        rw [hv0] at hw
        cases hw
        have hty0 : O.has_type R.program (Env.Env [] []) v0 T' = true :=
          (tyAlpha_has_type hTW hal [] v0).trans (hty hfn)
        refine ⟨1, fun m hm => typingSym_call hTG hf (by omega) (hfe m (by omega))
          ((vk_of_symKind hkk ((codesAtTy_link hO hTW).vk hkT hty0 hvk)).imp fun _ h => ⟨h.1, v0, hty0, h.2⟩)⟩
      · -- the typing symbol of the type of a path of the input, called at its lowering
        obtain ⟨g0, k, T, p, k', hf, hpT, hl, hkk, hkT⟩ := pathTypedIn_spec hpa
        obtain ⟨-, u, hu, hut⟩ := pathTy_eval hO hTW hVO 1000 p T hpT
        obtain ⟨-, u', hvku, B', -, hev⟩ := lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
          hLamC hInl hRef hMerge hBase hPS rfl 0
          (Inox.Lowered.lower_lowers 1000 hl) _ _ _ hEnv 0 (le_refl _) _ (hu _ _ 0)
        exact ⟨max (max 0 B') 1, fun m hm => typingSym_call hTG hf (by omega)
          (hev m (by omega)) ((vk_of_symKind hkk
            ((codesAtTy_link hO hTW).vk hkT hut hvku)).imp fun _ h => ⟨h.1, _, hut, h.2⟩)⟩
      · -- the typing symbol of the type of a path of a witness, called at its lowering
        exact hWA bs' hEnv hW g e hwa
      · -- the typing symbol of the type of a path of the input that mentions variables, which the
        -- graph reads at their values
        obtain ⟨h0, g0, k, T, δ, p, k', hf, hpT, hl, hkk, hkT, hsc⟩ := depTypedAsm_spec hda
        obtain ⟨u, hu, hut⟩ := depTy_eval hO hTW hVO 1000 p T δ hpT
        obtain ⟨-, u', hvku, B', -, hev⟩ := lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
          hLamC hInl hRef hMerge hBase hPS rfl 0
          (Inox.Lowered.lower_lowers 1000 hl) _ _ _ hEnv 0 (le_refl _) _ (hu _ _ 0)
        have hG := typingD_graph (cd := cd) (O := O) (C := codesT O R.program cd) (D := dataOf r) htysA h0 hf
        rw [hinBs, ← typingGB_open] at hG
        have hut' : O.has_type R.program (.Env [] (depEnv O R (bs ++ L.witBs O R bs) δ)) u T = true := by
          rw [Inox.TypedTerms.has_type_agree hTW (depEnv_append hsc fun x hx => ?_)]
          · exact hut
          · obtain ⟨⟨_, _⟩, hm, rfl⟩ := List.mem_map.mp hx
            obtain ⟨T0, hb, -⟩ := lookup_of_mem hm
            obtain ⟨v, hv, -⟩ := hVO _ _ hb
            exact ⟨v, hv⟩
        exact ⟨max (max 0 B') 1, fun m hm => typingGB_call hG (by omega)
          (hev m (by omega)) ((vk_of_symKind hkk
            ((codesAtTy_link hO hTW).vk hkT hut hvku)).imp fun _ h => ⟨h.1, _, hut', vk_all h.2⟩)⟩
      · -- the unfolded typing of a variable
        obtain ⟨v0, hv0, hty⟩ := hTy x T hxT
        have hty1 : O.has_type R.program (Env.Env [] []) v0 (R.tyOf x T) = true := hty hcl
        refine unfTypingOk_holds hO hTW (codesAtTy_link hO hTW) (fun _ => rfl) hTG hRH hBI hIH hEnv (fun hl B bs env' hE fuel v hv => ?_)
          (by rw [show L.parts = L0.parts by rcases hLL with rfl | rfl <;> rfl]
              exact fun d hd => ⟨(hWI bs hbs).2.1 d hd, ⟨hC.ctorInj, hC.noEq, codesT_plain, oneCode_link hCC⟩,
                _, oneCode_own hCC, hEnvO⟩)
          40 _ _ none a hun v0 [] (fun A m => by simp only [fevalA, env_vars, hv0]) hty1
          (fun _ _ h => by cases h)
        obtain ⟨h1, v', h2, B', -, h3⟩ := lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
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
          -- the conjuncts of the body hold
          have hconj : ∀ c ∈ conjsOf b, ∃ N : Int, ∀ m, N ≤ m →
              feval_boolA (asmC (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0))
                (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
                (Env.Env [] bs') c = .Ok true := by
            intro c hc
            rcases hcs c hc with hrt | ⟨g', g0, rfl, hfg⟩
            · -- the predicate of a refinement of the type of the elements, at the element
              have htu : O.has_type R.program (Env.Env [] []) (.IntV i0) U = true :=
                hxs _ List.mem_cons_self
              unfold refTypingAt at hrt
              obtain ⟨r0, hr0, hlc⟩ := List.any_eq_true.mp hrt
              obtain ⟨-, f0, w, hf0, hw⟩ := refs_spec hO hTW hRH (ok := fun _ => true) 100 U htu
                (fun _ _ => rfl) r0 hr0
              obtain ⟨hh, w', rw', B'', -, hm⟩ := lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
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
            · -- the typing symbol of the type of the set, at the rest
              have hmemis : ∀ i ∈ is, Value.IntV i ∈ (i0 :: is).map Value.IntV := fun i hi => by
                simp [hi]
              have hdis : distinct_values O R.program 0 (is.map .IntV) = .Ok true := by
                rw [distinct_ints hO 0 is]
                simpa using (List.nodup_cons.mp hnd).2
              have hrt : O.has_type R.program (Env.Env [] []) (.SetV Bv (is.map .IntV)) (.SetType U) = true := by
                refine (Inox.Lowered.has_type_set hO hTW).mpr ⟨Bv, _, rfl, hBv, fun w hw => ?_, 0, hdis⟩
                obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
                exact hxs _ (hmemis i hi)
              refine ⟨1, fun m hm => typingSym_call hTG hfg (by omega) (by rw [hVar]; exact hlr)
                ⟨_, Inox.Lowered.like_refl _, _, hrt, show VK (L.sig R).cmap _ (.mset (some .IntegerType) .int)
                  (.SetV Bv (is.map .IntV)) (.SetV .IntegerType (is.map .IntV)) (linkCT O cd R L) from
                    pm_int_refl is⟩⟩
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
    have hTk : ∀ bsX, EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
          (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) 0 (L.ctx R) (.Env [] bs)
          (.Env [] bsX) (linkCT O cd R L) → (∀ y v, lookup_var bs' y = .Ok v → lookup_var bsX y = .Ok v) → TypGuardsOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
        R.program (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) 0 (.Env [] bsX) (typGuards R L) :=
      fun bsX hEnvX hX => typGuards_ok hO hTW (codesAtTy_link hO hTW) (fun _ => rfl)
        (tysGraph_appGraph (cd := cd) (D := dataOf r) (O := O) (C := codesT O R.program cd) htys) hRH hBI hIH
        (fun hl B bs env' hE fuel v hv => by
          obtain ⟨h1, v', h2, B', -, h3⟩ := lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
            hLamC hInl hRef hMerge hBase hPS rfl fuel.toNat hl _ _ _ hE
            fuel (Int.self_le_toNat fuel) _ hv
          exact ⟨h1, v', h2, B', h3⟩)
        (hWA bsX hEnvX fun e he p hp => by
          obtain ⟨v', h1, h2, h3⟩ := hW e he p hp
          exact ⟨v', hX _ _ h1, h2, h3⟩)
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
      exact fkE_rel hO hTW (PerLink.res (L := L)) (hCanX bsX hlX) (hσX all bsX hga hlX)
        (fun v hv hlc => by
          obtain ⟨h1, v', h2, B', -, h3⟩ := lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
            hLamC hInl hRef hMerge hBase hPS rfl f.toNat
            ((lowers_sound _ 1000).1 _ _ _ _ hlc) _ _ _ hE f (Int.self_le_toNat f) _ hv
          exact ⟨h1, v', h2, max f B', h3⟩) hE hΔ hk hv
    have hDecl : DeclV O R.program R.declTys bs := declV_input hO hTW hSolIn hbs
    have hFins := finals_hold hO hFin
    have hHoldF : ∀ q', (R.finals.any fun q => holdsCheck (L.sig R) (boolExpr R.funs) R.sorted (qdOf R r L) (typGuards R L)
        (keptPairs R L (linkProgram R r L0) L.sortPairs) (L.ctx R)
        R.heldFacts (L.wits R) L.ω (Link.exs R) 1000 q (lamSub L q')) = true →
        ∃ N : Int, ∀ m, N ≤ m → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
          (linkProgram R r L0) m (Env.Env [] bs') q' = .Ok (.BoolV true) := by
      intro q' hq'
      obtain ⟨q, hqf, hqq⟩ := List.any_eq_true.mp hq'
      obtain ⟨n', hn⟩ := hFins q hqf
      have hqN := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left n' 0) q _).ok hn
      obtain ⟨B', hB'⟩ := holds_sound hO hTW hTQ hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl
        hRef hMerge hBase hPS rfl (Pc := R.sorted) ⟨rfl, rfl⟩
        (fun _ _ _ _ hd hcl ht => ⟨dsorts_has hO hTW (fun _ _ _ _ _ _ _ => trivial) hd hcl ht, dsorts_noCloT hO hTW hd hcl ht⟩) hBI hIH hTr hRH hGFs hTI hUp rfl hCgW hEnv hW (keysIn_link hwkN)
          (qdOf_wf hO (dataOk_of_check (by
            simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hLrefs) (hTk _ hEnv fun _ _ h => h) hBxR
            1000 q (lamSub L q')
        (max n' 0)
        (le_max_right _ _) hNt
        hqq hqN
      exact hLS q' ⟨_, hB'⟩
    -- the variables for the truth of quantifiers have the values of `truthVal`
    have hTv : ∀ y e c, L.truth R r y = some e → truthVal O R r L (Env.Env [] bs) y = some c →
        ∀ m, feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
          (Env.Env [] bs') (.Variable y) = .Ok (.BoolV c) := by
      intro y e c he hc m
      obtain ⟨hpre, hnw, hΓ, -⟩ := truth_spec he
      have hl := hl' y (List.mem_map.mpr ⟨(y, Ty.BooleanType), Inox.Lowered.mem_of_lookup hΓ, rfl⟩)
      simp only [g, queryVal, hpre, hAWnone y hnw, hnw, hΓ, WD, hc,
        Option.getD_some] at hl
      rw [fevalA]
      simpa only [env_vars] using hl
    -- a Boolean variable that nothing gives a value is true
    have hFree : ∀ e, freeTrue R r L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) e = true →
        ∀ m, feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
          (Env.Env [] bs') e = .Ok (.BoolV true) := by
      intro e h m
      unfold freeTrue at h
      split at h
      swap
      · cases h
      next y =>
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨hpre, hnw⟩, hyb⟩, htr⟩, hn⟩ := h
      have hΓ : (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y = some .BooleanType := by
        revert hyb
        cases (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y with
        | none => simp
        | some T => cases T <;> simp
      have hWy : WD y = none := by simp only [WD, truthVal, htr, Option.map_none]
      have hl := hl' y (List.mem_map.mpr ⟨(y, Ty.BooleanType), Inox.Lowered.mem_of_lookup hΓ, rfl⟩)
      simp only [g, queryVal, hpre, hAWnone y hnw, hnw, hΓ, hWy, Option.getD_none, hn,
        Bool.not_false] at hl
      rw [fevalA]
      simpa only [env_vars] using hl
    -- a variable for the truth of a quantifier that holds or fails is true or false
    have hTvOf : ∀ e e' c, truthVarOf R r L e e' = true →
        (∃ n, ftruth noGraph O R.program n (Env.Env [] bs) e = .Ok c) →
        ∀ m, feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
          (Env.Env [] bs') e' = .Ok (.BoolV c) := by
      intro e e' c h he m
      unfold truthVarOf at h
      split at h
      · next y =>
        obtain ⟨e0, he0, hee⟩ := (Option.any_eq_true _ _).mp h
        obtain rfl := Inox.Lowered.exprEq_eq _ _ _ hee
        cases c
        · exact hTv y e _ he0 (truthVal_false hO he0 he) m
        · exact hTv y e _ he0 (truthVal_true hO he0 he) m
      · cases h
    -- a constraint, or the negation of a quantifier, that holds entails an expression of the query
    have hHB : ∀ f0 : Int, ∀ e e', holdsCheck (L.sig R) (boolExpr R.funs) R.sorted (qdOf R r L) (typGuards R L)
          (keptPairs R L (linkProgram R r L0) L.sortPairs)
          (L.ctx R) R.heldFacts (L.wits R) L.ω (Link.exs R) 1000 e (lamSub L e') = true →
        ftruthA (asmC noGraph O R.program) noGraph O R.program (max f0 0) (Env.Env [] bs) e =
          .Ok true →
        ∃ N : Int, ∀ m, N ≤ m →
          feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m
            (Env.Env [] bs') e' = .Ok (.BoolV true) := by
      intro f0 e e' hH he
      exact hLS e' (holds_sound hO hTW hTQ hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl
        hRef hMerge hBase hPS rfl (Pc := R.sorted) ⟨rfl, rfl⟩
        (fun _ _ _ _ hd hcl ht => ⟨dsorts_has hO hTW (fun _ _ _ _ _ _ _ => trivial) hd hcl ht, dsorts_noCloT hO hTW hd hcl ht⟩) hBI hIH hTr hRH hGFs hTI hUp rfl hCgW hEnv hW (keysIn_link hwkN)
        (qdOf_wf hO (dataOk_of_check (by
          simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hLrefs) (hTk _ hEnv fun _ _ h => h) hBxR
        1000 e (lamSub L e') (max f0 0) (le_max_right _ _) hNt hH he)
    -- what the query says of the variable for the truth of a quantifier
    -- an expression of the query that a proposition of the input is lowered to
    have hPlowT : ∀ f0 q q', plowTo R r L q q' = true →
        ftruth noGraph O R.program f0 (Env.Env [] bs) q = .Ok true → ∃ N : Int, ∀ m, N ≤ m →
        PHe (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs') m q' := by
      intro f0 q q' hplow hf0
      unfold plowTo plowR at hplow
      rw [← hLp0] at hplow
      obtain ⟨hshape, hlow⟩ := Bool.and_eq_true_iff.mp hplow
      have hf := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left f0 0) q _).ok hf0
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
        obtain ⟨hh, v', rv, B', -, hm⟩ := Inox.Lowered.lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
          hLamC hInl hRef hMerge hBase hPS rfl fuel.toNat ((Inox.Lowered.lowers_sound _ 1000).1 _ _ _ _ hlc)
          _ env _ hEo fuel (Int.self_le_toNat fuel) _ hev
        exact ⟨hh, v', rv, max fuel B', hm⟩
      have hLow : ∀ (E' : Env) B (Γ : Id → Option (Expr × LK)) env e e' fuel r', 0 ≤ fuel →
          EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds
            (CodeTy O R L) B Γ env E' (linkCT O cd R L) →
          Inox.Lowered.lowersCheck (L.sig R) 1000 Γ e e' .prim = true →
          ftruth noGraph O R.program fuel env e = .Ok r' →
          ∃ B' : Int, ∀ m, B' ≤ m → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m E' e' = .Ok (.BoolV r') := by
        intro E' B Γ env e e' fuel r' _ hEo hlc he
        obtain ⟨v, hev, hvt⟩ := Inox.Closures.ftruth_vt he
        obtain ⟨hh, v', rv, B', hm⟩ := hVal E' B Γ env e e' _ fuel v hEo hlc hev
        obtain rfl := vt_prim_bool hh hvt
        rw [Inox.Lowered.vk_primLike_eq rfl rv] at hm
        exact ⟨B', hm⟩
      -- the negated quantifiers are lowered to expressions that don't hold
      have hHF : ∀ e e', ((Link.exs R).any (Inox.Lowered.exprEq 1000 e) &&
            falseQ (L.sig R) R L (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (typGuards R L) (L.wits R) (L.ω ++ L.ωg) 1000 (L.ctx R) R.declTys e e' &&
            (L.gkeys R).all fun (y, _) => !occurs_free y e') = true →
          ftruthA (asmC noGraph O R.program) noGraph O R.program (max f0 0) (Env.Env [] bs) e =
            .Ok false →
          ∃ N, ∀ m, N ≤ m → NF O (appGraph cd O R L (codesT O R.program cd) (dataOf r)) (linkProgram R r L0) (dataOf r)
            (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs') m e' := by
        intro e e' hq hh
        simp only [Bool.and_eq_true, List.any_eq_true] at hq
        obtain ⟨⟨⟨e0, he0, hee⟩, hq⟩, hfr⟩ := hq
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
        have hWG : ∀ e ∈ Link.exs R, ∀ p ∈ witsC noGraph O R.program (L.wits R) (L.ω ++ L.ωg) (Env.Env [] bs) e,
            WitL (L.sig R).cmap (codesT O R.program cd) (Env.Env [] (bs' ++ gb)) p (L.wits R) (L.ω ++ L.ωg)
              (linkCT O cd R L) (witInst (L.sig R) (exDK (L.wits R).dk e)) := by
          intro e he p hp
          rcases witsC_app O R.program (L.wits R) L.ω L.ωg _ e p hp with hp | hp
          · obtain ⟨v', h1, h2, h3⟩ := hW e he p hp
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
              rcases hwv with hwv | ⟨s, tps, E, hs, -⟩ | hwv | ⟨_, hcv⟩ | ⟨h, -⟩
              · obtain ⟨y, w⟩ := p
                cases w <;> simp [WitV, WitV.WitV0, keptTy] at hwv
                simp only [awVal, List.lookup_append, hAWnone _ hwn, Option.none_or,
                  lookup_nodup hAWgnd hpA, Link.witCodeTy, hwn, Option.getD_none, witLow_unit]
              · cases hs
              · obtain ⟨⟨_, _, hfs⟩ | ⟨_, _, hfs⟩, -⟩ := hwv <;> cases hfs
              · revert hcv; cases p.2 <;> simp [CollV]
              · rw [((L.wits R).ek_wit _ rfl).1] at h; cases h
            refine witL_of_eq ?_ ?_ fun T hT => ?_
            · simp only [env_vars]; rw [hlgo _ hk, hv]
            · rcases hwv with hwv | ⟨s, tps, E, hs, -⟩ | hwv | ⟨_, hcv⟩ | ⟨h, -⟩
              · obtain ⟨y, w⟩ := p
                cases w <;> simp [WitV, WitV.WitV0, keptTy] at hwv
                rfl
              · cases hs
              · obtain ⟨⟨_, _, hfs⟩ | ⟨_, _, hfs⟩, -⟩ := hwv <;> cases hfs
              · revert hcv; cases p.2 <;> simp [CollV]
              · rw [((L.wits R).ek_wit _ rfl).1] at h; cases h
            · have hT' : (L.wkeys R).lookup p.1 = some T := hT
              rw [hwn] at hT'; cases hT'
        have hga : true = true → ∀ y T, (L.gkeys R).lookup y = some T →
            lookup_var (bs' ++ gb) y = .Ok (awVal cd R L (AW ++ AWg) y) := fun _ y T hT =>
          hlgo y (List.mem_map.mpr ⟨_, Inox.Lowered.mem_of_lookup hT, rfl⟩)
        obtain rfl := Inox.Lowered.exprEq_eq _ _ _ hee
        obtain ⟨N, hN⟩ := falseQ_sound hO hEC hTW
          (fun h => by simp [IsExt, InputRead.program, h]) hCgW
          (fun _ _ _ _ hd hcl ht => ⟨dsorts_has hO hTW (fun _ _ _ _ _ _ _ => trivial) hd hcl ht, dsorts_noCloT hO hTW hd hcl ht⟩)
          (hTk _ hEnvG fun _ _ h => lookup_app_ok h) (hLow _) (fun B Γ vars => hVal _ B Γ (.Env [] vars)) (hσX true (bs' ++ gb) hga hlG) (fun B Γ Δ vars a a' k f v h0 hE hΔ h hv =>
            hOpX true (bs' ++ gb) hga hlG B Γ Δ vars a a' k f v h0 hE hΔ h hv)
          (fun B Γ Δ vars a U f v hE hΔ h hv => opTyped_tcv hO hTW (PerLink.res (L := L)) hE hΔ h hv)
          (fun h => extX_link hO hTW (fun on => (PerLink.res (L := L) on).told) hEC (by simp [IsExt, InputRead.program, h]) hC hKp)
          (fun h => extS_link hO hTW (fun on => (PerLink.res (L := L) on).told) hEC (by simp [IsExt, InputRead.program, h]) hC hKp) rfl hInl (fun _ _ _ _ => rfl) hGFs.2.2.1
          1000 _ _ bs _ e' (max f0 0)
          (le_max_right _ _) hEnvG hDecl hq hh (fun p hp => by
            cases e <;> first | exact hWG _ he0 p (by simpa [witsC] using hp) | simp [wits] at hp) (by
            have := keysIn_linkG (O := O) (cd := cd) hwkN hgkF hgwN _ he0
            cases e <;> first
              | simpa [witKeysP, InputRead.program, witKeysC] using this
              | exact fun k hk => by simp [witKeys] at hk)
        refine ⟨N, fun m hm => nf_local (hN m hm) (hag e' fun z hz hzg => ?_)⟩
        obtain ⟨⟨y, T⟩, hyT, rfl⟩ := List.mem_map.mp hzg
        have := List.all_eq_true.mp hfr _ hyT
        simp [hz] at this
      -- the quantifiers whose bodies are propositions
      let Good : List Binding → Prop := fun bsX => ∀ y ∈ (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst,
        lookup_var bsX y = .Ok (g y)
      have hQP : QuantsOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (linkProgram R r L0)
          (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) Good (quantProp R r L) := by
        have hTG := tysGraph_appGraph (cd := cd) (D := dataOf r) (O := O) (C := codesT O R.program cd) htys
        refine lowerForallP_sound hO hTW
          (fun _ => guardUp_link hO hTW hTQ (dataOk_of_check (by
            simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hdm hC hrm hrmF hLrefs hTG htys
            (upOk_sub hUp (M' := lowM R r L) fun m hm => by
              unfold lowM at hm
              rw [← hLp0] at hm
              exact (List.mem_filter.mp hm).1)
            (fun s Ts s' hm => qdOf_wf hO (dataOk_of_check (by
              simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hLrefs s'
              (by unfold lowM at hm; simpa using (List.mem_filter.mp hm).2))
            (wraps_wf hO (progData_programWithR _ _ _ _ _) hwl) rfl rfl)
          (fun bsX xs ws b2 hgX hb hxs y hy => ?_) ?_ 5
        · rw [Inox.TypedTerms.lookup_append_env_none hb fun hm => ?_]
          · exact hgX y hy
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
            simpa using List.lookup_eq_none_iff.mp (hxs _ hm) p hp
        intro A hA c vars bsX hgX hcx _ q q' hpl ⟨f0, hf0⟩
        have hf := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left f0 0) q _).ok hf0
        have hLX : ∀ (B : Int) (c : LetCtx) (vs : List Binding), EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
            (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B c.Γ (.Env [] vs) (Env.Env [] bsX)
            (linkCT O cd R L) → ∀ e e' f r', 0 ≤ f →
            Inox.Lowered.lowersCheck (L.sig R) 1000 c.Γ e (lamSub L e') .prim = true →
            ftruth noGraph O R.program f (.Env [] vs) e = .Ok r' → ∃ N : Int, ∀ m, N ≤ m →
              feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bsX) e' = .Ok (.BoolV r') := by
          intro B c vs hE e e' f r' h0 hl hh
          obtain ⟨B', hm⟩ := hLow _ _ _ _ e (lamSub L e') _ r' h0 hE hl hh
          exact ⟨max B' 1, fun m hm' => hσX false bsX (fun h => by cases h) hgX _ _ _
            (le_trans (le_max_right _ _) hm') (hm m (le_trans (le_max_left _ _) hm'))⟩
        have hBX : ∀ (c : LetCtx) E, (∃ vs, E = .Env [] vs ∧ LowCtxOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program
              (linkProgram R r L0) (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) c vs bsX) →
            ∀ f0 : Int, ∀ e e', (Inox.Lowered.lowersCheck (L.sig R) 1000 c.Γ e (lamSub L e') .prim || A c e e') = true →
            ftruthA (asmC noGraph O R.program) noGraph O R.program (max f0 0) E e = .Ok true →
            ∃ N : Int, ∀ m, N ≤ m → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bsX) e' =
              .Ok (.BoolV true) := by
          rintro c _ ⟨vs, rfl, hcx⟩ f0 e e' hq hh
          rcases Bool.or_eq_true_iff.mp hq with hq | hq
          · obtain ⟨⟨B1, hE⟩, -⟩ := hcx
            exact hLX B1 c vs hE e e' _ true (le_max_right _ _) hq hh
          · exact hA c vs bsX hgX hcx e e' hq ⟨_, hh⟩
        exact (plow_sound (Rel := RelO O R.program (kindTy R L) (XRel O R L))
          (X := letCtx (L.sig R) (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query))
          (Inv := fun c E => ∃ vs, E = .Env [] vs ∧ LowCtxOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O R.program (linkProgram R r L0)
            (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L) c vs bsX)
          (fun c E ⟨vs, hE1, ⟨B1, hE2⟩, hD⟩ e e' k hk v hv => by
            subst hE1
            have hk' := hk.elim id id
            simp only [Bool.and_eq_true] at hk'
            have hE : IsExt R.program := by simp [IsExt, InputRead.program, hk'.1]
            exact fkR_relK hO hTW hEC hE (fun a v h hv => opTyped_tcv hO hTW (PerLink.res (L := L)) hE2 hD h hv)
              (fun a v h hv => hOpX false bsX (fun h => by cases h) hgX B1 c.Γ c.Δ
              vs a e' k (max f0 0) v (le_max_right _ _) hE2 hD h hv) hk'.2 hv)
          (fun c E hI => hBX c E hI f0)
          (fun c E hI a a' ha hh => by
            obtain ⟨m, hm⟩ := (Inox.FMono.asmC_as_iff hO).mp hh
            exact hBX c E hI m a a' ha
              ((Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left m 0) a _).ok hm))
          (fun _ k v w v' w' a b a' b' m hf hf' hv hw h ha hb => by
            simp only [Bool.and_eq_true] at hf
            have hE : IsExt R.program := by simp [IsExt, InputRead.program, hf.1]
            exact extP_kind (L := L) hO hTW hEC hE (extX_link hO hTW (fun on => (PerLink.res (L := L) on).told) hEC hE hC hKp)
              (fkR_kind hf.2) hv hw h ha hb)
          (fun _ k k' v w v' w' a b a' b' m hf hf' hc hv hw h ha hb => by
            simp only [Bool.and_eq_true] at hf hf'
            have hE : IsExt R.program := by simp [IsExt, InputRead.program, hf.1]
            exact extN_kind hO hTW hEC hE (extX_link hO hTW (fun on => (PerLink.res (L := L) on).told) hEC hE hC hKp)
              (fkR_kind hf.2) (fkR_kind hf'.2) hc hv hw h ha hb)
          (fun _ e he v hv => boolExpr_eval hO he (Inox.Truth.feval_sound_guarded hO hTW hv))
          (fun c E ⟨vs, hE1, ⟨B1, hE2⟩, _⟩ e e' hq hh => by
            subst hE1
            obtain ⟨N, hm⟩ := hLX B1 c vs hE2 e e' _ false (le_max_right _ _) hq hh
            exact ⟨N, fun m hm' => nf_of_false (hm m hm')⟩)
          hO
          (fun _ k a a' v v' A xs s' m hfk hv hs => by
            have hfx := hfk.elim id id
            simp only [Bool.and_eq_true] at hfx
            exact (extS_link hO hTW (fun on => (PerLink.res (L := L) on).told) hEC (by simp [IsExt, InputRead.program, hfx.1]) hC hKp).mem _ _ _ _ _ _ _ hv hs)
          (fun _ k a a' A xs s' B ys t' m hfk h1 h2 => by
            have hfx := hfk.elim id id
            simp only [Bool.and_eq_true] at hfx
            exact (extS_link hO hTW (fun on => (PerLink.res (L := L) on).told) hEC (by simp [IsExt, InputRead.program, hfx.1]) hC hKp).sub _ _ _ _ _ _ _ _ h1 h2)
          Inox.FLocal.asmC_local (fun _ h => by cases h)
          (fun c E x v c' w ⟨vs, hE1, ⟨B1, hE2⟩, hD⟩ hc hw => by
            subst hE1
            obtain ⟨-, h2, h3⟩ := envOk_bind
              (fun e' k hl => hVal _ B1 c.Γ (.Env [] vs) v e' k _ w hE2 hl hw) hE2 hD hc
            exact ⟨_, rfl, h2, h3⟩)
          (fun _ h => Inox.Bridge.boolTyE_iff.mp h) 1000 _ _ ⟨vars, rfl, hcx⟩).1 q q' hpl hf
      -- a context and its environment, outside bindings those of the input
      let Inv : LetCtx → Env → Prop := fun c E => ∃ vs, E = .Env [] vs ∧
        (∃ B', EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap
          (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B' c.Γ (.Env [] vs) (Env.Env [] bs') (linkCT O cd R L)) ∧
        DeclV O R.program c.Δ vs ∧ (c.top = true → vs = bs)
      have hBI' : ∀ c E, Inv c E → ∀ f0 : Int, ∀ e e',
          (trueLit e' || if c.top = true then
            holdsCheck (L.sig R) (boolExpr R.funs) R.sorted (qdOf R r L) (typGuards R L)
              (keptPairs R L (linkProgram R r L0) L.sortPairs)
              (L.ctx R) R.heldFacts (L.wits R) L.ω (Link.exs R) 1000 e (lamSub L e') ||
                lowerQuant R r L (lowM R r L) e e' || truthVarOf R r L e e' || quantProp R r L c e e'
            else lowersCheck (L.sig R) 1000 c.Γ e (lamSub L e') .prim || quantProp R r L c e e') = true →
          ftruthA (asmC noGraph O R.program) noGraph O R.program (max f0 0) E e = .Ok true →
          ∃ N : Int, ∀ m, N ≤ m →
            feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') e' =
              .Ok (.BoolV true) := by
        rintro c _ ⟨vs, rfl, ⟨B1, hE1⟩, hΔ, ht⟩ f0 e e' hq hh
        have hQ' : quantProp R r L c e e' = true → _ := fun h =>
          hQP c vs bs' hl' ⟨⟨B1, hE1⟩, hΔ⟩ e e' h ⟨_, hh⟩
        rw [Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · refine ⟨0, fun m _ => ?_⟩
          unfold trueLit at hq
          split at hq
          · simp only [fevalA]
          · cases hq
        split at hq
        · next hct =>
          obtain rfl := ht hct
          simp only [Bool.or_eq_true] at hq
          rcases hq with ((hq | hq) | hq) | hq
          · exact hHB f0 e e' hq hh
          · exact hLowE e e' hq ⟨_, hh⟩
          · exact ⟨0, fun m _ => hTvOf e e' true hq ⟨_, hh⟩ m⟩
          · exact hQ' hq
        · rcases Bool.or_eq_true_iff.mp hq with hq | hq
          · exact hLS e' (hLow _ _ _ _ e (lamSub L e') _ true (le_max_right _ _) hE1 hq hh)
          · exact hQ' hq
      obtain ⟨N, hN⟩ := (plow_sound (Rel := RelO O R.program (kindTy R L) (XRel O R L))
        (X := letCtx (L.sig R) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)) (Inv := Inv)
        (fun c E ⟨vs, hE1, ⟨B1, hE2⟩, hD, _⟩ e e' k hk v hv => by
          subst hE1
          have hk' := hk.elim id id
          simp only [Bool.and_eq_true] at hk'
          have hE : IsExt R.program := by simp [IsExt, InputRead.program, hk'.1]
          exact fkR_relK hO hTW hEC hE (fun a v h hv => opTyped_tcv hO hTW (PerLink.res (L := L)) hE2 hD h hv)
            (fun a v h hv => hOpX false bs' (fun h => by cases h) hl' B1 c.Γ c.Δ
            vs a e' k (max f0 0) v (le_max_right _ _) hE2 hD h hv) hk'.2 hv)
        (fun c E hI => hBI' c E hI f0)
        (fun c E hI a a' ha hh => by
          obtain ⟨m, hm⟩ := (Inox.FMono.asmC_as_iff hO).mp hh
          exact hBI' c E hI m a a' ha
            ((Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left m 0) a _).ok hm))
        (fun _ k v w v' w' a b a' b' m hf hf' hv hw h ha hb => by
          simp only [Bool.and_eq_true] at hf
          have hE : IsExt R.program := by simp [IsExt, InputRead.program, hf.1]
          exact extP_kind (L := L) hO hTW hEC hE (extX_link hO hTW (fun on => (PerLink.res (L := L) on).told) hEC hE hC hKp)
            (fkR_kind hf.2) hv hw h ha hb)
        (fun _ k k' v w v' w' a b a' b' m hf hf' hc hv hw h ha hb => by
          simp only [Bool.and_eq_true] at hf hf'
          have hE : IsExt R.program := by simp [IsExt, InputRead.program, hf.1]
          exact extN_kind hO hTW hEC hE (extX_link hO hTW (fun on => (PerLink.res (L := L) on).told) hEC hE hC hKp)
            (fkR_kind hf.2) (fkR_kind hf'.2) hc hv hw h ha hb)
        (fun _ e he v hv => boolExpr_eval hO he (Inox.Truth.feval_sound_guarded hO hTW hv))
        (fun c E ⟨vs, hE1, ⟨B1, hE2⟩, _, ht⟩ e e' hq hh => by
          subst hE1
          simp only [Bool.or_eq_true] at hq
          rcases hq with (hq | hq) | hq
          · -- a Boolean expression that doesn't hold, lowered as the other constraints
            obtain ⟨B', hm⟩ := hLow _ _ _ _ e (lamSub L e') _ false (le_max_right _ _) hE2 hq hh
            exact ⟨max B' 1, fun m hm' => nf_of_false (hσ _ _ _ (le_trans (le_max_right _ _) hm')
              (hm m (le_trans (le_max_left _ _) hm')))⟩
          · -- the variable for the truth of a quantifier that fails
            simp only [Bool.and_eq_true] at hq
            obtain rfl := ht hq.1
            exact ⟨0, fun m _ => nf_of_false (hTvOf e e' false hq.2 ⟨_, hh⟩ m)⟩
          · simp only [Bool.and_eq_true, and_assoc] at hq
            obtain rfl := ht hq.1
            exact hHF e e' (by simpa only [Bool.and_eq_true, and_assoc] using hq.2) hh)
        hO
        (fun _ k a a' v v' A xs s' m hfk hv hs => by
          have hfx := hfk.elim id id
          simp only [Bool.and_eq_true] at hfx
          exact (extS_link hO hTW (fun on => (PerLink.res (L := L) on).told) hEC (by simp [IsExt, InputRead.program, hfx.1]) hC hKp).mem _ _ _ _ _ _ _ hv hs)
        (fun _ k a a' A xs s' B ys t' m hfk h1 h2 => by
          have hfx := hfk.elim id id
          simp only [Bool.and_eq_true] at hfx
          exact (extS_link hO hTW (fun on => (PerLink.res (L := L) on).told) hEC (by simp [IsExt, InputRead.program, hfx.1]) hC hKp).sub _ _ _ _ _ _ _ _ h1 h2)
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
          exact hLS g' (holds_sound hO hTW hTQ hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl
              hRef hMerge hBase hPS rfl (Pc := R.sorted) ⟨rfl, rfl⟩
              (fun _ _ _ _ hd hcl ht => ⟨dsorts_has hO hTW (fun _ _ _ _ _ _ _ => trivial) hd hcl ht, dsorts_noCloT hO hTW hd hcl ht⟩) hBI hIH hTr hRH hGFs hTI hUp rfl hCgW hEnv hW (keysIn_link hwkN)
              (qdOf_wf hO (dataOk_of_check (by
                simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hLrefs) (hTk _ hEnv fun _ _ h => h) hBxR
              1000 e (lamSub L g') (max m0 0) (le_max_right _ _) hNt hH
              ((Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left m0 0) e _).ok hm0))) 4)
        (fun c E x v c' w ⟨vs, hE1, ⟨B1, hE2⟩, hD, _⟩ hc hw => by
          subst hE1
          obtain ⟨h1, h2, h3⟩ := envOk_bind
            (fun e' k hl => hVal _ B1 c.Γ (.Env [] vs) v e' k _ w hE2 hl hw) hE2 hD hc
          exact ⟨_, rfl, h2, h3, fun h => by rw [h1] at h; cases h⟩)
        (fun _ h => Inox.Bridge.boolTyE_iff.mp h) 1000 _ _ ⟨bs, rfl, ⟨0, hEnv⟩, hDecl, fun _ => rfl⟩).1 q q' hlow hf
      exact ⟨N, fun m hm => ⟨(hN m hm).1, fun hfe => (hN m hm).2 hfe (by
        simpa only [hfe, Bool.false_or] using hshape)⟩⟩
    have hPlowF : ∀ q', plowOk R r L q' = true → ∃ N : Int, ∀ m, N ≤ m →
        PHe (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs') m q' := by
      intro q' h
      obtain ⟨q, hqR, h⟩ := List.any_eq_true.mp h
      obtain ⟨f0, hf0⟩ := queryProps_holds hO hsol hFin q hqR
      exact hPlowT f0 q q' (Bool.and_eq_true_iff.mp h).2 hf0
    have hTdef : ∀ q', truthDefOk R r L q' = true → ∃ N : Int, ∀ m, N ≤ m →
        PHe (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (dataOf r) (sigsR r)
          (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) (Env.Env [] bs') m q' := by
      intro q' h
      unfold truthDefOk at h
      split at h
      swap
      · cases h
      split at h
      swap
      · cases h
      next y _ _ e he =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨hdet, h⟩ := h
      -- the value of the variable: the truth of the quantifier, or one of which `q'` says nothing
      obtain ⟨c, hWc, hor⟩ : ∃ c, truthVal O R r L (Env.Env [] bs) y = some c ∧
          ((∃ n, ftruth noGraph O R.program n (Env.Env [] bs) e = .Ok c) ∨ c = !condPos q') := by
        rcases Bool.or_eq_true_iff.mp hdet with hdet | hdet
        · obtain ⟨e0, he0, hee⟩ := List.any_eq_true.mp hdet
          obtain rfl := Inox.Lowered.exprEq_eq _ _ _ hee
          obtain ⟨q, hq, hd⟩ := List.mem_flatMap.mp he0
          obtain ⟨f0, hf0⟩ := queryProps_holds hO hsol hFin q hq
          obtain ⟨c, hc⟩ := dets_spec hO Inox.FLocal.asmC_local 1000 (some true) q true
            (fun c hc => by cases hc; rfl) hf0 e hd
          refine ⟨c, ?_, .inl ⟨f0, hc⟩⟩
          cases c
          · exact truthVal_false hO he ⟨f0, hc⟩
          · exact truthVal_true hO he ⟨f0, hc⟩
        · rw [← beq_iff_eq.mp hdet]
          exact truthVal_cases O _ he
      have hy : ∀ m, feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
          (linkProgram R r L0) m (Env.Env [] bs') (.Variable y) = .Ok (.BoolV c) := hTv y e _ he hWc
      unfold truthDef at h
      split at h
      · next z q1 _ =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, h⟩ := h
        cases c
        · exact ⟨0, fun m _ => phe_of_eval (feval_implies_false (hy m))⟩
        · obtain ⟨f0, hc⟩ := hor.resolve_right (by simp [condPos])
          rcases Bool.or_eq_true_iff.mp h with h | h
          · obtain ⟨N, hN⟩ := hLowE e q1 h ⟨f0, hc⟩
            exact ⟨N, fun m hm => phe_of_eval (feval_implies_ok (hy m) (hN m hm))⟩
          · obtain ⟨N, hN⟩ := hPlowT f0 e q1 h hc
            exact ⟨N, fun m hm => phe_implies (hy m) (hN m hm)⟩
      · next z q1 _ =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, h⟩ := h
        rw [← hLp0] at h
        cases c
        · obtain ⟨f0, hc⟩ := hor.resolve_right (by simp [condPos])
          rcases Bool.or_eq_true_iff.mp h with h | h
          · obtain ⟨N, hN⟩ := hHB f0 (.PropNot e) q1 h (by
              rw [ftruthA, (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left f0 0) e _).ok hc]
              rfl)
            exact ⟨N, fun m hm => phe_of_eval (feval_implies_ok (feval_not_ok (hy m)) (hN m hm))⟩
          · obtain ⟨N, hN⟩ := hPlowT f0 (.PropNot e) q1 h (by
              rw [ftruthA, hc]; rfl)
            exact ⟨N, fun m hm => phe_implies (feval_not_ok (hy m)) (hN m hm)⟩
        · exact ⟨0, fun m _ => phe_of_eval (feval_implies_false (feval_not_ok (hy m)))⟩
      · cases h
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
    have hOk : ∀ b, (trueLit b || lowerOkW R r L (lowM R r L) b || (R.finals.any fun q => holdsCheck (L.sig R) (boolExpr R.funs) R.sorted (qdOf R r L) (typGuards R L)
          (keptPairs R L (linkProgram R r L0) L.sortPairs) (L.ctx R)
          R.heldFacts (L.wits R) L.ω (Link.exs R) 1000 q (lamSub L b)) || plowOk R r L b) = true →
        ∃ N : Int, ∀ m, N ≤ m → PHe (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0)
          (dataOf r) (sigsR r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
          (Env.Env [] bs') m b := by
      intro b h
      simp only [Bool.or_eq_true] at h
      rcases h with ((h | h) | h) | h
      · refine ⟨0, fun m _ => phe_of_eval ?_⟩
        unfold trueLit at h
        split at h
        · simp only [fevalA]
        · cases h
      · exact (hLowW b h).imp fun _ h m hm => phe_of_eval (h m hm)
      · exact (hHoldF b h).imp fun _ h m hm => phe_of_eval (h m hm)
      · exact hPlowF b h
    have hq1 := hq q' hq'
    simp only [Bool.or_eq_true, List.any_eq_true] at hq1
    rcases hq1 with hq1 | hpq
    swap
    · -- a proposition of the query that a proposition of the input is lowered to
      refine .inr ?_
      simp only [pqOk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hpq
      obtain ⟨⟨⟨hch, hqi⟩, hprs⟩, q, hqR, hlq⟩ := hpq
      refine ⟨hqi, boolAppsT_of_pchain hch, ?_⟩
      rw [← hFb0] at hprs
      obtain ⟨f0, hf0⟩ := queryProps_holds hO hsol hFin q hqR
      -- the Boolean expressions are lowered soundly
      have hValP : ∀ (E' : Env) B (Γ : Id → Option (Expr × LK)) env e e' k fuel v,
          EnvOk (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds
            (CodeTy O R L) B Γ env E' (linkCT O cd R L) →
          Inox.Lowered.lowersCheck (L.sig R) 1000 Γ e e' k = true →
          feval noGraph O R.program fuel env e = .Ok v →
          Has (L.sig R).kinds (CodeTy O R L) k v ∧
            ∃ v', VK (L.sig R).cmap (codesT O R.program cd) k v v' (linkCT O cd R L) ∧ ∃ B' : Int, ∀ m, B' ≤ m →
              feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O (linkProgram R r L0) m E' e' = .Ok v' := by
        intro E' B Γ env e e' k fuel v hEo hlc hev
        obtain ⟨hh, v', rv, B', -, hm⟩ := Inox.Lowered.lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
          hLamC hInl hRef hMerge hBase hPS rfl fuel.toNat ((Inox.Lowered.lowers_sound _ 1000).1 _ _ _ _ hlc)
          _ env _ hEo fuel (Int.self_le_toNat fuel) _ hev
        exact ⟨hh, v', rv, max fuel B', hm⟩
      -- the lowering where no condition of an assumption of the query holds of its own
      have hok0 := qLow_okU (U := L.pqU R) (Ps := R.funs)
        (Pqs := r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L0))
        (Itop := fun _ _ => True) (leaf := pqLeaf (L.sig R)) (Gq := fun _ _ => false) hO
        (fun p hp => by
          have h := (hprs p hp).1
          rw [predPairOk_pqLow] at h
          exact h) (fun _ _ => rfl)
        (fun p hp => by
          obtain ⟨e, he, hen⟩ := (hprs p hp).2
          rw [← beq_iff_eq.mp hen]
          exact hGe e he)
        (fun γ env env' hI b e e' hl f hf => by
          obtain ⟨B, hEo⟩ := hI.2
          have hLw := (Inox.Lowered.lowers_sound _ 1000).1 _ _ _ _ hl
          have hSat : ∀ S : Inox.Lowered.LSig, S.at S.tenv = S := fun S => by cases S; rfl
          rw [← hSat (L.sig R)] at hLw
          exact Inox.Lowered.lowers_truth hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef
            hMerge hBase hPS (Θ := (L.sig R).tenv) hLw hEo (tyOk_nil _ _) hf)
        (fun _ _ _ _ _ h => by simp at h) hValP (unfoldQ_ok (fun _ _ => rfl) hValP)
      -- the typings of the values of the variables of the input
      have hTG := tysGraph_appGraph (cd := cd) (D := dataOf r) (O := O) (C := codesT O R.program cd) htys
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
      -- the conditions of the assumptions of the query at its top that `Link.guardQ` accepts
      -- hold: the typings of the variables of the input, whose invariants are lowered by
      -- `Link.pqLow0`
      have hok := qLow_okU (U := L.pqU R) (Ps := R.funs)
        (Pqs := r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L0))
        (Itop := fun env env' => env = Env.Env [] bs ∧ env' = Env.Env [] bs')
        (leaf := pqLeaf (L.sig R)) (Gq := L.guardQ R) hO
        (fun p hp => (hprs p hp).1) (fun _ _ => rfl)
        (fun p hp => by
          obtain ⟨e, he, hen⟩ := (hprs p hp).2
          rw [← beq_iff_eq.mp hen]
          exact hGe e he)
        (fun γ env env' hI b e e' hl f hf => by
          obtain ⟨B, hEo⟩ := hI.2
          have hLw := (Inox.Lowered.lowers_sound _ 1000).1 _ _ _ _ hl
          have hSat : ∀ S : Inox.Lowered.LSig, S.at S.tenv = S := fun S => by cases S; rfl
          rw [← hSat (L.sig R)] at hLw
          exact Inox.Lowered.lowers_truth hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef
            hMerge hBase hPS (Θ := (L.sig R).tenv) hLw hEo (tyOk_nil _ _) hf)
        (fun γ env env' hI p' hg => by
          simp only [Link.guardQ, Bool.and_eq_true, List.any_eq_true] at hg
          obtain ⟨hγ, ⟨x, T0⟩, -, hxg⟩ := hg
          obtain ⟨rfl, rfl⟩ := hI.1 hγ
          obtain ⟨B, hEo⟩ := hI.2
          split at hxg
          · next T hxT =>
            simp only [Bool.and_eq_true] at hxg
            obtain ⟨hcl, ht⟩ := hxg
            obtain ⟨v0, hv0, hty⟩ := hTy x T hxT
            refine typingP_holds hO hTW (codesAtTy_link hO hTW) (fun _ => rfl) hTG hRH hBI hIH hEo
              (fun hl B bs env' hE fuel v hv => ?_) (fun es T a hl v bsE hu hty => ?_) 40 _ _ none p'
              ht v0 [] (fun A m => by simp only [fevalA, env_vars, hv0]) (hty hcl)
              (fun _ _ h => by cases h)
            · obtain ⟨h1, v', h2, B', -, h3⟩ := lowers_eval0 hO hTW hF hC hGn hSrc hApp hUn hUnT hGF
                hLamC hInl hRef hMerge hBase hPS rfl fuel.toNat hl _ _ _ hE
                fuel (Int.self_le_toNat fuel) _ hv
              exact ⟨h1, v', h2, B', h3⟩
            · -- the invariant of the datatype holds of the value, and its call is lowered
              unfold invLeafP at hl
              split at hl
              · next s tps =>
                split at hl
                · next s0 tp f eqf hsl =>
                  obtain ⟨N0, hN0⟩ := inv_call_holds hO hTW hBI hIH (bs := bs) (fun m => hu _ m) hty hsl
                  have hl0 := (low_inv_eq (L.pqLow0 R) (qInv (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
        (linkProgram R r L0) (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L)
        (linkCT O cd R L) fun _ _ => True) 1000
                    (false, γ.2) true _ a).trans hl
                  exact PolLow.sound hO hok0 (γ := (false, γ.2)) ⟨fun _ => trivial, B, hEo⟩ hl0
                    (Inox.FMono.ftruth_of_bool (hN0 N0 (le_refl _)))
                · cases hl
              · cases hl
          · cases hxg)
        hValP (unfoldQ_ok (fun _ _ => rfl) hValP)
      have hl' := (low_inv_eq (L.pqLow R) (qInv (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
        (linkProgram R r L0) (L.sig R).cmap (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L)
        (linkCT O cd R L) fun env env' => env = Env.Env [] bs ∧ env' = Env.Env [] bs') 1000 (true, L.ctx R) true q q').trans hlq
      obtain ⟨N, hN⟩ := PolLow.sound hO hok (γ := (true, L.ctx R)) ⟨fun _ => ⟨rfl, rfl⟩, 0, hEnv⟩ hl' hf0
      exact ⟨N, hN N (le_refl _)⟩
    refine .inl ?_
    rcases hq1 with ((((htd | hlowC) | hlit) | ⟨q, hqf, hqq⟩) | hplow) | hasm
    · -- what the query says of the variable for the truth of a quantifier
      exact hPHq q' (hTdef q' htd)
    pick_goal 5
    · -- the conjunct that the constraints are lowered to, under assumptions of typings
      rcases hasm with (hasm | hasm) | hasm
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
      · -- without the typings that are assumed anywhere in it
        simp only [droppedOk, Bool.and_eq_true, Bool.not_eq_true'] at hasm
        obtain ⟨⟨-, hfe⟩, hok⟩ := hasm
        obtain ⟨N, hN⟩ := hOk _ hok
        obtain ⟨N', hN'⟩ := ev_all (Q := fun m e => feval (appGraph cd O R L (codesT O R.program cd)
            (dataOf r)) O (linkProgram R r L0) m (Env.Env [] bs') e = .Ok (.BoolV true)) _
          fun e he => (List.mem_append.mp he).elim
            (fun he => (hAsm (iteTrue e) (List.mem_filter.mp he).2).imp fun _ h m hm =>
              fevalA_of_boolA (iteTrue_true (h m hm)))
            fun he => ⟨0, fun m _ => hFree e (List.mem_filter.mp he).2 m⟩
        exact hPHq q' ⟨max N N', fun m hm => phe_of_eval ((dropG_eval
          (hN' _ (le_trans (le_max_right N N') hm)) 100 q').symm.trans
          ((hN _ (le_trans (le_max_left N N') hm)).2 hfe))⟩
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
      exact queryQ_of_chain hplain hq' rfl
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
        have hWy : WD y = none := by
          simp only [WD, truthVal, truth_lit hyq, Option.map_none]
        have hyb : (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y = some .BooleanType := by
          revert hyb
          cases (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y with
          | none => simp
          | some T => cases T <;> simp
        obtain ⟨p, hp, hpy⟩ := List.any_eq_true.mp hy
        have hl := hl' y (List.mem_map.mpr ⟨p, hp, beq_iff_eq.mp hpy⟩)
        simp only [g, queryVal, hpre, hAWnone y hnw, hnw, hyb, hWy, Option.getD_none] at hl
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
    obtain ⟨n', hn⟩ := hFins q hqf
    have hqN := (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left n' 0) q _).ok hn
    suffices hsub : ∃ B' : Int, ∀ f, B' ≤ f → feval (appGraph cd O R L (codesT O R.program cd) (dataOf r)) O
        (linkProgram R r L0) f (Env.Env [] bs') (lamSub L q') = .Ok (.BoolV true) by
      obtain ⟨N, hN⟩ := hLS q' hsub
      exact ⟨N, hN N (le_refl _)⟩
    rcases hqq with hqq | hqq
    · obtain ⟨B', hB'⟩ := holds_sound hO hTW hTQ hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl
        hRef hMerge hBase hPS rfl (Pc := R.sorted) ⟨rfl, rfl⟩
        (fun _ _ _ _ hd hcl ht => ⟨dsorts_has hO hTW (fun _ _ _ _ _ _ _ => trivial) hd hcl ht, dsorts_noCloT hO hTW hd hcl ht⟩) hBI hIH hTr hRH hGFs hTI hUp rfl hCgW hEnv hW (keysIn_link hwkN)
          (qdOf_wf hO (dataOk_of_check (by
            simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1)) hLrefs) (hTk _ hEnv fun _ _ h => h) hBxR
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
      obtain ⟨B', hB'⟩ := lets_sound hO hTW hF hC hGn hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hPS rfl hTr hTI hUp
        hSk 1000 _ [] [] _ q (lamSub L q') (max n' 0) (le_max_right _ _) rfl hEnv
        (by simp) (by simp) hqq hqN
      exact ⟨_, hB'⟩
  obtain ⟨bs0, hbs0, hEnvI, hl0, hvs0, hvsT0, hsol0, hFree, hGd, hTV0, hTr0, hLemB0, hTy0, hSide0,
    hSim0, hLift0, hEnv0, hLV0, hLVF0⟩ := key fun _ => 0
  -- the functions of the failures of the applications of codes
  have hFails : ∀ p ∈ L0.nf, nfCheck R r L0 p = true ∧
      NoAnswer (appGraph cd O R L (codesT O R.program cd) (dataOf r)) p.1 p.2 :=
    nf_noAnswer hLL hnfnd
  have hLcm : (L0.sig R).cmap = (L.sig R).cmap := by rcases hLL with rfl | rfl <;> rfl
  refine ⟨_, _, hGe, hFree, hGd, List.Forall₂.imp (fun _ _ k hc =>
      hTQ.det hO (q := .has_type _ _ _ _) (k hc)) hvsT0,
    fun bs hb hwf => ?_, ⟨L, hlinkL, rfl, by
      have hFC : L0.fnCodes O (linkCd O R.program) R = L.fnCodes O cd R := by
        rcases hLL with rfl | rfl <;> rfl
      have hCT : linkCT O (linkCd O R.program) R L0 = linkCT O cd R L := by
        rcases hLL with rfl | rfl <;> rfl
      have hOp : L0.mngC O (linkCd O R.program) R = L.mngC O cd R := by
        have h : L0.mng R = L.mng R := by rcases hLL with rfl | rfl <;> rfl
        funext t
        rw [Link.mngC, Link.mngC, hCT, h]
      rw [hLcm, hLtys, hFC, hOp]; exact tysGraph_appGraph htys, by
      have hCT : linkCT O (linkCd O R.program) R L0 = linkCT O cd R L := by
        rcases hLL with rfl | rfl <;> rfl
      have hCd : CodeTy O R L0 = CodeTy O R L := by rcases hLL with rfl | rfl <;> rfl
      have hSg : (L0.accepted R r).sig R = L.sig R := hLA
      exact ⟨by rw [hCT, hCd, hSg]; exact hTr0, hTy0, hAppsT, hFails, hCodesT, hGfsT, hit,
        fun g K V h => mapConsts_graph (by rcases hLL with rfl | rfl <;> exact h),
        by
          have h := appArgs_link (R := R) hO.toSoundRest hψ hψr hgtc hwac
          rcases hLL with rfl | rfl <;> exact h,
        by unfold LemsBack; rw [hCT, hCd, hSg]; exact hLemB0⟩, fun bs hb => by
      rw [hbs0] at hb; cases hb
      have hTVeq : ∀ Γ, Inox.TypedTerms.qVars R L0 Γ = Inox.TypedTerms.qVars R L Γ := by
        rcases hLL with rfl | rfl <;> exact fun _ => rfl
      have hCT : linkCT O (linkCd O R.program) R L0 = linkCT O cd R L := by
        rcases hLL with rfl | rfl <;> rfl
      have hWGeq : ∀ Γ, Inox.TypedTerms.witGroups R L0 Γ = Inox.TypedTerms.witGroups R L Γ := by
        rcases hLL with rfl | rfl <;> intro Γ <;>
          exact ((witGroups_inBs R _ _ Γ).trans (witGroups_refs R L0 _ _ Γ)).symm
      have hDG : ∀ G, DepGraph O R r L0 G = DepGraph O R r L G := by
        rcases hLL with rfl | rfl <;> exact fun _ => rfl
      have hOu : L0.outer = L.outer := by rcases hLL with rfl | rfl <;> rfl
      rw [hLcm, hTVeq, hWGeq, hCT, hOu, hDG]; exact hTV0,
      ⟨_, hLL⟩, hSim0, hAB, hLift0, fun bs hb => by rw [hbs0] at hb; cases hb; exact hEnv0,
      fun bs hb => by rw [hbs0] at hb; cases hb; exact hLV0,
      fun bs hb => by rw [hbs0] at hb; cases hb; exact hLVF0⟩, fun bs hb => ?_, ⟨hvs0, bs0, hbs0, fun q hq => (hsol0 q hq).elim
      (fun h => h.imp fun _ h => h.imp Inox.FMono.ftruth_of_bool fun h => ⟨h.1,
        queryQ_of_fnEq hplain hq h.1, h.2⟩) fun h => h.2.2.imp fun _ h => .inl h⟩, hAnsN⟩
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
      witFOk_sound hO hEC hTW hCC (dataOk_of_check (by
          simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1))
        (foData_of_source hsrc) (progData_programWithR _ _ _ _ _) hdm hrm hrmF hψ hψr hgtc hwac hC hKp hEnvI
        (by rw [hLdw]; exact (hWI bs hbs).1) (fun h => chainCodeT_eq h) hSide0 h
    have hwC : ∀ {w : WitF}, witCOk R r L w = true → _ := fun {w} h =>
      witCOk_sound hO hEC hTW hCC (dataOk_of_check (by
          simp only [sourceCheck, Bool.and_eq_true] at hsrc; exact hsrc.1.1.1.1))
        (foData_of_source hsrc) (progData_programWithR _ _ _ _ _) hdm hrm hrmF hψ hψr hgtc hwac hC hKp hEnvI
        (by rw [hLdw]; exact (hWI bs hbs).1) (fun h => chainCodeT_eq h) hSide0 h
    have hLnf : L.nf = L0.nf := by rcases hLL with rfl | rfl <;> rfl
    refine ⟨fun a ha => ?_, fun w hw => ?_, fun w hw => ?_⟩
    · -- the applications that the constraints of the query need have values, as these hold
      simp only [appOksOf, List.mem_flatMap] at ha
      obtain ⟨q, hq, ha⟩ := ha
      obtain ⟨⟨f, cs⟩, hfc, hp⟩ := List.mem_filterMap.mp ha
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hp
      obtain ⟨T, -, s, -, rfl⟩ := hp
      obtain ⟨n, hn⟩ := (hsol0 q hq).resolve_right fun h => by rw [h.2.1] at hfc; cases hfc
      obtain ⟨cf, x, h1, h2⟩ := query_apps (hn.imp id (fun h => h.2)) (f, cs) hfc
      exact ⟨cf, h1, n, x, h2⟩
    · -- the witnesses with failures
      have hw' := hwL.1 w hw
      split at hw'
      · next happ =>
        obtain ⟨ca, cb, cs, h1, h2, h3, h4⟩ := hwF hw'
        have hfl : w.1.fail = true := by
          simpa [happ] using (List.mem_filter.mp hw).2
        refine ⟨ca, cb, cs, h1, h2, h3, _, _, .inl ⟨hfl, (@decide_eq_true_iff _ (Classical.propDecidable _)).symm⟩,
          .inl ⟨hfl, (@decide_eq_true_iff _ (Classical.propDecidable _)).symm⟩, fun h => ?_⟩
        rcases (h4 h).1 with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨n, x, m, y, hx, hy, hxy⟩
        · exact .inl fun e => h6 ((@decide_eq_true_iff _ (Classical.propDecidable _)).mp
            (e.symm.trans ((@decide_eq_true_iff _ (Classical.propDecidable _)).mpr h5)))
        · exact .inl fun e => h5 ((@decide_eq_true_iff _ (Classical.propDecidable _)).mp
            (e.trans ((@decide_eq_true_iff _ (Classical.propDecidable _)).mpr h6)))
        · exact .inr ⟨decide_eq_false fun hf => hf n x hx, decide_eq_false fun hf => hf m y hy,
            x, y, .inl ⟨happ, n, hx⟩, .inl ⟨happ, m, hy⟩, hxy⟩
      · -- those of codes, whose failures the graph answers by whether it answers the applications
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hw'
        obtain ⟨hnf, hw'⟩ := hw'
        obtain ⟨ca, cb, cs, h1, h2, h3, h4⟩ := hwC hw'
        obtain ⟨gg, ff, hgg, hff, hno⟩ := (hFails (w.1.name, w.2.1.name) (hLnf ▸ hnf)).2
        obtain ⟨ba, hba, hna⟩ := hno (ca :: cs)
        obtain ⟨bb, hbb, hnb⟩ := hno (cb :: cs)
        refine ⟨ca, cb, cs, h1, h2, h3, ba, bb, .inr ⟨1, [], fcall_of_graph hff hba⟩,
          .inr ⟨1, [], fcall_of_graph hff hbb⟩, fun h => ?_⟩
        obtain ⟨gg', hgg', h5, -⟩ := h4 h
        rw [hgg] at hgg'
        cases hgg'
        rcases h5 with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨x, y, hx, hy, hxy⟩
        · exact .inl fun e => hnb.mp (e ▸ hna.mpr h5) h6
        · exact .inl fun e => hna.mp (e ▸ hnb.mpr h6) h5
        · exact .inr ⟨Bool.eq_false_iff.mpr fun e => hna.mp e ⟨x, hx⟩,
            Bool.eq_false_iff.mpr fun e => hnb.mp e ⟨y, hy⟩, x, y,
            .inr ⟨1, [], fcall_of_graph hgg hx⟩, .inr ⟨1, [], fcall_of_graph hgg hy⟩, hxy⟩
    · -- the witnesses without failures
      have hw' := hwL.2 w hw
      split at hw'
      · next happ =>
        obtain ⟨ca, cb, cs, h1, h2, h3, h4⟩ := hwF hw'.2
        refine ⟨ca, cb, cs, h1, h2, h3, fun h => ?_⟩
        obtain ⟨n, x, m, y, hx, hy, hxy⟩ := (h4 h).2 hw'.1
        exact ⟨x, y, .inl ⟨happ, n, hx⟩, .inl ⟨happ, m, hy⟩, hxy⟩
      · -- those of codes
        obtain ⟨ca, cb, cs, h1, h2, h3, h4⟩ := hwC hw'.2
        refine ⟨ca, cb, cs, h1, h2, h3, fun h => ?_⟩
        obtain ⟨gg, hgg, -, h5⟩ := h4 h
        obtain ⟨x, y, hx, hy, hxy⟩ := h5 hw'.1
        exact ⟨x, y, .inr ⟨1, [], fcall_of_graph hgg hx⟩, .inr ⟨1, [], fcall_of_graph hgg hy⟩, hxy⟩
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
        (flatMap_sub fun e _ => witsC_sub O (L.wits R) L.ω _ e).subset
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
  obtain ⟨bs1, hbs1, -, hl1, hvs1, -, hsol1, -⟩ := key sk1
  have hsrc2 := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc2
  have hΓv := varsFresh_of_check (foData_of_source hsrc) hsrc2.1.2
  open Eo SmtEval Smtm in
  have hsame : ∀ s' ∈ sigsR r, ∀ ws,
      applyAll (Inox.Fresh.setConst (nm y) .Int M (.Numeral i))
        (__smtx_model_eval (Inox.Fresh.setConst (nm y) .Int M (.Numeral i))
          (.UConst (nm s'.name) (s'.toDef (dataOf r)).ty)) ws =
      applyAll M (__smtx_model_eval M (.UConst (nm s'.name) (s'.toDef (dataOf r)).ty)) ws := by
    intro s' hs' ws
    rw [applyAll_setConst, eval_uconst_setConst M _ (fun ⟨h1, _⟩ =>
      hΓv.fresh (y, .IntegerType) (Inox.Lowered.mem_of_lookup hyI') s' hs' (nm_inj h1).symm)]
  refine base_true_of_predsP hO hty hsrc hplain hGe hFree
    (quantsAgree_link hO hTW (sigOk_of_check (dataOk_of_check hsrc2.1.1.1.1)
      (foData_of_check hsrc2.1.1.1.1) hsrc2.1.1.1.2)) hvs1 hbs1
    (fun q hq hqi => (hsol1 q hq).resolve_right fun h => by
      have h1 := h.1
      rw [Option.isNone_iff_eq_none] at h1
      rw [h1] at hqi
      cases hqi)
    (fun q hq hpq => (hsol1 q hq).elim
      (fun ⟨n, hn⟩ => ⟨n, hn.elim Inox.FMono.ftruth_of_bool fun h => by
        rw [fnEq_of_propQuery hpq] at h; cases h.1⟩) fun h => h.2.2)
    (Inox.Fresh.wf_setConst hwf (v := .Numeral i) rfl rfl)
    ⟨fun m => (hA.1 m).of_same hsame, fun x T hx w hw => ?_⟩ (fun m => (hA.2.2 m).of_same hsame) t ht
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
    {R : InputRead} {L0 : Link} [PerLink O R L0]
    (hplain : predsCheckP (linkQuants R r L0) r = true)
    (hlink : linkCheck R r L0 = true) (htyped : typedCheck R r L0 = true) (hft : R.funTysOk = true)
    (hfnT : fnTCheck R r L0 = true) (hinst : ‹FunTyping› = mkTyping (linkHs R r L0))
    (hit : R.InterpsTyped O) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L0)) :
    ∀ vs, WitFIn O R L0 vs → InputSolution O R vs → ∃ G vs', LinkModelBase O R r L0 G vs' ∧
      (∀ g, L0.answers g = false → G g = none) := by
  intro vs hWI hsol
  obtain ⟨G, vs', hG, hU, hGd, hT, hWv, hL, hSS, hS, hAns⟩ :=
    input_link_model_base_core hO hEC hRsp hty hsrc hplain hlink htyped hft hfnT hinst hit hTW hTQ vs hWI hsol
  exact ⟨G, vs', ⟨hG, hU, hGd,
    fun ht => hT.imp fun _ _ k => k (.inl (List.isEmpty_iff.mp ht)),
    hWv, hL, hSS, hS⟩, hAns⟩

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

section Interps
variable (R : InputRead) (is : List Interpretation)
theorem wkeys_interps (L : Link) : L.wkeys { R with interps := is } = L.wkeys R := rfl
theorem dlc_interps (L : Link) (P : Program) (M : List (Id × List Ty × Id)) :
    dataLinkCheck { R with interps := is } L P M = dataLinkCheck R L P M := rfl
theorem keptPairs_interps (L : Link) (P : Program) (M : List (Id × List Ty × Id)) :
    keptPairs { R with interps := is } L P M = keptPairs R L P M := rfl
theorem refs_interps (L : Link) : L.refinements { R with interps := is } = L.refinements R := by
  simp only [Link.refinements, Link.instIds, Link.fieldRef]
theorem fb_interps (r : TermSteps) (L : Link) :
    freeBodies { R with interps := is } r L = freeBodies R r L := rfl
theorem lp_interps (r : TermSteps) (L : Link) :
    linkProgram { R with interps := is } r L = linkProgram R r L := by
  unfold linkProgram; rw [refs_interps, fb_interps]
theorem final_interps : InputRead.final { R with interps := is } = R.final := rfl
theorem finals_interps : InputRead.finals { R with interps := is } = R.finals := rfl
theorem typings_interps : typings { R with interps := is } = typings R := rfl
theorem exs_interps : Link.exs { R with interps := is } = Link.exs R := rfl
theorem wits_interps (L : Link) : L.wits { R with interps := is } = L.wits R := rfl
theorem falseQ_interps (S : LSig) (L : Link) (D : List Data) (Sq : List Sig)
    (Γt : List (Id × Ty)) (τok : TypGuards) (cg : Wits) (ω : List (Id × Id)) :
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
theorem laTy_interps (L : Link) : L.laTy { R with interps := is } = L.laTy R := by
  have h : L.capTy { R with interps := is } = L.capTy R := by
    funext T; simp only [Link.capTy, argN_interps]; rfl
  funext c x; unfold Link.laTy; simp only [h]; rfl

theorem laCheck_interps (r : TermSteps) (L : Link) : laCheck { R with interps := is } r L = laCheck R r L := by
  funext c p; unfold laCheck; simp only [laTy_interps]; rfl

theorem lamFree_interps (r : TermSteps) (L : Link) : lamFree { R with interps := is } r L = lamFree R r L := by
  funext p; unfold lamFree; simp only [laCheck_interps]; rfl

theorem lamCheck_interps (L : Link) : lamCheck { R with interps := is } L = lamCheck R L := by
  funext p; unfold lamCheck; simp only [Link.laCtx, laTy_interps]; rfl

theorem lrCheck_interps (L : Link) : lrCheck { R with interps := is } L = lrCheck R L := by
  funext p; unfold lrCheck; simp only [Link.laCtx, laTy_interps]; rfl

theorem lcCheck_interps (r : TermSteps) (L : Link) : lcCheck { R with interps := is } r L = lcCheck R r L := by
  funext p; unfold lcCheck; simp only [Link.laCtx, laTy_interps, laCheck_interps]; rfl

theorem lfCheck_interps (r : TermSteps) (L : Link) : lfCheck { R with interps := is } r L = lfCheck R r L := by
  funext p; unfold lfCheck; simp only [Link.laCtx, laTy_interps]; rfl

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
    unintsCheck { R with interps := is } r L = unintsCheck R r L := by
  have hi : L.rkInsts { R with interps := is } = L.rkInsts R := by
    funext D
    unfold Link.rkInsts
    rfl
  have hd : deepParOk { R with interps := is } r L = deepParOk R r L := by
    have h : deepSort { R with interps := is } r L = deepSort R r L := by
      funext T A
      simp only [deepSort, argN_interps, hi]
      rfl
    funext T
    simp only [deepParOk, h]
    rfl
  have hg : guardSortsOk { R with interps := is } r L = guardSortsOk R r L := by
    simp only [guardSortsOk, hd]
    rfl
  simp only [unintsCheck, hg]
  rfl
end Interps

theorem sig_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    L.sig { R with interps := is } = L.sig R := rfl

theorem ds_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    L.ds { R with interps := is } = L.ds R := rfl

theorem invLowFn_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    invLowFn { R with interps := is } r L = invLowFn R r L := rfl

theorem refPar_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    L.refPar { R with interps := is } = L.refPar R := by
  funext T; simp only [Link.refPar, argC_interps]; rfl

theorem invLowFnA_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    invLowFnA { R with interps := is } r L = invLowFnA R r L := rfl

theorem refsOf_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    L.refsOf { R with interps := is } = L.refsOf R := by
  unfold Link.refsOf; simp only [refPar_interps]; rfl

theorem funCheck_interps (S : LSig) (R : InputRead) (is : List Interpretation) :
    funCheck S { R with interps := is } = funCheck S R := rfl

theorem rfreeOf_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) :
    ∀ n L, Link.rfreeOf { R with interps := is } r n L = Link.rfreeOf R r n L
  | 0, _ => rfl
  | n + 1, L => by
    simp only [Link.rfreeOf, sig_interps, fb_interps, funCheck_interps, rfreeOf_interps R is r n]

theorem withRefs_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    L.withRefs { R with interps := is } r = L.withRefs R r := by
  simp only [Link.withRefs, refsOf_interps, rfreeOf_interps]

theorem ctx_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    L.ctx { R with interps := is } = L.ctx R := rfl

theorem unfTypingOk_interps (R : InputRead) (is : List Interpretation) (L : Link)
    (Γ : Id → Option (Expr × LK)) (ps : List PartDef) :
    ∀ (n : Nat) (es : Expr) (T : Ty) (κ : Option (Id × List Param)) (a : Expr),
      unfTypingOk { R with interps := is } L Γ ps n es T κ a = unfTypingOk R L Γ ps n es T κ a
  | 0, _, _, _, _ => rfl
  | n + 1, es, T, κ, a => by
    have ih : unfTypingOk { R with interps := is } L Γ ps n = unfTypingOk R L Γ ps n := by
      funext es T κ a; exact unfTypingOk_interps R is L Γ ps n es T κ a
    unfold unfTypingOk
    simp only [ih]
    unfold aboutPath leafTypingOk testAt refTypingOk plainOk InputRead.sorted
    rfl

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

theorem depTypedIn_interps (R : InputRead) (is : List Interpretation) (ok : Ty → LK → Bool) (L : Link) (S : LSig)
    (Γ : Id → Option (Expr × LK)) :
    depTypedIn { R with interps := is } ok L S Γ = depTypedIn R ok L S Γ := by
  funext g e
  simp only [depTypedIn, pathsTo_interps, depTy_interps]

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
  have h' : ∀ y T, depTypedIn (InputRead.only { R with interps := is } y T)
      (L.fnKindOk { R with interps := is }) L = depTypedIn (R.only y T) (L.fnKindOk R) L :=
    fun y T => by funext S Γ; exact depTypedIn_interps (R.only y T) is (L.fnKindOk R) L S Γ
  simp only [witTypedAsm, h, h']
  rfl

theorem typGuards_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    typGuards { R with interps := is } L = typGuards R L := by
  funext Γ x T g
  simp only [typGuards, witTypedAsm_interps, unfTypingOk_interps]

theorem depTypedAsm_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    depTypedAsm { R with interps := is } L = depTypedAsm R L := by
  funext g e
  simp only [depTypedAsm, depTypedIn_interps]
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

theorem droppedOk_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (Γs : List (Id × Ty)) (ok : Expr → Bool) :
    droppedOk { R with interps := is } r L Γs ok = droppedOk R r L Γs ok := by
  funext q; simp only [droppedOk, heldConds, typedAsm_interps]
  rfl

theorem lowerOk_interps (R : InputRead) (is : List Interpretation) (L : Link)
    (M : List (Id × List Ty × Id)) :
    lowerOk { R with interps := is } L M = lowerOk R L M := rfl

theorem guardElem_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    L.guardElem { R with interps := is } r = L.guardElem R r := rfl

theorem lowerConsWBy_interps (R : InputRead) (is : List Interpretation) (L : Link)
    (rfm : LSig → (Id → Option (Expr × LK)) → List Param → Expr → List Id → Option Expr) :
    lowerConsWBy rfm { R with interps := is } L = lowerConsWBy rfm R L := by
  funext M gs cs q'
  unfold lowerConsWBy
  simp only [sig_interps, ctx_interps]
  rfl

theorem lowerOkW_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (M : List (Id × List Ty × Id)) :
    lowerOkW { R with interps := is } r L M = lowerOkW R r L M := by
  funext q'
  unfold lowerOkW lowerConsW
  simp only [lowerConsWBy_interps, guardElem_interps, typings_interps]
  rfl

theorem lowM_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    lowM { R with interps := is } r L = lowM R r L := rfl

theorem pathsFrom_interps (R : InputRead) (is : List Interpretation) :
    ∀ n p, pathsFrom { R with interps := is } n p = pathsFrom R n p
  | 0, _ => rfl
  | n + 1, p => by
    have h : pathsFrom { R with interps := is } n = pathsFrom R n :=
      funext (pathsFrom_interps R is n)
    simp only [pathsFrom, pathSels, depTy_interps, h]

theorem depsOn_interps (R : InputRead) (is : List Interpretation) :
    depsOn { R with interps := is } = depsOn R := by
  funext δ; simp only [depsOn, depTy_interps]

theorem heldFacts_interps (R : InputRead) (is : List Interpretation) :
    InputRead.heldFacts { R with interps := is } = R.heldFacts := by
  simp only [InputRead.heldFacts, pathTypings, typings_interps, final_interps, pathsFrom_interps,
    depTy_interps, depsOn_interps]

theorem guardOk_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    guardOk { R with interps := is } r L = guardOk R r L := by
  funext q'
  unfold guardOk
  simp only [sig_interps, ctx_interps, keptPairs_interps, lp_interps,
    heldFacts_interps, exs_interps, typGuards_interps, typedAsm_interps]
  rfl

theorem guardOkN_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    ∀ n, guardOkN { R with interps := is } r L n = guardOkN R r L n
  | 0 => by funext g; simp only [guardOkN, guardOk_interps]
  | n + 1 => by funext g; simp only [guardOkN, guardOk_interps, guardOkN_interps R is r L n]

theorem lowerQuant_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (M : List (Id × List Ty × Id)) :
    lowerQuant { R with interps := is } r L M = lowerQuant R r L M := rfl

theorem truth_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (y : Id) : L.truth { R with interps := is } r y = L.truth R r y := rfl

theorem truthVarOf_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    truthVarOf { R with interps := is } r L = truthVarOf R r L := rfl

theorem fkR_interps (R : InputRead) (is : List Interpretation) (L : Link) (S : LSig) (all : Bool)
    (D : List Data) (Sq : List Sig) (Γt : List (Id × Ty)) :
    fkR S { R with interps := is } L all D Sq Γt = fkR S R L all D Sq Γt := rfl

theorem plowIn_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    plowIn { R with interps := is } r L = plowIn R r L := by
  funext A c q q'
  unfold plowIn
  simp only [sig_interps, fkR_interps]

theorem freeElem_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    L.freeElem { R with interps := is } r = L.freeElem R r := rfl

theorem quantProp_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    quantProp { R with interps := is } r L = quantProp R r L := by
  funext c e e'
  unfold quantProp
  rw [sig_interps, plowIn_interps, lowM_interps, guardElem_interps, freeElem_interps]
  rfl

theorem plowR_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    plowR { R with interps := is } r L = plowR R r L := by
  funext q q'
  unfold plowR
  simp only [sig_interps, ctx_interps, keptPairs_interps, lp_interps,
    heldFacts_interps, exs_interps, wits_interps, falseQ_interps, typGuards_interps, guardOkN_interps,
    truthVarOf_interps, lowerQuant_interps, quantProp_interps]
  rfl

theorem plowTo_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    plowTo { R with interps := is } r L = plowTo R r L := by
  funext q q'
  unfold plowTo
  simp only [plowR_interps]

theorem plowOk_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    plowOk { R with interps := is } r L = plowOk R r L := by
  funext q'
  unfold plowOk
  simp only [plowTo_interps]
  rfl

theorem pqLow0_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    L.pqLow0 { R with interps := is } = L.pqLow0 R := by
  unfold Link.pqLow0 Link.pqU Link.pqUfs Link.predPairs
  simp only [sig_interps]
  rfl

theorem typingP_interps (R : InputRead) (is : List Interpretation) (L : Link)
    (Γ : Id → Option (Expr × LK)) :
    ∀ (n : Nat) (es : Expr) (T : Ty) (κ : Option (Id × List Param)) (a : Expr),
      typingP { R with interps := is } L Γ n es T κ a = typingP R L Γ n es T κ a
  | 0, _, _, _, _ => rfl
  | n + 1, es, T, κ, a => by
    have ih : typingP { R with interps := is } L Γ n = typingP R L Γ n := by
      funext es T κ a; exact typingP_interps R is L Γ n es T κ a
    unfold typingP invLeafP
    simp only [ih, unfTypingOk_interps, pqLow0_interps]
    unfold testAt plainOk
    rfl

theorem guardQ_interps (R : InputRead) (is : List Interpretation) (L : Link) :
    L.guardQ { R with interps := is } = L.guardQ R := by
  funext γ p'
  unfold Link.guardQ
  simp only [typingP_interps]
  rfl

theorem pqOk_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    pqOk { R with interps := is } r L = pqOk R r L := by
  funext q'
  unfold pqOk Link.pqLow Link.pqU Link.pqUfs Link.predPairs
  simp only [sig_interps, ctx_interps, fb_interps, guardQ_interps]
  rfl

theorem truthDefOk_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    truthDefOk { R with interps := is } r L = truthDefOk R r L := by
  funext q
  unfold truthDefOk truthDef
  simp only [truth_interps, sig_interps, ctx_interps, keptPairs_interps, lp_interps, heldFacts_interps,
    exs_interps, typGuards_interps, lowerQuant_interps, lowM_interps, plowTo_interps]
  rfl

theorem sorted_interps (R : InputRead) (is : List Interpretation) :
    { R with interps := is }.sorted = R.sorted := rfl

theorem qdOf_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    qdOf { R with interps := is } r L = qdOf R r L := rfl

theorem typFnsCheck_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    typFnsCheck { R with interps := is } r L = typFnsCheck R r L := by
  unfold typFnsCheck
  rw [lp_interps, show typFnOk { R with interps := is } L = typFnOk R L from rfl]
  rfl

theorem linkCheckAt_interps (R : InputRead) (is : List Interpretation) (r : TermSteps)
    (L : Link) : linkCheckAt { R with interps := is } r L = linkCheckAt R r L := by
  unfold linkCheckAt linkCheckWith qArms
  simp only [sig_interps, ctx_interps, wkeys_interps, dlc_interps, keptPairs_interps, lp_interps,
    fb_interps, finals_interps, heldFacts_interps, exs_interps, typGuards_interps, refs_interps, app_interps,
    instFields_interps, unints_interps, fieldKind_interps, typedAsmsOk_interps, strippedOk_interps, droppedOk_interps,
    lowerOk_interps, lowerOkW_interps, plowOk_interps, pqOk_interps, lowM_interps, truthDefOk_interps,
    rapp_interps, gt_interps, wa_interps, lamFree_interps, wits_interps, sorted_interps, qdOf_interps,
    typFnsCheck_interps]
  repeat' refine congrArg₂ Bool.and ?_ ?_
  all_goals rfl

theorem lemsCheck_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    lemsCheck { R with interps := is } r L = lemsCheck R r L := rfl

theorem accepted_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    L.accepted { R with interps := is } r = L.accepted R r := by
  simp only [Link.accepted, refsOf_interps, linkCheckAt_interps, withRefs_interps, lemsCheck_interps]

theorem linkPredEval_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    linkPredEval { R with interps := is } r L = linkPredEval R r L := by
  simp only [linkPredEval, accepted_interps]; rfl

theorem linkVals_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    linkVals { R with interps := is } r L = linkVals R r L :=
  rfl

theorem linkAlts_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (V : Inox.TypedTerms.ValSig) :
    linkAlts { R with interps := is } r L V = linkAlts R r L V := by
  unfold linkAlts linkBuild
  rw [linkPredEval_interps, refs_interps]
  rfl

theorem witFOk_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    witFOk { R with interps := is } r L = witFOk R r L := by
  funext w
  unfold witFOk
  simp only [Link.ansTy, sig_interps, ctx_interps, ds_interps]
  rfl

theorem witCOk_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    witCOk { R with interps := is } r L = witCOk R r L :=
  rfl

theorem witFlag_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    witFlag { R with interps := is } r L = witFlag R r L := by
  simp only [witFlag, witsAt, withRefs_interps, witFOk_interps, witCOk_interps]

theorem fnTCheck_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    fnTCheck { R with interps := is } r L = fnTCheck R r L := by
  simp only [fnTCheck, lamCheck_interps, lcCheck_interps, lfCheck_interps,
    lrCheck_interps]

end Inox.Joined
