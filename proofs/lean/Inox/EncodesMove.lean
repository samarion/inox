import Inox.Encoded

/-! # Encodings at a signature with more elements

`Encodes` at a signature `S` gives `Encodes` at `S.withElems ek fa ta qt`, which keeps every field of `S` but
the kinds of the elements and the functions at type arguments: where the kinds of bags of `S` are kinds
of bags there too, the elements that quantifiers range over keep their kinds, and the functions at type
arguments and their totality are kept. -/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags Inox.Typing Inox.SetOps

/-- `S` with the kinds of elements `ek`, those that quantifiers range over `qt`, and the functions at type
arguments `fa`, total at `ta`. -/
abbrev Sig.withElems (S : Sig) (ek : Nat → Kind) (fa : Id → List Ty → Option (List Kind × Kind))
    (ta : Id → List Ty → Bool) (qt : Nat → Bool) : Sig :=
  { S with elemKind := ek, funsAt := fa, totalAt := ta, quant := qt }

section
variable {S : Sig} {ek : Nat → Kind} {fa : Id → List Ty → Option (List Kind × Kind)}
  {ta : Id → List Ty → Bool} {qt : Nat → Bool} {N : Names} {Te : Nat → Ty → Prop}

/-- What `S.withElems ek fa ta qt` keeps of `S`. -/
structure Sig.Extends (S : Sig) (ek : Nat → Kind) (fa : Id → List Ty → Option (List Kind × Kind))
    (ta : Id → List Ty → Bool) (qt : Nat → Bool) : Prop where
  bag : ∀ i k, BagKind S i k → BagKind (S.withElems ek fa ta qt) i k
  quant : ∀ i, S.quant i = true → ek i = S.elemKind i
  quantQ : ∀ i, S.quant i = true → qt i = true
  funsAt : ∀ f tps x, S.funsAt f tps = some x → fa f tps = some x
  totalAt : ∀ f tps, S.totalAt f tps = true → ta f tps = true

/-- A signature keeps itself. -/
theorem Sig.Extends.refl (S : Sig) : S.Extends S.elemKind S.funsAt S.totalAt S.quant :=
  ⟨fun _ _ h => h, fun _ _ => rfl, fun _ h => h, fun _ _ _ h => h, fun _ _ h => h⟩

theorem ParamKind.move (hX : S.Extends ek fa ta qt) {T T' : Ty} {k : Kind} (h : ParamKind S N Te T T' k) :
    ParamKind (S.withElems ek fa ta qt) N Te T T' k := by
  induction h with
  | elem h hq hk hT hn => exact .elem h (hX.quantQ _ hq) (hX.bag _ _ hk) hT hn
  | pure h => exact .pure h
  | bag _ hk hT hA hA' ih => exact .bag ih (hX.bag _ _ hk) hT hA hA'
  | set _ hk hA hA' hn ih => exact .set ih hk hA hA' hn
  | map _ _ hf hA hA' hn hB hB' hm ih iv => exact .map ih iv hf hA hA' hn hB hB' hm
  | tupleNil => exact .tupleNil
  | tupleCons _ _ ih ir => exact .tupleCons ih ir
  | refine _ hp ih => exact .refine ih hp

theorem ArgTy.move (hX : S.Extends ek fa ta qt) {t : Ty} {k : Kind} (h : ArgTy S N Te t k) :
    ArgTy (S.withElems ek fa ta qt) N Te t k := by
  induction h with
  | elem h hq hk => exact .elem h (hX.quantQ _ hq) (hX.bag _ _ hk)
  | refine _ ih => exact .refine ih
  | pure h hc he => exact .pure h hc he
  | bag _ hk hT ih => exact .bag ih (hX.bag _ _ hk) hT
  | set _ hk hn ih => exact .set ih hk hn
  | map _ _ hk hn hm ih iv => exact .map ih iv hk hn hm
  | tupleNil => exact .tupleNil
  | tupleCons _ _ ih ir => exact .tupleCons ih ir

theorem ArgTyAt.move (hX : S.Extends ek fa ta qt) {t : Ty} {k : Kind} (h : ArgTyAt S N Te t k) :
    ArgTyAt (S.withElems ek fa ta qt) N Te t k :=
  fun O hO T0 he tys tys' hT => (h O hO T0 he tys tys' hT).move hX

theorem ParamsOk.move (hX : S.Extends ek fa ta qt) {b : Bool} {ps ps' : List Param} {ks : List Kind}
    (h : ParamsOk S N Te b ps ps' ks) : ParamsOk (S.withElems ek fa ta qt) N Te b ps ps' ks := by
  induction h with
  | nil => exact .nil
  | cons hk _ ih => exact .cons (hk.move hX) ih
  | oneWay hb hk _ ih => exact .oneWay hb hk ih

theorem Inhab.move (hX : S.Extends ek fa ta qt) {t : Ty} (h : Inhab S Te t) :
    Inhab (S.withElems ek fa ta qt) Te t := by
  cases h with
  | int => exact .int
  | bool => exact .bool
  | elem h hq hi => exact .elem h (hX.quantQ _ hq) (by simp only [hX.quant _ hq]; exact hi)

theorem Total.move {Γ : Id → Option Kind} {e : Expr} {k : Kind} (h : Total S Γ e k) :
    Total (S.withElems ek fa ta qt) Γ e k := by
  induction h <;> constructor <;> assumption

theorem CmpExt.move {k : Kind} (h : CmpExt S k) : CmpExt (S.withElems ek fa ta qt) k := by
  induction h with
  | mk hK ht ha _ h ih =>
    refine .mk (S := S.withElems ek fa ta qt) (fun k hk => ?_) ht ha ih h
    have := hK k hk
    cases k <;> exact this

theorem InvCall.move (hX : S.Extends ek fa ta qt) {cl u : Bool} {g : Id} {tps : List Ty} {k : Kind}
    (h : InvCall S Te cl u g tps k) : InvCall (S.withElems ek fa ta qt) Te cl u g tps k := by
  obtain ⟨kb, hkb, h | ⟨h1, h2, h3⟩⟩ := h
  · exact ⟨kb, hkb, .inl h⟩
  · exact ⟨kb, hkb, .inr ⟨hX.funsAt _ _ _ h1, h2, fun hc => hX.totalAt _ _ (h3 hc)⟩⟩

/-- Closes a premise of a constructor of `Encodes` at `S.withElems ek fa ta qt`. -/
local macro "mv" : tactic => `(tactic| first
  | assumption
  | exact Sig.Extends.bag ‹_› _ _ ‹_›
  | exact Sig.Extends.funsAt ‹_› _ _ _ ‹_›
  | exact ParamKind.move ‹_› ‹_›
  | exact ArgTy.move ‹_› ‹_›
  | exact ParamsOk.move ‹_› ‹_›
  | exact InvCall.move ‹_› ‹_›
  | exact Total.move ‹_›
  | exact CmpExt.move ‹_›
  | (intros; first
    | exact InvCall.move ‹_› (by apply_assumption <;> assumption)
    | exact Total.move (by apply_assumption <;> assumption)
    | exact Inhab.move ‹_› (by apply_assumption <;> assumption)
    | exact ArgTyAt.move ‹_› (by apply_assumption <;> assumption)
    | exact ArgTy.move ‹_› (by apply_assumption <;> assumption)
    | exact Sig.Extends.totalAt ‹_› _ _ (by apply_assumption <;> assumption)
    | (apply_assumption <;> assumption)))

set_option linter.unusedTactic false in
theorem Encodes.move (hX : S.Extends ek fa ta qt) {cl : Bool} {Γ : Id → Option Kind} {e e' : Expr}
    {k : Kind} {u : Bool} (h : Encodes N S Te cl Γ e e' k u) :
    Encodes N (S.withElems ek fa ta qt) Te cl Γ e e' k u := by
  induction h
  case var => apply Encodes.var <;> mv
  case int => apply Encodes.int <;> mv
  case bool => apply Encodes.bool <;> mv
  case plus => apply Encodes.plus <;> mv
  case minus => apply Encodes.minus <;> mv
  case lt => apply Encodes.lt <;> mv
  case gt => apply Encodes.gt <;> mv
  case le => apply Encodes.le <;> mv
  case ge => apply Encodes.ge <;> mv
  case times => apply Encodes.times <;> mv
  case idiv => apply Encodes.idiv <;> mv
  case irem => apply Encodes.irem <;> mv
  case imod => apply Encodes.imod <;> mv
  case uminus => apply Encodes.uminus <;> mv
  case eq => apply Encodes.eq <;> mv
  case not => apply Encodes.not <;> mv
  case andNil => apply Encodes.andNil <;> mv
  case andCons => apply Encodes.andCons <;> mv
  case orNil => apply Encodes.orNil <;> mv
  case orCons => apply Encodes.orCons <;> mv
  case implies => apply Encodes.implies <;> mv
  case ite => apply Encodes.ite <;> mv
  case let_ => apply Encodes.let_ <;> mv
  case assume => apply Encodes.assume <;> mv
  case empty => apply Encodes.empty <;> mv
  case single => apply Encodes.single <;> mv
  case singleZero => apply Encodes.singleZero <;> mv
  case singleIf => apply Encodes.singleIf <;> mv
  case singleLet => apply Encodes.singleLet <;> mv
  case snoc => apply Encodes.snoc <;> mv
  case add => apply Encodes.add <;> mv
  case union => apply Encodes.union <;> mv
  case difference => apply Encodes.difference <;> mv
  case intersection => apply Encodes.intersection <;> mv
  case mult => apply Encodes.mult <;> mv
  case multLet => apply Encodes.multLet <;> mv
  case tupleNil => apply Encodes.tupleNil <;> mv
  case tupleCons => apply Encodes.tupleCons <;> mv
  case tupleSelect => apply Encodes.tupleSelect <;> mv
  case adt => apply Encodes.adt <;> mv
  case sel => apply Encodes.sel <;> mv
  case isCtor => apply Encodes.isCtor <;> mv
  case adtApp => apply Encodes.adtApp <;> mv
  case selApp => apply Encodes.selApp <;> mv
  case isCtorApp => apply Encodes.isCtorApp <;> mv
  case callPoly => apply Encodes.callPoly <;> mv
  case callAt => apply Encodes.callAt <;> mv
  case mapMerge => apply Encodes.mapMerge <;> mv
  case mapMergeOp => apply Encodes.mapMergeOp <;> mv
  case lambda => apply Encodes.lambda <;> mv
  case app => apply Encodes.app <;> mv
  case forall_ => apply Encodes.forall_ <;> mv
  case forallUnused => apply Encodes.forallUnused <;> mv
  case propNot => apply Encodes.propNot <;> mv
  case propImplies => apply Encodes.propImplies <;> mv
  case propEquals => apply Encodes.propEquals <;> mv
  case propIf => apply Encodes.propIf <;> mv
  case propAndNil => apply Encodes.propAndNil <;> mv
  case propAndCons => apply Encodes.propAndCons <;> mv
  case propOrNil => apply Encodes.propOrNil <;> mv
  case propOrCons => apply Encodes.propOrCons <;> mv
  case propAssume => apply Encodes.propAssume <;> mv
  case uninterp => apply Encodes.uninterp <;> mv
  case error => apply Encodes.error <;> mv
  case frac => apply Encodes.frac <;> mv
  case bvLit => apply Encodes.bvLit <;> mv
  case div => apply Encodes.div <;> mv
  case toSigned => apply Encodes.toSigned <;> mv
  case strLit => apply Encodes.strLit <;> mv
  case strConcat => apply Encodes.strConcat <;> mv
  case strLen => apply Encodes.strLen <;> mv
  case substr => apply Encodes.substr <;> mv
  case toUnsigned => apply Encodes.toUnsigned <;> mv
  case primOp => apply Encodes.primOp <;> mv
  case mapEmpty => apply Encodes.mapEmpty <;> mv
  case mapLit => apply Encodes.mapLit <;> mv
  case mapApply => apply Encodes.mapApply <;> mv
  case mapUpdated => apply Encodes.mapUpdated <;> mv
  case setEmpty => apply Encodes.setEmpty <;> mv
  case setLit => apply Encodes.setLit <;> mv
  case setAdd => apply Encodes.setAdd <;> mv
  case member => apply Encodes.member <;> mv
  case subset => apply Encodes.subset <;> mv
  case setUnion => apply Encodes.setUnion <;> mv
  case setInter => apply Encodes.setInter <;> mv
  case setDiff => apply Encodes.setDiff <;> mv
  case extEquals => apply Encodes.extEquals <;> mv
  case extMember => apply Encodes.extMember <;> mv
  case extSubset => apply Encodes.extSubset <;> mv

/-- `Funs` at `S.withElems ek fa ta qt`, where each function at type arguments of `fa` is one of `S` at other
type arguments that bind the same types. -/
theorem Funs.move (hX : S.Extends ek fa ta qt) {O : Oracle} {Ps P : Program} {T0 : Nat → Ty}
    (hF : Funs O Ps P N T0 S)
    (hfa : ∀ f tps x, fa f tps = some x → ∃ tps0, S.funsAt f tps0 = some x ∧ ta f tps = S.totalAt f tps0 ∧
      ∀ tparams params body, FunIn f tparams params body Ps → ∀ tys,
        bind_types tparams tps tys = bind_types tparams tps0 tys) :
    Funs O Ps P N T0 (S.withElems ek fa ta qt) := by
  obtain ⟨h1, h2, h3, h4⟩ := hF
  refine ⟨fun f is ks k h => ?_, fun f is ks k h => ?_, fun f tps ks k h => ?_, h4⟩
  · obtain ⟨Tf, tparams, params, body, body', i1, i2, he, hr⟩ := h1 f is ks k h
    exact ⟨Tf, tparams, params, body, body', i1, i2, he.move hX, hr⟩
  · obtain ⟨Tu, params, body, body', i1, i2, he, hr⟩ := h2 f is ks k h
    exact ⟨Tu, params, body, body', i1, i2, he.move hX, hr⟩
  · obtain ⟨tps0, h0, ht, hb⟩ := hfa f tps _ h
    obtain ⟨Tf, tparams, params, body, body', i1, i2, he, hr⟩ := h3 f tps0 ks k h0
    refine ⟨Tf, tparams, params, body, body', i1, i2, ?_, fun tys i T hT => ?_⟩
    · simp only [Sig.withElems, ht]; exact he.move hX
    · rw [hb tparams params body i1 tys]; exact hr tys i T hT

end

section
variable {S S' : Sig} {N : Names} {Te : Nat → Ty → Prop}

/-- `S'` is `S` with more elements and functions at more type arguments, which keeps `S`
(`Sig.Extends`): what the checks give at the signature of a coverage holds at `S'`. -/
def Sig.Grows (S S' : Sig) : Prop :=
  ∃ ek fa ta qt, S' = S.withElems ek fa ta qt ∧ S.Extends ek fa ta qt

theorem Sig.Grows.refl (S : Sig) : S.Grows S := ⟨_, _, _, _, rfl, .refl S⟩

theorem Sig.Grows.cmpArgs (h : S.Grows S') : S'.cmpArgs = S.cmpArgs := by
  obtain ⟨_, _, _, _, rfl, _⟩ := h; rfl

theorem Encodes.grow (hS : S.Grows S') {cl : Bool} {Γ : Id → Option Kind} {e e' : Expr} {k : Kind}
    {u : Bool} (h : Encodes N S Te cl Γ e e' k u) : Encodes N S' Te cl Γ e e' k u := by
  obtain ⟨_, _, _, _, rfl, hX⟩ := hS; exact h.move hX

theorem ArgTy.grow (hS : S.Grows S') {t : Ty} {k : Kind} (h : ArgTy S N Te t k) :
    ArgTy S' N Te t k := by
  obtain ⟨_, _, _, _, rfl, hX⟩ := hS; exact h.move hX

end

end Inox.Encoded
