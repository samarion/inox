/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.ValueEncodes
import Inox.Lowered.TypingOf

/-!
# Every function of a type has an encoding

`fn_rel`: a value of the input of a type of functions (`has_type`) has an equivalent value that relates by `Rel`, at the kind of
the type as the environment resolves it, to a value of the encoded program, given `Ann` for it under
the instances that make it admissible. `has_type` asks that the closure be admitted, so
`admitted_rel` applies.
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags

variable {O : Oracle} {P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {Ko : Value → Prop} {S : Sig}
  {Te : Nat → Ty → Prop} {K : EncCfg} {fs : List FunDef} {cs : List Constructor}
  {ss : List ADTSort} {is' : List Interpretation} {eqv : FunctionEquality} {ft : FunctionTypes}

/-- A function of the input relates to a value of the encoded program: some value equivalent to it,
which checks under instances that `instances_ok` accepts, relates to an encoding that `Q` accepts. -/
theorem fn_rel (hC : ∀ c s tps fts, ctor_sort cs c = some s → field_types cs ss s tps c = some fts →
      (K.gen s = false → ∃ fs, S.ctors c = some (s, fs) ∧ fs.map Prod.snd = kindsOf K fts) ∧
      (K.gen s = true → ∃ fs, S.pctors c = some (s, fs) ∧
        (substFields (kindsOf K tps) fs).map Prod.snd = kindsOf K fts))
    (hBK : ∀ t, BagKind S (K.bag (erase t)) (kindOf K t))
    (hKS : ∀ i, KeyEq O (Pin fs cs ss is' eqv ft) (Dom (R i)) (E i))
    (hKP : ∀ i, KeyRel O P (R i) (E i))
    (hkR : ∀ i v v', Rel O P N R E T0 Ko S (S.elemKind i) v v' → R i v v')
    (hO : O.Sound) (hnc : ∀ i v v', R i v v' → has_closure v = false)
    (htp : ∀ a n, Rel O P N R E T0 Ko S (K.tparam a) (.IntV n) (.IntV n))
    (hTW : O.TypingWF (Pin fs cs ss is' eqv ft)) {env : Env} {ts : List Ty} {u : Ty} {f : Value}
    {Q : List Instance → Ty → Value → Prop}
    {QL : List Param → Expr → List Param → List TypeBinding → List Param → Expr → List TypeBinding → Prop}
    (hQ : ∀ gt, instances_ok (Pin fs cs ss is' eqv ft) gt gt = true →
      QHooks O P N R E T0 Ko S K fs cs ss is' eqv ft gt (O.lambdas (Pin fs cs ss is' eqv ft)) (Q gt) QL)
    (hL : LamsEnc O N S T0 K (O.lambdas (Pin fs cs ss is' eqv ft)) QL)
    (hf : O.has_type (Pin fs cs ss is' eqv ft) env f (.FunctionType ts u) = true)
    (ha : ∀ gt w, instances_ok (Pin fs cs ss is' eqv ft) gt gt = true → equiv_value f w = true →
      Ann O P N R E T0 Ko S Te K fs cs ss is' eqv ft gt (O.lambdas (Pin fs cs ss is' eqv ft)) (Q gt)
        (erase (O.resolve (env_types env) (.FunctionType ts u))) w) :
    ∃ w gt, equiv_value f w = true ∧ instances_ok (Pin fs cs ss is' eqv ft) gt gt = true ∧
      ∃ w', Rel O P N R E T0 Ko S (kindOf K (O.resolve (env_types env) (.FunctionType ts u))) w w' ∧
        Q gt (erase (O.resolve (env_types env) (.FunctionType ts u))) w' := by
  obtain ⟨_, _, _, -, -, -, -, hadm⟩ := (Inox.Lowered.has_type_fn hO hTW).1 hf
  exact admitted_rel hC hBK hKS hKP hkR hO hnc htp hQ hL hadm.2 ha

end Inox.Encoded
