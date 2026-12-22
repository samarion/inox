/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.TypedEncoder

namespace Inox.Encoded

open Inox.Semantics Inox.Bags

/-! ## Inversions of the typing of expressions -/

theorem scalar_2_inv {a b : Option Ty} {T : Ty} (h : scalar_2 a b = some T) :
    a = some T ∧ b = some T ∧ scalar_type T = true := by
  unfold scalar_2 at h; split at h
  · split at h
    · split at h
      · cases h; rename_i h; exact ⟨rfl, by rw [h.2], h.1⟩
      · cases h
    · cases h
  · cases h

theorem scalar_1_inv {a : Option Ty} {T : Ty} (h : scalar_1 a = some T) :
    a = some T ∧ scalar_type T = true := by
  unfold scalar_1 at h; split at h
  · split at h
    · cases h; exact ⟨rfl, by assumption⟩
    · cases h
  · cases h

theorem boolean_of_inv {a : Option Ty} {T : Ty} (h : boolean_of a = some T) :
    T = .BooleanType ∧ ∃ t, a = some t := by
  unfold boolean_of at h; split at h
  · cases h; exact ⟨rfl, _, rfl⟩
  · cases h

theorem is_type_inv {u : Ty} {a : Option Ty} (h : is_type u a = true) : a = some u := by
  unfold is_type at h; split at h
  · simp at h; rw [h]
  · cases h

theorem is_some_type_inv {a : Option Ty} (h : is_some_type a = true) : ∃ t, a = some t := by
  unfold is_some_type at h; split at h
  · exact ⟨_, rfl⟩
  · cases h

theorem set_op_type_inv {a b : Option Ty} {T : Ty} (h : set_op_type a b = some T) :
    ∃ t, a = some (.SetType t) ∧ b = some (.SetType t) ∧ T = .SetType t := by
  unfold set_op_type at h; split at h
  · split at h
    · split at h
      · cases h; rename_i h; subst h; exact ⟨_, rfl, rfl, rfl⟩
      · cases h
    · cases h
  · cases h

theorem bag_op_type_inv {a b : Option Ty} {T : Ty} (h : bag_op_type a b = some T) :
    ∃ t, a = some (.BagType t) ∧ b = some (.BagType t) ∧ T = .BagType t := by
  unfold bag_op_type at h; split at h
  · split at h
    · split at h
      · cases h; rename_i h; subst h; exact ⟨_, rfl, rfl, rfl⟩
      · cases h
    · cases h
  · cases h

theorem nthKind_of_type_at (K : EncCfg) : ∀ {ts : List Ty} {i : Int} {T : Ty},
    type_at ts i = some T → nthKind (kindsOf K ts) i = some (kindOf K T)
  | [], _, _, h => by simp [type_at] at h
  | t :: ts, i, T, h => by
    unfold type_at at h
    simp only [kindsOf, nthKind]
    split at h
    · cases h; simp_all
    · rename_i hi; simp only [hi, ite_false]; exact nthKind_of_type_at K h

theorem noBags_of_any {N : Names} : ∀ {ts : List Ty}, ts.any (fun t => !noBag N t) = false →
    noBags N ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
    simp only [noBags, h.1, noBags_of_any (by simpa using h.2), Bool.and_self]

theorem noBagPs_of_any {N : Names} : ∀ {ps : List Param},
    (param_types ps).any (fun t => !noBag N t) = false → noBagPs N ps = true
  | [], _ => rfl
  | .Param _ t :: ps, h => by
    simp only [param_types, List.any_cons, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
    simp only [noBagPs, h.1, noBagPs_of_any (by simpa using h.2), Bool.and_self]

theorem mem_id_iff {x : Id} : ∀ {xs : List Id}, mem_id x xs = true ↔ x ∈ xs
  | [] => by simp [mem_id]
  | y :: ys => by simp [mem_id, mem_id_iff]

/-- The context of the body of a lambda. -/
theorem ctx_type_zip (x : Id) : ∀ (ids : List Id) (tys : List Ty) (ctx : List Param),
    ids.length = tys.length →
    ctx_type (append_params (zip_params ids tys) ctx) x =
      if x ∈ ids then ctx_type (zip_params ids tys) x else ctx_type ctx x
  | [], [], ctx, _ => by simp [zip_params, append_params]
  | y :: ids, t :: tys, ctx, h => by
    have ih := ctx_type_zip x ids tys ctx (by simpa using h)
    simp only [zip_params, append_params, ctx_type]
    by_cases hx : x = y
    · simp [hx]
    · simp only [hx, dite_false, List.mem_cons, false_or]; exact ih
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp at h

theorem lookup_zip (K : EncCfg) (x : Id) (Γ0 : List (Id × Kind)) : ∀ (ids : List Id) (tys : List Ty),
    ids.length = tys.length →
    ((ids.zip (kindsOf K tys)) ++ Γ0).lookup x =
      if x ∈ ids then (ctx_type (zip_params ids tys) x).map (kindOf K) else Γ0.lookup x
  | [], [], _ => by simp
  | y :: ids, t :: tys, h => by
    have ih := lookup_zip K x Γ0 ids tys (by simpa using h)
    simp only [kindsOf, List.zip_cons_cons, List.cons_append, List.lookup, zip_params, ctx_type]
    by_cases hx : x = y
    · subst hx; simp
    · have : (x == y) = false := by simpa using hx
      simp only [this, hx, dite_false, List.mem_cons, false_or]; exact ih
  | [], _ :: _, h | _ :: _, [], h => by simp at h

theorem ctx_type_zip_some : ∀ {ids : List Id} {tys : List Ty} {x : Id}, ids.length = tys.length →
    x ∈ ids → ∃ t, ctx_type (zip_params ids tys) x = some t
  | y :: ids, t :: tys, x, h, hx => by
    simp only [zip_params, ctx_type]
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [hxy, dite_false]
      exact ctx_type_zip_some (by simpa using h) (by simpa [hxy] using hx)
  | [], _, _, _, hx => by simp at hx
  | _ :: _, [], _, h, _ => by simp at h

/-! ## Every expression that type checks has an encoding -/

section Main
variable {N : Names} {S : Sig} {Te : Nat → Ty → Prop} {K : EncCfg} {fs : List FunDef}
  {cs : List Constructor} {ss : List ADTSort} {is' : List Interpretation} {eqv : FunctionEquality}
  {ft : FunctionTypes} {gt : List Instance} {sub : List Param}

/-- The types of the subexpressions that `anyE` reads, of an expression without gaps, don't
mention the datatype of the encoder. -/
abbrev nbq (N : Names) : Ty → Bool := fun t => !noBag N t


set_option hygiene false in
/-- The encoding of a subexpression, by the hypothesis of induction. -/
macro "ihc" a:term:max h:term:max : term => `(IH $a (by simp at hs; omega) _ _ _ $h
  (by simp only [anyE, gapE, Bool.or_eq_false_iff, Bool.false_or] at hg; simp [hg])
  (hA.of fun x hx => by simp [enc, encL, occurs_free, occurs_free_exprs, treeOf, hx]))

set_option hygiene false in
/-- The encoding of a list of subexpressions, as a tuple. -/
macro "ihl" a:term:max h:term:max : term => `(IHL $a (by simp at hs; omega) _ $h
  (by simp only [anyE, gapE, Bool.or_eq_false_iff, Bool.false_or] at hg; simp [hg])
  (hA.of fun x hx => by simp [enc, encL, occurs_free, occurs_free_exprs] at hx ⊢; simp [hx]))

/-- The kind of a scalar type. -/
macro "sck" h:term:max : term => `(scalar_kind _ $h)

set_option maxHeartbeats 4000000 in
theorem enc_encodes_lt (hM : Missing N S Te) (hF : Fit N S Te K cs ss gt sub) : ∀ n (e : Expr),
    sizeOf e < n → ∀ (ctx : List Param) (T : Ty) (Γ : Id → Option Kind),
    type_of (.Program fs cs ss is' eqv ft) gt sub ctx e = some T → anyE gapE (nbq N) e = false →
    Agree K Γ ctx (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx e) →
    Encodes N S Te true Γ e (enc N K (.Program fs cs ss is' eqv ft) gt sub ctx e) (kindOf K T) false := by
  intro n
  induction n with
  | zero => intro e h; omega
  | succ n IH =>
  intro e hs ctx T Γ hT hg hA
  have IHL : ∀ (es : List Expr), sizeOf es < n → ∀ (ts : List Ty),
      type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx es = some ts → anyL gapE (nbq N) es = false →
      Agree K Γ ctx (.Tuple (encL N K (.Program fs cs ss is' eqv ft) gt sub ctx es)) →
      Encodes N S Te true Γ (.Tuple es) (.Tuple (encL N K (.Program fs cs ss is' eqv ft) gt sub ctx es))
        (.tuple (kindsOf K ts)) false := by
    intro es
    induction es with
    | nil =>
      intro _ ts h _ _
      simp only [type_of_list, Option.some.injEq] at h; subst h
      exact .tupleNil
    | cons a es ih =>
      intro hs' ts h hg' hA'
      simp only [type_of_list] at h
      cases ht : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
      | none => simp [ht] at h
      | some t =>
        cases hus : type_of_list (.Program fs cs ss is' eqv ft) gt sub ctx es with
        | none => simp [ht, hus] at h
        | some us =>
          simp only [ht, hus, Option.some.injEq] at h
          subst h
          simp only [anyL, Bool.or_eq_false_iff] at hg'
          simp only [List.cons.sizeOf_spec] at hs'
          simp only [encL, kindsOf]
          exact .tupleCons (IH a (by omega) ctx t Γ ht hg'.1 (hA'.of fun x hx => by
              simp [occurs_free, occurs_free_exprs, encL, hx]))
            (ih (by omega) us hus hg'.2 (hA'.of fun x hx => by
              simp only [occurs_free, encL, occurs_free_exprs] at hx ⊢; simp [hx]))
  cases e with
  | Plus a b =>
    simp only [type_of] at hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
    simp only [enc]
    exact hM.arith2 .plus (sck hsc) (ihc a ha) (ihc b hb)
  | Minus a b =>
    simp only [type_of] at hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
    simp only [enc]
    exact hM.arith2 .minus (sck hsc) (ihc a ha) (ihc b hb)
  | Times a b =>
    simp only [type_of] at hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
    simp only [enc]
    exact hM.arith2 .times (sck hsc) (ihc a ha) (ihc b hb)
  | Division a b =>
    simp only [type_of] at hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
    simp only [enc]
    exact hM.arith2 .division (sck hsc) (ihc a ha) (ihc b hb)
  | Remainder a b =>
    simp only [type_of] at hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
    simp only [enc]
    exact hM.arith2 .remainder (sck hsc) (ihc a ha) (ihc b hb)
  | Modulo a b =>
    simp only [type_of] at hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
    simp only [enc]
    exact hM.arith2 .modulo (sck hsc) (ihc a ha) (ihc b hb)
  | BVAnd a b =>
    simp only [type_of] at hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
    simp only [enc]
    exact hM.arith2 .bvAnd (sck hsc) (ihc a ha) (ihc b hb)
  | BVOr a b =>
    simp only [type_of] at hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
    simp only [enc]
    exact hM.arith2 .bvOr (sck hsc) (ihc a ha) (ihc b hb)
  | BVXor a b =>
    simp only [type_of] at hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
    simp only [enc]
    exact hM.arith2 .bvXor (sck hsc) (ihc a ha) (ihc b hb)
  | BVShiftLeft a b =>
    simp only [type_of] at hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
    simp only [enc]
    exact hM.arith2 .bvShl (sck hsc) (ihc a ha) (ihc b hb)
  | BVAShiftRight a b =>
    simp only [type_of] at hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
    simp only [enc]
    exact hM.arith2 .bvAShr (sck hsc) (ihc a ha) (ihc b hb)
  | BVLShiftRight a b =>
    simp only [type_of] at hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
    simp only [enc]
    exact hM.arith2 .bvLShr (sck hsc) (ihc a ha) (ihc b hb)
  | FPMax a b =>
    simp only [type_of] at hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
    simp only [enc]
    exact hM.arith2 .fpMax (sck hsc) (ihc a ha) (ihc b hb)
  | FPMin a b =>
    simp only [type_of] at hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
    simp only [enc]
    exact hM.arith2 .fpMin (sck hsc) (ihc a ha) (ihc b hb)
  | UMinus a =>
    simp only [type_of] at hT
    obtain ⟨ha, hsc⟩ := scalar_1_inv hT
    simp only [enc]
    exact hM.arith1 .uminus (sck hsc) (ihc a ha)
  | BVNot a =>
    simp only [type_of] at hT
    obtain ⟨ha, hsc⟩ := scalar_1_inv hT
    simp only [enc]
    exact hM.arith1 .bvNot (sck hsc) (ihc a ha)
  | FPUMinus a =>
    simp only [type_of] at hT
    obtain ⟨ha, hsc⟩ := scalar_1_inv hT
    simp only [enc]
    exact hM.arith1 .fpNeg (sck hsc) (ihc a ha)
  | FPAbs a =>
    simp only [type_of] at hT
    obtain ⟨ha, hsc⟩ := scalar_1_inv hT
    simp only [enc]
    exact hM.arith1 .fpAbs (sck hsc) (ihc a ha)
  | LessThan a b =>
    simp only [type_of] at hT
    obtain ⟨rfl, t, ht⟩ := boolean_of_inv hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv ht
    simp only [enc]
    exact hM.cmp2 .lt (sck hsc) (ihc a ha) (ihc b hb)
  | LessEquals a b =>
    simp only [type_of] at hT
    obtain ⟨rfl, t, ht⟩ := boolean_of_inv hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv ht
    simp only [enc]
    exact hM.cmp2 .le (sck hsc) (ihc a ha) (ihc b hb)
  | GreaterThan a b =>
    simp only [type_of] at hT
    obtain ⟨rfl, t, ht⟩ := boolean_of_inv hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv ht
    simp only [enc]
    exact hM.cmp2 .gt (sck hsc) (ihc a ha) (ihc b hb)
  | GreaterEquals a b =>
    simp only [type_of] at hT
    obtain ⟨rfl, t, ht⟩ := boolean_of_inv hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv ht
    simp only [enc]
    exact hM.cmp2 .ge (sck hsc) (ihc a ha) (ihc b hb)
  | FPEquals a b =>
    simp only [type_of] at hT
    obtain ⟨rfl, t, ht⟩ := boolean_of_inv hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv ht
    simp only [enc]
    exact hM.cmp2 .fpEq (sck hsc) (ihc a ha) (ihc b hb)
  | FPLessThan a b =>
    simp only [type_of] at hT
    obtain ⟨rfl, t, ht⟩ := boolean_of_inv hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv ht
    simp only [enc]
    exact hM.cmp2 .fpLt (sck hsc) (ihc a ha) (ihc b hb)
  | FPGreaterThan a b =>
    simp only [type_of] at hT
    obtain ⟨rfl, t, ht⟩ := boolean_of_inv hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv ht
    simp only [enc]
    exact hM.cmp2 .fpGt (sck hsc) (ihc a ha) (ihc b hb)
  | FPLessEquals a b =>
    simp only [type_of] at hT
    obtain ⟨rfl, t, ht⟩ := boolean_of_inv hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv ht
    simp only [enc]
    exact hM.cmp2 .fpLe (sck hsc) (ihc a ha) (ihc b hb)
  | FPGreaterEquals a b =>
    simp only [type_of] at hT
    obtain ⟨rfl, t, ht⟩ := boolean_of_inv hT
    obtain ⟨ha, hb, hsc⟩ := scalar_2_inv ht
    simp only [enc]
    exact hM.cmp2 .fpGe (sck hsc) (ihc a ha) (ihc b hb)
  | FPIsZero a =>
    simp only [type_of] at hT
    obtain ⟨rfl, t, ht⟩ := boolean_of_inv hT
    obtain ⟨ha, hsc⟩ := scalar_1_inv ht
    simp only [enc]
    exact hM.test1 .isZero (sck hsc) (ihc a ha)
  | FPIsInfinite a =>
    simp only [type_of] at hT
    obtain ⟨rfl, t, ht⟩ := boolean_of_inv hT
    obtain ⟨ha, hsc⟩ := scalar_1_inv ht
    simp only [enc]
    exact hM.test1 .isInfinite (sck hsc) (ihc a ha)
  | FPIsNaN a =>
    simp only [type_of] at hT
    obtain ⟨rfl, t, ht⟩ := boolean_of_inv hT
    obtain ⟨ha, hsc⟩ := scalar_1_inv ht
    simp only [enc]
    exact hM.test1 .isNaN (sck hsc) (ihc a ha)
  | FPIsNegative a =>
    simp only [type_of] at hT
    obtain ⟨rfl, t, ht⟩ := boolean_of_inv hT
    obtain ⟨ha, hsc⟩ := scalar_1_inv ht
    simp only [enc]
    exact hM.test1 .isNegative (sck hsc) (ihc a ha)
  | FPIsPositive a =>
    simp only [type_of] at hT
    obtain ⟨rfl, t, ht⟩ := boolean_of_inv hT
    obtain ⟨ha, hsc⟩ := scalar_1_inv ht
    simp only [enc]
    exact hM.test1 .isPositive (sck hsc) (ihc a ha)
  | FPIsNormal a =>
    simp only [type_of] at hT
    obtain ⟨rfl, t, ht⟩ := boolean_of_inv hT
    obtain ⟨ha, hsc⟩ := scalar_1_inv ht
    simp only [enc]
    exact hM.test1 .isNormal (sck hsc) (ihc a ha)
  | FPIsSubnormal a =>
    simp only [type_of] at hT
    obtain ⟨rfl, t, ht⟩ := boolean_of_inv hT
    obtain ⟨ha, hsc⟩ := scalar_1_inv ht
    simp only [enc]
    exact hM.test1 .isSubnormal (sck hsc) (ihc a ha)
  | FPAdd r a b =>
    simp only [type_of] at hT
    split at hT
    · rename_i hr
      obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
      simp only [enc]
      exact hM.rnd2 .add (sck hsc) (ihc r (is_type_inv hr)) (ihc a ha) (ihc b hb)
    · cases hT
  | FPSub r a b =>
    simp only [type_of] at hT
    split at hT
    · rename_i hr
      obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
      simp only [enc]
      exact hM.rnd2 .sub (sck hsc) (ihc r (is_type_inv hr)) (ihc a ha) (ihc b hb)
    · cases hT
  | FPMul r a b =>
    simp only [type_of] at hT
    split at hT
    · rename_i hr
      obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
      simp only [enc]
      exact hM.rnd2 .mul (sck hsc) (ihc r (is_type_inv hr)) (ihc a ha) (ihc b hb)
    · cases hT
  | FPDiv r a b =>
    simp only [type_of] at hT
    split at hT
    · rename_i hr
      obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
      simp only [enc]
      exact hM.rnd2 .div (sck hsc) (ihc r (is_type_inv hr)) (ihc a ha) (ihc b hb)
    · cases hT
  | FPFMA r a b c =>
    simp only [type_of] at hT
    split at hT
    · rename_i hr
      obtain ⟨ha, hb, hsc⟩ := scalar_2_inv hT
      obtain ⟨t, ht⟩ := is_some_type_inv hr.2
      obtain ⟨ha', hc, -⟩ := scalar_2_inv ht
      rw [ha] at ha'; cases ha'
      simp only [enc]
      exact hM.fma (sck hsc) (ihc r (is_type_inv hr.1)) (ihc a ha) (ihc b hb) (ihc c hc)
    · cases hT
  | FPRound r a =>
    simp only [type_of] at hT
    split at hT
    · rename_i hr
      obtain ⟨ha, hsc⟩ := scalar_1_inv hT
      simp only [enc]
      exact hM.rnd1 .round (sck hsc) (ihc r (is_type_inv hr)) (ihc a ha)
    · cases hT
  | Sqrt r a =>
    simp only [type_of] at hT
    split at hT
    · rename_i hr
      obtain ⟨ha, hsc⟩ := scalar_1_inv hT
      simp only [enc]
      exact hM.rnd1 .sqrt (sck hsc) (ihc r (is_type_inv hr)) (ihc a ha)
    · cases hT
  | FPCast ex m r a =>
    simp only [type_of] at hT
    split at hT
    · rename_i hr
      cases hT
      obtain ⟨t, ht⟩ := is_some_type_inv hr.2
      obtain ⟨ha, hsc⟩ := scalar_1_inv ht
      simp only [enc, kindOf]
      exact hM.fpCast ex m (sck hsc) (ihc r (is_type_inv hr.1)) (ihc a ha)
    · cases hT
  | FPToBV w sg r a =>
    simp only [type_of] at hT
    split at hT
    · rename_i hr
      cases hT
      obtain ⟨t, ht⟩ := is_some_type_inv hr.2
      obtain ⟨ha, hsc⟩ := scalar_1_inv ht
      simp only [enc, kindOf]
      exact hM.fpToBV w sg (sck hsc) (ihc r (is_type_inv hr.1)) (ihc a ha)
    · cases hT
  | FPFromBinary ex m a =>
    simp only [type_of] at hT
    split at hT
    · rename_i hr
      cases hT
      obtain ⟨t, ht⟩ := is_some_type_inv hr
      obtain ⟨ha, hsc⟩ := scalar_1_inv ht
      simp only [enc, kindOf]
      exact hM.fpFromBinary ex m (sck hsc) (ihc a ha)
    · cases hT
  | FPToReal a =>
    simp only [type_of] at hT
    split at hT
    · rename_i hr
      cases hT
      obtain ⟨t, ht⟩ := is_some_type_inv hr
      obtain ⟨ha, hsc⟩ := scalar_1_inv ht
      simp only [enc, kindOf]
      exact hM.fpToReal (sck hsc) (ihc a ha)
    · cases hT
  | IntegerLiteral v =>
    simp only [type_of, Option.some.injEq] at hT; subst hT
    simp only [enc, kindOf]
    exact .int v
  | BooleanLiteral v =>
    simp only [type_of, Option.some.injEq] at hT; subst hT
    simp only [enc, kindOf]
    exact .bool v
  | UnitLiteral =>
    simp only [type_of, Option.some.injEq] at hT; subst hT
    simp only [enc, kindOf]
    exact .primOp .unit .tupleNil rfl
  | CharLiteral v =>
    simp only [type_of, Option.some.injEq] at hT; subst hT
    simp only [enc, kindOf]
    exact .primOp (.char v) .tupleNil rfl
  | FPLiteral a b d =>
    simp only [type_of, Option.some.injEq] at hT; subst hT
    simp only [enc, kindOf]
    exact .primOp (.fpLit a b d) .tupleNil rfl
  | BVLiteral a b d =>
    simp only [type_of, Option.some.injEq] at hT; subst hT
    simp only [enc, kindOf]
    exact .bvLit a b d
  | FractionLiteral a b =>
    simp only [type_of, Option.some.injEq] at hT; subst hT
    simp only [enc, kindOf]
    exact .frac a b
  | StringLiteral a =>
    simp only [type_of, Option.some.injEq] at hT; subst hT
    simp only [enc, kindOf]
    exact .strLit a
  | RoundNearestTiesToEven =>
    simp only [type_of, Option.some.injEq] at hT; subst hT
    simp only [enc, kindOf]
    exact .primOp .rne .tupleNil rfl
  | RoundNearestTiesToAway =>
    simp only [type_of, Option.some.injEq] at hT; subst hT
    simp only [enc, kindOf]
    exact .primOp .rna .tupleNil rfl
  | RoundTowardPositive =>
    simp only [type_of, Option.some.injEq] at hT; subst hT
    simp only [enc, kindOf]
    exact .primOp .rtp .tupleNil rfl
  | RoundTowardNegative =>
    simp only [type_of, Option.some.injEq] at hT; subst hT
    simp only [enc, kindOf]
    exact .primOp .rtn .tupleNil rfl
  | RoundTowardZero =>
    simp only [type_of, Option.some.injEq] at hT; subst hT
    simp only [enc, kindOf]
    exact .primOp .rtz .tupleNil rfl
  | Variable x =>
    simp only [type_of] at hT
    cases h : ctx_type ctx x with
    | none => simp [erase_type, h] at hT
    | some t =>
      simp only [erase_type, h, Option.some.injEq] at hT; subst hT
      simp only [enc]; rw [kindOf_erase]
      exact .var x _ (hA x t (by simp [enc, occurs_free]) h)
  | Equals a b =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases hb : type_of (.Program fs cs ss is' eqv ft) gt sub ctx b with
      | none => simp [ha, hb] at hT
      | some u =>
        simp only [ha, hb] at hT
        split at hT
        · cases hT; rename_i h; subst h
          simp only [enc, kindOf]
          exact .eq (fun h => nomatch h) (ihc a ha) (ihc b hb)
        · cases hT
  | Not a =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases t <;> simp only [ha, reduceCtorEq, Option.some.injEq] at hT
      subst hT
      simp only [enc, kindOf]
      exact .not (ihc a ha)
  | Implies a b =>
    simp only [type_of] at hT
    split at hT
    · rename_i h
      cases hT
      simp only [enc, kindOf]
      exact .implies (ihc a (is_type_inv h.1)) (ihc b (is_type_inv h.2))
    · cases hT
  | Assume p b =>
    simp only [type_of] at hT
    split at hT
    · rename_i h
      simp only [enc]
      exact .assume (ihc p (is_type_inv h)) (ihc b hT)
    · cases hT
  | StringConcat a b =>
    simp only [type_of] at hT
    split at hT
    · rename_i h
      cases hT
      simp only [enc, kindOf]
      exact .strConcat (ihc a (is_type_inv h.1)) (ihc b (is_type_inv h.2))
    · cases hT
  | StringLength a =>
    simp only [type_of] at hT
    split at hT
    · rename_i h
      cases hT
      simp only [enc, kindOf]
      exact .strLen (ihc a (is_type_inv h))
    · cases hT
  | SubString a b d =>
    simp only [type_of] at hT
    split at hT
    · rename_i h
      cases hT
      simp only [enc, kindOf]
      exact .substr (ihc a (is_type_inv h.1.1)) (ihc b (is_type_inv h.1.2)) (ihc d (is_type_inv h.2))
    · cases hT
  | BVNarrowingCast a w =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases t <;> simp only [ha, reduceCtorEq, Option.some.injEq] at hT
      subst hT
      simp only [enc, kindOf]
      exact .primOp (.narrow _ _ w) (.tupleCons (ihc a ha) .tupleNil) rfl
  | BVWideningCast a w =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases t <;> simp only [ha, reduceCtorEq, Option.some.injEq] at hT
      subst hT
      simp only [enc, kindOf]
      exact .primOp (.widen _ _ w) (.tupleCons (ihc a ha) .tupleNil) rfl
  | BVUnsignedToSigned a =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases t <;> simp only [ha, reduceCtorEq, Option.some.injEq] at hT
      subst hT
      simp only [enc, kindOf]
      exact .toSigned (ihc a ha)
  | BVSignedToUnsigned a =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases t <;> simp only [ha, reduceCtorEq, Option.some.injEq] at hT
      subst hT
      simp only [enc, kindOf]
      exact .toUnsigned (ihc a ha)
  | BVToInt a =>
    simp only [type_of] at hT
    cases ha : type_of (.Program fs cs ss is' eqv ft) gt sub ctx a with
    | none => simp [ha] at hT
    | some t =>
      cases t <;> simp only [ha, reduceCtorEq, Option.some.injEq] at hT
      subst hT
      simp only [enc, kindOf]
      exact .primOp (.bvToInt _ _) (.tupleCons (ihc a ha) .tupleNil) rfl
  | IntToBV w sg a =>
    simp only [type_of] at hT
    split at hT
    · rename_i h
      cases hT
      simp only [enc, kindOf]
      exact .primOp (.intToBV w sg _ _) (.tupleCons (ihc a (is_type_inv h)) .tupleNil) rfl
    · cases hT
  | _ => sorry

end Main

end Inox.Encoded
