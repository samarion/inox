/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.Lower
import Inox.Lowered.Relation

/-!
# The lowering function is a lowering

What `lower` gives an expression is what the expression is lowered to (`lower_lowers`): it is
related to it by `Lowers`, at the kind that `lower` gives, so that `lowers_eval` applies to it.
Each case of `lower` is one constructor of `Lowers`.
-/

namespace Inox.Lowered

open Inox.Semantics

variable {S : LSig} {lc : List Param → Expr → Option Id}

theorem atK_lowers {ρ : List Expr} {Γ : Id → Option (Expr × LK)} {rec : Option (Expr × LK)} {e e' : Expr} {k : LK}
    (hrec : ∀ e'' k', rec = some (e'', k') → Lowers S ρ Γ e e'' k') (h : atK rec k = some e') :
    Lowers S ρ Γ e e' k := by
  match rec, hrec, h with
  | some (e'', k'), hrec, h =>
    simp only [atK] at h
    split at h
    · cases h; exact .weaken (hrec _ _ rfl) (by assumption)
    · split at h
      · next w _ =>
        split at h
        · cases h; exact .weaken (.ofSbv (hrec _ _ rfl)) (by assumption)
        · cases h
      · next w w' _ =>
        split at h
        · next hw =>
          simp only [beq_iff_eq] at hw
          subst hw
          split at h
          · cases h; exact .sbvOf (hrec _ _ rfl)
          · cases h
        · cases h
      · cases h
  | none, _, h => cases h

theorem bvBitsOk_spec {w x : Int} (h : bvBitsOk w x = true) : 0 < w ∧ 0 ≤ x ∧ x < 2 ^ w.toNat := by
  simpa [bvBitsOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h

theorem bvWidthE_eq : ∀ e, bvWidthE e = widthE e
  | .BVLiteral _ _ _ => rfl
  | .BVWideningCast _ _ => rfl
  | .BVNarrowingCast _ _ => rfl
  | .BVSignedToUnsigned a => by simp [bvWidthE, widthE, bvWidthE_eq a]
  | .BVUnsignedToSigned a => by simp [bvWidthE, widthE, bvWidthE_eq a]
  | .Variable _ | .Let _ _ _ | .IntegerLiteral _ | .BooleanLiteral _ | .FractionLiteral _ _
  | .CharLiteral _ | .StringLiteral _ | .UnitLiteral | .Error | .FPLiteral _ _ _
  | .RoundNearestTiesToEven | .RoundNearestTiesToAway | .RoundTowardPositive
  | .RoundTowardNegative | .RoundTowardZero | .StringConcat _ _ | .StringLength _
  | .SubString _ _ _ | .Plus _ _ | .Minus _ _ | .UMinus _ | .Times _ _ | .Division _ _
  | .Remainder _ _ | .Modulo _ _ | .LessThan _ _ | .GreaterThan _ _ | .LessEquals _ _
  | .GreaterEquals _ _ | .Equals _ _ | .Not _ | .And _ | .Or _ | .Implies _ _
  | .IfExpr _ _ _ | .Assume _ _ | .FunctionInvocation _ _ _ | .ADT _ _ _
  | .IsConstructor _ _ | .ADTSelector _ _ | .Tuple _ | .TupleSelect _ _
  | .Application _ _ | .UninterpretedCall _ _ _ | .Lambda _ _ | .Forall _ _
  | .BVNot _ | .BVAnd _ _ | .BVOr _ _ | .BVXor _ _ | .BVShiftLeft _ _
  | .BVAShiftRight _ _ | .BVLShiftRight _ _ | .BVToInt _ | .IntToBV _ _ _
  | .FiniteSet _ _ | .SetAdd _ _ | .ElementOfSet _ _ | .SubsetOf _ _ | .SetUnion _ _
  | .SetIntersection _ _ | .SetDifference _ _ | .FiniteBag _ _ | .BagAdd _ _
  | .MultiplicityInBag _ _ | .BagIntersection _ _ | .BagUnion _ _ | .BagDifference _ _
  | .FiniteMap _ _ _ _ | .MapApply _ _ | .MapUpdated _ _ _ | .MapMerge _ _ _
  | .FPEquals _ _ | .FPLessThan _ _ | .FPGreaterThan _ _ | .FPLessEquals _ _
  | .FPGreaterEquals _ _ | .FPIsZero _ | .FPIsInfinite _ | .FPIsNaN _ | .FPIsNegative _
  | .FPIsPositive _ | .FPIsNormal _ | .FPIsSubnormal _ | .FPUMinus _ | .FPAbs _
  | .FPMin _ _ | .FPMax _ _ | .Sqrt _ _ | .FPRound _ _ | .FPAdd _ _ _ | .FPSub _ _ _
  | .FPMul _ _ _ | .FPDiv _ _ _ | .FPFMA _ _ _ _ | .FPCast _ _ _ _ | .FPFromBinary _ _ _
  | .FPToReal _ | .FPToBV _ _ _ _ | .PropAssume _ _ | .PropNot _ | .PropImplies _ _
  | .PropEquals _ _ | .PropIf _ _ _ | .PropAnd _ | .PropOr _ | .ExtEquals _ _
  | .ExtElementOfSet _ _ | .ExtSubsetOf _ _ => rfl

theorem asSbv_lowers {ρ : List Expr} {Γ : Id → Option (Expr × LK)} {e : Expr} {p : Expr × LK} {a' : Expr} {w : Int}
    (hp : Lowers S ρ Γ e p.1 p.2) (h : asSbv p = some (a', w)) :
    Lowers S ρ Γ e a' (.sbv w) := by
  rcases p with ⟨e', k'⟩
  dsimp only at hp
  cases k'
  case sbv w' =>
    simp only [asSbv, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hp
  case bv s w' =>
    cases s
    · simp only [asSbv] at h; cases h
    · cases e' <;> simp only [asSbv] at h <;> cases h
      exact .sbvOf hp
  all_goals simp only [asSbv] at h; cases h

theorem sbvProm_lowers {ρ : List Expr} {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK}
    (h : Lowers S ρ Γ e e' k) :
    let p := match k with | .sbv w => (Expr.BVUnsignedToSigned e', LK.bv true w) | _ => (e', k)
    Lowers S ρ Γ e p.1 p.2 := by
  cases k <;> simp only
  · exact h
  all_goals first | exact h | exact .ofSbv h

theorem signedPrim_lowers {ρ : List Expr} {Γ : Id → Option (Expr × LK)} {r : Option (Expr × LK)} {e a' : Expr}
    (hr : ∀ e'' k', r = some (e'', k') → Lowers S ρ Γ e e'' k') (h : signedPrim r = some a') :
    Lowers S ρ Γ e (.BVUnsignedToSigned a') .prim := by
  unfold signedPrim at h
  split at h
  · next a0 ha => cases h; exact atK_lowers hr ha
  · cases h

theorem argsAt_lowers {ρ : List Expr} {Γ : Id → Option (Expr × LK)} {rec : Expr → Option (Expr × LK)}
    (hrec : ∀ e e' k, rec e = some (e', k) → Lowers S ρ Γ e e' k) :
    ∀ {es : List Expr} {ks : List LK} {es' : List Expr}, argsAt rec es ks = some es' →
      Lowers S ρ Γ (.Tuple es) (.Tuple es') (.tuple ks)
  | [], [], es', h => by cases h; exact .tupleNil
  | e :: es, k :: ks, es', h => by
    simp only [argsAt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨e', he, es'', hes, rfl⟩ := h
    exact .tupleCons (atK_lowers (hrec e) he) (argsAt_lowers hrec hes)
  | [], _ :: _, _, h | _ :: _, [], _, h => by cases h

theorem anyAll_lowers {Γ : Id → Option (Expr × LK)} {rec : List Expr → Expr → Option (Expr × LK)}
    (hrec : ∀ ρ e e' k, rec ρ e = some (e', k) → Lowers S ρ Γ e e' k) :
    ∀ {o : Bool} {ρ : List Expr} {es : List Expr} {es' : List Expr}, anyAll o rec ρ es = some es' →
      (o = false → Lowers S ρ Γ (.And es) (.And es') .prim) ∧
      (o = true → Lowers S ρ Γ (.Or es) (.Or es') .prim)
  | _, _, [], es', h => by cases h; exact ⟨fun _ => .andNil, fun _ => .orNil⟩
  | o, ρ, e :: es, es', h => by
    simp only [anyAll, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨e', he, es'', hes, rfl⟩ := h
    have ha := atK_lowers (hrec ρ e) he
    have hr := anyAll_lowers hrec hes
    refine ⟨fun ho => ?_, fun ho => ?_⟩ <;> subst ho
    · exact .andCons ha (hr.1 rfl)
    · exact .orCons ha (hr.2 rfl)

theorem propAll_lowers {ρ : List Expr} {Γ : Id → Option (Expr × LK)} {rec : Expr → Option (Expr × LK)}
    (hrec : ∀ e e' k, rec e = some (e', k) → Lowers S ρ Γ e e' k) :
    ∀ {es : List Expr} {es' : List Expr}, propAll rec es = some es' →
      Lowers S ρ Γ (.PropAnd es) (.PropAnd es') .any ∧ Lowers S ρ Γ (.PropOr es) (.PropOr es') .any
  | [], es', h => by cases h; exact ⟨.propAndNil, .propOrNil⟩
  | e :: es, es', h => by
    simp only [propAll, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨e', he, es'', hes, rfl⟩ := h
    have ha := atK_lowers (hrec e) he
    have hr := propAll_lowers hrec hes
    exact ⟨.propAndCons ha hr.1, .propOrCons ha hr.2⟩

theorem negAll_lowers {Γ : Id → Option (Expr × LK)} {rec : List Expr → Expr → Option (Expr × LK)}
    (hrec : ∀ ρ e e' k, rec ρ e = some (e', k) → Lowers S ρ Γ e e' k) :
    ∀ {ρ : List Expr} {es : List Expr} {es' : List Expr}, negAll rec ρ es = some es' →
      Lowers S ρ Γ (.Not (.And es)) (.Or es') .prim
  | _, [], es', h => by cases h; exact .notAndNil
  | ρ, e :: es, es', h => by
    simp only [negAll, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨e', he, es'', hes, rfl⟩ := h
    exact .notAndCons (atK_lowers (hrec _ _) he) (negAll_lowers hrec hes)

theorem bin2_spec {ra rb : Option (Expr × LK)} {ka kb k0 k : LK} {mk : Expr → Expr → Expr}
    {e' : Expr} (h : bin2 ra rb ka kb mk k0 = some (e', k)) :
    ∃ a' b', atK ra ka = some a' ∧ atK rb kb = some b' ∧ e' = mk a' b' ∧ k = k0 := by
  simp only [bin2, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨a', ha, b', hb, rfl, rfl⟩ := h
  exact ⟨a', b', ha, hb, rfl, rfl⟩

theorem un1_spec {ra : Option (Expr × LK)} {ka k0 k : LK} {mk : Expr → Expr} {e' : Expr}
    (h : un1 ra ka mk k0 = some (e', k)) : ∃ a', atK ra ka = some a' ∧ e' = mk a' ∧ k = k0 := by
  simp only [un1, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨a', ha, rfl, rfl⟩ := h
  exact ⟨a', ha, rfl, rfl⟩

theorem errorAt_spec {k : LK} {e' : Expr} (h : errorAt k = some e') :
    ∃ x, e' = .Assume (.BooleanLiteral false) x := by
  unfold errorAt at h; split at h <;> cases h <;> exact ⟨_, rfl⟩

theorem lowerBvBin_lowers {ρ : List Expr} {Γ : Id → Option (Expr × LK)} {ra rb : Option (Expr × LK)}
    {a b e' : Expr} {k : LK} (o : BvBin) {flatten : Bool} {unit? : Option (Int → Int)}
    (hu : ∀ w, match unit? with | some u => o.unit w = some (u w) | none => True)
    (hra : ∀ e'' k', ra = some (e'', k') → Lowers S ρ Γ a e'' k')
    (hrb : ∀ e'' k', rb = some (e'', k') → Lowers S ρ Γ b e'' k')
    (h : lowerBvBin ra rb o.e flatten unit? (opK S) = some (e', k)) :
    Lowers S ρ Γ (o.e a b) e' k := by
  have hrest : ∀ (u? : Option (Int → Int)),
      (∀ w, match u? with | some u => o.unit w = some (u w) | none => True) →
      (match ra.bind asSbv, rb.bind asSbv with
      | some (a0, w), some (b0, w') =>
        if w == w' then
          let b'' := if flatten then b0 else match u? with
            | some u => o.e b0 (.BVLiteral false w (u w))
            | none => b0
          some (o.e a0 b'', .sbv w)
        else none
      | _, _ => match signedPrim ra, signedPrim rb with
        | some a0, some b0 => some (.BVUnsignedToSigned (o.e a0 b0), .prim)
        | _, _ => bin2 ra rb (opK S) (opK S) o.e .prim) = some (e', k) →
      Lowers S ρ Γ (o.e a b) e' k := by
    intro u? hu' hr
    split at hr
    · next a0 w b0 w' ha hb =>
      obtain ⟨pa, hpa, ha0⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨pb, hpb, hb0⟩ := Option.bind_eq_some_iff.mp hb
      have hla := asSbv_lowers (hra _ _ hpa) ha0
      have hlb := asSbv_lowers (hrb _ _ hpb) hb0
      by_cases hw : w = w'
      · subst hw
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨he', hk'⟩ := hr
        rw [← he', ← hk']
        cases flatten
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases hunit : u? with
          | none => exact .sbvOf (.binSignedW o (.ofSbv hla) (.ofSbv hlb))
          | some u =>
            have huw := hu' w
            rw [hunit] at huw
            exact .sbvOf (.binSignedW o (.ofSbv hla) (.neutralSigned o huw (.ofSbv hlb)))
        · simp only [↓reduceIte]
          exact .sbvOf (.binSignedW o (.ofSbv hla) (.ofSbv hlb))
      · have hbf : (w == w') = false := Bool.eq_false_iff.mpr fun hq => hw (beq_iff_eq.mp hq)
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hr
        cases hr
    · split at hr
      · next a0 b0 ha hb =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨he', hk'⟩ := hr
        rw [← he', ← hk']
        exact .binSigned o (signedPrim_lowers hra ha) (signedPrim_lowers hrb hb)
      · obtain ⟨_, _, ha, hb, he', hk'⟩ := bin2_spec hr
        rw [he', hk']
        exact .bin o (atK_lowers hra ha) (atK_lowers hrb hb)
  unfold lowerBvBin at h
  split at h
  · next a' w b' w' =>
    have hla := hra _ _ rfl
    have hlb := hrb _ _ rfl
    by_cases hw : w = w'
    · subst hw
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨he', hk'⟩ := h
      rw [← he', ← hk']
      cases flatten
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hunit : unit? with
        | none => exact .binW o hla hlb
        | some u =>
          have huw := hu w
          rw [hunit] at huw
          exact .binW o hla (.neutral o huw hlb)
      · simp only [↓reduceIte]
        exact .binW o hla hlb
    · have hbf : (w == w') = false := Bool.eq_false_iff.mpr fun hq => hw (beq_iff_eq.mp hq)
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
      cases h
  · exact hrest unit? hu h

theorem lowerNot_lowers {ρ : List Expr} {Γ : Id → Option (Expr × LK)}
    {rec : List Expr → Expr → Option (Expr × LK)}
    (hrec : ∀ ρ e e' k, rec ρ e = some (e', k) → Lowers S ρ Γ e e' k) {a e' : Expr} {k : LK}
    (h : lowerNot rec ρ (opK S) a = some (e', k)) : Lowers S ρ Γ (.Not a) e' k := by
  have hk : ∀ {ρ e e' k}, atK (rec ρ e) k = some e' → Lowers S ρ Γ e e' k :=
    fun h => atK_lowers (hrec _ _) h
  unfold lowerNot at h
  split at h
  · obtain ⟨_, _, hx, hy, rfl, rfl⟩ := bin2_spec h; exact .notLt (hk hx) (hk hy)
  · obtain ⟨_, _, hx, hy, rfl, rfl⟩ := bin2_spec h; exact .notGt (hk hx) (hk hy)
  · obtain ⟨_, _, hx, hy, rfl, rfl⟩ := bin2_spec h; exact .notLe (hk hx) (hk hy)
  · obtain ⟨_, _, hx, hy, rfl, rfl⟩ := bin2_spec h; exact .notGe (hk hx) (hk hy)
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨_, hes, rfl, rfl⟩ := h
    exact negAll_lowers hrec hes
  · obtain ⟨_, _, hx, hy, rfl, rfl⟩ := bin2_spec h; exact .notImpl (hk hx) (hk hy)
  · obtain ⟨_, hx, rfl, rfl⟩ := un1_spec h; exact .not (hk hx)

theorem lowerIte_lowers {ρ : List Expr} {Γ : Id → Option (Expr × LK)} {c : Expr}
    {recA recB : Expr → Option (Expr × LK)}
    (hrecA : ∀ e e' k, recA e = some (e', k) → Lowers S (c :: ρ) Γ e e' k)
    (hrecB : ∀ e e' k, recB e = some (e', k) → Lowers S (.Not c :: ρ) Γ e e' k) {c' a b e' : Expr} {k : LK}
    (hc : Lowers S ρ Γ c c' .any) (h : lowerIte recA recB c' a b = some (e', k)) :
    Lowers S ρ Γ (.IfExpr c a b) e' k := by
  unfold lowerIte at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq, Prod.exists] at h
    obtain ⟨b', kb, hb, a', he, rfl, rfl⟩ := h
    exact .ite hc (.error _ _ fun _ => errorAt_spec he) (hrecB _ _ _ hb)
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq, Prod.exists] at h
    obtain ⟨a', ka, ha, b', he, rfl, rfl⟩ := h
    exact .ite hc (hrecA _ _ _ ha) (.error _ _ fun _ => errorAt_spec he)
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a', ka⟩, ha, h⟩ := h
    obtain ⟨⟨b', kb⟩, hb, h⟩ := h
    dsimp only at h
    simp only [Option.pure_def] at h
    have hla := hrecA _ _ _ ha
    have hlb := hrecB _ _ _ hb
    have hjoin : ∀ {a1 b1 : Expr} {ka1 kb1 : LK}, Lowers S (c :: ρ) Γ a a1 ka1 → Lowers S (.Not c :: ρ) Γ b b1 kb1 →
        (match joinK ka1 kb1 with
        | some k0 => some (Expr.IfExpr c' a1 b1, k0)
        | none => none) = some (e', k) →
        Lowers S ρ Γ (.IfExpr c a b) e' k := by
      intro a1 b1 ka1 kb1 ha1 hb1 hm
      split at hm
      · next k0 hk0 =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        obtain ⟨h1, h2⟩ := joinK_spec hk0
        exact .ite hc (.weaken ha1 h1) (.weaken hb1 h2)
      · cases hm
    have hprom : ∀ {ka0 kb0 : LK},
        Lowers S (c :: ρ) Γ a a' ka0 → Lowers S (.Not c :: ρ) Γ b b' kb0 →
        (match joinK ka0 kb0 with
        | some k0 => some (Expr.IfExpr c' a' b', k0)
        | none =>
          let (a1, ka1) : Expr × LK := match ka0 with
            | .sbv w => (.BVUnsignedToSigned a', .bv true w)
            | _ => (a', ka0)
          let (b1, kb1) : Expr × LK := match kb0 with
            | .sbv w => (.BVUnsignedToSigned b', .bv true w)
            | _ => (b', kb0)
          match joinK ka1 kb1 with
          | some k0 => some (Expr.IfExpr c' a1 b1, k0)
          | none => none) = some (e', k) →
        Lowers S ρ Γ (.IfExpr c a b) e' k := by
      intro ka0 kb0 ha0 hb0 hm
      split at hm
      · next k0 hk0 =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        obtain ⟨h1, h2⟩ := joinK_spec hk0
        exact .ite hc (.weaken ha0 h1) (.weaken hb0 h2)
      · have ha1 := sbvProm_lowers ha0
        have hb1 := sbvProm_lowers hb0
        generalize (match ka0 with | .sbv w => (Expr.BVUnsignedToSigned a', LK.bv true w) | _ => (a', ka0)) = p1 at hm ha1
        generalize (match kb0 with | .sbv w => (Expr.BVUnsignedToSigned b', LK.bv true w) | _ => (b', kb0)) = p2 at hm hb1
        rcases p1 with ⟨a1, ka1⟩
        rcases p2 with ⟨b1, kb1⟩
        exact hjoin ha1 hb1 hm
    split at h
    · next a0 w b0 w' has hbs =>
      by_cases hw : w = w'
      · subst hw
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .ite hc (asSbv_lowers hla has) (asSbv_lowers hlb hbs)
      · have hbf : (w == w') = false := Bool.eq_false_iff.mpr fun hq => hw (beq_iff_eq.mp hq)
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
        exact hjoin hla hlb h
    · exact hprom hla hlb h

theorem lowerTuple_lowers {ρ : List Expr} {Γ : Id → Option (Expr × LK)} {rec : Expr → Option (Expr × LK)}
    (hrec : ∀ e e' k, rec e = some (e', k) → Lowers S ρ Γ e e' k) :
    ∀ {es es' : List Expr} {ks : List LK}, lowerTuple rec es = some (es', ks) →
      Lowers S ρ Γ (.Tuple es) (.Tuple es') (.tuple ks)
  | [], _, _, h => by cases h; exact .tupleNil
  | e :: es, es', ks, h => by
    simp only [lowerTuple, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨e', k, he, es'', ks', hes, rfl, rfl⟩ := h
    exact .tupleCons (hrec _ _ _ he) (lowerTuple_lowers hrec hes)

theorem setKindOf_direct {k : LK} {e : EK} (h : setKindOf k = some (e, true)) : k = .set e := by
  cases k <;> simp only [setKindOf] at h <;> first | (cases h; rfl) | cases h

/-- The kind of elements of a type is of stored types of that type. -/
theorem ekOfTy_storedOk {S : LSig} : ∀ {T : Ty} {e : EK}, ekOfTy S T = some e → e.StoredOk T
  | .RefinementType x U q, e, h => by
    simp only [ekOfTy] at h
    have := ekOfTy_storedOk h
    cases e <;> simp_all [EK.StoredOk, erase]
  | .IntegerType, e, h | .BooleanType, e, h | .RealType, e, h | .BVType _ _, e, h
  | .StringType, e, h => by
    simp only [ekOfTy, Option.some.injEq] at h; subst h; rfl
  | .UnitType, e, h | .CharType, e, h | .FPType _ _, e, h
  | .RoundingModeType, e, h | .TupleType _, e, h | .BagType _, e, h | .MapType _ _, e, h
  | .FunctionType _ _, e, h | .PropType, e, h | .PiType _ _, e, h
  | .SigmaType _ _, e, h => by simp [ekOfTy] at h
  | .TypeParameter _, e, h | .SetType _, e, h => by
    simp only [ekOfTy] at h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; trivial
  | .ADTType _ _, e, h => by
    simp only [ekOfTy] at h
    split at h <;> cases h; trivial

theorem setKindOf_mset {k : LK} {e : EK} (h : setKindOf k = some (e, false)) : k = .mset e := by
  cases k <;> simp only [setKindOf] at h <;> first | (cases h; rfl) | cases h

theorem setBinOp_lowers {ρ : List Expr} {Γ : Id → Option (Expr × LK)} {ra rb : Option (Expr × LK)}
    {a b e' : Expr} {k : LK} {mk : Expr → Expr → Expr}
    (hdir : ∀ {ea : EK} {a' b' : Expr}, ea.ok S.eqSorts = true → Lowers S ρ Γ a a' (.set ea) →
      Lowers S ρ Γ b b' (.set ea) → Lowers S ρ Γ (mk a b) (mk a' b') (.set ea))
    (hmset : ∀ {ea : EK} {a' b' : Expr}, ea.ok S.eqSorts = true → Lowers S ρ Γ a a' (.mset ea) →
      Lowers S ρ Γ b b' (.mset ea) → Lowers S ρ Γ (mk a b) (mk a' b') (.mset ea))
    (hra : ∀ e'' k', ra = some (e'', k') → Lowers S ρ Γ a e'' k')
    (hrb : ∀ e'' k', rb = some (e'', k') → Lowers S ρ Γ b e'' k')
    (h : setBinOp S ra rb mk = some (e', k)) :
    Lowers S ρ Γ (mk a b) e' k := by
  simp only [setBinOp, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
  obtain ⟨⟨a', ka⟩, ha, ⟨b', kb⟩, hb, ⟨ea, da⟩, hka, ⟨eb, db⟩, hkb, h⟩ := h
  dsimp only at hka hkb
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨rfl, hok⟩ := hc
    split at h
    · next hd =>
      simp only [Bool.and_eq_true] at hd
      obtain ⟨rfl, rfl⟩ := hd
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [setKindOf_direct hka] at ha
      rw [setKindOf_direct hkb] at hb
      exact hdir hok (hra _ _ ha) (hrb _ _ hb)
    · obtain ⟨_, _, ha', hb', rfl, rfl⟩ := bin2_spec h
      exact hmset hok (atK_lowers hra ha') (atK_lowers hrb hb')
  · cases h

theorem fpLookup_spec {o : FpFn} {g : Id} (h : fpLookup S o = some g) : S.fps g = some o := by
  unfold fpLookup at h
  split at h
  · next g' hg =>
    split at h
    · next o' ho =>
      split at h
      · next he => cases h; rw [fpFnEqB_eq he]; exact ho
      · cases h
    · cases h
  · cases h

theorem fpToBvDirect_lowers {ρ : List Expr} {Γ : Id → Option (Expr × LK)} {w e s : Int} {sg : Bool}
    {r r' a a' e' : Expr} {k : LK}
    (hr : Lowers S ρ Γ r r' .rm) (ha : Lowers S ρ Γ a a' (.fp e s))
    (h : fpToBvDirect S w sg e s r' a' = some (e', k)) :
    Lowers S ρ Γ (.FPToBV w sg r a) e' k := by
  unfold fpToBvDirect at h
  split at h
  · next hes =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hes
    split at h
    · next g hg =>
      have hfp := fpLookup_spec hg
      cases sg <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
          Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
      · exact .fpToBvU hfp hes hr ha
      · exact .sbvOf (.fpToBvS hfp hes hr ha)
    · cases h
  · cases h

theorem lowerFpToBvEnc_lowers {ρ : List Expr} {Γ : Id → Option (Expr × LK)} {w e s : Int} {sg : Bool}
    {r r' a a' e' : Expr} {k : LK}
    (hr : Lowers S ρ Γ r r' .rm) (ha : Lowers S ρ Γ a a' (.fp e s))
    (hrl : S.isPartial = true → ∃ m, r = rmExpr m)
    (h : lowerFpToBvEnc S w sg e s r' a' = some (e', k)) :
    Lowers S ρ Γ (.FPToBV w sg r a) e' k := by
  unfold lowerFpToBvEnc at h
  dsimp only at h
  split at h
  · next hcond =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hcond
    obtain ⟨he1, hs2, hsb, hw1, hb0, hbhm, hblm, hbh, hbl⟩ := hcond
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨gNan, hNan, gRti, hRti, gGe, hGe, gLt, hLt, gOfBv, hOfBv, ⟨conv, k0⟩, hConv, rfl, rfl⟩ := h
    refine .fpToBvEnc ⟨he1, hs2, hsb, hw1⟩ ha ?_ hrl
    unfold fpToBvEnc
    have hNanL : Lowers S ρ Γ (.FPIsNaN a) (.FunctionInvocation gNan [] [a']) .any :=
      .weaken (.fpCls (c := .NaNClass) (fpLookup_spec hNan) ha) (by simp [Sub])
    have hRtiL : Lowers S ρ Γ (.FPRound r a) (.FunctionInvocation gRti [] [r', a']) (.fp e s) :=
      .fpRUn (u := .rti) (fpLookup_spec hRti) ⟨he1, hs2⟩ hr ha
    have hHiBv : Lowers S ρ Γ
        (.BVLiteral true (w + 2) (fpToBvHi sg w % pow2 (w + 2)))
        (.BVUnsignedToSigned (.BVLiteral false (w + 2) (fpToBvHi sg w % pow2 (w + 2))))
        (.bv true (w + 2)) := .bvSignedLitW (bvBitsOk_spec hbh)
    have hLoBv : Lowers S ρ Γ
        (.BVLiteral true (w + 2) (fpToBvLo sg w % pow2 (w + 2)))
        (.BVUnsignedToSigned (.BVLiteral false (w + 2) (fpToBvLo sg w % pow2 (w + 2))))
        (.bv true (w + 2)) := .bvSignedLitW (bvBitsOk_spec hbl)
    have hHiFp := Lowers.fpOfBv (tps := []) (fpLookup_spec hOfBv) ⟨he1, hs2⟩ (.rmLit .RTP) hHiBv
    have hLoFp := Lowers.fpOfBv (tps := []) (fpLookup_spec hOfBv) ⟨he1, hs2⟩ (.rmLit .RTN) hLoBv
    have hGeL : Lowers S ρ Γ
        (.FPGreaterEquals (.FPRound r a)
          (.FPCast e s (rmExpr .RTP) (.BVLiteral true (w + 2) (fpToBvHi sg w % pow2 (w + 2)))))
        (.FunctionInvocation gGe [] [.FunctionInvocation gRti [] [r', a'],
          .FunctionInvocation gOfBv [] [.BVLiteral false 3 (rmCode .RTP),
            .BVUnsignedToSigned (.BVLiteral false (w + 2) (fpToBvHi sg w % pow2 (w + 2)))]]) .any :=
      .weaken (.fpCmp (c := .ge) (fpLookup_spec hGe) hRtiL hHiFp) (by simp [Sub])
    have hLtL : Lowers S ρ Γ
        (.FPLessThan (.FPRound r a)
          (.FPCast e s (rmExpr .RTN) (.BVLiteral true (w + 2) (fpToBvLo sg w % pow2 (w + 2)))))
        (.FunctionInvocation gLt [] [.FunctionInvocation gRti [] [r', a'],
          .FunctionInvocation gOfBv [] [.BVLiteral false 3 (rmCode .RTN),
            .BVUnsignedToSigned (.BVLiteral false (w + 2) (fpToBvLo sg w % pow2 (w + 2)))]]) .any :=
      .weaken (.fpCmp (c := .lt) (fpLookup_spec hLt) hRtiL hLoFp) (by simp [Sub])
    have hConvL := fpToBvDirect_lowers hr ha hConv
    have hZero : Lowers S ρ Γ (.BVLiteral sg w 0) (.BVLiteral false w 0)
        (if sg then .sbv w else .bv false w) := by
      cases sg <;> simp only [↓reduceIte, Bool.false_eq_true]
      · exact .bvLitW (bvBitsOk_spec hb0)
      · exact .sbvOf (.bvSignedLitW (bvBitsOk_spec hb0))
    have hHiM : Lowers S ρ Γ (.BVLiteral sg w ((fpToBvHi sg w - 1) % pow2 w))
        (.BVLiteral false w ((fpToBvHi sg w - 1) % pow2 w))
        (if sg then .sbv w else .bv false w) := by
      cases sg <;> simp only [↓reduceIte, Bool.false_eq_true]
      · exact .bvLitW (bvBitsOk_spec hbhm)
      · exact .sbvOf (.bvSignedLitW (bvBitsOk_spec hbhm))
    have hLoM : Lowers S ρ Γ (.BVLiteral sg w (fpToBvLo sg w % pow2 w))
        (.BVLiteral false w (fpToBvLo sg w % pow2 w))
        (if sg then .sbv w else .bv false w) := by
      cases sg <;> simp only [↓reduceIte, Bool.false_eq_true]
      · exact .bvLitW (bvBitsOk_spec hblm)
      · exact .sbvOf (.bvSignedLitW (bvBitsOk_spec hblm))
    have hkEq : k0 = if sg then .sbv w else .bv false w := by
      unfold fpToBvDirect at hConv
      split at hConv
      · split at hConv
        · cases sg <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
            Prod.mk.injEq] at hConv <;> exact hConv.2.symm
        · cases hConv
      · cases hConv
    subst hkEq
    exact .ite hNanL (.wpath hZero (List.subset_cons_self _ _)) (.wpath (.ite hGeL (.wpath hHiM (List.subset_cons_self _ _))
      (.wpath (.ite hLtL (.wpath hLoM (List.subset_cons_self _ _)) (.wpath hConvL (List.subset_cons_self _ _))) (List.subset_cons_self _ _))) (List.subset_cons_self _ _))
  · cases h

theorem capsOk_spec {Γ : Id → Option (Expr × LK)} {caps : List (Id × Id)} (h : capsOk Γ caps = true) :
    ∀ p ∈ caps, ∃ k, Γ p.1 = some (.FunctionInvocation p.2 [] [], k) ∧
      (k = .int ∨ k = .prim ∨ k = .bool) := by
  intro p hp
  have h1 := List.all_eq_true.mp h p hp
  split at h1
  · rename_i c k hΓ
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨rfl, hk⟩ := h1
    refine ⟨k, hΓ, ?_⟩
    cases k <;> simp_all
  · cases h1

theorem capArgs_spec {Γ : Id → Option (Expr × LK)} : ∀ {args : List (Id × Id)} {as : List Expr},
    capArgs Γ args = some as → List.Forall₂ (fun p a => Γ p.1 = some (a, .int)) args as
  | [], as, h => by simp [capArgs] at h; subst h; exact .nil
  | p :: args, as, h => by
    simp only [capArgs, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨a, ha, as', has, rfl⟩ := h
    refine .cons ?_ (capArgs_spec has)
    split at ha
    · rename_i a' hΓ; cases ha; exact hΓ
    · cases ha

theorem capArgsC_spec {S : LSig} {c : Id} {Γ : Id → Option (Expr × LK)} :
    ∀ {args : List (Id × Id)} {as : List Expr}, capArgsC S c Γ args = some as →
    List.Forall₂ (CapArg S c Γ) args as
  | [], as, h => by simp [capArgsC] at h; subst h; exact .nil
  | p :: args, as, h => by
    simp only [capArgsC, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨a, ha, as', has, rfl⟩ := h
    refine .cons ?_ (capArgsC_spec has)
    split at ha
    · rename_i a' k hΓ
      split at ha
      · rename_i hk; simp only [Bool.and_eq_true] at hk; cases ha
        rw [LK.eqB_eq _ _ hk.1] at hΓ hk; exact ⟨hk.2, hΓ⟩
      · cases ha
    · cases ha

theorem lowerApp_lowers {ρ : List Expr} {Γ : Id → Option (Expr × LK)} {rec : Expr → Option (Expr × LK)}
    (hrec : ∀ e e' k, rec e = some (e', k) → Lowers S ρ Γ e e' k) {f f' e' : Expr} {k k' : LK}
    {es : List Expr} (hf : Lowers S ρ Γ f f' k) (h : lowerApp S rec f' k es = some (e', k')) :
    Lowers S ρ Γ (.Application f es) e' k' := by
  unfold lowerApp at h
  split at h
  · split at h
    · rename_i g ks k0 hg
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨_, hes, rfl, rfl⟩ := h
      exact .app hf hg (argsAt_lowers hrec hes)
    · cases h
  · split at h
    · rename_i hh m ks k0 hg
      split at h
      · rename_i hn
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨_, hes, rfl, rfl⟩ := h
        exact .appFn hf hg hn (argsAt_lowers hrec hes)
      · cases h
    · cases h
  · cases h

theorem lowerUnint_lowers {ρ : List Expr} {Γ : Id → Option (Expr × LK)} {rec : Expr → Option (Expr × LK)}
    (hrec : ∀ e e' k, rec e = some (e', k) → Lowers S ρ Γ e e' k) {f : Id} {tps : List Ty}
    {es : List Expr} {e' : Expr} {k : LK} (h : lowerUnint S rec f tps es = some (e', k)) :
    Lowers S ρ Γ (.UninterpretedCall f tps es) e' k := by
  have hunT : ∀ {tps : List Ty}, (match S.unintsT f with
      | some (θ, c, g) =>
        if tysAtB S.tenv tps θ then match S.apps g with
          | some (ks, k0) => (argsAt rec es ks).map fun es' =>
            (.FunctionInvocation g [] (.FunctionInvocation c [] [] :: es'), k0)
          | none => none
        else none
      | none => none) = some (e', k) →
      Lowers S ρ Γ (.UninterpretedCall f tps es) e' k := by
    intro tps h
    rcases hu : S.unintsT f with _ | ⟨θ, c, g⟩ <;> rw [hu] at h
    · cases h
    · simp only at h
      split at h
      · next ht =>
        rcases hg : S.apps g with _ | ⟨ks, k0⟩ <;> rw [hg] at h
        · cases h
        · simp only at h
          obtain ⟨_, hes, he⟩ := Option.map_eq_some_iff.mp h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact .unintT hu (tysAt_of ht) hg (argsAt_lowers hrec hes)
      · cases h
  cases tps with
  | nil =>
    simp only [lowerUnint] at h
    rcases hu : S.unints f with _ | ⟨c, g⟩ <;> rw [hu] at h
    · exact hunT h
    · simp only at h
      rcases hg : S.apps g with _ | ⟨ks, k0⟩ <;> rw [hg] at h
      · cases h
      · simp only at h
        obtain ⟨_, hes, he⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact .unint hu hg (argsAt_lowers hrec hes)
  | cons _ _ =>
    simp only [lowerUnint] at h
    exact hunT h

theorem lowerMapPairs_lowers {ρ : List Expr} {Γ : Id → Option (Expr × LK)} {n : Nat}
    {d : Expr} {K V : Ty} {kk w : EK}
    (ihk : ∀ {e e' : Expr} {k : LK}, atK (lower S lc n ρ Γ e) k = some e' → Lowers S ρ Γ e e' k)
    (hok : kk.ok S.eqSorts = true) (hd : S.isPartial = true → DefTotal S Γ d) :
    ∀ {ps1 ps2 : List ExprPair} {acc m' : Expr},
      Lowers S ρ Γ (.FiniteMap ps1 d K V) acc (.map kk w) →
      lowerMapPairs S (lower S lc n ρ Γ) kk w acc ps2 = some m' →
      Lowers S ρ Γ (.FiniteMap (ps1 ++ ps2) d K V) m' (.map kk w)
  | ps1, [], acc, m', hm, h => by
    simp only [lowerMapPairs, pure, Option.some.injEq] at h
    subst h
    simpa using hm
  | ps1, .ExprPair x y :: ps2, acc, m', hm, h => by
    simp only [lowerMapPairs, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x', hx, y', hy, hr⟩ := h
    have hstep : Lowers S ρ Γ (.FiniteMap (ps1 ++ [.ExprPair x y]) d K V)
        (.MapUpdated acc x' y') (.map kk w) :=
      .finiteMapCons hok hm (ihk hx) (ihk hy) hd
    simpa [List.append_assoc] using lowerMapPairs_lowers ihk hok hd hstep hr

/-- What `lower` gives an expression is what it is lowered to, at the kind it gives. -/
theorem lower_lowers : ∀ (n : Nat) {ρ : List Expr} {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK},
    lower S lc n ρ Γ e = some (e', k) → Lowers S ρ Γ e e' k
  | 0, _, _, _, _, _, h => by simp [lower] at h
  | n + 1, ρ, Γ, e, e', k, h => by
    have ih : ∀ {ρ : List Expr} {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK},
        lower S lc n ρ Γ e = some (e', k) → Lowers S ρ Γ e e' k := lower_lowers n
    have ihr : ∀ (e e' : Expr) (k : LK), lower S lc n ρ Γ e = some (e', k) → Lowers S ρ Γ e e' k :=
      fun _ _ _ h => ih h
    have ihk : ∀ {e e' : Expr} {k : LK}, atK (lower S lc n ρ Γ e) k = some e' → Lowers S ρ Γ e e' k :=
      fun h => atK_lowers (fun _ _ hr => ih hr) h
    have ihp : ∀ {e a' : Expr}, signedPrim (lower S lc n ρ Γ e) = some a' →
        Lowers S ρ Γ e (.BVUnsignedToSigned a') .prim :=
      fun h => signedPrim_lowers (fun _ _ hr => ih hr) h
    cases e <;> simp only [lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq, Prod.exists, reduceCtorEq] at h
    case Variable => exact .var h
    case Let x a b =>
      simp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse] at h
      split at h
      · next r hr =>
        cases h
        split at hr
        · cases hr
        · next hT =>
          simp only [Option.bind_eq_some_iff, Prod.exists] at hr
          obtain ⟨a', ka, ha, hb⟩ := hr
          exact .letIn (ih ha) (ih hb) fun hp => totalB_sound (n := 1000) (by simpa [hp] using hT)
      · split at h
        · obtain ⟨b', hs, hb⟩ := Option.bind_eq_some_iff.mp h
          exact .letLam hs (ih hb)
        · cases h
    case IntegerLiteral => obtain ⟨rfl, rfl⟩ := h; exact .int _
    case BooleanLiteral => obtain ⟨rfl, rfl⟩ := h; exact .bool _
    case FractionLiteral => obtain ⟨rfl, rfl⟩ := h; exact .frac _ _
    case UnitLiteral => obtain ⟨rfl, rfl⟩ := h; exact .unitLit
    case CharLiteral c =>
      split at h
      · next hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨rfl, rfl⟩ := h
        exact .charLit hc
      · cases h
    case StringLiteral => obtain ⟨rfl, rfl⟩ := h; exact .strLit _
    case StringConcat =>
      obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h
      exact .concatNil (ihk ha) (ihk hb)
    case StringLength => obtain ⟨_, ha, rfl, rfl⟩ := un1_spec h; exact .strLen (ihk ha)
    case SubString =>
      obtain ⟨a', ha, b', hb, c', hc, rfl, rfl⟩ := h
      exact .substr (ihk ha) (ihk hb) (ihk hc)
    case BVLiteral s w x =>
      cases s <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at h
      · split at h
        · next hb =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .bvLitW (bvBitsOk_spec hb)
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .bvLit false w x
      · split at h
        · next hb =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .sbvOf (.bvSignedLitW (bvBitsOk_spec hb))
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .bvSignedLit w x
    case BVSignedToUnsigned a =>
      split at h
      · next a0 ha =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .toUnsigned (ihk ha)
      · cases h
    case BVUnsignedToSigned =>
      split at h
      · next a' w ha =>
        cases h
        exact .toSigned w (.weaken (ih ha) (by unfold sK; split <;> simp [Sub]))
      · split at h
        · cases h
        · next hp =>
          obtain ⟨_, ha, rfl, rfl⟩ := un1_spec h
          exact .toSigned 0 (by unfold sK; simp only [Bool.not_eq_true] at hp; simp only [hp]; exact ihk ha)
    case BVToInt =>
      obtain ⟨_, ha, rfl, rfl⟩ := un1_spec h
      exact .bv2int (ihk ha)
    case IntToBV w s a =>
      cases s <;> simp only [↓reduceIte, Bool.false_eq_true] at h
      · obtain ⟨_, ha, rfl, rfl⟩ := un1_spec h
        exact .int2bv w false (ihk ha)
      · obtain ⟨_, ha, rfl, rfl⟩ := un1_spec h
        exact .int2bvSigned w (ihk ha)
    case BVNot a =>
      have hrest : (match signedPrim (lower S lc n ρ Γ a) with
          | some a0 => some (.BVUnsignedToSigned (.BVNot a0), .prim)
          | none => un1 (lower S lc n ρ Γ a) (opK S) .BVNot .prim) = some (e', k) →
          Lowers S ρ Γ (.BVNot a) e' k := by
        intro hr
        split at hr
        · next a0 ha =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          exact .unSigned .not rfl (ihp ha)
        · obtain ⟨_, ha, rfl, rfl⟩ := un1_spec hr
          exact .un .not (ihk ha)
      split at h
      · next a' u ha =>
        cases h; exact .unW (o := .not) (u := u) rfl (ih ha)
      · next a' u ha =>
        cases h; exact .sbvOf (.unSignedW (o := .not) rfl (.ofSbv (ih ha)))
      · next a0 u ha =>
        cases h; exact .sbvOf (.unSignedW (o := .not) rfl (ih ha))
      · exact hrest h
    case BVAnd => exact lowerBvBin_lowers .and (fun _ => rfl) (fun _ _ => ih) (fun _ _ => ih) h
    case BVOr => exact lowerBvBin_lowers .or (fun _ => rfl) (fun _ _ => ih) (fun _ _ => ih) h
    case BVXor => exact lowerBvBin_lowers .xor (fun _ => rfl) (fun _ _ => ih) (fun _ _ => ih) h
    case BVShiftLeft =>
      exact lowerBvBin_lowers .shl (fun _ => trivial) (fun _ _ => ih) (fun _ _ => ih) h
    case BVAShiftRight =>
      exact lowerBvBin_lowers .ashr (fun _ => trivial) (fun _ _ => ih) (fun _ _ => ih) h
    case BVLShiftRight =>
      exact lowerBvBin_lowers .lshr (fun _ => trivial) (fun _ _ => ih) (fun _ _ => ih) h
    case BVWideningCast a v =>
      have hrest : (match signedPrim (lower S lc n ρ Γ a) with
          | some a0 => some (.BVUnsignedToSigned (.BVSignedToUnsigned
              (.BVWideningCast (.BVUnsignedToSigned a0) v)), .prim)
          | none => un1 (lower S lc n ρ Γ a) (opK S) (fun a' => .BVWideningCast a' v) .prim) =
          some (e', k) → Lowers S ρ Γ (.BVWideningCast a v) e' k := by
        intro hr
        split at hr
        · next a0 ha =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          exact .resign (.un (.wide v) (.weaken (ihp ha) (prim_sub_opK S))) rfl
        · obtain ⟨_, ha, rfl, rfl⟩ := un1_spec hr
          exact .un (.wide v) (ihk ha)
      split at h
      · next a' u ha =>
        split at h
        · next hv =>
          cases h
          exact .unW (.wide v) (by simp [BvUn.width, hv]) (ih ha)
        · cases h
      · exact hrest h
    case BVNarrowingCast a v =>
      have hrest : (match signedPrim (lower S lc n ρ Γ a) with
          | some a0 => match bvWidthE a0 with
            | some u => if v ≤ u then some (.BVUnsignedToSigned (.BVNarrowingCast a0 v), .prim) else none
            | none => none
          | none => un1 (lower S lc n ρ Γ a) (opK S) (fun a' => .BVNarrowingCast a' v) .prim) =
          some (e', k) → Lowers S ρ Γ (.BVNarrowingCast a v) e' k := by
        intro hr
        split at hr
        · next a0 ha =>
          split at hr
          · next u hw =>
            split at hr
            · next hvu =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hr
              obtain ⟨rfl, rfl⟩ := hr
              exact .narrowSigned (ihp ha) (bvWidthE_eq _ ▸ hw) hvu
            · cases hr
          · cases hr
        · obtain ⟨_, ha, rfl, rfl⟩ := un1_spec hr
          exact .un (.narrow v) (ihk ha)
      split at h
      · next a' u ha =>
        split at h
        · next hv =>
          cases h
          exact .unW (.narrow v) (by simp [BvUn.width, hv]) (ih ha)
        · cases h
      · next a' u ha =>
        split at h
        · next hvu =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hvu
          cases h
          exact .sbvOf (.narrowSignedW (.ofSbv (ih ha)) hvu.1 hvu.2)
        · cases h
      · next a0 u ha =>
        split at h
        · next hvu =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hvu
          cases h
          exact .sbvOf (.narrowSignedW (ih ha) hvu.1 hvu.2)
        · cases h
      · exact hrest h
    case Plus a b =>
      split at h
      · next h1 =>
        cases h
        obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h1
        unfold plusE; split
        · exact .plusInt (ihk ha) (ihk hb)
        · exact .plusZero (ihk ha) (ihk hb)
      · split at h
        · next h2 =>
          cases h
          obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h2
          have ha' := ihk ha
          have hb' := ihk hb
          unfold plusRealE; split
          · exact .ratBin (.plus (.weaken ha' (sub_opK_of_prim S (by simp [Sub]))) (.weaken hb' (sub_opK_of_prim S (by simp [Sub])))) rfl ha' hb'
          · exact .plusZeroReal (by omega) ha' hb'
        · split at h
          · exact lowerBvBin_lowers .plus (fun _ => rfl) (fun _ _ => ih) (fun _ _ => ih) h
          · cases h
    case Times a b =>
      split at h
      · next h1 =>
        cases h
        obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h1
        unfold timesE; split
        · exact .timesInt (ihk ha) (ihk hb)
        · exact .timesOne (ihk ha) (ihk hb)
      · split at h
        · next h2 =>
          cases h
          obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h2
          have ha' := ihk ha
          have hb' := ihk hb
          unfold timesRealE; split
          · exact .ratBin (.times (.weaken ha' (sub_opK_of_prim S (by simp [Sub]))) (.weaken hb' (sub_opK_of_prim S (by simp [Sub])))) rfl ha' hb'
          · exact .timesOneReal (by omega) ha' hb'
        · split at h
          · exact lowerBvBin_lowers .times (fun _ => rfl) (fun _ _ => ih) (fun _ _ => ih) h
          · cases h
    case Minus a b =>
      split at h
      · next h1 =>
        cases h
        obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h1
        exact .minusInt (ihk ha) (ihk hb)
      · split at h
        · next h2 =>
          cases h
          obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h2
          have ha' := ihk ha
          have hb' := ihk hb
          exact .ratBin (.minus (.weaken ha' (sub_opK_of_prim S (by simp [Sub]))) (.weaken hb' (sub_opK_of_prim S (by simp [Sub])))) rfl ha' hb'
        · split at h
          · exact lowerBvBin_lowers .minus (fun _ => trivial) (fun _ _ => ih) (fun _ _ => ih) h
          · cases h
    case Division a b =>
      split at h
      · next h1 =>
        cases h
        obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h1
        exact .divInt (ihk ha) (ihk hb)
      · split at h
        · next h2 =>
          cases h
          obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h2
          have ha' := ihk ha
          have hb' := ihk hb
          exact .ratBin (.div (.weaken ha' (sub_opK_of_prim S (by simp [Sub]))) (.weaken hb' (sub_opK_of_prim S (by simp [Sub])))) rfl ha' hb'
        · split at h
          · split at h
            · next a0 ha =>
              obtain ⟨b', hb, h⟩ := Option.map_eq_some_iff.mp h
              simp only [Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact .resign (.div (.weaken (ihp ha) (prim_sub_opK S)) (ihk hb)) rfl
            · obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h
              exact .div (ihk ha) (ihk hb)
          · cases h
    case Modulo a b =>
      split at h
      · next h1 =>
        cases h
        obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h1
        exact .modInt (ihk ha) (ihk hb)
      · split at h
        · split at h
          · next a0 ha =>
            obtain ⟨b', hb, h⟩ := Option.map_eq_some_iff.mp h
            simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact .resign (.mod (.weaken (ihp ha) (prim_sub_opK S)) (ihk hb)) rfl
          · obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h
            exact .mod (ihk ha) (ihk hb)
        · cases h
    case Remainder a b =>
      split at h
      · next h1 =>
        cases h
        obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h1
        exact .remInt (ihk ha) (ihk hb)
      · split at h
        · split at h
          · next a0 ha =>
            obtain ⟨b', hb, h⟩ := Option.map_eq_some_iff.mp h
            simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact .resign (.rem (.weaken (ihp ha) (prim_sub_opK S)) (ihk hb)) rfl
          · obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h
            exact .rem (ihk ha) (ihk hb)
        · cases h
    case UMinus a =>
      have hrest : (match signedPrim (lower S lc n ρ Γ a) with
          | some a0 => some (.BVUnsignedToSigned (.UMinus a0), .prim)
          | none => un1 (lower S lc n ρ Γ a) (opK S) .UMinus .prim) = some (e', k) →
          Lowers S ρ Γ (.UMinus a) e' k := by
        intro hr
        split at hr
        · next a0 ha =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          exact .unSigned .neg rfl (ihp ha)
        · obtain ⟨_, ha, rfl, rfl⟩ := un1_spec hr
          exact .uminus (ihk ha)
      split at h
      · next a' ha => cases h; exact .uminusInt (ih ha)
      · next a' ha => cases h; exact .ratNeg (ih ha)
      · next a' w ha => cases h; exact .unW (o := .neg) (u := w) rfl (ih ha)
      · next a' w ha => cases h; exact .sbvOf (.unSignedW (o := .neg) rfl (.ofSbv (ih ha)))
      · next a0 w ha => cases h; exact .sbvOf (.unSignedW (o := .neg) rfl (ih ha))
      · exact hrest h
    case LessThan => obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h; exact .lt (ihk ha) (ihk hb)
    case GreaterThan => obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h; exact .gt (ihk ha) (ihk hb)
    case LessEquals => obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h; exact .le (ihk ha) (ihk hb)
    case GreaterEquals => obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h; exact .ge (ihk ha) (ihk hb)
    case Equals a b =>
      split at h
      · next a0 b0 ha hb =>
        cases h; exact .eqSigned (ihp ha) (ihp hb)
      · split at h
        · next a' b' ha hb => cases h; exact .eqConv (.inl rfl) (ih ha) (ih hb)
        · next a' b' ha hb => cases h; exact .eqConv (.inr rfl) (ih ha) (ih hb)
        · next a' e s b' e' s' ha hb =>
          split at h
          · next hc =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨rfl, rfl⟩ := hc
            cases h
            exact .eqKept (k := .fp e s) rfl (ih ha) (ih hb)
          · cases h
        · next a' b' ha hb =>
          cases h
          exact .eqKept (k := .rm) rfl (ih ha) (ih hb)
        · next a' c b' c' ha hb =>
          split at h
          · next hc => simp only [beq_iff_eq] at hc; subst hc; cases h; exact .eqWrap (ih ha) (ih hb)
          · cases h
        · next a' s b' s' ha hb =>
          split at h
          · next hs =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hs
            obtain ⟨rfl, hs⟩ := hs
            cases h
            exact .eqData hs (ih ha) (ih hb)
          · cases h
        · next a' ka b' kb ha hb =>
          split at h
          · next hc =>
            simp only [Bool.and_eq_true] at hc
            obtain ⟨h1, h2⟩ := hc
            obtain rfl := LK.eqBs_eq _ _ h1
            cases h
            exact .eqKept (k := .tuple ka) (by simpa [eqLK] using h2) (ih ha) (ih hb)
          · cases h
        · next a' ka b' kb ha hb =>
          split at h
          · next ea da eb db hka hkb =>
            split at h
            · next hc =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hc
              obtain ⟨rfl, hok⟩ := hc
              obtain ⟨_, _, ha', hb', rfl, rfl⟩ := bin2_spec h
              exact .eqSetM hok (ihk ha') (ihk hb')
            · cases h
          · split at h
            · next ka1 wa kb1 wb hka hkb =>
              split at h
              · next hc =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hc
                obtain ⟨⟨⟨rfl, rfl⟩, hok⟩, hokw⟩ := hc
                obtain ⟨_, _, ha', hb', rfl, rfl⟩ := bin2_spec h
                exact .eqMapM hok hokw (ihk ha') (ihk hb')
              · cases h
            · obtain ⟨_, _, ha', hb', rfl, rfl⟩ := bin2_spec h
              exact .eq (ihk ha') (ihk hb')
        · cases h
    case Not => exact lowerNot_lowers (fun _ _ _ _ h => ih h) h
    case And => obtain ⟨_, hes, rfl, rfl⟩ := h; exact (anyAll_lowers (fun _ _ _ _ h => ih h) hes).1 rfl
    case Or => obtain ⟨_, hes, rfl, rfl⟩ := h; exact (anyAll_lowers (fun _ _ _ _ h => ih h) hes).2 rfl
    case Implies => obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h; exact .implies (ihk ha) (atK_lowers (fun _ _ hr => ih hr) hb)
    case IfExpr => obtain ⟨_, hc, h⟩ := h; exact lowerIte_lowers (fun _ _ _ h => ih h) (fun _ _ _ h => ih h) (ihk hc) h
    case Assume => obtain ⟨_, hp, _, _, ha, rfl, rfl⟩ := h; exact .assume (ihk hp) (ih ha)
    case FunctionInvocation f tps es =>
      split at h
      · rename_i g ks k0 hf
        split at h
        · rename_i hi
          simp only [Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, hes, rfl, rfl⟩ := h
          exact .call hf (finstOk_spec hi) (argsAt_lowers ihr hes)
        · cases h
      · split at h
        · rename_i g ks k0 hf
          split at h
          · rename_i hk
            simp only [Bool.and_eq_true] at hk
            simp only [Option.bind_eq_some_iff,
              Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, hes, rfl, rfl⟩ := h
            exact .callG hf hk.1.1 hk.1.2 (argsAt_lowers ihr hes) (by simpa using hk.2)
          · cases h
        · cases h
    case ADT c tps es =>
      split at h
      · rename_i c' hc
        split at h
        · cases h
        rename_i hpi
        have hni : S.isPartial = true → S.invs c = none := fun hp => by
          cases hi : S.invs c
          · rfl
          · simp [hp, hi] at hpi
        have hany : (argsAt (lower S lc n ρ Γ) es (es.map fun _ => .any)).map
            (fun es' => (Expr.ADT c' [] es', LK.any)) = some (e', k) →
            Lowers S ρ Γ (.ADT c tps es) e' k := by
          intro h
          obtain ⟨_, hes, he⟩ := Option.map_eq_some_iff.mp h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact .adt hc (argsAt_lowers ihr hes) (by simp [LK.plain]) hni
        split at h
        · next s tps0 ks hk =>
          split at h
          · next hc0 =>
            simp only [Bool.and_eq_true] at hc0
            obtain ⟨⟨hcl, htp⟩, hp⟩ := hc0
            split at h
            · next es' hes =>
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact .adtData hc hk ⟨hcl, tysEqB_eq htp⟩ (argsAt_lowers ihr hes) hp hni
            · exact hany h
          · exact hany h
        · exact hany h
      · cases h
    case IsConstructor =>
      split at h
      · obtain ⟨_, ha, rfl, rfl⟩ := un1_spec h; exact .isCtor (by assumption) (ihk ha)
      · cases h
    case ADTSelector a f =>
      split at h
      · next f' hf =>
        have hfb : un1 (lower S lc n ρ Γ a) .any (fun a' => .ADTSelector a' f') .any = some (e', k) →
            Lowers S ρ Γ (.ADTSelector a f) e' k := by
          intro hr
          obtain ⟨_, ha, rfl, rfl⟩ := un1_spec hr
          exact .sel hf (ihk ha)
        split at h
        · next s kf hfk =>
          split at h
          · next hp =>
            split at h
            · next a' ha => cases h; exact .selData hf hfk hp (ihk ha)
            · exact hfb h
          · exact hfb h
        · exact hfb h
      · cases h
    case Tuple es =>
      obtain ⟨es', ks, h1, rfl, rfl⟩ := h
      exact lowerTuple_lowers ihr h1
    case TupleSelect a i =>
      cases a with
      | Tuple es =>
        simp only at h
        split at h
        · next ei hi =>
          split at h
          · cases h
          · next hT =>
            refine .tupleSel hi (ih h) fun hp a ha => ?_
            simp [hp] at hT
            cases h1 : exprEq 1000 a ei
            · exact .inr (totalB_sound (hT a ha h1))
            · exact .inl (exprEq_eq _ _ _ h1)
        · cases h
      | _ =>
        simp only at h
        split at h
        · next a' ks ha =>
          split at h
          · next k0 hk0 => cases h; exact .tupSelK (ih ha) hk0
          · cases h
        · obtain ⟨_, ha, rfl, rfl⟩ := un1_spec h; exact .tupSel (ihk ha)
    case FiniteSet es T =>
      have hmk : ∀ {ek : EK},
          (if ek.ok S.eqSorts && ek.storedOkB T then do
            let es' ← argsAt (lower S lc n ρ Γ) es (es.map fun _ => ek.lk)
            pure (.FiniteSet es' (lowSetTy S T), .set ek)
          else none) = some (e', k) →
          Lowers S ρ Γ (.FiniteSet es T) e' k := by
        intro ek hr
        split at hr
        · next hok =>
          simp only [Bool.and_eq_true] at hok
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨es', hes, rfl, rfl⟩ := hr
          exact .finiteSet hok.1 (EK.storedOk_of hok.2) (argsAt_lowers ihr hes)
        · cases hr
      split at h
      · exact hmk h
      · split at h
        · split at h
          · split at h
            · exact hmk h
            · cases h
          · cases h
        · cases h
    case SetAdd t a =>
      obtain ⟨t', kt, ht, ek, direct, hkt, h⟩ := h
      split at h
      · next hok =>
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨a', ha, h⟩ := h
        cases direct
        · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [setKindOf_mset hkt] at ht
          exact .setAddM hok (ih ht) (ihk ha)
        · simp only [↓reduceIte] at h
          rw [setKindOf_direct hkt] at ht
          split at h
          · next T =>
            split at h
            · next hT =>
              simp only [Bool.and_eq_true] at hT
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact .addEmpty hok (EK.storedOk_of hT.2) (ihk ha)
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact .setAdd hok (ih ht) (ihk ha)
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact .setAdd hok (ih ht) (ihk ha)
      · cases h
    case ElementOfSet a t =>
      obtain ⟨t', kt, ht, ek, direct, hkt, h⟩ := h
      split at h
      · next hok =>
        simp only [Option.bind_eq_some_iff,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨a', ha, rfl, rfl⟩ := h
        cases direct
        · rw [setKindOf_mset hkt] at ht; exact .memberM hok (ihk ha) (ih ht)
        · rw [setKindOf_direct hkt] at ht; exact .member hok (ihk ha) (ih ht)
      · cases h
    case SubsetOf a b =>
      obtain ⟨_, ka, ha, ek, direct, hka, h⟩ := h
      split at h
      · next hok =>
        obtain ⟨_, _, ha', hb', rfl, rfl⟩ := bin2_spec h
        exact .subsetM hok (ihk ha') (ihk hb')
      · cases h
    case SetUnion =>
      exact setBinOp_lowers (fun hok ha hb => .setUnion hok ha hb)
        (fun hok ha hb => .setUnionM hok ha hb) (fun _ _ => ih) (fun _ _ => ih) h
    case SetIntersection =>
      exact setBinOp_lowers (fun hok ha hb => .setInter hok ha hb)
        (fun hok ha hb => .setInterM hok ha hb) (fun _ _ => ih) (fun _ _ => ih) h
    case SetDifference =>
      exact setBinOp_lowers (fun hok ha hb => .setDiff hok ha hb)
        (fun hok ha hb => .setDiffM hok ha hb) (fun _ _ => ih) (fun _ _ => ih) h
    case FiniteMap ps d K V =>
      split at h
      · next kk w g hK hV _ =>
        split at h
        · next hg =>
          cases ps with
          | nil =>
            simp only [Option.bind_eq_some_iff,               Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨d', hd, rfl, rfl⟩ := h
            exact .constMap hg (ekOfTy_storedOk hK) (ekOfTy_storedOk hV) (ihk hd)
          | cons p ps' =>
            simp only [Option.bind_eq_some_iff] at h
            obtain ⟨d', hd, hrest⟩ := h
            split at hrest
            · next hc =>
              simp only [Bool.and_eq_true] at hc
              simp only [Option.bind_eq_some_iff,                 Option.some.injEq, Prod.mk.injEq] at hrest
              obtain ⟨m', hm, rfl, rfl⟩ := hrest
              exact lowerMapPairs_lowers ihk hc.1 (chk_def hc.2)
                (.constMap hg (ekOfTy_storedOk hK) (ekOfTy_storedOk hV) (ihk hd)) hm
            · cases hrest
        · cases h
      · cases h
    case MapApply m x =>
      obtain ⟨m', km, hm, h⟩ := h
      split at h
      · next kk w =>
        split at h
        · next hok =>
          simp only [Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨x', hx, rfl, rfl⟩ := h
          exact .mapApply hok (ih hm) (ihk hx)
        · cases h
      · next kk w =>
        split at h
        · next hok =>
          simp only [Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨x', hx, rfl, rfl⟩ := h
          exact .mapApplyM hok (ih hm) (ihk hx)
        · cases h
      · cases h
    case MapUpdated m x y =>
      obtain ⟨m', km, hm, h⟩ := h
      split at h
      · next kk w =>
        split at h
        · next hok =>
          simp only [Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨x', hx, y', hy, rfl, rfl⟩ := h
          exact .mapUpdated hok (ih hm) (ihk hx) (ihk hy)
        · cases h
      · next kk w =>
        split at h
        · next hok =>
          simp only [Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨x', hx, y', hy, rfl, rfl⟩ := h
          exact .mapUpdatedM hok (ih hm) (ihk hx) (ihk hy)
        · cases h
      · cases h
    case MapMerge t a b =>
      obtain ⟨a', ka, ha, h⟩ := h
      split at h
      · next kk w =>
        split at h
        · next hw =>
          simp only [Bool.and_eq_true] at hw
          split at h
          · next g =>
            split at h
            · next hg =>
              simp only [Option.bind_eq_some_iff,
                Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨t', ht, b', hb, rfl, rfl⟩ := h
              exact .mapMerge hg hw.1 hw.2 (ihk ht) (ih ha) (ihk hb)
            · cases h
          · cases h
        · cases h
      · next kk w =>
        split at h
        · next hw =>
          simp only [Bool.and_eq_true] at hw
          split at h
          · next g =>
            split at h
            · next hg =>
              simp only [Option.bind_eq_some_iff,
                Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨t', ht, b', hb, rfl, rfl⟩ := h
              exact .mapMergeM hg hw.1 hw.2 (ihk ht) (ih ha) (ihk hb)
            · cases h
          · cases h
        · cases h
      · cases h
    case FPLiteral e s x =>
      split at h
      · next hb => cases h; exact .fpLit (bvBitsOk_spec hb)
      · cases h
    case RoundNearestTiesToEven => obtain ⟨rfl, rfl⟩ := h; exact .rmLit .RNE
    case RoundNearestTiesToAway => obtain ⟨rfl, rfl⟩ := h; exact .rmLit .RNA
    case RoundTowardPositive => obtain ⟨rfl, rfl⟩ := h; exact .rmLit .RTP
    case RoundTowardNegative => obtain ⟨rfl, rfl⟩ := h; exact .rmLit .RTN
    case RoundTowardZero => obtain ⟨rfl, rfl⟩ := h; exact .rmLit .RTZ
    case FPEquals a b =>
      obtain ⟨a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        simp only [Option.bind_eq_some_iff,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨b', hb, g, hg, rfl, rfl⟩ := h
        exact .fpCmp (c := .eq) (fpLookup_spec hg) (ih ha) (ihk hb)
      · cases h
    case FPLessThan a b =>
      obtain ⟨a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        simp only [Option.bind_eq_some_iff,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨b', hb, g, hg, rfl, rfl⟩ := h
        exact .fpCmp (c := .lt) (fpLookup_spec hg) (ih ha) (ihk hb)
      · cases h
    case FPGreaterThan a b =>
      obtain ⟨a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        simp only [Option.bind_eq_some_iff,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨b', hb, g, hg, rfl, rfl⟩ := h
        exact .fpCmp (c := .gt) (fpLookup_spec hg) (ih ha) (ihk hb)
      · cases h
    case FPLessEquals a b =>
      obtain ⟨a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        simp only [Option.bind_eq_some_iff,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨b', hb, g, hg, rfl, rfl⟩ := h
        exact .fpCmp (c := .le) (fpLookup_spec hg) (ih ha) (ihk hb)
      · cases h
    case FPGreaterEquals a b =>
      obtain ⟨a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        simp only [Option.bind_eq_some_iff,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨b', hb, g, hg, rfl, rfl⟩ := h
        exact .fpCmp (c := .ge) (fpLookup_spec hg) (ih ha) (ihk hb)
      · cases h
    case FPIsZero a =>
      obtain ⟨a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        simp only [Option.bind_eq_some_iff,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨g, hg, rfl, rfl⟩ := h
        exact .fpCls (c := .ZeroClass) (fpLookup_spec hg) (ih ha)
      · cases h
    case FPIsInfinite a =>
      obtain ⟨a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        simp only [Option.bind_eq_some_iff,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨g, hg, rfl, rfl⟩ := h
        exact .fpCls (c := .InfiniteClass) (fpLookup_spec hg) (ih ha)
      · cases h
    case FPIsNaN a =>
      obtain ⟨a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        simp only [Option.bind_eq_some_iff,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨g, hg, rfl, rfl⟩ := h
        exact .fpCls (c := .NaNClass) (fpLookup_spec hg) (ih ha)
      · cases h
    case FPIsNegative a =>
      obtain ⟨a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        simp only [Option.bind_eq_some_iff,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨g, hg, rfl, rfl⟩ := h
        exact .fpCls (c := .NegativeClass) (fpLookup_spec hg) (ih ha)
      · cases h
    case FPIsPositive a =>
      obtain ⟨a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        simp only [Option.bind_eq_some_iff,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨g, hg, rfl, rfl⟩ := h
        exact .fpCls (c := .PositiveClass) (fpLookup_spec hg) (ih ha)
      · cases h
    case FPIsNormal a =>
      obtain ⟨a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        simp only [Option.bind_eq_some_iff,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨g, hg, rfl, rfl⟩ := h
        exact .fpCls (c := .NormalClass) (fpLookup_spec hg) (ih ha)
      · cases h
    case FPIsSubnormal a =>
      obtain ⟨a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        simp only [Option.bind_eq_some_iff,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨g, hg, rfl, rfl⟩ := h
        exact .fpCls (c := .SubnormalClass) (fpLookup_spec hg) (ih ha)
      · cases h
    case FPUMinus a =>
      obtain ⟨a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        split at h
        · next hes =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hes
          simp only [Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨g, hg, rfl, rfl⟩ := h
          exact .fpUn (u := .neg) (fpLookup_spec hg) hes (ih ha)
        · cases h
      · cases h
    case FPAbs a =>
      obtain ⟨a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        split at h
        · next hes =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hes
          simp only [Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨g, hg, rfl, rfl⟩ := h
          exact .fpUn (u := .abs) (fpLookup_spec hg) hes (ih ha)
        · cases h
      · cases h
    case FPMin a b =>
      obtain ⟨a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        split at h
        · next hes =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hes
          simp only [Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨b', hb, g, hg, rfl, rfl⟩ := h
          exact .fpBin (o := .min) (fpLookup_spec hg) hes (ih ha) (ihk hb)
        · cases h
      · cases h
    case FPMax a b =>
      obtain ⟨a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        split at h
        · next hes =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hes
          simp only [Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨b', hb, g, hg, rfl, rfl⟩ := h
          exact .fpBin (o := .max) (fpLookup_spec hg) hes (ih ha) (ihk hb)
        · cases h
      · cases h
    case Sqrt r a =>
      obtain ⟨r', hr, a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        split at h
        · next hes =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hes
          simp only [Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨g, hg, rfl, rfl⟩ := h
          exact .fpRUn (u := .sqrt) (fpLookup_spec hg) hes (ihk hr) (ih ha)
        · cases h
      · cases h
    case FPRound r a =>
      obtain ⟨r', hr, a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        split at h
        · next hes =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hes
          simp only [Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨g, hg, rfl, rfl⟩ := h
          exact .fpRUn (u := .rti) (fpLookup_spec hg) hes (ihk hr) (ih ha)
        · cases h
      · cases h
    case FPAdd r a b =>
      obtain ⟨r', hr, a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        split at h
        · next hes =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hes
          simp only [Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨b', hb, g, hg, rfl, rfl⟩ := h
          exact .fpRBin (o := .add) (fpLookup_spec hg) hes (ihk hr) (ih ha) (ihk hb)
        · cases h
      · cases h
    case FPSub r a b =>
      obtain ⟨r', hr, a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        split at h
        · next hes =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hes
          simp only [Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨b', hb, g, hg, rfl, rfl⟩ := h
          exact .fpRBin (o := .sub) (fpLookup_spec hg) hes (ihk hr) (ih ha) (ihk hb)
        · cases h
      · cases h
    case FPMul r a b =>
      obtain ⟨r', hr, a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        split at h
        · next hes =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hes
          simp only [Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨b', hb, g, hg, rfl, rfl⟩ := h
          exact .fpRBin (o := .mul) (fpLookup_spec hg) hes (ihk hr) (ih ha) (ihk hb)
        · cases h
      · cases h
    case FPDiv r a b =>
      obtain ⟨r', hr, a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        split at h
        · next hes =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hes
          simp only [Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨b', hb, g, hg, rfl, rfl⟩ := h
          exact .fpRBin (o := .div) (fpLookup_spec hg) hes (ihk hr) (ih ha) (ihk hb)
        · cases h
      · cases h
    case FPFMA r a b c =>
      obtain ⟨r', hr, a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        split at h
        · next hes =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hes
          simp only [Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨b', hb, c', hc, g, hg, rfl, rfl⟩ := h
          exact .fpFma (fpLookup_spec hg) hes (ihk hr) (ih ha) (ihk hb) (ihk hc)
        · cases h
      · cases h
    case FPCast es ss r a =>
      split at h
      · next hes =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hes
        simp only [Option.bind_eq_some_iff, Prod.exists] at h
        obtain ⟨r', hr, a', ka, ha, h⟩ := h
        split at h
        · next e2 s2 =>
          simp only [Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨g, hg, rfl, rfl⟩ := h
          exact .fpCast (fpLookup_spec hg) hes (ihk hr) (ih ha)
        · next sg w =>
          simp only [Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨g, hg, rfl, rfl⟩ := h
          exact .fpOfBv (fpLookup_spec hg) hes (ihk hr) (ih ha)
        · next w =>
          simp only [Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨g, hg, rfl, rfl⟩ := h
          exact .fpOfBv (fpLookup_spec hg) hes (ihk hr) (.ofSbv (ih ha))
        · simp only [Option.bind_eq_some_iff,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨g, hg, rfl, rfl⟩ := h
          exact .fpOfReal (fpLookup_spec hg) hes (ihk hr) (ih ha)
        · cases h
      · cases h
    case FPFromBinary es ss a =>
      split at h
      · next hes =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hes
        simp only [Option.bind_eq_some_iff, Prod.exists] at h
        obtain ⟨a', ka, ha, h⟩ := h
        split at h
        · next sg w =>
          split at h
          · next hw =>
            simp only [beq_iff_eq] at hw
            subst hw
            simp only [Option.bind_eq_some_iff,
              Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨g, hg, rfl, rfl⟩ := h
            exact .fpFromBits (fpLookup_spec hg) hes (ih ha)
          · cases h
        · next w =>
          split at h
          · next hw =>
            simp only [beq_iff_eq] at hw
            subst hw
            simp only [Option.bind_eq_some_iff,
              Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨g, hg, rfl, rfl⟩ := h
            exact .fpFromBits (fpLookup_spec hg) hes (.ofSbv (ih ha))
          · cases h
        · cases h
      · cases h
    case FPToReal a =>
      obtain ⟨a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        simp only [Option.bind_eq_some_iff,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨g, hg, rfl, rfl⟩ := h
        exact .fpToReal (fpLookup_spec hg) (ih ha)
      · cases h
    case FPToBV w sg r a =>
      obtain ⟨r', hr, a', ka, ha, h⟩ := h
      split at h
      · next es ss =>
        split at h
        · next res hres =>
          split at hres
          · next hc =>
            exact lowerFpToBvEnc_lowers (ihk hr) (ih ha) (chk_rm hc) (by rw [← h]; exact hres)
          · cases hres
        · exact fpToBvDirect_lowers (ihk hr) (ih ha) h
      · cases h
    case Application f es =>
      obtain ⟨f', kf, hf, h⟩ := h
      exact lowerApp_lowers ihr (ih hf) h
    case UninterpretedCall f tps es => exact lowerUnint_lowers ihr h
    case Lambda ps b =>
      split at h
      · split at h
        · rename_i c _ ps' b' hh m caps hl
          split at h
          · rename_i hc
            simp only [Bool.and_eq_true] at hc
            obtain ⟨⟨⟨⟨hp, hb⟩, hok⟩, hcap⟩, hfr⟩ := hc
            obtain ⟨as, has, h⟩ := Option.map_eq_some_iff.mp h
            cases h
            cases paramsEq_eq hp; cases exprEq_eq _ _ _ hb
            have hfr := List.all_eq_true.mp hfr
            exact .lam hl (capsOk_spec hcap) (fun p hp => hfr p (List.mem_append_left _ hp))
              (capArgs_spec has) (fun p hp => hfr p (List.mem_append_right _ hp)) hok
          · cases h
        · split at h
          · rename_i ps' b' hh hl
            split at h
            · rename_i hc
              simp only [Bool.and_eq_true] at hc
              obtain ⟨⟨⟨hp, hb⟩, hok⟩, hfr⟩ := hc
              obtain ⟨as, has, h⟩ := Option.map_eq_some_iff.mp h
              cases h
              cases paramsEq_eq hp; cases exprEq_eq _ _ _ hb
              exact .lamC hl (capArgsC_spec has) (List.all_eq_true.mp hfr) hok
            · cases h
          · cases h
      · cases h
    case Forall ps b =>
      split at h
      · next hnr =>
        split at h
        · next ks hks =>
          obtain ⟨b', hb', h⟩ := Option.map_eq_some_iff.mp h
          cases h
          exact .forallQ (primKs_spec hks) (List.isEmpty_iff.mp hnr)
            (atK_lowers (fun _ _ hr => ih hr) hb')
        · cases h
      · cases h
    case PropAssume =>
      obtain ⟨_, hp, _, _, ha, rfl, rfl⟩ := h; exact .propAssume (ihk hp) (ih ha)
    case PropNot => obtain ⟨_, ha, rfl, rfl⟩ := un1_spec h; exact .propNot (ihk ha)
    case PropImplies =>
      obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h; exact .propImplies (ihk ha) (ihk hb)
    case PropEquals =>
      obtain ⟨_, _, ha, hb, rfl, rfl⟩ := bin2_spec h; exact .propEquals (ihk ha) (ihk hb)
    case PropIf =>
      obtain ⟨_, hc, _, ha, _, hb, rfl, rfl⟩ := h; exact .propIf (ihk hc) (ihk ha) (ihk hb)
    case PropAnd =>
      obtain ⟨_, hes, he⟩ := Option.map_eq_some_iff.mp h
      cases he; exact (propAll_lowers ihr hes).1
    case PropOr =>
      obtain ⟨_, hes, he⟩ := Option.map_eq_some_iff.mp h
      cases he; exact (propAll_lowers ihr hes).2

end Inox.Lowered
