/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Lower
import all Inox.Semantics

@[expose] public section

/-!
# The lowering is total on the well-typed expressions

`Lowered/LowerSound.lean` proves that what `lower` gives an expression is a lowering of it, and says
nothing of the expressions to which `lower` gives nothing, whose queries the link refuses. This
module proves the converse: `lower` gives every well-typed expression something, at the kind of its
type (`lower_accepts`).

`WT S Δ e T` is the typing of the expressions of Inox, whose variables have the types of `Δ`, at the
types of the lowering `S`. Its rules are those of `getType` in Inox, and take no condition on what
the lowering covers, except those whose name starts with `gap`: each of them says where the lowering
isn't total yet. An operation without a rule is a gap too. A signature lowers everything that the
types name where it is `LSig.Complete`, which the link builds.
-/

namespace Inox.Lowered

open Inox.Semantics

mutual
/-- Each kind is in itself. -/
theorem sub_refl : ∀ k : LK, Sub k k = true
  | .int | .prim | .any | .bool | .real | .str | .char | .unit | .rm => rfl
  | .data _ | .code _ | .wrap _ | .bv _ _ | .sbv _ | .fn _ _ | .fp _ _ => by simp [Sub]
  | .mset A e => by simp [Sub, optTyEq_refl, sub_refl e]
  | .mmap A B k w => by simp [Sub, optTyEq_refl, sub_refl k, sub_refl w]
  | .tuple ks => by simp [Sub, subs_refl ks]
  | .tupd _ ks => by simp [Sub, subs_refl ks]
/-- `sub_refl` of each kind. -/
theorem subs_refl : ∀ ks : List LK, Subs ks ks = true
  | [] => rfl
  | k :: ks => by simp [Subs, sub_refl k, subs_refl ks]
end

/-- A lowering of the kind `k` is one at this kind. -/
theorem atK_self (e : Expr) (k : LK) : atK (some (e, k)) k = some e := by
  simp [atK, sub_refl]

/-- The numbers, which arithmetic applies to. -/
inductive NumTy : Ty → Prop
  | int : NumTy .IntegerType
  | real : NumTy .RealType
  | bv (s : Bool) (w : Int) : NumTy (.BVType s w)

/-- The operations of two numbers of a type that give a number of this type. -/
inductive ArithOp : (Expr → Expr → Expr) → Prop
  | plus : ArithOp .Plus
  | minus : ArithOp .Minus
  | times : ArithOp .Times
  | division : ArithOp .Division

/-- The operations of two integers or bit-vectors that give one of their type. -/
inductive RemOp : (Expr → Expr → Expr) → Prop
  | remainder : RemOp .Remainder
  | modulo : RemOp .Modulo

/-- The comparisons of two numbers. -/
inductive OrdOp : (Expr → Expr → Expr) → Prop
  | lt : OrdOp .LessThan
  | gt : OrdOp .GreaterThan
  | le : OrdOp .LessEquals
  | ge : OrdOp .GreaterEquals

/-- The operations on the bits of two bit-vectors. -/
inductive BitwiseOp : (Expr → Expr → Expr) → Prop
  | and : BitwiseOp .BVAnd
  | or : BitwiseOp .BVOr
  | xor : BitwiseOp .BVXor
  | shl : BitwiseOp .BVShiftLeft
  | ashr : BitwiseOp .BVAShiftRight
  | lshr : BitwiseOp .BVLShiftRight

/-- The types of variables, with `T` for `x`. -/
def bindTy (Δ : Id → Option Ty) (x : Id) (T : Ty) : Id → Option Ty := fun z => if z = x then some T else Δ z

/-- The expression `e` of Inox is of the type `T`, where its variables are of the types of `Δ`. -/
inductive WT (S : LSig) : (Id → Option Ty) → Expr → Ty → Prop
  /-- Types of one kind differ in their refinements only. -/
  | conv {Δ e T T'} (he : WT S Δ e T) (hT : S.kindAt T = S.kindAt T') : WT S Δ e T'
  | var {Δ x T} (h : Δ x = some T) : WT S Δ (.Variable x) T
  | letE {Δ x a b T U} (gapPartial : S.isPartial = false) (hT : (S.kindAt T).isSome) (ha : WT S Δ a T)
      (hb : WT S (bindTy Δ x T) b U) : WT S Δ (.Let x a b) U
  | int {Δ} (i : Int) : WT S Δ (.IntegerLiteral i) .IntegerType
  | bool {Δ} (b : Bool) : WT S Δ (.BooleanLiteral b) .BooleanType
  | real {Δ} (a b : Int) : WT S Δ (.FractionLiteral a b) .RealType
  | unit {Δ} : WT S Δ .UnitLiteral .UnitType
  | char {Δ c} (h0 : 0 ≤ c) (h : c < 65536) : WT S Δ (.CharLiteral c) .CharType
  | str {Δ cs} (h : ∀ c ∈ cs, 0 ≤ c ∧ c < 196608) : WT S Δ (.StringLiteral cs) .StringType
  | bv {Δ s w x} (h : bvBitsOk w x = true) : WT S Δ (.BVLiteral s w x) (.BVType s w)
  | concat {Δ a b} (ha : WT S Δ a .StringType) (hb : WT S Δ b .StringType) :
      WT S Δ (.StringConcat a b) .StringType
  | substr {Δ a b c} (ha : WT S Δ a .StringType) (hb : WT S Δ b .IntegerType)
      (hc : WT S Δ c .IntegerType) : WT S Δ (.SubString a b c) .StringType
  | strlen {Δ a} (ha : WT S Δ a .StringType) : WT S Δ (.StringLength a) .IntegerType
  | arith {Δ o a b T} (ho : ArithOp o) (hT : NumTy T) (ha : WT S Δ a T) (hb : WT S Δ b T) :
      WT S Δ (o a b) T
  | rem {Δ o a b T} (ho : RemOp o) (hT : T = .IntegerType ∨ ∃ s w, T = .BVType s w)
      (ha : WT S Δ a T) (hb : WT S Δ b T) : WT S Δ (o a b) T
  | neg {Δ a T} (hT : NumTy T) (ha : WT S Δ a T) : WT S Δ (.UMinus a) T
  | ord {Δ o a b T} (ho : OrdOp o) (hT : NumTy T) (ha : WT S Δ a T) (hb : WT S Δ b T) :
      WT S Δ (o a b) .BooleanType
  | bitwise {Δ o a b s w} (ho : BitwiseOp o) (ha : WT S Δ a (.BVType s w))
      (hb : WT S Δ b (.BVType s w)) : WT S Δ (o a b) (.BVType s w)
  | bvnot {Δ a s w} (ha : WT S Δ a (.BVType s w)) : WT S Δ (.BVNot a) (.BVType s w)
  | widen {Δ a s w v} (ha : WT S Δ a (.BVType s w)) (hw : 0 < w) (hv : w < v) :
      WT S Δ (.BVWideningCast a v) (.BVType s v)
  | narrow {Δ a s w v} (ha : WT S Δ a (.BVType s w)) (hv : 0 < v) (hw : v < w) :
      WT S Δ (.BVNarrowingCast a v) (.BVType s v)
  | toSigned {Δ a w} (ha : WT S Δ a (.BVType false w)) :
      WT S Δ (.BVUnsignedToSigned a) (.BVType true w)
  | toUnsigned {Δ a w} (ha : WT S Δ a (.BVType true w)) :
      WT S Δ (.BVSignedToUnsigned a) (.BVType false w)
  | toInt {Δ a s w} (ha : WT S Δ a (.BVType s w)) : WT S Δ (.BVToInt a) .IntegerType
  | ofInt {Δ a s w} (ha : WT S Δ a .IntegerType) (hw : 0 < w) :
      WT S Δ (.IntToBV w s a) (.BVType s w)
  | not {Δ a} (ha : WT S Δ a .BooleanType) : WT S Δ (.Not a) .BooleanType
  | and {Δ es} (h : ∀ e ∈ es, WT S Δ e .BooleanType) : WT S Δ (.And es) .BooleanType
  | or {Δ es} (h : ∀ e ∈ es, WT S Δ e .BooleanType) : WT S Δ (.Or es) .BooleanType
  | implies {Δ a b} (ha : WT S Δ a .BooleanType) (hb : WT S Δ b .BooleanType) :
      WT S Δ (.Implies a b) .BooleanType
  | ite {Δ c a b T} (gapError : a ≠ .Error ∧ b ≠ .Error) (hc : WT S Δ c .BooleanType)
      (ha : WT S Δ a T) (hb : WT S Δ b T) : WT S Δ (.IfExpr c a b) T
  | assume {Δ p a T} (hp : WT S Δ p .BooleanType) (ha : WT S Δ a T) : WT S Δ (.Assume p a) T
  | tuple {Δ es Ts} (hl : es.length = Ts.length)
      (h : ∀ (i : Nat) (hi : i < es.length), WT S Δ es[i] (Ts[i]'(hl ▸ hi))) :
      WT S Δ (.Tuple es) (.TupleType Ts)

/-- The variables are lowered at the kinds of their types. -/
def CtxAt (S : LSig) (Δ : Id → Option Ty) (Γ : Id → Option (Expr × LK)) : Prop :=
  ∀ x T, Δ x = some T → ∃ e' k, Γ x = some (e', k) ∧ S.kindAt T = some k

/-- `lower`, with enough fuel, gives `e` something of the kind `k`, however the variables of the types
of `Δ` are lowered. -/
def Lw (S : LSig) (lc : List Param → Expr → Option Id) (Δ : Id → Option Ty) (e : Expr) (k : LK) : Prop :=
  ∃ N, ∀ Γ, CtxAt S Δ Γ → ∀ n, N ≤ n → ∃ e', lower S lc n Γ e = some (e', k)

theorem Lw.step {S : LSig} {lc : List Param → Expr → Option Id} {Δ : Id → Option Ty} {e : Expr}
    {k : LK} (N : Nat) (h : ∀ Γ, CtxAt S Δ Γ → ∀ m, N ≤ m → ∃ e',
      bitsOf (shaped Γ e (lowerStep S lc (lower S lc m) Γ e)) = some (e', k)) : Lw S lc Δ e k :=
  ⟨N + 1, fun Γ hΓ n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact h Γ hΓ m (by omega)⟩

theorem bitsOf_self {e : Expr} {k : LK} (h : ∀ w, k ≠ .bv true w) :
    bitsOf (some (e, k)) = some (e, k) := by
  unfold bitsOf
  split
  · next h' => cases h'; exact absurd rfl (h _)
  · rfl

section
variable {S : LSig} {lc : List Param → Expr → Option Id} {Δ : Id → Option Ty}
  {Γ : Id → Option (Expr × LK)}

theorem Lw.leaf {e e' : Expr} {k : LK}
    (h : ∀ Γ m, bitsOf (shaped Γ e (lowerStep S lc (lower S lc m) Γ e)) = some (e', k)) :
    Lw S lc Δ e k := .step 0 fun Γ _ m _ => ⟨e', h Γ m⟩

theorem Lw.un {e a : Expr} {ka k : LK} (ha : Lw S lc Δ a ka)
    (h : ∀ Γ m a', lower S lc m Γ a = some (a', ka) → ∃ e',
      bitsOf (shaped Γ e (lowerStep S lc (lower S lc m) Γ e)) = some (e', k)) : Lw S lc Δ e k := by
  obtain ⟨N, ha⟩ := ha
  exact .step N fun Γ hΓ m hm => let ⟨a', ha⟩ := ha Γ hΓ m hm; h Γ m a' ha

theorem Lw.bin {e a b : Expr} {ka kb k : LK} (ha : Lw S lc Δ a ka) (hb : Lw S lc Δ b kb)
    (h : ∀ Γ m a' b', lower S lc m Γ a = some (a', ka) → lower S lc m Γ b = some (b', kb) → ∃ e',
      bitsOf (shaped Γ e (lowerStep S lc (lower S lc m) Γ e)) = some (e', k)) : Lw S lc Δ e k := by
  obtain ⟨N, ha⟩ := ha
  obtain ⟨M, hb⟩ := hb
  exact .step (N + M) fun Γ hΓ m hm =>
    let ⟨a', ha⟩ := ha Γ hΓ m (by omega); let ⟨b', hb⟩ := hb Γ hΓ m (by omega)
    h Γ m a' b' ha hb

theorem Lw.ter {e a b c : Expr} {ka kb kc k : LK} (ha : Lw S lc Δ a ka) (hb : Lw S lc Δ b kb)
    (hc : Lw S lc Δ c kc)
    (h : ∀ Γ m a' b' c', lower S lc m Γ a = some (a', ka) → lower S lc m Γ b = some (b', kb) →
      lower S lc m Γ c = some (c', kc) → ∃ e',
      bitsOf (shaped Γ e (lowerStep S lc (lower S lc m) Γ e)) = some (e', k)) : Lw S lc Δ e k := by
  obtain ⟨N, ha⟩ := ha
  obtain ⟨M, hb⟩ := hb
  obtain ⟨L, hc⟩ := hc
  exact .step (N + M + L) fun Γ hΓ m hm =>
    let ⟨a', ha⟩ := ha Γ hΓ m (by omega); let ⟨b', hb⟩ := hb Γ hΓ m (by omega)
    let ⟨c', hc⟩ := hc Γ hΓ m (by omega); h Γ m a' b' c' ha hb hc

/-- The kind of the bit-vectors of the signedness `s` and of the width `w`. -/
def bvK (s : Bool) (w : Int) : LK := if s then .sbv w else .bv false w

theorem kindAt_bv (s : Bool) (w : Int) : S.kindAt (.BVType s w) = some (bvK s w) := by
  cases s <;> rfl

/-- What an operation on primitive values gives a value of the kind `bvK s w` from is its bits, or
its signed view. -/
theorem atK_bvK {a' : Expr} {s : Bool} {w : Int} {k : LK} (hk : k = .prim ∨ k = .any) :
    ∃ e', atK (some (a', bvK s w)) k = some e' := by
  rcases hk with rfl | rfl <;> cases s <;> simp [bvK, atK, Sub]

theorem opK_cases (S : LSig) : opK S = .prim ∨ opK S = .any := by
  unfold opK; split <;> simp

theorem signedPrim_bvK (a' : Expr) (s : Bool) (w : Int) :
    ∃ r, signedPrim (some (a', bvK s w)) = r ∧ (s = true → r = some a') := by
  refine ⟨_, rfl, fun h => ?_⟩
  subst h; simp [signedPrim, bvK, atK, Sub]

/-- What an operation gives as a primitive value, at the kind of the bit-vectors of its operand. -/
theorem bitsOf_shaped_bv (e' e : Expr) (s : Bool) (w : Int) (h : s = true → ∃ a, e' = .BVUnsignedToSigned a) :
    ∃ e'', bitsOf (shaped Γ e (some (e', .bv s w))) = some (e'', bvK s w) := by
  cases s with
  | false => exact ⟨e', bitsOf_self (by simp)⟩
  | true => obtain ⟨a, rfl⟩ := h rfl; exact ⟨a, rfl⟩

/-- An operation that gives a kind that isn't that of any primitive value, nor a signed view. -/
theorem out_self (e' e : Expr) {k : LK} (hk : k ≠ .prim) (h : ∀ w, k ≠ .bv true w) :
    bitsOf (shaped Γ e (some (e', k))) = some (e', k) := by
  have : shaped Γ e (some (e', k)) = some (e', k) := by
    unfold shaped; split
    · next h' => cases h'; exact absurd rfl hk
    · rfl
  rw [this, bitsOf_self h]

/-- An operation whose Boolean value is given as a primitive one. -/
theorem out_bool (e' : Expr) {e : Expr} (h : shapeK Γ e = some .bool) :
    bitsOf (shaped Γ e (some (e', .prim))) = some (e', .bool) := by
  simp [shaped, h, bitsOf]

theorem bvK_ne (s : Bool) (w : Int) : bvK s w ≠ .prim ∧ ∀ w', bvK s w ≠ .bv true w' := by
  cases s <;> simp [bvK]

theorem atK_opK {a' : Expr} {T : Ty} (hT : NumTy T) {k : LK} (hk : S.kindAt T = some k) :
    ∃ e', atK (some (a', k)) (opK S) = some e' := by
  cases hT with
  | int => cases hk; rcases opK_cases S with h | h <;> simp [h, atK, Sub]
  | real => cases hk; rcases opK_cases S with h | h <;> simp [h, atK, Sub]
  | bv s w => rw [kindAt_bv] at hk; cases hk; exact atK_bvK (opK_cases S)

/-- Two bit-vectors are neither integers nor real numbers. -/
theorem not_bin2_bv {s : Bool} {w : Int} {a' b' : Expr} (o : Expr → Expr → Expr) :
    bin2 (some (a', bvK s w)) (some (b', bvK s w)) .int .int o .int = none ∧
    bin2 (some (a', bvK s w)) (some (b', bvK s w)) .real .real o .real = none ∧
    notIntReal (some (a', bvK s w)) = true := by
  cases s <;> simp [bvK, bin2, atK, Sub, notIntReal]

theorem lowers_bvDiv {s : Bool} {w : Int} {a' b' : Expr} (e : Expr) (o : Expr → Expr → Expr) :
    ∃ e', bitsOf (shaped Γ e (opBvK (some (a', bvK s w)) (none, none)
      (match signedPrim (some (a', bvK s w)) with
      | some a0 => (atK (some (b', bvK s w)) (opK S)).map fun b' =>
        (.BVUnsignedToSigned (.BVSignedToUnsigned (o (.BVUnsignedToSigned a0) b')), .prim)
      | none => bin2 (some (a', bvK s w)) (some (b', bvK s w)) (opK S) (opK S) o .prim))) =
      some (e', bvK s w) := by
  obtain ⟨a1, ha1⟩ := atK_bvK (a' := a') (s := s) (w := w) (opK_cases S)
  obtain ⟨b1, hb1⟩ := atK_bvK (a' := b') (s := s) (w := w) (opK_cases S)
  obtain ⟨r, hr, hs⟩ := signedPrim_bvK a' s w
  rw [hr, hb1]
  have ho : ∀ x, opBvK (some (a', bvK s w)) (none, none) (some (x, .prim)) = some (x, .bv s w) := by
    intro x; cases s <;> rfl
  cases r with
  | some a0 => simp only [Option.map_some, ho]; exact bitsOf_shaped_bv _ _ _ _ fun _ => ⟨_, rfl⟩
  | none =>
    simp only [bin2, ha1, hb1, Option.bind_eq_bind, Option.bind_some, Option.pure_def, ho]
    exact bitsOf_shaped_bv _ _ _ _ fun h => by cases hs h

theorem lowers_arith {o : Expr → Expr → Expr} (ho : ArithOp o) {T : Ty} (hT : NumTy T) {a b : Expr}
    {k : LK} (hk : S.kindAt T = some k) (ha : Lw S lc Δ a k) (hb : Lw S lc Δ b k) :
    Lw S lc Δ (o a b) k := by
  refine ha.bin hb fun Γ m a' b' ha hb => ?_
  cases hT with
  | int => cases hk; cases ho <;> simp [lowerStep, ha, hb, bin2, atK, Sub, shaped, bitsOf]
  | real => cases hk; cases ho <;> simp [lowerStep, ha, hb, bin2, atK, Sub, shaped, bitsOf]
  | bv s w =>
    rw [kindAt_bv] at hk; cases hk
    cases ho
    case division =>
      have h := lowers_bvDiv (S := S) (Γ := Γ) (s := s) (w := w) (a' := a') (b' := b')
        (.Division a b) .Division
      obtain ⟨h1, h2, h3⟩ := not_bin2_bv (s := s) (w := w) (a' := a') (b' := b') .Division
      obtain ⟨-, -, h4⟩ := not_bin2_bv (s := s) (w := w) (a' := b') (b' := b') .Division
      simp only [lowerStep, ha, hb, h1, h2, h3, h4, Bool.and_self, ite_true]
      exact h
    all_goals cases s <;>
      simp [lowerStep, ha, hb, bin2, atK, Sub, shaped, bitsOf, bvK, notIntReal, lowerBvBin, asSbv]

theorem lowers_rem {o : Expr → Expr → Expr} (ho : RemOp o) {T : Ty}
    (hT : T = .IntegerType ∨ ∃ s w, T = .BVType s w) {a b : Expr}
    {k : LK} (hk : S.kindAt T = some k) (ha : Lw S lc Δ a k) (hb : Lw S lc Δ b k) :
    Lw S lc Δ (o a b) k := by
  refine ha.bin hb fun Γ m a' b' ha hb => ?_
  rcases hT with rfl | ⟨s, w, rfl⟩
  · cases hk; cases ho <;> simp [lowerStep, ha, hb, bin2, atK, Sub, shaped, bitsOf]
  · rw [kindAt_bv] at hk; cases hk
    have h := lowers_bvDiv (S := S) (Γ := Γ) (s := s) (w := w) (a' := a') (b' := b') (o a b) o
    obtain ⟨h1, -, h3⟩ := not_bin2_bv (s := s) (w := w) (a' := a') (b' := b') o
    obtain ⟨-, -, h4⟩ := not_bin2_bv (s := s) (w := w) (a' := b') (b' := b') o
    cases ho <;>
      (simp only [lowerStep, ha, hb, h1, h3, h4, Bool.and_self, ite_true]; exact h)

theorem lowers_neg {T : Ty} (hT : NumTy T) {a : Expr} {k : LK} (hk : S.kindAt T = some k)
    (ha : Lw S lc Δ a k) : Lw S lc Δ (.UMinus a) k := by
  refine ha.un fun Γ m a' ha => ?_
  cases hT with
  | int => cases hk; simp [lowerStep, ha, shaped, bitsOf]
  | real => cases hk; simp [lowerStep, ha, shaped, bitsOf]
  | bv s w => rw [kindAt_bv] at hk; cases hk; cases s <;> simp [lowerStep, ha, bvK, shaped, bitsOf]

theorem lowers_ord {o : Expr → Expr → Expr} (ho : OrdOp o) {T : Ty} (hT : NumTy T) {a b : Expr}
    {k : LK} (hk : S.kindAt T = some k) (ha : Lw S lc Δ a k) (hb : Lw S lc Δ b k) :
    Lw S lc Δ (o a b) .bool := by
  refine ha.bin hb fun Γ m a' b' ha hb => ?_
  obtain ⟨a1, ha1⟩ := atK_opK (S := S) (a' := a') hT hk
  obtain ⟨b1, hb1⟩ := atK_opK (S := S) (a' := b') hT hk
  cases ho <;> exact ⟨_, by
    simp only [lowerStep, ha, hb, bin2, ha1, hb1, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def]
    exact out_bool _ rfl⟩

theorem lowers_bitwise {o : Expr → Expr → Expr} (ho : BitwiseOp o) {a b : Expr} {s : Bool} {w : Int}
    (ha : Lw S lc Δ a (bvK s w)) (hb : Lw S lc Δ b (bvK s w)) : Lw S lc Δ (o a b) (bvK s w) := by
  refine ha.bin hb fun Γ m a' b' ha hb => ?_
  cases ho <;> cases s <;>
    simp [lowerStep, ha, hb, shaped, bitsOf, bvK, lowerBvBin, asSbv]

theorem lowers_widen {a : Expr} {s : Bool} {w v : Int} (hv : 0 < v) (ha : Lw S lc Δ a (bvK s w)) :
    Lw S lc Δ (.BVWideningCast a v) (bvK s v) := by
  refine ha.un fun Γ m a' ha => ?_
  cases s <;> simp [lowerStep, ha, bvK, hv, shaped, bitsOf, opBvK, signedPrim, atK, Sub]

theorem lowers_narrow {a : Expr} {s : Bool} {w v : Int} (hv : 0 < v) (hw : v ≤ w)
    (ha : Lw S lc Δ a (bvK s w)) : Lw S lc Δ (.BVNarrowingCast a v) (bvK s v) := by
  refine ha.un fun Γ m a' ha => ?_
  cases s <;> simp [lowerStep, ha, bvK, hv, hw, shaped, bitsOf]

/-- The lowerings of lists of Booleans. -/
theorem lowers_all {es : List Expr} (h : ∀ e ∈ es, Lw S lc Δ e .bool) :
    ∃ N, ∀ Γ, CtxAt S Δ Γ → ∀ m, N ≤ m → ∃ es', anyAll (lower S lc m Γ) es = some es' := by
  induction es with
  | nil => exact ⟨0, fun _ _ _ _ => ⟨[], rfl⟩⟩
  | cons e es ih =>
    obtain ⟨N, hN⟩ := h e (by simp)
    obtain ⟨M, hM⟩ := ih fun e he => h e (by simp [he])
    refine ⟨N + M, fun Γ hΓ m hm => ?_⟩
    obtain ⟨e', he⟩ := hN Γ hΓ m (by omega)
    obtain ⟨es', hes⟩ := hM Γ hΓ m (by omega)
    exact ⟨e' :: es', by simp [anyAll, he, hes, atK, Sub]⟩

/-- The lowerings of the components of a tuple. -/
theorem lowers_tuple : ∀ {es : List Expr} {ks : List LK} (_ : es.length = ks.length),
    (∀ (i : Nat) (h : i < es.length) (h' : i < ks.length), Lw S lc Δ es[i] ks[i]) →
    ∃ N, ∀ Γ, CtxAt S Δ Γ → ∀ m, N ≤ m → ∃ es', lowerTuple (lower S lc m Γ) es = some (es', ks)
  | [], [], _, _ => ⟨0, fun _ _ _ _ => ⟨[], rfl⟩⟩
  | e :: es, k :: ks, hl, h => by
    obtain ⟨N, hN⟩ := h 0 (by simp) (by simp)
    obtain ⟨M, hM⟩ := lowers_tuple (es := es) (ks := ks) (by simpa using hl)
      fun i h1 h2 => h (i + 1) (by simpa using h1) (by simpa using h2)
    refine ⟨N + M, fun Γ hΓ m hm => ?_⟩
    obtain ⟨e', he⟩ := hN Γ hΓ m (by omega)
    obtain ⟨es', hes⟩ := hM Γ hΓ m (by omega)
    simp only [List.getElem_cons_zero] at he
    exact ⟨e' :: es', by simp [lowerTuple, he, hes]⟩

/-- The kinds that the lowering gives types. -/
def TyK (k : LK) : Prop := k ≠ .prim ∧ k ≠ .any ∧ ∀ w, k ≠ .bv true w

theorem kindOfTy_tyK : ∀ {T : Ty} {k : LK}, kindOfTy S T = some k → TyK k
  | .RefinementType _ U _, _, h => kindOfTy_tyK (T := U) (by simpa only [kindOfTy] using h)
  | .BVType s w, _, h => by cases s <;> (simp [kindOfTy] at h; subst h; simp [TyK])
  | .IntegerType, _, h | .BooleanType, _, h | .RealType, _, h | .StringType, _, h | .CharType, _, h
  | .UnitType, _, h | .FPType _ _, _, h | .RoundingModeType, _, h | .ADTType _ _, _, h => by
    simp [kindOfTy] at h; subst h; simp [TyK]
  | .TypeParameter _, _, h | .TupleType _, _, h | .SetType _, _, h | .MapType _ _, _, h
  | .FunctionType _ _, _, h | .PiType _ _, _, h | .SigmaType _ _, _, h => by
    simp only [kindOfTy, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    first
      | (obtain ⟨_, _, rfl⟩ := h; simp [TyK])
      | (obtain ⟨_, _, _, _, rfl⟩ := h; simp [TyK])
  | .PropType, _, h | .BagType _, _, h => by simp [kindOfTy] at h

theorem kindsOfTys_get : ∀ {Ts : List Ty} {ks : List LK}, kindsOfTys S (instTys S.tenv Ts) = some ks →
    ks.length = Ts.length ∧ ∀ (i : Nat) (h : i < Ts.length) (h' : i < ks.length),
      S.kindAt Ts[i] = some ks[i]
  | [], ks, h => by simp [instTys, kindsOfTys] at h; subst h; simp
  | T :: Ts, ks, h => by
    simp only [instTys, kindsOfTys, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨k, hk, ks, hks, rfl⟩ := h
    obtain ⟨hl, hi⟩ := kindsOfTys_get hks
    refine ⟨by simp [hl], fun i h h' => ?_⟩
    cases i with
    | zero => exact hk
    | succ i => exact hi i (by simpa using h) (by simpa using h')

theorem ctxAt_bind (hΓ : CtxAt S Δ Γ) {x : Id} {T : Ty} {e' : Expr} {k : LK}
    (hk : S.kindAt T = some k) : CtxAt S (bindTy Δ x T) (bindCtx Γ x (some (e', k))) := by
  intro z U hU
  unfold bindTy at hU
  unfold bindCtx
  split at hU
  · cases hU; exact ⟨e', k, by simp_all, hk⟩
  · next hz => simpa [hz] using hΓ z U hU

theorem asSbv_none {e : Expr} {k : LK} (hk : TyK k) (h : ∀ w, k ≠ .sbv w) : asSbv (e, k) = none := by
  unfold asSbv
  split
  · next h' => cases h'; exact absurd rfl (h _)
  · next h' => cases h'; exact absurd rfl (hk.2.2 _)
  · rfl

theorem joinK_self (k : LK) : joinK k k = some k := by simp [joinK, sub_refl]

/-- A conditional whose branches are of one kind. -/
theorem lowerIte_same {rec : Expr → Option (Expr × LK)} {c' a b a' b' : Expr} {k : LK} (hk : TyK k)
    (hne : a ≠ .Error ∧ b ≠ .Error) (ha : rec a = some (a', k)) (hb : rec b = some (b', k)) :
    ∃ e', lowerIte rec c' a b = some (e', k) := by
  unfold lowerIte
  split
  · exact absurd rfl hne.1
  · exact absurd rfl hne.2
  · by_cases hs : ∃ w, k = .sbv w
    · obtain ⟨w, rfl⟩ := hs; simp [ha, hb, asSbv]
    · have h : ∀ e, asSbv (e, k) = none := fun e => asSbv_none hk fun w h => hs ⟨w, h⟩
      simp [ha, hb, h, joinK_self]

/-- Whether the lowering negates `e` as `lowerNot` does any other proposition. -/
def plainNot : Expr → Bool
  | .LessThan _ _ | .GreaterThan _ _ | .LessEquals _ _ | .GreaterEquals _ _ | .And _
  | .Implies _ _ => false
  | _ => true

/-- `lower` gives `e` something of the kind of the type `T`, and its negation too where it is a
Boolean. -/
def Acc (S : LSig) (lc : List Param → Expr → Option Id) (Δ : Id → Option Ty) (e : Expr) (T : Ty) :
    Prop :=
  ∀ k, S.kindAt T = some k → Lw S lc Δ e k ∧ (k = .bool → Lw S lc Δ (.Not e) .bool)

theorem Acc.of {e : Expr} {T : Ty} (hp : plainNot e = true)
    (h : ∀ k, S.kindAt T = some k → Lw S lc Δ e k) : Acc S lc Δ e T := fun k hk =>
  ⟨h k hk, by
    rintro rfl
    exact (h _ hk).un fun Γ m a' ha => ⟨.Not a', by
      have hn : lowerNot (lower S lc m Γ) (opK S) e = un1 (lower S lc m Γ e) .any .Not .prim := by
        cases e <;> first | rfl | cases hp
      simp only [lowerStep, hn, ha, un1, atK, Sub]
      exact out_bool _ rfl⟩⟩

/-- The negations of the operands of a conjunction. -/
theorem lowers_negAll {es : List Expr} (h : ∀ e ∈ es, Lw S lc Δ (.Not e) .bool) :
    ∃ N, ∀ Γ, CtxAt S Δ Γ → ∀ m, N ≤ m → ∃ es', negAll (lower S lc m Γ) es = some es' := by
  induction es with
  | nil => exact ⟨0, fun _ _ _ _ => ⟨[], rfl⟩⟩
  | cons e es ih =>
    obtain ⟨N, hN⟩ := h e (by simp)
    obtain ⟨M, hM⟩ := ih fun e he => h e (by simp [he])
    refine ⟨N + M, fun Γ hΓ m hm => ?_⟩
    obtain ⟨e', he⟩ := hN Γ hΓ m (by omega)
    obtain ⟨es', hes⟩ := hM Γ hΓ m (by omega)
    exact ⟨e' :: es', by simp [negAll, he, hes, atK, Sub]⟩

end

/-- **The lowering accepts every well-typed expression**: where the variables are lowered at the
kinds of their types, `lower` gives an expression of the type `T` something of the kind of `T`. -/
theorem lower_accepts {S : LSig} {lc : List Param → Expr → Option Id} {Δ : Id → Option Ty} {e : Expr}
    {T : Ty} (h : WT S Δ e T) : Acc S lc Δ e T := by
  induction h with
  | conv he hT ih => intro k hk; exact ih k (hT ▸ hk)
  | var h =>
    refine .of rfl fun k hk => ?_
    refine .step 0 fun Γ hΓ m _ => ?_
    obtain ⟨e', k', he, hk'⟩ := hΓ _ _ h
    cases hk.symm.trans hk'
    have := kindOfTy_tyK hk
    exact ⟨e', by simp only [lowerStep, he]; exact out_self _ _ this.1 this.2.2⟩
  | letE hp hUn _ _ iha ihb =>
    refine .of rfl fun k hk => ?_
    have ht := kindOfTy_tyK hk
    obtain ⟨ka, hka⟩ := Option.isSome_iff_exists.mp hUn
    obtain ⟨N, ha⟩ := (iha _ hka).1
    obtain ⟨M, hb⟩ := (ihb _ hk).1
    refine .step (N + M) fun Γ hΓ m hm => ?_
    obtain ⟨a', ha⟩ := ha Γ hΓ m (by omega)
    obtain ⟨b', hb⟩ := hb _ (ctxAt_bind hΓ (e' := a') hka) m (by omega)
    refine ⟨b', ?_⟩
    simp only [lowerStep, hp, ha, hb, Bool.false_and, Bool.false_eq_true, ite_false,
      Option.bind_eq_bind, Option.bind_some, HOrElse.hOrElse, OrElse.orElse, Option.orElse]
    exact out_self _ _ ht.1 ht.2.2
  | int | bool | real | unit => refine .of rfl fun k hk => ?_; cases hk; exact .leaf fun _ _ => rfl
  | char h0 h => refine .of rfl fun k hk => ?_; cases hk; exact .leaf fun _ _ => by simp [lowerStep, h0, h, shaped, bitsOf]; rfl
  | @str _ cs h =>
    refine .of rfl fun k hk => ?_; cases hk
    have : (cs.all fun c => decide (0 ≤ c ∧ c < 196608)) = true :=
      List.all_eq_true.mpr fun c hc => decide_eq_true (h c hc)
    exact .leaf (e' := .StringLiteral cs) fun _ _ => by simp only [lowerStep, this, ite_true]; rfl
  | @bv _ s w x h =>
    refine .of rfl fun k hk => ?_; rw [kindAt_bv] at hk; cases hk
    cases s <;> exact .leaf fun _ _ => by simp [lowerStep, h, shaped, bitsOf, bvK]; rfl
  | concat _ _ iha ihb =>
    refine .of rfl fun k hk => ?_; cases hk
    exact (iha _ rfl).1.bin (ihb _ rfl).1 fun _ _ _ _ ha hb => by
      simp [lowerStep, ha, hb, bin2, atK, Sub, shaped, bitsOf]
  | substr _ _ _ iha ihb ihc =>
    refine .of rfl fun k hk => ?_; cases hk
    exact (iha _ rfl).1.ter (ihb _ rfl).1 (ihc _ rfl).1 fun _ _ _ _ _ ha hb hc => by
      simp [lowerStep, ha, hb, hc, substrAt, atK, Sub, shaped, bitsOf]
  | strlen _ iha =>
    refine .of rfl fun k hk => ?_; cases hk
    exact (iha _ rfl).1.un fun _ _ _ ha => by simp [lowerStep, ha, un1, atK, Sub, shaped, bitsOf]
  | arith ho hT _ _ iha ihb =>
    refine .of (by cases ho <;> rfl) fun k hk => ?_; exact lowers_arith ho hT hk (iha _ hk).1 (ihb _ hk).1
  | rem ho hT _ _ iha ihb =>
    refine .of (by cases ho <;> rfl) fun k hk => ?_; exact lowers_rem ho hT hk (iha _ hk).1 (ihb _ hk).1
  | neg hT _ iha => refine .of rfl fun k hk => ?_; exact lowers_neg hT hk (iha _ hk).1
  | @ord _ _ _ _ T ho hT _ _ iha ihb =>
    intro k hk; cases hk
    obtain ⟨k, hk⟩ : ∃ k, S.kindAt T = some k := by
      cases hT with
      | int | real => exact ⟨_, rfl⟩
      | bv s w => exact ⟨_, kindAt_bv s w⟩
    refine ⟨lowers_ord ho hT hk (iha _ hk).1 (ihb _ hk).1, fun _ => ?_⟩
    refine (iha _ hk).1.bin (ihb _ hk).1 fun Γ m a' b' ha hb => ?_
    obtain ⟨a1, ha1⟩ := atK_opK (S := S) (a' := a') hT hk
    obtain ⟨b1, hb1⟩ := atK_opK (S := S) (a' := b') hT hk
    cases ho <;> exact ⟨_, by
      simp only [lowerStep, lowerNot, ha, hb, bin2, ha1, hb1, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def]
      exact out_bool _ rfl⟩
  | bitwise ho _ _ iha ihb =>
    refine .of (by cases ho <;> rfl) fun k hk => ?_; rw [kindAt_bv] at hk; cases hk
    exact lowers_bitwise ho (iha _ (kindAt_bv _ _)).1 (ihb _ (kindAt_bv _ _)).1
  | @bvnot _ _ s w _ iha =>
    refine .of rfl fun k hk => ?_; rw [kindAt_bv] at hk; cases hk
    exact (iha _ (kindAt_bv _ _)).1.un fun _ _ _ ha => by
      cases s <;> simp [lowerStep, ha, bvK, shaped, bitsOf]
  | widen _ hw hv iha =>
    refine .of rfl fun k hk => ?_; rw [kindAt_bv] at hk; cases hk
    exact lowers_widen (by omega) (iha _ (kindAt_bv _ _)).1
  | narrow _ hw hv iha =>
    refine .of rfl fun k hk => ?_; rw [kindAt_bv] at hk; cases hk
    exact lowers_narrow hw (by omega) (iha _ (kindAt_bv _ _)).1
  | toSigned _ iha =>
    refine .of rfl fun k hk => ?_; cases hk
    exact (iha _ rfl).1.un fun _ _ _ ha => by
      simp [lowerStep, ha, shaped, bitsOf]
  | toUnsigned _ iha =>
    refine .of rfl fun k hk => ?_; cases hk
    exact (iha _ rfl).1.un fun _ _ _ ha => by
      simp [lowerStep, ha, shaped, bitsOf, opBvK, atK, Sub]
  | @toInt _ _ s w _ iha =>
    refine .of rfl fun k hk => ?_; cases hk
    exact (iha _ (kindAt_bv _ _)).1.un fun _ _ _ ha => by
      cases s <;> simp [lowerStep, ha, un1, atK, Sub, bvK, shaped, bitsOf]
  | @ofInt _ _ s w _ hw iha =>
    refine .of rfl fun k hk => ?_; rw [kindAt_bv] at hk; cases hk
    exact (iha _ rfl).1.un fun _ _ _ ha => by
      cases s <;> simp [lowerStep, ha, un1, atK, Sub, bvK, shaped, bitsOf, shapeK, bvShape, hw]
  | not _ iha => refine .of rfl fun k hk => ?_; cases hk; exact (iha _ rfl).2 rfl
  | and _ ih =>
    intro k hk; cases hk
    obtain ⟨N, h⟩ := lowers_all fun e he => (ih e he _ rfl).1
    obtain ⟨M, h'⟩ := lowers_negAll fun e he => (ih e he _ rfl).2 rfl
    refine ⟨.step N fun Γ hΓ m hm => ?_, fun _ => .step M fun Γ hΓ m hm => ?_⟩
    · obtain ⟨es', h⟩ := h Γ hΓ m hm
      exact ⟨.And es', by simp [lowerStep, h, shaped, bitsOf, shapeK]⟩
    · obtain ⟨es', h⟩ := h' Γ hΓ m hm
      exact ⟨.Or es', by simp [lowerStep, lowerNot, h, shaped, bitsOf, shapeK]⟩
  | or _ ih =>
    refine .of rfl fun k hk => ?_; cases hk
    obtain ⟨N, h⟩ := lowers_all fun e he => (ih e he _ rfl).1
    refine .step N fun Γ hΓ m hm => ?_
    obtain ⟨es', h⟩ := h Γ hΓ m hm
    exact ⟨.Or es', by simp [lowerStep, h, shaped, bitsOf, shapeK]⟩
  | implies _ _ iha ihb =>
    intro k hk; cases hk
    refine ⟨(iha _ rfl).1.bin (ihb _ rfl).1 fun _ _ _ _ ha hb => ?_,
      fun _ => (iha _ rfl).1.bin ((ihb _ rfl).2 rfl) fun _ _ _ _ ha hb => ?_⟩
    · simp [lowerStep, ha, hb, bin2, atK, Sub, shaped, bitsOf, shapeK]
    · simp [lowerStep, lowerNot, ha, hb, bin2, atK, Sub, shaped, bitsOf, shapeK]
  | ite hne _ _ _ ihc iha ihb =>
    refine .of rfl fun k hk => ?_
    have ht := kindOfTy_tyK hk
    exact (ihc _ rfl).1.ter (iha _ hk).1 (ihb _ hk).1 fun Γ m c' a' b' hc ha hb => by
      obtain ⟨e', h⟩ := lowerIte_same (c' := c') ht hne ha hb
      refine ⟨e', ?_⟩
      simp only [lowerStep, hc, atK, Sub, Option.bind_eq_bind, Option.bind_some, ite_true, h]
      exact out_self _ _ ht.1 ht.2.2
  | assume _ _ ihp iha =>
    refine .of rfl fun k hk => ?_
    have ht := kindOfTy_tyK hk
    exact (ihp _ rfl).1.bin (iha _ hk).1 fun Γ _ p' a' hp ha => by
      refine ⟨.Assume p' a', ?_⟩
      simp only [lowerStep, hp, ha, atK, Sub, Option.bind_eq_bind, Option.bind_some, ite_true,
        Option.pure_def]
      exact out_self _ _ ht.1 ht.2.2
  | @tuple Δ es Ts hl _ ih =>
    refine .of rfl fun k hk => ?_
    have hk0 := hk
    simp only [LSig.kindAt, instTy, kindOfTy, Option.map_eq_some_iff] at hk0
    obtain ⟨ks, hks, rfl⟩ := hk0
    obtain ⟨hl', hi⟩ := kindsOfTys_get hks
    obtain ⟨N, h⟩ := lowers_tuple (S := S) (lc := lc) (Δ := Δ) (es := es) (ks := ks) (by omega)
      fun i h1 h2 => (ih i h1 _ (hi i (by omega) h2)).1
    refine .step N fun Γ hΓ m hm => ?_
    obtain ⟨es', h⟩ := h Γ hΓ m hm
    exact ⟨.Tuple es', by simp [lowerStep, h, shaped, bitsOf]⟩

end Inox.Lowered
