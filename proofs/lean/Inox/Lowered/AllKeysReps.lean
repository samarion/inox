/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.QuotientReps
public import Inox.Quotient.ValueEq
public import Inox.Quotient.LoweringX
public import Inox.CountsSame
import all Inox.Semantics

@[expose] public section

/-!
# All-types map keys for lowered quotient representatives

The 19th batch generalized the quotient core (`Inox.Quotient.ValueEq`, `Inox.Quotient.Lowering`,
`Inox.Quotient.LoweringX`) so that:
- `Shape.map kt k w` carries the **real** key type `kt` (no `infKey` or `finShape` restriction),
- `HasS.map` accepts arbitrary key types via `CountIs`, `KeysCount`, and `KeyTyped`,
- `Lows` and `lows_xeq` relate map key types by **any** count-preserving relation `RK`
  (`KeysKept Ps P RK`), including `FreeKeys` and `CountsSame.CountBisim` (renamed, monomorphized,
  and recursive datatypes — finite or infinite).

`Inox.Lowered.QuotientReps` still restricts `repKind` to `A.any infKey && keyKindInf k`, drops
map key types to `Quotient.keyTy` (`.IntegerType` for ADTs), and fixes `RK := FreeKeys`. This
module wires the generalized 19th-batch API across **all** key types (finite scalars, `Bool`,
`Unit`, `Char`, `RoundingMode`, `BV`, `FP`, tuples, sets, maps, type parameters, and finite or
infinite ADTs in `E`) without duplicating the shape hierarchy.
-/

namespace Inox.Lowered

open Inox.Semantics
open Inox.Quotient (Shape HasS HasX XEq GLaws Lows LowQ AgreeX KeysKept
  CountIs KeysCount KeyTyped progKeyN keysCount_all keysKept_free keysKept_bisim
  leastX leastX_spec hasX_of_hasS_quot hasX_adt_unique choiceX_least xeq_iff_veq lows_xeq)

/-! ## All-types representation kinds and key-typed shapes -/

mutual
/-- Kinds of quotient representations whose equality the lowering keeps across **all** map key
types: drops `A.any infKey && keyKindInf k`, accepting every finite or infinite key type whose
stored type is known (`A.isSome`) and whose key and value kinds are in `repKindA E`. -/
def repKindA (E : Id → Bool) : LK → Bool
  | .int | .bool | .real | .str | .char | .unit | .rm | .wrap _ => true
  | .bv _ w | .sbv w => decide (0 < w)
  | .fp _ _ => true
  | .data s => E s
  | .tuple ks => repKindsA E ks
  | .mset _ e => repKindA E e
  | .mmap A _ k w => A.isSome && repKindA E k && repKindA E w
  | _ => false
/-- `repKindA` of each kind. -/
def repKindsA (E : Id → Bool) : List LK → Bool
  | [] => true
  | k :: ks => repKindA E k && repKindsA E ks
end

theorem repKindsA_all {E : Id → Bool} : ∀ ks : List LK, repKindsA E ks = ks.all (repKindA E)
  | [] => rfl
  | k :: ks => by rw [repKindsA, repKindsA_all ks]; rfl

theorem repKindA_tuple {E : Id → Bool} {ks : List LK} :
    repKindA E (.tuple ks) = ks.all (repKindA E) := repKindsA_all ks

mutual
/-- `repKindA` strictly generalizes `repKind`: every kind accepted by `repKind` (with `infKey`
keys) is accepted by `repKindA`. -/
theorem repKindA_of_repKind {E : Id → Bool} : ∀ {k : LK}, repKind E k = true → repKindA E k = true
  | .int, _ | .bool, _ | .real, _ | .str, _ | .char, _ | .wrap _, _ => rfl
  | .bv _ _, h | .sbv _, h => h
  | .data _, h => h
  | .tuple ks, h => repKindsA_of_repKinds (ks := ks) h
  | .mset _ e, h => repKindA_of_repKind (k := e) h
  | .mmap A _ k w, h => by
    simp only [repKind, Bool.and_eq_true] at h
    simp only [repKindA, Bool.and_eq_true]
    have hA : A.isSome = true := by
      cases A with
      | none => simp at h
      | some _ => rfl
    exact ⟨⟨hA, repKindA_of_repKind h.1.1⟩, repKindA_of_repKind h.1.2⟩
  | .unit, h | .rm, h | .fp _ _, h | .prim, h | .any, h | .code _, h
  | .fn _ _, h | .tupd _ _, h | .truth, h => by simp [repKind] at h
theorem repKindsA_of_repKinds {E : Id → Bool} : ∀ {ks : List LK},
    repKinds E ks = true → repKindsA E ks = true
  | [], _ => rfl
  | k :: ks, h => by
    simp only [repKinds, Bool.and_eq_true] at h
    simp only [repKindsA, repKindA_of_repKind h.1, repKindsA_of_repKinds h.2, Bool.and_self]
end

mutual
/-- Generalized shape of a kind using the 19th batch's key-typed `Shape.map kt k w`: carries the
real stored key type `A.getD .IntegerType` instead of collapsing datatype keys to `IntegerType`. -/
def kShapeA (σ : Id → Id) (D : Id → List Ty) : LK → Shape
  | .int => .base .int
  | .bool => .base .bool
  | .real => .base .real
  | .str => .base .str
  | .unit => .base .unit
  | .rm => .base .rm
  | .bv s w => .base (.bv s w)
  | .char => .base .char
  | .sbv w => .base (.bv true w)
  | .fp e s => .base (.fp e s)
  | .wrap w => .base (.generic w.1)
  | .data s => .adt (σ s) (D s)
  | .tuple ks => .tuple (kShapesA σ D ks)
  | .mset _ e => .set (kShapeA σ D e)
  | .mmap A _ k w => .map (A.getD .IntegerType) (kShapeA σ D k) (kShapeA σ D w)
  | _ => .base .none
/-- `kShapeA` of each kind. -/
def kShapesA (σ : Id → Id) (D : Id → List Ty) : List LK → List Shape
  | [] => []
  | k :: ks => kShapeA σ D k :: kShapesA σ D ks
end

/-- `BaseOk` generalized from `repKind` to `repKindA`. -/
def BaseOkA (T : Id → List Ty → Option (Id × List LK)) (E : Id → Bool) (D : Id → List Ty) : Prop :=
  ∀ c s tps ks, T c tps = some (s, ks) → E s = true → ks.all (repKindA E) = true ∧ D s = tps

/-- `QuotKinds` generalized from `repKind` to `repKindA`. -/
structure QuotKindsA (Ps : Program) (T : Id → List Ty → Option (Id × List LK)) (E : Id → Bool)
    (D : Id → List Ty) (σ : Id → Id) : Prop where
  eqOk : BaseOkA T E D
  sort : ∀ {c s : Id} {tps : List Ty} {ks : List LK}, T c tps = some (s, ks) →
    Inox.Quotient.ctorSort Ps c = some (σ s)
  one : ∀ {c f s : Id} {tps : List Ty} {ks : List LK}, sort_equality Ps c = some f →
    T c tps = some (s, ks) → ks.length = 1
  quot : ∀ {c f s : Id} {tps : List Ty} {ks : List LK}, sort_equality Ps c = some f →
    T c tps = some (s, ks) → E s = true
  inj : ∀ {c d f : Id}, sort_equality Ps c = some f → sort_equality Ps d = some f → c = d

/-- `RepKinds` generalized to all map key types via the 19th batch's key-typed `Shape.map kt k w`
and program-level `KeysCount`/`KeyTyped`. -/
structure RepKindsA (O : Oracle) (Ps : Program) (T : Id → List Ty → Option (Id × List LK)) (Cd : Vals)
    (E : Id → Bool) (D : Id → List Ty) (σ : Id → Id) (F : Id → List Ty → Option (List Shape))
    (Rep : Id → List Ty → Value → Prop) : Prop where
  shape : ∀ {s : Id} {v : Value}, E s = true → Has T Cd (.data s) v →
    HasS O Ps F Rep (.adt (σ s) (D s)) v
  mem : ∀ {c f s : Id} {tps : List Ty} {ks : List LK} {x : Value}, sort_equality Ps c = some f →
    T c tps = some (s, ks) → E s = true → Rep f tps x → Has T Cd (.data s) (.ADTV c tps [x])
  repB : ∀ {c f s : Id} {tps : List Ty} {k : LK} {x : Value}, sort_equality Ps c = some f →
    T c tps = some (s, [k]) → E s = true → Rep f tps x →
      HasS O Ps F (Inox.Quotient.BoolRep O Ps Rep) (kShapeA σ D k) x
  keysCount : ∀ (kt : Ty), KeysCount O Ps kt
  keyTyped : ∀ {k : LK} {kt : Ty} {x : Value}, repKindA E k = true →
    Has T Cd k x → KeyTyped Ps kt x

/-- Construct `RepKindsA.keysCount` directly from the 19th batch's `keysCount_all`. -/
theorem keysCount_of_inhabited {O : Oracle} {Ps : Program} (hO : O.Sound)
    (hS : ValueCount.SortsInhabited (CountsSame.progSorts Ps) (CountsSame.progCtors Ps)) (kt : Ty) :
    KeysCount O Ps kt :=
  keysCount_all hO hS kt

/-- Every `RepKindsA` value of a `repKindA` kind satisfies the 19th batch's key-typed `HasS`
at `kShapeA σ D k` — across **all** key types (finite scalars, `Bool`, `Unit`, `Char`, `RM`, `BV`,
`FP`, tuples, sets, maps, and finite or infinite ADTs in `E`). -/
theorem RepKindsA.hasS {O : Oracle} {Ps : Program} {T : Id → List Ty → Option (Id × List LK)}
    {Cd : Vals} {E : Id → Bool} {D : Id → List Ty} {σ : Id → Id}
    {F : Id → List Ty → Option (List Shape)} {Rep : Id → List Ty → Value → Prop}
    (hS : RepKindsA O Ps T Cd E D σ F Rep) {k : LK} {v : Value}
    (hk : repKindA E k = true) (h : Has T Cd k v) : HasS O Ps F Rep (kShapeA σ D k) v := by
  induction h with
  | data hc h hd => exact hS.shape hk (.data hc h hd)
  | int | bool | real | str | unit | rm | wrap => exact .base rfl rfl
  | bv h | sbv h =>
    exact .base rfl (by
      simp only [Inox.Quotient.inRange, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h.2.1, by rw [Inox.Prim.Valid.pow2_toNat _ _ rfl (by omega)]; exact h.2.2⟩)
  | char h => exact .base rfl (by simp [Inox.Quotient.inRange, h.1, h.2])
  | fp _ _ => exact .base rfl rfl
  | tupleNil => exact .tuple rfl fun _ h => by cases h
  | tupleCons _ _ ih ihr =>
    simp only [repKindA, repKindsA, Bool.and_eq_true] at hk
    cases ihr hk.2 with
    | tuple hl hs =>
    exact .tuple (congrArg (· + 1) hl) fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ih hk.1
      · exact hs p hp
  | mset _ _ _ _ ih => exact .set fun x hx => ih x hx hk
  | @mmap k' w' A B A' B' xs d hk' hw' hd hA _ _ _ ihk ihw ihd =>
    simp only [repKindA, Bool.and_eq_true] at hk
    cases A with
    | none => simp at hk
    | some kt =>
      have heq : erase A' = erase kt := hA kt rfl
      have hKc := hS.keysCount kt
      have hC : CountIs Ps A' (progKeyN Ps kt) :=
        (Inox.Quotient.countIs_congr heq).mpr hKc.1
      exact .map (fun a b hm => ihk a b hm hk.1.2) (fun a b hm => ihw a b hm hk.2)
        (ihd hk.2) hC hKc (fun a b hm => hS.keyTyped hk.1.2 (hk' a b hm))
  | _ => simp [repKindA] at hk

/-! ## Lowering across all key types with any count-preserving relation `RK` -/

section AllLowering
variable {O : Oracle} {Ps P : Program} {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
  {E : Id → Bool} {D : Id → List Ty} {σ : Id → Id}
  {F : Id → List Ty → Option (List Shape)}
  {Rep : Id → List Ty → Value → Prop}
  {RK : Ty → Ty → Prop}

/-- Generalized lowering relation parameterized by an arbitrary count-preserving key relation `RK`
(replacing the hardcoded `FreeKeys` in `LowsK`). -/
abbrev LowsA (O : Oracle) (Ps : Program) (RK : Ty → Ty → Prop)
    (F : Id → List Ty → Option (List Shape))
    (Rep : Id → List Ty → Value → Prop) : Value → Value → Prop :=
  Lows Ps RK some
    (LowQ Ps RK some (leastX O Ps F Rep) (repShape O Ps F Rep) fun _ _ => False)

/-- The chosen member of the class of a value of a quotient under `QuotKindsA`/`RepKindsA`. -/
theorem chosen_specA (hO : O.Sound) (hQ : QuotKindsA Ps T E D σ)
    (hS : RepKindsA O Ps T Cd E D σ F Rep) (hL : GLaws O Ps Rep)
    {c s f : Id} {tps : List Ty} {vs : List Value} (hs : E s = true)
    (hf : sort_equality Ps c = some f) (h : Has T Cd (.data s) (.ADTV c tps vs)) :
    ∃ y, leastX O Ps F Rep (.ADTV c tps vs) = .ADTV c tps [y] ∧
      chosenRep O Ps F Rep c tps vs = [y] ∧ Has T Cd (.data s) (.ADTV c tps [y]) ∧
        sizeOf (Value.ADTV c tps [y]) ≤ sizeOf (Value.ADTV c tps vs) := by
  have h0 : HasX O Ps F Rep (.adt (σ s) (D s)) (.ADTV c tps vs) :=
    hasX_of_hasS_quot (hS.shape hs h) hf
  have hc : ∃ ks, T c tps = some (s, ks) := by cases h with | data hc _ _ => exact ⟨_, hc⟩
  obtain ⟨ks, hc⟩ := hc
  obtain ⟨s', tps', h1, h2, h3, h4⟩ := leastX_spec hO hL h0
  obtain ⟨rfl, rfl⟩ := hasX_adt_unique h0 h1
  have hle := h4 _ h0 (Inox.Quotient.xeq_refl hO hL h0)
  have hdef : chosenRep O Ps F Rep c tps vs =
      match leastX O Ps F Rep (.ADTV c tps vs) with
      | .ADTV _ _ ws => ws
      | _ => vs := by
    rw [chosenRep, ite_eq_left ⟨by simp [hf], _, _, h0⟩]; rfl
  generalize leastX O Ps F Rep (.ADTV c tps vs) = l at h2 hle hdef ⊢
  have hD := (hQ.eqOk _ _ _ _ hc hs).2
  have heq := hQ.sort hc
  cases h2 with
  | adt k1 k2 =>
    have := (Inox.Quotient.sort_equality_same k1 heq).trans hf
    rw [k2] at this; cases this
  | @quot _ d g _ y k1 k2 k3 =>
    have hg : g = f := by
      have := (Inox.Quotient.sort_equality_same k1 heq).trans hf
      rw [k2] at this; cases this; rfl
    subst hg
    cases hQ.inj k2 hf
    rw [hD] at k3 hle ⊢
    exact ⟨y, rfl, hdef, hS.mem hf hc hs k3, hle⟩

theorem repShapeA_some (hQ : QuotKindsA Ps T E D σ) (hS : RepKindsA O Ps T Cd E D σ F Rep)
    {c s f : Id} {tps : List Ty} {ks : List LK} (hf : sort_equality Ps c = some f)
    (hc : T c tps = some (s, ks)) (hs : E s = true) :
    ∃ S, repShape O Ps F Rep f tps = some S := by
  have h0 : ∃ S, ∀ x, Rep f tps x → HasS O Ps F (Inox.Quotient.BoolRep O Ps Rep) S x := by
    obtain ⟨k, rfl⟩ := List.length_eq_one_iff.mp (hQ.one hf hc)
    exact ⟨kShapeA σ D k, fun y hy => hS.repB hf hc hs hy⟩
  exact ⟨_, by rw [repShape, dite_eq_left h0]⟩

mutual
/-- A value of a `repKindA` kind with its chosen representatives is a `LowsA` lowering for any
key relation `RK` containing the stored key types. -/
theorem lowsA_of_repV (hO : O.Sound) (hQ : QuotKindsA Ps T E D σ)
    (hS : RepKindsA O Ps T Cd E D σ F Rep) (hL : GLaws O Ps Rep)
    (hRK_refl : ∀ A', RK A' A') :
    ∀ {v w : Value} {k : LK}, RepV (chosenRep O Ps F Rep) v w → repKindA E k = true →
      Has T Cd k v → LowsA O Ps RK F Rep v w
  | _, _, _, .leaf hl, hk, h => by
    cases h with
    | data | tupleNil | tupleCons | mset | mmap => simp [isLeaf] at hl
    | int | bool | real | str | bv | char | unit | rm | fp | sbv | wrap => exact .base rfl
    | _ => simp [repKindA] at hk
  | _, _, _, .tuple (vs := vs) hs, hk, h => by
    have hT : ∃ ks, repKindA E (.tuple ks) = true ∧ Has T Cd (.tuple ks) (.TupleV vs) := by
      cases h with
      | tupleNil => exact ⟨_, hk, .tupleNil⟩
      | tupleCons h1 h2 => exact ⟨_, hk, .tupleCons h1 h2⟩
      | _ => simp [repKindA] at hk
    obtain ⟨ks, hk, h⟩ := hT
    obtain ⟨ps, rfl, rfl, h3⟩ := lowsA_of_repVs hO hQ hS hL hRK_refl hs (repKindA_tuple ▸ hk) h
    exact .tuple h3
  | _, _, _, .set hs, hk, h => by
    cases h with
    | mset h _ _ _ =>
      simp only [repKindA] at hk
      obtain ⟨ps, rfl, rfl, h3⟩ := lowsA_of_repSet hO hQ hS hL hRK_refl hs hk h
      exact .set h3
    | _ => simp [repKindA] at hk
  | _, _, _, .map hs hd, hk, h => by
    cases h with
    | mmap hh hw hdh _ _ _ _ =>
      simp only [repKindA, Bool.and_eq_true] at hk
      obtain ⟨ps, rfl, rfl, h3, h4⟩ := lowsA_of_repVE hO hQ hS hL hRK_refl hs hk.1.2 hk.2 hh hw
      exact .map h3 h4 (lowsA_of_repV hO hQ hS hL hRK_refl hd hk.2 hdh) (hRK_refl _)
    | _ => simp [repKindA] at hk
  | _, _, _, .adt (c := c) (tps := tps) hs, hk, h => by
    have hH := h
    cases h with
    | @data s _ _ ks vs hc h hd =>
      have hks := (hQ.eqOk _ _ _ _ hc hk).1
      cases he : sort_equality Ps c with
      | none =>
        obtain ⟨ps, h1, h2, h3⟩ :=
          lowsA_of_repVs hO hQ hS hL hRK_refl hs hks (by rw [chosenRep_own he]; exact h)
        rw [chosenRep_own he] at h1
        subst h1 h2
        exact .adt he rfl h3
      | some f =>
        obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp ((has_tuple_length h).trans (hQ.one he hc))
        obtain ⟨y, e1, e2, e3, -⟩ := chosen_specA hO hQ hS hL hk he hH
        obtain ⟨S, hr⟩ := repShapeA_some hQ hS he hc hk
        have h3 := e3
        cases h3 with
        | data hc' h' _ =>
        rw [hc] at hc'; cases hc'
        obtain ⟨ps, h1, h2, h3⟩ := lowsA_of_repVs hO hQ hS hL hRK_refl hs hks (by rw [e2]; exact h')
        rw [e2] at h1
        match ps, h1 with
        | [p], h1 =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
        subst h1 h2
        exact .quot he (.shape e1 rfl he hr (h3 p (.head _)))
    | _ => simp [repKindA] at *
theorem lowsA_of_repVs (hO : O.Sound) (hQ : QuotKindsA Ps T E D σ)
    (hS : RepKindsA O Ps T Cd E D σ F Rep) (hL : GLaws O Ps Rep)
    (hRK_refl : ∀ A', RK A' A') :
    ∀ {vs ws : List Value} {ks : List LK}, RepVs (chosenRep O Ps F Rep) vs ws →
      ks.all (repKindA E) = true → Has T Cd (.tuple ks) (.TupleV vs) →
        ∃ ps : List (Value × Value), ps.map (·.1) = vs ∧ ws = ps.map (·.2) ∧
          ∀ p ∈ ps, LowsA O Ps RK F Rep p.1 p.2
  | _, _, _, .nil, _, _ => ⟨[], rfl, rfl, fun _ h => by cases h⟩
  | _, _, _, .cons (v := v) (w := w) hv hs, hk, h => by
    cases h with
    | tupleCons ha hr =>
      simp only [List.all_cons, Bool.and_eq_true] at hk
      obtain ⟨ps, rfl, rfl, h3⟩ := lowsA_of_repVs hO hQ hS hL hRK_refl hs hk.2 hr
      refine ⟨(v, w) :: ps, rfl, rfl, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact lowsA_of_repV hO hQ hS hL hRK_refl hv hk.1 ha
      · exact h3 p hp
theorem lowsA_of_repSet (hO : O.Sound) (hQ : QuotKindsA Ps T E D σ)
    (hS : RepKindsA O Ps T Cd E D σ F Rep) (hL : GLaws O Ps Rep)
    (hRK_refl : ∀ A', RK A' A') :
    ∀ {vs ws : List Value} {k : LK}, RepVs (chosenRep O Ps F Rep) vs ws → repKindA E k = true →
      (∀ v ∈ vs, Has T Cd k v) →
        ∃ ps : List (Value × Value), ps.map (·.1) = vs ∧ ws = ps.map (·.2) ∧
          ∀ p ∈ ps, LowsA O Ps RK F Rep p.1 p.2
  | _, _, _, .nil, _, _ => ⟨[], rfl, rfl, fun _ h => by cases h⟩
  | _, _, _, .cons (v := v) (w := w) hv hs, hk, h => by
    obtain ⟨ps, rfl, rfl, h3⟩ :=
      lowsA_of_repSet hO hQ hS hL hRK_refl hs hk fun x hx => h x (.tail _ hx)
    refine ⟨(v, w) :: ps, rfl, rfl, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact lowsA_of_repV hO hQ hS hL hRK_refl hv hk (h _ (.head _))
    · exact h3 p hp
theorem lowsA_of_repVE (hO : O.Sound) (hQ : QuotKindsA Ps T E D σ)
    (hS : RepKindsA O Ps T Cd E D σ F Rep) (hL : GLaws O Ps Rep)
    (hRK_refl : ∀ A', RK A' A') :
    ∀ {xs ys : List MapEntry} {k w : LK}, RepVE (chosenRep O Ps F Rep) xs ys →
      repKindA E k = true → repKindA E w = true →
      (∀ a b, MapEntry.MapEntry a b ∈ xs → Has T Cd k a) →
      (∀ a b, MapEntry.MapEntry a b ∈ xs → Has T Cd w b) →
        ∃ ps : List ((Value × Value) × (Value × Value)), Inox.Quotient.mapL ps = xs ∧
          ys = Inox.Quotient.mapR ps ∧ (∀ p ∈ ps, LowsA O Ps RK F Rep p.1.1 p.1.2) ∧
            ∀ p ∈ ps, LowsA O Ps RK F Rep p.2.1 p.2.2
  | _, _, _, _, .nil, _, _, _, _ => ⟨[], rfl, rfl, fun _ h => by cases h, fun _ h => by cases h⟩
  | _, _, _, _, .cons (a := a) (a' := a') (b := b) (b' := b') ha hb hs, hk, hw, hh, hhw => by
    obtain ⟨ps, rfl, rfl, h3, h4⟩ := lowsA_of_repVE hO hQ hS hL hRK_refl hs hk hw
      (fun x y h => hh x y (.tail _ h)) (fun x y h => hhw x y (.tail _ h))
    refine ⟨((a, a'), (b, b')) :: ps, rfl, rfl, fun p hp => ?_, fun p hp => ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact lowsA_of_repV hO hQ hS hL hRK_refl ha hk (hh _ _ (.head _))
      · exact h3 p hp
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact lowsA_of_repV hO hQ hS hL hRK_refl hb hw (hhw _ _ (.head _))
      · exact h4 p hp
end

/-- `cmp_chosen` generalized to **all** map key types and **any** count-preserving key relation
`RK` (`KeysKept Ps P RK`), wiring the 19th batch's `lows_xeq` directly. -/
theorem cmp_chosenA (hO : O.Sound) (hQ : QuotKindsA Ps T E D σ)
    (hS : RepKindsA O Ps T Cd E D σ F Rep) (hL : GLaws O Ps Rep)
    (hRK : KeysKept Ps P RK) (hRK_refl : ∀ A', RK A' A')
    (hcongr : ∀ c f tps x y, sort_equality Ps c = some f → Rep f tps x →
      Rep f tps y → Inox.Quotient.Veq O Ps x y true → Inox.Quotient.EqvH O Ps f tps x y)
    (hne : ∀ c, sort_equality P c = none) {k : LK} {a b x y : Value} (hk : repKindA E k = true)
    (ha : Has T Cd k a) (hb : Has T Cd k b) (hx : RepV (chosenRep O Ps F Rep) a x)
    (hy : RepV (chosenRep O Ps F Rep) b y) (hX : HasX O Ps F Rep (kShapeA σ D k) a)
    (hY : HasX O Ps F Rep (kShapeA σ D k) b) : AgreeX O Ps P a x b y := by
  have hkeep := Inox.Quotient.keepsEqX_lowQ (K := some) (P := P) (J := fun _ _ => False)
    (RS := repShape O Ps F Rep) hO hne hRK
    (fun c d c' h1 h2 => by cases h1; cases h2; rfl) hL
    (choiceX_least hO hL) (fun f tps S x h hx => Inox.Quotient.hasX_of_hasS (repShape_spec h hx))
    (fun c f tps S x y hc h hx hy e => hcongr c f tps x y hc hx hy
      ((xeq_iff_veq hO hL (repShape_spec h hx) (repShape_spec h hy)).1 e))
    (fun _ _ _ _ _ _ _ h => h.elim) (fun _ _ _ _ _ _ _ _ _ _ _ _ h => h.elim)
  exact lows_xeq hO hL hne hRK (fun c d c' h1 h2 => by cases h1; cases h2; rfl) hkeep
    hX hY (lowsA_of_repV hO hQ hS hL hRK_refl hx hk ha)
    (lowsA_of_repV hO hQ hS hL hRK_refl hy hk hb)

/-- `cmp_chosenA` instantiated with the 19th batch's `CountsSame.CountBisim` via `keysKept_bisim`
(supporting renamed, monomorphized, and recursive finite/infinite ADT keys across `Ps` and `P`). -/
theorem cmp_chosenA_bisim (hO : O.Sound) (hQ : QuotKindsA Ps T E D σ)
    (hS : RepKindsA O Ps T Cd E D σ F Rep) (hL : GLaws O Ps Rep)
    {R : Ty → Ty → Prop}
    (hB : CountsSame.CountBisim (CountsSame.progSorts Ps) (CountsSame.progCtors Ps)
      (CountsSame.progSorts P) (CountsSame.progCtors P) R)
    (hR_refl : ∀ A', R (erase A') (erase A'))
    (hcongr : ∀ c f tps x y, sort_equality Ps c = some f → Rep f tps x →
      Rep f tps y → Inox.Quotient.Veq O Ps x y true → Inox.Quotient.EqvH O Ps f tps x y)
    (hne : ∀ c, sort_equality P c = none) {k : LK} {a b x y : Value} (hk : repKindA E k = true)
    (ha : Has T Cd k a) (hb : Has T Cd k b) (hx : RepV (chosenRep O Ps F Rep) a x)
    (hy : RepV (chosenRep O Ps F Rep) b y) (hX : HasX O Ps F Rep (kShapeA σ D k) a)
    (hY : HasX O Ps F Rep (kShapeA σ D k) b) : AgreeX O Ps P a x b y :=
  cmp_chosenA hO hQ hS hL (keysKept_bisim hB) hR_refl hcongr hne hk ha hb hx hy hX hY

/-- `repsOk_chosen` generalized to **all** map key types and **any** count-preserving key relation
`RK` (`KeysKept Ps P RK`). -/
theorem repsOk_chosenA (hO : O.Sound) (hQ : QuotKindsA Ps T E D σ)
    (hS : RepKindsA O Ps T Cd E D σ F Rep) (hL : GLaws O Ps Rep)
    (hRK : KeysKept Ps P RK) (hRK_refl : ∀ A', RK A' A')
    (hcongr : ∀ c f tps x y, sort_equality Ps c = some f → Rep f tps x →
      Rep f tps y → Inox.Quotient.Veq O Ps x y true → Inox.Quotient.EqvH O Ps f tps x y)
    (hne : ∀ c, sort_equality P c = none)
    (hcl : ∀ {g : Id} {v : Value}, Cd g v → ∃ ps b env, v = .ClosureV ps b env) :
    RepsOk O Ps P T Cd (chosenRep O Ps F Rep) where
  own h tps vs := chosenRep_own h tps vs
  has {c s tps ks vs} hq hc h := by
    obtain ⟨f, he⟩ := Option.ne_none_iff_exists'.mp hq
    obtain ⟨y, -, e2, e3, -⟩ := chosen_specA hO hQ hS hL (hQ.quot he hc) he h
    rw [e2]
    cases e3 with | data hc' h _ => rw [hc] at hc'; cases hc'; exact h
  eq {c s tps vs b x y n r} hq ha hb hx hy h := by
    obtain ⟨f, he⟩ := Option.ne_none_iff_exists'.mp hq
    have hs : E s = true := by cases ha with | data hc _ _ => exact hQ.quot he hc
    have hX := Inox.Quotient.hasX_of_hasS_quot (hS.shape hs ha) he
    have hb0 := hb
    obtain ⟨d, tps', ws, rfl⟩ : ∃ d tps' ws, b = .ADTV d tps' ws := by
      cases hb0 with | data => exact ⟨_, _, _, rfl⟩
    have hd : sort_equality Ps d = some f := by
      obtain ⟨ks1, hc1⟩ : ∃ ks, T c tps = some (s, ks) := by
        cases ha with | data hc _ _ => exact ⟨_, hc⟩
      obtain ⟨ks2, hc2⟩ : ∃ ks, T d tps' = some (s, ks) := by
        cases hb with | data hc _ _ => exact ⟨_, hc⟩
      exact (Inox.Quotient.sort_equality_same (hQ.sort hc2) (hQ.sort hc1)).trans he
    have hY := Inox.Quotient.hasX_of_hasS_quot (hS.shape hs hb) hd
    obtain ⟨r', h1, h2⟩ := cmp_chosenA (P := P) (k := .data s) hO hQ hS hL hRK hRK_refl hcongr
      hne hs ha hb hx hy hX hY
    obtain ⟨x0, rfl⟩ : ∃ x0, vs = [x0] := by
      cases ha with
      | data hc hv _ => exact List.length_eq_one_iff.mp ((has_tuple_length hv).trans (hQ.one he hc))
    obtain ⟨y0, rfl⟩ : ∃ y0, ws = [y0] := by
      cases hb with
      | data hc hv _ => exact List.length_eq_one_iff.mp ((has_tuple_length hv).trans (hQ.one hd hc))
    have e := (Inox.Quotient.xeq_of_value_eq hO he h).symm.trans h2
    have : r = r' := by cases r <;> cases r' <;> simp_all
    subst this
    obtain ⟨N, hN⟩ := h1
    rw [Inox.Bridge.value_eq_fuel hO hne n N]; exact hN N (Int.le_refl _)
  clo := hcl

/-- `repsOk_chosenA` instantiated with `CountsSame.CountBisim` via `keysKept_bisim`. -/
theorem repsOk_chosenA_bisim (hO : O.Sound) (hQ : QuotKindsA Ps T E D σ)
    (hS : RepKindsA O Ps T Cd E D σ F Rep) (hL : GLaws O Ps Rep)
    {R : Ty → Ty → Prop}
    (hB : CountsSame.CountBisim (CountsSame.progSorts Ps) (CountsSame.progCtors Ps)
      (CountsSame.progSorts P) (CountsSame.progCtors P) R)
    (hR_refl : ∀ A', R (erase A') (erase A'))
    (hcongr : ∀ c f tps x y, sort_equality Ps c = some f → Rep f tps x →
      Rep f tps y → Inox.Quotient.Veq O Ps x y true → Inox.Quotient.EqvH O Ps f tps x y)
    (hne : ∀ c, sort_equality P c = none)
    (hcl : ∀ {g : Id} {v : Value}, Cd g v → ∃ ps b env, v = .ClosureV ps b env) :
    RepsOk O Ps P T Cd (chosenRep O Ps F Rep) :=
  repsOk_chosenA hO hQ hS hL (keysKept_bisim hB) hR_refl hcongr hne hcl

end AllLowering

end Inox.Lowered
