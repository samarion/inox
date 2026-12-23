/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Ends
import Inox.SetStuck

/-!
# Encodings end where the input ends

`EndsFwd` (`Inox/AsmPartial.lean`): where an expression of the input has a value or gets stuck,
its encoding with the converse has a value or gets stuck too. Where the input has a value, that is
`ok_fwd`. Where it is stuck, the encoding is stuck (`stuck_fwd`), by induction on the encoding:
that is what carries the induction, since an encoding that went on where the input stopped could
run out of fuel after.

At a construct of the input that is stuck, either an operand is stuck, and so is the encoded one,
or the operands have values, which relate to the encoded ones, and the operation is stuck on them.
Then it is stuck on the encoded values too: values that relate are of the same form, and an
equality that is stuck in the input, such as one of functions, is stuck in the encoded program
(`rel_value_eq_stuck`), with the operations of sets and maps that compare with it
(`Inox/SetStuck.lean`).
-/

namespace Inox.Encoded

open Inox.Semantics Inox.SetOps Inox.Bags

section Values
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {Ko : Value → Prop} {S : Sig}
  {eq b1 b2 : Id} {fuel : Int}

theorem EqBase.value_eq_f (hB : EqBase O Ps P N R E Ko S eq b1 b2) {k : Kind}
    {Q : Value → Value → Prop} (hQ : ∀ v v', Q v v' → Rel O P N R E T0 Ko S k v v') :
    EqUp O Ps P False fuel Q :=
  fun a a' b b' r ha hb he => (hB.value_eq (T0 := T0) a a' b b' r (hQ _ _ ha) (hQ _ _ hb) he).weaken
    fun h => h.elim

/-- Where the equality of values that relate is stuck in the input, it is stuck in the encoded
program, with enough fuel. -/
theorem rel_value_eq_stuck_size (hB : EqBase O Ps P N R E Ko S eq b1 b2) :
    ∀ (n : Nat) {k : Kind}, StUp O Ps P False fuel
      fun v v' => Rel O P N R E T0 Ko S k v v' ∧ sizeOf v < n := by
  have same : ∀ {a' b' : Value}, (∀ f, O.value_eq P f a' b' = .Stuck) →
      Up False fuel fun f => O.value_eq P f a' b' = .Stuck := fun h => .pure h
  intro n
  induction n with
  | zero => exact fun _ _ _ _ h => absurd h.2 (Nat.not_lt_zero _)
  | succ n ih =>
  intro k a a' b b' ⟨h, ha⟩ ⟨hb, hbn⟩ he
  cases h with
  | closure | const => exact same fun f => by rw [hB.sound.value_eq]
  | prop => exact same fun f => by rw [hB.sound.value_eq]
  | prim c v hv =>
    cases hb with
    | prim _ _ hw =>
      refine same fun f => ?_
      rw [← he, hB.sound.value_eq, hB.sound.value_eq (P := Ps)]
      cases a <;> cases c <;> simp_all [Inox.Prim.PrimC.has]
  | @set k t t' xs xs' hl hx _ =>
    obtain ⟨u, u', ys, ys', rfl, rfl, hy, _⟩ := rel_set_inv hb
    simp only [Value.SetV.sizeOf_spec] at ha hbn
    have small : ∀ {zs zs' : List Value}, sizeOf zs < n →
        Each (Rel O P N R E T0 Ko S k) zs zs' →
        Each (fun v v' => Rel O P N R E T0 Ko S k v v' ∧ sizeOf v < n) zs zs' := fun hz h =>
      let ⟨h1, h2⟩ := each_iff.1 h
      each_iff.2 ⟨h1, fun x x' hm => ⟨h2 x x' hm, by
        have := List.sizeOf_lt_of_mem (List.of_mem_zip hm).1; omega⟩⟩
    exact set_eq_st hB.sound (hB.value_eq_f fun _ _ h => h.1) ih
      (small (by omega) (each_iff.2 ⟨hl, hx⟩)) (small (by omega) hy) _ _ _ _ he
  | @map kk kv kt kt' vt vt' xs xs' d d' hl hks hws hd _ _ =>
    obtain ⟨u, u', w, w', ys, ys', e, e', rfl, rfl, hy, he', _⟩ := rel_map_inv hb
    simp only [Value.MapV.sizeOf_spec] at ha hbn
    have hx : Each (EntryRel (Rel O P N R E T0 Ko S kk) (Rel O P N R E T0 Ko S kv)) xs xs' :=
      each_iff.2 ⟨hl, fun
        | .MapEntry _ _, .MapEntry _ _, hm => ⟨hks _ _ _ _ hm, hws _ _ _ _ hm⟩⟩
    have small : ∀ {zs zs' : List MapEntry}, sizeOf zs < n →
        Each (EntryRel (Rel O P N R E T0 Ko S kk) (Rel O P N R E T0 Ko S kv)) zs zs' →
        Each (EntryRel (fun v v' => Rel O P N R E T0 Ko S kk v v' ∧ sizeOf v < n)
          (fun v v' => Rel O P N R E T0 Ko S kv v v' ∧ sizeOf v < n)) zs zs' := fun hz h =>
      let ⟨h1, h2⟩ := each_iff.1 h
      each_iff.2 ⟨h1, fun
        | .MapEntry k w, .MapEntry k' w', hm => by
          have := List.sizeOf_lt_of_mem (List.of_mem_zip hm).1
          simp only [MapEntry.MapEntry.sizeOf_spec] at this
          exact ⟨⟨(h2 _ _ hm).1, by omega⟩, (h2 _ _ hm).2, by omega⟩⟩
    exact map_eq_st hB.sound (hB.value_eq_f fun _ _ h => h.1) ih
      (hB.value_eq_f fun _ _ h => h.1) ih
      ⟨hd, by omega⟩ ⟨he', by omega⟩ (small (by omega) hx) (small (by omega) hy) _ _ _ _ _ _ _ _ he
  | elem i v v' hv =>
    cases hb with
    | elem _ _ _ hw =>
      rw [(hB.keyS i).eq _ _ _ ⟨_, hv⟩ ⟨_, hw⟩] at he
      cases he
  | other a v hv =>
    cases hb with
    | other _ _ hw => exact same fun f => by rw [← hB.other _ _ hv hw fuel f, he]
  | int n =>
    cases hb
    simp only [hB.sound.value_eq] at he
    cases he
  | bool n =>
    cases hb
    simp only [hB.sound.value_eq] at he
    cases he
  | bag i t xs c args hxs henc hc =>
    cases hb with
    | bag _ u ys c2 args2 hys henc2 hc2 =>
      rw [bag_value_eq hB.sound (hB.keyS i) hxs hys] at he
      cases he
  | tupleNil =>
    cases hb
    simp only [hB.sound.value_eq, hB.sound.values_eq] at he
    cases he
  | @tupleCons k ks v v' vs vs' h hr =>
    simp only [Value.TupleV.sizeOf_spec, List.cons.sizeOf_spec] at ha
    cases hb with
    | @tupleCons _ _ w w' ws ws' h2 hr2 =>
      simp only [Value.TupleV.sizeOf_spec, List.cons.sizeOf_spec] at hbn
      rw [hB.sound.value_eq] at he
      simp only [] at he
      rw [hB.sound.values_eq] at he
      simp only [] at he
      split at he
      · next sm h1 =>
        have e1 := hB.value_eq_f (k := k) (T0 := T0) (fuel := fuel) (fun _ _ h => h)
          _ _ _ _ _ h h2 h1
        split at he
        · next hs =>
          have e2 := ih (k := .tuple ks) _ _ _ _ ⟨hr, by simp only [Value.TupleV.sizeOf_spec]; omega⟩
            ⟨hr2, by simp only [Value.TupleV.sizeOf_spec]; omega⟩ (by rw [hB.sound.value_eq]; exact he)
          refine (e1.and e2).mono fun f e => ?_
          have e2' : O.value_eq P f _ _ = _ := e.2
          show O.value_eq P f _ _ = _
          rw [hB.sound.value_eq] at e2'
          rw [hB.sound.value_eq (P := P)]
          simp only []
          rw [hB.sound.values_eq (P := P)]
          simp only [e.1]
          rw [dite_eq_left_of_eq_true (eq_true hs)]
          exact e2'
        · cases he
      · next h1 =>
        refine (ih (k := k) _ _ _ _ ⟨h, by omega⟩ ⟨h2, by omega⟩ h1).mono fun f e => ?_
        show O.value_eq P f _ _ = _
        rw [hB.sound.value_eq (P := P)]
        simp only []
        rw [hB.sound.values_eq (P := P)]
        simp only [e]
      · cases he
  | @adt c s fs tps tps' vs vs' h hr _ =>
    simp only [Value.ADTV.sizeOf_spec] at ha
    have := size_pos tps
    cases hb with
    | @adt d _ fs2 tps2 _ ws ws' h2 hr2 =>
      simp only [Value.ADTV.sizeOf_spec] at hbn
      have := size_pos tps2
      rw [hB.sound.value_eq] at he
      simp only [sort_equality_ctor (hB.ctorS _ _ _ h)] at he
      by_cases hcd : c = d
      · subst hcd
        have hfs := h.symm.trans h2
        simp only [Option.some.injEq, Prod.mk.injEq] at hfs
        obtain ⟨_, rfl⟩ := hfs
        simp only [dite_true] at he
        refine (ih (k := .tuple _) _ _ _ _
          ⟨hr, by simp only [Value.TupleV.sizeOf_spec]; omega⟩
          ⟨hr2, by simp only [Value.TupleV.sizeOf_spec]; omega⟩
          (by rw [hB.sound.value_eq]; exact he)).mono fun f e => ?_
        have e : O.value_eq P f _ _ = _ := e
        show O.value_eq P f _ _ = _
        rw [hB.sound.value_eq] at e
        rw [hB.sound.value_eq (P := P)]
        simp only [sort_equality_ctor (hB.ctor _ _ _ h), dite_true]
        exact e
      · simp only [hcd, dite_false] at he
        cases he
  | @app c s fs ks tps tps' vs vs' h hr _ _ =>
    simp only [Value.ADTV.sizeOf_spec] at ha
    have := size_pos tps
    cases hb with
    | @app d _ fs2 _ tps2 _ ws ws' h2 hr2 =>
      simp only [Value.ADTV.sizeOf_spec] at hbn
      have := size_pos tps2
      rw [hB.sound.value_eq] at he
      simp only [sort_equality_ctor (hB.pctorS _ _ _ h)] at he
      by_cases hcd : c = d
      · subst hcd
        have hfs := h.symm.trans h2
        simp only [Option.some.injEq, Prod.mk.injEq] at hfs
        obtain ⟨_, rfl⟩ := hfs
        simp only [dite_true] at he
        refine (ih (k := .tuple _) _ _ _ _
          ⟨hr, by simp only [Value.TupleV.sizeOf_spec]; omega⟩
          ⟨hr2, by simp only [Value.TupleV.sizeOf_spec]; omega⟩
          (by rw [hB.sound.value_eq]; exact he)).mono fun f e => ?_
        have e : O.value_eq P f _ _ = _ := e
        show O.value_eq P f _ _ = _
        rw [hB.sound.value_eq] at e
        rw [hB.sound.value_eq (P := P)]
        simp only [sort_equality_ctor (hB.pctor _ _ _ h), dite_true]
        exact e
      · simp only [hcd, dite_false] at he
        cases he

/-- `rel_value_eq_stuck_size`, for values of any size. -/
theorem rel_value_eq_stuck (hB : EqBase O Ps P N R E Ko S eq b1 b2) {k : Kind} :
    StUp O Ps P False fuel (Rel O P N R E T0 Ko S k) :=
  fun a a' b b' ha hb he => rel_value_eq_stuck_size hB (max (sizeOf a) (sizeOf b) + 1)
    a a' b b' ⟨ha, by omega⟩ ⟨hb, by omega⟩ he

end Values

end Inox.Encoded
