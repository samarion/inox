/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.FnEncDet

/-!
# Tidy encodings

The encoder's trees keep the keys of their operands: the intersection of `{1 ↦ 1}` and `{2 ↦ 1}` is
`Node(2, Elem(1, 1), Elem(2, 1))`, whose keys `1` and `2` have the multiplicity 0. Such a tree encodes the empty
bag, and it is of the encoded type of a bag of refined elements only where its keys of the multiplicity 0 satisfy
the refinement too. A typed value of the input relates to encodings that aren't of the encoded type, then, where its
type has bags of refined elements: a function `Int → Bag[{y : Int | 0 < y}]` may encode to a function whose
results keep keys `y ≤ 0`.

What the encoded type then asks of the encoding, besides relating, is that it is tidy (`Tidy`): its trees give each
of their keys a positive multiplicity (`SumTree`), and so do those that its functions give as results, at the
positions of the type that have bags of refined elements. Elsewhere (`tidyFree`), every value is tidy.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Bags

/-- The trees of the encoder that give each of their keys a positive multiplicity: sums of elements of positive
multiplicities. -/
inductive SumTree (N : Names) : Value → Prop
  | leaf (tps : List Ty) : SumTree N (.ADTV N.leaf tps [])
  | elem (tps : List Ty) (k : Value) (n : Int) (hn : 0 < n) : SumTree N (.ADTV N.elem tps [k, .IntV n])
  | node (tps : List Ty) {a b : Value} (ha : SumTree N a) (hb : SumTree N b) :
      SumTree N (.ADTV N.node tps [.IntV 0, a, b])

mutual
/-- Whether the type has no bags of refined elements, but in the parameters of functions, so that every value of
it is tidy. -/
def tidyFree : Ty → Bool
  | .RefinementType _ t _ => tidyFree t
  | .FunctionType _ u => tidyFree u
  | .PiType _ u => tidyFree u
  | .TupleType ts => tidyFrees ts
  | .SigmaType ps u => tidyFreePs ps && tidyFree u
  | .BagType A => Inox.Input.tyEq (erase A) A
  | .SetType A => tidyFree A
  | .MapType A B => tidyFree A && tidyFree B
  | .ADTType _ ts => tidyFrees ts
  | _ => true
def tidyFrees : List Ty → Bool
  | [] => true
  | t :: ts => tidyFree t && tidyFrees ts
def tidyFreePs : List Param → Bool
  | [] => true
  | .Param _ t :: ps => tidyFree t && tidyFreePs ps
end

/-- The tidy values of the encoded program `P` at the type `T` of the input: at the positions of `T` that have
bags of refined elements, the trees give each of their keys a positive multiplicity, also in the results of
functions. -/
inductive Tidy (O : Oracle) (P : Program) (N : Names) : Ty → Value → Prop
  | free {T : Ty} {v : Value} (h : tidyFree T = true) : Tidy O P N T v
  | bag {A : Ty} {tps : List Ty} {t : Value} (h : SumTree N t) : Tidy O P N (.BagType A) (.ADTV N.wrap tps [t])
  | refine {x : Id} {t : Ty} {p : Expr} {v : Value} (h : Tidy O P N t v) :
      Tidy O P N (.RefinementType x t p) v
  | fn {ts : List Ty} {u : Ty} {f : Value}
      (h : ∀ qa, O.ConsistentC qa → ∀ vs n r, apply_with O qa P true n f vs = .Ok r → Tidy O P N u r) :
      Tidy O P N (.FunctionType ts u) f
  | pi {ps : List Param} {u : Ty} {f : Value}
      (h : ∀ qa, O.ConsistentC qa → ∀ vs n r, apply_with O qa P true n f vs = .Ok r → Tidy O P N u r) :
      Tidy O P N (.PiType ps u) f
  | tupleCons {t : Ty} {ts : List Ty} {v : Value} {vs : List Value} (h : Tidy O P N t v)
      (hr : Tidy O P N (.TupleType ts) (.TupleV vs)) : Tidy O P N (.TupleType (t :: ts)) (.TupleV (v :: vs))
  | sigmaLast {U : Ty} {v : Value} (h : Tidy O P N U v) : Tidy O P N (.SigmaType [] U) (.TupleV [v])
  | sigmaCons {x : Id} {A U : Ty} {ps : List Param} {v : Value} {vs : List Value} (h : Tidy O P N A v)
      (hr : Tidy O P N (.SigmaType ps U) (.TupleV vs)) :
      Tidy O P N (.SigmaType (.Param x A :: ps) U) (.TupleV (v :: vs))

section
variable {O : Oracle} {P : Program} {N : Names}

theorem Tidy.refine_inv {x : Id} {t : Ty} {p : Expr} {v : Value} (h : Tidy O P N (.RefinementType x t p) v) :
    Tidy O P N t v := by
  cases h with
  | free h => exact .free (by simpa only [tidyFree] using h)
  | refine h => exact h

/-- The results of a tidy function are tidy. -/
theorem Tidy.results {ts : List Ty} {u : Ty} {f : Value} (h : Tidy O P N (.FunctionType ts u) f) :
    ∀ qa, O.ConsistentC qa → ∀ vs n r, apply_with O qa P true n f vs = .Ok r → Tidy O P N u r := by
  cases h with
  | free h => exact fun _ _ _ _ _ _ => .free (by simpa only [tidyFree] using h)
  | fn h => exact h

theorem Tidy.pi_results {ps : List Param} {u : Ty} {f : Value} (h : Tidy O P N (.PiType ps u) f) :
    ∀ qa, O.ConsistentC qa → ∀ vs n r, apply_with O qa P true n f vs = .Ok r → Tidy O P N u r := by
  cases h with
  | free h => exact fun _ _ _ _ _ _ => .free (by simpa only [tidyFree] using h)
  | pi h => exact h

theorem Tidy.tuple_inv {t : Ty} {ts : List Ty} {v : Value} {vs : List Value}
    (h : Tidy O P N (.TupleType (t :: ts)) (.TupleV (v :: vs))) :
    Tidy O P N t v ∧ Tidy O P N (.TupleType ts) (.TupleV vs) := by
  cases h with
  | free h =>
    simp only [tidyFree, tidyFrees, Bool.and_eq_true] at h
    exact ⟨.free h.1, .free (by simpa only [tidyFree] using h.2)⟩
  | tupleCons h hr => exact ⟨h, hr⟩

theorem Tidy.sigmaLast_inv {U : Ty} {v : Value} (h : Tidy O P N (.SigmaType [] U) (.TupleV [v])) :
    Tidy O P N U v := by
  cases h with
  | free h =>
    simp only [tidyFree, tidyFreePs, Bool.true_and] at h
    exact .free h
  | sigmaLast h => exact h

theorem Tidy.sigmaCons_inv {x : Id} {A U : Ty} {ps : List Param} {v : Value} {vs : List Value}
    (h : Tidy O P N (.SigmaType (.Param x A :: ps) U) (.TupleV (v :: vs))) :
    Tidy O P N A v ∧ Tidy O P N (.SigmaType ps U) (.TupleV vs) := by
  cases h with
  | free h =>
    simp only [tidyFree, tidyFreePs, Bool.and_eq_true] at h
    exact ⟨.free h.1.1, .free (by simp only [tidyFree, h.1.2, h.2, Bool.and_self])⟩
  | sigmaCons h hr => exact ⟨h, hr⟩

/-- The elements of a tidy set are tidy. -/
theorem Tidy.set_inv {A : Ty} {v : Value} (h : Tidy O P N (.SetType A) v) (x : Value) : Tidy O P N A x := by
  cases h with
  | free h => exact .free (by simpa only [tidyFree] using h)

/-- The keys and values of a tidy map are tidy. -/
theorem Tidy.map_inv {A B : Ty} {v : Value} (h : Tidy O P N (.MapType A B) v) (x y : Value) :
    Tidy O P N A x ∧ Tidy O P N B y := by
  cases h with
  | free h =>
    simp only [tidyFree, Bool.and_eq_true] at h
    exact ⟨.free h.1, .free h.2⟩

/-- The tidy results of functions: results that relate by `RR` and are tidy at the type `u`. -/
theorem _root_.Inox.FnTyping.ApplyAlike.tidy {Ps : Program} {RA : List Value → List Value → Prop}
    {RR : Value → Value → Prop} {f f' : Value} {u : Ty} (h : Inox.FnTyping.ApplyAlike O Ps P RA RR f f')
    (ht : ∀ qa, O.ConsistentC qa → ∀ vs n r, apply_with O qa P true n f' vs = .Ok r → Tidy O P N u r) :
    Inox.FnTyping.ApplyAlike O Ps P RA (fun r r' => RR r r' ∧ Tidy O P N u r') f f' := by
  refine ⟨fun vs vs' hr n r e qa hqa => ?_, fun vs vs' hr qa hqa n r' e => ?_⟩
  · obtain ⟨m, r', e', h'⟩ := h.fwd vs vs' hr n r e qa hqa
    exact ⟨m, r', e', h', ht qa hqa vs' m r' e'⟩
  · obtain ⟨m, r, e', h'⟩ := h.back vs vs' hr qa hqa n r' e
    exact ⟨m, r, e', h', ht qa hqa vs' n r' e⟩

end

end Inox.Encoded
