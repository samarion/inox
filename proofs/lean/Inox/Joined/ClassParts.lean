/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.ClassLower

/-!
# Tuples and data values of one class

Tuples are of one class exactly where their components are, position by position (`csame_tuple`,
`csame_tuple_inv`), and so are values of a constructor of a datatype without an equality of its own
whose fields are (`csame_adt`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Classes

variable {O : Oracle} {P : Program}

theorem selfTs_consW {Ws : Oracle → Prop} {T : Ty} {Ts : List Ty} {x : Value} {xs : List Value}
    (h : SelfsW Ws P (T :: Ts) (x :: xs)) : SelfW Ws P T x ∧ SelfsW Ws P Ts xs :=
  ⟨fun W hW => by cases h W hW with | cons h _ => exact h,
    fun W hW => by cases h W hW with | cons _ t => exact t⟩

theorem ev_tuple_iff {xs ys : List Value} :
    Inox.Equivalent.EV (.TupleV xs) (.TupleV ys) ↔ Inox.Equivalent.EVs xs ys := by
  rw [Inox.Equivalent.EV, Inox.Equivalent.eqv_iff]
  exact ⟨fun ⟨_, he, h⟩ => by cases he; exact h, fun h => ⟨_, rfl, h⟩⟩

theorem relTs_of_stepLW {Ws : Oracle → Prop} (hm : Ws O) : ∀ {Ts : List Ty} {xs ys : List Value},
    StepLW Ws P Ts xs ys → RelTs (SameW Ws P) Ts xs ys
  | [], _, _, ⟨h1, h2, _⟩ => by
    cases h1 O hm; cases h2 O hm; trivial
  | T :: Ts, xs, ys, ⟨h1, h2, h⟩ => by
    match xs, ys, h1 O hm, h2 O hm with
    | x :: xs, y :: ys, _, _ =>
      obtain ⟨a1, t1⟩ := selfTs_consW h1
      obtain ⟨a2, t2⟩ := selfTs_consW h2
      rcases h with h | h
      · exact ⟨.step ⟨a1, a2, .inl fun W hW => (boths_cons (h W hW)).1⟩,
          relTs_of_stepLW hm ⟨t1, t2, .inl fun W hW => (boths_cons (h W hW)).2⟩⟩
      · simp only [Inox.Equivalent.EVs, equiv_values, Bool.and_eq_true] at h
        exact ⟨.step ⟨a1, a2, .inr h.1⟩, relTs_of_stepLW hm ⟨t1, t2, .inr h.2⟩⟩

theorem relTs_symm {Ws : Oracle → Prop} : ∀ {Ts : List Ty} {xs ys : List Value}, RelTs (SameW Ws P) Ts xs ys →
    RelTs (SameW Ws P) Ts ys xs
  | [], [], [], _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨h, t⟩ => ⟨.symm h, relTs_symm t⟩
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => h.elim

theorem relTs_trans {Ws : Oracle → Prop} : ∀ {Ts : List Ty} {xs ys zs : List Value}, RelTs (SameW Ws P) Ts xs ys →
    RelTs (SameW Ws P) Ts ys zs → RelTs (SameW Ws P) Ts xs zs
  | [], [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, _ :: _, ⟨h, t⟩, ⟨h', t'⟩ => ⟨.trans h h', relTs_trans t t'⟩
  | [], _ :: _, _, _, h, _ | [], [], _ :: _, _, h, _ | _ :: _, [], _, _, h, _
  | _ :: _, _ :: _, [], _, h, _ | [], _, [], _ :: _, _, h | _ :: _, _, _ :: _, [], _, h => h.elim

/-- A map that keeps the steps of a relation keeps its chains. -/
theorem gen_map {α β : Type} {R : α → α → Prop} {S : β → β → Prop} (f : α → β)
    (h : ∀ a b, R a b → S (f a) (f b)) {a b : α} (hg : Inox.Classes.Gen R a b) :
    Inox.Classes.Gen S (f a) (f b) := by
  induction hg with
  | step h1 => exact .step (h _ _ h1)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- Values of a constructor of a sort without an equality of its own, whose fields are of one
class position by position at their types, are of one class. -/
theorem csame_adt {s c : Id} {tps Fs : List Ty} (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs)
    (heq : sortEq (pSs P) s = false) {xs ys : List Value}
    (h : RelTs (CSame O P) (erase_all Fs) xs ys) :
    CSame O P (.ADTType s tps) (.ADTV c tps xs) (.ADTV c tps ys) := by
  refine gen_map (R := StepLW (World O P) P (erase_all Fs)) (S := CStep O P (.ADTType s tps)) (Value.ADTV c tps) ?_ (gen_of_relTs h)
  rintro as bs ⟨h1, h2, h3⟩
  refine ⟨fun W hW => .adt hF (h1 W hW) rfl, fun W hW => .adt hF (h2 W hW) rfl,
    h3.imp (fun h W hW => let ⟨l, hl, a, b⟩ := h W hW
      ⟨l, hl, .adt hF a (by simp [heq]) rfl, .adt hF b (by simp [heq]) rfl⟩) fun h => ?_⟩
  rw [Inox.Equivalent.EV, Inox.Equivalent.eqv_iff]
  exact ⟨bs, rfl, h⟩

/-- Tuples of components of one class position by position are of one class. -/
theorem csame_tuple {Ts : List Ty} {xs ys : List Value} (h : RelTs (CSame O P) Ts xs ys) :
    CSame O P (.TupleType Ts) (.TupleV xs) (.TupleV ys) := by
  refine gen_map (R := StepLW (World O P) P Ts) (S := CStep O P (.TupleType Ts)) Value.TupleV ?_ (gen_of_relTs h)
  rintro as bs ⟨h1, h2, h3⟩
  exact ⟨fun W hW => .tuple (h1 W hW), fun W hW => .tuple (h2 W hW),
    h3.imp (fun h W hW => let ⟨l, hl, a, b⟩ := h W hW; ⟨l, hl, .tuple a, .tuple b⟩) ev_tuple_iff.mpr⟩

/-- Tuples of one class are of one class component by component. -/
theorem sameW_tuple_inv {Ws : Oracle → Prop} (hm : Ws O) {Ts : List Ty} {a b : Value} (h : SameW Ws P (.TupleType Ts) a b) :
    ∃ xs ys, a = .TupleV xs ∧ b = .TupleV ys ∧ RelTs (SameW Ws P) Ts xs ys := by
  induction h with
  | step h =>
    obtain ⟨h1, h2, h⟩ := h
    obtain ⟨xs, rfl, -⟩ := tcv_tuple (h1 O hm)
    obtain ⟨ys, rfl, -⟩ := tcv_tuple (h2 O hm)
    refine ⟨xs, ys, rfl, rfl, relTs_of_stepLW hm ⟨fun W hW => ?_, fun W hW => ?_, ?_⟩⟩
    · obtain ⟨_, e, h⟩ := tcv_tuple (h1 W hW); cases e; exact h
    · obtain ⟨_, e, h⟩ := tcv_tuple (h2 W hW); cases e; exact h
    · exact h.imp (fun h W hW => both_tuple (h W hW)) ev_tuple_iff.mp
  | symm _ ih =>
    obtain ⟨xs, ys, rfl, rfl, h⟩ := ih
    exact ⟨ys, xs, rfl, rfl, relTs_symm h⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨xs, ys, rfl, rfl, h⟩ := ih1
    obtain ⟨ys', zs, he, rfl, h'⟩ := ih2
    cases he
    exact ⟨xs, zs, rfl, rfl, relTs_trans h h'⟩

theorem csame_tuple_inv {Ts : List Ty} {a b : Value} (h : CSame O P (.TupleType Ts) a b) :
    ∃ xs ys, a = .TupleV xs ∧ b = .TupleV ys ∧ RelTs (CSame O P) Ts xs ys :=
  sameW_tuple_inv world_self h

end Inox.Joined
