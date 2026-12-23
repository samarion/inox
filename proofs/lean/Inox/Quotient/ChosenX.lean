/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Quotient.Chosen
import Inox.Quotient.LoweringX

/-!
# Chosen members of the classes of quotients whose equivalences may be propositions

`Inox/Quotient/Chosen.lean` lowers a value of a quotient as the chosen member of its class, where the
classes are those of `value_eq`. Here the classes are those of `XEq`, the equality that `ext_equal`
gives, so that the equivalence of a quotient may be a proposition: `ChoiceX` chooses a member of each
class, and the lowering of the values of quotients as their chosen members (`LowQ`) keeps `XEq`
(`keepsEqX_lowQ`), so that every lowering of values of shapes does (`lows_xeq`).
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge

/-- `ch` chooses a member of each class of `XEq` of the values of each quotient. -/
structure ChoiceX (O : Oracle) (P : Program) (F : Id → List Ty → Option (List Shape))
    (Rep : Id → List Ty → Value → Prop) (ch : Value → Value) : Prop where
  mem : ∀ s tps a, HasX O P F Rep (.adt s tps) a →
    HasX O P F Rep (.adt s tps) (ch a) ∧ XEq O P a (ch a)
  eq : ∀ s tps a b, HasX O P F Rep (.adt s tps) a → HasX O P F Rep (.adt s tps) b →
    XEq O P a b → ch a = ch b

section
variable {O : Oracle} {Ps P : Program} {F : Id → List Ty → Option (List Shape)}
  {Rep : Id → List Ty → Value → Prop} {K : Id → Option Id} {ch : Value → Value}
  {RS : Id → List Ty → Option Shape} {J : Value → Value → Prop}

open Classical in
/-- The equality of the lowered program compares lowered values of the quotients as `XEq` compares
the values. The representations without a shape are lowered as `J` relates them: a representation to
equal lowered values, and representations of which the equivalence doesn't hold to different ones. -/
theorem keepsEqX_lowQ (hO : O.Sound) (hne : ∀ c, sort_equality P c = none)
    (hK : ∀ c d c', K c = some c' → K d = some c' → c = d) (hL : GLaws O Ps Rep)
    (hch : ChoiceX O Ps F Rep ch)
    (hRS : ∀ f tps T x, RS f tps = some T → Rep f tps x → HasX O Ps F Rep T x)
    (hcongr : ∀ c f tps x y, sort_equality Ps c = some f → Rep f tps x → Rep f tps y →
      XEq O Ps x y → EqvH O Ps f tps x y)
    (hJ1 : ∀ f tps x x' x'', RS f tps = none → Rep f tps x → J x x' → J x x'' → Veq O P x' x'' true)
    (hJ2 : ∀ c f tps x y x' y', sort_equality Ps c = some f → RS f tps = none → Rep f tps x →
      Rep f tps y → J x x' → J y y' → ¬ EqvH O Ps f tps x y → Veq O P x' y' false) :
    KeepsEqX O Ps P F Rep (LowQ Ps K ch RS J) := by
  have key : ∀ N, KeepsEqXBelow O Ps P F Rep (LowQ Ps K ch RS J) N := by
    intro N
    induction N with
    | zero => exact fun _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ N ih =>
      intro s tps a a' b b' sa sb ha hb la lb
      obtain ⟨ma, ea⟩ := hch.mem _ _ _ ha
      obtain ⟨mb, eb⟩ := hch.mem _ _ _ hb
      refine ⟨decide (XEq O Ps a b), ?_, by simp⟩
      -- the chosen members are equal where the values are
      have hab : XEq O Ps a b ↔ XEq O Ps (ch a) (ch b) := by
        constructor
        · intro h
          exact xeq_trans hO hL ma ha mb (xeq_symm hO hL ha ma ea) (xeq_trans hO hL ha hb mb h eb)
        · intro h
          exact xeq_trans hO hL ha ma hb ea (xeq_trans hO hL ma mb hb h (xeq_symm hO hL hb mb eb))
      have inv : ∀ {v : Value} {c f : Id} {ts : List Ty} {x : Value},
          HasX O Ps F Rep (.adt s tps) v → v = .ADTV c ts [x] → sort_equality Ps c = some f →
          ts = tps ∧ ctorSort Ps c = some s ∧ Rep f ts x := by
        intro v c f ts x h e hc
        cases h with
        | adt _ h2 => cases e; rw [h2] at hc; cases hc
        | quot h1 h2 h3 => cases e; rw [h2] at hc; cases hc; exact ⟨rfl, h1, h3⟩
      -- the comparison of the lowered representations, where the constructors are the same
      have fin : ∀ {c d c' d' f g : Id} {ts us ts' us' : List Ty} {x y x' y' : Value},
          ch a = .ADTV c ts [x] → ch b = .ADTV d us [y] → K c = some c' → K d = some d' →
          sort_equality Ps c = some f → sort_equality Ps d = some g →
          (g = f → us = ts → Rep f ts x → Rep f ts y →
            (x = y → Veq O P x' y' true) ∧ (¬ EqvH O Ps f ts x y → Veq O P x' y' false)) →
          Veq O P (.ADTV c' ts' [x']) (.ADTV d' us' [y']) (decide (XEq O Ps a b)) := by
        intro c d c' d' f g ts us ts' us' x y x' y' e1 e2 k1 k2 q1 q2 h
        obtain ⟨rfl, s1, r1⟩ := inv ma e1 q1
        obtain ⟨rfl, s2, r2⟩ := inv mb e2 q2
        have hfg : g = f := by
          have := (sort_equality_same s1 s2).symm.trans q1; rw [q2] at this; cases this; rfl
        subst hfg
        obtain ⟨t, f'⟩ := h rfl rfl r1 r2
        by_cases hx : XEq O Ps a b
        · rw [decide_eq_true hx]
          have e := hch.eq _ _ _ _ ha hb hx
          rw [e1, e2] at e; cases e
          rw [k1] at k2; cases k2
          exact veq_wrap hO.toSoundRest (hne _) (t rfl)
        · rw [decide_eq_false hx]
          by_cases hcd : c' = d'
          · subst hcd
            refine veq_wrap hO.toSoundRest (hne _) (f' fun hq => hx (hab.2 ?_))
            rw [e1, e2]; exact .quot q1 hq
          · exact ev_const fun m => by simp only [ve_adt_none hO.toSoundRest (hne _), hcd, ite_false]
      cases la with
      | @shape _ c c' f _ _ x x' T e1 k1 q1 h1 l1 =>
        have zx := Nat.lt_of_lt_of_le (size_adt List.mem_cons_self) (Nat.le_of_lt_succ sa)
        cases lb with
        | @shape _ d d' g _ _ y y' T' e2 k2 q2 h2 l2 =>
          have zy := Nat.lt_of_lt_of_le (size_adt List.mem_cons_self) (Nat.le_of_lt_succ sb)
          refine fin e1 e2 k1 k2 q1 q2 fun hg ht r1 r2 => ?_
          subst hg ht
          rw [h1] at h2; cases h2
          have sx := hRS _ _ _ _ h1 r1
          have sy := hRS _ _ _ _ h1 r2
          obtain ⟨r2', a1, a2⟩ := lows_xeq_below hO hL hne hK N ih T x x' y y' zx zy sx sy l1 l2
          refine ⟨fun e => ?_, fun hn => ?_⟩
          · subst e
            cases a2.1 (xeq_refl hO hL sx)
            exact a1
          · cases r2' with
            | false => exact a1
            | true => exact absurd (hcongr _ _ _ _ _ q1 r1 r2 (a2.2 rfl)) hn
        | other e2 k2 q2 h2 l2 =>
          refine fin e1 e2 k1 k2 q1 q2 fun hg ht _ _ => ?_
          subst hg ht; rw [h1] at h2; cases h2
      | other e1 k1 q1 h1 l1 =>
        cases lb with
        | shape e2 k2 q2 h2 l2 =>
          refine fin e1 e2 k1 k2 q1 q2 fun hg ht _ _ => ?_
          subst hg ht; rw [h1] at h2; cases h2
        | other e2 k2 q2 h2 l2 =>
          refine fin e1 e2 k1 k2 q1 q2 fun hg ht r1 r2 => ?_
          subst hg ht
          exact ⟨fun e => by subst e; exact hJ1 _ _ _ _ _ h1 r1 l1 l2,
            fun hn => hJ2 _ _ _ _ _ _ _ q1 h1 r1 r2 l1 l2 hn⟩
  exact fun s tps a a' b b' => key (sizeOf a' + sizeOf b' + 1) s tps a a' b b' (by omega) (by omega)

end

end Inox.Quotient
