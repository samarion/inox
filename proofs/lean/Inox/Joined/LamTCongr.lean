module

public import Inox.Joined.LamTREval
public import Inox.Joined.IbValues
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# Function values of integers and Booleans at their types

Substitutions and erasure leave the integer and Boolean types alone, values related there are the
same (`relL_ib`), and closures that eventually give the same integers or Booleans at integer and
Boolean arguments are related at their type (`tr_fo_ib`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

theorem erase_all_ibs : ∀ {Ts : List Ty}, (∀ T ∈ Ts, intOrBool T = true) → erase_all Ts = Ts
  | [], _ => rfl
  | T :: Ts, h => by
    have hT := h T (.head _)
    rw [erase_all_cons, erase_all_ibs fun U hU => h U (.tail _ hU)]
    cases T <;> simp_all [intOrBool]

section
variable {O : Oracle} {P : Program}

theorem ibv_of_baseV {T : Ty} (hT : intOrBool T = true) {v : Value} (h : baseV T v = true) :
    IBV T v := by
  cases T <;> cases v <;> simp_all [intOrBool, baseV, IBV]

/-- At integer and Boolean types, values related at a level are the same integers and Booleans. -/
theorem relL_ib {V : Oracle → Prop} {j : Nat} : ∀ {Ts : List Ty} {xs ys : List Value}, (∀ T ∈ Ts, intOrBool T = true) →
    RelL (TRk V P j) Ts xs ys → ys = xs ∧ List.Forall₂ IBV Ts xs
  | [], [], [], _, _ => ⟨rfl, .nil⟩
  | [], _ :: _, _, _, h | [], [], _ :: _, _, h => by simp [RelL] at h
  | _ :: _, [], _, _, h | _ :: _, _ :: _, [], _, h => by simp [RelL] at h
  | T :: Ts, x :: xs, y :: ys, hT, ⟨h, t⟩ => by
    have hT0 := hT T (.head _)
    obtain ⟨rfl, ht⟩ := relL_ib (fun U hU => hT U (.tail _ hU)) t
    rw [trk_def] at h
    cases h with
    | base hb => exact ⟨rfl, .cons (ibv_of_baseV hT0 hb) ht⟩
    | perm _ ha hb hc =>
      have hb' : baseV T y = true := by
        cases T <;> simp only [intOrBool, Bool.false_eq_true] at hT0 <;> simpa only [valTy] using hb
      have hxy : x = y := by
        cases T <;> simp only [intOrBool, Bool.false_eq_true] at hT0 <;>
          (cases x <;> simp [valTy, baseV] at ha) <;> (cases y <;> simp [valTy, baseV] at hb) <;>
          simp_all [canonD]
      subst hxy
      exact ⟨rfl, .cons (ibv_of_baseV hT0 hb') ht⟩
    | _ => simp_all [intOrBool]

/-- Closures that, with every oracle of `Ws`, eventually give the same integers or Booleans at
integer and Boolean arguments are related at their function type. -/
theorem tr_fo_ib {Ws : Oracle → Prop} {Ts : List Ty} {U : Ty} {f g : Value}
    (hTs : ∀ T ∈ Ts, intOrBool T = true)
    (hF : ∀ W, Ws W → ∀ n xs r, List.Forall₂ IBV Ts xs →
      (apply W P true n f xs = .Ok r ∨ apply W P true n g xs = .Ok r) → IBV U r)
    (hag : ∀ W, Ws W → ∀ n xs r, List.Forall₂ IBV Ts xs →
      (apply W P true n f xs = .Ok r → ∃ N, ∀ m, N ≤ m → apply W P true m g xs = .Ok r) ∧
      (apply W P true n g xs = .Ok r → ∃ N, ∀ m, N ≤ m → apply W P true m f xs = .Ok r))
    (hf : ∃ ps b env, f = .ClosureV ps b env) (hg : ∃ ps b env, g = .ClosureV ps b env) :
    TR Ws P (.FunctionType Ts U) f g := by
  have ib : ∀ {V : Oracle → Prop} {xs ys : List Value}, (∀ j, RelL (TRk V P j) Ts xs ys) →
      ys = xs ∧ List.Forall₂ IBV Ts xs := fun h => relL_ib hTs (h 0)
  have h1 : ∀ (V : Oracle → Prop) W n xs ys r, ∃ N, (∀ W, V W → Ws W) → V W →
      (∀ j, RelL (TRk V P j) Ts xs ys) → apply W P true n f xs = .Ok r →
      ∀ m, N ≤ m → apply W P true m g ys = .Ok r := fun V W n xs ys r => by
    by_cases h : (∀ W, V W → Ws W) ∧ V W ∧ (∀ j, RelL (TRk V P j) Ts xs ys) ∧
        apply W P true n f xs = .Ok r
    · obtain ⟨hV, hW, hxy, hr⟩ := h
      obtain ⟨rfl, hx⟩ := ib hxy
      obtain ⟨N, hN⟩ := (hag W (hV W hW) n _ r hx).1 hr
      exact ⟨N, fun _ _ _ _ => hN⟩
    · exact ⟨0, fun a b c d => absurd ⟨a, b, c, d⟩ h⟩
  have h2 : ∀ (V : Oracle → Prop) W n xs ys r, ∃ N, (∀ W, V W → Ws W) → V W →
      (∀ j, RelL (TRk V P j) Ts xs ys) → apply W P true n g ys = .Ok r →
      ∀ m, N ≤ m → apply W P true m f xs = .Ok r := fun V W n xs ys r => by
    by_cases h : (∀ W, V W → Ws W) ∧ V W ∧ (∀ j, RelL (TRk V P j) Ts xs ys) ∧
        apply W P true n g ys = .Ok r
    · obtain ⟨hV, hW, hxy, hr⟩ := h
      obtain ⟨rfl, hx⟩ := ib hxy
      obtain ⟨N, hN⟩ := (hag W (hV W hW) n _ r hx).2 hr
      exact ⟨N, fun _ _ _ _ => hN⟩
    · exact ⟨0, fun a b c d => absurd ⟨a, b, c, d⟩ h⟩
  choose N1 h1 using h1
  choose N2 h2 using h2
  refine .fo (fun d V hV j hj xs ys hxy W hW n r => ?_) (fun _ _ _ _ _ r => r) N1
    (fun V W n xs ys r hV hW hxy hr =>
      .base (ibv_baseV (hF W (hV W hW) n xs r (ib hxy).2 (.inl hr)))) h1
    (fun _ _ _ _ _ r => r) N2 (fun V W n xs ys r hV hW hxy hr => ?_) h2 hf hg
  · rw [rk_lt hj] at hxy ⊢
    obtain ⟨rfl, hx⟩ := relL_ib hTs hxy
    have hb : ∀ {r}, IBV U r → TRk V P j U r r := fun h => by
      rw [trk_def]; exact .base (ibv_baseV h)
    exact ⟨fun hr => let ⟨N, hN⟩ := (hag W (hV W hW) n _ r hx).1 hr
        ⟨N, r, hb (hF W (hV W hW) n _ r hx (.inl hr)), hN⟩,
      fun hr => let ⟨N, hN⟩ := (hag W (hV W hW) n _ r hx).2 hr
        ⟨N, r, hb (hF W (hV W hW) n _ r hx (.inr hr)), hN⟩⟩
  · obtain ⟨rfl, hx⟩ := ib hxy
    exact .base (ibv_baseV (hF W (hV W hW) n _ r hx (.inr hr)))

end
end Inox.Joined
