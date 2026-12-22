import Inox.Joined.LamTREval
import Inox.Joined.LamExtCodes

/-!
# Function values of integers and Booleans at their types

Substitutions and erasure leave the integer and Boolean types alone, values related there are the
same (`relL_ib`), and closures that eventually give the same integers or Booleans at integer and
Boolean arguments are related at their type (`tr_fo_ib`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

theorem tsubst_ib (σ : Id → Option Ty) {T : Ty} (h : intOrBool T = true) :
    Inox.Local.tsubst σ T = T := by
  cases T <;> simp_all [intOrBool, Inox.Local.tsubst]

theorem tsubsts_ib (σ : Id → Option Ty) : ∀ {Ts : List Ty}, (∀ T ∈ Ts, intOrBool T = true) →
    Ts.map (Inox.Local.tsubst σ) = Ts
  | [], _ => rfl
  | T :: Ts, h => by
    rw [List.map_cons, tsubst_ib σ (h T (.head _)), tsubsts_ib σ fun U hU => h U (.tail _ hU)]

theorem esubst_ib (σ : Id → Option Ty) {T : Ty} (h : intOrBool T = true) : esubst σ T = T := by
  cases T <;> simp_all [intOrBool, esubst, erase, Inox.Local.tsubst]

theorem esubsts_ib (σ : Id → Option Ty) : ∀ {Ts : List Ty}, (∀ T ∈ Ts, intOrBool T = true) →
    Ts.map (esubst σ) = Ts
  | [], _ => rfl
  | T :: Ts, h => by
    rw [List.map_cons, esubst_ib σ (h T (.head _)), esubsts_ib σ fun U hU => h U (.tail _ hU)]

theorem erase_all_ibs : ∀ {Ts : List Ty}, (∀ T ∈ Ts, intOrBool T = true) → erase_all Ts = Ts
  | [], _ => rfl
  | T :: Ts, h => by
    have hT := h T (.head _)
    rw [erase_all_cons, erase_all_ibs fun U hU => h U (.tail _ hU)]
    cases T <;> simp_all [intOrBool]

section
variable {O : Oracle} {P : Program}

theorem trl_of_ibv : ∀ {Ts : List Ty} {xs : List Value}, List.Forall₂ IBV Ts xs → TRL O P Ts xs xs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (.base (ibv_baseV h)) (trl_of_ibv t)

theorem ibv_of_baseV {T : Ty} (hT : intOrBool T = true) {v : Value} (h : baseV T v = true) :
    IBV T v := by
  cases T <;> cases v <;> simp_all [intOrBool, baseV, IBV]

/-- At integer and Boolean types, values related at a level are the same integers and Booleans. -/
theorem relL_ib {j : Nat} : ∀ {Ts : List Ty} {xs ys : List Value}, (∀ T ∈ Ts, intOrBool T = true) →
    RelL (TRk O P j) Ts xs ys → ys = xs ∧ List.Forall₂ IBV Ts xs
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
          simp_all [canonP]
      subst hxy
      exact ⟨rfl, .cons (ibv_of_baseV hT0 hb') ht⟩
    | _ => simp_all [intOrBool]

open Classical in
/-- Closures that eventually give the same integers or Booleans at integer and Boolean arguments
are related at their function type. -/
theorem tr_fo_ib {Ts : List Ty} {U : Ty} {f g : Value} (hTs : ∀ T ∈ Ts, intOrBool T = true)
    (hF : ∀ n xs r, List.Forall₂ IBV Ts xs → apply O P true n f xs = .Ok r → IBV U r)
    (hag : ∀ n xs r, List.Forall₂ IBV Ts xs → apply O P true n f xs = .Ok r →
      ∃ N, ∀ m, N ≤ m → apply O P true m g xs = .Ok r)
    (hf : ∃ ps b env, f = .ClosureV ps b env) (hg : ∃ ps b env, g = .ClosureV ps b env) :
    TR O P (.FunctionType Ts U) f g :=
  .fo (fun d j hj xs ys hxy n r hr => by
      rw [rk_lt hj] at hxy ⊢
      obtain ⟨hyx, hib⟩ := relL_ib hTs hxy
      obtain ⟨N, hN⟩ := hag n xs r hib hr
      refine ⟨N, r, ?_, fun m hm => by rw [hyx]; exact hN m hm⟩
      rw [trk_def]; exact .base (ibv_baseV (hF n xs r hib hr)))
    (fun _ _ _ r => r)
    (fun n xs ys r => if h : (∀ j, RelL (TRk O P j) Ts xs ys) ∧ apply O P true n f xs = .Ok r then
      Classical.choose (hag n xs r (relL_ib hTs (h.1 0)).2 h.2) else 0)
    (fun n xs ys r hxy hr => .base (ibv_baseV (hF n xs r (relL_ib hTs (hxy 0)).2 hr)))
    (fun n xs ys r hxy hr m hm => by
      have h : (∀ j, RelL (TRk O P j) Ts xs ys) ∧ apply O P true n f xs = .Ok r := ⟨hxy, hr⟩
      simp only [dite_eq_left h] at hm
      rw [(relL_ib hTs (hxy 0)).1]
      exact Classical.choose_spec (hag n xs r (relL_ib hTs (h.1 0)).2 h.2) m hm)
    hf hg

end
end Inox.Joined
