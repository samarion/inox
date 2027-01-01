/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Read
public import Inox.Mathlib.Forall2
import all Inox.Reading
import all Inox.Semantics

@[expose] public section

/-!
# The reader reads the variables whose types it records at the types without refinements

`ReadsVars` ([`FunTysTyped.lean`](FunTysTyped.lean)) asks of the input as the reader gives it that each
variable whose declared type it records is read at the type `varTy` of that type. This file proves it
of `readInput`, where the names of the variables and of the uninterpreted functions of the printed
input are distinct.

- `readSortTy_erase`: the types that `readSortTy` reads a sort as at two fuels have the same erasure.
-/

namespace Inox.Input

open Inox.Semantics Logos

theorem mapM_forall₂' {α β : Type} {f : α → Option β} : ∀ {xs : List α} {ys : List β},
    xs.mapM f = some ys → List.Forall₂ (fun x y => f x = some y) xs ys
  | [], ys, h => by simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h; exact .nil
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, hy, zs, hzs, rfl⟩ := h
    exact .cons hy (mapM_forall₂' hzs)

theorem erase_all_of_forall₂ : ∀ {Ts Us : List Ty},
    List.Forall₂ (fun T U => erase T = erase U) Ts Us → erase_all Ts = erase_all Us
  | [], [], _ => rfl
  | _ :: _, _ :: _, .cons h hs => by simp only [erase_all, h, erase_all_of_forall₂ hs]

theorem mapM_rel {α α' β β' : Type} {f : α → Option β} {g : α' → Option β'} {Rin : α → α' → Prop}
    {Rout : β → β' → Prop} (hR : ∀ x x' y y', Rin x x' → f x = some y → g x' = some y' → Rout y y') :
    ∀ {xs xs' ys ys'}, List.Forall₂ Rin xs xs' → xs.mapM f = some ys → xs'.mapM g = some ys' →
      List.Forall₂ Rout ys ys'
  | [], [], ys, ys', .nil, h, h' => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h h'; subst h h'; exact .nil
  | _ :: _, _ :: _, ys, ys', .cons hx hxs, h, h' => by
    simp only [List.mapM_cons, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h h'
    obtain ⟨y, hy, zs, hzs, rfl⟩ := h
    obtain ⟨y', hy', zs', hzs', rfl⟩ := h'
    exact .cons (hR _ _ _ _ hx hy hy') (mapM_rel hR hxs hzs hzs')

theorem forall₂_self {α : Type} : ∀ (xs : List α), List.Forall₂ (· = ·) xs xs
  | [] => .nil
  | _ :: xs => .cons rfl (forall₂_self xs)

theorem erase_params_of_forall₂ : ∀ {ps qs : List Param},
    List.Forall₂ (fun p q => match p, q with | .Param _ a, .Param _ b => erase a = erase b) ps qs →
      erase_params ps = erase_params qs
  | [], [], _ => rfl
  | .Param _ _ :: _, .Param _ _ :: _, .cons h hs => by
    simp only [erase_params] at h ⊢; rw [h, erase_params_of_forall₂ hs]

theorem all_fst_of_forall₂ {α β : Type} {R : α × β → α × β → Prop} (hR : ∀ p q, R p q → p.1 = q.1)
    (g : α → Bool) : ∀ {xs ys : List (α × β)}, List.Forall₂ R xs ys →
      (xs.all fun x => g x.1) = (ys.all fun x => g x.1)
  | [], [], _ => rfl
  | _ :: _, _ :: _, .cons h hs => by simp only [List.all_cons, hR _ _ h, all_fst_of_forall₂ hR g hs]

set_option maxHeartbeats 4000000 in
/-- The types that `readSortTy` and `readElemTy` read a sort as at two fuels have the same erasure: the
fuel only decides whether the reading goes through, and the predicates of refinements, which erasure
drops. -/
theorem readSortTy_erase (c : Ctx) (B : List String) : ∀ n,
    (∀ m s T T', readSortTy c B n s = some T → readSortTy c B m s = some T' → erase T = erase T') ∧
    (∀ m s T T', readElemTy c B n s = some T → readElemTy c B m s = some T' → erase T = erase T')
  | 0 => ⟨fun _ _ _ _ h => by simp [readSortTy] at h, fun _ _ _ _ h => by simp [readElemTy] at h⟩
  | n + 1 => by
    obtain ⟨ihS, ihE⟩ := readSortTy_erase c B n
    refine ⟨fun m s T T' h1 h2 => ?_, fun m s T T' h1 h2 => ?_⟩
    · cases m with
      | zero => simp [readSortTy] at h2
      | succ m =>
        simp only [readSortTy] at h1 h2
        split at h1 <;> simp_all
        all_goals try simp only [Option.bind_eq_some_iff, Option.some.injEq] at h1 h2
        all_goals try first
          | (obtain ⟨a, ha, b, -, rfl⟩ := h1
             obtain ⟨a', ha', b', -, rfl⟩ := h2
             simp only [erase]; exact ihS _ _ _ _ ha ha')
          | (obtain ⟨a, ha, b, hb, rfl⟩ := h1
             obtain ⟨a', ha', b', hb', rfl⟩ := h2
             simp only [erase, ihS _ _ _ _ ha ha', ihS _ _ _ _ hb hb'])
          | (obtain ⟨a, ha, rfl⟩ := h1
             obtain ⟨a', ha', rfl⟩ := h2
             first | (simp only [erase, ihS _ _ _ _ ha ha']) | (simp only [erase, ihE _ _ _ _ ha ha']))
        case h_15 =>
          obtain ⟨cs, hcs, h1⟩ := h1
          obtain ⟨cs', hcs', h2⟩ := h2
          have hR : List.Forall₂ (fun p q : Option String × Ty => p.1 = q.1 ∧ erase p.2 = erase q.2) cs cs' :=
            mapM_rel (fun x x' y y' (hx : x = x') h h' => by
              subst hx
              split at h <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at h h'
              all_goals first
                | (obtain ⟨a, ha, rfl⟩ := h; obtain ⟨a', ha', rfl⟩ := h'; exact ⟨rfl, ihS _ _ _ _ ha ha'⟩)
                | (obtain ⟨a, ha, q, -, rfl⟩ := h; obtain ⟨a', ha', q', -, rfl⟩ := h'
                   exact ⟨rfl, by simp only [erase]; exact ihS _ _ _ _ ha ha'⟩)) (forall₂_self _) hcs hcs'
          have hRr := List.forall₂_reverse_iff.2 hR
          generalize cs.reverse = r at h1 hRr
          generalize cs'.reverse = r' at h2 hRr
          cases hRr with
          | nil =>
            simp only [Option.some.injEq] at h1 h2
            subst h1 h2; rfl
          | cons hx hrest =>
            rename_i p q rest rest'
            obtain ⟨o, U⟩ := p
            obtain ⟨o', U'⟩ := q
            obtain ⟨ho, hU⟩ := hx
            simp only at h1 h2 ho hU
            rw [all_fst_of_forall₂ (fun _ _ h => h.1) Option.isNone hrest] at h1
            split at h1
            · next hall =>
              simp only [hall, ite_true, Option.some.injEq] at h1 h2
              subst h1 h2
              simp only [erase]
              congr 1
              exact erase_all_of_forall₂ (List.forall₂_map_left_iff.2
                (List.forall₂_map_right_iff.2 (hR.imp fun _ _ h => h.2)))
            · next hall =>
              simp only [hall, Bool.false_eq_true, ite_false, Option.bind_eq_some_iff,
                Option.some.injEq] at h1 h2
              obtain ⟨ps, hps, rfl⟩ := h1
              obtain ⟨ps', hps', rfl⟩ := h2
              simp only [erase]
              rw [erase_params_of_forall₂ (mapM_rel (fun x x' y y' hxx hy hy' => ?_)
                (List.forall₂_reverse_iff.2 hrest) hps hps'), hU]
              obtain ⟨o1, T1⟩ := x
              obtain ⟨o2, T2⟩ := x'
              obtain ⟨ho, he⟩ := hxx
              simp only at ho he
              subst ho
              cases o1 with
              | none => simp at hy
              | some z =>
                simp only [Option.some.injEq] at hy hy'
                subst hy hy'
                exact he
        case h_16 =>
          split at h1
          · next hn =>
            simp only [hn, ite_true, Option.bind_eq_some_iff, Option.some.injEq] at h1 h2
            obtain ⟨ps, hps, u, hu, U, hU, rfl⟩ := h1
            obtain ⟨ps', hps', u', hu', U', hU', rfl⟩ := h2
            rw [hu] at hu'
            cases hu'
            simp only [erase]
            rw [erase_params_of_forall₂ (mapM_rel (fun x x' y y' (hx : x = x') hy hy' => ?_)
              (forall₂_self _) hps hps'), ihS _ _ _ _ hU hU']
            subst hx
            split at hy <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at hy hy'
            all_goals first
              | (obtain ⟨a, ha, rfl⟩ := hy; obtain ⟨a', ha', rfl⟩ := hy'; exact ihS _ _ _ _ ha ha')
              | (obtain ⟨a, ha, q, -, rfl⟩ := hy; obtain ⟨a', ha', q', -, rfl⟩ := hy'
                 exact (by simp only [erase]; exact ihS _ _ _ _ ha ha'))
              | simp at hy
          · next hn =>
            simp only [hn, Bool.false_eq_true, ite_false, Option.bind_eq_some_iff] at h1 h2
            obtain ⟨Ts, hTs, h1⟩ := h1
            obtain ⟨Ts', hTs', h2⟩ := h2
            have hR := mapM_rel (Rout := fun T T' => erase T = erase T')
              (fun x x' y y' (hx : x = x') hy hy' => by subst hx; exact ihS _ _ _ _ hy hy')
              (forall₂_self _) hTs hTs'
            have hRr := List.forall₂_reverse_iff.2 hR
            generalize Ts.reverse = r at h1 hRr
            generalize Ts'.reverse = r' at h2 hRr
            cases hRr with
            | nil => simp at h1
            | cons hx hrest =>
              simp only [Option.some.injEq] at h1 h2
              subst h1 h2
              simp only [erase]
              rw [erase_all_of_forall₂ (List.forall₂_reverse_iff.2 hrest), hx]
        case h_17 =>
          obtain ⟨as, has, rfl⟩ := h1
          obtain ⟨-, as', has', rfl⟩ := h2
          simp only [erase]
          congr 1
          exact erase_all_of_forall₂ (mapM_rel (fun x x' y y' (hx : x = x') hy hy' => by
            subst hx
            split at hy <;> split at hy' <;>
              first | exact ihE _ _ _ _ hy hy' | exact ihS _ _ _ _ hy hy' | contradiction)
            (forall₂_self _) has has')
    · cases m with
      | zero => simp [readElemTy] at h2
      | succ m =>
        simp only [readElemTy] at h1 h2
        split at h1 <;> simp_all
        · split at h1
          · next ho =>
            simp only [ho, ite_true, Option.bind_eq_some_iff, Option.some.injEq] at h1 h2
            obtain ⟨as, has, rfl⟩ := h1
            obtain ⟨as', has', rfl⟩ := h2
            simp only [erase]
            exact congrArg _ (erase_all_of_forall₂ (mapM_rel (fun x x' y y' (hx : x = x') hy hy' => by
              subst hx; exact ihE _ _ _ _ hy hy') (forall₂_self _) has has'))
          · next ho =>
            simp only [ho, Bool.false_eq_true, ite_false] at h2
            exact ihS _ _ _ _ h1 h2
        · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h1 h2
          obtain ⟨a, ha, q, -, rfl⟩ := h1
          obtain ⟨a', ha', q', -, rfl⟩ := h2
          simp only [erase]
          exact ihE _ _ _ _ ha ha'
        · exact ihS _ _ _ _ h1 h2

end Inox.Input
