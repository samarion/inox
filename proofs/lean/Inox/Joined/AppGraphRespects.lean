/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Applications
import Inox.Rules.FRespectsGraph
import Inox.SameClosures

/-!
# The graph of the link answers equivalent arguments alike

`appGraph cd O R L C` answers equivalent arguments (`EVs`) with equivalent results
(`graphRespects_appGraph`), given three properties of its parameters. The theorem does not
depend on which codes `cd` the link uses.

* `hcd`: the codes give equivalent closures the same code (`CodesEV`).
* `hFn`: the lowering relates a value at a kind of closures `.fn h n` to the lowered values
  equivalent to its lowering (`FnVKEv`). The other kinds have this property already (`vk_ev`).
* `hMg`: the function that merges answers equivalent arguments alike.

With these, the dispatchers relate their arguments to the values of the input through their
kinds only. So they answer equivalent arguments with the same choice. The closures of the
lambdas capture equivalent values, so they are equivalent closures, of one code.
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false

open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Equivalent (EV EVs eqv_iff eqv_refl values_symm')
open Inox.FEquivalent (GraphRespects RL)

/-- The codes give equivalent closures the same code. -/
def CodesEV (cd : Value → Int) : Prop :=
  ∀ ps b e w, EV (.ClosureV ps b e) w → cd (.ClosureV ps b e) = cd w

/-- The lowering relates a value at a kind of closures to the lowered values equivalent to its
lowering. -/
def FnVKEv (K : Id → Option Id) (C : Codes) : Prop :=
  ∀ h n x v' w', VK K C (.fn h n) x v' → EV v' w' → VK K C (.fn h n) x w'

section Stability

private theorem vk_tuple_inv {K : Id → Option Id} {C : Codes} {ks : List LK} {v v' : Value}
    (h : VK K C (.tuple ks) v v') :
    ∃ vs vs', v = .TupleV vs ∧ v' = .TupleV vs' ∧ VKs K C ks vs vs' := by
  cases v <;> cases v' <;> first | exact ⟨_, _, rfl, rfl, h⟩ | simp [VK] at h

mutual
/-- `VK` is stable under `EV` on the lowered value, at every kind, given `FnVKEv`. -/
theorem vk_evF {K : Id → Option Id} {C : Codes} (hF : FnVKEv K C) :
    ∀ {k : LK} {v v' w' : Value}, VK K C k v v' → EV v' w' → VK K C k v w'
  | .tuple ks, _, _, _, hvk, hev => by
    obtain ⟨vs, vs', rfl, rfl, h⟩ := vk_tuple_inv hvk
    rw [EV, eqv_iff] at hev
    obtain ⟨ws', rfl, hevs⟩ := hev
    exact vks_evF hF h hevs
  | .fn h n, _, _, _, hvk, hev => hF h n _ _ _ hvk hev
  | .int, _, _, _, hvk, hev => Inox.Rules.vk_ev rfl hvk hev
  | .prim, _, _, _, hvk, hev => Inox.Rules.vk_ev rfl hvk hev
  | .any, _, _, _, hvk, hev => Inox.Rules.vk_ev rfl hvk hev
  | .data _, _, _, _, hvk, hev => Inox.Rules.vk_ev rfl hvk hev
  | .code _, _, _, _, hvk, hev => Inox.Rules.vk_ev rfl hvk hev
  | .wrap _, _, _, _, hvk, hev => Inox.Rules.vk_ev rfl hvk hev
  | .bool, _, _, _, hvk, hev => Inox.Rules.vk_ev rfl hvk hev
  | .set _, _, _, _, hvk, hev => Inox.Rules.vk_ev rfl hvk hev
  | .map _ _, _, _, _, hvk, hev => Inox.Rules.vk_ev rfl hvk hev
  | .mset _, _, _, _, hvk, hev => Inox.Rules.vk_ev rfl hvk hev
  | .bv _ _, _, _, _, hvk, hev => Inox.Rules.vk_ev rfl hvk hev
  | .char, _, _, _, hvk, hev => Inox.Rules.vk_ev rfl hvk hev
  | .real, _, _, _, hvk, hev => Inox.Rules.vk_ev rfl hvk hev
  | .unit, _, _, _, hvk, hev => Inox.Rules.vk_ev rfl hvk hev
  | .sbv _, _, _, _, hvk, hev => Inox.Rules.vk_ev rfl hvk hev
  | .fp _ _, _, _, _, hvk, hev => Inox.Rules.vk_ev rfl hvk hev
  | .rm, _, _, _, hvk, hev => Inox.Rules.vk_ev rfl hvk hev

/-- `VKs` is stable under `EVs` on the lowered values, at all kinds, given `FnVKEv`. -/
theorem vks_evF {K : Id → Option Id} {C : Codes} (hF : FnVKEv K C) :
    ∀ {ks : List LK} {vs vs' ws' : List Value}, VKs K C ks vs vs' → EVs vs' ws' →
      VKs K C ks vs ws'
  | [], [], [], [], _, _ => trivial
  | k :: ks, v :: vs, v' :: vs', w' :: ws', ⟨hv, hvs⟩, hev => by
    simp only [EVs, Inox.Equivalent.values_cons, Bool.and_eq_true] at hev
    exact ⟨vk_evF hF hv hev.1, vks_evF hF hvs hev.2⟩
  | [], [], [], _ :: _, _, hev | _ :: _, _ :: _, _ :: _, [], _, hev => by
    simp [EVs] at hev
  | [], _ :: _, _, _, h, _ | [], _, _ :: _, _, h, _
  | _ :: _, [], _, _, h, _ | _ :: _, _, [], _, h, _ => by
    simp [VKs] at h
end

end Stability

section Entries

private theorem ev_scalar_eq {v w : Value} (hs : Inox.Equivalent.scalar v = true) (h : EV v w) :
    w = v := by
  rcases Inox.Equivalent.eqv_scalar_or h with rfl | ⟨h1, _⟩
  · rfl
  · rw [hs] at h1; cases h1

private theorem ev_int_eq {i : Int} {w : Value} (h : EV (.IntV i) w) : w = .IntV i :=
  ev_scalar_eq rfl h

private theorem ev_not_int {v w : Value} (hv : ∀ j, v ≠ .IntV j) (h : EV v w) :
    ∀ j, w ≠ .IntV j := by
  rintro j rfl
  exact hv j (ev_int_eq (Inox.Equivalent.eqv_symm h))

private theorem evs_cons_inv {x : Value} {xs ys : List Value} (h : EVs (x :: xs) ys) :
    ∃ y ys', ys = y :: ys' ∧ EV x y ∧ EVs xs ys' := by
  cases ys with
  | nil => simp [EVs] at h
  | cons y ys' =>
    simp only [EVs, Inox.Equivalent.values_cons, Bool.and_eq_true] at h
    exact ⟨y, ys', rfl, h.1, h.2⟩

private theorem evs_nil_inv {ys : List Value} (h : EVs [] ys) : ys = [] := by
  cases ys with
  | nil => rfl
  | cons _ _ => simp [EVs] at h

private theorem forall₂_of_evs : ∀ {vs ws : List Value}, EVs vs ws → List.Forall₂ EV vs ws
  | [], ws, h => by obtain rfl := evs_nil_inv h; exact .nil
  | _ :: _, _, h => by
    obtain ⟨_, _, rfl, h1, h2⟩ := evs_cons_inv h
    exact .cons h1 (forall₂_of_evs h2)

/-- The dispatcher of the parameter types `Ts` answers equivalent arguments alike. -/
theorem appFun_ev {cd : Value → Int} {O : Oracle} {R : InputRead} {K : Id → Option Id} {C : Codes}
    {τ : List (Id × Id)} {fg cg : List (Ty × Id)} {Ts : List Ty} {U : Ty} (hF : FnVKEv K C)
    {vs ws : List Value} (h : EVs vs ws) :
    appFun cd O R K C τ fg cg Ts U vs = appFun cd O R K C τ fg cg Ts U ws := by
  cases vs with
  | nil => obtain rfl := evs_nil_inv h; rfl
  | cons a xs' =>
    obtain ⟨b, ys', rfl, hab, hxy⟩ := evs_cons_inv h
    by_cases ha : ∃ j, a = .IntV j
    · obtain ⟨j, rfl⟩ := ha
      obtain rfl := ev_int_eq hab
      simp only [appFun]
      split
      · refine dite_choose_congr (α := Value) (f := fun r => Result.Ok (lowerIn cd K τ U r)) ?_ _
        intro r
        exact ⟨fun ⟨xs, h1, h2⟩ => ⟨xs, vks_evF hF h1 hxy, h2⟩,
          fun ⟨xs, h1, h2⟩ => ⟨xs, vks_evF hF h1 (values_symm' hxy), h2⟩⟩
      · rfl
    · have ha' : ∀ j, a ≠ .IntV j := fun j e => ha ⟨j, e⟩
      have hb' := ev_not_int ha' hab
      cases a <;> cases b <;> simp_all [appFun]

private theorem isPrim_ev {v w : Value} (h : EV v w) :
    Inox.Encoded.IsPrim v = Inox.Encoded.IsPrim w ∧
      (Inox.Encoded.IsPrim v = true → v = w) := by
  refine Inox.Equivalent.eqv_elim (motive := fun a b =>
    Inox.Encoded.IsPrim a = Inox.Encoded.IsPrim b ∧ (Inox.Encoded.IsPrim a = true → a = b))
    v w h (fun _ _ => ⟨rfl, fun _ => rfl⟩) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals intros; exact ⟨rfl, fun h' => by cases h'⟩

private theorem evs_all_isPrim : ∀ {vs ws : List Value}, EVs vs ws →
    vs.all Inox.Encoded.IsPrim = ws.all Inox.Encoded.IsPrim ∧
      (vs.all Inox.Encoded.IsPrim = true → vs = ws)
  | [], ws, h => by obtain rfl := evs_nil_inv h; exact ⟨rfl, fun _ => rfl⟩
  | v :: vs, _, h => by
    obtain ⟨w, ws, rfl, h1, h2⟩ := evs_cons_inv h
    obtain ⟨e1, i1⟩ := isPrim_ev h1
    obtain ⟨e2, i2⟩ := evs_all_isPrim h2
    simp only [List.all_cons, Bool.and_eq_true]
    exact ⟨by rw [e1, e2], fun ⟨hx, hxs⟩ => by rw [i1 hx, i2 hxs]⟩

private theorem fpFn_prim_or_stuck (o : FpFn) (vs : List Value) :
    vs.all Inox.Encoded.IsPrim = true ∨ o.graph vs = .Stuck := by
  cases o <;> dsimp only [FpFn.graph] <;> repeat' split <;>
    first | (left; rfl) | (right; rfl)

private theorem fpFn_rl (o : FpFn) {vs ws : List Value} (h : EVs vs ws) :
    RL EV (o.graph vs) (o.graph ws) := by
  by_cases hp : vs.all Inox.Encoded.IsPrim = true
  · obtain rfl := (evs_all_isPrim h).2 hp
    exact Inox.FEquivalent.RL.refl_ev _
  · have hnw : ws.all Inox.Encoded.IsPrim ≠ true := by
      rw [← (evs_all_isPrim h).1]; exact hp
    rw [(fpFn_prim_or_stuck o vs).resolve_left hp, (fpFn_prim_or_stuck o ws).resolve_left hnw]
    exact Inox.FEquivalent.RL.refl_ev _

private theorem constG_rl {K V : Ty} {vs ws : List Value} (h : EVs vs ws) :
    RL EV (constG K V vs) (constG K V ws) := by
  cases vs with
  | nil => obtain rfl := evs_nil_inv h; exact Inox.FEquivalent.RL.refl_ev _
  | cons v vs1 =>
    obtain ⟨w, ws1, rfl, h1, h2⟩ := evs_cons_inv h
    cases vs1 with
    | nil =>
      obtain rfl := evs_nil_inv h2
      simp only [constG, RL, Inox.Equivalent.RR]
      exact Or.inr (Inox.Equivalent.ev_map' rfl rfl Inox.Equivalent.map_nil h1)
    | cons _ _ =>
      obtain ⟨_, _, rfl, _, _⟩ := evs_cons_inv h2
      exact Inox.FEquivalent.RL.refl_ev _

/-- Decoding the codes of equivalent captured values gives equivalent values. -/
theorem decArgs_ev (cd : Value → Int) :
    ∀ (fs : List Bool) {ws ws' : List Value}, List.Forall₂ EV ws ws' →
      List.Forall₂ EV (decArgs cd fs ws) (decArgs cd fs ws')
  | [], _, _, h => by simpa [decArgs] using h
  | _ :: _, [], [], .nil => by simp [decArgs]
  | f :: fs, w :: ws, w' :: ws', .cons hw hws => by
    by_cases hi : ∃ j, w = .IntV j
    · obtain ⟨j, rfl⟩ := hi
      obtain rfl := ev_int_eq hw
      cases f
      · exact .cons hw (decArgs_ev cd fs hws)
      · exact .cons (eqv_refl _) (decArgs_ev cd fs hws)
    · have hi' : ∀ j, w ≠ .IntV j := fun j e => hi ⟨j, e⟩
      have hb' := ev_not_int hi' hw
      have e1 : decArgs cd (f :: fs) (w :: ws) = w :: decArgs cd fs ws := by
        cases f <;> cases w <;> simp_all [decArgs]
      have e2 : decArgs cd (f :: fs) (w' :: ws') = w' :: decArgs cd fs ws' := by
        cases f <;> cases w' <;> simp_all [decArgs]
      rw [e1, e2]
      exact .cons hw (decArgs_ev cd fs hws)

/-- The codes of the closures of a lambda where its captured variables have equivalent values
are equal. -/
theorem cd_capEnv_eq {cd : Value → Int} (hcd : CodesEV cd) (ps : List Param) (b : Expr)
    (xs : List Id) {ws ws' : List Value} (h : List.Forall₂ EV ws ws') :
    cd (.ClosureV ps b (.Env [] (capEnv ps b xs ws))) =
      cd (.ClosureV ps b (.Env [] (capEnv ps b xs ws'))) :=
  hcd _ _ _ _ (Inox.Classes.ev_closure_zip ps b [] xs h)

end Entries

/-- The functions that the link adds answer equivalent arguments alike, given the codes and the
merge do. -/
theorem graphRespects_mergeGraph {cd : Value → Int} {L : Link} (hcd : CodesEV cd)
    (hMg : ∀ vs ws, EVs vs ws → RL EV (Inox.MergeFn.mergeG vs) (Inox.MergeFn.mergeG ws)) :
    GraphRespects (mergeGraph cd L) := by
  intro g fn hf vs ws hevs
  have hev2 := forall₂_of_evs hevs
  unfold mergeGraph at hf
  split at hf
  · cases hf; exact hMg vs ws hevs
  split at hf
  · cases hf; exact Inox.FEquivalent.RL.refl_ev _
  split at hf
  · cases hf; exact constG_rl hevs
  split at hf
  · cases hf
    dsimp only
    rw [cd_capEnv_eq hcd _ _ _ hev2]
    exact Inox.FEquivalent.RL.refl_ev _
  split at hf
  · cases hf; exact fpFn_rl _ hevs
  split at hf
  · cases hf
    dsimp only
    rw [cd_capEnv_eq hcd _ _ _ (decArgs_ev cd _ hev2)]
    exact Inox.FEquivalent.RL.refl_ev _
  · cases hf

/-- The graph of the link answers equivalent arguments with equivalent results, given that the
codes give equivalent closures the same code (`hcd`), that the lowering relates a value at a
kind of closures to the lowered values equivalent to its lowering (`hFn`), and that the merge
answers equivalent arguments alike (`hMg`). -/
theorem graphRespects_appGraph {cd : Value → Int} {O : Oracle} {R : InputRead} {L : Link}
    {C : Codes} (hcd : CodesEV cd) (hFn : FnVKEv (L.sig R).ctors C)
    (hMg : ∀ vs ws, EVs vs ws → RL EV (Inox.MergeFn.mergeG vs) (Inox.MergeFn.mergeG ws)) :
    GraphRespects (appGraph cd O R L C) := by
  intro g fn hf vs ws hevs
  unfold appGraph at hf
  split at hf
  · cases hf
    rw [appFun_ev hFn hevs]
    exact Inox.FEquivalent.RL.refl_ev _
  split at hf
  · cases hf; exact Inox.FEquivalent.RL.refl_ev _
  · exact graphRespects_mergeGraph hcd hMg g fn hf vs ws hevs

end Inox.Joined
