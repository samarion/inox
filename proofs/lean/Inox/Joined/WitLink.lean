/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.DiffArgs
import Inox.Lowered.EqKinds
import Inox.Lowered.Mk
import Inox.Reached.Steps
import Inox.Joined.Names

/-!
# Witnesses with failures at linked arguments

Two function values of the input that differ at some arguments (`PDiff`) are read by the query as
closures that differ at the lowerings of these arguments, as `WitVF` asks: one has a value and the
other has none, or both have values of distinct SMT values (`witF_apps`). This asks of the kinds of
the arguments only that they are those of the parameters of the functions that the closures call, and
of the kind of the results that the lowering keeps its equality (`EqK`), at a type whose values the
query compares (`EqTy`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes Inox.Lowered

/-- The closure that a function value is lowered to calls the function of its kind at the code of
the function value. -/
theorem vk_fn_inv {K : Id → Option Id} {C : Codes} {CT : DCodes} {h : Id} {n : Nat}
    {ps : List Param} {b : Expr} {e : Env} {v' : Value}
    (hv : VK K C (.fn h n) (.ClosureV ps b e) v' CT) :
    ∃ j qs B, codesAt CT h C j = some B ∧ B (.ClosureV ps b e) ∧ v' = mkClo h qs j ∧
      (param_ids qs).Nodup ∧ (param_ids qs).length = n := by
  simp only [VK] at hv
  obtain ⟨j, qs, hr, rfl, hnd, hlen⟩ := hv
  cases hr with
  | code hj hb => exact ⟨j, qs, _, hj, hb, rfl, hnd, hlen⟩

/-- Values of the kinds `ks`, each with its lowering, are a tuple of these kinds with its. -/
theorem tuple_of_kinds {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {CT : DCodes} :
    ∀ {ks : List LK} {xs xs' : List Value}, xs.length = ks.length → xs'.length = ks.length →
      (∀ (i : Nat) (k : LK) (x x' : Value), ks[i]? = some k → xs[i]? = some x → xs'[i]? = some x' →
        Inox.Lowered.Has T Cd k x ∧ VK K C k x x' CT) →
      Inox.Lowered.Has T Cd (.tuple ks) (.TupleV xs) ∧ VKs K C ks xs xs' CT
  | [], [], [], _, _, _ => ⟨.tupleNil, by simp [VKs]⟩
  | k :: ks, x :: xs, x' :: xs', h1, h2, h => by
    obtain ⟨a, b⟩ := h 0 k x x' rfl rfl rfl
    obtain ⟨c, d⟩ := tuple_of_kinds (T := T) (Cd := Cd) (K := K) (C := C) (CT := CT)
      (ks := ks) (xs := xs) (xs' := xs') (by simpa using h1) (by simpa using h2)
      fun i k x x' p q r => h (i + 1) k x x' p q r
    exact ⟨.tupleCons a c, by simp only [VKs]; exact ⟨b, d⟩⟩
  | [], _ :: _, _, h, _, _ | [], _, _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _, _ | _ :: _, _, [], _, h, _ => by simp at h

/-- How the graph `G` answers the applications of the function values that the function `h` is
called for, at arguments of the kinds `ks` and with results of the kind `k`: it has a value of the
code of a function value and of the lowerings of arguments exactly where the application has one,
and its value is the lowering of that of the application. -/
def AppsBoth (G : Graph) (O : Oracle) (Ps : Program) (K : Id → Option Id)
    (T : Id → Option (Id × List Ty × List LK)) (C : Codes) (Cd : Id → Value → Prop) (CT : DCodes)
    (h : Id) (ks : List LK) (k : LK) : Prop :=
  ∀ w, Cd h w → ∀ j B, codesAt CT h C j = some B → B w → ∀ xs xs',
    Inox.Lowered.Has T Cd (.tuple ks) (.TupleV xs) → VKs K C ks xs xs' CT →
    ∃ gg, G h = some gg ∧
      (∀ q, gg (.IntV j :: xs') = .Ok q → ∃ n v, apply O Ps true n w xs = .Ok v) ∧
      ∀ n v, apply O Ps true n w xs = .Ok v → Inox.Lowered.Has T Cd k v ∧
        ∃ v', VK K C k v v' CT ∧ gg (.IntV j :: xs') = .Ok v'

/-- Function values that differ at arguments (`PDiff`) are lowered to closures that differ at the
lowerings of the arguments. -/
theorem witF_apps {G : Graph} {O : Oracle} (hO : O.Sound) {Ps P : Program} {K : Id → Option Id}
    {T : Id → Option (Id × List Ty × List LK)} {C : Codes} {Cd : Id → Value → Prop} {CT : DCodes}
    {D : List Data} (hD : DataOk D) (hPD : ProgData D P) {ks : List LK} {k : LK} {h1 h2 : Id}
    (hA1 : AppsBoth G O Ps K T C Cd CT h1 ks k) (hA2 : AppsBoth G O Ps K T C Cd CT h2 ks k)
    (hEq : EqK O Ps P T Cd K C CT k) {U : Ty} (hU : EqTy D U)
    (hr1 : ∀ gg vs v, G h1 = some gg → gg vs = .Ok v → HasV D v U)
    (hr2 : ∀ gg vs v, G h2 = some gg → gg vs = .Ok v → HasV D v U)
    {fv gv fv' gv' : Value} {n1 n2 : Nat} (hn1 : n1 = ks.length) (hn2 : n2 = ks.length)
    (hfc : ∃ ps b e, fv = .ClosureV ps b e) (hgc : ∃ ps b e, gv = .ClosureV ps b e)
    (hf : Inox.Lowered.Has T Cd (.fn h1 n1) fv) (hg : Inox.Lowered.Has T Cd (.fn h2 n2) gv)
    (hfk : VK K C (.fn h1 n1) fv fv' CT) (hgk : VK K C (.fn h2 n2) gv gv' CT)
    {xs xs' : List Value} (hlen : xs'.length = ks.length)
    (hxs : Inox.Lowered.Has T Cd (.tuple ks) (.TupleV xs)) (hvk : VKs K C ks xs xs' CT)
    (hd : PDiff O Ps fv gv xs) :
    (Fails G O P fv' xs' ∧ ¬Fails G O P gv' xs') ∨ (¬Fails G O P fv' xs' ∧ Fails G O P gv' xs') ∨
      ∃ n x m y, fapply G O P n fv' xs' = .Ok x ∧ fapply G O P m gv' xs' = .Ok y ∧
        trV D x ≠ trV D y := by
  -- each closure has a value exactly where its function value has one, the lowering of it
  have key : ∀ {h : Id} {n : Nat} {w w' : Value}, AppsBoth G O Ps K T C Cd CT h ks k →
      (∀ gg vs v, G h = some gg → gg vs = .Ok v → HasV D v U) → n = ks.length →
      (∃ ps b e, w = .ClosureV ps b e) → Inox.Lowered.Has T Cd (.fn h n) w →
      VK K C (.fn h n) w w' CT →
      (∀ m q, fapply G O P m w' xs' = .Ok q → ∃ v, Has O Ps w xs v) ∧
      ∀ v, Has O Ps w xs v → Inox.Lowered.Has T Cd k v ∧
        ∃ v', VK K C k v v' CT ∧ fapply G O P 2 w' xs' = .Ok v' ∧ HasV D v' U := by
    intro h n w w' hA hr hn hc hw hwk
    obtain ⟨ps, b, e, rfl⟩ := hc
    obtain ⟨j, qs, B, hj, hB, rfl, hnd, hl⟩ := vk_fn_inv hwk
    have hcd : Cd h (.ClosureV ps b e) := by cases hw; assumption
    obtain ⟨gg, hgg, hback, hfwd⟩ := hA _ hcd j B hj hB xs xs' hxs hvk
    have hl' : (param_ids qs).length = xs'.length := by omega
    refine ⟨fun m q hq => ?_, fun v ⟨m, hv⟩ => ?_⟩
    · rw [fapply_mkClo hgg hnd j hl' (fapply_mkClo_fuel hq)] at hq
      obtain ⟨m', v, hv⟩ := hback q hq
      exact ⟨v, m', hv⟩
    · obtain ⟨hk, v', hv', hq⟩ := hfwd m v hv
      exact ⟨hk, v', hv', by rw [fapply_mkClo hgg hnd j hl' (by omega)]; exact hq,
        hr gg _ v' hgg hq⟩
  obtain ⟨b1, f1⟩ := key hA1 hr1 hn1 hfc hf hfk
  obtain ⟨b2, f2⟩ := key hA2 hr2 hn2 hgc hg hgk
  rcases hd with ⟨⟨a, ha⟩, hc⟩ | ⟨ha, ⟨c, hc⟩⟩ | ⟨a, c, ha, hc, hac⟩
  · obtain ⟨-, x, -, hx, -⟩ := f1 a ha
    exact .inr (.inl ⟨fun hF => hF 2 x hx, fun n y hy => let ⟨c, h⟩ := b2 n y hy; hc c h⟩)
  · obtain ⟨-, y, -, hy, -⟩ := f2 c hc
    exact .inl ⟨fun n x hx => let ⟨a, h⟩ := b1 n x hx; ha a h, fun hF => hF 2 y hy⟩
  · obtain ⟨ka, x, vx, hx, tx⟩ := f1 a ha
    obtain ⟨kc, y, vy, hy, ty⟩ := f2 c hc
    refine .inr (.inr ⟨2, x, 2, y, hx, hy, fun he => ?_⟩)
    have h := hEq (fuel := 0) ka kc vx vy (hac 0)
    rw [value_eq_hasV hD hO P hPD hU tx ty] at h
    simp [he] at h

/-- At the values `bs` of the variables of the input, those of the variables `p.2.2` are arguments
where the applications of the values of the variables `p.1` and `p.2.1` differ. -/
def DiffAt (O : Oracle) (P : Program) (bs : List Binding) (p : Id × Id × List Id) : Prop :=
  ∃ fv gv xs, lookup_var bs p.1 = .Ok fv ∧ lookup_var bs p.2.1 = .Ok gv ∧
    List.Forall₂ (fun y x => lookup_var bs y = .Ok x) p.2.2 xs ∧ PDiff O P fv gv xs

/-- The values `vs` of the variables of the input are as the link `L` says of the function variables
that differ (`Link.dw`). -/
def WitFIn (O : Oracle) (R : InputRead) (L : Link) (vs : List Value) : Prop :=
  ∀ bs, bind_all (R.vars.map Prod.fst) vs = .Ok bs → ∀ p ∈ L.dw, DiffAt O R.program bs p

end Inox.Joined
