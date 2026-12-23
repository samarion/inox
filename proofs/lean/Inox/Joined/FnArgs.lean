/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Read
import Inox.Typing

namespace Inox.Joined

/-!
# Arguments of types of integers and Booleans

Values that Inox gives types of integers and Booleans are of these types as `OfTy` types them.
-/

variable [Inox.Bridge.FunTyping]

open Inox.Semantics
open Inox.Simplified (OfTy)

omit [Bridge.FunTyping] in
theorem erase_of_intOrBool : ∀ (T : Ty), intOrBool (baseTy T) = true → erase T = baseTy T
  | .RefinementType _ B _, h => by
    simp only [baseTy] at h ⊢; simp only [erase]; exact erase_of_intOrBool B h
  | .IntegerType, _ => rfl
  | .BooleanType, _ => rfl
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h | .BVType _ _, h
  | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h | .TupleType _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .ADTType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by simp [baseTy, intOrBool] at h

/-- Values that Inox gives the types without refinements of types of integers and Booleans are
of these types as `OfTy` types them. -/
theorem ofTys_of_have_types {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {env : Env}
    {cs : List Constructor} {ss : List ADTSort} :
    ∀ {xs : List Value} {Ts : List Ty}, (∀ T ∈ Ts, intOrBool (baseTy T) = true) →
      O.have_types P env xs (erase_all Ts) = true →
      List.Forall₂ (fun x T => OfTy cs ss T x) xs Ts
  | [], [], _, _ => .nil
  | [], _ :: _, _, h => by simp only [erase_all] at h; (rw [(hTW.so hO).have_types] at h <;> try twf); cases h
  | _ :: _, [], _, h => by simp only [erase_all] at h; (rw [(hTW.so hO).have_types] at h <;> try twf); cases h
  | x :: xs, T :: Ts, hT, h => by
    simp only [erase_all] at h
    (rw [(hTW.so hO).have_types] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    have hb := hT T List.mem_cons_self
    have h1 : OfTy cs ss (baseTy (erase T)) x :=
      ofTy_intOrBool hO hTW (erase T) (by rw [erase_of_intOrBool T hb, baseTy_baseTy]; exact hb) h.1
    rw [erase_of_intOrBool T hb, baseTy_baseTy] at h1
    exact .cons (ofTy_of_base T h1)
      (ofTys_of_have_types hO hTW (fun U hU => hT U (List.mem_cons_of_mem _ hU)) h.2)

omit [Bridge.FunTyping] in
/-- The values that Inox gives types of integers and Booleans are integers and Booleans. -/
theorem ib_of_have_types {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {env : Env} :
    ∀ {vs : List Value} {Ts : List Ty}, (∀ T ∈ Ts, intOrBool T = true) →
      O.have_types P env vs Ts = true → ∀ v ∈ vs, (∃ i, v = .IntV i) ∨ (∃ c, v = .BoolV c)
  | [], _, _, _ => by simp
  | _ :: _, [], _, h => by (rw [(hTW.so hO).have_types] at h <;> try twf); cases h
  | x :: xs, T :: Ts, hT, h => by
    (rw [(hTW.so hO).have_types] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · have hb := hT T List.mem_cons_self
      have h1 : OfTy [] [] (baseTy T) v :=
        ofTy_intOrBool hO hTW T (by cases T <;> simp_all [intOrBool, baseTy]) h.1
      revert h1 hb
      cases T <;> simp only [intOrBool, baseTy, Bool.false_eq_true, IsEmpty.forall_iff,
        forall_const] <;> intro h1 <;> cases h1
      · exact .inl ⟨_, rfl⟩
      · exact .inr ⟨_, rfl⟩
    · exact ib_of_have_types hO hTW (fun U hU => hT U (List.mem_cons_of_mem _ hU)) h.2 v hv

open Classical in
omit [Bridge.FunTyping] in
/-- Integers and Booleans that answers consistent with determination find equal, one by one,
are the same. -/
theorem eq_of_all_ext_ib {O : Oracle} (hO : O.Sound) {P : Program} {qa : Question → Bool}
    (hqa : ∀ r γ, O.Det r γ → qa r = γ) :
    ∀ (vs ws : List Value), (∀ v ∈ vs, (∃ i, v = .IntV i) ∨ (∃ c, v = .BoolV c)) →
      all_ext_equal_with O qa P vs ws = true → vs = ws
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [all_ext_equal_with] at h
  | _ :: _, [], _, h => by simp [all_ext_equal_with] at h
  | x :: xs, y :: ys, hv, h => by
    simp only [all_ext_equal_with, Bool.and_eq_true] at h
    have hx := hv x List.mem_cons_self
    have e : x = y := by
      have h1 := h.1
      rcases hx with ⟨i, rfl⟩ | ⟨c, rfl⟩
      · have hd : O.Det (.ext_equal P (.IntV i) y)
            (decide (∃ n, O.value_eq P n (.IntV i) y = .Ok true)) := Oracle.Det.leaf fun _ _ => by simp [Oracle.rhsWith]
        rw [hqa _ _ hd, decide_eq_true_eq] at h1
        obtain ⟨n, hn⟩ := h1
        rw [hO.value_eq] at hn
        cases y <;> simp_all
      · have hd : O.Det (.ext_equal P (.BoolV c) y)
            (decide (∃ n, O.value_eq P n (.BoolV c) y = .Ok true)) := Oracle.Det.leaf fun _ _ => by simp [Oracle.rhsWith]
        rw [hqa _ _ hd, decide_eq_true_eq] at h1
        obtain ⟨n, hn⟩ := h1
        rw [hO.value_eq] at hn
        cases y <;> simp_all
    rw [e, eq_of_all_ext_ib hO hqa xs ys (fun v hv' => hv v (List.mem_cons_of_mem _ hv')) h.2]

omit [Bridge.FunTyping] in
/-- A closure of integer and Boolean parameters whose results on such arguments are integers or
Booleans is congruent: equal integers and Booleans are the same. -/
theorem congruent_ib {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    {ps : List Param} {b : Expr} {e : Env} {Ts : List Ty} (hTs : ∀ T ∈ Ts, intOrBool T = true)
    (hpe : erase_all (O.resolve_all (env_types e) (param_types ps)) = Ts)
    (hres : ∀ qa : Question → Bool, O.ConsistentC qa → ∀ vs fuel r,
      apply_with O qa P true fuel (.ClosureV ps b e) vs = .Ok r →
      O.have_types P (.Env [] []) vs Ts = true → (∃ i, r = .IntV i) ∨ (∃ c, r = .BoolV c)) :
    O.DetC QEquiv.SQ (.congruent P (.ClosureV ps b e)) true := by
  refine hTW.step fun qa hqa => ?_
  have hqa' : ∀ r γ, O.Det r γ → qa r = γ := fun r γ h => hqa.2 _ _ (hTW.detC_of_det h)
  simp only [Oracle.rhsWith, decide_eq_true_eq, hpe]
  intro vs ws
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq]
  by_cases hv : qa (.have_types P (.Env [] []) vs Ts) = true
  · by_cases hl : all_ext_equal_with O qa P vs ws = true
    · obtain ⟨β, hβ⟩ := det_have_types_ib_any (O := O) (P := P) (env := .Env [] []) vs hTs
      have hb : β = true := by rw [← hqa' _ _ hβ]; exact hv
      subst hb
      have hvO : O.have_types P (.Env [] []) vs Ts = true := hO.det hβ
      have heq := eq_of_all_ext_ib hO hqa' vs ws (ib_of_have_types hO hTW hTs hvO) hl
      subst heq
      right
      by_cases hex : ∃ n x, apply_with O qa P true n (.ClosureV ps b e) vs = .Ok x
      · obtain ⟨n, x, hx⟩ := hex
        right
        refine ⟨n, x, x, ?_⟩
        have hq : equal_results_with O qa P x x = true := by
          rcases hres qa hqa vs n x hx hvO with ⟨i, rfl⟩ | ⟨c, rfl⟩ <;>
          · simp only [equal_results_with]
            exact hqa' _ _ (Oracle.Det.leaf fun _ _ => by
              simp only [Oracle.rhsWith, decide_eq_true_eq]; exact ⟨0, by rw [hO.value_eq]; simp⟩)
        simp [hx, hq]
      · left
        intro n x
        have h1 : ¬ apply_with O qa P true n (.ClosureV ps b e) vs = .Ok x := fun h => hex ⟨n, x, h⟩
        simp [h1]
    · left; simp [hl]
  · left; simp [hv]


end Inox.Joined
