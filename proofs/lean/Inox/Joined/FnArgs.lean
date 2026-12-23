import Inox.Joined.Read
import Inox.Typing

namespace Inox.Joined

/-!
# Function values as arguments of function values

A function variable of the input whose parameters are function values (`argFnOk`) is read, as
`FunPlain` and `FunTypedE` say, on arguments of `ArgOf`: of the types of the parameters as `OfTy`
types them and, at a function-typed parameter, of its type without refinements as Inox types
them in every environment. This module gives the latter of the function values whose
applications the lowering reads as those of a graph of their type (`FunPlain`), where the type
has integer or Boolean parameters and result: the program's functions are partial, so Inox's
typing of a closure at a type of function values is that of its applications.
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
theorem ofTys_of_have_types {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.Answered) {env : Env}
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
/-- An integer or a Boolean of a type of integers or Booleans is of its type without
refinements as Inox types it. -/
theorem has_type_erase_of_ofTy {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.Answered) {env : Env}
    {cs : List Constructor} {ss : List ADTSort} {U : Ty} {r : Value}
    (hU : intOrBool (baseTy U) = true) (h : OfTy cs ss (baseTy U) r) :
    O.has_type P env r (erase U) = true := by
  rw [erase_of_intOrBool U hU]
  revert h hU
  cases baseTy U <;> simp only [intOrBool, Bool.false_eq_true, IsEmpty.forall_iff, forall_const]
  · intro h; cases h; (rw [(hTW.so hO).has_type] <;> (first | twf | rfl))
  · intro h; cases h; (rw [(hTW.so hO).has_type] <;> (first | twf | rfl))

omit [Bridge.FunTyping] in
theorem mem_erase_all_inv : ∀ {Ts : List Ty} {E : Ty}, E ∈ erase_all Ts → ∃ T ∈ Ts, erase T = E
  | [], _, h => by simp [erase_all] at h
  | T :: Ts, E, h => by
    simp only [erase_all, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨T, List.mem_cons_self, rfl⟩
    · obtain ⟨U, hU, he⟩ := mem_erase_all_inv h
      exact ⟨U, List.mem_cons_of_mem _ hU, he⟩

omit [Bridge.FunTyping] in
/-- The values that Inox gives types of integers and Booleans are integers and Booleans. -/
theorem ib_of_have_types {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.Answered) {env : Env} :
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
      all_same_values_with O qa P vs ws = true → vs = ws
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [all_same_values_with] at h
  | _ :: _, [], _, h => by simp [all_same_values_with] at h
  | x :: xs, y :: ys, hv, h => by
    simp only [all_same_values_with, Bool.and_eq_true] at h
    have hx := hv x List.mem_cons_self
    have e : x = y := by
      have h1 := h.1
      rcases hx with ⟨i, rfl⟩ | ⟨c, rfl⟩
      · have hd : O.Det (.same_value P (.IntV i) y)
            (decide (∃ n, O.value_eq P n (.IntV i) y = .Ok true)) := Oracle.Det.leaf fun _ _ => by simp [Oracle.rhsWith]
        rw [hqa _ _ hd, decide_eq_true_eq] at h1
        obtain ⟨n, hn⟩ := h1
        rw [hO.value_eq] at hn
        cases y <;> simp_all
      · have hd : O.Det (.same_value P (.BoolV c) y)
            (decide (∃ n, O.value_eq P n (.BoolV c) y = .Ok true)) := Oracle.Det.leaf fun _ _ => by simp [Oracle.rhsWith]
        rw [hqa _ _ hd, decide_eq_true_eq] at h1
        obtain ⟨n, hn⟩ := h1
        rw [hO.value_eq] at hn
        cases y <;> simp_all
    rw [e, eq_of_all_ext_ib hO hqa xs ys (fun v hv' => hv v (List.mem_cons_of_mem _ hv')) h.2]

omit [Bridge.FunTyping] in
/-- A closure of integer and Boolean parameters whose results on such arguments are integers or
Booleans is congruent: equal integers and Booleans are the same. -/
theorem congruent_ib {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.Answered)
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
  · by_cases hl : all_same_values_with O qa P vs ws = true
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
        have hq : qa (.same_value P x x) = true := by
          rcases hres qa hqa vs n x hx hvO with ⟨i, rfl⟩ | ⟨c, rfl⟩ <;>
          · exact hqa' _ _ (Oracle.Det.leaf fun _ _ => by
              simp only [Oracle.rhsWith, decide_eq_true_eq]; exact ⟨0, by rw [hO.value_eq]; simp⟩)
        simp [hx, hq]
      · left
        intro n x
        have h1 : ¬ apply_with O qa P true n (.ClosureV ps b e) vs = .Ok x := fun h => hex ⟨n, x, h⟩
        simp [h1]
    · left; simp [hl]
  · left; simp [hv]

/-- A closure that, applied to values of the integer and Boolean types of its parameters, has
values of its integer or Boolean result type, as `OfTy` types them, has equal results at equal
arguments. -/
theorem congruent_of_plain {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.Answered)
    {Ts : List Ty} {U : Ty} {ps : List Param} {b : Expr} {e : Env}
    (hTs : ∀ T ∈ Ts, intOrBool (baseTy T) = true) (hU : intOrBool (baseTy U) = true)
    (hpe : erase_all (O.resolve_all (env_types e) (param_types ps)) = erase_all Ts)
    (happ : ∀ xs, List.Forall₂ (ArgOf O R) xs Ts → ResAll O R.program (.ClosureV ps b e) xs
      fun r => OfTy R.ctors R.sorts (baseTy U) r) :
    O.congruent R.program (.ClosureV ps b e) = true := by
  have hib : ∀ T ∈ erase_all Ts, intOrBool T = true := by
    intro T hT
    obtain ⟨T0, hT0, rfl⟩ := mem_erase_all_inv hT
    rw [erase_of_intOrBool T0 (hTs T0 hT0)]
    exact hTs T0 hT0
  have hres : ∀ qa : Question → Bool, O.ConsistentC qa → ∀ vs fuel r,
      apply_with O qa R.program true fuel (.ClosureV ps b e) vs = .Ok r →
      O.have_types R.program (.Env [] []) vs (erase_all Ts) = true →
      (∃ i, r = .IntV i) ∨ (∃ c, r = .BoolV c) := by
    intro qa hqa vs fuel r ha hv'
    have hxs := ofTys_of_have_types (cs := R.ctors) (ss := R.sorts) hO hTW hTs hv'
    have hargs : List.Forall₂ (ArgOf O R) vs Ts :=
      args_of_ofTy hxs fun T hT => by
        have := hTs T hT
        rw [← isFnTy_baseTy]
        revert this
        cases baseTy T <;> simp [intOrBool, isFnTy]
    have h1 : OfTy R.ctors R.sorts (baseTy U) r := happ vs hargs qa hqa fuel r ha
    have hU' := hU
    generalize baseTy U = B at h1 hU'
    cases h1 <;> simp_all [intOrBool]
  exact hTW.detC _ _ (congruent_ib hO hTW hib hpe hres)

/-- A closure that, applied to values of the integer and Boolean types of its parameters, has
values of its integer or Boolean result type, as `OfTy` types them, has its applications typed and
terminating, as Inox types them, in any environment without types: the functions of the input are
partial. -/
theorem fns_of_plain {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.Answered)
    {Ts : List Ty} {U : Ty} {ps : List Param} {b : Expr} {e : Env}
    (hTs : ∀ T ∈ Ts, intOrBool (baseTy T) = true) (hU : intOrBool (baseTy U) = true)
    (hP : R.total = false)
    (happ : ∀ xs, List.Forall₂ (ArgOf O R) xs Ts → ResAll O R.program (.ClosureV ps b e) xs
      fun r => OfTy R.ctors R.sorts (baseTy U) r) (E : List Binding) :
    O.function_has_type R.program (.Env [] E) (.ClosureV ps b e) (erase_all Ts) (erase U) = true ∧
      O.function_terminates R.program (.Env [] E) (.ClosureV ps b e) (erase_all Ts) = true := by
  have hty : ∀ qa : Question → Bool, O.ConsistentC qa → ∀ vs fuel r,
      apply_with O qa R.program true fuel (.ClosureV ps b e) vs = .Ok r →
      O.have_types R.program (.Env [] E) vs (erase_all Ts) = true →
      O.has_type R.program (.Env [] E) r (erase U) = true := by
    intro qa hqa vs fuel r ha hv'
    have hxs := ofTys_of_have_types (cs := R.ctors) (ss := R.sorts) hO hTW hTs hv'
    have hargs : List.Forall₂ (ArgOf O R) vs Ts :=
      args_of_ofTy hxs fun T hT => by
        have := hTs T hT
        rw [← isFnTy_baseTy]
        revert this
        cases baseTy T <;> simp [intOrBool, isFnTy]
    exact has_type_erase_of_ofTy hO hTW hU (happ vs hargs qa hqa fuel r ha)
  have hib : ∀ T ∈ erase_all Ts, intOrBool T = true := by
    intro T hT
    obtain ⟨T0, hT0, rfl⟩ := mem_erase_all_inv hT
    rw [erase_of_intOrBool T0 (hTs T0 hT0)]
    exact hTs T0 hT0
  have hq : ∀ qa : Question → Bool, O.ConsistentC qa → ∀ vs fuel r,
      apply_with O qa R.program true fuel (.ClosureV ps b e) vs = .Ok r →
      (!qa (.have_types R.program (.Env [] E) vs (erase_all Ts)) ||
        qa (.has_type R.program (.Env [] E) r (erase U))) = true := by
    intro qa hqa vs fuel r ha
    obtain ⟨β, hβ⟩ := det_have_types_ib_any (O := O) (P := R.program) (env := .Env [] E) vs hib
    cases β
    · simp [hqa.2 _ _ (hTW.detC_of_det hβ)]
    · simp [hqa.2 _ _ (hTW.det_has_type hO (hty qa hqa vs fuel r ha (hO.det hβ)))]
  have hf : O.DetC QEquiv.SQ (.function_has_type R.program (.Env [] E) (.ClosureV ps b e)
      (erase_all Ts) (erase U)) true := by
    refine hTW.step fun qa hqa => ?_
    simp only [Oracle.rhsWith, decide_eq_true_eq]
    intro vs fuel r
    by_cases ha : apply_with O qa R.program true fuel (.ClosureV ps b e) vs = .Ok r
    · have h1 := hq qa hqa vs fuel r ha
      simp only [env_types, env_vars, Inox.Bridge.resolve_all_empty hO,
        Inox.Bridge.resolve_empty hO]
      rw [erase_all_erase_all, erase_erase]
      simp only [ha, decide_true, Bool.not_true, Bool.false_or, h1, Bool.and_self]
    · simp [ha]
  exact ⟨hTW.detC _ _ hf, Inox.Typing.function_terminates_of_partial hO
    (by simp [InputRead.program, Inox.Typing.PartialFns, hP])⟩

/-- A function value of a type of function values of integer and Boolean parameters and result,
as `FunPlain` reads it, is of the type without refinements as Inox types it, in any environment:
the functions of the input are partial. -/
theorem has_type_of_funPlain {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.Answered) {Ts : List Ty} {U : Ty}
    {x : Value} (hTs : ∀ T ∈ Ts, intOrBool (baseTy T) = true) (hU : intOrBool (baseTy U) = true)
    (hP : R.total = false) (h : FunPlain O R (.FunctionType Ts U) x) (E : List Binding) :
    O.has_type R.program (.Env [] E) x (erase (.FunctionType Ts U)) = true := by
  obtain ⟨hadm, ⟨ps, b, e, rfl, hpe⟩, happ⟩ := h
  have hadm' : admitted O R.program (O.resolve [] (erase (.FunctionType Ts U)))
      (.ClosureV ps b e) = true := by
    rw [Inox.Bridge.resolve_empty hO, admitted_erase (erase_erase _)]; exact hadm
  simp only [erase] at hadm' ⊢
  have hfs := fns_of_plain hO hTW hTs hU hP (fun xs hxs qa hqa n r ha => (happ xs hxs qa hqa n r ha).1) E
  have hcg := congruent_of_plain hO hTW hTs hU hpe fun xs hxs qa hqa n r ha => (happ xs hxs qa hqa n r ha).1
  exact hTW.up_has_type hO fun qa hqa => by
    simp only [Oracle.rhsWith, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by
      rw [hpe]; simp only [env_types]
      rw [Inox.Bridge.resolve_all_empty hO, erase_all_erase_all], hqa _ hfs.1⟩,
      ⟨hqa _ hfs.2, hqa _ hcg⟩, by simpa only [env_types] using hadm'⟩

/-- The closure of a lambda of `lams`, which `AdmitsLams` admits, of integer and Boolean
parameters and result, whose applications to values of the types of its parameters have values
of its result type, is admitted where it is admissible. -/
theorem admitted_of_lams {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.Answered)
    {lams : List (List Param × Expr)} (hL : O.AdmitsLams R.program lams)
    {Γ : List (Id × Ty)} {ps : List Param} {b : Expr} {vs : List Binding} {Ts : List Ty} {U : Ty}
    (hm : (ps, b) ∈ lams) (hpi : ∀ T ∈ param_types ps, intOrBool T = true)
    (hcap : CapsTyped O R.program Γ ps b vs)
    (hpe0 : erase_all (param_types ps) = erase_all Ts)
    (hTs : ∀ T ∈ Ts, intOrBool (baseTy T) = true) (hU : intOrBool (baseTy U) = true)
    (hP : R.total = false)
    (hA : admissible O R.program (O.lambdas R.program) (.FunctionType Ts U) (.ClosureV ps b (.Env [] vs)) = true)
    (happ : ∀ xs, List.Forall₂ (ArgOf O R) xs Ts → ResAll O R.program
      (.ClosureV ps b (.Env [] vs)) xs fun r => OfTy R.ctors R.sorts (baseTy U) r) :
    admitted O R.program (.FunctionType Ts U) (.ClosureV ps b (.Env [] vs)) = true :=
  hL ps b hm Γ vs Ts U hpi hcap hpe0 hA
    (fun E => (fns_of_plain hO hTW hTs hU hP happ E).1)
    (fun E => (fns_of_plain hO hTW hTs hU hP happ E).2)

omit [Bridge.FunTyping] in
theorem intOrBool_baseTy_of_erase :
    ∀ (T : Ty), intOrBool (erase T) = true → intOrBool (baseTy T) = true
  | .RefinementType _ B _, h => by
    simp only [erase] at h; simp only [baseTy]; exact intOrBool_baseTy_of_erase B h
  | .IntegerType, _ => rfl
  | .BooleanType, _ => rfl
  | .UnitType, h | .CharType, h | .RealType, h | .StringType, h | .BVType _ _, h
  | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h | .TupleType _, h
  | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h | .ADTType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by simp [erase, intOrBool] at h

omit [Bridge.FunTyping] in
theorem mem_erase_all : ∀ {Ts : List Ty} {T : Ty}, T ∈ Ts → erase T ∈ erase_all Ts
  | _ :: _, _, .head _ => by simp only [erase_all]; exact List.mem_cons_self
  | _ :: _, _, .tail _ h => by simp only [erase_all]; exact List.mem_cons_of_mem _ (mem_erase_all h)

/-- `has_type_of_funPlain` at a type of function values with the same erasure as one of integer
and Boolean parameters and result. -/
theorem has_type_of_funPlain_erase {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.Answered) {T : Ty}
    {Ts' : List Ty} {U' : Ty} {x : Value}
    (hT : ∃ As B, T = .FunctionType As B ∧ (∀ A ∈ As, intOrBool (baseTy A) = true) ∧
      intOrBool (baseTy B) = true)
    (he : erase (.FunctionType Ts' U') = erase T) (hP : R.total = false)
    (h : FunPlain O R (.FunctionType Ts' U') x) (E : List Binding) :
    O.has_type R.program (.Env [] E) x (erase T) = true := by
  obtain ⟨As, B, rfl, hAs, hB⟩ := hT
  simp only [erase, Ty.FunctionType.injEq] at he
  have := has_type_of_funPlain hO hTW (fun T0 h0 => ?_) ?_ hP h E
  · simp only [erase] at this ⊢
    rw [he.1, he.2] at this
    exact this
  · obtain ⟨A, hA, hAe⟩ := mem_erase_all_inv (he.1 ▸ mem_erase_all h0)
    apply intOrBool_baseTy_of_erase
    rw [← hAe, erase_of_intOrBool A (hAs A hA)]
    exact hAs A hA
  · apply intOrBool_baseTy_of_erase
    rw [he.2, erase_of_intOrBool B hB]
    exact hB

end Inox.Joined
