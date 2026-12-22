/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.FnArgs
import Inox.Joined.ClosedEnv
import Inox.QEquiv
import Inox.Joined.WitFns
import Inox.Joined.LamTR

/-!
# Function values at erased types

A closure that Inox gives a type of function values is of its erasure as well, in every
environment without types: the typing of function values reads, beside the types of the
applications at the type, their types at the erased type (`function-has-type`), the functions of
the input are partial, and the erasure of a type mentions no variable.
-/

namespace Inox.Joined

variable [Inox.Bridge.FunTyping]

open Inox.Semantics
open Inox.Simplified (OfTy)

omit [Bridge.FunTyping] in
/-- Typings at an erased type are equivalent questions in all environments of the same types. -/
theorem sq_has_type_erase {P : Program} {T : Ty} {E E' : List Binding} {v : Value} :
    QEquiv.SQ (.has_type P (.Env [] E) v (erase T)) (.has_type P (.Env [] E') v (erase T)) := by
  refine .inr (.step (.has_type (Equivalent.eqv_refl v)
    ⟨[], [], E, E', [], rfl, rfl, [], Inox.QEquiv.closedN_erase T [], ?_⟩))
  intro x y qs h hm
  simp only [pair_var, Option.some.injEq] at h
  subst h
  exact absurd (hm (.IdPair x y) List.mem_cons_self) (by simp)

omit [Bridge.FunTyping] in
/-- A value of an erased type in an environment is of it in any environment of the same types. -/
theorem has_type_erase_env {O : Oracle} {P' : Program} (hT : O.TypingWF P') {P : Program}
    {T : Ty} {E E' : List Binding} {v : Value}
    (h : O.has_type P (.Env [] E) v (erase T) = true) :
    O.has_type P (.Env [] E') v (erase T) = true := by
  have := hT.respecting _ _ (sq_has_type_erase (P := P) (T := T) (E := E) (E' := E')
    (v := v))
  simp only [Oracle.answer] at this
  rw [← this]; exact h

omit [Bridge.FunTyping] in
/-- A closure that Inox gives a type of function values, in an environment without types, is of
its erasure. -/
theorem has_type_erase_fun {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) {vars : List Binding} {As : List Ty} {W : Ty} {v : Value}
    (hAs : R.total = true → erase_all As = As)
    (h : O.has_type R.program (.Env [] vars) v (.FunctionType As W) = true) :
    O.has_type R.program (.Env [] vars) v (erase (.FunctionType As W)) = true := by
  have h0 := h
  (rw [(hTW.so hO).has_type] at h <;> try twf)
  cases v with
  | ClosureV ps b e =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hps, hf⟩, hterm, hadm⟩ := h
    have hd : O.DetC QEquiv.SQ (.function_has_type R.program (.Env [] vars) (.ClosureV ps b e) As W)
        true := hTW.det hO hf
    have hf' : O.DetC QEquiv.SQ (.function_has_type R.program (.Env [] vars) (.ClosureV ps b e)
        (erase_all As) (erase W)) true := by
      refine hTW.step fun qa hqa => ?_
      have hr := hd.rhs hqa
      simp only [Oracle.rhsWith, decide_eq_true_eq] at hr ⊢
      intro vs fuel r
      have := hr vs fuel r
      simp only [env_types, env_vars, Inox.Bridge.resolve_all_empty hO,
        Inox.Bridge.resolve_empty hO] at this ⊢
      rw [erase_all_erase_all, erase_erase]
      by_cases ha : apply_with O qa R.program true fuel (.ClosureV ps b e) vs = .Ok r
      · simp only [ha, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this ⊢
        exact ⟨this.1, this.2.1, this.2.1⟩
      · simp [ha]
    have hadm' : admitted O R.program (O.resolve [] (erase (.FunctionType As W)))
        (.ClosureV ps b e) = true := by
      rw [show env_types (.Env [] vars) = [] from rfl, Inox.Bridge.resolve_empty hO] at hadm
      rw [Inox.Bridge.resolve_empty hO, admitted_erase (erase_erase _)]
      exact hadm
    simp only [erase] at hadm' ⊢
    exact hTW.up_has_type hO fun qa hqa => by
      simp only [Oracle.rhsWith, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨?_, hqa _ (hTW.detC _ _ hf')⟩, ?_, by
          simpa only [env_types] using hadm'⟩
      swap
      · cases ht : R.total
        · exact hqa _ (Inox.Typing.function_terminates_of_partial hO
            (by simp [InputRead.program, Inox.Typing.PartialFns, ht]))
        · rw [hAs ht]; exact hqa _ hterm
      rw [show env_types (.Env [] vars) = [] from rfl, Inox.Bridge.resolve_all_empty hO] at hps
      rw [hps]
      simp only [env_types, Inox.Bridge.resolve_all_empty hO, erase_all_erase_all]
  | _ => simp at h

omit [Bridge.FunTyping] in
theorem resolve_all_length {O : Oracle} (hO : O.Sound) (tys : List TypeBinding) :
    ∀ Ts : List Ty, (O.resolve_all tys Ts).length = Ts.length
  | [] => by rw [hO.resolve_all]
  | T :: Ts => by
    rw [hO.resolve_all]; simp only [List.length_cons, resolve_all_length hO tys Ts]

omit [Bridge.FunTyping] in
/-- The arguments of a closure that has a value are as many as its parameters. -/
theorem apply_with_length {O : Oracle} {qa : Question → Bool} {P : Program} {fuel : Int}
    {ps : List Param} {b : Expr} {e : Env} {vs : List Value} {r : Value}
    (ha : apply_with O qa P true fuel (.ClosureV ps b e) vs = .Ok r) :
    vs.length = ps.length := by
  rw [Inox.QEquiv.apply_with_eq] at ha
  obtain ⟨tys, vars⟩ := e
  unfold apply at ha
  split at ha
  · cases ha
  · cases hb : bind_all (param_ids ps) vs with
    | Ok bs => rw [bind_all_length hb, Inox.Simplified.param_ids_length]
    | _ => simp [hb] at ha

omit [Inox.Bridge.FunTyping] in
mutual
/-- A type of `detTy` has no refinements. -/
theorem detTy_erase : ∀ {T : Ty}, detTy T = true → erase T = T
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _
  | .TypeParameter _, _ => by simp only [erase]
  | .TupleType _, h => by
    simp only [detTy] at h; simp only [erase, detTys_erase h]
  | .SetType _, h | .BagType _, h => by
    simp only [detTy] at h; simp only [erase, detTy_erase h]
  | .MapType _ _, h => by
    simp only [detTy, Bool.and_eq_true] at h
    simp only [erase, detTy_erase h.1, detTy_erase h.2]
  | .RefinementType _ _ _, h | .FunctionType _ _, h | .ADTType _ _, h | .PropType, h
  | .PiType _ _, h | .SigmaType _ _, h => by simp [detTy] at h
theorem detTys_erase : ∀ {Ts : List Ty}, detTys Ts = true → erase_all Ts = Ts
  | [], _ => by simp only [erase_all]
  | _ :: _, h => by
    simp only [detTys, Bool.and_eq_true] at h
    simp only [erase_all, detTy_erase h.1, detTys_erase h.2]
end

section Det
omit [Bridge.FunTyping]
variable {O : Oracle} {P P' : Program} (hTW : O.TypingWF P') {E : List Binding}
include hTW

theorem detC_all {T : Ty} (h : ∀ v, ∃ β, O.DetC QEquiv.SQ (.has_type P (.Env [] E) v T) β) :
    ∀ xs, ∃ β, O.DetC QEquiv.SQ (.all_have_type P (.Env [] E) xs T) β
  | [] => ⟨_, hTW.step fun _ _ => rfl⟩
  | x :: xs => by
    obtain ⟨b, h1⟩ := h x
    obtain ⟨c, h2⟩ := detC_all h xs
    exact ⟨b && c, hTW.step fun qa hqa => by
      simp only [Oracle.rhsWith, hqa.2 _ _ h1, hqa.2 _ _ h2]⟩

theorem detC_bag {T : Ty} (h : ∀ v, ∃ β, O.DetC QEquiv.SQ (.has_type P (.Env [] E) v T) β) :
    ∀ xs, ∃ β, O.DetC QEquiv.SQ (.bag_has_type P (.Env [] E) xs T) β
  | [] => ⟨_, hTW.step fun _ _ => rfl⟩
  | .BagEntry x n :: xs => by
    obtain ⟨b, h1⟩ := h x
    obtain ⟨c, h2⟩ := detC_bag h xs
    exact ⟨(decide (0 < n) && b) && c, hTW.step fun qa hqa => by
      simp only [Oracle.rhsWith, hqa.2 _ _ h1, hqa.2 _ _ h2]⟩

theorem detC_map {K V : Ty} (hK : ∀ v, ∃ β, O.DetC QEquiv.SQ (.has_type P (.Env [] E) v K) β)
    (hV : ∀ v, ∃ β, O.DetC QEquiv.SQ (.has_type P (.Env [] E) v V) β) :
    ∀ xs, ∃ β, O.DetC QEquiv.SQ (.map_has_type P (.Env [] E) xs K V) β
  | [] => ⟨_, hTW.step fun _ _ => rfl⟩
  | .MapEntry x y :: xs => by
    obtain ⟨a, h0⟩ := hK x
    obtain ⟨b, h1⟩ := hV y
    obtain ⟨c, h2⟩ := detC_map hK hV xs
    exact ⟨(a && b) && c, hTW.step fun qa hqa => by
      simp only [Oracle.rhsWith, hqa.2 _ _ h0, hqa.2 _ _ h1, hqa.2 _ _ h2]⟩

mutual
/-- Whether a value is of a type of `detTy` is determined. -/
theorem detC_detTy : ∀ {T : Ty}, detTy T = true → ∀ v,
    ∃ β, O.DetC QEquiv.SQ (.has_type P (.Env [] E) v T) β
  | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _ | .RealType, _, _
  | .StringType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _ | .RoundingModeType, _, _ =>
    ⟨_, hTW.step fun _ _ => rfl⟩
  | .TypeParameter a, _, v => ⟨match v with | .GenericV b _ => decide (a = b) | _ => false,
      hTW.step fun qa _ => by cases v <;> simp [Oracle.rhsWith, env_types, lookup_type]⟩
  | .TupleType Ts, h, v => by
    simp only [detTy] at h
    cases v
    case TupleV vs =>
      obtain ⟨b, hb⟩ := detC_detTys h vs
      exact ⟨b, hTW.step fun qa hqa => by simp only [Oracle.rhsWith, hqa.2 _ _ hb]⟩
    all_goals exact ⟨false, hTW.step fun _ _ => rfl⟩
  | .SetType T, h, v => by
    simp only [detTy] at h
    cases v
    case SetV t xs =>
      obtain ⟨b, hb⟩ := detC_all hTW (detC_detTy h) xs
      exact ⟨_, hTW.step fun qa hqa => by simp only [Oracle.rhsWith, hqa.2 _ _ hb]; rfl⟩
    all_goals exact ⟨false, hTW.step fun _ _ => rfl⟩
  | .BagType T, h, v => by
    simp only [detTy] at h
    cases v
    case BagV t xs =>
      obtain ⟨b, hb⟩ := detC_bag hTW (detC_detTy h) xs
      exact ⟨_, hTW.step fun qa hqa => by simp only [Oracle.rhsWith, hqa.2 _ _ hb]; rfl⟩
    all_goals exact ⟨false, hTW.step fun _ _ => rfl⟩
  | .MapType K V, h, v => by
    simp only [detTy, Bool.and_eq_true] at h
    cases v
    case MapV k t xs d =>
      obtain ⟨b, hb⟩ := detC_map hTW (detC_detTy h.1) (detC_detTy h.2) xs
      obtain ⟨c, hc⟩ := detC_detTy h.2 d
      exact ⟨_, hTW.step fun qa hqa => by
        simp only [Oracle.rhsWith, hqa.2 _ _ hb, hqa.2 _ _ hc]; rfl⟩
    all_goals exact ⟨false, hTW.step fun _ _ => rfl⟩
  | .RefinementType _ _ _, h, _ | .FunctionType _ _, h, _ | .ADTType _ _, h, _ | .PropType, h, _
  | .PiType _ _, h, _ | .SigmaType _ _, h, _ => by simp [detTy] at h
theorem detC_detTys : ∀ {Ts : List Ty}, detTys Ts = true → ∀ vs,
    ∃ β, O.DetC QEquiv.SQ (.have_types P (.Env [] E) vs Ts) β
  | [], _, [] | [], _, _ :: _ | _ :: _, _, [] => ⟨_, hTW.step fun _ _ => rfl⟩
  | T :: Ts, h, v :: vs => by
    simp only [detTys, Bool.and_eq_true] at h
    obtain ⟨b, h1⟩ := detC_detTy h.1 v
    obtain ⟨c, h2⟩ := detC_detTys h.2 vs
    exact ⟨b && c, hTW.step fun qa hqa => by
      simp only [Oracle.rhsWith, hqa.2 _ _ h1, hqa.2 _ _ h2]⟩
end

/-- Whether values are of the types of the parameters of a dependent type, of types of `detTy`, is
determined, and is the same whether the parameters are bound to them or not. -/
theorem detC_params : ∀ {qs : List Param}, detTys (param_types qs) = true → ∀ (vs : List Value)
    (E' : List Binding), ∃ β, O.DetC QEquiv.SQ (.have_types P (.Env [] E) vs (param_types qs)) β ∧
      O.DetC QEquiv.SQ (.params_have_types P (.Env [] E') vs qs) β
  | [], _, [], _ => ⟨_, hTW.step fun _ _ => rfl, hTW.step fun _ _ => rfl⟩
  | [], _, _ :: _, _ => ⟨_, hTW.step fun _ _ => rfl, hTW.step fun _ _ => rfl⟩
  | .Param _ _ :: _, _, [], _ => ⟨_, hTW.step fun _ _ => rfl, hTW.step fun _ _ => rfl⟩
  | .Param x T :: qs, h, v :: vs, E' => by
    simp only [param_types, detTys, Bool.and_eq_true] at h
    obtain ⟨b, h1⟩ := detC_detTy (P := P) (E := E) hTW h.1 v
    have h1' : O.DetC QEquiv.SQ (.has_type P (.Env [] E') v T) b := by
      have h2 := h1
      rw [← detTy_erase h.1] at h2 ⊢
      exact h2.inv hTW.rhs_sq sq_has_type_erase
    obtain ⟨c, h3, h4⟩ := detC_params h.2 vs (.Binding x v :: E')
    exact ⟨b && c, hTW.step fun qa hqa => by
      simp only [Oracle.rhsWith, param_types, hqa.2 _ _ h1, hqa.2 _ _ h3], hTW.step fun qa hqa => by
      simp only [Oracle.rhsWith, env_bind, hqa.2 _ _ h1', hqa.2 _ _ h4]⟩
end Det

omit [Inox.Bridge.FunTyping] in
/-- A closure that terminates on the arguments of the types of the parameters of a dependent type
of function values, of types of `detTy`, terminates on the arguments of their types. -/
theorem fterm_of_pterm {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    {E : List Binding} {f : Value} {qs : List Param} (hq : detTys (param_types qs) = true)
    (h : O.pi_terminates P (.Env [] E) f qs = true) :
    O.function_terminates P (.Env [] E) f (param_types qs) = true := by
  have hd : O.DetC QEquiv.SQ (.pi_terminates P (.Env [] E) f qs) true := hTW.det hO h
  refine hTW.detC (.function_terminates P (.Env [] E) f (param_types qs)) true
    (hTW.step fun qa hqa => ?_)
  have hr := hd.rhs hqa
  obtain ⟨fns, cs, ss, is, eqs, ft⟩ := P
  cases ft with
  | PartialFunctions => rfl
  | TotalFunctions =>
    simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hr ⊢
    intro vs
    obtain ⟨β, h1, h2⟩ := detC_params (O := O)
      (P := .Program fns cs ss is eqs .TotalFunctions) (E := E) hTW hq vs E
    rw [hqa.2 _ _ h1]
    rw [← hqa.2 _ _ h2]
    exact hr vs

/-- A closure that Inox gives a dependent type of function values, in an environment without
types, is of its erasure. -/
theorem has_type_erase_pi {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) {vars : List Binding} {qs : List Param} {W : Ty} {v : Value}
    (hP : R.total = true → detTys (param_types qs) = true)
    (h : O.has_type R.program (.Env [] vars) v (.PiType qs W) = true) :
    O.has_type R.program (.Env [] vars) v (erase (.PiType qs W)) = true := by
  (rw [(hTW.so hO).has_type] at h <;> try twf)
  cases v with
  | ClosureV ps b e =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hps, hf⟩, hterm, hadm⟩ := h
    rw [show env_types (.Env [] vars) = [] from rfl, Inox.Bridge.resolve_params_empty hO] at hps
    have hl : ps.length = qs.length := by
      have := congrArg List.length hps
      rwa [erase_all_length, resolve_all_length hO, param_types_len, erase_params_types,
        erase_all_length, param_types_len] at this
    have hd : O.DetC QEquiv.SQ (.pi_has_type R.program (.Env [] vars) (.ClosureV ps b e) qs W)
        true := hTW.det hO hf
    have hf' : O.DetC QEquiv.SQ (.function_has_type R.program (.Env [] vars) (.ClosureV ps b e)
        (erase_params qs) (erase W)) true := by
      refine hTW.step fun qa hqa => ?_
      have hr := hd.rhs hqa
      simp only [Oracle.rhsWith, decide_eq_true_eq] at hr ⊢
      intro vs fuel r
      by_cases ha : apply_with O qa R.program true fuel (.ClosureV ps b e) vs = .Ok r
      · obtain ⟨bs, hbs⟩ := Inox.Simplified.bind_of_length (param_ids qs) vs (by
          rw [apply_with_length ha, hl, Inox.Simplified.param_ids_length])
        have := hr vs fuel r bs
        simp only [env_types, env_vars, Inox.Bridge.resolve_all_empty hO,
          Inox.Bridge.resolve_params_empty hO, Inox.Bridge.resolve_empty hO] at this ⊢
        rw [erase_params_types, erase_all_erase_all, erase_erase]
        rw [erase_params_types] at this
        simp only [ha, hbs, and_self, decide_true, Bool.and_true, Bool.not_true,
          Bool.false_or, Bool.and_eq_true] at this ⊢
        exact ⟨this.1, this.2.1⟩
      · simp [ha]
    have hadm' : admitted O R.program (O.resolve [] (erase (.PiType qs W)))
        (.ClosureV ps b e) = true := by
      rw [show env_types (.Env [] vars) = [] from rfl, Inox.Bridge.resolve_empty hO] at hadm
      rw [Inox.Bridge.resolve_empty hO, admitted_erase (erase_erase _)]
      exact hadm
    simp only [erase] at hadm' ⊢
    exact hTW.up_has_type hO fun qa hqa => by
      simp only [Oracle.rhsWith, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨?_, hqa _ (hTW.detC _ _ hf')⟩,
        hqa _ ?_, by
          simpa only [env_types] using hadm'⟩
      swap
      · cases ht : R.total
        · exact Inox.Typing.function_terminates_of_partial hO
            (by simp [InputRead.program, Inox.Typing.PartialFns, ht])
        · rw [erase_params_types, detTys_erase (hP ht)]
          exact fterm_of_pterm hO hTW (hP ht) hterm
      rw [hps]
      simp only [env_types, Inox.Bridge.resolve_all_empty hO, erase_params_types,
        erase_all_erase_all]
  | _ => simp at h

/-- A closure that Inox gives a type of function values, dependent or not, in an environment
without types, is of its erasure in every environment without types. -/
theorem has_type_erase_fn {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) {vars : List Binding} {T : Ty} {v : Value}
    (hT : (∃ As W, T = .FunctionType As W) ∨ ∃ qs W, T = .PiType qs W)
    (hTot : R.total = true → (∃ As W, T = .FunctionType As W ∧ erase_all As = As) ∨
      ∃ qs W, T = .PiType qs W ∧ detTys (param_types qs) = true)
    (h : O.has_type R.program (.Env [] vars) v T = true) (E : List Binding) :
    O.has_type R.program (.Env [] E) v (erase T) = true := by
  rcases hT with ⟨As, W, rfl⟩ | ⟨qs, W, rfl⟩
  · refine has_type_erase_env hTW (has_type_erase_fun hO hTW (fun ht => ?_) h)
    rcases hTot ht with ⟨As', W', he, hAs⟩ | ⟨_, _, he, _⟩
    · cases he; exact hAs
    · cases he
  · refine has_type_erase_env hTW (has_type_erase_pi hO hTW (fun ht => ?_) h)
    rcases hTot ht with ⟨_, _, he, _⟩ | ⟨qs', W', he, hq⟩
    · cases he
    · cases he; exact hq

omit [Bridge.FunTyping] in
theorem fnShape_baseTy : ∀ {T : Ty}, isFnTy T = true →
    (∃ As W, baseTy T = .FunctionType As W) ∨ ∃ qs W, baseTy T = .PiType qs W
  | .FunctionType _ _, _ => .inl ⟨_, _, rfl⟩
  | .PiType _ _, _ => .inr ⟨_, _, rfl⟩
  | .RefinementType _ B _, h => by
    simp only [isFnTy] at h
    simp only [baseTy]
    exact fnShape_baseTy h
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .TupleType _, h | .SetType _, h | .BagType _, h | .MapType _ _, h
  | .ADTType _ _, h | .PropType, h | .SigmaType _ _, h => by simp [isFnTy] at h

/-- A function value that Inox gives a type of function values, possibly refined, in an
environment without types, is of its erasure in every environment without types. -/
theorem has_type_erase_isFn {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) {vars : List Binding} {T : Ty} {v : Value}
    (hT : isFnTy T = true) (hTot : R.total = true → totalFnTy T = true)
    (h : O.has_type R.program (.Env [] vars) v T = true)
    (E : List Binding) : O.has_type R.program (.Env [] E) v (erase T) = true := by
  rw [erase_baseTy T]
  exact has_type_erase_fn hO hTW (fnShape_baseTy hT) (fun ht => totalFnTy_spec (hTot ht))
    (has_type_base hO hTW T h) E

omit [Bridge.FunTyping] in
theorem isFnTy_plainTy (T : Ty) : isFnTy (plainTy T) = isFnTy T := by
  cases T <;> rfl

omit [Bridge.FunTyping] in
theorem totalFn_of_check {b f t : Bool} (h : (!b || !f || t) = true) (hf : f = true) :
    b = true → t = true := by
  intro hb; subst hb; subst hf; simpa using h

/-- The function values of the variables of the input, of their types as Inox types them, are
of the erasure of the types of `vars`, in every environment without types. -/
theorem erased_vars {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hR : R.funTysOk = true) {E0 : Ty → List Binding} :
    ∀ (ps : List (Id × Ty)) (vs : List Value), (∀ p ∈ ps, p ∈ R.vars) →
    List.Forall₂ (fun v T => (OfTy R.ctors R.sorts (sigPlain T) v ∧
      O.has_type R.program (Env.Env [] (E0 T)) v T = true ∧ isFnTy T = false) ∨
      (O.has_type R.program (Env.Env [] (E0 T)) v T = true ∧ isFnTy T = true)) vs
      (ps.map fun p => R.tyOf p.1 p.2) →
    List.Forall₂ (fun v T => isFnTy T = true →
      ∀ E, O.has_type R.program (Env.Env [] E) v (erase T) = true) vs (ps.map Prod.snd)
  | [], _, _, h => by simpa using h
  | (x, T) :: ps, v :: vs, hm, .cons h hs => by
    refine .cons ?_ (erased_vars hO hTW hR ps vs (fun p hp => hm p (by simp [hp])) hs)
    have hx := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hR).1).1 (x, T)
      (hm (x, T) (by simp))
    change (OfTy R.ctors R.sorts (sigPlain (R.tyOf x T)) v ∧
      O.has_type R.program (Env.Env [] (E0 (R.tyOf x T))) v (R.tyOf x T) = true ∧
        isFnTy (R.tyOf x T) = false) ∨
      (O.has_type R.program (Env.Env [] (E0 (R.tyOf x T))) v (R.tyOf x T) = true ∧
        isFnTy (R.tyOf x T) = true) at h
    have hx3 := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hR).2 (x, T)
      (hm (x, T) (by simp)))).2
    change isFnTy T = true → ∀ E, O.has_type R.program (Env.Env [] E) v (erase T) = true
    intro hfT E
    unfold InputRead.tyOf at h hx3
    cases hl : R.funTys.lookup x with
    | none =>
      rw [hl, Option.getD_none] at h hx3
      rcases h with h | h
      · rw [h.2.2] at hfT; cases hfT
      · exact has_type_erase_isFn hO hTW hfT (totalFn_of_check hx3 hfT) h.1 E
    | some T' =>
      rw [hl, Option.getD_some] at h hx3
      simp only [hl] at hx
      have he := Inox.Lowered.tyEq_eq _ _ _ hx
      subst he
      have hfT' : isFnTy T' = true := by
        cases T' <;> exact hfT
      rw [erase_varTy]
      rcases h with h | h
      · rw [h.2.2] at hfT'; cases hfT'
      · exact has_type_erase_isFn hO hTW hfT' (totalFn_of_check hx3 hfT') h.1 E

omit [Bridge.FunTyping] in
theorem isFnTy_of_funPlain {O : Oracle} {R : InputRead} {T : Ty} {v : Value}
    (h : FunPlain O R T v) : isFnTy T = true := by
  cases T <;> simp_all [FunPlain, isArrow, isFnTy]

omit [Bridge.FunTyping] in
/-- `typed_vars`, with the function values of the erasure of their types in every environment
without types. -/
theorem typed_vars_erased {O : Oracle} {R : InputRead} :
    ∀ {vs : List Value} {Ts : List Ty},
    List.Forall₂ (fun v T => (OfTy R.ctors R.sorts T v ∧
      HasNA O R.program T v ∧ isFnTy T = false) ∨
      FunPlain O R T v) vs Ts →
    List.Forall₂ (fun v T => isFnTy T = true →
      ∀ E, O.has_type R.program (Env.Env [] E) v (erase T) = true) vs Ts →
    List.Forall₂ (fun v T => (OfTy R.ctors R.sorts T v ∧
      HasNA O R.program T v ∧ isFnTy T = false) ∨
      (FunPlain O R T v ∧ ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true)) vs Ts
  | _, _, .nil, .nil => .nil
  | _, _, .cons h hs, .cons e es =>
    .cons (h.imp_right fun hf => ⟨hf, e (isFnTy_of_funPlain hf)⟩) (typed_vars_erased hs es)

omit [Bridge.FunTyping] in
theorem funTyped_ofE {O : Oracle} {R : InputRead} {T : Ty} {v : Value}
    (h : (OfTy R.ctors R.sorts T v ∧ isFnTy T = false) ∨
      (FunPlain O R T v ∧ ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true))
    (hT : isFunArrow T = true) :
    FunPlain O R T v ∧ ∀ E, O.has_type R.program (.Env [] E) v (erase T) = true := by
  rcases h with h | h
  · cases T <;> simp [isFunArrow] at hT
    simp [isFnTy] at h
  · exact h

omit [Bridge.FunTyping]

/-- The lookup of type parameters zipped with the erasures of types agrees, up to erasure, with
the substitution that binds them to the types. -/
theorem zip_erase_lookup (tparams : List Id) (Us : List Ty) (x : Id) :
    ((tparams.zip (erase_all Us)).lookup x).map erase =
      (Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types tparams Us []) x).map erase := by
  rw [Inox.TypeSubst.bindS_bind_types_lookup]
  induction tparams generalizing Us with
  | nil => simp
  | cons y ids ih =>
    cases Us with
    | nil => simp [erase_all]
    | cons U Us =>
      simp only [erase_all, List.zip_cons_cons, List.lookup_cons]
      split <;> simp_all [Inox.Semantics.erase_erase]

/-- A type that mentions no variable pairs with itself without pairing variables. -/
theorem pair_closed {n : Nat} {T : Ty} (h : closedIn n [] T = true) :
    pair_type [] [] [] T T = some [] := by
  obtain ⟨ps, hps, -⟩ :=
    Inox.Equivalent.refl_type (Inox.Equivalent.TEq.self []) Inox.Equivalent.Diag.nil T
  rw [hps]
  cases ps with
  | nil => rfl
  | cons p ps =>
    obtain ⟨x, y⟩ := p
    have hf := ((Inox.Equivalent.fr_all (tys1 := []) (tys2 := []) (sizeOf T + 1)).2 T
      (Nat.lt_succ_self _) [] T) _ hps x y List.mem_cons_self
    exact absurd (fv_closedIn n [] T h hf.2.2.1) (by simp)

mutual
/-- The substitution that erases gives a type with the erasure of the type where the type
parameters are replaced everywhere (`dsubst`), by types of the same erasures. -/
theorem erase_tsubst_dsubst {σ1 σ2 : Id → Option Ty}
    (h : ∀ x, (σ1 x).map erase = (σ2 x).map erase) :
    ∀ t : Ty, erase (Inox.Local.tsubst σ1 (erase t)) = erase (Inox.TypeSubst.dsubst σ2 t)
  | .TypeParameter x => by
    have hx := h x
    simp only [erase, Inox.Local.tsubst, Inox.TypeSubst.dsubst]
    cases h1 : σ1 x <;> cases h2 : σ2 x <;> simp_all [erase]
  | .TupleType ts | .ADTType _ ts => by
    simp only [erase, Inox.Local.tsubst, Inox.TypeSubst.dsubst, erase_tsubsts_dsubsts h ts]
  | .SetType u | .BagType u => by
    simp only [erase, Inox.Local.tsubst, Inox.TypeSubst.dsubst, erase_tsubst_dsubst h u]
  | .MapType u w => by
    simp only [erase, Inox.Local.tsubst, Inox.TypeSubst.dsubst, erase_tsubst_dsubst h u,
      erase_tsubst_dsubst h w]
  | .FunctionType ts u => by
    simp only [erase, Inox.Local.tsubst, Inox.TypeSubst.dsubst, erase_tsubsts_dsubsts h ts,
      erase_tsubst_dsubst h u]
  | .RefinementType x b p => by
    simp only [erase, Inox.TypeSubst.dsubst, erase_tsubst_dsubst h b]
  | .PiType ps u => by
    simp only [erase, Inox.Local.tsubst, Inox.TypeSubst.dsubst, erase_tsubsts_psubst h ps,
      erase_tsubst_dsubst h u]
  | .SigmaType ps u => by
    simp only [erase, Inox.Local.tsubst, Inox.TypeSubst.dsubst, erase_all_tsubsts_append,
      erase_tsubsts_psubst h ps, Inox.Local.tsubsts, erase_all,
      erase_tsubst_dsubst h u]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType => rfl
theorem erase_tsubsts_dsubsts {σ1 σ2 : Id → Option Ty}
    (h : ∀ x, (σ1 x).map erase = (σ2 x).map erase) :
    ∀ ts : List Ty, erase_all (Inox.Local.tsubsts σ1 (erase_all ts)) =
      erase_all (Inox.TypeSubst.dsubsts σ2 ts)
  | [] => rfl
  | t :: ts => by
    simp only [erase_all, Inox.Local.tsubsts, Inox.TypeSubst.dsubsts, erase_tsubst_dsubst h t,
      erase_tsubsts_dsubsts h ts]
theorem erase_tsubsts_psubst {σ1 σ2 : Id → Option Ty}
    (h : ∀ x, (σ1 x).map erase = (σ2 x).map erase) :
    ∀ ps : List Param, erase_all (Inox.Local.tsubsts σ1 (erase_params ps)) =
      erase_params (Inox.TypeSubst.psubst σ2 ps)
  | [] => rfl
  | .Param x t :: ps => by
    simp only [erase_params, erase_all, Inox.Local.tsubsts, Inox.TypeSubst.psubst,
      erase_tsubst_dsubst h t, erase_tsubsts_psubst h ps]
end

/-- A function value of a field of a value of a datatype, of the type of the field with the type
arguments of the datatype substituted (as Inox types the fields), is of the types that `FieldFns`
gives it where the field is of `fnFieldOk`. -/
theorem fieldFn_of_has_type {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) {tparams : List Id} {Us : List Ty} {T0 : Ty}
    {w' : List Binding} {v : Value} (hA : isArrow T0 = true)
    (hok : fnFieldOk R (tparams.zip (erase_all Us)) T0 = true)
    (hUs : R.total = true → erase_all Us = Us)
    (h : O.has_type R.program (.Env [] w') v
      (Inox.TypeSubst.dsubst (Inox.TypeSubst.bindS Inox.TypeSubst.noS
        (bind_types tparams Us [])) T0) = true) :
    FunPlain O R (fnFieldTy (arrowAt (tparams.zip (erase_all Us)) T0)) v ∧
      ∀ E, O.has_type R.program (.Env [] E) v
        (erase (fnFieldTy (arrowAt (tparams.zip (erase_all Us)) T0))) = true := by
  have he : erase (fnFieldTy (arrowAt (tparams.zip (erase_all Us)) T0)) =
      erase (Inox.TypeSubst.dsubst (Inox.TypeSubst.bindS Inox.TypeSubst.noS
        (bind_types tparams Us [])) T0) := by
    rw [erase_fnFieldTy, arrowAt, ite_eq_left hA]
    exact erase_tsubst_dsubst (zip_erase_lookup tparams Us) T0
  have hs : (∃ As W, Inox.TypeSubst.dsubst (Inox.TypeSubst.bindS Inox.TypeSubst.noS
        (bind_types tparams Us [])) T0 = .FunctionType As W) ∨
      ∃ qs W, Inox.TypeSubst.dsubst (Inox.TypeSubst.bindS Inox.TypeSubst.noS
        (bind_types tparams Us [])) T0 = .PiType qs W := by
    cases T0 <;> simp [isArrow] at hA <;> simp [Inox.TypeSubst.dsubst]
  simp only [fnFieldOk, Bool.and_eq_true] at hok
  obtain ⟨hok, htot⟩ := hok
  refine ⟨?_, fun E => ?_⟩
  · generalize fnFieldTy (arrowAt (tparams.zip (erase_all Us)) T0) = F at hok he ⊢
    cases F with
    | FunctionType Ts U =>
      exact funPlain_at hO hTW (isArrow_of hs) h rfl he
    | _ => simp at hok
  · rw [he]
    refine has_type_erase_fn hO hTW hs (fun ht => ?_) h E
    have hσ : (Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types tparams Us [])) =
        fun x => (tparams.zip (erase_all Us)).lookup x := by
      funext x; rw [Inox.TypeSubst.bindS_bind_types_lookup, hUs ht]
    rw [← hσ] at htot
    have h1 := totalFnTy_spec (by simpa [ht] using htot)
    have hb : baseTy (Inox.TypeSubst.dsubst (Inox.TypeSubst.bindS Inox.TypeSubst.noS
        (bind_types tparams Us [])) T0) = Inox.TypeSubst.dsubst (Inox.TypeSubst.bindS
          Inox.TypeSubst.noS (bind_types tparams Us [])) T0 := by
      rcases hs with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [h] <;> rfl
    rwa [hb] at h1

/-- The function values of the fields of a value of a datatype of closed type arguments, as Inox
types it, are of the types that `FieldFns` gives them. -/
theorem fieldFns_of_has_type {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) {E : List Binding} {s : Id} {Us : List Ty} {v : Value}
    (hU : ∀ U ∈ Us, pair_type [] [] [] U U = some [])
    (h : O.has_type R.program (.Env [] E) v (.ADTType s Us) = true) :
    FieldFns O R (.ADTType s Us) v := by
  cases v with
  | ADTV c tps vs =>
    unfold FieldFns
    intro fs tparams inv eq hc hs
    have hf := Inox.TypeSubst.adt_fields_dsubst hTW rfl hc hs hU h
    refine hf.imp fun {p w} hp => ?_
    cases p with
    | Param _ T0 =>
      obtain ⟨w', hw⟩ := hp
      exact fun hA hok hUs => fieldFn_of_has_type hO hTW hA hok hUs hw
  | _ => unfold FieldFns; trivial

/-- A function value as Inox types it is of the types that `FnPlainAt` gives it. -/
theorem fnPlainAt_of_has_type {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) {B : List Binding} {T : Ty} {v : Value}
    (hT : (∃ As W, T = .FunctionType As W) ∨ ∃ qs W, T = .PiType qs W)
    (h : O.has_type R.program (.Env [] B) v T = true) : FnPlainAt O R T v := by
  refine fun Ts U he htot => ⟨funPlain_at hO hTW (isArrow_of hT) h rfl he,
    has_type_erase_isFn hO hTW ?_ htot h⟩
  rcases hT with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

mutual
/-- The function values of the components of a value of a type of tuples, at any nesting, as Inox
types them, are of the types that `CompFn` gives them. -/
theorem compFn_of_has_type {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) {B : List Binding} :
    ∀ (T : Ty) (v : Value), O.has_type R.program (.Env [] B) v T = true → CompFn O R T v
  | .TupleType Ts, v, h => by
    obtain ⟨vs, rfl, hvs⟩ := (Inox.Lowered.has_type_tuple hO hTW).mp h
    simp only [CompFn]
    exact compFns_of_has_type hO hTW Ts vs hvs
  | .FunctionType As W, v, h => by
    simp only [CompFn]; exact fnPlainAt_of_has_type hO hTW (.inl ⟨_, _, rfl⟩) h
  | .PiType qs W, v, h => by
    simp only [CompFn]; exact fnPlainAt_of_has_type hO hTW (.inr ⟨_, _, rfl⟩) h
  | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _
  | .RealType, _, _ | .StringType, _, _ | .BVType .., _, _ | .FPType .., _, _
  | .RoundingModeType, _, _ | .PropType, _, _ | .TypeParameter _, _, _ | .SetType _, _, _
  | .BagType _, _, _ | .MapType .., _, _ | .ADTType .., _, _ | .RefinementType .., _, _
  | .SigmaType .., _, _ => by simp [CompFn]
/-- `compFn_of_has_type` of each component. -/
theorem compFns_of_has_type {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) {B : List Binding} :
    ∀ (Ts : List Ty) (vs : List Value),
      List.Forall₂ (fun v t => O.has_type R.program (.Env [] B) v t = true) vs Ts →
      CompFns O R Ts vs
  | [], [], .nil => by simp [CompFns]
  | T :: Ts, v :: vs, .cons h hs => by
    simp only [CompFns]
    exact ⟨compFn_of_has_type hO hTW T v h, compFns_of_has_type hO hTW Ts vs hs⟩
end

/-- The type of function values of `plainTy` of a type of function values is of the erasures of
the types of `FnPlainAt` of the type. -/
theorem fnPlainAt_plainTy {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) {B : List Binding} {T : Ty} {v : Value} (hA : isFnTy T = true)
    (htot : R.total = true → totalFnTy T = true) (h : O.has_type R.program (.Env [] B) v T = true) : CompFn O R (plainTy T) v := by
  by_cases href : ∃ x B p, T = .RefinementType x B p
  · obtain ⟨_, _, _, rfl⟩ := href
    simp [plainTy, CompFn]
  have hT : (∃ As W, T = .FunctionType As W) ∨ ∃ qs W, T = .PiType qs W := by
    cases T <;> simp [isFnTy] at hA href <;> simp
  have hp := fnPlainAt_of_has_type hO hTW hT h
  have hc : FnPlainAt O R (plainTy T) v := by
    refine fun Ts U he _ => ?_
    rw [erase_plainTy] at he ⊢
    exact hp Ts U he htot
  rcases hT with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
    (simp only [plainTy] at hc ⊢; simpa only [CompFn] using hc)

mutual
/-- The function values of the components of a value of a type, at any nesting of dependent
tuples and tuples, as Inox types them, are of the types that `CompFn` of its `sigComp` gives
them. -/
theorem compFn_sigComp {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) :
    ∀ (T : Ty) {B : List Binding} {v : Value}, O.has_type R.program (.Env [] B) v T = true →
      (R.total = true → compTotal T = true) → CompFn O R (sigComp T) v
  | .RefinementType _ T0 _, _, _, h, ht => by
    simp only [sigComp]
    exact compFn_sigComp hO hTW T0 ((Inox.Lowered.has_type_ref hO hTW).1 h).1
      fun hR => by simpa only [compTotal] using ht hR
  | .SigmaType ps U, _, _, h, ht => by
    obtain ⟨vs, rfl, hs⟩ := (Inox.Lowered.has_type_sigma hO hTW).1 h
    simp only [sigComp, CompFn]
    exact compFns_sigComps hO hTW ps U hs fun hR => by
      simpa only [compTotal, Bool.and_eq_true] using ht hR
  | .TupleType Ts, _, _, h, ht => by
    obtain ⟨vs, rfl, hs⟩ := (Inox.Lowered.has_type_tuple hO hTW).1 h
    simp only [sigComp, CompFn]
    exact compFns_sigCompAll hO hTW Ts hs fun hR => by simpa only [compTotal] using ht hR
  | .FunctionType _ _, _, _, h, ht | .PiType _ _, _, _, h, ht => by
    simp only [sigComp]
    exact fnPlainAt_plainTy hO hTW rfl (fun hR => by simpa [compTotal, isFnTy] using ht hR) h
  | .IntegerType, _, _, _, _ | .BooleanType, _, _, _, _ | .UnitType, _, _, _, _
  | .CharType, _, _, _, _ | .RealType, _, _, _, _ | .StringType, _, _, _, _
  | .BVType .., _, _, _, _ | .FPType .., _, _, _, _ | .RoundingModeType, _, _, _, _
  | .PropType, _, _, _, _ | .TypeParameter _, _, _, _, _ | .SetType _, _, _, _, _
  | .BagType _, _, _, _, _ | .MapType .., _, _, _, _ | .ADTType .., _, _, _, _ => by
    simp [sigComp, plainTy, CompFn]
termination_by T => sizeOf T
/-- `compFn_sigComp` of the components of a dependent tuple. -/
theorem compFns_sigComps {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) :
    ∀ (ps : List Param) (U : Ty) {B : List Binding} {vs : List Value},
      Inox.Lowered.SigmaTyped O R.program (.Env [] B) vs ps U →
      (R.total = true → compTotals ps = true ∧ compTotal U = true) →
      CompFns O R (sigComps ps ++ [sigComp U]) vs
  | [], U, _, [v], h, ht => by
    simp only [sigComps, List.nil_append, CompFns, and_true]
    exact compFn_sigComp hO hTW U h fun hR => (ht hR).2
  | [], _, _, [], h, _ | [], _, _, _ :: _ :: _, h, _ | _ :: _, _, _, [], h, _ => by
    simp [Inox.Lowered.SigmaTyped] at h
  | .Param _ t :: ps, U, _, v :: vs, h, ht => by
    simp only [Inox.Lowered.SigmaTyped, env_bind] at h
    simp only [sigComps, List.cons_append, CompFns]
    simp only [compTotals, Bool.and_eq_true] at ht
    exact ⟨compFn_sigComp hO hTW t h.1 fun hR => (ht hR).1.1,
      compFns_sigComps hO hTW ps U h.2 fun hR => ⟨(ht hR).1.2, (ht hR).2⟩⟩
termination_by ps U => sizeOf ps + sizeOf U
/-- `compFn_sigComp` of the components of a tuple. -/
theorem compFns_sigCompAll {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) :
    ∀ (Ts : List Ty) {B : List Binding} {vs : List Value},
      List.Forall₂ (fun v t => O.has_type R.program (.Env [] B) v t = true) vs Ts →
      (R.total = true → compTotalAll Ts = true) → CompFns O R (sigCompAll Ts) vs
  | [], _, [], _, _ => by simp [sigCompAll, CompFns]
  | T :: Ts, _, v :: vs, .cons h hs, ht => by
    simp only [compTotalAll, Bool.and_eq_true] at ht
    exact ⟨compFn_sigComp hO hTW T h fun hR => (ht hR).1,
      compFns_sigCompAll hO hTW Ts hs fun hR => (ht hR).2⟩
termination_by Ts => sizeOf Ts
end

/-- The function values of the fields of the values of the variables of the input, typed as
`InputSolution` types them, are of the types that `FieldFns` gives them: the types of the values
other than function values mention no variable (`funTysOk`). -/
theorem fieldFns_vars {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    (hR : R.funTysOk = true) {B : List Binding} :
    ∀ (ps : List (Id × Ty)) (vs : List Value), (∀ p ∈ ps, p ∈ R.vars) →
    List.Forall₂ (fun v T => (OfTy R.ctors R.sorts (sigPlain T) v ∧
      O.has_type R.program (Env.Env [] B) v T = true ∧ isFnTy T = false) ∨
      (O.has_type R.program (Env.Env [] B) v T = true ∧ isFnTy T = true)) vs
      (ps.map fun p => R.tyOf p.1 p.2) →
    List.Forall₂ (fun v T => FieldFns O R T v) vs (ps.map Prod.snd)
  | [], _, _, h => by simpa using h
  | (x, T) :: ps, v :: vs, hm, .cons h hs => by
    refine .cons ?_ (fieldFns_vars hO hTW hR ps vs (fun p hp => hm p (by simp [hp])) hs)
    have hx := hm (x, T) (by simp)
    have hR' := hR
    unfold InputRead.funTysOk at hR'
    simp only [Bool.and_eq_true] at hR'
    have h1 := List.all_eq_true.mp hR'.1.1 (x, T) hx
    have h3 := List.all_eq_true.mp hR'.2 (x, T) hx
    have ht : O.has_type R.program (Env.Env [] B) v (R.tyOf x T) = true := by
      rcases h with ⟨-, ht, -⟩ | ⟨ht, -⟩ <;> exact ht
    cases T
    case ADTType s Us =>
      have hty : R.tyOf x (.ADTType s Us) = .ADTType s Us := by
        unfold InputRead.tyOf
        simp only at h1
        split at h1
        · next T' hl =>
          rw [hl]
          have he := Inox.Lowered.tyEq_eq 100 _ _ h1
          cases T' <;> simp [varTy, sigComp, plainTy] at he
          simp [he]
        · next hl => rw [hl]; rfl
      simp only [hty] at ht h3
      have hc : closedIn 100 [] (.ADTType s Us) = true := by
        simpa [isFnTy] using (Bool.and_eq_true_iff.mp h3).1
      have hc : ∀ U ∈ Us, closedIn 99 [] U = true := List.all_eq_true.mp (by unfold closedIn at hc; exact hc)
      exact fieldFns_of_has_type hO hTW (fun U hU => pair_closed (hc U hU)) ht
    case TupleType Ts =>
      have hc : CompFn O R (.TupleType Ts) v := by
        unfold InputRead.tyOf at ht
        simp only at h1
        split at h1
        · next T' hl =>
          rw [hl, Option.getD_some] at ht
          have he := Inox.Lowered.tyEq_eq 100 _ _ h1
          by_cases hσ : ∃ qs W, T' = .SigmaType qs W
          · obtain ⟨qs, W, rfl⟩ := hσ
            rw [← he]
            refine compFn_sigComp hO hTW _ ht fun hT => ?_
            have h2 := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hR'.1.2 (x, .TupleType Ts) hx)).2
            simpa [InputRead.tyOf, hl, hT, sigTotal] using h2
          · rw [(varTy_of_not_sigma (fun qs W h => hσ ⟨qs, W, h⟩)).1] at he
            cases T' <;> simp [plainTy] at he
            subst he
            exact compFn_of_has_type hO hTW _ _ ht
        · next hl =>
          rw [hl, Option.getD_none] at ht
          exact compFn_of_has_type hO hTW _ _ ht
      cases v <;> simp only [FieldFns]
      trivial
    all_goals (cases v <;> simp [FieldFns])

end Inox.Joined
