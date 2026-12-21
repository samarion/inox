/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Foralls
import Inox.Joined.ClosedEnv
import Inox.Lowered.TypingOf
import Inox.Joined.LamTR

/-!
# The values of the paths of the input

An expression of the input that selects components of a variable of the input, of tuples and of
values of datatypes, whose type mentions no variable (`pathTy`), has a value of that type, at any
fuel. A typing symbol of the query of that type holds of its lowering (`pathTypedAsm`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos

/-- Kinds that `vkSame` accepts relate values alike. -/
theorem vk_of_vkSame {K : Id → Option Id} {C : Codes} {a b : LK} (h : vkSame a b = true)
    {v v' : Value} (hv : VK K C b v v') : VK K C a v v' := by
  unfold vkSame at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rw [Inox.Lowered.lkEqB_eq h]; exact hv
  · simp only [Bool.and_eq_true] at h
    obtain ⟨ha, hb⟩ := h
    have hr : VK K C b v v' = VR K C v v' := by
      cases b <;> first | rfl | simp at hb
    have hr' : VK K C a v v' = VR K C v v' := by
      cases a <;> first | rfl | simp at ha
    rw [hr']; rw [hr] at hv; exact hv

theorem bind_types_zip_nil : ∀ {tparams : List Id} {tps : List Ty} (tenv : List TypeBinding),
    tparams.zip tps = [] → bind_types tparams tps tenv = []
  | [], _, _, _ => by simp [bind_types]
  | _ :: _, [], _, _ => by simp [bind_types]
  | _ :: _, _ :: _, _, h => by simp at h

/-- The sorts of `plainOk` are plain (`Inox.Local.PlainSorts`). -/
theorem plainOk_plain (R : InputRead) : Inox.Local.PlainSorts R.program (plainOk R) := by
  unfold plainOk
  simp only
  split
  · next h => exact Inox.Local.plainSorts_of_check (P := R.sorted) h
  · generalize R.program = P
    cases P
    exact ⟨fun _ _ _ _ _ h => by simp at h, fun _ _ _ _ h => by simp at h⟩

/-- A field of the declared type `U`, typed where the type parameters of its datatype are bound
to the type arguments `tps`, is of its type at these type arguments (`fieldTyAt`). -/
theorem fieldTyAt_typed {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    {ok : Id → Bool} (hP : Inox.Local.PlainSorts P ok)
    {tparams : List Id} {tps : List Ty} {E : Env} {u : Value} {U T : Ty}
    (hE : env_types E = bind_types tparams tps [])
    (hT : fieldTyAt ok (tparams.zip tps) U = some T) (hu : O.has_type P E u U = true) :
    ∃ E', env_types E' = [] ∧ O.has_type P E' u T = true := by
  cases U with
  | TypeParameter a =>
    simp only [fieldTyAt] at hT
    (rw [(hTW.so hO).has_type] at hu <;> try twf)
    simp only [hE, lookup_type_bind [] tparams tps hT] at hu
    exact ⟨_, rfl, hu⟩
  | _ =>
    simp only [fieldTyAt] at hT
    split at hT
    · next hz =>
      cases hT
      exact ⟨E, by rw [hE, bind_types_zip_nil _ (List.isEmpty_iff.mp hz)], hu⟩
    · split at hT
      · next hF =>
        cases hT
        obtain ⟨te, w⟩ := E
        simp only [env_types] at hE
        subst hE
        exact ⟨_, rfl, Inox.Local.has_type_argsC hO hTW hP hF hu⟩
      · cases hT

/-- The component `i` of the values `vs` related to the types `ts`. -/
theorem nth_typed {Q : Value → Ty → Prop} :
    ∀ (vs : List Value) (ts : List Ty), List.Forall₂ Q vs ts → ∀ (i : Int) (T : Ty), 1 ≤ i →
      ts[(i - 1).toNat]? = some T → ∃ w, nth vs i = .Ok w ∧ Q w T
  | [], [], _, i, T, _, h => by simp at h
  | v :: vs, t :: ts, .cons hv hvs, i, T, hi, h => by
    by_cases h1 : i = 1
    · subst h1
      simp only [sub_self, Int.toNat_zero, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨v, by simp [nth], hv⟩
    · have h2 : (i - 1).toNat = ((i - 1) - 1).toNat + 1 := by omega
      rw [h2, List.getElem?_cons_succ] at h
      obtain ⟨w, hw, hwT⟩ := nth_typed vs ts hvs (i - 1) T (by omega) h
      exact ⟨w, by rw [nth, dite_eq_right h1]; exact hw, hwT⟩

theorem closedTy_some {T T' : Ty} (h : pathClosedTy T = some T') :
    T = T' ∧ closedIn 100 [] T = true := by
  unfold pathClosedTy at h
  split at h
  · cases h; exact ⟨rfl, ‹_›⟩
  · cases h

/-- A value of a type is of the type without the refinements around it. -/
theorem has_type_stripRefs {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    {P : Program} {E : Env} {v : Value} :
    ∀ {T : Ty}, O.has_type P E v T = true → O.has_type P E v (stripRefs T) = true
  | .RefinementType _ B _, h => by
    simp only [stripRefs]
    exact has_type_stripRefs hO hTW ((Inox.Lowered.has_type_ref hO hTW).1 h).1
  | .TupleType _, h | .FunctionType _ _, h | .PiType _ _, h
  | .SigmaType _ _, h | .IntegerType, h | .BooleanType, h | .UnitType, h
  | .CharType, h | .RealType, h | .StringType, h | .BVType _ _, h
  | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h | .SetType _, h
  | .BagType _, h | .MapType _ _, h | .ADTType _ _, h | .PropType, h => h

/-- The type of a field of a sort is the one that each of its constructors gives it. -/
theorem pathSelTy_spec {R : InputRead} {s sel : Id} {tps : List Ty} {T : Ty}
    (h : pathSelTy R s tps sel = some T) {c : Id} {fs : List Param}
    (hc : Constructor.Constructor c s fs ∈ R.ctors) :
    (fieldTy fs sel).bind (fieldTyAt (plainOk R) (sortSub R.sorts s tps)) = some T := by
  unfold pathSelTy at h
  simp only at h
  split at h
  · split at h
    · next hall =>
      cases h
      have hf := List.all_eq_true.mp hall _ hc
      simp only [bne_self_eq_false, Bool.false_or, Option.any_eq_true] at hf
      obtain ⟨T', hT', he⟩ := hf
      rw [hT', Inox.Lowered.tyEq_eq _ _ _ he]
    · cases h
  · cases h

/-- A path of the input (`pathTy`) has a value of its type, at any fuel, where the variables of the
input of types that mention no variable have values of their types. -/
theorem pathTy_eval {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {bs : List Binding}
    (hV : ∀ x T0, R.vars.lookup x = some T0 → closedIn 100 [] (R.tyOf x T0) = true →
      ∃ v, lookup_var bs x = .Ok v ∧ O.has_type R.program (.Env [] []) v (R.tyOf x T0) = true) :
    ∀ n p T, pathTy R n p = some T → closedIn 100 [] T = true ∧
      ∃ v, (∀ A G fuel, fevalA A G O R.program fuel (.Env [] bs) p = .Ok v) ∧
        O.has_type R.program (.Env [] []) v T = true
  | 0, _, _, h => by simp [pathTy] at h
  | n + 1, e, T, h => by
    unfold pathTy at h
    split at h
    · next x =>
      cases hx : R.vars.lookup x with
      | none => simp [hx] at h
      | some T0 =>
        simp only [hx, Option.bind_some] at h
        obtain ⟨rfl, hc⟩ := closedTy_some h
        obtain ⟨v, hv, hvT⟩ := hV x T0 hx hc
        exact ⟨hc, v, fun A G fuel => by simpa [fevalA, env_vars] using hv, hvT⟩
    · next a i =>
      split at h
      · next ts hts =>
        obtain ⟨Ta, hTa, hts⟩ := Option.map_eq_some_iff.mp hts
        split at h
        · next hi =>
          cases hT : ts[(i - 1).toNat]? with
          | none => simp only [hT, Option.bind_none] at h; cases h
          | some T1 =>
            simp only [hT, Option.bind_some] at h
            obtain ⟨rfl, hc⟩ := closedTy_some h
            obtain ⟨-, va, hva, hvaT⟩ := pathTy_eval hO hTW hV n a _ hTa
            replace hvaT := has_type_stripRefs hO hTW hvaT
            rw [hts] at hvaT
            obtain ⟨vs, rfl, hvs⟩ := (Inox.Lowered.has_type_tuple hO hTW).mp hvaT
            obtain ⟨w, hw, hwT⟩ := nth_typed vs ts hvs i T1 hi hT
            exact ⟨hc, w, fun A G fuel => by simp [fevalA, hva A G fuel, hw], hwT⟩
        · cases h
      · cases h
    · next a sel =>
      split at h
      · next s tps hs =>
        obtain ⟨Ta, hTa, hs⟩ := Option.map_eq_some_iff.mp hs
        cases hT : pathSelTy R s tps sel with
        | none => simp [hT] at h
        | some T1 =>
          simp only [hT, Option.bind_some] at h
          obtain ⟨rfl, hc⟩ := closedTy_some h
          obtain ⟨-, va, hva, hvaT⟩ := pathTy_eval hO hTW hV n a _ hTa
          replace hvaT := has_type_stripRefs hO hTW hvaT
          rw [hs] at hvaT
          obtain ⟨c, vtps, vs, fs, tparams, rfl, hlc, hσ, hps⟩ :=
            Inox.Joined.has_type_adt hO hTW hvaT
          have hf := pathSelTy_spec hT (lookup_ctor_mem hlc).1
          cases hU : fieldTy fs sel with
          | none => simp [hU] at hf
          | some U =>
            simp only [hU, Option.bind_some] at hf
            obtain ⟨w, E1, hw, hE1, hwU⟩ := select_field_ty hO hTW hps hU
            rw [hσ] at hf
            obtain ⟨⟨ts, E2⟩, hE2, hwT⟩ :=
              fieldTyAt_typed hO hTW (plainOk_plain R) (by rw [hE1]; rfl) hf hwU
            simp only [env_types] at hE2
            subst hE2
            refine ⟨hc, w, fun A G fuel => ?_, has_type_closed hO hTW hc hwT⟩
            simp only [fevalA, hva A G fuel]
            simp only [InputRead.program, hlc, hw]
      · cases h
    · cases h

/-- What `pathLowers` says. -/
theorem pathLowers_spec {R : InputRead} {L : Link} {ok : LK → Bool} {p e : Expr}
    (h : pathLowers R L ok p e = true) :
    ∃ k, Inox.Lowered.lower (L.sig R) L.lamCode 1000 (L.ctx R) p = some (e, k) ∧ ok k = true := by
  unfold pathLowers at h
  split at h
  · next e' k hl =>
    simp only [Bool.and_eq_true] at h
    rw [Inox.Lowered.exprEq_eq _ _ _ h.1] at hl
    exact ⟨k, hl, h.2⟩
  · cases h

/-- A kind that `symKind` accepts relates the values that the other one relates. -/
theorem vk_of_symKind {K : Id → Option Id} {C : Codes} {a b : LK} (h : symKind a b = true)
    {v v' : Value} (hv : VK K C b v v') : VK K C a v v' := by
  unfold symKind at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact vk_of_vkSame h hv
  · cases a <;> cases b <;> simp at h
    exact (vk_code.mp hv).1

/-- What `pathTypedAsm` says: `e` is the lowering of a path of the input, of the type of the typing
symbol `g`. -/
theorem pathTypedAsm_spec {R : InputRead} {L : Link} {g : Id} {e : Expr}
    (h : pathTypedAsm R L g e = true) :
    ∃ g0 k T p k', L.tys.find? (·.1 == g) = some (g0, k, T) ∧ pathTy R 1000 p = some T ∧
      Inox.Lowered.lower (L.sig R) L.lamCode 1000 (L.ctx R) p = some (e, k') ∧
      symKind k k' = true := by
  unfold pathTypedAsm at h
  split at h
  · next g0 k T hf =>
    obtain ⟨p, -, hp⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, Option.any_eq_true] at hp
    obtain ⟨⟨T', hT', he⟩, hl⟩ := hp
    cases Inox.Lowered.tyEq_eq _ _ _ he
    obtain ⟨k', hl, hk⟩ := pathLowers_spec hl
    exact ⟨g0, k, T', p, k', hf, hT', hl, hk⟩
  · cases h

end Inox.Joined
