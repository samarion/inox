/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Foralls
import Inox.Joined.ClosedEnv
import Inox.Lowered.TypingOf
import Inox.Joined.LamTR
import Inox.Joined.FnTyErase
import Inox.Joined.ChainLower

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
          have hf := pathSelTy_spec hT (Inox.Simplified.lookup_ctor_mem hlc).1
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
    exact ⟨g0, k, _, p, k', hf, hT', hl, hk⟩
  · cases h

/-- The variable of the input of a path of the input (`pathTy`), and the path of the selections of
the query of its lowering (`SelStep`): a component of a tuple is the component of the lowered
tuple, and a field `f` of a value of a sort is the field of the constructor of Logos that `K`
matches with the first constructor of the sort, at the index of `f` among the fields of that
constructor, where `K` matches every constructor of the sort. -/
def selPathOf (R : InputRead) (K : Id → Option Id) (D : List Data) : Nat → Expr →
    Option (Id × List SelStep)
  | 0, _ => none
  | n + 1, e => match e with
    | .Variable x => some (x, [])
    | .TupleSelect a i =>
      if 1 ≤ i then (selPathOf R K D n a).map fun (x, ps) => (x, ps ++ [.tup (i - 1).toNat])
      else none
    | .ADTSelector a f => match (pathTy R n a).map stripRefs, selPathOf R K D n a with
      | some (.ADTType s _), some (x, ps) =>
        match R.ctors.find? (fun | .Constructor _ s' _ => s' == s) with
        | some (.Constructor c0 _ _) => match lookup_ctor R.ctors c0, K c0 with
          | .Ok (.Constructor _ _ fs), some c' => match findCtor D c' with
            | some (d, i, _) =>
              if R.ctors.all (fun | .Constructor c1 s1 _ => s1 != s || (K c1).isSome) then
                some (x, ps ++ [.adt d.name i ((fs.map paramName).idxOf f)])
              else none
            | none => none
          | _, _ => none
        | none => none
      | _, _ => none
    | _ => none

theorem selPathV_append {D : List Data} : ∀ (ps qs : List SelStep) (w w' : Value),
    SelPathV D (ps ++ qs) w w' → ∃ m, SelPathV D ps w m ∧ SelPathV D qs m w'
  | [], _, w, _, h => ⟨w, rfl, h⟩
  | .tup j :: ps, qs, w, w', h => by
    obtain ⟨ws, w1, hw, hj, hr⟩ := h
    obtain ⟨m, h1, h2⟩ := selPathV_append ps qs w1 w' hr
    exact ⟨m, ⟨ws, w1, hw, hj, h1⟩, h2⟩
  | .adt s i j :: ps, qs, w, w', h => by
    obtain ⟨c, vs, d, fs, w1, hw, hc, hd, hj, hr⟩ := h
    obtain ⟨m, h1, h2⟩ := selPathV_append ps qs w1 w' hr
    exact ⟨m, ⟨c, vs, d, fs, w1, hw, hc, hd, hj, h1⟩, h2⟩

/-- A component of the values lowered along types is lowered along its type. -/
theorem lowerTs_getElem? {cs : List Constructor} {ss : List ADTSort} {cd : Ty → Value → Int}
    {K : Id → Option Id} : ∀ (Ts : List Ty) (vs : List Value) (j : Nat) {T : Ty} {v : Value},
    Ts[j]? = some T → vs[j]? = some v →
    (lowerTs cs ss cd K Ts vs)[j]? = some (lowerT cs ss cd K T v)
  | [], _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h
  | T :: Ts, v :: vs, 0, _, _, h1, h2 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
    subst h1; subst h2
    simp [lowerTs]
  | T :: Ts, v :: vs, j + 1, _, _, h1, h2 => by
    simp only [List.getElem?_cons_succ] at h1 h2
    simpa [lowerTs] using lowerTs_getElem? Ts vs j h1 h2

/-- A field of the first name `f` is at the index of `f` among the fields, with its type. -/
theorem select_field_idx : ∀ {fs : List Param} {vs : List Value} {f : Id} {u : Value} {U : Ty},
    select_field fs vs f = .Ok u → fieldTy fs f = some U →
      vs[(fs.map paramName).idxOf f]? = some u ∧
      (param_types fs)[(fs.map paramName).idxOf f]? = some U
  | [], _, _, _, _, h, _ => by simp [select_field] at h
  | .Param g _ :: fs, [], f, u, _, h, _ => by simp [select_field] at h
  | .Param g _ :: fs, w :: vs, f, u, U, h, hU => by
    simp only [select_field] at h
    simp only [fieldTy] at hU
    by_cases he : g = f
    · subst he
      simp only [↓reduceDIte, Result.Ok.injEq] at h
      simp only [↓reduceIte, Option.some.injEq] at hU
      subst h; subst hU
      simp [paramName, param_types]
    · simp only [he, ↓reduceDIte] at h
      simp only [he, ↓reduceIte] at hU
      obtain ⟨h1, h2⟩ := select_field_idx h hU
      simp only [List.map_cons, paramName, param_types, List.idxOf_cons, beq_iff_eq, he, ↓reduceIte,
        List.getElem?_cons_succ]
      exact ⟨h1, h2⟩

mutual
/-- A plain type (`Inox.Local.plainTy`) has no refinement and no dependency. -/
theorem erase_of_plainTy {ok bd : Id → Bool} :
    ∀ {T : Ty}, Inox.Local.plainTy ok bd T = true → erase T = T
  | .TupleType ts, h => by
    simp only [Inox.Local.plainTy] at h
    simp only [erase, erase_all_of_plainTys h]
  | .SetType _, h | .BagType _, h => by
    simp only [Inox.Local.plainTy] at h
    simp only [erase, erase_of_plainTy h]
  | .MapType _ _, h => by
    simp only [Inox.Local.plainTy, Bool.and_eq_true] at h
    simp only [erase, erase_of_plainTy h.1, erase_of_plainTy h.2]
  | .ADTType _ [], _ => by simp [erase, erase_all]
  | .ADTType _ (t :: ts), h => by
    simp only [Inox.Local.plainTy, List.isEmpty_cons, Bool.false_or, Bool.and_eq_true] at h
    simp only [erase, erase_all_of_plainTys h.2]
  | .TypeParameter _, _ | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _
  | .RealType, _ | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ => rfl
  | .FunctionType _ _, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h
  | .PropType, h => by simp [Inox.Local.plainTy, Inox.Local.primTy] at h
theorem erase_all_of_plainTys {ok bd : Id → Bool} :
    ∀ {Ts : List Ty}, Inox.Local.plainTys ok bd Ts = true → erase_all Ts = Ts
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [Inox.Local.plainTys, Bool.and_eq_true] at h
    simp only [erase_all, erase_of_plainTy h.1, erase_all_of_plainTys h.2]
end

/-- The type of a field at type arguments (`fieldTyAt`) is, without refinements, the one that
values are lowered along (`ctorTys`). -/
theorem erase_fieldTyAt {ok : Id → Bool} {σ : List (Id × Ty)} {U T : Ty}
    (h : fieldTyAt ok σ U = some T) : erase (esubst (fun a => σ.lookup a) U) = erase T := by
  have hgen : ∀ U : Ty, (if σ.isEmpty then some U
      else if Inox.Local.plainTy ok (fun a => (σ.lookup a).isSome) U then
        some (Inox.Local.tsubst (fun a => σ.lookup a) U)
      else none) = some T → erase (esubst (fun a => σ.lookup a) U) = erase T := by
    intro U h
    split at h
    · next hσ =>
      cases h
      cases List.isEmpty_iff.mp hσ
      have := erase_tsubst_dsubst (σ1 := fun _ => none) (σ2 := Inox.TypeSubst.noS)
        (fun _ => rfl) T
      rw [Inox.TypeSubst.dsubst_noS] at this
      exact this
    · split at h
      · next hp =>
        cases h
        rw [esubst, erase_of_plainTy hp]
      · cases h
  cases U with
  | TypeParameter a =>
    simp only [fieldTyAt] at h
    simp only [esubst, erase, Inox.Local.tsubst, h]
  | _ => exact hgen _ h

/-- The type without the refinements around it has the erasure of the type. -/
theorem erase_stripRefs : ∀ T : Ty, erase (stripRefs T) = erase T
  | .RefinementType _ B _ => by simp only [stripRefs, erase, erase_stripRefs B]
  | .TupleType _ | .FunctionType _ _ | .PiType _ _ | .SigmaType _ _ | .IntegerType | .BooleanType
  | .UnitType | .CharType | .RealType | .StringType | .BVType _ _ | .FPType _ _
  | .RoundingModeType | .TypeParameter _ | .SetType _ | .BagType _ | .MapType _ _ | .ADTType _ _
  | .PropType => rfl

/-- With codes that read the types without refinements, values are lowered alike along types that
are the same without refinements. -/
theorem lowerT_congr {cs : List Constructor} {ss : List ADTSort} {c : Ty → Value → Int}
    {K : Id → Option Id} {T U : Ty} (h : erase T = erase U) (v : Value) :
    lowerT cs ss (fun T => c (erase T)) K T v = lowerT cs ss (fun T => c (erase T)) K U v := by
  rw [lowerT_erase T v, h, ← lowerT_erase U v]

/-- The types of `funTys` are, without refinements, those of the variables of the input. -/
theorem erase_tyOf {R : InputRead} (hR : R.funTysOk = true) {x : Id} {T : Ty}
    (hx : R.vars.lookup x = some T) : erase (R.tyOf x T) = erase T := by
  unfold InputRead.funTysOk at hR
  simp only [Bool.and_eq_true] at hR
  have h1 := List.all_eq_true.mp hR.1.1 (x, T) (Inox.Lowered.mem_of_lookup hx)
  unfold InputRead.tyOf
  simp only at h1
  cases hl : R.funTys.lookup x with
  | none => rfl
  | some T' =>
    simp only [hl] at h1
    rw [Option.getD_some, ← erase_plainTy, Inox.Lowered.tyEq_eq 100 _ _ h1]

/-- The lowering of the value of a path of the input along its type is the value down the path of
selections of `selPathOf` from the lowering of the value of its variable along the type of the
variable, with codes that read the types without refinements. -/
theorem selPath_low {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {c : Ty → Value → Int} {K : Id → Option Id} {D : List Data} (hD : DataOk D)
    (hK : ∀ c d c', K c = some c' → K d = some c' → c = d) {bs : List Binding}
    (hV : ∀ x T0, R.vars.lookup x = some T0 → closedIn 100 [] (R.tyOf x T0) = true →
      ∃ v, lookup_var bs x = .Ok v ∧ O.has_type R.program (.Env [] []) v (R.tyOf x T0) = true) :
    ∀ n p T x ps, pathTy R n p = some T → selPathOf R K D n p = some (x, ps) →
      ∃ bv T0, lookup_var bs x = .Ok bv ∧ R.vars.lookup x = some T0 ∧ ∀ u,
        (∀ A G fuel, fevalA A G O R.program fuel (.Env [] bs) p = .Ok u) →
        ∀ w1, SelPathV D ps
          (lowerT R.ctors R.sorts (fun T => c (erase T)) K (R.tyOf x T0) bv) w1 →
          w1 = lowerT R.ctors R.sorts (fun T => c (erase T)) K T u
  | 0, _, _, _, _, h, _ => by simp [pathTy] at h
  | n + 1, p, T, x, ps, hT, hs => by
    cases p with
    | Variable y =>
      simp only [selPathOf, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨h1, h2⟩ := hs
      subst h1; subst h2
      simp only [pathTy] at hT
      cases hx : R.vars.lookup y with
      | none => simp [hx] at hT
      | some T0 =>
        simp only [hx, Option.bind_some] at hT
        obtain ⟨rfl, hc⟩ := closedTy_some hT
        obtain ⟨v, hv, -⟩ := hV y T0 hx hc
        refine ⟨v, T0, hv, rfl, fun u hu w1 hw1 => ?_⟩
        have h0 : lookup_var bs y = .Ok u := by
          simpa [fevalA, env_vars] using hu ⟨fun _ _ _ => none, fun _ _ => none⟩ (fun _ => none) 0
        rw [hv] at h0
        cases h0
        exact hw1
    | TupleSelect a i =>
      simp only [selPathOf] at hs
      by_cases hi : 1 ≤ i
      swap
      · simp [hi] at hs
      rw [ite_eq_left hi] at hs
      cases ha : selPathOf R K D n a with
      | none => simp [ha] at hs
      | some xp =>
        obtain ⟨x0, ps0⟩ := xp
        simp only [ha, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨h1, h2⟩ := hs
        subst h1; subst h2
        simp only [pathTy] at hT
        split at hT
        swap
        · cases hT
        next ts hts =>
        obtain ⟨Ta, hTa, hts⟩ := Option.map_eq_some_iff.mp hts
        rw [ite_eq_left hi] at hT
        cases hti : ts[(i - 1).toNat]? with
        | none => simp only [hti, Option.bind_none] at hT; cases hT
        | some T1 =>
        simp only [hti, Option.bind_some] at hT
        obtain ⟨rfl, -⟩ := closedTy_some hT
        obtain ⟨bv, T0, hbv, hx0, hlow⟩ := selPath_low hO hTW hD hK hV n a _ x0 ps0 hTa ha
        obtain ⟨-, va, hva, hvaT⟩ := pathTy_eval hO hTW hV n a _ hTa
        replace hvaT := has_type_stripRefs hO hTW hvaT
        rw [hts] at hvaT
        obtain ⟨vs, rfl, -⟩ := (Inox.Lowered.has_type_tuple hO hTW).mp hvaT
        refine ⟨bv, T0, hbv, hx0, fun u hu w1 hw1 => ?_⟩
        obtain ⟨m, hm1, hm2⟩ := selPathV_append ps0 _ _ _ hw1
        have hm := hlow _ hva m hm1
        rw [lowerT_congr (erase_stripRefs Ta).symm, hts] at hm
        subst hm
        obtain ⟨ws, w2, hws, hj, hr⟩ := hm2
        simp only [lowerT, Value.TupleV.injEq] at hws
        subst hws
        have hr' : w1 = w2 := hr
        subst hr'
        have h0 := hu ⟨fun _ _ _ => none, fun _ _ => none⟩ (fun _ => none) 0
        simp only [fevalA, hva] at h0
        obtain ⟨-, hu'⟩ := nth_spec vs i u h0
        rw [lowerTs_getElem? ts vs _ hti hu', Option.some.injEq] at hj
        exact hj.symm
    | ADTSelector a f =>
      simp only [selPathOf] at hs
      simp only [pathTy] at hT
      split at hT
      swap
      · cases hT
      next s tps hts =>
      cases ha : selPathOf R K D n a with
      | none => simp [ha, hts] at hs
      | some xp =>
      obtain ⟨x0, ps0⟩ := xp
      simp only [hts, ha] at hs
      obtain ⟨Ta, hTa, hts⟩ := Option.map_eq_some_iff.mp hts
      cases hT1 : pathSelTy R s tps f with
      | none => simp [hT1] at hT
      | some T1 =>
      simp only [hT1, Option.bind_some] at hT
      obtain ⟨rfl, -⟩ := closedTy_some hT
      split at hs
      swap
      · cases hs
      next c0 s0 fs00 hk =>
      split at hs
      swap
      · cases hs
      next c0' s0' fs c' hlc0 hK0 =>
      split at hs
      swap
      · cases hs
      next d i fq hfc =>
      split at hs
      swap
      · cases hs
      next hall =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨h1, h2⟩ := hs
      subst h1; subst h2
      obtain ⟨bv, T0, hbv, hx0, hlow⟩ := selPath_low hO hTW hD hK hV n a _ x0 ps0 hTa ha
      obtain ⟨-, va, hva, hvaT⟩ := pathTy_eval hO hTW hV n a _ hTa
      replace hvaT := has_type_stripRefs hO hTW hvaT
      rw [hts] at hvaT
      obtain ⟨c1, vtps, vs, c2, fields, s1, tparams, inv, eq, rfl, hlc, hsrt, -, hpt, -⟩ :=
        (Inox.Lowered.has_type_adt hO hTW).mp hvaT
      obtain ⟨hmem, sk, fk, hk1⟩ := Inox.Simplified.lookup_ctor_mem hlc
      injection hk1 with hk1a hk1b hk1c
      subst hk1a
      have hf := pathSelTy_spec hT1 hmem
      rw [show sortSub R.sorts s tps = tparams.zip tps by simp [sortSub, hsrt]] at hf
      refine ⟨bv, T0, hbv, hx0, fun u hu w1 hw1 => ?_⟩
      obtain ⟨m, hm1, hm2⟩ := selPathV_append ps0 _ _ _ hw1
      have hm := hlow _ hva m hm1
      rw [lowerT_congr (erase_stripRefs Ta).symm, hts] at hm
      have hct : ctorTys R.ctors R.sorts s tps c2 =
          some ((param_types fields).map (esubst fun x => (tparams.zip tps).lookup x)) := by
        simp [ctorTys, hlc, hsrt]
      simp only [lowerT, hct] at hm
      subst hm
      obtain ⟨c3, vs2, d2, fs2, w2, hw2, hc2, hd2, hj, hr⟩ := hm2
      have hr' : w1 = w2 := hr
      subst hr'
      simp only [Value.ADTV.injEq] at hw2
      obtain ⟨hc2e, -, hvs2⟩ := hw2
      subst hvs2
      -- the constructor of the value is matched, as all those of its sort are
      have hKc := List.all_eq_true.mp hall _ hmem
      simp only [bne_self_eq_false, Bool.false_or] at hKc
      obtain ⟨c4, hc4⟩ := Option.isSome_iff_exists.mp hKc
      rw [hc4, Option.getD_some] at hc2e
      have hdd := data_eq_of_name hD.nodup (findCtor_spec hc2).1 (findCtor_spec hfc).1 hd2
      subst hdd
      have he := (findCtor_spec hc2).2.symm.trans (findCtor_spec hfc).2
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      have hc4' := hc4
      rw [hc2e, he.1] at hc4'
      have hcc := hK _ _ _ hc4' hK0
      subst hcc
      rw [hlc] at hlc0
      simp only [Result.Ok.injEq, Constructor.Constructor.injEq] at hlc0
      obtain ⟨-, -, hfs⟩ := hlc0
      subst hfs
      have h0 := hu ⟨fun _ _ _ => none, fun _ _ => none⟩ (fun _ => none) 0
      simp only [fevalA, hva] at h0
      simp only [InputRead.program, hlc] at h0
      cases hU : fieldTy fields f with
      | none => simp [hU] at hf
      | some U =>
        simp only [hU, Option.bind_some] at hf
        obtain ⟨h1, h2⟩ := select_field_idx h0 hU
        rw [lowerTs_getElem? _ vs _ (by rw [List.getElem?_map, h2]; rfl) h1,
          Option.some.injEq] at hj
        rw [← hj]
        exact lowerT_congr (erase_fieldTyAt hf) u
    | _ => simp [selPathOf] at hs

end Inox.Joined
