/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.AlphaTypes
import Inox.Joined.CollParams
import Inox.Joined.DeepGuard
import Inox.Joined.Foralls
import Inox.Joined.ParamGuards
import Inox.Joined.ParamTyping

/-!
# The typing symbols of the parameters of uninterpreted functions

The refinements of the result of an uninterpreted function hold where its arguments are of the types
of its parameters. The query asks for that by the typing symbols of these types at the lowered
arguments (`Link.uguardOf`):

- `uguard_total`: each of these symbols has a Boolean value of every value.
- `params_of_syms`: where they are all `true`, the arguments are of the types of the parameters. For
  values without function values the lowering decides the type; for function values, with contracts at
  any depth, the class of the function value does, with the strict meaning of the symbol
  (`Link.opn`).
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (OfTy OfTys)

/-- The kind of the arguments of a type is that of its values without its refinements. -/
theorem argK_baseTy {τ : List (Id × Id)} {ds : Insts} {cg : List (Ty × Id)} : ∀ T : Ty,
    argK τ ds cg (baseTy T) = argK τ ds cg T
  | .RefinementType _ T _ => by simp only [baseTy, argK]; exact argK_baseTy T
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .TupleType _ | .SetType _ | .BagType _
  | .MapType _ _ | .FunctionType _ _ | .ADTType _ _ | .PropType | .PiType _ _
  | .SigmaType _ _ => rfl

theorem argN_baseTy {L : Link} {R : InputRead} : ∀ {T : Ty}, L.argN R T = true →
    L.argN R (baseTy T) = true
  | .RefinementType _ T _, h => by
    simp only [Link.argN] at h; simp only [baseTy]; exact argN_baseTy h
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h
  | .TupleType _, h | .SetType _, h | .BagType _, h | .MapType _ _, h | .FunctionType _ _, h
  | .ADTType _ _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => h

theorem totalFns_program (R : InputRead) : totalFns R.program = R.total := by
  cases h : R.total <;> simp [totalFns, InputRead.program, h]

theorem fnPar_isFnTy {L : Link} {R : InputRead} {T : Ty} (h : L.fnPar R T = true) :
    isFnTy T = true := by
  simp only [Link.fnPar, Bool.or_eq_true] at h
  have h : isArrow (baseTy T) = true :=
    h.elim (fun h => (fnArg_spec h).2) fun h => (fnArg_spec h).2
  rw [← isFnTy_baseTy]
  generalize baseTy T = U at h
  cases U <;> simp_all [isArrow, isFnTy]

/-- The strict symbols: those of function types that guard the results of an uninterpreted
function. -/
theorem opn_uguard {L : Link} {R : InputRead} {f f' t : Id} {tps : List Id} {F : Ty}
    (hfd : R.unintTys.find? (·.1 == f) = some (f', tps, F)) {ts : List (Option Id)}
    (hts : L.uguardOf R f = some ts) (ht : some t ∈ ts) {g : Id} {k : LK} {T : Ty}
    (hf : L.tys.find? (·.1 == t) = some (g, k, T)) (hT : isFnTy T = true) : L.opn R t = false := by
  have hm := List.mem_of_find?_eq_some hfd
  have he : f' = f := by simpa using List.find?_some hfd
  subst he
  simp only [Link.opn, hf, Option.any_some, hT, Bool.not_true, Bool.false_or,
    Bool.not_eq_false', List.any_eq_true]
  exact ⟨_, hm, by simp only [hts, Option.any_some]; exact List.contains_iff_mem.mpr ht⟩

theorem paramSyms_mem {L : Link} {R : InputRead} : ∀ {Ts : List Ty} {ts : List (Option Id)},
    L.paramSyms R Ts = some ts → ∀ t, some t ∈ ts → ∃ T, L.paramSym R T = some (some t)
  | [], ts, h, t, ht => by
    simp only [Link.paramSyms, symsBy, Option.some.injEq] at h; subst h; cases ht
  | T :: Ts, ts, h, t, ht => by
    simp only [Link.paramSyms, symsBy] at h
    split at h
    · next t1 ts' h1 h2 =>
      cases h
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨T, h1⟩
      · exact paramSyms_mem h2 t ht
    · cases h

/-- No dispatcher applies the codes of the values of a type of no function values. -/
theorem fnTyGraph_noFn {R : InputRead} {L : Link} {T : Ty} (h : isFnTy T = false) :
    (fnTyGraph (L.cg R) T).isNone = true := by
  cases hg : fnTyGraph (L.cg R) T with
  | none => rfl
  | some g => rw [isFnTy_of_graph hg] at h; cases h

/-- The typing symbols of the parameters are `true` or `false` of every value, where the graph
interprets the typing symbols of the link. -/
theorem uguard_total {O : Oracle} {R : InputRead} {L : Link} {G : Graph} {P : Program}
    {K : CMap} {f : Id} {ts : List (Option Id)}
    (hts : L.uguardOf R f = some ts)
    (hG : ∀ t, some t ∈ ts → ∀ g k T, L.tys.find? (·.1 == t) = some (g, k, T) →
      ∃ s D C, G t = some (typingGB s D O P K C (.Env [] []) k T)) :
    ∀ t, some t ∈ ts → ∃ gt, G t = some gt ∧ ∀ v, ∃ b, gt [v] = .Ok (.BoolV b) := by
  intro t ht
  have h : ∃ Ts, L.paramSyms R Ts = some ts := by
    unfold Link.uguardOf at hts
    split at hts
    · split at hts
      · cases hts
      · exact ⟨_, hts⟩
    · cases hts
  obtain ⟨Ts, h⟩ := h
  obtain ⟨T, hT⟩ := paramSyms_mem h t ht
  obtain ⟨-, -, g, k, T, hf, -⟩ := paramSym_some hT
  obtain ⟨s, D, C, hg⟩ := hG t ht g _ T hf
  classical
  exact ⟨_, hg, fun v => ⟨_, rfl⟩⟩

/-- The kind of the values of a parameter of an uninterpreted function without its refinements is
that at which the applications of its codes take it. -/
theorem parKind_eq {L : Link} {R : InputRead} {b : Bool} {T : Ty} (h : L.refPar R b T = true) :
    paramKind L.τ (L.ds R) L.fg (L.cg R) T = L.parKind R T ∨ b = false := by
  cases b with
  | false => exact .inr rfl
  | true =>
    refine .inl ?_
    simp only [Link.refPar, Bool.or_eq_true, Bool.and_eq_true, Bool.not_true, Bool.false_or] at h
    rcases h with h | ⟨-, h⟩
    · simp only [Link.argC, Bool.and_eq_true, Bool.not_eq_true'] at h
      rw [Link.parKind, paramKind_argK h.1, paramKind_argK (by rw [isFnTy_baseTy]; exact h.1),
        argK_baseTy]
    · cases T <;> simp [isArrow] at h <;> rfl

/-- A parameter of `Link.refPar` is of a type of arguments of function values, without its
refinements. -/
theorem refPar_arg {L : Link} {R : InputRead} {b : Bool} {T : Ty} (h : L.refPar R b T = true) :
    L.argC R (baseTy T) = true ∨ fnArg L.fg (baseTy T) = true ∨ fnArg (L.cg R) (baseTy T) = true := by
  simp only [Link.refPar, Link.fnPar, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨h, -⟩
  · refine .inl ?_
    simp only [Link.argC, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
    exact ⟨by rw [isFnTy_baseTy]; exact h.1, argN_baseTy h.2⟩
  · exact .inr h

/-- An argument of a parameter of a type of `Link.freePar` is of the type. -/
theorem has_type_freePar {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {L : Link} {T : Ty} (hf : L.freePar R T = true) {v : Value} (hv : ArgOf O R v (baseTy T))
    (hfv : isFnTy (baseTy T) = true → L.argTyped R (baseTy T) = true →
      ∀ E, O.has_type R.program (.Env [] E) v (erase (baseTy T)) = true) (E : List Binding) :
    O.has_type R.program (.Env [] E) v T = true := by
  simp only [Link.freePar, Bool.or_eq_true, Bool.and_eq_true] at hf
  rcases hf with hf | ⟨⟨hf, ha⟩, hfr⟩
  · exact has_type_free hO hTW hf (ofTy_of_base T hv.1)
  · exact typed_of_freeFnTy hO hTW (totalFns_program R ▸ hfr) (by
      rw [erase_baseTy]; exact hfv (by rw [isFnTy_baseTy]; exact fnPar_isFnTy hf) ha E)

/-- Arguments of parameters of types of `Link.freePar` are of the types of the parameters. -/
theorem params_free {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {L : Link} : ∀ {ps : List Param} {vs : List Value} {E : List Binding},
      List.Forall₂ (fun v T => ArgOf O R v (baseTy T) ∧ (isFnTy (baseTy T) = true →
        L.argTyped R (baseTy T) = true → ∀ E, O.has_type R.program (.Env [] E) v (erase (baseTy T)) = true))
          vs (param_types ps) →
      (∀ T ∈ param_types ps, L.freePar R T = true) →
        O.params_have_types R.program (.Env [] E) vs ps = true
  | [], _, _, h, _ => by
    simp only [param_types] at h; cases h
    exact (params_have_types_iff hO hTW).mpr trivial
  | .Param x T :: ps, _, E, h, hf => by
    simp only [param_types] at h hf
    cases h with
    | cons h hs =>
      exact (params_have_types_iff hO hTW).mpr
        ⟨has_type_freePar hO hTW (hf T List.mem_cons_self) h.1 h.2 E,
          (params_have_types_iff hO hTW).mp
            (params_free hO hTW hs fun U hU => hf U (List.mem_cons_of_mem _ hU))⟩

/-- The graph gives values of the typing symbols of the parameters at the lowerings of arguments of
the types of the parameters without their refinements, and where they are all `true`, the arguments
are of the types of the parameters: also function values, whose contracts the strict meaning of the
symbols decides (`Link.opn`). -/
theorem params_of_syms {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {cd : Ty → Value → Int} (hC : ClassCodes O R.program cd)
    {L : Link} {G : Graph} {D : List Data} (hD : DataOk D) {Q : List Id}
    (hQ : Q.all (plainData D Q) = true)
    (hM : dataMapOk R.ctors R.sorts (L.sig R).ctors D L.μ = true)
    (hK : ∀ c tps d tps' c', (L.sig R).ctors c tps = some c' →
      (L.sig R).ctors d tps' = some c' → c = d)
    {Dk : Id → Option Ty → Id → Bool} (hDk : RkData O R.program D (L.sig R).cmap Dk) :
    ∀ {ps : List Param} {vs vs' : List Value} {ts : List (Option Id)},
      L.paramSyms R (param_types ps) = some ts →
      (∀ T ∈ param_types ps, L.decTy R T = true → L.freePar R T = false →
        collTy R.funs R.ctors R.sorts T = true ∨ ∃ A, parSort D Q L.μ L.τ T = some A) →
      (∀ T ∈ param_types ps, L.decDeep R T = true → ∀ t A, L.paramSym R T = some (some t) →
        (L.mng R t).ty = some A → L.argN R T = true ∧ qArg Q A = true ∧ FragTy D A ∧
          rk D Dk (argK L.τ (L.ds R) (L.cg R) T) (some (erase T)) A = true) →
      List.Forall₂ (fun v T => ArgOf O R v (baseTy T) ∧ (isFnTy (baseTy T) = true →
        L.argTyped R (baseTy T) = true → ∀ E, O.has_type R.program (.Env [] E) v (erase (baseTy T)) = true)) vs (param_types ps) →
      VKs (L.sig R).cmap (codesT O R.program cd) ((param_types ps).map (L.parKind R)) vs vs'
        (linkCT O cd R L) →
      (∀ t, some t ∈ ts → ∀ g k T, L.tys.find? (·.1 == t) = some (g, k, T) →
        (isFnTy T = true → L.opn R t = false) ∧
        G t = some (typingGB (L.mng R t) D O R.program (L.sig R).cmap
          (L.fnCodes O cd R (codesT O R.program cd) T) (.Env [] []) k T)) →
      ∃ gs, Inox.Lowered.GuardVals G ts vs' gs ∧ (gs.all id = true → ∀ E,
        O.params_have_types R.program (.Env [] E) vs ps = true)
  | [], vs, vs', ts, hs, _, _, hv, hk, _ => by
    rw [show L.paramSyms R (param_types []) = some [] from rfl, Option.some.injEq] at hs
    subst hs
    simp only [param_types] at hv
    cases hv
    cases vs' <;> simp only [param_types, List.map_nil, VKs] at hk
    exact ⟨[], trivial, fun _ E => (params_have_types_iff hO hTW).mpr trivial⟩
  | .Param x T :: ps, [], vs', ts, _, _, _, hv, _, _ => by simp [param_types] at hv
  | .Param x T :: ps, _ :: _, [], ts, _, _, _, _, hk, _ => by simp [param_types, VKs] at hk
  | .Param x T :: ps, v :: vs, v' :: vs', ts, hs, hA, hE, hv, hk, hG => by
    simp only [param_types] at hs hv hA hE
    simp only [param_types, List.map_cons, VKs] at hk
    simp only [Link.paramSyms, symsBy] at hs
    split at hs
    · next t ts' h1 h2 =>
      cases hs
      obtain ⟨hv, hvs⟩ := List.forall₂_cons.mp hv
      obtain ⟨hk, hks⟩ := hk
      have hvT : OfTy R.ctors R.sorts T v := ofTy_of_base T hv.1.1
      -- Inox types a function value at the erased type
      have hfv : L.fnPar R T = true → L.argTyped R (baseTy T) = true → ∀ E,
          O.has_type R.program (.Env [] E) v (erase T) = true := fun h1 h2 E => by
        rw [erase_baseTy]
        exact hv.2 (by rw [isFnTy_baseTy]; exact fnPar_isFnTy h1) h2 E
      obtain ⟨gs, hgs, hrest⟩ := params_of_syms hO hTW hC hD hQ hM hK hDk h2
        (fun U hU => hA U (List.mem_cons_of_mem _ hU)) (fun U hU => hE U (List.mem_cons_of_mem _ hU)) hvs hks
        fun t ht => hG t (List.mem_cons_of_mem _ ht)
      cases t with
      | none =>
        refine ⟨gs, by simpa only [Inox.Lowered.GuardVals] using hgs, fun h E =>
          (params_have_types_iff hO hTW).mpr ⟨?_,
            (params_have_types_iff hO hTW).mp (hrest h _)⟩⟩
        exact has_type_freePar hO hTW (paramSym_none h1) hv.1 hv.2 E
      | some t =>
        obtain ⟨hn, hc, g, k, U, hf, hal, hd⟩ := paramSym_some h1
        obtain ⟨hop, hgt⟩ := hG t List.mem_cons_self g k U hf
        have hfU : isFnTy U = isFnTy T := by
          rw [← isFnTy_erase_eq U, tyAlpha_erase hal, isFnTy_erase_eq]
        have hCU : L.fnCodes O cd R (codesT O R.program cd) U =
            L.fnCodes O cd R (codesT O R.program cd) T := by
          rw [← fnCodes_erase U, tyAlpha_erase hal, fnCodes_erase]
        rw [hCU, typingGB_alpha hTW hal fun hs => by
          cases hU : isFnTy U with
          | false => rfl
          | true => rw [show (L.mng R t).opn = L.opn R t from rfl, hop hU] at hs; cases hs] at hgt
        classical
        obtain ⟨b, hbv⟩ : ∃ b, typingGB (L.mng R t) D O R.program (L.sig R).cmap
          (L.fnCodes O cd R (codesT O R.program cd) T) (.Env [] []) k T [v'] = .Ok (.BoolV b) :=
          ⟨_, rfl⟩
        refine ⟨b :: gs, ⟨⟨_, hgt, hbv⟩, hgs⟩, fun h E => ?_⟩
        simp only [List.all_cons, Bool.and_eq_true, id] at h
        rw [h.1] at hbv
        refine (params_have_types_iff hO hTW).mpr
          ⟨?_, (params_have_types_iff hO hTW).mp (hrest h.2 _)⟩
        refine (hTW.respecting _ _ (sq_has_type_closed (E' := []) hc)).trans ?_
        rcases hd with ⟨hd, hks⟩ | ⟨hdt, rfl⟩ | ⟨hdd, A, hsy⟩
        · -- a function value, whose contracts its class decides
          simp only [Link.decFn, Bool.and_eq_true] at hd
          obtain ⟨⟨⟨⟨hfp, hat⟩, hg0⟩, hkT⟩, hct⟩ := hd
          have hop := hop (by
            obtain ⟨g1, hg1⟩ := Option.isSome_iff_exists.mp hg0
            rw [hfU]; exact isFnTy_of_graph hg1)
          exact param_typed_fn hO hTW (opn := !R.extEq) (fun h => by
              intro hx; simp [IsExt, InputRead.program] at hx h; rw [h] at hx; cases hx)
            hC (lamGt_ok R _) hks (totalFns_program R ▸ hct) hg0 hkT (hfv hfp hat []) hk
            (fun h => by rw [show (L.mng R t).opn = L.opn R t from rfl, hop] at h; cases h) hbv
        · have hcs := hA T List.mem_cons_self hdt hn
          simp only [Link.decTy, Bool.and_eq_true] at hdt
          have hkd : L.parKind R T = valK L.τ (L.ds R) T := by
            rw [Link.parKind, argL_paramKind (argL_baseTy hdt.1), valK_baseTy]
          rw [hkd] at hk hbv
          rw [fnCodes_none (fnTyGraph_noFn (argL_isFnTy hdt.1))] at hbv
          have hbv := typingGS_of_typingGB hbv
          by_cases hcl : collTy R.funs R.ctors R.sorts T = true
          · exact coll_param_typed hO hTW (dsIn_link L R) (fun _ h => h) (plainSorts_ok L R) hD hdt.1 hcl hvT hk hbv
          · obtain ⟨B, hB⟩ := hcs.resolve_left hcl
            exact param_typed (P := R.program) (K := (L.sig R).cmap) hO hTW (dsIn_link L R) (plainSorts_ok L R) hD hQ hK
              (foCtors_plain (plainSorts_ok L R)) hM (plCtors_plain (plainSorts_ok L R)) (fun _ h => h)
              hdt.1 ((Bool.or_eq_true _ _ ▸ hdt.2).resolve_right hcl) hB hvT hk hbv
        · -- an argument that holds function values
          have hty : (L.mng R t).ty = some A := by simp only [Link.mng, hf, Option.bind_some, hsy]
          obtain ⟨hN, hqA, hFA, hrA⟩ := hE T List.mem_cons_self hdd t A h1 hty
          simp only [Link.decDeep, Bool.and_eq_true, Bool.not_eq_true'] at hdd
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, hfn⟩, hpt⟩, hg⟩, hdo⟩, hTo⟩, hTf⟩, hdT⟩, hnd⟩ := hdd
          have hP : Inox.Typing.PartialFns R.program := by
            simp [Inox.Typing.PartialFns, InputRead.program, hpt]
          have tv : TCV O R.program (erase T) v := erase_baseTy T ▸ hv.1.2
          rw [Link.parKind, paramKind_argK (by rw [isFnTy_baseTy]; exact hfn), argK_baseTy] at hk
          exact param_typed_deep hD hQ hO hTW (opn := !R.extEq) (fun h => by
              intro hx; simp [IsExt, InputRead.program] at hx h; rw [h] at hx; cases hx)
            hC hK (plainSorts_ok L R) (lamGt_ok R _) hDk (totalFns_program R ▸ hdo)
            (hasTyFieldsB_ok hTf) hTo hfn hg hN hnd hqA hFA hrA hty tv
            (has_type_deep hO hTW hP [] _ hdT (erase_erase T) tv) hk hbv
    · cases hs

end Inox.Joined
