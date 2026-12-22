/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.TypedTerms.Build
import Inox.Joined.Read

/-!
# What a typing symbol says of its term where it holds

The query calls typing symbols on terms: where such a call is true, the term holds the lowering of a
value of the type of the symbol. `symRefs` gives these typings of the terms, each unless the call is
false, for the steps and the clauses of `Inox.TypedTerms.Clauses` to follow: the value is of the
refinements of the type, its parts are of the types of the parts, and function values that are applied
to the term may give results of the types of their results.

The symbol says that a value of the same SMT value as that of the term is the lowering of a value of
the type (`typingGS_true`). For the scalars and for the datatypes of integers, Booleans and such
datatypes, it is then the value that the query gives the term (`vr_of_trV`).
-/

namespace Inox.TypedTerms

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Semantics Inox.Lowered Inox.Joined
open Inox.Encoded (IsPrim)

/-- The type of the query is that of the integers, that of the Booleans or a datatype of `N`. -/
def symField (N : List Id) : Ty → Bool
  | .IntegerType | .BooleanType => true
  | .ADTType s [] => N.contains s
  | _ => false

/-- The fields of the constructors of the datatype `s`, not one of tuples, are of `symField N`. -/
def symData (D : List Data) (N : List Id) (s : Id) : Bool :=
  match findData D s with
  | some d => !d.tuple && d.ctors.all fun c => c.2.all fun f => symField N f.2
  | none => false

/-- The datatypes of `N` that remain where those that `symData` doesn't hold of are left out, at
most `n` times. -/
def symDataOf (D : List Data) : Nat → List Id → List Id
  | 0, N => N
  | n + 1, N =>
    let N' := N.filter (symData D N)
    if N'.length == N.length then N else symDataOf D n N'

/-- The datatypes of integers, Booleans and such datatypes. -/
def symDatas (D : List Data) : List Id := symDataOf D (D.length + 1) (D.map (·.name))

/-- The values of the type `B` of the query are determined by their SMT values among the lowerings of
values of the type `T` of the input. -/
def symTy (N : List Id) (T B : Ty) : Bool :=
  symField N B || (match B with
    | .BVType _ _ | .StringType => tyBeq (baseTy T) B
    | _ => false)

/-- The typings of the terms of the calls `cs` of typing symbols, each unless the call is false. -/
def symRefs (c : BuildSig) (cs : List SmtTerm) : List (List SmtTerm × TRef) :=
  let N := symDatas c.data
  if N.all (symData c.data N) && realFreeB c.data then
    cs.filterMap fun
      | .Apply h z => (c.tys.map (·.1)).findSome? fun g =>
        match c.tys.find? (·.1 == g), c.sigs.find? (fun s => s.name == g) with
        | some (_, k, T), some s => match s.params.map Prod.snd with
          | [B] =>
            if (decide (h = .UConst (nm s.name) (s.toDef c.data).ty) && !s.prop &&
                kindLe k .any && flatParam B && symTy N T B) &&
                (decide (__smtx_typeof z = trT c.data B) && decide (__smtx_typeof z ≠ .None)) then
              some ([.not (.Apply h z)], ⟨[], [], z, .any, T, B⟩)
            else none
          | _ => none
        | _, _ => none
      | _ => none
  else []

/-- The arguments of a constructor of SMT-LIB are those of its value. -/
theorem applyVs_ctor_inj {s s' : native_String} {dd dd' : SmtDatatypeDecl} {i i' : Nat} :
    ∀ (as bs : List SmtValue), applyVs (.DtCons s dd i) as = applyVs (.DtCons s' dd' i') bs →
      as = bs := by
  intro as
  induction as using List.reverseRecOn with
  | nil =>
    intro bs h
    rcases List.eq_nil_or_concat bs with rfl | ⟨bs', b, rfl⟩
    · rfl
    · rw [List.concat_eq_append, applyVs_snoc] at h; cases h
  | append_singleton as a ih =>
    intro bs h
    rcases List.eq_nil_or_concat bs with rfl | ⟨bs', b, rfl⟩
    · rw [applyVs_snoc] at h; cases h
    · rw [List.concat_eq_append, applyVs_snoc, applyVs_snoc] at h
      injection h with h1 h2
      rw [ih bs' h1, h2, List.concat_eq_append]

section Sound
variable [FunTyping] {D : List Data} {K : Id → Option Id} {C : Codes}

/-- The SMT values of the constructors of a datatype that isn't one of tuples are those of values of
constructors. -/
theorem trV_eq_ctor {D : List Data} (hD : DataOk D) {d : Data} (hdm : d ∈ D) (htup : d.tuple = false)
    {c : Id} {i : Nat} {fs : List (Id × Ty)} (hc : findCtor D c = some (d, i, fs)) {vs : List Value}
    {v w' : Value} (hr : VR K C v w')
    (h : trV D w' = applyVs (.DtCons (nm d.name) d.decl i) (vs.map (trV D))) :
    ∃ c0 tps tps' us vs', v = .ADTV c0 tps us ∧ w' = .ADTV c tps' vs' ∧ K c0 = some c ∧
      VRs K C us vs' ∧ vs'.map (trV D) = vs.map (trV D) := by
  have hh := congrArg __smtx_apply_head_value h
  rw [head_applyVs] at hh
  cases hr with
  | prim hp =>
    exfalso
    cases v <;> first
      | (simp [IsPrim] at hp; done)
      | simp [trV, __smtx_apply_head_value] at hh
  | @adt c0 c' tps tps' us vs' hK hs =>
    cases hf : findCtor D c' with
    | none => simp [trV, hf, __smtx_apply_head_value] at hh
    | some q =>
      obtain ⟨d', i', fs'⟩ := q
      have h' := h
      simp only [trV, hf, trVs_eq] at h' hh
      rw [head_applyVs] at hh
      simp only [__smtx_apply_head_value, SmtValue.DtCons.injEq] at hh
      obtain ⟨hn, -, rfl⟩ := hh
      have hd := data_eq_of_name hD.nodup (findCtor_spec hf).1 hdm (nm_inj hn)
      subst hd
      have e := (findCtor_spec hf).2.symm.trans (findCtor_spec hc).2
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, -⟩ := e
      exact ⟨c0, tps, tps', us, vs', rfl, rfl, hK, hs, applyVs_ctor_inj _ _ h'⟩
  | @tuple us vs' hs =>
    exfalso
    cases hf : findTuple D ((trVl D vs').map __smtx_typeof_value) with
    | none => simp [trV, hf, __smtx_apply_head_value] at hh
    | some d' =>
      simp only [trV, hf, trVs_eq] at hh
      rw [head_applyVs] at hh
      simp only [__smtx_apply_head_value, SmtValue.DtCons.injEq] at hh
      have hs := findTuple_spec hf
      have hd := data_eq_of_name hD.nodup hs.1 hdm (nm_inj hh.1)
      subst hd
      simp [tupSorts, htup] at hs
  | code _ _ => simp [trV, __smtx_apply_head_value] at hh
  | prop _ _ _ _ => simp [trV, __smtx_apply_head_value] at hh
  | set _ _ => simp [trV, __smtx_apply_head_value] at hh
  | map _ _ _ _ => simp [trV, __smtx_apply_head_value] at hh

mutual
/-- A value of the input that has a lowering of the same SMT value as a value `w` of a type of
`symField` has the lowering `w`. -/
theorem vr_of_trV (hD : DataOk D) {N : List Id} (hN : N.all (symData D N) = true) :
    ∀ (w v w' : Value) (B : Ty), symField N B = true → HasV D w B → VR K C v w' →
      trV D w' = trV D w → VR K C v w
  | .IntV i, v, w', B, hB, hw, hr, h => by
    cases hr with
    | prim hp =>
      cases v <;> first
        | (simp [IsPrim] at hp; done)
        | (simp [trV] at h; done)
        | (simp only [trV, SmtValue.Numeral.injEq] at h; subst h; exact .prim rfl)
    | adt _ _ =>
      have hh := congrArg __smtx_apply_head_value h
      simp only [trV] at hh
      split at hh <;> simp [trVs_eq, head_applyVs, __smtx_apply_head_value] at hh
    | tuple _ =>
      have hh := congrArg __smtx_apply_head_value h
      simp only [trV] at hh
      split at hh <;> simp [trVs_eq, head_applyVs, __smtx_apply_head_value] at hh
    | code hc hb => simp only [trV, SmtValue.Numeral.injEq] at h; subst h; exact .code hc hb
    | prop _ _ _ _ => simp [trV] at h
    | set _ _ => simp [trV] at h
    | map _ _ _ _ => simp [trV] at h
  | .BoolV b, v, w', B, hB, hw, hr, h => by
    cases hr with
    | prim hp =>
      cases v <;> first
        | (simp [IsPrim] at hp; done)
        | (simp [trV] at h; done)
        | (simp only [trV, SmtValue.Boolean.injEq] at h; subst h; exact .prim rfl)
    | adt _ _ =>
      have hh := congrArg __smtx_apply_head_value h
      simp only [trV] at hh
      split at hh <;> simp [trVs_eq, head_applyVs, __smtx_apply_head_value] at hh
    | tuple _ =>
      have hh := congrArg __smtx_apply_head_value h
      simp only [trV] at hh
      split at hh <;> simp [trVs_eq, head_applyVs, __smtx_apply_head_value] at hh
    | code _ _ => simp [trV] at h
    | prop _ _ _ _ => simp [trV] at h
    | set _ _ => simp [trV] at h
    | map _ _ _ _ => simp [trV] at h
  | .ADTV c tps vs, v, w', B, hB, hw, hr, h => by
    cases B <;> try simp [HasV] at hw
    next s args =>
    cases args with
    | cons _ _ => simp [symField] at hB
    | nil =>
    simp only [HasV] at hw
    obtain ⟨rfl, d, i, fs, hc, rfl, hvs⟩ := hw
    simp only [symField, List.contains_iff_mem] at hB
    have hp := List.all_eq_true.mp hN _ hB
    have hdm := (findCtor_spec hc).1
    unfold symData at hp
    split at hp
    swap
    · cases hp
    next d0 hd0 =>
    obtain ⟨hd0m, hd0n⟩ := findData_spec hd0
    have := data_eq_of_name hD.nodup hd0m hdm hd0n
    subst this
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    have hfs := List.all_eq_true.mp (List.all_eq_true.mp hp.2 _ (List.mem_of_getElem? (findCtor_spec hc).2))
    have h' := h
    conv at h' => rhs; simp only [trV, hc, trVs_eq]
    obtain ⟨c0, tps0, tps', us, vs', rfl, rfl, hK, hs, hm⟩ := trV_eq_ctor hD hdm hp.1 hc hr h'
    refine .adt hK (vrs_of_trV hD hN vs us vs' (fs.map Prod.snd) (fun T hT => ?_) hvs hs hm)
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hT
    exact hfs f hf
  | .UnitV, _, _, B, hB, hw, _, _ | .CharV _, _, _, B, hB, hw, _, _ | .RealV _ _, _, _, B, hB, hw, _, _
  | .StringV _, _, _, B, hB, hw, _, _ | .BVV _ _ _, _, _, B, hB, hw, _, _
  | .FPV _ _ _, _, _, B, hB, hw, _, _ | .RoundingModeV _, _, _, B, hB, hw, _, _
  | .TupleV _, _, _, B, hB, hw, _, _ | .SetV _ _, _, _, B, hB, hw, _, _
  | .BagV _ _, _, _, B, hB, hw, _, _ | .MapV _ _ _ _, _, _, B, hB, hw, _, _
  | .ClosureV _ _ _, _, _, B, hB, hw, _, _ | .PropV _ _, _, _, B, hB, hw, _, _ => by
    cases B <;> first | (simp [symField] at hB; done) | simp [HasV] at hw
/-- `vr_of_trV` of lists. -/
theorem vrs_of_trV (hD : DataOk D) {N : List Id} (hN : N.all (symData D N) = true) :
    ∀ (ws vs ws' : List Value) (Bs : List Ty), (∀ B ∈ Bs, symField N B = true) → HasVs D ws Bs →
      VRs K C vs ws' → ws'.map (trV D) = ws.map (trV D) → VRs K C vs ws
  | [], _, _, _, _, _, hr, h => by
    cases hr with
    | nil => exact .nil
    | cons _ _ => simp at h
  | w :: ws, _, _, B :: Bs, hB, hw, hr, h => by
    cases hr with
    | nil => simp at h
    | cons h1 h2 =>
      simp only [HasVs] at hw
      simp only [List.map_cons, List.cons.injEq] at h
      exact .cons (vr_of_trV hD hN w _ _ B (hB _ (by simp)) hw.1 h1 h.1)
        (vrs_of_trV hD hN ws _ _ Bs (fun T hT => hB T (by simp [hT])) hw.2 h2 h.2)
  | _ :: _, _, _, [], _, hw, _, _ => by simp [HasVs] at hw
end

variable {c : BuildSig} {O : Oracle} {CT : DCodes} {M : SmtModel}

/-- The typings of `symRefs` hold, where the graph interprets the typing symbols by `typingGS`. -/
theorem symRefs_ok (hO : O.Sound) {P Pq : Program} (hTW : O.TypingWF P) {G : Graph}
    (hty : LogosTyping) (hwf : model_wf M) (hS : SigOk c.data c.sigs)
    (hG : ∀ g g0 k T, c.tys.find? (·.1 == g) = some (g0, k, T) →
      G g = some (typingGS c.data O P c.names C (.Env [] []) k T))
    (hcalls : CallsOk G O Pq c.data c.sigs 1 M) (cs : List SmtTerm) :
    GHold c.data O P c.names C CT M (symRefs c cs) := by
  intro Gs t ht
  unfold symRefs at ht
  simp only at ht
  split at ht
  swap
  · cases ht
  next hN =>
  rw [Bool.and_eq_true] at hN
  obtain ⟨hN, hR⟩ := hN
  obtain ⟨cl, -, ht⟩ := List.mem_filterMap.mp ht
  split at ht
  swap
  · cases ht
  next h z =>
  obtain ⟨g, -, ht⟩ := List.exists_of_findSome?_eq_some ht
  split at ht
  swap
  · cases ht
  next g1 k T s hf hs =>
  split at ht
  swap
  · cases ht
  next B hB =>
  split at ht
  swap
  · cases ht
  next hok =>
  cases ht
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨rfl, hprop⟩, hk⟩, hflat⟩, hsym⟩, hzt⟩ := hok
  have hsS := List.mem_of_find?_eq_some hs
  have hname : s.name = g := by simpa using List.find?_some hs
  have hBf : FragTy c.data B := by
    have : B ∈ s.params.map Prod.snd := by rw [hB]; exact List.mem_cons_self
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp this
    exact hS.params s hsS p hp
  have hT := hty.1 M z hwf hzt.2
  rw [hzt.1] at hT
  obtain ⟨w, hw, he⟩ := typed_inv1 hS.data (realFree_of hR) hBf (flatParam_sound hflat) hT.1 hT.2
  have hGg := hG _ _ _ _ hf
  rw [← hname] at hGg
  obtain ⟨b, hb⟩ : ∃ b, typingGS c.data O P c.names C (.Env [] []) k T [w] = .Ok (.BoolV b) :=
    ⟨_, rfl⟩
  have hcall : fcall G O Pq 1 s.name [] [] [w] = .Ok (.BoolV b) := by
    rw [fcall_graph hGg (by decide)]; exact hb
  have happ := hcalls.1 s hsS hprop [] [w] _ (by rw [hB]; exact .cons hw .nil) hcall
  have hev : __smtx_model_eval M (.Apply (.UConst (nm s.name) (s.toDef c.data).ty) z) =
      .Boolean b := by
    rw [show (SmtTerm.Apply (.UConst (nm s.name) (s.toDef c.data).ty) z)
        = spine (.UConst (nm s.name) (s.toDef c.data).ty) [z] from rfl,
      eval_spine M _ _ rfl]
    simp only [List.map_cons, List.map_nil, he]
    simp only [List.map_cons, List.map_nil] at happ
    rw [happ]
    rfl
  cases b with
  | false =>
    refine .inl ⟨_, List.mem_singleton_self _, ?_⟩
    show __smtx_model_eval_not _ = _
    rw [hev]; rfl
  | true =>
    obtain ⟨w', hv', k', hkk, v, hT⟩ := typingGS_true hb
    have hk' : k' = k := by
      refine like_eq ?_ hkk
      revert hk; cases k <;> simp [kindLe, LK.eqB, LK.noFn]
    subst hk'
    have hr : VR c.names C v w' := kindLe_sound (k' := .any) hk hT.2
    unfold symTy at hsym
    rcases Bool.or_eq_true_iff.mp hsym with hB' | hB'
    · have hvw := vr_of_trV hS.data hN w v w' B hB' hw hr hv'
      exact .inr ⟨[], trivial, v, w, he, hw, ⟨hT.1, hvw⟩, hvw⟩
    · have hvb := Inox.Joined.has_type_base hO hTW _ hT.1
      have hvB : HasV c.data v B ∧ IsPrim v = true := by
        split at hB'
        · rw [tyBeq_eq _ _ hB'] at hvb
          have := hasV_bv_of_has_type hO hBf hvb
          exact ⟨this, by obtain ⟨x, rfl, -⟩ := hasV_bv this; rfl⟩
        · rw [tyBeq_eq _ _ hB'] at hvb
          have := (str_has_type_iff (D := c.data) hO).mp hvb
          exact ⟨this, by cases v <;> first | rfl | (simp [HasV] at this)⟩
        · cases hB'
      have hvw : w' = v := by
        obtain ⟨-, hp⟩ := hvB
        cases hr <;> first | rfl | (simp [IsPrim] at hp)
      subst hvw
      exact .inr ⟨[], trivial, _, _, he.trans hv'.symm, hvB.1, ⟨hT.1, .prim hvB.2⟩, .prim hvB.2⟩

end Sound

end Inox.TypedTerms
