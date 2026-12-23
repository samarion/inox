/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.TypedTerms.Build
import Inox.Joined.Applications

/-!
# What a typing symbol says of its term where it holds

The query calls typing symbols on terms: where such a call is true, the term holds the lowering of a
value of the type of the symbol. `symRefs` gives these typings of the terms, each unless the call is
false, for the steps and the clauses of `Inox.TypedTerms.Clauses` to follow: the value is of the
refinements of the type, its parts are of the types of the parts, and function values that are applied
to the term may give results of the types of their results.

The symbol says that a value of the same SMT value as that of the term is the lowering of a value of
the type (`typingGS_true`). For the datatypes of integers, Booleans and such datatypes, it is then the
value that the query gives the term (`vr_of_trV`). For the scalars and for the sets, maps and tuples of
them, that lowering is itself a value of the type of the query (`hasV_of_vr`).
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

mutual
/-- The type `T` of the input is `B` without its refinements, and one of scalars, or of sets, maps or
tuples of such types: a lowering of a value of `T` is a value of `B` (`hasV_of_vr`). -/
def collTy : Ty → Ty → Bool
  | .RefinementType _ T _, B => collTy T B
  | .IntegerType, .IntegerType | .BooleanType, .BooleanType | .StringType, .StringType
  | .RealType, .RealType => true
  | .BVType s w, .BVType s' w' => s == s' && w == w'
  | .SetType T, .SetType B => tyBeq (erase T) B && collTy T B
  | .MapType T U, .MapType A B =>
    tyBeq (erase T) A && tyBeq (erase U) B && collTy T A && collTy U B
  | .TupleType Ts, .TupleType Bs => collTys Ts Bs
  | _, _ => false
/-- `collTy`, position by position. -/
def collTys : List Ty → List Ty → Bool
  | [], [] => true
  | T :: Ts, B :: Bs => collTy T B && collTys Ts Bs
  | _, _ => false
end

mutual
/-- The type has no real among its values, those of the fields of its datatypes left out. -/
def noRealTy : Ty → Bool
  | .RealType | .FunctionType _ _ => false
  | .SetType A => noRealTy A
  | .MapType A B => noRealTy A && noRealTy B
  | .TupleType Ts => noRealTys Ts
  | _ => true
/-- `noRealTy` of each of the types. -/
def noRealTys : List Ty → Bool
  | [] => true
  | T :: Ts => noRealTy T && noRealTys Ts
end

/-- The values of the type `B` of the query are determined by their SMT values among the lowerings of
values of the type `T` of the input, or these lowerings are of the type `B`. The type `T` isn't one of
function values. -/
def symTy (N : List Id) (T B : Ty) : Bool :=
  !isFnTy T && (symField N B || collTy T B)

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

omit [FunTyping] in
mutual
/-- `noRealTy` decides `NoReal`. -/
theorem noRealTy_sound : ∀ {T : Ty}, noRealTy T = true → NoReal T
  | .RealType, h | .FunctionType _ _, h => by simp [noRealTy] at h
  | .SetType A, h => by simp only [noRealTy] at h; simp only [NoReal]; exact noRealTy_sound h
  | .MapType A B, h => by
    simp only [noRealTy, Bool.and_eq_true] at h
    simp only [NoReal]
    exact ⟨noRealTy_sound h.1, noRealTy_sound h.2⟩
  | .TupleType Ts, h => by simp only [noRealTy] at h; simp only [NoReal]; exact noRealTys_sound h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .StringType, _ | .BVType _ _, _
  | .FPType _ _, _ | .RoundingModeType, _ | .TypeParameter _, _ | .BagType _, _ | .ADTType _ _, _
  | .RefinementType _ _ _, _ | .PropType, _ | .PiType _ _, _ | .SigmaType _ _, _ => by simp [NoReal]
/-- `noRealTys` decides `NoReals`. -/
theorem noRealTys_sound : ∀ {Ts : List Ty}, noRealTys Ts = true → NoReals Ts
  | [], _ => by simp [NoReals]
  | T :: Ts, h => by
    simp only [noRealTys, Bool.and_eq_true] at h
    simp only [NoReals]
    exact ⟨noRealTy_sound h.1, noRealTys_sound h.2⟩
end

omit [FunTyping] in
/-- A primitive value is lowered to itself. -/
theorem vr_prim {v w : Value} (hp : IsPrim v = true) (h : VR K C v w) : w = v := by
  cases h <;> first | rfl | simp [IsPrim] at hp

mutual
/-- The lowering of a value of the type `T` of the input is a value of the type `B` that `collTy`
relates to it. -/
theorem hasV_of_vr {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) :
    ∀ {T B : Ty} {bs : List Binding} {v w : Value}, collTy T B = true → FragTy D B →
      O.has_type P (.Env [] bs) v T = true → VR K C v w → HasV D w B
  | .RefinementType _ T _, B, bs, v, w, hc, hB, h, hr => by
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    simp only [Bool.and_eq_true] at h
    simp only [collTy] at hc
    exact hasV_of_vr hO hTW hc hB h.1 hr
  | .IntegerType, B, bs, v, w, hc, hB, h, hr => by
    cases B <;> simp only [collTy, Bool.false_eq_true] at hc
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v <;> simp at h
    rw [vr_prim rfl hr]; simp [HasV]
  | .BooleanType, B, bs, v, w, hc, hB, h, hr => by
    cases B <;> simp only [collTy, Bool.false_eq_true] at hc
    (rw [(hTW.so hO).has_type] at h <;> try twf)
    cases v <;> simp at h
    rw [vr_prim rfl hr]; simp [HasV]
  | .StringType, B, bs, v, w, hc, hB, h, hr => by
    cases B <;> simp only [collTy, Bool.false_eq_true] at hc
    have hv := (str_has_type_iff (D := D) hO).mp h
    have hp : IsPrim v = true := by cases v <;> first | rfl | simp [HasV] at hv
    rw [vr_prim hp hr]; exact hv
  | .RealType, B, bs, v, w, hc, hB, h, hr => by
    cases B <;> simp only [collTy, Bool.false_eq_true] at hc
    have hv := (real_has_type_iff (D := D) hO).mp h
    have hp : IsPrim v = true := by cases v <;> first | rfl | simp [HasV] at hv
    rw [vr_prim hp hr]; exact hv
  | .BVType s n, B, bs, v, w, hc, hB, h, hr => by
    cases B <;> simp only [collTy, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    have hv := hasV_bv_of_has_type hO hB h
    have hp : IsPrim v = true := by obtain ⟨x, rfl, -⟩ := hasV_bv hv; rfl
    rw [vr_prim hp hr]; exact hv
  | .SetType T, B, bs, v, w, hc, hB, h, hr => by
    cases B <;> simp only [collTy, Bool.false_eq_true, Bool.and_eq_true] at hc
    obtain ⟨he, hc⟩ := hc
    simp only [FragTy] at hB
    obtain ⟨b, xs, rfl, hb, hxs, -⟩ := (Inox.Lowered.has_type_set hO hTW).mp h
    rw [show env_types (.Env [] _) = [] from rfl, Inox.Joined.resolve_nil hO, tyBeq_eq _ _ he] at hb
    cases hr with
    | prim hp => simp [IsPrim] at hp
    | set hA hp =>
      exact hasV_set_of' (hA.symm.trans hb) hB.1 hB.2 fun x hx =>
        hasV_of_vr hO hTW hc hB.1 (hxs x hx) (.prim (hp x hx))
  | .MapType T U, B, bs, v, w, hc, hB, h, hr => by
    cases B <;> simp only [collTy, Bool.false_eq_true, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨he, he'⟩, hc⟩, hc'⟩ := hc
    simp only [FragTy] at hB
    obtain ⟨kt, vt, es, d, rfl, hk, hv, hd, hes, -⟩ := (Inox.Lowered.has_type_map hO hTW).mp h
    rw [show env_types (.Env [] _) = [] from rfl, Inox.Joined.resolve_nil hO] at hk hv
    rw [tyBeq_eq _ _ he] at hk
    rw [tyBeq_eq _ _ he'] at hv
    cases hr with
    | prim hp => simp [IsPrim] at hp
    | map hA hA' hp hpd =>
      refine hasV_map_of' (hA.symm.trans hk) (hA'.symm.trans hv) hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.1
        hB.2.2.2.2 (hasV_of_vr hO hTW hc' hB.2.1 hd (.prim hpd)) fun e hm => ?_
      cases e with
      | MapEntry a b =>
        exact ⟨hasV_of_vr hO hTW hc hB.1 (hes a b hm).1 (.prim (hp a b hm).1),
          hasV_of_vr hO hTW hc' hB.2.1 (hes a b hm).2 (.prim (hp a b hm).2)⟩
  | .TupleType Ts, B, bs, v, w, hc, hB, h, hr => by
    cases B <;> simp only [collTy, Bool.false_eq_true] at hc
    have hB' := hB
    simp only [FragTy] at hB'
    obtain ⟨vs, rfl, hvs⟩ := (Inox.Lowered.has_type_tuple hO hTW).mp h
    cases hr with
    | prim hp => simp [IsPrim] at hp
    | tuple hs =>
      simp only [HasV]
      exact ⟨hB, hasVs_of_vrs hO hTW hc hB'.1 hvs hs⟩
  | .UnitType, B, _, _, _, hc, _, _, _ | .CharType, B, _, _, _, hc, _, _, _ | .FPType _ _, B, _, _, _, hc, _, _, _
  | .RoundingModeType, B, _, _, _, hc, _, _, _ | .TypeParameter _, B, _, _, _, hc, _, _, _
  | .BagType _, B, _, _, _, hc, _, _, _ | .ADTType _ _, B, _, _, _, hc, _, _, _
  | .FunctionType _ _, B, _, _, _, hc, _, _, _ | .PropType, B, _, _, _, hc, _, _, _
  | .PiType _ _, B, _, _, _, hc, _, _, _ | .SigmaType _ _, B, _, _, _, hc, _, _, _ => by
    cases B <;> simp [collTy] at hc
/-- `hasV_of_vr` of lists. -/
theorem hasVs_of_vrs {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) :
    ∀ {Ts Bs : List Ty} {bs : List Binding} {vs ws : List Value}, collTys Ts Bs = true → FragTys D Bs →
      List.Forall₂ (fun v T => O.has_type P (.Env [] bs) v T = true) vs Ts → VRs K C vs ws →
      HasVs D ws Bs
  | [], [], _, _, _, _, _, .nil, hr => by cases hr; simp [HasVs]
  | T :: Ts, B :: Bs, _, _ :: _, _, hc, hB, .cons h hs, hr => by
    cases hr with
    | cons h1 h2 =>
      simp only [collTys, Bool.and_eq_true] at hc
      simp only [FragTys] at hB
      simp only [HasVs]
      exact ⟨hasV_of_vr hO hTW hc.1 hB.1 h h1, hasVs_of_vrs hO hTW hc.2 hB.2 hs h2⟩
  | [], _ :: _, _, _, _, hc, _, _, _ | _ :: _, [], _, _, _, hc, _, _, _ => by simp [collTys] at hc
end


mutual
/-- The lowerings at the kind `k` of values of the type `T` of the input are values of the type `B` of
the query (`hasV_of_vk`), for scalars, and for sets, maps and tuples of them. -/
def lowTy : LK → Ty → Ty → Bool
  | k, .RefinementType _ T _, B => lowTy k T B
  | .tuple ks, .TupleType Ts, .TupleType Bs => lowTys ks Ts Bs
  | .tuple ks, .SigmaType ps U, .TupleType Bs => lowParams ks ps U Bs
  | .sbv w, .BVType true w1, .BVType false w2 => decide (w1 = w) && decide (w2 = w)
  | .char, .CharType, .BVType false w => decide (w = 16)
  | .unit, .UnitType, .TupleType [] => true
  | .fp e s, .FPType e' s', .BVType false w => decide (e' = e) && decide (s' = s) && decide (w = e + s)
  | .rm, .RoundingModeType, .BVType false w => decide (w = 3)
  | k, T, B => vrK k && collTy T B
/-- `lowTy`, position by position. -/
def lowTys : List LK → List Ty → List Ty → Bool
  | [], [], [] => true
  | k :: ks, T :: Ts, B :: Bs => lowTy k T B && lowTys ks Ts Bs
  | _, _, _ => false
/-- `lowTy` of the components of a dependent tuple. -/
def lowParams : List LK → List Param → Ty → List Ty → Bool
  | [k], [], U, [B] => lowTy k U B
  | k :: ks, .Param _ T :: ps, U, B :: Bs => lowTy k T B && lowParams ks ps U Bs
  | _, _, _, _ => false
end

mutual
/-- The lowering of a value of the type `T` of the input at the kind `k` is a value of the type `B`
that `lowTy` relates to it. -/
theorem hasV_of_vk {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) (k : LK) (T B : Ty)
    {bs : List Binding} {v w : Value} (hc : lowTy k T B = true) (hB : FragTy D B)
    (h : O.has_type P (.Env [] bs) v T = true) (hv : VK K C k v w) : HasV D w B := by
  unfold lowTy at hc
  split at hc
  · exact hasV_of_vk hO hTW k _ B hc hB ((has_type_ref hO hTW).mp h).1 hv
  · next ks Ts Bs =>
    obtain ⟨vs, rfl, hvs⟩ := (Inox.Lowered.has_type_tuple hO hTW).mp h
    cases w <;> try exact (hv : False).elim
    exact hasV_tuple_of hB (hasVs_of_vks hO hTW ks Ts Bs hc (fragTy_tuple hB).1 hvs hv)
  · next ks ps U Bs =>
    obtain ⟨vs, rfl, hvs⟩ := (Inox.Lowered.has_type_sigma hO hTW).mp h
    cases w <;> try exact (hv : False).elim
    exact hasV_tuple_of hB (hasVs_of_params hO hTW ks ps U Bs hc (fragTy_tuple hB).1 hvs hv)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨x, rfl, rfl⟩ := hv
    simp only [FragTy] at hB
    have h := (has_type_prim hO hTW (by simp)).mp h
    simp only [Inox.Semantics.prim_has_type, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [HasV]
    refine ⟨trivial, trivial, hB, ?_⟩
    rw [← pow2_eq (Int.le_of_lt hB)]
    exact h.2
  · simp only [decide_eq_true_eq] at hc
    subst hc
    obtain ⟨x, rfl, rfl⟩ := hv
    have h := (has_type_prim hO hTW (by simp)).mp h
    simp only [Inox.Semantics.prim_has_type, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [HasV]
    exact ⟨trivial, trivial, by decide, h.1, by simpa using h.2⟩
  · obtain ⟨rfl, rfl⟩ := hv
    exact hasV_tuple_of hB .nil
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc
    obtain ⟨x, rfl, rfl⟩ := hv
    simp only [FragTy] at hB
    have h := (has_type_prim hO hTW (by simp)).mp h
    simp only [Inox.Semantics.prim_has_type, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [HasV]
    refine ⟨trivial, trivial, hB, ?_⟩
    rw [← pow2_eq (Int.le_of_lt hB)]
    exact h.2.1
  · simp only [decide_eq_true_eq] at hc
    subst hc
    obtain ⟨m, rfl, rfl⟩ := hv
    simp only [HasV]
    cases m <;> simp [rmCode]
  · simp only [Bool.and_eq_true] at hc
    exact hasV_of_vr hO hTW hc.2 hB h ((vrK_iff hc.1).mp hv)
/-- `hasV_of_vk` of lists. -/
theorem hasVs_of_vks {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) (ks : List LK)
    (Ts Bs : List Ty) {bs : List Binding} {vs ws : List Value} (hc : lowTys ks Ts Bs = true)
    (hB : ∀ B ∈ Bs, FragTy D B)
    (h : List.Forall₂ (fun v T => O.has_type P (.Env [] bs) v T = true) vs Ts)
    (hv : VKs K C ks vs ws) : List.Forall₂ (HasV D) ws Bs := by
  unfold lowTys at hc
  split at hc
  · cases h
    cases ws with
    | nil => exact .nil
    | cons _ _ => exact (hv : False).elim
  · next k ks T Ts B Bs =>
    simp only [Bool.and_eq_true] at hc
    cases h with
    | cons h1 h2 =>
    cases ws with
    | nil => exact (hv : False).elim
    | cons _ _ =>
      exact .cons (hasV_of_vk hO hTW k T B hc.1 (hB _ List.mem_cons_self) h1 hv.1)
        (hasVs_of_vks hO hTW ks Ts Bs hc.2 (fun T hT => hB T (List.mem_cons_of_mem _ hT)) h2 hv.2)
  · cases hc
/-- `hasV_of_vk` of the components of a dependent tuple. -/
theorem hasVs_of_params {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) (ks : List LK)
    (ps : List Param) (U : Ty) (Bs : List Ty) {bs : List Binding} {vs ws : List Value}
    (hc : lowParams ks ps U Bs = true) (hB : ∀ B ∈ Bs, FragTy D B)
    (h : SigmaTyped O P (.Env [] bs) vs ps U)
    (hv : VKs K C ks vs ws) : List.Forall₂ (HasV D) ws Bs := by
  unfold lowParams at hc
  split at hc
  · next k B =>
    match vs, ws, h, hv with
    | [v], [w], h, hv => exact .cons (hasV_of_vk hO hTW k U B hc (hB _ List.mem_cons_self) h hv.1) .nil
  · next k ks x T ps B Bs =>
    simp only [Bool.and_eq_true] at hc
    match vs, ws, h, hv with
    | v :: vs, w :: ws, h, hv =>
      simp only [SigmaTyped] at h
      exact .cons (hasV_of_vk hO hTW k T B hc.1 (hB _ List.mem_cons_self) h.1 hv.1)
        (hasVs_of_params hO hTW ks ps U Bs hc.2 (fun T hT => hB T (List.mem_cons_of_mem _ hT)) h.2 hv.2)
  · cases hc
end

/-- The kind at which the term of a typing symbol is known to hold a value of its type `T`, whose
kind is `k` and whose lowerings are of the type `B` of the query, where the symbol holds. -/
def symK (N : List Id) (k : LK) (T B : Ty) : Option LK :=
  if kindLe k .any && symTy N T B then some .any else
  if !k.noFn || isFnTy T then none else
  if monoK k && lowTy k T B then boundK k else
  match T, B with
  | .SetType U, .SetType A => if primOn U A && setKind k A then some .any else none
  | .MapType U W, .MapType A A' =>
    if primOn U A && primOn W A' && mapKind k A A' then some .any else none
  | _, _ => none

/-- The typings of the terms of the calls `cs` of typing symbols, each unless the call is false. -/
def symRefs (c : BuildSig) (cs : List SmtTerm) : List (List SmtTerm × TRef) :=
  let N := symDatas c.data
  if N.all (symData c.data N) && realFreeB c.data then
    cs.filterMap fun
      | .Apply h z => (c.tys.map (·.1)).findSome? fun g =>
        match c.tys.find? (·.1 == g), c.sigs.find? (fun s => s.name == g) with
        | some (_, k, T), some s => match s.params.map Prod.snd with
          | [B] =>
            if (decide (h = .UConst (nm s.name) (s.toDef c.data).ty) && !s.prop && noRealTy B) &&
                (decide (__smtx_typeof z = trT c.data B) && decide (__smtx_typeof z ≠ .None)) then
              (symK N k T B).map fun k' => ([.not (.Apply h z)], ⟨[], [], z, k', T, B⟩)
            else none
          | _ => none
        | _, _ => none
      | _ => none
  else []

variable {c : BuildSig} {O : Oracle} {CT : DCodes} {M : SmtModel}

/-- The typings of `symRefs` hold, where the graph interprets the typing symbols by `typingGS`, that
of each type `T` at the codes `CF T`. -/
theorem symRefs_ok (hO : O.Sound) {P Pq : Program} (hTW : O.TypingWF P) {G : Graph}
    (hty : LogosTyping) (hwf : model_wf M) (hS : SigOk c.data c.sigs) {CF : Ty → Codes}
    (hG : ∀ g g0 k T, c.tys.find? (·.1 == g) = some (g0, k, T) →
      G g = some (typingGS c.data O P c.names (CF T) (.Env [] []) k T))
    (hle : ∀ T, CodesLe (CF T) C) (hcalls : CallsOk G O Pq c.data c.sigs 1 M) (cs : List SmtTerm) :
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
  obtain ⟨k1, hsym, ht⟩ := Option.map_eq_some_iff.mp ht
  cases ht
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
  obtain ⟨⟨⟨rfl, hprop⟩, hflat⟩, hzt⟩ := hok
  have hsS := List.mem_of_find?_eq_some hs
  have hname : s.name = g := by simpa using List.find?_some hs
  have hBf : FragTy c.data B := by
    have : B ∈ s.params.map Prod.snd := by rw [hB]; exact List.mem_cons_self
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp this
    exact hS.params s hsS p hp
  have hT := hty.1 M z hwf hzt.2
  rw [hzt.1] at hT
  obtain ⟨w, hw, he⟩ := typed_inv1 hS.data (realFree_of hR) hBf (noRealTy_sound hflat) hT.1 hT.2
  have hGg := hG _ _ _ _ hf
  rw [← hname] at hGg
  obtain ⟨b, hb⟩ : ∃ b, typingGS c.data O P c.names (CF T) (.Env [] []) k T [w] = .Ok (.BoolV b) :=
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
    obtain ⟨hfn, hkf⟩ : isFnTy T = false ∧ k.noFn = true := by
      unfold symK at hsym
      split at hsym
      · next h =>
        simp only [symTy, Bool.and_eq_true, Bool.not_eq_true'] at h
        refine ⟨h.2.1, ?_⟩
        have hk := h.1
        revert hk; cases k <;> simp [kindLe, LK.eqB, LK.noFn]
      split at hsym
      · cases hsym
      · next h =>
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_true,
          Bool.not_eq_false] at h
        exact ⟨h.2, h.1⟩
    obtain ⟨w', hv', k', hkk, v, hTv⟩ := typingGS_true hfn hb
    have hk' : k' = k := like_eq hkf hkk
    subst hk'
    unfold symK at hsym
    split at hsym
    · next h =>
      cases hsym
      simp only [symTy, Bool.and_eq_true] at h
      obtain ⟨hk, -, hsym⟩ := h
      have hr : VR c.names C v w' := vr_mono (hle T) (kindLe_sound (k' := .any) hk hTv.2)
      rcases Bool.or_eq_true_iff.mp hsym with hB' | hB'
      · have hvw := vr_of_trV hS.data hN w v w' B hB' hw hr hv'
        exact .inr ⟨[], trivial, v, w, he, hw, ⟨hTv.1, hvw⟩, hvw⟩
      · exact .inr ⟨[], trivial, v, w', he.trans hv'.symm, hasV_of_vr hO hTW hB' hBf hTv.1 hr,
          ⟨hTv.1, hr⟩, hr⟩
    split at hsym
    · cases hsym
    split at hsym
    · next h =>
      simp only [Bool.and_eq_true] at h
      have hr := boundK_ok (CT := CT) hsym (monoK_ok (hle T) h.1 hTv.2)
      exact .inr ⟨[], trivial, v, w', he.trans hv'.symm, hasV_of_vk hO hTW _ _ _ h.2 hBf hTv.1 hTv.2,
        ⟨hTv.1, hr.1⟩, hr.2⟩
    split at hsym
    · split at hsym
      swap
      · cases hsym
      next h =>
      cases hsym
      simp only [Bool.and_eq_true] at h
      obtain ⟨v2, w2, he2, hw2, ht2, hr2⟩ := setElems_typed (C := C) (K := c.names) hO hTW hS.data h.1 hw he
        (setElems_of_typed hO hTW h.1 h.2 hTv hw he hv' hS.data)
      exact .inr ⟨[], trivial, v2, w2, he2, hw2, ⟨ht2, hr2⟩, hr2⟩
    · split at hsym
      swap
      · cases hsym
      next h =>
      cases hsym
      simp only [Bool.and_eq_true] at h
      obtain ⟨v2, he2, hw2, ht2, hr2⟩ := mapElems_typed (C := C) (K := c.names) hO hTW hS.data h.1.1 h.1.2
        (mapElems_of_typed hO hTW h.1.1 h.1.2 h.2 hTv hw he hv')
      exact .inr ⟨[], trivial, v2, v2, he2, hw2, ⟨ht2, hr2⟩, hr2⟩
    · cases hsym

end Sound

end Inox.TypedTerms
