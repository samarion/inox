/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.CodedValues
import Inox.Joined.DeepTypes
import Inox.Joined.RetypeTyped
import Inox.Joined.LamHasType
import Inox.Joined.TypingGraphTy

/-!
# Arguments that hold function values with contracts

The refinements of the result of an uninterpreted function hold where the arguments are of the types
of the parameters. For a parameter of a type of sets, maps or tuples, nested in any way, whose
elements, values and components have contracts and may be function values, the query asks for this by
the typing symbol of the type, at what the argument is lowered to.

- `has_type_deep`: Inox gives the values of type-checked closures the erasure of such a type.
- `param_typed_deep`: where the typing symbol holds of the lowering of an argument, the argument is of
  the type.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered
set_option linter.unusedSectionVars false

/-! ## The erased type -/

mutual
/-- The values of the type hold a function value each. -/
def fnEl : Ty → Bool
  | .FunctionType _ _ => true
  | .TupleType Ts => fnEls Ts
  | _ => false
/-- `fnEl` of one of the types. -/
def fnEls : List Ty → Bool
  | [] => false
  | T :: Ts => fnEl T || fnEls Ts
end

mutual
/-- A type without refinements whose values are those of type-checked closures, as Inox types them
where functions are partial: of `typedTy`, and tuples, sets and maps of such types, where the elements
of a set and the keys of a map are primitive or hold a function value each, which makes them distinct
for the semantics. -/
def deepTy (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .TupleType Ts => deepTys cs ss Ts
  | .SetType T => deepTy cs ss T && (keyTy T || fnEl T)
  | .MapType K V => deepTy cs ss K && keyTy K && deepTy cs ss V
  | T => typedTy cs ss T
/-- `deepTy` of each type. -/
def deepTys (cs : List Constructor) (ss : List ADTSort) : List Ty → Bool
  | [] => true
  | T :: Ts => deepTy cs ss T && deepTys cs ss Ts
end

section
variable [FunTyping] {O : Oracle} {P : Program}

mutual
theorem contains_fnEl : ∀ {T : Ty} {v : Value}, fnEl T = true → TCV O P T v → contains_function v = true
  | .FunctionType _ _, _, _, h => by obtain ⟨_, _, _, rfl⟩ := tcv_closure h; rfl
  | .TupleType Ts, _, hT, h => by
    obtain ⟨xs, rfl, hs⟩ := tcv_tuple h
    simp only [contains_function]
    exact contains_fnEls (Ts := Ts) (by simpa only [fnEl] using hT) hs
theorem contains_fnEls : ∀ {Ts : List Ty} {vs : List Value}, fnEls Ts = true → TCVL O P Ts vs →
    any_contains_function vs = true
  | T :: Ts, _, hT, .cons h hs => by
    simp only [fnEls, Bool.or_eq_true] at hT
    simp only [any_contains_function, Bool.or_eq_true]
    exact hT.imp (contains_fnEl · h) (contains_fnEls · hs)
end

/-- Values that hold function values are distinct for the semantics, which doesn't compare them. -/
theorem distinct_fnEls {n : Int} : ∀ {xs : List Value}, (∀ x ∈ xs, contains_function x = true) →
    distinct_values O P n xs = .Ok true
  | [], _ => by simp only [distinct_values]
  | x :: xs, h => by
    simp only [distinct_values, h x (.head _), dite_true]
    exact distinct_fnEls fun y hy => h y (.tail _ hy)

/-- The elements of a set, as the semantics keeps them, are distinct for it, where they are primitive
or hold a function value each. -/
theorem distinct_stored (hO : O.Sound) {T t : Ty} {xs : List Value} (hT : (keyTy T || fnEl T) = true)
    (h : ∀ x ∈ xs, TCV O P T x) (hs : storedOk T t xs = true) :
    ∃ fuel, distinct_values O P fuel xs = .Ok true := by
  simp only [storedOk, Bool.and_eq_true] at hs
  rcases Bool.or_eq_true_iff.mp hT with hT | hT
  · exact ⟨0, (distinct_key hO hT (foTy_of_keyTy hT) fun x hx => tr_valTy (tcv_tr (h x hx))).mpr
      ((prims_nodup_iff fun x hx => keyTy_prim hT (h x hx)).mp hs.2)⟩
  · exact ⟨0, distinct_fnEls fun x hx => contains_fnEl hT (h x hx)⟩

theorem mem_map_keys_iff {k : Value} : ∀ {es : List MapEntry}, k ∈ map_keys es →
    ∃ w, MapEntry.MapEntry k w ∈ es
  | [], h => by simp only [map_keys, List.not_mem_nil] at h
  | .MapEntry a b :: es, h => by
    simp only [map_keys, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨b, .head _⟩
    · obtain ⟨w, h⟩ := mem_map_keys_iff h; exact ⟨w, .tail _ h⟩

mutual
/-- Values of type-checked closures of a type of `deepTy` are of the type, as Inox types them. -/
theorem has_type_deep (hO : O.Sound) (hTW : O.TypingWF P) (hP : Inox.Typing.PartialFns P)
    (E : List Binding) : ∀ (T : Ty), deepTy (pCs P) (pSs P) T = true → erase T = T → ∀ {v : Value},
      TCV O P T v → O.has_type P (.Env [] E) v T = true
  | .TupleType Ts, hT, hE, v, h => by
    simp only [deepTy] at hT
    simp only [erase, Ty.TupleType.injEq] at hE
    obtain ⟨xs, rfl, hs⟩ := tcv_tuple h
    exact (has_type_tuple hO hTW).mpr ⟨xs, rfl, has_types_deep hO hTW hP E Ts hT hE hs⟩
  | .SetType T, hT, hE, v, h => by
    simp only [deepTy, Bool.and_eq_true] at hT
    simp only [erase, Ty.SetType.injEq] at hE
    obtain ⟨t, xs, rfl, h, hs⟩ := tcv_set h
    refine (has_type_set hO hTW).mpr ⟨t, xs, rfl, ?_, fun x hx =>
      has_type_deep hO hTW hP E T hT.1 hE (h x hx), distinct_stored hO hT.2 h hs⟩
    rw [env_types, resolve_empty hO]
    simp only [storedOk, Bool.and_eq_true, decide_eq_true_eq] at hs
    exact hs.1
  | .MapType K V, hT, hE, v, h => by
    simp only [deepTy, Bool.and_eq_true] at hT
    simp only [erase, Ty.MapType.injEq] at hE
    obtain ⟨k, t, xs, d, rfl, h, hd, hs, ht⟩ := tcv_map h
    refine (has_type_map hO hTW).mpr ⟨k, t, xs, d, rfl, ?_, ?_, has_type_deep hO hTW hP E V hT.2 hE.2 hd,
      fun a b hm => ⟨has_type_deep hO hTW hP E K hT.1.1 hE.1 (h a b hm).1,
        has_type_deep hO hTW hP E V hT.2 hE.2 (h a b hm).2⟩,
      distinct_stored hO (T := K) (by simp only [hT.1.2, Bool.true_or]) (fun a ha => ?_) hs⟩
    · rw [env_types, resolve_empty hO]
      simp only [storedOk, Bool.and_eq_true, decide_eq_true_eq] at hs
      exact hs.1
    · rw [env_types, resolve_empty hO]; exact ht
    · obtain ⟨w, hm⟩ := mem_map_keys_iff ha; exact (h a w hm).1
  | .IntegerType, hT, hE, v, h | .BooleanType, hT, hE, v, h | .UnitType, hT, hE, v, h
  | .CharType, hT, hE, v, h | .RealType, hT, hE, v, h | .StringType, hT, hE, v, h
  | .BVType _ _, hT, hE, v, h | .FPType _ _, hT, hE, v, h | .RoundingModeType, hT, hE, v, h
  | .TypeParameter _, hT, hE, v, h | .ADTType _ _, hT, hE, v, h | .BagType _, hT, hE, v, h
  | .FunctionType _ _, hT, hE, v, h | .RefinementType _ _ _, hT, hE, v, h | .PropType, hT, hE, v, h
  | .PiType _ _, hT, hE, v, h | .SigmaType _ _, hT, hE, v, h => by
    simp only [deepTy] at hT
    exact hTW.detC _ _ (typed_of_tcv hO hTW hP _ hT hE E h)
theorem has_types_deep (hO : O.Sound) (hTW : O.TypingWF P) (hP : Inox.Typing.PartialFns P)
    (E : List Binding) : ∀ (Ts : List Ty), deepTys (pCs P) (pSs P) Ts = true → erase_all Ts = Ts →
      ∀ {vs : List Value}, TCVL O P Ts vs →
        List.Forall₂ (fun v T => O.has_type P (.Env [] E) v T = true) vs Ts
  | [], _, _, _, h => by cases h; exact .nil
  | T :: Ts, hT, hE, _, h => by
    simp only [deepTys, Bool.and_eq_true] at hT
    simp only [erase_all, List.cons.injEq] at hE
    cases h with
    | cons h hs =>
      exact .cons (has_type_deep hO hTW hP E T hT.1 hE.1 h) (has_types_deep hO hTW hP E Ts hT.2 hE.2 hs)
end
end

/-! ## The type with its contracts -/

section
variable [FunTyping]
attribute [local instance] FunCodes.classes
variable {O : Oracle} {cd : Ty → Value → Int}

/-- **What a type check says of an argument with function values inside.** An argument of a type of
sets, maps and tuples whose contracts are of `deepOk`, at whose lowering the typing symbol of the type
is `true`, is of the type. The symbol names the type `A` of the query (`Mng.ty`), whose values the
argument is lowered to with the stored types of `A` (`rk`). -/
theorem param_typed_deep {s : Mng} {R : InputRead} {L : Link} {D : List Data} (hD : DataOk D) {S : List Id}
    (hS : S.all (plainData D S) = true) (hO : O.Sound) (hTW : O.TypingWF R.program) {opn : Bool}
    (hX : opn = true → ¬IsExt R.program) (hC : ClassCodes O R.program cd)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' → (L.sig R).cmap d tps' = some c' → c = d)
    (hpl : (L.plainSorts R).all (plainSort R.ctors R.sorts (L.plainSorts R) (L.ins R)) = true)
    {gt : List Instance} (hgt : instances_ok R.program gt gt = true)
    {Dk : Id → Option Ty → Id → Bool} (hDk : RkData O R.program D (L.sig R).cmap Dk) {E : List Binding}
    {T A : Ty} (hT : deepOk R.ctors R.sorts (instL gt) (totalFns R.program) opn T = true)
    (hF : HasTyFields R.program) (hok : HasTyOk R.sorts T = true) (hfn : isFnTy T = false)
    (hg : (fnTyGraph (L.cg R) T).isNone = true) (hN : L.argN R T = true)
    (hnd : noDflt R.ctors R.sorts L.qfTy (erase T) = true)
    (hA : qArg S A = true) (hFA : FragTy D A)
    (hr : rk D Dk (argK L.τ (L.ds R) (L.cg R) T) (some (erase T)) A = true) (hs : s.ty = some A)
    {k : LK} {v v' : Value} (tv : TCV O R.program (erase T) v)
    (hv : O.has_type R.program (.Env [] E) v (erase T) = true)
    (hvk : VK (L.sig R).cmap (codesT O R.program cd) (argK L.τ (L.ds R) (L.cg R) T) v v'
      (linkCT O cd R L))
    (h : typingGB s D O R.program (L.sig R).cmap (L.fnCodes O cd R (codesT O R.program cd) T)
      (.Env [] E) k T [v'] = .Ok (.BoolV true)) :
    O.has_type R.program (.Env [] E) v T = true := by
  rw [fnCodes_none hg] at h
  obtain ⟨u', he, hu', k', -, u, hu, huk⟩ := typingGB_retype hfn hs h
  have hw : HasV D (retype D A v') A :=
    hasV_retype hD hDk hr hFA (fun U hU => by cases hU; exact tv) hvk
  have hu' := hu' hw
  have hc := (trV_canonD hD hu' hw (foV_qArg hD hS _ _ hA hu') (foV_qArg hD hS _ _ hA hw)).mp he
  rw [canonD_retype] at hc
  exact typed_of_low hO hTW hC hK (gtOk_of_instances_ok hgt) hF hX hT hok hu hv huk
    (CT := linkCT O cd R L) (dt := (L.qfTy · = true))
    (coded_of_argN hpl T hN tv hvk) (fun hd => noDflt_ok hd hnd) hc
end

end Inox.Joined
