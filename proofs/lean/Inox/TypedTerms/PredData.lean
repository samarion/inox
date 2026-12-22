/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.TypedTerms.Clauses
import Inox.TypedTerms.PredKinds

/-!
# The kinds of datatypes

A value of a datatype is of the kind of its sort where its fields are of the kinds that the lowering
gives to the fields of its constructor. For a type, `reachData` lists the types of datatypes that
the fields of its values reach, without type parameters, and `dataOk` checks the fields of each of
them, whose own datatypes are again of the list: recursive datatypes, parametric ones and those
with function fields too. `dataH` accepts the kind of a sort for a type by these checks, as `hasK`
reads it, and `dataH_sound` proves it by induction on the sizes of values.

`cloOk` checks that the values of a list of sorts have no function values in them.
-/

namespace Inox.TypedTerms

open Inox.Semantics Inox.Lowered

set_option linter.unusedSectionVars false

/-! ## The checks -/

/-- `atomH`, and that the values of a type that is one of `A` are of the kind of its sort. -/
def withData (A : List (Id × List Ty)) (atomH : List TypeBinding → Ty → LK → Bool)
    (tenv : List TypeBinding) (T : Ty) (k : LK) : Bool :=
  atomH tenv T k || match k with
    | .data s => A.any fun p => p.1 == s && sameClosed tenv T (.ADTType p.1 p.2)
    | _ => false

/-- The fields of the values of each type of `A`, a sort at type arguments, are of the kinds of
`N`, where the values of the types of `A` in them are of the kinds of their sorts. -/
def dataOk (cs : List Constructor) (ss : List ADTSort) (N : Id → Option (Id × List Ty × List LK))
    (atomH : List TypeBinding → Ty → LK → Bool) (n : Nat) (A : List (Id × List Ty)) : Bool :=
  A.all fun (s, args) => cs.all fun
    | .Constructor c s' fs => s' != s || match N c, lookup_sort ss s with
      | some (s0, tps, ks), .Ok (.Sort _ tparams _ _) => s0 == s &&
        tysEqB (erase_all (Intended.resolveA [] args)) tps &&
        all2 (hasK (withData A atomH) n (bind_types tparams args [])) (param_types fs) ks
      | _, _ => false

mutual
/-- The types of datatypes in a type. -/
def dataIn : Ty → List (Id × List Ty)
  | .ADTType s ts => (s, ts) :: datasIn ts
  | .TupleType ts => datasIn ts
  | .SetType u | .BagType u | .RefinementType _ u _ => dataIn u
  | .MapType u w => dataIn u ++ dataIn w
  | .SigmaType ps u => dataInPs ps ++ dataIn u
  | _ => []
/-- The types of datatypes in types. -/
def datasIn : List Ty → List (Id × List Ty)
  | [] => []
  | t :: ts => dataIn t ++ datasIn ts
/-- The types of datatypes in the types of parameters. -/
def dataInPs : List Param → List (Id × List Ty)
  | [] => []
  | .Param _ t :: ps => dataIn t ++ dataInPs ps
end

/-- `p` is one of `A`. -/
def inData (A : List (Id × List Ty)) (p : Id × List Ty) : Bool :=
  A.any fun q => q.1 == p.1 && tysEqB q.2 p.2

/-- The types of datatypes that the fields of those of `todo` reach, with those of `seen`, in at
most `n` steps. -/
def reachData (cs : List Constructor) (ss : List ADTSort) :
    Nat → List (Id × List Ty) → List (Id × List Ty) → List (Id × List Ty)
  | n + 1, seen, (s, args) :: todo =>
    if inData seen (s, args) then reachData cs ss n seen todo
    else
      let fields := match lookup_sort ss s with
        | .Ok (.Sort _ tparams _ _) => cs.flatMap fun
          | .Constructor _ s' fs => if s' == s then
              (param_types fs).flatMap fun T =>
                dataIn (Intended.resolveT (bind_types tparams args []) T)
            else []
        | _ => []
      reachData cs ss n ((s, args) :: seen) (fields ++ todo)
  | _, seen, _ => seen

/-- `atomH`, and that the values of the type of a datatype are of the kind of its sort, by the kinds
of the fields that they reach. -/
def dataH (cs : List Constructor) (ss : List ADTSort) (N : Id → Option (Id × List Ty × List LK))
    (atomH : List TypeBinding → Ty → LK → Bool) (n : Nat) (tenv : List TypeBinding) (T : Ty)
    (k : LK) : Bool :=
  atomH tenv T k || match k, Intended.resolveT tenv T with
    | .data s, .ADTType s' args =>
      let A := reachData cs ss 1000 [] [(s', args)]
      s' == s && sameClosed tenv T (.ADTType s' args) && inData A (s', args) &&
        dataOk cs ss N atomH n A
    | _, _ => false

mutual
/-- The values of the kind `k` have no function values in them, where those of the sorts `S` have
none. -/
def noClo (S : List Id) : LK → Bool
  | .any | .code _ | .fn _ _ => false
  | .data s => S.contains s
  | .tuple ks | .tupd _ ks => noClos S ks
  | _ => true
/-- `noClo` of each kind. -/
def noClos (S : List Id) : List LK → Bool
  | [] => true
  | k :: ks => noClo S k && noClos S ks
end

/-- The values of the sorts `S` have no function values in them. -/
def cloOk (cs : List Constructor) (N : Id → Option (Id × List Ty × List LK)) (S : List Id) : Bool :=
  cs.all fun
    | .Constructor c _ _ => match N c with
      | some (s, _, ks) => !S.contains s || noClos S ks
      | none => true

/-- The sorts among `S` that `cloOk` keeps, after at most `n` removals of those it doesn't. -/
def cloSorts (cs : List Constructor) (N : Id → Option (Id × List Ty × List LK)) :
    Nat → List Id → List Id
  | 0, S => if cloOk cs N S then S else []
  | n + 1, S =>
    if cloOk cs N S then S
    else cloSorts cs N n (S.filter fun s => cs.all fun
      | .Constructor c _ _ => match N c with
        | some (s', _, ks) => s' != s || noClos S ks
        | none => true)

theorem cloSorts_ok (cs : List Constructor) (N : Id → Option (Id × List Ty × List LK)) :
    ∀ (n : Nat) (S : List Id), cloOk cs N (cloSorts cs N n S) = true
  | 0, S => by
    unfold cloSorts
    split
    · next h => exact h
    · simp only [cloOk, List.all_eq_true]
      rintro ⟨c, _, _⟩ _
      cases N c <;> simp
  | n + 1, S => by
    unfold cloSorts
    split
    · next h => exact h
    · exact cloSorts_ok cs N n _

/-! ## They are sound -/

section Sound
variable {O : Oracle} (hO : O.Sound) {fns : List FunDef} {cs : List Constructor}
  {ss : List ADTSort} {is : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes}
  {N : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
  {atomH : List TypeBinding → Ty → LK → Bool}

theorem paramsTyped_forall {P : Program} {tenv : List TypeBinding} : ∀ {bs : List Binding}
    {vs : List Value} {ps : List Param}, ParamsTyped O P (.Env tenv bs) vs ps →
      List.Forall₂ (fun v T => ∃ bs, O.has_type P (.Env tenv bs) v T = true) vs (param_types ps)
  | _, [], [], _ => .nil
  | bs, v :: vs, .Param x t :: ps, h => by
    simp only [ParamsTyped] at h
    exact .cons ⟨bs, h.1⟩ (paramsTyped_forall (by simpa only [env_bind] using h.2))
  | _, [], .Param _ _ :: _, h | _, _ :: _, [], h => by simp [ParamsTyped] at h

include hO in
/-- The values of the types that `dataOk` accepts are of the kinds of their sorts. -/
theorem dataOk_sound (hTW : O.TypingWF (.Program fns cs ss is fe ft))
    (hA : ∀ tenv T k, atomH tenv T k = true → ∀ bs v,
      O.has_type (.Program fns cs ss is fe ft) (.Env tenv bs) v T = true → Has N Cd k v)
    {n : Nat} {A : List (Id × List Ty)} (h : dataOk cs ss N atomH n A = true) :
    ∀ (m : Nat) (v : Value), sizeOf v < m → ∀ p ∈ A,
      O.has_type (.Program fns cs ss is fe ft) (.Env [] []) v (.ADTType p.1 p.2) = true →
        Has N Cd (.data p.1) v
  | 0, _, hm, _, _, _ => absurd hm (Nat.not_lt_zero _)
  | m + 1, v, hm, (s, args), hp, hv => by
    obtain ⟨c, tps, vs, c0, fields, s0, tparams, inv, eq, rfl, hc, hs, htps, hps, -⟩ :=
      (has_type_adt hO hTW).mp hv
    obtain ⟨rfl, hcm⟩ := lookup_ctor_mem hc
    simp only [dataOk, List.all_eq_true] at h
    have h0 := h _ hp _ hcm
    simp only [bne_self_eq_false, Bool.false_or, hs] at h0
    split at h0
    · next s1 tps1 ks tparams1 _ _ hN hs1 =>
      cases hs1
      simp only [Bool.and_eq_true, beq_iff_eq] at h0
      obtain ⟨⟨rfl, ht⟩, hks⟩ := h0
      have ht := tysEqB_eq ht
      rw [← Intended.soundRest_resolve_all_eq hO.toSoundRest] at ht
      simp only [env_types] at htps hps
      rw [ht] at htps
      subst htps
      refine .data hN ?_
      have hlt : ∀ w ∈ vs, sizeOf w < m := fun w hw => by
        have := List.sizeOf_lt_of_mem hw
        simp only [Value.ADTV.sizeOf_spec] at hm
        omega
      refine has_tuple_of (Q := fun T v => (∃ bs, O.has_type (.Program fns cs ss is fe ft)
          (.Env (bind_types tparams args []) bs) v T = true) ∧ sizeOf v < m)
        (fun T k hk w ⟨⟨_, hw⟩, hl⟩ => hasK_sound hO hTW (m := m) (fun tenv T k ha bs w hl hw => ?_)
          n hk hl hw) hks (forall₂_lt (paramsTyped_forall hps) hlt)
      simp only [withData, Bool.or_eq_true] at ha
      rcases ha with ha | ha
      · exact hA _ _ _ ha _ _ hw
      · split at ha
        · next s2 =>
          simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at ha
          obtain ⟨q, hq, rfl, hq2⟩ := ha
          exact dataOk_sound hTW hA (by simpa only [dataOk, List.all_eq_true] using h) m w hl q hq
            ((has_type_sameClosed hTW hq2 bs [] w).symm.trans hw)
        · cases ha
    · cases h0

include hO in
/-- The values of a type are of the kinds that `dataH` accepts for it. -/
theorem dataH_sound (hTW : O.TypingWF (.Program fns cs ss is fe ft))
    (hA : ∀ tenv T k, atomH tenv T k = true → ∀ bs v,
      O.has_type (.Program fns cs ss is fe ft) (.Env tenv bs) v T = true → Has N Cd k v)
    {n : Nat} {tenv : List TypeBinding} {T : Ty} {k : LK}
    (h : dataH cs ss N atomH n tenv T k = true) (bs : List Binding) (v : Value)
    (hv : O.has_type (.Program fns cs ss is fe ft) (.Env tenv bs) v T = true) : Has N Cd k v := by
  simp only [dataH, Bool.or_eq_true] at h
  rcases h with h | h
  · exact hA _ _ _ h _ _ hv
  · split at h
    · simp only [Bool.and_eq_true, beq_iff_eq, inData, List.any_eq_true] at h
      obtain ⟨⟨⟨rfl, hs⟩, ⟨s1, a1⟩, hq, he, ha⟩, hok⟩ := h
      dsimp only at he ha
      subst he
      cases tysEqB_eq ha
      exact dataOk_sound hO hTW hA hok _ v (Nat.lt_succ_self _) _ hq
        ((has_type_sameClosed hTW hs bs [] v).symm.trans hv)
    · cases h

/-- The values of the kinds that `noClo` accepts have no function values in them. -/
theorem noClo_sound {S : List Id} (hS : cloOk cs N S = true)
    (hN : ∀ c x, N c = some x → ∃ s fs, Constructor.Constructor c s fs ∈ cs) {k : LK} {v : Value}
    (h : Has N Cd k v) (hk : noClo S k = true) : has_closure v = false := by
  induction h with
  | prim hp => cases ‹Value› <;> simp_all [Inox.Encoded.IsPrim, has_closure]
  | tupleNil => simp [has_closure, any_has_closure]
  | tupleCons _ _ ih ihr =>
    simp only [noClo, noClos, Bool.and_eq_true] at hk
    have h1 := ih hk.1
    have h2 := ihr (by simpa only [noClo] using hk.2)
    simp only [has_closure, any_has_closure] at h2 ⊢
    simp [h1, h2]
  | tupd _ ih =>
    simp only [noClo] at hk
    exact ih (by simpa only [noClo] using hk)
  | data hc _ ih =>
    obtain ⟨s', fs, hm⟩ := hN _ _ hc
    have := List.all_eq_true.mp hS _ hm
    simp only [noClo] at hk
    simp only [hc, hk, Bool.not_true, Bool.false_or] at this
    simpa only [has_closure] using ih (by simpa only [noClo] using this)
  | any | code | fn => simp [noClo] at hk
  | _ => simp [has_closure]

end Sound

end Inox.TypedTerms
