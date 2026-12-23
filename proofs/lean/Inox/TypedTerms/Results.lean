/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.TypedTerms.AppNamed
import Inox.TypedTerms.PredKinds
import Inox.Joined.Read

/-!
# The results of the applications of function values

What the type of a function value says of a term that holds its application to arguments, for a type
of function values of any parameters and of any result, dependent or not: where the arguments are of
the types of the parameters, the value of the application is of the type of the result, in which the
parameters of a dependent type have the values of the arguments.

- `argAlts` gives the conditions under which the terms of the arguments may not hold values of the
  types of the parameters: those of `build`, and none for a term that is known to hold one, such as a
  variable of the query. It binds the parameters to the terms, the last one first.
- `has_type_result` is the typing of the result.
-/

namespace Inox.TypedTerms

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Semantics Inox.Lowered Inox.Joined

/-- Whether a value of a type, in a type environment, whose lowering is known at the first kind is of
the second. -/
abbrev KindTo := List TypeBinding → Ty → LK → LK → Bool

/-- The ways of `a` or, if there are none, those of `b`. -/
def orWays (a b : List (List SmtTerm × LK)) : List (List SmtTerm × LK) := if a.isEmpty then b else a

/-- The conditions under which the term `u` may not hold a value of the type `T` whose lowering is of
the type `A` of the query, in several ways, each with the kind at which it is known: none where a term
of `known` is `u` and of the type `T`, and for a refinement, those of its base and the negations of its
predicate, which may apply the value where it is a function value and functions are total (`tot`) or
the query has the applications (`negsNamed`), or have a Boolean value otherwise (`boolNeg`). For
a type of function values of integers and Booleans with refined parameters or results, those are the
negations that the results are as refined at all arguments, under total functions (`refinedNegs`). -/
def knownWays (c : BuildSig) (tot : Bool) (known : List TRef) (tenv : List TypeBinding)
    (ctx : List CVar) (u : SmtTerm) (A : Ty) : Ty → List (List SmtTerm × LK)
  | .RefinementType y U p =>
    knownAt (.RefinementType y U p) ++
      (knownWays c tot known tenv ctx u A U).flatMap fun (G, k0) =>
        let ctx' := ⟨y, k0, U, A, u⟩ :: ctx
        match (negsApp tot c.funs c.fk tenv y U (ctxK tenv ctx') p).bind
            (allSome fun q => ((c.pr tenv ctx' q).head?.map ([·]))) with
        | some ts => [(G ++ ts, k0)]
        | none => (negsNamed c tenv ctx' y U p).map (fun ts => (G ++ ts, k0)) ++
          (boolNeg c tenv ctx' p).map fun t => (G ++ [t], k0)
  | T => orWays (knownAt T) (refinedAt T)
where
  /-- The propositions of `refinedNegs`, for a term of `known` that is `u` and of the type without the
  refinements. -/
  refinedAt (T : Ty) : List (List SmtTerm × LK) :=
    match (if tot then namedParts T else none) with
    | some (ps, U) => match refinedKinds ps U with
      | some (ks, k) =>
        let T0 := Ty.FunctionType (ks.map skTy) (skTy k)
        (knownAt T0).flatMap fun (G, k0) =>
          let ctx' := ⟨"$fn", k0, T0, A, u⟩ :: ctx
          match (refinedNegs c.fk tenv (ctxK tenv ctx') "$fn" ps U ks k).bind
              (allSome fun q => ((c.pr tenv ctx' q).head?.map ([·]))) with
          | some ts => [(G ++ ts, k0)]
          | none => []
      | none => []
    | none => []
  /-- No condition where a term of `known` is `u` and of the type `T`. -/
  knownAt (T : Ty) : List (List SmtTerm × LK) :=
    (known.filterMap fun r =>
      if r.z = u ∧ (r.tenv.isEmpty && tyBeq r.A A && sameClosed tenv T r.T) = true then some ([], r.k)
      else none).take 1

/-- The conditions under which the term `u` may not hold a value of the type `T` whose lowering is of
the type `A` of the query, in several ways, each with the kind at which it is known: those of `build`,
at any kind and at the kind `k` of the parameter, and those of `knownWays`. -/
def argWays (c : BuildSig) (tot : Bool) (known : List TRef) (tenv : List TypeBinding)
    (ctx : List CVar) (u : SmtTerm) (T A : Ty) (k : LK) : List (List SmtTerm × LK) :=
  knownWays c tot known tenv ctx u A T ++ ((build c 12 .any true tenv ctx u T A).map (·, .any) ++
    match boundK k with
    | some k' => if k' matches .any then [] else (build c 12 k true tenv ctx u T A).map (·, k')
    | none => [])

/-- The conditions under which the terms `us` may not hold values of the types of the parameters
`ps`, each where those before it are bound, whose lowerings are of the types `As` of the query and of
the kinds `ks`, in several ways, each with the context where the parameters are bound to the terms,
the last one first. -/
def argAlts (c : BuildSig) (tot : Bool) (kindTo : KindTo) (known : List TRef) (tenv : List TypeBinding) :
    List CVar → List Param → List Ty → List LK → List SmtTerm → List (List SmtTerm × List CVar)
  | ctx, [], [], [], [] => [([], ctx)]
  | ctx, .Param x T :: ps, A :: As, k :: ks, u :: us =>
    ((argWays c tot known tenv ctx u T A k).flatMap fun (G, k0) =>
      if kindTo tenv T k0 k then
        (argAlts c tot kindTo known tenv (⟨x, k0, T, A, u⟩ :: ctx) ps As ks us).map fun (G', ctx') =>
          (G ++ G', ctx')
      else []).take altCap
  | _, _, _, _, _ => []

/-- What `kindTo` says of the values of a type. -/
def KindToOk (O : Oracle) (Ps : Program) (K : Id → Option Id) (C : Codes) (CT : DCodes)
    (N : Id → Option (Id × List Ty × List LK)) (Cd : Id → Value → Prop) (kindTo : KindTo) : Prop :=
  ∀ tenv T k0 k, kindTo tenv T k0 k = true → ∀ bs v w, O.has_type Ps (.Env tenv bs) v T = true →
    VK K C k0 v w CT → Has N Cd k v ∧ VK K C k v w CT

section Sound
variable [FunTyping] [FunCodes]
variable {c : BuildSig} {O : Oracle} (hO : O.Sound) {is : List Interpretation}
  {fe : FunctionEquality} {ft : FunctionTypes}
  (hTW : O.TypingWF (.Program c.funs c.ctors c.sorts is fe ft)) {C : Codes} {CT : DCodes} {M : SmtModel}
  {N : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}

include hTW in
theorem knownAt_ok {known : List TRef}
    (hk : ∀ r ∈ known, RefHold c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M r)
    {tenv : List TypeBinding} {bs : List Binding} {u : SmtTerm} {T A : Ty}
    {G : List SmtTerm} {k0 : LK} (hG : (G, k0) ∈ knownWays.knownAt known tenv u A T) :
    G = [] ∧ ∃ v w, HoldsAt c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M
      (.Env tenv bs) u k0 T A v w := by
  obtain ⟨r, hr, h⟩ := List.mem_filterMap.mp (List.mem_of_mem_take hG)
  split at h
  · next hc =>
    cases h
    obtain ⟨hz, hc⟩ := hc
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
    obtain ⟨⟨hte, hA⟩, hT⟩ := hc
    obtain ⟨E, -, v, w, he, hA', ⟨ht, hr1⟩, hr2⟩ := hk r hr
    rw [hte] at ht
    refine ⟨rfl, v, w, hz ▸ he, tyBeq_eq _ _ hA ▸ hA', ⟨?_, hr1⟩, hr2⟩
    exact (has_type_sameClosed hTW hT bs E v).trans ht
  · cases h

include hO hTW

/-- One of the conditions of `knownWays` holds, or the term holds a value of the type. -/
theorem knownWays_ok
    (hfk : fkOk false (.Program c.funs c.ctors c.sorts is fe ft) c.fk = true)
    (hpr : PredEvalOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.pr)
    (hbl : BoolsOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.bools)
    (hap : AppsOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.apps) {tot : Bool}
    (htot : tot = true → ft = .TotalFunctions ∧
      HoldsEval O (.Program c.funs c.ctors c.sorts is fe ft))
    {known : List TRef}
    (hk : ∀ r ∈ known, RefHold c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M r)
    {tenv : List TypeBinding} {ctx : List CVar} {bs : List Binding}
    (hc : CtxOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M tenv ctx bs)
    {u : SmtTerm} {A : Ty} : ∀ {T : Ty} {G : List SmtTerm} {k0 : LK},
    (G, k0) ∈ knownWays c tot known tenv ctx u A T →
    (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨
      ∃ v w, HoldsAt c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M
        (.Env tenv bs) u k0 T A v w := by
  intro T
  induction T using knownWays.induct with
  | case1 y U p ih =>
    intro G k0 hG
    rw [knownWays] at hG
    rcases List.mem_append.mp hG with hG | hG
    · exact .inr (knownAt_ok hTW hk hG).2
    obtain ⟨⟨G1, k1⟩, hG1, hG⟩ := List.mem_flatMap.mp hG
    simp only at hG
    split at hG
    swap
    · rcases List.mem_append.mp hG with hG | hG
      swap
      · obtain ⟨t, ht, h⟩ := List.mem_map.mp hG
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rcases ih hG1 with ⟨g, hg, h⟩ | ⟨v, w, hv⟩
        · exact .inl ⟨g, List.mem_append_left _ hg, h⟩
        rcases boolNeg_ok hpr hbl (ctx := ⟨y, k1, U, A, u⟩ :: ctx) (bs := .Binding y v :: bs)
          ⟨rfl, ⟨w, hv⟩, hc⟩ ht with h | ⟨m, hm⟩
        · exact .inl ⟨t, List.mem_append_right _ (List.mem_singleton_self _), h⟩
        · exact .inr ⟨v, w, hv.1, hv.2.1,
            ⟨(has_type_ref hO hTW).mpr ⟨hv.2.2.1.1, holds_of_feval hO hTW hm⟩, hv.2.2.1.2⟩, hv.2.2.2⟩
      obtain ⟨ts, hts, h⟩ := List.mem_map.mp hG
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rcases ih hG1 with ⟨g, hg, h⟩ | ⟨v, w, hv⟩
      · exact .inl ⟨g, List.mem_append_left _ hg, h⟩
      rcases negsNamed_ok hO hTW hfk hpr hap (ctx := ⟨y, k1, U, A, u⟩ :: ctx) (bs := .Binding y v :: bs)
        ⟨rfl, ⟨w, hv⟩, hc⟩ hts with ⟨g, hg, h⟩ | ⟨m, hm⟩
      · exact .inl ⟨g, List.mem_append_right _ hg, h⟩
      · exact .inr ⟨v, w, hv.1, hv.2.1,
          ⟨(has_type_ref hO hTW).mpr ⟨hv.2.2.1.1, holds_of_feval hO hTW hm⟩, hv.2.2.1.2⟩, hv.2.2.2⟩
    next ts hts =>
    simp only [List.mem_singleton, Prod.mk.injEq] at hG
    obtain ⟨rfl, rfl⟩ := hG
    rcases ih hG1 with ⟨g, hg, h⟩ | ⟨v, w, hv⟩
    · exact .inl ⟨g, List.mem_append_left _ hg, h⟩
    have hc' : CtxOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M tenv
        (⟨y, k0, U, A, u⟩ :: ctx) (.Binding y v :: bs) := ⟨rfl, ⟨w, hv⟩, hc⟩
    obtain ⟨qs, hqs, hts⟩ := Option.bind_eq_some_iff.mp hts
    have hT := hv.2.2.1.1
    rcases negsApp_ok hO hTW htot hfk (ctxK_ok hO hTW hc') (f := v) (by rw [lookup_var]; simp)
      hT hqs with ⟨m, hm⟩ | ⟨q, hq, m, hm⟩
    · exact .inr ⟨v, w, hv.1, hv.2.1,
        ⟨(has_type_ref hO hTW).mpr ⟨hT, holds_of_feval hO hTW hm⟩, hv.2.2.1.2⟩, hv.2.2.2⟩
    · obtain ⟨l, hl, hsub⟩ := allSome_spec hts q hq
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hl
      exact .inl ⟨t, List.mem_append_right _ (hsub (List.mem_singleton_self _)),
        hpr tenv _ _ _ hc' ⟨m, Inox.FMono.ftruth_of_bool hm⟩ t (List.mem_of_mem_head? ht)⟩
  | case2 T hT =>
    intro G k0 hG
    rw [knownWays] at hG
    swap
    · exact hT
    unfold orWays at hG
    split at hG
    swap
    · exact .inr (knownAt_ok hTW hk hG).2
    unfold knownWays.refinedAt at hG
    split at hG
    swap
    · cases hG
    next ps U hparts =>
    simp only [Option.ite_none_right_eq_some] at hparts
    obtain ⟨htt, hparts⟩ := hparts
    split at hG
    swap
    · cases hG
    next ks k hks =>
    obtain ⟨⟨G1, k1⟩, hG1, hG⟩ := List.mem_flatMap.mp hG
    simp only at hG
    split at hG
    swap
    · cases hG
    next ts hts =>
    simp only [List.mem_singleton, Prod.mk.injEq] at hG
    obtain ⟨rfl, rfl⟩ := hG
    obtain ⟨-, v, w, hv⟩ := knownAt_ok hTW hk (bs := bs) hG1
    obtain ⟨qs, hqs, hts⟩ := Option.bind_eq_some_iff.mp hts
    have hc' : CtxOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M tenv
        (⟨"$fn", k0, .FunctionType (ks.map skTy) (skTy k), A, u⟩ :: ctx) (.Binding "$fn" v :: bs) :=
      ⟨rfl, ⟨w, hv⟩, hc⟩
    obtain ⟨rfl, hHE⟩ := htot htt
    rcases refined_ok hO hTW ⟨_, _, _, _, _, rfl⟩ hHE hfk hparts hks (ctxK_ok hO hTW hc')
      hv.2.2.1.1 hqs with ⟨q, hq, hm⟩ | hT
    · obtain ⟨l, hl, hsub⟩ := allSome_spec hts q hq
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hl
      exact .inl ⟨t, List.mem_append_right _ (hsub (List.mem_singleton_self _)),
        hpr tenv _ _ _ hc' hm t (List.mem_of_mem_head? ht)⟩
    · exact .inr ⟨v, w, hv.1, hv.2.1, ⟨hT, hv.2.2.1.2⟩, hv.2.2.2⟩

theorem argWays_ok
    (hfk : fkOk false (.Program c.funs c.ctors c.sorts is fe ft) c.fk = true)
    (hpr : PredEvalOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.pr)
    (hbl : BoolsOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.bools)
    (hap : AppsOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.apps) {tot : Bool}
    (htot : tot = true → ft = .TotalFunctions ∧
      HoldsEval O (.Program c.funs c.ctors c.sorts is fe ft))
    (hb : ∀ n, RecOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M (build c n))
    {known : List TRef}
    (hk : ∀ r ∈ known, RefHold c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M r)
    {tenv : List TypeBinding} {ctx : List CVar} {bs : List Binding}
    (hc : CtxOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M tenv ctx bs)
    {u : SmtTerm} {T A : Ty} (hu : AtTy c.data M u A) {G : List SmtTerm}
    {k k0 : LK} (hG : (G, k0) ∈ argWays c tot known tenv ctx u T A k) :
    (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨
      ∃ v w, HoldsAt c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M
        (.Env tenv bs) u k0 T A v w := by
  rcases List.mem_append.mp hG with hG | hG
  · exact knownWays_ok hO hTW hfk hpr hbl hap htot hk hc hG
  rcases List.mem_append.mp hG with hG | hG
  · obtain ⟨G', hG', h⟩ := List.mem_map.mp hG
    cases h
    rcases hb 12 _ _ _ _ _ _ _ _ _ hc hu hG' with h | ⟨v, w, he, hA, ht, hv⟩
    · exact .inl h
    · exact .inr ⟨v, w, he, hA rfl, ⟨ht, hv⟩, hv⟩
  split at hG
  swap
  · cases hG
  next k' hk' =>
  split at hG
  · cases hG
  obtain ⟨G', hG', h⟩ := List.mem_map.mp hG
  cases h
  rcases hb 12 _ _ _ _ _ _ _ _ _ hc hu hG' with h | ⟨v, w, he, hA, ht, hv⟩
  · exact .inl h
  · have hr := boundK_ok (CT := CT) hk' hv
    exact .inr ⟨v, w, he, hA rfl, ⟨ht, hr.1⟩, hr.2⟩

/-- One of the conditions of `argAlts` holds, or the terms hold values of the types of the
parameters, to which the context binds these. -/
theorem argAlts_ok
    (hfk : fkOk false (.Program c.funs c.ctors c.sorts is fe ft) c.fk = true)
    (hpr : PredEvalOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.pr)
    (hbl : BoolsOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.bools)
    (hap : AppsOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.apps) {tot : Bool}
    (htot : tot = true → ft = .TotalFunctions ∧
      HoldsEval O (.Program c.funs c.ctors c.sorts is fe ft))
    (hb : ∀ n, RecOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M (build c n))
    {kindTo : KindTo}
    (hkt : KindToOk O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT N Cd kindTo) {known : List TRef}
    (hk : ∀ r ∈ known, RefHold c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M r) {tenv : List TypeBinding} :
    ∀ {ps : List Param} {As : List Ty} {ks : List LK} {us : List SmtTerm} {ctx : List CVar}
      {bs : List Binding} {ws0 : List Value} {G : List SmtTerm} {ctx' : List CVar},
      CtxOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M tenv ctx bs → List.Forall₂ (HasV c.data) ws0 As →
      us.map (__smtx_model_eval M) = ws0.map (trV c.data) →
      (G, ctx') ∈ argAlts c tot kindTo known tenv ctx ps As ks us →
      (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨
        ∃ vs ws, ParamsTyped O (.Program c.funs c.ctors c.sorts is fe ft) (.Env tenv bs) vs ps ∧ List.Forall₂ (HasV c.data) ws As ∧
          us.map (__smtx_model_eval M) = ws.map (trV c.data) ∧
          Has N Cd (.tuple ks) (.TupleV vs) ∧ VKs c.names C ks vs ws CT ∧
          CtxOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M tenv ctx' (bindArgs ps vs bs)
  | [], [], [], [], ctx, bs, _, G, ctx', hc, hw, _, hG => by
    simp only [argAlts, List.mem_singleton, Prod.mk.injEq] at hG
    obtain ⟨rfl, rfl⟩ := hG
    exact .inr ⟨[], [], trivial, .nil, rfl, .tupleNil, trivial, hc⟩
  | .Param x T :: ps, A :: As, k :: ks, u :: us, ctx, bs, w0 :: ws0, G, ctx', hc, .cons hw hws, he, hG => by
    simp only [argAlts] at hG
    obtain ⟨⟨G1, k0⟩, hG1, hG⟩ := List.mem_flatMap.mp (List.mem_of_mem_take hG)
    simp only at hG
    split at hG
    swap
    · cases hG
    next hkk =>
    obtain ⟨⟨G2, ctx2⟩, hG2, h⟩ := List.mem_map.mp hG
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [List.map_cons, List.cons.injEq] at he
    rcases argWays_ok hO hTW hfk hpr hbl hap htot hb hk hc ⟨w0, hw, he.1⟩ hG1 with ⟨g, hg, h⟩ | ⟨v, w, hv⟩
    · exact .inl ⟨g, List.mem_append_left _ hg, h⟩
    rcases argAlts_ok hfk hpr hbl hap htot hb hkt hk (ctx := ⟨x, k0, T, A, u⟩ :: ctx) (bs := .Binding x v :: bs)
      ⟨rfl, ⟨w, hv⟩, hc⟩ hws he.2 hG2 with ⟨g, hg, h⟩ | ⟨vs, ws, h1, h2, h3, h4, h5, h6⟩
    · exact .inl ⟨g, List.mem_append_right _ hg, h⟩
    obtain ⟨hh, hvk⟩ := hkt _ _ _ _ hkk bs v w hv.2.2.1.1 hv.2.2.2
    refine .inr ⟨v :: vs, w :: ws, ⟨hv.2.2.1.1, h1⟩, .cons hv.2.1 h2, ?_, .tupleCons hh h4,
      ⟨hvk, h5⟩, h6⟩
    simp only [List.map_cons, hv.1, h3]

end Sound

end Inox.TypedTerms
