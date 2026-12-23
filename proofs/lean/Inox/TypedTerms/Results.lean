/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.TypedTerms.Build
import Inox.TypedTerms.PredKinds
import Inox.Joined.Read

/-!
# The results of the applications of function values

What the type of a function value says of a term that holds its application to arguments, for a type
of function values of any parameters and of any result, dependent or not: where the arguments are of
the types of the parameters, the value of the application is of the type of the result, in which the
parameters of a dependent type have the values of the arguments.

- `argAlts` gives the conditions under which the terms of the arguments may not hold values of the
  types of the parameters: those of `build`, or of `buildX`, which has more conditions at every step,
  and none for a term that is known to hold one, such as a variable of the query. It binds the parameters to the terms, the last one first.
- `has_type_result` is the typing of the result.
-/

namespace Inox.TypedTerms

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Semantics Inox.Lowered Inox.Joined

/-- `build` with the conditions `ext` at every step, which may use those of the steps under it. -/
def buildX (c : BuildSig) (ext : Alts → Alts) : Nat → Alts
  | 0 => fun _ _ _ _ _ _ _ => []
  | n + 1 => fun full tenv ctx z k T A =>
    ext (buildX c ext n) full tenv ctx z k T A ++
      ((if full then [] else symAlts c tenv z k T A) ++
        buildStep c (buildX c ext n) full tenv ctx z k T A)

/-- Whether a value of a type, in a type environment, whose lowering is known at the first kind is of
the second. -/
abbrev KindTo := List TypeBinding → Ty → LK → LK → Bool

/-- The conditions under which the term `u` may not hold a value of the type `T` whose lowering is of
the type `A` of the query, in several ways, each with the kind at which it is known: those
`b` at the kind `k`, and none where a term of `known` is `u` and of the type `T`. -/
def argWays (b : Alts) (known : List TRef) (tenv : List TypeBinding) (ctx : List CVar)
    (u : SmtTerm) (k : LK) (T A : Ty) : List (List SmtTerm × LK) :=
  (known.filterMap fun r =>
    if r.z = u ∧ (r.tenv.isEmpty && tyBeq r.A A && sameClosed tenv T r.T) = true then some ([], r.k)
    else none).take 1 ++
  (b true tenv ctx u k T A).map (·, k)

/-- The conditions under which the terms `us` may not hold values of the types of the parameters
`ps`, each where those before it are bound, whose lowerings are of the types `As` of the query and of
the kinds `ks`, in several ways, each with the context where the parameters are bound to the terms,
the last one first. -/
def argAlts (b : Alts) (kindTo : KindTo) (known : List TRef) (tenv : List TypeBinding) :
    List CVar → List Param → List Ty → List LK → List SmtTerm → List (List SmtTerm × List CVar)
  | ctx, [], [], [], [] => [([], ctx)]
  | ctx, .Param x T :: ps, A :: As, k :: ks, u :: us =>
    ((argWays b known tenv ctx u k T A).flatMap fun (G, k0) =>
      if kindTo tenv T k0 k then
        (argAlts b kindTo known tenv (⟨x, k0, T, A, u⟩ :: ctx) ps As ks us).map fun (G', ctx') =>
          (G ++ G', ctx')
      else []).take altCap
  | _, _, _, _, _ => []

/-- The values `vs` bound to the names of the parameters `ps` one after the other, over `bs`. -/
def bindArgs : List Param → List Value → List Binding → List Binding
  | .Param x _ :: ps, v :: vs, bs => bindArgs ps vs (.Binding x v :: bs)
  | _, _, bs => bs

section Sound
variable [FunTyping] [FunCodes]
variable {c : BuildSig} {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
  {Ps : Program} {C : Codes} {CT : DCodes} {M : SmtModel}
  {N : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}

/-- What `buildX` gives is sound at every depth, where the conditions `ext` are. -/
theorem buildX_ok {is : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes}
    (hTW : O.TypingWF PW) (hO : O.Sound)
    (hty : LogosTyping) (hwf : model_wf M) (hD : DataOk c.data)
    (hfk : fkOk false (.Program c.funs c.ctors c.sorts is fe ft) c.fk = true)
    (hpr : PredEvalOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.pr)
    (hcmp : CmpOk O (.Program c.funs c.ctors c.sorts is fe ft) c.cmp)
    (hkey : KeyOk O (.Program c.funs c.ctors c.sorts is fe ft) c.names C c.key)
    {Pq : Program} {G : Graph} {CF : Ty → Codes}
    (hG : ∀ g g0 k T, c.tys.find? (·.1 == g) = some (g0, k, T) →
      G g = some (typingGS c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names (CF T)
        (.Env [] []) k T))
    (hle : ∀ T, CodesLe (CF T) C)
    (hcst : ∀ g K V, c.consts g = some (K, V) → G g = some (constG K V))
    (hcalls : CallsOk G O Pq c.data c.sigs 1 M) {ext : Alts → Alts}
    (hext : ∀ rec, RecOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M rec →
      RecOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M (ext rec)) :
    ∀ n, RecOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M (buildX c ext n)
  | 0 => fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h
  | n + 1 => by
    have ih := buildX_ok hTW hO hty hwf hD hfk hpr hcmp hkey hG hle hcst hcalls hext n
    intro full tenv ctx bs z k T A L hc hz hL0
    rcases List.mem_append.mp hL0 with hL | hL0
    · exact hext _ ih _ _ _ _ _ _ _ _ _ hc hz hL
    rcases List.mem_append.mp hL0 with hL | hL
    · split at hL
      · cases hL
      · next hf =>
        rw [Bool.not_eq_true] at hf
        subst hf
        exact symAlts_ok hO hTW hG hle hcalls hz hL
    · exact buildStep_ok hO hTW hty hwf hD hfk hpr hcmp hkey hG hle hcst hcalls ih _ _ _ _ _ _ _ _ _ hc hz hL

/-- What `kindTo` says of the values of a type. -/
def KindToOk (O : Oracle) (Ps : Program) (K : CMap) (C : Codes) (CT : DCodes)
    (N : Id → Option (Id × List Ty × List LK)) (Cd : Id → Value → Prop) (kindTo : KindTo) : Prop :=
  ∀ tenv T k0 k, kindTo tenv T k0 k = true → ∀ bs v w, O.has_type Ps (.Env tenv bs) v T = true →
    VK K C k0 v w CT → Has N Cd k v ∧ VK K C k v w CT

include hTW in
theorem argWays_ok
    {b : Alts} (hb : RecOk c.data O Ps c.names C CT M b) {known : List TRef}
    (hk : ∀ r ∈ known, RefHold c.data O Ps c.names C CT M r) {tenv : List TypeBinding}
    {ctx : List CVar} {bs : List Binding} (hc : CtxOk c.data O Ps c.names C CT M tenv ctx bs)
    {u : SmtTerm} {k : LK} {T A : Ty} (hu : AtTy c.data M u A) {G : List SmtTerm} {k0 : LK}
    (hG : (G, k0) ∈ argWays b known tenv ctx u k T A) :
    (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨
      ∃ v w, HoldsAt c.data O Ps c.names C CT M (.Env tenv bs) u k0 T A v w := by
  rcases List.mem_append.mp hG with hG | hG
  · obtain ⟨r, hr, h⟩ := List.mem_filterMap.mp (List.mem_of_mem_take hG)
    split at h
    · next hc =>
      cases h
      obtain ⟨hz, hc⟩ := hc
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
      obtain ⟨⟨hte, hA⟩, hT⟩ := hc
      obtain ⟨E, -, v, w, he, hA', ⟨ht, hr1⟩, hr2⟩ := hk r hr
      rw [hte] at ht
      refine .inr ⟨v, w, hz ▸ he, tyBeq_eq _ _ hA ▸ hA', ⟨?_, hr1⟩, hr2⟩
      exact (has_type_sameClosed hTW hT bs E v).trans ht
    · cases h
  · obtain ⟨G', hG', h⟩ := List.mem_map.mp hG
    cases h
    rcases hb _ _ _ _ _ _ _ _ _ hc hu hG' with h | ⟨v, w, he, hA, ht, hv⟩
    · exact .inl h
    · exact .inr ⟨v, w, he, (hA rfl).1, ⟨ht, hv⟩, (hA rfl).2⟩

include hTW in
/-- One of the conditions of `argAlts` holds, or the terms hold values of the types of the
parameters, to which the context binds these. -/
theorem argAlts_ok
    {b : Alts} (hb : RecOk c.data O Ps c.names C CT M b) {kindTo : KindTo}
    (hkt : KindToOk O Ps c.names C CT N Cd kindTo) {known : List TRef}
    (hk : ∀ r ∈ known, RefHold c.data O Ps c.names C CT M r) {tenv : List TypeBinding} :
    ∀ {ps : List Param} {As : List Ty} {ks : List LK} {us : List SmtTerm} {ctx : List CVar}
      {bs : List Binding} {ws0 : List Value} {G : List SmtTerm} {ctx' : List CVar},
      CtxOk c.data O Ps c.names C CT M tenv ctx bs → List.Forall₂ (HasV c.data) ws0 As →
      us.map (__smtx_model_eval M) = ws0.map (trV c.data) →
      (G, ctx') ∈ argAlts b kindTo known tenv ctx ps As ks us →
      (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨
        ∃ vs ws, ParamsTyped O Ps (.Env tenv bs) vs ps ∧ List.Forall₂ (HasV c.data) ws As ∧
          us.map (__smtx_model_eval M) = ws.map (trV c.data) ∧
          Has N Cd (.tuple ks) (.TupleV vs) ∧ VKs c.names C ks vs ws CT ∧
          CtxOk c.data O Ps c.names C CT M tenv ctx' (bindArgs ps vs bs)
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
    rcases argWays_ok hTW hb hk hc ⟨w0, hw, he.1⟩ hG1 with ⟨g, hg, h⟩ | ⟨v, w, hv⟩
    · exact .inl ⟨g, List.mem_append_left _ hg, h⟩
    rcases argAlts_ok hb hkt hk (ctx := ⟨x, k0, T, A, u⟩ :: ctx) (bs := .Binding x v :: bs)
      ⟨rfl, ⟨w, hv⟩, hc⟩ hws he.2 hG2 with ⟨g, hg, h⟩ | ⟨vs, ws, h1, h2, h3, h4, h5, h6⟩
    · exact .inl ⟨g, List.mem_append_right _ hg, h⟩
    obtain ⟨hh, hvk⟩ := hkt _ _ _ _ hkk bs v w hv.2.2.1.1 hv.2.2.2
    refine .inr ⟨v :: vs, w :: ws, ⟨hv.2.2.1.1, h1⟩, .cons hv.2.1 h2, ?_, .tupleCons hh h4,
      ⟨hvk, h5⟩, h6⟩
    simp only [List.map_cons, hv.1, h3]

end Sound

/-! ## The typing of the result -/

theorem params_have_types_of {O : Oracle} {PW : Program} (hTW : O.TypingWF PW) {P : Program} :
    ∀ {env : Env} {vs : List Value} {ps : List Param}, ParamsTyped O P env vs ps →
      O.params_have_types P env vs ps = true
  | env, [], [], _ => hTW.answer_of_step (q := .params_have_types P env [] []) fun _ _ => by
      simp [Oracle.rhsWith]
  | env, v :: vs, .Param x T :: ps, h => by
    have h1 : O.DetC QEquiv.SQ (.has_type P env v T) true :=
      hTW.true_detC (.has_type P env v T) (by simp [Question.IsExt]) h.1
    have h2 : O.DetC QEquiv.SQ (.params_have_types P (env_bind env x v) vs ps) true :=
      hTW.true_detC (.params_have_types P (env_bind env x v) vs ps) (by simp [Question.IsExt])
        (params_have_types_of hTW h.2)
    exact hTW.answer_of_step (q := .params_have_types P env (v :: vs) (.Param x T :: ps))
      fun qa hqa => by simp only [Oracle.rhsWith, hqa.2 _ _ h1, hqa.2 _ _ h2, Bool.and_self]
  | _, [], .Param _ _ :: _, h | _, _ :: _, [], h => by simp [ParamsTyped] at h

theorem lookup_bindArgs_not {z : Id} : ∀ {ps : List Param} {vs : List Value} {E : List Binding},
    z ∉ param_ids ps → lookup_var (bindArgs ps vs E) z = lookup_var E z
  | [], _, _, _ => by simp [bindArgs]
  | .Param _ _ :: _, [], _, _ => by simp [bindArgs]
  | .Param x T :: ps, v :: vs, E, h => by
    simp only [param_ids, List.mem_cons, not_or] at h
    rw [bindArgs, lookup_bindArgs_not h.2, lookup_var]
    simp [h.1]

theorem lookup_append_ok {z : Id} {w : Value} {E : List Binding} : ∀ {bs : List Binding},
    lookup_var bs z = .Ok w → lookup_var (append_env bs E) z = .Ok w
  | [], h => by simp [lookup_var] at h
  | .Binding _ _ :: _, h => by
    rw [append_env]
    rw [lookup_var] at h ⊢
    split <;> simp_all [lookup_append_ok]

/-- Parameters of different names are bound to the same values one after the other and at once. -/
theorem lookup_bindArgs : ∀ {ps : List Param} {vs : List Value} {bs E : List Binding} {z : Id},
    (param_ids ps).Nodup → bind_all (param_ids ps) vs = .Ok bs →
      lookup_var (append_env bs E) z = lookup_var (bindArgs ps vs E) z
  | [], [], _, _, _, _, h => by simp [bind_all, param_ids] at h; subst h; simp [append_env, bindArgs]
  | [], _ :: _, _, _, _, _, h => by simp [bind_all, param_ids] at h
  | .Param _ _ :: _, [], _, _, _, _, h => by simp [bind_all, param_ids] at h
  | .Param x T :: ps, v :: vs, bs, E, z, hn, h => by
    simp only [param_ids, List.nodup_cons] at hn
    simp only [param_ids, bind_all] at h
    split at h
    · next bs0 hb0 =>
      cases h
      rw [append_env, bindArgs, lookup_var]
      split
      · next hz =>
        subst hz
        rw [lookup_bindArgs_not hn.1, lookup_var]
        simp
      · next hz =>
        rw [lookup_bindArgs (E := E) hn.2 hb0]
        by_cases hm : z ∈ param_ids ps
        · rw [← lookup_bindArgs (E := E) hn.2 hb0, ← lookup_bindArgs (E := .Binding x v :: E) hn.2 hb0]
          obtain ⟨w, hw⟩ := bind_all_mem hb0 hm
          rw [lookup_append_ok hw, lookup_append_ok hw]
        · rw [lookup_bindArgs_not hm, lookup_bindArgs_not hm, lookup_var]
          simp [hz]
    · cases h
    · cases h

/-- The parameters of a type of function values, without names where the type of its result doesn't
depend on them, its result, and whether it does. -/
def fnParts : Ty → Option (List Param × Ty × Bool)
  | .FunctionType Ts U =>
    if Ts.all fun T => !(fvT T).contains "" then some (Ts.map (.Param ""), U, false) else none
  | .PiType ps U => if decide (param_ids ps).Nodup then some (ps, U, true) else none
  | _ => none

/-- The value of an application of a function value of a type of function values to arguments of the
types of its parameters is of the type of its result, where the parameters of a dependent type are
bound to the arguments. -/
theorem has_type_result {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    {tenv : List TypeBinding} {bs : List Binding} {T : Ty} {ps : List Param} {U : Ty} {dep : Bool}
    (hT : fnParts T = some (ps, U, dep)) {f : Value}
    (hf : O.has_type P (.Env tenv bs) f T = true) {vs : List Value}
    (hvs : ParamsTyped O P (.Env tenv bs) vs ps) {n : Int} {r : Value}
    (ha : apply O P true n f vs = .Ok r) :
    O.has_type P (.Env tenv (if dep then bindArgs ps vs bs else bs)) r U = true := by
  have hqa : O.ConsistentC O.answer := hTW.consistentC
  rw [← apply_with_answer'] at ha
  cases T <;> simp only [fnParts, reduceCtorEq] at hT
  · next Ts W =>
    split at hT
    swap
    · cases hT
    next hn =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hT
    obtain ⟨rfl, rfl, rfl⟩ := hT
    simp only [List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
      at hn
    (rw [(hTW.so hO).has_type] at hf <;> try twf)
    cases f with
    | ClosureV qs b e =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
      obtain ⟨⟨-, hf⟩, -⟩ := hf
      exact (fht_with hO hTW hf hqa ha).2
        ((have_types_iff hO hTW).mpr (forall₂_of_params hO hTW hn (fun _ _ => rfl) hvs))
    | _ => simp at hf
  · next qs W =>
    split at hT
    swap
    · cases hT
    next hn =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hT
    obtain ⟨rfl, rfl, rfl⟩ := hT
    simp only [decide_eq_true_eq] at hn
    (rw [(hTW.so hO).has_type] at hf <;> try twf)
    cases f with
    | ClosureV ps' b e =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
      obtain ⟨⟨-, hf⟩, -⟩ := hf
      have hp := params_have_types_of hTW hvs
      obtain ⟨bs1, hbs⟩ := Inox.Simplified.bind_of_length (param_ids qs) vs (by
        rw [Inox.Simplified.param_ids_length]; exact Inox.Typing.params_have_types_length hO _ _ hp)
      have hr := (pht_with hO hTW hf hqa hbs ha).2 hp
      exact (has_type_agree hTW fun z _ => (lookup_bindArgs hn hbs).symm).trans hr
    | _ => simp at hf

end Inox.TypedTerms
