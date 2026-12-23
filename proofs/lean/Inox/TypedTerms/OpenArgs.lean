/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.TypedTerms.Witness
import Inox.Joined.OpenTyping

/-!
# Applications to arguments whose typing isn't refuted

A function value whose typing at a type of function values isn't determined to fail needn't be of the
type: whether it is may be undetermined, where functions may be partial. The clauses of the query say
no more of such an argument (`WitOk`): the constant of the certificate is true, or the typing isn't
determined to fail.

That is enough for the result of an application: the definition of the typing of the applied function
value holds with the answers that say `true` wherever determination doesn't say `false`, so the result
is of its type (`has_type_result_open`).

- `openAlts` gives the conditions under which terms may not hold such arguments, as `argAlts` does
  for typed ones.
-/

namespace Inox.TypedTerms

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Semantics Inox.Lowered Inox.Joined

/-- Whether `v` is of the type `T` isn't determined to be false. -/
def Unrefuted (O : Oracle) (P : Program) (env : Env) (v : Value) (T : Ty) : Prop :=
  ¬O.DetC QEquiv.SQ (.has_type P env v T) false

/-- The typings of the values `vs` at the types of the parameters `ps`, each where those before it are
bound, aren't determined to fail. -/
def ParamsOpen (O : Oracle) (P : Program) : Env → List Value → List Param → Prop
  | _, [], [] => True
  | env, v :: vs, .Param x t :: ps => Unrefuted O P env v t ∧ ParamsOpen O P (env_bind env x v) vs ps
  | _, _, _ => False

section Semantics
variable {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {P : Program}

include hTW

theorem unrefuted_of_typed {env : Env} {v : Value} {T : Ty} (h : O.has_type P env v T = true) :
    Unrefuted O P env v T :=
  hTW.not_false (q := .has_type P env v T) h

theorem unrefuted_agree {tys : List TypeBinding} {v1 v2 : List Binding} {v : Value} {T : Ty}
    (h : ∀ z ∈ fvT T, lookup_var v1 z = lookup_var v2 z) (hv : Unrefuted O P (.Env tys v1) v T) :
    Unrefuted O P (.Env tys v2) v T := fun hd =>
  hv (hd.inv hTW.rhs_sq (QEquiv.sq_equivalence.symm
    (Inox.Local.sq_has_type_agree fun z hz => h z (fvT_sound T hz))))

theorem unrefuted_sameClosed {tenv : List TypeBinding} {T T' : Ty} (h : sameClosed tenv T T' = true)
    (bs bs' : List Binding) {v : Value} (hv : Unrefuted O P (.Env [] bs') v T') :
    Unrefuted O P (.Env tenv bs) v T := fun hd =>
  hv (hd.inv hTW.rhs_sq (sq_sameClosed h bs bs' v))

theorem params_unrefuted : ∀ {env : Env} {vs : List Value} {ps : List Param},
    ParamsOpen O P env vs ps → ¬O.DetC QEquiv.SQ (.params_have_types P env vs ps) false
  | env, [], [], _ => fun hd => by
    have := hd.rhs hTW.consistentC
    simp [Oracle.rhsWith] at this
  | _, _ :: _, .Param _ _ :: _, ⟨h1, h2⟩ => fun hd =>
    (hTW.params_cons_false_inv hd).elim h1 (params_unrefuted h2)
  | _, [], _ :: _, h => h.elim
  | _, _ :: _, [], h => h.elim

theorem have_types_unrefuted {env : Env} : ∀ {vs : List Value} {Ts : List Ty},
    List.Forall₂ (fun v T => Unrefuted O P env v T) vs Ts →
      ¬O.DetC QEquiv.SQ (.have_types P env vs Ts) false
  | [], [], _ => fun hd => by
    have := hd.rhs hTW.consistentC
    simp [Oracle.rhsWith] at this
  | _ :: _, _ :: _, .cons h1 h2 => fun hd => by
    have := hd.rhs hTW.consistentC_notFalse
    have h2 := have_types_unrefuted h2
    unfold Unrefuted at h1
    simp [Oracle.rhsWith, h1, h2] at this

theorem forall₂_of_open {tenv : List TypeBinding} : ∀ {Ts : List Ty} {bs bs' : List Binding}
    {vs : List Value}, (∀ T ∈ Ts, "" ∉ fvT T) →
    (∀ z, z ≠ "" → lookup_var bs z = lookup_var bs' z) →
    ParamsOpen O P (.Env tenv bs) vs (Ts.map (.Param "")) →
    List.Forall₂ (fun v t => Unrefuted O P (.Env tenv bs') v t) vs Ts
  | [], _, _, [], _, _, _ => .nil
  | [], _, _, _ :: _, _, _, h => h.elim
  | _ :: _, _, _, [], _, _, h => h.elim
  | T :: Ts, bs, bs', v :: vs, hn, ha, h => by
    have hT := hn T List.mem_cons_self
    refine .cons (unrefuted_agree hTW (fun z hz => ha z fun e => hT (e ▸ hz)) h.1)
      (forall₂_of_open (fun T h => hn T (List.mem_cons_of_mem _ h)) (fun z hz => ?_) h.2)
    rw [lookup_var]
    simp [hz, ha z hz]

include hO in
/-- The value of an application of a function value of a type of function values, to arguments whose
typings at the types of its parameters aren't determined to fail, is of the type of its result
(`fn_result`, `pi_result`). -/
theorem has_type_result_open {tenv : List TypeBinding} {bs : List Binding} {T : Ty} {ps : List Param}
    {U : Ty} {dep : Bool} (hT : fnParts T = some (ps, U, dep)) {f : Value}
    (hf : O.has_type P (.Env tenv bs) f T = true) {vs : List Value}
    (hvs : ParamsOpen O P (.Env tenv bs) vs ps) {n : Int} {r : Value}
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
      simp only [Bool.false_eq_true, ite_false]
      refine fn_result hTW hqa hf ha ?_
      simpa only [openAns, decide_eq_true_eq] using
        have_types_unrefuted hTW (forall₂_of_open hTW hn (fun _ _ => rfl) hvs)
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
      have hp := params_unrefuted hTW hvs
      obtain ⟨bs1, hbs⟩ := Inox.Simplified.bind_of_length (param_ids qs) vs (by
        rw [Inox.Simplified.param_ids_length]
        exact hTW.length_of_open (P := P) (env := .Env tenv bs) fun ⟨β, hβ⟩ => by
          cases β with
          | false => exact absurd hβ hp
          | true => exact hTW.detC (.params_have_types P (.Env tenv bs) vs qs) true hβ)
      have hr := pi_result hTW hqa hf hbs ha (by
        simpa only [openAns, decide_eq_true_eq] using hp)
      exact (has_type_agree hTW fun z _ => (lookup_bindArgs hn hbs).symm).trans hr
    | _ => simp at hf

end Semantics

/-! ## The arguments in the query -/

/-- The names `xs` have the same values in the contexts `ctx` and `ctx'`, by variables that `same`
accepts. -/
def ctxAgree (same : CVar → CVar → Bool) (xs : List Id) (ctx ctx' : List CVar) : Bool :=
  xs.all fun x => match ctx.find? fun u => decide (x = u.x), ctx'.find? fun u => decide (x = u.x) with
    | some u, some u' => same u u'
    | _, _ => false

/-- The condition under which the term `u` may not hold a function value whose typing at the type `T`
isn't refuted, where its variables have the values of the terms of `ctx`: that the certificate names
arguments where it isn't of the type; with the kind of the function value and its type, the erasure of
`T`. -/
def openWays (same : CVar → CVar → Bool) (wits : List ArgWit) (tenv : List TypeBinding)
    (ctx : List CVar) (u : SmtTerm) (T A : Ty) : List (List SmtTerm × LK × Ty) :=
  (wits.filterMap fun w =>
    if w.t.z = u ∧ (tyBeq w.t.A A && (sameClosed tenv T w.T ||
          (tenv.isEmpty && tyBeq T w.T && ctxAgree same (fvT T) ctx w.ctx)) &&
        sameClosed tenv (erase w.T) (erase w.T)) = true then
      some ([w.con], w.t.k, erase w.T) else none).take 1

/-- `alts`, each with the conditions `G` too. -/
def underAll (G : List SmtTerm) (alts : List (List SmtTerm × List CVar)) :
    List (List SmtTerm × List CVar) :=
  alts.map fun p => (G ++ p.1, p.2)

/-- The conditions under which the terms `us` may not hold values whose typings at the types of the
parameters `ps` aren't refuted, as `argAlts` gives those of typed ones, where one of them needs
`openWays` (`o`). The context binds a parameter of the latter to its term at the erasure of its
type. -/
def openAlts (c : BuildSig) (tot : Bool) (kindTo : KindTo) (same : CVar → CVar → Bool) (known : List TRef) (wits : List ArgWit)
    (tenv : List TypeBinding) :
    Bool → List CVar → List Param → List Ty → List LK → List SmtTerm → List (List SmtTerm × List CVar)
  | o, ctx, [], [], [], [] => if o then [([], ctx)] else []
  | o, ctx, .Param x T :: ps, A :: As, k :: ks, u :: us =>
    ((openWays same wits tenv ctx u T A).flatMap (fun (G, k0, T0) =>
      if kindTo tenv T0 k0 k then
        underAll G
          (openAlts c tot kindTo same known wits tenv true (⟨x, k0, T0, A, u⟩ :: ctx) ps As ks us)
      else []) ++
    (argWays c tot known tenv ctx u k T A).flatMap (fun (G, k0) =>
      if kindTo tenv T k0 k then
        underAll G (openAlts c tot kindTo same known wits tenv o (⟨x, k0, T, A, u⟩ :: ctx) ps As ks us)
      else [])).take altCap
  | _, _, _, _, _, _ => []

/-- What `same` says of two variables of contexts: they have the same value. -/
def SameOk [FunTyping] [FunCodes] (D : List Data) (O : Oracle) (Ps : Program) (K : CMap) (C : Codes)
    (CT : DCodes) (M : SmtModel) (same : CVar → CVar → Bool) : Prop :=
  ∀ u u', same u u' = true → ∀ E E' v w v' w',
    HoldsAt D O Ps K C CT M (.Env [] E) u.t u.k u.T u.A v w →
      HoldsAt D O Ps K C CT M (.Env [] E') u'.t u'.k u'.T u'.A v' w' → v = v'

section Sound
variable [FunTyping] [FunCodes]

/-- The variable of a context has the value that its term holds. -/
theorem ctx_find {D : List Data} {P : Program} {K : CMap} {C : Codes} {CT : DCodes}
    {M : SmtModel} {tenv : List TypeBinding} {y : Id} {u : CVar} : ∀ {ctx : List CVar} {bs : List Binding},
    CtxOk D O P K C CT M tenv ctx bs → ctx.find? (fun u => decide (y = u.x)) = some u →
      ∃ bs0 v w, lookup_var bs y = .Ok v ∧ HoldsAt D O P K C CT M (.Env tenv bs0) u.t u.k u.T u.A v w
  | [], _, _, h => by cases h
  | _ :: _, [], hc, _ => by simp [CtxOk] at hc
  | c :: ctx, .Binding x v :: bs, ⟨hx, ⟨w, hw⟩, hc⟩, h => by
    subst hx
    rw [lookup_var]
    by_cases hy : y = c.x
    · subst hy
      simp only [List.find?_cons, decide_true, Option.some.injEq] at h
      subst h
      exact ⟨bs, v, w, by simp, hw⟩
    · simp only [List.find?_cons, hy, decide_false] at h
      obtain ⟨bs0, v', w', h1, h2⟩ := ctx_find hc h
      exact ⟨bs0, v', w', by simp [hy, h1], h2⟩

theorem ctxAgree_ok {D : List Data} {O : Oracle} {P : Program} {K : CMap} {C : Codes} {CT : DCodes}
    {M : SmtModel} {same : CVar → CVar → Bool} (hs : SameOk D O P K C CT M same) {xs : List Id}
    {ctx ctx' : List CVar} (h : ctxAgree same xs ctx ctx' = true) {bs bs' : List Binding}
    (hc : CtxOk D O P K C CT M [] ctx bs) (hc' : CtxOk D O P K C CT M [] ctx' bs') :
    ∀ x ∈ xs, lookup_var bs x = lookup_var bs' x := by
  intro x hx
  have h := List.all_eq_true.mp h x hx
  split at h
  · next u u' hu hu' =>
    obtain ⟨E, v, w, h1, h2⟩ := ctx_find hc hu
    obtain ⟨E', v', w', h3, h4⟩ := ctx_find hc' hu'
    rw [h1, h3, hs u u' h _ _ _ _ _ _ h2 h4]
  · cases h

variable {c : BuildSig} {O : Oracle} (hO : O.Sound) {is : List Interpretation}
  {fe : FunctionEquality} {ft : FunctionTypes}
  (hTW : O.TypingWF (.Program c.funs c.ctors c.sorts is fe ft)) {C : Codes} {CT : DCodes} {M : SmtModel}
  {N : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}

include hTW in
theorem openWays_ok {same : CVar → CVar → Bool}
    (hs : SameOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M same)
    {wits : List ArgWit}
    (hw : ∀ w ∈ wits, WitOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M w)
    {tenv : List TypeBinding} {ctx : List CVar} {bs : List Binding}
    (hc : CtxOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M tenv ctx bs)
    {u : SmtTerm} {T A : Ty} {G : List SmtTerm} {k0 : LK} {T0 : Ty}
    (hG : (G, k0, T0) ∈ openWays same wits tenv ctx u T A) :
    (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨
      ∃ v w, HoldsAt c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M
        (.Env tenv bs) u k0 T0 A v w ∧
        Unrefuted O (.Program c.funs c.ctors c.sorts is fe ft) (.Env tenv bs) v T := by
  obtain ⟨w, hwm, h⟩ := List.mem_filterMap.mp (List.mem_of_mem_take hG)
  split at h
  swap
  · cases h
  next hcond =>
  cases h
  obtain ⟨hz, hcond⟩ := hcond
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff] at hcond
  obtain ⟨⟨hA, hT⟩, hE⟩ := hcond
  obtain ⟨E, f, f', hctx, ⟨he, hA', ⟨ht, hr1⟩, hr2⟩, ⟨-, hd⟩ | ⟨hd, -⟩⟩ := hw w hwm
  · refine .inr ⟨f, f', ⟨hz ▸ he, tyBeq_eq _ _ hA ▸ hA', ⟨?_, hr1⟩, hr2⟩, ?_⟩
    · exact (has_type_sameClosed hTW hE bs E f).trans ht
    · rcases hT with hT | ⟨⟨rfl, hT⟩, hag⟩
      · exact unrefuted_sameClosed hTW hT bs E hd
      · have hT := tyBeq_eq _ _ hT
        rw [hT] at hag ⊢
        exact unrefuted_agree hTW (fun z hz => (ctxAgree_ok hs hag hc hctx z hz).symm) hd
  · exact .inl ⟨_, List.mem_singleton_self _, hd⟩

include hO hTW

/-- One of the conditions of `openAlts` holds, or the terms hold values whose typings at the types of
the parameters aren't refuted, to which the context binds these. -/
theorem openAlts_ok
    (hfk : fkOk false (.Program c.funs c.ctors c.sorts is fe ft) c.fk = true)
    (hpr : PredEvalOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.pr)
    (hbl : BoolsOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.bools)
    (hap : AppsOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.apps) {tot : Bool}
    (htot : tot = true → ft = .TotalFunctions ∧
      HoldsEval O (.Program c.funs c.ctors c.sorts is fe ft))
    (hb : ∀ n, RecOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M (build c n))
    {kindTo : KindTo}
    (hkt : KindToOk O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT N Cd kindTo) {known : List TRef}
    (hk : ∀ r ∈ known, RefHold c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M r)
    {same : CVar → CVar → Bool}
    (hs : SameOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M same)
    {wits : List ArgWit}
    (hwit : ∀ w ∈ wits, WitOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M w)
    {tenv : List TypeBinding} :
    ∀ {ps : List Param} {As : List Ty} {ks : List LK} {us : List SmtTerm} {o : Bool} {ctx : List CVar}
      {bs : List Binding} {ws0 : List Value} {G : List SmtTerm} {ctx' : List CVar},
      CtxOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M tenv ctx bs →
      List.Forall₂ (HasV c.data) ws0 As →
      us.map (__smtx_model_eval M) = ws0.map (trV c.data) →
      (G, ctx') ∈ openAlts c tot kindTo same known wits tenv o ctx ps As ks us →
      (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨
        ∃ vs ws, ParamsOpen O (.Program c.funs c.ctors c.sorts is fe ft) (.Env tenv bs) vs ps ∧
          List.Forall₂ (HasV c.data) ws As ∧
          us.map (__smtx_model_eval M) = ws.map (trV c.data) ∧
          Has N Cd (.tuple ks) (.TupleV vs) ∧ VKs c.names C ks vs ws CT ∧
          CtxOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M tenv ctx' (bindArgs ps vs bs)
  | [], [], [], [], o, ctx, bs, _, G, ctx', hc, hw, _, hG => by
    cases o <;> simp only [openAlts, Bool.false_eq_true, ite_false, ite_true, List.not_mem_nil,
      List.mem_singleton, Prod.mk.injEq] at hG
    obtain ⟨rfl, rfl⟩ := hG
    exact .inr ⟨[], [], trivial, .nil, rfl, .tupleNil, trivial, hc⟩
  | .Param x T :: ps, A :: As, k :: ks, u :: us, o, ctx, bs, w0 :: ws0, G, ctx', hc, .cons hw hws, he, hG => by
    simp only [List.map_cons, List.cons.injEq] at he
    -- one argument, at the type `T0` where the context binds it, and the others
    have key : ∀ {o' : Bool} {G1 G2 : List SmtTerm} {k0 : LK} {T0 : Ty} {ctx2 : List CVar},
        ((∃ g ∈ G1, __smtx_model_eval M g = .Boolean true) ∨
          ∃ v w, HoldsAt c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M
            (.Env tenv bs) u k0 T0 A v w ∧
            Unrefuted O (.Program c.funs c.ctors c.sorts is fe ft) (.Env tenv bs) v T) →
        kindTo tenv T0 k0 k = true →
        (G2, ctx2) ∈ openAlts c tot kindTo same known wits tenv o' (⟨x, k0, T0, A, u⟩ :: ctx) ps As ks us →
        (∃ g ∈ G1 ++ G2, __smtx_model_eval M g = .Boolean true) ∨
        ∃ vs ws, ParamsOpen O (.Program c.funs c.ctors c.sorts is fe ft) (.Env tenv bs) vs (.Param x T :: ps) ∧
          List.Forall₂ (HasV c.data) ws (A :: As) ∧
          (u :: us).map (__smtx_model_eval M) = ws.map (trV c.data) ∧
          Has N Cd (.tuple (k :: ks)) (.TupleV vs) ∧ VKs c.names C (k :: ks) vs ws CT ∧
          CtxOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M tenv ctx2
            (bindArgs (.Param x T :: ps) vs bs) := by
      intro o' G1 G2 k0 T0 ctx2 h1 hkk hG2
      rcases h1 with ⟨g, hg, h⟩ | ⟨v, w, hv, hopen⟩
      · exact .inl ⟨g, List.mem_append_left _ hg, h⟩
      rcases openAlts_ok hfk hpr hbl hap htot hb hkt hk hs hwit (ctx := ⟨x, k0, T0, A, u⟩ :: ctx)
        (bs := .Binding x v :: bs) ⟨rfl, ⟨w, hv⟩, hc⟩ hws he.2 hG2 with
        ⟨g, hg, h⟩ | ⟨vs, ws, h1, h2, h3, h4, h5, h6⟩
      · exact .inl ⟨g, List.mem_append_right _ hg, h⟩
      obtain ⟨hh, hvk⟩ := hkt _ _ _ _ hkk bs v w hv.2.2.1.1 hv.2.2.2
      refine .inr ⟨v :: vs, w :: ws, ⟨hopen, h1⟩, .cons hv.2.1 h2, ?_, .tupleCons hh h4,
        ⟨hvk, h5⟩, h6⟩
      simp only [List.map_cons, hv.1, h3]
    simp only [openAlts] at hG
    rcases List.mem_append.mp (List.mem_of_mem_take hG) with hG | hG
    · obtain ⟨⟨G1, k0, T0⟩, hG1, hG⟩ := List.mem_flatMap.mp hG
      simp only at hG
      split at hG
      swap
      · cases hG
      next hkk =>
      obtain ⟨⟨G2, ctx2⟩, hG2, h⟩ := List.mem_map.mp hG
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact key (openWays_ok hTW hs hwit hc hG1) hkk hG2
    · obtain ⟨⟨G1, k0⟩, hG1, hG⟩ := List.mem_flatMap.mp hG
      simp only at hG
      split at hG
      swap
      · cases hG
      next hkk =>
      obtain ⟨⟨G2, ctx2⟩, hG2, h⟩ := List.mem_map.mp hG
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine key ?_ hkk hG2
      rcases argWays_ok hO hTW hfk hpr hbl hap htot hb hk hc ⟨w0, hw, he.1⟩ hG1 with h | ⟨v, w, hv⟩
      · exact .inl h
      · exact .inr ⟨v, w, hv, unrefuted_of_typed hTW hv.2.2.1.1⟩

end Sound

end Inox.TypedTerms
