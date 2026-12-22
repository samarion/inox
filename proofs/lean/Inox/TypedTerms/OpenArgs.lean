/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.TypedTerms.Witness

/-!
# Applications to arguments whose typing isn't refuted

A function value whose typing at a type of function values isn't determined to fail needn't be of the
type: whether it is may be undetermined, where functions may be partial. The clauses of the query say
no more of such an argument (`WitOk`): the constant of the certificate is true, or the typing isn't
determined to fail.

That is enough for the result of an application. Answers that say `true` wherever determination
doesn't say `false` agree with determination, and the definition of the typing of the applied function
value holds with any such answers. So where the typings of the arguments aren't refuted, that of the
result isn't (`result_open`); and where the type of the result is one whose typings are determined, as
are the refinements of integers and Booleans with predicates of the fragment, the result is of it.

- `openAlts` gives the conditions under which terms may not hold such arguments, as `argAlts` does
  for typed ones.
-/

namespace Inox.TypedTerms

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Semantics Inox.Lowered Inox.Joined

/-- Whether `v` is of the type `T` isn't determined to be false. -/
def Unrefuted (O : Oracle) (P : Program) (env : Env) (v : Value) (T : Ty) : Prop :=
  ¬O.DetC QEquiv.SQ (.has_type P env v T) false

open Classical in
/-- Answers `true` wherever determination doesn't say `false`, other than to the questions of
assumptions, which evaluation reads: those of the oracle. -/
noncomputable def openAnswer (O : Oracle) (q : Question) : Bool :=
  if q.IsAsm then O.answer q else decide ¬O.DetC QEquiv.SQ q false

theorem openAnswer_true {O : Oracle} {q : Question}
    (h : ¬q.IsAsm := by simp [Question.IsAsm]) :
    openAnswer O q = true ↔ ¬O.DetC QEquiv.SQ q false := by
  simp [openAnswer, h]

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

/-- These answers agree with determination. -/
theorem consistentC_open : O.ConsistentC (openAnswer O) := by
  have h1 := hTW.consistentC
  have h2 := hTW.consistentC_notFalse
  unfold openAnswer
  refine ⟨fun r r' h => ?_, fun r γ h => ?_⟩
  · have ha := sq_isAsm h
    by_cases hr : r.IsAsm
    · simp only [hr, ha.mp hr, ite_true]; exact h1.1 r r' h
    · simp only [hr, mt ha.mpr hr, ite_false]; exact h2.1 r r' h
  · simp only
    split
    · exact h1.2 r γ h
    · exact h2.2 r γ h

include hO in
/-- The typing of the value of an application of a function value of a type of function values, to
arguments whose typings at the types of its parameters aren't determined to fail, isn't determined to
fail. -/
theorem result_open {tenv : List TypeBinding} {bs : List Binding} {T : Ty} {ps : List Param} {U : Ty}
    {dep : Bool} (hT : fnParts T = some (ps, U, dep)) {f : Value}
    (hf : O.has_type P (.Env tenv bs) f T = true) {vs : List Value}
    (hvs : ParamsOpen O P (.Env tenv bs) vs ps) {n : Int} {r : Value}
    (ha : apply O P true n f vs = .Ok r) :
    Unrefuted O P (.Env tenv (if dep then bindArgs ps vs bs else bs)) r U := by
  have hqa := consistentC_open hTW
  -- the application has the same value with these answers
  have ha' : apply_with O (openAnswer O) P true n f vs = .Ok r := by
    rw [apply_with_congr' (qa' := O.answer) (fun _ =>
      ⟨fun P e p => by simp [openAnswer, Question.IsAsm],
        fun P e p => by simp [openAnswer, Question.IsAsm]⟩),
      apply_with_answer']
    exact ha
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
      have hr := (hTW.det hO (q := .function_has_type P (.Env tenv bs) (.ClosureV qs b e) Ts W)
        hf).rhs hqa
      simp only [Oracle.rhsWith, decide_eq_true_eq] at hr
      have := hr vs n r
      have hp := (openAnswer_true (by simp [Question.IsAsm])).mpr
        (have_types_unrefuted hTW (forall₂_of_open hTW hn (fun _ _ => rfl) hvs))
      simp only [ha', decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, hp] at this
      exact (openAnswer_true (by simp [Question.IsAsm])).mp this.2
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
      have hl : vs.length = qs.length := by
        clear hf ha ha' hn
        generalize Env.Env tenv bs = E at hvs
        induction qs generalizing vs E with
        | nil => cases vs <;> simp_all [ParamsOpen]
        | cons q qs ih =>
          cases q
          cases vs with
          | nil => exact hvs.elim
          | cons v vs => simpa using ih _ hvs.2
      obtain ⟨bs1, hbs⟩ := Inox.Simplified.bind_of_length (param_ids qs) vs (by
        rw [Inox.Simplified.param_ids_length]; exact hl)
      have hr := (hTW.det hO (q := .pi_has_type P (.Env tenv bs) (.ClosureV ps' b e) qs W)
        hf).rhs hqa
      simp only [Oracle.rhsWith, decide_eq_true_eq] at hr
      have := hr vs n r bs1
      have hp := (openAnswer_true (by simp [Question.IsAsm])).mpr (params_unrefuted hTW hvs)
      simp only [ha', hbs, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
        Bool.and_eq_true, hp] at this
      exact unrefuted_agree hTW (fun z _ => lookup_bindArgs hn hbs)
        ((openAnswer_true (by simp [Question.IsAsm])).mp this.2)
    | _ => simp at hf

/-- A type whose typings are determined has the values whose typing isn't refuted. -/
theorem typed_of_unrefuted {env : Env} {v : Value} {T : Ty} (hw : O.WFC (.has_type P env v T))
    (h : Unrefuted O P env v T) : O.has_type P env v T = true := by
  obtain ⟨β, hβ⟩ := hw
  cases β with
  | false => exact absurd hβ h
  | true => exact hTW.detC (.has_type P env v T) true hβ

end Semantics

/-! ## The arguments in the query -/

/-- The condition under which the term `u` may not hold a function value whose typing at the type `T`
isn't refuted: that the certificate names arguments where it isn't of the type; with the kind of the
function value and its type, the erasure of `T`. -/
def openWays (wits : List ArgWit) (tenv : List TypeBinding) (u : SmtTerm) (T A : Ty) :
    List (List SmtTerm × LK × Ty) :=
  (wits.filterMap fun w =>
    if w.t.z = u ∧ (tyBeq w.t.A A && sameClosed tenv T w.T &&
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
def openAlts (c : BuildSig) (tot : Bool) (kindTo : KindTo) (known : List TRef) (wits : List ArgWit)
    (tenv : List TypeBinding) :
    Bool → List CVar → List Param → List Ty → List LK → List SmtTerm → List (List SmtTerm × List CVar)
  | o, ctx, [], [], [], [] => if o then [([], ctx)] else []
  | o, ctx, .Param x T :: ps, A :: As, k :: ks, u :: us =>
    ((openWays wits tenv u T A).flatMap (fun (G, k0, T0) =>
      if kindTo tenv T0 k0 k then
        underAll G
          (openAlts c tot kindTo known wits tenv true (⟨x, k0, T0, A, u⟩ :: ctx) ps As ks us)
      else []) ++
    (argWays c tot known tenv ctx u T A).flatMap (fun (G, k0) =>
      if kindTo tenv T k0 k then
        underAll G (openAlts c tot kindTo known wits tenv o (⟨x, k0, T, A, u⟩ :: ctx) ps As ks us)
      else [])).take altCap
  | _, _, _, _, _, _ => []

section Sound
variable [FunTyping] [FunCodes]
variable {c : BuildSig} {O : Oracle} (hO : O.Sound) {is : List Interpretation}
  {fe : FunctionEquality} {ft : FunctionTypes}
  (hTW : O.TypingWF (.Program c.funs c.ctors c.sorts is fe ft)) {C : Codes} {CT : DCodes} {M : SmtModel}
  {N : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}

include hTW in
theorem openWays_ok {wits : List ArgWit}
    (hw : ∀ w ∈ wits, WitOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M w)
    {tenv : List TypeBinding} {bs : List Binding} {u : SmtTerm} {T A : Ty} {G : List SmtTerm}
    {k0 : LK} {T0 : Ty} (hG : (G, k0, T0) ∈ openWays wits tenv u T A) :
    (∃ g ∈ G, __smtx_model_eval M g = .Boolean true) ∨
      ∃ v w, HoldsAt c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M
        (.Env tenv bs) u k0 T0 A v w ∧
        Unrefuted O (.Program c.funs c.ctors c.sorts is fe ft) (.Env tenv bs) v T := by
  obtain ⟨w, hwm, h⟩ := List.mem_filterMap.mp (List.mem_of_mem_take hG)
  split at h
  swap
  · cases h
  next hc =>
  cases h
  obtain ⟨hz, hc⟩ := hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨hA, hT⟩, hE⟩ := hc
  obtain ⟨f, f', ⟨he, hA', ⟨ht, hr1⟩, hr2⟩, ⟨-, hd⟩ | ⟨hd, -⟩⟩ := hw w hwm
  · refine .inr ⟨f, f', ⟨hz ▸ he, tyBeq_eq _ _ hA ▸ hA', ⟨?_, hr1⟩, hr2⟩, ?_⟩
    · exact (has_type_sameClosed hTW hE bs [] f).trans ht
    · exact unrefuted_sameClosed hTW hT bs [] hd
  · exact .inl ⟨_, List.mem_singleton_self _, hd⟩

include hO hTW

/-- One of the conditions of `openAlts` holds, or the terms hold values whose typings at the types of
the parameters aren't refuted, to which the context binds these. -/
theorem openAlts_ok
    (hfk : fkOk false (.Program c.funs c.ctors c.sorts is fe ft) c.fk = true)
    (hpr : PredEvalOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M c.pr) {tot : Bool}
    (htot : tot = true → ft = .TotalFunctions ∧
      HoldsEval O (.Program c.funs c.ctors c.sorts is fe ft))
    (hb : ∀ n, RecOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M (build c n))
    {kindTo : KindTo}
    (hkt : KindToOk O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT N Cd kindTo) {known : List TRef}
    (hk : ∀ r ∈ known, RefHold c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M r)
    {wits : List ArgWit}
    (hwit : ∀ w ∈ wits, WitOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M w)
    {tenv : List TypeBinding} :
    ∀ {ps : List Param} {As : List Ty} {ks : List LK} {us : List SmtTerm} {o : Bool} {ctx : List CVar}
      {bs : List Binding} {ws0 : List Value} {G : List SmtTerm} {ctx' : List CVar},
      CtxOk c.data O (.Program c.funs c.ctors c.sorts is fe ft) c.names C CT M tenv ctx bs →
      List.Forall₂ (HasV c.data) ws0 As →
      us.map (__smtx_model_eval M) = ws0.map (trV c.data) →
      (G, ctx') ∈ openAlts c tot kindTo known wits tenv o ctx ps As ks us →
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
        (G2, ctx2) ∈ openAlts c tot kindTo known wits tenv o' (⟨x, k0, T0, A, u⟩ :: ctx) ps As ks us →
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
      rcases openAlts_ok hfk hpr htot hb hkt hk hwit (ctx := ⟨x, k0, T0, A, u⟩ :: ctx)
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
      exact key (openWays_ok hTW hwit hG1) hkk hG2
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
      rcases argWays_ok hO hTW hfk hpr htot hb hk hc ⟨w0, hw, he.1⟩ hG1 with h | ⟨v, w, hv⟩
      · exact .inl h
      · exact .inr ⟨v, w, hv, unrefuted_of_typed hTW hv.2.2.1.1⟩

end Sound

end Inox.TypedTerms
