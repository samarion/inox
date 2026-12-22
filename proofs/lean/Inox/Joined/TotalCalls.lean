/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.AppResults
import Inox.Joined.DiffInput

/-!
# The applications of function values have values under total functions

Where the functions of the input are total, a function value of a type of function values has a value
at arguments of the types of its parameters, refinements included (`has_of_parts`). Where a term of
the query holds such a function value and other terms hold such arguments, the call of the query that
applies one to the others has a value (`called_of_total`). The calls of the uninterpreted functions of
the input are such applications, of the codes of their interpretations.

`totalApps` gives these calls among some candidates, each unless one of the conditions holds under
which its arguments may not be of the types of the parameters.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Eo SmtEval Smtm Inox.Fresh Inox.Extend
open Inox.TypedTerms

/-- A function value of a type of function values, dependent or not, in a program whose functions are
total, has a value at arguments of the types of its parameters. -/
theorem has_of_parts {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    (htot : ∃ fs cs ss is eq, P = .Program fs cs ss is eq .TotalFunctions)
    {tenv : List TypeBinding} {bs : List Binding} {T : Ty} {ps : List Param} {U : Ty} {dep : Bool}
    (hT : fnParts T = some (ps, U, dep)) {f : Value}
    (hf : O.has_type P (.Env tenv bs) f T = true) {vs : List Value}
    (hvs : ParamsTyped O P (.Env tenv bs) vs ps) :
    ∃ n a, apply O P true n f vs = .Ok a := by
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
      obtain ⟨-, hterm, -⟩ := hf
      have hr := (hTW.true_detC (.function_terminates _ _ _ _) (by simp [Question.IsExt])
        (by simpa only [Oracle.answer] using hterm)).rhs hTW.consistentC
      obtain ⟨fs, cs, ss, is, eq, rfl⟩ := htot
      simp only [Oracle.rhsWith, decide_eq_true_eq] at hr
      have := hr vs
      simp only [Oracle.answer, (have_types_iff hO hTW).mpr
        (Inox.TypedTerms.forall₂_of_params hO hTW hn (fun _ _ => rfl) hvs), Bool.not_true, Bool.false_or,
        decide_eq_true_eq] at this
      obtain ⟨n, a, ha⟩ := this
      exact ⟨n, a, by rwa [apply_with_answer'] at ha⟩
    | _ => simp at hf
  · next qs W =>
    split at hT
    swap
    · cases hT
    simp only [Option.some.injEq, Prod.mk.injEq] at hT
    obtain ⟨rfl, rfl, rfl⟩ := hT
    (rw [(hTW.so hO).has_type] at hf <;> try twf)
    cases f with
    | ClosureV ps' b e =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
      obtain ⟨-, hterm, -⟩ := hf
      have hr := (hTW.true_detC (.pi_terminates _ _ _ _) (by simp [Question.IsExt])
        (by simpa only [Oracle.answer] using hterm)).rhs hTW.consistentC
      have hp := params_have_types_of hTW hvs
      obtain ⟨fs, cs, ss, is, eq, rfl⟩ := htot
      simp only [Oracle.rhsWith, decide_eq_true_eq] at hr
      have := hr vs
      simp only [Oracle.answer, hp, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
      obtain ⟨n, a, ha⟩ := this
      exact ⟨n, a, by rwa [apply_with_answer'] at ha⟩
    | _ => simp at hf

/-- The variables `ids` of the kinds `ks` are lowered to themselves. -/
theorem lowers_vars {S : LSig} {Γ : Id → Option (Expr × LK)} : ∀ {ids : List Id} {ks : List LK},
    List.Forall₂ (fun x k => Γ x = some (.Variable x, k)) ids ks →
      Lowers S [] Γ (.Tuple (ids.map .Variable)) (.Tuple (ids.map .Variable)) (.tuple ks)
  | [], [], .nil => .tupleNil
  | _ :: _, _ :: _, .cons h hs => .tupleCons (.var h) (lowers_vars hs)

theorem lookup_zip_kinds : ∀ {ids : List Id} {ks : List LK}, ids.Nodup → ids.length = ks.length →
    List.Forall₂ (fun x k => (ids.zip ks).lookup x = some k) ids ks
  | [], [], _, _ => .nil
  | x :: ids, k :: ks, hnd, hl => by
    simp only [List.nodup_cons] at hnd
    refine .cons (by simp) (forall2_imp_mem (lookup_zip_kinds hnd.2 (by simpa using hl))
      fun y j hy h => ?_)
    have : (y == x) = false := beq_false_of_ne fun h => hnd.1 (h ▸ hy)
    simpa [List.lookup, this] using h

/-- Names bound to related values are bound to values of their kinds. -/
theorem lookup_kinds {K : Id → Option Id} {C : Codes} {CT : DCodes}
    {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} :
    ∀ {ids : List Id} {ks : List LK} {vs ws : List Value} {bs bs' : List Binding},
      bind_all ids vs = .Ok bs → bind_all ids ws = .Ok bs' → Has T Cd (.tuple ks) (.TupleV vs) →
      VKs K C ks vs ws CT → ∀ x k, (ids.zip ks).lookup x = some k →
        ∃ v w, lookup_var bs x = .Ok v ∧ lookup_var bs' x = .Ok w ∧ Has T Cd k v ∧ VK K C k v w CT
  | [], _, _, _, _, _, _, _, _, _, x, k, h => by simp at h
  | _ :: _, [], _, _, _, _, _, _, _, _, x, k, h => by simp at h
  | _ :: _, _ :: _, [], _, _, _, h1, _, _, _, _, _, _ => by simp [bind_all] at h1
  | _ :: _, _ :: _, _ :: _, [], _, _, _, h2, _, _, _, _, _ => by simp [bind_all] at h2
  | y :: ids, j :: ks, v :: vs, w :: ws, bs, bs', h1, h2, hH, hV, x, k, h => by
    rw [bind_all] at h1 h2
    split at h1 <;> cases h1
    next bs1 hb1 =>
    split at h2 <;> cases h2
    next bs2 hb2 =>
    cases hH with
    | tupleCons hv hvs =>
      simp only [VKs] at hV
      by_cases hxy : x = y
      · subst hxy
        simp only [List.zip_cons_cons, List.lookup_cons, beq_self_eq_true, Option.some.injEq] at h
        subst h
        exact ⟨v, w, by simp [lookup_var], by simp [lookup_var], hv, hV.1⟩
      · have hne : (x == y) = false := beq_false_of_ne hxy
        simp only [List.zip_cons_cons, List.lookup_cons, hne] at h
        obtain ⟨v', w', a1, a2, a3⟩ := lookup_kinds hb1 hb2 hvs hV.2 x k h
        exact ⟨v', w', by simpa [lookup_var, Ne.symm hxy, hxy] using a1,
          by simpa [lookup_var, Ne.symm hxy, hxy] using a2, a3⟩

section Sound
variable [FunTyping]
variable {G : Graph} {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}

/-- Where the application of a function value has a value in the input, the call of the function `g` of
the link at its code and at the lowerings of the arguments has one in the query. -/
theorem call_of_app (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF R.program)
    (hL : LinkTruth O R r L G) {g : Id} {ks : List LK} {k : LK}
    (hk : (L.sig R).apps g = some (ks, k)) {v w : Value} (hcd : CodeTy O R L g v)
    (hvk : VK (L.sig R).ctors (codesT (linkCd O R.program)) (.code g) v w
      (linkCT (linkCd O R.program) R L)) {vs ws : List Value}
    (hvs : Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs))
    (hvks : VKs (L.sig R).ctors (codesT (linkCd O R.program)) ks vs ws
      (linkCT (linkCd O R.program) R L)) {n : Int} {a : Value}
    (ha : apply O R.program true n v vs = .Ok a) :
    ∃ m q, fcall G O (linkProgram R r L) m g [] [] (w :: ws) = .Ok q := by
  have hlen : ks.length = vs.length ∧ ks.length = ws.length := by
    clear ha hvs hk
    induction ks generalizing vs ws with
    | nil => cases vs <;> cases ws <;> simp_all [VKs]
    | cons k ks ih =>
      cases vs <;> cases ws <;> simp only [VKs] at hvks
      obtain ⟨h1, h2⟩ := ih hvks.2
      exact ⟨congrArg _ h1, congrArg _ h2⟩
  let ids := param_ids (fnParams ks.length)
  have hnd : ids.Nodup := fnParams_nodup _
  have hidl : ids.length = ks.length := fnParams_length _
  have hdol : ∀ x ∈ ids, x ≠ "f" ∧ x ≠ "y" := by
    intro x hx
    obtain ⟨i, -, rfl⟩ : ∃ i, i < ks.length ∧ x = "$" ++ String.ofList (List.replicate (i + 1) 'a') := by
      have : ids = (List.range ks.length).map fun i => "$" ++ String.ofList (List.replicate (i + 1) 'a') := by
        simp only [ids, fnParams]
        generalize List.range ks.length = l
        induction l with
        | nil => rfl
        | cons i l ih => simp only [List.map_cons, param_ids, ih]
      rw [this] at hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact ⟨i, List.mem_range.mp hi, rfl⟩
    constructor <;> intro h <;> have := congrArg String.toList h <;> simp at this
  obtain ⟨bs, hbs⟩ := bind_all_ok' (ids := ids) (vs := vs) (by rw [hidl, hlen.1])
  obtain ⟨bs', hbs'⟩ := bind_all_ok' (ids := ids) (vs := ws) (by rw [hidl, hlen.2])
  let e : Expr := .Let "y" (.Application (.Variable "f") (ids.map .Variable)) (.BooleanLiteral true)
  let e' : Expr := .Let "y" (.FunctionInvocation g [] (.Variable "f" :: ids.map .Variable))
    (.BooleanLiteral true)
  let Γ : Id → Option (Expr × LK) := fun x =>
    if x = "f" then some (.Variable "f", .code g)
    else ((ids.zip ks).lookup x).map fun k => (.Variable x, k)
  have hΓv : ∀ z y kz, Γ z = some (y, kz) → y = .Variable z ∧ z ≠ "y" := by
    intro z y kz hz
    simp only [Γ] at hz
    split at hz
    · next h => cases hz; exact ⟨by rw [h], by rw [h]; decide⟩
    · obtain ⟨k1, hk1, he⟩ := Option.map_eq_some_iff.mp hz
      cases he
      exact ⟨rfl, (hdol z (List.of_mem_zip (Inox.Lowered.mem_of_lookup hk1)).1).2⟩
  have hap : ((L.accepted R r).sig R).apps g = some (ks, k) := by
    rcases accepted_cases L R r with h | h <;> rw [h] <;> exact hk
  have hlow : Lowers (((L.accepted R r).sig R).at []) [] Γ e e' (propK e) := by
    refine .letLet (ka := k) (fun z y kz hz => ?_) (.app (.var (by simp [Γ])) hap
      (lowers_vars (forall2_imp_mem (lookup_zip_kinds hnd hidl) fun x k' hx h => ?_)))
      (.weaken (.bool true) (by simp [e, propK, Inox.FMono.propForm]; rfl))
    · exact ⟨z, (hΓv z y kz hz).1, (hΓv z y kz hz).2⟩
    · simp only [Γ, (hdol x hx).1, ite_false, h, Option.map_some]
  have hEnv : EnvOk G O (linkProgram R r L) ((L.accepted R r).sig R).ctors
      (codesT (linkCd O R.program)) ((L.accepted R r).sig R).kinds (CodeTy O R L) 0 Γ
      (.Env [] (.Binding "f" v :: bs)) (.Env [] (.Binding "f" w :: bs'))
      (linkCT (linkCd O R.program) R L) := by
    have hc : ((L.accepted R r).sig R).ctors = (L.sig R).ctors ∧
        ((L.accepted R r).sig R).kinds = (L.sig R).kinds := by
      rcases accepted_cases L R r with h | h <;> rw [h] <;> exact ⟨rfl, rfl⟩
    rw [hc.1, hc.2]
    intro x y k' hx
    obtain ⟨rfl, -⟩ := hΓv x y k' hx
    simp only [Γ] at hx
    split at hx
    · next h =>
      subst h
      cases hx
      exact ⟨v, by simp [env_vars, lookup_var], .code hcd, w, hvk,
        fun _ _ => by rw [fevalA]; simp [env_vars, lookup_var]⟩
    · next hxf =>
      obtain ⟨k1, hk1, he⟩ := Option.map_eq_some_iff.mp hx
      cases he
      obtain ⟨v1, w1, h1, h2, h3, h4⟩ := lookup_kinds hbs hbs' hvs hvks x k' hk1
      have hf : ("f" : Id) ≠ x := fun h => hxf h.symm
      exact ⟨v1, by simpa [env_vars, lookup_var, hxf, hf] using h1, h3, w1, h4,
        fun _ _ => by rw [fevalA]; simpa [env_vars, lookup_var, hxf, hf] using h2⟩
  have hlist : ∀ {u : Value} {us : List Value} {E : List Binding}, bind_all ids us = .Ok E →
      List.Forall₂ (fun x v => lookup_var (env_vars (.Env [] (.Binding "f" u :: E))) x = .Ok v)
        ids us := fun hE => forall2_imp_mem (bind_lookups hnd hE) fun x _ hx h => by
    simpa [env_vars, lookup_var, (hdol x hx).1, Ne.symm (hdol x hx).1] using h
  have hev : eval O R.program true n (.Env [] (.Binding "f" v :: bs)) e = .Ok (.BoolV true) := by
    have hl : eval_list O R.program true n (.Env [] (.Binding "f" v :: bs)) (ids.map .Variable) =
        .Ok vs := eval_list_vars (hlist hbs)
    simp only [e, eval, hl, ha, env_vars, lookup_var, dite_true]
  obtain ⟨m, hm⟩ := holdsEval_program hO hRsp hTW _ _ (hTW.holds_of_eval_true hO hev)
  obtain ⟨m', hm'⟩ := hL.truth.truth [] Γ e e' hlow 0 _ _ hEnv (tyOk_nil _ _) m hm
  have ht := hm' m' le_rfl
  rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ (by rfl)] at ht
  simp only [e'] at ht
  rw [fevalA] at ht
  split at ht
  · next q hq =>
    rw [fevalA, feval_listA, fevalA] at hq
    simp only [env_vars, lookup_var, dite_true] at hq
    have hl := Inox.Lowered.feval_list_vars (G := G) (O := O) (P := linkProgram R r L) (n := m')
      (hlist (u := w) hbs')
    simp only [hl] at hq
    exact ⟨_, q, hq⟩
  · simp [Inox.FMono.leafT] at ht
  · simp [Inox.FMono.leafT] at ht

/-- `call_of_app` for the term of the query that applies the function value, by a function of the
query or by a dispatcher: it has a value. -/
theorem called_of_app (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF R.program)
    (hL : LinkTruth O R r L G) {M : SmtModel} {s : Sig} (hs : s ∈ sigsR r) (hpr : s.app = true ∨ s.prop = false)
    {z : SmtTerm} {us : List SmtTerm} {A0 : Ty} {As : List Ty}
    (hps : s.params.map Prod.snd = A0 :: As) {k0 : LK} {g : Id}
    (hg : appHead (dataOf r) s us.length k0 = some g) {ks : List LK} {k : LK}
    (hk : (L.sig R).apps g = some (ks, k)) {v w : Value}
    (hz : __smtx_model_eval M z = trV (dataOf r) w) (hw : HasV (dataOf r) w A0)
    (hv : Has (L.sig R).kinds (CodeTy O R L) k0 v)
    (hvk : VK (L.sig R).ctors (codesT (linkCd O R.program)) k0 v w
      (linkCT (linkCd O R.program) R L)) {vs ws : List Value}
    (hus : us.map (__smtx_model_eval M) = ws.map (trV (dataOf r)))
    (hws : List.Forall₂ (HasV (dataOf r)) ws As)
    (hvs : Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs))
    (hvks : VKs (L.sig R).ctors (codesT (linkCd O R.program)) ks vs ws
      (linkCT (linkCd O R.program) R L)) {n : Int} {a : Value}
    (ha : apply O R.program true n v vs = .Ok a) :
    Called G O (linkProgram R r L) (dataOf r) (sigsR r) M
      (spine (.UConst (nm s.name) (s.toDef (dataOf r)).ty) (z :: us)) := by
  suffices h : ∃ n q, SRes G O (linkProgram R r L) n s (w :: ws) q from
    ⟨s, hs, z :: us, w :: ws, rfl, by simp only [List.map_cons, hz, hus],
      by rw [hps]; exact .cons hw hws, h⟩
  rcases appHead_spec hg with ⟨rfl, happ, rfl, -⟩ | ⟨rfl, happ⟩
  · have hcv : CodeTy O R L s.name v := by cases hv with | code h => exact h
    obtain ⟨m, q, hq⟩ := call_of_app hO hRsp hTW hL hk hcv hvk hvs hvks ha
    exact ⟨m, q, .inl ⟨hpr.resolve_left (by simp [happ]), hq⟩⟩
  · have hcv : CodeTy O R L g v := by cases hv with | fn h => exact h
    obtain ⟨j, ps, hvr, rfl, hnd, hlen⟩ := hvk
    obtain ⟨ps', b, e, rfl⟩ := codeTy_clo hcv
    obtain ⟨B, hj, hb⟩ : ∃ B, codesAt (linkCT (linkCd O R.program) R L) g
        (codesT (linkCd O R.program)) j = some B ∧ B (.ClosureV ps' b e) := by
      cases hvr with
      | code hj hb => exact ⟨_, hj, hb⟩
    obtain ⟨m, q, hq⟩ := call_of_app hO hRsp hTW hL hk hcv
      (vk_code_of (K := (L.sig R).ctors) hj hb) hvs hvks ha
    obtain ⟨gg, hgg, -, -⟩ := hL.apps _ _ _ hk _ hcv _ _ hj hb _ _ hvs hvks
    have hn : ¬ m ≤ 0 := by
      intro h0; rw [fcallA, dite_eq_left h0] at hq; cases hq
    rw [fcall_graph hgg hn] at hq
    refine ⟨2, q, .inr ⟨happ, _, _, rfl, ?_⟩⟩
    rw [fapply_mkClo hgg hnd _ (by
      rw [hlen, ← List.length_map (f := __smtx_model_eval M), hus, List.length_map]) (by decide)]
    exact hq

end Sound

/-! ## The calls -/

/-- A condition that doesn't hold where `g` does. -/
def negOf : SmtTerm → SmtTerm
  | .not g => g
  | g => .not g

/-- A guard where none of the conditions `G` holds. -/
def guardOf : List SmtTerm → SmtTerm
  | [] => .Boolean true
  | [g] => negOf g
  | g :: G => .and (negOf g) (guardOf G)

/-- The terms `us` hold values of the types `As` of the query. -/
def argsTyped (D : List Data) (us : List SmtTerm) (As : List Ty) : Bool :=
  us.length == As.length && (us.zip As).all fun (u, A) => flatParam A &&
    decide (__smtx_typeof u = trT D A) && decide (__smtx_typeof u ≠ .None)

/-- The guards of the candidates `C` that apply the function value of the term `t`, of the type `T`
unless one of the conditions `G` holds, where the terms `known` hold values of their types. -/
def totalAt (R : InputRead) (r : TermSteps) (L : Link) (known : List TRef) (C : List SmtTerm)
    (G : List SmtTerm) (t : TRef) : List (SmtTerm × SmtTerm) :=
  match fnParts t.T with
  | none => []
  | some (ps, _, _) => C.flatMap fun c => match smtArgs c with
    | [] => []
    | z :: us => if z = t.z then
        match (sigsR r).find? fun s => decide (smtHead c = .UConst (nm s.name) (s.toDef (dataOf r)).ty)
          with
        | none => []
        | some s =>
          match (appHead (dataOf r) s us.length t.k).bind (L.sig R).apps, s.params.map Prod.snd with
          | some (ks, _), A0 :: As =>
            if tyBeq A0 t.A && (s.app || !s.prop) && linkKindTo R r L t.tenv t.T t.k t.k &&
                argsTyped (dataOf r) us As && decide (spine (smtHead c) (z :: us) = c) then
              (argAlts (linkBuild R r L) (linkKindTo R r L) known t.tenv t.ctx ps As ks us).map
                fun (G', _) => (guardOf (G ++ G'), c)
            else []
          | _, _ => []
      else []

/-- The calls among the terms `C` that apply function values, under total functions, each with a
guard where the function value and the arguments are of their types, which it then has a value at,
given that the calls of `J` have values where their guards hold. -/
def totalApps (R : InputRead) (r : TermSteps) (L : Link) (C : List SmtTerm)
    (J : List (SmtTerm × SmtTerm)) : List (SmtTerm × SmtTerm) :=
  if R.total && !C.isEmpty && realFreeB (dataOf r) then
    let ts := typedAll R r L J
    let known := ts.filterMap fun (G, t) => if G.isEmpty then some t else none
    (ts.flatMap fun (G, t) => totalAt R r L known C G t).eraseDups
  else []

theorem totalApps_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link)
    (C : List SmtTerm) (J : List (SmtTerm × SmtTerm)) :
    totalApps { R with interps := is } r L C J = totalApps R r L C J := by
  unfold totalApps totalAt linkBuild
  rw [linkPredEval_interps, typedAll_interps]
  rfl

theorem negOf_sound {M : SmtModel} {g : SmtTerm}
    (h : __smtx_model_eval M (negOf g) = .Boolean true) : __smtx_model_eval M g ≠ .Boolean true := by
  intro hg
  unfold negOf at h
  split at h
  · simp [__smtx_model_eval, h, __smtx_model_eval_not, SmtEval.native_not] at hg
  · simp [__smtx_model_eval, hg, __smtx_model_eval_not, SmtEval.native_not] at h

theorem and_true {M : SmtModel} {a b : SmtTerm}
    (h : __smtx_model_eval M (.and a b) = .Boolean true) :
    __smtx_model_eval M a = .Boolean true ∧ __smtx_model_eval M b = .Boolean true := by
  rw [__smtx_model_eval] at h
  generalize __smtx_model_eval M a = x at h ⊢
  generalize __smtx_model_eval M b = y at h ⊢
  cases x <;> cases y <;> simp_all [__smtx_model_eval_and, SmtEval.native_and]

theorem guardOf_sound {M : SmtModel} : ∀ {G : List SmtTerm},
    __smtx_model_eval M (guardOf G) = .Boolean true → ∀ g ∈ G,
      __smtx_model_eval M g ≠ .Boolean true
  | [], _, _, hg => absurd hg List.not_mem_nil
  | [g], h, x, hx => by
    rw [List.mem_singleton] at hx
    subst hx
    exact negOf_sound h
  | g :: g' :: G, h, x, hx => by
    obtain ⟨h1, h2⟩ := and_true h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact negOf_sound h1
    · exact guardOf_sound h2 x hx

section Sound
variable [FunTyping]
variable {G : Graph} {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}

/-- The calls of `totalApps` have values where their guards hold. -/
theorem inv_totalApps (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF R.program)
    (hty : LogosTyping) (hsrc : sourceCheck r = true)
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L)) {env : Env} {M : SmtModel}
    (hG : Inox.Rules.TysGraph G (dataOf r) O R.program (L.sig R).ctors
      (codesT (linkCd O R.program)) L.tys)
    (hL : LinkTruth O R r L G)
    (hV : QueryTyped (dataOf r) O R.program (L.sig R).ctors
      (codesT (linkCd O R.program)) (linkCT (linkCd O R.program) R L)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env
      (qVars R L (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)) R.query)
    (hM : Agrees G O (linkProgram R r L) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env M)
    (hsat : Inox.Satisfies M (Inox.Extend.extend r.base r.fresh))
    {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M J) (C : List SmtTerm) :
    Inv G O (linkProgram R r L) (dataOf r) (sigsR r) M (totalApps R r L C J) := by
  have hall := typedAll_ok hO hTW hty hsrc hP hG hL hV hM hsat hJ
  have hk : RefsHold (dataOf r) O R.program (L.sig R).ctors (codesT (linkCd O R.program))
      (linkCT (linkCd O R.program) R L) M ((typedAll R r L J).filterMap fun (G, t) =>
        if G.isEmpty then some t else none) := by
    intro t ht
    obtain ⟨⟨G0, t0⟩, h0, he⟩ := List.mem_filterMap.mp ht
    simp only [Option.ite_none_right_eq_some, List.isEmpty_iff, Option.some.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact (hall _ _ h0).resolve_left fun ⟨_, h, _⟩ => List.not_mem_nil h
  have hpr := linkPredEval_ok hO hTW hty hsrc hP hL hM hsat.1
  have hFo := foData_of_source hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  have hD := dataOk_of_check hsrc.1.1.1.1
  have hS := sigOk_of_check hD hFo hsrc.1.1.1.2
  have hb : ∀ n, RecOk (dataOf r) O R.program (L.sig R).ctors (codesT (linkCd O R.program))
      (linkCT (linkCd O R.program) R L) M (build (linkBuild R r L) n) :=
    build_ok (c := linkBuild R r L) hO hTW hD (fkOf_ok false _) hpr hG (hM.1 1)
  rintro ⟨gd, c⟩ hq hgd
  unfold totalApps at hq
  split at hq
  swap
  · cases hq
  next hc =>
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨htot, -⟩, hrf⟩ := hc
  obtain ⟨⟨G0, t⟩, ht, hq⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hq)
  simp only [totalAt] at hq
  split at hq
  · cases hq
  next ps U dep hparts =>
  obtain ⟨c', -, hq⟩ := List.mem_flatMap.mp hq
  split at hq
  · cases hq
  next z us hargs =>
  split at hq
  swap
  · cases hq
  next hz =>
  split at hq
  · cases hq
  next s hfs =>
  split at hq
  swap
  · cases hq
  next ks k A0 As hhd hps =>
  split at hq
  swap
  · cases hq
  next hcs =>
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcs
  obtain ⟨⟨⟨⟨hA0, hpr'⟩, hkt⟩, hat⟩, hsp⟩ := hcs
  obtain ⟨⟨G1, ctx'⟩, hG1, he⟩ := List.mem_map.mp hq
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hno := guardOf_sound hgd
  obtain ⟨g, hg, hgk⟩ := Option.bind_eq_some_iff.mp hhd
  have hsm := List.mem_of_find?_eq_some hfs
  have hhead := List.find?_some hfs
  simp only [decide_eq_true_eq] at hhead
  rcases hall G0 t ht with ⟨x, hx, h⟩ | ⟨bs, hctx, v, w, hzv, hwA, ⟨hvT, -⟩, hvk⟩
  · exact absurd h (hno x (List.mem_append_left _ hx))
  have hwA0 : HasV (dataOf r) w A0 := tyBeq_eq _ _ hA0 ▸ hwA
  obtain ⟨hvh, hvk⟩ := linkKindTo_ok (r := r) hO hTW _ _ _ _ hkt bs v w hvT hvk
  simp only [argsTyped, Bool.and_eq_true, beq_iff_eq] at hat
  obtain ⟨ws0, hus0, hws0⟩ : ∃ ws0, us.map (__smtx_model_eval M) = ws0.map (trV (dataOf r)) ∧
      List.Forall₂ (HasV (dataOf r)) ws0 As := by
    have hpp := hS.params s hsm
    cases hsp' : s.params with
    | nil => rw [hsp'] at hps; cases hps
    | cons p ps' =>
      rw [hsp'] at hps hpp
      simp only [List.map_cons, List.cons.injEq] at hps
      obtain ⟨-, rfl⟩ := hps
      refine flat_args hty hD (realFree_of hrf) hsat.1 us ps' (by simpa using hat.1) ?_
        fun p hp => hpp p (List.mem_cons_of_mem _ hp)
      have h2 := hat.2
      rw [List.zip_map_right, List.all_map] at h2
      exact h2
  rcases argAlts_ok (c := linkBuild R r L) hTW hb (linkKindTo_ok (r := r) hO hTW) hk hctx hws0 hus0
    hG1 with ⟨x, hx, h⟩ | ⟨vs, ws, hvs, hws, hus, hvh', hvks, hctx'⟩
  · exact absurd h (hno x (List.mem_append_right _ hx))
  obtain ⟨n, a, ha⟩ := has_of_parts hO hTW ⟨_, _, _, _, _, by
    rw [InputRead.program, htot]; rfl⟩ hparts hvT hvs
  have := called_of_app hO hRsp hTW hL hsm hpr' hps hg hgk (hz ▸ hzv) hwA0 hvh hvk hus hws hvh'
    hvks ha
  rwa [← hhead, hsp] at this

end Sound

end Inox.Joined
