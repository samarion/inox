/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Certify.BuiltClauses

/-!
# The clauses of the quotients inside of the variables of a query

A variable of a query may hold values of a quotient in its fields: an option of one, or a list of these.
What the values of the variables of the input are lowered to holds the classes that the class functions
give, so that a field of the datatype of a quotient is its own class, wherever it is in the value. The
solver states this of the terms that select such a field, where the value is of the constructors that
the selections are of. `partX` gives these clauses, for the terms of the steps:

- `(=> (is-c p) (= (sel p) (g (sel p))))`, where `sel` selects a field of the constructor `c` of the
  datatype of the variable `p`, and the field is of the datatype of the quotient whose class function is
  `g`; under the tests of each constructor on the way for deeper fields;
- `(=> (is-c p) (= (= (sel p) t) (f (rep (sel p)) (rep t))))`, where `t` is a class or another such field,
  and `f` the equivalence of the quotient.

A datatype of one constructor has no test. `partX_holds` proves that each holds in every intended model
of a solution of the query where the fields of the values of the variables are their own classes
(`PartOf`).
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge

/-- The value `w`, of the type `U`, is the value `v` of the type `T`, or a field of it or a component of a
tuple in it, at any depth. -/
inductive PartOf (D : List Data) (v : Value) (T : Ty) : Value → Ty → Prop
  | self : PartOf D v T v T
  | field {c : Id} {us : List Value} {d : Data} {i j : Nat} {fs : List (Id × Ty)} {w : Value} {f : Id × Ty}
      (h : PartOf D v T (.ADTV c [] us) (.ADTType d.name [])) (hc : findCtor D c = some (d, i, fs))
      (hw : us[j]? = some w) (hf : fs[j]? = some f) : PartOf D v T w f.2
  | comp {us : List Value} {Ts : List Ty} {j : Nat} {w : Value} {U : Ty}
      (h : PartOf D v T (.TupleV us) (.TupleType Ts)) (hw : us[j]? = some w) (hU : Ts[j]? = some U) :
      PartOf D v T w U

/-- The type of the term `t`, one of the variables `ys` or a field or component of one, with the tests of the
constructors that its selections are of. -/
def partTy (D : List Data) (Γ : List (Id × Ty)) (ys : List Id) : SmtTerm → Option (List SmtTerm × Ty)
  | .UConst s A => ys.findSome? fun y => match Γ.lookup y with
    | some T => if s = nm y ∧ A = trT D T then some ([], T) else none
    | none => none
  | .Apply (.DtSel s dd i j) a => match partTy D Γ ys a with
    | some (gs, .ADTType n []) => match D.find? (·.name == n) with
      | some d => match d.ctors[i]? with
        | some (_, fs) => match fs[j]? with
          | some f => if s = nm d.name ∧ dd = d.decl then
              some (if d.ctors.length = 1 then gs else .Apply (.DtTester s dd i) a :: gs, f.2) else none
          | none => none
        | none => none
      | none => none
    | some (gs, .TupleType Ts) => match findTuple D (trTs D Ts), Ts[j]? with
      | some d, some U => if s = nm d.name ∧ dd = d.decl ∧ i = 0 then some (gs, U) else none
      | _, _ => none
    | _ => none
  | _ => none

/-- The fields among the terms `ts` of the datatype of `q`, with their tests, as items of
`quotClausesOf`. -/
def partItems (D : List Data) (q : ClassSig) (k : ClassShape) (Γ : List (Id × Ty)) (ys : List Id)
    (ts : List SmtTerm) : List (List SmtTerm × SmtTerm × SmtTerm) :=
  ts.filterMap fun t => match t with
    | .Apply _ _ => match partTy D Γ ys t with
      | some (gs, T) => if tyBeq T (.ADTType q.d []) then some (gs, t, k.sel t) else none
      | none => none
    | _ => none

/-- The clauses of the fields of the variables `ys` among the terms `ts` for the quotient `q`. -/
def partClausesOf (D : List Data) (S : List Sig) (Γ : List (Id × Ty)) (ys : List Id) (ts : List SmtTerm)
    (q : ClassSig) : List SmtTerm :=
  match classShape D S q with
  | none => []
  | some k =>
    let ps := partItems D q k Γ ys ts
    let all := ps ++ (classItems D q k ts ++ varItems D q k Γ).map ([], ·)
    let pair := fun (a b : List SmtTerm × SmtTerm × SmtTerm) =>
      impsOf (a.1 ++ b.1) (.eq (.eq a.2.1 b.2.1) (k.eqv D a.2.2 b.2.2))
    ps.map (fun p => impsOf p.1 (.eq p.2.1 (k.cls D p.2.1))) ++
      ps.flatMap fun a => all.flatMap fun b => [pair a b, pair b a]

/-- The clauses of the fields of the variables `ys` for the quotients `qs`, for the terms of the steps of
`r`. -/
def partX (r : TermSteps) (ys : List Id) (qs : List ClassSig) : List SmtTerm :=
  let ts := ((stepTerms r).flatMap quotSubterms).eraseDups
  qs.flatMap (partClausesOf (dataOf r) (sigsR r)
    (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) ys ts)

section Sound

variable [FunTyping] [FunCodes] {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

omit [FunTyping] [FunCodes] in
/-- The equality of two values is a Boolean. -/
theorem eval_eq_bool (v w : SmtValue) : ∃ b, __smtx_model_eval_eq v w = .Boolean b := by
  unfold __smtx_model_eval_eq
  split <;> exact ⟨_, rfl⟩

omit [FunTyping] [FunCodes] in
/-- A clause under tests is a Boolean, and holds where it does if the tests hold. -/
theorem impsOf_holds {M : SmtModel} {c : SmtTerm} (hb : ∃ b, __smtx_model_eval M c = .Boolean b) :
    ∀ {gs : List SmtTerm}, (∀ g ∈ gs, ∃ b, __smtx_model_eval M g = .Boolean b) →
      (∃ b, __smtx_model_eval M (impsOf gs c) = .Boolean b) ∧
      (((∀ g ∈ gs, __smtx_model_eval M g = .Boolean true) → __smtx_model_eval M c = .Boolean true) →
        __smtx_model_eval M (impsOf gs c) = .Boolean true)
  | [], _ => ⟨hb, fun h => h fun _ h => by cases h⟩
  | g :: gs, hgs => by
    obtain ⟨b, hg⟩ := hgs g List.mem_cons_self
    obtain ⟨⟨b', hb'⟩, ih⟩ := impsOf_holds hb fun g' h' => hgs g' (List.mem_cons_of_mem _ h')
    show (∃ x, __smtx_model_eval_imp (__smtx_model_eval M g) (__smtx_model_eval M (impsOf gs c)) = _) ∧
      (_ → __smtx_model_eval_imp (__smtx_model_eval M g) (__smtx_model_eval M (impsOf gs c)) = _)
    refine ⟨by rw [hg, hb']; exact ⟨_, rfl⟩, fun h => ?_⟩
    cases b with
    | false => rw [hg, hb']; rfl
    | true => rw [hg, ih fun h' => h (List.forall_mem_cons.mpr ⟨hg, h'⟩)]; rfl

/-- A selection of a constructor of a datatype, applied to as many fields as it has. -/
theorem eval_sel {d : Data} {i j : Nat} {Fs : List SmtType} {us : List Value} {w : Value}
    (hF : ctorFields (__smtx_dt_resolve (__smtx_dd_lookup (nm d.name) d.decl) d.decl) i = some Fs)
    (hl : us.length = Fs.length) (hw : us[j]? = some w) {M : SmtModel} {a : SmtTerm}
    (ha : __smtx_model_eval M a = applyVs (.DtCons (nm d.name) d.decl i) (us.map (trV D))) :
    __smtx_model_eval M (.Apply (.DtSel (nm d.name) d.decl i j) a) = trV D w := by
  simp only [__smtx_model_eval, ha, __smtx_model_eval_dt_sel, head_applyVs, __smtx_apply_head_value,
    native_veq, native_ite, decide_true, ↓reduceIte]
  rw [dt_num_sels d.decl, hF]
  simp only [Option.map_some, Option.getD_some, ← hl]
  have := arg_nth_applyVs (.DtCons (nm d.name) d.decl i) (us.map (trV D)) j (trV D w) (by simp [hw])
  simpa using this

/-- A field of a construction, and the test of its constructor. -/
theorem eval_field (hD : DataOk D) {c : Id} {us : List Value} {d : Data} {i j : Nat}
    {fs : List (Id × Ty)} {w : Value} (hc : findCtor D c = some (d, i, fs)) (hl : us.length = fs.length)
    (hw : us[j]? = some w) {M : SmtModel} {a : SmtTerm}
    (ha : __smtx_model_eval M a = trV D (.ADTV c [] us)) :
    __smtx_model_eval M (.Apply (.DtSel (nm d.name) d.decl i j) a) = trV D w := by
  obtain ⟨hd, hi⟩ := findCtor_spec hc
  refine eval_sel (us := us) (Fs := _) (by rw [ctorFields_data hD hd, hi]; rfl) (by simpa using hl) hw ?_
  rw [ha]; simp only [trV, hc, trVs_eq]

variable (D) in
/-- The value of the term is a field, of the type `T`, of the value of one of the variables `ys`. -/
def IsPart (Γ : List (Id × Ty)) (ys : List Id) (env : Env) (M : SmtModel) (t : SmtTerm) (T : Ty) : Prop :=
  ∃ y ∈ ys, ∃ T0 v w, Γ.lookup y = some T0 ∧ lookup_var (env_vars env) y = .Ok v ∧
    PartOf D v T0 w T ∧ HasV D w T ∧ __smtx_model_eval M t = trV D w

theorem partTy_sound (hD : DataOk D) {Γ : List (Id × Ty)} {ys : List Id} {env : Env}
    (hvars : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV D v T)
    {M : SmtModel} (hV : VarsOk D Γ env M) : ∀ (t : SmtTerm) {gs : List SmtTerm} {T : Ty},
      partTy D Γ ys t = some (gs, T) → (∀ g ∈ gs, ∃ b, __smtx_model_eval M g = .Boolean b) ∧
        ((∀ g ∈ gs, __smtx_model_eval M g = .Boolean true) → IsPart D Γ ys env M t T) := by
  intro t
  fun_induction partTy D Γ ys t with
  | case1 s A =>
    intro gs T h
    obtain ⟨y, hy, h1⟩ := List.exists_of_findSome?_eq_some h
    split at h1
    · next T0 hl =>
      split at h1
      · next he =>
        obtain ⟨rfl, rfl⟩ := he
        cases h1
        obtain ⟨v, hv, hT⟩ := hvars y _ hl
        exact ⟨fun _ h => (by cases h), fun _ => ⟨y, hy, _, v, v, hl, hv, .self, hT, hV y _ hl v hv⟩⟩
      · cases h1
    · cases h1
  | case2 s dd i j a gs0 n ha d hd c fs hi f hj he ih =>
    intro gs T h
    obtain ⟨rfl, rfl⟩ := he
    cases h
    obtain ⟨ih1, ih2⟩ := ih ha
    have hdm := List.mem_of_find?_eq_some hd
    have hn : d.name = n := by simpa using List.find?_some hd
    subst hn
    have hb : ∃ b, __smtx_model_eval M (.Apply (.DtTester (nm d.name) d.decl i) a) = .Boolean b := by
      simp only [__smtx_model_eval, __smtx_model_eval_dt_tester]
      exact ⟨_, rfl⟩
    refine ⟨?_, fun h => ?_⟩
    · split
      · exact ih1
      · exact List.forall_mem_cons.mpr ⟨hb, ih1⟩
    obtain ⟨y, hy, T0, v, w, h1, h2, h3, h4, h5⟩ := ih2 fun g hg => h g (by split <;> simp [hg])
    obtain ⟨c', us, d', i', fs', rfl, hc', hname, hvs⟩ := hasV_data h4
    obtain ⟨hd', hi'⟩ := findCtor_spec hc'
    obtain rfl : d' = d := data_eq_of_name hD.nodup hd' hdm hname
    obtain rfl : i' = i := by
      split at h
      · next h1 =>
        have a1 := (List.getElem?_eq_some_iff.mp hi).1
        have a2 := (List.getElem?_eq_some_iff.mp hi').1
        omega
      · have := h _ List.mem_cons_self
        simp only [__smtx_model_eval, h5, __smtx_model_eval_dt_tester, trV, hc', trVs_eq, head_applyVs,
          __smtx_apply_head_value, native_veq, SmtValue.Boolean.injEq, decide_eq_true_eq,
          SmtValue.DtCons.injEq, true_and] at this
        exact this
    rw [hi] at hi'
    cases hi'
    have hlen : us.length = fs.length := by simpa using hvs.length_eq
    have hjl := (List.getElem?_eq_some_iff.mp hj).1
    have hw : us[j]? = some us[j] := List.getElem?_eq_getElem (by omega)
    exact ⟨y, hy, T0, v, us[j], h1, h2, .field h3 hc' hw hj,
      Inox.Bridge.forall₂_getElem? hvs hw (by simp [hj]), eval_field hD hc' hlen hw h5⟩
  | case7 s dd i j a gs Ts ha d U hj hd he ih =>
    intro gs' T h
    obtain ⟨rfl, rfl, rfl⟩ := he
    cases h
    obtain ⟨ih1, ih2⟩ := ih ha
    refine ⟨ih1, fun h => ?_⟩
    obtain ⟨y, hy, T0, v, w, h1, h2, h3, h4, h5⟩ := ih2 h
    obtain ⟨us, rfl, hvs⟩ := hasV_tuple h4
    have hjl := (List.getElem?_eq_some_iff.mp hj).1
    have hl := hvs.length_eq
    have hw : us[j]? = some us[j] := List.getElem?_eq_getElem (by omega)
    exact ⟨y, hy, T0, v, us[j], h1, h2, .comp h3 hw hj, Inox.Bridge.forall₂_getElem? hvs hw hj,
      eval_sel (tupSorts_spec (findTuple_spec hd).2).2 (by simp [trTs_eq, hl]) hw
        (h5.trans (trV_tuple hD hd hvs))⟩
  | _ => intro gs T h; cases h

/-- The clauses of the fields hold in a model where the calls and the variables agree with a solution
whose variables `ys` have fields that are their own classes. -/
theorem partClausesOf_hold (hty : LogosTyping) {Γ : List (Id × Ty)} {ys : List Id} {env : Env}
    {q : ClassSig} {ts : List SmtTerm} (hq : ClassOk G O P D q)
    (hvars : ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV D v T)
    (hown : ∀ x, Γ.lookup x = some (.ADTType q.d []) → ∀ v, lookup_var (env_vars env) x = .Ok v →
      ClassOf G O P D q v v)
    (hparts : ∀ y ∈ ys, ∀ T v w, Γ.lookup y = some T → lookup_var (env_vars env) y = .Ok v →
      PartOf D v T w (.ADTType q.d []) → ClassOf G O P D q w w)
    {M : SmtModel} (hw : model_wf M) (hC : ∀ m, CallsOk G O P D S m M) (hV : VarsOk D Γ env M) :
    ∀ c ∈ partClausesOf D S Γ ys ts q, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  unfold partClausesOf at hc
  split at hc
  · cases hc
  next k hk =>
  obtain ⟨fx, hct, -, -, -, -, -, -, -, -, -, hDc, -⟩ := classShape_spec hk
  have hD := dataOk_of_check hDc
  -- the fields are items where their tests hold
  have hps : ∀ p ∈ partItems D q k Γ ys ts, (∀ g ∈ p.1, ∃ b, __smtx_model_eval M g = .Boolean b) ∧
      ((∀ g ∈ p.1, __smtx_model_eval M g = .Boolean true) → ItemOk G O P D q M p.2) := by
    intro p hp
    obtain ⟨t, -, ht⟩ := List.mem_filterMap.mp hp
    split at ht
    · next f a =>
      split at ht
      · next gs T hT =>
        split at ht
        · next he =>
          cases ht
          cases tyBeq_eq _ _ he
          obtain ⟨h1, h2⟩ := partTy_sound hD hvars hV _ hT
          refine ⟨h1, fun h => ?_⟩
          obtain ⟨y, hy, T0, v, w, a1, a2, a3, a4, a5⟩ := h2 h
          have hww := hparts y hy T0 v w a1 a2 a3
          obtain ⟨x, rfl⟩ := hq.shape w a4
          exact ⟨x, _, a4, hww, a4, hww, a5, eval_sel1 hD hct a5⟩
        · cases ht
      · cases ht
    · cases ht
  have hall : ∀ p ∈ partItems D q k Γ ys ts ++ (classItems D q k ts ++ varItems D q k Γ).map ([], ·),
      (∀ g ∈ p.1, ∃ b, __smtx_model_eval M g = .Boolean b) ∧
        ((∀ g ∈ p.1, __smtx_model_eval M g = .Boolean true) → ItemOk G O P D q M p.2) := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hps p hp
    · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hp
      refine ⟨fun _ h => (by cases h), fun _ => ?_⟩
      rcases List.mem_append.mp hit with h | h
      · exact classItems_ok hty hk hq hw hC _ h
      · exact varItems_ok hk hq (fun x hx => (hvars x _ hx).imp fun v h => ⟨h.1, h.2, hown x hx v h.1⟩) hV
          _ h
  have hbool : ∀ a b, ∃ β, __smtx_model_eval M (.eq a b) = .Boolean β := fun a b => by
    simp only [__smtx_model_eval]
    exact eval_eq_bool _ _
  have hpair : ∀ a b : List SmtTerm × SmtTerm × SmtTerm,
      a ∈ partItems D q k Γ ys ts ++ (classItems D q k ts ++ varItems D q k Γ).map ([], ·) →
      b ∈ partItems D q k Γ ys ts ++ (classItems D q k ts ++ varItems D q k Γ).map ([], ·) →
      __smtx_model_eval M (impsOf (a.1 ++ b.1) (.eq (.eq a.2.1 b.2.1) (k.eqv D a.2.2 b.2.2))) =
        .Boolean true := fun a b ha hb =>
    (impsOf_holds (hbool _ _) fun g hg =>
      (List.mem_append.mp hg).elim ((hall a ha).1 g) ((hall b hb).1 g)).2 fun h => pair_holds hk hq hC ((hall a ha).2 fun g hg => h g (List.mem_append_left _ hg))
        ((hall b hb).2 fun g hg => h g (List.mem_append_right _ hg))
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  rcases hc with ⟨p, hp, rfl⟩ | ⟨a, ha, b, hb, rfl | rfl⟩
  · exact (impsOf_holds (hbool _ _) (hps p hp).1).2 fun h => (cls_holds hk hC ((hps p hp).2 h)).2
  · exact hpair a b (List.mem_append_left _ ha) (by simpa only [List.mem_append, List.mem_map] using hb)
  · exact hpair b a (by simpa only [List.mem_append, List.mem_map] using hb) (List.mem_append_left _ ha)

/-- The clauses `partX r ys qs` hold in the intended models of a solution of the query of `r` where the
graph and the program say of each quotient of `qs` what `ClassOk` says, and the fields of the values of
the variables `ys` of the datatypes of the quotients are their own classes. -/
theorem partX_holds (hty : LogosTyping) {r : TermSteps} {ys : List Id} {qs : List ClassSig} {env : Env}
    (hok : ∀ q ∈ qs, ClassOk G O P (dataOf r) q)
    (hvars : ∀ x T, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x = some T →
      ∃ v, lookup_var (env_vars env) x = .Ok v ∧ HasV (dataOf r) v T)
    (hown : ∀ q ∈ qs, ∀ x, (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup x =
      some (.ADTType q.d []) → ∀ v, lookup_var (env_vars env) x = .Ok v → ClassOf G O P (dataOf r) q v v)
    (hparts : ∀ q ∈ qs, ∀ y ∈ ys, ∀ T v w,
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).lookup y = some T →
      lookup_var (env_vars env) y = .Ok v → PartOf (dataOf r) v T w (.ADTType q.d []) →
      ClassOf G O P (dataOf r) q w w) :
    ∀ M, Inox.Rules.Intended G O P (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) env r M →
      Satisfies M (extend r.base r.fresh) →
      ∀ c ∈ partX r ys qs, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro M hM hsat c hc
  obtain ⟨q, hq, hc⟩ := List.mem_flatMap.mp hc
  exact partClausesOf_hold hty (hok q hq) hvars (hown q hq) (hparts q hq) hsat.1 hM.1.1 hM.1.2.1 c hc

end Sound

end Inox.Certify
