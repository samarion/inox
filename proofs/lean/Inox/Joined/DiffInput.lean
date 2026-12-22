/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.DiffArgs
import Inox.Bridge.Complete
import Inox.LocalTyping

/-!
# Inputs extended by arguments where two function values differ

The input `R.addDiff f g ws Ts` has the variables `ws` of the types `Ts` beside those of `R`, and
the constraint `¬(f(ws) = g(ws))` beside those of `R`. Where the values of `f` and `g` in a
solution of `R` are function values of a type of `ExtV` of parameters of the types `Ts` and of
results of a type of `ResT0`, that aren't extensionally equal, of a program whose functions are
total, the solution extends to one of the extended input (`inputSolution_addDiff`): the values of
`ws` are arguments where the two function values differ (`differ_args_eq`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

/-- `¬(f(ws) = g(ws))`. -/
def diffNe (f g : Expr) (ws : List Id) : Expr :=
  .Not (.Equals (.Application f (ws.map .Variable)) (.Application g (ws.map .Variable)))

/-- The input with the variables `ws` of the types `Ts` and the constraint `¬(f(ws) = g(ws))`. -/
def InputRead.addDiff (R : InputRead) (f g : Expr) (ws : List Id) (Ts : List Ty) : InputRead :=
  { R with vars := R.vars ++ ws.zip Ts, query := R.query ++ [diffNe f g ws] }

/-- The bindings of the variables `ws` to the values `xs`. -/
def zipBinds (ws : List Id) (xs : List Value) : List Binding :=
  (ws.zip xs).map fun p => .Binding p.1 p.2

theorem bind_all_zip : ∀ {ws : List Id} {xs : List Value}, ws.length = xs.length →
    bind_all ws xs = .Ok (zipBinds ws xs)
  | [], [], _ => by simp [bind_all, zipBinds]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | w :: ws, x :: xs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [bind_all, bind_all_zip h, zipBinds, List.zip_cons_cons, List.map_cons]

theorem bind_all_append : ∀ {ids : List Id} {vs : List Value} {bs : List Binding} {ws : List Id}
    {xs : List Value} {cs : List Binding}, bind_all ids vs = .Ok bs → bind_all ws xs = .Ok cs →
    bind_all (ids ++ ws) (vs ++ xs) = .Ok (bs ++ cs)
  | [], [], bs, _, _, _, h1, h2 => by simp only [bind_all, Result.Ok.injEq] at h1; subst h1; simpa
  | [], _ :: _, _, _, _, _, h1, _ => by simp [bind_all] at h1
  | _ :: _, [], _, _, _, _, h1, _ => by simp [bind_all] at h1
  | x :: ids, v :: vs, bs, ws, xs, cs, h1, h2 => by
    simp only [bind_all] at h1
    split at h1
    · next bs' h =>
      simp only [Result.Ok.injEq] at h1; subst h1
      simp only [List.cons_append, bind_all, bind_all_append h h2]
    · cases h1
    · cases h1

theorem keys_bind_all : ∀ {ids : List Id} {vs : List Value} {bs : List Binding},
    bind_all ids vs = .Ok bs → ∀ z, z ∉ ids → lookup_var bs z = lookup_var [] z
  | [], [], bs, h, _, _ => by simp only [bind_all, Result.Ok.injEq] at h; subst h; rfl
  | [], _ :: _, _, h, _, _ => by simp [bind_all] at h
  | _ :: _, [], _, h, _, _ => by simp [bind_all] at h
  | x :: ids, v :: vs, bs, h, z, hz => by
    simp only [bind_all] at h
    split at h
    · next bs' h' =>
      simp only [Result.Ok.injEq] at h; subst h
      simp only [List.mem_cons, not_or] at hz
      have hzx : ¬ z = x := hz.1
      simp only [lookup_var, hzx, dite_false]
      exact keys_bind_all h' z hz.2
    · cases h
    · cases h

theorem lookup_append_of_ne : ∀ {bs cs : List Binding} {z : Id},
    lookup_var bs z = lookup_var [] z → lookup_var (bs ++ cs) z = lookup_var cs z
  | [], _, _, _ => rfl
  | .Binding y v :: bs, cs, z, h => by
    by_cases hy : z = y
    · simp only [lookup_var, hy, dite_true] at h; cases h
    · simp only [lookup_var, hy, dite_false] at h
      simp only [List.cons_append, lookup_var, hy, dite_false]
      exact lookup_append_of_ne h

theorem lookup_append_of_ok : ∀ {bs cs : List Binding} {z : Id} {v : Value},
    lookup_var bs z = .Ok v → lookup_var (bs ++ cs) z = .Ok v
  | [], _, _, _, h => by simp [lookup_var] at h
  | .Binding y w :: bs, cs, z, v, h => by
    by_cases hy : z = y
    · subst hy; simp only [lookup_var, dite_true, Result.Ok.injEq] at h; subst h
      simp [lookup_var]
    · simp only [lookup_var, hy, dite_false] at h
      simp only [List.cons_append, lookup_var, hy, dite_false]
      exact lookup_append_of_ok h

theorem lookup_bind_all_mem : ∀ {ids : List Id} {vs : List Value} {bs : List Binding},
    bind_all ids vs = .Ok bs → ∀ z ∈ ids, ∃ v, lookup_var bs z = .Ok v
  | [], _, _, _, z, hz => by cases hz
  | _ :: _, [], _, h, _, _ => by simp [bind_all] at h
  | x :: ids, v :: vs, bs, h, z, hz => by
    simp only [bind_all] at h
    split at h
    · next bs' h' =>
      simp only [Result.Ok.injEq] at h; subst h
      by_cases hx : z = x
      · exact ⟨v, by simp [lookup_var, hx]⟩
      · simp only [lookup_var, hx, dite_false]
        exact lookup_bind_all_mem h' z ((List.mem_cons.mp hz).resolve_left hx)
    · cases h
    · cases h

/-- Extending the bindings of `ids` by bindings that don't bind `z` keeps the binding of `z`. -/
theorem lookup_append_fresh {ids : List Id} {vs : List Value} {bs cs : List Binding}
    (h : bind_all ids vs = .Ok bs) {z : Id} (hz : lookup_var cs z = lookup_var [] z) :
    lookup_var (bs ++ cs) z = lookup_var bs z := by
  by_cases hm : z ∈ ids
  · obtain ⟨v, hv⟩ := lookup_bind_all_mem h z hm
    rw [hv, lookup_append_of_ok hv]
  · rw [lookup_append_of_ne (keys_bind_all h z hm), hz, ← keys_bind_all h z hm]

theorem lookup_zipBinds : ∀ {ws : List Id} {xs : List Value}, ws.Nodup → ws.length = xs.length →
    ∀ w x, (w, x) ∈ ws.zip xs → lookup_var (zipBinds ws xs) w = .Ok x
  | [], _, _, _, _, _, h => by cases h
  | _ :: _, [], _, _, _, _, h => by cases h
  | w0 :: ws, x0 :: xs, hnd, hl, w, x, h => by
    simp only [List.nodup_cons] at hnd
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · simp [zipBinds, lookup_var]
    · have hw : ¬ w = w0 := fun e => hnd.1 (e ▸ (List.of_mem_zip h).1)
      simp only [zipBinds, List.zip_cons_cons, List.map_cons, lookup_var, hw, dite_false]
      exact lookup_zipBinds hnd.2 hl w x h

theorem lookup_zipBinds_not : ∀ {ws : List Id} {xs : List Value} {z : Id}, z ∉ ws →
    lookup_var (zipBinds ws xs) z = lookup_var [] z
  | [], _, _, _ => by simp [zipBinds]
  | _ :: _, [], _, _ => by simp [zipBinds]
  | w :: ws, x :: xs, z, hz => by
    simp only [List.mem_cons, not_or] at hz
    simp only [zipBinds, List.zip_cons_cons, List.map_cons, lookup_var, hz.1, dite_false]
    exact lookup_zipBinds_not hz.2

theorem eval_list_vars {O : Oracle} {P : Program} {g : Bool} {n : Int} {tys : List TypeBinding}
    {E : List Binding} : ∀ {ws : List Id} {xs : List Value},
    List.Forall₂ (fun w x => lookup_var E w = .Ok x) ws xs →
    eval_list O P g n (.Env tys E) (ws.map .Variable) = .Ok xs
  | [], [], _ => by simp [eval_list]
  | w :: ws, x :: xs, .cons h t => by
    simp only [List.map_cons, eval_list, eval, env_vars, h, eval_list_vars t]

theorem forall₂_zip {ws : List Id} {xs : List Value} (hl : ws.length = xs.length)
    {R : Id → Value → Prop} (h : ∀ w x, (w, x) ∈ ws.zip xs → R w x) : List.Forall₂ R ws xs :=
  List.forall₂_iff_zip.mpr ⟨hl, fun hm => h _ _ hm⟩

section
variable {O : Oracle}

theorem forall₂_app {α β : Type} {r : α → β → Prop} : ∀ {a c : List α} {b d : List β},
    List.Forall₂ r a b → List.Forall₂ r c d → List.Forall₂ r (a ++ c) (b ++ d)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons h t, h2 => .cons h (forall₂_app t h2)

theorem forall₂_imp_mem {α β : Type} {r s : α → β → Prop} : ∀ {a : List α} {b : List β},
    List.Forall₂ r a b → (∀ x y, y ∈ b → r x y → s x y) → List.Forall₂ s a b
  | _, _, .nil, _ => .nil
  | _, _, .cons h t, H => .cons (H _ _ List.mem_cons_self h)
      (forall₂_imp_mem t fun x y hy => H x y (List.mem_cons_of_mem _ hy))

theorem sigPlain_sh {P : Program} {T : Ty} (hT : Sh P T) : sigPlain T = T := by
  cases T <;> first | rfl | simp [Sh, shTy, shPrim] at hT

theorem isFnTy_sh {P : Program} {T : Ty} (hT : Sh P T) : isFnTy T = false := by
  cases T <;> first | rfl | simp [Sh, shTy, shPrim] at hT

/-- An expression in which no variable of `ws` occurs free has the same bindings in bindings that
extend those of `ids` by bindings of `ws`, where `ws` aren't among `ids`. -/
theorem agree_append {ids : List Id} {vs : List Value} {bs : List Binding} (hb : bind_all ids vs = .Ok bs)
    {ws : List Id} {xs : List Value} {e : Expr} (he : ∀ w ∈ ws, occurs_free w e = false) :
    Inox.Local.Agree e bs (bs ++ zipBinds ws xs) := fun z hz => by
  have hzw : z ∉ ws := fun hm => by rw [he z hm] at hz; cases hz
  exact (lookup_append_fresh hb (lookup_zipBinds_not hzw)).symm

/-- A solution of `R`, where the values of `f` and `g` are function values of a type of `ExtV`, of
parameters of the types `Ts` of `Sh` and of results of a type `U` of `Sh`, that aren't
extensionally equal and have values at all arguments of the types `Ts` (as where the functions are
total), extends to a solution of `R.addDiff f g ws Ts`, in a program whose functions are total and
that compares functions by their values, for variables `ws` that are none of `R` and occur free
in none of its constraints, types of variables, `f` and `g`. -/
theorem inputSolution_addDiff (hO : O.Sound) (hR : O.Respects) {R : InputRead}
    (hTW : O.TypingWF R.program) (hEC : O.ExtCoherent) (hE : IsExt R.program)
    (htot : R.total = true) {vs : List Value} (hsol : InputSolution O R vs) {f g : Expr}
    {ws : List Id} {Ts : List Ty} {U : Ty} (hTs : ∀ T ∈ Ts, Sh R.program T) (hU : Sh R.program U)
    (hnd : ws.Nodup) (hlen : ws.length = Ts.length)
    (hfr : ∀ w ∈ ws, w ∉ R.vars.map Prod.fst ∧ R.funTys.lookup w = none ∧
      (∀ q ∈ R.query, occurs_free w q = false) ∧
      (∀ p ∈ R.vars, occurs_free_type w (R.tyOf p.1 p.2) = false) ∧
      occurs_free w f = false ∧ occurs_free w g = false)
    (hfg : ∀ bs, bind_all (R.vars.map Prod.fst) vs = .Ok bs → ∃ n fv gv,
      eval O R.program true n (.Env [] bs) f = .Ok fv ∧ eval O R.program true n (.Env [] bs) g = .Ok gv ∧
      ExtV O R.program (.FunctionType Ts U) fv ∧ ExtV O R.program (.FunctionType Ts U) gv ∧
      O.ext_equal R.program fv gv = false ∧
      ∀ xs, TRL O R.program Ts xs xs → (∃ a, Has O R.program fv xs a) ∧ ∃ c, Has O R.program gv xs c) :
    ∃ xs, InputSolution O (R.addDiff f g ws Ts) (vs ++ xs) := by
  obtain ⟨hty, bs, hbs, hq⟩ := hsol
  obtain ⟨n, fv, gv, hf, hg, hfE, hgE, hne, hall⟩ := hfg bs hbs
  obtain ⟨xs, hxs, a, c, ha, hc, hac⟩ := differ_args_eq hO hTW hEC hE
    (fun T h => argT0_of_sh hO hTW (hTs T h)) (resT0_of_fo hO hEC (sh_fo hU)) hfE hgE hne hall
  have hxl : xs.length = Ts.length := hxs.length.1
  have hwx : ws.length = xs.length := hlen.trans hxl.symm
  have hids : (R.vars ++ ws.zip Ts).map Prod.fst = R.vars.map Prod.fst ++ ws := by
    rw [List.map_append, List.map_fst_zip (by omega)]
  have hbs' : bind_all ((R.addDiff f g ws Ts).vars.map Prod.fst) (vs ++ xs) =
      .Ok (bs ++ zipBinds ws xs) := by
    simp only [InputRead.addDiff]
    rw [hids]
    exact bind_all_append hbs (bind_all_zip hwx)
  have hlk : ∀ w ∈ ws, lookup_var (bs ++ zipBinds ws xs) w = lookup_var (zipBinds ws xs) w :=
    fun w hw => lookup_append_of_ne (keys_bind_all hbs w (hfr w hw).1)
  refine ⟨xs, ?_, bs ++ zipBinds ws xs, hbs', fun q hq' => ?_⟩
  · rw [bindsOf_eq hbs']
    simp only [InputRead.addDiff, List.map_append]
    refine forall₂_app ?_ ?_
    · rw [bindsOf_eq hbs] at hty
      refine forall₂_imp_mem hty fun v T hT h => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hT
      have heq : O.has_type R.program (.Env [] bs) v (R.tyOf p.1 p.2) =
          O.has_type R.program (.Env [] (bs ++ zipBinds ws xs)) v (R.tyOf p.1 p.2) := by
        have := hTW.respecting _ _ (Inox.Local.sq_has_type_agree (P := R.program) (v := v)
          (T := R.tyOf p.1 p.2) (tys := []) (v1 := bs) (v2 := bs ++ zipBinds ws xs) fun z hz => by
            have hzw : z ∉ ws := fun hm => by rw [(hfr z hm).2.2.2.1 p hp] at hz; cases hz
            exact (lookup_append_fresh hbs (lookup_zipBinds_not hzw)).symm)
        simpa only [Oracle.answer] using this
      show (Inox.Simplified.OfTy R.ctors R.sorts (sigPlain (R.tyOf p.1 p.2)) v ∧
          O.has_type R.program (.Env [] (bs ++ zipBinds ws xs)) v (R.tyOf p.1 p.2) = true ∧
          isFnTy (R.tyOf p.1 p.2) = false) ∨
        (O.has_type R.program (.Env [] (bs ++ zipBinds ws xs)) v (R.tyOf p.1 p.2) = true ∧
          isFnTy (R.tyOf p.1 p.2) = true)
      rw [← heq]
      exact h
    · have key : ∀ (E : List Binding) {ws : List Id} {Ts : List Ty} {xs : List Value},
          (∀ w ∈ ws, R.funTys.lookup w = none) →
          ws.length = Ts.length → TRL O R.program Ts xs xs → (∀ T ∈ Ts, Sh R.program T) →
          List.Forall₂ (fun v T => (Inox.Simplified.OfTy R.ctors R.sorts (sigPlain T) v ∧
            O.has_type R.program (.Env [] E) v T = true ∧ isFnTy T = false) ∨
            (O.has_type R.program (.Env [] E) v T = true ∧ isFnTy T = true))
            xs ((ws.zip Ts).map fun p => R.tyOf p.1 p.2) := by
        intro E ws
        induction ws with
        | nil => intro Ts xs _ hl hx _; cases Ts <;> simp at hl; cases hx; exact .nil
        | cons w ws ih =>
          intro Ts xs hw hl hx hT
          cases Ts with
          | nil => simp at hl
          | cons T Ts =>
            cases hx with
            | cons h t =>
              simp only [List.zip_cons_cons, List.map_cons]
              have hT1 : Sh R.program T := hT T List.mem_cons_self
              have hty1 : R.tyOf w T = T := by
                simp [InputRead.tyOf, hw w List.mem_cons_self]
              rw [hty1]
              have hv := tr_valTy h
              refine .cons (.inl ⟨?_, ?_, isFnTy_sh hT1⟩)
                (ih (fun w' hw' => hw w' (List.mem_cons_of_mem _ hw')) (by simpa using hl) t
                  fun U hU => hT U (List.mem_cons_of_mem _ hU))
              · rw [sigPlain_sh hT1]
                exact ofTy_of_valTy_erase T _ (by rw [sh_erase hT1]; exact hv)
              · exact (has_type_sh hO hTW hTW _ T _ _ (Nat.lt_succ_self _) hT1).2 hv
      exact key _ (fun w hw => (hfr w hw).2.1) hlen hxs hTs
  · rcases List.mem_append.mp hq' with hq' | hq'
    · obtain ⟨m, hm⟩ := hq q hq'
      refine ⟨m, ?_⟩
      rw [← (Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).2 q (Nat.lt_succ_self _) m [] _ _
        (agree_append hbs fun w hw => (hfr w hw).2.2.1 q hq')]
      exact hm
    · simp only [List.mem_singleton] at hq'
      subst hq'
      have hag : ∀ {e : Expr}, (∀ w ∈ ws, occurs_free w e = false) → ∀ m,
          eval O R.program true m (.Env [] (bs ++ zipBinds ws xs)) e =
            eval O R.program true m (.Env [] bs) e :=
        fun he m => (Inox.Local.eval_local (agree_append hbs he) m).symm
      obtain ⟨na, hna⟩ := ha
      obtain ⟨nc, hnc⟩ := hc
      have hf' := (eval_mono_all (g := true) hO (le_max_left n (max na nc)) f _).ok hf
      have hg' := (eval_mono_all (g := true) hO (le_max_left n (max na nc)) g _).ok hg
      rw [← hag (fun w hw => (hfr w hw).2.2.2.2.1)] at hf'
      rw [← hag (fun w hw => (hfr w hw).2.2.2.2.2)] at hg'
      have hna' := (apply_mono_all (g := true) hO
        (le_trans (le_max_left na nc) (le_max_right n (max na nc))) fv xs).ok hna
      have hnc' := (apply_mono_all (g := true) hO
        (le_trans (le_max_right na nc) (le_max_right n (max na nc))) gv xs).ok hnc
      have hl : eval_list O R.program true (max n (max na nc)) (.Env [] (bs ++ zipBinds ws xs)) (ws.map .Variable) =
          .Ok xs :=
        eval_list_vars (forall₂_zip hwx fun w x hm => by
          rw [hlk w (List.of_mem_zip hm).1]; exact lookup_zipBinds hnd hwx w x hm)
      have hev : eval O R.program true (max n (max na nc)) (.Env [] (bs ++ zipBinds ws xs)) (diffNe f g ws) =
          .Ok (.BoolV true) := by
        simp only [diffNe, eval, eval_bool, hf', hg', hl, hna', hnc', hac (max n (max na nc)), Bool.not_false]
      have hh := hTW.holds_of_eval_true hO hev
      have hd := hTW.true_detC (.holds _ _ _) (by simp [Question.IsExt]) (by simpa only [Oracle.answer] using hh)
      have hP : R.program = .Program R.funs R.ctors R.sorts R.interps
          (if R.extEq then .ExtensionalEquality else .NoFunctionEquality) .TotalFunctions := by
        simp [InputRead.program, htot]
      rw [hP] at hd
      obtain ⟨m, hm⟩ := Inox.Complete.ftruth_of_detC_holds hO hR hTW hd
      exact ⟨m, by rw [show (R.addDiff f g ws Ts).program = R.program from rfl, hP]; exact hm⟩

end

/-- A function value of a type of function values, in a program whose functions are total, has a
value at arguments of the types of its parameters. -/
theorem has_of_total {O : Oracle} (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P')
    {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
    {eq : FunctionEquality} {E : List Binding} {Ts : List Ty} {U : Ty} {f : Value}
    (h : O.has_type (.Program fs cs ss is eq .TotalFunctions) (.Env [] E) f (.FunctionType Ts U) = true)
    {xs : List Value} (hxs : O.have_types (.Program fs cs ss is eq .TotalFunctions) (.Env [] E) xs Ts = true) :
    ∃ a, Has O (.Program fs cs ss is eq .TotalFunctions) f xs a := by
  (rw [(hTW.so hO).has_type] at h <;> try twf)
  cases f <;> simp only [Bool.and_eq_true, Bool.false_eq_true] at h
  obtain ⟨-, hterm, -⟩ := h
  have hd := hTW.true_detC (.function_terminates _ _ _ _) (by simp [Question.IsExt])
    (by simpa only [Oracle.answer] using hterm)
  have hr := hd.rhs hTW.consistentC
  simp only [Oracle.rhsWith, decide_eq_true_eq] at hr
  have := hr xs
  simp only [Oracle.answer, hxs, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
  obtain ⟨n, a, ha⟩ := this
  exact ⟨a, n, by rwa [apply_with_answer'] at ha⟩

theorem have_types_sh {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF P) {E : List Binding} :
    ∀ {Ts : List Ty} {xs : List Value}, (∀ T ∈ Ts, Sh P T) → TRL O P Ts xs xs →
    O.have_types P (.Env [] E) xs Ts = true
  | [], [], _, _ => hO.det Oracle.Det.have_types_nil
  | T :: _, x :: _, hT, .cons h t =>
    hTW.have_types_cons_up hO
      ((has_type_sh hO hTW hTW _ T x E (Nat.lt_succ_self _) (hT T List.mem_cons_self)).2 (tr_valTy h))
      (have_types_sh hO hTW (fun U hU => hT U (List.mem_cons_of_mem _ hU)) t)

/-- A definition of whether two function values differ: `¬(f(ws) = g(ws))`, where `f` and `g` are of
the type of function values of parameters of the types `Ts` and of results of the type `U`. -/
structure DiffDef where
  f : Expr
  g : Expr
  ws : List Id
  Ts : List Ty
  U : Ty

/-- The input extended by the definitions `ds`, one after the other. -/
def InputRead.addDiffs (R : InputRead) : List DiffDef → InputRead
  | [] => R
  | d :: ds => (R.addDiff d.f d.g d.ws d.Ts).addDiffs ds

/-- What `inputSolution_addDiff` asks of a definition, in every solution of `R`. -/
def DiffStep (O : Oracle) (R : InputRead) (d : DiffDef) : Prop :=
  (∀ T ∈ d.Ts, Sh R.program T) ∧ Sh R.program d.U ∧ d.ws.Nodup ∧ d.ws.length = d.Ts.length ∧
  (∀ w ∈ d.ws, w ∉ R.vars.map Prod.fst ∧ R.funTys.lookup w = none ∧
    (∀ q ∈ R.query, occurs_free w q = false) ∧
    (∀ p ∈ R.vars, occurs_free_type w (R.tyOf p.1 p.2) = false) ∧
    occurs_free w d.f = false ∧ occurs_free w d.g = false) ∧
  ∀ vs, InputSolution O R vs → ∀ bs, bind_all (R.vars.map Prod.fst) vs = .Ok bs → ∃ n fv gv,
    eval O R.program true n (.Env [] bs) d.f = .Ok fv ∧
    eval O R.program true n (.Env [] bs) d.g = .Ok gv ∧
    ExtV O R.program (.FunctionType d.Ts d.U) fv ∧ ExtV O R.program (.FunctionType d.Ts d.U) gv ∧
    O.ext_equal R.program fv gv = false ∧
    O.has_type R.program (.Env [] bs) fv (.FunctionType d.Ts d.U) = true ∧
    O.has_type R.program (.Env [] bs) gv (.FunctionType d.Ts d.U) = true

/-- `DiffStep` of each definition, in the input extended by those before it. -/
def DiffsOk (O : Oracle) (R : InputRead) : List DiffDef → Prop
  | [] => True
  | d :: ds => DiffStep O R d ∧ DiffsOk O (R.addDiff d.f d.g d.ws d.Ts) ds

/-- Every solution of `R` extends to a solution of `R` extended by definitions of `DiffsOk`, in a
program whose functions are total and that compares functions by their values. -/
theorem inputSolution_addDiffs {O : Oracle} (hO : O.Sound) (hR : O.Respects) (hEC : O.ExtCoherent) :
    ∀ (ds : List DiffDef) {R : InputRead}, O.TypingWF R.program → IsExt R.program → R.total = true →
    DiffsOk O R ds → ∀ {vs : List Value}, InputSolution O R vs →
    ∃ xs, InputSolution O (R.addDiffs ds) (vs ++ xs)
  | [], _, _, _, _, _, _, h => ⟨[], by simpa [InputRead.addDiffs] using h⟩
  | d :: ds, R, hTW, hE, htot, ⟨⟨hTs, hU, hnd, hlen, hfr, hfg⟩, hok⟩, vs, hsol => by
    have hP : R.program = .Program R.funs R.ctors R.sorts R.interps
        (if R.extEq then .ExtensionalEquality else .NoFunctionEquality) .TotalFunctions := by
      simp [InputRead.program, htot]
    obtain ⟨xs, hxs⟩ := inputSolution_addDiff hO hR hTW hEC hE htot hsol hTs hU hnd hlen hfr
      fun bs hbs => by
        obtain ⟨n, fv, gv, hf, hg, hfE, hgE, hne, htf, htg⟩ := hfg vs hsol bs hbs
        refine ⟨n, fv, gv, hf, hg, hfE, hgE, hne, fun xs hx => ?_⟩
        have hh := have_types_sh hO hTW (E := bs) hTs hx
        rw [hP] at htf htg hh
        obtain ⟨a, ha⟩ := has_of_total hO hTW htf hh
        obtain ⟨c, hc⟩ := has_of_total hO hTW htg hh
        exact ⟨⟨a, by rw [hP]; exact ha⟩, c, by rw [hP]; exact hc⟩
    obtain ⟨ys, hys⟩ := inputSolution_addDiffs hO hR hEC ds (R := R.addDiff d.f d.g d.ws d.Ts) hTW hE htot hok hxs
    exact ⟨xs ++ ys, by simpa [InputRead.addDiffs, List.append_assoc] using hys⟩

/-- An input has no solution where its extension by definitions of `DiffsOk` has none. -/
theorem no_solution_of_addDiffs {O : Oracle} (hO : O.Sound) (hR : O.Respects) (hEC : O.ExtCoherent)
    {R : InputRead} (hTW : O.TypingWF R.program) (hE : IsExt R.program) (htot : R.total = true)
    {ds : List DiffDef} (hok : DiffsOk O R ds)
    (h : ∀ vs, ¬ InputSolution O (R.addDiffs ds) vs) : ∀ vs, ¬ InputSolution O R vs :=
  fun _ hsol => let ⟨_, hx⟩ := inputSolution_addDiffs hO hR hEC ds hTW hE htot hok hsol; h _ hx

/-! ## Partial functions: the arguments alone -/

section
variable {O : Oracle}

/-- The input with the variables `ws` of the types `Ts` beside those of `R`, and no other
constraint. -/
def InputRead.addVars (R : InputRead) (ws : List Id) (Ts : List Ty) : InputRead :=
  { R with vars := R.vars ++ ws.zip Ts }

/-- The variables `ws` are none of `R`'s, nor of its functions, and occur free in none of its
constraints and types of variables. -/
def FreshFor (R : InputRead) (ws : List Id) : Prop :=
  ∀ w ∈ ws, w ∉ R.vars.map Prod.fst ∧ R.funTys.lookup w = none ∧
    (∀ q ∈ R.query, occurs_free w q = false) ∧
    (∀ p ∈ R.vars, occurs_free_type w (R.tyOf p.1 p.2) = false)

/-- A solution of `R` extends to one of `R.addVars ws Ts` by values of the types `Ts` of `Sh`
(related to themselves), for fresh variables `ws`, whether or not functions are total. -/
theorem inputSolution_addVars (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {vs : List Value} (hsol : InputSolution O R vs) {ws : List Id} {Ts : List Ty}
    {xs : List Value} (hTs : ∀ T ∈ Ts, Sh R.program T) (hlen : ws.length = Ts.length)
    (hxs : TRL O R.program Ts xs xs) (hfr : FreshFor R ws) {bs : List Binding}
    (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) :
    InputSolution O (R.addVars ws Ts) (vs ++ xs) ∧
      bind_all ((R.addVars ws Ts).vars.map Prod.fst) (vs ++ xs) = .Ok (bs ++ zipBinds ws xs) := by
  obtain ⟨hty, bs0, hbs0, hq⟩ := hsol
  rw [hbs] at hbs0; cases hbs0
  have hxl : xs.length = Ts.length := hxs.length.1
  have hwx : ws.length = xs.length := hlen.trans hxl.symm
  have hids : (R.vars ++ ws.zip Ts).map Prod.fst = R.vars.map Prod.fst ++ ws := by
    rw [List.map_append, List.map_fst_zip (by omega)]
  have hbs' : bind_all ((R.addVars ws Ts).vars.map Prod.fst) (vs ++ xs) =
      .Ok (bs ++ zipBinds ws xs) := by
    simp only [InputRead.addVars]
    rw [hids]
    exact bind_all_append hbs (bind_all_zip hwx)
  refine ⟨⟨?_, bs ++ zipBinds ws xs, hbs', fun q hq' => ?_⟩, hbs'⟩
  · rw [bindsOf_eq hbs']
    simp only [InputRead.addVars, List.map_append]
    refine forall₂_app ?_ ?_
    · rw [bindsOf_eq hbs] at hty
      refine forall₂_imp_mem hty fun v T hT h => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hT
      have heq : O.has_type R.program (.Env [] bs) v (R.tyOf p.1 p.2) =
          O.has_type R.program (.Env [] (bs ++ zipBinds ws xs)) v (R.tyOf p.1 p.2) := by
        have := hTW.respecting _ _ (Inox.Local.sq_has_type_agree (P := R.program) (v := v)
          (T := R.tyOf p.1 p.2) (tys := []) (v1 := bs) (v2 := bs ++ zipBinds ws xs) fun z hz => by
            have hzw : z ∉ ws := fun hm => by rw [(hfr z hm).2.2.2 p hp] at hz; cases hz
            exact (lookup_append_fresh hbs (lookup_zipBinds_not hzw)).symm)
        simpa only [Oracle.answer] using this
      show (Inox.Simplified.OfTy R.ctors R.sorts (sigPlain (R.tyOf p.1 p.2)) v ∧
          O.has_type R.program (.Env [] (bs ++ zipBinds ws xs)) v (R.tyOf p.1 p.2) = true ∧
          isFnTy (R.tyOf p.1 p.2) = false) ∨
        (O.has_type R.program (.Env [] (bs ++ zipBinds ws xs)) v (R.tyOf p.1 p.2) = true ∧
          isFnTy (R.tyOf p.1 p.2) = true)
      rw [← heq]
      exact h
    · have key : ∀ (E : List Binding) {ws : List Id} {Ts : List Ty} {xs : List Value},
          (∀ w ∈ ws, R.funTys.lookup w = none) →
          ws.length = Ts.length → TRL O R.program Ts xs xs → (∀ T ∈ Ts, Sh R.program T) →
          List.Forall₂ (fun v T => (Inox.Simplified.OfTy R.ctors R.sorts (sigPlain T) v ∧
            O.has_type R.program (.Env [] E) v T = true ∧ isFnTy T = false) ∨
            (O.has_type R.program (.Env [] E) v T = true ∧ isFnTy T = true))
            xs ((ws.zip Ts).map fun p => R.tyOf p.1 p.2) := by
        intro E ws
        induction ws with
        | nil => intro Ts xs _ hl hx _; cases Ts <;> simp at hl; cases hx; exact .nil
        | cons w ws ih =>
          intro Ts xs hw hl hx hT
          cases Ts with
          | nil => simp at hl
          | cons T Ts =>
            cases hx with
            | cons h t =>
              simp only [List.zip_cons_cons, List.map_cons]
              have hT1 : Sh R.program T := hT T List.mem_cons_self
              have hty1 : R.tyOf w T = T := by
                simp [InputRead.tyOf, hw w List.mem_cons_self]
              rw [hty1]
              have hv := tr_valTy h
              refine .cons (.inl ⟨?_, ?_, isFnTy_sh hT1⟩)
                (ih (fun w' hw' => hw w' (List.mem_cons_of_mem _ hw')) (by simpa using hl) t
                  fun U hU => hT U (List.mem_cons_of_mem _ hU))
              · rw [sigPlain_sh hT1]
                exact ofTy_of_valTy_erase T _ (by rw [sh_erase hT1]; exact hv)
              · exact (has_type_sh hO hTW hTW _ T _ _ (Nat.lt_succ_self _) hT1).2 hv
      exact key _ (fun w hw => (hfr w hw).2.1) hlen hxs hTs
  · obtain ⟨m, hm⟩ := hq q hq'
    refine ⟨m, ?_⟩
    rw [← (Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).2 q (Nat.lt_succ_self _) m [] _ _
      (agree_append hbs fun w hw => (hfr w hw).2.2.1 q hq')]
    exact hm

/-- What `inputSolution_addVarsL` asks of a definition, in every solution of `R`: as `DiffStep`, where `f` and `g` may have equal values if the types of their parameters have
values. -/
def DiffStepP (O : Oracle) (R : InputRead) (d : DiffDef) : Prop :=
  (∀ T ∈ d.Ts, Sh R.program T) ∧ Sh R.program d.U ∧ d.ws.length = d.Ts.length ∧
  FreshFor R d.ws ∧
  ∀ vs, InputSolution O R vs → ∀ bs, bind_all (R.vars.map Prod.fst) vs = .Ok bs → ∃ n fv gv,
    eval O R.program true n (.Env [] bs) d.f = .Ok fv ∧
    eval O R.program true n (.Env [] bs) d.g = .Ok gv ∧
    ExtV O R.program (.FunctionType d.Ts d.U) fv ∧ ExtV O R.program (.FunctionType d.Ts d.U) gv ∧
    (O.ext_equal R.program fv gv = false ∨ ∃ ys, TRL O R.program d.Ts ys ys) ∧
    O.has_type R.program (.Env [] bs) fv (.FunctionType d.Ts d.U) = true ∧
    O.has_type R.program (.Env [] bs) gv (.FunctionType d.Ts d.U) = true

/-- The input extended by the arguments of the definitions `ds`, one after the other. -/
def InputRead.addVarsL (R : InputRead) : List DiffDef → InputRead
  | [] => R
  | d :: ds => (R.addVars d.ws d.Ts).addVarsL ds

/-- `DiffStepP` of each definition, in the input extended by the arguments of those before it. -/
def DiffsOkP (O : Oracle) (R : InputRead) : List DiffDef → Prop
  | [] => True
  | d :: ds => DiffStepP O R d ∧ DiffsOkP O (R.addVars d.ws d.Ts) ds

/-- The values `xs` of the arguments of the definitions `ds`, after the bindings `bs` of `R`, are
where the values of `f` and `g` differ (`WDiff`), unless these are of one class, one definition after
the other. -/
def DiffsHold (O : Oracle) (R : InputRead) : List DiffDef → List Binding → List Value → Prop
  | [], _, xs => xs = []
  | d :: ds, bs, xs => ∃ ys zs, xs = ys ++ zs ∧ ys.length = d.ws.length ∧
      (∃ n fv gv, eval O R.program true n (.Env [] bs) d.f = .Ok fv ∧
        eval O R.program true n (.Env [] bs) d.g = .Ok gv ∧
        (WDiff O R.program R.total fv gv ys ∨ CSame O R.program (.FunctionType d.Ts d.U) fv gv)) ∧
      DiffsHold O (R.addVars d.ws d.Ts) ds (bs ++ zipBinds d.ws ys) zs

/-- Every solution of `R` extends to a solution of `R` extended by the arguments of definitions
of `DiffsOkP`, where the values of the arguments are where the function values of the
definitions differ if they do, whether or not functions are total. -/
theorem inputSolution_addVarsL (hO : O.Sound) (hEC : O.ExtCoherent) :
    ∀ (ds : List DiffDef) {R : InputRead}, O.TypingWF R.program → IsExt R.program →
    DiffsOkP O R ds → ∀ {vs : List Value}, InputSolution O R vs → ∀ {bs : List Binding},
    bind_all (R.vars.map Prod.fst) vs = .Ok bs →
    ∃ xs, InputSolution O (R.addVarsL ds) (vs ++ xs) ∧ DiffsHold O R ds bs xs
  | [], _, _, _, _, _, h, _, _ => ⟨[], by simpa [InputRead.addVarsL] using h, rfl⟩
  | d :: ds, R, hTW, hE, ⟨⟨hTs, hU, hlen, hfr, hfg⟩, hok⟩, vs, hsol, bs, hbs => by
    obtain ⟨n, fv, gv, hf, hg, hfE, hgE, hne, htf, htg⟩ := hfg vs hsol bs hbs
    have hA := fun T h => argT0_of_sh hO hTW (hTs T h)
    have hR := resT0_of_fo hO hEC (sh_fo hU)
    obtain ⟨ys, hys, hd⟩ : ∃ ys, TRL O R.program d.Ts ys ys ∧
        (WDiff O R.program R.total fv gv ys ∨ CSame O R.program (.FunctionType d.Ts d.U) fv gv) := by
      cases he : O.ext_equal R.program fv gv
      · obtain ⟨ys, hys, hd⟩ := differ_args_partial hO hTW hEC hE hA hR hfE hgE he
        refine ⟨ys, hys, .inl (hd.wdiff fun htot => ?_)⟩
        have hP : R.program = .Program R.funs R.ctors R.sorts R.interps
            (if R.extEq then .ExtensionalEquality else .NoFunctionEquality) .TotalFunctions := by
          simp [InputRead.program, htot]
        have hh := have_types_sh hO hTW (E := bs) hTs hys
        rw [hP] at htf htg hh ⊢
        exact ⟨has_of_total hO hTW htf hh, has_of_total hO hTW htg hh⟩
      · obtain ⟨ys, hys⟩ := hne.resolve_left (by simp [he])
        exact ⟨ys, hys, .inr ((ext_iff_csame hO hTW hEC hE (.fn hA (.res hR)) hfE hgE).1 he)⟩
    obtain ⟨hsol', hbs'⟩ := inputSolution_addVars hO hTW hsol hTs hlen hys hfr hbs
    obtain ⟨zs, hzs, hh⟩ := inputSolution_addVarsL hO hEC ds (R := R.addVars d.ws d.Ts) hTW hE hok
      hsol' hbs'
    refine ⟨ys ++ zs, by simpa [InputRead.addVarsL, List.append_assoc] using hzs,
      ys, zs, rfl, ?_, ⟨n, fv, gv, hf, hg, hd⟩, hh⟩
    rw [hlen]; exact hys.length.1

/-- An input has no solution where its extension by the arguments of definitions of `DiffsOkP`
has none where they are where the function values differ. -/
theorem no_solution_of_addVarsL (hO : O.Sound) (hEC : O.ExtCoherent) {R : InputRead}
    (hTW : O.TypingWF R.program) (hE : IsExt R.program) {ds : List DiffDef} (hok : DiffsOkP O R ds)
    (h : ∀ vs xs bs, bind_all (R.vars.map Prod.fst) vs = .Ok bs → DiffsHold O R ds bs xs →
      ¬ InputSolution O (R.addVarsL ds) (vs ++ xs)) :
    ∀ vs, ¬ InputSolution O R vs := fun vs hsol => by
  obtain ⟨-, bs, hbs, -⟩ := id hsol
  obtain ⟨xs, hx, hh⟩ := inputSolution_addVarsL hO hEC ds hTW hE hok hsol hbs
  exact h vs xs bs hbs hh hx

end

end Inox.Joined
