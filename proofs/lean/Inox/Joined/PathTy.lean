/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Foralls
import Inox.Joined.ClosedEnv
import Inox.Lowered.TypingOf
import Inox.Joined.LamTR

/-!
# The values of the selections of components of the variables of the input

An expression of the input that selects components of a variable of the input, of tuples and of
values of datatypes, of a closed type (`pathTy`), has a value of its type, at any fuel.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos

/-- The value of the first field `s` of the fields `fields` of the values `vs` of their types. -/
theorem select_field_typed {O : Oracle} {PW : Program} (hTW : O.TypingWF PW) {P : Program}
    {s : Id} {T : Ty} (hc : closedIn 100 [] T = true) :
    ∀ (fields : List Param) (vs : List Value) (E : List Binding),
      Inox.Lowered.ParamsTyped O P (.Env [] E) vs fields → fieldTy fields s = some T →
      ∃ w, select_field fields vs s = .Ok w ∧ O.has_type P (.Env [] []) w T = true
  | [], _, _, _, h => by simp [fieldTy] at h
  | .Param f t :: ps, [], _, h, _ => by simp [Inox.Lowered.ParamsTyped] at h
  | .Param f t :: ps, v :: vs, E, h, hf => by
    simp only [Inox.Lowered.ParamsTyped] at h
    unfold fieldTy at hf
    by_cases hfs : f = s
    · subst hfs
      simp only [if_true, Option.some.injEq] at hf
      subst hf
      exact ⟨v, by simp [select_field], has_type_closedC hTW hc h.1⟩
    · rw [if_neg hfs] at hf
      obtain ⟨w, hw, hwT⟩ := select_field_typed hTW hc ps vs _ h.2 hf
      exact ⟨w, by simp [select_field, hfs, hw], hwT⟩

/-- The component `i` of the values `vs` of the types `ts`. -/
theorem nth_typed {Q : Value → Ty → Prop} :
    ∀ (vs : List Value) (ts : List Ty), List.Forall₂ Q vs ts → ∀ (i : Int) (T : Ty), 1 ≤ i →
      ts[(i - 1).toNat]? = some T → ∃ w, nth vs i = .Ok w ∧ Q w T
  | [], [], _, i, T, _, h => by simp at h
  | v :: vs, t :: ts, .cons hv hvs, i, T, hi, h => by
    by_cases h1 : i = 1
    · subst h1
      simp only [sub_self, Int.toNat_zero, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨v, by simp [nth], hv⟩
    · have h2 : (i - 1).toNat = ((i - 1) - 1).toNat + 1 := by omega
      rw [h2, List.getElem?_cons_succ] at h
      obtain ⟨w, hw, hwT⟩ := nth_typed vs ts hvs (i - 1) T (by omega) h
      exact ⟨w, by rw [nth, dif_neg h1]; exact hw, hwT⟩

theorem closedTy_some {T T' : Ty} (h : pathClosedTy T = some T') : T = T' ∧ closedIn 100 [] T = true := by
  unfold pathClosedTy at h
  split at h
  · cases h; exact ⟨rfl, ‹_›⟩
  · cases h

/-- An expression of the input that selects components of a variable of the input, of a closed
type (`pathTy`), has a value of its type in the closed environment, at any fuel, where the variables
of the input of closed types have values of their types. -/
theorem pathTy_eval {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {bs : List Binding}
    (hV : ∀ x T0, R.vars.lookup x = some T0 → closedIn 100 [] (R.tyOf x T0) = true →
      ∃ v, lookup_var bs x = .Ok v ∧ O.has_type R.program (.Env [] []) v (R.tyOf x T0) = true) :
    ∀ n e T, pathTy R n e = some T → closedIn 100 [] T = true ∧
      ∃ v, (∀ A G fuel, fevalA A G O R.program fuel (.Env [] bs) e = .Ok v) ∧
        O.has_type R.program (.Env [] []) v T = true
  | 0, _, _, h => by simp [pathTy] at h
  | n + 1, e, T, h => by
    unfold pathTy at h
    split at h
    · next x =>
      cases hx : R.vars.lookup x with
      | none => simp [hx] at h
      | some T0 =>
        simp only [hx, Option.bind_some] at h
        obtain ⟨rfl, hc⟩ := closedTy_some h
        obtain ⟨v, hv, hvT⟩ := hV x T0 hx hc
        exact ⟨hc, v, fun A G fuel => by simpa [fevalA, env_vars] using hv, hvT⟩
    · next a i =>
      split at h
      · next ts hts =>
        split at h
        · next hi =>
          cases hT : ts[(i - 1).toNat]? with
          | none => simp only [hT, Option.bind_none] at h; cases h
          | some T1 =>
            simp only [hT, Option.bind_some] at h
            obtain ⟨rfl, hc⟩ := closedTy_some h
            obtain ⟨-, va, hva, hvaT⟩ := pathTy_eval hO hTW hV n a _ hts
            obtain ⟨vs, rfl, hvs⟩ := (Inox.Lowered.has_type_tuple hO hTW).mp hvaT
            obtain ⟨w, hw, hwT⟩ := nth_typed vs ts hvs i T1 hi hT
            exact ⟨hc, w, fun A G fuel => by simp [fevalA, hva A G fuel, hw], hwT⟩
        · cases h
      · cases h
    · next a s =>
      split at h
      · next d hd =>
        cases hT : pathSelTy R.ctors d s with
        | none => simp [hT] at h
        | some T1 =>
          simp only [hT, Option.bind_some] at h
          obtain ⟨rfl, hc⟩ := closedTy_some h
          obtain ⟨-, va, hva, hvaT⟩ := pathTy_eval hO hTW hV n a _ hd
          have hvaT' : O.has_type (.Program R.funs R.ctors R.sorts R.interps
              (if R.extEq then .ExtensionalEquality else .NoFunctionEquality) .PartialFunctions)
              (.Env [] []) va (.ADTType d []) = true := hvaT
          obtain ⟨c, tps, vs, c0, fields, s0, tparams, inv, eq, rfl, hlc, -, -, hpt, -⟩ :=
            (Inox.Lowered.has_type_adt hO hTW).mp hvaT'
          rw [show env_types (Env.Env [] []) = [] from rfl, bind_types_nil] at hpt
          -- the field has the type of the field of every constructor of the sort
          have hmem := Inox.Joined.lookup_ctor_mem' hlc
          unfold pathSelTy at hT
          split at hT
          · next k hk =>
            split at hT
            · next T2 hT2 =>
              split at hT
              · next hall =>
                cases hT
                have hf := List.all_eq_true.mp hall _ hmem
                simp only [pathCtorSort, pathCtorFields, bne_self_eq_false, Bool.false_or,
                  Option.any_eq_true] at hf
                obtain ⟨T3, hT3, hTe⟩ := hf
                cases Inox.Lowered.tyEq_eq _ _ _ hTe
                obtain ⟨w, hw, hwT⟩ := select_field_typed hTW hc fields vs [] hpt hT3
                refine ⟨hc, w, fun A G fuel => ?_, hwT⟩
                simp only [fevalA, hva A G fuel]; simp [InputRead.program, hlc, hw]
              · cases hT
            · cases hT
          · cases hT
      · cases h
    · cases h

/-- What `piGuardCall1` accepts: a call of a typing symbol whose argument `piGuardArg` accepts. -/
theorem piGuardCall1_inv {hd : Id → Id → Bool} {hp : Id → Expr → Bool} {e : Expr}
    (he : piGuardCall1 hd hp e = true) :
    ∃ g tps s, e = .FunctionInvocation g tps [s] ∧ piGuardArg hd hp g s = true := by
  cases e with
  | FunctionInvocation g tps args =>
    rcases args with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp [piGuardCall1] at he
    · exact ⟨g, tps, a, rfl, by simpa [piGuardCall1] using he⟩
    · simp [piGuardCall1] at he
  | _ => simp [piGuardCall1] at he

theorem piGuardArg_inv {hd : Id → Id → Bool} {hp : Id → Expr → Bool} {g : Id} {s : Expr}
    (h : piGuardArg hd hp g s = true) :
    (∃ y, s = .Variable y ∧ hd g y = true) ∨ hp g s = true := by
  unfold piGuardArg at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · cases s <;> simp only [Bool.false_eq_true] at h
    exact .inl ⟨_, rfl, h⟩
  · exact .inr h

theorem iteTrue_inv {e t : Expr} (h : iteTrue e = some t) :
    ∃ e2, e = .IfExpr (.BooleanLiteral true) t e2 := by
  unfold iteTrue at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · cases h

/-- A conditional on `true` evaluates as its branch. -/
theorem fevalA_ite_true {A : Asm} {G : Graph} {O : Oracle} {P : Program} {n : Int} {env : Env}
    (t e2 : Expr) : fevalA A G O P n env (.IfExpr (.BooleanLiteral true) t e2) = fevalA A G O P n env t := by
  simp [fevalA, feval_boolA]

/-- A call of a function that the graph answers, at an argument of the value `u`, is the answer
at `u`. -/
theorem feval_graph_call_arg {A : Asm} {G : Graph} {O : Oracle} {P : Program} {f : Id} {s : Expr}
    {g : List Value → Result Value} (hG : G f = some g) {n : Int} (hn : ¬n ≤ 0)
    {env : Env} {u : Value} (hs : fevalA A G O P n env s = .Ok u) (tps : List Ty) :
    fevalA A G O P n env (.FunctionInvocation f tps [s]) = g [u] := by
  simp only [fevalA, feval_listA, hs]
  unfold fcallA
  simp only [dif_neg hn, hG]

/-- The conjuncts of a condition. -/
def condsOf : Expr → List Expr
  | .And es => es
  | a => [a]

theorem self_mem_condsOf {a : Expr} (h : ∀ es, a = .And es → False) : a ∈ condsOf a := by
  cases a <;> simp_all [condsOf]

/-- The conjuncts that `hd` accepts of the conditions of the assumptions of `q` that `guardStrip`
removes, at most `n` deep, and those of the conditions of negated implications. -/
def guardsOf (hd : Expr → Bool) : Nat → Expr → List Expr
  | 0, _ => []
  | n + 1, e => match e with
    | .Assume a b => (condsOf a).filter hd ++ guardsOf hd n b
    | .Not (.Implies a b) => (condsOf a).filter hd ++ guardsOf hd n b
    | _ => []

/-- Where each of finitely many expressions eventually holds, they all eventually do. -/
theorem ev_all {Q : Int → Expr → Prop} :
    ∀ l : List Expr, (∀ e ∈ l, ∃ N : Int, ∀ m, N ≤ m → Q m e) →
      ∃ N : Int, ∀ m, N ≤ m → ∀ e ∈ l, Q m e
  | [], _ => ⟨0, fun _ _ _ h => by cases h⟩
  | e :: l, h => by
    obtain ⟨N1, h1⟩ := h e (List.mem_cons_self ..)
    obtain ⟨N2, h2⟩ := ev_all l fun e' he' => h e' (List.mem_cons_of_mem _ he')
    refine ⟨max N1 N2, fun m hm e' he' => ?_⟩
    rcases List.mem_cons.mp he' with rfl | he'
    · exact h1 m (le_trans (le_max_left _ _) hm)
    · exact h2 m (le_trans (le_max_right _ _) hm) e' he'

/-- The variable of the input of an expression of the input that selects components of a
variable of the input (`pathTy`), and the path of the selections of the query of its lowering
(`SelStep`): a component of a tuple is the component of the lowered tuple, and a field `f` of a
value of a sort is the field of the constructor of Logos that `K` matches with the first
constructor of the sort, at the index of `f` among the fields of that constructor, where `K`
matches every constructor of the sort. -/
def selPathOf (R : InputRead) (K : Id → Option Id) (D : List Data) : Nat → Expr →
    Option (Id × List SelStep)
  | 0, _ => none
  | n + 1, e => match e with
    | .Variable x => some (x, [])
    | .TupleSelect a i =>
      if 1 ≤ i then (selPathOf R K D n a).map fun (x, ps) => (x, ps ++ [.tup (i - 1).toNat])
      else none
    | .ADTSelector a f => match pathTy R n a, selPathOf R K D n a with
      | some (.ADTType s []), some (x, ps) =>
        match R.ctors.find? (fun k => pathCtorSort k == s) with
        | some (.Constructor c0 _ _) => match lookup_ctor R.ctors c0, K c0 with
          | .Ok (.Constructor _ _ fs), some c' => match findCtor D c' with
            | some (d, i, _) =>
              if R.ctors.all (fun | .Constructor c1 s1 _ => s1 != s || (K c1).isSome) then
                some (x, ps ++ [.adt d.name i ((fs.map paramName).idxOf f)])
              else none
            | none => none
          | _, _ => none
        | none => none
      | _, _ => none
    | _ => none

theorem selPathV_append {D : List Data} : ∀ (ps qs : List SelStep) (w w' : Value),
    SelPathV D (ps ++ qs) w w' → ∃ m, SelPathV D ps w m ∧ SelPathV D qs m w'
  | [], _, w, _, h => ⟨w, rfl, h⟩
  | .tup j :: ps, qs, w, w', h => by
    obtain ⟨ws, w1, hw, hj, hr⟩ := h
    obtain ⟨m, h1, h2⟩ := selPathV_append ps qs w1 w' hr
    exact ⟨m, ⟨ws, w1, hw, hj, h1⟩, h2⟩
  | .adt s i j :: ps, qs, w, w', h => by
    obtain ⟨c, vs, d, fs, w1, hw, hc, hd, hj, hr⟩ := h
    obtain ⟨m, h1, h2⟩ := selPathV_append ps qs w1 w' hr
    exact ⟨m, ⟨c, vs, d, fs, w1, hw, hc, hd, hj, h1⟩, h2⟩

theorem lowerVs_getElem? {K : Id → Option Id} : ∀ (vs : List Value) (j : Nat),
    (lowerVs cd K vs)[j]? = (vs[j]?).map (lowerV cd K)
  | [], _ => by simp [lowerVs]
  | v :: vs, 0 => by simp [lowerVs]
  | v :: vs, j + 1 => by simp [lowerVs, lowerVs_getElem? vs j]

theorem select_field_idx : ∀ {fs : List Param} {vs : List Value} {f : Id} {u : Value},
    select_field fs vs f = .Ok u → vs[(fs.map paramName).idxOf f]? = some u
  | [], _, _, _, h => by simp [select_field] at h
  | .Param g _ :: fs, [], f, u, h => by simp [select_field] at h
  | .Param g _ :: fs, w :: vs, f, u, h => by
    simp only [select_field] at h
    split at h
    · next he =>
      subst he
      cases h
      simp [paramName]
    · next he =>
      have := select_field_idx h
      simp only [List.map_cons, paramName, List.idxOf_cons, beq_iff_eq, he, ↓reduceIte,
        List.getElem?_cons_succ]
      exact this

/-- The lowering of the value of an expression of the input that selects components of a
variable of the input is the value down the path of selections of `selPathOf` from the lowering
of the value of the variable. -/
theorem selPath_low {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {K : Id → Option Id} {D : List Data} (hD : DataOk D)
    (hK : ∀ c d c', K c = some c' → K d = some c' → c = d) {bs : List Binding}
    (hV : ∀ x T0, R.vars.lookup x = some T0 → closedIn 100 [] (R.tyOf x T0) = true →
      ∃ v, lookup_var bs x = .Ok v ∧ O.has_type R.program (.Env [] []) v (R.tyOf x T0) = true) :
    ∀ n p T x ps, pathTy R n p = some T → selPathOf R K D n p = some (x, ps) →
      ∃ bv, lookup_var bs x = .Ok bv ∧ ∀ u,
        (∀ A G fuel, fevalA A G O R.program fuel (.Env [] bs) p = .Ok u) →
        ∀ w1, SelPathV D ps (lowerV cd K bv) w1 → w1 = lowerV cd K u
  | 0, _, _, _, _, h, _ => by simp [pathTy] at h
  | n + 1, p, T, x, ps, hT, hs => by
    cases p with
    | Variable y =>
      simp only [selPathOf, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨h1, h2⟩ := hs
      subst h1; subst h2
      simp only [pathTy] at hT
      cases hx : R.vars.lookup y with
      | none => simp [hx] at hT
      | some T0 =>
        simp only [hx, Option.bind_some] at hT
        obtain ⟨-, hc⟩ := closedTy_some hT
        obtain ⟨v, hv, -⟩ := hV y T0 hx hc
        refine ⟨v, hv, fun u hu w1 hw1 => ?_⟩
        have h0 : lookup_var bs y = .Ok u := by
          simpa [fevalA, env_vars] using hu (fun _ _ _ => none) (fun _ => none) 0
        rw [hv] at h0
        cases h0
        exact hw1
    | TupleSelect a i =>
      simp only [selPathOf] at hs
      by_cases hi : 1 ≤ i
      swap
      · simp [hi] at hs
      rw [if_pos hi] at hs
      cases ha : selPathOf R K D n a with
      | none => simp [ha] at hs
      | some xp =>
        obtain ⟨x0, ps0⟩ := xp
        simp only [ha, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨h1, h2⟩ := hs
        subst h1; subst h2
        simp only [pathTy] at hT
        cases hts : pathTy R n a with
        | none => simp [hts] at hT
        | some Ta =>
          cases Ta with
          | TupleType ts =>
            obtain ⟨bv, hbv, hlow⟩ := selPath_low hO hTW hD hK hV n a _ x0 ps0 hts ha
            obtain ⟨-, va, hva, hvaT⟩ := pathTy_eval hO hTW hV n a _ hts
            obtain ⟨vs, rfl, -⟩ := (Inox.Lowered.has_type_tuple hO hTW).mp hvaT
            refine ⟨bv, hbv, fun u hu w1 hw1 => ?_⟩
            obtain ⟨m, hm1, hm2⟩ := selPathV_append ps0 _ _ _ hw1
            have hm := hlow _ hva m hm1
            subst hm
            obtain ⟨ws, w2, hws, hj, hr⟩ := hm2
            simp only [lowerV, Value.TupleV.injEq] at hws
            subst hws
            have hr' : w1 = w2 := hr
            subst hr'
            have h0 := hu (fun _ _ _ => none) (fun _ => none) 0
            simp only [fevalA, hva] at h0
            obtain ⟨-, hu'⟩ := nth_spec vs i u h0
            rw [lowerVs_getElem?, hu', Option.map_some, Option.some.injEq] at hj
            exact hj.symm
          | _ => simp [hts] at hT
    | ADTSelector a f =>
      simp only [selPathOf] at hs
      cases hpa : pathTy R n a with
      | none => simp [hpa] at hs
      | some Ta =>
      cases Ta with
      | ADTType s targs =>
        cases targs with
        | cons => simp [hpa] at hs
        | nil =>
        cases ha : selPathOf R K D n a with
        | none => simp [hpa, ha] at hs
        | some xp =>
        obtain ⟨x0, ps0⟩ := xp
        simp only [hpa, ha] at hs
        cases hk : R.ctors.find? (fun k => pathCtorSort k == s) with
        | none => simp [hk] at hs
        | some k =>
        obtain ⟨c0, s0, fs00⟩ := k
        simp only [hk] at hs
        cases hlc0 : lookup_ctor R.ctors c0 with
        | Ok k0 =>
          obtain ⟨c0', s0', fs⟩ := k0
          cases hK0 : K c0 with
          | none => simp [hlc0, hK0] at hs
          | some c' =>
          cases hfc : findCtor D c' with
          | none => simp [hlc0, hK0, hfc] at hs
          | some r =>
          obtain ⟨d, i, fq⟩ := r
          simp only [hlc0, hK0, hfc] at hs
          split at hs
          swap
          · cases hs
          next hall =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨h1, h2⟩ := hs
          subst h1; subst h2
          obtain ⟨bv, hbv, hlow⟩ := selPath_low hO hTW hD hK hV n a _ x0 ps0 hpa ha
          obtain ⟨-, va, hva, hvaT⟩ := pathTy_eval hO hTW hV n a _ hpa
          have hvaT' : O.has_type (.Program R.funs R.ctors R.sorts R.interps
              (if R.extEq then .ExtensionalEquality else .NoFunctionEquality) .PartialFunctions)
              (.Env [] []) va (.ADTType s []) = true := hvaT
          obtain ⟨c, tps, vs, c1, fields, s1, tparams, inv, eq, rfl, hlc, -, -, -, -⟩ :=
            (Inox.Lowered.has_type_adt hO hTW).mp hvaT'
          refine ⟨bv, hbv, fun u hu w1 hw1 => ?_⟩
          obtain ⟨m, hm1, hm2⟩ := selPathV_append ps0 _ _ _ hw1
          have hm := hlow _ hva m hm1
          subst hm
          obtain ⟨c2, vs2, d2, fs2, w2, hw2, hc2, hd2, hj, hr⟩ := hm2
          have hr' : w1 = w2 := hr
          subst hr'
          simp only [lowerV, Value.ADTV.injEq] at hw2
          obtain ⟨hc2e, -, hvs2⟩ := hw2
          subst hvs2
          -- the constructor of the value is matched, as all those of its sort are
          obtain ⟨hmem, sk, fk, hk1⟩ := Inox.Simplified.lookup_ctor_mem hlc
          injection hk1 with hk1a hk1b hk1c
          subst hk1a
          have hKc := List.all_eq_true.mp hall _ hmem
          simp only [bne_self_eq_false, Bool.false_or] at hKc
          obtain ⟨c3, hc3⟩ := Option.isSome_iff_exists.mp hKc
          rw [hc3, Option.getD_some] at hc2e
          have hdd := data_eq_of_name hD.nodup (findCtor_spec hc2).1 (findCtor_spec hfc).1 hd2
          subst hdd
          have he := (findCtor_spec hc2).2.symm.trans (findCtor_spec hfc).2
          simp only [Option.some.injEq, Prod.mk.injEq] at he
          have hc3' := hc3
          rw [hc2e, he.1] at hc3'
          have hcc := hK _ _ _ hc3' hK0
          subst hcc
          rw [hlc] at hlc0
          simp only [Result.Ok.injEq, Constructor.Constructor.injEq] at hlc0
          obtain ⟨-, -, hfs⟩ := hlc0
          subst hfs
          have h0 := hu (fun _ _ _ => none) (fun _ => none) 0
          simp only [fevalA, hva] at h0
          simp only [InputRead.program, hlc] at h0
          rw [lowerVs_getElem?, select_field_idx h0, Option.map_some, Option.some.injEq] at hj
          exact hj.symm
        | _ => simp [hlc0] at hs
      | _ => simp [hpa] at hs
    | _ => simp [selPathOf] at hs

end Inox.Joined
