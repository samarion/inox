/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Reached.Sound

/-!
# The functions whose calls give values

The calls of the functions that `totalFns` accepts, such as the typing functions of the datatypes
with refined type arguments, give values at every value of the type of their parameter
(`total_call`): their bodies give values wherever their parameter has one (`totR_eval`), given
that the calls at the fields of the parameter do, by induction on the size of the value. Their
calls are then among those whose guards imply that they give values (`inv_totalCalls`).
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Model
open Inox.Semantics
open Inox.FMono

set_option linter.unusedSectionVars false

variable [FunTyping] [FunCodes]

section Total

variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

theorem noRealB_sound {T : Ty} (h : noRealB T = true) : NoReal T := by
  cases T <;> simp_all [noRealB, NoReal]

theorem realFree_of {D : List Data} (h : realFreeB D = true) : RealFree D := by
  intro d hd c hc f hf
  simp only [realFreeB, List.all_eq_true] at h
  exact noRealB_sound (h d hd c hc f hf)

theorem ev_mono (hO : O.Sound) {n m : Int} (hnm : n ≤ m) {env : Env} {e : Expr} {r : Value}
    (h : feval G O P n env e = .Ok r) : feval G O P m env e = .Ok r :=
  (feval_mono_all hO hnm e env).ok h

theorem select_field_get : ∀ (fs : List (Id × Ty)) (vs : List Value) (j : Nat) (x : Id) (T : Ty)
    (w : Value), (fs.map Prod.fst).Nodup → fs.length = vs.length → fs[j]? = some (x, T) →
    vs[j]? = some w → select_field (fs.map fun f => Param.Param f.1 f.2) vs x = .Ok w
  | [], _, _, _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, hl, _, _ => by simp at hl
  | (y, U) :: fs, v :: vs, 0, x, T, w, _, _, hf, hv => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hf hv
    obtain ⟨rfl, rfl⟩ := hf
    subst hv
    simp [select_field]
  | (y, U) :: fs, v :: vs, j + 1, x, T, w, hnd, hl, hf, hv => by
    simp only [List.getElem?_cons_succ] at hf hv
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hxy : y ≠ x := by
      intro hyx
      subst hyx
      exact hnd.1 (List.mem_map.mpr ⟨(y, T), List.mem_of_getElem? hf, rfl⟩)
    simp only [List.map_cons, select_field]
    rw [dite_eq_right_iff.mpr (fun h => absurd h hxy)]
    exact select_field_get fs vs j x T w hnd.2 (by simpa using hl) hf hv

theorem intLit_ty {Γ : List (Id × Ty)} {b : Expr} {T : Ty} (hb : isIntLit b = true)
    (h : HasTy D S Γ b T) : T = .IntegerType := by
  cases b <;> simp [isIntLit] at hb
  cases h; rfl

/-- The selection of a field of the value `v` of `x`, of the constructor of the field, is the
value of the field, of its type. -/
theorem sel_eval (hS : SigOk D S) (hPD : ProgData D P) {x s : Id} {env : Env} {v : Value}
    {k : Id} {vs : List Value} (hx : lookup_var (env_vars env) x = .Ok v)
    (hvk : v = .ADTV k [] vs) {dn : Id} (hv : HasV D v (.ADTType dn []))
    (hks : selOfCtor D k s = true) {T : Ty} {d : Data} {i j : Nat}
    (hfs : findSel D s = some (d, i, j, T)) :
    ∃ w ∈ vs, (∀ n, feval G O P n env (.ADTSelector (.Variable x) s) = .Ok w) ∧ HasV D w T := by
  subst hvk
  obtain ⟨c', vs', d', i', fs', hv', hc', hname, hvs⟩ := hasV_data hv
  cases hv'
  simp only [selOfCtor, hc', hfs, Bool.and_eq_true, beq_iff_eq] at hks
  obtain ⟨hdn, rfl⟩ := hks
  obtain ⟨hd', hi'⟩ := findCtor_spec hc'
  obtain ⟨hd, c, fs, hi, hj⟩ := findSel_spec hfs
  have hdd : d' = d := data_eq_of_name hS.data.nodup hd' hd hdn
  subst hdd
  rw [hi'] at hi
  cases hi
  have hlen : fs'.length = vs.length := by simpa using hvs.length_eq.symm
  obtain ⟨w, hw⟩ : ∃ w, vs[j]? = some w := by
    have hjl : j < fs'.length := (List.getElem?_eq_some_iff.mp hj).1
    exact ⟨vs[j]'(hlen ▸ hjl), List.getElem?_eq_getElem _⟩
  have hnd : (fs'.map Prod.fst).Nodup := by
    have := sels_nodup hS.data hd'
    exact (List.nodup_flatMap.mp this).1 _ (List.mem_of_getElem? hi')
  have hwT : HasV D w T := by
    have h1 := List.forall₂_iff_get.mp hvs
    have hjv : j < vs.length := (List.getElem?_eq_some_iff.mp hw).1
    have := h1.2 j hjv (by simpa [hlen] using hjv)
    simp only [List.get_eq_getElem, List.getElem_map] at this
    rw [(List.getElem?_eq_some_iff.mp hw).2, (List.getElem?_eq_some_iff.mp hj).2] at this
    exact this
  refine ⟨w, List.mem_of_getElem? hw, fun n => ?_, hwT⟩
  cases P with
  | Program fns cs ss is eqs ft =>
  obtain ⟨⟨ps, hlc, hps⟩, _⟩ := hPD.1 k d' i' fs' hc'
  rw [fevalA]
  simp only [fevalA, hx, hlc]
  rw [select_field_params hps]
  exact select_field_get fs' vs j s T w hnd hlen hj hw


theorem totR_intLit {fs : List Id} {x : Id} {c : Option Id} {b : Expr} (hb : isIntLit b = true) :
    totR D fs x c b = true := by
  cases b <;> simp_all [isIntLit, totR]

theorem isVarOf_eq {x : Id} {a : Expr} (h : isVarOf x a = true) : a = .Variable x := by
  cases a <;> simp_all [isVarOf]

theorem ctorTest_eq {g a : Expr} {k : Id} (h : ctorTest g = some (a, k)) :
    g = .IsConstructor a k := by
  cases g <;> simp_all [ctorTest]

theorem oneArg_eq {args : List Expr} {a : Expr} (h : oneArg args = some a) : args = [a] := by
  match args, h with
  | [_], h => simp_all [oneArg]

theorem andA_eval (hO : O.Sound) {env : Env} : ∀ {es : List Expr},
    (∀ e ∈ es, ∃ n b, feval G O P n env e = .Ok (.BoolV b)) →
      ∃ n b, feval_andA (asmC G O P) G O P n env es = .Ok (.BoolV b)
  | [], _ => ⟨0, true, by rw [feval_andA]⟩
  | e :: es, h => by
    obtain ⟨n0, b, he⟩ := h e (List.Mem.head _)
    obtain ⟨n1, b', hr⟩ := andA_eval hO (es := es) fun e' he' => h e' (List.mem_cons_of_mem _ he')
    refine ⟨max n0 n1, b && b', ?_⟩
    rw [feval_andA]
    simp only [feval_boolA, ev_mono hO (le_max_left n0 n1) he]
    cases b
    · rfl
    · simpa using (andA_mono hO (le_max_right n0 n1) hr)
where
  andA_mono (hO : O.Sound) {n m : Int} (hnm : n ≤ m) {es : List Expr} {r : Value}
      (h : feval_andA (asmC G O P) G O P n env es = .Ok r) :
      feval_andA (asmC G O P) G O P m env es = .Ok r := by
    have := ev_mono (G := G) (O := O) (P := P) hO hnm (env := env) (e := .And es) (r := r)
      (by rw [fevalA]; exact h)
    rw [fevalA] at this
    exact this

theorem orA_eval (hO : O.Sound) {env : Env} : ∀ {es : List Expr},
    (∀ e ∈ es, ∃ n b, feval G O P n env e = .Ok (.BoolV b)) →
      ∃ n b, feval_orA (asmC G O P) G O P n env es = .Ok (.BoolV b)
  | [], _ => ⟨0, false, by rw [feval_orA]⟩
  | e :: es, h => by
    obtain ⟨n0, b, he⟩ := h e (List.Mem.head _)
    obtain ⟨n1, b', hr⟩ := orA_eval hO (es := es) fun e' he' => h e' (List.mem_cons_of_mem _ he')
    refine ⟨max n0 n1, b || b', ?_⟩
    rw [feval_orA]
    simp only [feval_boolA, ev_mono hO (le_max_left n0 n1) he]
    cases b
    · have := ev_mono (G := G) (O := O) (P := P) hO (le_max_right n0 n1) (env := env)
        (e := .Or es) (r := .BoolV b') (by rw [fevalA]; exact hr)
      rw [fevalA] at this
      simpa using this
    · rfl

set_option maxHeartbeats 2000000 in
theorem andCtx_eq {x : Id} {es : List Expr} {k : Id} (h : andCtx x es = some k) :
    ∃ rest, es = .IsConstructor (.Variable x) k :: rest := by
  unfold andCtx at h
  split at h
  · next y k' _ =>
    split at h
    · next hy => cases h; simp only [beq_iff_eq] at hy; subst hy; exact ⟨_, rfl⟩
    · cases h
  · cases h

theorem orCtx_eq {x : Id} {es : List Expr} {k : Id} (h : orCtx x es = some k) :
    ∃ rest, es = .Not (.IsConstructor (.Variable x) k) :: rest := by
  unfold orCtx at h
  split at h
  · next y k' _ =>
    split at h
    · next hy => cases h; simp only [beq_iff_eq] at hy; subst hy; exact ⟨_, rfl⟩
    · cases h
  · cases h

/-- The test of a constructor on the variable `x`, of the value `v` of its type. -/
theorem isCons_var_eval {x : Id} {A : Ty} {env : Env} {v : Value}
    (hx : lookup_var (env_vars env) x = .Ok v) (hv : HasV D v A) {k : Id}
    (h : HasTy D S [(x, A)] (.IsConstructor (.Variable x) k) .BooleanType) :
    ∃ k' vs, v = .ADTV k' [] vs ∧ ∀ n,
      feval G O P n env (.IsConstructor (.Variable x) k) = .Ok (.BoolV (decide (k = k'))) := by
  cases h with
  | isCons hck hxT =>
    cases hxT with
    | var hl _ =>
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hl
      subst hl
      obtain ⟨k', vs, _, _, _, rfl, _, _, _⟩ := hasV_data hv
      exact ⟨k', vs, rfl, fun n => by rw [fevalA]; simp only [fevalA, hx]⟩

/-- A body that `totR` accepts gives a value of its type, where its parameter has a value of its
type, of the constructor that `c` names, if it names one, and where the calls of the functions
`fs` at the fields of that value give values. -/
theorem totR_eval (hO : O.Sound) (hS : SigOk D S) (hPD : ProgData D P) {fs : List Id} {x : Id}
    {A : Ty} {env : Env} {v : Value} (hx : lookup_var (env_vars env) x = .Ok v) (hv : HasV D v A)
    (hcall : ∀ s ∈ S, s.name ∈ fs → ∀ k vs, v = .ADTV k [] vs → ∀ w ∈ vs, ∀ B,
      s.params.map Prod.snd = [B] → HasV D w B →
      ∃ n r, fcall G O P n s.name [] (env_types env) [w] = .Ok r ∧ HasV D r s.ret)
    {Γ : List (Id × Ty)} {e : Expr} {T : Ty} (h : HasTy D S Γ e T) :
    Γ = [(x, A)] → ∀ c, totR D fs x c e = true → (∀ k, c = some k → ∃ vs, v = .ADTV k [] vs) →
      ∃ n r, feval G O P n env e = .Ok r ∧ HasV D r T := by
  induction h
  case var Γ y T hl _ =>
    intro hΓ c ht _
    simp only [totR, beq_iff_eq] at ht
    subst ht hΓ
    simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hl
    subst hl
    exact ⟨0, v, by rw [fevalA]; exact hx, hv⟩
  case int Γ i => intro _ _ _ _; exact ⟨0, .IntV i, by rw [fevalA], trivial⟩
  case bool Γ b => intro _ _ _ _; exact ⟨0, .BoolV b, by rw [fevalA], trivial⟩
  case ite Γ g a b T hg _ _ ihg iha ihb =>
    intro hΓ c ht hc
    simp only [totR] at ht
    cases hct : ctorTest g with
    | some p =>
      obtain ⟨a', k⟩ := p
      rw [hct] at ht
      simp only [Bool.and_eq_true] at ht
      obtain ⟨⟨hxa, hta⟩, htb⟩ := ht
      have hg' := ctorTest_eq hct
      subst hg'
      have ha' := isVarOf_eq hxa
      subst ha'
      -- the value of `x` is of a constructor
      cases hg with
      | isCons hck hxT =>
        cases hxT with
        | var hl _ =>
          subst hΓ
          simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hl
          subst hl
          obtain ⟨k', vs, _, _, _, rfl, _, _, _⟩ := hasV_data hv
          by_cases hk : k = k'
          · subst hk
            obtain ⟨n, r, he, hr⟩ := iha rfl (some k) hta (fun k0 h0 => by
              cases h0; exact ⟨vs, rfl⟩)
            refine ⟨n, r, ?_, hr⟩
            rw [fevalA]
            simp only [feval_boolA, fevalA, hx, decide_true, dite_true]
            exact he
          · obtain ⟨n, r, he, hr⟩ := ihb rfl c htb hc
            refine ⟨n, r, ?_, hr⟩
            rw [fevalA]
            simp only [feval_boolA, fevalA, hx, hk, decide_false]
            exact he
    | none =>
      rw [hct] at ht
      simp only [Bool.and_eq_true] at ht
      obtain ⟨⟨htg, hta⟩, htb⟩ := ht
      obtain ⟨n0, rg, hge, hgr⟩ := ihg hΓ c htg hc
      obtain ⟨bg, rfl⟩ : ∃ bg, rg = .BoolV bg := by
        cases rg <;> first | exact ⟨_, rfl⟩ | exact hgr.elim
      cases bg
      · obtain ⟨n1, r, he, hr⟩ := ihb hΓ c htb hc
        refine ⟨max n0 n1, r, ?_, hr⟩
        rw [fevalA]
        simp only [feval_boolA, ev_mono hO (le_max_left n0 n1) hge]
        exact ev_mono hO (le_max_right n0 n1) he
      · obtain ⟨n1, r, he, hr⟩ := iha hΓ c hta hc
        refine ⟨max n0 n1, r, ?_, hr⟩
        rw [fevalA]
        simp only [feval_boolA, ev_mono hO (le_max_left n0 n1) hge, dite_true]
        exact ev_mono hO (le_max_right n0 n1) he
  case and Γ es hes ih =>
    intro hΓ c ht hc
    simp only [totR, Bool.or_eq_true, List.all_eq_true] at ht
    rcases ht with ht | ht
    swap
    · split at ht
      · next k hct =>
          obtain ⟨rest, rfl⟩ := andCtx_eq hct
          subst hΓ
          obtain ⟨k', vs, hvk, hge⟩ := isCons_var_eval (G := G) (O := O) (P := P) hx hv
            (hes _ (List.Mem.head _))
          by_cases hk : k = k'
          · subst hk
            obtain ⟨n, b, hb⟩ := andA_eval (G := G) (O := O) (P := P) (env := env) hO
              (es := rest) fun e he => by
                have hm : e ∈ Expr.IsConstructor (.Variable x) k :: rest :=
                  List.mem_cons_of_mem _ he
                obtain ⟨n, r, hr, hrT⟩ := ih e hm rfl (some k)
                  (List.all_eq_true.mp ht ⟨e, hm⟩ (List.mem_attach _ _))
                  (fun k0 h0 => by cases h0; exact ⟨vs, hvk⟩)
                obtain ⟨b, rfl⟩ : ∃ b, r = .BoolV b := by
                  cases r <;> first | exact ⟨_, rfl⟩ | exact hrT.elim
                exact ⟨n, b, hr⟩
            refine ⟨n, .BoolV b, ?_, trivial⟩
            rw [fevalA, feval_andA]
            simp only [feval_boolA, hge, decide_true, dite_true]
            exact hb
          · refine ⟨0, .BoolV false, ?_, trivial⟩
            rw [fevalA, feval_andA]
            simp only [feval_boolA, hge, hk, decide_false]
            rfl
      · cases ht
    obtain ⟨n, b, hb⟩ := andA_eval (G := G) (O := O) (P := P) (env := env) hO (es := es)
      fun e he => by
        obtain ⟨n, r, hr, hrT⟩ := ih e he hΓ c (ht ⟨e, he⟩ (List.mem_attach _ _)) hc
        obtain ⟨b, rfl⟩ : ∃ b, r = .BoolV b := by
          cases r <;> first | exact ⟨_, rfl⟩ | exact hrT.elim
        exact ⟨n, b, hr⟩
    exact ⟨n, .BoolV b, by rw [fevalA]; exact hb, trivial⟩
  case or Γ es hes ih =>
    intro hΓ c ht hc
    simp only [totR, Bool.or_eq_true, List.all_eq_true] at ht
    rcases ht with ht | ht
    swap
    · split at ht
      · next k hct =>
          obtain ⟨rest, rfl⟩ := orCtx_eq hct
          subst hΓ
          have hgT := hes _ (List.Mem.head _)
          cases hgT with
          | not hgT =>
          obtain ⟨k', vs, hvk, hge⟩ := isCons_var_eval (G := G) (O := O) (P := P) hx hv hgT
          by_cases hk : k = k'
          · subst hk
            obtain ⟨n, b, hb⟩ := orA_eval (G := G) (O := O) (P := P) (env := env) hO
              (es := rest) fun e he => by
                have hm : e ∈ Expr.Not (.IsConstructor (.Variable x) k) :: rest :=
                  List.mem_cons_of_mem _ he
                obtain ⟨n, r, hr, hrT⟩ := ih e hm rfl (some k)
                  (List.all_eq_true.mp ht ⟨e, hm⟩ (List.mem_attach _ _))
                  (fun k0 h0 => by cases h0; exact ⟨vs, hvk⟩)
                obtain ⟨b, rfl⟩ : ∃ b, r = .BoolV b := by
                  cases r <;> first | exact ⟨_, rfl⟩ | exact hrT.elim
                exact ⟨n, b, hr⟩
            refine ⟨n, .BoolV b, ?_, trivial⟩
            rw [fevalA, feval_orA]
            simp only [feval_boolA, fevalA, hge, decide_true]
            exact hb
          · refine ⟨0, .BoolV true, ?_, trivial⟩
            rw [fevalA, feval_orA]
            simp only [feval_boolA, fevalA, hge, hk, decide_false]
            rfl
      · cases ht
    obtain ⟨n, b, hb⟩ := orA_eval (G := G) (O := O) (P := P) (env := env) hO (es := es)
      fun e he => by
        obtain ⟨n, r, hr, hrT⟩ := ih e he hΓ c (ht ⟨e, he⟩ (List.mem_attach _ _)) hc
        obtain ⟨b, rfl⟩ : ∃ b, r = .BoolV b := by
          cases r <;> first | exact ⟨_, rfl⟩ | exact hrT.elim
        exact ⟨n, b, hr⟩
    exact ⟨n, .BoolV b, by rw [fevalA]; exact hb, trivial⟩
  case not Γ a _ iha =>
    intro hΓ c ht hc
    simp only [totR] at ht
    obtain ⟨n, r, hr, hrT⟩ := iha hΓ c ht hc
    obtain ⟨b, rfl⟩ : ∃ b, r = .BoolV b := by
      cases r <;> first | exact ⟨_, rfl⟩ | exact hrT.elim
    exact ⟨n, .BoolV !b, by rw [fevalA]; simp only [feval_boolA, hr], trivial⟩
  case lt Γ a b _ _ iha ihb =>
    intro hΓ c ht hc
    simp only [totR, Bool.and_eq_true] at ht
    obtain ⟨n0, ra, ha, hra⟩ := iha hΓ c ht.2 hc
    obtain ⟨n1, rb, hb, hrb⟩ := ihb hΓ c (totR_intLit ht.1) hc
    obtain ⟨i, rfl⟩ : ∃ i, ra = .IntV i := by
      cases ra <;> first | exact ⟨_, rfl⟩ | exact hra.elim
    obtain ⟨j, rfl⟩ : ∃ j, rb = .IntV j := by
      cases rb <;> first | exact ⟨_, rfl⟩ | exact hrb.elim
    exact ⟨max n0 n1, .BoolV (decide (i < j)), by
      rw [fevalA, ev_mono hO (le_max_left n0 n1) ha, ev_mono hO (le_max_right n0 n1) hb]; rfl,
      trivial⟩
  case gt Γ a b _ _ iha ihb =>
    intro hΓ c ht hc
    simp only [totR, Bool.and_eq_true] at ht
    obtain ⟨n0, ra, ha, hra⟩ := iha hΓ c ht.2 hc
    obtain ⟨n1, rb, hb, hrb⟩ := ihb hΓ c (totR_intLit ht.1) hc
    obtain ⟨i, rfl⟩ : ∃ i, ra = .IntV i := by
      cases ra <;> first | exact ⟨_, rfl⟩ | exact hra.elim
    obtain ⟨j, rfl⟩ : ∃ j, rb = .IntV j := by
      cases rb <;> first | exact ⟨_, rfl⟩ | exact hrb.elim
    exact ⟨max n0 n1, .BoolV (decide (j < i)), by
      rw [fevalA, ev_mono hO (le_max_left n0 n1) ha, ev_mono hO (le_max_right n0 n1) hb]; rfl,
      trivial⟩
  case le Γ a b _ _ iha ihb =>
    intro hΓ c ht hc
    simp only [totR, Bool.and_eq_true] at ht
    obtain ⟨n0, ra, ha, hra⟩ := iha hΓ c ht.2 hc
    obtain ⟨n1, rb, hb, hrb⟩ := ihb hΓ c (totR_intLit ht.1) hc
    obtain ⟨i, rfl⟩ : ∃ i, ra = .IntV i := by
      cases ra <;> first | exact ⟨_, rfl⟩ | exact hra.elim
    obtain ⟨j, rfl⟩ : ∃ j, rb = .IntV j := by
      cases rb <;> first | exact ⟨_, rfl⟩ | exact hrb.elim
    exact ⟨max n0 n1, .BoolV (!decide (j < i)), by
      rw [fevalA, ev_mono hO (le_max_left n0 n1) ha, ev_mono hO (le_max_right n0 n1) hb]; rfl,
      trivial⟩
  case ge Γ a b _ _ iha ihb =>
    intro hΓ c ht hc
    simp only [totR, Bool.and_eq_true] at ht
    obtain ⟨n0, ra, ha, hra⟩ := iha hΓ c ht.2 hc
    obtain ⟨n1, rb, hb, hrb⟩ := ihb hΓ c (totR_intLit ht.1) hc
    obtain ⟨i, rfl⟩ : ∃ i, ra = .IntV i := by
      cases ra <;> first | exact ⟨_, rfl⟩ | exact hra.elim
    obtain ⟨j, rfl⟩ : ∃ j, rb = .IntV j := by
      cases rb <;> first | exact ⟨_, rfl⟩ | exact hrb.elim
    exact ⟨max n0 n1, .BoolV (!decide (i < j)), by
      rw [fevalA, ev_mono hO (le_max_left n0 n1) ha, ev_mono hO (le_max_right n0 n1) hb]; rfl,
      trivial⟩
  case isCons Γ a k d i fs' _ ha iha =>
    intro hΓ c ht hc
    simp only [totR] at ht
    obtain ⟨n, r, hr, hrT⟩ := iha hΓ c (by rw [isVarOf_eq ht]; simp [totR]) hc
    obtain ⟨k', vs, _, _, _, rfl, _, _, _⟩ := hasV_data hrT
    exact ⟨n, .BoolV (decide (k = k')), by rw [fevalA]; simp only [hr], trivial⟩
  case sel Γ a s d i j T hs ha _ =>
    intro hΓ c ht hc
    simp only [totR, selOfVar, Bool.and_eq_true] at ht
    obtain ⟨hxa, hck⟩ := ht
    have ha' := isVarOf_eq hxa
    subst ha'
    cases hcc : c with
    | none => rw [hcc] at hck; cases hck
    | some k =>
      rw [hcc] at hck
      obtain ⟨vs, hvk⟩ := hc k hcc
      cases ha with
      | var hl _ =>
        subst hΓ
        simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hl
        subst hl
        obtain ⟨w, _, he, hw⟩ := sel_eval (G := G) (O := O) hS hPD hx hvk hv hck hs
        exact ⟨0, w, he 0, hw⟩
  case invoke Γ s args hfind hlen hargs hprop _ =>
    intro hΓ c ht hc
    simp only [totR, Bool.and_eq_true, List.isEmpty_nil, true_and, List.contains_iff_mem] at ht
    obtain ⟨hfs, ho⟩ := ht
    cases hoa : oneArg args with
    | none => rw [hoa] at ho; cases ho
    | some a =>
      rw [hoa] at ho
      have hargs' := oneArg_eq hoa
      subst hargs'
      simp only [selOfVar] at ho
      cases a with
      | ADTSelector a0 sl =>
        simp only [Bool.and_eq_true] at ho
        obtain ⟨hxa, hck⟩ := ho
        have ha' := isVarOf_eq hxa
        subst ha'
        cases hcc : c with
        | none => rw [hcc] at hck; cases hck
        | some k =>
          rw [hcc] at hck
          obtain ⟨vs, hvk⟩ := hc k hcc
          obtain ⟨B, hB⟩ : ∃ B, s.params.map Prod.snd = [B] := by
            match hps : s.params.map Prod.snd, hlen with
            | [B], _ => exact ⟨B, rfl⟩
            | [], h => simp [← List.length_map (f := Prod.snd), hps] at h
            | _ :: _ :: _, h => simp [← List.length_map (f := Prod.snd), hps] at h
          have harg := hargs (.ADTSelector (.Variable x) sl, B) (by rw [hB]; simp)
          cases harg with
          | sel hs hxT =>
            cases hxT with
            | var hl _ =>
              subst hΓ
              simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hl
              subst hl
              obtain ⟨w, hwm, he, hwB⟩ := sel_eval (G := G) (O := O) hS hPD hx hvk hv hck hs
              obtain ⟨n, r, hr, hrT⟩ := hcall s (findSig_spec hfind).1 hfs k vs hvk w hwm B hB hwB
              refine ⟨n, r, ?_, hrT⟩
              rw [fevalA]
              simp only [feval_listA, he n]
              exact hr
      | _ => simp at ho
  all_goals
    intro _ _ ht _
    first
      | (simp only [totR, Bool.and_eq_true] at ht; cases intLit_ty ht.1 (by assumption); done)
      | (simp [totR] at ht; done)


theorem totalFns_spec {eqs : List Equation} {f : Id} (h : f ∈ totalFns D eqs) :
    ∃ e ∈ eqs, (sigOf e).name = f ∧ totEq D (totalFns D eqs) e = true := by
  simp only [totalFns] at h ⊢
  generalize List.foldl _ _ _ = fs at h ⊢
  split at h
  · next hall =>
    rw [if_pos hall]
    obtain ⟨e, he, hb⟩ := List.any_eq_true.mp (List.all_eq_true.mp hall f h)
    simp only [Bool.and_eq_true, beq_iff_eq] at hb
    exact ⟨e, he, hb.1, hb.2⟩
  · cases h

theorem sizeOf_field {v w : Value} {k : Id} {vs : List Value} (hv : v = .ADTV k [] vs)
    (hw : w ∈ vs) : sizeOf w < sizeOf v := by
  subst hv
  have := List.sizeOf_lt_of_mem hw
  simp only [Value.ADTV.sizeOf_spec]
  omega

/-- The calls of the functions that `totalFns` accepts give values of their types at the values
of the types of their parameters. -/
theorem total_call (hO : O.Sound) (hS : SigOk D S) (hP : ProgTy G O D S P) {eqs : List Equation}
    (hE : ∀ e ∈ eqs, EqBody G P D S e) {fs : List Id}
    (hfs : ∀ f ∈ fs, ∃ e ∈ eqs, (sigOf e).name = f ∧ totEq D fs e = true) :
    ∀ (N : Nat) (v : Value), sizeOf v < N → ∀ s ∈ S, s.name ∈ fs → ∀ B,
      s.params.map Prod.snd = [B] → HasV D v B → ∀ tenv,
      ∃ n r, fcall G O P n s.name [] tenv [v] = .Ok r ∧ HasV D r s.ret
  | 0, _, h, _, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | N + 1, v, hN, s, hs, hfn, B, hB, hv, tenv => by
    obtain ⟨e, he, hname, htot⟩ := hfs s.name hfn
    obtain ⟨hes, hbody, hty, -, -, -⟩ := hE e he
    have hse : sigOf e = s := sig_eq_of_name hS.nodup hes hs hname
    subst hse
    simp only [totEq] at htot
    split at htot
    · next x A hps =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at htot
      rw [hps] at hB
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hB
      subst hB
      have hx : lookup_var (env_vars (Env.Env (bind_types [] [] tenv) [.Binding x v])) x =
          .Ok v := by
        simp [lookup_var, env_vars]
      obtain ⟨n0, r, hr, hrT⟩ := totR_eval (G := G) (O := O) (P := P) hO hS hP.2.1 hx hv
        (fun s' hs' hfn' k vs hvk w hw B' hB' hwB' =>
          total_call hO hS hP hE hfs N w (by have := sizeOf_field hvk hw; omega) s' hs' hfn' B'
            hB' hwB' _)
        hty (by rw [hps]) none htot.2 (fun _ h => by cases h)
      refine ⟨max n0 0 + 1, r, ?_, hrT⟩
      rw [fcall_body hbody (by omega), hps]
      simp only [List.map_cons, List.map_nil, bind_all]
      exact ev_mono hO (by omega) hr
    · cases htot

/-- The calls of `totalCall` give values, whatever their guards. -/
theorem inv_totalCall (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {eqs : List Equation} (hE : ∀ e ∈ eqs, EqBody G P D S e) (hR : realFreeB D = true)
    {M : SmtModel} (hw : model_wf M) {q : SmtTerm × SmtTerm}
    (hq : totalCall D S (totalFns D eqs) q = true) : Called G O P D S M q.2 := by
  obtain ⟨g, c⟩ := q
  simp only [totalCall, Bool.and_eq_true] at hq
  obtain ⟨-, hq⟩ := hq
  split at hq
  · next h u =>
    obtain ⟨s, hs, hq1⟩ := List.any_eq_true.mp hq
    clear hq
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hq1
    obtain ⟨⟨hfn, rfl⟩, hq2⟩ := hq1
    split at hq2
    · next x A hps =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hq2
      obtain ⟨⟨hnr, hut⟩, hne⟩ := hq2
      have hfA : FragTy D A := hS.params s hs (x, A) (by rw [hps]; exact .head _)
      have hT := hty.1 M u hw hne
      rw [hut] at hT
      obtain ⟨v, hv, hvu⟩ := typed_inv1 hS.data (realFree_of hR) hfA (noRealB_sound hnr) hT.1 hT.2
      obtain ⟨e, he, hname, htot⟩ := totalFns_spec hfn
      obtain ⟨hes, -, -, -, -, -⟩ := hE e he
      have hse : sigOf e = s := sig_eq_of_name hS.nodup hes hs hname
      have hprop : s.prop = false := by
        subst hse
        simp only [totEq] at htot
        split at htot
        · simp only [Bool.and_eq_true, Bool.not_eq_true'] at htot
          exact htot.1
        · cases htot
      obtain ⟨n, r, hr, -⟩ := total_call hO hS hP hE (fun f hf => totalFns_spec hf)
        (sizeOf v + 1) v (Nat.lt_succ_self _) s hs hfn A (by rw [hps]; rfl) hv []
      refine ⟨s, hs, [u], [v], rfl, by simp [hvu], ?_, n, r, .inl ⟨hprop, hr⟩⟩
      rw [hps]
      exact .cons hv .nil
    · simp at hq2
  · simp at hq

/-- The calls of `totalCalls` give values, whatever their guards. -/
theorem inv_totalCalls {r : TermSteps} (hO : O.Sound) (hty : LogosTyping) (hP : ProgTy G O (dataOf r) (sigsR r) P)
    (hS : SigOk (dataOf r) (sigsR r)) (hE : ∀ e ∈ funEqs r, EqBody G P (dataOf r) (sigsR r) e)
    {M : SmtModel} (hw : model_wf M) (cands : List (SmtTerm × SmtTerm)) :
    Inv G O P (dataOf r) (sigsR r) M (totalCalls r cands) := by
  intro q hq _
  unfold totalCalls at hq
  split at hq
  · next hR => exact inv_totalCall hO hty hS hP hE hR hw (List.mem_filter.mp hq).2
  · cases hq

theorem inv_append {J K : List (SmtTerm × SmtTerm)} {M : SmtModel}
    (hJ : Inv G O P D S M J) (hK : Inv G O P D S M K) : Inv G O P D S M (J ++ K) := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact hJ q h
  · exact hK q h

/-- The binding of `foldOf` holds. -/
theorem foldOf_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P)
    {eqs : List Equation} (hE : ∀ e ∈ eqs, EqBody G P D S e) (hR : realFreeB D = true)
    {Γ : List (Id × Ty)} {env : Env} {p : Paths} {M : SmtModel} (hM : Ctx G O P D S Γ env p M)
    {d : Term} {b : (native_String × SmtType × SmtTerm) × (Term × Term)}
    (h : foldOf p.eqs D S (totalFns D eqs) d = some b)
    (hd : __smtx_model_eval M (__eo_to_smt d) = SmtValue.Boolean true) :
    (Unreserved b.1.1 ∧ plainHead b.1.2.2 = true) ∧
      M.values (model_key b.1.1 b.1.2.1) = __smtx_model_eval M b.1.2.2 := by
  unfold foldOf at h
  split at h
  · next v rhsE =>
    split at h
    · next s T rhsS hdb =>
      obtain ⟨a, -, ha⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨e, -, he⟩ := List.exists_of_findSome?_eq_some ha
      split at he
      · dsimp only at he
        split at he
        · next hc =>
          cases he
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨⟨⟨⟨_, hne⟩, hrl⟩, htot⟩, hg⟩ := hc
          have hdef := defBinding_sound hty hM.wf hdb hd
          have hJ : Inv G O P D S M [(SmtTerm.Boolean true, .Apply (smtHead (lhsOf e))
              (__eo_to_smt a))] := by
            intro q hq _
            cases List.mem_singleton.mp hq
            exact inv_totalCall hO hty hS hP hE hR hM.wf htot
          have heq := guardedEq0_sound hO hty hS hP hM hJ hg
          simp only [__smtx_model_eval, __smtx_model_eval_imp] at heq
          rw [eval_eq_veq (by rw [(hty.1 M _ hM.wf hne).1]; exact hrl)] at heq
          simp [native_veq, __smtx_model_eval_not, __smtx_model_eval_or, native_or, native_not] at heq
          refine ⟨⟨hdef.1.1, rfl⟩, ?_⟩
          rw [hdef.2]
          exact heq.symm
        · cases he
      · cases he
    · cases h
  · cases h

/-- A clause of `foldedE` has the value of the clause with the definitions in place. -/
theorem eval_of_foldedE {r : TermSteps} (hO : O.Sound) (hty : LogosTyping)
    (hS : SigOk (dataOf r) (sigsR r)) (hP : ProgTy G O (dataOf r) (sigsR r) P)
    (hE : ∀ e ∈ funEqs r, EqBody G P (dataOf r) (sigsR r) e) {Γ : List (Id × Ty)} {env : Env}
    {M : SmtModel} (hM : Ctx G O P (dataOf r) (sigsR r) Γ env (pathsOf r) M)
    {assums : List Term} (hsub : extend r.base r.fresh ⊆ assums) (hsat : Satisfies M assums)
    {q : Term × SmtTerm × Term} (hq : q ∈ foldedE r) :
    __smtx_model_eval M (__eo_to_smt q.1) = __smtx_model_eval M q.2.1 := by
  unfold foldedE at hq
  dsimp only at hq
  split at hq
  · cases hq
  · next hc =>
    have hR : realFreeB (dataOf r) = true := by
      cases h : realFreeB (dataOf r) <;> simp_all
    simp only [List.mem_flatMap] at hq
    obtain ⟨⟨defs, cs⟩, _, hq⟩ := hq
    dsimp only at hq
    split at hq
    · cases hq
    · simp only [List.mem_map, List.mem_filter] at hq
      obtain ⟨c', ⟨_, hnb⟩, rfl⟩ := hq
      refine (eval_subst2 ?_ hnb).symm
      intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hb
        obtain ⟨d, hd, hf⟩ := List.mem_filterMap.mp hf
        simp only [List.mem_filter, Std.HashSet.contains_ofList, List.contains_iff_mem] at hd
        exact foldOf_sound hO hty hS hP hE hR hM hf (hsat.2 d (hsub hd.2))
      · obtain ⟨d, hd, hb⟩ := List.mem_filterMap.mp hb
        simp only [List.mem_filter, Std.HashSet.contains_ofList, List.contains_iff_mem] at hd
        exact defBinding_sound hty hsat.1 hb (hsat.2 d (hsub hd.2))

end Total

end Inox.Bridge
