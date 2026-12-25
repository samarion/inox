/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.NamedLams
public import Inox.NameLets
import all Inox.FEval
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Inputs whose lets are variables

The input `R.nameLet d` has the variable of a let of the constraints of `R` as a variable of its own, a
constraint that it equals the expression that the let binds to it, and the bodies of such lets in their
places. The program may not compare function values: where the variable holds one, no constraint says what it
is, but the link does (`Link.lets`, `fnLets`). Every solution of `R` extends to one of it (`inputSolution_nameLet`), so that `R` has no solution
where it has none (`no_solution_nameLets`). So a lambda that captures the variable of a let captures a
variable of the input, as the lambda of the query captures a constant that the solver defines.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.TypedTerms Inox.FMono

/-- The variable `x` that lets bind to the expression `e`, of the type `T`, whose values are or hold function values
if `fn`. -/
structure NamedLet where
  x : Id
  e : Expr
  T : Ty
  fn : Bool := false

/-- The variable in the place of the lets. -/
def NamedLet.naming (d : NamedLet) : Naming := { x := d.x, lam := d.e, out := true }

/-- The input with the variable of `d`, which equals its expression unless they are or hold function values, in the place of its lets in the
constraints, after their simplifications. -/
def InputRead.nameLet (R : InputRead) (d : NamedLet) : InputRead :=
  { R.addVars [d.x] [d.T] with
    query := (R.query.map fun q => d.naming.lets (R.steppedOf q)) ++
      if d.fn then [] else [.Equals (.Variable d.x) d.e] }

/-- `nameLet` of each of `ds`, one after the other. -/
def InputRead.nameLets (R : InputRead) (ds : List NamedLet) : InputRead := ds.foldl InputRead.nameLet R

/-- The variables of `ds` whose values are or hold function values, with their expressions. -/
def fnLets (ds : List NamedLet) : List (Id × Expr) := (ds.filter (·.fn)).map fun d => (d.x, d.e)

theorem fnLets_cons (d : NamedLet) (ds : List NamedLet) : fnLets (d :: ds) = fnLets [d] ++ fnLets ds := by
  simp only [fnLets, ← List.map_append, ← List.filter_append, List.singleton_append]

/-- The semantics gives the values of the expression of `d`, which are or hold function values, the type of `d`: where functions are partial, one
whose function values are type-checked closures (`typedPart`), and where they are total, the type that the variables of `R` give it
(`hasTyE`), or that of a lambda whose body always has a value (`namedTyOk`). -/
def fnLetTyped (R : InputRead) (d : NamedLet) : Bool :=
  let : ByResults := ⟨false, [], []⟩
  if R.total then
    (hasTyE R.funs R.ctors R.sorts (instL (lamGtU R d.e)) 1000 [] (sideTys R d.e) (sideKnown R noCond d.e)
        (sideCtx R d.e) d.e).any (ebeq d.T) && sameClosed [] d.T d.T && sideVars R d.e &&
      (tcE R.ctors R.sorts (instL (lamGtU R d.e)) [] (sideCtx R d.e) d.e).isSome ||
    match d.e, d.T with
    | .Lambda ps b, .FunctionType Ts U => namedTyOk R ⟨d.x, ps, b, Ts, U⟩
    | _, _ => false
  else typedPart R.ctors R.sorts d.T

/-- The expression of `d` has a value of its type, with function values if `d.fn`, wherever the constraints of `R` hold,
and its variable is fresh for `R`. -/
def nameLetCheck (R : InputRead) (d : NamedLet) : Bool :=
  @sideTy ⟨false, [], []⟩ R noCond d.e d.T && Inox.Lowered.tyEq 1000 (erase d.T) d.T &&
    (if d.fn then fnLetTyped R d else shB R.program d.T && foTy R.sorts (foSorts R.ctors R.sorts) d.T) &&
    !(R.vars.map Prod.fst).contains d.x && (R.funTys.lookup d.x).isNone &&
    R.query.all (fun q => !occurs_free d.x q && !occurs_free d.x (R.steppedOf q)) &&
    R.vars.all (fun q => !occurs_free_type d.x (R.tyOf q.1 q.2))

/-- `nameLetCheck` of each definition, in the input with the variables of those before it. -/
def nameLetsCheck (R : InputRead) : List NamedLet → Bool
  | [] => true
  | d :: ds => nameLetCheck R d && nameLetsCheck (R.nameLet d) ds

section
variable {O : Oracle}

/-- The values of an expression of `fnLetTyped` are of its type. -/
theorem fnLet_typed (hO : O.Sound) (hRsp : O.Respects) {R : InputRead}
    [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) {vs : List Value} (h : InputSolution O R vs) {d : NamedLet}
    (hd : fnLetTyped R d = true) (hE : erase d.T = d.T) {bs : List Binding} (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs)
    {v : Value} {m : Int} (hv : feval noGraph O R.program m (.Env [] bs) d.e = .Ok v) (ht : TCV O R.program d.T v)
    (E : List Binding) : O.has_type R.program (.Env [] E) v d.T = true := by
  unfold fnLetTyped at hd
  extract_lets inst at hd
  split at hd
  swap
  · next hpart =>
    exact typed_of_typedPart hO hTW (by simp [InputRead.program, Inox.Typing.PartialFns, hpart]) hd hE E ht
  next htot =>
  rcases Bool.or_eq_true _ _ ▸ hd with hd | hd
  · simp only [Bool.and_eq_true, Option.any_eq_true] at hd
    obtain ⟨⟨⟨⟨T, hT, hTT⟩, hc⟩, hvs⟩, -⟩ := hd
    obtain rfl := ebeq_sound hTT
    obtain ⟨gt, hgt, hA, hin⟩ := lamGtU_ext (instsOf_ok hO hTW) d.e
    obtain ⟨hV, hB⟩ := sideCtx_ok hO hTW h hbs hvs
    obtain ⟨w, m', hm', hw⟩ := hasTyE_sound (A := .none O) (evalOk_of_sound hO) ⟨_, gtOk_of_instances_ok hgt, hA⟩ _ tyAgree_nil
      (.inl fun _ _ => trivial) _ _ _ d.e bs hT ((lamsOk_none (O := O)).root (.inl fun _ _ => trivial)) rooted_self
      (fun x T a hx ha => (hV x T a hx ha).weak) hB (sideKnown_ok hO hTW h hbs noCond_holds d.e)
      (sideTys_ok hO hTW htot h hbs d.e)
    have hw' := Inox.Complete.feval_of_eval hO hRsp hTW hm'
    have e1 := Inox.Bridge.val_le hO (le_max_left m m') hv
    have e2 := Inox.Bridge.val_le hO (le_max_right m m') hw'
    rw [e1] at e2
    cases e2
    rwa [has_type_sameClosed hTW hc [] E] at hw
  · split at hd
    swap
    · cases hd
    next ps b Ts U he hT =>
    obtain ⟨w, hw, hwt⟩ := named_value hO hRsp hTW h hbs hd
    rw [he, hw m] at hv
    cases hv
    rw [hT]
    exact hwt E

/-- Every solution of `R` extends to one of the input where a variable names a let of `nameLetCheck`: the
variable has the value that the let binds to it. -/
theorem inputSolution_nameLet (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) {R : InputRead}
    [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) {vs : List Value} (h : InputSolution O R vs) {d : NamedLet}
    (hd : nameLetCheck R d = true) {bs : List Binding} (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) :
    ∃ v cs, InputSolution O (R.nameLet d) (vs ++ [v]) ∧
      bind_all ((R.nameLet d).vars.map Prod.fst) (vs ++ [v]) = .Ok (bs ++ cs) ∧
      ∀ cs', LetAt O R.program (bs ++ cs ++ cs') (d.x, d.e) := by
  simp only [nameLetCheck, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    Option.isNone_iff_eq_none] at hd
  obtain ⟨⟨⟨⟨⟨⟨hty, hE⟩, hk⟩, h1⟩, h2⟩, h3⟩, h4⟩ := hd
  have hE := Inox.Lowered.tyEq_eq _ _ _ hE
  let : ByResults := ⟨false, [], []⟩
  obtain ⟨v, m, hv, ht⟩ := side_value hO hRsp hTW h hbs noCond_holds (fun on => by cases on) hty
  have ht := ht.1
  have h1 : d.x ∉ R.vars.map Prod.fst := by simpa using h1
  have hfr : FreshFor R [d.x] := fun w hw => by
    rw [List.mem_singleton.mp hw]; exact ⟨h1, h2, fun q hq => (h3 q hq).1, h4⟩
  obtain ⟨⟨hvs, -⟩, hbs'⟩ := inputSolution_addTyped hTW h (ws := [d.x])
    (Ts := [d.T]) (xs := [v]) rfl
    (.cons ⟨fun hf => by
      rw [sigPlain_erased hE hf]
      exact ofTy_of_valTy_erase d.T _ (by rw [hE]; exact tcv_valTy ht),
      fun E => by
        split at hk
        · exact fnLet_typed hO hRsp hTW h hk hE hbs hv ht E
        · exact (has_type_sh_tcv hO hTW (Bool.and_eq_true_iff.mp hk).1 E v).2 ht⟩ .nil) hfr hbs
  -- the variable and the expression have the value in the extended environment
  have hx : lookup_var (bs ++ zipBinds [d.x] [v]) d.x = .Ok v := by
    rw [lookup_append_of_ne (keys_bind_all hbs _ h1)]
    simp [zipBinds, lookup_var]
  have he : ∀ {n : Int} {cs : List Binding}, m ≤ n → feval noGraph O R.program n (.Env [] (bs ++ cs)) d.e = .Ok v :=
    fun hn => by
      rw [← Inox.FLocal.feval_local (side_agree hbs (@sideTy_vars ⟨false, [], []⟩ _ _ _ _ hty) _) _]
      exact Inox.Bridge.val_le hO hn hv
  refine ⟨v, _, ⟨hvs, _, hbs', fun q hq => ?_⟩, hbs', fun cs' => ⟨m, v, ?_, ?_⟩⟩
  rotate_left
  · exact lookup_append_of_ok hx
  · rw [List.append_assoc]; exact he le_rfl
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
    obtain ⟨n, hn⟩ := stepped_hold hO hEC hRsp hTW h hbs hq0
    replace hn := (ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left n m) _ _).ok hn
    have hN : d.naming.HoldsUp noGraph O R.program [] (bs ++ zipBinds [d.x] [v]) :=
      ⟨m, fun n hn => ⟨v, hx, fun k hk => by
        rcases hk with rfl | hk
        · exact he hn
        · cases hk⟩⟩
    show ∃ n, ftruth noGraph O R.program n _ _ = _
    refine (Naming.lets_truth hO hN _ _).1 ⟨max n m, ?_⟩
    rw [← hn]
    refine ((Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).2 _ (Nat.lt_succ_self _) _ [] _ _
      fun z hz => ?_).symm
    have hzx : z ∉ [d.x] := fun hm => by
      rw [List.mem_singleton.mp hm, (h3 _ hq0).2] at hz; cases hz
    exact (lookup_append_fresh hbs (lookup_zipBinds_not hzx)).symm
  · split at hq
    · cases hq
    next hf =>
    rw [ite_eq_right hf] at hk
    have hfo := (Bool.and_eq_true_iff.mp hk).2
    rw [List.mem_singleton.mp hq]
    refine ⟨m, ?_⟩
    show ftruth noGraph O R.program _ _ _ = _
    rw [ftruthA_leaf _ _ _ _ _ _ rfl, fevalA, he le_rfl, fevalA, env_vars, hx]
    simp only [value_eq_canonD (P := R.program) (T := d.T) hO.toSoundRest hfo (tcv_valTy ht) (tcv_valTy ht), decide_true]
    rfl

theorem nameLetCheck_interps (R : InputRead) (is : List Interpretation) (d : NamedLet) :
    nameLetCheck { R with interps := is } d = nameLetCheck R d := by
  have h : fnLetTyped { R with interps := is } d = fnLetTyped R d := by
    unfold fnLetTyped
    simp only [namedTyOk_interps]
    rfl
  unfold nameLetCheck
  rw [h]
  rfl

theorem nameLetsCheck_interps (is : List Interpretation) : ∀ (ds : List NamedLet) (R : InputRead),
    nameLetsCheck { R with interps := is } ds = nameLetsCheck R ds
  | [], _ => rfl
  | d :: ds, R => by
    simp only [nameLetsCheck, nameLetCheck_interps]
    rw [← nameLetsCheck_interps is ds (R.nameLet d)]
    rfl

theorem nameLets_program : ∀ (ds : List NamedLet) (R : InputRead),
    (R.nameLets ds).program = R.program ∧ (R.nameLets ds).total = R.total
  | [], _ => ⟨rfl, rfl⟩
  | d :: ds, R => nameLets_program ds (R.nameLet d)

theorem nameLets_len : ∀ (ds : List NamedLet) (R : InputRead),
    R.vars.length ≤ (R.nameLets ds).vars.length
  | [], _ => le_rfl
  | d :: ds, R => (show R.vars.length ≤ (R.nameLet d).vars.length by
      simp [InputRead.nameLet, InputRead.addVars]).trans (nameLets_len ds (R.nameLet d))

theorem nameLets_interps (is : List Interpretation) : ∀ (ds : List NamedLet) (R : InputRead),
    InputRead.nameLets { R with interps := is } ds = { R.nameLets ds with interps := is }
  | [], _ => rfl
  | d :: ds, R => nameLets_interps is ds (R.nameLet d)

/-- `R` has no solution, whatever the interpretations of its uninterpreted functions, where the input
with variables in the place of the lets of `nameLetsCheck` has none whose variables of `fnLets` have the values of
their expressions, as those of `ls` do. The function values of the first `n`
variables of `R` are of `CallsTyped`. -/
theorem no_solution_nameLets (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTW : ∀ P, O.TypingWF P) {n : Nat} :
    ∀ (ds : List NamedLet) {R : InputRead} {ls : List (Id × Expr)}, nameLetsCheck R ds = true → n ≤ R.vars.length →
      (∀ (is : List Interpretation), InterpsOk O { R.nameLets ds with interps := is } →
        KeepsAdmitted O ({ R.nameLets ds with interps := is } : InputRead).program →
        ∀ vs, InputRead.CallsTyped O { R.nameLets ds with interps := is } n
            (InputRead.bindsOf { R.nameLets ds with interps := is } vs) →
          (∀ bs, bind_all ((R.nameLets ds).vars.map Prod.fst) vs = .Ok bs → ∀ cs, ∀ p ∈ ls ++ fnLets ds,
            LetAt O ({ R.nameLets ds with interps := is } : InputRead).program (bs ++ cs) p) →
          ¬ InputSolution O { R.nameLets ds with interps := is } vs) →
      ∀ (is : List Interpretation), InterpsOk O { R with interps := is } →
        KeepsAdmitted O ({ R with interps := is } : InputRead).program →
        ∀ vs, InputRead.CallsTyped O { R with interps := is } n
            (InputRead.bindsOf { R with interps := is } vs) →
          (∀ bs, bind_all (R.vars.map Prod.fst) vs = .Ok bs → ∀ cs, ∀ p ∈ ls,
            LetAt O ({ R with interps := is } : InputRead).program (bs ++ cs) p) →
          ¬ InputSolution O { R with interps := is } vs
  | [], _, ls, _, _, h => fun is hit hKA vs hcalls hls =>
    h is hit hKA vs hcalls fun bs hbs cs p hp => hls bs hbs cs p (by
      simpa only [fnLets, List.filter_nil, List.map_nil, List.append_nil] using hp)
  | d :: ds, R, ls, hd, hn, h => fun is hit hKA vs hcalls hls hs => by
    simp only [nameLetsCheck, Bool.and_eq_true] at hd
    obtain ⟨-, bs, hbs, -⟩ := id hs
    obtain ⟨v, cs, hv, hbs', hlet⟩ := inputSolution_nameLet hO hEC hRsp (R := { R with interps := is }) (hTW _) hs
      (d := d) (by rw [nameLetCheck_interps]; exact hd.1) hbs
    have hvars : (R.nameLet d).vars = R.vars ++ [(d.x, d.T)] := rfl
    refine no_solution_nameLets hO hEC hRsp hTW ds (R := R.nameLet d) (ls := ls ++ fnLets [d]) hd.2
      (by rw [hvars, List.length_append]; omega) (fun is hit hKA vs hc hl => h is hit hKA vs hc fun bs hb cs p hp =>
        hl bs hb cs p (by rwa [List.append_assoc, ← fnLets_cons]))
      is ⟨hit.typed, hit.fit⟩ hKA _ ?_ (fun bs2 hbs2 cs2 p hp => ?_) hv
    swap
    · rw [show bs2 = bs ++ cs from (Result.Ok.inj (hbs'.symm.trans hbs2)).symm]
      rcases List.mem_append.mp hp with hp | hp
      · rw [List.append_assoc]; exact hls bs hbs _ p hp
      · obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hp
        obtain rfl := List.mem_singleton.mp (List.mem_filter.mp hd').1
        exact hlet cs2
    rw [show InputRead.bindsOf { R with interps := is } vs = bs from bindsOf_eq hbs] at hcalls
    rw [show InputRead.bindsOf { R.nameLet d with interps := is } (vs ++ [v]) = bs ++ cs from bindsOf_eq hbs']
    refine callsTyped_vars (R := { R with interps := is }) rfl rfl rfl rfl rfl ?_ hbs hcalls
    show (R.nameLet d).vars.take n = R.vars.take n
    rw [hvars, List.take_append_of_le_length hn]

end

end Inox.Joined
