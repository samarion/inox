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
places. Every solution of `R` extends to one of it (`inputSolution_nameLet`), so that `R` has no solution
where it has none (`no_solution_nameLets`). So a lambda that captures the variable of a let captures a
variable of the input, as the lambda of the query captures a constant that the solver defines.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.TypedTerms Inox.FMono

/-- The variable `x` that lets bind to the expression `e`, of the type `T`. -/
structure NamedLet where
  x : Id
  e : Expr
  T : Ty

/-- The variable in the place of the lets. -/
def NamedLet.naming (d : NamedLet) : Naming := { x := d.x, lam := d.e, out := true }

/-- The input with the variable of `d`, which equals its expression, in the place of its lets in the
constraints, after their simplifications. -/
def InputRead.nameLet (R : InputRead) (d : NamedLet) : InputRead :=
  { R.addVars [d.x] [d.T] with
    query := (R.query.map fun q => d.naming.lets (R.steppedOf q)) ++ [.Equals (.Variable d.x) d.e] }

/-- `nameLet` of each of `ds`, one after the other. -/
def InputRead.nameLets (R : InputRead) (ds : List NamedLet) : InputRead := ds.foldl InputRead.nameLet R

/-- The expression of `d` has a value of its type, one without functions, wherever the constraints of `R` hold,
and its variable is fresh for `R`. -/
def nameLetCheck (R : InputRead) (d : NamedLet) : Bool :=
  @sideTy ⟨false, [], []⟩ R noCond d.e d.T && Inox.Lowered.tyEq 1000 (erase d.T) d.T &&
    shB R.program d.T && foTy R.sorts (foSorts R.ctors R.sorts) d.T && !isFnTy d.T &&
    !(R.vars.map Prod.fst).contains d.x && (R.funTys.lookup d.x).isNone &&
    R.query.all (fun q => !occurs_free d.x q && !occurs_free d.x (R.steppedOf q)) &&
    R.vars.all (fun q => !occurs_free_type d.x (R.tyOf q.1 q.2))

/-- `nameLetCheck` of each definition, in the input with the variables of those before it. -/
def nameLetsCheck (R : InputRead) : List NamedLet → Bool
  | [] => true
  | d :: ds => nameLetCheck R d && nameLetsCheck (R.nameLet d) ds

section
variable {O : Oracle}

/-- Every solution of `R` extends to one of the input where a variable names a let of `nameLetCheck`: the
variable has the value that the let binds to it. -/
theorem inputSolution_nameLet (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) {R : InputRead}
    [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) {vs : List Value} (h : InputSolution O R vs) {d : NamedLet}
    (hd : nameLetCheck R d = true) {bs : List Binding} (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) :
    ∃ v cs, InputSolution O (R.nameLet d) (vs ++ [v]) ∧
      bind_all ((R.nameLet d).vars.map Prod.fst) (vs ++ [v]) = .Ok (bs ++ cs) := by
  simp only [nameLetCheck, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    Option.isNone_iff_eq_none] at hd
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hty, hE⟩, hsh⟩, hfo⟩, hfn⟩, h1⟩, h2⟩, h3⟩, h4⟩ := hd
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
      fun E => (has_type_sh_tcv hO hTW hsh E v).2 ht⟩ .nil) hfr hbs
  -- the variable and the expression have the value in the extended environment
  have hx : lookup_var (bs ++ zipBinds [d.x] [v]) d.x = .Ok v := by
    rw [lookup_append_of_ne (keys_bind_all hbs _ h1)]
    simp [zipBinds, lookup_var]
  have he : ∀ {n : Int}, m ≤ n → feval noGraph O R.program n (.Env [] (bs ++ zipBinds [d.x] [v])) d.e = .Ok v :=
    fun hn => by
      rw [← Inox.FLocal.feval_local (side_agree hbs (@sideTy_vars ⟨false, [], []⟩ _ _ _ _ hty) _) _]
      exact Inox.Bridge.val_le hO hn hv
  refine ⟨v, _, ⟨hvs, _, hbs', fun q hq => ?_⟩, hbs'⟩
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
  · rw [List.mem_singleton.mp hq]
    refine ⟨m, ?_⟩
    show ftruth noGraph O R.program _ _ _ = _
    rw [ftruthA_leaf _ _ _ _ _ _ rfl, fevalA, he le_rfl, fevalA, env_vars, hx]
    simp only [value_eq_canonD (P := R.program) (T := d.T) hO.toSoundRest hfo (tcv_valTy ht) (tcv_valTy ht), decide_true]
    rfl

theorem nameLetCheck_interps (R : InputRead) (is : List Interpretation) (d : NamedLet) :
    nameLetCheck { R with interps := is } d = nameLetCheck R d := rfl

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
with variables in the place of the lets of `nameLetsCheck` has none. The function values of the first `n`
variables of `R` are of `CallsTyped`. -/
theorem no_solution_nameLets (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTW : ∀ P, O.TypingWF P) {n : Nat} :
    ∀ (ds : List NamedLet) {R : InputRead}, nameLetsCheck R ds = true → n ≤ R.vars.length →
      (∀ (is : List Interpretation), InterpsOk O { R.nameLets ds with interps := is } →
        KeepsAdmitted O ({ R.nameLets ds with interps := is } : InputRead).program →
        ∀ vs, InputRead.CallsTyped O { R.nameLets ds with interps := is } n
            (InputRead.bindsOf { R.nameLets ds with interps := is } vs) →
          ¬ InputSolution O { R.nameLets ds with interps := is } vs) →
      ∀ (is : List Interpretation), InterpsOk O { R with interps := is } →
        KeepsAdmitted O ({ R with interps := is } : InputRead).program →
        ∀ vs, InputRead.CallsTyped O { R with interps := is } n
            (InputRead.bindsOf { R with interps := is } vs) →
          ¬ InputSolution O { R with interps := is } vs
  | [], _, _, _, h => h
  | d :: ds, R, hd, hn, h => fun is hit hKA vs hcalls hs => by
    simp only [nameLetsCheck, Bool.and_eq_true] at hd
    obtain ⟨-, bs, hbs, -⟩ := id hs
    obtain ⟨v, cs, hv, hbs'⟩ := inputSolution_nameLet hO hEC hRsp (R := { R with interps := is }) (hTW _) hs
      (d := d) (by rw [nameLetCheck_interps]; exact hd.1) hbs
    have hvars : (R.nameLet d).vars = R.vars ++ [(d.x, d.T)] := rfl
    refine no_solution_nameLets hO hEC hRsp hTW ds (R := R.nameLet d) hd.2
      (by rw [hvars, List.length_append]; omega) h is ⟨hit.typed, hit.fit⟩ hKA _ ?_ hv
    rw [show InputRead.bindsOf { R with interps := is } vs = bs from bindsOf_eq hbs] at hcalls
    rw [show InputRead.bindsOf { R.nameLet d with interps := is } (vs ++ [v]) = bs ++ cs from bindsOf_eq hbs']
    refine callsTyped_vars (R := { R with interps := is }) rfl rfl rfl rfl rfl ?_ hbs hcalls
    show (R.nameLet d).vars.take n = R.vars.take n
    rw [hvars, List.take_append_of_le_length hn]

end

end Inox.Joined
