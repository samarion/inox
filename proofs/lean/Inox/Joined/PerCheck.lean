/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.AlwaysValued
import Inox.Joined.ExtFo
import Inox.Joined.LetVals

/-!
# Expressions that take functions with the same results to the same results

`sameB P GT Γ e` checks that where the classes of the codes go by results, the values of `e` in
environments of values of one class are of one class (`evalSame_of_check`): evaluation keeps the
relation of functions by their results (`per_eval`), given what `Levels` asks of the lambdas and of
the functions that the evaluation comes to. The check finds both: the functions of a level are the
largest set whose bodies call only functions of the set, and have only lambdas of the level
(`callsFix`), and a lambda is of a level if its body is of the level below, and has a value wherever
its variables do (`valued`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

/-! ## The levels of a program -/

section
variable (P : Program) (GT : List (Id × List Ty × List Ty × Ty))

/-- The variables of `Γ` of function values that take first-order values, with the types of their
parameters. -/
def foFuns (Γ : List (Id × Ty)) : List (Id × List Ty) :=
  Γ.filterMap fun p => match (ibVarTy Γ p.1).map erase with
    | some (.FunctionType Ts _) =>
      if Ts.all (foTy (pSs P) (foSorts (pCs P) (pSs P))) then some (p.1, Ts) else none
    | _ => none

/-- The parts of a level whose functions are `S`, and whose lambdas have bodies of the parts
`below`. -/
def mkParts (S : List Id) (below : Option (List (Id × Ty) → Parts)) (σ : List (Id × Ty)) : Parts where
  call g := S.contains g
  ctor c := match ctorInv P c with
    | some g => S.contains g
    | none => true
  lam Γ ps b := match below with
    | none => false
    | some Q =>
      let Γ' := (param_ids ps).zip (lamTys σ ps) ++ Γ
      match tcE (pCs P) (pSs P) GT σ Γ' b with
      | some U => perTys P (lamTys σ ps) && perTy P (erase U) &&
          partsOk (Q σ) (tcE (pCs P) (pSs P) GT σ) Γ' b &&
          valued (pFs P) (pCs P) (pSs P) GT 1000 σ (foFuns P Γ') Γ' b
      | none => false
  prop := false

/-- The bodies of the instances of the function `g` are of the parts `Q`. -/
def bodiesOk (Q : List (Id × Ty) → Parts) (g : Id) : Bool :=
  GT.all fun q => q.1 != g || match lookup_fun (progFuns P) g with
    | .Ok (.FunDef _ tps ids _ _ body) =>
      partsOk (Q (tps.zip q.2.1)) (tcE (pCs P) (pSs P) GT (tps.zip q.2.1)) (ids.zip q.2.2.1) body
    | _ => true

/-- The functions of `S` that are left once those whose bodies aren't of the parts that `S` gives
are taken away, until there are none; no function after `n` steps. -/
def callsFix (below : Option (List (Id × Ty) → Parts)) : Nat → List Id → List Id
  | 0, _ => []
  | n + 1, S => if S.all (bodiesOk P GT (mkParts P GT S below)) then S
      else callsFix below n (S.filter (bodiesOk P GT (mkParts P GT S below)))

/-- The functions of each of the levels, from the level `k` down to `0`. -/
def levelFns : Nat → List (List Id)
  | 0 => [callsFix P GT none (GT.length + 1) (GT.map (·.1))]
  | k + 1 =>
    let L := levelFns k
    callsFix P GT (some (partsAt L)) (GT.length + 1) (GT.map (·.1)) :: L
where
  /-- The parts of the first level of `L`. -/
  partsAt : List (List Id) → List (Id × Ty) → Parts
    | [] => mkParts P GT [] none
    | [S] => mkParts P GT S none
    | S :: L => mkParts P GT S (some (partsAt L))

/-- The parts of the evaluations of the level `k`. -/
def levelParts (k : Nat) : List (Id × Ty) → Parts := levelFns.partsAt P GT (levelFns P GT k)

/-- The number of the lambdas, nested through calls, that `sameB` follows. -/
def sameLevels : Nat := 10

/-- `e` has the same results in environments that bind functions with the same results
(`evalSame_of_check`). -/
def sameB (Γ : List (Id × Ty)) (e : Expr) : Bool :=
  partsOk (levelParts P GT sameLevels []) (tcE (pCs P) (pSs P) GT []) Γ e &&
    match tcE (pCs P) (pSs P) GT [] Γ e with
    | some U => perTy P (erase U)
    | none => false

end

/-! ## The checks read the definitions of a program only -/

/-- A program of the functions `fs` and the datatypes `cs` and `ss`. -/
abbrev defsProg (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort) : Program :=
  .Program fs cs ss [] .NoFunctionEquality .TotalFunctions

section
variable {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
  {fe : FunctionEquality} {ft : FunctionTypes}

mutual
theorem perTy_defs {fs' : List FunDef} :
    ∀ T, perTy (.Program fs' cs ss is fe ft) T = perTy (defsProg fs cs ss) T
  | .FunctionType Ts U => by simp only [perTy, perTys_defs (fs' := fs') Ts, perTy_defs (fs' := fs') U]
  | .TupleType Ts => by simp only [perTy, perTys_defs (fs' := fs') Ts]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .SetType _ | .BagType _ | .MapType _ _
  | .ADTType _ _ | .PropType | .PiType _ _ | .SigmaType _ _ | .RefinementType _ _ _ => by
    simp only [perTy, pCs, pSs]
theorem perTys_defs {fs' : List FunDef} :
    ∀ Ts, perTys (.Program fs' cs ss is fe ft) Ts = perTys (defsProg fs cs ss) Ts
  | [] => by simp only [perTys]
  | T :: Ts => by simp only [perTys, perTy_defs (fs' := fs') T, perTys_defs (fs' := fs') Ts]
end

variable {GT : List (Id × List Ty × List Ty × Ty)}

theorem mkParts_defs (S : List Id) (below : Option (List (Id × Ty) → Parts)) :
    mkParts (.Program fs cs ss is fe ft) GT S below = mkParts (defsProg fs cs ss) GT S below := by
  funext σ
  have h1 : perTy (.Program fs cs ss is fe ft) = perTy (defsProg fs cs ss) := funext perTy_defs
  have h2 : perTys (.Program fs cs ss is fe ft) = perTys (defsProg fs cs ss) := funext perTys_defs
  unfold mkParts
  rw [h1, h2]
  rfl

theorem callsFix_defs (below : Option (List (Id × Ty) → Parts)) : ∀ (n : Nat) (S : List Id),
    callsFix (.Program fs cs ss is fe ft) GT below n S = callsFix (defsProg fs cs ss) GT below n S
  | 0, _ => rfl
  | n + 1, S => by
    have h : bodiesOk (.Program fs cs ss is fe ft) GT = bodiesOk (defsProg fs cs ss) GT := rfl
    simp only [callsFix, mkParts_defs, h, callsFix_defs below n]

theorem partsAt_defs : ∀ L : List (List Id),
    levelFns.partsAt (.Program fs cs ss is fe ft) GT L = levelFns.partsAt (defsProg fs cs ss) GT L
  | [] => by simp only [levelFns.partsAt, mkParts_defs]
  | [S] => by simp only [levelFns.partsAt, mkParts_defs]
  | S :: S' :: L => by simp only [levelFns.partsAt, mkParts_defs, partsAt_defs (S' :: L)]

theorem levelFns_defs : ∀ k : Nat,
    levelFns (.Program fs cs ss is fe ft) GT k = levelFns (defsProg fs cs ss) GT k
  | 0 => by simp only [levelFns, callsFix_defs]
  | k + 1 => by simp only [levelFns, callsFix_defs, levelFns_defs k, partsAt_defs]

theorem sameB_defs (Γ : List (Id × Ty)) (e : Expr) :
    sameB (.Program fs cs ss is fe ft) GT Γ e = sameB (defsProg fs cs ss) GT Γ e := by
  have h1 : perTy (.Program fs cs ss is fe ft) = perTy (defsProg fs cs ss) := funext perTy_defs
  unfold sameB
  rw [h1, levelParts, levelParts, partsAt_defs, levelFns_defs]
  rfl

end

variable {O : Oracle} {P : Program} {GT : List (Id × List Ty × List Ty × Ty)}

theorem callsFix_ok {below : Option (List (Id × Ty) → Parts)} : ∀ (n : Nat) (S : List Id),
    (callsFix P GT below n S).all
      (bodiesOk P GT (mkParts P GT (callsFix P GT below n S) below)) = true
  | 0, _ => rfl
  | n + 1, S => by
    unfold callsFix
    split
    · assumption
    · exact callsFix_ok n _

theorem levelParts_zero : levelParts P GT 0 =
    mkParts P GT (callsFix P GT none (GT.length + 1) (GT.map (·.1))) none := rfl

theorem levelParts_succ (k : Nat) : levelParts P GT (k + 1) =
    mkParts P GT (callsFix P GT (some (levelParts P GT k)) (GT.length + 1) (GT.map (·.1)))
      (some (levelParts P GT k)) := by
  have : ∃ S L, levelFns P GT k = S :: L := by cases k <;> exact ⟨_, _, rfl⟩
  obtain ⟨S, L, h⟩ := this
  simp only [levelParts, levelFns, h, levelFns.partsAt]

theorem foFuns_spec {Γ : List (Id × Ty)} {f : Id} {Ts : List Ty} (h : (foFuns P Γ).lookup f = some Ts) :
    ∃ T U, ibVarTy Γ f = some T ∧ erase T = .FunctionType Ts U ∧ ∀ T ∈ Ts, FoTy P T := by
  obtain ⟨p, -, hp⟩ := List.mem_filterMap.mp (Inox.Lowered.mem_of_lookup h)
  split at hp
  rotate_left
  · cases hp
  next As U hT =>
  split at hp
  rotate_left
  · cases hp
  next hfo =>
  cases hp
  obtain ⟨T, h1, h2⟩ := Option.map_eq_some_iff.mp hT
  exact ⟨T, U, h1, h2, List.all_eq_true.mp hfo⟩

/-! ## What the lambdas of a level give -/

/-- The oracle admits the closures of the lambdas of the levels, in environments of values of the
types of their variables, and closures equivalent to ones that it admits. -/
structure AdmitsSame (O : Oracle) (P : Program) (GT : List (Id × List Ty × List Ty × Ty)) : Prop where
  lam : ∀ k σ Γ ps b U, (levelParts P GT k σ).lam Γ ps b = true →
    tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = some U →
    ∀ tys vs vs', TyAgree σ tys → TEnvp (fnSpec O P) Γ vs vs' → CtxBound Γ vs (.Lambda ps b) →
      O.admits P (.FunctionType (lamTys σ ps) (erase U)) (.ClosureV ps b (.Env tys vs)) = true
  ev : ∀ T a ps b E, Inox.Equivalent.EV a (.ClosureV ps b E) →
    admissible O P T (.ClosureV ps b E) = true → admitted O P T a = true →
    admitted O P T (.ClosureV ps b E) = true

/-- An oracle that admits every closure is one. -/
theorem admitsSame_of (h : ∀ T v, O.admits P T v = true) : AdmitsSame O P GT where
  lam _ _ _ _ _ _ _ _ _ _ _ _ _ _ := h _ _
  ev T a ps b E _ hb _ := by simp only [admitted, hb, h, Bool.or_true, Bool.and_self]

/-- What the classes by results need of the oracle: the semantics gives the types that the link
tells the values of exactly to the values of a class (`ResTold`), and the oracle admits the closures
of `AdmitsSame`. -/
structure ResultsOk [ByResults] (O : Oracle) (P : Program) : Prop where
  told : ResTold O P
  adm : ∀ GT, AdmitsSame O P GT

theorem ctxV_of_tenvp {S : FnSpec O P} {Γ : List (Id × Ty)} {vs vs' : List Binding}
    (h : TEnvp S Γ vs vs') : CtxV O P Γ vs := fun x T a hx ha => by
  rcases Inox.Canon.lookup_cases vs' x with ⟨a', h1⟩ | h1
  · exact (trp_tcv (h.2.1 x T a a' hx ha h1)).1
  · exact absurd h1 (h.1 x T a hx ha)

/-- The function values that a related environment has for the variables of `foFuns` have values at
every argument, where functions are total. -/
theorem funsV_of_tenvp {S : FnSpec O P} (htot : S.tot) {Γ : List (Id × Ty)} {vs vs' : List Binding}
    (h : TEnvp S Γ vs vs') : FunsV O P (foFuns P Γ) vs := by
  intro f Ts w hf hw xs hx
  obtain ⟨T, U, h1, h2, hfo⟩ := foFuns_spec hf
  rcases Inox.Canon.lookup_cases vs' f with ⟨a', h3⟩ | h3
  rotate_left
  · exact absurd h3 (h.1 f T w h1 hw)
  have hr := h.2.1 f T w a' h1 hw h3
  rw [h2] at hr
  cases hr with
  | base h => simp [baseV] at h
  | comp _ _ _ _ => exact (show False from ‹(perLeaf S).syn›).elim
  | perm hF => simp [foTy] at hF
  | clo => exact ((‹SideC (some (perLeaf S)) _›.out _ rfl).1).elim
  | sem h _ _ =>
    obtain ⟨-, h⟩ := h
    simp only [PerT] at h
    have hself : PerL S Ts xs xs := by
      clear h hf hw h1 h2 h3
      induction Ts generalizing xs with
      | nil => cases hx; trivial
      | cons T Ts ih =>
        cases hx with
        | cons hx ht =>
          exact ⟨perT_self_fo (hfo _ (.head _)) hx, ih _ ht fun T hT => hfo T (.tail _ hT)⟩
    obtain ⟨n, r, hr⟩ := (h.2.2 xs xs hself).1 htot
    exact ⟨r, n, hr⟩

section
variable (hO : O.Sound) (hGT : GTOk P GT)
include hO hGT

/-- The closures of a lambda whose body always has a value have values at arguments that are related. -/
theorem clo_valued {S : FnSpec O P} (htot : S.tot) {σ Γ : List (Id × Ty)} {ps : List Param} {b : Expr}
    (hTs : perTys P (lamTys σ ps) = true)
    (hv : valued (pFs P) (pCs P) (pSs P) GT 1000 σ
      (foFuns P ((param_ids ps).zip (lamTys σ ps) ++ Γ)) ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = true)
    {tys : List TypeBinding} (hag : TyAgree σ tys) {vs vs' : List Binding} (hE : TEnvp S Γ vs vs')
    (hB : CtxBound Γ vs (.Lambda ps b)) {xs ys : List Value} (hxy : PerL S (lamTys σ ps) xs ys) :
    ∃ n r, apply O P true n (.ClosureV ps b (.Env tys vs)) xs = .Ok r := by
  have hlen : (param_ids ps).length = (lamTys σ ps).length := by
    simp [erase_all_len, Inox.Typing.param_ids_length', Inox.QEquiv.param_types_length]
  have hR : TRLp S (erase_all (lamTys σ ps)) xs ys := by
    rw [erase_all_erase_all]; exact (trlq_iff_per hTs _ _).2 hxy
  obtain ⟨bs, hbs⟩ := Inox.Lowered.bind_all_ok' (hlen.trans (tcvl_length (perL_tcvl hxy)))
  obtain ⟨bs', -, hE'⟩ := tenv_bind (Ts := lamTys σ ps) hE hR hbs
  obtain ⟨v, ⟨m, hm⟩, -⟩ := valued_sound hO hGT _ hag _ _ b _ hv (ctxV_of_tenvp hE')
    (.bind hlen hbs fun x hx hxb => hB x (by simp [occurs_free, hx, hxb])) (funsV_of_tenvp htot hE')
  refine ⟨max m 0 + 1, v, ?_⟩
  rw [apply, dite_eq_right (by omega), hbs]
  exact eval_up hO (by omega) hm

/-- The levels that the check finds are levels. -/
theorem levels_ok (hA : AdmitsSame O P GT) : Levels (fnSpec O P) GT (levelParts P GT) := by
  have hlam : ∀ {k σ Γ ps b U}, (levelParts P GT (k + 1) σ).lam Γ ps b = true →
      tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = some U →
      ((perTys P (lamTys σ ps) = true ∧ perTy P (erase U) = true) ∧
        partsOk (levelParts P GT k σ) (tcE (pCs P) (pSs P) GT σ)
          ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = true) ∧
        valued (pFs P) (pCs P) (pSs P) GT 1000 σ (foFuns P ((param_ids ps).zip (lamTys σ ps) ++ Γ))
          ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = true := by
    intro k σ Γ ps b U h hU
    rw [levelParts_succ] at h
    simpa only [mkParts, hU, Bool.and_eq_true] using h
  have hform : ∀ k, ∃ below n S, levelParts P GT k =
      mkParts P GT (callsFix P GT below n S) below := by
    intro k
    cases k with
    | zero => exact ⟨_, _, _, levelParts_zero⟩
    | succ k => exact ⟨_, _, _, levelParts_succ k⟩
  refine ⟨fun k σ => ?_, fun k σ c g hc hg => ?_, fun k σ g hg q hq he nm tps ids pts r body hl => ?_,
    fun σ Γ ps b => by rw [levelParts_zero]; rfl, fun k σ Γ ps b U h hU => ?_,
    fun k σ Γ ps b U h hU tys vs vs' hag hE hB => ?_,
    fun ht k σ Γ ps b U h hU tys vs vs' hag hE hB xs ys hxy => ?_⟩
  · obtain ⟨_, _, _, h⟩ := hform k; rw [h]; rfl
  · obtain ⟨_, _, _, h⟩ := hform k
    rw [h] at hc ⊢
    simpa only [mkParts, hg] using hc
  · obtain ⟨_, _, _, h⟩ := hform k
    rw [h] at hg ⊢
    have := List.all_eq_true.mp (callsFix_ok _ _) g (List.contains_iff_mem.mp hg)
    have := List.all_eq_true.mp this q hq
    simpa [he, hl] using this
  · obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := hlam h hU
    exact ⟨h1, h2, h3⟩
  · obtain ⟨⟨⟨h1, h2⟩, -⟩, -⟩ := hlam h hU
    have he : erase (.FunctionType (lamTys σ ps) (erase U)) = .FunctionType (lamTys σ ps) (erase U) := by
      simp only [erase, erase_all_erase_all, erase_erase]
    have ht : TCV O P (.FunctionType (lamTys σ ps) (erase U)) (.ClosureV ps b (.Env tys vs)) :=
      .clo GT hGT σ Γ hU hB (ctxV_of_tenvp hE) hag
    refine ⟨he, by simp only [perTy, h1, h2, Bool.and_self], ?_, ht⟩
    have := (admissible_iff_tcv hO.toSoundRest (T := .FunctionType (lamTys σ ps) (erase U))).2
      (by rw [he]; exact ht)
    simp [admitted, this, he, hA.lam (k + 1) σ Γ ps b U h hU tys vs vs' hag hE hB]
  · obtain ⟨⟨⟨h1, -⟩, -⟩, h4⟩ := hlam h hU
    exact clo_valued hO hGT ht h1 h4 hag hE hB hxy

end

/-! ## Values equivalent to related ones -/

/-- Values of a type that are equivalent to related ones are related. -/
theorem per_ev_ends (hO : Runs O P) (hR : AdmitsSame O P GT) : ∀ (T : Ty) {a a' b b' : Value},
    PerS O P T b b' → Inox.Equivalent.EV a b → Inox.Equivalent.EV a' b' → TCV O P T a →
    TCV O P T a' → PerS O P T a a'
  | .FunctionType Ts U, f, f', g, g', h, e, e', hf, hf' => by
    simp only [PerT] at h ⊢
    have adm : ∀ {f g : Value}, (fnSpec O P).adm (.FunctionType Ts U) g → Inox.Equivalent.EV f g →
        TCV O P (.FunctionType Ts U) f → (fnSpec O P).adm (.FunctionType Ts U) f := by
      intro f g hg e hf
      refine ⟨hg.1, hg.2.1, ?_, hf⟩
      obtain ⟨ps, b, E, rfl⟩ := tcv_closure hf
      exact hR.ev _ _ _ _ _ (Inox.Equivalent.eqv_symm e)
        ((admissible_iff_tcv hO.rest).2 (by rw [hg.1]; exact hf)) hg.2.2.1
    refine ⟨adm h.1 e hf, adm h.2.1 e' hf', fun xs ys hxy => ?_⟩
    have h1 := h.2.2 xs ys hxy
    have up : ∀ {f g : Value} {xs : List Value} {n : Int} {r : Value}, Inox.Equivalent.EV f g →
        apply O P true n f xs = .Ok r → ∃ s, apply O P true n g xs = .Ok s ∧ Inox.Equivalent.EV r s :=
      fun e hr => (hO.ev e (Inox.Equivalent.values_refl' _)).ok hr
    have ty : ∀ {f : Value} {xs : List Value} {n : Int} {r : Value}, TCV O P (.FunctionType Ts U) f →
        TCVL O P Ts xs → apply O P true n f xs = .Ok r → TCV O P U r := fun hf hx hr =>
      tcv_apply (fun _ => tcv_eval hO.rest hO.mono _) hf hx hr
    have hx := perL_tcvl hxy
    have hy := perL_tcvl (perL_symm hxy)
    refine ⟨fun ht => ?_, fun n r hr => ?_, fun m s hs => ?_⟩
    · obtain ⟨n, r, hr⟩ := h1.1 ht
      obtain ⟨s, hs, -⟩ := up (Inox.Equivalent.eqv_symm e) hr
      exact ⟨n, s, hs⟩
    · obtain ⟨r1, hr1, e1⟩ := up e hr
      obtain ⟨m, s1, hs1, hrs⟩ := h1.2.1 n r1 hr1
      obtain ⟨s, hs, e2⟩ := up (Inox.Equivalent.eqv_symm e') hs1
      exact ⟨m, s, hs, per_ev_ends hO hR U hrs e1 (Inox.Equivalent.eqv_symm e2) (ty hf hx hr)
        (ty hf' hy hs)⟩
    · obtain ⟨s1, hs1, e1⟩ := up e' hs
      obtain ⟨n, r1, hr1, hrs⟩ := h1.2.2 m s1 hs1
      obtain ⟨r, hr, e2⟩ := up (Inox.Equivalent.eqv_symm e) hr1
      exact ⟨n, r, hr, per_ev_ends hO hR U hrs (Inox.Equivalent.eqv_symm e2) e1 (ty hf hx hr)
        (ty hf' hy hs)⟩
  | .TupleType Ts, a, a', b, b', h, e, e', ha, ha' => by
    simp only [PerT] at h ⊢
    obtain ⟨bs, bs', rfl, rfl, h⟩ := h
    obtain ⟨as, rfl, ta⟩ := tcv_tuple ha
    obtain ⟨as', rfl, ta'⟩ := tcv_tuple ha'
    refine ⟨as, as', rfl, rfl, ?_⟩
    obtain ⟨_, h1, e⟩ := (Inox.Equivalent.eqv_iff _ _).1 e
    cases h1
    obtain ⟨_, h1, e'⟩ := (Inox.Equivalent.eqv_iff _ _).1 e'
    cases h1
    have key : ∀ (Us : List Ty), (∀ T ∈ Us, T ∈ Ts) → ∀ {as as' bs bs' : List Value},
        PerL (fnSpec O P) Us bs bs' → equiv_values as bs = true → equiv_values as' bs' = true →
        TCVL O P Us as → TCVL O P Us as' → PerL (fnSpec O P) Us as as' := by
      intro Us
      induction Us with
      | nil => intro _ as as' bs bs' _ _ _ ha ha'; cases ha; cases ha'; trivial
      | cons U Us ih =>
        intro hm as as' bs bs' h e e' ha ha'
        cases ha with | cons ha ta =>
        cases ha' with | cons ha' ta' =>
        cases bs <;> cases bs' <;> simp only [PerL] at h
        unfold equiv_values at e e'
        simp only [Bool.and_eq_true] at e e'
        have := List.sizeOf_lt_of_mem (hm U (.head _))
        exact ⟨per_ev_ends hO hR U h.1 e.1 e'.1 ha ha',
          ih (fun T hT => hm T (.tail _ hT)) h.2 e.2 e'.2 ta ta'⟩
    exact key Ts (fun _ h => h) h e e' ta ta'
  | .IntegerType, _, _, _, _, h, e, e', ha, ha' | .BooleanType, _, _, _, _, h, e, e', ha, ha'
  | .UnitType, _, _, _, _, h, e, e', ha, ha' | .CharType, _, _, _, _, h, e, e', ha, ha'
  | .RealType, _, _, _, _, h, e, e', ha, ha' | .StringType, _, _, _, _, h, e, e', ha, ha'
  | .BVType _ _, _, _, _, _, h, e, e', ha, ha' | .FPType _ _, _, _, _, _, h, e, e', ha, ha'
  | .RoundingModeType, _, _, _, _, h, e, e', ha, ha' | .TypeParameter _, _, _, _, _, h, e, e', ha, ha'
  | .SetType _, _, _, _, _, h, e, e', ha, ha' | .BagType _, _, _, _, _, h, e, e', ha, ha'
  | .MapType _ _, _, _, _, _, h, e, e', ha, ha' | .ADTType _ _, _, _, _, _, h, e, e', ha, ha'
  | .PropType, _, _, _, _, h, e, e', ha, ha' | .PiType _ _, _, _, _, _, h, e, e', ha, ha'
  | .SigmaType _ _, _, _, _, _, h, e, e', ha, ha'
  | .RefinementType _ _ _, _, _, _, _, h, e, e', ha, ha' => by
    simp only [PerT] at h ⊢
    exact ⟨h.1, tcv_valTy ha, tcv_valTy ha', ((canonD_ev (foVal_of_tcv ha h.1) e).trans h.2.2.2).trans
      (canonD_ev (foVal_of_tcv ha' h.1) e').symm⟩
termination_by T => sizeOf T

/-! ## The check -/

/-- An expression of `sameB` that names no type parameter has values of one class in environments of
one class. -/
theorem evalSame_of_check [ByResults] (on : ByResults.on) (hO : O.Sound) (hTW : O.TypingWF P)
    (hA : AdmitsSame O P GT) (hGT : GTOk P GT) {Γ : List (Id × Ty)} {X : List Id} {e : Expr} {U : Ty}
    (hcl : lamClosedIn X [] e = true) (hT : tcE (pCs P) (pSs P) GT [] Γ e = some U)
    (h : sameB P GT Γ e = true) : EvalSame O P Γ e U := by
  simp only [sameB, hT, Bool.and_eq_true] at h
  obtain ⟨h, hU⟩ := h
  have hRuns := runs_of_sound (P := P) hO hTW
  have hB' : ∀ {vs}, CtxBound Γ vs (.Lambda [] e) → CtxBound Γ vs e := fun h x hx =>
    h x (by simpa [occurs_free, occurs_free_params, mem_id, param_ids] using hx)
  have hev : ∀ (tys tys' : List TypeBinding) (vs : List Binding) (n : Int) (v : Value),
      eval O P true n (.Env tys vs) e = .Ok v →
      ∃ m v', eval O P true m (.Env tys' vs) e = .Ok v' ∧ Inox.Equivalent.EV v v' := by
    intro tys tys' vs n v hv
    have h1 : apply O P true (max n 0 + 1) (.ClosureV [] e (.Env tys vs)) [] = .Ok v := by
      rw [apply.eq_def]
      simp only [param_ids, bind_all, append_env]
      rw [dite_eq_right_of_eq_false (eq_false (by omega))]
      exact eval_up hO (by omega) hv
    obtain ⟨v', h2, he⟩ := (hRuns.ev (ev_lam_tys hcl tys tys' vs)
      (Inox.Equivalent.values_refl' [])).ok h1
    rw [apply.eq_def] at h2
    simp only [param_ids, bind_all, append_env] at h2
    split at h2
    · cases h2
    · exact ⟨_, v', h2, he⟩
  intro tys tys' vs1 vs2 b1 b2 hE n v hv
  have hP : EnvRel (PerS O P) Γ vs1 vs2 := hE.mono fun T a b h => (csame_iff_per on hO hTW).1 h
  have hTE : TEnvp (fnSpec O P) Γ vs1 vs2 := tenv_of_vals (hP.mono fun T a b h => trq_of_perS h)
  obtain ⟨n0, v0, h0, e0⟩ := hev tys [] vs1 n v hv
  obtain ⟨N, v1, hr, hN⟩ := per_eval hO.toSoundRest hRuns.mono (applyMono_withAnswers (P := P) hO O.answer) hGT
    (levels_ok hO hGT hA) sameLevels n0 [] Γ e U [] vs1 vs2 hT hTE tyAgree_nil ⟨hB' b1, hB' b2⟩ h v0 h0
  obtain ⟨m, v', hv', e1⟩ := hev [] tys' vs2 N v1 (hN N (Int.le_refl _))
  have hty : ∀ {tys vs vs' n v}, TEnvp (fnSpec O P) Γ vs vs' → CtxBound Γ vs (.Lambda [] e) →
      eval O P true n (.Env tys vs) e = .Ok v → TCV O P (erase U) v := fun {tys} _ _ _ _ hE hb hv =>
    eval_with_tcv hO O.answer hGT ((tcE_noTyParams _ (lamClosedIn_noTy hcl).2 _).trans hT)
      (ctxV_of_tenvp hE) (hB' hb) (tyAgree_tysOf tys) (by rw [eval_with_answer]; exact hv)
  exact ⟨m, v', hv', (csame_iff_per on hO hTW).2 (per_ev_ends hRuns hA _
    ((trq_iff_per _ hU _ _).1 hr) e0 (Inox.Equivalent.eqv_symm e1) (hty hTE b1 hv)
    (hty (tenvp_symm hTE) b2 hv'))⟩

end Inox.Joined
