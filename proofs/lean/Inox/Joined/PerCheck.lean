/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AlwaysValued
public import Inox.Joined.ExtFo
public import Inox.Joined.LetVals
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
# Expressions that take functions with the same results to the same results

`sameB P GT Γ e` checks that where the classes of the codes go by results, the values of `e` in
environments of values of one class are of one class (`evalSame_of_check`): evaluation keeps the
relation of functions by their results (`per_eval`), given what `Levels` asks of the lambdas and of
the functions that the evaluation comes to. The check finds both: the functions of a level are the
largest set whose bodies call only functions of the set, and have only lambdas of the level
(`callsFix`), and a lambda is of a level if its body is of the level below, and has a value wherever
its variables do (`valuedR`), which applies function values to functions where the evaluation of both,
by the level below, keeps the relation (`keepsIn`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

/-! ## The levels of a program -/

section
variable [ByResults] (P : Program) (GT : List (Callee × List Ty × List Ty × Ty))

/-- Whether `T` is a type of functions whose function values needn't terminate (`ByResults.looses`). -/
def looseFn : Ty → Bool
  | .FunctionType Ts U => ByResults.looseT (.FunctionType Ts U)
  | _ => false

/-- The evaluation of `e` by the parts `Q` keeps the relation of functions by their results, at a type
that it speaks of, and whose function values terminate. -/
def keepsIn (Q : List (Id × Ty) → Parts) (σ Γ : List (Id × Ty)) (e : Expr) : Bool :=
  partsOk (Q σ) (tcE (pCs P) (pSs P) GT σ) Γ e && match tcE (pCs P) (pSs P) GT σ Γ e with
    | some T => perTy P T && !looseFn (erase T)
    | none => false

/-- The defined functions that `GT` has instances of. -/
def definedFns : List Id := GT.filterMap fun q => match q.1 with
  | .DefinedFun g => some g
  | .UninterpretedFun _ => none

/-- No instance of `GT` is one of an uninterpreted function `g`. -/
def definedIn (g : Id) : Bool := GT.all fun q => q.1 != .UninterpretedFun g

/-- The parts of a level whose functions are `S`, and whose lambdas have bodies of the parts
`below`. -/
def mkParts (S : List Id) (below : Option (List (Id × Ty) → Parts)) (σ : List (Id × Ty)) : Parts where
  -- the functions that the program defines, and no uninterpreted one
  call g := S.contains g && definedIn GT g
  ctor c := match ctorInv P c with
    | some g => S.contains g && definedIn GT g
    | none => true
  lam Γ ps b := match below with
    | none => false
    | some Q =>
      let Γ' := (param_ids ps).zip (lamTys σ ps) ++ Γ
      match tcE (pCs P) (pSs P) GT σ Γ' b with
      | some U => perTys P (lamTys σ ps) && perTy P (erase U) &&
          partsOk (Q σ) (tcE (pCs P) (pSs P) GT σ) Γ' b &&
          (looseFn (.FunctionType (lamTys σ ps) (erase U)) ||
            valuedR (pFs P) (pCs P) (pSs P) GT (keepsIn P GT Q) 1000 true σ [] Γ' b)
      | none => false
  prop := false
  unint := false

/-- The bodies of the instances of the function `g` are of the parts `Q`. -/
def bodiesOk (Q : List (Id × Ty) → Parts) (g : Id) : Bool :=
  GT.all fun q => q.1 != .DefinedFun g || match lookup_fun (progFuns P) g with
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
  | 0 => [callsFix P GT none (GT.length + 1) (definedFns GT)]
  | k + 1 =>
    let L := levelFns k
    callsFix P GT (some (partsAt L)) (GT.length + 1) (definedFns GT) :: L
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
  | .ADTType _ tps => by simp only [perTy, pCs, pSs, perTys_defs (fs' := fs') tps]; rfl
  | .MapType _ V => by simp only [perTy, pCs, pSs, perTy_defs (fs' := fs') V]
  | .SetType T => by simp only [perTy, pCs, pSs, perTy_defs (fs' := fs') T]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .BagType _
  | .PropType | .PiType _ _ | .SigmaType _ _ | .RefinementType _ _ _ => by
    simp only [perTy, pCs, pSs]
theorem perTys_defs {fs' : List FunDef} :
    ∀ Ts, perTys (.Program fs' cs ss is fe ft) Ts = perTys (defsProg fs cs ss) Ts
  | [] => by simp only [perTys]
  | T :: Ts => by simp only [perTys, perTy_defs (fs' := fs') T, perTys_defs (fs' := fs') Ts]
end

variable [ByResults] {GT : List (Callee × List Ty × List Ty × Ty)}

theorem mkParts_defs (S : List Id) (below : Option (List (Id × Ty) → Parts)) :
    mkParts (.Program fs cs ss is fe ft) GT S below = mkParts (defsProg fs cs ss) GT S below := by
  funext σ
  have h1 : perTy (.Program fs cs ss is fe ft) = perTy (defsProg fs cs ss) := funext perTy_defs
  have h2 : perTys (.Program fs cs ss is fe ft) = perTys (defsProg fs cs ss) := funext perTys_defs
  have h3 : keepsIn (.Program fs cs ss is fe ft) GT = keepsIn (defsProg fs cs ss) GT := by
    unfold keepsIn; rw [h1]; rfl
  unfold mkParts
  rw [h1, h2, h3]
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

variable [ByResults] {O : Oracle} {P : Program} {GT : List (Callee × List Ty × List Ty × Ty)}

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
    mkParts P GT (callsFix P GT none (GT.length + 1) (definedFns GT)) none := rfl

theorem levelParts_succ (k : Nat) : levelParts P GT (k + 1) =
    mkParts P GT (callsFix P GT (some (levelParts P GT k)) (GT.length + 1) (definedFns GT))
      (some (levelParts P GT k)) := by
  have : ∃ S L, levelFns P GT k = S :: L := by cases k <;> exact ⟨_, _, rfl⟩
  obtain ⟨S, L, h⟩ := this
  simp only [levelParts, levelFns, h, levelFns.partsAt]

/-! ## What the lambdas of a level give -/

/-- What the classes by results need of the oracle: the semantics gives the types that the link
tells the values of exactly to the values of a class (`ResTold`). -/
structure ResultsOk (O : Oracle) (P : Program) : Prop where
  told : ResTold O P
  /-- a function value that needn't terminate is the same as itself as a function, where its parameters and
  results are first-order (`perS_looseFo`) -/
  loose : ∀ T v, looseFo ByResults.looses (pCs P) (pSs P) T = true → perTy P T = true → erase T = T →
    TCV O P T v → PerS O P T v v

omit [ByResults] in
theorem mem2_left {as bs xs ys : List Value} (h : Mem2 as bs xs ys) : Mem2 as as xs xs := by
  have key : ∀ {as bs : List Value} {x y : Value}, (x, y) ∈ as.zip bs → (x, x) ∈ as.zip as := by
    intro as
    induction as with
    | nil => intro bs x y h; simp at h
    | cons a as ih =>
      intro bs x y h
      cases bs with
      | nil => simp at h
      | cons b bs =>
        simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, and_self] at h ⊢
        exact h.imp And.left ih
  have : ∀ x ∈ xs, (x, x) ∈ as.zip as ∨ CE x x := fun x hx =>
    let ⟨_, _, h⟩ := h.1 x hx
    h.imp key fun h => ⟨rfl, h.2.1, h.2.1⟩
  exact ⟨fun x hx => ⟨x, hx, this x hx⟩, fun x hx => ⟨x, hx, this x hx⟩⟩

omit [ByResults] in
mutual
/-- A value that the typed relation relates to another is related to itself. -/
theorem trp_left {S : FnSpec O P} : ∀ {Ws : Oracle → Prop} {l : Leaf} {T : Ty} {a b : Value}, TRq Ws P l T a b →
    l = some (perLeaf S) → TRq Ws P l T a a
  | _, _, _, _, _, .base h, _ => .base h
  | _, _, _, _, _, .tuple h, e => .tuple (trlp_left h e)
  | _, _, _, _, _, .adt hF h heq hta, e => .adt hF (trlp_left h e) heq hta
  | _, _, _, _, _, .fo .., e => by cases e
  | _, _, _, _, _, .comp (hs := hs) .., e => by cases e; exact hs.elim
  | _, _, _, _, _, .sem (hs := hs) h ha _, e => by
    cases e; exact .sem (hs := hs) ⟨h.1, perT_left h.2⟩ ha ha
  | _, _, _, _, _, .prop (hsd := hs) .., e => (hs.out _ e).1.elim
  | _, _, _, _, _, .clo (hsd := hs) .., e => (hs.out _ e).1.elim
  | _, _, _, _, _, .set h hok, e => .set (trep_left h e) ⟨hok.1, hok.1⟩
  | _, _, _, _, _, .bag (hsd := hs) h, e => .bag (hsd := hs) (trbp_left h e)
  | _, _, _, _, _, .map h hd hok, e => .map (trmp_left h e) (trp_left hd e) ⟨hok.1, hok.1, hok.2.2⟩
  | _, _, _, _, _, .mapS hK h hd hok, e =>
    .mapS hK (fun κ => trcp_left hK (h κ) e) (trp_left hd e) ⟨⟨hok.1.1, hok.1.1⟩, hok.2.1, hok.2.1⟩
  | _, _, _, _, _, .setS hT hx _ h hm hok, e =>
    .setS hT hx hx (trep_left h e) (mem2_left hm) ⟨hok.1, hok.1⟩
  | _, _, _, _, _, .refine h, e => .refine (trp_left h e)
  | _, _, _, _, _, .perm hT ha _ _, _ => .perm hT ha ha rfl

theorem trlp_left {S : FnSpec O P} : ∀ {Ws : Oracle → Prop} {l : Leaf} {Ts : List Ty} {xs ys : List Value},
    TRLq Ws P l Ts xs ys → l = some (perLeaf S) → TRLq Ws P l Ts xs xs
  | _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, .cons h t, e => .cons (trp_left h e) (trlp_left t e)

theorem trep_left {S : FnSpec O P} : ∀ {Ws : Oracle → Prop} {l : Leaf} {T : Ty} {xs ys : List Value},
    TREq Ws P l T xs ys → l = some (perLeaf S) → TREq Ws P l T xs xs
  | _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, .cons h t, e => .cons (trp_left h e) (trep_left t e)

theorem trbp_left {S : FnSpec O P} : ∀ {Ws : Oracle → Prop} {l : Leaf} {T : Ty} {xs ys : List BagEntry},
    TRBq Ws P l T xs ys → l = some (perLeaf S) → TRBq Ws P l T xs xs
  | _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, .cons h t, e => .cons (trp_left h e) (trbp_left t e)

theorem trmp_left {S : FnSpec O P} : ∀ {Ws : Oracle → Prop} {l : Leaf} {K V : Ty} {xs ys : List MapEntry},
    TRMq Ws P l K V xs ys → l = some (perLeaf S) → TRMq Ws P l K V xs xs
  | _, _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, _, .cons h hv t, e => .cons (trp_left h e) (trp_left hv e) (trmp_left t e)

theorem trcp_left {S : FnSpec O P} : ∀ {Ws : Oracle → Prop} {l : Leaf} {K V : Ty} {d d' : Value} {xs ys : List MapEntry},
    foTy (pSs P) (foSorts (pCs P) (pSs P)) K = true → TRCq Ws P l K V d d' xs ys → l = some (perLeaf S) →
      TRCq Ws P l K V d d xs xs
  | _, _, _, _, _, _, _, _, _, .same h, e => .same (trmp_left h e)
  | _, _, _, _, _, _, _, _, hK, .left _ hk h, e => .same (.cons (.perm hK hk hk rfl) (trp_left h e) .nil)
  | _, _, _, _, _, _, _, _, _, .right .., _ => .same .nil
end

omit [ByResults] in
/-- An environment related to another is related to itself. -/
theorem tenvp_left {S : FnSpec O P} {Γ : List (Id × Ty)} {vs vs' : List Binding} (h : TEnvp S Γ vs vs') :
    TEnvp S Γ vs vs := by
  refine ⟨fun x T a _ ha hs => (by rw [ha] at hs; cases hs), fun x T a a' hx ha ha' => ?_, fun _ _ _ h => h⟩
  cases ha.symm.trans ha'
  rcases Inox.Canon.lookup_cases vs' x with ⟨b, h1⟩ | h1
  · exact trp_left (h.2.1 x T a b hx ha h1) rfl
  · exact absurd h1 (h.1 x T a hx ha)

omit [ByResults] in
theorem perL_self_of {S : FnSpec O P} : ∀ {Ts : List Ty} {xs : List Value},
    List.Forall₂ (fun T v => PerT S T v v) Ts xs → PerL S Ts xs xs
  | _, _, .nil => by simp only [PerL]
  | _, _, .cons h t => by simp only [PerL]; exact ⟨h, perL_self_of t⟩

/-- Where functions are total and the evaluation by the parts `Q` keeps the relation, the values that
are related to themselves are rich, but for function values that needn't terminate. -/
theorem rich_per [KeepsAdmitted O P] (hO : O.SoundRest) (hM : CallMono O P) (hGT : GTOk P GT)
    {Q : List (Id × Ty) → Parts} (htot : TotalFns P)
    (hQ : ∀ n, PerEval (fnSpec O P) GT Q n) :
    Rich O P GT (keepsIn P GT Q) (fun T v => PerS O P T v v ∧ looseFn T = false)
      fun Γ vs => TEnvp (fnSpec O P) Γ vs vs where
  fo T _ hT hv := ⟨perT_self_fo hT hv, by
    cases T <;> first | rfl | simp [FoTy, foTy] at hT⟩
  nil := tenv_nil _ _
  bind Γ vs ids Ts xs bs hE hx hb := by
    have hxx := perL_self_of (hx.imp fun _ _ h => h.1)
    obtain ⟨bs', hb', h⟩ := tenv_bind hE (trlp_of_per hxx) hb
    cases hb.symm.trans hb'
    exact h
  trim Γ vs e hE := tenv_trim hE e
  eval σ Γ e T tys vs m v Γ0 vs0 hA hT hL hRt hag _ hV hB hE hv := by
    simp only [keepsIn, hT, Bool.and_eq_true] at hA
    obtain ⟨m', w, h, hw⟩ := hQ m σ Γ e T tys vs vs hT hE ⟨hV, hV⟩
      ⟨⟨Γ0, tys, vs0, vs0⟩, ⟨rfl, hRt, hRt⟩, by rw [leafParts_per]; exact lamsAt_parts.1 ⟨hL, hL⟩⟩ hag
      ⟨hB, hB⟩ hA.1 v hv
    have hp : perTy P (erase T) = true := by rw [tcE_erased' hT]; exact hA.2.1
    rw [← tcE_erased' hT]
    have tc := fun m => tcva_eval_at hO hM m GT hGT σ Γ e T tys vs Γ0 vs0 hT hL hRt hV hB hag
    refine ⟨perT_left ((trq_iff_per hO _ hp ⟨tc m v hv, tc m' w (hw m' (Int.le_refl _))⟩).1 h), ?_⟩
    simpa only [Bool.not_eq_true'] using hA.2.2
  app Ts U w xs hw hx := by
    have hl := hw.2
    have hw := perT_fn hw.1
    obtain ⟨n, r, hr⟩ := (hw.2.2 xs xs (perL_self_of (hx.imp fun _ _ h => h.1))).1 ⟨htot, hl⟩
    exact ⟨r, n, hr⟩

section
variable (hO : O.Sound) (hGT : GTOk P GT) [KeepsAdmitted O P]
include hO hGT

/-- The closures of a lambda whose body always has a value have values at arguments that are related. -/
theorem clo_valued (hM : CallMono O P) {Q : List (Id × Ty) → Parts} (htot : TotalFns P)
    (hQ : ∀ n, PerEval (fnSpec O P) GT Q n) {σ Γ : List (Id × Ty)} {ps : List Param} {b : Expr}
    (hv : valuedR (pFs P) (pCs P) (pSs P) GT (keepsIn P GT Q) 1000 true σ []
      ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = true)
    {tys : List TypeBinding} (hag : TyAgree σ tys) {vs vs' : List Binding}
    (hE : TEnvp (fnSpec O P) Γ vs vs') (hV : CtxV O P Γ vs) (hB : CtxBound Γ vs (.Lambda ps b))
    {U : Ty} (hU : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = some U)
    (hC : TCV O P (.FunctionType (lamTys σ ps) (erase U)) (.ClosureV ps b (.Env tys vs))) {xs ys : List Value}
    (hxy : PerL (fnSpec O P) (lamTys σ ps) xs ys) :
    ∃ n r, apply O P true n (.ClosureV ps b (.Env tys vs)) xs = .Ok r := by
  have hlen : (param_ids ps).length = (lamTys σ ps).length := by
    simp [lamTys, erase_all_len, Inox.Typing.param_ids_length', Inox.QEquiv.param_types_length]
  have hR : TRLp (fnSpec O P) (erase_all (lamTys σ ps)) xs ys := by
    rw [lamTys, erase_all_erase_all]; exact trlp_of_per hxy
  obtain ⟨bs, hbs⟩ := Inox.Lowered.bind_all_ok' (hlen.trans (tcvl_length (perL_tcvl hxy)))
  obtain ⟨bs', -, hE'⟩ := tenv_bind (Ts := lamTys σ ps) hE hR hbs
  have hx : TCVL O P (erase_all (lamTys σ ps)) xs := by
    rw [lamTys, erase_all_erase_all]; exact perL_tcvl hxy
  obtain ⟨v, ⟨m, hm⟩, -⟩ := valuedR_sound (evalOk_of_sound hO) hGT (rich_per hO.toSoundRest hM hGT htot hQ) _ _ hag _ _ b _ hv
    (EvalAdmits.apply hGT hU hB hV hag (tcva_fn_ask hC)) (Rooted.bind ⟨[], rfl, fun _ _ => rfl⟩ hlen hbs)
    (ctxV_bind hV hx hbs)
    (.bind hlen hbs fun x hx hxb => hB x (by simp [occurs_free, hx, hxb]))
    (fun _ _ _ hf => by simp at hf) fun _ => tenvp_left hE'
  refine ⟨max m 0 + 1, v, ?_⟩
  rw [apply, dite_eq_right (by omega), hbs]
  exact eval_up (evalOk_of_sound hO) (by omega) hm

/-- The parts of the levels up to `N`, and none above. -/
def cutParts (P : Program) (GT : List (Callee × List Ty × List Ty × Ty)) (N k : Nat) :
    List (Id × Ty) → Parts :=
  if k ≤ N then levelParts P GT k else fun _ => ⟨fun _ => false, fun _ => false, fun _ _ _ => false, false, false⟩

/-- The levels up to `N` are levels, if evaluation by those below keeps the relation. -/
theorem levels_cut (hM : CallMono O P) {N : Nat}
    (hN : ∀ k < N, ∀ n, PerEval (fnSpec O P) GT (levelParts P GT k) n) :
    Levels (fnSpec O P) GT (cutParts P GT N) := by
  have hlam : ∀ {k σ Γ ps b U}, (levelParts P GT (k + 1) σ).lam Γ ps b = true →
      tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = some U →
      ((perTys P (lamTys σ ps) = true ∧ perTy P (erase U) = true) ∧
        partsOk (levelParts P GT k σ) (tcE (pCs P) (pSs P) GT σ)
          ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = true) ∧
        (looseFn (.FunctionType (lamTys σ ps) (erase U)) = true ∨
          valuedR (pFs P) (pCs P) (pSs P) GT (keepsIn P GT (levelParts P GT k)) 1000 true σ []
            ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = true) := by
    intro k σ Γ ps b U h hU
    rw [levelParts_succ] at h
    simpa only [mkParts, hU, Bool.and_eq_true, Bool.or_eq_true] using h
  have hform : ∀ k, ∃ below n S, levelParts P GT k =
      mkParts P GT (callsFix P GT below n S) below := by
    intro k
    cases k with
    | zero => exact ⟨_, _, _, levelParts_zero⟩
    | succ k => exact ⟨_, _, _, levelParts_succ k⟩
  have hc : ∀ k, (k ≤ N ∧ cutParts P GT N k = levelParts P GT k) ∨
      cutParts P GT N k = fun _ => ⟨fun _ => false, fun _ => false, fun _ _ _ => false, false, false⟩ := by
    intro k
    by_cases h : k ≤ N
    · exact .inl ⟨h, by simp only [cutParts, h, ite_true]⟩
    · exact .inr (by simp only [cutParts, h, ite_false])
  -- a lambda of a level is one of `levelParts`, whose level below is not cut
  have hl : ∀ {k σ Γ ps b}, (cutParts P GT N (k + 1) σ).lam Γ ps b = true →
      k < N ∧ (levelParts P GT (k + 1) σ).lam Γ ps b = true := by
    intro k σ Γ ps b h
    rcases hc (k + 1) with ⟨hk, e⟩ | e
    · exact ⟨hk, by rwa [e] at h⟩
    · rw [e] at h; cases h
  refine ⟨fun k σ => ?_, fun k σ c g h hg => ?_, fun k σ g hg q hq he nm tps ids pts r body hl => ?_,
    fun k σ g hg q hq hu => ?_, fun σ Γ ps b => ?_, fun k σ Γ ps b U h hU => ?_, fun {Ts U v} hp he hv => ?_,
    fun k σ Γ ps b U ht h hU tys vs vs' hag hE hV hC hB xs ys hxy => ?_⟩
  · rcases hc k with ⟨-, e⟩ | e <;> rw [e]
    obtain ⟨_, _, _, h⟩ := hform k; rw [h]; rfl
  · rcases hc k with ⟨-, e⟩ | e <;> rw [e] at h ⊢
    · obtain ⟨_, _, _, h'⟩ := hform k
      rw [h'] at h ⊢
      simpa only [mkParts, hg] using h
    · cases h
  · rcases hc k with ⟨-, e⟩ | e <;> rw [e] at hg ⊢
    · obtain ⟨_, _, _, h⟩ := hform k
      rw [h] at hg ⊢
      have := List.all_eq_true.mp (callsFix_ok _ _) g
        (List.contains_iff_mem.mp (Bool.and_eq_true_iff.1 hg).1)
      have := List.all_eq_true.mp this q hq
      simpa [he, hl] using this
    · cases hg
  · rcases hc k with ⟨-, e⟩ | e <;> rw [e] at hg
    · obtain ⟨_, _, _, h⟩ := hform k
      rw [h] at hg
      have := List.all_eq_true.mp (Bool.and_eq_true_iff.1 hg).2 q hq
      simp [hu] at this
    · cases hg
  · rcases hc 0 with ⟨-, e⟩ | e <;> rw [e]
    rw [levelParts_zero]; rfl
  · obtain ⟨hk, h⟩ := hl h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := hlam h hU
    refine ⟨h1, h2, ?_⟩
    rcases hc k with ⟨-, e⟩ | e
    · rw [e]; exact h3
    · simp only [cutParts, Nat.le_of_lt hk, ite_true]; exact h3
  · exact ⟨he, hp, tcva_fn_ask hv, hv⟩
  · obtain ⟨hk, h⟩ := hl h
    obtain ⟨⟨⟨h1, -⟩, -⟩, h4⟩ := hlam h hU
    have h4 := h4.resolve_left (by rw [looseFn, ht.2]; exact Bool.false_ne_true)
    exact clo_valued hO hGT hM ht.1 (hN k hk) h4 hag hE hV.1 hB hU hC hxy

/-- Evaluation by a level keeps the relation. -/
theorem per_levels (hM : CallMono O P) : ∀ (N k : Nat), k ≤ N → ∀ n,
    PerEval (fnSpec O P) GT (levelParts P GT k) n := by
  have step : ∀ N, (∀ k < N, ∀ n, PerEval (fnSpec O P) GT (levelParts P GT k) n) → ∀ k ≤ N, ∀ n,
      PerEval (fnSpec O P) GT (levelParts P GT k) n := by
    intro N hN k hk n
    have := per_eval hO.toSoundRest hM (applyMono_withAnswers (P := P) hO O.answer) hGT
      (levels_cut hO hGT hM hN) k n
    rwa [show cutParts P GT N k = levelParts P GT k by simp only [cutParts, hk, ite_true]] at this
  intro N
  induction N with
  | zero => exact step 0 fun k hk => by omega
  | succ N ih => exact step (N + 1) fun k hk => ih k (by omega)

end

/-! ## Values equivalent to related ones -/

/-- Values of a type that are equivalent to related ones are related. -/
theorem per_ev_ends [KeepsAdmitted O P] (hO : Runs O P) (T : Ty) {a a' b b' : Value}
    (h : PerS O P T b b') (e : Inox.Equivalent.EV a b) (e' : Inox.Equivalent.EV a' b')
    (ha : TCV O P T a) (ha' : TCV O P T a') : PerS O P T a a' := by
  refine perT_coind (fun T a a' => ∃ b b', PerS O P T b b' ∧ Inox.Equivalent.EV a b ∧
    Inox.Equivalent.EV a' b' ∧ TCV O P T a ∧ TCV O P T a')
    (fun T a a' ⟨_, _, _, _, _, h, h'⟩ => ⟨h, h'⟩) (fun T a a' hc => ?_) ⟨b, b', h, e, e', ha, ha'⟩
  obtain ⟨b, b', h, e, e', ha, ha'⟩ := hc
  refine ⟨h.1, ?_⟩
  have key : ∀ {Us : List Ty} {as as' bs bs' : List Value},
      PerL (fnSpec O P) Us bs bs' → equiv_values as bs = true → equiv_values as' bs' = true →
      TCVL O P Us as → TCVL O P Us as' →
      RelL (fun T a a' => ∃ b b', PerS O P T b b' ∧ Inox.Equivalent.EV a b ∧
        Inox.Equivalent.EV a' b' ∧ TCV O P T a ∧ TCV O P T a') Us as as' := by
    intro Us
    induction Us with
    | nil => intro as as' bs bs' _ _ _ ha ha'; cases ha; cases ha'; trivial
    | cons U Us ih =>
      intro as as' bs bs' h e e' ha ha'
      cases ha with | cons ha ta =>
      cases ha' with | cons ha' ta' =>
      cases bs <;> cases bs' <;> simp only [PerL] at h
      unfold equiv_values at e e'
      simp only [Bool.and_eq_true] at e e'
      exact ⟨⟨_, _, h.1, e.1, e'.1, ha, ha'⟩, ih h.2 e.2 e'.2 ta ta'⟩
  cases T
  case FunctionType Ts U =>
    have h' := perT_fn h
    have adm : ∀ {f g : Value}, (fnSpec O P).adm (.FunctionType Ts U) g →
        TCV O P (.FunctionType Ts U) f → (fnSpec O P).adm (.FunctionType Ts U) f := by
      intro f g hg hf
      exact ⟨hg.1, hg.2.1, tcva_fn_ask hf, hf⟩
    simp only [PerF]
    refine ⟨adm h'.1 ha, adm h'.2.1 ha', fun xs ys hxy => ?_⟩
    have hxy := perL_iff_relL.2 hxy
    have h1 := h'.2.2 xs ys hxy
    have up : ∀ {f g : Value} {xs : List Value} {n : Int} {r : Value}, Inox.Equivalent.EV f g →
        apply O P true n f xs = .Ok r → ∃ s, apply O P true n g xs = .Ok s ∧ Inox.Equivalent.EV r s :=
      fun e hr => (hO.ev e (Inox.Equivalent.values_refl' _)).ok hr
    have ty : ∀ {f : Value} {xs : List Value} {n : Int} {r : Value}, TCV O P (.FunctionType Ts U) f →
        TCVL O P Ts xs → apply O P true n f xs = .Ok r → TCV O P U r := fun hf hx hr =>
      tcva_apply (fun _ => tcva_eval_at hO.rest hO.mono _) hf hx hr
    have hx := perL_tcvl hxy
    have hy := perL_tcvl (perL_symm hxy)
    refine ⟨fun ht => ?_, fun n r hr => ?_, fun m s hs => ?_⟩
    · obtain ⟨n, r, hr⟩ := h1.1 ht
      obtain ⟨s, hs, -⟩ := up (Inox.Equivalent.eqv_symm e) hr
      exact ⟨n, s, hs⟩
    · obtain ⟨r1, hr1, e1⟩ := up e hr
      obtain ⟨m, s1, hs1, hrs⟩ := h1.2.1 n r1 hr1
      obtain ⟨s, hs, e2⟩ := up (Inox.Equivalent.eqv_symm e') hs1
      exact ⟨m, s, hs, _, _, hrs, e1, Inox.Equivalent.eqv_symm e2, ty ha hx hr, ty ha' hy hs⟩
    · obtain ⟨s1, hs1, e1⟩ := up e' hs
      obtain ⟨n, r1, hr1, hrs⟩ := h1.2.2 m s1 hs1
      obtain ⟨r, hr, e2⟩ := up (Inox.Equivalent.eqv_symm e) hr1
      exact ⟨n, r, hr, _, _, hrs, Inox.Equivalent.eqv_symm e2, e1, ty ha hx hr, ty ha' hy hs⟩
  case TupleType Ts =>
    obtain ⟨bs, bs', rfl, rfl, hl⟩ := perT_tuple.1 h
    obtain ⟨as, rfl, ta⟩ := tcv_tuple ha
    obtain ⟨as', rfl, ta'⟩ := tcv_tuple ha'
    obtain ⟨_, h1, e⟩ := (Inox.Equivalent.eqv_iff _ _).1 e
    cases h1
    obtain ⟨_, h1, e'⟩ := (Inox.Equivalent.eqv_iff _ _).1 e'
    cases h1
    simp only [PerF]
    exact ⟨as, as', rfl, rfl, key hl e e' ta ta'⟩
  case ADTType s tps =>
    simp only [PerF]
    cases hf : foTy (pSs P) (foSorts (pCs P) (pSs P)) (.ADTType s tps)
    · obtain ⟨-, c, bs, bs', Fs, rfl, rfl, hF, hl⟩ := (perT_adt hf).1 h
      obtain ⟨c1, as, Fs1, rfl, hF1, ta⟩ := tcv_adt ha
      obtain ⟨c2, as', Fs2, rfl, hF2, ta'⟩ := tcv_adt ha'
      obtain ⟨_, h1, e⟩ := (Inox.Equivalent.eqv_iff _ _).1 e
      simp only [Value.ADTV.injEq, true_and] at h1
      obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨_, h2, e'⟩ := (Inox.Equivalent.eqv_iff _ _).1 e'
      simp only [Value.ADTV.injEq, true_and] at h2
      obtain ⟨rfl, rfl⟩ := h2
      rw [hF] at hF1 hF2
      cases hF1; cases hF2
      exact .inr ⟨rfl, _, _, _, _, rfl, rfl, hF, key hl e e' ta ta'⟩
    · have h := (perT_fo_iff hf (fun _ h => by cases h)).1 h
      exact .inl ⟨hf, tcv_valTy ha, tcv_valTy ha', ((canonD_ev (foVal_of_tcv ha hf) e).trans
        h.2).trans (canonD_ev (foVal_of_tcv ha' hf) e').symm⟩
  case MapType K V =>
    simp only [PerF]
    cases hf : foTy (pSs P) (foSorts (pCs P) (pSs P)) (.MapType K V)
    · obtain ⟨-, -, hK, kb, tb, bs, db, kb', tb', bs', db', rfl, rfl, hd, -, hc⟩ := (perT_map hf).1 h
      obtain ⟨ka, ta, as, da, rfl, hxa, hda, hoa⟩ := tcv_map ha
      obtain ⟨ka', ta', as', da', rfl, hxa', hda', hoa'⟩ := tcv_map ha'
      obtain ⟨_, _, _, _, e1, hxb, hdb, -⟩ := tcv_map (perT_tcv _ _ _ h)
      cases e1
      obtain ⟨_, _, _, _, e1, hxb', hdb', -⟩ := tcv_map (perT_tcv _ _ _ (perT_symm _ _ _ h))
      cases e1
      obtain ⟨_, _, _, _, e1, -, -, hm, hed⟩ := (Inox.Equivalent.eqv_iff _ _).1 e
      cases e1
      obtain ⟨_, _, _, _, e1, -, -, hm', hed'⟩ := (Inox.Equivalent.eqv_iff _ _).1 e'
      cases e1
      exact .inr ⟨rfl, hK, ka, ta, as, da, ka', ta', as', da', rfl, rfl,
        ⟨db, db', hd, hed, hed', hda, hda'⟩, ⟨⟨hoa.1, hoa'.1⟩, hoa.2, hoa'.2⟩, fun κ =>
        relC_comp (R1 := fun T x y => ∃ b, (TCV O P T x ∧ TCV O P T b ∧ Inox.Equivalent.EV x b) ∧
            PerS O P T b y)
          (R2 := fun T y z => TCV O P T z ∧ TCV O P T y ∧ Inox.Equivalent.EV z y)
          (fun _ y _ ⟨b, e1, p⟩ e2 => ⟨b, y, p, e1.2.2, e2.2.2, e1.1, e2.1⟩)
          ⟨db, ⟨hda, hdb, hed⟩, hd⟩ ⟨hda', hdb', hed'⟩
          (fun _ he => mem_clsE_key he) (fun _ he => mem_clsE_key he) hK
          (relC_comp (R1 := fun T x y => TCV O P T x ∧ TCV O P T y ∧ Inox.Equivalent.EV x y)
            (R2 := PerS O P) (fun _ b _ e1 p => ⟨b, e1, p⟩) ⟨hda, hdb, hed⟩ hd
            (fun _ he => mem_clsE_key he) (fun _ he => mem_clsE_key he) hK
            (.inl (relM_cls κ (em_rel hK hxa hxb hm))) (hc κ))
          (relC_symm (fun _ _ h => h) (.inl (relM_cls κ (em_rel hK hxa' hxb' hm'))))⟩
    · have h := (perT_fo_iff hf (fun _ h => by cases h)).1 h
      exact .inl ⟨hf, tcv_valTy ha, tcv_valTy ha', ((canonD_ev (foVal_of_tcv ha hf) e).trans
        h.2).trans (canonD_ev (foVal_of_tcv ha' hf) e').symm⟩
  case SetType T =>
    simp only [PerF]
    cases hf : foTy (pSs P) (foSorts (pCs P) (pSs P)) (.SetType T)
    · obtain ⟨-, -, tb, bs, tb', bs', rfl, rfl, hl⟩ := (perT_set hf).1 h
      obtain ⟨ta, as, rfl, hxa, -⟩ := tcv_set ha
      obtain ⟨ta', as', rfl, hxa', -⟩ := tcv_set ha'
      obtain ⟨_, _, e1, -, he⟩ := (Inox.Equivalent.eqv_iff _ _).1 e
      cases e1
      obtain ⟨_, _, e1, -, he'⟩ := (Inox.Equivalent.eqv_iff _ _).1 e'
      cases e1
      refine .inr ⟨rfl, ta, as, ta', as', rfl, rfl, ?_⟩
      have s1 := evs_setR he
      have s2 := evs_setR he'
      refine ⟨fun a hm => ?_, fun a' hm => ?_⟩
      · obtain ⟨b, hb, e⟩ := s1.1 a hm
        obtain ⟨b', hb', h⟩ := hl.1 b hb
        obtain ⟨a', hm', e'⟩ := s2.2 b' hb'
        exact ⟨a', hm', b, b', h, e, e', hxa a hm, hxa' a' hm'⟩
      · obtain ⟨b', hb', e'⟩ := s2.1 a' hm
        obtain ⟨b, hb, h⟩ := hl.2 b' hb'
        obtain ⟨a, hm', e⟩ := s1.2 b hb
        exact ⟨a, hm', b, b', h, e, e', hxa a hm', hxa' a' hm⟩
    · have h := (perT_fo_iff hf (fun _ h => by cases h)).1 h
      exact .inl ⟨hf, tcv_valTy ha, tcv_valTy ha', ((canonD_ev (foVal_of_tcv ha hf) e).trans
        h.2).trans (canonD_ev (foVal_of_tcv ha' hf) e').symm⟩
  all_goals
    have h := (perT_base (fun _ _ h => by cases h) (fun _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h)).1 h
    simp only [PerF]
    exact ⟨h.2.1, tcv_valTy ha, tcv_valTy ha', ((canonD_ev (foVal_of_tcv ha h.2.1) e).trans h.2.2.2.2).trans
      (canonD_ev (foVal_of_tcv ha' h.2.1) e').symm⟩

/-! ## The check -/

/-- An expression of `sameB` has values of one class in environments of one class. -/
theorem evalSame_of_check [KeepsAdmitted O P] (on : ByResults.on) (hO : O.Sound) (hTW : O.TypingWF P)
    (hGT : GTOk P GT) {Γ : List (Id × Ty)} {e : Expr} {U : Ty}
    (hT : tcE (pCs P) (pSs P) GT [] Γ e = some U) (hL : LamsOk (.admitted O P) P GT [] Γ e) (h : sameB P GT Γ e = true) : EvalSame O P Γ e U := by
  simp only [sameB, hT, Bool.and_eq_true] at h
  obtain ⟨h, hU⟩ := h
  have hRuns := runs_of_sound (P := P) hO hTW
  have hB' : ∀ {vs e}, CtxBound Γ vs (.Lambda [] e) → CtxBound Γ vs e := fun h x hx =>
    h x (by simpa [occurs_free, occurs_free_params, mem_id, param_ids] using hx)
  have hev : ∀ {tys tys' : List TypeBinding} {vs : List Binding} {e e' : Expr} {n : Int} {v : Value},
      Inox.Equivalent.EV (.ClosureV [] e (.Env tys vs)) (.ClosureV [] e' (.Env tys' vs)) →
      eval O P true n (.Env tys vs) e = .Ok v →
      ∃ m v', eval O P true m (.Env tys' vs) e' = .Ok v' ∧ Inox.Equivalent.EV v v' := by
    intro tys tys' vs e e' n v hc hv
    have h1 : apply O P true (max n 0 + 1) (.ClosureV [] e (.Env tys vs)) [] = .Ok v := by
      rw [apply.eq_def]
      simp only [param_ids, bind_all, append_env]
      rw [dite_eq_right_of_eq_false (eq_false (by omega))]
      exact eval_up (evalOk_of_sound hO) (by omega) hv
    obtain ⟨v', h2, he⟩ := (hRuns.ev hc (Inox.Equivalent.values_refl' [])).ok h1
    rw [apply.eq_def] at h2
    simp only [param_ids, bind_all, append_env] at h2
    split at h2
    · cases h2
    · exact ⟨_, v', h2, he⟩
  have envRel_symm : ∀ {vs1 vs2 : List Binding}, EnvRel (PerS O P) Γ vs1 vs2 → EnvRel (PerS O P) Γ vs2 vs1 :=
    fun hP x T hx => (hP x T hx).imp (fun ⟨a, a', h1, h2, h3⟩ => ⟨a', a, h2, h1, perT_symm _ _ _ h3⟩) And.symm
  have ctxV_left : ∀ {vs1 vs2 : List Binding}, EnvRel (PerS O P) Γ vs1 vs2 → CtxV O P Γ vs1 :=
    fun hP x T a hx ha => by
      rcases hP x T hx with ⟨b, _, h1, _, h⟩ | ⟨h1, _⟩
      · cases h1.symm.trans ha; exact perT_tcv _ _ _ h
      · rw [h1] at ha; cases ha
  have tc : ∀ {vs : List Binding} {n : Int} {v : Value}, CtxV O P Γ vs → CtxBound Γ vs e →
      eval O P true n (.Env [] vs) e = .Ok v → TCV O P (erase U) v := fun hV hB hv =>
    tcva_eval_at hO.toSoundRest hRuns.mono _ GT hGT [] Γ e U [] _ [] _ hT (hL.root (.inr tysOk_nil)) rooted_self
      hV hB tyAgree_nil _ hv
  -- the values of the expression itself, which binds no types
  have hS : ∀ {vs1 vs2 : List Binding}, CtxBound Γ vs1 (.Lambda [] e) → CtxBound Γ vs2 (.Lambda [] e) →
      EnvRel (PerS O P) Γ vs1 vs2 → ∀ {n v}, eval O P true n (.Env [] vs1) e = .Ok v →
      ∃ m v', eval O P true m (.Env [] vs2) e = .Ok v' ∧ PerS O P (erase U) v v' := by
    intro vs1 vs2 b1 b2 hP n v hv
    obtain ⟨N, v1, hr, hN⟩ := per_levels hO hGT hRuns.mono sameLevels sameLevels (Nat.le_refl _) n []
      Γ e U [] vs1 vs2 hT (tenv_of_vals (hP.mono fun T a b h => trp_of_per h))
      ⟨ctxV_left hP, ctxV_left (envRel_symm hP)⟩ (admitsAt_of_lams hL (.inr tysOk_nil)) tyAgree_nil
      ⟨hB' b1, hB' b2⟩ h v hv
    exact ⟨N, v1, hN N (Int.le_refl _), (trq_iff_per hO.toSoundRest _ hU
      ⟨tc (ctxV_left hP) (hB' b1) hv, tc (ctxV_left (envRel_symm hP)) (hB' b2) (hN N (Int.le_refl _))⟩).1 hr⟩
  intro GT1 σ tys e1 vs1 vs2 hGT1 hag hT1 hc b0 b1 b2 hE
  have hP : EnvRel (PerS O P) Γ vs1 vs2 := hE.mono fun T a b h => (csame_iff_per on hO hTW).1 h
  refine ⟨fun n v hv => ?_, fun n v hv => ?_⟩
  · obtain ⟨n0, v0, h0, e0⟩ := hev hc hv
    obtain ⟨m, v', hv', hr⟩ := hS b1 b2 hP h0
    refine ⟨m, v', hv', (csame_iff_per on hO hTW).2 (per_ev_ends hRuns _ hr e0
      (Inox.Equivalent.eqv_refl _) (tcva_ev hO.toSoundRest KeepsAdmitted.ev (perT_tcv _ _ _ hr) e0)
      (perT_tcv _ _ _ (perT_symm _ _ _ hr)))⟩
  · obtain ⟨n0, v0, h0, -⟩ := hS b2 b1 (envRel_symm hP) hv
    obtain ⟨m, v', hv', -⟩ := hev (Inox.Equivalent.eqv_symm hc) h0
    exact ⟨m, v', hv'⟩

end Inox.Joined
