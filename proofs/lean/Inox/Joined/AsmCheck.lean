/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AsmBodies
public import Inox.Joined.GtOf
public import Inox.Joined.GenericCheck
import all Inox.Semantics

@[expose] public section

/-!
# A check of what a program assumes

`BodiesOk` asks for the type check of the bodies of a program and of what they assume. `bodyB` decides it of one body:
it computes the instances that the body and its assumptions call (`asmTable`, `bodyTable`), and checks that they are
consistent. The instances of uninterpreted functions are those that are declared (`unintsIn`); that their interpretations
type check is a condition of the theorem (`Covers`), which the check of the functions of a program can't decide.
-/

namespace Inox.Joined

open Inox.Semantics

/-- An instance of a function at its type arguments, with the types of its parameters and its result. -/
abbrev TInst := Callee × List Ty × List Ty × Ty

section
variable (P : Program)

/-- Whether `ok` holds of what `e` assumes in its well-typed parts, in its context, where `e` isn't too deep for the number. -/
def asmsAll (GT : List TInst) (σ : List (Id × Ty)) (ok : List (Id × Ty) → Expr → Bool) : Nat → List (Id × Ty) → Expr → Bool
  | 0, _, _ => false
  | n + 1, Γ, e => ((valKids e).all (asmsAll GT σ ok n Γ)) && match e with
    | .PropAssume p _ => ok Γ p
    | .Let y a c => asmsAll GT σ ok n Γ a && match tcE (pCs P) (pSs P) GT σ Γ a with
      | some U => asmsAll GT σ ok n ((y, U) :: Γ) c
      | none => true
    | .Lambda ps b => asmsAll GT σ ok n ((param_ids ps).zip
        (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b
    | _ => true

/-- What `e` assumes in its well-typed parts, each with its context. -/
def asmsIn (GT : List TInst) (σ : List (Id × Ty)) : Nat → List (Id × Ty) → Expr → List (List (Id × Ty) × Expr)
  | 0, _, _ => []
  | n + 1, Γ, e => ((valKids e).flatMap (asmsIn GT σ n Γ)) ++ match e with
    | .PropAssume p _ => [(Γ, p)]
    | .Let y a c => asmsIn GT σ n Γ a ++ match tcE (pCs P) (pSs P) GT σ Γ a with
      | some U => asmsIn GT σ n ((y, U) :: Γ) c
      | none => []
    | .Lambda ps b => asmsIn GT σ n ((param_ids ps).zip
        (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b
    | _ => []

/-- What an expression assumes depends on the constructors and sorts of the program only. -/
theorem AsmOf.reP {P P' : Program} (hc : pCs P = pCs P') (hs : pSs P = pSs P') {GT : List TInst} {σ Γ Δ : List (Id × Ty)}
    {e p : Expr} (h : AsmOf P GT σ Γ e Δ p) : AsmOf P' GT σ Γ e Δ p := by
  induction h with
  | here => exact .here
  | kid ha _ ih => exact .kid ha ih
  | letV ha _ ih => exact .letV (hc ▸ hs ▸ ha) ih
  | letA _ ih => exact .letA ih
  | lam _ ih => exact .lam ih

/-- `opT` depends on the constructors and sorts of the program only. -/
theorem opT_reP {P P' : Program} (hc : pCs P = pCs P') (hs : pSs P = pSs P') {GT : List TInst} {σ : List (Id × Ty)} :
    ∀ (s : Nat) (e : Expr), sizeOf e < s → ∀ {Γ : List (Id × Ty)}, opT P GT σ Γ e = opT P' GT σ Γ e
  | 0, _, h => by omega
  | s + 1, e, hz => by
    rename_i Γ
    have ih : ∀ a : Expr, sizeOf a < s → ∀ {Γ : List (Id × Ty)},
        operT P GT σ (fun _ _ => true) Γ a = operT P' GT σ (fun _ _ => true) Γ a := fun a ha _ => opT_reP hc hs s a ha
    have ihL : ∀ es : List Expr, sizeOf es < s → opersT P GT σ (fun _ _ => true) Γ es = opersT P' GT σ (fun _ _ => true) Γ es := by
      intro es hes
      rw [Bool.eq_iff_iff, opersT_iff, opersT_iff]
      exact forall₂_congr fun a ha => by rw [ih a (by have := List.sizeOf_lt_of_mem ha; omega)]
    unfold opT
    cases e <;> simp only [operT, hc, hs] <;> simp at hz <;>
      first
        | exact ihL _ (by omega)
        | exact ih _ (by omega)
        | rw [ih _ (by omega), ih _ (by omega), ih _ (by omega)]
        | rw [ih _ (by omega), ih _ (by omega)]

theorem asmsAll_ok {P : Program} {GT : List TInst} {σ : List (Id × Ty)} {ok : List (Id × Ty) → Expr → Bool}
    {Γ Δ : List (Id × Ty)} {e p : Expr} (h : AsmOf P GT σ Γ e Δ p) :
    ∀ {n : Nat}, asmsAll P GT σ ok n Γ e = true → ok Δ p = true := by
  induction h with
  | here =>
    intro n h
    cases n with
    | zero => cases h
    | succ n => simp only [asmsAll, Bool.and_eq_true] at h; exact h.2
  | kid ha _ ih =>
    intro n h
    cases n with
    | zero => cases h
    | succ n => simp only [asmsAll, Bool.and_eq_true] at h; exact ih (List.all_eq_true.1 h.1 _ ha)
  | letV ha _ ih =>
    intro n h
    cases n with
    | zero => cases h
    | succ n => simp only [asmsAll, Bool.and_eq_true, ha] at h; exact ih h.2.2
  | letA _ ih =>
    intro n h
    cases n with
    | zero => cases h
    | succ n => simp only [asmsAll, Bool.and_eq_true] at h; exact ih h.2.1
  | lam _ ih =>
    intro n h
    cases n with
    | zero => cases h
    | succ n => simp only [asmsAll, Bool.and_eq_true] at h; exact ih h.2

/-! ## The table of an assumption -/

/-- Whether `e` names only the type parameters `X`. -/
def onlyB (X : List Id) (e : Expr) : Bool :=
  Inox.Input.exprEq (Inox.TypeSubst.esubst (Inox.TypeSubst.outS fun x => X.contains x) e) e

/-- Whether the instance `q` is what `TabOk` asks of an instance of a function or of an assumption, with the instances `GT`. -/
def instB (GT : List TInst) (q : TInst) : Bool :=
  match q.1 with
  | .UninterpretedFun _ => false
  | .Assumption p σ Γ => q.2.1.isEmpty && q.2.2.1.isEmpty && ebeq q.2.2.2 .BooleanType &&
      mmE false p && !eqVarsE (pCs P) (pSs P) Γ p && !eqVars (pCs P) (pSs P) Γ p && fnsAssume (progFuns P) p &&
      propTc (pCs P) (pSs P) GT σ Γ p
  | .DefinedFun g => tcGtOne (progFuns P) (pCs P) (pSs P) GT q && match lookup_fun (progFuns P) g with
    | .Ok (.FunDef _ tparams _ pts r body) => onlyB tparams body && mmE false body &&
        (pts.all fun T => (tyParsIn (erase T)).all tparams.contains) && (tyParsIn (erase r)).all tparams.contains
    | _ => false

/-- The instances `D` give the uninterpreted functions of `U` the types of `U`, and are consistent with the program. -/
def Covers (U D : List TInst) : Prop :=
  TabOk P D ∧ InstAgree U D

end

section
variable {P : Program}

theorem covers_nil : Covers P [] [] :=
  ⟨⟨gtOk_nil, (by simp), (by simp), by simp⟩, fun _ _ _ _ h => by simp [findK] at h⟩

theorem instAgree_app {G U D : List TInst} (h : InstAgree U D) : InstAgree (G ++ U) (G ++ D) := by
  intro k tps Ts T hf
  cases hg : findK G k tps with
  | some r => rw [findK_append hg] at hf ⊢; exact ⟨_, _, hf, rfl, rfl⟩
  | none =>
    have e : ∀ L, findK (G ++ L) k tps = findK L k tps := fun L => by
      unfold findK at hg ⊢
      rw [Option.map_eq_none_iff] at hg
      rw [List.find?_append, hg, Option.none_or]
    rw [e] at hf ⊢
    exact h _ _ _ _ hf

/-- An instance that is consistent with some instances is so with others that extend them. -/
theorem InstOk.up {GT GT' : List TInst} (hA : InstAgree GT GT') {q : TInst} (h : InstOk P GT q) : InstOk P GT' q := by
  obtain ⟨k, tps, Ts, U⟩ := q
  cases k with
  | DefinedFun g =>
    obtain ⟨nm, tparams, ids, pts, r, body, hl, h1, h2, h3⟩ := h
    exact ⟨nm, tparams, ids, pts, r, body, hl, h1, h2, tcE_mono hA _ _ _ h3⟩
  | UninterpretedFun f =>
    obtain ⟨h0, f', us, ps, pts, r, body, hl, h1, h2, h3⟩ := h
    exact ⟨h0, f', us, ps, pts, r, body, hl, h1, h2, tcE_mono hA _ _ _ h3⟩
  | Assumption p σ Γ => exact ⟨h.1, h.2.imp fun _ _ _ h => propTc_mono hA h⟩

/-- **A table whose instances are checked is consistent**, with interpretations that are. -/
theorem tabOk_of_inst {S : USig} (hS : SigsOk P S) {G U D : List TInst} (h : G.all (instB P (G ++ U)) = true) (hD : Covers P U D) :
    TabOk P (G ++ D) := by
  have hA := instAgree_app (G := G) hD.2
  have hg : ∀ q ∈ G, instB P (G ++ U) q = true := List.all_eq_true.1 h
  have hsig : GTSig P S G := by
    intro q hq
    have := hg q hq
    obtain ⟨k, tps, Ts, V⟩ := q
    cases k with
    | UninterpretedFun => cases this
    | Assumption p σ Γ =>
      simp only [instB, Bool.and_eq_true, List.isEmpty_iff] at this
      simp only [Prod.mk.injEq]
      exact ⟨this.1.1.1.1.1.1.2, ebeq_sound this.1.1.1.1.1.2⟩
    | DefinedFun g =>
      simp only [instB, tcGtOne, Bool.and_eq_true] at this
      replace this := this.1
      split at this
      · next nm tparams ids pts r body hl =>
        simp only [Bool.and_eq_true, beq_iff_eq] at this
        exact ⟨nm, tparams, ids, pts, r, body, hl, this.1.2, ebeqs_sound this.1.1.1.1.2, ebeq_sound this.1.1.1.2⟩
      · cases this
  have hA' : InstAgree D (G ++ D) := instAgree_shadow_sig hsig (hD.1.ok.sig hS)
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩ <;> rcases List.mem_append.1 hq with hq | hq
  · have := hg q hq
    obtain ⟨k, tps, Ts, V⟩ := q
    cases k with
    | UninterpretedFun => cases this
    | Assumption p σ Γ =>
      simp only [instB, Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at this
      exact ⟨⟨this.1.1.1.1.1.1.1, this.1.1.1.1.1.1.2, ebeq_sound this.1.1.1.1.1.2⟩, .base this.1.1.2 this.1.2 (propTc_mono hA this.2)⟩
    | DefinedFun g =>
      simp only [instB, tcGtOne, Bool.and_eq_true] at this
      replace this := this.1
      split at this
      · next nm tparams ids pts r body hl =>
        simp only [Bool.and_eq_true, beq_iff_eq] at this
        obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := this
        refine ⟨nm, tparams, ids, pts, r, body, hl, h1, ⟨ebeqs_sound h2, ebeq_sound h3, h4, h5⟩, ?_⟩
        split at h6
        · next U' hU => rw [← ebeq_sound h6]; exact tcE_mono hA _ _ _ hU
        · cases h6
      · cases this
  · exact (hD.1.ok q hq).up hA'
  · intro g hk nm tparams ids pts r body hl
    have := hg q hq
    simp only [instB, hk, hl, Bool.and_eq_true] at this
    obtain ⟨-, ⟨⟨h1, h4⟩, h2⟩, h3⟩ := this
    exact ⟨⟨Inox.Input.exprEq_eq h1, h4⟩, fun T hT x hx => List.contains_iff_mem.1 (List.all_eq_true.1 (List.all_eq_true.1 h2 T hT) x hx),
      fun x hx => List.contains_iff_mem.1 (List.all_eq_true.1 h3 x hx)⟩
  · exact hD.1.fn q hq
  · intro f hk
    have := hg q hq
    simp only [instB, hk] at this
    cases this
  · exact hD.1.it q hq
  · intro p s1 Γ1 hk
    have := hg q hq
    simp only [instB, hk, Bool.and_eq_true, Bool.not_eq_true'] at this
    exact ⟨this.1.1.1.1.2, this.1.1.1.2, this.1.2, propTc_mono hA this.2⟩
  · intro p s1 Γ1 hk
    obtain ⟨h0, h1, h2, h3⟩ := hD.1.asm q hq p s1 Γ1 hk
    exact ⟨h0, h1, h2, propTc_mono hA' h3⟩

/-! ## The instances of an assumption and of a body -/

/-- The Boolean expressions of the proposition `p`, up to the depth `n`. -/
def propOps : Nat → Expr → List Expr
  | 0, _ => []
  | n + 1, e => match e with
    | .Forall _ b | .PropNot b => propOps n b
    | .PropAnd es | .PropOr es => es.flatMap (propOps n)
    | .PropImplies a b | .PropEquals a b => propOps n a ++ propOps n b
    | .PropIf c a b => propOps n c ++ propOps n a ++ propOps n b
    | e => [e]

/-- The instances of the assumptions that the bodies of the instances `G` come to, in which those of `GT` are known. -/
def asmInsts (P : Program) (G GT : List TInst) : List TInst :=
  G.flatMap fun q => match q.1 with
    | .DefinedFun g => match lookup_fun (progFuns P) g with
      | .Ok (.FunDef _ tparams ids _ _ body) =>
        let σ := tparams.zip q.2.1
        ((asmsIn P GT σ 1000 (ids.zip q.2.2.1) body).filter fun a => !eqVarsE (pCs P) (pSs P) a.1 a.2).map fun a =>
          (.Assumption a.2 σ (a.1.map fun x => (x.1, erase x.2)), [], [], .BooleanType)
      | _ => []
    | _ => []

/-- `asmInsts`, `n` times: the assumptions that the earlier rounds find let the next ones read the types of more variables. -/
def asmRounds (P : Program) (G U : List TInst) : Nat → List TInst
  | 0 => []
  | n + 1 => asmInsts P G (G ++ U ++ asmRounds P G U n)

/-- The instances of functions and assumptions, and those of uninterpreted functions, that the proposition `p` calls, directly or
in the bodies of others. -/
def asmTable (R : InputRead) (p : Expr) : List TInst × List TInst :=
  let P := R.program
  let es := propOps 1000 p
  let G := tcInstIter R.funs R.ctors R.sorts (R.funs.length * 4 + 8) [] (es.flatMap (tcCallsE R.ctors R.sorts []))
  let own := es.flatMap unintCallsE
  let U := (own ++ G.flatMap fun q => match q.1 with
    | .DefinedFun g => match lookup_fun R.funs g with
      | .Ok (.FunDef _ tparams _ _ _ body) =>
        let at_ := fun e : Expr => (unintCallsE e).map fun c => (c.1, c.2.map (esubst fun x => (tparams.zip q.2.1).lookup x))
        at_ body ++ (asmsIn P [] [] 1000 [] body).flatMap fun a => (propOps 1000 a.2).flatMap at_
      | _ => []
    | _ => []).filterMap fun c => sigUnint R c.1 c.2
  (G ++ asmRounds P G U 4, U)

/-- Whether `p`, assumed in the context `Δ`, is about values that evaluation doesn't tell apart only if it type checks once, where
`okU` holds of the instances of uninterpreted functions that it calls. -/
def asmB (R : InputRead) (okU : List TInst → Bool) (Δ : List (Id × Ty)) (p : Expr) : Bool :=
  !eqVarsE R.ctors R.sorts Δ p ||
    let (G, U) := asmTable R p
    okU U && G.all (instB R.program (G ++ U)) && opT R.program (G ++ U) [] (fvCtx Δ p) p && onlyB (varTps Δ p) p &&
      mmE false p && (varTps Δ p).all (boundTps R.program).contains

/-- The instances of the functions that `e` calls, and of what it assumes, with its type parameters for themselves. -/
def bodyTable (R : InputRead) (Γ : List (Id × Ty)) (e : Expr) : Nat → List TInst
  | 0 => sigTable R e
  | n + 1 => sigTable R e ++ (asmsIn R.program (bodyTable R Γ e n) [] 1000 Γ e).map fun a =>
      (.Assumption a.2 [] (a.1.map fun x => (x.1, erase x.2)), [], [], .BooleanType)

/-- Whether the body `e` type checks with its type parameters for themselves, and so does what it assumes. -/
def bodyB (R : InputRead) (okU : List TInst → Bool) (Γ : List (Id × Ty)) (e : Expr) : Bool :=
  let GT := bodyTable R Γ e 4
  (tcE R.ctors R.sorts GT [] Γ e).isSome && asmsAll R.program GT [] (asmB R okU) 1000 Γ e

/-- Whether `e` assumes nothing, and isn't too deep for the number. -/
def noAsmIn : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e => (valKids e).all (noAsmIn n) && match e with
    | .PropAssume _ _ => false
    | .Let _ a c => noAsmIn n a && noAsmIn n c
    | .Lambda _ b => noAsmIn n b
    | _ => true

/-- Whether the lambdas of `e` assume nothing, and isn't too deep for the number. -/
def noLamAsm : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e => (valKids e).all (noLamAsm n) && match e with
    | .Let _ a c => noLamAsm n a && noLamAsm n c
    | .Lambda _ b => noAsmIn n b
    | _ => true

/-- **Whether the functions of the input that assume something, and what they assume, type check once with their type parameters**,
and the uninterpreted functions that those with lambdas that assume something call are of `okF`. -/
def bodiesB (R : InputRead) (okF : Id → Bool) (okU : List TInst → Bool) : Bool :=
  R.funs.all fun | .FunDef _ _ ids pts _ body => noAsmIn 1000 body || bodyB R okU (ids.zip (erase_all pts)) body &&
    (noLamAsm 1000 body || opsE (fnFits R.program) (fun f => okF f && sigFits R.declSig f) (selFits R.program) body &&
      (unintCallsE body).all fun c => okF c.1)

theorem noAsmIn_ok {p e : Expr} (h : Assumed p e) : ∀ {n : Nat}, noAsmIn n e = false := by
  induction h with
  | here => intro n; cases n <;> simp [noAsmIn]
  | kid ha _ ih =>
    intro n
    cases n with
    | zero => rfl
    | succ n =>
      rw [Bool.eq_false_iff]; intro h
      simp only [noAsmIn, Bool.and_eq_true] at h
      have := List.all_eq_true.1 h.1 _ ha
      rw [ih] at this; cases this
  | letA _ ih | letB _ ih | lam _ ih =>
    intro n
    cases n with
    | zero => rfl
    | succ n => simp [noAsmIn, ih]

theorem noLamAsm_ok {p e : Expr} (h : LamAssumed p e) : ∀ {n : Nat}, noLamAsm n e = false := by
  induction h with
  | kid ha _ ih =>
    intro n
    cases n with
    | zero => rfl
    | succ n =>
      simp only [noLamAsm, Bool.and_eq_false_iff]
      exact .inl (List.all_eq_false.2 ⟨_, ha, by simp [ih]⟩)
  | lam h =>
    intro n
    cases n with
    | zero => rfl
    | succ n => simp [noLamAsm, noAsmIn_ok h]
  | letA _ ih | letB _ ih =>
    intro n
    cases n with
    | zero => rfl
    | succ n => simp [noLamAsm, ih]

/-- `GTSig` depends on the functions of the program only. -/
theorem GTSig.reP {P P' : Program} (hf : progFuns P = progFuns P') {S : USig} {GT : List TInst} (h : GTSig P S GT) : GTSig P' S GT := by
  unfold GTSig at h ⊢; rwa [← hf]

theorem bodyTable_sig {R : InputRead} {S : USig} {P : Program} (Γ : List (Id × Ty)) {e : Expr} (hT : GTSig P S (sigTable R e)) :
    ∀ n, GTSig P S (bodyTable R Γ e n)
  | 0 => hT
  | n + 1 => fun q hq => by
    rcases List.mem_append.1 hq with hq | hq
    · exact hT q hq
    · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hq
      rfl

/-- **What `bodyB` accepts type checks once, and so does what it assumes**, whatever the interpretations, where they cover the
uninterpreted functions that the assumptions call. -/
theorem bodyB_ok {R : InputRead} {okU : List TInst → Bool} {is : List Interpretation} {S : USig}
    (hS : SigsOk { R with interps := is }.program S)
    (hU : ∀ U, okU U = true → ∃ D, Covers { R with interps := is }.program U D) {Γ : List (Id × Ty)} {e : Expr}
    (hT : GTSig { R with interps := is }.program S (sigTable R e)) (h : bodyB R okU Γ e = true) :
    BodyOk { R with interps := is }.program S Γ e := by
  simp only [bodyB, Bool.and_eq_true] at h
  obtain ⟨T, hT'⟩ := Option.isSome_iff_exists.1 h.1
  refine ⟨_, T, bodyTable_sig Γ hT 4, hT', fun Δ p hp => ?_⟩
  have := asmsAll_ok (P := R.program) (AsmOf.reP (P := { R with interps := is }.program) (P' := R.program) rfl rfl hp) h.2
  simp only [asmB, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at this
  refine this.imp id fun ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ => ?_
  obtain ⟨D, hD⟩ := hU _ h1
  exact ⟨_, tabOk_of_inst hS h2 hD, opT_mono (instAgree_app hD.2)
    ((opT_reP (P := { R with interps := is }.program) (P' := R.program) rfl rfl _ p (Nat.lt_succ_self _)).trans h3),
    Inox.Input.exprEq_eq h4, h5, fun x hx => List.all_eq_true.1 h6 x hx⟩

/-! ## The types of the uninterpreted functions -/

/-- `S` gives the uninterpreted functions of `f` the types that the input declares, in the instances at their type arguments. -/
def SigLike (R : InputRead) (S : USig) (f : Id) : Prop :=
  (sigFits R.declSig f = true → sigFits S f = true) ∧ ∀ us : List Ty, (R.declSig f).1.length = us.length →
    (S f).1.length = us.length ∧
      erase_all ((R.declSig f).2.1.map (esubst fun x => ((R.declSig f).1.zip us).lookup x)) =
        erase_all ((S f).2.1.map (esubst fun x => ((S f).1.zip us).lookup x)) ∧
      erase (esubst (fun x => ((R.declSig f).1.zip us).lookup x) (R.declSig f).2.2) =
        erase (esubst (fun x => ((S f).1.zip us).lookup x) (S f).2.2)

/-- The declared types are the declared types. -/
theorem sigLike_of_eq {R : InputRead} {S : USig} {f : Id} (h : S f = R.declSig f) : SigLike R S f :=
  ⟨fun hf => by simpa only [sigFits, h] using hf, fun _ hl => by rw [h]; exact ⟨hl, rfl, rfl⟩⟩

/-- **The interpretations of a function without type parameters have the types that it is given**, so all that are consistent
with them give it the same ones. -/
theorem sigLike_of_interp {R : InputRead} {P : Program} {S S' : USig} (hS : SigsOk P S) (hS' : SigsOk P S') {f : Id}
    (hd : S' f = R.declSig f) {qs : List Id} {pts : List Ty} {r : Ty} {body : Expr}
    (hm : Interpretation.Interpretation f [] qs pts r body ∈ pIs P) : SigLike R S f := by
  obtain ⟨l1, a1, r1⟩ := hS.2 f [] qs pts r body hm
  obtain ⟨l2, a2, r2⟩ := hS'.2 f [] qs pts r body hm
  have n1 := List.eq_nil_of_length_eq_zero l1
  have n2 := List.eq_nil_of_length_eq_zero l2
  rw [hd] at n2 a2 r2
  rw [n1] at a1 r1
  rw [n2] at a2 r2
  rw [List.zip_nil_left, esubsts_nil] at a1 a2
  rw [List.zip_nil_left, esubst_nil, erase_erase] at r1 r2
  refine ⟨fun h => ?_, fun us hl => ?_⟩
  · simp only [sigFits, n1, n2] at h ⊢
    rwa [← r1, r2]
  · rw [n2] at hl
    obtain rfl := List.eq_nil_of_length_eq_zero hl.symm
    rw [n1, n2, List.zip_nil_left, esubsts_nil, esubsts_nil, esubst_nil, esubst_nil, erase_erase, erase_erase]
    exact ⟨rfl, a2.symm.trans a1, r2.symm.trans r1⟩

/-- The table of a body has the types of `S`, where the uninterpreted functions that it calls have. -/
theorem sigTable_like {R : InputRead} {S : USig} {e : Expr} (h : ∀ c ∈ unintCallsE e, R.unintTys.any (·.1 == c.1) = true → SigLike R S c.1) :
    GTSig R.program S (sigTable R e) := by
  intro q hq
  rcases List.mem_append.1 hq with hq' | hq'
  · exact sigTable_ok (S := R.declSig) (.of_eq fun _ _ => rfl) e q hq |> fun h => by
      obtain ⟨c, -, hc⟩ := List.mem_filterMap.1 hq'
      unfold sigFn at hc
      split at hc
      · split at hc
        · cases hc; exact h
        · cases hc
      · cases hc
  · obtain ⟨c, hm, hc⟩ := List.mem_filterMap.1 hq'
    unfold sigUnint at hc
    split at hc
    · next hlen =>
      cases hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hlen
      exact (h c hm hlen.1).2 _ hlen.2
    · cases hc

/-- **The check of the functions of an input gives what is asked of its programs**, whatever the interpretations, where what they
assume type checks too. -/
theorem bodiesB_ok {R : InputRead} {okF : Id → Bool} {okU : List TInst → Bool} (h : bodiesB R okF okU = true) {is : List Interpretation} {S0 S : USig}
    (hS0 : SigsOk { R with interps := is }.program S0) (hR0 : ∀ f, R.unintTys.any (·.1 == f) = true → SigLike R S0 f)
    (hS : SigsOk { R with interps := is }.program S) (hR : ∀ f, okF f = true → SigLike R S f)
    (hU : ∀ U, okU U = true → ∃ D, Covers { R with interps := is }.program U D) (hc : closedTC R.program = true)
    (hI : ∀ f us qs pts r body, Interpretation.Interpretation f us qs pts r body ∈ is → (∃ p, Assumed p body) →
      BodyOk { R with interps := is }.program S0 (qs.zip (erase_all pts)) body ∧
        opsE (fnFits R.program) (sigFits S) (selFits R.program) body = true ∧
          BodyOk { R with interps := is }.program S (qs.zip (erase_all pts)) body) :
    BodiesOk { R with interps := is }.program S0 S where
  sigs0 := hS0
  sigs := hS
  closed := hc
  it := hI
  fn f tparams ids pts r body hm ha := by
    have := List.all_eq_true.1 h _ hm
    obtain ⟨p, ha⟩ := ha
    simp only [noAsmIn_ok ha, Bool.false_or, Bool.and_eq_true] at this
    exact bodyB_ok hS0 hU ((sigTable_like fun c _ hc => hR0 _ hc).reP rfl) this.1
  fnLam f tparams ids pts r body hm ha := by
    have := List.all_eq_true.1 h _ hm
    obtain ⟨p, ha⟩ := ha
    simp only [noAsmIn_ok ha.assumed, noLamAsm_ok ha, Bool.false_or, Bool.and_eq_true] at this
    refine ⟨opsE_mono (fun _ h => h) (fun f hf => ?_) (fun _ h => h) _ this.2.1,
      bodyB_ok hS hU ((sigTable_like fun c hc _ => hR _ (List.all_eq_true.1 this.2.2 c hc)).reP rfl) this.1⟩
    rw [Bool.and_eq_true] at hf
    exact (hR f hf.1).1 hf.2
end

end Inox.Joined
