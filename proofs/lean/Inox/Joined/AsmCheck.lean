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
      !eqVarsE (pCs P) (pSs P) Γ p && !eqVars (pCs P) (pSs P) Γ p && fnsAssume (progFuns P) p &&
      propTc (pCs P) (pSs P) GT σ Γ p
  | .DefinedFun g => tcGtOne (progFuns P) (pCs P) (pSs P) GT q && match lookup_fun (progFuns P) g with
    | .Ok (.FunDef _ tparams _ pts r body) => onlyB tparams body &&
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
      exact ⟨this.1.1.1.1.1.2, ebeq_sound this.1.1.1.1.2⟩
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
      exact ⟨⟨this.1.1.1.1.1.1, this.1.1.1.1.1.2, ebeq_sound this.1.1.1.1.2⟩, .base this.1.1.2 this.1.2 (propTc_mono hA this.2)⟩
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
    obtain ⟨-, ⟨h1, h2⟩, h3⟩ := this
    exact ⟨Inox.Input.exprEq_eq h1, fun T hT x hx => List.contains_iff_mem.1 (List.all_eq_true.1 (List.all_eq_true.1 h2 T hT) x hx),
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
    exact ⟨this.1.1.1.2, this.1.2, propTc_mono hA this.2⟩
  · intro p s1 Γ1 hk
    obtain ⟨h1, h2, h3⟩ := hD.1.asm q hq p s1 Γ1 hk
    exact ⟨h1, h2, propTc_mono hA' h3⟩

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
    okU U && G.all (instB R.program (G ++ U)) && opT R.program (G ++ U) [] (fvCtx Δ p) p && onlyB (varTps Δ p) p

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
def noAsm : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e => (valKids e).all (noAsm n) && match e with
    | .PropAssume _ _ => false
    | .Let _ a c => noAsm n a && noAsm n c
    | .Lambda _ b => noAsm n b
    | _ => true

/-- **Whether the functions of the input, and what they assume, type check once with their type parameters.** -/
def bodiesB (R : InputRead) (okU : List TInst → Bool) : Bool :=
  R.funs.all fun | .FunDef _ _ ids pts _ body => noAsm 1000 body ||
    (opsE (fnFits R.program) (fun f => R.unintTys.any (·.1 == f) && sigFits R.declSig f) (selFits R.program) body &&
      bodyB R okU (ids.zip (erase_all pts)) body)

theorem noAsm_ok {p e : Expr} (h : Assumed p e) : ∀ {n : Nat}, noAsm n e = false := by
  induction h with
  | here => intro n; cases n <;> simp [noAsm]
  | kid ha _ ih =>
    intro n
    cases n with
    | zero => rfl
    | succ n =>
      rw [Bool.eq_false_iff]; intro h
      simp only [noAsm, Bool.and_eq_true] at h
      have := List.all_eq_true.1 h.1 _ ha
      rw [ih] at this; cases this
  | letA _ ih | letB _ ih | lam _ ih =>
    intro n
    cases n with
    | zero => rfl
    | succ n => simp [noAsm, ih]

theorem bodyTable_sig {R : InputRead} {S : USig} (hS : R.SigAgree S) (is : List Interpretation) (Γ : List (Id × Ty)) (e : Expr) :
    ∀ n, GTSig { R with interps := is }.program S (bodyTable R Γ e n)
  | 0 => sigTable_ok (R := { R with interps := is }) hS e
  | n + 1 => fun q hq => by
    rcases List.mem_append.1 hq with hq | hq
    · exact sigTable_ok (R := { R with interps := is }) hS e q hq
    · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hq
      rfl

/-- **What `bodyB` accepts type checks once, and so does what it assumes**, whatever the interpretations, where they cover the
uninterpreted functions that the assumptions call. -/
theorem bodyB_ok {R : InputRead} {okU : List TInst → Bool} {is : List Interpretation} {S : USig}
    (hS : SigsOk { R with interps := is }.program S) (hR : R.SigAgree S)
    (hU : ∀ U, okU U = true → ∃ D, Covers { R with interps := is }.program U D) {Γ : List (Id × Ty)} {e : Expr}
    (h : bodyB R okU Γ e = true) : BodyOk { R with interps := is }.program S Γ e := by
  simp only [bodyB, Bool.and_eq_true] at h
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 h.1
  refine ⟨_, T, bodyTable_sig hR is Γ e 4, hT, fun Δ p hp => ?_⟩
  have := asmsAll_ok (P := R.program) (AsmOf.reP (P := { R with interps := is }.program) (P' := R.program) rfl rfl hp) h.2
  simp only [asmB, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at this
  refine this.imp id fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ?_
  obtain ⟨D, hD⟩ := hU _ h1
  exact ⟨_, tabOk_of_inst hS h2 hD, opT_mono (instAgree_app hD.2)
    ((opT_reP (P := { R with interps := is }.program) (P' := R.program) rfl rfl _ p (Nat.lt_succ_self _)).trans h3), Inox.Input.exprEq_eq h4⟩

/-- **The check of the functions of an input gives what is asked of its programs**, whatever the interpretations, where what they
assume type checks too. -/
theorem bodiesB_ok {R : InputRead} {okU : List TInst → Bool} (h : bodiesB R okU = true) {is : List Interpretation} {S : USig}
    (hS : SigsOk { R with interps := is }.program S) (hR : ∀ f, R.unintTys.any (·.1 == f) = true → S f = R.declSig f)
    (hU : ∀ U, okU U = true → ∃ D, Covers { R with interps := is }.program U D) (hc : closedTC R.program = true)
    (hI : ∀ f us qs pts r body, Interpretation.Interpretation f us qs pts r body ∈ is → (∃ p, Assumed p body) →
      opsE (fnFits R.program) (sigFits S) (selFits R.program) body = true ∧
        BodyOk { R with interps := is }.program S (qs.zip (erase_all pts)) body) :
    BodiesOk { R with interps := is }.program S where
  sigs := hS
  closed := hc
  it := hI
  fn f tparams ids pts r body hm ha := by
    have := List.all_eq_true.1 h _ hm
    obtain ⟨p, ha⟩ := ha
    simp only [noAsm_ok ha, Bool.false_or, Bool.and_eq_true] at this
    refine ⟨opsE_mono (fun _ h => h) (fun f hf => ?_) (fun _ h => h) _ this.1, bodyB_ok hS (.of_eq hR) hU this.2⟩
    rw [Bool.and_eq_true] at hf
    simpa only [sigFits, hR f hf.1] using hf.2
end

end Inox.Joined
