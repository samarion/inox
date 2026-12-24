/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.Built
public import Inox.Joined.QuotLink
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics
import all Inox.FEval

@[expose] public section


/-!
# The bodies of functions on values of quotients that are built in place

The solver unfolds a call on a value of a quotient that is built from a representation with this
representation for the reads of the parameter. `BuiltWith` (`Inox/Quotient/Built.lean`) says that the
body of the function has the same results then, where the body has variables of their own for these
reads. `readNamed` checks that such a body is that of the function, and `body_readNamed` says that it has the
value of the body where the variables are what the reads give.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Encoded (FunIn)
open Inox.Quotient (Built BuiltWith ReadAs classGraph readGraph readChosen selChosen readFn readRep funs TypedArgs Within)

/-- The reads `(z, (x, ss), g)` of the parameters `x`, or of their fields at `ss`, each with the type arguments of
its call. -/
abbrev NamedReads := List ((Id × (Id × List Id) × Id) × List Ty)

/-- The selections of the fields `x.2`, one after the other, of the variable `x.1`. -/
def pathExpr (x : Id × List Id) : Expr := x.2.foldl .ADTSelector (.Variable x.1)

/-- The read `g` of the parameter `x.1`, or of its field at `x.2`, at `tps`: the call of `g` where it is a read
function of `P`, and the selection of the field `g` otherwise. -/
def readTerm (P : Program) (g : Id) (tps : List Ty) (x : Id × List Id) : Expr :=
  if (Inox.Quotient.readB P g).isSome then .FunctionInvocation g tps [pathExpr x]
  else .ADTSelector (pathExpr x) g

/-- `e` where each variable `z` of `rs` is the read `(g x)` that it stands for (`readTerm`). -/
def readNamed (P : Program) : NamedReads → Expr → Option Expr
  | [], e => some e
  | ((z, x, g), tps) :: rs, e =>
    (Inox.Simplified.subst z (readTerm P g tps x) 1000 e).bind (readNamed P rs)

/-- `readNamed` only depends on the read functions of the program. -/
theorem readNamed_congr {P P' : Program} (h : ∀ g, Inox.Quotient.readB P g = Inox.Quotient.readB P' g) :
    readNamed P = readNamed P' := by
  funext rs
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    funext e
    obtain ⟨⟨z, x, g⟩, tps⟩ := r
    simp only [readNamed, readTerm, h, ih]

/-- The graph `Gs` answers the read `g` of the value `v` with `l`: as a call where `g` is a read function
of `P`, and as a selection otherwise. -/
def ReadsTo (Gs : Graph) (P : Program) (g : Id) (v l : Value) : Prop :=
  if (Inox.Quotient.readB P g).isSome then ∃ h, Gs g = some h ∧ h [v] = .Ok l
  else ∃ h, Gs.sel g = some h ∧ h v = .Ok l

/-- The variables of the reads are none of the parameters. -/
def readsApart (rs : NamedReads) : Bool := rs.all fun r => rs.all fun r' => r.1.1 != r'.1.2.1.1

/-- The graph `Gs` answers no selection of the fields of the reads, those that lead to the quotients. -/
def PathsPlain (Gs : Graph) (rs : NamedReads) : Prop := ∀ r ∈ rs, ∀ s ∈ r.1.2.1.2, Gs.sel s = none

section
variable {Gs : Graph} {O : Oracle} {P : Program}

/-- The value of the fields of a variable. -/
theorem eval_pathExpr {n : Int} {env : Env} : ∀ {ss : List Id} {e : Expr} {v w : Value},
    (∀ s ∈ ss, Gs.sel s = none) → feval Gs O P n env e = .Ok v → Inox.Quotient.fieldAt P ss v = some w →
      feval Gs O P n env (ss.foldl .ADTSelector e) = .Ok w
  | [], _, _, _, _, h, hw => by cases hw; exact h
  | s :: ss, e, v, w, hs, h, hw => by
    unfold Inox.Quotient.fieldAt at hw
    split at hw
    swap
    · cases hw
    next u hu =>
    show feval Gs O P n env (ss.foldl .ADTSelector (.ADTSelector e s)) = _
    refine eval_pathExpr (ss := ss) (fun s' h' => hs s' (.tail _ h')) ?_ hw
    rw [fevalA_select, h]
    simpa only [Graph.select, hs s (.head _)] using hu

/-- The body with variables for its reads has the value of the body with the reads, where the variables
have the values that the graph answers these with. -/
theorem body_readNamed {n : Int} (hn : 0 < n) {tys : List TypeBinding} : ∀ {rs : NamedReads} {ls : List Value}
    {bs : List Binding} {e e' : Expr}, readNamed P rs e = some e' →
    (∀ r ∈ rs, ∀ r' ∈ rs, r.1.1 ≠ r'.1.2.1.1) → PathsPlain Gs rs →
    List.Forall₂ (fun r l => ∃ v0 v, lookup_var bs r.1.2.1.1 = .Ok v0 ∧
      Inox.Quotient.fieldAt P r.1.2.1.2 v0 = some v ∧ ReadsTo Gs P r.1.2.2 v l) rs ls →
    ∀ {bl : List Binding}, bind_all (rs.map (·.1.1)) ls = .Ok bl →
      feval Gs O P n (.Env tys (bl ++ bs)) e = feval Gs O P n (.Env tys bs) e'
  | [], _, _, _, _, h, _, _, hr, _, hb => by
    cases hr
    cases h
    rw [List.map_nil, bind_all] at hb
    cases hb
    rfl
  | ((z, x, g), tps) :: rs, _, bs, e, e', h, ha, hp, hr, bl, hb => by
    cases hr with
    | @cons _ l _ ls h1 h2 =>
    obtain ⟨v0, v, hx, hf, hg⟩ := h1
    simp only [readNamed, Option.bind_eq_some_iff] at h
    obtain ⟨e1, he, h⟩ := h
    rw [List.map_cons, bind_all] at hb
    split at hb <;> cases hb
    next bl' hb' =>
    rw [← body_readNamed hn h (fun r hr r' hr' => ha r (.tail _ hr) r' (.tail _ hr'))
      (fun r hr => hp r (.tail _ hr)) h2 hb']
    have hx' : lookup_var (bl' ++ bs) x.1 = .Ok v0 := by
      have hz : ∀ y ∈ rs.map (·.1.1), y ≠ x.1 := fun y hy => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
        exact ha r (.tail _ hr) _ (.head _)
      clear h h2 he ha hp
      generalize rs.map (·.1.1) = zs at hb' hz
      induction zs generalizing ls bl' with
      | nil => cases ls <;> simp [bind_all] at hb'; subst hb'; exact hx
      | cons y zs ih =>
        cases ls with
        | nil => simp [bind_all] at hb'
        | cons u us =>
          rw [bind_all] at hb'
          split at hb' <;> cases hb'
          next bl2 hb2 =>
          rw [List.cons_append, lookup_var, dite_eq_right (fun e => hz y (.head _) e.symm)]
          exact ih _ hb2 fun w hw => hz w (.tail _ hw)
    have hpe : feval Gs O P n (.Env tys (bl' ++ bs)) (pathExpr x) = .Ok v :=
      eval_pathExpr (hp _ (.head _)) (by rw [fevalA]; simp [env_vars, hx']) hf
    refine Inox.Simplified.subst_eval (env := .Env tys (bl' ++ bs)) ?_ 1000 e e1 he
    unfold ReadsTo at hg
    unfold readTerm
    split
    · next hr =>
      simp only [hr, ↓reduceIte] at hg
      obtain ⟨a, hg, hl⟩ := hg
      rw [fevalA]
      simp [feval_listA, hpe, fcall_graph hg (by omega : ¬n ≤ 0), hl]
    · next hr =>
      simp only [hr, Bool.false_eq_true, ↓reduceIte] at hg
      obtain ⟨a, hg, hl⟩ := hg
      rw [fevalA_select]
      simp [hpe, Graph.select, hg, hl]

end

section
variable {Gs G : Graph} [G.Unfolds] {O : Oracle} {Ps P : Program} {S : LSig} [S.Applies Gs]
  {C : Codes} {Cd : Vals} {CT : DCodes}

/-- An expression that a link without lambdas lowers has in the query the lowering of its value. -/
theorem LinkLowers.expr [G.Reads] [S.Selects Gs] (H : LinkLowers Gs G O Ps P S C Cd CT) (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hsrc : Source Gs G O Ps P S C Cd CT) (hAp : AppsOk Gs G O Ps S C Cd CT) {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)}
    {e e' : Expr} {k : LK} (h : Lowers (S.at Θ) Γ e e' k) {B : Int} {env env' : Env}
    (hE : EnvOk G O P S.cmap C S.kinds Cd B Γ env env' CT) (hT : TyOk O Θ env) {n : Int} {v : Value}
    (hv : feval Gs O Ps n env e = .Ok v) :
    Has S.kinds Cd k v ∧ ∃ v' B', VK S.cmap C k v v' CT ∧
      ∀ m, B' ≤ m → feval G O P m env' e' = .Ok v' := by
  have hS := H.first
  obtain ⟨h0, v', h1, B', -, h2⟩ := lowers_eval hO hTW H.funs H.ctors H.none hsrc
    hAp.ok
    (fun f _ _ h => by rw [hS.unints] at h; cases h)
    (fun f _ _ _ h => by rw [hS.unintsT] at h; cases h)
    (fun f _ _ _ h => by rw [hS.gfuns] at h; cases h)
    ⟨H.lam,
      fun t k h => (by rw [hS.valKinds] at h; cases h), fun t h => (by rw [hS.typs] at h; cases h)⟩
    H.inl
    hS.refsOk
    ⟨H.merges, H.constOk,
      fun g _ h => (by rw [hS.fps] at h; cases h)⟩
    (fun h => absurd hS.urefs h)
    (fun hp => ⟨H.part hp, hAp.stuck,
      fun f _ _ h => (by rw [hS.unints] at h; cases h),
      fun f _ _ _ h => (by rw [hS.unintsT] at h; cases h),
      fun f _ _ _ h => (by rw [hS.gfuns] at h; cases h)⟩)
    n.toNat h B env env' hE hT n (Int.self_le_toNat n) v hv
  exact ⟨h0, v', max n B', h1, fun m hm => h2 m hm⟩

end

section
variable {O : Oracle} {Ps P : Program} {S : LSig} {C : Codes} {Cd : Vals} {CT : DCodes}
  {Rep : Id → List Ty → Value → Prop} {ch : Value → Value} {A : Id → Option (List Ty)} {G : Graph}
  {F I : Value → Prop} {E : Value → Value → Prop} [S.Applies (classGraph O Ps ch A F)] [G.Unfolds] {Bs : List Inox.Quotient.Built}

/-- **The solver may read any member of the classes of the arguments of a function that `BuiltWith`
has**: where a call has a value, the lowering of its body has the lowering of this value, with the
lowerings of any members for the variables of the reads. -/
theorem built_lowered [G.Reads] [S.Selects (classGraph O Ps ch A F)] (hO : O.Sound) (hTW : O.TypingWF Ps) (H : LinkLowers (classGraph O Ps ch A F) G O Ps P S C Cd CT)
    (hsrc : Source (classGraph O Ps ch A F) G O Ps P S C Cd CT)
    (hAp : AppsOk (classGraph O Ps ch A F) G O Ps S C Cd CT)
    (hB : BuiltWith E O Ps Rep ch A Bs F I) {B : Inox.Quotient.Built} (hm : B ∈ Bs) {rs : NamedReads}
    (hrs : rs.map (·.1) = B.reads) {tparams params : List Id} {pts : List Ty} {r : Ty}
    {body : Expr} (hlk : lookup_fun (funs Ps) B.fn = .Ok (.FunDef B.fn tparams params pts r body))
    {body1 : Expr} (hb : readNamed Ps rs B.body = some body1)
    (hsb : Inox.SameBody.sameBody params body body1 = true) (hap : ∀ r ∈ rs, ∀ r' ∈ rs, r.1.1 ≠ r'.1.2.1.1)
    (hpp : PathsPlain (classGraph O Ps ch A F) rs)
    (hG : (classGraph O Ps ch A F) B.fn = none) {vs : List Value} {bs : List Binding}
    (hvs : TypedArgs O Ps B.fn B.targs B.tenv vs) (hI : ∀ v ∈ vs, Within I v) (hbs : bind_all params vs = .Ok bs)
    (hrd : ∀ r ∈ B.reads, ∀ v0 v sel, lookup_var bs r.2.1.1 = .Ok v0 →
      Inox.Quotient.fieldAt Ps r.2.1.2 v0 = some v → Inox.Quotient.ReadSel Ps r.2.2 sel →
      ∃ l, readRep Ps sel v = .Ok l)
    {ms : List (Value × Value)}
    (hms : List.Forall₂ (fun r p => ReadAs O Ps Rep ch bs r p.1 p.2) B.reads ms) {bl bm : List Binding}
    (hbl : bind_all (B.reads.map (·.1) ++ params) (ms.map (·.1) ++ vs) = .Ok bl)
    (hbm : bind_all (B.reads.map (·.1) ++ params) (ms.map (·.2) ++ vs) = .Ok bm)
    {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {e' : Expr} {k : LK}
    (hl : Lowers (S.at Θ) Γ B.body e' k) {N : Int} {env' : Env}
    (hE : EnvOk G O P S.cmap C S.kinds Cd N Γ (.Env (bind_types tparams B.targs B.tenv) bm) env' CT)
    (hT : TyOk O Θ (.Env (bind_types tparams B.targs B.tenv) bm)) {n : Int} {v : Value}
    (hv : fcall (classGraph O Ps ch A F) O Ps n B.fn B.targs B.tenv vs = .Ok v) :
    ∃ w w' m, E v w ∧ Has S.kinds Cd k w ∧ VK S.cmap C k w w' CT ∧
      ∀ m', m ≤ m' → feval G O P m' env' e' = .Ok w' := by
  have hf : FunIn B.fn tparams params body Ps := by
    cases Ps
    exact ⟨_, _, hlk⟩
  obtain ⟨-, bs1, hbs1, h1⟩ := fcall_inv hG hf hv
  cases hbs1.symm.trans hbs
  -- the body with the representations of the chosen members for the variables of its reads
  have hlen : (B.reads.map (·.1)).length = (ms.map (·.1)).length := by
    simp [hms.length_eq]
  obtain ⟨bz, hbz⟩ := Inox.Bridge.bind_all_ok hlen
  cases (Inox.Steps.Quant.bind_all_append hbz hbs).symm.trans hbl
  have hread : List.Forall₂ (fun (r : (Id × (Id × List Id) × Id) × List Ty) l => ∃ v0 v,
      lookup_var bs r.1.2.1.1 = .Ok v0 ∧ Inox.Quotient.fieldAt Ps r.1.2.1.2 v0 = some v ∧
      ReadsTo (classGraph O Ps ch A F) Ps r.1.2.2 v l) rs (ms.map (·.1)) := by
    rw [List.forall₂_map_right_iff]
    rw [← hrs, List.forall₂_map_left_iff] at hms
    refine Inox.Bridge.forall₂_imp_mem hms fun r hr p h => ?_
    obtain ⟨_, c, θ, x, g, sel, h2, h2', -, h3, h4, -⟩ := h
    obtain ⟨l0, hl0⟩ := hrd r.1 (hrs ▸ List.mem_map_of_mem hr) _ _ sel h2 h2' h3
    refine ⟨_, _, h2, h2', ?_⟩
    unfold ReadsTo
    rcases h3 with h3 | ⟨h3, rfl, h5⟩
    · have hc : (Inox.Quotient.readB Ps r.1.2.2).isSome = true := by rw [Inox.Quotient.readB_eq, h3]; rfl
      simp only [hc, ↓reduceIte]
      refine ⟨readChosen Ps ch sel, by simp [classGraph, readGraph, h3], ?_⟩
      simp only [readChosen, hl0, h4]
    · have hc : (Inox.Quotient.readB Ps r.1.2.2).isSome = false := by rw [Inox.Quotient.readB_eq, h3]; rfl
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      refine ⟨selChosen Ps ch r.1.2.2, by simp [classGraph, readGraph, h5], ?_⟩
      simp only [selChosen, hl0, h4]
  have h1 := (Inox.FMono.feval_mono_all hO (Int.le_max_left (n - 1) 1) _ _).ok h1
  have h5 := body_readNamed (O := O) (P := Ps) (n := max (n - 1) 1) (by omega) (tys := bind_types tparams B.targs B.tenv) hb hap hpp
    hread (bl := bz) (by rw [← hbz, ← hrs, List.map_map]; rfl)
  rw [Inox.SameBody.sameBody_eval hsb (bind_bound hbs)] at h5
  rw [← h5] at h1
  -- and with those of any others
  obtain ⟨g1, tp1, pr1, pt1, r1, b1, hk1, -, hB1⟩ := hB B hm
  cases hk1.symm.trans hlk
  obtain ⟨m, w, h6, h7⟩ := (hB1 vs bs hvs hI hbs ms hms _ bm hbl hbm).1 _ v h1
  obtain ⟨h8, w', N', h9, h10⟩ := H.expr hO hTW hsrc hAp hl hE hT h6
  exact ⟨w, w', N', h7, h8, h9, h10⟩

end

end Inox.Joined
