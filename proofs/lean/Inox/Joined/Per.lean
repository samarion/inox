/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LeafTcv
public import Inox.Joined.SameTcv
public import Inox.Joined.StepIn
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# Functions that give the same results on the same arguments

`PerT T` relates the values of `T` that are the same as functions, of closures that are type checked and
admitted: two
functions are where they take arguments that are the same to results that are, at types of
functions of any order. It is a relation by recursion on the type, symmetric and transitive
(`perT_symm`, `perT_trans`), and a function that gives the same results on the same arguments is one
that it relates to itself.

Evaluation keeps it (`per_eval`): it is what the typed relation is where a leaf relation alone
relates closures (`trq_iff_per`). The closures of a lambda in related environments are related where
the evaluation of its body, with any fuel, keeps the relation; so the lambdas and the calls that
an evaluation comes to are of a level, and the bodies of its lambdas of the level below
(`Levels`). A function may call itself outside of the lambdas of its body, but not in them.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

variable {O : Oracle} {P : Program}

/-- What the values of types of functions are besides functions that give the same results on the
same arguments: whether they are total, and which closures are admitted, all of them type checked. -/
structure FnSpec (O : Oracle) (P : Program) where
  tot : Prop
  adm : Ty → Value → Prop
  tcv : ∀ {T : Ty} {v : Value}, adm T v → TCV O P T v

variable {S : FnSpec O P}

/-- Function values at arguments: neither has a value, or both do, of `R`; where functions are
total, both do. -/
def Results {O : Oracle} {P : Program} (S : FnSpec O P) (R : Value → Value → Prop) (f g : Value)
    (xs ys : List Value) : Prop :=
  (S.tot → ∃ n r, apply O P true n f xs = .Ok r) ∧
  (∀ n r, apply O P true n f xs = .Ok r → ∃ m s, apply O P true m g ys = .Ok s ∧ R r s) ∧
  ∀ m s, apply O P true m g ys = .Ok s → ∃ n r, apply O P true n f xs = .Ok r ∧ R r s

mutual
/-- The values of admitted closures of the type that are the same as functions. -/
def PerT {O : Oracle} {P : Program} (S : FnSpec O P) : Ty → Value → Value → Prop
  | .FunctionType Ts U, f, g => S.adm (.FunctionType Ts U) f ∧ S.adm (.FunctionType Ts U) g ∧
      ∀ xs ys, PerL S Ts xs ys → Results S (PerT S U) f g xs ys
  | .TupleType Ts, a, b => ∃ xs ys, a = .TupleV xs ∧ b = .TupleV ys ∧ PerL S Ts xs ys
  | T, a, b => foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true ∧
      valTy (pCs P) (pSs P) T a = true ∧ valTy (pCs P) (pSs P) T b = true ∧ canonD a = canonD b
/-- `PerT` position by position. -/
def PerL {O : Oracle} {P : Program} (S : FnSpec O P) : List Ty → List Value → List Value → Prop
  | [], [], [] => True
  | T :: Ts, x :: xs, y :: ys => PerT S T x y ∧ PerL S Ts xs ys
  | _, _, _ => False
end

mutual
/-- The types at which `PerT` is what evaluation keeps: first-order ones, tuples and functions. -/
def perTy (P : Program) : Ty → Bool
  | .FunctionType Ts U => perTys P Ts && perTy P U
  | .TupleType Ts => perTys P Ts
  | T => foTy (pSs P) (foSorts (pCs P) (pSs P)) T
/-- `perTy` of each type. -/
def perTys (P : Program) : List Ty → Bool
  | [] => true
  | T :: Ts => perTy P T && perTys P Ts
end

theorem perTys_iff : ∀ {Ts : List Ty}, perTys P Ts = true ↔ ∀ T ∈ Ts, perTy P T = true
  | [] => by simp [perTys]
  | T :: Ts => by simp [perTys, perTys_iff (Ts := Ts)]

/-! ## A symmetric and transitive relation -/

theorem Results.symm {R R' : Value → Value → Prop} (hR : ∀ a b, R a b → R' b a) {f g : Value}
    {xs ys : List Value} (h : Results S R f g xs ys) : Results S R' g f ys xs :=
  ⟨fun ht => let ⟨n, r, hr⟩ := h.1 ht; let ⟨m, s, hs, _⟩ := h.2.1 n r hr; ⟨m, s, hs⟩,
    fun m s hs => let ⟨n, r, hr, h⟩ := h.2.2 m s hs; ⟨n, r, hr, hR _ _ h⟩,
    fun n r hr => let ⟨m, s, hs, h⟩ := h.2.1 n r hr; ⟨m, s, hs, hR _ _ h⟩⟩

theorem perL_symm_of {Ts : List Ty} (h : ∀ T ∈ Ts, ∀ a b, PerT S T a b → PerT S T b a) :
    ∀ xs ys, PerL S Ts xs ys → PerL S Ts ys xs := by
  induction Ts with
  | nil => intro xs ys hl; cases xs <;> cases ys <;> simp_all [PerL]
  | cons T Ts ih =>
    intro xs ys hl
    cases xs <;> cases ys <;> simp only [PerL] at hl ⊢
    exact ⟨h T (.head _) _ _ hl.1, ih (fun T hT => h T (.tail _ hT)) _ _ hl.2⟩

theorem perT_symm : ∀ (T : Ty) (a b : Value), PerT S T a b → PerT S T b a
  | .FunctionType Ts U, f, g, h => by
    simp only [PerT] at h ⊢
    exact ⟨h.2.1, h.1, fun xs ys hl => (h.2.2 ys xs (perL_symm_of (fun T hT =>
      have := List.sizeOf_lt_of_mem hT; perT_symm T) _ _ hl)).symm (perT_symm U)⟩
  | .TupleType Ts, a, b, h => by
    simp only [PerT] at h ⊢
    obtain ⟨xs, ys, ha, hb, h⟩ := h
    exact ⟨ys, xs, hb, ha, perL_symm_of (fun T hT =>
      have := List.sizeOf_lt_of_mem hT; perT_symm T) _ _ h⟩
  | .IntegerType, _, _, h | .BooleanType, _, _, h | .UnitType, _, _, h | .CharType, _, _, h
  | .RealType, _, _, h | .StringType, _, _, h | .BVType _ _, _, _, h | .FPType _ _, _, _, h
  | .RoundingModeType, _, _, h | .TypeParameter _, _, _, h | .SetType _, _, _, h
  | .BagType _, _, _, h | .MapType _ _, _, _, h | .ADTType _ _, _, _, h | .PropType, _, _, h
  | .PiType _ _, _, _, h | .SigmaType _ _, _, _, h | .RefinementType _ _ _, _, _, h => by
    simp only [PerT] at h ⊢; exact ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.symm⟩
termination_by T => sizeOf T

theorem perL_symm {Ts : List Ty} {xs ys : List Value} (h : PerL S Ts xs ys) :
    PerL S Ts ys xs := perL_symm_of (fun T _ => perT_symm T) _ _ h

theorem Results.trans {R : Value → Value → Prop} (hR : ∀ a b c, R a b → R b c → R a c)
    {f g h : Value} {xs ys zs : List Value} (h1 : Results S R f g xs ys)
    (h2 : Results S R g h ys zs) : Results S R f h xs zs := by
  refine ⟨h1.1, fun n r hr => ?_, fun m s hs => ?_⟩
  · obtain ⟨m, s, hs, a⟩ := h1.2.1 n r hr
    obtain ⟨k, t, ht, b⟩ := h2.2.1 m s hs
    exact ⟨k, t, ht, hR _ _ _ a b⟩
  · obtain ⟨k, t, ht, b⟩ := h2.2.2 m s hs
    obtain ⟨n, r, hr, a⟩ := h1.2.2 k t ht
    exact ⟨n, r, hr, hR _ _ _ a b⟩

theorem perL_trans_of {Ts : List Ty}
    (h : ∀ T ∈ Ts, ∀ a b c, PerT S T a b → PerT S T b c → PerT S T a c) :
    ∀ xs ys zs, PerL S Ts xs ys → PerL S Ts ys zs → PerL S Ts xs zs := by
  induction Ts with
  | nil => intro xs ys zs h1 h2; cases xs <;> cases ys <;> cases zs <;> simp_all [PerL]
  | cons T Ts ih =>
    intro xs ys zs h1 h2
    cases xs <;> cases ys <;> cases zs <;> simp only [PerL] at h1 h2 ⊢
    exact ⟨h T (.head _) _ _ _ h1.1 h2.1, ih (fun T hT => h T (.tail _ hT)) _ _ _ h1.2 h2.2⟩

theorem perT_trans : ∀ (T : Ty) (a b c : Value), PerT S T a b → PerT S T b c →
    PerT S T a c
  | .FunctionType Ts U, f, g, k, h1, h2 => by
    simp only [PerT] at h1 h2 ⊢
    exact ⟨h1.1, h2.2.1, fun xs ys hl => (h1.2.2 xs ys hl).trans (perT_trans U)
      (h2.2.2 ys ys (perL_trans_of (fun T hT =>
        have := List.sizeOf_lt_of_mem hT; perT_trans T) _ _ _ (perL_symm hl) hl))⟩
  | .TupleType Ts, a, b, c, h1, h2 => by
    simp only [PerT] at h1 h2 ⊢
    obtain ⟨xs, ys, ha, hb, h1⟩ := h1
    obtain ⟨ys', zs, hb', hc, h2⟩ := h2
    cases hb.symm.trans hb'
    exact ⟨xs, zs, ha, hc, perL_trans_of (fun T hT =>
      have := List.sizeOf_lt_of_mem hT; perT_trans T) _ _ _ h1 h2⟩
  | .IntegerType, _, _, _, h, h' | .BooleanType, _, _, _, h, h' | .UnitType, _, _, _, h, h'
  | .CharType, _, _, _, h, h' | .RealType, _, _, _, h, h' | .StringType, _, _, _, h, h'
  | .BVType _ _, _, _, _, h, h' | .FPType _ _, _, _, _, h, h' | .RoundingModeType, _, _, _, h, h'
  | .TypeParameter _, _, _, _, h, h' | .SetType _, _, _, _, h, h' | .BagType _, _, _, _, h, h'
  | .MapType _ _, _, _, _, h, h' | .ADTType _ _, _, _, _, h, h' | .PropType, _, _, _, h, h'
  | .PiType _ _, _, _, _, h, h' | .SigmaType _ _, _, _, _, h, h'
  | .RefinementType _ _ _, _, _, _, h, h' => by
    simp only [PerT] at h h' ⊢; exact ⟨h.1, h.2.1, h'.2.2.1, h.2.2.2.trans h'.2.2.2⟩
termination_by T => sizeOf T

theorem perL_trans {Ts : List Ty} {xs ys zs : List Value} (h1 : PerL S Ts xs ys)
    (h2 : PerL S Ts ys zs) : PerL S Ts xs zs :=
  perL_trans_of (fun T _ => perT_trans T) _ _ _ h1 h2

/-! ## The typed relation with a leaf relation alone -/

/-- `PerT` as the leaf relation, which alone relates closures. -/
def perLeaf {O : Oracle} {P : Program} (S : FnSpec O P) : LeafRel where
  rel Ts U a b := perTy P (.FunctionType Ts U) = true ∧ PerT S (.FunctionType Ts U) a b
  syn := False

/-- The typed relation with this leaf relation. -/
abbrev TRp {O : Oracle} {P : Program} (S : FnSpec O P) := TRq (· = O) P (some (perLeaf S))
/-- `TRp` position by position. -/
abbrev TRLp {O : Oracle} {P : Program} (S : FnSpec O P) := TRLq (· = O) P (some (perLeaf S))

theorem trlp_iff_of {Ts : List Ty} (h : ∀ T ∈ Ts, ∀ a b, TRp S T a b ↔ PerT S T a b) :
    ∀ xs ys, TRLp S Ts xs ys ↔ PerL S Ts xs ys := by
  induction Ts with
  | nil =>
    intro xs ys
    constructor
    · intro hl; cases hl; simp [PerL]
    · intro hl; cases xs <;> cases ys <;> simp only [PerL] at hl; exact .nil
  | cons T Ts ih =>
    intro xs ys
    have ih := ih fun T hT => h T (.tail _ hT)
    constructor
    · intro hl; cases hl with | cons h1 h2 => exact ⟨(h T (.head _) _ _).1 h1, (ih _ _).1 h2⟩
    · intro hl
      cases xs <;> cases ys <;> simp only [PerL] at hl
      exact .cons ((h T (.head _) _ _).2 hl.1) ((ih _ _).2 hl.2)

/-- At the types of `perTy`, the typed relation is `PerT`. -/
theorem trq_iff_per : ∀ (T : Ty), perTy P T = true → ∀ (a b : Value),
    TRp S T a b ↔ PerT S T a b
  | .FunctionType Ts U, hT, f, g => by
    constructor
    · intro h
      cases h with
      | base h => simp [baseV] at h
      | comp _ _ _ _ => exact (show False from ‹(perLeaf S).syn›).elim
      | sem h _ _ => exact h.2
      | perm hF => simp [foTy] at hF
      | clo => exact ((‹SideC (some (perLeaf S)) _›.out _ rfl).1).elim
    · intro h
      have h' := h
      simp only [PerT] at h'
      exact .sem (hs := id) ⟨hT, h⟩ (tcv_closure (S.tcv h'.1)) (tcv_closure (S.tcv h'.2.1))
  | .TupleType Ts, hT, a, b => by
    simp only [perTy, perTys_iff] at hT
    have ih := trlp_iff_of (S := S) fun T hm =>
      have := List.sizeOf_lt_of_mem hm; trq_iff_per T (hT T hm)
    simp only [PerT]
    constructor
    · intro h
      obtain ⟨xs, ys, ha, hb, h⟩ := tr_tuple_cases h
      exact ⟨xs, ys, ha, hb, (ih _ _).1 h⟩
    · rintro ⟨xs, ys, rfl, rfl, h⟩
      exact .tuple ((ih _ _).2 h)
  | .IntegerType, h, _, _ | .BooleanType, h, _, _ | .UnitType, h, _, _ | .CharType, h, _, _
  | .RealType, h, _, _ | .StringType, h, _, _ | .BVType _ _, h, _, _ | .FPType _ _, h, _, _
  | .RoundingModeType, h, _, _ | .TypeParameter _, h, _, _ | .SetType _, h, _, _
  | .BagType _, h, _, _ | .MapType _ _, h, _, _ | .ADTType _ _, h, _, _ | .PropType, h, _, _
  | .PiType _ _, h, _, _ | .SigmaType _ _, h, _, _ | .RefinementType _ _ _, h, _, _ => by
    simp only [perTy] at h
    simp only [PerT]
    exact ⟨fun t => ⟨h, tr_valTy t, tr_valTy_r t, tr_fo t h⟩,
      fun t => .perm h t.2.1 t.2.2.1 t.2.2.2⟩
termination_by T => sizeOf T

theorem trlq_iff_per {Ts : List Ty} (hT : perTys P Ts = true) (xs ys : List Value) :
    TRLp S Ts xs ys ↔ PerL S Ts xs ys :=
  trlp_iff_of (fun T hm => trq_iff_per T (perTys_iff.1 hT T hm)) xs ys

theorem mem2_symm {as bs xs ys : List Value} (h : Mem2 as bs xs ys) : Mem2 bs as ys xs := by
  have sw : ∀ {as bs : List Value} {x y : Value}, (x, y) ∈ as.zip bs → (y, x) ∈ bs.zip as := by
    intro as
    induction as with
    | nil => intro bs x y h; simp at h
    | cons a as ih =>
      intro bs x y h
      cases bs with
      | nil => simp at h
      | cons b bs =>
        simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h ⊢
        exact h.imp And.symm ih
  exact ⟨fun y hy => (h.2 y hy).imp fun x hx => ⟨hx.1, hx.2.imp sw fun h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩,
    fun x hx => (h.1 x hx).imp fun y hy => ⟨hy.1, hy.2.imp sw fun h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩⟩

mutual
theorem trp_symm : ∀ {Ws : Oracle → Prop} {l : Leaf} {T : Ty} {a b : Value}, TRq Ws P l T a b →
    l = some (perLeaf S) → TRq Ws P l T b a
  | _, _, _, _, _, .base h, _ => .base h
  | _, _, _, _, _, .tuple h, e => .tuple (trlp_symm h e)
  | _, _, _, _, _, .adt hF h heq hta, e => .adt hF (trlp_symm h e) (fun hs => (heq hs).symm) hta
  | _, _, _, _, _, .fo .., e => by cases e
  | _, _, _, _, _, .comp (hs := hs) .., e => by cases e; exact hs.elim
  | _, _, _, _, _, .sem (hs := hs) h ha hb, e => by
    cases e; exact .sem (hs := hs) ⟨h.1, perT_symm _ _ _ h.2⟩ hb ha
  | _, _, _, _, _, .prop (hsd := hs) .., e => (hs.out _ e).1.elim
  | _, _, _, _, _, .clo (hsd := hs) .., e => (hs.out _ e).1.elim
  | _, _, _, _, _, .set h hok, e => .set (trep_symm h e) hok.symm
  | _, _, _, _, _, .bag (hsd := hs) h, e => .bag (hsd := hs) (trbp_symm h e)
  | _, _, _, _, _, .map h hd hok, e => .map (trmp_symm h e) (trp_symm hd e) ⟨hok.2.1, hok.1, hok.2.2⟩
  | _, _, _, _, _, .mapS hK h hd hok, e =>
    .mapS hK (fun κ => trcp_symm (h κ) e) (trp_symm hd e) ⟨hok.1.symm, hok.2.symm⟩
  | _, _, _, _, _, .setS hT hx hy h hm hok, e =>
    .setS hT hy hx (trep_symm h e) (mem2_symm hm) hok.symm
  | _, _, _, _, _, .refine h, e => .refine (trp_symm h e)
  | _, _, _, _, _, .perm hT ha hb h, _ => .perm hT hb ha h.symm

theorem trlp_symm : ∀ {Ws : Oracle → Prop} {l : Leaf} {Ts : List Ty} {xs ys : List Value}, TRLq Ws P l Ts xs ys →
    l = some (perLeaf S) → TRLq Ws P l Ts ys xs
  | _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, .cons h t, e => .cons (trp_symm h e) (trlp_symm t e)

theorem trep_symm : ∀ {Ws : Oracle → Prop} {l : Leaf} {T : Ty} {xs ys : List Value}, TREq Ws P l T xs ys →
    l = some (perLeaf S) → TREq Ws P l T ys xs
  | _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, .cons h t, e => .cons (trp_symm h e) (trep_symm t e)

theorem trbp_symm : ∀ {Ws : Oracle → Prop} {l : Leaf} {T : Ty} {xs ys : List BagEntry}, TRBq Ws P l T xs ys →
    l = some (perLeaf S) → TRBq Ws P l T ys xs
  | _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, .cons h t, e => .cons (trp_symm h e) (trbp_symm t e)

theorem trmp_symm : ∀ {Ws : Oracle → Prop} {l : Leaf} {K V : Ty} {xs ys : List MapEntry}, TRMq Ws P l K V xs ys →
    l = some (perLeaf S) → TRMq Ws P l K V ys xs
  | _, _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, _, .cons h hv t, e => .cons (trp_symm h e) (trp_symm hv e) (trmp_symm t e)

theorem trcp_symm : ∀ {Ws : Oracle → Prop} {l : Leaf} {K V : Ty} {d d' : Value} {xs ys : List MapEntry},
    TRCq Ws P l K V d d' xs ys → l = some (perLeaf S) → TRCq Ws P l K V d' d ys xs
  | _, _, _, _, _, _, _, _, .same h, e => .same (trmp_symm h e)
  | _, _, _, _, _, _, _, _, .left hV hk h, e => .right hV hk (trp_symm h e)
  | _, _, _, _, _, _, _, _, .right hV hk h, e => .left hV hk (trp_symm h e)
end

/-- Environments related by `TRp`. -/
abbrev TEnvp {O : Oracle} {P : Program} (S : FnSpec O P) := TEnvq (· = O) P (some (perLeaf S))

theorem tenvp_symm {Γ : List (Id × Ty)} {vs1 vs2 : List Binding} (h : TEnvp S Γ vs1 vs2) :
    TEnvp S Γ vs2 vs1 := by
  refine ⟨fun x T a hx ha hs => ?_, fun x T a a' hx ha ha' => trp_symm (h.2.1 x T a' a hx ha' ha) rfl,
    fun x T hx hs => ?_⟩
  · rw [h.2.2 x T hx hs] at ha; cases ha
  · rcases Inox.Canon.lookup_cases vs1 x with ⟨a, h1⟩ | h1
    · exact absurd hs (h.1 x T a hx h1)
    · exact h1

/-- Values that the relation relates are of type-checked closures. -/
theorem trp_tcv {T : Ty} {a b : Value} (h : TRp S T a b) : TCV O P T a ∧ TCV O P T b :=
  trq_tcv h ⟨_, rfl, fun Ts U b c h => by
    have h := h.2
    simp only [PerT] at h
    exact ⟨S.tcv h.1, S.tcv h.2.1⟩⟩

/-! ## Evaluation keeps the relation -/

/-- The parts of the evaluations of each level, at each instance `σ` of the type parameters. The
functions that a level calls have bodies of the level. The lambdas of a level take and give values of
types of `perTy` and have bodies of the level below, which the level `0` hasn't; their closures are
admitted, and have values where functions are total. -/
structure Levels {O : Oracle} {P : Program} (S : FnSpec O P) (GT : List (Id × List Ty × List Ty × Ty))
    (Q : Nat → List (Id × Ty) → Parts) : Prop where
  prop : ∀ k σ, (Q k σ).prop = false
  ctor : ∀ k σ c g, (Q k σ).ctor c = true → ctorInv P c = some g → (Q k σ).call g = true
  call : ∀ k σ g, (Q k σ).call g = true → ∀ q ∈ GT, q.1 = g → ∀ {nm : Id} {tparams ids : List Id}
    {pts : List Ty} {r : Ty} {body : Expr},
    lookup_fun (progFuns P) g = .Ok (.FunDef nm tparams ids pts r body) →
    partsOk (Q k (tparams.zip q.2.1)) (tcE (pCs P) (pSs P) GT (tparams.zip q.2.1))
      (ids.zip q.2.2.1) body = true
  lam0 : ∀ σ Γ ps b, (Q 0 σ).lam Γ ps b = false
  lam : ∀ k σ Γ ps b U, (Q (k + 1) σ).lam Γ ps b = true →
    tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = some U →
    perTys P (lamTys σ ps) = true ∧ perTy P (erase U) = true ∧
      partsOk (Q k σ) (tcE (pCs P) (pSs P) GT σ) ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = true
  adm : ∀ k σ Γ ps b U, (Q (k + 1) σ).lam Γ ps b = true →
    tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = some U →
    ∀ tys vs vs', TyAgree σ tys → TEnvp S Γ vs vs' → CtxBound Γ vs (.Lambda ps b) →
      S.adm (.FunctionType (lamTys σ ps) (erase U)) (.ClosureV ps b (.Env tys vs))
  term : S.tot → ∀ k σ Γ ps b U, (Q (k + 1) σ).lam Γ ps b = true →
    tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = some U →
    ∀ tys vs vs', TyAgree σ tys → TEnvp S Γ vs vs' → CtxBound Γ vs (.Lambda ps b) →
    ∀ xs ys, PerL S (lamTys σ ps) xs ys →
      ∃ n r, apply O P true n (.ClosureV ps b (.Env tys vs)) xs = .Ok r

/-- Evaluation with the fuel `n` keeps the relation for expressions of the parts `Q`. -/
def PerEval {O : Oracle} {P : Program} (S : FnSpec O P) (GT : List (Id × List Ty × List Ty × Ty))
    (Q : List (Id × Ty) → Parts) (n : Int) : Prop :=
  ∀ σ Γ e T tys vs1 vs2, tcE (pCs P) (pSs P) GT σ Γ e = some T → TEnvp S Γ vs1 vs2 →
    TyAgree σ tys → (CtxBound Γ vs1 e ∧ CtxBound Γ vs2 e) →
    partsOk (Q σ) (tcE (pCs P) (pSs P) GT σ) Γ e = true →
    ER (TRp S (erase T)) (eval O P true n (.Env tys vs1) e)
      (fun m => eval O P true m (.Env tys vs2) e)

/-- The closures of a lambda in related environments, applied to related arguments, have related
results, given that the evaluation of its body keeps the relation. -/
theorem per_apply_clo {GT : List (Id × List Ty × List Ty × Ty)} {Q : List (Id × Ty) → Parts}
    (hB : ∀ n, PerEval S GT Q n) {σ Γ : List (Id × Ty)} {ps : List Param} {b : Expr} {U : Ty}
    (hU : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = some U)
    (hTs : perTys P (lamTys σ ps) = true) (hU' : perTy P (erase U) = true)
    (hQ : partsOk (Q σ) (tcE (pCs P) (pSs P) GT σ) ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = true)
    {tys : List TypeBinding} (hag : TyAgree σ tys) {vs1 vs2 : List Binding}
    (hE : TEnvp S Γ vs1 vs2) (b1 : CtxBound Γ vs1 (.Lambda ps b))
    (b2 : CtxBound Γ vs2 (.Lambda ps b)) {xs ys : List Value}
    (hxy : PerL S (lamTys σ ps) xs ys) {n : Int} {r : Value}
    (hr : apply O P true n (.ClosureV ps b (.Env tys vs1)) xs = .Ok r) :
    ∃ m s, apply O P true m (.ClosureV ps b (.Env tys vs2)) ys = .Ok s ∧
      PerT S (erase U) r s := by
  rw [apply] at hr
  split at hr
  · cases hr
  split at hr
  · rename_i bs hbs
    obtain ⟨bs', hbs', hE'⟩ := tenv_bind (Ts := lamTys σ ps) hE
      (by rw [lamTys, erase_all_erase_all]; exact (trlq_iff_per hTs _ _).2 hxy) hbs
    have hlen : (param_ids ps).length = (lamTys σ ps).length := by
      simp [lamTys, erase_all_len, Inox.Typing.param_ids_length', Inox.QEquiv.param_types_length]
    obtain ⟨N, r', hrr, hN⟩ := hB _ σ _ _ _ _ _ _ hU hE' hag
      ⟨.bind hlen hbs fun x hx hxb => b1 x (by simp [occurs_free, hx, hxb]),
        .bind hlen hbs' fun x hx hxb => b2 x (by simp [occurs_free, hx, hxb])⟩ hQ r hr
    refine ⟨max (N + 1) 1, r', ?_, (trq_iff_per _ hU' _ _).1 hrr⟩
    rw [apply, dite_eq_right (by omega), hbs']
    exact hN _ (by omega)
  · cases hr
  · cases hr

section
variable (hO : O.SoundRest) (hM : CallMono O P) (hA : ApplyMono O P)
  {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
  {Q : Nat → List (Id × Ty) → Parts} (hQ : Levels S GT Q)

include hA in
/-- Applications keep the relation. -/
theorem per_app {n : Int} {Ts : List Ty} {U : Ty} {f g : Value} {xs ys : List Value}
    (hf : TRp S (.FunctionType Ts U) f g) (hx : TRLp S Ts xs ys) :
    ER (TRp S U) (apply O P true n f xs) (fun m => apply O P true m g ys) := by
  intro r hr
  cases hf with
  | base h => simp [baseV] at h
  | comp _ _ _ _ => exact (show False from ‹(perLeaf S).syn›).elim
  | perm hF => simp [foTy] at hF
  | clo => exact ((‹SideC (some (perLeaf S)) _›.out _ rfl).1).elim
  | sem h _ _ =>
    obtain ⟨hT, h⟩ := h
    simp only [perTy, Bool.and_eq_true] at hT
    simp only [PerT] at h
    obtain ⟨m, s, hs, hrs⟩ := (h.2.2 xs ys ((trlq_iff_per hT.1 _ _).1 hx)).2.1 n r hr
    exact ⟨m, s, (trq_iff_per U hT.2 _ _).2 hrs, fun m' hm => hA m m' hm _ _ _ hs⟩

include hO hM hA hGT hQ

/-- Evaluation of an expression of the parts of a level, with any fuel, keeps the relation. -/
theorem per_eval : ∀ (k : Nat) (n : Int), PerEval S GT (Q k) n := by
  intro k
  have hLam : ∀ {σ Γ : List (Id × Ty)} {ps : List Param} {b : Expr} {U : Ty}
      {tys : List TypeBinding} {vs1 vs2 : List Binding}, (Q k σ).lam Γ ps b = true →
      tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip (lamTys σ ps) ++ Γ) b = some U →
      TEnvp S Γ vs1 vs2 → TyAgree σ tys → CtxBound Γ vs1 (.Lambda ps b) →
      CtxBound Γ vs2 (.Lambda ps b) →
      TRp S (.FunctionType (lamTys σ ps) (erase U)) (.ClosureV ps b (.Env tys vs1))
        (.ClosureV ps b (.Env tys vs2)) := by
    intro σ Γ ps b U tys vs1 vs2 hq hU hE hag b1 b2
    cases k with
    | zero => rw [hQ.lam0] at hq; cases hq
    | succ k =>
      obtain ⟨hTs, hU', hb⟩ := hQ.lam k σ Γ ps b U hq hU
      refine .sem (hs := id) ⟨by simp only [perTy, hTs, hU', Bool.and_self], ?_⟩
        ⟨_, _, _, rfl⟩ ⟨_, _, _, rfl⟩
      simp only [PerT]
      refine ⟨hQ.adm k σ Γ ps b U hq hU tys vs1 vs2 hag hE b1,
        hQ.adm k σ Γ ps b U hq hU tys vs2 vs1 hag (tenvp_symm hE) b2, fun xs ys hxy =>
        ⟨fun ht => hQ.term ht k σ Γ ps b U hq hU tys vs1 vs2 hag hE b1 xs ys hxy,
          fun n r hr => per_apply_clo (per_eval k) hU hTs hU' hb hag hE b1 b2 hxy hr,
          fun m s hs => ?_⟩⟩
      obtain ⟨n, r, hr, h⟩ := per_apply_clo (per_eval k) hU hTs hU' hb hag (tenvp_symm hE) b2 b1
        (perL_symm hxy) hs
      exact ⟨n, r, hr, perT_symm _ _ _ h⟩
  have key : ∀ (N : Nat) (n : Int), n.toNat ≤ N → PerEval S GT (Q k) n := by
    intro N
    induction N with
    | zero =>
      intro n hn σ Γ e T tys vs1 vs2 hok hE hag hB hq
      exact tr_step_s hO hM
        { app := per_app hA
          call := fun hg => tr_call_body hGT (fun h => absurd h (by omega))
          ctor := hQ.ctor k σ _ _
          lam := fun h hU hE hag hB => hLam h hU hE hag (hB.out _ rfl).1 (hB.out _ rfl).2
          prop := fun h => by rw [hQ.prop] at h; cases h }
        _ e (Nat.lt_succ_self _) Γ T tys vs1 vs2 hok hE hag ⟨fun _ _ => hB⟩ hq
    | succ N ih =>
      intro n hn σ Γ e T tys vs1 vs2 hok hE hag hB hq
      exact tr_step_s hO hM
        { app := per_app hA
          call := fun hg => tr_call_body hGT fun _ q hm he _ _ _ _ _ _ hl _ _ _ hok hE hag hB =>
            ih (n - 1) (by omega) _ _ _ _ _ _ _ hok hE hag (hB.out _ rfl) (hQ.call k σ _ hg q hm he hl)
          ctor := hQ.ctor k σ _ _
          lam := fun h hU hE hag hB => hLam h hU hE hag (hB.out _ rfl).1 (hB.out _ rfl).2
          prop := fun h => by rw [hQ.prop] at h; cases h }
        _ e (Nat.lt_succ_self _) Γ T tys vs1 vs2 hok hE hag ⟨fun _ _ => hB⟩ hq
  exact fun n => key _ n (Nat.le_refl _)

end

end Inox.Joined
