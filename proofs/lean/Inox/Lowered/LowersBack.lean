/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.LowersEval

namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim FunIn)

/-! ## The values of the query come from the input

`lowers_eval` says that a lowered expression has the value of the expression of the input, where
that one has one. Its converse, under partial functions: where the lowered expression has a value,
so does the expression of the input (`lowers_back`). The input then has a value or gets stuck
with enough fuel (`Halts`), and `lowers_stuck` rules out that it gets stuck.

That the input halts is shown by induction on the fuel of the lowered expression, and then on the
lowering: each operand that the lowered expression evaluates has a value there, so the operand of
the input halts, and the operation of the input then halts too, except where it applies a
function value, calls an uninterpreted function or assumes a proposition, which the lowered
expression answers with a graph and the truth of the lowered proposition: these are the
hypotheses of `BackHyps` (`app`, `unint`, `unintT` and `assume`). -/

section Back
variable {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {C : Codes}
  {Cd : Id → Value → Prop} {CT : DCodes}

/-- The expression halts in the input: with some fuel, it doesn't run out of fuel. -/
def Halts (O : Oracle) (Ps : Program) (env : Env) (e : Expr) : Prop :=
  ∃ N : Int, feval noGraph O Ps N env e ≠ .OutOfFuel

/-- What the converse of the lowering needs: the soundness of the lowering (`lowers_both` and
`lowers_stuck`, at the truth of quantifiers), under partial functions, and that the graphs of
the lowered applications and uninterpreted calls, and the truth of the lowered assumptions, only
answer where the input halts. -/
structure BackHyps (G : Graph) (O : Oracle) (Ps P : Program) (S : LSig) (C : Codes)
    (Cd : Id → Value → Prop) (CT : DCodes) : Prop where
  hO : O.Sound
  both : ∀ n, BothAt G O Ps P S (asmC noGraph O Ps) C Cd CT n
  stuck : ∀ {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK},
    Lowers (S.at Θ) Γ e e' k →
    ∀ (B : Int) (env env' : Env), EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT →
      TyOk O Θ env → ∀ (fuel : Int), feval noGraph O Ps fuel env e = .Stuck →
        ∃ m : Int, ∀ f, m ≤ f → feval G O P f env' (peelK k e') = .Stuck
  hSP : S.isPartial = true
  hF : Funs Ps P S
  hC : Ctors Ps P S
  hG : ∀ f g ks k, S.funs f = some (g, ks, k) → G g = none
  hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
    ∀ ts, S.inlT f = some ts → ts = tparams
  /-- The graph of the applications of function values of the code kind `g` answers only where
  the application halts. -/
  app : ∀ g ks k, S.apps g = some (ks, k) → ∀ w w', Cd g w → VR S.ctors C w w' →
    (∀ ps b env, w = .ClosureV ps b env → ∃ j B, w' = .IntV j ∧ codesAt CT g C j = some B ∧ B w) →
    ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' CT →
      ∀ gg q, G g = some gg → gg (w' :: vs') = .Ok q →
        ∃ n, fapply noGraph O Ps n w vs ≠ .OutOfFuel
  /-- The functions that apply function values, and those that give the code of the
  interpretation of an uninterpreted function, have graphs. -/
  appG : ∀ g ks k, S.apps g = some (ks, k) → ∃ gg, G g = some gg
  unintG : ∀ f c g, S.unints f = some (c, g) → ∃ gc, G c = some gc
  unintTG : ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∃ gc, G c = some gc
  /-- The graph of an uninterpreted function answers only where its call halts. -/
  unint : ∀ f c g, S.unints f = some (c, g) → ∀ gc w', G c = some gc → gc [] = .Ok w' →
    ∀ ks k vs vs', S.apps g = some (ks, k) → Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      VKs S.ctors C ks vs vs' CT → ∀ gg q, G g = some gg → gg (w' :: vs') = .Ok q →
        ∃ n, unintEval O Ps n f vs ≠ .OutOfFuel
  /-- The same of an uninterpreted function at its one instance. -/
  unintT : ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∀ gc w', G c = some gc → gc [] = .Ok w' →
    ∀ ks k vs vs', S.apps g = some (ks, k) → Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      VKs S.ctors C ks vs vs' CT → ∀ gg q, G g = some gg → gg (w' :: vs') = .Ok q →
        ∃ n, unintEvalAt O Ps n f θ vs ≠ .OutOfFuel
  /-- A proposition of the input whose lowering holds has a truth. -/
  assume : ∀ {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {p p' : Expr},
    Lowers (S.at Θ) Γ p p' (propK p) →
    ∀ (B : Int) (env env' : Env), EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT →
      TyOk O Θ env → (asmC G O P).as env' p' = some true →
        ∃ r, (asmC noGraph O Ps).as env p = some r

/-- The hypotheses of `lowers_eval`, under partial functions, with those of the converse. -/
theorem backHyps_of (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hF : Funs Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f g ks k, S.funs f = some (g, ks, k) → G g = none)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' CT →
        ∀ fuel r, fapply noGraph O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.ctors C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        (∀ t, S.utyp f = some t →
          ∃ gt, G t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true)) ∧
        ∀ t, S.restyp f t = true → ∀ ks k, S.apps g = some (ks, k) →
          Has S.kinds Cd (.tuple ks) (.TupleV vs) →
          ∀ v', VK S.ctors C k r v' CT →
          ∃ gt, G t = some gt ∧ gt [v'] = .Ok (.BoolV true))
    (hUnT : ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∀ fuel vs r,
      unintEvalAt O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : ∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
      Has S.kinds (Cd) (.tuple ks) (.TupleV vs) →
      fcall noGraph O Ps fuel f tps tenv vs = .Ok v →
      Has S.kinds (Cd) k v ∧ ∃ gg, G g = some gg ∧ gg vs = .Ok v)
    (hLamC : ValuesOk CT S C Cd G O Ps)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : ∀ f xs r pred, S.urefs.lookup f = some (xs, r, pred) → ∀ c g ks k,
      S.unints f = some (c, g) → S.apps g = some (ks, k) → ∀ fuel vs v,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      unintEval O Ps fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval noGraph O Ps fuel0 (.Env [] (.Binding r v :: bs)) pred = .Ok (.BoolV true) ∧
        ∀ t, S.rtyp f = some t → Inox.Encoded.IsPrim v = true ∧
          ∃ gt, G t = some gt ∧ gt [v] = .Ok (.BoolV true))
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound G O Ps P C Cd S CT)
    (hDk : CT.plain = false → ∀ c, CT.fk c = (S.kinds c).map (fun x => x.2.2))
    (hPS : PartialOk G O Ps P S C Cd CT) (hpS : partialFns Ps = true)
    (hAG : ∀ g ks k, S.apps g = some (ks, k) → ∃ gg, G g = some gg)
    (hUG : ∀ f c g, S.unints f = some (c, g) → ∃ gc, G c = some gc)
    (hUTG : ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∃ gc, G c = some gc)
    (hAppB : ∀ g ks k, S.apps g = some (ks, k) → ∀ w w', Cd g w → VR S.ctors C w w' →
      (∀ ps b env, w = .ClosureV ps b env → ∃ j B, w' = .IntV j ∧ codesAt CT g C j = some B ∧ B w) →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' CT →
        ∀ gg q, G g = some gg → gg (w' :: vs') = .Ok q →
          ∃ n, fapply noGraph O Ps n w vs ≠ .OutOfFuel)
    (hUnB : ∀ f c g, S.unints f = some (c, g) → ∀ gc w', G c = some gc → gc [] = .Ok w' →
      ∀ ks k vs vs', S.apps g = some (ks, k) → Has S.kinds Cd (.tuple ks) (.TupleV vs) →
        VKs S.ctors C ks vs vs' CT → ∀ gg q, G g = some gg → gg (w' :: vs') = .Ok q →
          ∃ n, unintEval O Ps n f vs ≠ .OutOfFuel)
    (hUnTB : ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∀ gc w', G c = some gc → gc [] = .Ok w' →
      ∀ ks k vs vs', S.apps g = some (ks, k) → Has S.kinds Cd (.tuple ks) (.TupleV vs) →
        VKs S.ctors C ks vs vs' CT → ∀ gg q, G g = some gg → gg (w' :: vs') = .Ok q →
          ∃ n, unintEvalAt O Ps n f θ vs ≠ .OutOfFuel)
    (hAsB : ∀ {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {p p' : Expr},
      Lowers (S.at Θ) Γ p p' (propK p) →
      ∀ (B : Int) (env env' : Env), EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT →
        TyOk O Θ env → (asmC G O P).as env' p' = some true →
          ∃ r, (asmC noGraph O Ps).as env p = some r) :
    BackHyps G O Ps P S C Cd CT where
  hO := hO
  both := lowers_both hO hF hC hG hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hDk
    (Asm.Le.refl _) Inox.FLocal.asmC_local
    (lowers_asm hO hTW hF hC hG hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hDk hPS
      (dstar noGraph O Ps)).1
    (lowers_asm hO hTW hF hC hG hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hDk hPS
      (dstar noGraph O Ps)).2
  stuck := fun h B env env' hΓ hTy fuel hs =>
    lowers_stuck hO hF hC hG hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hDk
      (Asm.Le.refl _) Inox.FLocal.asmC_local
      (lowers_asm hO hTW hF hC hG hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hDk hPS
        (dstar noGraph O Ps)).1
      (lowers_asm hO hTW hF hC hG hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hDk hPS
        (dstar noGraph O Ps)).2
      (hPS hpS).1 (hPS hpS).2.1 (hPS hpS).2.2.1 (hPS hpS).2.2.2
      fuel.toNat h B env env' hΓ hTy fuel (Int.self_le_toNat fuel) hs
  hSP := (hPS hpS).1
  hF := hF
  hC := hC
  hG := hG
  hInl := hInl
  appG := hAG
  unintG := hUG
  unintTG := hUTG
  app := hAppB
  unint := hUnB
  unintT := hUnTB
  assume := hAsB

/-! The operations on values that need no fuel never run out of it. -/

@[simp] theorem real_ne (n d : Int) : real n d ≠ .OutOfFuel := by
  unfold real; split <;> simp

@[simp] theorem arith_plus_ne (a b : Value) : arith_plus a b ≠ .OutOfFuel := by
  unfold arith_plus; repeat' (first | split | simp)

@[simp] theorem arith_minus_ne (a b : Value) : arith_minus a b ≠ .OutOfFuel := by
  unfold arith_minus; repeat' (first | split | simp)

@[simp] theorem arith_times_ne (a b : Value) : arith_times a b ≠ .OutOfFuel := by
  unfold arith_times; repeat' (first | split | simp)

@[simp] theorem arith_div_ne (a b : Value) : arith_div a b ≠ .OutOfFuel := by
  unfold arith_div; repeat' (first | split | simp)

@[simp] theorem arith_rem_ne (a b : Value) : arith_rem a b ≠ .OutOfFuel := by
  unfold arith_rem; repeat' (first | split | simp)

@[simp] theorem arith_mod_ne (a b : Value) : arith_mod a b ≠ .OutOfFuel := by
  unfold arith_mod; repeat' (first | split | simp)

@[simp] theorem arith_neg_ne (a : Value) : arith_neg a ≠ .OutOfFuel := by
  unfold arith_neg; repeat' (first | split | simp)

@[simp] theorem arith_lt_ne (a b : Value) : arith_lt a b ≠ .OutOfFuel := by
  unfold arith_lt; repeat' (first | split | simp)

@[simp] theorem arith_le_ne (a b : Value) : arith_le a b ≠ .OutOfFuel := by
  unfold arith_le; split <;> simp_all

@[simp] theorem bv_cast_ne (a : Value) (v : Int) : bv_cast a v ≠ .OutOfFuel := by
  unfold bv_cast; repeat' (first | split | simp)

@[simp] theorem bv_binary_ne (op : BitOp) (a b : Value) : bv_binary op a b ≠ .OutOfFuel := by
  unfold bv_binary; repeat' (first | split | simp)

@[simp] theorem bvNotV_ne (a : Value) : bvNotV a ≠ .OutOfFuel := by
  unfold bvNotV; repeat' (first | split | simp)

@[simp] theorem fp_rel_ne (rel : FPRel) (a b : Value) : fp_rel rel a b ≠ .OutOfFuel := by
  unfold fp_rel; repeat' (first | split | simp)

@[simp] theorem fp_binary_ne (op : FPOp) (m : RoundingMode) (a b : Value) :
    fp_binary op m a b ≠ .OutOfFuel := by
  unfold fp_binary; repeat' (first | split | simp)

@[simp] theorem fp_class_ne (c : FPClass) (a : Value) : fp_class c a ≠ .OutOfFuel := by
  unfold fp_class; repeat' (first | split | simp)

@[simp] theorem fp_cast_ne (m : RoundingMode) (e s : Int) (a : Value) :
    fp_cast m e s a ≠ .OutOfFuel := by
  unfold fp_cast; repeat' (first | split | simp)

@[simp] theorem FpCmp.sem_ne (c : FpCmp) (a b : Value) : c.sem a b ≠ .OutOfFuel := by
  cases c <;> simp [FpCmp.sem]

/-- Closes that an operation on values that have no fuel doesn't run out of it. -/
@[simp] theorem feval_boolA_oof {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int}
    {env : Env} {e : Expr} :
    feval_boolA A G O P fuel env e = .OutOfFuel ↔ fevalA A G O P fuel env e = .OutOfFuel := by
  rw [feval_boolA]; split <;> (try split) <;> simp_all

@[simp] theorem feval_intA_oof {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int}
    {env : Env} {e : Expr} :
    feval_intA A G O P fuel env e = .OutOfFuel ↔ fevalA A G O P fuel env e = .OutOfFuel := by
  rw [feval_intA]; split <;> (try split) <;> simp_all

@[simp] theorem feval_stringA_oof {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int}
    {env : Env} {e : Expr} :
    feval_stringA A G O P fuel env e = .OutOfFuel ↔ fevalA A G O P fuel env e = .OutOfFuel := by
  rw [feval_stringA]; split <;> (try split) <;> simp_all

@[simp] theorem feval_setA_oof {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int}
    {env : Env} {e : Expr} :
    feval_setA A G O P fuel env e = .OutOfFuel ↔ fevalA A G O P fuel env e = .OutOfFuel := by
  rw [feval_setA]; split <;> (try split) <;> simp_all

@[simp] theorem feval_bagA_oof {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int}
    {env : Env} {e : Expr} :
    feval_bagA A G O P fuel env e = .OutOfFuel ↔ fevalA A G O P fuel env e = .OutOfFuel := by
  rw [feval_bagA]; split <;> (try split) <;> simp_all

@[simp] theorem feval_rmA_oof {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int}
    {env : Env} {e : Expr} :
    feval_rmA A G O P fuel env e = .OutOfFuel ↔ fevalA A G O P fuel env e = .OutOfFuel := by
  rw [feval_rmA]; split <;> (try split) <;> simp_all

set_option hygiene false in
macro "noOOF" : tactic => `(tactic| (repeat' (first
  | (exact absurd rfl ‹Result.OutOfFuel ≠ Result.OutOfFuel›)
  | (simp; done)
  | (simp [hR0]; done)
  | (simp [hR0, hR1]; done)
  | (simp [hR0, hR1, hR2]; done)
  | (rename_i hh; revert hh; simp; done)
  | (rename_i hh; simp [hR0] at hh; done)
  | (rename_i hh; simp [hR0, hR1] at hh; done)
  | (rename_i hh; simp [hR0, hR1, hR2] at hh; done)
  | split
  | (simp_all; done))))

theorem ok_of_bool {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {e : Expr} {r} (h : feval_boolA A G O P fuel env e = .Ok r) :
    ∃ w, fevalA A G O P fuel env e = .Ok w := by
  rw [feval_boolA] at h
  split at h
  · exact ⟨_, ‹_›⟩
  · cases h
  · cases h

theorem ok_of_int {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {e : Expr} {r} (h : feval_intA A G O P fuel env e = .Ok r) :
    ∃ w, fevalA A G O P fuel env e = .Ok w := by
  rw [feval_intA] at h
  split at h
  · exact ⟨_, ‹_›⟩
  · cases h
  · cases h

theorem ok_of_string {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {e : Expr} {r} (h : feval_stringA A G O P fuel env e = .Ok r) :
    ∃ w, fevalA A G O P fuel env e = .Ok w := by
  rw [feval_stringA] at h
  split at h
  · exact ⟨_, ‹_›⟩
  · cases h
  · cases h

theorem ok_of_set {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {e : Expr} {r} (h : feval_setA A G O P fuel env e = .Ok r) :
    ∃ w, fevalA A G O P fuel env e = .Ok w := by
  rw [feval_setA] at h
  split at h
  · exact ⟨_, ‹_›⟩
  · cases h
  · cases h

theorem ok_of_bag {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {e : Expr} {r} (h : feval_bagA A G O P fuel env e = .Ok r) :
    ∃ w, fevalA A G O P fuel env e = .Ok w := by
  rw [feval_bagA] at h
  split at h
  · exact ⟨_, ‹_›⟩
  · cases h
  · cases h

theorem ok_of_rm {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {e : Expr} {r} (h : feval_rmA A G O P fuel env e = .Ok r) :
    ∃ w, fevalA A G O P fuel env e = .Ok w := by
  rw [feval_rmA] at h
  split at h
  · exact ⟨_, ‹_›⟩
  · cases h
  · cases h

theorem ok_plus_l {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {a b : Expr} {w : Value} (h : fevalA A G O P fuel env (.Plus a b) = .Ok w) :
    ∃ w, fevalA A G O P fuel env a = .Ok w := by
  rw [fevalA] at h
  repeat' (split at h <;> try cases h)
  all_goals first | exact ⟨_, ‹_›⟩ | exact ok_of_string ‹_›

theorem ok_times_l {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {a b : Expr} {w : Value} (h : fevalA A G O P fuel env (.Times a b) = .Ok w) :
    ∃ w, fevalA A G O P fuel env a = .Ok w := by
  rw [fevalA] at h
  repeat' (split at h <;> try cases h)
  all_goals first | exact ⟨_, ‹_›⟩ | exact ok_of_string ‹_›

theorem ok_stringconcat_l {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {a b : Expr} {w : Value} (h : fevalA A G O P fuel env (.StringConcat a b) = .Ok w) :
    ∃ w, fevalA A G O P fuel env a = .Ok w := by
  rw [fevalA] at h
  repeat' (split at h <;> try cases h)
  all_goals first | exact ⟨_, ‹_›⟩ | exact ok_of_string ‹_›

/-- That an operand of a lowered expression that has a value has one, from what the inversion of
its evaluation gives. -/
macro "lowok" : tactic => `(tactic| first
  | exact ⟨_, ‹fevalA _ _ _ _ _ _ _ = .Ok _›⟩
  | exact ok_of_bool ‹feval_boolA _ _ _ _ _ _ _ = .Ok _›
  | exact ok_of_int ‹feval_intA _ _ _ _ _ _ _ = .Ok _›
  | exact ok_of_string ‹feval_stringA _ _ _ _ _ _ _ = .Ok _›
  | exact ok_of_set ‹feval_setA _ _ _ _ _ _ _ = .Ok _›
  | exact ok_of_bag ‹feval_bagA _ _ _ _ _ _ _ = .Ok _›
  | exact ok_of_rm ‹feval_rmA _ _ _ _ _ _ _ = .Ok _›
  | exact ok_plus_l ‹_›
  | exact ok_times_l ‹_›
  | exact ok_stringconcat_l ‹_›
  | exact ok_stringconcat_l (ok_of_string ‹feval_stringA _ _ _ _ _ _ (.StringConcat _ _) = .Ok _›).choose_spec)

/-- Each argument of a list that has values has one. -/
theorem feval_listA_ok {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ {es : List Expr} {vs : List Value}, feval_listA A G O P fuel env es = .Ok vs →
      ∀ e ∈ es, ∃ w, fevalA A G O P fuel env e = .Ok w
  | [], _, _, e, he => by cases he
  | a :: es, vs, h, e, he => by
    rw [feval_listA] at h
    split at h
    · rename_i v hv
      split at h
      · rcases List.mem_cons.1 he with rfl | he
        · exact ⟨_, hv⟩
        · exact feval_listA_ok ‹_› e he
      · cases h
      · cases h
    · cases h
    · cases h

/-- A rounding mode whose expression has a result other than running out of fuel has one. -/
theorem rm_stable {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {r : Expr} {r0 : Result Value} (h : fevalA A G O P fuel env r = r0) (hr : r0 ≠ .OutOfFuel) :
    ∃ q : Result RoundingMode, q ≠ .OutOfFuel ∧ feval_rmA A G O P fuel env r = q := by
  refine ⟨_, ?_, rfl⟩
  rw [feval_rmA, h]
  cases r0 with
  | Ok v => cases v <;> simp
  | Stuck => simp
  | OutOfFuel => exact absurd rfl hr

theorem halts_of {env : Env} {e : Expr} {N : Int} {r : Result Value}
    (h : feval noGraph O Ps N env e = r) (hr : r ≠ .OutOfFuel) : Halts O Ps env e :=
  ⟨N, h ▸ hr⟩

/-- Where the input halts, its result is the same with any more fuel. -/
theorem halts_stable (hO : O.Sound) {env : Env} {e : Expr} (h : Halts O Ps env e) :
    ∃ N r, r ≠ .OutOfFuel ∧ ∀ f, N ≤ f → feval noGraph O Ps f env e = r := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, _, hN, fun f hf => ?_⟩
  rcases Inox.FMono.feval_mono_all (A := asmC noGraph O Ps) (G := noGraph) (P := Ps) hO hf e env
    with h | h
  · exact absurd h hN
  · exact h

/-- Where the input halts, so does its Boolean read, with the same fuel. -/
theorem bool_stable (hO : O.Sound) {env : Env} {c : Expr} (h : Halts O Ps env c) :
    ∃ N r, r ≠ .OutOfFuel ∧
      ∀ f, N ≤ f → feval_boolA (asmC noGraph O Ps) noGraph O Ps f env c = r := by
  obtain ⟨N, r, hr, hN⟩ := halts_stable hO h
  refine ⟨N, feval_boolA (asmC noGraph O Ps) noGraph O Ps N env c, ?_, fun f hf => ?_⟩
  · rw [Ne, feval_boolA_oof, hN N (Int.le_refl _)]; exact hr
  · rw [feval_boolA, feval_boolA, hN f hf, hN N (Int.le_refl _)]

/-- A Boolean read of an operand lowered at `.any` that halts in the input reads what the lowered
one reads: the lowered one reads the same with enough fuel (`bool_same`, with `lowers_both` and
`lowers_stuck`), and the read of the lowered one doesn't change with more fuel. -/
theorem bool_match (H : BackHyps G O Ps P S C Cd CT) {Θ : List (Id × Ty)}
    {Γ : Id → Option (Expr × LK)} {c c' : Expr} (h : Lowers (S.at Θ) Γ c c' .any) {B : Int}
    {env env' : Env} (hΓ : EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT)
    (hTy : TyOk O Θ env) {N : Int} {r : Result Bool}
    (hr : feval_boolA (asmC noGraph O Ps) noGraph O Ps N env c = r) (hne : r ≠ .OutOfFuel)
    {fuel : Int} {cb : Bool} (hl : feval_bool G O P fuel env' c' = .Ok cb) : r = .Ok cb := by
  obtain ⟨m, hm⟩ := bool_same (K := S.ctors) (C := C) (fuel := N) (env := env) (env' := env')
    (c := c) (c' := c')
    (fun v hv => by
      obtain ⟨_, v', rv, B', -, ev⟩ := (H.both N.toNat h).1 B env env' hΓ hTy N
        (Int.self_le_toNat N) v hv
      exact ⟨v', rv, max N B', fun f hf => ev f (by omega)⟩)
    (fun hs => let ⟨m, hm⟩ := H.stuck h B env env' hΓ hTy N hs
      ⟨m, fun f hf => peelK_stuck (hm f hf)⟩) hr hne
  have h1 := hm (max m fuel) (by omega)
  have h2 := (Inox.FMono.le_bool (Inox.FMono.feval_mono_all (A := asmC G O P) (G := G) (P := P)
    H.hO (show fuel ≤ max m fuel by omega) c' env')).ok hl
  rw [h1] at h2; exact h2

/-- A Boolean operand of the input lowered at `.any`, whose lowered read has a value and whose
input halts: the input reads the same, with enough fuel. -/
theorem read_back (H : BackHyps G O Ps P S C Cd CT) {Θ : List (Id × Ty)}
    {Γ : Id → Option (Expr × LK)} {c c' : Expr} (h : Lowers (S.at Θ) Γ c c' .any) {B : Int}
    {env env' : Env} (hΓ : EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT)
    (hTy : TyOk O Θ env) (hT : Halts O Ps env c) {fuel : Int} {cb : Bool}
    (hl : feval_bool G O P fuel env' c' = .Ok cb) :
    ∃ N, ∀ f, N ≤ f → feval_boolA (asmC noGraph O Ps) noGraph O Ps f env c = .Ok cb := by
  obtain ⟨N0, r0, hr0, hN0⟩ := bool_stable H.hO hT
  have e0 := bool_match H h hΓ hTy (hN0 N0 (Int.le_refl _)) hr0 hl
  subst e0
  exact ⟨N0, hN0⟩

/-- The read of a negation is the negation of the read. -/
theorem not_read {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {a : Expr} {b : Bool} (h : feval_boolA A G O P fuel env (.Not a) = .Ok b) :
    feval_boolA A G O P fuel env a = .Ok (!b) := by
  rw [feval_boolA, fevalA] at h
  cases hc : feval_boolA A G O P fuel env a with
  | Ok c => rw [hc] at h; simp only [Result.Ok.injEq] at h; rw [← h, Bool.not_not]
  | Stuck => rw [hc] at h; cases h
  | OutOfFuel => rw [hc] at h; cases h

/-- A negation of what halts halts. -/
theorem not_ne {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {a : Expr} (h : fevalA A G O P fuel env a ≠ .OutOfFuel) :
    fevalA A G O P fuel env (.Not a) ≠ .OutOfFuel := by
  rw [fevalA]
  split
  · simp
  · simp
  · next hh => rw [feval_boolA_oof] at hh; exact absurd hh h

/-- Total arguments have values, the same with any fuel. -/
theorem total_list_stable (hO : O.Sound) {T : Id → Option (Id × List Ty × List LK)}
    {Cd : Id → Value → Prop} {Γ : Id → Option (Expr × LK)} {env : Env} (hΓ : EnvHas T Cd Γ env)
    {es : List Expr} (ht : ∀ a ∈ es, TotalK Γ a .any) :
    ∃ vs, ∀ f, 0 ≤ f → feval_list noGraph O Ps f env es = .Ok vs := by
  have h0 : ∀ (es : List Expr), (∀ a ∈ es, TotalK Γ a .any) →
      ∃ vs, feval_list noGraph O Ps 0 env es = .Ok vs := by
    intro es ht
    induction es with
    | nil => exact ⟨[], by simp [feval_listA]⟩
    | cons a es ih =>
      obtain ⟨v, hv, -⟩ := total_ok (A := asmC noGraph O Ps) (G := noGraph) (O := O) (P := Ps)
        hΓ (ht a (by simp)) 0
      obtain ⟨vs, hvs⟩ := ih (fun b hb => ht b (by simp [hb]))
      exact ⟨v :: vs, by simp [feval_listA, hv, hvs]⟩
  obtain ⟨vs, hvs⟩ := h0 es ht
  refine ⟨vs, fun f hf => ?_⟩
  have hT : feval noGraph O Ps 0 env (.Tuple es) = .Ok (.TupleV vs) := by
    simp only [fevalA, hvs]
  rcases Inox.FMono.feval_mono_all (A := asmC noGraph O Ps) (G := noGraph) (P := Ps) hO hf
    (.Tuple es) env with h | h
  · rw [hT] at h; cases h
  · rw [hT] at h
    simp only [fevalA] at h
    split at h
    · next vs2 hvs2 => cases h; exact hvs2
    · cases h
    · cases h

/-- The arguments of the input, where they halt and the lowered ones have values: they get stuck,
or have values of their kinds that relate to the lowered ones. -/
theorem args_back (H : BackHyps G O Ps P S C Cd CT) {Θ : List (Id × Ty)}
    {Γ : Id → Option (Expr × LK)} {es es' : List Expr} {ks : List LK}
    (ha : Lowers (S.at Θ) Γ (.Tuple es) (.Tuple es') (.tuple ks)) {B : Int} {env env' : Env}
    (hΓ : EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT) (hTy : TyOk O Θ env)
    (hT : Halts O Ps env (.Tuple es)) {fuel : Int} {ws : List Value}
    (hws : feval_list G O P fuel env' es' = .Ok ws) :
    ∃ N, (∀ f, N ≤ f → feval_list noGraph O Ps f env es = .Stuck) ∨
      ∃ vs, (∀ f, N ≤ f → feval_list noGraph O Ps f env es = .Ok vs) ∧
        Has S.kinds Cd (.tuple ks) (.TupleV vs) ∧ VKs S.ctors C ks vs ws CT := by
  obtain ⟨N, r, hr, hN⟩ := halts_stable H.hO hT
  cases r with
  | OutOfFuel => exact absurd rfl hr
  | Stuck => exact ⟨N, .inl fun f hf => tuple_stuck.mp (hN f hf)⟩
  | Ok tv =>
    have hT0 := hN N (Int.le_refl _)
    have hl : ∃ vs, tv = .TupleV vs ∧
        ∀ f, N ≤ f → feval_list noGraph O Ps f env es = .Ok vs := by
      have h0 := hT0
      simp only [fevalA] at h0
      split at h0
      · next vs hvs =>
        cases h0
        exact ⟨vs, rfl, fun f hf => by
          have := hN f hf; simp only [fevalA] at this; split at this
          · next vs2 hvs2 => cases this; exact hvs2
          · cases this
          · cases this⟩
      · cases h0
      · cases h0
    obtain ⟨vs, rfl, hvs⟩ := hl
    obtain ⟨hHas, t', rt, Ne1, -, e1⟩ :=
      (H.both N.toNat ha).1 B env env' hΓ hTy N (Int.self_le_toNat N) _ hT0
    obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
    have h1 := (Inox.FMono.feval_mono_all (A := asmC G O P) (G := G) (P := P) H.hO
      (show fuel ≤ max fuel (max N Ne1) by omega) (.Tuple es') env').ok
      (show feval G O P fuel env' (.Tuple es') = .Ok (.TupleV ws) by simp only [fevalA, hws])
    rw [e1 _ (by omega)] at h1
    cases h1
    exact ⟨N, .inr ⟨vs, hvs, hHas, hvrs⟩⟩

/-- An operand of the input that halts, where the lowered one has a value: it gets stuck, or has
a value of its kind that relates to the lowered one. -/
theorem val_back (H : BackHyps G O Ps P S C Cd CT) {Θ : List (Id × Ty)}
    {Γ : Id → Option (Expr × LK)} {a a' : Expr} {k : LK}
    (ha : Lowers (S.at Θ) Γ a a' k) {B : Int} {env env' : Env}
    (hΓ : EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT) (hTy : TyOk O Θ env)
    (hT : Halts O Ps env a) {fuel : Int} {w' : Value}
    (hw : feval G O P fuel env' a' = .Ok w') :
    ∃ N, (∀ f, N ≤ f → feval noGraph O Ps f env a = .Stuck) ∨
      ∃ w, (∀ f, N ≤ f → feval noGraph O Ps f env a = .Ok w) ∧
        Has S.kinds Cd k w ∧ VK S.ctors C k w w' CT := by
  obtain ⟨N, r, hr, hN⟩ := halts_stable H.hO hT
  cases r with
  | OutOfFuel => exact absurd rfl hr
  | Stuck => exact ⟨N, .inl hN⟩
  | Ok w =>
    obtain ⟨hHas, w'', rw, Ne1, -, e1⟩ :=
      (H.both N.toNat ha).1 B env env' hΓ hTy N (Int.self_le_toNat N) _ (hN N (Int.le_refl _))
    have h1 := (Inox.FMono.feval_mono_all (A := asmC G O P) (G := G) (P := P) H.hO
      (show fuel ≤ max fuel (max N Ne1) by omega) a' env').ok hw
    rw [e1 _ (by omega)] at h1
    cases h1
    exact ⟨N, .inr ⟨w, hN, hHas, rw⟩⟩

/-- An application that halts halts with more fuel. -/
theorem apply_ne (hO : O.Sound) {n M : Int} (hnm : n ≤ M) {w : Value} {vs : List Value}
    (h : fapply noGraph O Ps n w vs ≠ .OutOfFuel) : fapply noGraph O Ps M w vs ≠ .OutOfFuel := by
  rcases Inox.FMono.fapply_mono_allA (A := asmC noGraph O Ps) (G := noGraph) (P := Ps) hO
    (Asm.Le.refl _) hnm w vs with h1 | h1
  · exact absurd h1 h
  · rw [h1]; exact h

/-- A call of an uninterpreted function at an instance that halts halts with more fuel. -/
theorem unintAt_ne (hO : O.Sound) {n M : Int} (hnm : n ≤ M) {f : Id} {θ : List Ty}
    {vs : List Value} (h : unintEvalAt O Ps n f θ vs ≠ .OutOfFuel) :
    unintEvalAt O Ps M f θ vs ≠ .OutOfFuel := by
  unfold unintEvalAt at *
  by_cases h1 : n ≤ 0
  · simp [h1] at h
  rw [if_neg h1] at h
  rw [if_neg (by omega)]
  cases Ps with
  | Program fns cs ss is eqs x =>
  simp only at h ⊢
  split at h
  · next params body _ =>
    split at h
    · next bs hbs =>
      rcases Inox.FMono.feval_mono_all (A := asmC noGraph O _) (G := noGraph)
        (P := Program.Program fns cs ss is eqs x) hO (show n - 1 ≤ M - 1 by omega) body
        (.Env [] bs) with h2 | h2
      · exact absurd h2 h
      · rw [h2]; exact h
    · simp
    · exact absurd rfl h
  · simp
  · exact absurd rfl h

/-- The lowered lets of arguments that run out of fuel run out of fuel. -/
theorem lets_oof {b : Expr} {n : Int} {tys : List TypeBinding} :
    ∀ {xs : List Id} {es : List Expr} {l : List Binding},
      (∀ x ∈ xs, occurs_free_exprs x es = false) → xs.length = es.length →
      feval_listA (asmC G O P) G O P n (.Env tys l) es = .OutOfFuel →
      feval G O P n (.Env tys l) (lets xs es b) = .OutOfFuel
  | [], [], l, _, _, h => by simp [feval_listA] at h
  | x :: xs, e :: es, l, hf, hl, h => by
    simp only [feval_listA] at h
    have hfx := hf x (.head _)
    simp only [occurs_free_exprs, Bool.or_eq_false_iff] at hfx
    have hf' : ∀ y ∈ xs, occurs_free_exprs y es = false := fun y hy => by
      have := hf y (.tail _ hy)
      simp only [occurs_free_exprs, Bool.or_eq_false_iff] at this
      exact this.2
    split at h
    · next v hv =>
      simp only [lets, fevalA, hv, env_bind]
      split at h
      · cases h
      · cases h
      · next hws =>
        exact lets_oof hf' (by simpa using hl)
          (by rw [feval_list_bind_off tys l v n hfx.2]; exact hws)
    · cases h
    · next hv => simp only [lets, fevalA, hv]
  | [], _ :: _, _, _, hl, _ | _ :: _, [], _, _, hl, _ => by simp at hl

/-- Lets of total definitions around a lambda have a value. -/
theorem lets_not_oof {A : Asm} {G : Graph} {O : Oracle} {P : Program}
    {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {ps : List Param}
    {b : Expr} (fuel : Int) : ∀ {ds : List (Id × Expr)} {Γ : Id → Option (Expr × LK)} {env : Env},
    EnvHas T Cd Γ env → LetsTotal Γ ds →
    fevalA A G O P fuel env (letsE ds (.Lambda ps b)) ≠ .OutOfFuel
  | [], _, _, _, _ => by
    simp only [letsE, List.foldr_nil, fevalA]; exact fun h => by cases h
  | (x, a) :: ds, Γ, .Env tys vs, hΓ, ⟨ha, hds⟩ => by
    obtain ⟨v, hv, -⟩ := total_ok (A := A) (G := G) (O := O) (P := P) hΓ ha fuel
    simp only [letsE, List.foldr_cons, fevalA, hv]
    refine lets_not_oof (T := T) (Cd := Cd) fuel (fun z y k hz => ?_) hds
    simp only [bindCtx] at hz
    split at hz
    · next h =>
      cases hz
      exact ⟨v, by simp [env_bind, env_vars, lookup_var, h], .any v⟩
    · next h =>
      obtain ⟨w, hw, hk⟩ := hΓ _ _ _ hz
      exact ⟨w, by simpa [env_bind, env_vars, lookup_var, h] using hw, hk⟩

/-- `peel` of an expression that has a value has one. -/
theorem peel_ok {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    (e : Expr) : ∀ {v : Value}, fevalA A G O P fuel env e = .Ok v →
      ∃ w, fevalA A G O P fuel env (peel e) = .Ok w := by
  induction e using peel.induct with
  | case1 a ih =>
    intro v h
    simp only [peel]
    rw [fevalA] at h
    split at h
    · next w hw => exact ih hw
    · cases h
    · cases h
  | case2 c a b iha ihb =>
    intro v h
    simp only [peel]
    rw [fevalA] at h ⊢
    split at h
    · next r hr =>
      cases r
      · simp only [Bool.false_eq_true, dite_false] at h ⊢; exact ihb h
      · simp only [dite_true] at h ⊢; exact iha h
    · cases h
    · cases h
  | case3 e h1 h2 =>
    intro v h
    exact ⟨v, by rw [peel.eq_def]; split <;> first | exact h | (exfalso; simp_all) ⟩

set_option maxHeartbeats 1000000 in
/-- Where a lowered expression has a value with the fuel `m` or less, the expression of the input
halts. -/
theorem lowers_halts (H : BackHyps G O Ps P S C Cd CT) :
    ∀ (m : Nat) {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK},
      Lowers (S.at Θ) Γ e e' k →
      ∀ (B : Int) (env env' : Env), EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT →
        TyOk O Θ env → ∀ (fuel : Int), fuel ≤ m → ∀ v' : Value,
          feval G O P fuel env' (peelK k e') = .Ok v' → Halts O Ps env e := by
  have hO := H.hO
  have hSP := H.hSP
  have both := H.both
  intro m
  induction m using Nat.strongRecOn with
  | _ m ihm =>
  intro Θ Γ e e' k h
  induction h
  case letSubst x a b b' e' k m hs hb ht ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    obtain ⟨va, hva, -⟩ := total_ok (A := asmC noGraph O Ps) (G := noGraph) (O := O) (P := Ps)
      hΓ.has (ht hSP) 0
    obtain ⟨Nb, rb, hrb, hNb⟩ := halts_stable hO (ihb Bf env env' hΓ hTy fuel hfn v' hv)
    refine ⟨max Nb 0, ?_⟩
    have hva' := (Inox.FMono.feval_mono_all (A := asmC noGraph O Ps) (G := noGraph) (P := Ps) hO
      (show (0 : Int) ≤ max Nb 0 by omega) a env).ok hva
    simp only [fevalA, hva']
    rw [Inox.Simplified.substL_evalA Inox.FLocal.asmC_local hva' _ _ _ hs, hNb (max Nb 0) (by omega)]
    exact hrb
  case lamLet ps a b0 b x c k hl hd args hvar hfr ht =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    exact ⟨0, by rw [← hd]; exact lets_not_oof 0 hΓ.has (ht hSP)⟩
  case minusZeroNeg a a' ha iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    refine ⟨N0, ?_⟩
    have hR0 := hN0 N0 (by omega)
    clear hN0
    simp only [fevalA, hR0]
    cases r0 <;> noOOF)
  case eqMapM a a' b b' kk w hk hw ha hb iha ihb =>
    sorry
  case eqKept a a' b b' k hk ha hb iha ihb =>
    sorry
  case andGuard a a' c' b b' ha hc hb iha ihc ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA, feval_andA] at hv
    split at hv
    · next ab hab =>
      obtain ⟨N0, hN0⟩ := read_back H ha hΓ hTy
        (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ (ok_of_bool hab).choose_spec).choose_spec) hab
      cases ab
      · exact ⟨N0, by simp [fevalA, feval_andA, hN0 N0 (Int.le_refl _)]⟩
      · simp only [dite_true] at hv
        split at hv
        · next bb hbb =>
          obtain ⟨w, hw⟩ := ok_of_bool hbb
          simp only [fevalA] at hw
          split at hw
          · next cb hcb =>
            obtain ⟨N2, hN2⟩ := read_back H hc hΓ hTy
              (ihc Bf env env' hΓ hTy fuel hfn _ (peel_ok _ (ok_of_bool hcb).choose_spec).choose_spec) hcb
            have e := (hN0 (max N0 N2) (by omega)).symm.trans (hN2 (max N0 N2) (by omega))
            simp only [Result.Ok.injEq] at e
            subst e
            simp only [dite_true] at hw
            obtain ⟨N1, r1, hr1, hN1⟩ := bool_stable hO
              (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw).choose_spec)
            refine ⟨max N0 N1, ?_⟩
            simp only [fevalA, feval_andA, hN0 (max N0 N1) (by omega), hN1 (max N0 N1) (by omega),
              dite_true]
            cases r1 <;> simp_all <;> (split <;> simp)
          · cases hw
          · cases hw
        · cases hv
        · cases hv
    · cases hv
    · cases hv
  case callG hnp _ =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp [LSig.at, hSP] at hnp
  case dropAssume p a a' k hnp ha iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv; simp [LSig.at, hSP] at hnp
  case dropPropAssume p a a' k hnp ha iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv; simp [LSig.at, hSP] at hnp
  case letLet x x' a a' b b' ka k hfr ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    split at hv
    · next wa hwa =>
      obtain ⟨Na, ra, hra, hNa⟩ := halts_stable hO
        (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hwa).choose_spec)
      cases ra with
      | OutOfFuel => exact absurd rfl hra
      | Stuck => exact ⟨Na, by simp [fevalA, hNa Na (by omega)]⟩
      | Ok va =>
        obtain ⟨hka, va', rva, Ne1, -, e1⟩ :=
          (both Na.toNat ha).1 Bf env env' hΓ hTy Na (Int.self_le_toNat Na) va (hNa Na (by omega))
        have hw : wa = va' := by
          have h1 := (Inox.FMono.feval_mono_all (A := asmC G O P) (G := G) (P := P) hO
            (show fuel ≤ max fuel (max Na Ne1) by omega) a' env').ok hwa
          rw [e1 _ (by omega)] at h1; cases h1; rfl
        subst hw
        obtain ⟨Nb, rb, hrb, hNb⟩ := halts_stable hO
          (ihb Bf _ _ (envOk_letLet hΓ hfr hka rva) (tyOk_types hTy (by cases env; rfl))
            fuel hfn _ (peel_ok _ hv).choose_spec)
        refine ⟨max Na Nb, ?_⟩
        simp only [fevalA, hNa (max Na Nb) (by omega), hNb (max Na Nb) (by omega)]
        exact hrb
    · cases hv
    · cases hv
  case valTyp t kk k tpt e x' e' hp ht hx h ihx ih =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' e' = .Ok w := by lowok
    exact ih Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
  case appTyp t kk k tpt f x' e' es ht hx h ihx ih =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' e' = .Ok w := by lowok
    exact ih Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
  case unintRes f c g t ks k k' tpt tps' tpc es es2 e' hu hg ht ha h iha ih =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' e' = .Ok w := by lowok
    exact ih Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
  case tdSel e e' i c f' fs ks k he hc hf hk ihe =>
    sorry
  case tdMk c fs ks es es' tps' ha hc iha =>
    sorry
  case unintRefTyp hnp _ _ =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp [LSig.at, hSP] at hnp
  case unintTyp f c g t k0 tpt tpc es e' hu ht h ih =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' e' = .Ok w := by lowok
    exact ih Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
  case int _ =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    exact ⟨0, by simp [fevalA]⟩
  case bool _ =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    exact ⟨0, by simp [fevalA]⟩
  case bvLit _ _ _ =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    exact ⟨0, by simp [fevalA]⟩
  case bvSignedLit _ _ =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    exact ⟨0, by simp [fevalA]⟩
  case charLit _ =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    exact ⟨0, by simp [fevalA]⟩
  case unitLit =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    exact ⟨0, by simp [fevalA]⟩
  case bvLitW _ =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    exact ⟨0, by simp [fevalA]⟩
  case bvSignedLitW _ =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    exact ⟨0, by simp [fevalA]⟩
  case strLit _ =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    exact ⟨0, by simp [fevalA]⟩
  case fpLit _ _ _ _ =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    exact ⟨0, by simp [fevalA]⟩
  case rmLit m =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    exact ⟨0, by cases m <;> simp [rmExpr, fevalA]⟩
  case notAndNil =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    exact ⟨0, by simp [fevalA, feval_boolA, feval_andA]⟩
  case andNil =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    exact ⟨0, by simp [fevalA, feval_andA]⟩
  case orNil =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    exact ⟨0, by simp [fevalA, feval_orA]⟩
  case tupleNil =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    exact ⟨0, by simp [fevalA, feval_listA]⟩
  case var x y k hx =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    obtain ⟨w, h1, -⟩ := hΓ _ _ _ hx
    exact ⟨0, by simp [fevalA, h1]⟩
  case frac n d =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    exact ⟨0, by simp only [fevalA, real]; split <;> simp⟩
  case error e' k he =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    exact ⟨0, by simp [fevalA]⟩
  case weaken e e' k k' _ hsk ih =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    exact ih Bf env env' hΓ hTy fuel hfn v' (by simpa [peelK] using hv)
  case plus a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' b' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [fevalA, hR0, hR1]
    cases r0 <;> cases r1 <;> noOOF)
  case minus a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' b' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [fevalA, hR0, hR1]
    cases r0 <;> cases r1 <;> noOOF)
  case times a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' b' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [fevalA, hR0, hR1]
    cases r0 <;> cases r1 <;> noOOF)
  case div a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' b' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [fevalA, hR0, hR1]
    cases r0 <;> cases r1 <;> noOOF)
  case rem a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' b' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [fevalA, hR0, hR1]
    cases r0 <;> cases r1 <;> noOOF)
  case mod a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' b' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [fevalA, hR0, hR1]
    cases r0 <;> cases r1 <;> noOOF)
  case lt a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' b' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [fevalA, hR0, hR1]
    cases r0 <;> cases r1 <;> noOOF)
  case gt a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' b' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [fevalA, hR0, hR1]
    cases r0 <;> cases r1 <;> noOOF)
  case le a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' b' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [fevalA, hR0, hR1]
    cases r0 <;> cases r1 <;> noOOF)
  case ge a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' b' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [fevalA, hR0, hR1]
    cases r0 <;> cases r1 <;> noOOF)
  case plusInt a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' b' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [fevalA, hR0, hR1]
    cases r0 <;> cases r1 <;> noOOF)
  case minusInt a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' b' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [fevalA, hR0, hR1]
    cases r0 <;> cases r1 <;> noOOF)
  case timesInt a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' b' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [fevalA, hR0, hR1]
    cases r0 <;> cases r1 <;> noOOF)
  case divInt a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' b' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [fevalA, hR0, hR1]
    cases r0 <;> cases r1 <;> noOOF)
  case modInt a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' b' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [fevalA, hR0, hR1]
    cases r0 <;> cases r1 <;> noOOF)
  case remInt a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' b' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [fevalA, hR0, hR1]
    cases r0 <;> cases r1 <;> noOOF)
  case bin a a' b b' o ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    cases o
    all_goals simp only [peelK, peel, BvBin.e, fevalA, feval_listA] at hv
    all_goals repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' b' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [BvBin.e, fevalA, hR0, hR1]
    cases r0 <;> cases r1 <;> noOOF)
  case uminus a a' ha iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    refine ⟨N0, ?_⟩
    have hR0 := hN0 N0 (by omega)
    clear hN0
    simp only [fevalA, hR0]
    cases r0 <;> noOOF)
  case uminusInt a a' ha iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    refine ⟨N0, ?_⟩
    have hR0 := hN0 N0 (by omega)
    clear hN0
    simp only [fevalA, hR0]
    cases r0 <;> noOOF)
  case ratNeg a a' ha iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    refine ⟨N0, ?_⟩
    have hR0 := hN0 N0 (by omega)
    clear hN0
    simp only [fevalA, hR0]
    cases r0 <;> noOOF)
  case un a a' o ha iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    cases o
    all_goals simp only [peelK, peel, BvUn.e, fevalA, feval_listA] at hv
    all_goals repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    refine ⟨N0, ?_⟩
    have hR0 := hN0 N0 (by omega)
    clear hN0
    simp only [BvUn.e, fevalA, hR0]
    cases r0 <;> noOOF)
  case letIn x a a' b e' ka k ha hb ht iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    obtain ⟨va, hva, -⟩ := total_ok (A := asmC noGraph O Ps) (G := noGraph) (O := O) (P := Ps)
      hΓ.has (ht hSP) 0
    obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both 0 ha).1 Bf env env' hΓ hTy 0 (by omega) va hva
    obtain ⟨Nb, rb, hrb, hNb⟩ := halts_stable hO
      (ihb (max (max 0 Bf) (max 0 Ne1)) _ env'
        (envOk_letIn (envOk_mono hΓ (by omega)) hka ra (fun f hf => e1 f (by omega)))
        (tyOk_types hTy (by cases env; rfl)) fuel hfn v' hv)
    refine ⟨max Nb 0, ?_⟩
    have hva' := (Inox.FMono.feval_mono_all (A := asmC noGraph O Ps) (G := noGraph) (P := Ps) hO
      (show (0 : Int) ≤ max Nb 0 by omega) a env).ok hva
    simp only [fevalA, hva', hNb (max Nb 0) (by omega)]
    exact hrb
  case letDrop x a b e' k hb ht ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    obtain ⟨va, hva, -⟩ := total_ok (A := asmC noGraph O Ps) (G := noGraph) (O := O) (P := Ps)
      hΓ.has (ht hSP) 0
    obtain ⟨Nb, rb, hrb, hNb⟩ := halts_stable hO
      (ihb Bf _ env' (envOk_letDrop (va := va) hΓ) (tyOk_types hTy (by cases env; rfl)) fuel hfn v' hv)
    refine ⟨max Nb 0, ?_⟩
    have hva' := (Inox.FMono.feval_mono_all (A := asmC noGraph O Ps) (G := noGraph) (P := Ps) hO
      (show (0 : Int) ≤ max Nb 0 by omega) a env).ok hva
    simp only [fevalA, hva', hNb (max Nb 0) (by omega)]
    exact hrb
  case ite c c' a a' b b' k hc ha hb ihc iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    rw [peelK_ite] at hv
    simp only [fevalA] at hv
    split at hv
    · next cb hcb =>
      obtain ⟨_, hw⟩ := ok_of_bool hcb
      obtain ⟨N0, r0, hr0, hN0⟩ := bool_stable hO
        (ihc Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw).choose_spec)
      have e0 := bool_match H hc hΓ hTy (hN0 N0 (Int.le_refl _)) hr0 hcb
      subst e0
      cases cb
      · simp only [Bool.false_eq_true, dite_false] at hv
        obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO (ihb Bf env env' hΓ hTy fuel hfn _ hv)
        refine ⟨max N0 N1, ?_⟩
        simp only [fevalA, hN0 (max N0 N1) (by omega), hN1 (max N0 N1) (by omega),
          Bool.false_eq_true, dite_false]
        exact hr1
      · simp only [dite_true] at hv
        obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO (iha Bf env env' hΓ hTy fuel hfn _ hv)
        refine ⟨max N0 N1, ?_⟩
        simp only [fevalA, hN0 (max N0 N1) (by omega), hN1 (max N0 N1) (by omega), dite_true]
        exact hr1
    · cases hv
    · cases hv
  case assume p p' a a' k hp ha ihp iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    split at hv
    · next cb hcb =>
      obtain ⟨_, hw⟩ := ok_of_bool hcb
      obtain ⟨N0, r0, hr0, hN0⟩ := bool_stable hO
        (ihp Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw).choose_spec)
      have e0 := bool_match H hp hΓ hTy (hN0 N0 (Int.le_refl _)) hr0 hcb
      subst e0
      cases cb
      · simp at hv
      · simp only [dite_true] at hv
        obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
          (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hv).choose_spec)
        refine ⟨max N0 N1, ?_⟩
        simp only [fevalA, hN0 (max N0 N1) (by omega), hN1 (max N0 N1) (by omega), dite_true]
        exact hr1
    · cases hv
    · cases hv
  case not a a' ha iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    refine ⟨N0, ?_⟩
    have hR0 := hN0 N0 (by omega)
    clear hN0
    simp only [fevalA, hR0]
    cases r0 <;> noOOF)
  case implies a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    split at hv
    · next cb hcb =>
      obtain ⟨_, hw⟩ := ok_of_bool hcb
      obtain ⟨N0, r0, hr0, hN0⟩ := bool_stable hO
        (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw).choose_spec)
      have e0 := bool_match H ha hΓ hTy (hN0 N0 (Int.le_refl _)) hr0 hcb
      subst e0
      cases cb
      · exact ⟨N0, by simp [fevalA, hN0 N0 (Int.le_refl _)]⟩
      · simp only [dite_true] at hv
        split at hv
        · next cb' hcb' =>
          obtain ⟨_, hw'⟩ := ok_of_bool hcb'
          obtain ⟨N1, r1, hr1, hN1⟩ := bool_stable hO
            (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw').choose_spec)
          refine ⟨max N0 N1, ?_⟩
          simp only [fevalA, hN0 (max N0 N1) (by omega), hN1 (max N0 N1) (by omega), dite_true]
          cases r1 <;> simp_all
        · cases hv
        · cases hv
    · cases hv
    · cases hv
  case notTrue a a' ha iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel] at hv
    rw [fevalA] at hv
    have hl : feval_boolA (asmC G O P) G O P fuel env' (.BooleanLiteral true) = .Ok true := by
      simp [feval_boolA, fevalA]
    rw [hl] at hv
    simp only [dite_true] at hv
    split at hv
    · next cb hcb => exact iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ (ok_of_bool hcb).choose_spec).choose_spec
    · cases hv
    · cases hv
  case implTrue a b e' h ih =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel] at hv
    rw [fevalA] at hv
    have hl : feval_boolA (asmC G O P) G O P fuel env' (.BooleanLiteral true) = .Ok true := by
      simp [feval_boolA, fevalA]
    rw [hl] at hv
    simp only [dite_true] at hv
    split at hv
    · next cb hcb => exact ih Bf env env' hΓ hTy fuel hfn _ (peel_ok _ (ok_of_bool hcb).choose_spec).choose_spec
    · cases hv
    · cases hv
  case andCons a a' es es' ha hr iha ihr =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA, feval_andA] at hv
    split at hv
    · next cb hcb =>
      obtain ⟨_, hw⟩ := ok_of_bool hcb
      obtain ⟨N0, r0, hr0, hN0⟩ := bool_stable hO
        (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw).choose_spec)
      have e0 := bool_match H ha hΓ hTy (hN0 N0 (Int.le_refl _)) hr0 hcb
      subst e0
      cases cb
      · exact ⟨N0, by simp [fevalA, feval_andA, hN0 N0 (Int.le_refl _)]⟩
      · simp only [dite_true] at hv
        obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
          (ihr Bf env env' hΓ hTy fuel hfn _ (by simp only [peelK, peel, fevalA]; exact hv))
        have hR1 := hN1 (max N0 N1) (by omega)
        simp only [fevalA] at hR1
        refine ⟨max N0 N1, ?_⟩
        simp only [fevalA, feval_andA, hN0 (max N0 N1) (by omega), hR1, dite_true]
        exact hr1
    · cases hv
    · cases hv
  case orCons a a' es es' ha hr iha ihr =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA, feval_orA] at hv
    split at hv
    · next cb hcb =>
      obtain ⟨_, hw⟩ := ok_of_bool hcb
      obtain ⟨N0, r0, hr0, hN0⟩ := bool_stable hO
        (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw).choose_spec)
      have e0 := bool_match H ha hΓ hTy (hN0 N0 (Int.le_refl _)) hr0 hcb
      subst e0
      cases cb
      · simp only [Bool.false_eq_true, dite_false] at hv
        obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
          (ihr Bf env env' hΓ hTy fuel hfn _ (by simp only [peelK, peel, fevalA]; exact hv))
        have hR1 := hN1 (max N0 N1) (by omega)
        simp only [fevalA] at hR1
        refine ⟨max N0 N1, ?_⟩
        simp only [fevalA, feval_orA, hN0 (max N0 N1) (by omega), hR1, Bool.false_eq_true,
          dite_false]
        exact hr1
      · exact ⟨N0, by simp [fevalA, feval_orA, hN0 N0 (Int.le_refl _)]⟩
    · cases hv
    · cases hv
  case notAndCons a a' es es' ha hr iha ihr =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA, feval_orA] at hv
    split at hv
    · next nb hnb =>
      obtain ⟨N0, hN0⟩ := read_back H ha hΓ hTy
        (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ (ok_of_bool hnb).choose_spec).choose_spec) hnb
      have hA := fun f hf => not_read (hN0 f hf)
      cases nb
      · simp only [Bool.false_eq_true, dite_false] at hv
        obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
          (ihr Bf env env' hΓ hTy fuel hfn _ (by simp only [peelK, peel, fevalA]; exact hv))
        refine ⟨max N0 N1, ?_⟩
        have e : feval_boolA (asmC noGraph O Ps) noGraph O Ps (max N0 N1) env (.And (a :: es)) =
            feval_boolA (asmC noGraph O Ps) noGraph O Ps (max N0 N1) env (.And es) := by
          rw [feval_boolA, feval_boolA]
          simp only [fevalA, feval_andA, hA (max N0 N1) (by omega), Bool.not_false, dite_true]
        have e2 : fevalA (asmC noGraph O Ps) noGraph O Ps (max N0 N1) env (.Not (.And (a :: es))) =
            fevalA (asmC noGraph O Ps) noGraph O Ps (max N0 N1) env (.Not (.And es)) := by
          rw [fevalA, fevalA, e]
        rw [e2, hN1 _ (by omega)]
        exact hr1
      · exact ⟨N0, not_ne (by simp [fevalA, feval_andA, hA N0 (Int.le_refl _)])⟩
    · cases hv
    · cases hv
  case implOr a b na b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA, feval_orA] at hv
    split at hv
    · next nb hnb =>
      obtain ⟨N0, hN0⟩ := read_back H ha hΓ hTy
        (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ (ok_of_bool hnb).choose_spec).choose_spec) hnb
      have hA := fun f hf => not_read (hN0 f hf)
      cases nb
      · simp only [Bool.false_eq_true, dite_false] at hv
        split at hv
        · next bb hbb =>
          obtain ⟨N1, hN1⟩ := read_back H hb hΓ hTy
            (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ (ok_of_bool hbb).choose_spec).choose_spec) hbb
          refine ⟨max N0 N1, ?_⟩
          simp [fevalA, hA (max N0 N1) (by omega), hN1 (max N0 N1) (by omega)]
        · cases hv
        · cases hv
      · exact ⟨N0, by simp [fevalA, hA N0 (Int.le_refl _)]⟩
    · cases hv
    · cases hv
  case iteOr c a nc a' hh hc ha ihc iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA, feval_orA] at hv
    split at hv
    · next nb hnb =>
      obtain ⟨N0, hN0⟩ := read_back H hc hΓ hTy
        (ihc Bf env env' hΓ hTy fuel hfn _ (peel_ok _ (ok_of_bool hnb).choose_spec).choose_spec) hnb
      have hC := fun f hf => not_read (hN0 f hf)
      cases nb
      · simp only [Bool.false_eq_true, dite_false] at hv
        split at hv
        · next ab hab =>
          obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
            (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ (ok_of_bool hab).choose_spec).choose_spec)
          refine ⟨max N0 N1, ?_⟩
          simp [fevalA, hC (max N0 N1) (by omega), hN1 (max N0 N1) (by omega), hr1]
        · cases hv
        · cases hv
      · exact ⟨N0, by simp [fevalA, hC N0 (Int.le_refl _)]⟩
    · cases hv
    · cases hv
  case iteOrElse c b c' b' hh hc hb ihc ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA, feval_orA] at hv
    split at hv
    · next cb hcb =>
      obtain ⟨N0, hN0⟩ := read_back H hc hΓ hTy
        (ihc Bf env env' hΓ hTy fuel hfn _ (peel_ok _ (ok_of_bool hcb).choose_spec).choose_spec) hcb
      cases cb
      · simp only [Bool.false_eq_true, dite_false] at hv
        split at hv
        · next bb hbb =>
          obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
            (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ (ok_of_bool hbb).choose_spec).choose_spec)
          refine ⟨max N0 N1, ?_⟩
          simp [fevalA, hN0 (max N0 N1) (by omega), hN1 (max N0 N1) (by omega), hr1]
        · cases hv
        · cases hv
      · exact ⟨N0, by simp [fevalA, hN0 N0 (Int.le_refl _)]⟩
    · cases hv
    · cases hv
  case notImpl a b a' nb ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA, feval_andA] at hv
    split at hv
    · next ab hab =>
      obtain ⟨N0, hN0⟩ := read_back H ha hΓ hTy
        (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ (ok_of_bool hab).choose_spec).choose_spec) hab
      cases ab
      · exact ⟨N0, not_ne (by simp [fevalA, hN0 N0 (Int.le_refl _)])⟩
      · simp only [dite_true] at hv
        split at hv
        · next bb hbb =>
          obtain ⟨N1, hN1⟩ := read_back H hb hΓ hTy
            (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ (ok_of_bool hbb).choose_spec).choose_spec) hbb
          have hB := fun f hf => not_read (hN1 f hf)
          refine ⟨max N0 N1, not_ne ?_⟩
          simp [fevalA, hN0 (max N0 N1) (by omega), hB (max N0 N1) (by omega)]
        · cases hv
        · cases hv
    · cases hv
    · cases hv
  case notGt a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' b' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    have hG : fevalA (asmC noGraph O Ps) noGraph O Ps (max N0 N1) env (.GreaterThan a b) ≠ .OutOfFuel := by
      simp only [fevalA, hR0, hR1]
      cases r0 <;> cases r1 <;> noOOF
    simp only [fevalA]
    split
    · simp
    · simp
    · next hh => rw [feval_boolA_oof] at hh; exact absurd hh hG)
  case notGe a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' b' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    have hG : fevalA (asmC noGraph O Ps) noGraph O Ps (max N0 N1) env (.GreaterEquals a b) ≠ .OutOfFuel := by
      simp only [fevalA, hR0, hR1]
      cases r0 <;> cases r1 <;> noOOF
    simp only [fevalA]
    split
    · simp
    · simp
    · next hh => rw [feval_boolA_oof] at hh; exact absurd hh hG)
  case notLt a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' b' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    have hG : fevalA (asmC noGraph O Ps) noGraph O Ps (max N0 N1) env (.LessThan a b) ≠ .OutOfFuel := by
      simp only [fevalA, hR0, hR1]
      cases r0 <;> cases r1 <;> noOOF
    simp only [fevalA]
    split
    · simp
    · simp
    · next hh => rw [feval_boolA_oof] at hh; exact absurd hh hG)
  case notLe a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' b' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    have hG : fevalA (asmC noGraph O Ps) noGraph O Ps (max N0 N1) env (.LessEquals a b) ≠ .OutOfFuel := by
      simp only [fevalA, hR0, hR1]
      cases r0 <;> cases r1 <;> noOOF
    simp only [fevalA]
    split
    · simp
    · simp
    · next hh => rw [feval_boolA_oof] at hh; exact absurd hh hG)
  case binSigned a a' b b' o ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    cases o
    all_goals simp only [peelK, peel, BvBin.e, fevalA, feval_listA] at hv
    all_goals repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' b' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [BvBin.e, fevalA, hR0, hR1]
    cases r0 <;> cases r1 <;> noOOF)
  case binSignedW a a' b b' w o ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    cases o
    all_goals simp only [peelK, peel, BvBin.e, fevalA, feval_listA] at hv
    all_goals repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' b' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [BvBin.e, fevalA, hR0, hR1]
    cases r0 <;> cases r1 <;> noOOF)
  case unSigned a a' o ho ha iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    cases o
    all_goals simp only [peelK, peel, BvUn.e, fevalA, feval_listA] at hv
    all_goals repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    refine ⟨N0, ?_⟩
    have hR0 := hN0 N0 (by omega)
    clear hN0
    simp only [BvUn.e, fevalA, hR0]
    cases r0 <;> noOOF)
  case unSignedW a a' u o ho ha iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    cases o
    all_goals simp only [peelK, peel, BvUn.e, fevalA, feval_listA] at hv
    all_goals repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    refine ⟨N0, ?_⟩
    have hR0 := hN0 N0 (by omega)
    clear hN0
    simp only [BvUn.e, fevalA, hR0]
    cases r0 <;> noOOF)
  case narrowSigned a a' u v ha hw hv iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    all_goals simp only [peelK, peel, fevalA, feval_listA] at hv
    all_goals repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    refine ⟨N0, ?_⟩
    have hR0 := hN0 N0 (by omega)
    clear hN0
    simp only [fevalA, hR0]
    cases r0 <;> noOOF)
  case narrowSignedW a a' u v ha hv hvu iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    all_goals simp only [peelK, peel, fevalA, feval_listA] at hv
    all_goals repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    refine ⟨N0, ?_⟩
    have hR0 := hN0 N0 (by omega)
    clear hN0
    simp only [fevalA, hR0]
    cases r0 <;> noOOF)
  case binW a a' b b' w o ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    cases o
    all_goals simp only [peelK, peel, BvBin.e, fevalA, feval_listA] at hv
    all_goals repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' b' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [BvBin.e, fevalA, hR0, hR1]
    cases r0 <;> cases r1 <;> noOOF)
  case unW a a' u v o hv ha iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    cases o
    all_goals simp only [peelK, peel, BvUn.e, fevalA, feval_listA] at hv
    all_goals repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    refine ⟨N0, ?_⟩
    have hR0 := hN0 N0 (by omega)
    clear hN0
    simp only [BvUn.e, fevalA, hR0]
    cases r0 <;> noOOF)
  case neutral e e' w n o hn h ih =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    cases o
    all_goals simp only [peelK, peel, BvBin.e, fevalA] at hv
    all_goals repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' e' = .Ok w := by lowok
    exact ih Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
  case neutralSigned e e' w n o hn h ih =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    cases o
    all_goals simp only [peelK, peel, BvBin.e, fevalA] at hv
    all_goals repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' e' = .Ok w := by lowok
    exact ih Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
  case pullIte e c' a' b' k h ih =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    exact ih Bf env env' hΓ hTy fuel hfn v' (by simpa [peelK, peel] using hv)
  case sbvOf a a' w ha iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    exact iha Bf env env' hΓ hTy fuel hfn v' (by simpa [peelK, peel] using hv)
  case ofSbv a a' w ha iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    exact iha Bf env env' hΓ hTy fuel hfn v' (by simpa [peelK, peel] using hv)
  case resign e e' h hso ih =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    all_goals simp only [peelK, peel, fevalA] at hv
    all_goals repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' e' = .Ok w := by lowok
    exact ih Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
  case toUnsigned a a' ha iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (by simpa [peelK, peel] using hv))
    refine ⟨N0, ?_⟩
    have hR0 := hN0 N0 (by omega)
    clear hN0
    simp only [fevalA, hR0]
    cases r0 <;> noOOF
  case toSigned a a' w ha iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel] at hv
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO (iha Bf env env' hΓ hTy fuel hfn _ hv)
    refine ⟨N0, ?_⟩
    have hR0 := hN0 N0 (by omega)
    clear hN0
    simp only [fevalA, hR0]
    cases r0 <;> noOOF
  case int2bv a a' w s ha iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    refine ⟨N0, ?_⟩
    have hR0 := hN0 N0 (by omega)
    clear hN0
    simp only [fevalA, hR0]
    cases r0 <;> noOOF)
  case int2bvSigned a a' w ha iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    refine ⟨N0, ?_⟩
    have hR0 := hN0 N0 (by omega)
    clear hN0
    simp only [fevalA, hR0]
    cases r0 <;> noOOF)
  case bv2int a a' ha iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    refine ⟨N0, ?_⟩
    have hR0 := hN0 N0 (by omega)
    clear hN0
    simp only [fevalA, hR0]
    cases r0 <;> noOOF)
  case forallQ ps ps' ks b b' hT hnr hb ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    exact ⟨0, by simp [fevalA]⟩
  case propNot a a' ha iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    exact ⟨0, by simp [fevalA]⟩
  case propImplies a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    exact ⟨0, by simp [fevalA]⟩
  case propEquals a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    exact ⟨0, by simp [fevalA]⟩
  case propIf c c' a a' b b' hc ha hb ihc iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    exact ⟨0, by simp [fevalA]⟩
  case propAndNil =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    exact ⟨0, by simp [fevalA]⟩
  case propOrNil =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    exact ⟨0, by simp [fevalA]⟩
  case propAndCons a a' es es' ha hr iha ihr =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    exact ⟨0, by simp [fevalA]⟩
  case propOrCons a a' es es' ha hr iha ihr =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    exact ⟨0, by simp [fevalA]⟩
  case propAssume p p' a a' k hp ha ihp iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    split at hv
    · next hp' =>
      obtain ⟨r, hr⟩ := H.assume hp Bf env env' hΓ hTy hp'
      cases r
      · exact ⟨0, by simp [fevalA, hr]⟩
      · obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
          (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hv).choose_spec)
        refine ⟨N1, ?_⟩
        simp only [fevalA, hr, hN1 N1 (Int.le_refl _)]
        exact hr1
    · cases hv
    · cases hv
  case iteVar x c' a a' b b' k hc ha hb ihc iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    rw [peelK_ite] at hv
    simp only [fevalA] at hv
    split at hv
    · next cb hcb =>
      obtain ⟨_, hw⟩ := ok_of_bool hcb
      obtain ⟨N0, r0, hr0, hN0⟩ := bool_stable hO
        (ihc Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw).choose_spec)
      have e0 := bool_match H hc hΓ hTy (hN0 N0 (Int.le_refl _)) hr0 hcb
      subst e0
      cases cb
      · simp only [Bool.false_eq_true, dite_false] at hv
        obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO (ihb Bf env env' hΓ hTy fuel hfn _ hv)
        refine ⟨max N0 N1, ?_⟩
        simp only [fevalA, hN0 (max N0 N1) (by omega), hN1 (max N0 N1) (by omega),
          Bool.false_eq_true, dite_false]
        exact hr1
      · simp only [dite_true] at hv
        have hx := eval_bool_ok (hN0 N0 (Int.le_refl _))
        simp only [fevalA] at hx
        obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO (iha Bf env env' (by
          intro z y k' hz
          unfold trueCtx at hz
          split at hz
          · next hzx =>
            subst hzx
            simp only [Option.some.injEq, Prod.mk.injEq] at hz
            obtain ⟨rfl, rfl⟩ := hz
            exact ⟨_, hx, .bool true, _, .prim rfl, fun f _ => by simp [fevalA]⟩
          · exact hΓ z y k' hz) hTy fuel hfn _ hv)
        refine ⟨max N0 N1, ?_⟩
        simp only [fevalA, hN0 (max N0 N1) (by omega), hN1 (max N0 N1) (by omega), dite_true]
        exact hr1
    · cases hv
    · cases hv
  case plusZero a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel] at hv
    rw [fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' b' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [fevalA, hR0, hR1]
    cases r0 <;> cases r1 <;> noOOF)
  case timesOne a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel] at hv
    rw [fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' b' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [fevalA, hR0, hR1]
    cases r0 <;> cases r1 <;> noOOF)
  case plusZeroId a a' ha iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO (iha Bf env env' hΓ hTy fuel hfn v' hv)
    refine ⟨N0, ?_⟩
    have hR0 := hN0 N0 (Int.le_refl _)
    simp only [fevalA, hR0]
    cases r0 <;> simp_all
  case ratBin e e' a a' b b' h ho ha hb ih iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    exact ih Bf env env' hΓ hTy fuel hfn v' hv
  case tupSel e e' i he ihe =>
    sorry
  case tupSelK e e' i ks k he hk ihe =>
    sorry
  case tupAny ks es es' ha hp iha =>
    sorry
  case tupleCons e e' es es' k ks he hr ihe ihr =>
    sorry
  case tupleSel es i e e' k hi h ht ih =>
    sorry
  case strConcat a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' b' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [fevalA, hR0, hR1]
    cases r0 <;> cases r1 <;> noOOF)
  case concatNil a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel] at hv
    rw [fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' b' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [fevalA, hR0, hR1]
    cases r0 <;> cases r1 <;> noOOF)
  case strLen a a' ha iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    refine ⟨N0, ?_⟩
    have hR0 := hN0 N0 (by omega)
    clear hN0
    simp only [fevalA, hR0]
    cases r0 <;> noOOF)
  case substr a a' b b' c c' ha hb hc iha ihb ihc =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' b' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    obtain ⟨_, hw2⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' c' = .Ok w := by lowok
    obtain ⟨N2, r2, hr2, hN2⟩ := halts_stable hO
      (ihc Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw2).choose_spec)
    refine ⟨(max (max N0 N1) N2), ?_⟩
    have hR0 := hN0 (max (max N0 N1) N2) (by omega)
    clear hN0
    have hR1 := hN1 (max (max N0 N1) N2) (by omega)
    clear hN1
    have hR2 := hN2 (max (max N0 N1) N2) (by omega)
    clear hN2
    simp only [fevalA, hR0, hR1, hR2]
    cases r0 <;> cases r1 <;> cases r2 <;> noOOF)
  case plusZeroReal a a' b b' d hd ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel] at hv
    rw [fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' b' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [fevalA, hR0, hR1]
    cases r0 <;> cases r1 <;> noOOF)
  case timesOneReal a a' b b' d hd ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel] at hv
    rw [fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' b' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [fevalA, hR0, hR1]
    cases r0 <;> cases r1 <;> noOOF)
  case eq a a' b b' ha hb iha ihb =>
    sorry
  case eqConv a a' b b' k hk ha hb iha ihb =>
    sorry
  case eqSigned a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' b' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    have ba : ∀ u, r0 = .Ok u → ∃ w y, u = .BVV true w y := by
      intro u hu
      subst hu
      obtain ⟨hh, u', rr, Ne, -, ev⟩ :=
        (both (max N0 N1).toNat ha).1 Bf env env' hΓ hTy _ (by omega) u hR0
      rw [kprim u u' hh rr] at ev
      obtain ⟨w, y, -, he⟩ := signed_ok (ev (max (max N0 N1) Ne) (Int.le_refl _))
      exact ⟨w, y, he⟩
    have bb : ∀ u, r1 = .Ok u → ∃ w y, u = .BVV true w y := by
      intro u hu
      subst hu
      obtain ⟨hh, u', rr, Ne, -, ev⟩ :=
        (both (max N0 N1).toNat hb).1 Bf env env' hΓ hTy _ (by omega) u hR1
      rw [kprim u u' hh rr] at ev
      obtain ⟨w, y, -, he⟩ := signed_ok (ev (max (max N0 N1) Ne) (Int.le_refl _))
      exact ⟨w, y, he⟩
    simp only [fevalA, hR0, hR1]
    cases r0 <;> cases r1
    case Ok.Ok va vb =>
      obtain ⟨_, _, rfl⟩ := ba _ rfl
      obtain ⟨_, _, rfl⟩ := bb _ rfl
      simp only [hO.value_eq]
      simp
    all_goals noOOF)
  case adt c c' ks tps tps' es es' hc ha hp hni iha =>
    sorry
  case adtData c c' s ks tps tps' es es' tps0 hc hk htp ha hp hni iha =>
    sorry
  case adtInv c c' p fields B I J n0 ks k0 tps tps' es es' hc hv0 hI hi ha hk0 hp ht ihi iha =>
    sorry
  case isCtor e e' c c' hc he ihe =>
    sorry
  case sel e e' f0 f0' hf he ihe =>
    sorry
  case selData e e' f0 f0' s0 k0 hf hk hpk he ihe =>
    sorry
  case eqWrap a a' b b' c ha hb iha ihb =>
    sorry
  case eqData a a' b b' s hs0 ha hb iha ihb =>
    sorry
  case lam ps b c k hl args hvar hfreeA =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    exact ⟨0, by simp [fevalA]⟩
  case call f g ks k0 tps tps' es es' hf hi ha iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    obtain ⟨tparams, params, params', body, body', hFS, hFP, hnd, hl1, hl2, hlow⟩ :=
      H.hF f g ks k0 hf
    simp only [peelK, peel, fevalA] at hv
    split at hv
    · next ws hws =>
      have hT : feval G O P fuel env' (.Tuple es') = .Ok (.TupleV ws) := by
        simp only [fevalA, hws]
      obtain ⟨N0, hst | ⟨vs, hvs, hHas, hvrs⟩⟩ := args_back H ha hΓ hTy
        (iha Bf env env' hΓ hTy fuel hfn _ hT) hws
      · exact ⟨N0, by simp [fevalA, hst N0 (Int.le_refl _)]⟩
      obtain ⟨hpos, bs', hbs', hbody⟩ := fcall_inv (H.hG f g ks k0 hf) hFP hv
      obtain ⟨bs, hbs⟩ := bind_all_ok' (ids := params) (vs := vs)
        (by rw [hl1, (vks_length hvrs).2])
      obtain ⟨bs'', hbs'', hl⟩ := bind_lowered hnd hl1 hl2 hHas hvrs hbs
      rw [hbs''] at hbs'
      cases hbs'
      cases m with
      | zero => omega
      | succ m0 =>
      have hTyf : TyOk O (match S.finst f with
          | some θ => tparams.zip θ
          | none => []) (Env.Env (bind_types tparams tps (env_types env)) bs) := by
        rcases hfi : S.finst f with _ | θ
        · exact tyOk_nil _ _
        · exact tyOk_bind hO (tysAt_resolve hO hTy (hi θ hfi))
      obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
        (ihm m0 (Nat.lt_succ_self m0) hlow 0 _ _ (envOk_params hl 0) hTyf (fuel - 1) (by omega)
          _ (peel_ok _ hbody).choose_spec)
      refine ⟨max (max N0 (N1 + 1)) 1, ?_⟩
      simp only [fevalA, hvs (max (max N0 (N1 + 1)) 1) (by omega)]
      rw [fcall_fun (G := noGraph) rfl hFS (by omega) _ _ hbs, hN1 _ (by omega)]
      exact hr1
    · cases hv
    · cases hv
  case inline f tps es e' k0 ps body hf h0 hl hb ht ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    obtain ⟨tparams, hFS, -⟩ := H.hInl f ps body hf
    obtain ⟨vs, hvs⟩ := total_list_stable (Ps := Ps) hO hΓ.has (ht (by simpa [LSig.at] using hSP))
    have hvs0 := hvs 0 (Int.le_refl _)
    obtain ⟨bs, hbs⟩ := bind_all_ok' (ids := ps) (vs := vs) (by rw [hl, list_length hvs0])
    have hE := envOk_inline (tys := bind_types tparams tps (env_types env)) hΓ hvs0 hbs
    have hTy0 : TyOk O Θ (Env.Env (bind_types tparams tps (env_types env)) bs) := by
      have h0' : Θ = [] := h0
      subst h0'; exact tyOk_nil _ _
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO (ihb Bf _ env' hE hTy0 fuel hfn v' hv)
    refine ⟨max N1 0 + 1, ?_⟩
    have hv1 := hvs (max N1 0 + 1) (by omega)
    simp only [fevalA]
    rw [hv1]
    dsimp only
    rw [fcall_fun (G := noGraph) rfl hFS (show (0 : Int) < max N1 0 + 1 by omega) _ _ hbs,
      hN1 _ (by omega)]
    exact hr1
  case beta ps b es e' k0 hb ht hl ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    cases env with
    | Env tys vars =>
    obtain ⟨vs, hvs⟩ := total_list_stable (Ps := Ps) hO hΓ.has (ht (by simpa [LSig.at] using hSP))
    have hvs0 := hvs 0 (Int.le_refl _)
    obtain ⟨bs, hbs⟩ := bind_all_ok' (ids := param_ids ps) (vs := vs)
      (by rw [list_length hvs0, ← hl (by simpa [LSig.at] using hSP), pids_length])
    have hE := envOk_beta (b := b) hΓ hvs0 hbs
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO (ihb Bf _ env' hE hTy fuel hfn v' hv)
    refine ⟨max N1 0 + 1, ?_⟩
    simp only [fevalA, hvs (max N1 0 + 1) (by omega), capture, fapplyA]
    rw [dif_neg (by omega), hbs]
    dsimp only
    rw [hN1 _ (by omega)]
    exact hr1
  case betaInl f tps ps b es e' k0 hf h0 hb ht hl ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    obtain ⟨tparams, hFS, -⟩ := H.hInl f [] (.Lambda ps b) hf
    obtain ⟨vs, hvs⟩ := total_list_stable (Ps := Ps) hO hΓ.has (ht (by simpa [LSig.at] using hSP))
    have hvs0 := hvs 0 (Int.le_refl _)
    obtain ⟨bs, hbs⟩ := bind_all_ok' (ids := param_ids ps) (vs := vs)
      (by rw [list_length hvs0, ← hl (by simpa [LSig.at] using hSP), pids_length])
    have hE := envOk_betaInl (tys := bind_types tparams tps (env_types env)) hΓ hvs0 hbs
    have hTy0 : TyOk O Θ (Env.Env (bind_types tparams tps (env_types env))
        (append_env bs [])) := by
      have h0' : Θ = [] := h0
      subst h0'; exact tyOk_nil _ _
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO (ihb Bf _ env' hE hTy0 fuel hfn v' hv)
    refine ⟨max N1 0 + 2, ?_⟩
    have hv1 := hvs (max N1 0 + 2) (by omega)
    simp only [fevalA, feval_listA]
    rw [fcall_fun (G := noGraph) rfl hFS (show (0 : Int) < max N1 0 + 2 by omega) _ _
      (show bind_all [] [] = .Ok [] by simp [bind_all])]
    simp only [fevalA, hv1, capture, fapplyA]
    rw [dif_neg (by omega), hbs]
    dsimp only
    simp only [trim_vars, sort_bindings]
    rw [hN1 _ (by omega)]
    exact hr1
  case unintRef f c g r xs ks k0 tps' tpc es es' pred p' m hu hg hr ha hp hnp iha =>
    exact absurd hnp (by simp [LSig.at, hSP])
  case app f f' g ks k0 tps' es es' hf hg ha ihf iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    split at hv
    · next wl hwl =>
      simp only [feval_listA] at hwl
      split at hwl
      · next w0 hw0 =>
        split at hwl
        · next ws hws =>
          cases hwl
          obtain ⟨gg, hgg⟩ := H.appG g ks k0 hg
          rw [fcallA] at hv
          split at hv
          · cases hv
          rw [hgg] at hv
          obtain ⟨Nf, hst | ⟨w, hwN, hHasf, hrf⟩⟩ := val_back H hf hΓ hTy
            (ihf Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec) hw0
          · exact ⟨Nf, by simp [fevalA, hst Nf (Int.le_refl _)]⟩
          have hT : feval G O P fuel env' (.Tuple es') = .Ok (.TupleV ws) := by
            simp only [fevalA, hws]
          obtain ⟨Na, hsa | ⟨vs, hvs, hHas, hvrs⟩⟩ := args_back H ha hΓ hTy
            (iha Bf env env' hΓ hTy fuel hfn _ hT) hws
          · refine ⟨max Nf Na, ?_⟩
            simp [fevalA, hwN (max Nf Na) (by omega), hsa (max Nf Na) (by omega)]
          cases hHasf with
          | code hcd =>
          obtain ⟨n, hn⟩ := H.app g ks k0 hg w w0 hcd (vk_code.mp hrf).1
            (fun ps b env hw => by subst hw; exact vk_code_clo hrf) vs ws hHas hvrs gg v' hgg hv
          refine ⟨max (max Nf Na) n, ?_⟩
          simp only [fevalA, hwN (max (max Nf Na) n) (by omega), hvs (max (max Nf Na) n) (by omega)]
          exact apply_ne hO (by omega) hn
        · cases hwl
        · cases hwl
      · cases hwl
      · cases hwl
    · cases hv
    · cases hv
  case appFn f f' h0 n0 ks k0 es es' hf hg hn ha ihf iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    split at hv
    · next cl hcl =>
      split at hv
      · next ws hws =>
        obtain ⟨gg, hgg⟩ := H.appG h0 ks k0 hg
        obtain ⟨Nf, hst | ⟨w, hwN, hHasf, hrf⟩⟩ := val_back H hf hΓ hTy
          (ihf Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hcl).choose_spec) hcl
        · exact ⟨Nf, by simp [fevalA, hst Nf (Int.le_refl _)]⟩
        have hT : feval G O P fuel env' (.Tuple es') = .Ok (.TupleV ws) := by
          simp only [fevalA, hws]
        obtain ⟨Na, hsa | ⟨vs, hvs, hHas, hvrs⟩⟩ := args_back H ha hΓ hTy
          (iha Bf env env' hΓ hTy fuel hfn _ hT) hws
        · refine ⟨max Nf Na, ?_⟩
          simp [fevalA, hwN (max Nf Na) (by omega), hsa (max Nf Na) (by omega)]
        cases hHasf with
        | fn hcd =>
        obtain ⟨j, qs, hr, rfl, hnd, hlen⟩ := hrf
        have hl := vks_length hvrs
        have h1 := fapply_mkClo_fuel hv
        rw [fapply_mkClo hgg hnd j (by omega) h1] at hv
        obtain ⟨n, hn⟩ := H.app h0 ks k0 hg w _ hcd (vr_mono (codesAt_le CT h0 C) hr)
          (fun ps b env hw => by
            subst hw
            cases hr with
            | code hj hb => exact ⟨_, _, rfl, hj, hb⟩) vs ws hHas hvrs gg v' hgg hv
        refine ⟨max (max Nf Na) n, ?_⟩
        simp only [fevalA, hwN (max (max Nf Na) n) (by omega), hvs (max (max Nf Na) n) (by omega)]
        exact apply_ne hO (by omega) hn
      · cases hv
      · cases hv
    · cases hv
    · cases hv
  case unint f c g ks k0 tps' tpc es es' hu hg ha iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    split at hv
    · next wl hwl =>
      simp only [feval_listA, fevalA] at hwl
      split at hwl
      · next w0 hw0 =>
        split at hwl
        · next ws hws =>
          cases hwl
          obtain ⟨gg, hgg⟩ := H.appG g ks k0 hg
          obtain ⟨gc, hgc⟩ := H.unintG f c g hu
          rw [fcallA] at hv
          split at hv
          · cases hv
          rw [hgg] at hv
          rw [fcallA] at hw0
          split at hw0
          · cases hw0
          rw [hgc] at hw0
          have hT : feval G O P fuel env' (.Tuple es') = .Ok (.TupleV ws) := by
            simp only [fevalA, hws]
          obtain ⟨Na, hsa | ⟨vs, hvs, hHas, hvrs⟩⟩ := args_back H ha hΓ hTy
            (iha Bf env env' hΓ hTy fuel hfn _ hT) hws
          · exact ⟨Na, by simp [fevalA, hsa Na (Int.le_refl _)]⟩
          obtain ⟨n, hn⟩ := H.unint f c g hu gc w0 hgc hw0 ks k0 vs ws hg hHas hvrs gg v' hgg hv
          refine ⟨max Na n, ?_⟩
          rw [feval_unint hO (hvs (max Na n) (by omega)), ← unintEval_at]
          exact unintAt_ne (n := n) (M := max Na n) hO (by omega) (by rw [unintEval_at]; exact hn)
        · cases hwl
        · cases hwl
      · cases hwl
      · cases hwl
    · cases hv
    · cases hv
  case unintT f c g ks k0 tps θ tps' tpc es es' hu ht hg ha iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    split at hv
    · next wl hwl =>
      simp only [feval_listA, fevalA] at hwl
      split at hwl
      · next w0 hw0 =>
        split at hwl
        · next ws hws =>
          cases hwl
          obtain ⟨gg, hgg⟩ := H.appG g ks k0 hg
          obtain ⟨gc, hgc⟩ := H.unintTG f θ c g hu
          rw [fcallA] at hv
          split at hv
          · cases hv
          rw [hgg] at hv
          rw [fcallA] at hw0
          split at hw0
          · cases hw0
          rw [hgc] at hw0
          have hT : feval G O P fuel env' (.Tuple es') = .Ok (.TupleV ws) := by
            simp only [fevalA, hws]
          obtain ⟨Na, hsa | ⟨vs, hvs, hHas, hvrs⟩⟩ := args_back H ha hΓ hTy
            (iha Bf env env' hΓ hTy fuel hfn _ hT) hws
          · exact ⟨Na, by simp [fevalA, hsa Na (Int.le_refl _)]⟩
          obtain ⟨n, hn⟩ := H.unintT f θ c g hu gc w0 hgc hw0 ks k0 vs ws hg hHas hvrs gg v' hgg hv
          refine ⟨max Na n, ?_⟩
          rw [feval_unintAt (by rw [tysAt_resolve hO hTy ht, tysAt_erase ht])
            (hvs (max Na n) (by omega))]
          exact unintAt_ne hO (by omega) hn
        · cases hwl
        · cases hwl
      · cases hwl
      · cases hwl
    · cases hv
    · cases hv
  case fpCmp c e s g tps a a' b b' hg ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    cases c
    all_goals simp only [peelK, peel, fevalA] at hv
    all_goals split at hv
    all_goals try (cases hv; done)
    all_goals (
    have hl := ‹feval_listA _ _ _ _ _ _ _ = .Ok _›
    obtain ⟨_, hw0⟩ := feval_listA_ok hl a' (by simp)
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ := feval_listA_ok hl b' (by simp)
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [FpCmp.expr, fevalA, hR0, hR1]
    cases r0 <;> cases r1 <;> noOOF)
  case fpCls c e s g tps a a' hg ha iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    cases c
    all_goals simp only [peelK, peel, fevalA] at hv
    all_goals split at hv
    all_goals try (cases hv; done)
    all_goals (
    have hl := ‹feval_listA _ _ _ _ _ _ _ = .Ok _›
    obtain ⟨_, hw0⟩ := feval_listA_ok hl a' (by simp)
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    refine ⟨N0, ?_⟩
    have hR0 := hN0 N0 (by omega)
    clear hN0
    simp only [fpClassExpr, fevalA, hR0]
    cases r0 <;> noOOF)
  case fpUn u e s g tps a a' hg hes ha iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    cases u
    all_goals simp only [peelK, peel, fevalA] at hv
    all_goals split at hv
    all_goals try (cases hv; done)
    all_goals (
    have hl := ‹feval_listA _ _ _ _ _ _ _ = .Ok _›
    obtain ⟨_, hw0⟩ := feval_listA_ok hl a' (by simp)
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    refine ⟨N0, ?_⟩
    have hR0 := hN0 N0 (by omega)
    clear hN0
    simp only [FpU.expr, fevalA, hR0]
    cases r0 <;> noOOF)
  case fpBin o e s g tps a a' b b' hg hes ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    cases o
    all_goals simp only [peelK, peel, fevalA] at hv
    all_goals split at hv
    all_goals try (cases hv; done)
    all_goals (
    have hl := ‹feval_listA _ _ _ _ _ _ _ = .Ok _›
    obtain ⟨_, hw0⟩ := feval_listA_ok hl a' (by simp)
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ := feval_listA_ok hl b' (by simp)
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [FpB.expr, fevalA, hR0, hR1]
    cases r0 <;> cases r1 <;> noOOF)
  case fpRUn u e s g tps r r' a a' hg hes hr ha ihr iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    cases u
    all_goals simp only [peelK, peel, fevalA] at hv
    all_goals split at hv
    all_goals try (cases hv; done)
    all_goals (
    have hl := ‹feval_listA _ _ _ _ _ _ _ = .Ok _›
    obtain ⟨_, hw0⟩ := feval_listA_ok hl r' (by simp)
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (ihr Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ := feval_listA_ok hl a' (by simp)
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hS0 := hN0 (max N0 N1) (by omega)
    clear hN0
    obtain ⟨q0, hq0, hR0⟩ := rm_stable hS0 hr0
    clear hS0 hr0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [FpRU.expr, fevalA, hR0, hR1]
    cases q0 <;> cases r1 <;> noOOF)
  case fpRBin o e s g tps r r' a a' b b' hg hes hr ha hb ihr iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    cases o
    all_goals simp only [peelK, peel, fevalA] at hv
    all_goals split at hv
    all_goals try (cases hv; done)
    all_goals (
    have hl := ‹feval_listA _ _ _ _ _ _ _ = .Ok _›
    obtain ⟨_, hw0⟩ := feval_listA_ok hl r' (by simp)
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (ihr Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ := feval_listA_ok hl a' (by simp)
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    obtain ⟨_, hw2⟩ := feval_listA_ok hl b' (by simp)
    obtain ⟨N2, r2, hr2, hN2⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw2).choose_spec)
    refine ⟨(max (max N0 N1) N2), ?_⟩
    have hS0 := hN0 (max (max N0 N1) N2) (by omega)
    clear hN0
    obtain ⟨q0, hq0, hR0⟩ := rm_stable hS0 hr0
    clear hS0 hr0
    have hR1 := hN1 (max (max N0 N1) N2) (by omega)
    clear hN1
    have hR2 := hN2 (max (max N0 N1) N2) (by omega)
    clear hN2
    simp only [FpRB.expr, fevalA, hR0, hR1, hR2]
    cases q0 <;> cases r1 <;> cases r2 <;> noOOF)
  case fpFma e s g tps r r' a a' b b' c c' hg hes hr ha hb hc ihr iha ihb ihc =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    all_goals simp only [peelK, peel, fevalA] at hv
    all_goals split at hv
    all_goals try (cases hv; done)
    all_goals (
    have hl := ‹feval_listA _ _ _ _ _ _ _ = .Ok _›
    obtain ⟨_, hw0⟩ := feval_listA_ok hl r' (by simp)
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (ihr Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ := feval_listA_ok hl a' (by simp)
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    obtain ⟨_, hw2⟩ := feval_listA_ok hl b' (by simp)
    obtain ⟨N2, r2, hr2, hN2⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw2).choose_spec)
    obtain ⟨_, hw3⟩ := feval_listA_ok hl c' (by simp)
    obtain ⟨N3, r3, hr3, hN3⟩ := halts_stable hO
      (ihc Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw3).choose_spec)
    refine ⟨(max (max (max N0 N1) N2) N3), ?_⟩
    have hS0 := hN0 (max (max (max N0 N1) N2) N3) (by omega)
    clear hN0
    obtain ⟨q0, hq0, hR0⟩ := rm_stable hS0 hr0
    clear hS0 hr0
    have hR1 := hN1 (max (max (max N0 N1) N2) N3) (by omega)
    clear hN1
    have hR2 := hN2 (max (max (max N0 N1) N2) N3) (by omega)
    clear hN2
    have hR3 := hN3 (max (max (max N0 N1) N2) N3) (by omega)
    clear hN3
    simp only [fevalA, hR0, hR1, hR2, hR3]
    cases q0 <;> cases r1 <;> cases r2 <;> cases r3 <;> noOOF)
  case fpCast e s e2 s2 g tps r r' a a' hg hes hr ha ihr iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    all_goals simp only [peelK, peel, fevalA] at hv
    all_goals split at hv
    all_goals try (cases hv; done)
    all_goals (
    have hl := ‹feval_listA _ _ _ _ _ _ _ = .Ok _›
    obtain ⟨_, hw0⟩ := feval_listA_ok hl r' (by simp)
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (ihr Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ := feval_listA_ok hl a' (by simp)
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hS0 := hN0 (max N0 N1) (by omega)
    clear hN0
    obtain ⟨q0, hq0, hR0⟩ := rm_stable hS0 hr0
    clear hS0 hr0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [fevalA, hR0, hR1]
    cases q0 <;> cases r1 <;> noOOF)
  case fpOfBv sg w e s g tps r r' a a' hg hes hr ha ihr iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    all_goals simp only [peelK, peel, fevalA] at hv
    all_goals split at hv
    all_goals try (cases hv; done)
    all_goals (
    have hl := ‹feval_listA _ _ _ _ _ _ _ = .Ok _›
    obtain ⟨_, hw0⟩ := feval_listA_ok hl r' (by simp)
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (ihr Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ := feval_listA_ok hl a' (by simp)
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hS0 := hN0 (max N0 N1) (by omega)
    clear hN0
    obtain ⟨q0, hq0, hR0⟩ := rm_stable hS0 hr0
    clear hS0 hr0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [fevalA, hR0, hR1]
    cases q0 <;> cases r1 <;> noOOF)
  case fpOfReal e s g tps r r' a a' hg hes hr ha ihr iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    all_goals simp only [peelK, peel, fevalA] at hv
    all_goals split at hv
    all_goals try (cases hv; done)
    all_goals (
    have hl := ‹feval_listA _ _ _ _ _ _ _ = .Ok _›
    obtain ⟨_, hw0⟩ := feval_listA_ok hl r' (by simp)
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (ihr Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ := feval_listA_ok hl a' (by simp)
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hS0 := hN0 (max N0 N1) (by omega)
    clear hN0
    obtain ⟨q0, hq0, hR0⟩ := rm_stable hS0 hr0
    clear hS0 hr0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [fevalA, hR0, hR1]
    cases q0 <;> cases r1 <;> noOOF)
  case fpFromBits sg e s g tps a a' hg hes ha iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    all_goals simp only [peelK, peel, fevalA] at hv
    all_goals split at hv
    all_goals try (cases hv; done)
    all_goals (
    have hl := ‹feval_listA _ _ _ _ _ _ _ = .Ok _›
    obtain ⟨_, hw0⟩ := feval_listA_ok hl a' (by simp)
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    refine ⟨N0, ?_⟩
    have hR0 := hN0 N0 (by omega)
    clear hN0
    simp only [fevalA, hR0]
    cases r0 <;> noOOF)
  case fpToReal e s g tps a a' hg ha iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    all_goals simp only [peelK, peel, fevalA] at hv
    all_goals split at hv
    all_goals try (cases hv; done)
    all_goals (
    have hl := ‹feval_listA _ _ _ _ _ _ _ = .Ok _›
    obtain ⟨_, hw0⟩ := feval_listA_ok hl a' (by simp)
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    refine ⟨N0, ?_⟩
    have hR0 := hN0 N0 (by omega)
    clear hN0
    simp only [fevalA, hR0]
    cases r0 <;> noOOF)
  case fpToBvU w e s g tps r r' a a' hg hes hr ha ihr iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    all_goals simp only [peelK, peel, fevalA] at hv
    all_goals split at hv
    all_goals try (cases hv; done)
    all_goals (
    have hl := ‹feval_listA _ _ _ _ _ _ _ = .Ok _›
    obtain ⟨_, hw0⟩ := feval_listA_ok hl r' (by simp)
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (ihr Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ := feval_listA_ok hl a' (by simp)
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hS0 := hN0 (max N0 N1) (by omega)
    clear hN0
    obtain ⟨q0, hq0, hR0⟩ := rm_stable hS0 hr0
    clear hS0 hr0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [fevalA, hR0, hR1]
    cases q0 <;> cases r1 <;> noOOF)
  case fpToBvS w e s g tps r r' a a' hg hes hr ha ihr iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    all_goals simp only [peelK, peel, fevalA] at hv
    all_goals split at hv
    all_goals try (cases hv; done)
    all_goals (
    have hl := ‹feval_listA _ _ _ _ _ _ _ = .Ok _›
    obtain ⟨_, hw0⟩ := feval_listA_ok hl r' (by simp)
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (ihr Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ := feval_listA_ok hl a' (by simp)
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hS0 := hN0 (max N0 N1) (by omega)
    clear hN0
    obtain ⟨q0, hq0, hR0⟩ := rm_stable hS0 hr0
    clear hS0 hr0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [fevalA, hR0, hR1]
    cases q0 <;> cases r1 <;> noOOF)
  case fpToBvEnc w e s sg r a a' e' k0 hes ha h hrl iha ih =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    obtain ⟨N, hN⟩ := ih Bf env env' hΓ hTy fuel hfn v' hv
    obtain ⟨m0, rfl⟩ := hrl hSP
    have hA : Halts O Ps env a := by
      refine ⟨N, fun hc => hN ?_⟩
      simp only [fpToBvEnc, fevalA, feval_boolA, hc]
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO hA
    refine ⟨N0, ?_⟩
    have hR0 := hN0 N0 (by omega)
    clear hN0
    have hM : feval_rmA (asmC noGraph O Ps) noGraph O Ps N0 env (rmExpr m0) = .Ok m0 := by
      cases m0 <;> simp [rmExpr, feval_rmA, fevalA]
    simp only [fevalA, hM, hR0]
    cases r0 <;> noOOF
  case member a a' t t' e hok ha ht iha iht =>
    sorry
  case memberM a a' t t' e hok ha ht iha iht =>
    sorry
  case setUnion a a' b b' e hok ha hb iha ihb =>
    sorry
  case setInter a a' b b' e hok ha hb iha ihb =>
    sorry
  case setDiff a a' b b' e hok ha hb iha ihb =>
    sorry
  case setUnionM a a' b b' e hok ha hb iha ihb =>
    sorry
  case setInterM a a' b b' e hok ha hb iha ihb =>
    sorry
  case setDiffM a a' b b' e hok ha hb iha ihb =>
    sorry
  case subsetM a a' b b' e hok ha hb iha ihb =>
    sorry
  case foldSet t t' es es1' es' e T0 hok hf hT0 hTo h hf' h1 h2 hnp ih =>
    sorry
  case setLet t b' es es' e ef xs ks k0 hok hs hef hx hl hlk hfr ha hb ihe iha ihb =>
    sorry
  case eqSetM a a' b b' e hok ha hb iha ihb =>
    sorry
  case addEmpty a a' T T' e hok hT ha iha =>
    sorry
  case setAdd t t' a a' e hok ht ha iht iha =>
    sorry
  case setAddM t t' a a' e hok ht ha iht iha =>
    sorry
  case finiteSet es es' T T' e hok hT h ih =>
    sorry
  case mapApply m m' x x' kk w hok hm hx ihm ihx =>
    sorry
  case mapUpdated m m' x x' y y' kk w hok hm hx hy ihm ihx ihy =>
    sorry
  case mapMerge t t' a a' b b' kk w g tps hg hkk hwk ht ha hb iht iha ihb =>
    sorry
  case mapApplyM m m' x x' kk w hok hm hx ihm ihx =>
    sorry
  case mapUpdatedM m m' x x' y y' kk w hok hm hx hy ihm ihx ihy =>
    sorry
  case mapMergeM t t' a a' b b' kk w g tps hg hkk hwk ht ha hb iht iha ihb =>
    sorry
  case constMap d d' K V kk w g tps hg hK hV hd ihd =>
    sorry
  case finiteMapCons ps d x y m' x' y' K V kk w hok hm hx hy hdt ihm ihx ihy =>
    sorry
  case finiteMapLet ps d b' K V kk kf ws z es' ks k0 hok hkf hx hl hlk hw hfr ha hb ihk iha ihb =>
    sorry
  case adtInvLet c c' p fields B I J n0 ks k0 tps tps' es es' xs hc hv0 hx hl hlk hfr hI hi ha hk0
      hp ihi iha =>
    sorry
  case unintRefLet f c g r r' xs ys ks k0 tps' tpc es es' pred p' m hu hg hr ha hy hl hfr hp iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    obtain ⟨gg, hgg⟩ := H.appG g ks k0 hg
    obtain ⟨gc, hgc⟩ := H.unintG f c g hu
    cases env' with
    | Env tys' l' =>
    simp only [List.nodup_cons] at hy
    simp only [peelK] at hv
    rw [peel_lets (by simp only [peel])] at hv
    cases hes : feval_listA (asmC G O P) G O P fuel (.Env tys' l') es' with
    | Stuck => rw [lets_stuck hfr hl hes] at hv; cases hv
    | OutOfFuel => rw [lets_oof hfr hl hes] at hv; cases hv
    | Ok ws =>
    rw [lets_ok hfr hl hes] at hv
    have hln := list_length hes
    have hlk := letEnv_lookups (l := l') (vs := ws) hy.2 (by omega)
    simp only [fevalA, feval_listA,
      vars_eval (A := asmC G O P) (G := G) (O := O) (P := P) (n := fuel) (tys := tys') hlk] at hv
    by_cases hfu : fuel ≤ 0
    · rw [fcallA, dite_eq_left_of_eq_true (eq_true hfu)] at hv
      simp at hv
    have ec : ∀ tenv, fcallA (asmC G O P) G O P fuel c tpc tenv [] = gc [] := by
      intro tenv; rw [fcallA, dite_eq_right_of_eq_false (eq_false hfu), hgc]
    have eg : ∀ tenv vs, fcallA (asmC G O P) G O P fuel g tps' tenv vs = gg vs := by
      intro tenv vs; rw [fcallA, dite_eq_right_of_eq_false (eq_false hfu), hgg]
    simp only [ec, eg] at hv
    split at hv
    · next q hq =>
      split at hq
      · next wl hwl =>
        split at hwl
        · next w0 hw0 =>
          cases hwl
          have hT : feval G O P fuel (.Env tys' l') (.Tuple es') = .Ok (.TupleV ws) := by
            simp only [fevalA, hes]
          obtain ⟨Na, hsa | ⟨vs, hvs, hHas, hvrs⟩⟩ := args_back H ha hΓ hTy
            (iha Bf env _ hΓ hTy fuel hfn _ hT) hes
          · exact ⟨Na, by simp [fevalA, hsa Na (Int.le_refl _)]⟩
          obtain ⟨n, hn⟩ := H.unint f c g hu gc w0 hgc hw0 ks k0 vs ws hg hHas hvrs gg q hgg hq
          refine ⟨max Na n, ?_⟩
          rw [feval_unint hO (hvs (max Na n) (by omega)), ← unintEval_at]
          exact unintAt_ne (n := n) (M := max Na n) hO (by omega)
            (by rw [unintEval_at]; exact hn)
        · cases hwl
        · cases hwl
      · cases hq
      · cases hq
    · cases hv
    · cases hv

/-- Where a lowered expression has a value, the expression of the input has one, under partial
functions: it halts (`lowers_halts`), and doesn't get stuck, where the lowered one would
(`BackHyps.stuck`). Its value relates to the lowered one by `lowers_eval`. -/
theorem lowers_back (H : BackHyps G O Ps P S C Cd CT) {Θ : List (Id × Ty)}
    {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK} (h : Lowers (S.at Θ) Γ e e' k)
    {B : Int} {env env' : Env} (hΓ : EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT)
    (hTy : TyOk O Θ env) {m : Int} {v' : Value} (hv : feval G O P m env' e' = .Ok v') :
    ∃ n v, feval noGraph O Ps n env e = .Ok v := by
  obtain ⟨w, hw⟩ := peel_ok e' hv
  obtain ⟨N, r, hr, hN⟩ := halts_stable H.hO
    (lowers_halts H m.toNat h B env env' hΓ hTy m (Int.self_le_toNat m) w hw)
  cases r with
  | Ok v => exact ⟨N, v, hN N (Int.le_refl _)⟩
  | OutOfFuel => exact absurd rfl hr
  | Stuck =>
    obtain ⟨m0, hm0⟩ := H.stuck h B env env' hΓ hTy N (hN N (Int.le_refl _))
    have h1 := hm0 (max m m0) (by omega)
    have h2 := (Inox.FMono.feval_mono_all (A := asmC G O P) (G := G) (P := P) H.hO
      (show m ≤ max m m0 by omega) (peelK k e') env').ok hw
    rw [h1] at h2
    cases h2

end Back

end Inox.Lowered
