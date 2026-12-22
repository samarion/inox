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

/-! ### Comparisons of the input that run out of fuel

Where the input's comparison of values of the kinds whose equality the lowering keeps runs out of
fuel, so does the comparison of their lowerings: the counterpart of `eqK_stuck`. -/

section EqOof
variable {O : Oracle} {CT : DCodes}
variable (hO : O.Sound) {Ps P : Program} {T : Id → Option (Id × List Ty × List LK)}
  {Cd : Id → Value → Prop} {E : Id → Bool} {K : Id → Option Id} {C : Codes}
  (hE : ∀ c s tps ks, T c = some (s, tps, ks) → E s = true → ks.all (eqKind E) = true)
  (hs : ∀ s, E s = true → ∀ c, sort_equality Ps c = none)
  (hQ : ∀ {e : EK}, e.ok E = true → EqOn O Ps P (VH T Cd K C e))

include hO in
theorem eqK_prim_oof {k : LK} (hk : ∀ v, Has T Cd k v → IsPrim v = true)
    (hv : ∀ v v', Has T Cd k v → VK K C k v v' CT → v' = v) {fuel : Int} {a a' b b' : Value}
    (ha : Has T Cd k a) (hb : Has T Cd k b) (ra : VK K C k a a' CT) (rb : VK K C k b b' CT)
    (h : O.value_eq Ps fuel a b = .OutOfFuel) : O.value_eq P fuel a' b' = .OutOfFuel := by
  rw [hv _ _ ha ra, hv _ _ hb rb, ← value_eq_prims hO (hk _ ha) (hk _ hb)]
  exact h

include hQ in
theorem eqK_ek_oof {e : EK} (hok : e.ok E = true) {fuel : Int} {a a' b b' : Value}
    (ha : Has T Cd e.lk a) (hb : Has T Cd e.lk b) (ra : VK K C e.lk a a' CT)
    (rb : VK K C e.lk b b' CT) (h : O.value_eq Ps fuel a b = .OutOfFuel) :
    O.value_eq P fuel a' b' = .OutOfFuel := by
  obtain ⟨q, q1, -⟩ := hQ hok (fuel := fuel) (lk_vh ha ra) (lk_vh hb rb)
  rw [h] at q1; cases q1

include hO hE hs hQ in
theorem eqK_mmap_oof {kk w : EK} (hk : kk.ok E = true ∧ w.ok E = true) {fuel : Int}
    {a a' b b' : Value} (ha : Has T Cd (.mmap kk w) a) (hb : Has T Cd (.mmap kk w) b)
    (ra : VK K C (.mmap kk w) a a' CT) (rb : VK K C (.mmap kk w) b b' CT)
    (h : O.value_eq Ps fuel a b = .OutOfFuel) : O.value_eq P fuel a' b' = .OutOfFuel := by
  cases ha with
  | mmap hxk hxw hxd =>
  cases hb with
  | mmap hyk hyw hyd =>
  cases a' <;> try (simp only [VK] at ra; done)
  cases b' <;> try (simp only [VK] at rb; done)
  simp only [VK] at ra rb
  obtain ⟨rd, zs, hzs, hzst, rz, -⟩ := ra
  obtain ⟨re, ws, hws, hwst, rw', -⟩ := rb
  obtain ⟨q, q1, -⟩ := mapeq_mmap hO hE hs hk.1 hk.2 (hQ hk.1) (hQ hk.2) (fuel := fuel)
    (A' := .IntegerType) (B' := .IntegerType) (A2' := .IntegerType) (B2' := .IntegerType)
    (fun a b hm => ⟨hxk a b hm, hxw a b hm⟩) (fun a b hm => ⟨hyk a b hm, hyw a b hm⟩)
    hxd hyd hzs hzst hws hwst rz rw' rd re
  rw [h] at q1; cases q1

include hO hE hs hQ in
mutual
/-- Where the input's comparison of values of the kinds whose equality the lowering keeps runs
out of fuel, so does the comparison of their lowerings. -/
theorem eqK_oof : ∀ (k : LK), eqLK E k = true → ∀ {fuel : Int} {a a' b b' : Value},
    Has T Cd k a → Has T Cd k b → VK K C k a a' CT → VK K C k b b' CT →
      O.value_eq Ps fuel a b = .OutOfFuel → O.value_eq P fuel a' b' = .OutOfFuel
  | .int, _, _, _, _, _, _, ha, hb, ra, rb, h => eqK_ek_oof hQ (e := .prim .int) rfl ha hb ra rb h
  | .bool, _, _, _, _, _, _, ha, hb, ra, rb, h => eqK_ek_oof hQ (e := .prim .bool) rfl ha hb ra rb h
  | .real, _, _, _, _, _, _, ha, hb, ra, rb, h => eqK_ek_oof hQ (e := .prim .real) rfl ha hb ra rb h
  | .bv _ _, _, _, _, _, _, _, ha, hb, ra, rb, h =>
    eqK_ek_oof hQ (e := .prim (.bv _ _)) rfl ha hb ra rb h
  | .wrap _, _, _, _, _, _, _, ha, hb, ra, rb, h => eqK_ek_oof hQ (e := .wrap _) rfl ha hb ra rb h
  | .data s, hk, _, _, _, _, _, ha, hb, ra, rb, h => eqK_ek_oof hQ (e := .data s) hk ha hb ra rb h
  | .mset e, hk, _, _, _, _, _, ha, hb, ra, rb, h => eqK_ek_oof hQ (e := .set e) hk ha hb ra rb h
  | .set e, hk, _, _, _, _, _, ha, hb, ra, rb, h => by
    have hsub : Sub (.set e) (EK.lk (.set e)) = true := by simp [Sub, EK.lk]
    exact eqK_ek_oof hQ (e := .set e) hk (has_sub hsub ha) (has_sub hsub hb) (vk_sub hsub ra)
      (vk_sub hsub rb) h
  | .mmap kk w, hk, _, _, _, _, _, ha, hb, ra, rb, h =>
    eqK_mmap_oof hO hE hs hQ (by simpa [eqLK] using hk) ha hb ra rb h
  | .map kk w, hk, _, _, _, _, _, ha, hb, ra, rb, h => by
    have hsub : Sub (.map kk w) (.mmap kk w) = true := by simp [Sub]
    exact eqK_mmap_oof hO hE hs hQ (by simpa [eqLK] using hk) (has_sub hsub ha) (has_sub hsub hb)
      (vk_sub hsub ra) (vk_sub hsub rb) h
  | .tuple ks, hk, _, a, a', b, b', ha, hb, ra, rb, h => by
    cases a <;> cases a' <;> simp only [VK] at ra
    cases b <;> cases b' <;> simp only [VK] at rb
    rw [hO.value_eq] at h ⊢
    exact eqKs_oof ks (by simpa [eqLK] using hk) ha hb ra rb h
  | .prim, _, _, _, _, _, _, ha, hb, ra, rb, h =>
    eqK_prim_oof hO (fun v h => by cases h; assumption)
      (fun v v' h r => vr_has (by simpa [VK] using r) h (.inr rfl)) ha hb ra rb h
  | .str, _, _, _, _, _, _, ha, hb, ra, rb, h =>
    eqK_prim_oof hO (fun v h => by cases h; rfl)
      (fun v v' h r => by cases h; exact vr_prim (by simpa [VK] using r) rfl) ha hb ra rb h
  | .char, _, _, _, _, _, _, _, _, ra, rb, h | .sbv _, _, _, _, _, _, _, _, _, ra, rb, h
  | .fp _ _, _, _, _, _, _, _, _, _, ra, rb, h | .rm, _, _, _, _, _, _, _, _, ra, rb, h => by
    obtain ⟨x, rfl, rfl⟩ := ra
    obtain ⟨y, rfl, rfl⟩ := rb
    rw [hO.value_eq] at h
    simp at h
  | .unit, _, _, _, _, _, _, _, _, ra, rb, h => by
    obtain ⟨rfl, rfl⟩ := ra
    obtain ⟨rfl, rfl⟩ := rb
    rw [hO.value_eq] at h
    simp at h
  | .any, hk, _, _, _, _, _, _, _, _, _, _ | .code _, hk, _, _, _, _, _, _, _, _, _, _
  | .fn _ _, hk, _, _, _, _, _, _, _, _, _, _ => by simp [eqLK] at hk

theorem eqKs_oof : ∀ (ks : List LK), eqLKs E ks = true →
    ∀ {fuel : Int} {vs vs' ws ws' : List Value},
    Has T Cd (.tuple ks) (.TupleV vs) → Has T Cd (.tuple ks) (.TupleV ws) →
    VKs K C ks vs vs' CT → VKs K C ks ws ws' CT → O.values_eq Ps fuel vs ws = .OutOfFuel →
      O.values_eq P fuel vs' ws' = .OutOfFuel
  | [], _, _, _, _, _, _, hv, hw, _, _, h => by
    cases hv; cases hw
    rw [hO.values_eq] at h; cases h
  | k :: ks, hk, fuel, _, vs', _, ws', hv, hw, rv, rw, h => by
    simp only [eqLKs, Bool.and_eq_true] at hk
    cases hv with
    | tupleCons hv1 hvr =>
    cases hw with
    | tupleCons hw1 hwr =>
    cases vs' <;> simp only [VKs] at rv
    cases ws' <;> simp only [VKs] at rw
    rw [hO.values_eq] at h ⊢
    simp only [] at h ⊢
    split at h
    · next b hb =>
      rw [eqK_of hO hE hs hQ k hk.1 hv1 hw1 rv.1 rw.1 hb]
      cases b
      · simp at h
      · simp only [dite_true] at h ⊢
        exact eqKs_oof ks hk.2 hvr hwr rv.2 rw.2 h
    · cases h
    · next hb =>
      rw [eqK_oof k hk.1 hv1 hw1 rv.1 rw.1 hb]
end

end EqOof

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

/-- That an operand of a lowered expression that has a value has one, from what the inversion of
its evaluation gives. -/
macro "lowok" : tactic => `(tactic| first
  | exact ⟨_, ‹fevalA _ _ _ _ _ _ _ = .Ok _›⟩
  | exact ok_of_bool ‹feval_boolA _ _ _ _ _ _ _ = .Ok _›
  | exact ok_of_int ‹feval_intA _ _ _ _ _ _ _ = .Ok _›
  | exact ok_of_string ‹feval_stringA _ _ _ _ _ _ _ = .Ok _›
  | exact ok_of_set ‹feval_setA _ _ _ _ _ _ _ = .Ok _›
  | exact ok_of_bag ‹feval_bagA _ _ _ _ _ _ _ = .Ok _›
  | exact ok_of_rm ‹feval_rmA _ _ _ _ _ _ _ = .Ok _›)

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

/-! ### The operations on datatypes and collections -/

@[simp] theorem nth_ne : ∀ (vs : List Value) (i : Int), nth vs i ≠ .OutOfFuel
  | [], _ => by simp [nth]
  | _ :: vs, i => by
    rw [nth]; split
    · simp
    · exact nth_ne vs _

@[simp] theorem select_field_ne : ∀ (fs : List Param) (vs : List Value) (f : Id),
    select_field fs vs f ≠ .OutOfFuel
  | [], _, _ => by simp [select_field]
  | .Param _ _ :: _, [], _ => by simp [select_field]
  | .Param _ _ :: fs, _ :: vs, f => by
    rw [select_field]; split
    · simp
    · exact select_field_ne fs vs f

@[simp] theorem lookup_ctor_ne : ∀ (cs : List Constructor) (c : Id),
    lookup_ctor cs c ≠ .OutOfFuel
  | [], _ => by simp [lookup_ctor]
  | .Constructor _ _ _ :: cs, c => by
    simp only [lookup_ctor]; split
    · simp
    · exact lookup_ctor_ne cs c

/-- A comparison of a primitive value doesn't run out of fuel. -/
theorem value_eq_prim_ne (hO : O.Sound) {Q : Program} {fuel : Int} {a : Value}
    (hp : IsPrim a = true) (b : Value) : O.value_eq Q fuel a b ≠ .OutOfFuel := by
  rw [hO.value_eq]; cases a <;> simp [IsPrim] at hp <;> cases b <;> simp

/-- A lowered expression has one value at all fuels. -/
theorem ok_unique_mono (hO : O.Sound) {G : Graph} {Q : Program} {env : Env} {e : Expr}
    {f1 f2 : Int} {u v : Value} (h1 : feval G O Q f1 env e = .Ok u)
    (h2 : ∀ f, f2 ≤ f → feval G O Q f env e = .Ok v) : u = v := by
  have := (Inox.FMono.feval_mono_all (A := asmC G O Q) (G := G) (P := Q) hO
    (show f1 ≤ max f1 f2 by omega) e env).ok h1
  rw [h2 _ (by omega)] at this
  cases this; rfl

/-- The lowered equality that has a value evaluates its operands to values that compare. -/
theorem equals_inv {A : Asm} {G : Graph} {O : Oracle} {Q : Program} {fuel : Int} {env : Env}
    {a b : Expr} {v : Value} (h : fevalA A G O Q fuel env (.Equals a b) = .Ok v) :
    ∃ u w r, fevalA A G O Q fuel env a = .Ok u ∧ fevalA A G O Q fuel env b = .Ok w ∧
      O.value_eq Q fuel u w = .Ok r := by
  rw [fevalA] at h
  repeat' (split at h <;> try cases h)
  exact ⟨_, _, _, ‹_›, ‹_›, ‹_›⟩

/-- The input compares values that are related to lowered ones that compare without running out
of fuel, where the comparison of the lowered ones runs out of fuel where the input's does. -/
theorem value_eq_back (hO : O.Sound) {Q : Program} (hne : ∀ c, sort_equality P c = none)
    {fuel F : Int} {a b a' b' : Value} {r : Bool} (hl : O.value_eq P fuel a' b' = .Ok r)
    (h : O.value_eq Q F a b = .OutOfFuel → O.value_eq P F a' b' = .OutOfFuel) :
    O.value_eq Q F a b ≠ .OutOfFuel := fun hq => by
  have := h hq
  rw [Inox.Bridge.value_eq_fuel hO hne F fuel, hl] at this
  cases this

/-- The values of the kinds of `EK` compare without getting stuck or running out of fuel. -/
theorem backDom (H : BackHyps G O Ps P S C Cd CT) {e : EK} (hok : e.ok S.eqSorts = true)
    {fuel : Int} {a b : Value} (ha : ∃ a', VH S.kinds Cd S.ctors C e a a')
    (hb : ∃ b', VH S.kinds Cd S.ctors C e b b') : ∃ r, O.value_eq Ps fuel a b = .Ok r := by
  obtain ⟨_, ra⟩ := ha
  obtain ⟨_, rb⟩ := hb
  obtain ⟨r, e1, _⟩ := vh_eq H.hO H.hC.ctorInj H.hC.eqKinds H.hC.eqSrc H.hC.noEq hok
    (fuel := fuel) ra rb
  exact ⟨r, e1⟩

/-- A result that isn't out of fuel, through the match of a result. -/
theorem match_ne {α β : Type} {r : Result α} {f : α → Result β} (hf : ∀ a, f a ≠ .OutOfFuel)
    (h : r ≠ .OutOfFuel) :
    (match r with | .Ok a => f a | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel) ≠ .OutOfFuel := by
  cases r <;> simp_all

/-- The elements of a list that has values have values. -/
theorem list_mem_ok {A : Asm} {G : Graph} {O : Oracle} {Q : Program} {fuel : Int} {env : Env} :
    ∀ {es : List Expr} {vs : List Value}, feval_listA A G O Q fuel env es = .Ok vs →
      ∀ x ∈ es, ∃ w, fevalA A G O Q fuel env x = .Ok w
  | [], _, _, x, hx => by simp at hx
  | e :: es, vs, h, x, hx => by
    simp only [feval_listA] at h
    split at h
    · next v hv =>
      split at h
      · next ws hws =>
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨v, hv⟩
        · exact list_mem_ok hws x hx
      all_goals cases h
    all_goals cases h

/-- The arguments of a call that has a value have values. -/
theorem invoke_args_ok {A : Asm} {G : Graph} {O : Oracle} {Q : Program} {fuel : Int} {env : Env}
    {f : Id} {tps : List Ty} {args : List Expr} {v : Value}
    (h : fevalA A G O Q fuel env (.FunctionInvocation f tps args) = .Ok v) :
    ∃ vs, feval_listA A G O Q fuel env args = .Ok vs := by
  rw [fevalA] at h
  split at h
  · exact ⟨_, ‹_›⟩
  all_goals cases h

/-- The rest of a list that has values has values. -/
theorem list_tail_ok {A : Asm} {G : Graph} {O : Oracle} {Q : Program} {fuel : Int} {env : Env}
    {e : Expr} {es : List Expr} {vs : List Value}
    (h : feval_listA A G O Q fuel env (e :: es) = .Ok vs) :
    ∃ ws, feval_listA A G O Q fuel env es = .Ok ws := by
  simp only [feval_listA] at h
  split at h
  · split at h
    · exact ⟨_, ‹_›⟩
    all_goals cases h
  all_goals cases h

/-- A tuple of operands that halt halts. -/
theorem tuple_halts (hO : O.Sound) {env : Env} :
    ∀ {es : List Expr}, (∀ a ∈ es, Halts O Ps env a) → Halts O Ps env (.Tuple es)
  | [], _ => ⟨0, by simp [fevalA, feval_listA]⟩
  | a :: es, h => by
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO (h a (.head _))
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO (tuple_halts hO (fun b hb => h b (.tail _ hb)))
    refine ⟨max N0 N1, ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    have hR1 := hN1 (max N0 N1) (by omega)
    simp only [fevalA, feval_listA, hR0]
    cases r0 with
    | OutOfFuel => exact absurd rfl hr0
    | Stuck => simp
    | Ok v =>
      cases hl : feval_listA (asmC noGraph O Ps) noGraph O Ps (max N0 N1) env es with
      | OutOfFuel => simp only [fevalA, hl] at hR1; exact absurd hR1.symm hr1
      | _ => simp

/-- A lowered map update that has a value evaluates its operands to values. -/
theorem updated_inv {A : Asm} {G : Graph} {O : Oracle} {Q : Program} {fuel : Int} {env : Env}
    {m x y : Expr} {v : Value} (h : fevalA A G O Q fuel env (.MapUpdated m x y) = .Ok v) :
    ∃ mv xv yv, fevalA A G O Q fuel env m = .Ok mv ∧ fevalA A G O Q fuel env x = .Ok xv ∧
      fevalA A G O Q fuel env y = .Ok yv := by
  rw [fevalA] at h
  repeat' (split at h <;> try cases h)
  exact ⟨_, _, _, ‹_›, ‹_›, ‹_›⟩

/-- A lowered assumption that has a value evaluates its proposition and its body to values. -/
theorem assume_inv {A : Asm} {G : Graph} {O : Oracle} {Q : Program} {fuel : Int} {env : Env}
    {p b : Expr} {v : Value} (h : fevalA A G O Q fuel env (.Assume p b) = .Ok v) :
    (∃ w, fevalA A G O Q fuel env p = .Ok w) ∧ fevalA A G O Q fuel env b = .Ok v := by
  rw [fevalA] at h
  split at h
  · next r hr =>
    split at h
    · exact ⟨ok_of_bool hr, h⟩
    · cases h
  all_goals cases h

/-- The arguments of a construction that has a value have values. -/
theorem adt_args_ok {A : Asm} {G : Graph} {O : Oracle} {Q : Program} {fuel : Int} {env : Env}
    {c : Id} {tps : List Ty} {args : List Expr} {v : Value}
    (h : fevalA A G O Q fuel env (.ADT c tps args) = .Ok v) :
    ∃ vs, feval_listA A G O Q fuel env args = .Ok vs := by
  rw [fevalA] at h
  split at h
  · exact ⟨_, ‹_›⟩
  all_goals cases h

/-- The entries of a finite map with one more pair are those of the map, and then the pair. -/
theorem map_entries_append_eq {A : Asm} {G : Graph} {O : Oracle} {Q : Program} {fuel : Int}
    {env : Env} : ∀ {ps : List ExprPair} {x y : Expr} {acc : List MapEntry},
      feval_map_entriesA A G O Q fuel env acc (ps ++ [.ExprPair x y]) =
        (match feval_map_entriesA A G O Q fuel env acc ps with
         | .Ok xs => feval_map_entriesA A G O Q fuel env xs [.ExprPair x y]
         | .Stuck => .Stuck
         | .OutOfFuel => .OutOfFuel)
  | [], x, y, acc => by simp only [List.nil_append, feval_map_entriesA]
  | .ExprPair a b :: ps, x, y, acc => by
    simp only [List.cons_append, feval_map_entriesA]
    cases fevalA A G O Q fuel env a <;> simp only []
    cases fevalA A G O Q fuel env b <;> simp only []
    rename_i av bv
    cases map_put O Q fuel acc av bv <;> simp only []
    rw [map_entries_append_eq]
    simp only [feval_map_entriesA]

/-- The default of a finite map that is total under partial functions has a value. -/
theorem defTotal_ok (H : BackHyps G O Ps P S C Cd CT) {Θ : List (Id × Ty)}
    {Γ : Id → Option (Expr × LK)} {d : Expr} {B : Int} {env env' : Env}
    (hΓ : EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT)
    (hdt : (S.at Θ).isPartial = true → DefTotal (S.at Θ) Γ d) (fuel : Int) :
    ∃ dv, fevalA (asmC noGraph O Ps) noGraph O Ps fuel env d = .Ok dv := by
  rcases hdt (by simpa [LSig.at] using H.hSP) with ht | ⟨c, tps, rfl, hc, hni⟩
  · obtain ⟨dv, h, -⟩ := total_ok (A := asmC noGraph O Ps) (G := noGraph) (O := O) (P := Ps)
      (envOk_all hΓ).has ht fuel
    exact ⟨dv, h⟩
  · obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hc
    obtain ⟨fs, hcf⟩ := H.hC.noInv H.hSP c c' hc' hni
    exact ⟨.ADTV c (erase_all (O.resolve_all (env_types env) tps)) [],
      by simp only [fevalA, feval_listA, construct_of hcf (Am := asmC noGraph O Ps)]⟩

section Oof
variable {A : Asm} {G : Graph} {O : Oracle} {Q : Program} {fuel : Int} {D : Value → Prop}

theorem list_append_oof {env : Env} {e : Expr} : ∀ {es : List Expr},
    feval_listA A G O Q fuel env es = .OutOfFuel →
    feval_listA A G O Q fuel env (es ++ [e]) = .OutOfFuel
  | [], h => by simp [feval_listA] at h
  | e1 :: es, h => by
    simp only [feval_listA] at h
    simp only [List.cons_append, feval_listA]
    split at h
    · next v1 hv1 =>
      split at h
      · cases h
      · cases h
      · next hs => simp [list_append_oof hs]
    · cases h
    · simp

theorem list_snoc_oof {env : Env} {e : Expr} : ∀ {es : List Expr} {vs : List Value},
    feval_listA A G O Q fuel env es = .Ok vs → fevalA A G O Q fuel env e = .OutOfFuel →
    feval_listA A G O Q fuel env (es ++ [e]) = .OutOfFuel
  | [], vs, h, he => by simp only [List.nil_append, feval_listA, he]
  | e1 :: es, vs, h, he => by
    simp only [feval_listA] at h
    split at h
    · next v1 hv1 =>
      split at h
      · next vs1 hvs1 => simp only [List.cons_append, feval_listA, hv1, list_snoc_oof hvs1 he]
      all_goals cases h
    all_goals cases h

/-- A set of elements that runs out of fuel evaluates its elements out of fuel, where the
insertions of the values of its elements don't run out of fuel. -/
theorem set_oof_list
    (hins : ∀ xs v, (∀ x ∈ xs, D x) → D v →
      ∃ ys, set_insert O Q fuel xs v = .Ok ys ∧ ∀ y ∈ ys, D y) {env : Env} :
    ∀ {t : Expr} {es : List Expr}, setArgs t = some es →
      (∀ x ∈ es, ∀ v, fevalA A G O Q fuel env x = .Ok v → D v) →
      fevalA A G O Q fuel env t = .OutOfFuel → feval_listA A G O Q fuel env es = .OutOfFuel
  | .FiniteSet es0 T, es, hs, hd, h => by
    simp only [setArgs, Option.some.injEq] at hs
    subst hs
    simp only [fevalA] at h
    split at h
    · next vs hvs =>
      obtain ⟨ys, hys, -⟩ := insert_all_D hins (xs := []) (vs := vs) (by simp)
        (fun v hv => by
          obtain ⟨x, hx, hxv⟩ := list_ok_mem hvs v hv
          exact hd x hx v hxv)
      rw [hys] at h
      cases h
    · cases h
    · next hst => exact hst
  | .SetAdd t a, es, hs, hd, h => by
    simp only [setArgs, Option.map_eq_some_iff] at hs
    obtain ⟨es1, hs1, rfl⟩ := hs
    have hd1 : ∀ x ∈ es1, ∀ v, fevalA A G O Q fuel env x = .Ok v → D v :=
      fun x hx v hv => hd x (by simp [hx]) v hv
    simp only [fevalA] at h
    split at h
    · next sv hsv =>
      obtain ⟨ht, -⟩ := setA_ok' hsv
      obtain ⟨B, xs, rfl, hxs⟩ := set_ok_D hins hs1 hd1 ht
      obtain ⟨vs1, hvs1⟩ := set_ok_list hs1 ht
      split at h
      · next va hva =>
        obtain ⟨ys, hys, -⟩ := hins xs va hxs (hd a (by simp) va hva)
        simp only [set_elems, hys] at h
        cases h
      · cases h
      · next hst => exact list_snoc_oof hvs1 hst
    · cases h
    · next hst =>
      simp only [feval_setA] at hst
      split at hst
      · next w hw =>
        obtain ⟨B, xs, rfl, -⟩ := set_ok_D hins hs1 hd1 hw
        simp at hst
      · cases hst
      · next hw => exact list_append_oof (set_oof_list hins hs1 hd1 hw)
  | .Variable _, _, hs, _, _ => by simp [setArgs] at hs

theorem entries_oof_list {env : Env}
    (hput : ∀ acc k v, (∀ a b, MapEntry.MapEntry a b ∈ acc → D a) → D k →
      ∃ ys, map_put O Q fuel acc k v = .Ok ys ∧ ∀ a b, MapEntry.MapEntry a b ∈ ys → D a) :
    ∀ {ps : List ExprPair} {acc : List MapEntry},
      (∀ x y, ExprPair.ExprPair x y ∈ ps → ∀ v, fevalA A G O Q fuel env x = .Ok v → D v) →
      (∀ a b, MapEntry.MapEntry a b ∈ acc → D a) →
      feval_map_entriesA A G O Q fuel env acc ps = .OutOfFuel →
      feval_listA A G O Q fuel env (pairArgs ps) = .OutOfFuel
  | [], _, _, _, h => by simp [feval_map_entriesA] at h
  | .ExprPair x y :: ps, acc, hk, hacc, h => by
    rw [feval_map_entriesA] at h
    simp only [pairArgs, feval_listA]
    split at h
    · next a ha =>
      split at h
      · next b hb =>
        obtain ⟨ys, hys, hD⟩ := hput acc a b hacc (hk x y (by simp) a ha)
        rw [hys] at h
        simp [entries_oof_list hput (fun x' y' hm => hk x' y' (List.mem_cons_of_mem _ hm)) hD h]
      · cases h
      · simp
    · cases h
    · simp

/-- A finite map that runs out of fuel evaluates its keys, values and default out of fuel, where
the updates with the values of its keys don't run out of fuel. -/
theorem map_oof_list {env : Env} {ps : List ExprPair} {d : Expr} {K V : Ty}
    (hput : ∀ acc k v, (∀ a b, MapEntry.MapEntry a b ∈ acc → D a) → D k →
      ∃ ys, map_put O Q fuel acc k v = .Ok ys ∧ ∀ a b, MapEntry.MapEntry a b ∈ ys → D a)
    (hk : ∀ x y, ExprPair.ExprPair x y ∈ ps → ∀ v, fevalA A G O Q fuel env x = .Ok v → D v)
    (h : fevalA A G O Q fuel env (.FiniteMap ps d K V) = .OutOfFuel) :
    feval_listA A G O Q fuel env (pairArgs ps ++ [d]) = .OutOfFuel := by
  simp only [fevalA] at h
  split at h
  · next xs hxs =>
    obtain ⟨vs, hvs⟩ := entries_ok_list hxs
    split at h
    · cases h
    · cases h
    · next hd => exact list_snoc_oof hvs hd
  · cases h
  · next hst => exact list_append_oof (entries_oof_list hput hk (by simp) hst)

end Oof

/-- The lowered lets of arguments of which one runs out of fuel run out of fuel. -/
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

/-- The arguments of lowered lets that have a value have values. -/
theorem lets_list_ok {xs : List Id} {es : List Expr} {b : Expr} {k : LK} {fuel : Int} {env : Env}
    {v : Value} (hf : ∀ x ∈ xs, occurs_free_exprs x es = false) (hl : xs.length = es.length)
    (h : feval G O P fuel env (peelK k (lets xs es b)) = .Ok v) :
    ∃ vs, feval_listA (asmC G O P) G O P fuel env es = .Ok vs := by
  rcases es with _ | ⟨e0, es0⟩
  · exact ⟨[], by simp only [feval_listA]⟩
  · obtain ⟨x0, xs0, rfl⟩ := List.exists_cons_of_ne_nil (show xs ≠ [] by
      intro h0; simp [h0] at hl)
    cases env with
    | Env tys l =>
    simp only [peelK, lets, peel] at h
    cases hq : feval_listA (asmC G O P) G O P fuel (.Env tys l) (e0 :: es0) with
    | Ok vs => exact ⟨vs, rfl⟩
    | Stuck =>
      have := lets_stuck (b := b) hf hl hq
      simp only [lets] at this
      rw [this] at h; cases h
    | OutOfFuel =>
      have := lets_oof (b := b) hf hl hq
      simp only [lets] at this
      rw [this] at h; cases h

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
    sorry
  case lamLet ps a b0 b x c k hl hd args hvar hfr ht =>
    sorry
  case minusZeroNeg a a' ha iha =>
    sorry
  case eqMapM a a' b b' kk w hk hw ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel] at hv
    obtain ⟨u0, u1, q0, hw0, hw1, hl⟩ := equals_inv hv
    (
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [fevalA, hR0, hR1]
    cases r0 <;> cases r1 <;> try (first | exact absurd rfl hr0 | exact absurd rfl hr1 | (simp; done))
    rename_i va vb
    simp only []
    obtain ⟨hka, va', ra, Na, -, ea⟩ := (both _ ha).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) va hR0
    obtain ⟨hkb, vb', rb, Nb, -, eb⟩ := (both _ hb).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) vb hR1
    have ua := ok_unique_mono hO hw0 ea
    have ub := ok_unique_mono hO hw1 eb
    subst ua ub
    have hq := value_eq_back (Q := Ps) (F := (max N0 N1)) hO H.hC.noEq hl
      (eqK_oof hO H.hC.eqKinds H.hC.eqSrc (fun h => vh_eq hO H.hC.ctorInj H.hC.eqKinds H.hC.eqSrc
        H.hC.noEq h) (.mmap kk w) (by simp only [eqLK, Bool.and_eq_true]; exact ⟨hk, hw⟩) hka hkb ra rb)
    revert hq; cases O.value_eq Ps (max N0 N1) va vb <;> simp)
  case eqKept a a' b b' k hk ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel] at hv
    obtain ⟨u0, u1, q0, hw0, hw1, hl⟩ := equals_inv hv
    (
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [fevalA, hR0, hR1]
    cases r0 <;> cases r1 <;> try (first | exact absurd rfl hr0 | exact absurd rfl hr1 | (simp; done))
    rename_i va vb
    simp only []
    obtain ⟨hka, va', ra, Na, -, ea⟩ := (both _ ha).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) va hR0
    obtain ⟨hkb, vb', rb, Nb, -, eb⟩ := (both _ hb).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) vb hR1
    have ua := ok_unique_mono hO hw0 ea
    have ub := ok_unique_mono hO hw1 eb
    subst ua ub
    have hq := value_eq_back (Q := Ps) (F := (max N0 N1)) hO H.hC.noEq hl
      (eqK_oof hO H.hC.eqKinds H.hC.eqSrc (fun h => vh_eq hO H.hC.ctorInj H.hC.eqKinds H.hC.eqSrc
        H.hC.noEq h) k hk hka hkb ra rb)
    revert hq; cases O.value_eq Ps (max N0 N1) va vb <;> simp)
  case andGuard a a' c' b b' ha hc hb iha ihc ihb =>
    sorry
  case callG hnp _ =>
    sorry
  case dropAssume p a a' k hnp ha iha =>
    sorry
  case dropPropAssume p a a' k hnp ha iha =>
    sorry
  case letLet x x' a a' b b' ka k hfr ha hb iha ihb =>
    sorry
  case valTyp t kk k tpt e x' e' hp ht hx h ihx ih =>
    sorry
  case appTyp t kk k tpt f x' e' es ht hx h ihx ih =>
    sorry
  case unintRes f c g t ks k k' tpt tps' tpc es es2 e' hu hg ht ha h iha ih =>
    sorry
  case tdSel e e' i c f' fs ks k he hc hf hk ihe =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' e' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (ihe Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    refine ⟨N0, ?_⟩
    have hR0 := hN0 N0 (by omega)
    clear hN0
    simp only [fevalA, hR0]
    cases r0 <;> noOOF)
  case tdMk c fs ks es es' tps' ha hc iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    split at hv
    · next vs hvs => exact iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [peelK, peel, fevalA, hvs])
    · cases hv
    · cases hv
  case unintRefTyp hnp _ _ =>
    sorry
  case unintTyp f c g t k0 tpt tpc es e' hu ht h ih =>
    sorry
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
    sorry
  case andNil =>
    sorry
  case orNil =>
    sorry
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
    sorry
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
    sorry
  case letIn x a a' b e' ka k ha hb ht iha ihb =>
    sorry
  case letDrop x a b e' k hb ht ihb =>
    sorry
  case ite c c' a a' b b' k hc ha hb ihc iha ihb =>
    sorry
  case assume p p' a a' k hp ha ihp iha =>
    sorry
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
    sorry
  case notTrue a a' ha iha =>
    sorry
  case implTrue a b e' h ih =>
    sorry
  case andCons a a' es es' ha hr iha ihr =>
    sorry
  case orCons a a' es es' ha hr iha ihr =>
    sorry
  case notAndCons a a' es es' ha hr iha ihr =>
    sorry
  case implOr a b na b' ha hb iha ihb =>
    sorry
  case iteOr c a nc a' hh hc ha ihc iha =>
    sorry
  case iteOrElse c b c' b' hh hc hb ihc ihb =>
    sorry
  case notImpl a b a' nb ha hb iha ihb =>
    sorry
  case notGt a a' b b' ha hb iha ihb =>
    sorry
  case notGe a a' b b' ha hb iha ihb =>
    sorry
  case notLt a a' b b' ha hb iha ihb =>
    sorry
  case notLe a a' b b' ha hb iha ihb =>
    sorry
  case binSigned a a' b b' o ha hb iha ihb =>
    sorry
  case binSignedW a a' b b' w o ha hb iha ihb =>
    sorry
  case unSigned a a' o ho ha iha =>
    sorry
  case unSignedW a a' u o ho ha iha =>
    sorry
  case narrowSigned a a' u v ha hw hv iha =>
    sorry
  case narrowSignedW a a' u v ha hv hvu iha =>
    sorry
  case binW a a' b b' w o ha hb iha ihb =>
    sorry
  case unW a a' u v o hv ha iha =>
    sorry
  case neutral e e' w n o hn h ih =>
    sorry
  case neutralSigned e e' w n o hn h ih =>
    sorry
  case pullIte e c' a' b' k h ih =>
    sorry
  case sbvOf a a' w ha iha =>
    sorry
  case ofSbv a a' w ha iha =>
    sorry
  case resign e e' h hso ih =>
    sorry
  case toUnsigned a a' ha iha =>
    sorry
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
    sorry
  case iteVar x c' a a' b b' k hc ha hb ihc iha ihb =>
    sorry
  case plusZero a a' b b' ha hb iha ihb =>
    sorry
  case timesOne a a' b b' ha hb iha ihb =>
    sorry
  case plusZeroId a a' ha iha =>
    sorry
  case ratBin e e' a a' b b' h ho ha hb ih iha ihb =>
    sorry
  case tupSel e e' i he ihe =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' e' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (ihe Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    refine ⟨N0, ?_⟩
    have hR0 := hN0 N0 (by omega)
    clear hN0
    simp only [fevalA, hR0]
    cases r0 <;> noOOF)
  case tupSelK e e' i ks k he hk ihe =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' e' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (ihe Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    refine ⟨N0, ?_⟩
    have hR0 := hN0 N0 (by omega)
    clear hN0
    simp only [fevalA, hR0]
    cases r0 <;> noOOF)
  case tupAny ks es es' ha hp iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    exact iha Bf env env' hΓ hTy fuel hfn v' (by simpa [peelK] using hv)
  case tupleCons e e' es es' k ks he hr ihe ihr =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    split at hv
    rotate_left; (· cases hv); (· cases hv)
    rename_i vs hvs
    obtain ⟨_, hw0⟩ := list_mem_ok hvs e' (by simp)
    obtain ⟨ws, hws⟩ := list_tail_ok hvs
    (
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (ihe Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihr Bf env env' hΓ hTy fuel hfn (.TupleV ws) (by simp only [peelK, peel, fevalA, hws]))
    refine ⟨max N0 N1, ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    have hR1 := hN1 (max N0 N1) (by omega)
    simp only [fevalA, feval_listA, hR0]
    cases r0 <;> try (first | exact absurd rfl hr0 | (simp; done))
    cases hl : feval_listA (asmC noGraph O Ps) noGraph O Ps (max N0 N1) env es <;> simp
    simp only [fevalA, hl] at hR1; exact absurd hR1.symm hr1)
  case tupleSel es i e e' k hi h ht ih =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    have he := ih Bf env env' hΓ hTy fuel hfn v' hv
    obtain ⟨N, r, hr, hN⟩ := halts_stable hO (tuple_halts hO (fun a ha => by
      rcases ht hSP a ha with rfl | hT
      · exact he
      · obtain ⟨w, hw, -⟩ := total_ok (A := asmC noGraph O Ps) (G := noGraph) (O := O) (P := Ps)
          (envOk_all hΓ).has hT 0
        exact ⟨0, by rw [hw]; simp⟩))
    refine ⟨N, ?_⟩
    have hR := hN N (Int.le_refl _)
    generalize Expr.Tuple es = t0 at hR ⊢
    simp only [fevalA, hR]
    cases r <;> noOOF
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
    sorry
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
    sorry
  case timesOneReal a a' b b' d hd ha hb iha ihb =>
    sorry
  case eq a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel] at hv
    obtain ⟨u0, u1, q0, hw0, hw1, hl⟩ := equals_inv hv
    (
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [fevalA, hR0, hR1]
    cases r0 <;> cases r1 <;> try (first | exact absurd rfl hr0 | exact absurd rfl hr1 | (simp; done))
    rename_i va vb
    simp only []
    obtain ⟨hka, -⟩ := (both _ ha).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) va hR0
    have hp : IsPrim va = true := by cases hka; assumption
    have hq := value_eq_prim_ne (Q := Ps) (fuel := (max N0 N1)) hO hp vb
    revert hq; cases O.value_eq Ps (max N0 N1) va vb <;> simp)
  case eqConv a a' b b' k hk ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel] at hv
    obtain ⟨u0, u1, q0, hw0, hw1, hl⟩ := equals_inv hv
    (
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [fevalA, hR0, hR1]
    cases r0 <;> cases r1 <;> try (first | exact absurd rfl hr0 | exact absurd rfl hr1 | (simp; done))
    rename_i va vb
    simp only []
    obtain ⟨-, va', ra, -⟩ := (both _ ha).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) va hR0
    have hq : O.value_eq Ps (max N0 N1) va vb ≠ .OutOfFuel := by
      rcases hk with rfl | rfl
      · obtain ⟨_, rfl, -⟩ := ra; exact value_eq_prim_ne hO (by simp [IsPrim]) vb
      · obtain ⟨rfl, -⟩ := ra; exact value_eq_prim_ne hO (by simp [IsPrim]) vb
    revert hq; cases O.value_eq Ps (max N0 N1) va vb <;> simp)
  case eqSigned a a' b b' ha hb iha ihb =>
    sorry
  case adt c c' ks tps tps' es es' hc ha hp hni iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    have hni' : S.invs c = none := by simpa [LSig.at] using hni (by simpa [LSig.at] using hSP)
    obtain ⟨fs, hcf⟩ := H.hC.noInv hSP c c' hc hni'
    simp only [peelK, peel, fevalA] at hv
    split at hv
    · next vs hvs =>
      obtain ⟨N, r, hr, hN⟩ := halts_stable hO
        (iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [peelK, peel, fevalA, hvs]))
      refine ⟨N, ?_⟩
      have hR := hN N (Int.le_refl _)
      simp only [fevalA]
      cases hl : feval_listA (asmC noGraph O Ps) noGraph O Ps N env es with
      | OutOfFuel => simp only [fevalA, hl] at hR; exact absurd hR.symm hr
      | Stuck => simp
      | Ok ws => simp [construct_of hcf]
    · cases hv
    · cases hv
  case adtData c c' s ks tps tps' es es' tps0 hc hk htp ha hp hni iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    have hni' : S.invs c = none := by simpa [LSig.at] using hni (by simpa [LSig.at] using hSP)
    obtain ⟨fs, hcf⟩ := H.hC.noInv hSP c c' hc hni'
    simp only [peelK, peel, fevalA] at hv
    split at hv
    · next vs hvs =>
      obtain ⟨N, r, hr, hN⟩ := halts_stable hO
        (iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [peelK, peel, fevalA, hvs]))
      refine ⟨N, ?_⟩
      have hR := hN N (Int.le_refl _)
      simp only [fevalA]
      cases hl : feval_listA (asmC noGraph O Ps) noGraph O Ps N env es with
      | OutOfFuel => simp only [fevalA, hl] at hR; exact absurd hR.symm hr
      | Stuck => simp
      | Ok ws => simp [construct_of hcf]
    · cases hv
    · cases hv
  case adtInv c c' p fields B I J n0 ks k0 tps tps' es es' hc hv0 hI hi ha hk0 hp ht ihi iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    obtain ⟨fns, cs, ss, is, eqm, ft, c0, s, s0, tpsS, eq, inv, tparams, hPs, hcs, hss, hfun⟩ :=
      H.hC.inv c p fields B hv0
    simp only [peelK, peel] at hv
    obtain ⟨hJ, hA⟩ := assume_inv hv
    obtain ⟨vs', hvs'⟩ := adt_args_ok hA
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn (.TupleV vs') (by simp only [peelK, peel, fevalA, hvs']))
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihi Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hJ.choose_spec).choose_spec)
    refine ⟨max (max N0 N1) 0 + 1, ?_⟩
    have hT1 := hN0 (max (max N0 N1) 0 + 1) (by omega)
    have hT0 := hN0 (max (max N0 N1) 0 + 1 - 1) (by omega)
    have hR1 := hN1 (max (max N0 N1) 0 + 1 - 1) (by omega)
    cases r0 with
    | OutOfFuel => exact absurd rfl hr0
    | Stuck => simp only [fevalA, tuple_stuck.mp hT1]; simp
    | Ok tv =>
      obtain ⟨hks, -⟩ := (both _ ha).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) _ hT1
      obtain ⟨vs, rfl⟩ : ∃ vs, tv = .TupleV vs := by cases hks <;> exact ⟨_, rfl⟩
      have hl1 := eval_tuple_inv hT1
      have hl0 := eval_tuple_inv hT0
      subst hPs
      simp only [fevalA, hl1]
      rw [fconstructA]
      simp only [hcs, hss]
      rw [fcall_fun rfl hfun (by omega) tps (env_types env)
        (bs := [.Binding p (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)])
        (by simp [bind_all])]
      rw [instInv_eval (f1 := max (max N0 N1) 0 + 1 - 1) (tps := erase_all (O.resolve_all (env_types env) tps))
        (env1 := Env.Env (bind_types tparams tps (env_types env))
          [.Binding p (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)])
        (by simp [env_vars, lookup_var]) ⟨fns, cs, ss, is, eqm, ft, c0, rfl, hcs⟩ hl0 rfl n0 B I hI,
        hR1]
      cases r1 <;> noOOF
  case isCtor e e' c c' hc he ihe =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' e' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (ihe Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    refine ⟨N0, ?_⟩
    have hR0 := hN0 N0 (by omega)
    clear hN0
    simp only [fevalA, hR0]
    cases r0 <;> noOOF)
  case sel e e' f0 f0' hf he ihe =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' e' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (ihe Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    refine ⟨N0, ?_⟩
    have hR0 := hN0 N0 (by omega)
    clear hN0
    simp only [fevalA, hR0]
    cases r0 <;> noOOF)
  case selData e e' f0 f0' s0 k0 hf hk hpk he ihe =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' e' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (ihe Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    refine ⟨N0, ?_⟩
    have hR0 := hN0 N0 (by omega)
    clear hN0
    simp only [fevalA, hR0]
    cases r0 <;> noOOF)
  case eqWrap a a' b b' c ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel] at hv
    obtain ⟨u0, u1, q0, hw0, hw1, hl⟩ := equals_inv hv
    (
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [fevalA, hR0, hR1]
    cases r0 <;> cases r1 <;> try (first | exact absurd rfl hr0 | exact absurd rfl hr1 | (simp; done))
    rename_i va vb
    simp only []
    obtain ⟨-, va', ra, -⟩ := (both _ ha).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) va hR0
    obtain ⟨i0, _, rfl, -⟩ := ra
    have hq := value_eq_prim_ne (Q := Ps) (fuel := (max N0 N1)) (a := .GenericV c.1 i0) hO (by simp [IsPrim]) vb
    revert hq; generalize O.value_eq Ps _ _ _ = q; cases q <;> simp)
  case eqData a a' b b' s hs0 ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel] at hv
    obtain ⟨u0, u1, q0, hw0, hw1, hl⟩ := equals_inv hv
    (
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [fevalA, hR0, hR1]
    cases r0 <;> cases r1 <;> try (first | exact absurd rfl hr0 | exact absurd rfl hr1 | (simp; done))
    rename_i va vb
    simp only []
    obtain ⟨hka, va', ra, -⟩ := (both _ ha).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) va hR0
    obtain ⟨hkb, vb', rb, -⟩ := (both _ hb).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) vb hR1
    obtain ⟨q, q1, -⟩ := vr_eq hO H.hC.ctorInj H.hC.eqKinds (H.hC.eqSrc s hs0) H.hC.noEq
      (fuel := (max N0 N1)) (sizeOf va + 1) (Nat.lt_succ_self _) (k := .data s) hs0 hka hkb
      (vk_data.mp ra).1 (vk_data.mp rb).1
    simp [q1])
  case lam ps b c k hl args hvar hfreeA =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    exact ⟨0, by simp [fevalA]⟩
  case call f g ks k0 tps tps' es es' hf hi ha iha =>
    sorry
  case inline f tps es e' k0 ps body hf h0 hl hb ht ihb =>
    sorry
  case beta ps b es e' k0 hb ht hl ihb =>
    sorry
  case betaInl f tps ps b es e' k0 hf h0 hb ht hl ihb =>
    sorry
  case unintRef f c g r xs ks k0 tps' tpc es es' pred p' m hu hg hr ha hp hnp iha =>
    sorry
  case app f f' g ks k0 tps' es es' hf hg ha ihf iha =>
    sorry
  case appFn f f' h0 n0 ks k0 es es' hf hg hn ha ihf iha =>
    sorry
  case unint f c g ks k0 tps' tpc es es' hu hg ha iha =>
    sorry
  case unintT f c g ks k0 tps θ tps' tpc es es' hu ht hg ha iha =>
    sorry
  case fpCmp c e s g tps a a' b b' hg ha hb iha ihb =>
    sorry
  case fpCls c e s g tps a a' hg ha iha =>
    sorry
  case fpUn u e s g tps a a' hg hes ha iha =>
    sorry
  case fpBin o e s g tps a a' b b' hg hes ha hb iha ihb =>
    sorry
  case fpRUn u e s g tps r r' a a' hg hes hr ha ihr iha =>
    sorry
  case fpRBin o e s g tps r r' a a' b b' hg hes hr ha hb ihr iha ihb =>
    sorry
  case fpFma e s g tps r r' a a' b b' c c' hg hes hr ha hb hc ihr iha ihb ihc =>
    sorry
  case fpCast e s e2 s2 g tps r r' a a' hg hes hr ha ihr iha =>
    sorry
  case fpOfBv sg w e s g tps r r' a a' hg hes hr ha ihr iha =>
    sorry
  case fpOfReal e s g tps r r' a a' hg hes hr ha ihr iha =>
    sorry
  case fpFromBits sg e s g tps a a' hg hes ha iha =>
    sorry
  case fpToReal e s g tps a a' hg ha iha =>
    sorry
  case fpToBvU w e s g tps r r' a a' hg hes hr ha ihr iha =>
    sorry
  case fpToBvS w e s g tps r r' a a' hg hes hr ha ihr iha =>
    sorry
  case fpToBvEnc w e s sg r a a' e' k0 hes ha h hrl iha ih =>
    sorry
  case member a a' t t' e hok ha ht iha iht =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' t' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (iht Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    generalize (max N0 N1) = F at hR0 hR1 ⊢
    simp only [fevalA, feval_setA, hR0, hR1]
    cases r0 <;> cases r1 <;> try (first | exact absurd rfl hr0 | exact absurd rfl hr1 | (simp; done) | (noOOF; done))
    rename_i va sv
    try simp only []
    obtain ⟨hka, va', ra, -⟩ := (both _ ha).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) va hR0
    obtain ⟨hks, sv', rs, -⟩ := (both _ ht).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) sv hR1
    obtain ⟨B0, xs, rfl⟩ := has_setV (.inl hks)
    cases sv' <;> simp only [VK] at rs
    obtain ⟨b, hb⟩ := so_contains hO (fuel := F) (backDom H hok) (pw_dom (set_vh hks rs)) ⟨_, lk_vh hka ra⟩
    simp [set_elems, hb])
  case memberM a a' t t' e hok ha ht iha iht =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' t' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (iht Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    generalize (max N0 N1) = F at hR0 hR1 ⊢
    simp only [fevalA, feval_setA, hR0, hR1]
    cases r0 <;> cases r1 <;> try (first | exact absurd rfl hr0 | exact absurd rfl hr1 | (simp; done) | (noOOF; done))
    rename_i va sv
    try simp only []
    obtain ⟨hka, va', ra, -⟩ := (both _ ha).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) va hR0
    obtain ⟨hks, sv', rs, -⟩ := (both _ ht).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) sv hR1
    obtain ⟨B0, xs, rfl⟩ := has_setV (.inr hks)
    cases sv' <;> simp only [VK] at rs
    cases hks with
    | mset hxs =>
    obtain ⟨b, hb⟩ := so_contains hO (fuel := F) (backDom H hok) (pm_dom (pm_vh hxs rs)) ⟨_, lk_vh hka ra⟩
    simp [set_elems, hb])
  case setUnion a a' b b' e hok ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    (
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
    generalize (max N0 N1) = F at hR0 hR1 ⊢
    simp only [fevalA, feval_setA, hR0, hR1]
    cases r0 <;> cases r1 <;> try (first | exact absurd rfl hr0 | exact absurd rfl hr1 | (simp; done) | (rename_i x; cases x <;> simp; done))
    rename_i va vb
    try simp only []
    obtain ⟨hka, va', ra, -⟩ := (both _ ha).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) va hR0
    obtain ⟨A1, xs, rfl⟩ := has_setV (.inl hka)
    cases va' <;> simp only [VK] at ra
    obtain ⟨hkb, vb', rb, -⟩ := (both _ hb).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) vb hR1
    obtain ⟨B1, ys, rfl⟩ := has_setV (.inl hkb)
    cases vb' <;> simp only [VK] at rb
    obtain ⟨zs, hz⟩ := so_insert_all hO (fuel := F) (backDom H hok) (pw_dom (set_vh hka ra)) (pw_dom (set_vh hkb rb))
    simp [set_elems, hz])
  case setInter a a' b b' e hok ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    (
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
    generalize (max N0 N1) = F at hR0 hR1 ⊢
    simp only [fevalA, feval_setA, hR0, hR1]
    cases r0 <;> cases r1 <;> try (first | exact absurd rfl hr0 | exact absurd rfl hr1 | (simp; done) | (rename_i x; cases x <;> simp; done))
    rename_i va vb
    try simp only []
    obtain ⟨hka, va', ra, -⟩ := (both _ ha).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) va hR0
    obtain ⟨A1, xs, rfl⟩ := has_setV (.inl hka)
    cases va' <;> simp only [VK] at ra
    obtain ⟨hkb, vb', rb, -⟩ := (both _ hb).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) vb hR1
    obtain ⟨B1, ys, rfl⟩ := has_setV (.inl hkb)
    cases vb' <;> simp only [VK] at rb
    obtain ⟨zs, hz⟩ := so_filter hO (fuel := F) (backDom H hok) (keep := true) (pw_dom (set_vh hkb rb)) (pw_dom (set_vh hka ra))
    simp [set_elems, hz])
  case setDiff a a' b b' e hok ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    (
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
    generalize (max N0 N1) = F at hR0 hR1 ⊢
    simp only [fevalA, feval_setA, hR0, hR1]
    cases r0 <;> cases r1 <;> try (first | exact absurd rfl hr0 | exact absurd rfl hr1 | (simp; done) | (rename_i x; cases x <;> simp; done))
    rename_i va vb
    try simp only []
    obtain ⟨hka, va', ra, -⟩ := (both _ ha).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) va hR0
    obtain ⟨A1, xs, rfl⟩ := has_setV (.inl hka)
    cases va' <;> simp only [VK] at ra
    obtain ⟨hkb, vb', rb, -⟩ := (both _ hb).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) vb hR1
    obtain ⟨B1, ys, rfl⟩ := has_setV (.inl hkb)
    cases vb' <;> simp only [VK] at rb
    obtain ⟨zs, hz⟩ := so_filter hO (fuel := F) (backDom H hok) (keep := false) (pw_dom (set_vh hkb rb)) (pw_dom (set_vh hka ra))
    simp [set_elems, hz])
  case setUnionM a a' b b' e hok ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    (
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
    generalize (max N0 N1) = F at hR0 hR1 ⊢
    simp only [fevalA, feval_setA, hR0, hR1]
    cases r0 <;> cases r1 <;> try (first | exact absurd rfl hr0 | exact absurd rfl hr1 | (simp; done) | (rename_i x; cases x <;> simp; done))
    rename_i va vb
    try simp only []
    obtain ⟨hka, va', ra, -⟩ := (both _ ha).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) va hR0
    obtain ⟨A1, xs, rfl⟩ := has_setV (.inr hka)
    cases va' <;> simp only [VK] at ra
    obtain ⟨hkb, vb', rb, -⟩ := (both _ hb).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) vb hR1
    obtain ⟨B1, ys, rfl⟩ := has_setV (.inr hkb)
    cases vb' <;> simp only [VK] at rb
    cases hka with
    | mset hxa =>
    cases hkb with
    | mset hxb =>
    obtain ⟨zs, hz⟩ := so_insert_all hO (fuel := F) (backDom H hok) (pm_dom (pm_vh hxa ra)) (pm_dom (pm_vh hxb rb))
    simp [set_elems, hz])
  case setInterM a a' b b' e hok ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    (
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
    generalize (max N0 N1) = F at hR0 hR1 ⊢
    simp only [fevalA, feval_setA, hR0, hR1]
    cases r0 <;> cases r1 <;> try (first | exact absurd rfl hr0 | exact absurd rfl hr1 | (simp; done) | (rename_i x; cases x <;> simp; done))
    rename_i va vb
    try simp only []
    obtain ⟨hka, va', ra, -⟩ := (both _ ha).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) va hR0
    obtain ⟨A1, xs, rfl⟩ := has_setV (.inr hka)
    cases va' <;> simp only [VK] at ra
    obtain ⟨hkb, vb', rb, -⟩ := (both _ hb).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) vb hR1
    obtain ⟨B1, ys, rfl⟩ := has_setV (.inr hkb)
    cases vb' <;> simp only [VK] at rb
    cases hka with
    | mset hxa =>
    cases hkb with
    | mset hxb =>
    obtain ⟨zs, hz⟩ := so_filter hO (fuel := F) (backDom H hok) (keep := true) (pm_dom (pm_vh hxb rb)) (pm_dom (pm_vh hxa ra))
    simp [set_elems, hz])
  case setDiffM a a' b b' e hok ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    (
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
    generalize (max N0 N1) = F at hR0 hR1 ⊢
    simp only [fevalA, feval_setA, hR0, hR1]
    cases r0 <;> cases r1 <;> try (first | exact absurd rfl hr0 | exact absurd rfl hr1 | (simp; done) | (rename_i x; cases x <;> simp; done))
    rename_i va vb
    try simp only []
    obtain ⟨hka, va', ra, -⟩ := (both _ ha).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) va hR0
    obtain ⟨A1, xs, rfl⟩ := has_setV (.inr hka)
    cases va' <;> simp only [VK] at ra
    obtain ⟨hkb, vb', rb, -⟩ := (both _ hb).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) vb hR1
    obtain ⟨B1, ys, rfl⟩ := has_setV (.inr hkb)
    cases vb' <;> simp only [VK] at rb
    cases hka with
    | mset hxa =>
    cases hkb with
    | mset hxb =>
    obtain ⟨zs, hz⟩ := so_filter hO (fuel := F) (backDom H hok) (keep := false) (pm_dom (pm_vh hxb rb)) (pm_dom (pm_vh hxa ra))
    simp [set_elems, hz])
  case subsetM a a' b b' e hok ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    (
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
    generalize (max N0 N1) = F at hR0 hR1 ⊢
    simp only [fevalA, feval_setA, hR0, hR1]
    cases r0 <;> cases r1 <;> try (first | exact absurd rfl hr0 | exact absurd rfl hr1 | (simp; done) | (rename_i x; cases x <;> simp; done))
    rename_i va vb
    try simp only []
    obtain ⟨hka, va', ra, -⟩ := (both _ ha).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) va hR0
    obtain ⟨A1, xs, rfl⟩ := has_setV (.inr hka)
    cases va' <;> simp only [VK] at ra
    obtain ⟨hkb, vb', rb, -⟩ := (both _ hb).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) vb hR1
    obtain ⟨B1, ys, rfl⟩ := has_setV (.inr hkb)
    cases vb' <;> simp only [VK] at rb
    cases hka with
    | mset hxa =>
    cases hkb with
    | mset hxb =>
    obtain ⟨b, hb⟩ := so_subset hO (fuel := F) (backDom H hok) (pm_dom (pm_vh hxb rb)) (pm_dom (pm_vh hxa ra))
    simp [set_elems, hb])
  case foldSet t t' es es1' es' e T0 hok hf hT0 hTo h hf' h1 h2 hnp ih =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    have hv0 := hnp (by simpa [LSig.at] using hSP)
    obtain ⟨es2, hs2, hmem⟩ := flat_setArgs hf
    refine ⟨0, fun hst => ?_⟩
    have hD : ∀ a ∈ es2, ∀ v, fevalA (asmC noGraph O Ps) noGraph O Ps 0 env a = .Ok v →
        ∃ v', VH S.kinds Cd S.ctors C e v v' := by
      intro a ha v hav
      obtain ⟨x, y, rfl, hx⟩ := hv0 a ((hmem a).1 ha)
      obtain ⟨w, hw, hk, w', rw', -⟩ := hΓ x y _ hx
      rw [fevalA, hw] at hav
      cases hav
      exact ⟨w', lk_vh hk rw'⟩
    have hok2 : ∀ a ∈ es2, ∃ v, fevalA (asmC noGraph O Ps) noGraph O Ps 0 env a = .Ok v := by
      intro a ha
      obtain ⟨x, y, rfl, hx⟩ := hv0 a ((hmem a).1 ha)
      obtain ⟨w, hw, -⟩ := hΓ x y _ hx
      exact ⟨w, by rw [fevalA]; exact hw⟩
    obtain ⟨vs, hvs⟩ := list_all_ok hok2
    have := set_oof_list (fun xs0 v hx0 hv => so_insert hO (backDom H hok) hx0 hv) hs2 hD hst
    rw [hvs] at this
    cases this
  case setLet t b' es es' e ef xs ks k0 hok hs hef hx hl hlk hfr ha hb ihe iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    obtain ⟨vs, hvs⟩ := lets_list_ok hfr hl hv
    obtain ⟨N, r, hr, hN⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [peelK, peel, fevalA, hvs]))
    refine ⟨N, fun hst => ?_⟩
    have hR := hN N (Int.le_refl _)
    have hsl := set_oof_list (D := fun v => ∃ v', VH S.kinds Cd S.ctors C e v v')
      (fun xs0 v hx0 hv => so_insert hO (backDom H hok) hx0 hv) hs
      (fun x hx v hxv => by
        obtain ⟨hkx, xv', rx, -⟩ :=
          (both _ (hef x hx)).1 Bf env env' hΓ hTy N (Int.self_le_toNat _) v hxv
        exact ⟨_, lk_vh hkx rx⟩) hst
    simp only [fevalA, hsl] at hR
    exact hr hR.symm
  case eqSetM a a' b b' e hok ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel] at hv
    obtain ⟨u0, u1, q0, hw0, hw1, hl⟩ := equals_inv hv
    (
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [fevalA, hR0, hR1]
    cases r0 <;> cases r1 <;> try (first | exact absurd rfl hr0 | exact absurd rfl hr1 | (simp; done))
    rename_i va vb
    simp only []
    obtain ⟨hka, va', ra, -⟩ := (both _ ha).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) va hR0
    obtain ⟨hkb, vb', rb, -⟩ := (both _ hb).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) vb hR1
    obtain ⟨A1, xs, rfl⟩ := has_setV (.inr hka)
    obtain ⟨B1, ys, rfl⟩ := has_setV (.inr hkb)
    cases va' <;> simp only [VK] at ra
    cases vb' <;> simp only [VK] at rb
    cases hka with
    | mset hxa =>
    cases hkb with
    | mset hxb =>
    have da := pm_dom (pm_vh hxa ra)
    have db := pm_dom (pm_vh hxb rb)
    obtain ⟨b1, hb1⟩ := so_subset hO (fuel := (max N0 N1)) (backDom H hok) db da
    obtain ⟨b2, hb2⟩ := so_subset hO (fuel := (max N0 N1)) (backDom H hok) da db
    rw [hO.value_eq]
    by_cases hb : b1 = true <;> simp [hb1, hb2, hb])
  case addEmpty a a' T T' e hok hT ha iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA, feval_listA] at hv
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by revert hv; cases fevalA (asmC G O P) G O P fuel env' a' <;> simp
    (
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    refine ⟨N0, ?_⟩
    have hR0 := hN0 N0 (by omega)
    clear hN0
    generalize N0 = F at hR0 ⊢
    simp only [fevalA, feval_setA, feval_listA, set_insert_all, hR0]
    cases r0 <;> try (first | exact absurd rfl hr0 | (simp; done) | (noOOF; done))
    rename_i va
    try simp only []
    obtain ⟨hka, va', ra, -⟩ := (both _ ha).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) va hR0
    obtain ⟨ys, hy, -⟩ := so_insert hO (fuel := F) (backDom H hok) (xs := []) (by simp) ⟨_, lk_vh hka ra⟩
    simp [set_elems, hy])
  case setAdd t t' a a' e hok ht ha iht iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' t' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iht Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    generalize (max N0 N1) = F at hR0 hR1 ⊢
    simp only [fevalA, feval_setA, hR0, hR1]
    cases r0 <;> cases r1 <;> try (first | exact absurd rfl hr0 | exact absurd rfl hr1 | (simp; done) | (rename_i x; cases x <;> simp; done))
    rename_i sv va
    try simp only []
    obtain ⟨hkt, tv', rt, -⟩ := (both _ ht).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) sv hR0
    obtain ⟨A1, xs, rfl⟩ := has_setV (.inl hkt)
    cases tv' <;> simp only [VK] at rt
    obtain ⟨hka, va', ra, -⟩ := (both _ ha).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) va hR1
    obtain ⟨ys, hy, -⟩ := so_insert hO (fuel := F) (backDom H hok) (pw_dom (set_vh hkt rt)) ⟨_, lk_vh hka ra⟩
    simp [set_elems, hy])
  case setAddM t t' a a' e hok ht ha iht iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' t' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iht Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    generalize (max N0 N1) = F at hR0 hR1 ⊢
    simp only [fevalA, feval_setA, hR0, hR1]
    cases r0 <;> cases r1 <;> try (first | exact absurd rfl hr0 | exact absurd rfl hr1 | (simp; done) | (rename_i x; cases x <;> simp; done))
    rename_i sv va
    try simp only []
    obtain ⟨hkt, tv', rt, -⟩ := (both _ ht).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) sv hR0
    obtain ⟨A1, xs, rfl⟩ := has_setV (.inr hkt)
    cases tv' <;> simp only [VK] at rt
    cases hkt with
    | mset hxt =>
    obtain ⟨hka, va', ra, -⟩ := (both _ ha).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) va hR1
    obtain ⟨ys, hy, -⟩ := so_insert hO (fuel := F) (backDom H hok) (pm_dom (pm_vh hxt rt)) ⟨_, lk_vh hka ra⟩
    simp [set_elems, hy])
  case finiteSet es es' T T' e hok hT h ih =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    split at hv
    · next vs hvs =>
      obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
        (ih Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [peelK, peel, fevalA, hvs]))
      refine ⟨N0, ?_⟩
      have hR0 := hN0 N0 (by omega)
      simp only [fevalA]
      cases hl : feval_listA (asmC noGraph O Ps) noGraph O Ps N0 env es with
      | OutOfFuel => simp only [fevalA, hl] at hR0; exact absurd hR0.symm hr0
      | Stuck => simp
      | Ok ws =>
        obtain ⟨hks, t', rt, -⟩ := (both _ h).1 Bf env env' hΓ hTy N0 (Int.self_le_toNat _) (.TupleV ws)
          (by simp only [fevalA, hl])
        obtain ⟨vs', rfl, hvks⟩ := vk_tuple_inv rt
        obtain ⟨zs, hz⟩ := so_insert_all hO (fuel := N0) (backDom H hok) (xs := []) (by simp)
          (pw_dom (ves_of_vks hks hvks))
        simp [hz]
    · cases hv
    · cases hv
  case mapApply m m' x x' kk w hok hm hx ihm ihx =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' m' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (ihm Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' x' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihx Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    generalize (max N0 N1) = F at hR0 hR1 ⊢
    simp only [fevalA, hR0, hR1]
    cases r0 <;> cases r1 <;> try (first | exact absurd rfl hr0 | exact absurd rfl hr1 | (simp; done) | (noOOF; done))
    rename_i mv xv
    try simp only []
    obtain ⟨hkm, mv', rm, -⟩ := (both _ hm).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) mv hR0
    obtain ⟨hkx, xv', rx, -⟩ := (both _ hx).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) xv hR1
    obtain ⟨A0, B0, xs, d0, rfl⟩ : ∃ A0 B0 xs d0, mv = .MapV A0 B0 xs d0 := by cases hkm; exact ⟨_, _, _, _, rfl⟩
    cases hkm with
    | map hmk hmw hmd =>
    cases mv' <;> try (simp only [VK] at rm; done)
    replace rm := (vk_map_iff.mp rm).1
    obtain ⟨r, hr⟩ := so_map_get hO (fuel := F) (backDom H hok) (d := d0) ⟨_, lk_vh hkx rx⟩
      (pwe_dom (pwe_vh (fun a b hm => ⟨hmk a b hm, hmw a b hm⟩) rm.1))
    simp [hr])
  case mapUpdated m m' x x' y y' kk w hok hm hx hy ihm ihx ihy =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' m' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (ihm Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' x' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihx Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    obtain ⟨_, hw2⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' y' = .Ok w := by lowok
    obtain ⟨N2, r2, hr2, hN2⟩ := halts_stable hO
      (ihy Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw2).choose_spec)
    refine ⟨(max (max N0 N1) N2), ?_⟩
    have hR0 := hN0 (max (max N0 N1) N2) (by omega)
    clear hN0
    have hR1 := hN1 (max (max N0 N1) N2) (by omega)
    clear hN1
    have hR2 := hN2 (max (max N0 N1) N2) (by omega)
    clear hN2
    generalize (max (max N0 N1) N2) = F at hR0 hR1 hR2 ⊢
    simp only [fevalA, hR0, hR1, hR2]
    cases r0 <;> cases r1 <;> cases r2 <;> try (first | exact absurd rfl hr0 | exact absurd rfl hr1 | exact absurd rfl hr2 | (simp; done) | (noOOF; done))
    rename_i mv xv yv
    try simp only []
    obtain ⟨hkm, mv', rm, -⟩ := (both _ hm).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) mv hR0
    obtain ⟨hkx, xv', rx, -⟩ := (both _ hx).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) xv hR1
    obtain ⟨A0, B0, xs, d0, rfl⟩ : ∃ A0 B0 xs d0, mv = .MapV A0 B0 xs d0 := by cases hkm; exact ⟨_, _, _, _, rfl⟩
    cases hkm with
    | map hmk hmw hmd =>
    cases mv' <;> try (simp only [VK] at rm; done)
    replace rm := (vk_map_iff.mp rm).1
    obtain ⟨zs, hz, -⟩ := so_map_put (fuel := F) (backDom H hok) (v := yv) ⟨_, lk_vh hkx rx⟩
      (pwe_dom (pwe_vh (fun a b hm => ⟨hmk a b hm, hmw a b hm⟩) rm.1))
    simp [hz])
  case mapMerge t t' a a' b b' kk w g tps hg hkk hwk ht ha hb iht iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel] at hv
    obtain ⟨vs, hvs⟩ := invoke_args_ok hv
    obtain ⟨_, hw0⟩ := list_mem_ok hvs t' (by simp)
    obtain ⟨_, hw1⟩ := list_mem_ok hvs a' (by simp)
    obtain ⟨_, hw2⟩ := list_mem_ok hvs b' (by simp)
    (
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iht Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    obtain ⟨N2, r2, hr2, hN2⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw2).choose_spec)
    refine ⟨(max (max N0 N1) N2), ?_⟩
    have hR0 := hN0 (max (max N0 N1) N2) (by omega)
    clear hN0
    have hR1 := hN1 (max (max N0 N1) N2) (by omega)
    clear hN1
    have hR2 := hN2 (max (max N0 N1) N2) (by omega)
    clear hN2
    generalize (max (max N0 N1) N2) = F at hR0 hR1 hR2 ⊢
    simp only [fevalA, feval_setA, hR0, hR1, hR2]
    cases r0 <;> cases r1 <;> cases r2 <;> try (first | exact absurd rfl hr0 | exact absurd rfl hr1 | exact absurd rfl hr2 | (simp; done) | (rename_i x; cases x <;> simp; done) | (rename_i x _; cases x <;> simp; done))
    rename_i ks m1 m2
    simp only []
    have hok := EK.ok_of_key (E := S.eqSorts) hkk
    obtain ⟨hkt, tv', rt, -⟩ := (both _ ht).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) ks hR0
    obtain ⟨A0, xs0, rfl⟩ := has_setV (.inl hkt)
    cases tv' <;> simp only [VK] at rt
    obtain ⟨hk1, m1', r1, -⟩ := (both _ ha).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) m1 hR1
    obtain ⟨hk2, m2', r2, -⟩ := (both _ hb).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) m2 hR2
    obtain ⟨A1, B1, xs1, d1, rfl⟩ : ∃ A1 B1 xs1 d1, m1 = .MapV A1 B1 xs1 d1 := by cases hk1; exact ⟨_, _, _, _, rfl⟩
    obtain ⟨A2, B2, xs2, d2, rfl⟩ : ∃ A2 B2 xs2 d2, m2 = .MapV A2 B2 xs2 d2 := by cases hk2; exact ⟨_, _, _, _, rfl⟩
    cases hk1 with
    | map h1k h1w h1d =>
    cases hk2 with
    | map h2k h2w h2d =>
    cases m1' <;> try (simp only [VK] at r1; done)
    replace r1 := (vk_map_iff.mp r1).1
    cases m2' <;> try (simp only [VK] at r2; done)
    replace r2 := (vk_map_iff.mp r2).1
    have dks := pw_dom (set_vh hkt rt)
    obtain ⟨rest, hrest, drest⟩ := so_map_without hO (fuel := F) (backDom H hok) dks
      (pwe_dom (pwe_vh (fun a b hm => ⟨h2k a b hm, h2w a b hm⟩) r2.1))
    obtain ⟨zs, hzs⟩ := so_map_take hO (fuel := F) (backDom H hok) (d := d1)
      (pwe_dom (pwe_vh (fun a b hm => ⟨h1k a b hm, h1w a b hm⟩) r1.1)) dks drest
    simp [set_elems, hrest, hzs])
  case mapApplyM m m' x x' kk w hok hm hx ihm ihx =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' m' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (ihm Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' x' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihx Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    generalize (max N0 N1) = F at hR0 hR1 ⊢
    simp only [fevalA, hR0, hR1]
    cases r0 <;> cases r1 <;> try (first | exact absurd rfl hr0 | exact absurd rfl hr1 | (simp; done) | (noOOF; done))
    rename_i mv xv
    try simp only []
    have hDk : ∀ {a b : Value}, Has S.kinds Cd kk.lk a → Has S.kinds Cd kk.lk b → ∃ r, O.value_eq Ps F a b = .Ok r := fun ha hb => ⟨_, open Classical in ek_veq_canonD hO H.hC.eqKinds H.hC.eqSrc hok ha hb⟩
    obtain ⟨hkm, -⟩ := (both _ hm).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) mv hR0
    obtain ⟨hkx, -⟩ := (both _ hx).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) xv hR1
    cases hkm with
    | @mmap _ _ _ _ xs0 d0 hmk hmw _ _ _ _ =>
    obtain ⟨r, hr⟩ := so_map_get hO hDk (d := d0) hkx hmk
    simp [hr])
  case mapUpdatedM m m' x x' y y' kk w hok hm hx hy ihm ihx ihy =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' m' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (ihm Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' x' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihx Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    obtain ⟨_, hw2⟩ : ∃ w, fevalA (asmC G O P) G O P fuel env' y' = .Ok w := by lowok
    obtain ⟨N2, r2, hr2, hN2⟩ := halts_stable hO
      (ihy Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw2).choose_spec)
    refine ⟨(max (max N0 N1) N2), ?_⟩
    have hR0 := hN0 (max (max N0 N1) N2) (by omega)
    clear hN0
    have hR1 := hN1 (max (max N0 N1) N2) (by omega)
    clear hN1
    have hR2 := hN2 (max (max N0 N1) N2) (by omega)
    clear hN2
    generalize (max (max N0 N1) N2) = F at hR0 hR1 hR2 ⊢
    simp only [fevalA, hR0, hR1, hR2]
    cases r0 <;> cases r1 <;> cases r2 <;> try (first | exact absurd rfl hr0 | exact absurd rfl hr1 | exact absurd rfl hr2 | (simp; done) | (noOOF; done))
    rename_i mv xv yv
    try simp only []
    have hDk : ∀ {a b : Value}, Has S.kinds Cd kk.lk a → Has S.kinds Cd kk.lk b → ∃ r, O.value_eq Ps F a b = .Ok r := fun ha hb => ⟨_, open Classical in ek_veq_canonD hO H.hC.eqKinds H.hC.eqSrc hok ha hb⟩
    obtain ⟨hkm, -⟩ := (both _ hm).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) mv hR0
    obtain ⟨hkx, -⟩ := (both _ hx).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) xv hR1
    cases hkm with
    | mmap hmk hmw hmd =>
    obtain ⟨zs, hz, -⟩ := so_map_put (fuel := F) hDk (v := yv) hkx hmk
    simp [hz])
  case mapMergeM t t' a a' b b' kk w g tps hg hkk hwk ht ha hb iht iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel] at hv
    obtain ⟨vs, hvs⟩ := invoke_args_ok hv
    obtain ⟨_, hw0⟩ := list_mem_ok hvs t' (by simp)
    obtain ⟨_, hw1⟩ := list_mem_ok hvs a' (by simp)
    obtain ⟨_, hw2⟩ := list_mem_ok hvs b' (by simp)
    (
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iht Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    obtain ⟨N2, r2, hr2, hN2⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw2).choose_spec)
    refine ⟨(max (max N0 N1) N2), ?_⟩
    have hR0 := hN0 (max (max N0 N1) N2) (by omega)
    clear hN0
    have hR1 := hN1 (max (max N0 N1) N2) (by omega)
    clear hN1
    have hR2 := hN2 (max (max N0 N1) N2) (by omega)
    clear hN2
    generalize (max (max N0 N1) N2) = F at hR0 hR1 hR2 ⊢
    simp only [fevalA, feval_setA, hR0, hR1, hR2]
    cases r0 <;> cases r1 <;> cases r2 <;> try (first | exact absurd rfl hr0 | exact absurd rfl hr1 | exact absurd rfl hr2 | (simp; done) | (rename_i x; cases x <;> simp; done) | (rename_i x _; cases x <;> simp; done))
    rename_i ks m1 m2
    simp only []
    have hok := EK.ok_of_key (E := S.eqSorts) hkk
    obtain ⟨hkt, tv', rt, -⟩ := (both _ ht).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) ks hR0
    obtain ⟨A0, xs0, rfl⟩ := has_setV (.inl hkt)
    cases tv' <;> simp only [VK] at rt
    obtain ⟨hk1, m1', r1, -⟩ := (both _ ha).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) m1 hR1
    obtain ⟨hk2, m2', r2, -⟩ := (both _ hb).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) m2 hR2
    obtain ⟨A1, B1, xs1, d1, rfl⟩ : ∃ A1 B1 xs1 d1, m1 = .MapV A1 B1 xs1 d1 := by cases hk1; exact ⟨_, _, _, _, rfl⟩
    obtain ⟨A2, B2, xs2, d2, rfl⟩ : ∃ A2 B2 xs2 d2, m2 = .MapV A2 B2 xs2 d2 := by cases hk2; exact ⟨_, _, _, _, rfl⟩
    have hDk : ∀ {a b : Value}, Has S.kinds Cd kk.lk a → Has S.kinds Cd kk.lk b → ∃ r, O.value_eq Ps F a b = .Ok r := fun ha hb => ⟨_, open Classical in ek_veq_canonD hO H.hC.eqKinds H.hC.eqSrc hok ha hb⟩
    cases hk1 with
    | mmap h1k h1w h1d =>
    cases hk2 with
    | mmap h2k h2w h2d =>
    have dks : ∀ k ∈ xs0, Has S.kinds Cd kk.lk k := (has_set_inv hkt).1
    obtain ⟨rest, hrest, drest⟩ := so_map_without hO hDk dks h2k
    obtain ⟨zs, hzs⟩ := so_map_take hO hDk (d := d1) h1k dks drest
    simp [set_elems, hrest, hzs])
  case constMap d d' K V kk w g tps hg hK hV hd ihd =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel] at hv
    obtain ⟨vs, hvs⟩ := invoke_args_ok hv
    obtain ⟨_, hw0⟩ := list_mem_ok hvs d' (by simp)
    (
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (ihd Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    refine ⟨N0, ?_⟩
    have hR0 := hN0 N0 (by omega)
    clear hN0
    generalize N0 = F at hR0 ⊢
    simp only [fevalA, feval_map_entriesA, hR0]
    cases r0 <;> noOOF)
  case finiteMapCons ps d x y m' x' y' K V kk w hok hm hx hy hdt ihm ihx ihy =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel] at hv
    obtain ⟨_, _, _, hw0, hw1, hw2⟩ := updated_inv hv
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (ihm Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihx Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    obtain ⟨N2, r2, hr2, hN2⟩ := halts_stable hO
      (ihy Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw2).choose_spec)
    refine ⟨max (max N0 N1) N2, ?_⟩
    have hR0 := hN0 (max (max N0 N1) N2) (by omega)
    have hR1 := hN1 (max (max N0 N1) N2) (by omega)
    have hR2 := hN2 (max (max N0 N1) N2) (by omega)
    clear hN0 hN1 hN2
    generalize max (max N0 N1) N2 = F at hR0 hR1 hR2 ⊢
    obtain ⟨dv, hdv⟩ := defTotal_ok H hΓ hdt F
    simp only [fevalA, map_entries_append_eq]
    cases hE : feval_map_entriesA (asmC noGraph O Ps) noGraph O Ps F env [] ps with
    | OutOfFuel => simp only [fevalA, hE] at hR0; exact absurd hR0.symm hr0
    | Stuck => simp
    | Ok xs =>
      have hmv : fevalA (asmC noGraph O Ps) noGraph O Ps F env (.FiniteMap ps d K V) =
          .Ok (.MapV (O.resolve (env_types env) K) (O.resolve (env_types env) V) xs dv) := by
        simp only [fevalA, hE, hdv]
      obtain ⟨hkm, mv', rm, -⟩ := (both _ hm).1 Bf env env' hΓ hTy F (Int.self_le_toNat _) _ hmv
      simp only [feval_map_entriesA, hR1, hR2]
      cases r1 with
      | OutOfFuel => exact absurd rfl hr1
      | Stuck => simp
      | Ok xv =>
        cases r2 with
        | OutOfFuel => exact absurd rfl hr2
        | Stuck => simp
        | Ok yv =>
          obtain ⟨hkx, xv', rx, -⟩ := (both _ hx).1 Bf env env' hΓ hTy F (Int.self_le_toNat _) xv hR1
          cases hkm with
          | map hmk hmw hmd =>
          cases mv' <;> try (simp only [VK] at rm; done)
          replace rm := (vk_map_iff.mp rm).1
          obtain ⟨zs, hz, -⟩ := so_map_put (fuel := F) (backDom H hok) (v := yv) ⟨_, lk_vh hkx rx⟩
            (pwe_dom (pwe_vh (fun a b hm => ⟨hmk a b hm, hmw a b hm⟩) rm.1))
          simp [hz, hdv]
  case finiteMapLet ps d b' K V kk kf ws z es' ks k0 hok hkf hx hl hlk hw hfr ha hb ihk iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    obtain ⟨vs, hvs⟩ := lets_list_ok hfr hl hv
    obtain ⟨N, r, hr, hN⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [peelK, peel, fevalA, hvs]))
    refine ⟨N, fun hst => ?_⟩
    have hR := hN N (Int.le_refl _)
    have hsl := map_oof_list (D := fun v => ∃ v', VH S.kinds Cd S.ctors C kk v v')
      (fun acc k v hacc hk => so_map_put (backDom H hok) hk hacc)
      (fun x y hxy v hxv => by
        obtain ⟨hkx, xv', rx, -⟩ :=
          (both _ (hkf x y hxy)).1 Bf env env' hΓ hTy N (Int.self_le_toNat _) v hxv
        exact ⟨_, lk_vh hkx rx⟩) hst
    simp only [fevalA, hsl] at hR
    exact hr hR.symm
  case adtInvLet c c' p fields B I J n0 ks k0 tps tps' es es' xs hc hv0 hx hl hlk hfr hI hi ha hk0
      hp ihi iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    obtain ⟨fns, cs, ss, is, eqm, ft, c0, s, s0, tpsS, eq, inv, tparams, hPs, hcs, hss, hfun⟩ :=
      H.hC.inv c p fields B hv0
    obtain ⟨vs', hvs'⟩ := lets_list_ok hfr hl hv
    cases env' with
    | Env tys' l' =>
    have hv2 : feval G O P fuel (.Env tys' (letEnv xs vs' l'))
        (.Assume J (.ADT c' tps' (xs.map .Variable))) = .Ok v' := by
      rw [← lets_ok hfr hl hvs']
      have hp0 := peel_lets (b := .Assume J (.ADT c' tps' (xs.map .Variable))) (by simp only [peel])
        xs es'
      simpa only [peelK, hp0] using hv
    obtain ⟨hJ, -⟩ := assume_inv hv2
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env _ hΓ hTy fuel hfn (.TupleV vs') (by simp only [peelK, peel, fevalA, hvs']))
    cases r0 with
    | OutOfFuel => exact absurd rfl hr0
    | Stuck =>
      refine ⟨N0, ?_⟩
      simp only [fevalA, tuple_stuck.mp (hN0 N0 (Int.le_refl _))]; simp
    | Ok tv =>
      have hT0 := hN0 N0 (Int.le_refl _)
      obtain ⟨hks, t', rt, Ne2, -, e2⟩ := (both _ ha).1 Bf env _ hΓ hTy N0 (Int.self_le_toNat _) _ hT0
      obtain ⟨vs, rfl⟩ : ∃ vs, tv = .TupleV vs := by cases hks <;> exact ⟨_, rfl⟩
      obtain ⟨vs'', rfl, hvks⟩ := vk_tuple_inv rt
      have hu := ok_unique_mono hO (show feval G O P fuel (.Env tys' l') (.Tuple es') = .Ok (.TupleV vs')
        by simp only [fevalA, hvs']) e2
      injection hu with hu
      subst hu
      have hln := vks_length hvks
      have hvx : ∀ n, feval_listA (asmC noGraph O Ps) noGraph O Ps n
          (.Env (env_types env) (letEnv xs vs [])) (xs.map .Variable) = .Ok vs :=
        fun n => vars_eval (letEnv_lookups hx (by omega))
      have hE := envOk_vars (G := G) (O := O) (P := P) (l := []) (l' := l') (tys := env_types env)
        (tys' := tys') (B := Bf) hx hlk hks hvks
      have hTx : TyOk O Θ (.Env (env_types env) (letEnv xs vs [])) := tyOk_types hTy rfl
      obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
        (ihi Bf _ _ hE hTx fuel hfn _ (peel_ok _ hJ.choose_spec).choose_spec)
      refine ⟨max (max N0 N1) 0 + 1, ?_⟩
      have hl1 : feval_listA (asmC noGraph O Ps) noGraph O Ps (max (max N0 N1) 0 + 1) env es = .Ok vs :=
        eval_tuple_inv (hN0 _ (by omega))
      have hR1 := hN1 (max (max N0 N1) 0 + 1 - 1) (by omega)
      subst hPs
      simp only [fevalA, hl1]
      rw [fconstructA]
      simp only [hcs, hss]
      rw [fcall_fun rfl hfun (by omega) tps (env_types env)
        (bs := [.Binding p (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)])
        (by simp [bind_all])]
      rw [instInv_eval (f1 := max (max N0 N1) 0 + 1 - 1) (tps := erase_all (O.resolve_all (env_types env) tps))
        (env1 := Env.Env (bind_types tparams tps (env_types env))
          [.Binding p (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)])
        (by simp [env_vars, lookup_var]) ⟨fns, cs, ss, is, eqm, ft, c0, rfl, hcs⟩ (hvx _) rfl n0 B I
        hI, hR1]
      cases r1 <;> noOOF
  case unintRefLet f c g r r' xs ys ks k0 tps' tpc es es' pred p' m hu hg hr ha hy hl hfr hp iha =>
    sorry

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
