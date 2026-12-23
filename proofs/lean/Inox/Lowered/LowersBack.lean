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

/-- The quantifiers that a proposition reads have a truth: the proposition is read through its
connectives down to its quantifiers, each of which has a truth in `env`, and to operands that
aren't propositions.

This is what the converse needs of an assumption of the input under partial functions, and
it doesn't follow from the rest. The quantifiers of the query skip the instances that get stuck,
and the graph of the applications of function values answers `.Stuck` where the application of
the input has no value, also where it diverges. So in `assume(forall x: Int. h(x) == 0); 0`, with
`h` a closure that diverges at `5` and is `0` elsewhere, the assumption has no truth in the input
(its instance at `5` runs out of fuel at any fuel) and the input diverges, while the lowered
quantifier skips its instance at `5`, holds, and the query has the value `0`. A quantifier whose
instances have Boolean values at the arguments of the types of its parameters has a truth. -/
inductive QD (O : Oracle) (Ps : Program) (env : Env) : Expr → Prop where
  | leaf {e : Expr} (h : Inox.FMono.propForm e = false) : QD O Ps env e
  | forall_ {ps : List Param} {b : Expr} (h : asmC noGraph O Ps env ps b ≠ none) :
      QD O Ps env (.Forall ps b)
  | not {a : Expr} (h : QD O Ps env a) : QD O Ps env (.PropNot a)
  | impl {a b : Expr} (ha : QD O Ps env a) (hb : QD O Ps env b) :
      QD O Ps env (.PropImplies a b)
  | eq {a b : Expr} (ha : QD O Ps env a) (hb : QD O Ps env b) : QD O Ps env (.PropEquals a b)
  | ite {c a b : Expr} (hc : QD O Ps env c) (ha : QD O Ps env a) (hb : QD O Ps env b) :
      QD O Ps env (.PropIf c a b)
  | andNil : QD O Ps env (.PropAnd [])
  | andCons {a : Expr} {es : List Expr} (ha : QD O Ps env a) (hr : QD O Ps env (.PropAnd es)) :
      QD O Ps env (.PropAnd (a :: es))
  | orNil : QD O Ps env (.PropOr [])
  | orCons {a : Expr} {es : List Expr} (ha : QD O Ps env a) (hr : QD O Ps env (.PropOr es)) :
      QD O Ps env (.PropOr (a :: es))

/-- What the converse of the lowering needs: the soundness of the lowering (`lowers_both` and
`lowers_stuck`, at the truth of quantifiers), under partial functions; that the graphs of the
lowered applications and uninterpreted calls only answer where the input halts; and that the
quantifiers of the assumptions of the input have a truth (`QD`). -/
structure BackHyps (G : Graph) (O : Oracle) (Ps P : Program) (S : LSig) (C : Codes)
    (Cd : Id → Value → Prop) (CT : DCodes) : Prop where
  hO : O.Sound
  both : ∀ n, BothAt G O Ps P S (asmC noGraph O Ps) C Cd CT n
  stuck : ∀ {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK},
    Lowers (S.at Θ) Γ e e' k →
    ∀ (B : Int) (env env' : Env), EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT →
      TyOk O Θ env → ∀ (fuel : Int), feval noGraph O Ps fuel env e = .Stuck →
        ∃ m : Int, ∀ f, m ≤ f → feval G O P f env' (peelK k e') = .Stuck
  /-- the truth of the quantifiers of the input is that of the lowered ones -/
  fa : ∀ {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {ps ps' : List Param}
    {ks : List LK} {b b' : Expr}, PrimPs Θ ps ps' ks →
    S.urefs = [] → Lowers (S.at Θ) (forallsCtx Γ (param_ids ps) (param_ids ps') ks) b b'
      (propK b) →
    ∀ (B : Int) (env env' : Env), EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT →
      TyOk O Θ env → ∀ r, asmC noGraph O Ps env ps b = some r → asmC G O P env' ps' b' = some r
  hSP : S.isPartial = true
  hF : Funs Ps P S
  hC : Ctors Ps P S
  hG : ∀ f g ks k, S.funs f = some (g, ks, k) → G g = none
  hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
    ∀ ts, S.inlT f = some ts → ts = tparams
  /-- The graph of the applications of function values of the code kind `g` answers only where
  the application halts (as `AppsTruth` of the link). -/
  app : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
    ∀ j B, codesAt CT g C j = some B → B w → ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      VKs S.ctors C ks vs vs' CT → ∃ gg, G g = some gg ∧
        ∀ q, gg (.IntV j :: vs') = .Ok q → ∃ n, fapply noGraph O Ps n w vs ≠ .OutOfFuel
  /-- The code of the interpretation of an uninterpreted function is a constant, and the graph
  of the applications of function values answers it only where the call of the uninterpreted
  function halts. -/
  unint : ∀ f c g, S.unints f = some (c, g) → ∀ ks k, S.apps g = some (ks, k) →
    ∃ gc j, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' CT →
        ∃ gg, G g = some gg ∧
          ∀ q, gg (.IntV j :: vs') = .Ok q → ∃ n, unintEval O Ps n f vs ≠ .OutOfFuel
  /-- The same of an uninterpreted function at its one instance. -/
  unintT : ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∀ ks k, S.apps g = some (ks, k) →
    ∃ gc j, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' CT →
        ∃ gg, G g = some gg ∧
          ∀ q, gg (.IntV j :: vs') = .Ok q → ∃ n, unintEvalAt O Ps n f θ vs ≠ .OutOfFuel
  /-- The quantifiers of the assumptions of the input have a truth (see `QD`). -/
  assumeQ : ∀ {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {p p' a a' : Expr} {k : LK},
    Lowers (S.at Θ) Γ (.PropAssume p a) (.PropAssume p' a') k →
    ∀ (B : Int) (env env' : Env), EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT →
      TyOk O Θ env → QD O Ps env p

/-- What the converse of the lowering needs besides the hypotheses of `lowers_eval`: that the
graphs of the lowered applications and uninterpreted calls only answer where the input halts, and
that the quantifiers of the assumptions of the input have a truth (`QD`). -/
structure BackExtra (G : Graph) (O : Oracle) (Ps P : Program) (S : LSig) (C : Codes)
    (Cd : Id → Value → Prop) (CT : DCodes) : Prop where
  /-- The graph of the applications of function values of the code kind `g` answers only where
  the application halts (as `AppsTruth` of the link). -/
  app : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
    ∀ j B, codesAt CT g C j = some B → B w → ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      VKs S.ctors C ks vs vs' CT → ∃ gg, G g = some gg ∧
        ∀ q, gg (.IntV j :: vs') = .Ok q → ∃ n, fapply noGraph O Ps n w vs ≠ .OutOfFuel
  /-- The code of the interpretation of an uninterpreted function is a constant, and the graph
  of the applications of function values answers it only where the call of the uninterpreted
  function halts. -/
  unint : ∀ f c g, S.unints f = some (c, g) → ∀ ks k, S.apps g = some (ks, k) →
    ∃ gc j, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' CT →
        ∃ gg, G g = some gg ∧
          ∀ q, gg (.IntV j :: vs') = .Ok q → ∃ n, unintEval O Ps n f vs ≠ .OutOfFuel
  /-- The same of an uninterpreted function at its one instance. -/
  unintT : ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∀ ks k, S.apps g = some (ks, k) →
    ∃ gc j, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' CT →
        ∃ gg, G g = some gg ∧
          ∀ q, gg (.IntV j :: vs') = .Ok q → ∃ n, unintEvalAt O Ps n f θ vs ≠ .OutOfFuel
  /-- The quantifiers of the assumptions of the input have a truth (see `QD`). -/
  assumeQ : ∀ {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {p p' a a' : Expr} {k : LK},
    Lowers (S.at Θ) Γ (.PropAssume p a) (.PropAssume p' a') k →
    ∀ (B : Int) (env env' : Env), EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT →
      TyOk O Θ env → QD O Ps env p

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
    (hRef : RefsOk G O Ps C Cd S CT)
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound G O Ps P C Cd S CT)
    (hDk : CT.plain = false → ∀ c, CT.fk c = (S.kinds c).map (fun x => x.2.2))
    (hPS : PartialOk G O Ps P S C Cd CT) (hpS : partialFns Ps = true)
    (hX : BackExtra G O Ps P S C Cd CT) :
    BackHyps G O Ps P S C Cd CT where
  hO := hO
  both := lowers_both hO hF hC hG hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hDk
    (Asm.Le.refl _) Inox.FLocal.asmC_local
    (lowers_asm hO hTW hF hC hG hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hDk hPS
      (dstar noGraph O Ps)).1
    (lowers_asm hO hTW hF hC hG hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hDk hPS
      (dstar noGraph O Ps)).2
  fa := (lowers_asm hO hTW hF hC hG hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hDk hPS
    (dstar noGraph O Ps)).1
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
  app := hX.app
  unint := hX.unint
  unintT := hX.unintT
  assumeQ := hX.assumeQ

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
  exact ⟨_, ‹_›⟩

theorem ok_times_l {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {a b : Expr} {w : Value} (h : fevalA A G O P fuel env (.Times a b) = .Ok w) :
    ∃ w, fevalA A G O P fuel env a = .Ok w := by
  rw [fevalA] at h
  repeat' (split at h <;> try cases h)
  exact ⟨_, ‹_›⟩

theorem ok_stringconcat_l {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {a b : Expr} {w : Value} (h : fevalA A G O P fuel env (.StringConcat a b) = .Ok w) :
    ∃ w, fevalA A G O P fuel env a = .Ok w := by
  rw [fevalA] at h
  repeat' (split at h <;> try cases h)
  exact ok_of_string ‹_›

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
  simp only [h1, ↓reduceIte] at h
  simp only [show ¬ M ≤ 0 by omega, ↓reduceIte]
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

section LowAsm

/-! The lowered side at an assignment `Al` of the truth of quantifiers and assumptions that says
what `asmC` says where it says something (`asmD` at a depth), and that reads only what it
captures. -/

variable {Al : Asm}

theorem toC (hO : O.Sound) (hAl : Al.Le (asmC G O P)) {n : Int} {env : Env} {e : Expr}
    {v : Value} (h : fevalA Al G O P n env e = .Ok v) : feval G O P n env e = .Ok v :=
  (Inox.FMono.feval_mono_allA hO hAl (Int.le_refl n) e env).ok h

theorem toCl (hO : O.Sound) (hAl : Al.Le (asmC G O P)) {n : Int} {env : Env} {es : List Expr}
    {vs : List Value} (h : feval_listA Al G O P n env es = .Ok vs) :
    feval_list G O P n env es = .Ok vs :=
  (Inox.FMono.le_eval_list (A' := asmC G O P) (fun a _ =>
    Inox.FMono.feval_mono_allA hO hAl (Int.le_refl n) a env)).ok h

theorem toCb (hO : O.Sound) (hAl : Al.Le (asmC G O P)) {n : Int} {env : Env} {e : Expr}
    {b : Bool} (h : feval_boolA Al G O P n env e = .Ok b) : feval_bool G O P n env e = .Ok b :=
  (Inox.FMono.le_bool (Inox.FMono.feval_mono_allA hO hAl (Int.le_refl n) e env)).ok h

theorem toCt (hO : O.Sound) (hAl : Al.Le (asmC G O P)) {n : Int} {env : Env} {e : Expr}
    {b : Bool} (h : ftruthA Al G O P n env e = .Ok b) : ftruth G O P n env e = .Ok b :=
  (Inox.FMono.ftruth_mono_allA hO hAl (Int.le_refl n) e env).ok h

theorem feval_bind_offA (hLoc : Inox.FLocal.ALocal Al) {z : Id} {e : Expr}
    (h : occurs_free z e = false) (tys : List TypeBinding) (l : List Binding) (w : Value)
    (n : Int) :
    fevalA Al G O P n (.Env tys (.Binding z w :: l)) e = fevalA Al G O P n (.Env tys l) e := by
  refine (Inox.FLocal.flocal_all hLoc _).1 e (Nat.lt_succ_self _) n tys _ _ ?_
  refine Inox.Local.Agree.of_trim ?_
  rw [Inox.Local.trim_eq, Inox.Local.trim_eq]
  simp only [Inox.Local.tr, h, Bool.false_eq_true, false_and, ite_false]
  refine Inox.Local.tr_seen l fun y hy => ?_
  have hne : y ≠ z := by intro e; subst e; rw [h] at hy; cases hy
  simp [hne, mem_id]

theorem feval_list_bind_offA (hLoc : Inox.FLocal.ALocal Al) {z : Id} (tys : List TypeBinding)
    (l : List Binding) (w : Value) (n : Int) : ∀ {es : List Expr}, occurs_free_exprs z es = false →
      feval_listA Al G O P n (.Env tys (.Binding z w :: l)) es =
        feval_listA Al G O P n (.Env tys l) es
  | [], _ => by simp only [feval_listA]
  | e :: es, h => by
    simp only [occurs_free_exprs, Bool.or_eq_false_iff] at h
    simp only [feval_listA]
    rw [feval_bind_offA hLoc h.1, feval_list_bind_offA hLoc tys l w n h.2]

theorem lets_okA (hLoc : Inox.FLocal.ALocal Al) {b : Expr} {n : Int} {tys : List TypeBinding} :
    ∀ {xs : List Id} {es : List Expr} {vs : List Value} {l : List Binding},
      (∀ x ∈ xs, occurs_free_exprs x es = false) → xs.length = es.length →
      feval_listA Al G O P n (.Env tys l) es = .Ok vs →
      fevalA Al G O P n (.Env tys l) (lets xs es b) =
        fevalA Al G O P n (.Env tys (letEnv xs vs l)) b
  | [], [], vs, l, _, _, h => by
    simp only [feval_listA, Result.Ok.injEq] at h
    subst h; rfl
  | x :: xs, e :: es, vs, l, hf, hl, h => by
    simp only [feval_listA] at h
    split at h
    · next v hv =>
      split at h
      · next ws hws =>
        cases h
        have hfx := hf x (.head _)
        simp only [occurs_free_exprs, Bool.or_eq_false_iff] at hfx
        have hf' : ∀ y ∈ xs, occurs_free_exprs y es = false := fun y hy => by
          have := hf y (.tail _ hy)
          simp only [occurs_free_exprs, Bool.or_eq_false_iff] at this
          exact this.2
        simp only [lets, fevalA, hv, env_bind, letEnv]
        exact lets_okA hLoc hf' (by simpa using hl)
          (by rw [feval_list_bind_offA hLoc tys l v n hfx.2]; exact hws)
      all_goals cases h
    all_goals cases h
  | [], _ :: _, _, _, _, hl, _ | _ :: _, [], _, _, _, hl, _ => by simp at hl

theorem lets_stuckA (hLoc : Inox.FLocal.ALocal Al) {b : Expr} {n : Int}
    {tys : List TypeBinding} :
    ∀ {xs : List Id} {es : List Expr} {l : List Binding},
      (∀ x ∈ xs, occurs_free_exprs x es = false) → xs.length = es.length →
      feval_listA Al G O P n (.Env tys l) es = .Stuck →
      fevalA Al G O P n (.Env tys l) (lets xs es b) = .Stuck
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
      · next hws =>
        exact lets_stuckA hLoc hf' (by simpa using hl)
          (by rw [feval_list_bind_offA hLoc tys l v n hfx.2]; exact hws)
      · cases h
    · next hv => simp only [lets, fevalA, hv]
    · cases h
  | [], _ :: _, _, _, hl, _ | _ :: _, [], _, _, hl, _ => by simp at hl

theorem lets_oofA (hLoc : Inox.FLocal.ALocal Al) {b : Expr} {n : Int} {tys : List TypeBinding} :
    ∀ {xs : List Id} {es : List Expr} {l : List Binding},
      (∀ x ∈ xs, occurs_free_exprs x es = false) → xs.length = es.length →
      feval_listA Al G O P n (.Env tys l) es = .OutOfFuel →
      fevalA Al G O P n (.Env tys l) (lets xs es b) = .OutOfFuel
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
        exact lets_oofA hLoc hf' (by simpa using hl)
          (by rw [feval_list_bind_offA hLoc tys l v n hfx.2]; exact hws)
    · cases h
    · next hv => simp only [lets, fevalA, hv]
  | [], _ :: _, _, _, hl, _ | _ :: _, [], _, _, hl, _ => by simp at hl

theorem lets_list_okA (hLoc : Inox.FLocal.ALocal Al) {xs : List Id} {es : List Expr} {b : Expr}
    {k : LK} {fuel : Int} {env : Env}
    {v : Value} (hf : ∀ x ∈ xs, occurs_free_exprs x es = false) (hl : xs.length = es.length)
    (h : fevalA Al G O P fuel env (peelK k (lets xs es b)) = .Ok v) :
    ∃ vs, feval_listA Al G O P fuel env es = .Ok vs := by
  rcases es with _ | ⟨e0, es0⟩
  · exact ⟨[], by simp only [feval_listA]⟩
  · obtain ⟨x0, xs0, rfl⟩ := List.exists_cons_of_ne_nil (show xs ≠ [] by
      intro h0; simp [h0] at hl)
    cases env with
    | Env tys l =>
    simp only [peelK, lets, peel] at h
    cases hq : feval_listA Al G O P fuel (.Env tys l) (e0 :: es0) with
    | Ok vs => exact ⟨vs, rfl⟩
    | Stuck =>
      have := lets_stuckA hLoc (b := b) hf hl hq
      simp only [lets] at this
      rw [this] at h; cases h
    | OutOfFuel =>
      have := lets_oofA hLoc (b := b) hf hl hq
      simp only [lets] at this
      rw [this] at h; cases h

theorem fapply_mkCloA {h : Id} {gh : List Value → Result Value} (hg : G h = some gh)
    {ps : List Param} (hnd : (param_ids ps).Nodup) (j : Int) {n : Int}
    {vs : List Value} (hlen : (param_ids ps).length = vs.length) (hn : 1 < n) :
    fapplyA Al G O P n (mkClo h ps j) vs = gh (.IntV j :: vs) := by
  obtain ⟨bs, hbs⟩ := bind_all_ok' hlen
  rw [mkClo, fapplyA, dite_eq_right_of_eq_false (eq_false (by omega)), hbs]
  simp only
  rw [fevalA, feval_listA, fevalA]
  simp only
  rw [vars_eval (A := Al) (tys := []) (V := append_env bs [])
    (forall2_imp_mem (bind_lookups hnd hbs) fun _ _ _ h => lookup_append_left h)]
  simp only
  rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hg]

theorem fapply_mkClo_fuelA {h : Id} {ps : List Param} {j : Int} {vs : List Value} {v : Value}
    {n : Int} (hv : fapplyA Al G O P n (mkClo h ps j) vs = .Ok v) : 1 < n := by
  refine Classical.byContradiction fun hn => ?_
  rw [mkClo, fapplyA] at hv
  split at hv
  · cases hv
  · split at hv
    · rw [fevalA] at hv
      split at hv
      · rw [fcallA, dite_eq_left_of_eq_true (eq_true (by omega))] at hv; cases hv
      · cases hv
      · cases hv
    · cases hv
    · cases hv

end LowAsm

theorem bool_matchA (H : BackHyps G O Ps P S C Cd CT) {Al : Asm} (hAl : Al.Le (asmC G O P))
    {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {c c' : Expr}
    (h : Lowers (S.at Θ) Γ c c' .any) {B : Int} {env env' : Env}
    (hΓ : EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT) (hTy : TyOk O Θ env) {N : Int}
    {r : Result Bool} (hr : feval_boolA (asmC noGraph O Ps) noGraph O Ps N env c = r)
    (hne : r ≠ .OutOfFuel) {fuel : Int} {cb : Bool}
    (hl : feval_boolA Al G O P fuel env' c' = .Ok cb) : r = .Ok cb :=
  bool_match H h hΓ hTy hr hne (toCb H.hO hAl hl)

theorem read_backA (H : BackHyps G O Ps P S C Cd CT) {Al : Asm} (hAl : Al.Le (asmC G O P))
    {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {c c' : Expr}
    (h : Lowers (S.at Θ) Γ c c' .any) {B : Int} {env env' : Env}
    (hΓ : EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT) (hTy : TyOk O Θ env)
    (hT : Halts O Ps env c) {fuel : Int} {cb : Bool}
    (hl : feval_boolA Al G O P fuel env' c' = .Ok cb) :
    ∃ N, ∀ f, N ≤ f → feval_boolA (asmC noGraph O Ps) noGraph O Ps f env c = .Ok cb :=
  read_back H h hΓ hTy hT (toCb H.hO hAl hl)

theorem args_backA (H : BackHyps G O Ps P S C Cd CT) {Al : Asm} (hAl : Al.Le (asmC G O P))
    {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {es es' : List Expr} {ks : List LK}
    (ha : Lowers (S.at Θ) Γ (.Tuple es) (.Tuple es') (.tuple ks)) {B : Int} {env env' : Env}
    (hΓ : EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT) (hTy : TyOk O Θ env)
    (hT : Halts O Ps env (.Tuple es)) {fuel : Int} {ws : List Value}
    (hws : feval_listA Al G O P fuel env' es' = .Ok ws) :
    ∃ N, (∀ f, N ≤ f → feval_list noGraph O Ps f env es = .Stuck) ∨
      ∃ vs, (∀ f, N ≤ f → feval_list noGraph O Ps f env es = .Ok vs) ∧
        Has S.kinds Cd (.tuple ks) (.TupleV vs) ∧ VKs S.ctors C ks vs ws CT :=
  args_back H ha hΓ hTy hT (toCl H.hO hAl hws)

theorem val_backA (H : BackHyps G O Ps P S C Cd CT) {Al : Asm} (hAl : Al.Le (asmC G O P))
    {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {a a' : Expr} {k : LK}
    (ha : Lowers (S.at Θ) Γ a a' k) {B : Int} {env env' : Env}
    (hΓ : EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT) (hTy : TyOk O Θ env)
    (hT : Halts O Ps env a) {fuel : Int} {w' : Value}
    (hw : fevalA Al G O P fuel env' a' = .Ok w') :
    ∃ N, (∀ f, N ≤ f → feval noGraph O Ps f env a = .Stuck) ∨
      ∃ w, (∀ f, N ≤ f → feval noGraph O Ps f env a = .Ok w) ∧
        Has S.kinds Cd k w ∧ VK S.ctors C k w w' CT :=
  val_back H ha hΓ hTy hT (toC H.hO hAl hw)

theorem ok_unique_monoA (hO : O.Sound) {Al : Asm} (hAl : Al.Le (asmC G O P)) {env : Env}
    {e : Expr} {f1 f2 : Int} {u v : Value} (h1 : fevalA Al G O P f1 env e = .Ok u)
    (h2 : ∀ f, f2 ≤ f → feval G O P f env e = .Ok v) : u = v :=
  ok_unique_mono hO (toC hO hAl h1) h2


/-- The lowered assignment `Al` says that an assumption holds only where the assumption of the
input holds. -/
def AsBack (G : Graph) (O : Oracle) (Ps P : Program) (S : LSig) (C : Codes)
    (Cd : Id → Value → Prop) (CT : DCodes) (Al : Asm) : Prop :=
  ∀ {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {p p' a a' : Expr} {k : LK},
    Lowers (S.at Θ) Γ (.PropAssume p a) (.PropAssume p' a') k → Lowers (S.at Θ) Γ p p' (propK p) →
    ∀ (B : Int) (env env' : Env), EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT →
      TyOk O Θ env → Al.as env' p' = some true → (asmC noGraph O Ps).as env p = some true

set_option maxHeartbeats 1000000 in
/-- Where a lowered expression has a value with the fuel `m` or less, the expression of the input
halts. -/
theorem lowers_halts (H : BackHyps G O Ps P S C Cd CT) {Al : Asm} (hAl : Al.Le (asmC G O P))
    (hLoc : Inox.FLocal.ALocal Al) (hAs : AsBack G O Ps P S C Cd CT Al) :
    ∀ (m : Nat) {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK},
      Lowers (S.at Θ) Γ e e' k →
      ∀ (B : Int) (env env' : Env), EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT →
        TyOk O Θ env → ∀ (fuel : Int), fuel ≤ m → ∀ v' : Value,
          fevalA Al G O P fuel env' (peelK k e') = .Ok v' → Halts O Ps env e := by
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
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    refine ⟨N0, ?_⟩
    have hR0 := hN0 N0 (by omega)
    clear hN0
    simp only [fevalA, hR0]
    cases r0 <;> noOOF)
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
    have ua := ok_unique_monoA hO hAl hw0 ea
    have ub := ok_unique_monoA hO hAl hw1 eb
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
    have ua := ok_unique_monoA hO hAl hw0 ea
    have ub := ok_unique_monoA hO hAl hw1 eb
    subst ua ub
    have hq := value_eq_back (Q := Ps) (F := (max N0 N1)) hO H.hC.noEq hl
      (eqK_oof hO H.hC.eqKinds H.hC.eqSrc (fun h => vh_eq hO H.hC.ctorInj H.hC.eqKinds H.hC.eqSrc
        H.hC.noEq h) k hk hka hkb ra rb)
    revert hq; cases O.value_eq Ps (max N0 N1) va vb <;> simp)
  case andGuard a a' c' b b' ha hc hb iha ihc ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA, feval_andA] at hv
    split at hv
    · next ab hab =>
      obtain ⟨N0, hN0⟩ := read_backA H hAl ha hΓ hTy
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
            obtain ⟨N2, hN2⟩ := read_backA H hAl hc hΓ hTy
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
            cases r1 <;> simp_all; split <;> simp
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
          have h1 := (Inox.FMono.feval_mono_allA hO hAl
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
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' e' = .Ok w := by lowok
    exact ih Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
  case appTyp t kk k tpt f x' e' es ht hx h ihx ih =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' e' = .Ok w := by lowok
    exact ih Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
  case unintRes f c g t ks k k' tpt tps' tpc es es2 e' hu hg ht ha h iha ih =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' e' = .Ok w := by lowok
    exact ih Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
  case tdSel e e' i c f' fs ks k he hc hf hk ihe =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' e' = .Ok w := by lowok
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
  case unintRefTyp Γ f c g r t xs ks k0 tps' tpc tps2 tpc2 tpt es es' es2 ps' pred m hu hg hr ht
      ha ha2 hp hgn hgl hgt iha iha2 _ =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel] at hv
    rw [fevalA] at hv
    split at hv
    · next b hb =>
      split at hv
      · next hbt =>
        simp only [fevalA] at hv
        split at hv
        · next wl hwl =>
          simp only [feval_listA, fevalA] at hwl
          split at hwl
          · next w0 hw0 =>
            split at hwl
            · next ws hws =>
              cases hwl
              obtain ⟨gc, j, hgc, hgcj, hU⟩ := H.unint f c g hu ks k0 hg
              rw [fcallA] at hv
              split at hv
              · cases hv
              rw [fcallA] at hw0
              split at hw0
              · cases hw0
              rw [hgc] at hw0
              dsimp only at hw0
              rw [hgcj] at hw0
              cases hw0
              have hT : fevalA Al G O P fuel env' (.Tuple es') = .Ok (.TupleV ws) := by
                simp only [fevalA, hws]
              obtain ⟨Na, hsa | ⟨vs, hvs, hHas, hvrs⟩⟩ := args_backA H hAl ha hΓ hTy
                (iha Bf env env' hΓ hTy fuel hfn _ hT) hws
              · exact ⟨Na, by simp [fevalA, hsa Na (Int.le_refl _)]⟩
              obtain ⟨gg, hgg, hq⟩ := hU vs ws hHas hvrs
              rw [hgg] at hv
              obtain ⟨n, hn⟩ := hq v' hv
              refine ⟨max Na n, ?_⟩
              rw [feval_unint hO (hvs (max Na n) (by omega)), ← unintEval_at]
              exact unintAt_ne (n := n) (M := max Na n) hO (by omega) (by rw [unintEval_at]; exact hn)
            · cases hwl
            · cases hwl
          · cases hwl
          · cases hwl
        · cases hv
        · cases hv
      · cases hv
    · cases hv
    · cases hv
  case unintTyp f c g t k0 tpt tpc es e' hu ht h ih =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' e' = .Ok w := by lowok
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
  case strLitS _ =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    exact ⟨0, by simp [fevalA]⟩
  case strConcatS h _ _ ih _ _ =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    exact ih Bf env env' hΓ hTy fuel hfn v' hv
  case substrS h _ ih _ =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    exact ih Bf env env' hΓ hTy fuel hfn v' hv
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
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' b' = .Ok w := by lowok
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
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' b' = .Ok w := by lowok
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
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' b' = .Ok w := by lowok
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
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' b' = .Ok w := by lowok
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
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' b' = .Ok w := by lowok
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
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' b' = .Ok w := by lowok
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
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' b' = .Ok w := by lowok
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
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' b' = .Ok w := by lowok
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
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' b' = .Ok w := by lowok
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
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' b' = .Ok w := by lowok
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
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' b' = .Ok w := by lowok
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
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' b' = .Ok w := by lowok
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
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' b' = .Ok w := by lowok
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
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' b' = .Ok w := by lowok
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
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' b' = .Ok w := by lowok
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
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' b' = .Ok w := by lowok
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
    all_goals simp only [peelK, peel, BvBin.e, fevalA] at hv
    all_goals repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' b' = .Ok w := by lowok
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
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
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
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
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
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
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
    all_goals simp only [peelK, peel, BvUn.e, fevalA] at hv
    all_goals repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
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
      have e0 := bool_matchA H hAl hc hΓ hTy (hN0 N0 (Int.le_refl _)) hr0 hcb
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
      have e0 := bool_matchA H hAl hp hΓ hTy (hN0 N0 (Int.le_refl _)) hr0 hcb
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
    repeat' (split at hv <;> cases hv)
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    refine ⟨N0, ?_⟩
    have hR0 := hN0 N0 (by omega)
    clear hN0
    simp only [fevalA]
    cases r0 <;> noOOF)
  case implies a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    split at hv
    · next cb hcb =>
      obtain ⟨_, hw⟩ := ok_of_bool hcb
      obtain ⟨N0, r0, hr0, hN0⟩ := bool_stable hO
        (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw).choose_spec)
      have e0 := bool_matchA H hAl ha hΓ hTy (hN0 N0 (Int.le_refl _)) hr0 hcb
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
    have hl : feval_boolA Al G O P fuel env' (.BooleanLiteral true) = .Ok true := by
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
    have hl : feval_boolA Al G O P fuel env' (.BooleanLiteral true) = .Ok true := by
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
      have e0 := bool_matchA H hAl ha hΓ hTy (hN0 N0 (Int.le_refl _)) hr0 hcb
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
      have e0 := bool_matchA H hAl ha hΓ hTy (hN0 N0 (Int.le_refl _)) hr0 hcb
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
      obtain ⟨N0, hN0⟩ := read_backA H hAl ha hΓ hTy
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
      obtain ⟨N0, hN0⟩ := read_backA H hAl ha hΓ hTy
        (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ (ok_of_bool hnb).choose_spec).choose_spec) hnb
      have hA := fun f hf => not_read (hN0 f hf)
      cases nb
      · simp only [Bool.false_eq_true, dite_false] at hv
        split at hv
        · next bb hbb =>
          obtain ⟨N1, hN1⟩ := read_backA H hAl hb hΓ hTy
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
      obtain ⟨N0, hN0⟩ := read_backA H hAl hc hΓ hTy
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
      obtain ⟨N0, hN0⟩ := read_backA H hAl hc hΓ hTy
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
      obtain ⟨N0, hN0⟩ := read_backA H hAl ha hΓ hTy
        (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ (ok_of_bool hab).choose_spec).choose_spec) hab
      cases ab
      · exact ⟨N0, not_ne (by simp [fevalA, hN0 N0 (Int.le_refl _)])⟩
      · simp only [dite_true] at hv
        split at hv
        · next bb hbb =>
          obtain ⟨N1, hN1⟩ := read_backA H hAl hb hΓ hTy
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
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' b' = .Ok w := by lowok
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
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' b' = .Ok w := by lowok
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
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' b' = .Ok w := by lowok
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
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' b' = .Ok w := by lowok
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
    all_goals simp only [peelK, peel, BvBin.e, fevalA] at hv
    all_goals repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' b' = .Ok w := by lowok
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
    all_goals simp only [peelK, peel, BvBin.e, fevalA] at hv
    all_goals repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' b' = .Ok w := by lowok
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
    all_goals simp only [peelK, peel, BvUn.e, fevalA] at hv
    all_goals repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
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
    all_goals simp only [peelK, peel, BvUn.e, fevalA] at hv
    all_goals repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    refine ⟨N0, ?_⟩
    have hR0 := hN0 N0 (by omega)
    clear hN0
    simp only [BvUn.e, fevalA, hR0]
    cases r0 <;> noOOF)
  case narrowSigned a a' u v ha hw hv iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    refine ⟨N0, ?_⟩
    have hR0 := hN0 N0 (by omega)
    clear hN0
    simp only [fevalA, hR0]
    cases r0 <;> noOOF)
  case narrowSignedW a a' u v ha hv hvu iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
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
    all_goals simp only [peelK, peel, BvBin.e, fevalA] at hv
    all_goals repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' b' = .Ok w := by lowok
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
    all_goals simp only [peelK, peel, BvUn.e, fevalA] at hv
    all_goals repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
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
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' e' = .Ok w := by lowok
    exact ih Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
  case neutralSigned e e' w n o hn h ih =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    cases o
    all_goals simp only [peelK, peel, BvBin.e, fevalA] at hv
    all_goals repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' e' = .Ok w := by lowok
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
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' e' = .Ok w := by lowok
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
    repeat' (split at hv <;> cases hv)
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    refine ⟨N0, ?_⟩
    have hR0 := hN0 N0 (by omega)
    clear hN0
    simp only [fevalA]
    cases r0 <;> noOOF)
  case int2bvSigned a a' w ha iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> cases hv)
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    refine ⟨N0, ?_⟩
    have hR0 := hN0 N0 (by omega)
    clear hN0
    simp only [fevalA]
    cases r0 <;> noOOF)
  case bv2int a a' ha iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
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
      have hr := hAs (Lowers.propAssume hp ha) hp Bf env env' hΓ hTy hp'
      obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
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
      have e0 := bool_matchA H hAl hc hΓ hTy (hN0 N0 (Int.le_refl _)) hr0 hcb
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
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' b' = .Ok w := by lowok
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
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' b' = .Ok w := by lowok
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
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' e' = .Ok w := by lowok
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
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' e' = .Ok w := by lowok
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
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' b' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [fevalA]
    cases r0 <;> cases r1 <;> noOOF)
  case concatNil a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel] at hv
    rw [fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' b' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    refine ⟨(max N0 N1), ?_⟩
    have hR0 := hN0 (max N0 N1) (by omega)
    clear hN0
    have hR1 := hN1 (max N0 N1) (by omega)
    clear hN1
    simp only [fevalA]
    cases r0 <;> cases r1 <;> noOOF)
  case strLen a a' ha iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> cases hv)
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    refine ⟨N0, ?_⟩
    have hR0 := hN0 N0 (by omega)
    clear hN0
    simp only [fevalA]
    cases r0 <;> noOOF)
  case substr a a' b b' c c' ha hb hc iha ihb ihc =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    all_goals (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' b' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihb Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    obtain ⟨_, hw2⟩ : ∃ w, fevalA Al G O P fuel env' c' = .Ok w := by lowok
    obtain ⟨N2, r2, hr2, hN2⟩ := halts_stable hO
      (ihc Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw2).choose_spec)
    refine ⟨(max (max N0 N1) N2), ?_⟩
    have hR0 := hN0 (max (max N0 N1) N2) (by omega)
    clear hN0
    have hR1 := hN1 (max (max N0 N1) N2) (by omega)
    clear hN1
    have hR2 := hN2 (max (max N0 N1) N2) (by omega)
    clear hN2
    simp only [fevalA]
    cases r0 <;> cases r1 <;> cases r2 <;> noOOF)
  case plusZeroReal a a' b b' d hd ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel] at hv
    rw [fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' b' = .Ok w := by lowok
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
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' b' = .Ok w := by lowok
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
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' b' = .Ok w := by lowok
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
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' e' = .Ok w := by lowok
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
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' e' = .Ok w := by lowok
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
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' e' = .Ok w := by lowok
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
    intro Bf env env' hΓ hTy fuel hfn v' hv
    obtain ⟨tparams, params, params', body, body', hFS, hFP, hnd, hl1, hl2, hlow⟩ :=
      H.hF f g ks k0 hf
    simp only [peelK, peel, fevalA] at hv
    split at hv
    · next ws hws =>
      have hT : fevalA Al G O P fuel env' (.Tuple es') = .Ok (.TupleV ws) := by
        simp only [fevalA, hws]
      obtain ⟨N0, hst | ⟨vs, hvs, hHas, hvrs⟩⟩ := args_backA H hAl ha hΓ hTy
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
    rw [dite_eq_right_of_eq_false (eq_false (by omega)), hbs]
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
    rw [dite_eq_right_of_eq_false (eq_false (by omega)), hbs]
    dsimp only
    simp only [trim_vars, sort_bindings]
    rw [hN1 _ (by omega)]
    exact hr1
  case unintRef f c g r xs ks k0 tps' tpc es es' pred p' m hu hg hr ha hp hnp hug iha =>
    exact absurd hnp (by simp [LSig.at, hSP])
  case unintRefGuard f c g r xs ks k0 tps' tpc es es' pred p' m ts hu hg hr ha hp hnp hug iha =>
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
          rw [fcallA] at hv
          split at hv
          · cases hv
          obtain ⟨Nf, hst | ⟨w, hwN, hHasf, hrf⟩⟩ := val_backA H hAl hf hΓ hTy
            (ihf Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec) hw0
          · exact ⟨Nf, by simp [fevalA, hst Nf (Int.le_refl _)]⟩
          have hT : fevalA Al G O P fuel env' (.Tuple es') = .Ok (.TupleV ws) := by
            simp only [fevalA, hws]
          obtain ⟨Na, hsa | ⟨vs, hvs, hHas, hvrs⟩⟩ := args_backA H hAl ha hΓ hTy
            (iha Bf env env' hΓ hTy fuel hfn _ hT) hws
          · refine ⟨max Nf Na, ?_⟩
            simp [fevalA, hwN (max Nf Na) (by omega), hsa (max Nf Na) (by omega)]
          cases hHasf with
          | code hcd =>
          by_cases hcl : ∃ ps b env0, w = .ClosureV ps b env0
          · obtain ⟨ps, b, env0, rfl⟩ := hcl
            obtain ⟨j, B0, rfl, hj, hB⟩ := vk_code_clo hrf
            obtain ⟨gg, hgg, hq⟩ := H.app g ks k0 hg _ hcd j B0 hj hB vs ws hHas hvrs
            rw [hgg] at hv
            obtain ⟨n, hn⟩ := hq v' hv
            refine ⟨max (max Nf Na) n, ?_⟩
            simp only [fevalA, hwN (max (max Nf Na) n) (by omega),
              hvs (max (max Nf Na) n) (by omega)]
            exact apply_ne hO (by omega) hn
          · -- a value that isn't a closure gets stuck when it is applied
            refine ⟨max Nf Na, ?_⟩
            simp only [fevalA, hwN (max Nf Na) (by omega), hvs (max Nf Na) (by omega)]
            cases w with
            | ClosureV ps b env0 => exact absurd ⟨ps, b, env0, rfl⟩ hcl
            | _ => simp [fapplyA]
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
        obtain ⟨Nf, hst | ⟨w, hwN, hHasf, hrf⟩⟩ := val_backA H hAl hf hΓ hTy
          (ihf Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hcl).choose_spec) hcl
        · exact ⟨Nf, by simp [fevalA, hst Nf (Int.le_refl _)]⟩
        have hT : fevalA Al G O P fuel env' (.Tuple es') = .Ok (.TupleV ws) := by
          simp only [fevalA, hws]
        obtain ⟨Na, hsa | ⟨vs, hvs, hHas, hvrs⟩⟩ := args_backA H hAl ha hΓ hTy
          (iha Bf env env' hΓ hTy fuel hfn _ hT) hws
        · refine ⟨max Nf Na, ?_⟩
          simp [fevalA, hwN (max Nf Na) (by omega), hsa (max Nf Na) (by omega)]
        cases hHasf with
        | fn hcd =>
        obtain ⟨j, qs, hr, rfl, hnd, hlen⟩ := hrf
        have hl := vks_length hvrs
        have h1 := fapply_mkClo_fuelA hv
        by_cases hcl : ∃ ps b env0, w = .ClosureV ps b env0
        · obtain ⟨ps, b, env0, rfl⟩ := hcl
          cases hr with
          | code hj hb =>
          obtain ⟨gg, hgg, hq⟩ := H.app h0 ks k0 hg _ hcd j _ hj hb vs ws hHas hvrs
          rw [fapply_mkCloA hgg hnd j (by omega) h1] at hv
          obtain ⟨n, hn⟩ := hq v' hv
          refine ⟨max (max Nf Na) n, ?_⟩
          simp only [fevalA, hwN (max (max Nf Na) n) (by omega),
            hvs (max (max Nf Na) n) (by omega)]
          exact apply_ne hO (by omega) hn
        · -- a value that isn't a closure gets stuck when it is applied
          refine ⟨max Nf Na, ?_⟩
          simp only [fevalA, hwN (max Nf Na) (by omega), hvs (max Nf Na) (by omega)]
          cases w with
          | ClosureV ps b env0 => exact absurd ⟨ps, b, env0, rfl⟩ hcl
          | _ => simp [fapplyA]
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
          obtain ⟨gc, j, hgc, hgcj, hU⟩ := H.unint f c g hu ks k0 hg
          rw [fcallA] at hv
          split at hv
          · cases hv
          rw [fcallA] at hw0
          split at hw0
          · cases hw0
          rw [hgc] at hw0
          dsimp only at hw0
          rw [hgcj] at hw0
          cases hw0
          have hT : fevalA Al G O P fuel env' (.Tuple es') = .Ok (.TupleV ws) := by
            simp only [fevalA, hws]
          obtain ⟨Na, hsa | ⟨vs, hvs, hHas, hvrs⟩⟩ := args_backA H hAl ha hΓ hTy
            (iha Bf env env' hΓ hTy fuel hfn _ hT) hws
          · exact ⟨Na, by simp [fevalA, hsa Na (Int.le_refl _)]⟩
          obtain ⟨gg, hgg, hq⟩ := hU vs ws hHas hvrs
          rw [hgg] at hv
          obtain ⟨n, hn⟩ := hq v' hv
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
          obtain ⟨gc, j, hgc, hgcj, hU⟩ := H.unintT f θ c g hu ks k0 hg
          rw [fcallA] at hv
          split at hv
          · cases hv
          rw [fcallA] at hw0
          split at hw0
          · cases hw0
          rw [hgc] at hw0
          dsimp only at hw0
          rw [hgcj] at hw0
          cases hw0
          have hT : fevalA Al G O P fuel env' (.Tuple es') = .Ok (.TupleV ws) := by
            simp only [fevalA, hws]
          obtain ⟨Na, hsa | ⟨vs, hvs, hHas, hvrs⟩⟩ := args_backA H hAl ha hΓ hTy
            (iha Bf env env' hΓ hTy fuel hfn _ hT) hws
          · exact ⟨Na, by simp [fevalA, hsa Na (Int.le_refl _)]⟩
          obtain ⟨gg, hgg, hq⟩ := hU vs ws hHas hvrs
          rw [hgg] at hv
          obtain ⟨n, hn⟩ := hq v' hv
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
    all_goals try (cases hv)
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
    all_goals try (cases hv)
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
    all_goals try (cases hv)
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
    all_goals try (cases hv)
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
    all_goals try (cases hv)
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
    all_goals try (cases hv)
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
    simp only [peelK, peel, fevalA] at hv
    split at hv
    all_goals try (cases hv)
    (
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
    simp only [peelK, peel, fevalA] at hv
    split at hv
    all_goals try (cases hv)
    (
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
    simp only [peelK, peel, fevalA] at hv
    split at hv
    all_goals try (cases hv)
    (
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
    simp only [peelK, peel, fevalA] at hv
    split at hv
    all_goals try (cases hv)
    (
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
    simp only [peelK, peel, fevalA] at hv
    split at hv
    all_goals try (cases hv)
    (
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
    simp only [peelK, peel, fevalA] at hv
    split at hv
    all_goals try (cases hv)
    (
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
    simp only [peelK, peel, fevalA] at hv
    split at hv
    all_goals try (cases hv)
    (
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
    simp only [peelK, peel, fevalA] at hv
    split at hv
    all_goals try (cases hv)
    (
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
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' t' = .Ok w := by lowok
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
    simp only []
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
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' t' = .Ok w := by lowok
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
    simp only []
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
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' b' = .Ok w := by lowok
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
    simp only []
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
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' b' = .Ok w := by lowok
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
    simp only []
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
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' b' = .Ok w := by lowok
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
    simp only []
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
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' b' = .Ok w := by lowok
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
    simp only []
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
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' b' = .Ok w := by lowok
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
    simp only []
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
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' b' = .Ok w := by lowok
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
    simp only []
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
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iha Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' b' = .Ok w := by lowok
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
    simp only []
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
    obtain ⟨vs, hvs⟩ := lets_list_okA hLoc hfr hl hv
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
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by revert hv; cases fevalA Al G O P fuel env' a' <;> simp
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
    simp only []
    obtain ⟨hka, va', ra, -⟩ := (both _ ha).1 Bf env env' hΓ hTy _ (Int.self_le_toNat _) va hR0
    obtain ⟨ys, hy, -⟩ := so_insert hO (fuel := F) (backDom H hok) (xs := []) (by simp) ⟨_, lk_vh hka ra⟩
    simp [set_elems, hy])
  case setAdd t t' a a' e hok ht ha iht iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    simp only [peelK, peel, fevalA] at hv
    repeat' (split at hv <;> try cases hv)
    (
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' t' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iht Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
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
    simp only []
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
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' t' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (iht Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' a' = .Ok w := by lowok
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
    simp only []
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
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' m' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (ihm Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' x' = .Ok w := by lowok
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
    simp only []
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
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' m' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (ihm Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' x' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihx Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    obtain ⟨_, hw2⟩ : ∃ w, fevalA Al G O P fuel env' y' = .Ok w := by lowok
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
    simp only []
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
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' m' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (ihm Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' x' = .Ok w := by lowok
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
    simp only []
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
    obtain ⟨_, hw0⟩ : ∃ w, fevalA Al G O P fuel env' m' = .Ok w := by lowok
    obtain ⟨N0, r0, hr0, hN0⟩ := halts_stable hO
      (ihm Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw0).choose_spec)
    obtain ⟨_, hw1⟩ : ∃ w, fevalA Al G O P fuel env' x' = .Ok w := by lowok
    obtain ⟨N1, r1, hr1, hN1⟩ := halts_stable hO
      (ihx Bf env env' hΓ hTy fuel hfn _ (peel_ok _ hw1).choose_spec)
    obtain ⟨_, hw2⟩ : ∃ w, fevalA Al G O P fuel env' y' = .Ok w := by lowok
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
    simp only []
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
    obtain ⟨vs, hvs⟩ := lets_list_okA hLoc hfr hl hv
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
    obtain ⟨vs', hvs'⟩ := lets_list_okA hLoc hfr hl hv
    cases env' with
    | Env tys' l' =>
    have hv2 : fevalA Al G O P fuel (.Env tys' (letEnv xs vs' l'))
        (.Assume J (.ADT c' tps' (xs.map .Variable))) = .Ok v' := by
      rw [← lets_okA hLoc hfr hl hvs']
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
      have hu := ok_unique_monoA hO hAl (show fevalA Al G O P fuel (.Env tys' l') (.Tuple es') = .Ok (.TupleV vs')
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
  case unintRefLet f c g r r' xs ys ks k0 tps' tpc es es' pred p' m hu hg hr ha hy hl hfr hp hug iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    obtain ⟨gc, j, hgc, hgcj, hU⟩ := H.unint f c g hu ks k0 hg
    cases env' with
    | Env tys' l' =>
    simp only [List.nodup_cons] at hy
    simp only [peelK] at hv
    rw [peel_lets (by simp only [peel])] at hv
    cases hes : feval_listA Al G O P fuel (.Env tys' l') es' with
    | Stuck => rw [lets_stuckA hLoc hfr hl hes] at hv; cases hv
    | OutOfFuel => rw [lets_oofA hLoc hfr hl hes] at hv; cases hv
    | Ok ws =>
    rw [lets_okA hLoc hfr hl hes] at hv
    have hln := list_length hes
    have hlk := letEnv_lookups (l := l') (vs := ws) hy.2 (by omega)
    simp only [fevalA, feval_listA,
      vars_eval (A := Al) (G := G) (O := O) (P := P) (n := fuel) (tys := tys') hlk] at hv
    by_cases hfu : fuel ≤ 0
    · rw [fcallA, dite_eq_left_of_eq_true (eq_true hfu)] at hv
      simp at hv
    have ec : ∀ tenv, fcallA Al G O P fuel c tpc tenv [] = gc [] := by
      intro tenv; rw [fcallA, dite_eq_right_of_eq_false (eq_false hfu), hgc]
    simp only [ec] at hv
    split at hv
    · next q hq =>
      split at hq
      · next wl hwl =>
        split at hwl
        · next w0 hw0 =>
          cases hwl
          rw [hgcj] at hw0
          cases hw0
          have hT : fevalA Al G O P fuel (.Env tys' l') (.Tuple es') = .Ok (.TupleV ws) := by
            simp only [fevalA, hes]
          obtain ⟨Na, hsa | ⟨vs, hvs, hHas, hvrs⟩⟩ := args_backA H hAl ha hΓ hTy
            (iha Bf env _ hΓ hTy fuel hfn _ hT) hes
          · exact ⟨Na, by simp [fevalA, hsa Na (Int.le_refl _)]⟩
          obtain ⟨gg, hgg, hq'⟩ := hU vs ws hHas hvrs
          rw [fcallA, dite_eq_right_of_eq_false (eq_false hfu), hgg] at hq
          obtain ⟨n, hn⟩ := hq' q hq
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
  case unintRefGuardLet f c g r r' xs ys ks k0 tps' tpc es es' pred p' m ts hu hg hr ha hy hl hfr hp hug iha =>
    intro Bf env env' hΓ hTy fuel hfn v' hv
    obtain ⟨gc, j, hgc, hgcj, hU⟩ := H.unint f c g hu ks k0 hg
    cases env' with
    | Env tys' l' =>
    simp only [List.nodup_cons] at hy
    simp only [peelK] at hv
    rw [peel_lets (by simp only [peel])] at hv
    cases hes : feval_listA Al G O P fuel (.Env tys' l') es' with
    | Stuck => rw [lets_stuckA hLoc hfr hl hes] at hv; cases hv
    | OutOfFuel => rw [lets_oofA hLoc hfr hl hes] at hv; cases hv
    | Ok ws =>
    rw [lets_okA hLoc hfr hl hes] at hv
    have hln := list_length hes
    have hlk := letEnv_lookups (l := l') (vs := ws) hy.2 (by omega)
    simp only [fevalA, feval_listA,
      vars_eval (A := Al) (G := G) (O := O) (P := P) (n := fuel) (tys := tys') hlk] at hv
    by_cases hfu : fuel ≤ 0
    · rw [fcallA, dite_eq_left_of_eq_true (eq_true hfu)] at hv
      simp at hv
    have ec : ∀ tenv, fcallA Al G O P fuel c tpc tenv [] = gc [] := by
      intro tenv; rw [fcallA, dite_eq_right_of_eq_false (eq_false hfu), hgc]
    simp only [ec] at hv
    split at hv
    · next q hq =>
      split at hq
      · next wl hwl =>
        split at hwl
        · next w0 hw0 =>
          cases hwl
          rw [hgcj] at hw0
          cases hw0
          have hT : fevalA Al G O P fuel (.Env tys' l') (.Tuple es') = .Ok (.TupleV ws) := by
            simp only [fevalA, hes]
          obtain ⟨Na, hsa | ⟨vs, hvs, hHas, hvrs⟩⟩ := args_backA H hAl ha hΓ hTy
            (iha Bf env _ hΓ hTy fuel hfn _ hT) hes
          · exact ⟨Na, by simp [fevalA, hsa Na (Int.le_refl _)]⟩
          obtain ⟨gg, hgg, hq'⟩ := hU vs ws hHas hvrs
          rw [fcallA, dite_eq_right_of_eq_false (eq_false hfu), hgg] at hq
          obtain ⟨n, hn⟩ := hq' q hq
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

/-- Where a lowered expression has a value at a lowered truth of assumptions `Al`, the expression
of the input has a value, which it lowers to. -/
theorem lowers_backA (H : BackHyps G O Ps P S C Cd CT) {Al : Asm} (hAl : Al.Le (asmC G O P))
    (hLoc : Inox.FLocal.ALocal Al) (hAs : AsBack G O Ps P S C Cd CT Al) {Θ : List (Id × Ty)}
    {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK} (h : Lowers (S.at Θ) Γ e e' k)
    {B : Int} {env env' : Env} (hΓ : EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT)
    (hTy : TyOk O Θ env) {m : Int} {w : Value} (hv : fevalA Al G O P m env' e' = .Ok w) :
    ∃ n v, feval noGraph O Ps n env e = .Ok v ∧ Has S.kinds Cd k v ∧ VK S.ctors C k v w CT := by
  obtain ⟨u, hu⟩ := peel_ok e' hv
  obtain ⟨N, r, hr, hN⟩ := halts_stable H.hO
    (lowers_halts H hAl hLoc hAs m.toNat h B env env' hΓ hTy m (Int.self_le_toNat m) u hu)
  cases r with
  | OutOfFuel => exact absurd rfl hr
  | Stuck =>
    obtain ⟨m0, hm0⟩ := H.stuck h B env env' hΓ hTy N (hN N (Int.le_refl _))
    have h1 := hm0 (max m m0) (by omega)
    have h2 := (Inox.FMono.feval_mono_allA H.hO hAl (show m ≤ max m m0 by omega)
      (peelK k e') env').ok hu
    rw [h1] at h2
    cases h2
  | Ok v =>
    have hvN := hN (max N 0) (by omega)
    obtain ⟨hHas, v', hVK, B', -, hB'⟩ := (H.both (max N 0).toNat h).1 B env env' hΓ hTy
      (max N 0) (by omega) v hvN
    have hw : w = v' := ok_unique_monoA H.hO hAl hv (fun f hf => hB' f (by omega))
    subst hw
    exact ⟨max N 0, v, hvN, hHas, hVK⟩

/-- A lowered operand that isn't a proposition holds or fails as the operand of the input does. -/
theorem truth_leaf (H : BackHyps G O Ps P S C Cd CT) {Al : Asm} (hAl : Al.Le (asmC G O P))
    (hLoc : Inox.FLocal.ALocal Al) (hAs : AsBack G O Ps P S C Cd CT Al) {Θ : List (Id × Ty)}
    {Γ : Id → Option (Expr × LK)} {e e' : Expr} (hf : Inox.FMono.propForm e = false)
    (h : Lowers (S.at Θ) Γ e e' (propK e))
    {B : Int} {env env' : Env} (hΓ : EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT)
    (hTy : TyOk O Θ env) {m : Int} {b : Bool} (hb : ftruthA Al G O P m env' e' = .Ok b) :
    ∃ n, ftruth noGraph O Ps n env e = .Ok b := by
  have hk : propK e = .prim := by simp [propK, hf]
  rw [hk] at h
  -- the value of the lowered operand is that of the input, which is primitive
  have back : ∀ w, fevalA Al G O P m env' e' = .Ok w →
      ∃ n, feval noGraph O Ps n env e = .Ok w ∧ IsPrim w = true := by
    intro w hw
    obtain ⟨n, v, hv, hHas, hVK⟩ := lowers_backA H hAl hLoc hAs h hΓ hTy hw
    cases hHas with
    | prim hp =>
    rw [vk_primLike_eq (by rfl) hp hVK]
    exact ⟨n, hv, hp⟩
  by_cases hf' : Inox.FMono.propForm e' = false
  · rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hf'] at hb
    cases hw : fevalA Al G O P m env' e' with
    | Ok w =>
      rw [hw] at hb
      obtain ⟨n, hn, hp⟩ := back w hw
      cases w <;> simp [Inox.FMono.leafT, IsPrim] at hb hp
      subst hb
      exact ⟨n, Inox.FMono.ftruth_of_bool hn⟩
    | Stuck => rw [hw] at hb; cases hb
    | OutOfFuel => rw [hw] at hb; cases hb
  · -- a lowered proposition evaluates to a proposition, which isn't primitive
    have hw : ∃ t penv, fevalA Al G O P m env' e' = .Ok (.PropV t penv) := by
      cases e' <;> simp [Inox.FMono.propForm] at hf' <;> exact ⟨_, _, by rw [fevalA]⟩
    obtain ⟨t, penv, hw⟩ := hw
    obtain ⟨n, -, hp⟩ := back _ hw
    simp [IsPrim] at hp

theorem flat_prop {t : Expr} {es : List Expr} (h : flat t = some es) :
    Inox.FMono.propForm t = false := by
  cases t <;> first | rfl | (simp [flat] at h)

theorem setArgs_prop {t : Expr} {es : List Expr} (h : setArgs t = some es) :
    Inox.FMono.propForm t = false := by
  cases t <;> first | rfl | (simp [setArgs] at h)

set_option maxHeartbeats 4000000 in
/-- A proposition of the input lowers to a proposition, of the kind `any`. -/
theorem lowers_prop {S : LSig} {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK}
    (h : Lowers S Γ e e' k) :
    Inox.FMono.propForm e = true → k = .any ∧ Inox.FMono.propForm e' = true := by
  induction h
  all_goals intro hpf
  all_goals try first
    | (simp [Inox.FMono.propForm] at hpf; done)
    | exact ⟨rfl, rfl⟩
    | (cases ‹BvBin› <;> simp [BvBin.e, Inox.FMono.propForm] at hpf; done)
    | (cases ‹BvUn› <;> simp [BvUn.e, Inox.FMono.propForm] at hpf)
    | (cases ‹FpCmp› <;> simp [FpCmp.expr, Inox.FMono.propForm] at hpf)
    | (cases ‹FPClass› <;> simp [fpClassExpr, Inox.FMono.propForm] at hpf)
    | (cases ‹FpU› <;> simp [FpU.expr, Inox.FMono.propForm] at hpf)
    | (cases ‹FpB› <;> simp [FpB.expr, Inox.FMono.propForm] at hpf)
    | (cases ‹FpRU› <;> simp [FpRU.expr, Inox.FMono.propForm] at hpf)
    | (cases ‹FpRB› <;> simp [FpRB.expr, Inox.FMono.propForm] at hpf)
    | (cases ‹RoundingMode› <;> simp [rmExpr, Inox.FMono.propForm] at hpf)
    | (rw [flat_prop ‹flat _ = some _›] at hpf; cases hpf)
    | (rw [setArgs_prop ‹setArgs _ = some _›] at hpf; cases hpf)
    | (rw [‹Inox.FMono.propForm _ = false›] at hpf; cases hpf)
    | (have h2 := ‹Inox.FMono.propForm _ = true → _ ∧ _› hpf
       simp [Inox.FMono.propForm] at h2
       done)
  case weaken k1 k2 h1 hs ih =>
    obtain ⟨rfl, h2⟩ := ih hpf
    cases k2 <;> simp [Sub] at hs ⊢
    exact h2

theorem leaf_or_any {k : LK} {e : Expr} (hk : k = propK e) :
    (Inox.FMono.propForm e = false ∧ k = .prim) ∨ (Inox.FMono.propForm e = true ∧ k = .any) := by
  unfold propK at hk
  split at hk
  · next hn => exact .inr ⟨hn, hk⟩
  · next hn => exact .inl ⟨by simpa using hn, hk⟩

theorem ftruth_up (hO : O.Sound) {n n' : Int} {env : Env} {e : Expr} {b : Bool}
    (h : ftruth noGraph O Ps n env e = .Ok b) (hn : n ≤ n') :
    ftruth noGraph O Ps n' env e = .Ok b :=
  (Inox.FMono.ftruth_mono_allA hO (Asm.Le.refl _) hn e env).ok h

set_option maxHeartbeats 4000000 in
/-- Where a lowered proposition holds or fails at a lowered truth of assumptions `Al`, the
proposition of the input does, when its quantifiers have a truth (`QD`). -/
theorem truth_back (H : BackHyps G O Ps P S C Cd CT) {Al : Asm} (hAl : Al.Le (asmC G O P))
    (hLoc : Inox.FLocal.ALocal Al) (hAs : AsBack G O Ps P S C Cd CT Al) {Θ : List (Id × Ty)}
    {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK} (h : Lowers (S.at Θ) Γ e e' k) :
    k = propK e → ∀ (B : Int) (env env' : Env), EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT →
      TyOk O Θ env → QD O Ps env e → ∀ (m : Int) (b : Bool), ftruthA Al G O P m env' e' = .Ok b →
        ∃ n, ftruth noGraph O Ps n env e = .Ok b := by
  have hO := H.hO
  have h0 := h
  induction h
  all_goals intro hk B env env' hΓ hTy hq m b hft
  all_goals try first
    | (refine truth_leaf H hAl hLoc hAs ?_ (hk ▸ h0) hΓ hTy hft; simp [Inox.FMono.propForm]; done)
  -- the rules of a generic input: an input that isn't a proposition is an operand; one that is
  -- has the kind `any`, which these rules don't give
  all_goals try first
    | (rcases leaf_or_any hk with ⟨hpf, -⟩ | ⟨hpt, hk'⟩
       · exact truth_leaf H hAl hLoc hAs hpf (hk ▸ h0) hΓ hTy hft
       · first
           | (cases hk'; done)
           | (have h2 := (lowers_prop h0 hpt).2
              simp [Inox.FMono.propForm] at h2
              done)
           | (rw [setArgs_prop ‹setArgs _ = some _›] at hpt; cases hpt))
  case weaken k1 k2 h1 hs ih =>
    rcases leaf_or_any hk with ⟨hpf, -⟩ | ⟨hpt, -⟩
    · exact truth_leaf H hAl hLoc hAs hpf (hk ▸ h0) hΓ hTy hft
    · refine ih h1 ?_ B env env' hΓ hTy hq m b hft
      rw [(lowers_prop h1 hpt).1]
      simp [propK, hpt]
  case forallQ ps ps' ks bd bd' hT hnr hbd ihb =>
    cases hq with
    | leaf hf => simp [Inox.FMono.propForm] at hf
    | forall_ hne =>
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hne
    have h2 := H.fa hT hnr hbd B env env' hΓ hTy r hr
    simp only [ftruthA] at hft
    split at hft
    · next r' hr' =>
      cases hft
      have h3 := hAl.1 _ _ _ _ hr'
      rw [h2] at h3
      cases h3
      exact ⟨0, by simp [ftruthA, hr]⟩
    · cases hft
  case propNot a a' ha iha =>
    cases hq with
    | leaf hf => simp [Inox.FMono.propForm] at hf
    | not hqa =>
    simp only [ftruthA] at hft
    split at hft
    · next b0 hb0 =>
      cases hft
      obtain ⟨n, hn⟩ := iha ha rfl B env env' hΓ hTy hqa m b0 hb0
      exact ⟨n, by simp [ftruthA, hn]⟩
    · cases hft
    · cases hft
  case propImplies a a' c c' ha hc iha ihc =>
    cases hq with
    | leaf hf => simp [Inox.FMono.propForm] at hf
    | impl hqa hqc =>
    simp only [ftruthA] at hft
    split at hft
    · next b0 hb0 =>
      obtain ⟨n1, hn1⟩ := iha ha rfl B env env' hΓ hTy hqa m b0 hb0
      split at hft
      · next hbt =>
        obtain ⟨n2, hn2⟩ := ihc hc rfl B env env' hΓ hTy hqc m b hft
        refine ⟨max n1 n2, ?_⟩
        simp [ftruthA, ftruth_up hO hn1 (Int.le_max_left n1 n2),
          ftruth_up hO hn2 (Int.le_max_right n1 n2), hbt]
      · next hbt =>
        cases hft
        exact ⟨n1, by simp [ftruthA, hn1, hbt]⟩
    · cases hft
    · cases hft
  case propEquals a a' c c' ha hc iha ihc =>
    cases hq with
    | leaf hf => simp [Inox.FMono.propForm] at hf
    | eq hqa hqc =>
    simp only [ftruthA] at hft
    split at hft
    · next b0 hb0 =>
      obtain ⟨n1, hn1⟩ := iha ha rfl B env env' hΓ hTy hqa m b0 hb0
      split at hft
      · next b1 hb1 =>
        cases hft
        obtain ⟨n2, hn2⟩ := ihc hc rfl B env env' hΓ hTy hqc m b1 hb1
        refine ⟨max n1 n2, ?_⟩
        simp [ftruthA, ftruth_up hO hn1 (Int.le_max_left n1 n2),
          ftruth_up hO hn2 (Int.le_max_right n1 n2)]
      · cases hft
      · cases hft
    · cases hft
    · cases hft
  case propIf c c' a a' d d' hc ha hd ihc iha ihd =>
    cases hq with
    | leaf hf => simp [Inox.FMono.propForm] at hf
    | ite hqc hqa hqd =>
    simp only [ftruthA] at hft
    split at hft
    · next b0 hb0 =>
      obtain ⟨n1, hn1⟩ := ihc hc rfl B env env' hΓ hTy hqc m b0 hb0
      split at hft
      · next hbt =>
        obtain ⟨n2, hn2⟩ := iha ha rfl B env env' hΓ hTy hqa m b hft
        refine ⟨max n1 n2, ?_⟩
        simp [ftruthA, ftruth_up hO hn1 (Int.le_max_left n1 n2),
          ftruth_up hO hn2 (Int.le_max_right n1 n2), hbt]
      · next hbt =>
        obtain ⟨n2, hn2⟩ := ihd hd rfl B env env' hΓ hTy hqd m b hft
        refine ⟨max n1 n2, ?_⟩
        simp [ftruthA, ftruth_up hO hn1 (Int.le_max_left n1 n2),
          ftruth_up hO hn2 (Int.le_max_right n1 n2), hbt]
    · cases hft
    · cases hft
  case propAndNil =>
    exact ⟨0, by simp only [ftruthA, ftruth_allA] at hft ⊢; exact hft⟩
  case propAndCons a a' es es' ha hr iha ihr =>
    cases hq with
    | leaf hf => simp [Inox.FMono.propForm] at hf
    | andCons hqa hqr =>
    simp only [ftruthA, ftruth_allA] at hft
    split at hft
    · next b0 hb0 =>
      obtain ⟨n1, hn1⟩ := iha ha rfl B env env' hΓ hTy hqa m b0 hb0
      split at hft
      · next hbt =>
        obtain ⟨n2, hn2⟩ := ihr hr rfl B env env' hΓ hTy hqr m b (by simp only [ftruthA]; exact hft)
        refine ⟨max n1 n2, ?_⟩
        have hn2' := ftruth_up hO hn2 (Int.le_max_right n1 n2)
        simp only [ftruthA] at hn2'
        simp [ftruthA, ftruth_allA, ftruth_up hO hn1 (Int.le_max_left n1 n2), hbt, hn2']
      · next hbt =>
        cases hft
        exact ⟨n1, by simp [ftruthA, ftruth_allA, hn1, hbt]⟩
    · cases hft
    · cases hft
  case propOrNil =>
    exact ⟨0, by simp only [ftruthA, ftruth_anyA] at hft ⊢; exact hft⟩
  case propOrCons a a' es es' ha hr iha ihr =>
    cases hq with
    | leaf hf => simp [Inox.FMono.propForm] at hf
    | orCons hqa hqr =>
    simp only [ftruthA, ftruth_anyA] at hft
    split at hft
    · next b0 hb0 =>
      obtain ⟨n1, hn1⟩ := iha ha rfl B env env' hΓ hTy hqa m b0 hb0
      split at hft
      · next hbt =>
        cases hft
        exact ⟨n1, by simp [ftruthA, ftruth_anyA, hn1, hbt]⟩
      · next hbt =>
        obtain ⟨n2, hn2⟩ := ihr hr rfl B env env' hΓ hTy hqr m b (by simp only [ftruthA]; exact hft)
        refine ⟨max n1 n2, ?_⟩
        have hn2' := ftruth_up hO hn2 (Int.le_max_right n1 n2)
        simp only [ftruthA] at hn2'
        simp [ftruthA, ftruth_anyA, ftruth_up hO hn1 (Int.le_max_left n1 n2), hbt, hn2']
    · cases hft
    · cases hft

/-- The lowered truth of assumptions of any depth says that an assumption holds only where the
assumption of the input holds: by induction on the depth, with `truth_back` at each node. -/
theorem asBack_depth (H : BackHyps G O Ps P S C Cd CT) :
    ∀ d : Depth, AsBack G O Ps P S C Cd CT (asmD G O P d) := by
  intro d
  induction d with
  | zero =>
    unfold AsBack
    intro Θ Γ p p' a a' k h hp B env env' hΓ hTy hp'
    simp [asmD] at hp'
  | node g ih =>
    unfold AsBack
    intro Θ Γ p p' a a' k h hp B env env' hΓ hTy hp'
    obtain ⟨m, hm⟩ := Inox.FMono.asmD_node_as_inv hp'
    rw [Inox.FLocal.ftruth_capture (Inox.FLocal.asmD_local _)] at hm
    obtain ⟨n, hn⟩ := truth_back H (Inox.FMono.asmD_le_asmC H.hO _) (Inox.FLocal.asmD_local _)
      (ih (capture env' p') [] p' []) hp rfl B env env' hΓ hTy (H.assumeQ h B env env' hΓ hTy) m
      true hm
    exact (Inox.FMono.asmC_as_iff H.hO).2 ⟨n, hn⟩

theorem asBack_asmC (H : BackHyps G O Ps P S C Cd CT) : AsBack G O Ps P S C Cd CT (asmC G O P) :=
  asBack_depth H (dstar G O P)

/-- Where a lowered expression has a value, the expression of the input has one, under partial
functions: it halts (`lowers_halts`), and doesn't get stuck, where the lowered one would
(`BackHyps.stuck`). Its value relates to the lowered one by `lowers_eval`. -/
theorem lowers_back (H : BackHyps G O Ps P S C Cd CT) {Θ : List (Id × Ty)}
    {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK} (h : Lowers (S.at Θ) Γ e e' k)
    {B : Int} {env env' : Env} (hΓ : EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT)
    (hTy : TyOk O Θ env) {m : Int} {v' : Value} (hv : feval G O P m env' e' = .Ok v') :
    ∃ n v, feval noGraph O Ps n env e = .Ok v ∧ Has S.kinds Cd k v ∧ VK S.ctors C k v v' CT :=
  lowers_backA H (Asm.Le.refl _) Inox.FLocal.asmC_local (asBack_asmC H) h hΓ hTy hv

end Back

end Inox.Lowered
