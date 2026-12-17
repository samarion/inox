/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.LowersBoth
import Inox.Lowered.Total

namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim FunIn)

section Evaluation
variable {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig}

/-- The conclusion of `lowers_stuck` is false, whatever the programs, the graph, the assignment
and the signature: a let whose variable the lowering drops (`Lowers.letDrop`) gets stuck on its
value, which the expression that it is lowered to never evaluates. The same goes for every rule
that drops or replaces an operand that can get stuck: an error lowered to a value
(`Lowers.error`), a component of a constructed tuple selected while another one gets stuck
(`Lowers.tupleSel`), the arguments of an inlined call or a beta-reduced application that its body
doesn't read (`Lowers.inline`, `Lowers.inlineAt`, `Lowers.beta`, `Lowers.betaInl`), and the sum
`a + 0` of a value `a` that isn't a number (`Lowers.plusZeroId`). So `lowers_stuck` only holds
where its hypotheses can't. -/
theorem not_lowers_stuck {A : Asm} {C : Codes} {Cd : Id → Value → Prop} (x : Id)
    (hS : S.isPartial = false) :
    ¬ ∀ (n : Nat) {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK},
      Lowers (S.at Θ) Γ e e' k →
      ∀ (B : Int) (env env' : Env), EnvOk G O P S.ctors C S.kinds Cd B Γ env env' →
        TyOk O Θ env ∧ LamTy S env → ∀ (fuel : Int), fuel ≤ n →
          fevalA A noGraph O Ps fuel env e = .Stuck →
            ∃ m : Int, feval G O P m env' e' = .Stuck := by
  intro h
  obtain ⟨m, hm⟩ := h 0 (Θ := []) (Γ := fun _ => none)
    (Lowers.letDrop (x := x) (a := .Error) (Lowers.int 0) fun h => by
      simp [LSig.at, hS] at h) 0 (.Env [] []) (.Env [] [])
    (fun _ _ _ hx => by simp at hx) ⟨tyOk_nil _ _, .inl rfl⟩ 0 (Int.le_refl _)
    (by rw [fevalA]; simp only [fevalA])
  rw [fevalA] at hm
  cases hm

/-- A lowered expression gets stuck where the expression does, with enough fuel: the instances
that the quantifiers of the input skip are skipped by the lowered ones too.

This is false as stated (`not_lowers_stuck`): it holds only of the lowerings that evaluate every
operand of the input that can get stuck, and of graphs that get stuck where the applications that
they answer do. -/
theorem lowers_stuck {A : Asm} (hO : O.Sound) (hF : Funs Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f g ks k, S.funs f = some (g, ks, k) → G g = none)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' →
        ∀ fuel r, fapply noGraph O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.ctors C k r r' ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hUnT : ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∀ fuel vs r,
      unintEvalAt O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hLam : ∀ c ps b h n caps, S.lams c = some (ps, b, h, n, caps) → ∀ env,
      env_types env = [] → capture env (.Lambda ps b) = env →
        (∀ p ∈ caps, ∃ w fuel, fcall G O P fuel p.2 [] [] [] = .Ok w ∧
        lookup_var (env_vars env) p.1 = .Ok w) →
      ∀ vs, List.Forall₂ (fun p w => lookup_var (env_vars env) p.1 = .Ok w ∧ ∃ i, w = .IntV i) (S.lamArgs c) vs →
      Has S.kinds Cd (.fn h n) (.ClosureV ps b env) ∧ ∃ j B ps', C j = some B ∧
        B (.ClosureV ps b env) ∧ (param_ids ps').Nodup ∧ (param_ids ps').length = n ∧
        ∃ gc, G c = some gc ∧ gc vs = .Ok (mkClo h ps' j))
    (hLamC : ∀ c ps b h, S.lamsC c = some (ps, b, h) → ∀ env,
      env_types env = [] → capture env (.Lambda ps b) = env →
      ∀ vs, List.Forall₂ (fun p v => ∃ w, lookup_var (env_vars env) p.1 = .Ok w ∧
          LamArgV S C Cd c p.1 w v) (S.lamArgs c) vs →
      Has S.kinds Cd (.code h) (.ClosureV ps b env) ∧ ∃ j B, C j = some B ∧
        B (.ClosureV ps b env) ∧ ∃ gc, G c = some gc ∧ gc vs = .Ok (.IntV j))
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : ∀ f xs r pred, S.urefs.lookup f = some (xs, r, pred) → ∀ c g ks k,
      S.unints f = some (c, g) → S.apps g = some (ks, k) → ∀ fuel vs v,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      unintEval O Ps fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval noGraph O Ps fuel0 (.Env [] (.Binding r v :: bs)) pred = .Ok (.BoolV true))
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound G O Ps P C Cd S) (hNT : NoTP S Ps)
    (hAle : A.Le (asmC noGraph O Ps))
    (hA : ∀ {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {ps ps' : List Param}
      {ks : List LK} {b b' : Expr}, PrimPs Θ ps ps' ks →
      S.urefs = [] → Lowers (S.at Θ) (forallsCtx Γ (param_ids ps) (param_ids ps') ks) b b'
        (propK b) →
      ∀ (B : Int) (env env' : Env), EnvOk G O P S.ctors C S.kinds Cd B Γ env env' →
        TyOk O Θ env ∧ LamTy S env → ∀ r, A env ps b = some r →
          asmC G O P env' ps' b' = some r)
    (hAs : ∀ {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {p p' : Expr},
      Lowers (S.at Θ) Γ p p' (propK p) →
      ∀ (B : Int) (env env' : Env), EnvOk G O P S.ctors C S.kinds Cd B Γ env env' →
        TyOk O Θ env ∧ LamTy S env → ∀ r, A.as env p = some r →
          (asmC G O P).as env' p' = some r) :
    ∀ (n : Nat) {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK},
      Lowers (S.at Θ) Γ e e' k →
      ∀ (B : Int) (env env' : Env), EnvOk G O P S.ctors C S.kinds Cd B Γ env env' →
        TyOk O Θ env ∧ LamTy S env → ∀ (fuel : Int), fuel ≤ n →
          fevalA A noGraph O Ps fuel env e = .Stuck → ∃ m : Int, feval G O P m env' e' = .Stuck := by
  sorry

end Evaluation

end Inox.Lowered
