/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.GuardLink
import Inox.Lowered.Check

/-!
# The typing guards of a link

Where the functions of the input are partial, the lowering of an expression evaluates as the
expression does where that has a value (`lowers_eval0`), and gets stuck where it does
(`lowers_stuck0`): the hypotheses `LowEval` and `LowStuck` of `typingGuards_of`, which the link
discharges with its interpretations of the functions of the query.
-/

namespace Inox.Joined

open Inox.Semantics
open Inox.Lowered

variable {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {C : Codes}
  {Cd : Id → Value → Prop} {CT : DCodes}

/-- The typing symbols of `guardsOf` agree with their guards, under the hypotheses of the
lowering of partial functions. -/
theorem typingGuards_lowers (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hF : Funs Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f g ks k, S.funs f = some (g, ks, k) → G g = none)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' CT →
        ∀ fuel r, fapply noGraph O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.ctors C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hUnT : ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∀ fuel vs r,
      unintEvalAt O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hLam : ∀ c ps b h n caps, S.lams c = some (ps, b, h, n, caps) → ∀ env,
      env_types env = [] → capture env (.Lambda ps b) = env → LamPath O Ps S ps b env →
        (∀ p ∈ caps, ∃ w fuel, fcall G O P fuel p.2 [] [] [] = .Ok w ∧
        lookup_var (env_vars env) p.1 = .Ok w) →
      ∀ vs, List.Forall₂ (fun p w => lookup_var (env_vars env) p.1 = .Ok w ∧ ∃ i, w = .IntV i) (S.lamArgs c) vs →
      Has S.kinds Cd (.fn h n) (.ClosureV ps b env) ∧ ∃ j B ps', codesAt CT h C j = some B ∧
        B (.ClosureV ps b env) ∧ (param_ids ps').Nodup ∧ (param_ids ps').length = n ∧
        ∃ gc, G c = some gc ∧ gc vs = .Ok (mkClo h ps' j))
    (hLamC : ∀ c ps b h, S.lamsC c = some (ps, b, h) → ∀ env,
      env_types env = [] → capture env (.Lambda ps b) = env → LamPath O Ps S ps b env →
      ∀ vs, List.Forall₂ (fun p v => ∃ w, lookup_var (env_vars env) p.1 = .Ok w ∧
        LamArgV S C Cd c p.1 w v) (S.lamArgs c) vs →
        List.Forall₂ (fun p v => ∀ w, lookup_var (env_vars env) p.1 = .Ok w → LamCT CT S c p.1 w v)
          (S.lamArgs c) vs →
      Has S.kinds Cd (.code h) (.ClosureV ps b env) ∧ ∃ j B, codesAt CT h C j = some B ∧
        B (.ClosureV ps b env) ∧ ∃ gc, G c = some gc ∧ gc vs = .Ok (.IntV j))
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : ∀ f xs r pred, S.urefs.lookup f = some (xs, r, pred) → ∀ c g ks k,
      S.unints f = some (c, g) → S.apps g = some (ks, k) → ∀ fuel vs v,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      unintEval O Ps fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval noGraph O Ps fuel0 (.Env [] (.Binding r v :: bs)) pred = .Ok (.BoolV true))
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound G O Ps P C Cd S CT)
    (hNT : NoTP S Ps) (hDk : CT.plain = false → ∀ c, CT.fk c = (S.kinds c).map (fun x => x.2.2)) (hPS : PartialOk G O Ps P S C Cd CT) (hpS : partialFns Ps = true)
    (hS0 : S.tenv = [])
    {D D' : List Data} (hD : Inox.Bridge.DataOk D) (hF' : Inox.Bridge.FoData D)
    {K : Id → Option Id} {C' : Codes} {tys : List (Id × LK × Ty)}
    (hTG : ∀ g g0 k T, tys.find? (·.1 == g) = some (g0, k, T) →
      G g = some (typingGS D' O Ps K C' (.Env [] []) k T))
    (lc : List Param → Expr → Option Id) (Ss : List Inox.Bridge.Sig) :
    Inox.Rules.TypingGuards G O P D Ss (guardsOf S lc (fkOf Ps) D Ss tys) :=
  typingGuards_of (C := C) (Cd := Cd) (CT := CT) hO hTW
    (fun h B env env' hE hT fuel v hv => by
      obtain ⟨-, v', hvk, B', -, hev⟩ := lowers_eval0 hO hTW hF hC hG hApp hUn hUnT hLam hLamC hInl
        hRef hMerge hBase hNT hDk hPS hS0 fuel.toNat h B env env' hE hT fuel (Int.self_le_toNat fuel) v hv
      exact ⟨v', hvk, max fuel B', fun f hf => hev f hf⟩)
    (fun h B env env' hE hT fuel hs => lowers_stuck0 hO hTW hF hC hG hApp hUn hUnT hLam hLamC hInl
        hRef hMerge hBase hNT hDk hPS hpS hS0 h hE hT hs)
    hD hF' hTG lc Ss

end Inox.Joined
