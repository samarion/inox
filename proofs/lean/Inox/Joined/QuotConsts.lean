/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Applications
public import Inox.Lowered.QuotientConsts
import all Inox.Semantics

@[expose] public section


/-!
# The constant maps of the query

A free function of the query that constant maps are lowered to calls of (`Link.cs`) has, on a graph
that answers it with `constG`, values of its type, the same SMT value on arguments with the same SMT
values (`graphTy_constG`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge

/-- **The graph of a function that constant maps are lowered to has values of its type**, the same SMT
values on arguments with the same SMT values. -/
theorem graphTy_constG [FunTyping] {G : Graph} {D : List Data} {s : Sig} {K V : Ty} (hF : FoData D)
    (hk : (kind D (.MapType K V)).isSome = true) (hp : s.params.map Prod.snd = [V])
    (hr : s.ret = .MapType K V) (hG : G s.name = some (Inox.Lowered.constG K V)) :
    GraphTy G D s := by
  refine ⟨_, hG, ?_⟩
  rw [hp, hr]
  intro vs v hvs hv
  match vs, hvs with
  | [v0], .cons h0 .nil =>
    simp only [Inox.Lowered.constG] at hv
    cases hv
    have hfr := fragTy_of_kind hF hk
    refine ⟨⟨erase_frag hfr.1, erase_frag hfr.2.1, hfr.1, hfr.2.1, hfr.2.2, h0, by simp [HasEs]⟩,
      fun vs' v' hvs' heq hv' => ?_⟩
    match vs', hvs' with
    | [v1], .cons _ .nil =>
      simp only [Inox.Lowered.constG] at hv'
      cases hv'
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at heq
      simp only [trV, trEs, heq]

end Inox.Joined
