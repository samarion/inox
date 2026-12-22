/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Witnesses
import Inox.Joined.Operands

/-!
# Negated quantifiers over propositions

A quantifier of the input that fails, whose body is a proposition with extensional equalities of
function values, is lowered to an expression of the query that doesn't hold in the reading `QF`
(`falseQ`): its parameters are the variables of the query that witness them (as `falseCheck`),
and its body is lowered as `plowN` lowers propositions that fail. Inside the quantifier, the
lambdas that capture its parameters are named by constants of the query that are functions of
the witnesses (`Link.la`, `lamSubW`).
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false

open Inox.Semantics Inox.Bridge Inox.Lowered

/-- What the base check of `falseQ` lowers: a Boolean expression, or the negation of one, to
the expression of the query with the constants of lambdas read as calls. -/
def falseB (S : LSig) (L : Link) (Γ : Id → Option (Expr × LK)) (e b' : Expr) : Bool :=
  lowersCheck S 1000 [] Γ e (lamSubW L true b') .prim ||
  match e with
  | .PropNot p =>
    Inox.Simplified.boolShaped 1000 p && lowersCheck S 1000 [] Γ (.Not p) (lamSubW L true b') .prim
  | _ => false

/-- The conclusions of the implications of `e`, in turn: the propositions inside it whose
quantifiers `wits` gives witnesses of. -/
def wpath : Expr → List Expr
  | .PropImplies _ r => r :: wpath r
  | .PropOr ps => ps.attach.flatMap fun ⟨p, _⟩ => p :: wpath p
  | .PropAnd ps => ps.attach.flatMap fun ⟨p, _⟩ => p :: wpath p
  | _ => []

/-- Whether `e`, where it is false, is lowered to `b'`, which then doesn't hold in the reading
`QF`, where the parameters of its quantifiers are the variables of the query that witness them
(`ω`). The guard of a quantifier may be the typings of its parameters, which `τok` checks
(`typedGuardsOk`). The declared types of the variables in scope are `Δ`. -/
def falseQ (S : LSig) (R : InputRead) (L : Link) (D : List Data) (Sq : List Sig)
    (Γt : List (Id × Ty)) (τok : TypGuards) (cg : List (Ty × Id)) (ω : List (Id × Id)) :
    Nat → (Id → Option (Expr × LK)) → (Id → Option Ty) → Expr → Expr → Bool
  | 0, _, _, _, _ => false
  | n + 1, Γ, Δ, e, b' => falseB S L Γ e b' ||
    (match e with
    | .Forall ps body => falseQ S R L D Sq Γt τok cg ω n (wctx Γ cg ω ps)
        (declTy R.program (declParams ps) Δ) body b'
    | _ => false) ||
    (match b' with
    | .Implies (.BooleanLiteral true) b'' => falseQ S R L D Sq Γt τok cg ω n Γ Δ e b''
    | _ => false) ||
    (match e, b' with
    | .Forall ps body, .Implies τ b'' => [wctx Γ cg ω ps, wctxD S Γ cg ω ps].any fun Γ' =>
      typedGuardsOk τok Γ' ps τ && falseQ S R L D Sq Γt τok cg ω n Γ'
        (declTy R.program (declParams ps) Δ) body b''
    | _, _ => false) ||
    plowN S PCtx.plain (fun _ e e' => lowersCheck S 1000 [] Γ e (lamSubW L true e') .prim)
      (fun _ e' b'' => falseB S L Γ e' b'' ||
        (wpath e).any (exprEq 1000 e') && falseQ S R L D Sq Γt τok cg ω n Γ Δ e' b'')
      (fun _ => false) (fun _ => false) (fun _ => fkR S R L true D Sq Γt Γ Δ)
      (fun _ => fkR S R L true D Sq Γt Γ Δ) 1000 Γ e b'

end Inox.Joined
