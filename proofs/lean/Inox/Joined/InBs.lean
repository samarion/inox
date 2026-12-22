/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Foralls

/-!
# The solution of the input that a link carries

The graph of the query answers the typing symbols whose types mention variables of the input
(`Link.tysD`) at the values that a solution of the input gives them. The link carries this solution
(`Link.inBs`), which no check reads (`linkCheckAt_inBs`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Logos

/-- The link with the solution `bs` of the input that it carries. -/
def Link.withInBs (L : Link) (bs : List Binding) : Link := { L with inBs := bs }

section
variable (R : InputRead) (r : TermSteps) (L : Link) (bs : List Binding)

theorem withInBs_inBs : (L.withInBs bs).inBs = bs := rfl

theorem sig_inBs : (L.withInBs bs).sig R = L.sig R := rfl

theorem ctx_inBs : (L.withInBs bs).ctx R = L.ctx R := rfl

theorem wkeys_inBs : (L.withInBs bs).wkeys R = L.wkeys R := rfl

theorem refinements_inBs : (L.withInBs bs).refinements R = L.refinements R := rfl

theorem freeBodies_inBs : freeBodies R r (L.withInBs bs) = freeBodies R r L := rfl

theorem linkProgram_inBs : linkProgram R r (L.withInBs bs) = linkProgram R r L := rfl

theorem falseQ_inBs (S : LSig) (D : List Data) (Sq : List Sig) (Γt : List (Id × Ty))
    (τok : TypGuards) (cg : List (Ty × Id)) (ω : List (Id × Id)) :
    falseQ S R (L.withInBs bs) D Sq Γt τok cg ω = falseQ S R L D Sq Γt τok cg ω := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    funext Γ Δ e b'
    unfold falseQ
    simp only [ih]
    rfl

theorem pathsTo_inBs (S : LSig) (Γ : Id → Option (Expr × LK)) :
    ∀ n e, pathsTo R (L.withInBs bs) S Γ n e = pathsTo R L S Γ n e
  | 0, _ => rfl
  | n + 1, e => by
    unfold pathsTo
    simp only [pathsTo_inBs S Γ n]
    rfl

theorem unfTypingOk_inBs (Γ : Id → Option (Expr × LK)) :
    ∀ (n : Nat) (es : Expr) (T : Ty) (κ : Option (Id × List Param)) (a : Expr),
      unfTypingOk R (L.withInBs bs) Γ n es T κ a = unfTypingOk R L Γ n es T κ a
  | 0, _, _, _, _ => rfl
  | n + 1, es, T, κ, a => by
    have ih : unfTypingOk R (L.withInBs bs) Γ n = unfTypingOk R L Γ n := by
      funext es T κ a; exact unfTypingOk_inBs Γ n es T κ a
    unfold unfTypingOk
    simp only [ih]
    rfl

theorem typGuards_inBs : typGuards R (L.withInBs bs) = typGuards R L := by
  funext Γ x T g; simp only [typGuards, unfTypingOk_inBs]

theorem setTypingAsm_inBs (Γs : List (Id × Ty)) :
    setTypingAsm R (L.withInBs bs) Γs = setTypingAsm R L Γs := rfl

theorem typedAsm_inBs (Γs : List (Id × Ty)) :
    typedAsm R (L.withInBs bs) Γs = typedAsm R L Γs := by
  funext a
  unfold typedAsm pathTypedAsm witTypedAsm depTypedAsm pathTypedIn
  simp only [pathsTo_inBs, unfTypingOk_inBs, setTypingAsm_inBs]
  rfl

theorem typedAsmsOk_inBs (Γs : List (Id × Ty)) (ok : Expr → Bool) (n : Nat) :
    typedAsmsOk R (L.withInBs bs) Γs ok n = typedAsmsOk R L Γs ok n := by
  induction n with
  | zero => funext q; rfl
  | succ n ih =>
    funext q
    cases q <;> simp only [typedAsmsOk, typedAsm_inBs, ih]

theorem strippedOk_inBs (Γs : List (Id × Ty)) (ok : Expr → Bool) :
    strippedOk R (L.withInBs bs) Γs ok = strippedOk R L Γs ok := by
  funext q; simp only [strippedOk, typedAsm_inBs]

theorem lowerOkW_inBs (M : List (Id × List Ty × Id)) :
    lowerOkW R r (L.withInBs bs) M = lowerOkW R r L M := rfl

theorem guardOk_inBs : guardOk R r (L.withInBs bs) = guardOk R r L := by
  funext q
  unfold guardOk
  simp only [typGuards_inBs, typedAsm_inBs]
  rfl

theorem guardOkN_inBs : ∀ n, guardOkN R r (L.withInBs bs) n = guardOkN R r L n
  | 0 => by funext g; simp only [guardOkN, guardOk_inBs]
  | n + 1 => by funext g; simp only [guardOkN, guardOk_inBs, guardOkN_inBs n]

theorem truth_inBs (y : Id) : (L.withInBs bs).truth R r y = L.truth R r y := by
  unfold Link.truth
  simp only [wkeys_inBs]
  rfl

theorem truthVarOf_inBs : truthVarOf R r (L.withInBs bs) = truthVarOf R r L := by
  funext e e'
  unfold truthVarOf
  simp only [truth_inBs]

theorem truthDefOk_inBs : truthDefOk R r (L.withInBs bs) = truthDefOk R r L := by
  funext q
  unfold truthDefOk truthDef
  simp only [truth_inBs, sig_inBs, ctx_inBs, linkProgram_inBs, typGuards_inBs]
  rfl

theorem plowR_inBs : plowR R r (L.withInBs bs) = plowR R r L := by
  funext q q'
  unfold plowR
  simp only [falseQ_inBs, typGuards_inBs, guardOkN_inBs, truthVarOf_inBs]
  rfl

theorem plowOk_inBs : plowOk R r (L.withInBs bs) = plowOk R r L := by
  funext q
  unfold plowOk
  simp only [plowR_inBs]

theorem branchesOk_inBs (F A M Q p σ) (cs : List Constructor) :
    ∀ e, branchesOk F A M (L.withInBs bs) Q p σ cs e = branchesOk F A M L Q p σ cs e := by
  induction cs with
  | nil => intro; rfl
  | cons c cs ih => intro e; cases c; simp only [branchesOk, ih]; rfl

theorem typFnsCheck_inBs : typFnsCheck R r (L.withInBs bs) = typFnsCheck R r L := by
  have h : typFnOk R (L.withInBs bs) = typFnOk R L := by
    funext Q M A; unfold typFnOk typFnEntryOk; simp only [branchesOk_inBs]; rfl
  unfold typFnsCheck
  rw [h]
  rfl

theorem holdOf_inBs : holdOf R r (L.withInBs bs) = holdOf R r L := by
  funext q
  unfold holdOf
  simp only [sig_inBs, ctx_inBs, linkProgram_inBs, typGuards_inBs]
  rfl

theorem witsAt_inBs : witsAt R r (L.withInBs bs) = witsAt R r L := by
  unfold witsAt
  simp only [holdOf_inBs, wkeys_inBs]
  rfl

/-- No check reads the solution of the input that the link carries. -/
theorem linkCheckAt_inBs : linkCheckAt R r (L.withInBs bs) = linkCheckAt R r L := by
  unfold linkCheckAt linkCheckWith qArms
  simp only [sig_inBs, ctx_inBs, wkeys_inBs, refinements_inBs, freeBodies_inBs, linkProgram_inBs,
    lowerOkW_inBs, plowOk_inBs, typGuards_inBs, typedAsmsOk_inBs, strippedOk_inBs, typFnsCheck_inBs,
    holdOf_inBs, truthDefOk_inBs]
  rfl

end

end Inox.Joined
