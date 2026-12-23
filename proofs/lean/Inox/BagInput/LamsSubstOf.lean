/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.BagInput.CheckFns
import Inox.CmpGround

/-!
# The bodies of lambdas with type parameters under substitutions

`LamsCert.Subst` asks, of each entry of a certificate of lambdas with type parameters, what
`LamSubst` asks: the type of the body at a substitution `σ`, under any table of instances, is the
image of its type at `[]` (`lamSubst_of`, from `TypeOfSubst.type_of_at_subst`), and the encoded body
has at the encoded substitution the encoding of that type (from `TypeOfSubst.type_of_at_subst_exists`
and `erase_subst_enc`).

What it takes:
- the functions and constructors of both programs mention only their own type parameters
  (`TypeOfSubst.closedCheck`);
- the instances of the uninterpreted functions of the encoded input mention no type parameters
  (`groundSigs`), so that a substitution keeps them;
- the comparisons that the type checker makes in the encoded body, and in the bodies of the instances
  that it calls, pass at the encoded substitution (`LamEncCmp`), where the body is typed at `σ`.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input Inox.Joined

/-- The uninterpreted functions of `U` have types without type parameters. -/
def groundSigs (U : InterpSigs) : Bool :=
  U.all fun (_, us, ts, u) => noTPs us && noTPs ts && noTP u

theorem noTPs_mem : ∀ {ts : List Ty}, noTPs ts = true → ∀ t ∈ ts, noTP t = true
  | [], _, _, h => by cases h
  | t :: ts, h, x, hx => by
    simp only [noTPs, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact noTPs_mem h.2 x hx

/-- Instances of functions next to the instances of uninterpreted functions without type parameters
mention no type parameters in their instances of uninterpreted functions. -/
theorem ground_of {G : List Inst} {U : InterpSigs} (hG : G.all isInstance = true) (hU : groundSigs U = true) :
    TypeOfSubst.Ground (G ++ sigInsts U) := by
  intro f us ts u hm
  rcases List.mem_append.1 hm with hm | hm
  · have := List.all_eq_true.1 hG _ hm; simp [isInstance] at this
  · obtain ⟨⟨f', us', ts', u'⟩, hm', he⟩ := List.mem_map.1 hm
    simp only [Inst.Interp.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    have := List.all_eq_true.1 hU _ hm'
    simp only [Bool.and_eq_true] at this
    exact ⟨noTPs_mem this.1.1, noTPs_mem this.1.2, this.2⟩

/-- The instances of functions that `relInstsOk` accepts, next to the instances of uninterpreted
functions with typed interpretations, are within a table that `instances_ok` accepts. -/
theorem within_of_rel {P : Program} {U : InterpSigs} {G : List Inst} (hU : Interped P U)
    (h : relInstsOk P U G = true) : ∃ ga, TypeOfSubst.Within P (G ++ sigInsts U) ga := by
  obtain ⟨ga, hga, hm, -⟩ := instsOk_complete hU h
  refine ⟨ga, ⟨hga, hm, fun g us ts u hi => ?_⟩⟩
  simp only [relInstsOk, Bool.and_eq_true] at h
  rcases List.mem_append.1 hi with hi | hi
  · exact instances_ok_mem h.2 _ hi
  · obtain ⟨⟨f', us', ts', u'⟩, -, he⟩ := List.mem_map.1 hi
    cases he

/-- The context of the body of an entry is `TypeOfSubst.bodyCtx`. -/
theorem lamBodyCtx_eq (sub ps ctx : List Param) : lamBodyCtx sub ps ctx = TypeOfSubst.bodyCtx sub ps ctx := rfl

/-- What `LamSubst` asks of the comparisons of the encoded body of an entry `(ps, b, ctx)` with the
certificate `c`: where the body is typed at a declared substitution `σ` under some table of instances,
the comparisons that the type checker makes in the encoded body under `Ge` at `[]`, and in the bodies of
the instances of `Ge`, pass at the encoded substitution. -/
def LamEncCmp (N : Bags.Names) (Pi Pe : Program) (Ge : List Inst) (ps : List Param) (b : Expr)
    (ctx : List Param) (c : LamCert) : Prop :=
  ∀ σ : List Param, declared_params (program_sorts Pi) σ = true → ∀ gt0 U, instances_ok Pi gt0 gt0 = true →
    type_of Pi gt0 σ (lamBodyCtx σ ps ctx) b = some U →
    TypeOfSubst.cmpE Pe Ge [] (encParams N σ) (lamBodyCtx [] c.ps' (encParams N ctx)) c.body' = true ∧
      TypeOfSubst.BodiesCmp Pe Ge (encParams N σ)

section
variable {N : Bags.Names} {Pi Pe : Program} {Gi Ge Gia Gea : List Inst}

/-- **The body of an entry keeps its type under substitutions** (`LamSubst`), where both tables are
within tables of instances, both programs are closed (`closedCheck`), the encoded program declares the
encodings of declared types, and the comparisons of the encoded body pass at the encoded
substitutions (`LamEncCmp`). -/
theorem lamSubst_of (hcl : TypeOfSubst.closedCheck Pi = true) (hcle : TypeOfSubst.closedCheck Pe = true)
    (hwi : TypeOfSubst.Within Pi Gi Gia) (hgi : TypeOfSubst.Ground Gi)
    (hwe : TypeOfSubst.Within Pe Ge Gea) (hge : TypeOfSubst.Ground Ge)
    (hD : ∀ t, declared_type (program_sorts Pi) t = true → declared_type (program_sorts Pe) (encTy N t) = true)
    {ps : List Param} {b : Expr} {ctx : List Param} {c : LamCert} (hsub : c.sub = [])
    (ht : lamTypedCheck N Pi Gi Pe Ge [(.LambdaEntry ps b ctx, c)] = true)
    (hE : LamEncCmp N Pi Pe Ge ps b ctx c) :
    LamSubst N Pi Pe Gi ps b ctx c := by
  intro U0 hU0 σ
  have hrel : ∀ gt0 U, instances_ok Pi gt0 gt0 = true → type_of Pi gt0 σ (lamBodyCtx σ ps ctx) b = some U →
      U = erase (subst_type σ U0) := fun gt0 U hok0 hU =>
    (TypeOfSubst.type_of_at_subst hwi.sigOk hwi.arity hwi.interpOk hgi hok0 hcl hU0 hU).1
  refine ⟨hrel, fun hd gt0 U hok0 hU => ?_⟩
  -- the encoded body at `[]`
  simp only [lamTypedCheck, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, hsub] at ht
  obtain ⟨-, ht⟩ := ht
  rw [hU0] at ht
  have hte := optTyIs_eq ht
  simp only [encParams] at hte
  obtain ⟨hc, hb⟩ := hE σ hd gt0 U hok0 hU
  obtain ⟨ge, hge, hT⟩ := TypeOfSubst.type_of_at_subst_exists hwe hcle hge
    (Inox.Encoded.encParams_decl hD σ hd) hb hc hte
  refine ⟨ge, hge, ?_⟩
  rw [hrel gt0 U hok0 hU]
  rw [lamBodyCtx_eq, hT, erase_subst_enc]

end

section
variable {L : BagLink} {C : Coverage} {lams : List (List Param × Expr)} {es : List LamEntry}
  {G0 : List Inst} {LC : LamsCert} {R0 Re : InputRead}

/-- What `LamEncCmp` asks of each entry of a certificate of lambdas with type parameters. -/
def LamsCert.EncCmp (LC : LamsCert) (C : Coverage) (R0 Re : InputRead) : Prop :=
  ∀ ps b ctx xs c, (LambdaEntry.LambdaEntry ps b ctx, xs, c) ∈ LC.poly →
    LamEncCmp C.names R0.program Re.program (LC.instsE C R0 Re) ps b ctx c

/-- **The bodies of the lambdas with type parameters keep their types under substitutions**
(`LamsCert.Subst`), from what `checkFns` checks, where both programs are closed (`closedCheck`), the
uninterpreted functions of the encoded input have types without type parameters (`groundSigs`), and the
comparisons of the encoded bodies pass at the encoded substitutions (`LamsCert.EncCmp`). -/
theorem LamsCert.subst_of (H : FnsChecked L C lams es G0 LC R0 Re)
    (hi : Re.interps = mergeInterps C.plain.sig Re) (hid : InterpsDeclared R0)
    (hcl0 : TypeOfSubst.closedCheck R0.program = true) (hcle : TypeOfSubst.closedCheck Re.program = true)
    (hgr : groundSigs (encSigs C R0 Re) = true) (hE : LC.EncCmp C R0 Re) : LC.Subst C R0 Re := by
  have hun : C.sig.unint = [] := H.unint
  have hUD : UnintDecl C R0 := unintDecl_of (by simp [unintsAtCheck, hun]) H.unintDecl hid
  have hEn : InterpsEncodable C R0 := fun f is ks k hm => by rw [hun] at hm; cases hm
  have hia : Re.interps = allInterps C R0 Re := by
    rw [hi]; simp [allInterps, encInterps, hun]
  have hIF := instsFit_of hia H.bags H.prog H.eqFns H.declared hUD hEn H.unintDecl H.instsFit
  have hmc : mergeSigsCheck C Re = true := by
    have h := H.instsFit
    simp only [instsFitCheck, Bool.and_eq_true] at h
    exact h.1.2
  obtain ⟨Gia, hwi⟩ := within_of_rel (interped_in H.unintDecl hid hEn) H.instsLams
  obtain ⟨Gea, hwe⟩ := within_of_rel
    (interped_out hia H.bags H.prog H.eqFns H.declared hUD hEn H.unintDecl hmc hIF) H.instsLamsE
  have hgi : TypeOfSubst.Ground (LC.insts C R0) := by
    have h := H.instsLams
    simp only [relInstsOk, Bool.and_eq_true] at h
    exact ground_of h.1 (by simp [inSigs, hun, groundSigs])
  have hge : TypeOfSubst.Ground (LC.instsE C R0 Re) := by
    have h := H.instsLamsE
    simp only [relInstsOk, Bool.and_eq_true] at h
    exact ground_of h.1 hgr
  have hD := (progFit_of H.bags H.prog H.eqFns).declEnc
  intro ps b ctx xs c hm
  have hp := List.all_eq_true.1 H.lamsPoly _ hm
  simp only [lamPolyCheck, Bool.and_eq_true, List.isEmpty_iff] at hp
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, -⟩, htc⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hp
  exact lamSubst_of hcl0 hcle hwi hgi hwe hge hD hsub htc (hE ps b ctx xs c hm)


/-- **The check that the bodies of the lambdas with type parameters keep their types under
substitutions**: both programs are closed (`closedCheck`), the uninterpreted functions of the encoded
input have types without type parameters (`groundSigs`), and the types that the encoded bodies and the
bodies of the instances of the encoded input compare have no type parameters (`gcmpE`, `gBodies`). -/
def lamsSubstCheck (C : Coverage) (R0 Re : InputRead) (LC : LamsCert) : Bool :=
  TypeOfSubst.closedCheck R0.program && TypeOfSubst.closedCheck Re.program &&
    groundSigs (encSigs C R0 Re) && TypeOfSubst.gBodies Re.program (LC.instsE C R0 Re) &&
    LC.poly.all fun p => match p.1 with
      | .LambdaEntry _ _ ctx => TypeOfSubst.gcmpE Re.program (LC.instsE C R0 Re) []
          (lamBodyCtx [] p.2.2.ps' (encParams C.names ctx)) p.2.2.body'

/-- **`LamsCert.Subst` from the checks**: what `checkFns` checks, with `lamsSubstCheck`. -/
theorem LamsCert.subst_of_check (H : FnsChecked L C lams es G0 LC R0 Re)
    (hi : Re.interps = mergeInterps C.plain.sig Re) (hid : InterpsDeclared R0)
    (h : lamsSubstCheck C R0 Re LC = true) : LC.Subst C R0 Re := by
  simp only [lamsSubstCheck, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hcl0, hcle⟩, hgr⟩, hb⟩, hp⟩ := h
  refine LC.subst_of H hi hid hcl0 hcle hgr fun ps b ctx xs c hm σ _ _ _ _ _ => ?_
  have := List.all_eq_true.1 hp _ hm
  exact ⟨TypeOfSubst.gcmpE_sound this _, TypeOfSubst.gBodies_sound hb _⟩

end

end Inox.BagInput
