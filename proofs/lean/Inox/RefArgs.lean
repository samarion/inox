/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.RefTypes
import Inox.PairTyping
import Inox.EncodesMove
import Inox.SortArgs

/-!
# The arguments of functions whose parameters have refinements

The parameters of a function may be of refined types, such as `{x : Int | 0 ≤ x}`, or of bags, sets, maps
and tuples of these. A typed argument of the encoding of the function relates to a typed argument of the
function (`TypedAlike`), and it is also of the type without its refinements, where the encoded program admits
the function (`refArg_alike`).
-/

namespace Inox.Encoded
open Inox.Semantics Inox.SetOps Inox.Bags Inox.Typing

/-- The type `t` of a parameter, what the encoder makes of it, and the kind of its values: a type of
`ParamKind` without refinements, one that refines such types by predicates of the signature, a type of
tuples, bags, sets or maps of these, or a dependent type of tuples of these, whose components may be refined
by predicates that mention the components before them. These components, with their kinds, are `Γ`, the last
first. -/
inductive RefArg (S : Sig) (N : Names) (Te : Nat → Ty → Prop) : List (Id × Kind) → Ty → Ty → Kind → Prop
  | base {Γ : List (Id × Kind)} {t : Ty} {k : Kind} (he : erase t = t) (h : ParamKind S N Te t (encTy N t) k) :
      RefArg S N Te Γ t (encTy N t) k
  | refine {Γ : List (Id × Kind)} {t t' : Ty} {k : Kind} {x : Id} {p p' : Expr} (h : RefArg S N Te [] t t' k)
      (hp : S.refine Te Γ k x p p') : RefArg S N Te Γ (.RefinementType x t p) (.RefinementType x t' p') k
  | tupleNil {Γ : List (Id × Kind)} : RefArg S N Te Γ (.TupleType []) (.TupleType []) (.tuple [])
  | tupleCons {Γ : List (Id × Kind)} {t t' : Ty} {ts ts' : List Ty} {k : Kind} {ks : List Kind}
      (h : RefArg S N Te [] t t' k) (hr : RefArg S N Te [] (.TupleType ts) (.TupleType ts') (.tuple ks)) :
      RefArg S N Te Γ (.TupleType (t :: ts)) (.TupleType (t' :: ts')) (.tuple (k :: ks))
  | bag {Γ : List (Id × Kind)} {i : Nat} {A A' : Ty} {k : Kind} (h : RefArg S N Te [] A A' k) (hk : BagKind S i k)
      (hT : Te i (erase A)) : RefArg S N Te Γ (.BagType A) (.ADTType N.wbag [A']) (.bag i)
  | set {Γ : List (Id × Kind)} {A A' : Ty} {k : Kind} (h : RefArg S N Te [] A A' k) (hk : Fo S k)
      (hn : noBag N (erase A) = true) : RefArg S N Te Γ (.SetType A) (.SetType A') (.set k)
  | map {Γ : List (Id × Kind)} {A A' B B' : Ty} {kk kv : Kind} (h : RefArg S N Te [] A A' kk)
      (h' : RefArg S N Te [] B B' kv) (hk : Fo S kk) (hn : noBag N (erase A) = true)
      (hm : noBag N (erase B) = true) : RefArg S N Te Γ (.MapType A B) (.MapType A' B') (.map kk kv)
  | sigmaLast {Γ : List (Id × Kind)} {U U' : Ty} {k : Kind} (h : RefArg S N Te Γ U U' k) :
      RefArg S N Te Γ (.SigmaType [] U) (.SigmaType [] U') (.tuple [k])
  | sigmaCons {Γ : List (Id × Kind)} {x : Id} {A A' U U' : Ty} {ps ps' : List Param} {k : Kind}
      {ks : List Kind} (h : RefArg S N Te Γ A A' k)
      (hr : RefArg S N Te ((x, k) :: Γ) (.SigmaType ps U) (.SigmaType ps' U') (.tuple ks)) :
      RefArg S N Te Γ (.SigmaType (.Param x A :: ps) U) (.SigmaType (.Param x A' :: ps') U') (.tuple (k :: ks))
  /-- A sort whose fields are of its type parameters (`ParamSort`), at type arguments of these types. -/
  | sort {Γ : List (Id × Kind)} {s : Id} {tps : List Id} {args args' : List Ty} {ks : List Kind}
      (hs : ParamSort S s tps) (hl : args.length = tps.length) (hl' : args'.length = tps.length)
      (hk : ks.length = tps.length) (hn : noBags N (erase_all args) = true)
      (ha : ∀ (j : Nat) A A' k, args[j]? = some A → args'[j]? = some A' → ks[j]? = some k →
        RefArg S N Te [] A A' k) :
      RefArg S N Te Γ (.ADTType s args) (.ADTType s args') (.app s ks)

/-- The type arguments one by one, without their refinements. -/
theorem erase_all_getElem? : ∀ (ts : List Ty) (j : Nat), (erase_all ts)[j]? = ts[j]?.map erase
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: ts, j + 1 => by simpa [erase_all] using erase_all_getElem? ts j

/-- The encodings of the type arguments one by one. -/
theorem encTys_getElem? (N : Names) : ∀ (ts : List Ty) (j : Nat), (encTys N ts)[j]? = ts[j]?.map (encTy N)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: ts, j + 1 => by simpa [encTys] using encTys_getElem? N ts j

theorem length_erase_all : ∀ ts : List Ty, (erase_all ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [erase_all, length_erase_all ts]

/-- Type arguments whose erasures are what the encoder makes of the erasures of others, one by one. -/
theorem erase_all_args {N : Names} : ∀ {args args' : List Ty}, args'.length = args.length →
    (∀ (j : Nat) A A', args[j]? = some A → args'[j]? = some A' → erase A' = encTy N (erase A)) →
      erase_all args' = encTys N (erase_all args)
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h
  | A :: args, A' :: args', hl, h => by
    simp only [erase_all, encTys, h 0 A A' rfl rfl,
      erase_all_args (by simpa using hl) fun j B B' h1 h2 => h (j + 1) B B' h1 h2]

/-- The parameters of a signature are those of one with more elements and functions. -/
theorem RefArg.move {S : Sig} {N : Names} {Te : Nat → Ty → Prop} {ek : Nat → Kind}
    {fa : Id → List Ty → Option (List Kind × Kind)} {ta : Id → List Ty → Bool} {qt : Nat → Bool}
    {fu : Id → List Nat → Option (List Kind × Kind)} {fl tot : Id → List Nat → Bool}
    (hX : S.Extends ek fa ta qt fu fl tot) {Γ : List (Id × Kind)} {t t' : Ty} {k : Kind}
    (h : RefArg S N Te Γ t t' k) : RefArg (S.withElems ek fa ta qt fu fl tot) N Te Γ t t' k := by
  induction h with
  | base he h => exact .base he (h.move hX)
  | refine _ hp ih => exact .refine ih hp
  | tupleNil => exact .tupleNil
  | tupleCons _ _ ih ihr => exact .tupleCons ih ihr
  | bag _ hk hT ih => exact .bag ih (hX.bag _ _ hk) hT
  | set _ hk hn ih => exact .set ih hk hn
  | map _ _ hk hn hm ih ih' => exact .map ih ih' hk hn hm
  | sigmaLast _ ih => exact .sigmaLast ih
  | sigmaCons _ _ ih ihr => exact .sigmaCons ih ihr
  | sort hs hl hl' hk hn _ ih => exact .sort hs hl hl' hk hn ih

/-- The encoder makes of a type without its refinements what it makes of the type, without these. -/
theorem RefArg.erased {S : Sig} {N : Names} {Te : Nat → Ty → Prop} {Γ : List (Id × Kind)} {t t' : Ty}
    {k : Kind} (h : RefArg S N Te Γ t t' k) : erase t' = encTy N (erase t) := by
  induction h with
  | base he _ => rw [erase_enc, he]
  | refine _ _ ih => simpa only [erase] using ih
  | tupleNil => simp only [erase, erase_all, encTy, encTys]
  | tupleCons _ _ ih ihr =>
    simp only [erase, encTy, Ty.TupleType.injEq] at ihr
    simp only [erase, erase_all, encTy, encTys, ih, ihr]
  | bag _ _ _ ih => simp only [erase, erase_all, encTy, ih]
  | set _ _ _ ih => simp only [erase, encTy, ih]
  | map _ _ _ _ _ ih ih' => simp only [erase, encTy, ih, ih']
  | sigmaLast _ ih => simp only [erase, erase_params, append_types, encTy, encTys, ih]
  | sigmaCons _ _ ih ihr =>
    simp only [erase, encTy, Ty.TupleType.injEq] at ihr
    simp only [erase, erase_params, append_types, encTy, encTys, ih, ihr]
  | @sort _ _ _ args args' ks _ hl hl' hk _ _ ih =>
    simp only [erase, encTy, Ty.ADTType.injEq, true_and]
    exact erase_all_args (hl'.trans hl.symm) fun j A A' h1 h2 => by
      have hj : j < ks.length := by
        rw [hk, ← hl]; exact (List.getElem?_eq_some_iff.1 h1).1
      exact ih j A A' _ h1 h2 (List.getElem?_eq_getElem hj)

variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id}

/-- The values of `t` in the variables `vars` of the input and those of `t'` in the variables `vars'` of the
encoded program relate, and their typing is well-founded. -/
structure AlikeAt (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (vars vars' : List Binding) (t t' : Ty)
    (k : Kind) : Prop where
  wfS : ∀ v, O.WF (.has_type Ps (.Env [] vars) v t)
  wfP : ∀ v', O.WF (.has_type P (.Env [] vars') v' t')
  fwd : ∀ v, O.has_type Ps (.Env [] vars) v t = true →
    ∃ v', O.has_type P (.Env [] vars') v' t' = true ∧ Rel O P N R E T0 S k v v'
  back : ∀ v', O.has_type P (.Env [] vars') v' t' = true →
    ∃ v, O.has_type Ps (.Env [] vars) v t = true ∧ Rel O P N R E T0 S k v v'

theorem TypedAlike.at {t t' : Ty} {k : Kind} (h : TypedAlike O Ps P N R E T0 S [] [] t t' k)
    (vars vars' : List Binding) : AlikeAt O Ps P N R E T0 S vars vars' t t' k :=
  ⟨fun v => h.wfS vars v, fun v => h.wfP vars' v, h.fwd vars vars', h.back vars vars'⟩

theorem typedAlike_of_at {t t' : Ty} {k : Kind}
    (h : ∀ vars vars', AlikeAt O Ps P N R E T0 S vars vars' t t' k) :
    TypedAlike O Ps P N R E T0 S [] [] t t' k :=
  ⟨fun vars v => (h vars []).wfS v, fun vars v => (h [] vars).wfP v, fun vars vars' => (h vars vars').fwd,
    fun vars vars' => (h vars vars').back⟩

section
variable (hO : O.Sound)
include hO

/-- The typing of a refined type is well-founded where that of the type is, and the predicate is on the
values of the type. -/
theorem wf_refined {Q : Program} {tenv : List TypeBinding} {vars : List Binding} {v : Value} {x : Id}
    {t : Ty} {p : Expr} (h1 : O.WF (.has_type Q (.Env tenv vars) v t))
    (h2 : O.has_type Q (.Env tenv vars) v t = true → O.WF (.holds Q (.Env tenv (.Binding x v :: vars)) p)) :
    O.WF (.has_type Q (.Env tenv vars) v (.RefinementType x t p)) :=
  ⟨_, Oracle.Det.step (β := O.has_type Q (.Env tenv vars) v t &&
      O.holds Q (.Env tenv (.Binding x v :: vars)) p) fun qa hqa => by
    have e := hqa _ _ (hO.det_answer h1)
    cases hb : O.has_type Q (.Env tenv vars) v t with
    | false =>
      have e : qa (.has_type Q (.Env tenv vars) v t) = false := e.trans hb
      cases v <;> simp only [Oracle.rhsWith, e, Bool.false_and]
    | true =>
      have e : qa (.has_type Q (.Env tenv vars) v t) = true := e.trans hb
      have e2 := hqa _ _ (hO.det_answer (h2 hb))
      simp only [Oracle.answer] at e2
      cases v <;> simp only [Oracle.rhsWith, env_bind, e, e2]⟩

theorem refined_iff {Q : Program} {tenv : List TypeBinding} {vars : List Binding} {v : Value} {x : Id}
    {t : Ty} {p : Expr} (hw : O.WF (.has_type Q (.Env tenv vars) v (.RefinementType x t p))) :
    O.has_type Q (.Env tenv vars) v (.RefinementType x t p) = true ↔
      O.has_type Q (.Env tenv vars) v t = true ∧ O.holds Q (.Env tenv (.Binding x v :: vars)) p = true := by
  rw [hO.has_type _ _ _ _ hw]
  cases v <;> simp only [env_bind, Bool.and_eq_true]

omit hO in
/-- The typing of a dependent tuple is well-founded where that of its components is. -/
theorem wf_sigma {Q : Program} {env : Env} {v : Value} {ps : List Param} {U : Ty}
    (h : ∀ vs, v = .TupleV vs → O.WF (.sigma_has_type Q env vs ps U)) :
    O.WF (.has_type Q env v (.SigmaType ps U)) := by
  cases v
  case TupleV vs =>
    obtain ⟨β, hβ⟩ := h vs rfl
    exact ⟨β, Oracle.Det.step fun qa hqa => by simp only [Oracle.rhsWith]; exact hqa _ _ hβ⟩
  all_goals exact ⟨false, Oracle.Det.step fun qa _ => by simp only [Oracle.rhsWith]⟩

omit hO in
theorem wf_sigma_nil {Q : Program} {env : Env} {vs : List Value} {U : Ty}
    (h : ∀ v, vs = [v] → O.WF (.has_type Q env v U)) : O.WF (.sigma_has_type Q env vs [] U) := by
  match vs, h with
  | [v], h =>
    obtain ⟨β, hβ⟩ := h v rfl
    exact ⟨β, Oracle.Det.step fun qa hqa => by simp only [Oracle.rhsWith]; exact hqa _ _ hβ⟩
  | [], _ => exact ⟨false, Oracle.Det.step fun qa _ => by simp only [Oracle.rhsWith]⟩
  | _ :: _ :: _, _ => exact ⟨false, Oracle.Det.step fun qa _ => by simp only [Oracle.rhsWith]⟩

theorem wf_sigma_cons {Q : Program} {env : Env} {vs : List Value} {x : Id} {A U : Ty} {ps : List Param}
    (h1 : ∀ v rest, vs = v :: rest → O.WF (.has_type Q env v A))
    (h2 : ∀ v rest, vs = v :: rest → O.has_type Q env v A = true →
      O.WF (.sigma_has_type Q (env_bind env x v) rest ps U)) :
    O.WF (.sigma_has_type Q env vs (.Param x A :: ps) U) := by
  match vs, h1, h2 with
  | [], _, _ => exact ⟨false, Oracle.Det.step fun qa _ => by simp only [Oracle.rhsWith]⟩
  | v :: rest, h1, h2 =>
    have h1 := h1 v rest rfl
    exact ⟨_, Oracle.Det.step (β := O.has_type Q env v A &&
        O.sigma_has_type Q (env_bind env x v) rest ps U) fun qa hqa => by
      have e := hqa _ _ (hO.det_answer h1)
      cases hb : O.has_type Q env v A with
      | false =>
        have e : qa (.has_type Q env v A) = false := e.trans hb
        simp only [Oracle.rhsWith, e, Bool.false_and]
      | true =>
        have e : qa (.has_type Q env v A) = true := e.trans hb
        have e2 := hqa _ _ (hO.det_answer (h2 v rest rfl hb))
        simp only [Oracle.answer] at e2
        simp only [Oracle.rhsWith, e, e2]⟩

/-- The typing of a dependent tuple asks that of its components. -/
theorem wf_sigma_of {Q : Program} {env : Env} {vs : List Value} {ps : List Param} {U : Ty}
    (h : O.WF (.has_type Q env (.TupleV vs) (.SigmaType ps U))) : O.WF (.sigma_has_type Q env vs ps U) :=
  hO.wf_sub h _ (by simp [Oracle.rhsWith, flipAt, Oracle.answer])

theorem sigma_iff {Q : Program} {env : Env} {vs : List Value} {ps : List Param} {U : Ty}
    (hw : O.WF (.has_type Q env (.TupleV vs) (.SigmaType ps U))) :
    O.has_type Q env (.TupleV vs) (.SigmaType ps U) = O.sigma_has_type Q env vs ps U := by
  rw [hO.has_type _ _ _ _ hw]

theorem sigma_nil_iff {Q : Program} {env : Env} {v : Value} {U : Ty}
    (hw : O.WF (.has_type Q env v (.SigmaType [] U))) :
    O.has_type Q env v (.SigmaType [] U) = true ↔ ∃ u, v = .TupleV [u] ∧ O.has_type Q env u U = true := by
  cases v
  case TupleV vs =>
    rw [sigma_iff hO hw, hO.sigma_has_type _ _ _ _ _ (wf_sigma_of hO hw)]
    match vs with
    | [u] => simp
    | [] => simp
    | _ :: _ :: _ => simp
  all_goals (rw [hO.has_type _ _ _ _ hw]; simp)

theorem sigma_cons_iff {Q : Program} {env : Env} {v : Value} {x : Id} {A U : Ty} {ps : List Param}
    (hw : O.WF (.has_type Q env v (.SigmaType (.Param x A :: ps) U)))
    (hr : ∀ w ws, O.has_type Q env w A = true →
      O.WF (.has_type Q (env_bind env x w) (.TupleV ws) (.SigmaType ps U))) :
    O.has_type Q env v (.SigmaType (.Param x A :: ps) U) = true ↔ ∃ w ws, v = .TupleV (w :: ws) ∧
      O.has_type Q env w A = true ∧ O.has_type Q (env_bind env x w) (.TupleV ws) (.SigmaType ps U) = true := by
  cases v
  case TupleV vs =>
    rw [sigma_iff hO hw, hO.sigma_has_type _ _ _ _ _ (wf_sigma_of hO hw)]
    match vs with
    | [] => simp
    | w :: ws =>
      simp only [Bool.and_eq_true, Value.TupleV.injEq, List.cons.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨w, ws, ⟨rfl, rfl⟩, h1, by rw [sigma_iff hO (hr w ws h1)]; exact h2⟩
      · rintro ⟨w, ws, ⟨rfl, rfl⟩, h1, h2⟩
        exact ⟨h1, by rw [sigma_iff hO (hr w ws h1)] at h2; exact h2⟩
  all_goals (rw [hO.has_type _ _ _ _ hw]; simp)

end

/-- The values of a type of `RefArg` and those of its encoding relate, in variables that give the components
before it values that relate, and the values of the type without its refinements and those of its encoding are
typed alike, of which those of the encoding are. -/
theorem refArg_alikeAt (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hC : Inox.CallPred.Same S.calls Ps P) (hTW : O.Answered) {Te : Nat → Ty → Prop}
    (hT : TysAt O N S.quant Te T0 [] []) {Γ : List (Id × Kind)} {t t' : Ty} {k : Kind}
    (h : RefArg S N Te Γ t t' k) :
    (∀ vars vars', RelEnv O P N R E T0 S Γ vars vars' → AlikeAt O Ps P N R E T0 S vars vars' t t' k) ∧
      TypedAlike O Ps P N R E T0 S [] [] (erase t) (encTy N (erase t)) k ∧
      ∀ vars vars', RelEnv O P N R E T0 S Γ vars vars' → ∀ v', O.has_type P (.Env [] vars') v' t' = true →
        O.has_type P (.Env [] vars') v' (encTy N (erase t)) = true := by
  have hO := hB.sound
  have r0 := Inox.Bridge.resolve_empty hO
  have rs0 := Inox.Bridge.resolve_all_empty hO
  -- a type whose values relate in all variables
  have all : ∀ {Γ t t' k}, TypedAlike O Ps P N R E T0 S [] [] t t' k →
      ∀ vars vars', RelEnv O P N R E T0 S Γ vars vars' → AlikeAt O Ps P N R E T0 S vars vars' t t' k :=
    fun h vars vars' _ => h.at vars vars'
  have of := fun {t t' k} (h : ∀ vars vars', RelEnv O P N R E T0 S [] vars vars' →
      AlikeAt O Ps P N R E T0 S vars vars' t t' k) =>
    typedAlike_of_at (t := t) (t' := t') (k := k) fun vars vars' => h vars vars' (.nil vars vars')
  induction h with
  | base he h =>
    have h := param_alike hB hSo hC hT h
    rw [he]
    exact ⟨all h, h, fun _ _ _ _ h => h⟩
  | @refine Γ t t' k x p p' h hp ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have h1 := of h1
    have h3 := fun vars v' hv => h3 [] vars (.nil _ _) v' hv
    simp only [erase]
    have alike : ∀ vars vars', RelEnv O P N R E T0 S Γ vars vars' →
        AlikeAt O Ps P N R E T0 S vars vars' (.RefinementType x t p) (.RefinementType x t' p') k :=
        fun vars vars' hΓ => by
      have hp := hB.refined _ _ _ _ _ _ hp _ _ hT vars vars' hΓ
      have wS : ∀ v, O.WF (.has_type Ps (.Env [] vars) v (.RefinementType x t p)) := fun v =>
        wf_refined hO (h1.wfS vars v) fun hv =>
          let ⟨v', _, hr⟩ := h1.fwd vars vars' v hv
          (hp v v' hr).1
      have wP : ∀ v', O.WF (.has_type P (.Env [] vars') v' (.RefinementType x t' p')) := fun v' =>
        wf_refined hO (h1.wfP vars' v') fun hv =>
          let ⟨v, _, hr⟩ := h1.back vars vars' v' hv
          (hp v v' hr).2.1
      refine ⟨wS, wP, fun v hv => ?_, fun v' hv => ?_⟩
      · obtain ⟨hv, hq⟩ := (refined_iff hO (wS v)).1 hv
        obtain ⟨v', hv', hr⟩ := h1.fwd vars vars' v hv
        exact ⟨v', (refined_iff hO (wP v')).2 ⟨hv', (hp v v' hr).2.2 ▸ hq⟩, hr⟩
      · obtain ⟨hv, hq⟩ := (refined_iff hO (wP v')).1 hv
        obtain ⟨v, hv1, hr⟩ := h1.back vars vars' v' hv
        exact ⟨v, (refined_iff hO (wS v)).2 ⟨hv1, (hp v v' hr).2.2 ▸ hq⟩, hr⟩
    refine ⟨alike, h2, fun vars vars' hΓ v' hv => h3 vars' v' ?_⟩
    exact ((refined_iff hO ((alike vars vars' hΓ).wfP v')).1 hv).1
  | tupleNil =>
    have h := nil_alike (O := O) (Ps := Ps) (P := P) (N := N) (R := R) (E := E) (T0 := T0) (S := S) hO
      (tys := []) (tys' := [])
    simp only [erase, erase_all, encTy, encTys]
    exact ⟨all h, h, fun _ _ _ _ h => h⟩
  | tupleCons _ _ ih ihr =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨g1, g2, g3⟩ := ihr
    have h1 := of h1
    have g1 := of g1
    have h3 := fun vars v' hv => h3 [] vars (.nil _ _) v' hv
    have g3 := fun vars v' hv => g3 [] vars (.nil _ _) v' hv
    simp only [erase, encTy] at g2 g3
    simp only [erase, erase_all, encTy, encTys]
    refine ⟨all (cons_alike hO h1 g1), cons_alike hO h2 g2, fun _ vars _ v' hv => ?_⟩
    obtain ⟨u, us, rfl, e1, e2⟩ := (tuple_iff hO (fun x _ => h1.wfP vars x) fun x _ => g1.wfP vars x).1 hv
    exact (tuple_iff hO (fun x _ => h2.wfP vars x) fun x _ => g2.wfP vars x).2
      ⟨_, _, rfl, h3 vars _ e1, g3 vars _ e2⟩
  | @bag Γ i A A' k h hk hi ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have h1 := of h1
    have h3 := fun vars v' hv => h3 [] vars (.nil _ _) v' hv
    have eS : erase A = T0 i := by have := hT.1 i _ hi; rwa [r0, erase_erase] at this
    have eP : erase_all (O.resolve_all [] [A']) = [encTy N (T0 i)] := by
      rw [rs0]; simp only [erase_all, h.erased, eS]
    have eP2 : erase_all (O.resolve_all [] [encTy N (erase A)]) = [encTy N (T0 i)] := by
      rw [rs0]; simp only [erase_all, erase_enc, eS, hB.erased]
    simp only [erase, encTy]
    refine ⟨all (bag_alike hB.toBaseCore h1 hk (by rw [r0]; exact eS) eP),
      bag_alike hB.toBaseCore h2 hk (by rw [r0, erase_erase]; exact eS) eP2, fun _ vars _ v' hv => ?_⟩
    obtain ⟨c, args, rfl, -, ht, hto⟩ := wrap_of_typed hO hB.typing hB.names hB.bags hB.sort hB.onlyTrees
      hB.wrap hB.onlyWrap hv
    have hto := hto _ eP
    rw [eP] at ht hto ⊢
    obtain ⟨d, ks, sh⟩ := ht.shape
    exact hO.det (has_type_wrap hO hB.names hB.bags hB.sort hB.wrap eP2 hto
      (shape_of sh fun k' hk' => hO.det_true (h2.wfP [] k') (h3 [] k' (shape_keys sh k' hk'))) vars)
  | @set Γ A A' k h hk hn ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have h1 := of h1
    have h3 := fun vars v' hv => h3 [] vars (.nil _ _) v' hv
    simp only [erase, encTy]
    refine ⟨all (set_alike hB.toBaseCore h1 hk (by rw [r0, r0]; exact ⟨h.erased, hn⟩)),
      set_alike hB.toBaseCore h2 hk (by rw [r0, r0, erase_enc, erase_erase]; exact ⟨rfl, hn⟩),
      fun _ vars _ v' hv => ?_⟩
    obtain ⟨b, xs, rfl, hb, hx, hd⟩ := (set_iff hO fun x _ => h1.wfP vars x).1 hv
    refine (set_iff hO fun x _ => h2.wfP vars x).2 ⟨b, xs, rfl, ?_, fun x hm => h3 vars x (hx x hm), hd⟩
    simp only [env_types, r0] at hb ⊢
    rw [hb, h.erased, erase_enc, erase_erase]
  | @map Γ A A' B B' kk kv h h' hk hn hm ih ih' =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨g1, g2, g3⟩ := ih'
    have h1 := of h1
    have g1 := of g1
    have h3 := fun vars v' hv => h3 [] vars (.nil _ _) v' hv
    have g3 := fun vars v' hv => g3 [] vars (.nil _ _) v' hv
    simp only [erase, encTy]
    refine ⟨all (map_alike hB.toBaseCore h1 g1 hk (by rw [r0, r0]; exact ⟨h.erased, hn⟩)
        (by rw [r0, r0]; exact ⟨h'.erased, hm⟩)),
      map_alike hB.toBaseCore h2 g2 hk (by rw [r0, r0, erase_enc, erase_erase]; exact ⟨rfl, hn⟩)
        (by rw [r0, r0, erase_enc, erase_erase]; exact ⟨rfl, hm⟩), fun _ vars _ v' hv => ?_⟩
    obtain ⟨kt, vt, xs, d, rfl, hb, hc, hdt, hx, hd⟩ :=
      (map_iff hO (fun x _ => h1.wfP vars x) fun x _ => g1.wfP vars x).1 hv
    refine (map_iff hO (fun x _ => h2.wfP vars x) fun x _ => g2.wfP vars x).2
      ⟨kt, vt, xs, d, rfl, ?_, ?_, g3 vars _ hdt, fun k w hm => ⟨h3 vars _ (hx k w hm).1, g3 vars _ (hx k w hm).2⟩, hd⟩
    · simp only [env_types, r0] at hb ⊢
      rw [hb, h.erased, erase_enc, erase_erase]
    · simp only [env_types, r0] at hc ⊢
      rw [hc, h'.erased, erase_enc, erase_erase]
  | @sigmaLast Γ U U' k h ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hn := nil_alike (O := O) (Ps := Ps) (P := P) (N := N) (R := R) (E := E) (T0 := T0) (S := S) hO
      (tys := []) (tys' := [])
    have e1 : erase (.SigmaType [] U) = .TupleType [erase U] := by
      simp only [erase, erase_params, append_types]
    rw [e1]
    simp only [encTy, encTys]
    have c2 := cons_alike hO h2 hn
    have alike := fun vars vars' (hΓ : RelEnv O P N R E T0 S Γ vars vars') =>
      have a := h1 vars vars' hΓ
      have wS : ∀ v, O.WF (.has_type Ps (.Env [] vars) v (.SigmaType [] U)) := fun v =>
        wf_sigma fun vs _ => wf_sigma_nil fun u _ => a.wfS u
      have wP : ∀ v', O.WF (.has_type P (.Env [] vars') v' (.SigmaType [] U')) := fun v' =>
        wf_sigma fun vs _ => wf_sigma_nil fun u _ => a.wfP u
      (⟨wS, wP, fun v hv => by
        obtain ⟨u, rfl, hu⟩ := (sigma_nil_iff hO (wS v)).1 hv
        obtain ⟨u', hu', hr⟩ := a.fwd u hu
        exact ⟨.TupleV [u'], (sigma_nil_iff hO (wP _)).2 ⟨u', rfl, hu'⟩, .tupleCons hr .tupleNil⟩,
      fun v' hv => by
        obtain ⟨u', rfl, hu'⟩ := (sigma_nil_iff hO (wP v')).1 hv
        obtain ⟨u, hu, hr⟩ := a.back u' hu'
        exact ⟨.TupleV [u], (sigma_nil_iff hO (wS _)).2 ⟨u, rfl, hu⟩, .tupleCons hr .tupleNil⟩⟩ :
        AlikeAt O Ps P N R E T0 S vars vars' (.SigmaType [] U) (.SigmaType [] U') (.tuple [k]))
    refine ⟨alike, c2, fun vars vars' hΓ v' hv => ?_⟩
    obtain ⟨u', rfl, hu'⟩ := (sigma_nil_iff hO ((alike vars vars' hΓ).wfP v')).1 hv
    exact (tuple_iff hO (fun x _ => h2.wfP vars' x) fun x _ => hn.wfP vars' x).2
      ⟨u', [], rfl, h3 vars vars' hΓ u' hu', ((nil_typed hO _ _ _).2).2 rfl⟩
  | @sigmaCons Γ x A A' U U' ps ps' k ks h hr ih ihr =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨g1, g2, g3⟩ := ihr
    have he : erase (encTy N (erase (.SigmaType ps U))) = encTy N (erase (.SigmaType ps U)) := by
      rw [erase_enc, erase_erase]
    have e1 : erase (.SigmaType (.Param x A :: ps) U) =
        .TupleType (erase A :: append_types (erase_params ps) [erase U]) := by
      simp only [erase, erase_params, append_types]
    have e2 : erase (.SigmaType ps U) = .TupleType (append_types (erase_params ps) [erase U]) := by
      simp only [erase]
    -- the components after the first, in the variables that give the first one values that relate
    have tail := fun vars vars' (hΓ : RelEnv O P N R E T0 S Γ vars vars') w w'
        (hr : Rel O P N R E T0 S k w w') => g1 _ _ (hΓ.cons (x := x) hr)
    have g3 := fun vars vars' (hΓ : RelEnv O P N R E T0 S Γ vars vars') w w'
        (hr : Rel O P N R E T0 S k w w') v' (hv : O.has_type P (.Env [] (.Binding x w' :: vars')) v'
          (.SigmaType ps' U') = true) =>
      (by rw [← has_type_vars hO hTW he P (.Binding x w' :: vars') vars' v']
          exact g3 _ _ (hΓ.cons (x := x) hr) v' hv :
        O.has_type P (.Env [] vars') v' (encTy N (erase (.SigmaType ps U))) = true)
    rw [e2] at g2 g3
    simp only [encTy] at g2 g3
    rw [e1]
    simp only [encTy, encTys]
    have c2 := cons_alike hO h2 g2
    have alike := fun vars vars' (hΓ : RelEnv O P N R E T0 S Γ vars vars') =>
      have a := h1 vars vars' hΓ
      have wS : ∀ v, O.WF (.has_type Ps (.Env [] vars) v (.SigmaType (.Param x A :: ps) U)) := fun v =>
        wf_sigma fun vs _ => wf_sigma_cons hO (fun w _ _ => a.wfS w) fun w rest _ hw =>
          let ⟨w', _, hr⟩ := a.fwd w hw
          wf_sigma_of hO ((tail vars vars' hΓ w w' hr).wfS (.TupleV rest))
      have wP : ∀ v', O.WF (.has_type P (.Env [] vars') v' (.SigmaType (.Param x A' :: ps') U')) :=
        fun v' => wf_sigma fun vs _ => wf_sigma_cons hO (fun w _ _ => a.wfP w) fun w' rest _ hw =>
          let ⟨w, _, hr⟩ := a.back w' hw
          wf_sigma_of hO ((tail vars vars' hΓ w w' hr).wfP (.TupleV rest))
      have rS : ∀ w ws, O.has_type Ps (.Env [] vars) w A = true →
          O.WF (.has_type Ps (env_bind (.Env [] vars) x w) (.TupleV ws) (.SigmaType ps U)) := fun w ws hw =>
        let ⟨w', _, hr⟩ := a.fwd w hw
        (tail vars vars' hΓ w w' hr).wfS (.TupleV ws)
      have rP : ∀ w' ws, O.has_type P (.Env [] vars') w' A' = true →
          O.WF (.has_type P (env_bind (.Env [] vars') x w') (.TupleV ws) (.SigmaType ps' U')) :=
        fun w' ws hw =>
          let ⟨w, _, hr⟩ := a.back w' hw
          (tail vars vars' hΓ w w' hr).wfP (.TupleV ws)
      (⟨wS, wP, fun v hv => by
        obtain ⟨w, ws, rfl, hw, hws⟩ := (sigma_cons_iff hO (wS v) rS).1 hv
        obtain ⟨w', hw', hr⟩ := a.fwd w hw
        obtain ⟨u', hu', hR⟩ := (tail vars vars' hΓ w w' hr).fwd _ hws
        obtain ⟨_, ws', e, rfl⟩ := rel_tuple_inv hR rfl
        cases e
        exact ⟨.TupleV (w' :: ws'), (sigma_cons_iff hO (wP _) rP).2 ⟨w', ws', rfl, hw', hu'⟩,
          .tupleCons hr hR⟩,
      fun v' hv => by
        obtain ⟨w', ws', rfl, hw', hws'⟩ := (sigma_cons_iff hO (wP v') rP).1 hv
        obtain ⟨w, hw, hr⟩ := a.back w' hw'
        obtain ⟨u, hu, hR⟩ := (tail vars vars' hΓ w w' hr).back _ hws'
        obtain ⟨ws, _, rfl, e⟩ := rel_tuple_inv hR rfl
        cases e
        exact ⟨.TupleV (w :: ws), (sigma_cons_iff hO (wS _) rS).2 ⟨w, ws, rfl, hw, hu⟩,
          .tupleCons hr hR⟩⟩ :
        AlikeAt O Ps P N R E T0 S vars vars' (.SigmaType (.Param x A :: ps) U)
          (.SigmaType (.Param x A' :: ps') U') (.tuple (k :: ks)))
    refine ⟨alike, c2, fun vars vars' hΓ v' hv => ?_⟩
    have a := h1 vars vars' hΓ
    have rP : ∀ w' ws, O.has_type P (.Env [] vars') w' A' = true →
        O.WF (.has_type P (env_bind (.Env [] vars') x w') (.TupleV ws) (.SigmaType ps' U')) :=
      fun w' ws hw =>
        let ⟨w, _, hr⟩ := a.back w' hw
        (tail vars vars' hΓ w w' hr).wfP (.TupleV ws)
    obtain ⟨w', ws', rfl, hw', hws'⟩ := (sigma_cons_iff hO ((alike vars vars' hΓ).wfP v') rP).1 hv
    obtain ⟨w, -, hr⟩ := a.back w' hw'
    exact (tuple_iff hO (fun x _ => h2.wfP vars' x) fun x _ => g2.wfP vars' x).2
      ⟨w', ws', rfl, h3 vars vars' hΓ w' hw', g3 vars vars' hΓ w w' hr _ hws'⟩
  | @sort Γ s tps args args' ks hs hl hl' hk hn ha ih =>
    have he := (RefArg.sort (Γ := Γ) hs hl hl' hk hn ha).erased
    simp only [erase, encTy, Ty.ADTType.injEq, true_and] at he
    have el := length_erase_all args
    have en := fun ts => encTys_length N ts
    simp only [erase, encTy]
    have arg' : ∀ (j : Nat) B, args[j]? = some B → ∃ B', args'[j]? = some B' := fun j B h =>
      ⟨_, List.getElem?_eq_getElem (by rw [hl', ← hl]; exact (List.getElem?_eq_some_iff.1 h).1)⟩
    -- the type arguments, and those without their refinements
    have hal : ArgsAlike O Ps P N R E T0 S args args' ks := fun j A A' k h1 h2 h3 =>
      of (ih j A A' k h1 h2 h3).1
    have hal0 : ArgsAlike O Ps P N R E T0 S (erase_all args) (encTys N (erase_all args)) ks :=
      fun j A A' k h1 h2 h3 => by
        rw [erase_all_getElem?] at h1
        rw [encTys_getElem?, erase_all_getElem?] at h2
        obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.1 h1
        rw [hB] at h2
        cases h2
        obtain ⟨B', hB'⟩ := arg' j B hB
        exact (ih j B B' k hB hB' h3).2.1
    have hA0 := sortArgs_alike hO hB.sortsS hB.sortsP hs (by rw [el, hl]) (by rw [en, el, hl]) hk
      (by rw [erase_all_enc, erase_all_erase_all]) (by rw [erase_all_erase_all]; exact hn) hal0
    refine ⟨all (sortArgs_alike hO hB.sortsS hB.sortsP hs hl hl' hk he hn hal), hA0,
      fun vars vars' _ v' hv => ?_⟩
    refine sortArgs_mono hO hB.sortsP hs hl' (by rw [en, el, hl]) (by rw [erase_all_enc, erase_all_erase_all, he])
      (fun j A' h1 v => ?_) (fun j A h1 v => ?_) (fun j A' A h1 h2 v hv => ?_) vars' v' hv
    · have hj : j < ks.length := by rw [hk, ← hl']; exact (List.getElem?_eq_some_iff.1 h1).1
      obtain ⟨A, hA⟩ : ∃ A, args[j]? = some A :=
        ⟨_, List.getElem?_eq_getElem (by rw [hl, ← hk]; exact hj)⟩
      exact ((ih j A A' _ hA h1 (List.getElem?_eq_getElem hj)).1 [] [] (.nil _ _)).wfP v
    · have hj : j < ks.length := by
        rw [hk, ← hl, ← el, ← en]; exact (List.getElem?_eq_some_iff.1 h1).1
      rw [encTys_getElem?, erase_all_getElem?] at h1
      obtain ⟨B, hB0, rfl⟩ := Option.map_eq_some_iff.1 h1
      obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.1 hB0
      obtain ⟨B', hB'⟩ := arg' j B hB
      exact (ih j B B' _ hB hB' (List.getElem?_eq_getElem hj)).2.1.wfP [] v
    · rw [encTys_getElem?, erase_all_getElem?] at h2
      obtain ⟨B0, hB0, rfl⟩ := Option.map_eq_some_iff.1 h2
      obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.1 hB0
      have hj : j < ks.length := by rw [hk, ← hl]; exact (List.getElem?_eq_some_iff.1 hB).1
      exact (ih j B A' _ hB h1 (List.getElem?_eq_getElem hj)).2.2 [] [] (.nil _ _) v hv

/-- The values of a type of `RefArg` and those of its encoding are typed alike, and so are those of the type
without its refinements, of which those of the encoding are. -/
theorem refArg_alike (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hC : Inox.CallPred.Same S.calls Ps P) (hTW : O.Answered) {Te : Nat → Ty → Prop}
    (hT : TysAt O N S.quant Te T0 [] []) {t t' : Ty} {k : Kind} (h : RefArg S N Te [] t t' k) :
    TypedAlike O Ps P N R E T0 S [] [] t t' k ∧
      TypedAlike O Ps P N R E T0 S [] [] (erase t) (encTy N (erase t)) k ∧
      ∀ vars v', O.has_type P (.Env [] vars) v' t' = true →
        O.has_type P (.Env [] vars) v' (encTy N (erase t)) = true :=
  let ⟨h1, h2, h3⟩ := refArg_alikeAt hB hSo hC hTW hT h
  ⟨typedAlike_of_at fun vars vars' => h1 vars vars' (.nil vars vars'), h2,
    fun vars v' hv => h3 [] vars (.nil _ _) v' hv⟩

/-- The bags of refined elements, encoded as trees, and their elements. -/
theorem refArg_bag (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hC : Inox.CallPred.Same S.calls Ps P) (hTW : O.Answered) {Te : Nat → Ty → Prop}
    (hT : TysAt O N S.quant Te T0 [] []) {A A' : Ty} {i : Nat} {k : Kind} (h : RefArg S N Te [] A A' k)
    (hk : BagKind S i k) (hi : Te i (erase A)) : erase A' = encTy N (erase A) ∧
      (∀ x, O.WF (.has_type P (.Env [] []) x A')) ∧
        TypedAlike O Ps P N R E T0 S [] [] (.BagType A) (.ADTType N.wbag [A']) (.bag i) :=
  ⟨h.erased, (refArg_alike hB hSo hC hTW hT h).1.wfP [], (refArg_alike hB hSo hC hTW hT (.bag h hk hi)).1⟩

end Inox.Encoded
