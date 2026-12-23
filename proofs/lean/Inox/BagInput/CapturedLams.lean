/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.EncodedLams
public import Inox.EncodesCheck
public import Inox.EncodesMove
public import Inox.Lowered.TypingOf
public import Inox.Joined.LamTR
public import Inox.Joined.FreeVars
public import Inox.AnnChecks
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The values that the lambdas of the encoded program capture: the check

`encOracle_closure` (EncodedLams.lean) shows that the oracle of an encoded program admits the closures
of an encoded lambda of integer and Boolean parameters and result, where the values that it captures
relate to values of the input (`hcap`). `capLamsCheck` decides what that needs of the lambdas of the
encoded program, given by their parameters, bodies and the types of the variables that they capture,
innermost first (`LamEntry`): each captured variable is an integer, a Boolean, or a function of a type
that quantifiers range over (`G`), and at each type of `G` of integer and Boolean parameters and result
with the parameters of the lambda, a lambda of the input encodes to it (`encodesCheck`). Its soundness
(`capLamsCheck_sound`) gives that lambda, its encoding at the kinds of the captured variables
(`capKinds`), and turns captured values that are typed at their types (`CtxTyped`) into values of the
input that they relate to, typed at the types of the input (`CapQ`): integers and Booleans relate to
themselves, and functions go back to the input through `Admits.iff`, since a typed function is
admitted. It holds for any oracle and any list of entries.
-/

namespace Inox.BagInput
open Inox.Semantics Inox.Encoded Inox.Input Inox.Joined

/-- A lambda of the encoded program: its parameters, its body, and the variables that it captures
with their types, innermost first. -/
abbrev LamEntry := List Param × Expr × List Param

/-- The type of the input and the kind of a captured variable of the type `T` of the encoded program:
integers, Booleans, and the types of `G` of functions that encode to `T`. -/
def capTy (N : Inox.Bags.Names) (G : List (Ty × Kind)) : Ty → Option (Ty × Kind)
  | .IntegerType => some (.IntegerType, .int)
  | .BooleanType => some (.BooleanType, .bool)
  | T@(.FunctionType _ _) => G.find? fun p => Inox.Input.tyEq (encTy N p.1) T
  | _ => none

/-- The equality of types of integers and Booleans. -/
def ibEq : Ty → Ty → Bool
  | .IntegerType, .IntegerType | .BooleanType, .BooleanType => true
  | _, _ => false

/-- The equality of lists of types of integers and Booleans. -/
def ibsEq : List Ty → List Ty → Bool
  | [], [] => true
  | a :: as, b :: bs => ibEq a b && ibsEq as bs
  | _, _ => false

theorem ibEq_eq : ∀ {a b : Ty}, ibEq a b = true → a = b
  | .IntegerType, .IntegerType, _ | .BooleanType, .BooleanType, _ => rfl

theorem ibsEq_eq : ∀ {as bs : List Ty}, ibsEq as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [ibsEq, Bool.and_eq_true] at h
    rw [ibEq_eq h.1, ibsEq_eq h.2]

theorem ibsEq_refl : ∀ {as : List Ty}, (∀ T ∈ as, intOrBool T = true) → ibsEq as as = true
  | [], _ => rfl
  | a :: as, h => by
    have ha := h a List.mem_cons_self
    simp only [ibsEq, ibsEq_refl fun T hT => h T (List.mem_cons_of_mem _ hT), Bool.and_true]
    cases a <;> simp_all [intOrBool, ibEq]

/-- The kind of a captured variable of the type `T`, by `capTy` at its erasure. -/
def capKind (N : Inox.Bags.Names) (G : List (Ty × Kind)) (T : Ty) : Kind :=
  ((capTy N G (erase T)).map Prod.snd).getD .int

/-- The kinds of the captured variables. -/
def capKinds (N : Inox.Bags.Names) (G : List (Ty × Kind)) : List Param → List (Id × Kind)
  | [] => []
  | .Param x T :: ctx => (x, capKind N G T) :: capKinds N G ctx

/-- Whether the variables of `ctx` are of `capTy` at their erasures. -/
def capsOk (N : Inox.Bags.Names) (G : List (Ty × Kind)) : List Param → Bool
  | [] => true
  | .Param _ T :: ctx => (capTy N G (erase T)).isSome && capsOk N G ctx

/-- Whether the variables of `ctx` that the lambda `l` captures are captured by `l'`. -/
def capsIn (ctx : List Param) (l l' : Expr) : Bool :=
  ctx.all fun | .Param x _ => !occurs_free x l || occurs_free x l'

/-- The captured variables of `ctx` that the lambda `l` captures, at the types of the input that `capTy`
gives them. -/
def capCtx (N : Inox.Bags.Names) (G : List (Ty × Kind)) (l : Expr) : List Param → List Param
  | [] => []
  | .Param x T :: ctx =>
    if occurs_free x l then
      .Param x (((capTy N G (erase T)).map Prod.fst).getD (erase T)) :: capCtx N G l ctx
    else capCtx N G l ctx

/-- The type that the type check `tcE` (`type_of`, by `type_of_eq`) gives the body `b` of the lambda of
the parameters `ps` of the program `P0`, at its parameters followed by its captured variables `ctx`,
without instances. -/
def lamBodyTy (P0 : Program) (ps : List Param) (b : Expr) (ctx : List Param) : Option Ty :=
  match P0 with
  | .Program _ cs ss _ _ _ => Inox.Joined.tcE cs ss [] []
    ((append_params (zip_params (param_ids ps) (erase_all (subst_types [] (param_types ps)))) ctx).map
      fun | .Param x t => (x, t)) b

/-- Whether the captured variables `cs` of the lambda of the parameters `ps` and the body `b` have
distinct names and hold the free variables of the body other than the parameters. -/
def capsWf (ps : List Param) (b : Expr) (cs : List Param) : Bool :=
  decide (cs.map paramId).Nodup && (Inox.Joined.fvE b).all fun x => decide (x ∈ param_ids ps ∨ x ∈ cs.map paramId)

theorem capsWf_sound {ps : List Param} {b : Expr} {cs : List Param} (h : capsWf ps b cs = true) :
    (cs.map paramId).Nodup ∧
      ∀ x, x ∉ param_ids ps → occurs_free x b = true → x ∈ cs.map paramId := by
  simp only [capsWf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1, fun x hx hf => (h.2 x (Inox.Joined.fvE_sound b hf)).resolve_left hx⟩

/-- The variables of `ctx` that the lambda `l` captures have types without propositions: a
proposition that a lambda of the input captures is an arbitrary formula, which the encoding doesn't
cover. -/
def capsNoProp (l : Expr) (ctx : List Param) : Bool :=
  ctx.all fun | .Param x T => !occurs_free x l || noProp (erase T)

theorem capsNoProp_sound {l : Expr} {ctx : List Param} (h : capsNoProp l ctx = true) {x : Id} {T : Ty}
    (hm : Param.Param x T ∈ ctx) (hx : occurs_free x l = true) : noProp (erase T) = true := by
  have := List.all_eq_true.1 h _ hm
  simpa [hx] using this

/-- Whether the captured variables of the encoded lambda `e` are of `capTy`, and, at each type of `G`
of integer and Boolean parameters and result with its parameters, a lambda of `lams` of the program
`P0` with the same parameters, whose captured variables of `ctx` it captures, whose body is of the
result type, encodes to it. -/
def capLamCheck (P0 : Program) (N : Inox.Bags.Names) (S : CSig) (Te : Types)
    (g : List (Id × Kind) → Expr → Kind) (lams : List (List Param × Expr)) (G : List (Ty × Kind))
    (e : LamEntry) : Bool :=
  capsOk N G e.2.2 && capsNoProp (.Lambda e.1 e.2.1) e.2.2 &&
  G.all fun p => match p.1 with
    | .FunctionType ts u =>
      !(ibsEq ts (param_types e.1) && intOrBool u) ||
        lams.any fun l => ibsEq (param_types l.1) (param_types e.1) &&
          capsIn e.2.2 (.Lambda l.1 l.2) (.Lambda e.1 e.2.1) &&
          encodesCheck N S Te g false (capKinds N G e.2.2) (.Lambda l.1 l.2) (.Lambda e.1 e.2.1) p.2 false &&
          ((lamBodyTy P0 l.1 l.2 (capCtx N G (.Lambda l.1 l.2) e.2.2)).map (tyEq · (erase u))).getD false &&
          capsWf l.1 l.2 (capCtx N G (.Lambda l.1 l.2) e.2.2)
    | _ => true

/-- Whether `capLamCheck` holds of every entry. -/
def capLamsCheck (P0 : Program) (N : Inox.Bags.Names) (S : CSig) (Te : Types)
    (g : List (Id × Kind) → Expr → Kind) (lams : List (List Param × Expr)) (G : List (Ty × Kind))
    (es : List LamEntry) : Bool :=
  es.all (capLamCheck P0 N S Te g lams G)

/-- The variables that the lambda `Lambda ps b` captures have values in `vs` of the erasures of their
types in `ctx`, in the program `P`. -/
def CtxTyped (O : Oracle) (P : Program) (ctx : List Param) (ps : List Param) (b : Expr)
    (vs : List Binding) : Prop :=
  ∀ x, occurs_free x (.Lambda ps b) = true → ∃ T w, ctx_type ctx x = some T ∧
    lookup_var vs x = .Ok w ∧ O.has_type P (.Env [] []) w (erase T) = true

/-- The value `v` of the input is of the type of the input of the captured variable `x`. -/
def CapQ (O : Oracle) (Ps : Program) (N : Inox.Bags.Names) (G : List (Ty × Kind)) (ctx : List Param)
    (x : Id) (v : Value) : Prop :=
  ∃ T t k, ctx_type ctx x = some T ∧ capTy N G (erase T) = some (t, k) ∧
    O.has_type Ps (.Env [] []) v t = true

theorem capKinds_lookup (N : Inox.Bags.Names) (G : List (Ty × Kind)) : ∀ (ctx : List Param) (x : Id),
    (capKinds N G ctx).lookup x = (ctx_type ctx x).map (capKind N G)
  | [], _ => rfl
  | .Param y T :: ctx, x => by
    simp only [capKinds, List.lookup_cons, ctx_type]
    by_cases h : x = y
    · subst h; simp
    · have hb : (x == y) = false := by simpa using h
      simp [h, hb, capKinds_lookup N G ctx x]

theorem ctx_type_mem : ∀ {ctx : List Param} {x : Id} {T : Ty}, ctx_type ctx x = some T → Param.Param x T ∈ ctx
  | [], _, _, h => by simp [ctx_type] at h
  | .Param y U :: ctx, x, T, h => by
    simp only [ctx_type] at h
    split at h
    · next he => cases h; subst he; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ctx_type_mem h)

theorem capsOk_mem {N : Inox.Bags.Names} {G : List (Ty × Kind)} :
    ∀ {ctx : List Param}, capsOk N G ctx = true → ∀ {x T}, Param.Param x T ∈ ctx →
      (capTy N G (erase T)).isSome = true
  | [], _, _, _, hm => by cases hm
  | .Param y U :: ctx, h, x, T, hm => by
    simp only [capsOk, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hm with he | hm
    · cases he; exact h.1
    · exact capsOk_mem h.2 hm

section
variable {O : Oracle} {Ps P : Program} {N : Inox.Bags.Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S0 : Sig}

/-- A value of a type of integers or Booleans in a program is of it in any program. -/
theorem ib_typed (hO : O.Sound) {Q Q' : Program} {env env' : Env} {T : Ty} {v : Value}
    (h : intOrBool T = true) (hv : O.has_type Q env v T = true) : O.has_type Q' env' v T = true := by
  obtain ⟨β, d1, d2⟩ := det_has_type_ib_two (O := O) (P := Q) (Q := Q') (env := env) (env' := env') h v
  exact (hO.det d2).trans ((hO.det d1).symm.trans hv)

/-- Typed captured values relate to typed values of the input. -/
theorem caps_back (hO : O.Sound) (hT : O.Answered) {G : List (Ty × Kind)}
    (hA : ∀ t k, (t, k) ∈ G → Admits O Ps P N R E T0 S0 t k) {ctx : List Param}
    (hs : capsOk N G ctx = true) {l l' : Expr} (hin : capsIn ctx l l' = true) {ps' : List Param} {b' : Expr}
    (hl' : l' = .Lambda ps' b') {vars' : List Binding} (hc : CtxTyped O P ctx ps' b' vars') :
    ∀ x kx, (capKinds N G ctx).lookup x = some kx → occurs_free x l = true →
      ∃ v v', lookup_var vars' x = .Ok v' ∧ CapQ O Ps N G ctx x v ∧ RelE O P N R E T0 S0 kx v v' := by
  intro x kx hx hf
  rw [capKinds_lookup] at hx
  cases hl : ctx_type ctx x with
  | none => rw [hl] at hx; cases hx
  | some T =>
  rw [hl] at hx
  cases hx
  have hmem := ctx_type_mem hl
  have hm := capsOk_mem hs hmem
  have hf' : occurs_free x l' = true := by
    have := List.all_eq_true.1 hin _ hmem
    simp only [hf, Bool.not_true, Bool.false_or] at this
    exact this
  subst hl'
  obtain ⟨T', v', e, hv', ht⟩ := hc x hf'
  rw [hl] at e
  cases e
  obtain ⟨⟨t, k⟩, hct⟩ := Option.isSome_iff_exists.1 hm
  simp only [capKind, hct, Option.map_some, Option.getD_some]
  generalize hE : erase T = T1 at hct ht
  cases T1
  case IntegerType =>
    simp only [capTy, Option.some.injEq, Prod.mk.injEq] at hct
    obtain ⟨rfl, rfl⟩ := hct
    exact ⟨v', v', hv', ⟨_, _, _, hl, by rw [hE]; rfl, ib_typed hO rfl ht⟩,
      (rel_ib (T := .IntegerType) hO hT rfl ht).toE⟩
  case BooleanType =>
    simp only [capTy, Option.some.injEq, Prod.mk.injEq] at hct
    obtain ⟨rfl, rfl⟩ := hct
    exact ⟨v', v', hv', ⟨_, _, _, hl, by rw [hE]; rfl, ib_typed hO rfl ht⟩,
      (rel_ib (T := .BooleanType) hO hT rfl ht).toE⟩
  case FunctionType as b =>
    have hct' := hct
    simp only [capTy] at hct
    have hmem := List.mem_of_find?_eq_some hct
    have he : encTy N t = .FunctionType as b := Inox.Input.tyEq_eq (by simpa using List.find?_some hct)
    obtain ⟨-, -, -, -, -, -, -, -, hadm⟩ := (Inox.Lowered.has_type_fn hO hT).1 ht
    rw [env_types, Inox.Bridge.resolve_empty hO, ← he] at hadm
    obtain ⟨f, hf, hr⟩ := ((hA t k hmem).iff v' (admissible_of_admitted hadm)).1 hadm
    exact ⟨f, v', hv', ⟨_, _, _, hl, by rw [hE]; exact hct', hf⟩, hr⟩
  all_goals simp [capTy] at hct

/-- **The soundness of `capLamsCheck`**: an entry of integer and Boolean parameters at a type of `G` with a
result of integers or Booleans is the encoding of a lambda of `lams` with the same parameters, at the kinds
of its captured variables, and its captured values, typed at their types, relate to values of the input
of `CapQ`. -/
theorem capLamsCheck_sound (hO : O.Sound) (hT : O.Answered) {S : CSig} (hS : S.sig.Grows S0) {Te : Types}
    {g : List (Id × Kind) → Expr → Kind} {lams : List (List Param × Expr)} {G : List (Ty × Kind)}
    {es : List LamEntry} (h : capLamsCheck Ps N S Te g lams G es = true)
    {ps' : List Param} {b' : Expr} {ctx : List Param} (he : (ps', b', ctx) ∈ es) {u : Ty}
    (hts : ∀ T ∈ param_types ps', intOrBool T = true) (hu : intOrBool u = true)
    (hm : (.FunctionType (param_types ps') u, .fn ((param_types ps').map ibKind) (ibKind u)) ∈ G) :
    ∃ ps b, (ps, b) ∈ lams ∧ param_types ps = param_types ps' ∧
      lamBodyTy Ps ps b (capCtx N G (.Lambda ps b) ctx) = some (erase u) ∧
      capsWf ps b (capCtx N G (.Lambda ps b) ctx) = true ∧
      Encodes N S0 (TeOf Te) false (fun x => (capKinds N G ctx).lookup x) (.Lambda ps b)
        (.Lambda ps' b') (.fn ((param_types ps').map ibKind) (ibKind u)) false ∧
      ((∀ t k, (t, k) ∈ G → Admits O Ps P N R E T0 S0 t k) → ∀ vars', CtxTyped O P ctx ps' b' vars' →
        ∀ x kx, (capKinds N G ctx).lookup x = some kx → occurs_free x (.Lambda ps b) = true →
          ∃ v v', lookup_var vars' x = .Ok v' ∧ CapQ O Ps N G ctx x v ∧
            RelE O P N R E T0 S0 kx v v') := by
  have h := List.all_eq_true.1 h _ he
  simp only [capLamCheck, Bool.and_eq_true] at h
  obtain ⟨⟨hs, -⟩, hG⟩ := h
  have hp := List.all_eq_true.1 hG _ hm
  simp only [ibsEq_refl hts, hu, Bool.and_true, Bool.not_true, Bool.false_or] at hp
  obtain ⟨⟨ps, b⟩, hl, hc⟩ := List.any_eq_true.1 hp
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
  have hty : lamBodyTy Ps ps b (capCtx N G (.Lambda ps b) ctx) = some (erase u) := by
    revert h4; cases lamBodyTy Ps ps b (capCtx N G (.Lambda ps b) ctx) <;> simp
    exact tyEq_eq
  exact ⟨ps, b, hl, ibsEq_eq h1, hty, h5, (encodesCheck_sound h3).grow hS,
    fun hA vars' hct => caps_back hO hT hA hs h2 rfl hct⟩

/-- The variables of the context of an entry that its lambda captures have types without
propositions. -/
theorem capLamsCheck_noProp {P0 : Program} {S : CSig} {Te : Types}
    {g : List (Id × Kind) → Expr → Kind} {lams : List (List Param × Expr)} {G : List (Ty × Kind)}
    {es : List LamEntry} (h : capLamsCheck P0 N S Te g lams G es = true)
    {ps' : List Param} {b' : Expr} {ctx : List Param} (he : (ps', b', ctx) ∈ es) {x : Id} {T : Ty}
    (hm : Param.Param x T ∈ ctx) (hx : occurs_free x (.Lambda ps' b') = true) :
    noProp (erase T) = true := by
  have h := List.all_eq_true.1 h _ he
  simp only [capLamCheck, Bool.and_eq_true] at h
  exact capsNoProp_sound h.1.2 hm hx

end

end Inox.BagInput
