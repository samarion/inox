/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.EncodedLams
import Inox.EncodesCheck
import Inox.Lowered.TypingOf

/-!
# The values that the lambdas of the encoded program capture: the check

`encOracle_closure` (EncodedLams.lean) shows that the oracle of an encoded program admits the closures
of an encoded lambda of integer and Boolean parameters and result, where the values that it captures
relate to values of the input (`hcap`). `lamsCheck` decides what that needs of the lambdas of the
encoded program, given by their parameters, bodies and the types of the variables that they capture,
innermost first (`LamEntry`): each captured variable is an integer, a Boolean, or a function of a type
that quantifiers range over (`G`), and at each type of `G` of integer and Boolean parameters and result
with the parameters of the lambda, a lambda of the input encodes to it (`encodesCheck`). Its soundness
(`lamsCheck_sound`) gives that lambda, its encoding at the kinds of the captured variables
(`capKinds`), and turns captured values that are typed at their types (`CtxTyped`) into values of the
input that they relate to, typed at the types of the input (`CapQ`): integers and Booleans relate to
themselves, and functions go back to the input through `Admits.iff`, since a typed function is
admitted. It holds for any oracle and any list of entries.
-/

namespace Inox.BagInput
open Inox.Semantics Inox.Encoded Inox.Input Inox.Joined

/-- A lambda of the encoded program: its parameters, its body, and the variables that it captures
with their types, innermost first. -/
abbrev LamEntry := List Param × Expr × List (Id × Ty)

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

/-- The kinds of the captured variables. -/
def capKinds (N : Inox.Bags.Names) (G : List (Ty × Kind)) (ctx : List (Id × Ty)) : List (Id × Kind) :=
  ctx.map fun p => (p.1, ((capTy N G p.2).map Prod.snd).getD .int)

/-- Whether the captured variables of the encoded lambda `e` are of `capTy`, and, at each type of `G`
of integer and Boolean parameters and result with its parameters, a lambda of `lams` with the same
parameters encodes to it. -/
def lamCheck (N : Inox.Bags.Names) (S : CSig) (Te : Types) (g : List (Id × Kind) → Expr → Kind)
    (lams : List (List Param × Expr)) (G : List (Ty × Kind)) (e : LamEntry) : Bool :=
  e.2.2.all (fun p => (capTy N G p.2).isSome) &&
  G.all fun p => match p.1 with
    | .FunctionType ts u =>
      !(ibsEq ts (param_types e.1) && intOrBool u) ||
        lams.any fun l => ibsEq (param_types l.1) (param_types e.1) &&
          encodesCheck N S Te g false (capKinds N G e.2.2) (.Lambda l.1 l.2) (.Lambda e.1 e.2.1) p.2 false
    | _ => true

/-- Whether `lamCheck` holds of every entry. -/
def lamsCheck (N : Inox.Bags.Names) (S : CSig) (Te : Types) (g : List (Id × Kind) → Expr → Kind)
    (lams : List (List Param × Expr)) (G : List (Ty × Kind)) (es : List LamEntry) : Bool :=
  es.all (lamCheck N S Te g lams G)

/-- The captured variables have values in `vars'`, of their types in the program `P`. -/
def CtxTyped (O : Oracle) (P : Program) (ctx : List (Id × Ty)) (vars' : List Binding) : Prop :=
  ∀ x T, ctx.lookup x = some T → ∃ v', lookup_var vars' x = .Ok v' ∧ O.has_type P (.Env [] []) v' T = true

/-- The value `v` of the input is of the type of the input of the captured variable `x`. -/
def CapQ (O : Oracle) (Ps : Program) (N : Inox.Bags.Names) (G : List (Ty × Kind)) (ctx : List (Id × Ty))
    (x : Id) (v : Value) : Prop :=
  ∃ T t k, ctx.lookup x = some T ∧ capTy N G T = some (t, k) ∧ O.has_type Ps (.Env [] []) v t = true

theorem lookup_map {α β γ : Type} [BEq α] (f : β → γ) : ∀ (l : List (α × β)) (x : α),
    (l.map fun p => (p.1, f p.2)).lookup x = (l.lookup x).map f
  | [], _ => rfl
  | (a, b) :: l, x => by
    simp only [List.map_cons, List.lookup_cons]
    split <;> simp_all [lookup_map f l x]

theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] : ∀ {l : List (α × β)} {x : α} {b : β},
    l.lookup x = some b → (x, b) ∈ l
  | [], _, _, h => by simp at h
  | (a, b') :: l, x, b, h => by
    simp only [List.lookup_cons] at h
    split at h
    · next he =>
      cases h
      rw [beq_iff_eq] at he
      subst he
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

section
variable {O : Oracle} {Ps P : Program} {N : Inox.Bags.Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {Ko : Value → Prop} {S0 : Sig}

/-- A value of a type of integers or Booleans in a program is of it in any program. -/
theorem ib_typed (hO : O.Sound) {Q Q' : Program} {env env' : Env} {T : Ty} {v : Value}
    (h : intOrBool T = true) (hv : O.has_type Q env v T = true) : O.has_type Q' env' v T = true := by
  obtain ⟨β, d1, d2⟩ := det_has_type_ib_two (O := O) (P := Q) (Q := Q') (env := env) (env' := env') h v
  exact (hO.det d2).trans ((hO.det d1).symm.trans hv)

/-- Typed captured values relate to typed values of the input. -/
theorem caps_back (hO : O.Sound) (hT : O.Answered) {G : List (Ty × Kind)}
    (hA : ∀ t k, (t, k) ∈ G → Admits O Ps P N R E T0 Ko S0 t k) {ctx : List (Id × Ty)}
    (hs : ctx.all (fun p => (capTy N G p.2).isSome) = true) {vars' : List Binding}
    (hc : CtxTyped O P ctx vars') :
    ∀ x kx, (capKinds N G ctx).lookup x = some kx →
      ∃ v v', lookup_var vars' x = .Ok v' ∧ CapQ O Ps N G ctx x v ∧ RelE O P N R E T0 Ko S0 kx v v' := by
  intro x kx hx
  rw [capKinds, lookup_map (fun T => ((capTy N G T).map Prod.snd).getD .int)] at hx
  cases hl : ctx.lookup x with
  | none => rw [hl] at hx; cases hx
  | some T =>
  rw [hl] at hx
  cases hx
  have hm := List.all_eq_true.1 hs _ (mem_of_lookup hl)
  obtain ⟨⟨t, k⟩, hct⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨v', hv', ht⟩ := hc x T hl
  simp only [hct, Option.map_some, Option.getD_some]
  cases T
  case IntegerType =>
    simp only [capTy, Option.some.injEq, Prod.mk.injEq] at hct
    obtain ⟨rfl, rfl⟩ := hct
    exact ⟨v', v', hv', ⟨_, _, _, hl, rfl, ib_typed hO rfl ht⟩,
      (rel_ib (T := .IntegerType) hO hT rfl ht).toE⟩
  case BooleanType =>
    simp only [capTy, Option.some.injEq, Prod.mk.injEq] at hct
    obtain ⟨rfl, rfl⟩ := hct
    exact ⟨v', v', hv', ⟨_, _, _, hl, rfl, ib_typed hO rfl ht⟩,
      (rel_ib (T := .BooleanType) hO hT rfl ht).toE⟩
  case FunctionType as b =>
    simp only [capTy] at hct
    have hmem := List.mem_of_find?_eq_some hct
    have he : encTy N t = .FunctionType as b := Inox.Input.tyEq_eq (by simpa using List.find?_some hct)
    obtain ⟨-, -, -, -, -, -, -, -, hadm⟩ := (Inox.Lowered.has_type_fn hO hT).1 ht
    rw [env_types, Inox.Bridge.resolve_empty hO, ← he] at hadm
    obtain ⟨f, hf, hr⟩ := ((hA t k hmem).iff v' (admissible_of_admitted hadm)).1 hadm
    exact ⟨f, v', hv', ⟨_, _, _, hl, hct, hf⟩, hr⟩
  all_goals simp [capTy] at hct

/-- **The soundness of `lamsCheck`**: an entry of integer and Boolean parameters at a type of `G` with a
result of integers or Booleans is the encoding of a lambda of `lams` with the same parameters, at the kinds
of its captured variables, and its captured values, typed at their types, relate to values of the input
of `CapQ`. -/
theorem lamsCheck_sound (hO : O.Sound) (hT : O.Answered) {S : CSig} {Te : Types}
    {g : List (Id × Kind) → Expr → Kind} {lams : List (List Param × Expr)} {G : List (Ty × Kind)}
    {es : List LamEntry} (h : lamsCheck N S Te g lams G es = true)
    {ps' : List Param} {b' : Expr} {ctx : List (Id × Ty)} (he : (ps', b', ctx) ∈ es) {u : Ty}
    (hts : ∀ T ∈ param_types ps', intOrBool T = true) (hu : intOrBool u = true)
    (hm : (.FunctionType (param_types ps') u, .fn ((param_types ps').map ibKind) (ibKind u)) ∈ G) :
    ∃ ps b, (ps, b) ∈ lams ∧ param_types ps = param_types ps' ∧
      Encodes N S.sig (TeOf Te) false (fun x => (capKinds N G ctx).lookup x) (.Lambda ps b)
        (.Lambda ps' b') (.fn ((param_types ps').map ibKind) (ibKind u)) false ∧
      ((∀ t k, (t, k) ∈ G → Admits O Ps P N R E T0 Ko S.sig t k) → ∀ vars', CtxTyped O P ctx vars' →
        ∀ x kx, (capKinds N G ctx).lookup x = some kx →
          ∃ v v', lookup_var vars' x = .Ok v' ∧ CapQ O Ps N G ctx x v ∧
            RelE O P N R E T0 Ko S.sig kx v v') := by
  have h := List.all_eq_true.1 h _ he
  simp only [lamCheck, Bool.and_eq_true] at h
  obtain ⟨hs, hG⟩ := h
  have hp := List.all_eq_true.1 hG _ hm
  simp only [ibsEq_refl hts, hu, Bool.and_true, Bool.not_true, Bool.false_or] at hp
  obtain ⟨⟨ps, b⟩, hl, hc⟩ := List.any_eq_true.1 hp
  rw [Bool.and_eq_true] at hc
  exact ⟨ps, b, hl, ibsEq_eq hc.1, encodesCheck_sound hc.2,
    fun hA vars' hct => caps_back hO hT hA hs hct⟩

end

end Inox.BagInput
