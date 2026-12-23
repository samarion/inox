/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.KindLike
import Inox.Lowered.TypingClauses
import Inox.Bridge.Translation

/-!
# Typing symbols as functions of the SMT values

The intended model gives each function of the query without a definition a graph that answers
the same for arguments with the same SMT values (`GraphTy`). The typing of the lowered values
(`typingG`) doesn't, where two lowered values are the same SMT value, such as two lists of the
same elements in another order that are the same set. `typingGS` is its closure under the SMT
values: the typing symbol of `T` holds of a value where some value of the same SMT value is the
lowering of a value of `T`.

A kind of function values names the graph that applies them, which is of a variable and not of its
type, so the values of a type are those of all the kinds that are the same up to these graphs
(`LK.like`, `TypingAt`).

- `graphTy_typingGS`: a graph that answers a typing symbol, a function of one parameter to the
  Booleans, by `typingGS` answers it as `GraphTy` asks, for every type.
- `typingGB`: the same with a choice of the meaning at types of function values, which guards of
  arguments need to be the strict one (below).
- `typingGS_true`: where the call is `true`, a value of the same SMT value is the lowering of a
  value of the type of the input, which a quantifier guarded by the typing symbol needs.
- `typingGS_of`: the call is `true` at the lowering of a value of the type, which the typings of
  the variables of the query need.

The typing of a function value may be undetermined: whether it is of a type of refined parameters
or results may depend on evaluations that have no value. A quantifier over the function values of a
type holds of the ones whose typing isn't determined to fail, so the typing symbol of a type of
function values holds of these too, where they are of its erasure (`OpenAt`): otherwise a function
value of which it doesn't hold might have no arguments where its typing fails
(`Inox.Joined.fun_type_witness`), which the solver names.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [FunTyping] [FunCodes]

/-- A type of function values, possibly refined. -/
def isFnTy : Ty → Bool
  | .FunctionType _ _ | .PiType _ _ => true
  | .RefinementType _ T _ => isFnTy T
  | _ => false

/-- The erasure of a type of function values is one. -/
theorem isFnTy_erase : ∀ {T : Ty}, isFnTy T = true → isFnTy (erase T) = true
  | .FunctionType _ _, _ | .PiType _ _, _ => rfl
  | .RefinementType _ B _, h => by
    rw [erase_refinement]; exact isFnTy_erase (T := B) h

/-- A type is one of function values where its erasure is. -/
theorem isFnTy_erase_eq : ∀ T : Ty, isFnTy (erase T) = isFnTy T
  | .RefinementType _ B _ => by
    simp only [erase_refinement, isFnTy]; exact isFnTy_erase_eq B
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .TupleType _
  | .SetType _ | .BagType _ | .MapType _ _ | .FunctionType _ _ | .ADTType _ _ | .PropType
  | .PiType _ _ | .SigmaType _ _ => by simp [erase, isFnTy]

/-- The erasure of a type of function values has parameters and a result. -/
theorem erase_of_isFnTy : ∀ {T : Ty}, isFnTy T = true → ∃ Ts U, erase T = .FunctionType Ts U
  | .FunctionType _ _, _ | .PiType _ _, _ => by simp only [erase]; exact ⟨_, _, rfl⟩
  | .RefinementType _ B _, h => by
    rw [erase_refinement]; exact erase_of_isFnTy (T := B) h

/-- A function value `v` of the erasure of the type `T` of function values whose typing at `T` isn't
determined to fail. -/
def OpenFn (O : Oracle) (Ps : Program) (env : Env) (T : Ty) (v : Value) : Prop :=
  isFnTy T = true ∧ O.has_type Ps env v (erase T) = true ∧
    ¬O.DetC QEquiv.SQ (.has_type Ps env v T) false

/-- The value `v'` of the lowered program is the lowering of a function value of `OpenFn` of the
type `T`, at the kind `k` or one like it. -/
def OpenAt (O : Oracle) (Ps : Program) (K : CMap) (C : Codes) (env : Env) (k : LK)
    (T : Ty) (v' : Value) : Prop :=
  ∃ k', k.like k' = true ∧ ∃ v, OpenFn O Ps env T v ∧ VK K C k' v v'

open Classical in
/-- The interpretation of the typing symbol of the type `T` at the kind `k` in `env` in the
intended model, as a function of the SMT values: `true` at the values of the same SMT value as
the lowering of a value of `T`, or of a function value whose typing at `T` isn't determined to
fail. -/
noncomputable def typingGS (D : List Data) (O : Oracle) (Ps : Program) (K : CMap)
    (C : Codes) (env : Env) (k : LK) (T : Ty) : List Value → Result Value
  | [w] => .Ok (.BoolV (decide (∃ v', trV D v' = trV D w ∧
      (TypingAt O Ps K C env k T v' ∨ OpenAt O Ps K C env k T v'))))
  | _ => .Stuck

open Classical in
/-- `typingGS` with a choice of its meaning at types of function values: with `opn`, it is `true` also
of the function values whose typing isn't determined to fail. Without it, it is the strict meaning,
which the guards of the arguments of a function need: the input says that a contract of its result
holds only of arguments that are of the types of the parameters. -/
noncomputable def typingGB (opn : Bool) (D : List Data) (O : Oracle) (Ps : Program) (K : CMap)
    (C : Codes) (env : Env) (k : LK) (T : Ty) : List Value → Result Value
  | [w] => .Ok (.BoolV (decide (∃ v', trV D v' = trV D w ∧
      (TypingAt O Ps K C env k T v' ∨ opn = true ∧ OpenAt O Ps K C env k T v'))))
  | _ => .Stuck

theorem typingGB_open {D : List Data} {O : Oracle} {Ps : Program} {K : CMap} {C : Codes} {env : Env}
    {k : LK} {T : Ty} : typingGB true D O Ps K C env k T = typingGS D O Ps K C env k T := by
  funext vs
  match vs with
  | [_] =>
    unfold typingGB typingGS
    exact congrArg (fun b => Result.Ok (Value.BoolV b)) (decide_eq_decide.mpr (by
      simp only [true_and]))
  | [] | _ :: _ :: _ => rfl

/-- The two meanings of a typing symbol are the same at types of values other than function
values. -/
theorem typingGB_eq {opn : Bool} {D : List Data} {O : Oracle} {Ps : Program} {K : CMap} {C : Codes}
    {env : Env} {k : LK} {T : Ty} (hT : isFnTy T = false) :
    typingGB opn D O Ps K C env k T = typingGS D O Ps K C env k T := by
  have hn : ∀ v', ¬ OpenAt O Ps K C env k T v' := fun _ ⟨_, _, _, h, _⟩ => by
    rw [h.1] at hT; cases hT
  funext vs
  match vs with
  | [_] =>
    unfold typingGB typingGS
    exact congrArg (fun b => Result.Ok (Value.BoolV b)) (decide_eq_decide.mpr (by
      simp only [hn, and_false]))
  | [] | _ :: _ :: _ => rfl

/-- A graph that answers a typing symbol by `typingGB` answers it as `GraphTy` asks. -/
theorem graphTy_typingGB {opn : Bool} {G : Graph} {D : List Data} {O : Oracle} {Ps : Program}
    {K : CMap} {C : Codes} {env : Env} {k : LK} {T : Ty} {s : Sig} {A : Ty}
    (hG : G s.name = some (typingGB opn D O Ps K C env k T)) (hp : s.params.map Prod.snd = [A])
    (hr : s.ret = .BooleanType) : GraphTy G D s := by
  refine ⟨_, hG, fun vs v hvs hv => ?_⟩
  rw [hp] at hvs
  obtain ⟨w, rfl⟩ : ∃ w, vs = [w] := by
    cases hvs with
    | cons _ h => cases h; exact ⟨_, rfl⟩
  simp only [typingGB, Result.Ok.injEq] at hv
  subst hv
  refine ⟨by rw [hr]; exact trivial, fun vs' v' hvs' heq hv' => ?_⟩
  rw [hp] at hvs'
  obtain ⟨w', rfl⟩ : ∃ w', vs' = [w'] := by
    cases hvs' with
    | cons _ h => cases h; exact ⟨_, rfl⟩
  have e : trV D w = trV D w' := by simpa using heq
  simp only [typingGB, Result.Ok.injEq] at hv'
  subst hv'
  rw [e]

/-- A graph that answers a typing symbol by `typingGS` answers it as `GraphTy` asks. -/
theorem graphTy_typingGS {G : Graph} {D : List Data} {O : Oracle} {Ps : Program}
    {K : CMap} {C : Codes} {env : Env} {k : LK} {T : Ty} {s : Sig} {A : Ty}
    (hG : G s.name = some (typingGS D O Ps K C env k T)) (hp : s.params.map Prod.snd = [A])
    (hr : s.ret = .BooleanType) : GraphTy G D s :=
  graphTy_typingGB (hG.trans (congrArg some typingGB_open.symm)) hp hr

open Classical in
/-- Where the call of a typing symbol with either meaning is `true`, a value of the same SMT value is
the lowering of a value of the type, or, with `opn`, of a function value whose typing isn't
determined to fail. -/
theorem typingGB_true {opn : Bool} {D : List Data} {O : Oracle} {Ps : Program} {K : CMap}
    {C : Codes} {env : Env} {k : LK} {T : Ty} {w : Value}
    (h : typingGB opn D O Ps K C env k T [w] = .Ok (.BoolV true)) :
    ∃ v', trV D v' = trV D w ∧
      (TypingAt O Ps K C env k T v' ∨ opn = true ∧ OpenAt O Ps K C env k T v') := by
  unfold typingGB at h
  simp only [Result.Ok.injEq, Value.BoolV.injEq] at h
  exact of_decide_eq_true h

open Classical in
/-- The call of a typing symbol with either meaning is `true` at the lowering of a value of the
type. -/
theorem typingGB_of {opn : Bool} {D : List Data} {O : Oracle} {Ps : Program} {K : CMap}
    {C : Codes} {env : Env} {k : LK} {T : Ty} {v' : Value} (h : TypingAt O Ps K C env k T v') :
    typingGB opn D O Ps K C env k T [v'] = .Ok (.BoolV true) := by
  unfold typingGB
  exact congrArg (fun b => Result.Ok (Value.BoolV b))
    (decide_eq_true (show ∃ u', trV D u' = trV D v' ∧
      (TypingAt O Ps K C env k T u' ∨ opn = true ∧ OpenAt O Ps K C env k T u') from ⟨v', rfl, .inl h⟩))

open Classical in
/-- Where the call of a typing symbol is `true`, a value of the same SMT value is the lowering of
a value of the type, or of a function value whose typing isn't determined to fail, at a kind like
that of the symbol. -/
theorem typingGS_true_or {D : List Data} {O : Oracle} {Ps : Program} {K : CMap}
    {C : Codes} {env : Env} {k : LK} {T : Ty} {w : Value}
    (h : typingGS D O Ps K C env k T [w] = .Ok (.BoolV true)) :
    ∃ v', trV D v' = trV D w ∧ ∃ k', k.like k' = true ∧ ∃ v,
      (O.has_type Ps env v T = true ∨ OpenFn O Ps env T v) ∧ VK K C k' v v' := by
  unfold typingGS at h
  simp only [Result.Ok.injEq, Value.BoolV.injEq] at h
  obtain ⟨v', he, ⟨k', hk, v, ht, hv⟩ | ⟨k', hk, v, ht, hv⟩⟩ := of_decide_eq_true h
  · exact ⟨v', he, k', hk, v, .inl ht, hv⟩
  · exact ⟨v', he, k', hk, v, .inr ht, hv⟩

/-- Where the call of a typing symbol of a type of values other than function values is `true`, a
value of the same SMT value is the lowering of a value of the type, at a kind like that of the
symbol. -/
theorem typingGS_true {D : List Data} {O : Oracle} {Ps : Program} {K : CMap}
    {C : Codes} {env : Env} {k : LK} {T : Ty} {w : Value} (hT : isFnTy T = false)
    (h : typingGS D O Ps K C env k T [w] = .Ok (.BoolV true)) :
    ∃ v', trV D v' = trV D w ∧ ∃ k', k.like k' = true ∧ ∃ v, LTyped O Ps K C env k' T v v' := by
  obtain ⟨v', he, k', hk, v, ht | ht, hv⟩ := typingGS_true_or h
  · exact ⟨v', he, k', hk, v, ht, hv⟩
  · rw [ht.1] at hT; cases hT

open Classical in
/-- The call of a typing symbol is `true` at the lowering of a value of the type, at a kind like
that of the symbol. -/
theorem typingGS_of {D : List Data} {O : Oracle} {Ps : Program} {K : CMap}
    {C : Codes} {env : Env} {k : LK} {T : Ty} {v' : Value}
    (h : TypingAt O Ps K C env k T v') :
    typingGS D O Ps K C env k T [v'] = .Ok (.BoolV true) := by
  unfold typingGS
  exact congrArg (fun b => Result.Ok (Value.BoolV b))
    (decide_eq_true (show ∃ u', trV D u' = trV D v' ∧
      (TypingAt O Ps K C env k T u' ∨ OpenAt O Ps K C env k T u') from ⟨v', rfl, .inl h⟩))

open Classical in
/-- The call of a typing symbol is `true` at the lowering of a function value whose typing isn't
determined to fail. -/
theorem typingGS_of_open {D : List Data} {O : Oracle} {Ps : Program} {K : CMap}
    {C : Codes} {env : Env} {k : LK} {T : Ty} {v' : Value}
    (h : OpenAt O Ps K C env k T v') :
    typingGS D O Ps K C env k T [v'] = .Ok (.BoolV true) := by
  unfold typingGS
  exact congrArg (fun b => Result.Ok (Value.BoolV b))
    (decide_eq_true (show ∃ u', trV D u' = trV D v' ∧
      (TypingAt O Ps K C env k T u' ∨ OpenAt O Ps K C env k T u') from ⟨v', rfl, .inr h⟩))

open Classical in
/-- `typingGS_true_or` with either meaning of the typing symbol. -/
theorem typingGB_true_or {opn : Bool} {D : List Data} {O : Oracle} {Ps : Program} {K : CMap}
    {C : Codes} {env : Env} {k : LK} {T : Ty} {w : Value}
    (h : typingGB opn D O Ps K C env k T [w] = .Ok (.BoolV true)) :
    ∃ v', trV D v' = trV D w ∧ ∃ k', k.like k' = true ∧ ∃ v,
      (O.has_type Ps env v T = true ∨ OpenFn O Ps env T v) ∧ VK K C k' v v' := by
  obtain ⟨v', he, ⟨k', hk, v, ht, hv⟩ | ⟨-, k', hk, v, ht, hv⟩⟩ := typingGB_true h
  · exact ⟨v', he, k', hk, v, .inl ht, hv⟩
  · exact ⟨v', he, k', hk, v, .inr ht, hv⟩

/-- `typingGS_true` with either meaning of the typing symbol. -/
theorem typingGB_noFn {opn : Bool} {D : List Data} {O : Oracle} {Ps : Program} {K : CMap}
    {C : Codes} {env : Env} {k : LK} {T : Ty} {w : Value} (hT : isFnTy T = false)
    (h : typingGB opn D O Ps K C env k T [w] = .Ok (.BoolV true)) :
    ∃ v', trV D v' = trV D w ∧ ∃ k', k.like k' = true ∧ ∃ v, LTyped O Ps K C env k' T v v' :=
  typingGS_true hT (typingGB_eq hT ▸ h)

/-- Where the SMT values of a type of values other than function values are those of one value each
(`trV` is injective on them), `typingGS` is `typingG`. -/
theorem typingGS_eq {D : List Data} {O : Oracle} {Ps : Program} {K : CMap}
    {C : Codes} {env : Env} {k : LK} {T : Ty} {w : Value} (hT : isFnTy T = false)
    (hk : k.noFn = true)
    (hinj : ∀ v', trV D v' = trV D w → TypingOf O Ps K C env k T v' → v' = w) :
    typingGS D O Ps K C env k T [w] = typingG O Ps K C env k T [w] := by
  unfold typingGS typingG
  refine congrArg (fun b => Result.Ok (Value.BoolV b)) (decide_eq_decide.mpr ⟨?_, ?_⟩)
  · rintro ⟨v', he, ht | ⟨_, _, _, ho, _⟩⟩
    swap
    · rw [ho.1] at hT; cases hT
    exact hinj v' he ((typingAt_iff hk).mp ht) ▸ (typingAt_iff hk).mp ht
  · intro ht
    exact ⟨w, rfl, .inl (typingAt_of ht)⟩

end Inox.Joined
