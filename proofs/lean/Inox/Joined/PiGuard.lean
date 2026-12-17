/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.TypingGraphTy
import Inox.Joined.Applications
import Inox.Reached.Sound

/-!
# The typing symbols of function types as guards of quantifiers

A universal quantifier of the input over a function type (a pi type, maybe of a refined codomain
or a dependent domain) is lowered to a quantifier over the codes of the function values, of the
sort of the integers, guarded by the call of the typing symbol of the function type at the code
of the bound variable. `guardOk_typing` takes the guard as one of `GuardOk` where the lowerings
of the values of the type of the input are typed in the program of the query (`hlow`). For a
parameter of a primitive sort (`QPrimTy`), such as the integers of the codes, that holds of every
type of the input and every kind: each value of the sort is typed at it, whatever the program
(`hlow_prim`). So the guard of a quantifier over a function type is one of `GuardOk`, without the
lowering of function values that `hlow_lower` goes through for the types that `fieldTyOk`
accepts (`guardOk_typing_prim`).

`piTyOk` is the check of the type of a typing symbol and of the sort of its parameter for a
function type: the sort of the codes. `hlow_of_fieldTyOk_or_pi` joins the two hypotheses for the
check of typing symbols that takes either.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [FunTyping]

/-- The lowering hypothesis of `guardOk_typing` where the parameter of the quantifier is of a
primitive sort: a value of the sort is typed at it in any program, whatever the type `Tin` of the
input and the kind `k` that the typing symbol lowers it at. -/
theorem hlow_prim {O : Oracle} {P Ps : Program} {D : List Data} {K : Id → Option Id} {C : Codes}
    {env0 : Env} {k : LK} {Tin T : Ty} (hO : O.Sound) (hT : QPrimTy T) :
    ∀ v v', LTyped O Ps K C env0 k Tin v v' → ∀ w, trV D v' = trV D w →
      HasV D w T → ∃ u, trV D u = trV D w ∧ HasV D u T ∧ ∀ env', O.has_type P env' u T = true :=
  fun _ _ _ w _ hw => ⟨w, rfl, hw, has_type_of_hasV_prim hO hT hw⟩

/-- The call of a typing symbol that the graph answers by `typingGS`, of a parameter of a
primitive sort, such as that of the codes of the function values of a function type, is a guard
of `GuardOk`, whatever the type of the input. -/
theorem guardOk_typing_prim {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    {Ps : Program} {K : Id → Option Id} {C : Codes} {env0 : Env} {k : LK} {Tin : Ty} {f : Id}
    (hO : O.Sound) (hG : G f = some (typingGS D O Ps K C env0 k Tin)) {T : Ty} (hT : QPrimTy T)
    (env : Env) (x : Id) :
    Inox.Bridge.GuardOk G O P D env x T (.FunctionInvocation f [] [.Variable x]) :=
  guardOk_typing hG (hlow_prim hO hT) env x

/-- The type `Tin` of a typing symbol is a function type, maybe refined, and the parameter of the
symbol is of the sort `T` of the codes of the function values: the integers. -/
def piTyOk : Ty → Ty → Bool
  | .FunctionType _ _, .IntegerType => true
  | .RefinementType _ U _, T => piTyOk U T
  | _, _ => false

/-- The sort of the parameter of a typing symbol of a function type is that of the codes. -/
theorem piTyOk_int {Tin T : Ty} (h : piTyOk Tin T = true) : T = .IntegerType := by
  fun_induction piTyOk Tin T <;> simp_all

/-- The lowering hypothesis of `guardOk_typing` for a typing symbol whose type and parameter sort
`fieldTyOk` accepts (`hlow_lower`), or that of a function type over the codes (`piTyOk`,
`hlow_prim`). -/
theorem hlow_of_fieldTyOk_or_pi {O : Oracle} {fns : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    {K : Id → Option Id} {D : List Data} {M : List (Ty × Id)} {Rf : List Refinement}
    {I : Id → Option Id} {C : Codes} {eqs : List Equation} {extra : List FunDef}
    {fe : FunctionEquality} {cd : Value → Int} {k : LK} {Tin T : Ty}
    (hO : O.Sound) (hTW : O.TypingWF (.Program fns cs ss is eqm ft))
    (hTQ : O.TypingWF (programWithR D Rf eqs extra fe)) (hM : dataMapOk cs ss K D M = true)
    (hRC : RefCtors fns cs ss K D Rf I M)
    (hI : InvLow cd O (.Program fns cs ss is eqm ft) (programWithR D Rf eqs extra fe) K I)
    (hC : ∀ v, ∃ B, C (cd v) = some B ∧ B v) (hCf : CodeFun C) (hk : k.plain = true)
    (hf : (fieldTyOk M Tin T || piTyOk Tin T) = true) :
    ∀ v v', LTyped O (.Program fns cs ss is eqm ft) K C (.Env [] []) k Tin v v' → ∀ w,
      trV D v' = trV D w → HasV D w T → ∃ u, trV D u = trV D w ∧ HasV D u T ∧
        ∀ env', O.has_type (programWithR D Rf eqs extra fe) env' u T = true := by
  rcases Bool.or_eq_true_iff.mp hf with hf | hf
  · exact hlow_lower hO hTW hTQ hM hRC hI hC hCf hk hf
  · exact hlow_prim hO (Or.inl (piTyOk_int hf))

/-- The symbols `gs` are guards of `GuardsOk` where the graph answers each of them by `typingGS`,
with the lowerings of the values of the type of its input typed at its parameter's sort in the
program `P` of the query (`hlow` of `guardOk_typing`). -/
theorem guardsOk_typing {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}
    {env : Env} {gs : List Id}
    (h : ∀ s ∈ S, gs.contains s.name = true → ∀ y A, s.params = [(y, A)] →
      ∃ (Ps : Program) (K : Id → Option Id) (C : Codes) (env0 : Env) (k : LK) (Tin : Ty),
        G s.name = some (typingGS D O Ps K C env0 k Tin) ∧
        ∀ v v', LTyped O Ps K C env0 k Tin v v' → ∀ w, trV D v' = trV D w → HasV D w A →
          ∃ u, trV D u = trV D w ∧ HasV D u A ∧ ∀ env', O.has_type P env' u A = true) :
    Inox.Bridge.GuardsOk G O P D S env gs := by
  intro s hs hg y A hp x
  obtain ⟨_, _, _, _, _, _, hG, hlow⟩ := h s hs hg y A hp
  exact guardOk_typing hG hlow env x

/-- `guardsOk_typing` for symbols whose parameter is of a primitive sort, such as the typing
symbols of function types over the codes: any graph answer by `typingGS` will do. -/
theorem guardsOk_typing_prim {G : Graph} {O : Oracle} {P : Program} {D : List Data}
    {S : List Sig} {env : Env} {gs : List Id} (hO : O.Sound)
    (h : ∀ s ∈ S, gs.contains s.name = true → ∀ y A, s.params = [(y, A)] → QPrimTy A ∧
      ∃ (Ps : Program) (K : Id → Option Id) (C : Codes) (env0 : Env) (k : LK) (Tin : Ty),
        G s.name = some (typingGS D O Ps K C env0 k Tin)) :
    Inox.Bridge.GuardsOk G O P D S env gs :=
  guardsOk_typing fun s hs hg y A hp =>
    let ⟨hA, Ps, K, C, env0, k, Tin, hG⟩ := h s hs hg y A hp
    ⟨Ps, K, C, env0, k, Tin, hG, hlow_prim (P := P) hO hA⟩

end Inox.Joined
