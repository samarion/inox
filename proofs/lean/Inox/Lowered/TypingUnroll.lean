/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.TypingClauses
import all Inox.Semantics
import all Inox.FEval

@[expose] public section

/-!
# The unrolled typings of datatypes, dependent tuples and functions are their typings

`TypingClauses` shows that the clauses that a typing unfolds to are the typing for refinements and
tuples. This module does so for the types whose parts depend on each other or that are unrolled
without end:

- `adt_clause`: the typings of the fields of a construction, each with the values of the fields
  before it, and the invariant of the datatype, are the typing of the datatype;
- `sigma_clause`: the typings of the components of a dependent tuple are its typing;
- `open_clause`: the typing of a function value is unrolled to the typings of the results of its
  applications, one after the other, and an open literal for those to come. Where that literal
  is the typing of the function, the unrolling is the typing of the function, however many
  applications are unrolled, as the typing gives that of each result (`fn_app_typed`,
  `pi_app_typed`).

Each is an equality of values, both ways, so it holds under any guard and in any position.

The parts are any expressions, not only calls of typing symbols: `PartsEval` says that each
evaluates to the typing of its part, at every value of the input that the parts before it are the
lowerings of. So a part may itself be unrolled.
-/

namespace Inox.Lowered

open Inox.Semantics

variable {A : Asm} {G : Graph} {O : Oracle} {Ps P : Program} {C : Codes} {K : CMap}

open Classical in
/-- The expressions `es` evaluate to the typings of the parts `vs'`, of the types of `ps` at the
kinds `ks`, each in `E` with any values of the input that the parts before it are lowered from
bound to the names of their parameters. -/
def PartsEval (A : Asm) (G : Graph) (O : Oracle) (Ps P : Program) (K : CMap) (C : Codes) (n : Int)
    (env' : Env) : Env → List LK → List Param → List Expr → List Value → Prop
  | _, [], [], [], [] => True
  | E, k :: ks, .Param x U :: ps, e :: es, v' :: vs' =>
    fevalA A G O P n env' e = .Ok (.BoolV (decide (TypingOf O Ps K C E k U v'))) ∧
      ∀ v, LTyped O Ps K C E k U v v' →
        PartsEval A G O Ps P K C n env' (env_bind E x v) ks ps es vs'
  | _, _, _, _, _ => False

open Classical in
/-- The conjunction of the typings of the parts, and of `rest`, which evaluates to `Q` at the
values of the parts, is `true` exactly where the parts are lowered from values of their types
that `Q` holds of. -/
theorem feval_parts {n : Int} {env' : Env} {rest : List Expr} :
    ∀ {ps : List Param} {E : Env} {ks : List LK} {es : List Expr} {vs' : List Value}
      {Q : List Value → Prop}, PartsEval A G O Ps P K C n env' E ks ps es vs' →
      (∀ vs, LTypedPs O Ps K C E ks ps vs vs' →
        feval_andA A G O P n env' rest = .Ok (.BoolV (decide (Q vs)))) →
      feval_andA A G O P n env' (es ++ rest) =
        .Ok (.BoolV (decide (∃ vs, LTypedPs O Ps K C E ks ps vs vs' ∧ Q vs)))
  | [], E, ks, es, vs', Q, h, hr => by
    rcases ks with _ | _ <;> rcases es with _ | _ <;> rcases vs' with _ | _ <;>
      simp only [PartsEval] at h
    rw [List.nil_append, hr [] trivial]
    congr 2
    refine decide_eq_decide.mpr ⟨fun h => ⟨[], trivial, h⟩, fun ⟨vs, h, hQ⟩ => ?_⟩
    cases vs with
    | nil => exact hQ
    | cons _ _ => simp [LTypedPs] at h
  | .Param x U :: ps, E, ks, es, vs', Q, h, hr => by
    rcases ks with _ | ⟨k, ks⟩ <;> rcases es with _ | ⟨e, es⟩ <;> rcases vs' with _ | ⟨v', vs'⟩ <;>
      simp only [PartsEval] at h
    obtain ⟨he, hs⟩ := h
    rw [List.cons_append, feval_andA, feval_boolA_of he]
    by_cases hU : TypingOf O Ps K C E k U v'
    · simp only [decide_eq_true hU, ↓reduceDIte]
      have key : ∀ v, LTyped O Ps K C E k U v v' → feval_andA A G O P n env' (es ++ rest) =
          .Ok (.BoolV (decide (∃ vs, LTypedPs O Ps K C (env_bind E x v) ks ps vs vs' ∧
            Q (v :: vs)))) := fun v hv =>
        feval_parts (Q := fun vs => Q (v :: vs)) (hs v hv) fun vs hvs => hr (v :: vs) ⟨hv, hvs⟩
      obtain ⟨v, hv⟩ := hU
      rw [key v hv]
      congr 2
      refine decide_eq_decide.mpr ⟨fun ⟨vs, h, hQ⟩ => ⟨v :: vs, ⟨hv, h⟩, hQ⟩, fun ⟨ws, h, hQ⟩ => ?_⟩
      cases ws with
      | nil => simp [LTypedPs] at h
      | cons w ws =>
        have e := (key v hv).symm.trans (key w h.1)
        simp only [Result.Ok.injEq, Value.BoolV.injEq] at e
        exact (decide_eq_decide.mp e).mpr ⟨ws, h.2, hQ⟩
    · simp only [decide_eq_false hU, Bool.false_eq_true, ↓reduceDIte]
      refine congrArg (fun b => Result.Ok (Value.BoolV b)) (decide_eq_false ?_).symm
      rintro ⟨ws, h, -⟩
      cases ws with
      | nil => simp [LTypedPs] at h
      | cons w ws => exact hU ⟨w, h.1⟩

/-- The conjunction of one Boolean. -/
theorem feval_and_last {n : Int} {env' : Env} {e : Expr} {b : Bool}
    (h : fevalA A G O P n env' e = .Ok (.BoolV b)) :
    feval_andA A G O P n env' [e] = .Ok (.BoolV b) := by
  rw [feval_andA, feval_boolA_of h]
  cases b <;> simp [feval_andA]

/-- The components of a dependent tuple are typed as fields of the parameters and of a last one,
whose name nothing mentions. -/
theorem lTypedSigma_iff {z : Id} {tb : Ty} : ∀ {ps : List Param} {E : Env} {ks : List LK}
    {vs vs' : List Value}, LTypedSigma O Ps K C E ks ps tb vs vs' ↔
      LTypedPs O Ps K C E ks (ps ++ [.Param z tb]) vs vs'
  | [], E, ks, vs, vs' => by
    rcases ks with _ | ⟨k, _ | _⟩ <;> rcases vs with _ | ⟨v, _ | _⟩ <;>
      rcases vs' with _ | ⟨v', _ | _⟩ <;> simp [LTypedSigma, LTypedPs]
  | .Param x t :: ps, E, ks, vs, vs' => by
    rcases ks with _ | ⟨k, ks⟩ <;> rcases vs with _ | ⟨v, vs⟩ <;>
      rcases vs' with _ | ⟨v', vs'⟩ <;>
      simp only [LTypedSigma, LTypedPs, List.cons_append, lTypedSigma_iff (z := z) (ps := ps)]

open Classical in
/-- An unrolled typing with an open literal `e` for what is still to unroll: where `e` is the typing
of a value and that typing gives each of the unrolled parts `es`, the unrolling is the typing. -/
theorem open_clause {n : Int} {env' : Env} {E : Env} {k : LK} {T : Ty} {v' : Value} {e : Expr}
    (he : fevalA A G O P n env' e = .Ok (.BoolV (decide (TypingOf O Ps K C E k T v')))) :
    ∀ {es : List Expr}, (∀ a ∈ es, ∃ b, fevalA A G O P n env' a = .Ok (.BoolV b) ∧
      (TypingOf O Ps K C E k T v' → b = true)) →
    fevalA A G O P n env' (.And (es ++ [e])) =
      .Ok (.BoolV (decide (TypingOf O Ps K C E k T v')))
  | [], _ => by
    rw [List.nil_append, fevalA]
    exact feval_and_last he
  | a :: es, h => by
    obtain ⟨b, ha, hb⟩ := h a (List.mem_cons_self ..)
    have ih := open_clause he (es := es) fun a' h' => h a' (List.mem_cons_of_mem _ h')
    rw [fevalA] at ih
    rw [List.cons_append, fevalA, feval_andA, feval_boolA_of ha]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceDIte]
      exact congrArg (fun b => Result.Ok (Value.BoolV b))
        (decide_eq_false fun h' => Bool.false_ne_true (hb h')).symm
    · simp only [↓reduceDIte]; exact ih

section Clauses
variable (hO : O.Sound) (hTW : O.Answered)
include hO hTW

open Classical in
/-- The clause of the typing of a dependent tuple type, the conjunction of the typings of its
components, is its typing at a lowered tuple. -/
theorem sigma_clause {z : Id} {E : Env} {ks : List LK} {ps : List Param} {tb : Ty} {n : Int}
    {env' : Env} {es : List Expr} {vs' : List Value}
    (h : PartsEval A G O Ps P K C n env' E ks (ps ++ [.Param z tb]) es vs') :
    fevalA A G O P n env' (.And es) =
      .Ok (.BoolV (decide (TypingOf O Ps K C E (.tuple ks) (.SigmaType ps tb) (.TupleV vs')))) := by
  have := feval_parts (rest := []) (Q := fun _ => True) h fun _ _ => by simp [feval_andA]
  rw [List.append_nil] at this
  rw [fevalA, this]
  congr 2
  refine decide_eq_decide.mpr ⟨fun ⟨vs, hvs, _⟩ => ⟨.TupleV vs, typed_fold hO hTW
    (by simpa [VK] using lTypedPs_vks hvs) ⟨vs, vs', rfl, rfl, ?_⟩⟩, fun ⟨v, hv⟩ => ?_⟩
  · simpa [LK.comps] using lTypedSigma_iff.mpr hvs
  · obtain ⟨vs, rfl, hs⟩ := (has_type_sigma hO hTW).mp hv.1
    obtain ⟨vs'', hv', hks⟩ := vk_tuple hv.2
    have hl := lTypedSigma_of (O := O) hs hks
    simp only [LK.TupOf, Value.TupleV.injEq] at hv'
    subst hv'
    exact ⟨vs, lTypedSigma_iff.mp (by simpa [LK.comps] using hl), trivial⟩

open Classical in
/-- The clause of the typing of a datatype type at a construction of `c'`, the constructor that
`c` is lowered to: the conjunction of the typings `es` of its fields, and of `inv'`, which evaluates
to the invariant of the datatype at the values that the fields are lowered from, is the typing
of the datatype. The type arguments are any, and the types of the fields may mention the
fields before them. -/
theorem adt_clause {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {fe : FunctionEquality} {ft : FunctionTypes}
    {E : Env} {s s1 c c0 c' s0 : Id} {args θ : List Ty} {tparams : List Id} {fields : List Param}
    {inv eq : Option Id} {ks : List LK} {tps' : List Ty} {vs' : List Value} {n : Int} {env' : Env}
    {es : List Expr} {inv' : Expr}
    (hc : lookup_ctor cs c = .Ok (.Constructor c0 s fields))
    (hs : lookup_sort ss s = .Ok (.Sort s0 tparams inv eq))
    (hK : K c θ = some c') (hks : K.kinds c θ = some (s1, ks))
    (hinj : ∀ d θ' ks', K d θ' = some c' → K.kinds d θ' = some (s1, ks') → d = c ∧ ks' = ks)
    (hrep : ∀ tps vs, C.rep c tps vs = vs)
    (hes : PartsEval A G O (.Program fs cs ss is fe ft) P K C n env'
      (Env.Env (bind_types tparams args (env_types E)) []) ks fields es vs')
    (hinv : ∀ vs, LTypedPs O (.Program fs cs ss is fe ft) K C
        (Env.Env (bind_types tparams args (env_types E)) []) ks fields vs vs' →
      fevalA A G O P n env' inv' = .Ok (.BoolV (decide (∀ f, inv = some f →
        O.invariant_holds (.Program fs cs ss is fe ft) f args (env_types E)
          (.ADTV c (erase_all (O.resolve_all (env_types E) args)) vs) = true)))) :
    fevalA A G O P n env' (.And (es ++ [inv'])) =
      .Ok (.BoolV (decide (TypingOf O (.Program fs cs ss is fe ft) K C E (.data s1)
        (.ADTType s args) (.ADTV c' tps' vs')))) := by
  rw [fevalA, feval_parts (rest := [inv']) (Q := fun vs => ∀ f, inv = some f →
    O.invariant_holds (.Program fs cs ss is fe ft) f args (env_types E)
      (.ADTV c (erase_all (O.resolve_all (env_types E) args)) vs) = true) hes
    fun vs hvs => (feval_and_last (hinv vs hvs)).trans (by congr)]
  congr 2
  refine decide_eq_decide.mpr ⟨fun ⟨vs, hvs, hi⟩ =>
    ⟨.ADTV c (erase_all (O.resolve_all (env_types E) args)) vs, ?_, ?_⟩, fun ⟨v, hv⟩ => ?_⟩
  · exact (has_type_adt hO hTW).mpr ⟨c, _, vs, c0, fields, s0, tparams, inv, eq, rfl, hc, hs, rfl,
      paramsTyped_of_lTypedPs hvs, hi⟩
  · exact vk_adt_iff.mpr ⟨c', tps', θ, ks, vs', rfl, hK, hks, by
      rw [hrep]; exact lTypedPs_vks hvs⟩
  · obtain ⟨d, tps, vs, d0, fields', s2, tparams', invf, eq', rfl, hd, hs', rfl, hp, hi⟩ :=
      (has_type_adt hO hTW).mp hv.1
    obtain ⟨_, _, θ', ks', _, e, hK', hks', hvs⟩ := vk_adt_iff.mp hv.2
    cases e
    obtain ⟨rfl, rfl⟩ := hinj _ _ _ hK' hks'
    cases hc.symm.trans hd
    cases hs.symm.trans hs'
    rw [hrep] at hvs
    exact ⟨vs, lTypedPs_of hp hvs, hi⟩

/-- The typing of a function value gives the typing of the lowered result `r'` of an application
of it to arguments of its parameter types. -/
theorem fn_app_typed {E : Env} {k kr : LK} {As : List Ty} {B : Ty} {f f' r r' : Value}
    {ks : List LK} {vs vs' : List Value} {fuel : Int}
    (hf : LTyped O Ps K C E k (.FunctionType As B) f f') (hvs : LTypedL O Ps K C E ks As vs vs')
    (ha : apply O Ps true fuel f vs = .Ok r) (hr : VK K C kr r r') :
    TypingOf O Ps K C E kr B r' := by
  obtain ⟨_, _, _, -, -, h, -⟩ := (has_type_fn hO hTW).mp hf.1
  exact ⟨r, function_has_type_apply hO hTW h ha
    ((have_types_iff hO hTW).mpr (forall₂_of_lTypedL hvs)), hr⟩

/-- The typing of a dependent function value gives the typing of the lowered result `r'` of an
application of it to arguments of its parameter types, where the parameters are bound to them. -/
theorem pi_app_typed {E : Env} {k kr : LK} {ps : List Param} {B : Ty} {f f' r r' : Value}
    {ks : List LK} {vs vs' : List Value} {fuel : Int} {bs : List Binding}
    (hf : LTyped O Ps K C E k (.PiType ps B) f f') (hvs : LTypedPs O Ps K C E ks ps vs vs')
    (hb : bind_all (param_ids ps) vs = .Ok bs)
    (ha : apply O Ps true fuel f vs = .Ok r) (hr : VK K C kr r r') :
    TypingOf O Ps K C (Env.Env (env_types E) (append_env bs (env_vars E))) kr B r' := by
  obtain ⟨_, _, _, -, -, h, -⟩ := (has_type_pi hO hTW).mp hf.1
  exact ⟨r, pi_has_type_apply hO hTW h hb ha (paramsTyped_of_lTypedPs hvs), hr⟩

end Clauses

end Inox.Lowered
