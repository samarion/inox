/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Applications
import Inox.Joined.ChainLower
import Inox.LocalTyping
import Inox.Lowered.IntendedClasses

/-!
# The parameter types that the typing symbols of the arguments decide

The refinements of the result of an uninterpreted function hold where its arguments are of the
types of its parameters. The query guards them by the typing symbols of these types, at the
lowerings of the arguments. In the intended model such a symbol holds of a value where some value
of the same SMT value is the lowering of a value of the type (`typingGS`), which says that the
argument itself is of the type where its lowering determines its typing (`LowDecides`).

- `typingGS_iff`: the call of a typing symbol at the lowering of a value whose typing is so
  determined is the typing of that value.
- `lowDecides_unique`: the lowering determines the typing where it determines the value, and
  so it does for values without functions or collections (`lowDecides_plain`) and at the kinds of
  primitive values with an encoding of their own (`lowDecides_encoded`).
- `has_type_same_class`: values of one class are of the same types, so that the lowering determines
  the typing where it determines the class (`lowDecides_class`), as it does for function values
  whose codes are their classes (`lowDecides_faithful`).
- `lowDecides_csame`: it determines the typing where it determines the class at the erased type
  (`CSame`) and the predicates of the refinements type check (`refsTc`), as they say the same of
  the values of one class (`refsHold_csame`). With the codes of the link it does for function
  values, as codes and as the closures that apply them (`lowDecides_code`), and for the types of any
  nesting of tuples, datatypes and function types (`lowDecides_lower`), by `csame_lower`: a value
  lowered to the lowering of another along its type is of the class of the other.
  These read the refinements at the top of the parameter type: that the argument is of the type
  that they refine (`baseTy`) is a premise, also where that type has refinements inside it.
- `params_of_guards`: arguments that the typing symbols accept, each in the environment of those
  before it, are of the types of the parameters (`params_have_types`), the premise of
  `unint_typed_of_args`.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Inox.Simplified

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [FunTyping]
attribute [local instance] FunCodes.classes

/-- The lowering `v'` of `v` at the kind `k` determines that `v` is of the type `T` in `env`: where
a value of `T` has a lowering of the same SMT value, `v` is of `T`. -/
def LowDecides (D : List Data) (O : Oracle) (Ps : Program) (K : Id → Option Id) (C : Codes)
    (env : Env) (k : LK) (T : Ty) (v v' : Value) : Prop :=
  ∀ u u', LTyped O Ps K C env k T u u' → trV D u' = trV D v' → O.has_type Ps env v T = true

/-- The lowering determines the typing of a value that it determines. -/
theorem lowDecides_unique {D : List Data} {O : Oracle} {Ps : Program} {K : Id → Option Id}
    {C : Codes} {env : Env} {k : LK} {T : Ty} {v v' : Value}
    (h : ∀ u u', LTyped O Ps K C env k T u u' → trV D u' = trV D v' → u = v) :
    LowDecides D O Ps K C env k T v v' :=
  fun u u' hu he => h u u' hu he ▸ hu.1

/-- A typing symbol that is `true` at the lowering of a value whose typing it determines says that
the value is of the type. -/
theorem typed_of_typingGS {D : List Data} {O : Oracle} {Ps : Program} {K : Id → Option Id}
    {C : Codes} {env : Env} {k : LK} {T : Ty} {v v' : Value}
    (hd : LowDecides D O Ps K C env k T v v')
    (h : typingGS D O Ps K C env k T [v'] = .Ok (.BoolV true)) : O.has_type Ps env v T = true :=
  let ⟨u', he, u, hu⟩ := typingGS_true h
  hd u u' hu he

/-- The call of a typing symbol at the lowering of a value whose typing it determines is `true`
exactly where the value is of the type. -/
theorem typingGS_iff {D : List Data} {O : Oracle} {Ps : Program} {K : Id → Option Id}
    {C : Codes} {env : Env} {k : LK} {T : Ty} {v v' : Value}
    (hd : LowDecides D O Ps K C env k T v v') (hv : VK K C k v v') :
    typingGS D O Ps K C env k T [v'] = .Ok (.BoolV true) ↔ O.has_type Ps env v T = true :=
  ⟨typed_of_typingGS hd, fun h => typingGS_of ⟨h, hv⟩⟩

/-- The lowering determines the typing of values of the type `B` without functions in them, in
datatypes whose SMT values determine their values (`plainQField`), where the values of `T` are of
`B` and the lowerings of values of `B` are of the type `A` of the query. -/
theorem lowDecides_plain {D : List Data} (hD : DataOk D) {S : List Id}
    (hS : S.all (plainData D S) = true) {O : Oracle} {Ps : Program} {K : Id → Option Id}
    {C : Codes} {cs : List Constructor} {ss : List ADTSort}
    (hK : ∀ c d c', K c = some c' → K d = some c' → c = d)
    {env : Env} {k : LK} (hk : k.plain = true) {T B A : Ty} (hA : plainQField S A = true)
    (hB : ∀ u, O.has_type Ps env u T = true → OfTy cs ss B u)
    (hlow : ∀ u u', OfTy cs ss B u → VR K C u u' → HasV D u' A)
    {v v' : Value} (hv : OfTy cs ss B v) (hf : CloFree v) (hvk : VK K C k v v') :
    LowDecides D O Ps K C env k T v v' := by
  refine lowDecides_unique fun u u' hu he => ?_
  have h1 := vr_of_vk hk hvk
  have h2 := vr_of_vk hk hu.2
  have hub := hB u hu.1
  have e := trV_inj_plain hD hS u' v' A hA (hlow u u' hub h2) (hlow v v' hv h1) he
  subst e
  exact (vr_unique hK hv hub hf h1 h2).symm

/-- Typings of equivalent values at one type and in one environment are equivalent questions. -/
theorem sq_has_type_ev {P : Program} {env : Env} {v w : Value} {T : Ty} (h : Equivalent.EV v w) :
    QEquiv.SQ (.has_type P env v T) (.has_type P env w T) := by
  obtain ⟨tys, vars⟩ := env
  obtain ⟨ps, hp, hd⟩ := Equivalent.refl_type (Equivalent.TEq.self tys) Equivalent.Diag.nil T
  refine .inr (.step (.has_type h ⟨tys, tys, vars, vars, [], rfl, rfl, ps, hp, ?_⟩))
  exact Local.rel_agree hd (pe := fun z => occurs_free_type z T = true) (fun x y hm =>
    ((Equivalent.fr_all _).2 T (Nat.lt_succ_self _) [] T ps hp x y hm).2.2.1) fun _ _ => rfl

/-- Values of one class are of the same types, in every environment: also function values, and
values with function values in them. -/
theorem has_type_same_class {O : Oracle} {PW : Program} (hTW : O.TypingWF PW) {P : Program}
    {env : Env} {v w : Value} {T : Ty} (h : Classes.Same v w) :
    O.has_type P env v T = O.has_type P env w T := by
  induction h with
  | step h => exact hTW.respecting _ _ (sq_has_type_ev h)
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- The lowering determines the typing of a value whose class it determines. -/
theorem lowDecides_class {D : List Data} {O : Oracle} {PW : Program} (hTW : O.TypingWF PW)
    {Ps : Program} {K : Id → Option Id} {C : Codes} {env : Env} {k : LK} {T : Ty}
    {v v' : Value} (h : ∀ u u', LTyped O Ps K C env k T u u' → trV D u' = trV D v' →
      Classes.Same u v) : LowDecides D O Ps K C env k T v v' :=
  fun u u' hu he => has_type_same_class hTW (h u u' hu he) ▸ hu.1

/-- Where the codes of function values are their classes (`Faithful`), the lowering determines the
typing of the values of a kind that keeps classes apart (`FK`), such as function values and
datatypes, sets and maps of them, where the values of the type are of the kind and lowerings of
the kind of the same SMT value are the same (`hinj`). -/
theorem lowDecides_faithful {D : List Data} {O : Oracle} {PW : Program} (hTW : O.TypingWF PW)
    {Ps : Program} {Ct : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} (hF : Faithful Ct Cd K C) {env : Env} {k : LK}
    (hk : k.plain = true) (hfk : FK k = true) {T : Ty}
    (hT : ∀ u, O.has_type Ps env u T = true → Has Ct Cd k u)
    (hinj : ∀ u w u' w', Has Ct Cd k u → Has Ct Cd k w → VR K C u u' → VR K C w w' →
      trV D u' = trV D w' → u' = w')
    {v v' : Value} (hv : Has Ct Cd k v) (hvk : VK K C k v v') :
    LowDecides D O Ps K C env k T v v' := by
  refine lowDecides_class hTW fun u u' hu he => ?_
  have h1 := vr_of_vk hk hvk
  have h2 := vr_of_vk hk hu.2
  have hu' := hT u hu.1
  obtain rfl := hinj u v u' v' hu' hv h2 h1 he
  exact vr_inj hF hu' hfk hv h2 h1

/-- A predicate that type checks (`tcE`) and holds of a value holds of the values that the typed
relation relates it to. -/
theorem holds_of_tr {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) {P : Program}
    {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {σ Γ : List (Id × Ty)}
    {tys : List TypeBinding} (hσ : TyAgree σ tys) {vars : List Binding}
    (hE : TEnv O P Γ vars vars) {x : Id} {B : Ty} {p : Expr}
    (hp : tcE (pCs P) (pSs P) GT σ ((x, B) :: Γ) p = some .BooleanType) {a b : Value}
    (hab : TR O P (erase B) a b)
    (h : O.holds P (env_bind (.Env tys vars) x a) p = true) :
    O.holds P (env_bind (.Env tys vars) x b) p = true := by
  rw [(hTW.so hO).holds _ _ _ (hTW.wf (q := .holds _ _ _) h)] at h
  simp only [decide_eq_true_eq, Bool.and_eq_true] at h
  obtain ⟨n, v, hv, hvh⟩ := h
  obtain ⟨N, w, hw, hN⟩ := tr_congr hO.toSoundRest (callMono_of_sound hO) n GT hGT σ _ p _ tys
    _ _ hp (tenv_cons hE x hab) hσ v hv
  obtain ⟨hvw, hb⟩ := tr_scalar hw (.inr (.inl rfl))
  subst hvw
  have hw := hN N (Int.le_refl _)
  cases w <;> simp [baseV] at hb
  simp only [value_holds] at hvh
  subst hvh
  exact hTW.holds_of_eval_true hO hw

/-- The predicates of the refinements of `T` type check, each at its variable of the type that it
refines and the variables of `Γ`. -/
def refsTc (cs : List Constructor) (ss : List ADTSort) (GT : List (Id × List Ty × List Ty × Ty))
    (σ Γ : List (Id × Ty)) : Ty → Prop
  | .RefinementType x B p =>
    tcE cs ss GT σ ((x, B) :: Γ) p = some .BooleanType ∧ refsTc cs ss GT σ Γ B
  | _ => True

/-- The predicates of the refinements of `T` hold of `v` in `env`. -/
def RefsHold (O : Oracle) (P : Program) (env : Env) : Ty → Value → Prop
  | .RefinementType x B p, v => RefsHold O P env B v ∧ O.holds P (env_bind env x v) p = true
  | _, _ => True

/-- A value is of a type where it is of the type that it refines and its predicates hold. -/
theorem has_type_iff_refsHold {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    {P : Program} {env : Env} {v : Value} : ∀ {T : Ty},
      O.has_type P env v T = true ↔ O.has_type P env v (baseTy T) = true ∧ RefsHold O P env T v
  | .RefinementType x B p => by
    rw [has_type_ref hO hTW, has_type_iff_refsHold hO hTW (T := B)]
    simp only [baseTy, RefsHold, and_assoc]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .TupleType _ | .SetType _ | .BagType _
  | .MapType _ _ | .FunctionType _ _ | .ADTType _ _ | .PropType | .PiType _ _
  | .SigmaType _ _ => by simp [baseTy, RefsHold]

/-- Predicates of refinements that type check and hold of a value hold of the values that the typed
relation relates it to. -/
theorem refsHold_of_tr {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    {P : Program} {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    {σ Γ : List (Id × Ty)} {tys : List TypeBinding} (hσ : TyAgree σ tys) {vars : List Binding}
    (hE : TEnv O P Γ vars vars) {a b : Value} : ∀ {T : Ty}, refsTc (pCs P) (pSs P) GT σ Γ T →
      TR O P (erase T) a b → RefsHold O P (.Env tys vars) T a → RefsHold O P (.Env tys vars) T b
  | .RefinementType x B p, hT, hab, ha => by
    simp only [erase] at hab
    exact ⟨refsHold_of_tr hO hTW hGT hσ hE hT.2 hab ha.1, holds_of_tr hO hTW hGT hσ hE hT.1 hab ha.2⟩
  | .IntegerType, _, _, _ | .BooleanType, _, _, _ | .UnitType, _, _, _
  | .CharType, _, _, _ | .RealType, _, _, _ | .StringType, _, _, _
  | .BVType _ _, _, _, _ | .FPType _ _, _, _, _ | .RoundingModeType, _, _, _
  | .TypeParameter _, _, _, _ | .TupleType _, _, _, _ | .SetType _, _, _, _
  | .BagType _, _, _, _ | .MapType _ _, _, _, _ | .FunctionType _ _, _, _, _
  | .ADTType _ _, _, _, _ | .PropType, _, _, _ | .PiType _ _, _, _, _
  | .SigmaType _ _, _, _, _ => trivial

/-- Predicates of refinements that type check hold of all values of one class at the erased type, or
of none. -/
theorem refsHold_csame {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    {P : Program} {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    {σ Γ : List (Id × Ty)} {tys : List TypeBinding} (hσ : TyAgree σ tys) {vars : List Binding}
    (hE : TEnv O P Γ vars vars) {T : Ty} (hT : refsTc (pCs P) (pSs P) GT σ Γ T) {a b : Value}
    (h : CSame O P (erase T) a b) :
    RefsHold O P (.Env tys vars) T a ↔ RefsHold O P (.Env tys vars) T b := by
  induction h with
  | step h =>
    exact ⟨refsHold_of_tr hO hTW hGT hσ hE hT h.1, refsHold_of_tr hO hTW hGT hσ hE hT h.2.1⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- The lowering of a value determines its typing at a type whose predicates type check, where it
determines the class of the value at the erased type: with the codes of the link, function values
of one lowering are of one class there. The value is of the type that `T` refines. -/
theorem lowDecides_csame {D : List Data} {O : Oracle} (hO : O.Sound) {PW : Program}
    (hTW : O.TypingWF PW) {P : Program} {K : Id → Option Id} {C : Codes}
    {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {σ Γ : List (Id × Ty)}
    {tys : List TypeBinding} (hσ : TyAgree σ tys) {vars : List Binding}
    (hE : TEnv O P Γ vars vars) {k : LK} {T : Ty} (hT : refsTc (pCs P) (pSs P) GT σ Γ T)
    {v v' : Value} (hb : O.has_type P (.Env tys vars) v (baseTy T) = true)
    (h : ∀ u u', LTyped O P K C (.Env tys vars) k T u u' → trV D u' = trV D v' →
      u = v ∨ CSame O P (erase T) u v) :
    LowDecides D O P K C (.Env tys vars) k T v v' := by
  intro u u' hu he
  rcases h u u' hu he with rfl | h
  · exact hu.1
  · exact (has_type_iff_refsHold hO hTW).mpr ⟨hb, (refsHold_csame hO hTW hGT hσ hE hT h).mp
      ((has_type_iff_refsHold hO hTW).mp hu.1).2⟩

/-- A function value of the code of a function value `v` made at the type `T` is `v`, or of its
class at the erased type. -/
theorem code_csame {O : Oracle} {P : Program} {cd : Ty → Value → Int} (hC : ClassCodes O P cd)
    {K : Id → Option Id} {T T0 : Ty} (hT0 : erase T0 = erase T) {ps : List Param} {b : Expr}
    {env : Env} {v : Value}
    (h : VR K (codesT cd) (.ClosureV ps b env) (.IntV (cd T0 v))) :
    .ClosureV ps b env = v ∨ CSame O P (erase T) (.ClosureV ps b env) v := by
  obtain ⟨T1, h1⟩ := vr_closure_code h
  obtain ⟨e, h⟩ := hC h1
  rw [e, hT0] at h
  exact h

/-- With the codes of the link, which stand for classes of function values at the erased type that
they were made at (`ClassCodes`), the code of a function value `v` made at the type `T` determines
the typing of `v` at a refined function type `T` whose predicates type check, also where the query
has the closure that applies the code through a dispatcher (`mkClo`). -/
theorem lowDecides_code {D : List Data} {O : Oracle} (hO : O.Sound) {PW : Program}
    (hTW : O.TypingWF PW) {P : Program} {cd : Ty → Value → Int} (hC : ClassCodes O P cd)
    {K : Id → Option Id} {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    {σ Γ : List (Id × Ty)} {tys : List TypeBinding} (hσ : TyAgree σ tys) {vars : List Binding}
    (hE : TEnv O P Γ vars vars) {T : Ty} (hT : refsTc (pCs P) (pSs P) GT σ Γ T)
    (hfn : ∀ u, O.has_type P (.Env tys vars) u T = true → ∃ ps b env, u = .ClosureV ps b env)
    {v v' : Value} (hb : O.has_type P (.Env tys vars) v (baseTy T) = true) {T0 : Ty}
    (hT0 : erase T0 = erase T) {g : Id} {k : LK}
    (hk : k = .code g ∧ v' = .IntV (cd T0 v) ∨
      ∃ n ps, k = .fn g n ∧ v' = mkClo g ps (cd T0 v)) :
    LowDecides D O P K (codesT cd) (.Env tys vars) k T v v' := by
  refine lowDecides_csame hO hTW hGT hσ hE hT hb fun u u' hu he => ?_
  obtain ⟨ps, b, env, rfl⟩ := hfn u hu.1
  rcases hk with ⟨rfl, rfl⟩ | ⟨n, qs, rfl, rfl⟩
  · have hr := vr_of_vk rfl hu.2
    obtain ⟨j, B, rfl, -, -⟩ := vr_closure hr rfl
    simp only [trV, Smtm.SmtValue.Numeral.injEq] at he
    subst he
    exact code_csame hC hT0 hr
  · have hvk := hu.2
    simp only [VK] at hvk
    obtain ⟨j, ps', hr, rfl, -⟩ := hvk
    have hc : funCode (mkClo g ps' j) = funCode (mkClo g qs (cd T0 v)) := by
      simp only [mkClo, trV] at he
      injection he
    obtain ⟨-, rfl⟩ := Inox.Joined.mkClo_same (funCode_eq_iff.1 hc)
    refine code_csame (K := K) hC hT0 ?_
    cases hr with
    | code hj hB => exact .code (codesAt_some hj).2 hB

/-- Tuples whose components are of one class position by position, such as function values of one
code, are of one class. -/
theorem csame_tuple {O : Oracle} {P : Program} {Ts : List Ty} {xs ys : List Value}
    (h : RelTs (CSame O P) Ts xs ys) : CSame O P (.TupleType Ts) (.TupleV xs) (.TupleV ys) := by
  replace h := gen_of_relTs h
  induction h with
  | step h => exact .step ⟨.tuple h.1, .tuple h.2.1, .tuple h.2.2.1, .tuple h.2.2.2⟩
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- Values of one constructor, of a datatype without an equality of its own, whose fields are of one
class position by position, are of one class. -/
theorem csame_adt {O : Oracle} {P : Program} {s c : Id} {tps Fs : List Ty} {xs ys : List Value}
    (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) (hs : sortEq (pSs P) s = false)
    (h : RelTs (CSame O P) (erase_all Fs) xs ys) :
    CSame O P (.ADTType s tps) (.ADTV c tps xs) (.ADTV c tps ys) := by
  replace h := gen_of_relTs h
  have hadt : ∀ {as bs : List Value}, TRL O P (erase_all Fs) as bs →
      TR O P (.ADTType s tps) (.ADTV c tps as) (.ADTV c tps bs) :=
    fun h => .adt hF h (fun h' => by rw [hs] at h'; cases h') rfl
  induction h with
  | step h => exact .step ⟨hadt h.1, hadt h.2.1, hadt h.2.2.1, hadt h.2.2.2⟩
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- Types of collections and propositions, whose values the lowering determines up to order only. -/
def collTy : Ty → Bool
  | .SetType _ | .MapType _ _ | .BagType _ | .PropType => true
  | _ => false

/-- Datatypes with an equality of their own, whose values are of one class only where they are the
same (`TR.adt`). -/
def ownEq (P : Program) : Ty → Bool
  | .ADTType s _ => sortEq (pSs P) s
  | _ => false

/-- A value that the typed relation relates to itself at a type of functions is a function value. -/
theorem tr_fn_closure {O : Oracle} {P : Program} {Ts : List Ty} {U : Ty} {a : Value}
    (h : TR O P (.FunctionType Ts U) a a) : ∃ ps b env, a = .ClosureV ps b env := by
  cases h with
  | base h => simp [baseV] at h
  | fo _ _ _ _ _ hf _ => exact hf
  | clo => exact ⟨_, _, _, rfl⟩
  | perm hT => simp [foTy] at hT

/-- A data value that the typed relation relates to itself records the type arguments of its type. -/
theorem tr_adt_tag {O : Oracle} {P : Program} {s c : Id} {tps t : List Ty} {xs : List Value}
    (h : TR O P (.ADTType s tps) (.ADTV c t xs) (.ADTV c t xs)) : t = tps := by
  cases h with
  | base h => simp [baseV] at h
  | adt _ _ _ hta => exact hta
  | perm _ ha => simp only [valTy, Bool.and_eq_true, decide_eq_true_eq] at ha; exact ha.1

/-- A data value is lowered to a construction of its constructor's, of its fields' lowerings. -/
theorem vr_adt_inv {K : Id → Option Id} {C : Codes} {c c' : Id} {t t' : List Ty}
    {xs ys : List Value} (h : VR K C (.ADTV c t xs) (.ADTV c' t' ys)) :
    K c = some c' ∧ VRs K C xs ys := by
  generalize ha : Value.ADTV c t xs = a at h
  generalize hb : Value.ADTV c' t' ys = b at h
  cases h with
  | prim hp => subst ha; simp [Inox.Encoded.IsPrim] at hp
  | adt h hs => cases ha; cases hb; exact ⟨h, hs⟩
  | _ => cases ha

/-- A value related to itself is of its own class. -/
theorem csame_refl {O : Oracle} {P : Program} {T : Ty} {a : Value} (h : TR O P T a a) :
    CSame O P T a a := .step ⟨h, h, h, h⟩

section Lower
variable {O : Oracle} {P : Program} {cd : Ty → Value → Int} (hC : ClassCodes O P cd)
  {K : Id → Option Id} (hK : ∀ c d c', K c = some c' → K d = some c' → c = d)
  (hKt : ∀ s tps c Fs, ctorTys (pCs P) (pSs P) s tps c = some Fs → (K c).isSome = true)
  (hL : ∀ T u v, collTy T = true ∨ ownEq P T = true → TR O P (erase T) u u →
    TR O P (erase T) v v → VR K (codesT cd) u (lowerT (pCs P) (pSs P) cd K T v) →
      CSame O P (erase T) u v)

/-- A value of a scalar type or a type parameter that is lowered to the lowering of another one is
that value. -/
theorem csame_lower_scalar {T : Ty} (hT : scalarTy T = true ∨ ∃ a, T = .TypeParameter a)
    {u v : Value} (hu : TR O P (erase T) u u) (hv : TR O P (erase T) v v)
    (h : VR K (codesT cd) u (lowerT (pCs P) (pSs P) cd K T v)) : CSame O P (erase T) u v := by
  have hself : ∀ a, TR O P (erase T) a a → baseV T a = true := by
    intro a ha
    rcases hT with hT | ⟨x, rfl⟩
    · cases T <;> simp [scalarTy] at hT <;> cases ha <;> simp_all [erase]
      all_goals (cases a <;> simp_all [valTy])
    · cases ha <;> simp_all
      cases a <;> simp_all [valTy]
  have e : u = v := by
    have bu := hself u hu
    have bv := hself v hv
    clear hu hv hself
    rcases hT with hT | ⟨x, rfl⟩
    · cases T <;> simp [scalarTy] at hT <;> cases u <;> simp [baseV] at bu <;>
        cases v <;> simp [baseV] at bv <;> simp only [lowerT, lowerV] at h <;>
        cases h <;> simp_all
    · cases u <;> simp [baseV] at bu
      cases v <;> simp [baseV] at bv
      simp only [lowerT, lowerV] at h
      cases h; rfl
  subst e
  exact csame_refl hu

include hC hK hKt hL in
mutual
/-- A value lowered, with the codes of the link, to the lowering of `v` along its type is of the
class of `v` at the erased type: function values in the components of tuples and the fields of
datatypes, at every nesting, have the codes made at the types of their positions. The values of
collections (`collTy`) and of datatypes with their own equality (`ownEq`) are the premise `hL`. -/
theorem csame_lower : ∀ (T : Ty) (u v : Value), TR O P (erase T) u u → TR O P (erase T) v v →
    VR K (codesT cd) u (lowerT (pCs P) (pSs P) cd K T v) → CSame O P (erase T) u v
  | .RefinementType x T p, u, v, hu, hv, h => by
    simp only [erase] at hu hv ⊢
    simp only [lowerT] at h
    exact csame_lower T u v hu hv h
  | .FunctionType Ts U, u, v, hu, hv, h => by
    simp only [erase] at hu hv ⊢
    obtain ⟨ps, b, env, rfl⟩ := tr_fn_closure hu
    obtain ⟨ps', b', env', rfl⟩ := tr_fn_closure hv
    simp only [lowerT] at h
    rcases code_csame hC (T := .FunctionType Ts U) rfl h with e | h
    · rw [e]; exact csame_refl hv
    · simpa only [erase] using h
  | .PiType ps0 U, u, v, hu, hv, h => by
    simp only [erase] at hu hv ⊢
    obtain ⟨ps, b, env, rfl⟩ := tr_fn_closure hu
    obtain ⟨ps', b', env', rfl⟩ := tr_fn_closure hv
    simp only [lowerT, lowerV] at h
    rcases code_csame hC (T := .PiType ps0 U) rfl h with e | h
    · rw [e]; exact csame_refl hv
    · simpa only [erase] using h
  | .TupleType Ts, u, v, hu, hv, h => by
    simp only [erase] at hu hv ⊢
    obtain ⟨xs, _, rfl, e, hu⟩ := tr_tuple_cases hu
    cases e
    obtain ⟨ys, _, rfl, e, hv⟩ := tr_tuple_cases hv
    cases e
    simp only [lowerT] at h
    cases h with
    | prim hp => simp [Inox.Encoded.IsPrim] at hp
    | tuple hs => exact csame_tuple (csame_lowers Ts xs ys hu hv hs)
  | .SigmaType ps U, u, v, hu, hv, h => by
    simp only [erase] at hu hv ⊢
    obtain ⟨xs, _, rfl, e, hu⟩ := tr_tuple_cases hu
    cases e
    obtain ⟨ys, _, rfl, e, hv⟩ := tr_tuple_cases hv
    cases e
    simp only [lowerT] at h
    have he : erase_all (append_types (erase_params ps) [erase U]) =
        append_types (erase_params ps) [erase U] := by
      rw [erase_all_append, erase_all_erase_params]
      simp only [erase_all, erase_erase]
    cases h with
    | prim hp => simp [Inox.Encoded.IsPrim] at hp
    | tuple hs =>
      have := csame_lowers (append_types (erase_params ps) [erase U]) xs ys
        (by rw [he]; exact hu) (by rw [he]; exact hv) hs
      rw [he] at this
      exact csame_tuple this
  | .ADTType s tps, u, v, hu, hv, h => by
    by_cases hs : sortEq (pSs P) s = true
    · exact hL _ u v (.inr hs) hu hv h
    simp only [erase] at hu hv ⊢
    have hu0 := hu
    have hv0 := hv
    obtain ⟨c, t, xs, _, Fs, rfl, e, hF, hux, -⟩ := tr_adt_cases hu
    cases e
    obtain ⟨c', t', ys, _, Fs', rfl, e, hF', hvy, -⟩ := tr_adt_cases hv
    cases e
    obtain rfl := tr_adt_tag hu0
    obtain rfl := tr_adt_tag hv0
    simp only [lowerT] at h
    cases hF0 : ctorTys (pCs P) (pSs P) s tps c' with
    | none => rw [ctorTys_erase_none hF0] at hF'; cases hF'
    | some Fs0 =>
      obtain ⟨Fs1, hF1, he⟩ := ctorTys_erase hF0
      rw [hF'] at hF1
      cases hF1
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (hKt _ _ _ _ hF0)
      simp only [hF0, hd, Option.getD_some] at h
      obtain ⟨hc, hs1⟩ := vr_adt_inv h
      obtain rfl := hK _ _ _ hc hd
      rw [hF'] at hF
      cases hF
      rw [he] at hux hvy
      have := csame_lowers Fs0 xs ys hux hvy hs1
      rw [← he] at this
      exact csame_adt hF' (by simpa using hs) this
  | .SetType _, u, v, hu, hv, h | .MapType _ _, u, v, hu, hv, h | .BagType _, u, v, hu, hv, h
  | .PropType, u, v, hu, hv, h => hL _ u v (.inl rfl) hu hv h
  | .IntegerType, u, v, hu, hv, h | .BooleanType, u, v, hu, hv, h | .UnitType, u, v, hu, hv, h
  | .CharType, u, v, hu, hv, h | .RealType, u, v, hu, hv, h | .StringType, u, v, hu, hv, h
  | .BVType _ _, u, v, hu, hv, h | .FPType _ _, u, v, hu, hv, h
  | .RoundingModeType, u, v, hu, hv, h => csame_lower_scalar (.inl rfl) hu hv h
  | .TypeParameter a, u, v, hu, hv, h => csame_lower_scalar (.inr ⟨a, rfl⟩) hu hv h
termination_by T _ v => (sizeOf v, sizeOf T)

/-- `csame_lower` position by position. -/
theorem csame_lowers : ∀ (Ts : List Ty) (us vs : List Value), TRL O P (erase_all Ts) us us →
    TRL O P (erase_all Ts) vs vs →
    VRs K (codesT cd) us (lowerTs (pCs P) (pSs P) cd K Ts vs) →
      RelTs (CSame O P) (erase_all Ts) us vs
  | [], us, vs, hu, hv, h => by
    simp only [erase_all] at hu hv ⊢
    cases hu; cases hv; trivial
  | T :: Ts, us, vs, hu, hv, h => by
    simp only [erase_all] at hu hv ⊢
    cases hu with
    | cons hu hus => cases hv with
      | cons hv hvs =>
        simp only [lowerTs] at h
        cases h with
        | cons h hs => exact ⟨csame_lower T _ _ hu hv h, csame_lowers Ts _ _ hus hvs hs⟩
termination_by Ts _ vs => (sizeOf vs, sizeOf Ts)
end

end Lower

/-- The lowering of a value along its type `T`, with the codes of the link, determines its typing at
`T`, for the types of any nesting of tuples, datatypes and function types, where the predicates of
the refinements type check. Its premises are those of `csame_lower`, that the values of `T` are
related to themselves by the typed relation, and that the lowerings of values of `T` of the same SMT
value are the same (`trV_inj_plain`). -/
theorem lowDecides_lower {D : List Data} {O : Oracle} (hO : O.Sound) {PW : Program}
    (hTW : O.TypingWF PW) {P : Program} {cd : Ty → Value → Int} (hC : ClassCodes O P cd)
    {K : Id → Option Id} (hK : ∀ c d c', K c = some c' → K d = some c' → c = d)
    (hKt : ∀ s tps c Fs, ctorTys (pCs P) (pSs P) s tps c = some Fs → (K c).isSome = true)
    (hL : ∀ T u v, collTy T = true ∨ ownEq P T = true → TR O P (erase T) u u →
      TR O P (erase T) v v → VR K (codesT cd) u (lowerT (pCs P) (pSs P) cd K T v) →
        CSame O P (erase T) u v)
    {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {σ Γ : List (Id × Ty)}
    {tys : List TypeBinding} (hσ : TyAgree σ tys) {vars : List Binding}
    (hE : TEnv O P Γ vars vars) {k : LK} (hk : k.plain = true) {T : Ty}
    (hT : refsTc (pCs P) (pSs P) GT σ Γ T)
    (hself : ∀ u, O.has_type P (.Env tys vars) u T = true → TR O P (erase T) u u)
    {v : Value} (hv : TR O P (erase T) v v)
    (hinj : ∀ u u', LTyped O P K (codesT cd) (.Env tys vars) k T u u' →
      trV D u' = trV D (lowerT (pCs P) (pSs P) cd K T v) →
        u' = lowerT (pCs P) (pSs P) cd K T v)
    (hb : O.has_type P (.Env tys vars) v (baseTy T) = true) :
    LowDecides D O P K (codesT cd) (.Env tys vars) k T v (lowerT (pCs P) (pSs P) cd K T v) :=
  lowDecides_csame hO hTW hGT hσ hE hT hb fun u u' hu he =>
    .inr (csame_lower hC hK hKt hL T u v (hself u hu.1) hv
      (hinj u u' hu he ▸ vr_of_vk hk hu.2))

/-- The kinds of primitive values that are lowered to values of other types determine them: at
these kinds, the lowering determines the typing of every value, of any type. -/
theorem lowDecides_encoded {D : List Data} {O : Oracle} {Ps : Program} {K : Id → Option Id}
    {C : Codes} {env : Env} {k : LK} {T : Ty} {v v' : Value}
    (hk : k = .char ∨ k = .unit ∨ (∃ w, k = .sbv w) ∨ (∃ e s, k = .fp e s) ∨ k = .rm ∨
      ∃ c, k = .wrap c ∧ (findCtor D c).isSome = true)
    (hv : VK K C k v v') : LowDecides D O Ps K C env k T v v' := by
  refine lowDecides_unique fun u u' hu he => ?_
  have hu := hu.2
  rcases hk with rfl | rfl | ⟨w, rfl⟩ | ⟨e, s, rfl⟩ | rfl | ⟨c, rfl, hc⟩ <;>
    simp only [VK] at hv hu
  · obtain ⟨a, rfl, rfl⟩ := hv; obtain ⟨b, rfl, rfl⟩ := hu; simp_all [trV]
  · rw [hv.1, hu.1]
  · obtain ⟨a, rfl, rfl⟩ := hv; obtain ⟨b, rfl, rfl⟩ := hu; simp_all [trV]
  · obtain ⟨a, rfl, rfl⟩ := hv; obtain ⟨b, rfl, rfl⟩ := hu; simp_all [trV]
  · obtain ⟨a, rfl, rfl⟩ := hv; obtain ⟨b, rfl, rfl⟩ := hu
    cases a <;> cases b <;> simp_all [trV, rmCode]
  · obtain ⟨a, tps, rfl, rfl⟩ := hv; obtain ⟨b, tps', rfl, rfl⟩ := hu
    obtain ⟨⟨d, i, fs⟩, hf⟩ := Option.isSome_iff_exists.mp hc
    simp only [trV, hf, trVs] at he
    cases he; rfl

/-- The arguments `vs`, of the lowerings `vs'` at the kinds `ks`, are accepted for the parameters
`ps`, each in `env` with the arguments before it bound: an argument is of the type of its
parameter, as where the type has no refinement, or its typing symbol is `true` at its lowering,
which determines its typing. -/
def ParamGuards (D : List Data) (O : Oracle) (Ps : Program) (K : Id → Option Id) (C : Codes) :
    Env → List LK → List Param → List Value → List Value → Prop
  | _, [], [], [], [] => True
  | env, k :: ks, .Param x T :: ps, v :: vs, v' :: vs' =>
    (O.has_type Ps env v T = true ∨ (LowDecides D O Ps K C env k T v v' ∧
      typingGS D O Ps K C env k T [v'] = .Ok (.BoolV true))) ∧
      ParamGuards D O Ps K C (env_bind env x v) ks ps vs vs'
  | _, _, _, _, _ => False

theorem paramsTyped_of_guards {D : List Data} {O : Oracle} {Ps : Program} {K : Id → Option Id}
    {C : Codes} : ∀ {env : Env} {ks : List LK} {ps : List Param} {vs vs' : List Value},
      ParamGuards D O Ps K C env ks ps vs vs' → ParamsTyped O Ps env vs ps
  | env, ks, ps, vs, vs', h => by
    fun_cases ParamGuards D O Ps K C env ks ps vs vs' with
    | case1 => trivial
    | case2 =>
      exact ⟨h.1.elim id fun ⟨hd, ht⟩ => typed_of_typingGS hd ht, paramsTyped_of_guards h.2⟩
    | case3 => simp only [ParamGuards] at h

/-- Arguments that the typing symbols of the parameters accept are of the types of the
parameters. -/
theorem params_of_guards {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    {D : List Data} {Ps : Program} {K : Id → Option Id} {C : Codes} {env : Env} {ks : List LK}
    {ps : List Param} {vs vs' : List Value} (h : ParamGuards D O Ps K C env ks ps vs vs') :
    O.params_have_types Ps env vs ps = true :=
  (params_have_types_iff hO hTW).mpr (paramsTyped_of_guards h)

end Inox.Joined
