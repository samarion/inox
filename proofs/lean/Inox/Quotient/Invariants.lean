/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Quotient.HigherOrder

/-!
# Invariants and refinements that don't hang on what is assumed

The conditions of `exists_exact` on the invariants of a program and on the predicates that refine
the fields of its data, from a check of their bodies and of the functions that they call. An
invariant is first-order (`FirstOrder`), and the values of the sort may hold any function, or it may
build and apply functions (`Clean`), and the check only accepts the sort where its values hold no
function, as `Decls.inv` asks. A function that these values hold may assume propositions, so that
the results of an invariant that applies it may hang on them.

Limits:

- where a representation holds a function, all the invariants of the program have to be first-order
  (`exists_exact_reps`), and the laws of the equivalences on `AnyRep` are a hypothesis: they are not
  derived from those that Stainless proves;
- so are they where an invariant or a refinement of the sorts of data has a proposition as its
  result, as those of quantifiers (`anyRep_iff` asks for Boolean results);
- an invariant that builds or applies functions is only accepted on values that hold none;
- `anyRep_iff` refuses fields of dependent tuple types.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge Inox.QEquiv Inox.Joined
open Inox.Equivalent (RR scalar)
open Inox.Semantics.Intended (resolveT resolveA resolveP)

/-! ## Values without functions -/

section
variable {R : Value → Value → Prop}

theorem rvs_self : ∀ {xs : List Value}, (∀ x ∈ xs, R x x) → RVs R xs xs
  | [], _ => .nil
  | _ :: _, h => .cons (h _ (.head _)) (rvs_self fun x m => h x (.tail _ m))

theorem rbs_self : ∀ {xs : List BagEntry}, (∀ x n, BagEntry.BagEntry x n ∈ xs → R x x) → RBs R xs xs
  | [], _ => .nil
  | .BagEntry _ _ :: _, h => .cons (h _ _ (.head _)) (rbs_self fun x n m => h x n (.tail _ m))

theorem rms_self : ∀ {xs : List MapEntry}, (∀ x v, MapEntry.MapEntry x v ∈ xs → R x x) →
    (∀ x v, MapEntry.MapEntry x v ∈ xs → R v v) → RMs R xs xs
  | [], _, _ => .nil
  | .MapEntry _ _ :: _, h, h' => .cons (h _ _ (.head _)) (h' _ _ (.head _))
      (rms_self (fun x n m => h x n (.tail _ m)) fun x n m => h' x n (.tail _ m))

theorem renv_self : ∀ {vs : List Binding}, (∀ x v, Binding.Binding x v ∈ vs → R v v) → REnv R vs vs
  | [], _ => .nil
  | .Binding _ _ :: _, h => .cons (h _ _ (.head _)) (renv_self fun x n m => h x n (.tail _ m))

end

/-- A value without functions is related to itself. -/
theorem NoFn.vr {H : Expr → Prop} {v : Value} (h : NoFn v) : VR H v v := by
  induction h with
  | scalar h => exact .scalar h
  | tup _ ih => exact .tup (rvs_self ih)
  | set _ ih => exact .set (rvs_self ih)
  | bag _ ih => exact .bag (rbs_self ih)
  | map _ _ _ i1 i2 i3 => exact .map (rms_self i1 i2) i3
  | adt _ ih => exact .adt (rvs_self ih)
  | prop => exact .prop

theorem NoFnEnv.vr {H : Expr → Prop} {vs : List Binding} (h : NoFnEnv vs) : REnv (VR H) vs vs :=
  renv_self fun x v m => (h x v m).vr

mutual
/-- The values of the type hold no function, where those of the sorts at type arguments of `N`
don't. -/
def noFnT (N : List (Id × List Ty)) : ST → Bool
  | .sh _ | .prop | .rep _ _ => true
  | .tup Ts => noFnA N Ts
  | .adt s θ | .raw s θ => inList N s θ
  | .map _ V => noFnT N V
  | .fn _ _ => false
  | .both T U => noFnT N T || noFnT N U
def noFnA (N : List (Id × List Ty)) : List ST → Bool
  | [] => true
  | T :: Ts => noFnT N T && noFnA N Ts
end

theorem noFnA_mem {N : List (Id × List Ty)} : ∀ {Ts : List ST}, noFnA N Ts = true →
    ∀ T ∈ Ts, noFnT N T = true
  | [], _, _, h => by cases h
  | U :: Ts, h, T, m => by
    simp only [noFnA, Bool.and_eq_true] at h
    rcases List.mem_cons.1 m with rfl | m
    · exact h.1
    · exact noFnA_mem h.2 T m

section
variable {O : Oracle} {P : Program} {Rep : Id → List Ty → Value → Prop}
  (hR : ∀ f θ x, Rep f θ x → NoFn x)
include hR

/-- The values of shapes hold no function, where representations don't. -/
theorem noFn_hasS {F : Id → List Ty → Option (List Shape)} {T : Shape} {v : Value}
    (h : HasS O P F Rep T v) : NoFn v := by
  induction h with
  | @base k v h => cases v <;> simp [baseKind] at h <;> exact .scalar rfl
  | tuple hl _ ih =>
    refine .tup fun v hv => ?_
    obtain ⟨t, ht, hm⟩ := mem_zip_left hl v hv
    exact ih _ hm
  | set _ ih => exact .set ih
  | bag _ _ ih => exact .bag ih
  | map _ _ _ i1 i2 i3 => exact .map i1 i2 i3
  | adt _ _ _ hl _ ih =>
    refine .adt fun v hv => ?_
    obtain ⟨t, ht, hm⟩ := mem_zip_left hl v hv
    exact ih _ hm
  | quot _ _ h => exact .adt fun v hv => by cases hv with
    | head => exact hR _ _ _ h
    | tail _ h => cases h

/-- Values that are related at a type of values without functions hold none. -/
theorem noFn_related {D : Rules} {Te : List TypeBinding → List TypeBinding → Prop}
    {N : List (Id × List Ty)} (hN : ∀ c s θ Ts, ctorSort P c = some s → inList N s θ = true →
      D.FT c θ = some Ts → noFnA N Ts = true) {T : ST} {a b : Value}
    (h : R D O P Rep Te T a b) : noFnT N T = true → NoFn a ∧ NoFn b := by
  have get : ∀ {Ts : List ST} {xs ys : List Value}, noFnA N Ts = true → xs.length = Ts.length →
      ys.length = Ts.length → (∀ (i : Nat) T a b, Ts[i]? = some T → xs[i]? = some a →
        ys[i]? = some b → noFnT N T = true → NoFn a ∧ NoFn b) →
          (∀ x ∈ xs, NoFn x) ∧ ∀ y ∈ ys, NoFn y := by
    intro Ts xs ys hT h1 h2 ih
    constructor
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact (ih i Ts[i] xs[i] ys[i] (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)
        (List.getElem?_eq_getElem _) (noFnA_mem hT _ (List.getElem_mem _))).1
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact (ih i Ts[i] xs[i] ys[i] (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)
        (List.getElem?_eq_getElem _) (noFnA_mem hT _ (List.getElem_mem _))).2
  induction h with
  | sh h => intro _; exact ⟨noFn_hasS hR h.1.1, noFn_hasS hR h.2.1.1⟩
  | tup h1 h2 _ ih =>
    intro hT
    have := get (by simpa only [noFnT] using hT) h1 h2 ih
    exact ⟨.tup this.1, .tup this.2⟩
  | adt h1 _ h3 h4 h5 _ _ _ ih | raw h1 _ h3 h4 h5 _ ih =>
    intro hT
    have := get (hN _ _ _ _ h1 (by simpa only [noFnT] using hT) h3) h4 h5 ih
    exact ⟨.adt this.1, .adt this.2⟩
  | map l r h1 h2 _ _ _ _ i1 i2 i3 _ =>
    intro hT
    simp only [noFnT] at hT
    exact ⟨.map (fun k v m => noFn_hasS hR (h1 k v m).1) (fun k v m => (i1 k v m hT).1) (i3 hT).1,
      .map (fun k v m => noFn_hasS hR (h2 k v m).1) (fun k v m => (i2 k v m hT).2) (i3 hT).2⟩
  | clo => intro hT; simp [noFnT] at hT
  | prop => intro _; exact ⟨.prop, .prop⟩
  | rep h => intro _; exact ⟨hR _ _ _ h.1, hR _ _ _ h.2.1⟩
  | both _ _ i1 i2 =>
    intro hT
    simp only [noFnT, Bool.or_eq_true] at hT
    exact hT.elim i1 i2

end

/-! ## Invariants and refinements -/

mutual
/-- The type of a field: its refinements are predicates of `hoE`. -/
def fieldB (S B : Id → Bool) : Ty → Bool
  | .RefinementType _ u p => hoE true S p && boolE B p && fieldB S B u
  | .TupleType ts | .ADTType _ ts => fieldsB S B ts
  | .SetType t | .BagType t => fieldB S B t
  | .MapType t u => fieldB S B t && fieldB S B u
  | .SigmaType _ _ => false
  | _ => true
def fieldsB (S B : Id → Bool) : List Ty → Bool
  | [] => true
  | t :: ts => fieldB S B t && fieldsB S B ts
end

section
variable {O : Oracle} {P : Program} {S B : Id → Bool}

mutual
theorem fieldOk_of (hp : ∀ p, hoE true S p = true → boolE B p = true → ExprAlike O P p) :
    ∀ {t : Ty}, fieldB S B t = true → FieldOk O P t
  | .RefinementType x u p, h => by
    simp only [fieldB, Bool.and_eq_true] at h
    simp only [FieldOk]
    exact ⟨fieldOk_of hp h.2, hp _ h.1.1 h.1.2⟩
  | .TupleType _, h | .ADTType _ _, h => by
    simp only [fieldB] at h; simp only [FieldOk]; exact fieldsOk_of hp h
  | .SetType _, h | .BagType _, h => by
    simp only [fieldB] at h; simp only [FieldOk]; exact fieldOk_of hp h
  | .MapType _ _, h => by
    simp only [fieldB, Bool.and_eq_true] at h
    simp only [FieldOk]; exact ⟨fieldOk_of hp h.1, fieldOk_of hp h.2⟩
  | .SigmaType _ _, h => by simp [fieldB] at h
  | .FunctionType _ _, _ | .PiType _ _, _ | .IntegerType, _ | .BooleanType, _
  | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _ | .BVType _ _, _ | .FPType _ _, _
  | .RoundingModeType, _ | .PropType, _ | .TypeParameter _, _ => by simp only [FieldOk]
theorem fieldsOk_of (hp : ∀ p, hoE true S p = true → boolE B p = true → ExprAlike O P p) :
    ∀ {ts : List Ty}, fieldsB S B ts = true → FieldsOk O P ts
  | [], _ => by simp only [FieldsOk]
  | t :: ts, h => by
    simp only [fieldsB, Bool.and_eq_true] at h
    simp only [FieldsOk]; exact ⟨fieldOk_of hp h.1, fieldsOk_of hp h.2⟩
end

end

section
variable {O : Oracle} (hO : O.SoundRest) {P : Program} {S Q B : Id → Bool} (hS : Clean P true S)
  (hQ : Clean P false Q) (hE : EqsIn P Q) (hSQ : ∀ f, S f = true → Q f = true) (hB : Bools P B)
include hO hS hQ hE hSQ hB

/-- The calls of functions of `S` with Boolean results have the same whatever is assumed, on values
without functions. -/
theorem clean_calls {f : Id} (h1 : S f = true) (h2 : B f = true) (θ : List Ty) {v : Value}
    (hv : NoFn v) : CallsAlike O P f θ v := by
  intro qa qa' n tps tps' tys tys' r _ _ h
  obtain ⟨b, rfl⟩ := call_boolean hB (fun _ e env r he h => eval_boolean hB he h) h2 h
  refine ⟨b, n, rfl, ?_⟩
  rw [call_with_eq] at h ⊢
  have hO1 := Oracle.soundRest_withAnswers hO qa
  have hO2 := Oracle.soundRest_withAnswers hO qa'
  have := call_vr (gd := true) (gd' := true) (n := n) (t := tys) (t' := tys') hS
    (fun _ => eval_vr hO1 hO2 hQ hE hS hSQ (n - 1)) h1 (tps := tps) (tps' := tps')
    (.cons (hv.vr (H := fun b => hoE true S b = true)) .nil)
  rw [h] at this
  obtain ⟨w, e, hw⟩ := this.ok rfl
  rw [e]
  cases hw; rfl

omit hB in
/-- Functions of `S` accept the same values without functions, whatever is assumed. -/
theorem clean_taken {f : Id} (h1 : S f = true) (θ : List Ty) {v : Value} (hv : NoFn v) :
    CallsTaken O P f θ v := by
  intro qa qa' n tps tps' tys tys' r _ _ h hr
  rw [call_with_eq] at h
  have := call_vr (gd := true) (gd' := true) (n := n) (t := tys) (t' := tys') hS
    (fun _ => eval_vr (Oracle.soundRest_withAnswers hO qa) (Oracle.soundRest_withAnswers hO qa')
      hQ hE hS hSQ (n - 1)) h1 (tps := tps) (tps' := tps')
    (.cons (hv.vr (H := fun b => hoE true S b = true)) .nil)
  rw [h] at this
  obtain ⟨w, e, hw⟩ := this.ok rfl
  refine ⟨w, n, by rw [call_with_eq]; exact e, ?_⟩
  rcases hr with rfl | ⟨_, _, rfl⟩
  · cases hw; exact .inl rfl
  · cases hw with
    | scalar h => cases h
    | prop => exact .inr ⟨_, _, rfl⟩

theorem clean_expr {p : Expr} (h1 : hoE true S p = true) (h2 : boolE B p = true) :
    ExprAlike O P p := by
  intro qa qa' n tys tys' vs r _ hv h
  obtain ⟨b, rfl⟩ := eval_boolean hB h2 h
  refine ⟨b, n, rfl, ?_⟩
  rw [eval_with_eq] at h ⊢
  have := eval_vr (gd := true) (gd' := true) (Oracle.soundRest_withAnswers hO qa)
    (Oracle.soundRest_withAnswers hO qa') hQ hE hS hSQ n (t := tys) (t' := tys') h1 hv.vr
  unfold EvA at this
  rw [h] at this
  obtain ⟨w, e, hw⟩ := this.ok rfl
  rw [e]
  cases hw; rfl

theorem clean_field {t : Ty} (h : fieldB S B t = true) : FieldOk O P t :=
  fieldOk_of (fun _ => clean_expr hO hS hQ hE hSQ hB) h

end

/-- The values of fields of data hold no function. -/
theorem noFn_params {O : Oracle} {P P0 : Program} (hT : O.TypingWF P0) (hO : O.SoundRest)
    {W : Id → List Ty → Bool} (hW : DetFields O P W) {tys : List TypeBinding} :
    ∀ {vs : List Value} {ps : List Param} {bs : List Binding},
      O.params_have_types P (.Env tys bs) vs ps = true →
        (∀ t ∈ param_types ps, detB W (erase (resolveT tys t)) = true) → ∀ v ∈ vs, NoFn v
  | [], _, _, _, _, _, m => by cases m
  | v :: vs, ps, bs, h, hd, w, m => by
    rw [(hT.sound hO).params_have_types _ _ _ _ (hT.wf (q := .params_have_types ..) h)] at h
    cases ps with
    | nil => cases h
    | cons p ps =>
      obtain ⟨x, t⟩ := p
      simp only [Bool.and_eq_true, env_bind] at h
      rcases List.mem_cons.1 m with rfl | m
      · exact noFn_typed hT hO hW h.1 (hd t (.head _))
      · exact noFn_params hT hO hW h.2 (fun t m => hd t (.tail _ m)) w m

/-! ## The check -/

/-- The names of functions that the check of invariants reads: those that are first-order (`fo`),
those that don't assume propositions (`ho`), those that are called without checking assumptions
(`un`), the equivalences and the functions of `ho` among them, and those that have Boolean results
(`bools`), with sorts whose values hold no function, at type arguments (`noFn`). -/
structure InvDecls where
  fo : List Id := []
  ho : List Id := []
  un : List Id := []
  bools : List Id := []
  noFn : List (Id × List Ty) := []

/-- The bodies of the functions of the list satisfy `p`. -/
def bodiesB (P : Program) (fs : List Id) (p : Expr → Bool) : Bool :=
  fs.all fun f => match lookup_fun (funs P) f with
    | .Ok (.FunDef _ _ _ _ _ b) => p b
    | _ => true

/-- The sort has no invariant, or one of the list. -/
def invOf (P : Program) (fs : List Id) (s : Id) : Bool :=
  match lookup_sort (sorts P) s with
  | .Ok (.Sort _ _ (some f) _) => fs.contains f
  | _ => true

/-- The invariant and the equivalence of a sort are in the lists. -/
def sortB (P : Program) (dc : Decls) (I : InvDecls) : ADTSort → Bool
  | .Sort s _ inv eq =>
    (inv.all fun f => I.ho.contains f &&
      (invOf P I.fo s || dc.inv.contains s)) && eq.all I.un.contains

/-- The invariants of the program don't hang on what is assumed, on the values that the check
accepts. -/
def checkInvs (P : Program) (dc : Decls) (I : InvDecls) : Bool :=
  bodiesB P I.fo (foE I.fo.contains (invIn P I.fo.contains)) &&
  bodiesB P I.ho (hoE true I.ho.contains) && bodiesB P I.un (hoE false I.un.contains) &&
  bodiesB P I.bools (boolE I.bools.contains) && I.ho.all I.un.contains &&
  (sorts P).all (sortB P dc I) &&
  I.noFn.all (fun p => allCtors P p.1 fun c => (dc.ft P c p.2).all (noFnA I.noFn)) &&
  dc.data.all fun p => invOf P I.fo p.1 || inList I.noFn p.1 p.2

/-- The quotients of the program are of data, the fields of the sorts of data are only refined by
predicates that don't assume propositions, and these predicates and the invariants of these sorts
have Boolean results. -/
def checkData (E : Bool → Id → Bool) (P : Program) (S B : Id → Bool) : Bool :=
  ((sorts P).all fun | .Sort s _ inv _ => !E true s || inv.all B) && (ctors P).all fun
    | .Constructor c _ _ =>
      match lookup_ctor (ctors P) c with
      | .Ok (.Constructor _ s fs) =>
        (!E true s || (param_types fs).all (fieldB S B)) && ((sort_equality P c).isNone || E true s)
      | _ => true

theorem bodiesB_ok {P : Program} {fs : List Id} {p : Expr → Bool} (h : bodiesB P fs p = true)
    {f g : Id} {xs : List Id} {ps : List Id} {pt : List Ty} {r : Ty} {b : Expr}
    (hf : fs.contains f = true) (hl : lookup_fun (funs P) f = .Ok (.FunDef g xs ps pt r b)) :
    p b = true := by
  have := List.all_eq_true.1 h f (by simpa using hf)
  rwa [hl] at this

theorem lookup_sort_spec {s : Id} {d : ADTSort} : ∀ {ss : List ADTSort},
    lookup_sort ss s = .Ok d → d ∈ ss ∧ ∃ xs inv eq, d = .Sort s xs inv eq
  | [], h => by simp [lookup_sort] at h
  | .Sort _ _ _ _ :: ss, h => by
    simp only [lookup_sort] at h
    split at h
    · next e => cases h; subst e; exact ⟨.head _, _, _, _, rfl⟩
    · exact ⟨.tail _ (lookup_sort_spec h).1, (lookup_sort_spec h).2⟩

section
variable {P : Program} {dc : Decls} {I : InvDecls} (h : checkInvs P dc I = true)
include h

theorem checkInvs_sort {s n f : Id} {xs : List Id} {eq : Option Id}
    (hl : lookup_sort (sorts P) s = .Ok (.Sort n xs (some f) eq)) :
    I.ho.contains f = true ∧
      (I.fo.contains f = true ∨ dc.inv.contains s = true) := by
  simp only [checkInvs, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hm, _, _, _, e⟩ := lookup_sort_spec hl
  cases e
  have := h.1.1.2 _ hm
  simp only [sortB, Option.all_some, Bool.and_eq_true, Bool.or_eq_true, invOf, hl] at this
  exact this.1

theorem checkInvs_sub {f : Id} (hf : I.ho.contains f = true) : I.un.contains f = true := by
  simp only [checkInvs, Bool.and_eq_true, List.all_eq_true] at h
  exact h.1.1.1.2 f (by simpa using hf)

theorem checkInvs_fo : FirstOrder P I.fo.contains := by
  simp only [checkInvs, Bool.and_eq_true] at h
  exact fun _ _ _ _ _ _ _ hf hl => bodiesB_ok h.1.1.1.1.1.1.1 hf hl

theorem checkInvs_bools : Bools P I.bools.contains := by
  simp only [checkInvs, Bool.and_eq_true] at h
  exact fun _ _ _ _ _ _ _ hf hl => bodiesB_ok h.1.1.1.1.2 hf hl

theorem checkInvs_ho : Clean P true I.ho.contains := by
  refine ⟨fun _ _ _ _ _ hl => (checkInvs_sort h hl).1, fun _ _ _ _ _ _ _ hf hl => ?_⟩
  simp only [checkInvs, Bool.and_eq_true] at h
  exact bodiesB_ok h.1.1.1.1.1.1.2 hf hl

theorem checkInvs_un : Clean P false I.un.contains := by
  refine ⟨fun _ _ _ _ _ hl => checkInvs_sub h (checkInvs_sort h hl).1,
    fun _ _ _ _ _ _ _ hf hl => ?_⟩
  simp only [checkInvs, Bool.and_eq_true] at h
  exact bodiesB_ok h.1.1.1.1.1.2 hf hl

theorem checkInvs_eqs : EqsIn P I.un.contains := by
  simp only [checkInvs, Bool.and_eq_true, List.all_eq_true] at h
  intro c f he
  cases P with
  | Program fs cs ss is eqm ft =>
  simp only [sort_equality] at he
  split at he
  · split at he
    · next hl =>
      subst he
      have := h.1.1.2 _ (lookup_sort_spec hl).1
      simp only [sortB, Option.all_some, Bool.and_eq_true] at this
      exact this.2
    · cases he
  · cases he

variable {O : Oracle} {P0 : Program} (hT : O.TypingWF P0) (hO : O.SoundRest)
include hO

theorem checkInvs_calls {f : Id} (h1 : I.ho.contains f = true) (h2 : I.bools.contains f = true)
    (θ : List Ty) {v : Value} (hv : NoFn v) : CallsAlike O P f θ v :=
  clean_calls hO (checkInvs_ho h) (checkInvs_un h) (checkInvs_eqs h) (fun _ => checkInvs_sub h)
    (checkInvs_bools h) h1 h2 θ hv

theorem checkInvs_taken {f : Id} (h1 : I.ho.contains f = true) (θ : List Ty) {v : Value}
    (hv : NoFn v) : CallsTaken O P f θ v :=
  clean_taken hO (checkInvs_ho h) (checkInvs_un h) (checkInvs_eqs h) (fun _ => checkInvs_sub h) h1 θ hv

theorem checkInvs_det {W : Id → List Ty → Bool} (hT : O.TypingWF P0) (hW : DetFields O P W)
    (hB : ∀ s θ n xs f eq, W s θ = true → lookup_sort (sorts P) s = .Ok (.Sort n xs (some f) eq) →
      I.bools.contains f = true) : InvDet O P W := by
  intro s θ c k fs n ys f eq xs args tys hw _ hc hl _ _ hθ hd
  have h1 := (checkInvs_sort h hl).1
  have h2 := hB _ _ _ _ _ _ hw hl
  have ht : O.params_have_types P (.Env (bind_types ys args tys) []) xs fs = true := hT.detC _ _ hd
  have hv : NoFn (.ADTV c θ xs) := .adt (noFn_params hT hO hW ht fun t m => ?_)
  · intro _ _ _ _ _ _ _ _
    exact checkInvs_calls h hO h1 h2 θ hv
  have := (hW s θ c k fs hw hc).2 (erase_all (resolveA (bind_types ys args tys) (param_types fs))) (by
    rw [Intended.soundRest_resolve_all_eq hO] at hθ
    rw [erase_bindA, hθ]
    cases P; simp only [ctors, sorts] at hc hl
    simp only [fieldTys, hc, hl])
  exact detBs_mem this _ (erase_all_mem (resolveA_mem m))

theorem checkInvs_alike {Rep : Id → List Ty → Value → Prop}
    (hR : ((sorts P).all fun | .Sort s _ _ _ => invOf P I.fo s) = true ∨ ∀ f θ x, Rep f θ x → NoFn x)
    {Te : List TypeBinding → List TypeBinding → Prop} : InvAlike (dc.rules P O) O P Rep Te := by
  intro c k s fs n ys f eq θ xs hc hl ⟨s', hk⟩
  obtain ⟨h1, h3⟩ := checkInvs_sort h hl
  intro _ _ _ _ _ _ _ _
  by_cases hf : I.fo.contains f = true
  · exact (checkInvs_fo h).taken hO hf θ _
  have h3 := h3.resolve_left hf
  have hR := hR.resolve_left fun h => by
    obtain ⟨hm, _, _, _, e⟩ := lookup_sort_spec hl
    have := List.all_eq_true.1 h _ hm
    cases e
    simp only [invOf, hl, hf, Bool.false_eq_true] at this
  refine checkInvs_taken h hO h1 θ ?_
  rcases hk with hk | hk
  · exact noFn_hasS hR hk
  have hN : ∀ c s θ Ts, ctorSort P c = some s → inList I.noFn s θ = true →
      (dc.rules P O).FT c θ = some Ts → noFnA I.noFn Ts = true := by
    intro c s θ Ts hc hm hT
    simp only [checkInvs, Bool.and_eq_true, List.all_eq_true] at h
    have := allCtors_ok (h.1.2 _ (inList_mem hm)) hc
    simp only [Decls.rules] at hT
    simpa only [hT, Option.all_some] using this
  cases hk with
  | @raw _ _ _ Ts _ _ e1 e2 e3 e4 e5 e6 =>
  have es : s' = s := by
    cases P; simp only [ctors] at hc; simp only [ctorSort, hc, Option.some.injEq] at e1
    exact e1.symm
  subst es
  have hTs : noFnA I.noFn Ts = true := by
    by_cases hd : inList dc.data s' θ = true
    · simp only [checkInvs, Bool.and_eq_true, List.all_eq_true] at h
      have := h.2 _ (inList_mem hd)
      simp only [invOf, hl, hf, Bool.or_eq_true, Bool.false_eq_true, false_or] at this
      exact hN _ _ _ _ e1 this e3
    · simp only [Decls.rules, Decls.ft] at e3
      split at e3
      · cases e3
      · next hs =>
        simp only [Decls.skip, e1, h3, hd, Bool.true_and, Bool.not_false,
          Bool.not_eq_true', Bool.eq_false_iff, ne_eq, not_not] at hs
        simp only [Decls.cmpCtor, Bool.and_eq_true] at hs
        obtain ⟨-, hs⟩ := hs
        split at hs
        · next ts hts =>
          simp only [hts, Option.map_some, Option.some.injEq, stA_map hs] at e3
          subst e3
          have : ∀ Ss : List Shape, noFnA I.noFn (Ss.map .sh) = true := by
            intro Ss
            induction Ss with
            | nil => rfl
            | cons _ _ ih => simp only [List.map_cons, noFnA, noFnT, ih, Bool.and_self]
          exact this _
        · cases hs
  have := (noFn_related hR hN (.tup e4 e5 e6) (by simpa only [noFnT] using hTs)).1
  cases this with
  | scalar h => cases h
  | tup h => exact .adt h

omit h hO in
theorem checkData_bools {E : Bool → Id → Bool} {S B : Id → Bool} (hP : checkData E P S B = true)
    (s : Id) (θ : List Ty) (n : Id) (xs : List Id) (f : Id) (eq : Option Id)
    (hs : dataSort E s θ = true) (hl : lookup_sort (sorts P) s = .Ok (.Sort n xs (some f) eq)) :
    B f = true := by
  simp only [checkData, Bool.and_eq_true, List.all_eq_true] at hP
  obtain ⟨hm, _, _, _, e⟩ := lookup_sort_spec hl
  cases e
  have := hP.1 _ hm
  simp only [dataSort, Bool.and_eq_true] at hs
  simpa only [hs.1, Bool.not_true, Bool.false_or, Option.all_some] using this

theorem checkData_ok {E : Bool → Id → Bool}
    (hP : checkData E P I.ho.contains I.bools.contains = true) : DataProgram E O P := by
  simp only [checkData, Bool.and_eq_true, List.all_eq_true] at hP
  replace hP := hP.2
  have key : ∀ {c k s fs}, lookup_ctor (ctors P) c = .Ok (.Constructor k s fs) →
      (E true s = true → ∀ t ∈ param_types fs, fieldB I.ho.contains I.bools.contains t = true) ∧
        ((sort_equality P c).isNone = true ∨ E true s = true) := by
    intro c k s fs hk
    obtain ⟨h3, h4⟩ := lookup_ctor_spec hk
    have := hP _ h3
    simp only [ctorId] at h4
    subst h4
    simp only [hk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true] at this
    exact ⟨fun he => this.1.resolve_left (by simp [he]), this.2⟩
  refine ⟨fun c k s fs hk he t m => clean_field hO (checkInvs_ho h) (checkInvs_un h)
    (checkInvs_eqs h) (fun _ => checkInvs_sub h) (checkInvs_bools h) ((key hk).1 he t m),
    fun c s f hs he => ?_⟩
  obtain ⟨k, fs, hk⟩ := ctorSort_ok hs
  exact (key hk).2.resolve_left (by simp [he])

end

/-- Where the quotients are of data, and the invariants and the refinements of data pass the check,
some oracle admits exactly the closures that obey its discipline, if the laws of the equivalences
hold for one oracle. -/
theorem exists_exact_checked {E : Bool → Id → Bool} {P : Program} {dc : Decls}
    (hf : dc.flat = true) (hC : SortsCmp E P) {I : InvDecls} (hI : checkInvs P dc I = true)
    (hP : checkData E P I.ho.contains I.bools.contains = true) {a₀ : Program → Ty → Value → Bool}
    (h₀ : Admission P a₀) (hL : Laws (admitting a₀) P (TypedRep (CmpArgs E) (admitting a₀) P)) :
    ∃ O : Oracle, O.Sound ∧ (∃ P', O.TypingWF P') ∧ O.Respects ∧
      Laws O P (TypedRep (CmpArgs E) O P) ∧ ∀ T v, O.admits P T v = true ↔
        Disciplined E (dc.rules P O) O P (TypedRep (CmpArgs E) O P) (SameTys O) T v :=
  have hO := h₀.sound.toSoundRest
  have hD := checkData_ok hI hO hP
  exists_exact hf hC h₀ hD hL (checkInvs_det hI hO h₀.typingWF (hD.sorts hC) (checkData_bools hP))
    (checkInvs_alike hI hO <| .inr fun _ _ _ hx => noFn_rep h₀.typingWF h₀.sound hD.quot hC hx)

/-! ## Representations that hold functions -/

/-- `x` is the representation of a value of a quotient, for some choice of the closures that the
oracle admits. Where the representations hold functions, the values that have their types hang on
these closures, and the closures that obey the discipline hang on the representations that they
capture. `AnyRep` names no choice, so that the discipline has a meaning before one is made.

The laws of the equivalences on `AnyRep` are a hypothesis of their own where the representations hold
functions. Stainless proves the laws at values that are typed under one choice of the closures, and
`AnyRep` may relate two that are typed under different ones. Where the quotients are of data, the
laws on `AnyRep` are those that Stainless proves (`anyRep_iff`). -/
def AnyRep (C : List Ty → Prop) (P : Program) (f : Id) (θ : List Ty) (x : Value) : Prop :=
  ∃ a, Admission P a ∧ TypedRep C (admitting a) P f θ x

theorem AnyRep.of {C : List Ty → Prop} {P : Program} {a : Program → Ty → Value → Bool}
    (ha : Admission P a) {f : Id} {θ : List Ty} {x : Value} (h : TypedRep C (admitting a) P f θ x) :
    AnyRep C P f θ x := ⟨a, ha, h⟩

theorem respRep_any {C : List Ty → Prop} {P : Program} : RespRep P (AnyRep C P) where
  rep hw := fun ⟨a, ha, h⟩ => ⟨a, ha, (respRep_typed ha.typingWF).rep hw h⟩
  sort := fun ⟨_, ha, h⟩ => (respRep_typed ha.typingWF).sort h

/-- Where the quotients are of data, their representations hold no function, whatever the invariants
and the refinements of the data. -/
theorem anyRep_noFn {E : Bool → Id → Bool} {P : Program} (hC : SortsCmp E P)
    (hQ : ∀ c s f, ctorSort P c = some s → sort_equality P c = some f → E true s = true) {f : Id}
    {θ : List Ty} {x : Value} (h : AnyRep (CmpArgs E) P f θ x) : NoFn x :=
  let ⟨_, ha, h⟩ := h
  noFn_rep ha.typingWF ha.sound hQ hC h

/-- Where the quotients are of data, and the invariants and the refinements of data have Boolean
results, these are the representations of each oracle. -/
theorem anyRep_iff {E : Bool → Id → Bool} {P : Program} {dc : Decls} (hC : SortsCmp E P)
    {I : InvDecls} (hI : checkInvs P dc I = true)
    (hP : checkData E P I.ho.contains I.bools.contains = true) {a : Program → Ty → Value → Bool}
    (ha : Admission P a) {f : Id} {θ : List Ty} {x : Value} :
    AnyRep (CmpArgs E) P f θ x ↔ TypedRep (CmpArgs E) (admitting a) P f θ x := by
  refine ⟨fun ⟨a', ha', h⟩ => ?_, .of ha⟩
  have hO := ha'.sound.toSoundRest
  have hD := checkData_ok hI hO hP
  exact typedRep_same ha'.typingWF ha'.sound ha.typingWF (admitting_same a' a).toSameRest hD hC
    (checkInvs_det hI hO ha'.typingWF (hD.sorts hC) (checkData_bools hP)) h

/-- Where the invariants pass the check, some oracle admits exactly the closures that obey its
discipline, for the representations `Rep`, if the laws of the equivalences hold of these. The
results of the invariants may be propositions, as those of quantifiers. The representations may
hold functions where all the invariants are first-order. `AnyRep` is such a `Rep`, whatever the
types of the representations and the refinements of their fields. -/
theorem exists_exact_reps {E : Bool → Id → Bool} {P : Program} {dc : Decls} (hf : dc.flat = true)
    {I : InvDecls} (hI : checkInvs P dc I = true) {Rep : Id → List Ty → Value → Prop}
    (hs : RespRep P Rep)
    (hR : ((sorts P).all fun | .Sort s _ _ _ => invOf P I.fo s) = true ∨ ∀ f θ x, Rep f θ x → NoFn x)
    {a₀ : Program → Ty → Value → Bool} (h₀ : Admission P a₀) (hL : Laws (admitting a₀) P Rep) :
    ∃ a, Admission P a ∧ Laws (admitting a) P Rep ∧ ∀ T v, (admitting a).admits P T v = true ↔
      Disciplined E (dc.rules P (admitting a)) (admitting a) P Rep (SameTys (admitting a)) T v :=
  exists_exact_rep hf hs h₀ hL (checkInvs_alike hI h₀.sound.toSoundRest hR)

end Inox.Quotient
